import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s2720568 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16107503728) (lf 155655) (lf 155655)) (lf 8486285992611741450374) (lf 1925325) (lf 7315693613)) (node (node (lf 11342651529) (lf 126458199326806) (lf 11342651529) (lf 11342651529)) (lf 62126769446957) (lf 16174948497) (lf 17114783959)) (node (lf 954846693886673028) (lf 12819341499) (lf 14698569883) (lf 3227943)) (node (lf 4362346525) (lf 141300197744829) (lf 123710025113761) (lf 131951059927056))) (node (node (node (lf 2483101701) (lf 13087719478) (lf 2483101701) (lf 2483101701)) (lf 1433763) (lf 14832771277) (lf 110621361578709332567638062)) (node (node (lf 6493974569610265067656) (lf 15435915366) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8855301943827497320616) (lf 8043744303020015894674) (lf 8188166236)) (node (lf 5838659591) (lf 33538661785629) (lf 51132995575837) (lf 3178821)) (node (lf 53330676293657) (lf 811075) (lf 59930162520101) (lf 131951596797976))) (node (node (node (lf 1105927) (lf 126456722931776) (lf 1105927) (lf 1105927)) (lf 12684992677) (lf 7449731087) (lf 62129789599792)) (node (lf 10403111059) (lf 32988906012708) (lf 9003002017000365523092) (lf 9445881521099197104318)) (node (lf 144128933447761928) (lf 4362592303) (lf 69825498701911) (lf 3211601)) (node (lf 1466531) (lf 15369543813) (lf 56631426072614) (lf 16107044892))) (node (node (node (lf 1122313) (lf 1597547) (lf 1122313) (lf 1122313)) (lf 11879702695) (lf 62127843418129) (lf 2007251)) (node (lf 46732801155093) (lf 34088551858198) (lf 1108007568553853078) (lf 3293443)) (node (lf 12483518610) (lf 140200551866551) (lf 140202833862871) (lf 3252619)) (node (lf 8412490009117514285188) (lf 127008023109831) (lf 1925227) (lf 1925283)))) (node (node (node (node (lf 1106053) (lf 12080144436) (lf 1106053) (lf 1106053)) (lf 97318121808009) (lf 1794243) (lf 1080994218402152620)) (node (node (lf 112161729937549) (lf 139652339056726) (lf 112161729937549) (lf 112161729937549)) (lf 106114751783081) (lf 5839167571) (lf 16577650871)) (node (lf 30238247673875) (lf 9224227824150620029082) (lf 6510321755) (lf 3244331)) (node (lf 6509830169) (lf 141300197728433) (lf 141302345375905) (lf 11275534360))) (node (node (node (lf 4630814725) (lf 125356540198966) (lf 4630814725) (lf 4630814725)) (lf 1925307) (lf 15906611405) (lf 140203773452495)) (node (node (lf 7674638256168252850312) (lf 16107044971) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3959857203) (lf 50583239802900) (lf 7248511036)) (node (lf 118207768879251) (lf 95507501207548606221221916) (lf 123709890978005) (lf 3342661)) (node (lf 123708011454617) (lf 1859779) (lf 59380406698020) (lf 12080021532))) (node (node (node (lf 2617434119) (lf 139650862661696) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 16040730831) (lf 17248952497)) (node (lf 1220629) (lf 103915996995733) (lf 51682885648454) (lf 141304358904001)) (node (lf 17593863946248) (lf 69823216705591) (lf 8523620447) (lf 3178845)) (node (lf 55528894275589) (lf 125908377182341) (lf 131407143297191) (lf 12080930868))) (node (node (node (lf 84122371432583) (lf 17046683715) (lf 84122371432583) (lf 84122371432583)) (lf 12819226791) (lf 15101206735) (lf 2023603)) (node (lf 46732801122309) (lf 105015642742935) (lf 6241869907) (lf 3227913)) (node (lf 51129505521685) (lf 1144019321196298414) (lf 1008928926708973774) (lf 9663905808)) (node (lf 56628540137479) (lf 1630405) (lf 1007723) (lf 12080971828)))) (node (node (node (node (lf 1204359) (lf 123157382692916) (lf 1204359) (lf 1204359)) (lf 483373) (lf 5436448837) (lf 69826572574823)) (node (node (lf 113811198713999) (lf 15772418144) (lf 113811198713999) (lf 113811198713999)) (lf 106114751766697) (lf 5839151123) (lf 1007675)) (node (lf 5838675991) (lf 33539064504349) (lf 6241869853) (lf 3211569)) (node (lf 18143888220177) (lf 1153027620231151776) (lf 1153045214564843680) (lf 13087473688))) (node (node (node (lf 13221568645) (lf 131953610063926) (lf 13221568645) (lf 13221568645)) (lf 4094042157) (lf 1695823) (lf 8855513644349823500462)) (node (node (lf 3422724115) (lf 139654083887216) (lf 3422724115) (lf 3422724115)) (lf 92484965266054652776169490) (lf 121510330785989) (lf 69827176546366)) (node (lf 118209782145171) (lf 103916332548268) (lf 123160135155916) (lf 3342663)) (node (lf 123158188531864) (lf 55531042021381) (lf 9003074083391570215076) (lf 1597468))) (node (node (node (lf 11208302727) (lf 14362894422) (lf 11208302727) (lf 11208302727)) (lf 4228259887) (lf 16040845519) (lf 1007667)) (node (lf 29139004465171) (lf 1098981675319574676) (lf 423386199232135190) (lf 141304291786944)) (node (lf 88520954929289) (lf 8523341879) (lf 69825364418639) (lf 3309923)) (node (lf 95119098552453) (lf 56630151012359) (lf 1974503) (lf 1597603))) (node (node (node (lf 84122371432581) (lf 125358553464916) (lf 84122371432581) (lf 84122371432581)) (lf 16040583343) (lf 123709085573265) (lf 1859795)) (node (lf 99516071190675) (lf 1107986125593821334) (lf 4501428942933745877018) (lf 3326229)) (node (lf 6375612439) (lf 35738221944865) (lf 53332689952801) (lf 100065222246416)) (node (lf 96218610196615) (lf 1630345) (lf 2056427) (lf 1597608)))) (node (node (node (node (lf 1597587) (lf 15772057652) (lf 1597587) (lf 1597587)) (lf 1433773) (lf 7315497029) (lf 69826572574767)) (node (node (lf 1187857) (lf 15301697636) (lf 1187857) (lf 1187857)) (lf 106114751733905) (lf 14295916691) (lf 17114816699)) (node (lf 3691175955) (lf 35738221977629) (lf 6510321741) (lf 3178813)) (node (lf 53328528777233) (lf 1597507) (lf 106993846205060452603936802) (lf 125354526933016))) (node (node (node (lf 11074183301) (lf 116561118134336) (lf 11074183301) (lf 11074183301)) (lf 7315365933) (lf 6375989319) (lf 62129856946257)) (node (lf 3025491222364862709779) (lf 12550856883) (lf 1098999269653364932) (lf 140204310257855)) (node (lf 963870385950048390) (lf 69823350956091) (lf 53332690034775) (lf 3260747)) (node (lf 417827) (lf 14295867589) (lf 56631493189671) (lf 15301640220))) (node (node (node (lf 11208417415) (lf 15302418532) (lf 11208417415) (lf 11208417415)) (lf 7449468967) (lf 62128917192783) (lf 67076786634802)) (node (lf 29139004497941) (lf 1499191) (lf 1108007568553951430) (lf 3195139)) (node (lf 87971199107208) (lf 140200686117051) (lf 105785658228184424664186958) (lf 3211631)) (node (lf 125906229502117) (lf 14430101703) (lf 16175112361) (lf 15301640227))) (node (node (node (lf 11342520453) (lf 131955623329876) (lf 11342520453) (lf 11342520453)) (lf 35737416622097) (lf 132506252353741) (lf 16443547861)) (node (lf 117108257235077) (lf 4094124083) (lf 14832853147) (lf 3309861)) (node (lf 423372451980951566) (lf 35738289045536) (lf 53332622835744) (lf 123154966773776)) (node (lf 127004935774343) (lf 12175328519692063703106) (lf 62129722662957) (lf 15302197348))))) (node (node (node (node (node (lf 548871) (lf 17047027838) (lf 548871) (lf 548871)) (lf 8486322024707295297670) (lf 1695939) (lf 110016382146554406048989228)) (node (node (lf 42333143965709) (lf 14362173526) (lf 42333143965709) (lf 42333143965709)) (lf 62125695672337) (lf 132506252353681) (lf 17114783927)) (node (lf 954862087049461892) (lf 12685107379) (lf 9224371956933029675162) (lf 3309863)) (node (lf 6509830173) (lf 106115691323553) (lf 141302345490593) (lf 139647641436176))) (node (node (node (lf 4630585349) (lf 116560447045686) (lf 4630585349) (lf 4630585349)) (lf 1532079) (lf 14027432077) (lf 140203907735783)) (node (node (lf 7674566190327676371080) (lf 15772467302) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8855301943827497320592) (lf 1744981) (lf 8188166204)) (node (lf 5838921751) (lf 4094074925) (lf 6241820701) (lf 3195205)) (node (lf 53330676293649) (lf 1614019) (lf 55531981545509) (lf 139648178307096))) (node (node (node (lf 1543577607) (lf 12885778496) (lf 1543577607) (lf 1543577607)) (lf 11611185293) (lf 4058707078566841466894) (lf 62129655382064)) (node (lf 12013723795) (lf 32988906012692) (lf 1098999269653250196) (lf 9445881518900173848766)) (node (lf 144128933447761928) (lf 69823350956079) (lf 6510338135) (lf 3293521)) (node (lf 1859747) (lf 125908377247941) (lf 60480052314150) (lf 17046683676))) (node (node (node (lf 13745036271623) (lf 1925315) (lf 13745036271623) (lf 13745036271623)) (lf 12819243183) (lf 62128917192721) (lf 2007219)) (node (lf 29139004465157) (lf 30239925518358) (lf 9076798001593970114710) (lf 3326211)) (node (lf 14631002258) (lf 140200551833775) (lf 140202833862863) (lf 3187075)) (node (lf 8412526040113556504708) (lf 118211393151111) (lf 893035) (lf 16107044899)))) (node (node (node (node (lf 1204357) (lf 13087703092) (lf 1204357) (lf 1204357)) (lf 11879653541) (lf 1925339) (lf 1080994218401956012)) (node (node (lf 112161729912964) (lf 125359358771296) (lf 112161729912964) (lf 112161729912964)) (lf 97318524493969) (lf 6107603027) (lf 2056315)) (node (lf 47830433718291) (lf 1548349) (lf 53332555816989) (lf 3309867)) (node (lf 4362346513) (lf 141300197728417) (lf 1153045214564942032) (lf 98966247473176))) (node (node (node (lf 9463472261) (lf 126456051843126) (lf 9463472261) (lf 9463472261)) (lf 1053944579064430754) (lf 14832738445) (lf 140203773452463)) (node (node (lf 7674638256168252833928) (lf 16108052592) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3557187603) (lf 46734747664404) (lf 2089087)) (node (lf 100615582834823) (lf 106115557187765) (lf 123709890928845) (lf 3211591)) (node (lf 123708011454609) (lf 1613893) (lf 55531914428452) (lf 12214255644))) (node (node (node (lf 4764917767) (lf 14227767363) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 14027448463) (lf 9445818464107209818288)) (node (lf 15944596496403) (lf 134702859460757) (lf 51682885648406) (lf 141304358772929)) (node (lf 17593863929864) (lf 8523341883) (lf 69825364451415) (lf 3277149)) (node (lf 10773132750418740527108) (lf 8412670172895966150788) (lf 9076870067985174806694) (lf 12215148598))) (node (node (node (lf 92919001325703) (lf 17047249022) (lf 92919001325703) (lf 92919001325703)) (lf 11745419407) (lf 16174948559) (lf 2056419)) (node (lf 83417800140907063963435012) (lf 855784546461073558) (lf 8255152219) (lf 3326217)) (node (lf 51131384569877) (lf 1581121) (lf 1144037465621479630) (lf 10939924496)) (node (lf 10846928735012479320070) (lf 13356277897) (lf 1941739) (lf 12215189558)))) (node (node (node (node (lf 1335431) (lf 125356405981236) (lf 1335431) (lf 1335431)) (lf 876591) (lf 6241787981) (lf 62129856897103)) (node (node (lf 95667176464518) (lf 131956428636256) (lf 95667176464518) (lf 95667176464518)) (lf 97318390276241) (lf 102157552558725185994768402) (lf 8523833435)) (node (lf 30238247673863) (lf 4094124085) (lf 53332555767885) (lf 3244337)) (node (lf 35736342732825) (lf 9445602264933595480224) (lf 1153045214430625952) (lf 116558433779736))) (node (node (node (lf 10000375941) (lf 139650191573046) (lf 10000375941) (lf 10000375941)) (lf 7315267629) (lf 5436465223) (lf 9372026984762365821102)) (node (lf 5570207763) (lf 12282405043) (lf 121510330785941) (lf 69827176415294)) (node (lf 118209782145159) (lf 1564735) (lf 121510666338508) (lf 3162443)) (node (lf 123158188531856) (lf 11953868503918561476612) (lf 1892455) (lf 14227767324))) (node (node (node (lf 13355786375) (lf 15033172035) (lf 13355786375) (lf 13355786375)) (lf 7449485359) (lf 14966972559) (lf 811091)) (node (lf 46731190509587) (lf 1098977826827436180) (lf 118211661586583) (lf 141303352131776)) (node (lf 720660063086346376) (lf 8523341871) (lf 6376054863) (lf 3342691)) (node (lf 99517145063557) (lf 56630687883271) (lf 16175128745) (lf 14228414548))) (node (node (node (lf 9731907717) (lf 126458065109076) (lf 9731907717) (lf 9731907717)) (lf 16040452239) (lf 15101206733) (lf 1859763)) (node (lf 117108257235091) (lf 1107989974220062870) (lf 14967087323) (lf 3178789)) (node (lf 6375858209) (lf 35738289143856) (lf 53332622934096) (lf 13087408144)) (node (lf 127005338443943) (lf 1712325) (lf 1941613) (lf 14228455508)))) (node (node (node (node (lf 873787397950718084) (lf 131953475846196) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417379) (lf 7315628109) (lf 69826438291535)) (node (node (lf 44531361898505) (lf 15772450916) (lf 44531361898505) (lf 44531361898505)) (lf 132504104607913) (lf 14698602707) (lf 1144052309766652090)) (node (lf 5838659603) (lf 4362575925) (lf 53332555702301) (lf 3326269)) (node (lf 53330676293661) (lf 565315) (lf 8634112179769926238370) (lf 126454038577176))) (node (node (node (lf 13221666949) (lf 117660629778496) (lf 13221666949) (lf 13221666949)) (lf 11879686309) (lf 7449731143) (lf 62129856946225)) (node (lf 10134659219) (lf 12282388627) (lf 990909030104334484) (lf 9445881521099734106334)) (node (lf 1253401) (lf 35738356211759) (lf 69825498701915) (lf 3293515)) (node (lf 811043) (lf 13758931077) (lf 61029808136231) (lf 15435874332))) (node (node (node (lf 13355901063) (lf 15436636262) (lf 13355901063) (lf 13355901063)) (lf 4228243471) (lf 53331750412305) (lf 2023669)) (node (lf 46731190542357) (lf 34638307680295) (lf 999917328870719638) (lf 3227907)) (node (lf 87971199090824) (lf 106115691372719) (lf 123710025195735) (lf 3285391)) (node (lf 125905692565637) (lf 13893165191) (lf 1876137) (lf 15302156388))) (node (node (node (lf 92919001391241) (lf 139652204838996) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446959) (lf 123709085556881) (lf 16443547829)) (node (lf 117110136316053) (lf 4228341811) (lf 14967070931) (lf 3326245)) (node (lf 1318945) (lf 35738154827808) (lf 53332488618016) (lf 125353990062096)) (node (lf 100617059360903) (lf 1695949) (lf 7584194637) (lf 15436415078))))) (node (node (node (node (node (lf 548883) (lf 100067638165556) (lf 548883) (lf 548883)) (lf 11342766245) (lf 1794255) (lf 132507057627309)) (node (node (lf 42333143932933) (lf 15772336214) (lf 42333143932933) (lf 42333143932933)) (lf 62126769446929) (lf 8855446076609906966672) (lf 16577781975)) (node (lf 1237015) (lf 12685107355) (lf 1810525) (lf 3162411)) (node (lf 2214797329) (lf 141300197744801) (lf 123709890896033) (lf 10200776728))) (node (node (node (lf 2483200005) (lf 117659958689846) (lf 2483200005) (lf 2483200005)) (lf 1925295) (lf 14832738501) (lf 140203907735759)) (node (node (lf 7674638247921714299016) (lf 131956831289446) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1466419) (lf 51132995510293) (lf 8188035132)) (node (lf 47832446984199) (lf 4094074909) (lf 6241755165) (lf 3227973)) (node (lf 106113677861009) (lf 1630403) (lf 59930162274341) (lf 1335324))) (node (node (node (lf 2617319431) (lf 15772155968) (lf 2617319431) (lf 2617319431)) (lf 15906218149) (lf 14027448519) (lf 17248952559)) (node (lf 14161207443) (lf 29140413874196) (lf 1761367) (lf 9408965512754617893054)) (node (lf 17593863946260) (lf 8523358271) (lf 69825498701903) (lf 3227987)) (node (lf 1351717) (lf 117111747289221) (lf 495452590436827174) (lf 1376291))) (node (node (node (lf 13745036271621) (lf 16107044931) (lf 13745036271621) (lf 13745036271621)) (lf 11879702671) (lf 12396644407632502292496) (lf 2056439)) (node (lf 46731190509573) (lf 34088551759894) (lf 1794139) (lf 3350935)) (node (lf 14631256219) (lf 864796144299327662) (lf 140202699612375) (lf 3219847)) (node (lf 1368103) (lf 127008023044231) (lf 909419) (lf 16107462768)))) (node (node (node (node (lf 1335429) (lf 116560312827956) (lf 1335429) (lf 1335429)) (lf 11342749833) (lf 1053962173398220994) (lf 1067481769849749676)) (node (node (lf 1171471) (lf 126458870415456) (lf 1171471) (lf 1171471)) (lf 106114751783057) (lf 5704933395) (lf 1040507)) (node (lf 1677910023) (lf 35738222026805) (lf 6241869909) (lf 3326251)) (node (lf 6509830161) (lf 869299194305052832) (lf 1013431976714698912) (lf 100065759117336))) (node (node (node (lf 10000343173) (lf 12214689846) (lf 10000343173) (lf 10000343173)) (lf 1417261) (lf 15906480269) (lf 140203773255855)) (node (node (lf 1204243) (lf 17046683755) (lf 1204243) (lf 1204243)) (lf 3959873587) (lf 414377900465750036) (lf 69826438225983)) (node (lf 118207768879239) (lf 106115557138605) (lf 1008927827197329612) (lf 3227975)) (node (lf 105563922038928) (lf 55531042086981) (lf 486444291670442020) (lf 12885426204))) (node (node (node (lf 4765048839) (lf 14228676692) (lf 4765048839) (lf 4765048839)) (lf 1433647) (lf 14966972615) (lf 1007715)) (node (lf 29138736029715) (lf 846776247694688404) (lf 47834259308566) (lf 141303419248833)) (node (lf 88520954929301) (lf 4228309039) (lf 6376087639) (lf 3318163)) (node (lf 10773348923200854310916) (lf 1630279) (lf 1892581) (lf 12886237248))) (node (node (node (lf 10268778631) (lf 117661971955796) (lf 10268778631) (lf 10268778631)) (lf 16040452263) (lf 14027448465) (lf 2056403)) (node (lf 83418980732527781374738436) (lf 1107989974220161190) (lf 6376087635) (lf 3178773)) (node (lf 4228128795) (lf 35738356260897) (lf 1144036915530088654) (lf 11275468816)) (node (lf 10847144907794593103878) (lf 1712327) (lf 1958123) (lf 12886278208)))) (node (node (node (node (lf 1597575) (lf 126455917625396) (lf 1597575) (lf 1597575)) (lf 876603) (lf 7315529805) (lf 62129856897071)) (node (node (lf 113261375783055) (lf 139653010145376) (lf 113261375783055) (lf 113261375783055)) (lf 106114751766673) (lf 14430150867) (lf 8523833403)) (node (lf 47830433718279) (lf 4094124061) (lf 6510321749) (lf 3227955)) (node (lf 53328528777241) (lf 1153027620231053472) (lf 1859683) (lf 117657945423896))) (node (node (node (lf 11074117765) (lf 12885450816) (lf 11074117765) (lf 11074117765)) (lf 4094009381) (lf 6376005711) (lf 9372022478413690945710)) (node (lf 3422740499) (lf 12550840499) (lf 134705007206597) (lf 69826371108926)) (node (lf 819738705199775878) (lf 35738356244535) (lf 123160135106764) (lf 3195211)) (node (lf 303139) (lf 11953940561512599404548) (lf 61029808365639) (lf 14362001436))) (node (node (node (lf 10134610055) (lf 15033983072) (lf 10134610055) (lf 10134610055)) (lf 4228243495) (lf 8781650092566125265038) (lf 811059)) (node (lf 46732801122323) (lf 9002857884217955877012) (lf 122609976533143) (lf 3162371)) (node (lf 87971199107220) (lf 96114251527134608856891438) (lf 8523604055) (lf 3178861)) (node (lf 125906229469349) (lf 12027664488512300269574) (lf 1892521) (lf 14362632278))) (node (node (node (lf 92919001325701) (lf 14227955796) (lf 92919001325701) (lf 92919001325701)) (lf 8781505959783715618958) (lf 16174948557) (lf 1728691)) (node (lf 117110136283283) (lf 9076653868811560468630) (lf 14832853203) (lf 3195173)) (node (lf 6375858199) (lf 35738289143840) (lf 53332622934048) (lf 116557896908816)) (node (lf 100616656707719) (lf 114362498449544) (lf 7584194661) (lf 14362673238)))) (node (node (node (node (lf 1089541) (lf 139650057355316) (lf 1089541) (lf 1089541)) (lf 1532077) (lf 3984911095072614285324) (lf 69826438291503)) (node (node (lf 44532435656713) (lf 131956697071716) (lf 44532435656713) (lf 44532435656713)) (lf 132503030800529) (lf 14430134419) (lf 8255283293)) (node (lf 47832446984211) (lf 4362575917) (lf 6510321693) (lf 3211583)) (node (lf 35736342700049) (lf 581699) (lf 1876069) (lf 10201423896))) (node (node (node (lf 13221798021) (lf 123158187999296) (lf 13221798021) (lf 13221798021)) (lf 12685025453) (lf 5302181903) (lf 62129789829200)) (node (lf 10403094675) (lf 1482805) (lf 1098999269653364884) (lf 9445881521099734106302)) (node (lf 18143619768341) (lf 4362592311) (lf 6510338139) (lf 3342667)) (node (lf 1351843) (lf 15369674949) (lf 60480052543558) (lf 876572))) (node (node (node (lf 13356032135) (lf 876611) (lf 13356032135) (lf 13356032135)) (lf 7449600047) (lf 62128917192781) (lf 2056437)) (node (lf 29138736029701) (lf 34638307680279) (lf 1108007568553951382) (lf 3252619)) (node (lf 3959660571) (lf 140200686117047) (lf 140202833862875) (lf 3309935)) (node (lf 125906229436549) (lf 15503909063) (lf 1974441) (lf 15436374118))) (node (node (node (lf 10268844169) (lf 123159664394326) (lf 10268844169) (lf 10268844169)) (lf 62125695688721) (lf 16175079633) (lf 16443416757)) (node (lf 117110136283269) (lf 8254906427) (lf 16846151899) (lf 3162407)) (node (lf 2214830105) (lf 106115691421873) (lf 123710025212065) (lf 126453501706256)) (node (lf 127005875364007) (lf 1679555) (lf 7584194605) (lf 1376363))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 105565196386356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879653543) (lf 1925327) (lf 130307497500845)) (node (node (lf 112709673787525) (lf 131955757547606) (lf 112709673787525) (lf 112709673787525)) (lf 11216124826914795126800) (lf 1728595) (lf 16577781943)) (node (lf 1677910035) (lf 12819325083) (lf 53332555817045) (lf 3195179)) (node (lf 4362346521) (lf 106115557105825) (lf 141302345474209) (lf 10939990040))) (node (node (node (lf 4630683653) (lf 123157516910646) (lf 4630683653) (lf 4630683653)) (lf 1532067) (lf 13758931085) (lf 140203907735727)) (node (node (lf 7674638256168252850316) (lf 139653412798566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3691421747) (lf 50583239802948) (lf 67077457805372)) (node (lf 100615582834835) (lf 4094009373) (lf 105180088500219139439820828) (lf 3293509)) (node (lf 123705863905425) (lf 1728707) (lf 59380406698052) (lf 1376284))) (node (node (node (lf 4764803079) (lf 131954281152576) (lf 4764803079) (lf 4764803079)) (lf 12684992653) (lf 14966989007) (lf 17248952557)) (node (lf 7748434236364146507923) (lf 32988905898004) (lf 52232641372183) (lf 141304358904033)) (node (lf 13745371906056) (lf 4228341815) (lf 6510338127) (lf 3277139)) (node (lf 55528894341157) (lf 125907840311429) (lf 16040911047) (lf 1376419))) (node (node (node (lf 1188959098322862084) (lf 16107724912) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 16040468655) (lf 12396716465226540220432) (lf 2023635)) (node (lf 46732801187861) (lf 279253416822489110) (lf 6376104027) (lf 3178761)) (node (lf 33537319477275) (lf 1144019871287689390) (lf 140202699579599) (lf 83572547584016)) (node (lf 56628540203047) (lf 8486466157489704943750) (lf 876643) (lf 17046986878)))) (node (node (node (node (lf 1597573) (lf 117659824472116) (lf 1597573) (lf 1597573)) (lf 792726454291169416) (lf 1679437) (lf 1957999)) (node (node (lf 113809185431687) (lf 15033262176) (lf 113809185431687) (lf 113809185431687)) (lf 132504104607919) (lf 6107619411) (lf 1007707)) (node (lf 3691192343) (lf 4362575931) (lf 51133398294557) (lf 3178801)) (node (lf 6510092321) (lf 1153027620231151792) (lf 1153045214564941984) (lf 105563317338136))) (node (node (node (lf 11074084997) (lf 15772074038) (lf 11074084997) (lf 11074084997)) (lf 3288703013) (lf 8707854109071898083468) (lf 9372026984762366017710)) (node (node (lf 1543675923) (lf 17047576702) (lf 1543675923) (lf 1543675923)) (lf 3691405331) (lf 50583239688212) (lf 69827176546398)) (node (lf 118209782161559) (lf 105565801365676) (lf 123160135155924) (lf 3293511)) (node (lf 123156108083344) (lf 46734412128261) (lf 59380406452260) (lf 548892))) (node (node (node (lf 10134560903) (lf 14362001475) (lf 10134560903) (lf 10134560903)) (lf 3288719399) (lf 16040714439) (lf 1007699)) (node (lf 46730922074131) (lf 1098981675319574692) (lf 51682885550102) (lf 141304291786976)) (node (lf 84122774184073) (lf 69823216672815) (lf 8523604059) (lf 3342687)) (node (lf 99517413531813) (lf 56630687948871) (lf 15504023721) (lf 1335363))) (node (node (node (lf 11342520455) (lf 123159530176596) (lf 11342520455) (lf 11342520455)) (lf 12819226767) (lf 132506252353743) (lf 2056371)) (node (lf 83418980840616371454885892) (lf 1107989974220161174) (lf 8255168603) (lf 3277077)) (node (lf 6375612443) (lf 35738356162593) (lf 1843297) (lf 98965710602256)) (node (lf 100617059377319) (lf 14027382921) (lf 1925347) (lf 1376323)))) (node (node (node (node (lf 1335443) (lf 12080472116) (lf 1335443) (lf 1335443)) (lf 10994736881380318609442) (lf 6241755205) (lf 69826572574799)) (node (node (lf 113261375774854) (lf 126459138850916) (lf 113261375774854) (lf 113261375774854)) (lf 132504104607917) (lf 14698586323) (lf 17114816731)) (node (lf 47832447000599) (lf 35738221977645) (lf 53332555767837) (lf 3309875)) (node (lf 35736342732817) (lf 1153027620096835744) (lf 6913040483) (lf 123155503644696))) (node (node (node (lf 13221601413) (lf 13087801408) (lf 13221601413) (lf 13221601413)) (lf 7315234853) (lf 7449747535) (lf 1974385)) (node (lf 5570224147) (lf 12148170899) (lf 121510330671253) (lf 141304358756543)) (node (lf 963853893275631750) (lf 4362592315) (lf 1826911) (lf 3244363)) (node (lf 319523) (lf 11953940565910645915652) (lf 61029808365607) (lf 15033171996))) (node (node (node (lf 11208351879) (lf 15301640259) (lf 11208351879) (lf 11208351879)) (lf 3154436111) (lf 1712209) (lf 679987)) (node (lf 15944596496389) (lf 1098981675319459988) (lf 135804653068439) (lf 3187075)) (node (lf 84122707067016) (lf 106115691405495) (lf 8523604047) (lf 3309933)) (node (lf 99517413499013) (lf 12027736546106338197510) (lf 1974501) (lf 15033720928))) (node (node (node (lf 10268778629) (lf 15772319828) (lf 10268778629) (lf 10268778629)) (lf 1450033) (lf 14027432081) (lf 9224480056518695862450)) (node (lf 99516071190661) (lf 4228358203) (lf 16846135515) (lf 3227941)) (node (lf 279240770828025870) (lf 292768064666468384) (lf 436900847076114464) (lf 117657408552976)) (node (lf 127005875314855) (lf 876621) (lf 62129722662989) (lf 15033761888)))) (node (node (node (node (lf 1409359877) (lf 105565330604086) (lf 1409359877) (lf 1409359877)) (lf 1925293) (lf 14027432133) (lf 110620845065368920025317422)) (node (node (lf 44533509398537) (lf 139653278580836) (lf 44533509398537) (lf 44533509398537)) (lf 132504104607889) (lf 14698569875) (lf 8255152189)) (node (lf 3691175943) (lf 4362575901) (lf 6241820749) (lf 3350935)) (node (lf 53328528744465) (lf 680003) (lf 59930162520133) (lf 15771828248))) (node (node (node (lf 7231862348606289805445) (lf 125357211287616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879686285) (lf 7449862223) (lf 62129789829168)) (node (lf 14161191059) (lf 33538661720085) (lf 1098995421161226388) (lf 9445881521099733975230)) (node (lf 18143619768329) (lf 69823350956087) (lf 53332690001999) (lf 3178833)) (node (lf 1368227) (lf 14295801989) (lf 60480052543526) (lf 1925148))) (node (node (node (lf 7305658333200028598407) (lf 1925187) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4058562945784431820814) (lf 53331750395921) (lf 2007267)) (node (lf 46730922074117) (lf 34088551858214) (lf 1108003719927611542) (lf 3260675)) (node (lf 6107144219) (lf 140200686117039) (lf 123710025162959) (lf 3342703)) (node (lf 6641602578041397330052) (lf 14430036103) (lf 131956832239784) (lf 1335403))) (node (node (node (lf 11342585993) (lf 125358687682646) (lf 11342585993) (lf 11342585993)) (lf 35737416605713) (lf 15101206673) (lf 17114783975)) (node (lf 810731505810817156) (lf 4501284810151336230938) (lf 14967070875) (lf 3211559)) (node (lf 2214830097) (lf 106115691421857) (lf 141302345490641) (lf 15771762704)) (node (lf 127005875298439) (lf 1794253) (lf 7315693645) (lf 1925288))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x604459c33d06e9 0xf3c29f84c8916b 0xbac33482f2916f 0xb3433182d685d7) (w 0xb5e15982ee859b 0xd44179c68d0d65 0x22ee24484ca9173 0x22f6350864f094d)) (q (w 0x22fe1ac835f0455 0x164a460c64f0d65 0x150c26748c38d96 0x231e07082c2918b) (w 0x159c26c48c9854e 0x152445c48cb8d02 0x233e28c8574919b 0x1b5436b86f30399))) (q (q (w 0x45c0a248d1800e 0x235630886b091a7 0x1034045808f0149 0x199c33686ba91af) (w 0x236e05e816091b3 0x1acc46ec65105c1 0x238632b84ca91bf 0x12ee26186610975)) (q (w 0x48c261c2a705c1 0x239624484a891c7 0x1a92473c68109b9 0x48c26648e98d1a) (w 0x48c2aa84ca91d7 0x199c27048ed8912 0x157c1ec84db89b6 0x23be32d82d089c3)))) (q (q (q (w 0x3f4478c3bf097d 0x23d606c82c291e7 0x16f2462c1111189 0x3ec25e48f78b2e) (w 0x23ee3b2873491f3 0x163a47ec47d0b15 0xf7c02f48ff8d96 0x240e32984c89203)) (q (w 0x24163f685db107d 0x241e3cd85d50f11 0x1aba484c3dd09bd 0x193c357490b8d1a) (w 0x12e2487c4c9121b 0x122425549118772 0x245634686b09227 0x8aa47cc67d11f1))) (q (q (w 0x6f40e781d51136 0x24661ef84da922f 0x246e346833f0d65 0x1eca48cc5611231) (w 0x8aa48ec7a901f6 0xa9c162491f8522 0x96c12b82de9243 0x96e1dc84ba84af)) (q (w 0x1fa2491c47d0b25 0x208a492c7f301f6 0x21ea493c80501f6 0x21e2494c81d01f6) (w 0x1cea495c81b01f6 0x85c1fc870b0e9a 0x24be0fa82f0925b 0x24c607a82b705a1))))) (q (q (q (q (w 0x10f621e8441121d 0x6a220c29b071d 0xccc177490f87be 0x85c372870c9267) (w 0x24d624a84bc8e1b 0xd7449bc68305dd 0x24ee0fa82ea9273 0xb4249ec6110d69)) (q (w 0x7bc175493f8566 0xd861b0822a9283 0x250e40881a9100d 0x20ea487c3a5121d) (w 0x1aca4a2c87d0352 0x19d417849478d26 0x1a0c17849498cce 0x253632b84aa9297))) (q (q (w 0x18d2385c70b042d 0xa6c1ca494f889e 0x254e46084ca92a3 0x1f2c4aac68905e1) (w 0x6a4abc1bf0382 0x21ac419812b024e 0x256e2fa86a892b3 0x19da4aec51d0d49)) (q (w 0x2a43bb495f89ee 0x258e03e815892c3 0x1b124b2c5050d49 0x195c16149678cda) (w 0x25ae2a184c892d3 0x23ee1fc88fb0eb1 0xd141bc496d8c3e 0x1b6a4b8c18f12df)))) (q (q (q (w 0x1c38489738ec2 0x1c4b9873692eb 0xa9c160497387f2 0x25e63b0873692ef) (w 0x13224bdc64d0b51 0x195416f497d8a82 0x260615382de92ff 0x31a371c6e50dc5)) (q (w 0x194c2d346e5856e 0xae41154983894e 0x261e34686a0930b 0x12a24c4c33f1301) (w 0x15d24c5c51701ce 0x17d4418498d8342 0x1a64115498f9052 0x264e2fe86a29323))) (q (q (w 0x1a4cac0db0f51 0xe3a36dc6dd0db6 0x12a236ec26904c2 0x1a924cbc2c50cae) (w 0xc6c35249998616 0x267620c86a09337 0x1ac24cfc2b3059d 0x85a4d0c38d0666)) (q (w 0x7644cf497592ea 0x269632882c29347 0x266e4cd831b01c2 0x1b12384c709042d) (w 0x193c35049a78666 0x19342d349a98952 0x1cde39b83f89357 0x1a924d6c32b0455)))))) (q (q (q (q (q (w 0x26c625389af8c9e 0xb424d9c10f0289 0x38416249b58482 0x26560708994936f) (w 0xb924dcc0970149 0x194435949bb821e 0x1b5c36a8006937b 0x1b5e1a889ba8dab)) (q (w 0x15d24ddc5170951 0x6542ba49bf8a2e 0x270e1ae86bc9383 0xb8a4c8c5f11321) (w 0xcf417249c5821e 0x272615382e2938f 0x272e06485050979 0xb8a4e6c5431111))) (q (q (w 0x1a824e7c4cd0cae 0x3740a549d18bea 0x269e34589a693a7 0x2756082853709b9) (w 0x1a924ebc5430af1 0x276e16189d98ca2 0xbba4eec51d0f4d 0xaec33b49df854a)) (q (w 0xcf44c049e18932 0x279607382c293c7 0x32425449e7864a 0x27ae0c1857493d3) (w 0x1a8a4f6c49509b9 0x56a4f7c5fd0646 0xc943d649f18102 0x27d632784c893e7)))) (q (q (q (w 0x26b24fbc18f0ae9 0x90419749ad865a 0x27e62a485748483 0x12fa4fdc51d13d5) (w 0x64c1bd49fd892a 0xd1435949ff863e 0x1a92501c5551403 0x281e1928a058a46)) (q (w 0x4da504c6550b51 0x16f2505c0170026 0x26b2506c4cd0ca6 0xa361ca8391051a) (w 0x2392507c0db0f55 0xa5445f4a118a46 0x1aba14ac391072e 0x148c2544a138c22))) (q (q (w 0x5740af892c942b 0xfd423e85de82bb 0x2c0048136942f 0x286e315822a9433) (w 0x136250ec55f09b1 0x137a50fc49b0ab6 0x1a240988a21893a 0xe5c11d82cc9447)) (q (w 0x289e2b086be944b 0x16fa514c68906ba 0x1d943914a2b8b2e 0xad40f082ce8e47) (w 0x1741784a2d843a 0x7141664a2f80b6 0x28ce299858a9463 0x28d630d861d1259))))) (q (q (q (q (w 0xbbc51bc2690401 0x56251cc6751292 0x28bc51b4a3b80a2 0x4bc26f82f105de) (w 0x28f63088a2a946f 0xe5251fc5551171 0x19342de4a41851e 0x291623985929487)) (q (w 0x28dc523c12f12ad 0x11bc2af8590946f 0x292e2fa86a29493 0x552526c3cd0b95) (w 0x12ea527c159005a 0xc041204a518a0a 0xe52120c2d305a2 0xa5c1154a5384c2))) (q (q (w 0xe441cb835706b6 0x7f60fe82ec94ab 0xbb252bc52311d1 0x16aa52cc68306ba) (w 0xbc1664a5b8756 0x1b2c5144a5d805a 0x21e430888729453 0x29862aa82f294bf)) (q (w 0x12fa531c0c90599 0x155445d4a6581f6 0x197c33982d294cf 0x29a634285ca8cbf) (w 0x29ae33e849514c9 0x1a536c2670d79 0x156c26d46e38dc6 0x29c62b084da94df)))) (q (q (q (w 0xbb2539c28f1359 0x270a529c35b14a6 0x221253ac65d0cb6 0x29de082812f14ce) (w 0x26b253cc1ff05e1 0x29ee1cb839506b6 0x80253ec30106cd 0x1af417686270c46)) (q (w 0xd8c1b04a7f8d06 0xd8e111832e86c3 0xb4a540c5230d51 0xbb2541c67b03ba) (w 0x9a41784a8584da 0x7f2134c2b305ae 0x9a453e41fd8d0e 0x26d41694a8785ae))) (q (q (w 0x2a262b088e6936b 0x2a2e00580090271 0x2a360f2833305d5 0x28c2547c6110c7d) (w 0x183c3624a318616 0x9841754a918666 0x2a562cb85c09527 0x2a1e1598a8705a1)) (q (w 0x2a5e1ae868305ad 0x78254cc9910d79 0x2a6e16984bf077a 0x163a523c2d9148d) (w 0x39c50a4a9d8a6e 0x8641118330953f 0x2a8e33786bc9543 0x2a4e1ad8a930729))))))) (q (q (q (q (q (q (w 0x280a552c031097d 0xf341fa4aa78d1a 0x2aae18f87aa9553 0x1b0c35f86271321) (w 0xb8419986be955b 0x1c92557c6510d16 0x25e61da83f912f2 0x2952558c5f50bf6)) (q (w 0xe5a539ca7b14e6 0x1b0a53dc32d052e 0x4e2360c6c10cca 0x1a6a361c2b3056e) (w 0x17b431a469b8be2 0xf9e1d283e68c6b 0x18ba318c5ed0c61 0xea42cd462f8bda))) (q (q (w 0x12861d384a08753 0x80a1e5c3a30795 0x6fc1004203837e 0x166e2f686328403) (w 0x1822305c5eb0c15 0x17ac30646098bd6 0x7860de81e08c1b 0x78a0efc1bd03bd)) (q (w 0x17b44a741e3837a 0x180e2f186028c67 0x7aa477c66911dd 0x6dc0f641eb836e) (w 0x6e60dc82b0836f 0x124a0f6c39b076d 0xe6c1da42b1873e 0xede1ce83d4876b)))) (q (q (q (w 0x72a1eac39d07ad 0x179431041cb836a 0xece1cd83b287af 0x1662249c5e50c3d) (w 0x6d40e645998bce 0x187e3f38958839b 0x271a310c67d14c9 0x89c516494f8246)) (q (w 0x271e3338a3892b3 0x2ac221ec5510879 0x179451a4a2d8bc6 0x28de16c8a36946b) (w 0x234246bc01511ad 0x1b8400348d1836a 0x1b6636c80068dc3 0x85a003c6df000d))) (q (q (w 0x1c1c10b46df8e0a 0x1c1638a81b8842f 0xfe20dcc7170371 0x1cd41fc47078e66) (w 0x1c5e39c83f88e2b 0xfe2399c73b07f1 0x1d1415843f98e7a 0xac63a382b08e6b)) (q (w 0x166239cc7530b31 0x1d8c37e45998ea2 0x1b7e3b186de8dfb 0x1bd2383c7630e0d) (w 0x1d9436c46f58eca 0x85e3b282168db3 0x1ba238ac7650e29 0x1d8437b46e98ec2))))) (q (q (q (q (w 0x1c063b087008def 0x1cb2392c7610e49 0x1d84382472d8ec2 0x1cd63b087348e0b) (w 0x1c5a003c75b000d 0x1d3439347178eb6 0x1cbe3a6872e8e4f 0x1b8239dc74d0e85)) (q (w 0x1d3439946e18e9a 0x1bee38f86fa8e67 0x1bc2375c71f0dd5 0x1c7c38d46f18e3e) (w 0x1c7e431801a8e37 0x6a201c4030035 0xe8c00d43a7874e 0x1cf6430801a8747))) (q (q (w 0x6a1ccc3990035 0xff400d43a5874a 0x1026204801a87fb 0x6a3a1c7f10035) (w 0x213400d474590b2 0x1d3641b801a8e8f 0x6a3a8c86b0035 0x214400d475390ce)) (q (w 0x1d86410801a8eb7 0x6a3b1c85b0035 0x215400d47658f22 0x1fc6405801a8f23) (w 0x6a3b9c7730035 0x64206401b8f62 0x1ec63e8840c8033 0x1032007c00f0819)))) (q (q (q (w 0x1f843d84015802a 0x1c7e3f0871e881b 0x1cf21d4c1c30751 0x1f3c1cc473d8fbe) (w 0x1ce60dd87388733 0x1d0a2ccc1bb0b31 0x1f6c3a247438f8e 0x1d1e3e987468e8b)) (q (w 0x1d423a6c7cd0e99 0x1f943a947518fce 0x1d6e3ea875a8ea7 0x1d8a3b0c7cb0ec1) (w 0x1e1c3b247638fba 0x1e463eb87908ecb 0x1dca3d8c7c90fe1 0x1e9400d476b8ed6))) (q (q (w 0x1dce1cd8a2c8037 0x235a3e8c689146d 0x49c3a647f18012 0x17cc2d8480b8256) (w 0x141433888218d52 0x20de33c84bb097e 0x213615582a912e9 0xb4c4da802f03c1)) (q (w 0x4ac09383a290a3 0xcf409182e090ab 0x216e545815690b3 0x21862ae85630029) (w 0xb42431c35111c5 0x19bc34c89b5065e 0x21ae15382c290cf 0x235e0ea82b705a5)))))) (q (q (q (q (q (w 0xdd2516c361126d 0xc641bd4a37868a 0x3cc07c87429473 0x154c2a6873294cb) (w 0x206c30888149563 0x2ad615388589567 0xb4a55bc28506f1 0x19744334ab983a6)) (q (w 0xc6c18f87a890cf 0x25240fa83a69577 0x158c237858a957b 0x23e424c83a2957f) (w 0x49c3a14ac18976 0xc7c45a4ac38256 0x4ac09387b0958b 0x2b2601c82ce958f))) (q (q (w 0xeca4acc959056a 0x19343504acb8e42 0x122c4b94acd8b52 0x7142d54973891a) (w 0x129c0648653059a 0x25641684acf895e 0x42436d4959856a 0x2b4e199838c95a3)) (q (w 0xfe24a3c53b128d 0x137a56ac45908ba 0x14f42ba4ad78cda 0xd4408788de95b3) (w 0x2b76156897495b7 0x2b7e2f185e50c7d 0x2b8608780db0289 0xb82571c419095d)))) (q (q (q (w 0x2b9e0848ae5855e 0x2b62574c43f07f1 0x41c0a24aeb8a0e 0x195c1704aed819e) (w 0x2bc62cf865895df 0x782003c0070ddd 0x109c045423b8476 0xd442a486b4884f)) (q (w 0x3d407e83988ddf 0x2bd61ed83f495e7 0x12f257bc3d91195 0x32c3704af981fa) (w 0x2bf630885bc95f7 0x22bc00780150ea1 0x2c0622e857a95ff 0x1f62581c34b0d65))) (q (q (w 0x6d60da81bb0b52 0x1eea0ddc11315a1 0x43c1704ad187ba 0x2c1e2fa85a6960b) (w 0x2c261cd83a110ae 0x1a8a585c5150af5 0x292a586c5e30bd2 0x1c641944b0f8d1a)) (q (w 0xe341ae86ce8e33 0x14545664b11872e 0xd743624b138bea 0x2c5e2f486a0962b) (w 0xc5458cc6910d49 0x2c7634086c49637 0x1ac2479c67d11e5 0x129a58fc25104a6))))) (q (q (q (q (w 0x1ad2590c39f0736 0x1cfa591c25104a6 0x2c96233873f8e0e 0x1362593c8a910ca) (w 0x1ca2594c68507ba 0xe6c01383b30dc6 0xe3c1968aac9657 0x1702596c6c906ba)) (q (w 0x93c1724b2f8caa 0x178c58b4b3184a2 0x2cce11886a8962f 0x2cd62ff83ad1305) (w 0x3ba59bc30f1631 0x12c2e04007800e 0x94c1278a2a81df 0x2cee2cb85a89673))) (q (q (w 0x12a425783ad12e5 0x10fc2de4b3d9642 0x1240774b3f8872 0x2d06087814881df) (w 0x169a5a1c4110765 0x106c2d74b458b2e 0x17943574b47882e 0x1a543594b498bd2)) (q (w 0x12945954b4b8672 0x2d3e2cb80ee969b 0x15142bc84370d5d 0x180411886a296a3) (w 0x2d5619c837496a7 0x1a742d0c5a10cb1 0x2d664d586a296af 0xdd25adc03d0745)))) (q (q (q (w 0x2d4a5aec30f066e 0x12a25a9c60112f6 0x1d1205bc0cf016e 0x2d7e0078019002a) (w 0x2422599c2331665 0x15241794b61892a 0x2d9634482d696c7 0x2d6a5b3c53705e5)) (q (w 0x14dc26d4b5b837a 0x260a5b5c10516d3 0x2da25b6c411082a 0xd041bc4b69879a) (w 0x178c2f385a696df 0x2dce34a86b096e3 0x2dd625f84250a61 0x22f25bbc0190749))) (q (q (w 0x180a45ec411082a 0x124a5bcc7330eae 0xc744ba4b7b8ebe 0x2d561878b5492eb) (w 0x2ab25bec34306f1 0x1a0c1ae8b2d052e 0x543ad4b2d8d92 0x2dfe4428019001e)) (q (w 0xadc07a89b51535 0x137a54dc8f30cfa 0x2e0634483df0266 0x129a5c1c3b907e9) (w 0x22fc5564b858916 0x22fc54c4b878d92 0x2e263648297051e 0x2ca25c5c5ff0d41)))))))) (q (q (q (q (q (q (q (w 0xf3426d4b29892a 0x22bc00c8afe971b 0x2e3e28a857495ff 0x15d222fc45f0af5) (w 0xa3c1154b918a3a 0x1aec4574b93852e 0x6f41674b958be2 0x17b45ca4b978382)) (q (w 0x2e6633782d2972b 0x260e28a85f51305 0x2dda5cdc0fd0035 0x1d4a5bbc3d907be) (w 0x2e764558019002a 0xe925cfcad50af5 0x12544794ba181ea 0x2e9634786a09747))) (q (q (w 0x2e6a5d3c31d06f5 0x17bc1d44b9b81ea 0x2ea607a84be8753 0xb642698957138d) (w 0x2b2656482d0938f 0xfd25d5c2710c61 0x4cc26d4bad809e 0x12741d34baf87be)) (q (w 0x2ece37d81ca9763 0x28525b7c27916dd 0x2ce41bc4bb581b6 0x2ee619e82e0976f) (w 0x2cfc2bc4bbb821e 0x2ef602683b6967f 0x180c1da87270ead 0x10442ff85a6977f)))) (q (q (q (w 0xcec0f382de9783 0x2f160f482e29787 0x1c2c38486e10376 0x10dc21985bc978f) (w 0x29a59fcb3f1793 0x15e2053c0a90056 0x7bc1764bcb8a8e 0x2f3e2b284d8979b)) (q (w 0x12ba5e8c2370395 0x1a8a5e9c3b101be 0xffc2974bd58636 0x414175452f8a6a) (w 0x2f5e23485908a6b 0x25a5ecc6111215 0xf9a5edc45300aa 0x3dc0ad4bdd889a))) (q (q (w 0xcb45124bdf80ee 0x29e2512c6cb117e 0x17d45ac4a798d0e 0x19fc3118b8897c3) (w 0x1a9e2ff86a68c47 0x2f824b2c30b12c9 0x4bc26e4b898636 0x2f962a489fa97c7)) (q (w 0x137a5f3c07102b5 0x2fae0978be99292 0x190a2e3c5c70c61 0x1b41d34bed88c6) (w 0xd142a4893c97df 0x29ec45f839097e3 0x2fd6096815897e7 0x22ea5fbc5431175))))) (q (q (q (q (w 0x13c0ad4bf98246 0xe2c1664bfb82aa 0x2ff6018803d02b6 0x2ffe36a87210769) (w 0xb4c600c9b503c1 0x30162a185729807 0x275a603c67d05a1 0x9c454249d7831e)) (q (w 0x2a1624a84de84e3 0x302607e80f50e85 0x802605c4510c61 0x6242ba4c0d80b2) (w 0x304630b86ae981f 0x12e221ec43d0885 0x9c44c84443892a 0x304e1b086c10d7e))) (q (q (w 0x299a60ac3bd0971 0x9841004c178222 0x15d260cc2eb04c3 0xdea60dc5090a72) (w 0x2b7260ec31d1666 0xb941708ae703ce 0x307e23e859095bb 0x308627384ed0951)) (q (w 0x12f2611c1170999 0x15ea612c4b90076 0x14545904c27832a 0xb4415b8b5a9853) (w 0x3640a24c2b859a 0x30be0d08144985b 0x30c606d8517095d 0x27aa619c6270d81)))) (q (q (q (w 0x13fc2c74c358a86 0xe6c2d34c3789f2 0xe744754c398742 0x17d461c48eb873e) (w 0x41419e84c29877 0x30fe0ea82cc987b 0x31062af84690b19 0x310e1cf839d0999)) (q (w 0x1894622c5630d81 0x31261de84be988f 0x137a46bc67b11ad 0x1a3432c4c4b8d0a) (w 0x20de1de8836989b 0x2422627c08102ad 0x30ec43249098d0a 0x31462ee87ee9877))) (q (q (w 0x364629c32510d5 0x315e19982e098ab 0x12546244c59821e 0xc941614c5b8cf2) (w 0x137422684de98bb 0x31861538b0498bf 0x318e25e8425097d 0xdd25bacb750979)) (q (w 0x183c2de4c658636 0x31a61a88c6098cf 0x1372635c52b0975 0x136a636c4d900b6) (w 0x63c1bc43e387c6 0x16426f4c6f867a 0x1aec5d586be98e3 0x31ce06482c29757)))))) (q (q (q (q (q (w 0x312263ac3190585 0x13e425e4c498cf2 0x19b463645018a02 0x64c1ba4c778cca) (w 0x31ee29b88b898f3 0x245263ec561183d 0x32061a88c7f8c22 0xcf4641c18706e9)) (q (w 0x321e1de84ba990b 0x12740634c8981f6 0x31e09480f1056e 0x1fba1f1c12d07c5) (w 0x12646244c8b8bb6 0x322c61d8856991b 0x64c4d94c3b98a2 0x322e19f837298a3))) (q (q (w 0x323e2ae86970a05 0x324622384490d81 0x3132649c497191d 0xb82626c3a1073e) (w 0xc744c94c9586a2 0x325e29b8c0e9327 0x214264cc49d1211 0xa9c47a48518102)) (q (w 0x32760cd83749937 0xdd264fc5430ae9 0x4145dc4ca1831e 0x24d607d89349773) (w 0x1372221c3bd0885 0x3cc6464ca38936 0x329e0368158994b 0x1a2417a4ca98256)))) (q (q (q (w 0x32b612c83d69957 0x25ae1cf839d12d5 0xbba657c35d05d5 0x7dc1784cb18cea) (w 0x3ec33e82d29967 0x1440298bea996b 0xffc2b54beb8d12 0x32e6142837a996f)) (q (w 0x163265dc68913d9 0x19ec1694cbd8a6e 0xb4a660c2b3197f 0x330e33d81d501e2) (w 0x55a662c08102b1 0x158435d485190a2 0xe841ce8afc998f 0x77e12181de95fb))) (q (q (w 0xfd2664c1d51981 0x23841714ccb80e6 0x3c407b8746999b 0x13741f28bb0999f) (w 0x247a5d8c68509b6 0x1a1c176491f8512 0x334e24484cc99a3 0x335601d84b70795)) (q (w 0x335e20d84e707f1 0x24b25b0c68516c1 0x7aa66cc349069e 0x336e2de85c104b2) (w 0x337606a80e90dc5 0x1d9266fc5151361 0x1e7c00780150032 0x126407a86e499c3))))) (q (q (q (q (w 0x11a423980148dcb 0x339647082e099c7 0x3c5ce4ce7822e 0x5f46164b9d9156) (w 0x943718cd699d3 0xb0435282c30d46 0x213642682c299d7 0x2f3a221c6790885)) (q (w 0x25725e7c6810936 0x1a92676c68d064a 0x4bc26d4cef8646 0x181e30385b099e3) (w 0x1aa2488c52b1221 0x33ce19182c1046e 0x494171804d0999 0x15541a2895299eb))) (q (q (w 0x33de07b8a8292a7 0x2f3267cc23d041d 0x4bc26f4bcd86b6 0x33f628288e899f7) (w 0x2ae633e80fd1571 0x512497c133125d 0x6041ba4cff8302 0x15846784d01863e)) (q (w 0x1f8c2fa81b49a07 0x1f142ed85dd0fb2 0x7d409582f0836b 0x1f661ad89408f8b) (w 0x132a3f1c11112a5 0x2fac0ac490d921a 0x254e33a82d29283 0x284a158c7170561)))) (q (q (q (w 0x15043574d058a6e 0x14544724d078d1a 0x342e07d89f09a13 0x126454d4d0d8352) (w 0x26b445f8a409537 0x2542520cbf314f6 0xef42604a7b86ba 0x62464f4bf38cf2)) (q (w 0x34460c485789a1f 0x2c02689c0c913e1 0xc2c1c74d158a26 0x346604081529a2f) (w 0x263268dc4470b25 0x115c2bc498d8a82 0x15842c74d1d8a6e 0x348603a815a9a3f))) (q (q (w 0x137264cc1291931 0x12544784cb19962 0x349634586be9a47 0x1ce22ccc3a10b31) (w 0x109466a43a18742 0x333e07d8cce8e73 0x2afa49ac67d1269 0x19e460a4abf8d8e)) (q (w 0x2be633e8af899ab 0x335a497c689125d 0x5c54d4cd78bc6 0x2cd628f8b349537) (w 0x2b025b7c18b16dd 0x104c5c54ac181f6 0x2ff601d8bfc9717 0x2d4a520c6c91481))))))) (q (q (q (q (q (q (w 0xa045d34b53845e 0x304e3418c12974f 0x2db2661c2b71985 0x147c45e4b6d8826) (w 0x288605d8a20917b 0x1a2426f89571579 0x144c1fc49579446 0x35c57d45078a0e)) (q (w 0x3941944513836a 0x724162432981d2 0x2ffe0da8bfe95f7 0xb840f382f7178d) (w 0x16fa693c1b505c6 0x25fe129825112fe 0x2d7a694c117028d 0x1140f54b5f9136))) (q (q (w 0x34b608584ca9a57 0x34be09681290ea1 0x40a698c6cd1129 0x169a081c0110012) (w 0x3f45d04d338bee 0xb8a69ac4bd1743 0x129a157c11d055e 0x25d269bc51f133a)) (q (w 0x12a425386a5004e 0x1bb40754975836a 0x2f9a69cc1b50daa 0x3c40aa4be781ee) (w 0x22fc6194d3b8252 0x32d2619c32d135a 0x300607d867d1802 0x23ca69ec1a902b5)))) (q (q (q (w 0x22269fcab90cea 0x9b41074d418856 0xe8c29884c09a87 0x27326a2c3fd0812) (w 0x194c26549cd8a92 0x35262fa8b3a9a8f 0x83a6a5c9cd0ae9 0x25ec5254d4d83e2)) (q (w 0x17d42d7497b8bea 0x23a444a8c331126 0xe2c1d58b7509e6 0x222c28281c50616) (w 0x2b0465a82d1097e 0x4415b84991986 0x1f5c44880fb0cfa 0x222a619cd3f1a16))) (q (q (w 0x754449888d1a92 0x83c313862b038a 0x26b41bf838704ea 0x16b213ac7d71122) (w 0x223444985970bea 0x12fc1d585d50bba 0xb344458675038a 0x19f413a8c3f05a2)) (q (w 0x55c02c80551a16 0x30cc3c880fb00d6 0x28fc44a42759a7e 0x209c096887d04ea) (w 0x3ec03581570256 0x9d669f8c330f22 0x16b61c3820902b5 0x1ac48f8d4d0455))))) (q (q (q (q (w 0xadc5ba8d450816 0xcb419581c10cea 0x3ec33e82cd05a6 0xe9c6a246279a7e) (w 0x30ce2fa8acc8c57 0x21fa661cc9f110e 0x9d4661ccc3193e 0x177447c8505038a)) (q (w 0x4b45fd817b03aa 0x12fc1d1806b02ae 0x34fc16882b70cea 0x19f407d8627037a) (w 0x14dc35f89cc9a8b 0x1ed26a6c66d0cce 0x35342658d4f8a3a 0x330c28288f9090e))) (q (q (w 0x71413a812d0bba 0xe2c1bf817b03aa 0x8340ab810502b6 0x23e607d86271a8a) (w 0x141409485dd1985 0x5ec47c8ac10c56 0x754106815b02ae 0x9d431381bd038a)) (q (w 0x83607d867d1a7e 0x9d60c1818d0ed1 0x19fc2e585ed1435 0x3c00c876a8c4f) (w 0x163a315c77f002a 0x49469c48f99a36 0x190250dc117023a 0x3042661c24f04b2)))) (q (q (q (w 0x7dc52c4c118c9e 0x34fe18e86a49a37 0x14e027805309b5 0x351634283dd143d) (w 0x1aba665c3bf1995 0x24326a6c6930a96 0x132a6a8c1110aaa 0x1ac26a9c1110a9a)) (q (w 0x1cc41ea4d5591ba 0x11c06f86e31aaf 0x6d45768149028a 0x37c1d784aa9ab3) (w 0xf5439587150db2 0x5cc1728ae7009a 0x22ec2a68c231ab2 0xebe0da81110912))) (q (q (w 0x6d42a585511259 0x231e15488c69ab3 0x356e08881870291 0x28d20aec1b502b9) (w 0x6d436a4a35836a 0x1b660da86d88dab 0x1b8a4b9c1b512e5 0x6d436d46e3836a)) (q (w 0x1b860da86e08db7 0x1c32385c1b50e15 0x6d4384470d836a 0x1b7e0da86de8e13) (w 0x2cf210bc1b5042d 0x6d44964b3d836a 0x2d360da8b4c925b 0x2caa003c1b5000d)))))) (q (q (q (q (q (w 0x6d40dd4b2b836a 0x2f1e0da8bc68377 0x336256ec1b515b9 0x6d44264cd9836a) (w 0x33ae0da8cea909b 0x15a20dac1b519b9 0xd146414cdd89e6 0x1b8438181b69abb)) (q (w 0x35861a28b629abf 0x7326b1c6e10e15 0x9fc4964d658de6 0x359e2bc88cf164a) (w 0xfe26b4c34505e5 0x1b543734d6b836a 0x1c040f54d6d80ce 0x543c841eb8e12))) (q (q (w 0x35be4488019001e 0x2e426b8c6e307f1 0xd3c4c04d738336 0x4c426e4d7583ce) (w 0x1e626bbc49d0d12 0x198c2f985f50b62 0x3643d94d798ce6 0x4bc1774d7b81c2)) (q (w 0x32ea6bec6750cce 0x1d242934cbb825e 0x944684d7f8e0e 0x2072468c2c10586) (w 0x1a94328868d0586 0x245412c89809b03 0x147c2868cd9125a 0x18f26c1c3230626)))) (q (q (q (w 0x361630b86af086a 0x454010822f1099 0x361e0a2814b058e 0x1cda6c4c0af1a71) (w 0x124a6c5c53f0a72 0x7bc4c24d8d84a6 0x276a4c2c2eb145a 0x1b126c7c52301ce)) (q (w 0x92c0444d9186c2 0x365618c89e49b27 0x3c57f86811729 0x32ce3438cb29b2f) (w 0x12ea6ccc51513ed 0xfd26cdc3bf01f2 0x36761df84bb005a 0x367e33e80fd0981))) (q (q (w 0x3686153811705c1 0x368e2aa81110995 0x1ffa6d2c1f70b95 0xa6c3ff4da78baa) (w 0x14542544da99156 0x22bc4e682f29b57 0x36b6262833306ba 0xccc6d688e3105d)) (q (w 0x36be19287be9b5b 0x1efa103c2070ffd 0x2fc38f4db19422 0x17c456482d10cee) (w 0x1cb41ea4db38bde 0x74c3ff4db58e6e 0x36e607b8db7859a 0x21da6ddc12f05e1))))) (q (q (q (q (w 0x36c606480fb1b62 0x102c20385691729 0x56c10481e09b7b 0x36e410f8db1059a) (w 0x1c7a104c38306fa 0x2fec0aa82d10186 0x36e4104867b1b62 0x1ffa061c38306fa)) (q (w 0x1c7c096815900d6 0x36e40618b7f1a76 0xe0c20584070802 0x130c41740c386fa) (w 0x564082812b0413 0xe0c19987ff00d6 0xb0a6dcc0c31032 0x4140aa80c91b5e))) (q (q (w 0x33126dfc2a705c2 0xccc6df882f024e 0x1c7c06188190706 0x2ec0ad4db99b72) (w 0x36e43ff4dbf82b2 0x49c095871e9b73 0x3e453388769b83 0x22143ff807502b6)) (q (w 0x4141ae812f115e 0x370e1c18db9149e 0xe0c527810518ad 0x30c40c82a71b72) (w 0x15ea061cdc3105e 0x118c2bd4c57831a 0x370e06481449b73 0x82c31582cd030a)))) (q (q (q (w 0x318440c87ff0532 0x20bc087837d0666 0x102c0618ce106ba 0x36a2061c401080e) (w 0x369c451833318fe 0x28d2061c0c3115e 0x1ac4179820b8a9e 0x371628b857a9b53)) (q (w 0x101c6b787bf0332 0x371e43b840b0802 0x1c7a6e4c0e1028d 0x372e6df8159025a) (w 0x154420a873f08c9 0x24343208d4d0a82 0x217c2f08611151e 0x2e365c685c28e7f))) (q (q (w 0x14dc4428bf9105d 0x1af436086810d06 0xe426e6c5ed0be2 0x17f449649999332) (w 0x3746079871e9b9f 0x374e0ad80f91b95 0x30361768c0d05dd 0x375603b80f91a79)) (q (w 0x333426785bb0c7d 0x1b7c1a38da09baf 0x1a0c3908885105e 0x373435e8b430d02) (w 0x185423188910d96 0x18fc32181c9038e 0x17842fa85a90b4e 0x37362f885ed0b2e))))))))) (q (q (q (q (q (q (q (q (w 0x1b2c0d483310721 0x17d432184631122 0x87c13b8dcd0f3e 0x101c14c862b0452) (w 0xa6c45584010816 0x373615e80c30ffe 0x9dc3658bed1add 0x102c20382990c56)) (q (w 0xa6c45585f50802 0x118c6e34dd98ffe 0x101c2008d6f041a 0x16b465a4dc78816) (w 0x48c45d887701f6 0x20bc6e381a90722 0x1a043418537110a 0x376435e86c10cd2))) (q (q (w 0x102c20382990c56 0x1ffc14d88ab0802 0x20642f885ed0186 0x45c6eb45ad9b9a) (w 0x1a0c29b8885105e 0x1af43608ce10d02 0x9dc2fa8dd90b5a 0x22ac20584070802)) (q (w 0x17b406187ff0536 0x176c44d40c38be2 0x30e06187ff0b5b 0x56a315c19f0af5) (w 0x17d42d64dc781f2 0x1a2433b45ad951e 0xacc2f785f1092a 0x34341064dcd8cfa)))) (q (q (q (w 0x30c2d688ae9a1b 0x9dc3ff829b1156 0x16b628a88768187 0x355a6ebc1ab0b25) (w 0x369c4514d578dc6 0x195c61140c38186 0x4742654dd985c6 0x3c407b871e9bb7)) (q (w 0x377e1858a569bbb 0xa8251dc0591475 0x89410f85d10baa 0x3cc0ab4de18186) (w 0x4bc0ac4de38252 0xec05e83a49bcb 0x37a60c3896e9bcf 0x35c26f5c2b31801))) (q (q (w 0x63c4224ded886a 0x37c64de82de9bdf 0x2bbe08b8aef1845 0x20626f9c31b06e5) (w 0x252426e4df58636 0x17b43438da49bef 0x3e46e84da58bde 0x2f245e1892c9ba3)) (q (w 0x193434984150472 0x2a3c3208b730ca2 0x217c2f0861111aa 0xcfc6f088a304ee) (w 0x1cfa547c0c3108a 0x1ad432685bd098e 0xa74455861111aa 0x378445182770efe))))) (q (q (q (q (w 0x228c13b873e9bf3 0x4140a2473f9bc2 0x37f618f87be9bf7 0x20ba260ca5b0981) (w 0x37fe3418a5b867a 0x380609681290e3d 0x17b42f885610d89 0x381615982ec9c07)) (q (w 0x16a2703caa71089 0x1c7a704c2350472 0x331a705c06b1a76 0x331e2f685f10d02) (w 0x383618683170e19 0xbb21b3c36705d9 0x14544cd4e0f8cc6 0x32ec29b8a009337))) (q (q (w 0xedc37187309403 0x384618e892c8e63 0x1efa709c1a106f1 0x9dc1bc4e158336) (w 0xdea70bc0c3108a 0xacc40c8e198636 0x211413b868305da 0x30c6f78e170666)) (q (w 0x37bc70b884514b6 0x1bdc3844a5b8186 0x14343504def8396 0x1c545a18e178d1e) (w 0x2f2423287410e46 0x169c32180290822 0x9dc42f85e10b52 0x17d46f088a30b2e)))) (q (q (q (w 0xa8404c85db1136 0x87c32488ab0546 0x119652d80c3044a 0x17c41998dff0d79) (w 0x44445d47238bda 0x9dc6fe83728e83 0x119406188450e46 0x196c33482ce88cb)) (q (w 0x1dfc14e87fe94b7 0xde4547818b1156 0x22bc19f82771916 0xa76061884508ca) (w 0x30c42282b31be9 0x8941a2837306ce 0x30c42282770452 0x20bc3448465115e))) (q (q (w 0x37e4442429d853a 0xa8c04c82a1053a 0x22bc061821f044a 0x17743ff42a188ca) (w 0x1cfc29a882e86cf 0xa8404c8333067e 0x87c1b388ab0546 0x22bc0618845044a)) (q (w 0x30e14e888508ca 0x35a214ec05d18e1 0x1c343af42a18a6e 0x30e10380c288cb) (w 0x24b2103c1c50581 0x1a3435145358c2a 0x2a3e2848a348e7f 0x2f9c38f80691b95)))))) (q (q (q (q (q (w 0x31fa5a1c1a51a76 0x14743df4be78666 0x322e347892c98e3 0x24b26e5c3450d69) (w 0x1c7a2fcc5f90bee 0x37860ac8a4f17d6 0x29426fac06902b1 0x1a0c4e14a518756)) (q (w 0x2f1a4e1c5ed0be2 0x22aa6fcc0dd019a 0x7142d8436786ce 0x16ac5e885a69bff) (w 0xc2c63888e897a3 0x386e15482c098e3 0x15162a2861b0d5d 0x357270ecb4f0dc1))) (q (q (w 0x1be40e54e1f8636 0x388e2868b849c43 0x1632712c6df0ea9 0x1a047014e2788fe) (w 0x1a3c27386a09c53 0x22ec09e88e49c57 0x38be0c48b8e9c5b 0x15d42bc850915a9)) (q (w 0x42c08a86e29c63 0x206433e86769c67 0x322e3488c8a9c6b 0x38de34883130d45) (w 0x1a71cc2311259 0xc7c0238491003e 0x133c26581450636 0x356c088837b1c77)))) (q (q (q (w 0x1e7c3a0885f030e 0x124400f86da9c7b 0x133c2658145008e 0x356c5ae81110e12) (w 0xa043cf885f0bc2 0x38f41b7836704f6 0x44471d83749c7b 0x38f43a081871ab6)) (q (w 0x270a71dc79f10be 0x2f6445789c38d96 0x22443ff85d51146 0x38ee71d884506ce) (w 0xd9c50985d51145 0x38fe3278e3d8ffe 0x18fc11880291a4d 0x17d45258b070b52))) (q (q (w 0x228c2ed85bb1136 0x124471f88af0c4e 0x7941e6864f0ca6 0x333426784cb11c2) (w 0x87c71d882f022e 0x17bc2f082290fc2 0x1e7c1b387ff10be 0x22bc3468e3c8c4f)) (q (w 0x224434483331c06 0xdd2693c627110a 0x28a442281871bfa 0x1e7c2f882f3115e) (w 0x349c31388851122 0x349c45c882e9a4f 0x22441998e29115e 0x38d2701c627110a))))) (q (q (q (q (w 0x41417082a5054e 0x17bc2f8849513da 0x245c33d85b09c6b 0xa041b94e3b9136) (w 0x1b2c1b24e3d863a 0xbcc4578cc71c52 0x22144488229044a 0x189e7018d270c4e)) (q (w 0x369c45186111aa1 0x1efa693c3670f3e 0x1e7c0c48da79722 0x1a0c6de46278c4e) (w 0x6846324dbd915e 0x38fe28e89c09c07 0xdbc6bf84130c81 0x1e7c42f85e10326))) (q (q (w 0x106c31e436f86ce 0xa046ac8e418826 0xd0c19c836f06f6 0xd9c42f85e10d5a) (w 0xdbe313854b0aa2 0x1efa6acc555115d 0x61c3cf4e4382fa 0x391e13d892c9c8b)) (q (w 0x3762724c549115d 0x376608b8047008a 0x2212725c5430c4d 0x36944514e4d8a86) (w 0x334c37183cd07a6 0x217c09e80cf01be 0xfe26d2c7ff0f3e 0x10e42fa8b351c56)))) (q (q (q (w 0x36946648cd31136 0x217c2f080c9027a 0xd9c3cf86270ffe 0x334c50a87be99a7) (w 0x1b8a669c8850912 0xeac71d4da5809a 0x139c7158b850bea 0x17bc2f58229044a)) (q (w 0x17ae1b386270ffe 0x2e163cf80db0f7d 0xfe4375818500cd 0x147c6ec80230dd7) (w 0x2e1448988e51a52 0x334c4178c230872 0x1224313885f0bc2 0x244e3cf88850bd6))) (q (q (w 0x2e14669c1110289 0x20643cf88851226 0x2e160e2897a9227 0x3324169830b1136) (w 0xd9c3ff82b3127e 0x393e10b86fe9c77 0xdd2721ce430f3d 0xc7c0fa82eb0666)) (q (w 0x5143df871f020a 0x38ec55c80c901ea 0x19f43ff879f0566 0x2b9c18f80069ca3) (w 0x7c6ec833d06ea 0x20bc08b81450292 0x390c3cf885f1ca2 0x334a728c81910ee))))))) (q (q (q (q (q (q (w 0x19f43cf8e3b0192 0xc2c52589169c77 0xccc16882d311ba 0x1b2c5ca86c10cd2) (w 0x5140648d27115e 0x211471d882f022e 0x21dc33e8e431ca2 0x8942f688191226)) (q (w 0x189c29b87ff0452 0xd9c3cf88851122 0x2e564e18d589227 0x211444288910c4e) (w 0x104c31e4d279c8a 0x33626acc5fb0d42 0x152c3568d5913de 0x217c2f0868d0aa2))) (q (q (w 0x1e7c6d083670c4e 0x22bc36586c099b3 0x20bc6d0833319b2 0x17b472288451a4e) (w 0x221444886270a6e 0x23a2693c9130f3e 0x1a0c362436f86de 0x3841b788af1c77)) (q (w 0xdd413d8d870666 0x17b42f8831b06f6 0x189c29b885f0bc2 0x244c1b3879f110a) (w 0x2e54422436f9a4e 0x2214448862706de 0xc6c103820e86df 0x18436086cb108a)))) (q (q (q (w 0x52419988af03ca 0x45c6d08cd905c6 0x349c1b7882f054e 0x30c2f688851226) (w 0x189c29b87ff0f3e 0x377c3df42079122 0x38d434288a286df 0x148c3df491398fe)) (q (w 0x19ec44d85f50d42 0x24bc43b836f1b66 0xd9c1598dcd0d12 0x1efa1b7c7ff0d1a) (w 0x2e56417879f15c2 0x2e5443b83511225 0x189c29b836f105e 0xdbe721820706ce))) (q (q (w 0x10d421f85f50c79 0x1d3c33d85591136 0xc2c13d870d1b66 0xde471e8b5d0bd6) (w 0x3734497887706ea 0x189c3ff85e10566 0x1a0472184c506ce 0x1b2c4228e290666)) (q (w 0xdbc4578207198e 0x38a436583651122 0x8941b788af198e 0xdbe10388910452) (w 0x1efa2acce4f036d 0x1a341b78819140e 0xd2c6ac892c8bd7 0x217c2f086ad06a6))))) (q (q (q (q (w 0x153c2ab868d06ce 0x2ca445146ad8c4e 0x189c29b86ad18fe 0x17ac4f7887706ce) (w 0x206410383670d1a 0xc6c64145eb86de 0x38a43658333108a 0x20642f588af198e)) (q (w 0x1e7c448820706de 0xdbe2a48626840f 0x392c10345eb840e 0x245c58988768d5b) (w 0xb44166867d038a 0x2c140a282a50192 0x6241ae882f021e 0x1b1436983810666))) (q (q (w 0x1ab444286810d76 0x17b42f885eb115e 0x1ffc31b8229044a 0x81c2b786270a6e) (w 0x1c2a1b3c3670f3e 0x39321c0c3430672 0xdbc45786c50d02 0x14dc2f685f10666)) (q (w 0x2c521b7c2070c4e 0x1ab62f685f10d06 0x22bc3568c61105d 0xdbc70188450bd6) (w 0x1e7c10383671032 0x552103c6270a6e 0xd9e1038ca91bba 0x34da1b7ca4311a9)))) (q (q (q (w 0x28fc41745eb8912 0x5645278e0a8c4f 0x81c70388850ffe 0x1c7c69087fe8e9f) (w 0x4b4094879f9bba 0x81c70388850e9e 0x5ec6fe8a368e9f 0xd9a3a7c8450e9e)) (q (w 0x29821b3c2070352 0x33dc44d48d58666 0xc2c6e088ab1496 0xe541c683670d9a) (w 0x6a434680c311aa 0x37821b3c2b3040e 0xd9c442812f1a76 0x81a1b3c2070352))) (q (q (w 0xd9c31349139b62 0x14c38f49178e9e 0x2c561038159149e 0x31ec58a812d0f3d) (w 0x20bc48b88851a76 0x81c3a781a906ce 0x1efc6c7887686cf 0x1e7e10380f30e9f)) (q (w 0x28043a749178e3e 0x1a341038e07110a 0x22441b388190636 0x6d46bf474f908a) (w 0x139c66b804902d2 0xb843588375087e 0xcfc4c4891b10d6 0x106c3a7882f054e)))))) (q (q (q (q (q (w 0x1a3418d86a311d2 0x206442f85e1108a 0x245a0b4c89106ce 0xbac52781551476) (w 0xcc41c6474f840e 0x30c114821f11aa 0x235610383670352 0x2fac38f8daf0f3d)) (q (w 0x4bc0ac8a4f02aa 0x81c0d488d5110a 0x32523cfc3671032 0xfbc0a94917820a) (w 0x21ac28280c90b1a 0x81c26d81a90d4a 0x221463d89171b5e 0x1e7c41782a711aa))) (q (q (w 0xd9c40c81690d1a 0x2ae443b41699122 0xacc1038a771b82 0xfbe627820686cf) (w 0x37040e9832f0599 0x8a410f87ff07de 0x1efa10fc913040e 0x87c3cfc82f158a)) (q (w 0x1ae42c7421f908a 0xb2425085330cee 0x17c407880fb0596 0x81c2f7840b0802) (w 0x22ec2998a9c8593 0x128620584010946 0x14142f7c8dd0d49 0x1f8425088771582)))) (q (q (q (w 0xe5c18583950666 0x2a2c10381a90186 0x48c1648bfb02aa 0x1b2c4178395072e) (w 0x30c10f81a91386 0x5a44578891040e 0xccc471421f898a 0x1286241864a8593)) (q (w 0x1dfa35cc18b06e9 0xa146e08bdb014e 0x160c2bf88ab0e9e 0xccc39186c50d8e) (w 0x1efc0c0837506f6 0x17b42f886830636 0x211410380c3044a 0x2ad441740a79032))) (q (q (w 0x22bc4488845014e 0x29e10f881902d2 0x1b2c41782c90729 0x206405381a91386) (w 0x224410380c3043e 0x1dfa053c169115e 0x2c540bd81a7156e 0x81c2b0812f1aee)) (q (w 0x1b2c42286c71156 0x1e7c6638e290666 0x221466386cb108a 0x22440b488af014e) (w 0xbcc6388ad2814f 0x29a0b4c0a70186 0x2cfc6b3421f97e2 0x63c4a3864d1646))))) (q (q (q (q (w 0x17841a28a0312e2 0x29c2a08b4b10be 0xd9c65988a3043e 0x189c3ff88af0566) (w 0x5ec5c7421f915e 0x21dc053854102d2 0x1ffc10f8845041a 0x29c457856f040e)) (q (w 0x87e32685be82d3 0x24b2164c6111426 0x35844574367886e 0x37043a7457f814e) (w 0x141428a88771b36 0x30c1c6830b11d2 0x369a2f0c207014e 0x29c45785e102f6))) (q (q (w 0x29c431882f0a82 0x21140b48819115e 0x15fc4228dad0afe 0x5a605381691032) (w 0x13146de85dd0da5 0x29c2b781690d56 0x15a4356457f8ffe 0x15bc20584070afe)) (q (w 0x5a60b480a7098a 0x150c09188e110b1 0x117e28c845e8aff 0x20bc053857f1089) (w 0x48c5fb45e182d2 0x17843ff820d10ee 0x29c2b782071032 0x33322f0c169105e)))) (q (q (q (w 0x20410746278246 0x81c061862703ca 0xa9c16081c50ffe 0x36bc2f08169105e) (w 0x9742df41698bc2 0x150c0b445e184aa 0x63c0534169814e 0xb5c199862786ea)) (q (w 0x22143448207025e 0x3e40ab472382d2 0x1e7e03a81568e9f 0x7d4161871f0192) (w 0xbbc17582a50576 0x81c09787ff0fc3 0x20640b488850d12 0x189c42283330e46))) (q (q (w 0xcf43134723908a 0x189e4228723105e 0x1c8e05381990f7d 0x15d428289350b59) (w 0x1c8e05382070e46 0x22143918b430efd 0x1c8e313820702d2 0x1f822d6c5ad0ae9)) (q (w 0x2214199812f0d12 0x206410387ff02d2 0x3241f747e18e46 0x79403a820e87df) (w 0x4b409482e30e3e 0xfbc10380c3020a 0xa9c43582c1038a 0x5a444287e1105e)))))))) (q (q (q (q (q (q (q (w 0xfbe39188190ffe 0x137c44d83cd1529 0x59406347e18bb6 0x55c03680770e3e) (w 0x217e103840b0452 0x21dc3df8199137d 0x2d0c3bf885f01f6 0x1efa431c207014e)) (q (w 0x2246053817b137e 0x218e0b488631109 0x7940fb87e11145 0x1a2410382eb1afa) (w 0x56444888768fc3 0x15ac103808113da 0x102c20387e106ba 0x1f8634480a70ade))) (q (q (w 0x21ac448c0c9189d 0x5a444287e1105e 0x81c3ff87231032 0x4bc10446278c4e) (w 0x22141038627020a 0x1c8c40c83ef02d2 0x3ec70a85ac8413 0x313a1f7c0a7040e)) (q (w 0xfbc16681d31c02 0x8241858169110a 0xfbe10388190ffe 0x2dbc2d6c45b1259) (w 0xfbc18d82088c4f 0x1c7a1f7c863108a 0x4b40948ddd1b6e 0x5a4442820707de)))) (q (q (q (w 0xfd21f7c2090616 0x3744103472388ae 0x20646d782088fc3 0x195c4c5420987de) (w 0x2a5c72443ef9b2a 0x2c72431c209014e 0x5a444285ed0be2 0x39242f6c2090a6e)) (q (w 0x226e10480a70be3 0x8a411283650be1 0xfd21b2c209014e 0x12bc03583ab07be) (w 0x221410380c91bba 0x15ec22b8c4f02d2 0x21140cd87ff040e 0x17c605387bf0a2e))) (q (q (w 0x1efc2f883ef1031 0x39221f7c0a7108a 0x239c1b445f18d5a 0x89406484a9090e) (w 0x14dc0b488850452 0x218c44d85170412 0x217c1f787bf014e 0x17c2114c169110a)) (q (w 0xfbc05382090a6e 0x17c60738c5287df 0x8a63df82291032 0x8a611483ef105d) (w 0x21dc24a88e71c91 0x5a444280a70452 0x1dfa114c2090a6e 0x15ec22b84630152))))) (q (q (q (q (w 0x1ffc03a87bf0306 0x89404b80c30a2a 0x1b2445585ed070a 0x4a438f85371b2e) (w 0x102c2008407025a 0x29c1048549115e 0x81c114812f06ca 0x12ea061c169110a)) (q (w 0x1f846e980310a62 0x17b41c280c310ee 0x1c7c2a488af1b2e 0x4bc096812906ca) (w 0x221410485370452 0x102c203840102d2 0x29e053856f040e 0x2ada061c0e90db5))) (q (q (w 0x12c6c44169833a 0x8260c38cd2840f 0x1332112c31f1409 0x8a671986e307a6) (w 0xd9645e85fb0c85 0x242a1c2c4eb0cb1 0x154426483ef8876 0x143434786a48803)) (q (w 0x102e30086a2880f 0x1eb2275c33b15b9 0x17b63e187ab152e 0x304a356c2fb0371) (w 0x17b43e18a0b0d96 0xacc166832d0f6e 0x28443d345ed814e 0x1dfe06d87a68e3f)))) (q (q (q (w 0x376437547bf8e3e 0x34a461084170762 0x10e425484ab11a6 0x45c45d84891846) (w 0x1f8628a89d08dd7 0x1ac23ffc6910d45 0x8c5ff4819867e 0x10e40118978905f)) (q (w 0x22ec61084cd028e 0x122425484ab082e 0x217e2e687fa908b 0x229a431c2850c85) (w 0x21de17886870d06 0x6e2442c50d07f1 0x6842bd41b98dc2 0x102e18e840a9137))) (q (q (w 0x24f2451c30f0ffd 0x8aa455c2c9151a 0xbc41ab835b037e 0x1962457c0a705de) (w 0x226246ac5e90bce 0x10ec31e491396e2 0x178c4c349898866 0x280634a8b029387)) (q (w 0x26fa502c6190d69 0x10ec3994a778306 0x19444de86af0d5a 0xbdc35946ad9692) (w 0x1a0c17a46958d2a 0xd743e683609517 0x143439b4a8d814e 0xc4c70d4ac18a3e)))))) (q (q (q (q (q (w 0xcdc1a0870895a7 0x2c562eb883e9607 0x105c5ff4b1d908e 0x81a5a1c4a90956) (w 0x22ec25384c9004e 0x29dc103cc3b0912 0x16c401a81de9697 0x7040df82ec83bf)) (q (w 0x170e51a85c2972b 0x2f6e341835d0d7d 0x2b925f5c0e912f1 0x28941c8411d823a) (w 0x22fa572c0a70352 0x29c11548bf814e 0x1fc605387f08457 0x29ca4d6c0a71359))) (q (q (w 0x29c1b04a73814e 0x29560538a5486c3 0x28b2146c0a70519 0x29c0074a2d814e) (w 0xa560538294801f 0x6200ac0a70029 0x29c4304019814e 0x2e1e0538b8690c3)) (q (w 0x2e4a512c0a71449 0x29c5204b93814e 0x188e05386229483 0x304a5bbc0a716ed) (w 0x29c48f4bf7814e 0x304e0538ce2923f 0x2612638c0a71b21 0x99c4d640a7814e)))) (q (q (q (w 0x1b2c0d48ae5072a 0x325661d8978930b 0x294c6064cc7804e 0x294e159868306ba) (w 0x1eda66bc6c7183d 0x26143604cd98352 0x29ca671ca25130b 0x3c3d84a738d9a)) (q (w 0x34de19d870a9a4f 0x1aa26b3ca590ec1 0x361e5668a319462 0x1c6234ec69d15e1) (w 0xd1c49647198dbe 0x11cc2348afe95e3 0x6400a87629b13 0x1efc3c44d91801e))) (q (q (w 0xeb411483f88f7f 0x12a42538b21019e 0x346a6cbc48917a6 0x1fc1fa4da78566) (w 0x1b2c36488929b5b 0xcb432e899e9b5f 0xacc5fb8bdb039e 0x34c1e986da9b63)) (q (w 0x12a439b84cd01ca 0x48c6d9c489166a 0x174c3cd4db79876 0x36c43c687851b6e) (w 0x36de3df87870d96 0x17d447280c91b0d 0x1e3c3cb8db70f42 0x369c6cb888c9b6f))))) (q (q (q (q (w 0x282c6d84da7904e 0x283c4724a0b952e 0x13146d386cb1416 0xeba6d3c7bf1b6e) (w 0x211a1d7c8eb1b2e 0x8d47104d978bba 0x2cd456686a91562 0x365c2fa88e501be)) (q (w 0x36dc1d78da7106a 0x150c15e87bf0a6e 0x22c26d3c54d0aa6 0x7142f64db18bba) (w 0x239406480db159a 0xebc4198db10bea 0x15346d387a31092 0x14dc26285430aa6))) (q (q (w 0x38425443af8f7e 0x369e403878f0bdb 0x17b640e85ed0f45 0x29643cd81e51455) (w 0x1b04337860f1a36 0x1b2c3c6835d17b6 0x2cd46b584a89b6f 0x1e2c6db82a719ea)) (q (w 0x369c3df8c3b0f2e 0x26544724da78912 0x150c2a9854d1b4e 0x14dc24483af0bda) (w 0x28943658984875f 0x361a2f6c7c70fee 0x32447249858bea 0x361e1538cf4944b)))) (q (q (q (w 0x344c40141b5836a 0x27a42f64da791ca 0x17b624487f70352 0x6a44f4c5dd1125) (w 0x27c406489850bda 0x22fa6dbc0c90bda 0xe541cb8dbd865a 0x26b445f83909b83)) (q (w 0x37066e082890522 0x1e9a6dbcdb711c9 0x12243f48dcd953e 0x374e0738a109ba3) (w 0x37762a1894319b2 0x37446ee8d1311c9 0xebc2a185371b6e 0x22540d48da69b6f))) (q (q (w 0xebe2a183af1b6e 0x28943f689851b2d 0x239407387ac944b 0xebe1d78a25100e) (w 0x28963d080db0f81 0xc2c1698d790d51 0x1e6461f81d50cf6 0x94c34887189af3)) (q (w 0x17ac354863d1666 0x25e43b9841106ca 0xeac0138d7901b6 0x1efc24484a71642) (w 0x2e1a1b2c0c9057a 0xb4c599c32d0cd2 0x1e640ea867b187e 0x1e945994d798f0e))))))) (q (q (q (q (q (q (w 0x75433d8c3f05a6 0x28946bc80db0f72 0x14dc2a9854d06ca 0x1f0a1b2c7bf0192) (w 0xebc1b287a301b6 0x39c3c2436591ca 0x35e61b28b338f16 0x365e00c80151a4d)) (q (w 0xe441cb8291117d 0xd944ca8d789b4f 0x150c2f6436591ca 0x39c3d345ed8a6e) (w 0x200c25485ed0fd2 0x1f6a2f6c3650912 0x32fe0e081bd197e 0x338e36581a919c5))) (q (q (w 0x129c6bcc3ab1041 0x19ec61f865f0616 0x12242a1888b03aa 0x14dc0648cbf19c6) (w 0x250c0738cd899c7 0xebc671854313e2 0x338e1b285ed0192 0x30fc32f830b1041)) (q (w 0x27c2410c1d50cf6 0x150c44a8db78352 0xd942f680c919c6 0x4c0df8d6686cb) (w 0x17b600b81c1001a 0xebc482836511c9 0x3c00c874286cb 0xe441ab891e875f)))) (q (q (q (w 0x12240da4397872e 0x2cdc60e870a836b 0x359e2d281cc99c7 0x338c1bd825106e9) (w 0x374618d86a899c7 0x11c2664ddd900a 0x20844144de18dc6 0x37f632882c09043)) (q (w 0x33c0888de11ab5 0x2b140754de18912 0x37843c6833d023a 0x154c61d83f90de2) (w 0xd9415e84a7004e 0x355a700c8e50912 0x2cdc6ec897509d6 0x13ae24484cd1a7e))) (q (q (w 0x20c24bac54d1c01 0x1fac41089850bba 0x129c1d588e50192 0x4740754e018912) (w 0xfe419e8ac50de2 0x261466b88008de3 0x1b7c19d82e499af 0x3ac69c86ed009a)) (q (w 0x16e438683a081d7 0xabc32c833b0b3e 0x133407580b1023a 0x101c69f831f1436) (w 0x154c37884ef1c56 0xd9459b8e010163 0x129c01382bd1876 0x3ae09d88e50912))))) (q (q (q (q (w 0x253c08e8da50999 0xe861fc833d0246 0x2162075c0eb12e9 0x20842cfc5eb0ca2) (w 0x129c1d683ab0192 0x167c3f546f18912 0x23941b280eb0de2 0x13456e8d5681d7)) (q (w 0x13ac0a4836d05ca 0xe8427784071a7e 0x16f42e7882a86db 0x2fac4148439087e) (w 0x194432682c10b4a 0x377418d86a5080e 0x12a461d87eb100a 0x12241b280eb094e))) (q (q (w 0xb042d288d08743 0xa9c6e8831b19e6 0x129c25480d51b0e 0x45c1b644eb8912) (w 0x1e2c2a980cf1846 0x122425484a7004e 0x4ec058436d86ca 0x30ec1d084eb06da)) (q (w 0x122425484a7004e 0x2c61b280eb166e 0x2c420c859f1bb9 0x12241b280eb094e) (w 0x234411783728163 0xc5c38540eb8582 0x17743d0436d861a 0xe866648799130a)))) (q (q (q (w 0xd942a98de107f1 0x122425380271642 0x18f444e44eb91ca 0x2fdc63886c70c1e) (w 0x1a0c18582cd039e 0x227c44586a90d16 0x104420c85eb197e 0x33241d084eb075a)) (q (w 0x3242a185370f7e 0xacc24484a711ca 0xc7c3d343a18162 0x13be0bd8ce309d7) (w 0x2a0c0ec8ac31459 0x13bc66b87f91982 0x1f1c40187f71562 0x239406485430a6e))) (q (q (w 0x2c415983651642 0x1f046d988a489df 0x131c59085dd0baa 0x26141d084ef0872) (w 0x22922cfc8e50192 0x252c0f28a950bba 0x167c26681051966 0x12241d084ef0566)) (q (w 0x239406480b1130a 0x239406489851b62 0x331a1d0c3a109de 0x122425383a10aa6) (w 0x19ec3dc43a191ca 0x1aa4185831f05a2 0x3241d083ad0832 0x12241b284a711ca)))))) (q (q (q (q (q (w 0x2c62a680b10566 0xe863cb80e11021 0x1694277cdfd0d49 0x1bc66e8831b0b3f) (w 0x2aec4ad48218fd2 0x208437885dd1036 0x106455d86a88de3 0x1bc42a9854d198e)) (q (w 0x239424484a70162 0x6f416940b186ca 0x165c2d543658382 0x1e84070881a8b57) (w 0x20864ca8b328de3 0x56a4a7c60f0d81 0x1224611497580f6 0x37c6ec86e29437))) (q (q (w 0x48c469814915da 0x37c375884495bb 0x474172804d0db6 0x48c50d8add02e6) (w 0x1cdc1fc87ab0f0a 0x2c4273851f0aa6 0x5f40a246eb9876 0x2c429186ea9437)) (q (w 0x2dbc18e870a8dd7 0x62c28f8ab106ea 0x2cce29187b695bb 0x1e9a5f5c5430162) (w 0xc3c1ba4cbf8a46 0x1eb43b4833d15ba 0x148c0bd81a9034e 0x335e3658dc09983)))) (q (q (q (w 0xab456e8e270ed1 0x335c3d6833d10b2 0x1eac65f8cc10f4a 0x2c428285370a46) (w 0x1bae5f586eb1876 0x2b7610480df1bc1 0x2f7c660cac302a9 0x282e3658a0a9a73)) (q (w 0x1e141fc8add0f59 0x13142a98a0b0f5e 0x148c3d3851f09ce 0x14dc05886eb17d6) (w 0x73c67c82cc9417 0x252c176815106c2 0x55a56ec6830566 0x183c362808105d2))) (q (q (w 0x7940fb87bb1456 0x332443387b915ba 0x252a56ec7a50d06 0x53400d8cf983ea) (w 0x6a456e80f101ee 0x4ac67c4add8566 0x27c407880f70036 0x148c3d38a0b15ba)) (q (w 0x1bac15980b10a6e 0x148c3d446eb97d6 0x2042375c6eb0162 0x18c0a44a0b8a86) (w 0x37c06786e315bb 0xec402380669a7f 0x21142668147030a 0x2b043748111028a))))) (q (q (q (q (w 0x24b2422c4890956 0xdd413c827f066e 0x2bc213cc31b06f6 0x238c435834d0646) (w 0x24ea0dac3f9036a 0x2f84449493b8256 0x4446744af19116 0x444621884497c3)) (q (w 0x154c37580b101c2 0x44450d48458f0a 0x2c429188449b0f 0x36960d487ac908b) (w 0xe5455082911321 0x1b2c1ae839717b6 0x1bac15e87a50f5a 0x36943d587a70a6e))) (q (q (w 0x9e26d8cbeb108a 0x1da42a982798a3e 0x30ec273817b034e 0x9e60c582789b67) (w 0x9e46898e270ed9 0x14142738c3b0aa6 0x16944bc42798a6e 0xb1c32880290d46)) (q (w 0x154c13c84ab0586 0x139c244851f0636 0x21146d88db31876 0x148c05886eb17d6) (w 0x154c0da42798162 0x2c428f8c3b09ce 0x267a0dac6eb04f2 0x336a13cc67b03aa)))) (q (q (q (w 0x148c3e146eb8b2e 0x1f0a058c1b50162 0x9bc04a41b59b0e 0x21161fa805f08d2) (w 0x336c2cb85db113d 0x7d449d8845079a 0x313c07887510082 0x122425583ab0102)) (q (w 0x187c65988a7112a 0x211641988030566 0x34245c78e2d1695 0x2d2e05889798a2a) (w 0x2d2c15e88211a11 0x15e403087229697 0x41454b4beb8296 0x1fa43f587ed1176))) (q (q (w 0x36ce0bd81549b63 0x377647280c90aea 0x3772053c361014d 0x14546eec8bb020a) (w 0x2d2e0588b4b1bc3 0x3c00c80150035 0x283e507878c9c0f 0x1e32705c0b11175)) (q (w 0x4443c74e158222 0x1e2a70dc105152e 0x22ec70a8e1b0222 0x386e0588bf90162) (w 0x207c40281a919ad 0x2392710c8270f96 0x36c445d81051122 0x38a608288ba9123)))))))))) (q (q (q (q (q (w 0xd741ca8291014e 0x201c3e488110d96 0x38b66d88e211286 0x41454b85230f59) (w 0x388471688911176 0x48c70548919b62 0x386c5fc88909b63 0x81a448c0b11696)) (q (w 0x382e47288bb0222 0x7040df894b0f95 0x252e70a88ba8f97 0x60470acb3906ed) (w 0x36c18f87990f36 0x8b470583330e12 0x29c66482d71966 0x2cdc4a586830566))) (q (q (w 0x1b6c06487bf1122 0x9c05784c90096 0x2c844728489094e 0x2c445d81050f96) (w 0x252e0888784814f 0x2c405388bb0a46 0x29c3a0878a814f 0x1a3c27840a78162)) (q (w 0x2c45fc80a69643 0x1b840c08ce2814f 0xc7c0578c3b01ca 0x12a410384890952) (w 0x1224264804b0276 0x313c3d340af9176 0x6c1598cf8840f 0x81c07880f70f56)))) (q (q (q (w 0x48c29181050f4e 0x148c3d480af1176 0x2c444880a7015e 0x2be6e987b6814f) (w 0xa435185a51685 0xb1c25586510556 0x29a103c4890586 0x252a057cb4b015e)) (q (w 0x122405888bb153e 0x27c43d34891814e 0x29c0738da50192 0x33124a5c0af1122) (w 0x36943d38b439c52 0x224405780b11422 0x9fc581494b9296 0x28460c5837b06ea))) (q (q (w 0x3464671c1a70ed1 0x3240828a110f4e 0x81c06a80e90db6 0x30ec2448a9f0636) (w 0x541d742078096 0x22ec10384c8875f 0x29c05788911296 0x8aa053c0b10912)) (q (w 0x1d043d140af86ae 0x1f0a448c0a70162 0x378444a494b8a2e 0x284605388910162) (w 0x2c450881a91685 0x29c42488031122 0x2d0e1598cb29423 0x2c445d8105189d))))) (q (q (q (w 0x32405388031122 0x211267cc8e51967 0x13241e787330e06 0x229c65988690912) (w 0x3dc0d388331686 0x1f0c290850f189e 0x22544018e29198a 0x2c44488db11bc2)) (q (w 0xde2290ccf9014e 0xb0a422c33b04f6 0x2252659c2a70636 0x22ec2648b4b040e) (w 0x28444488521103a 0x29e24480b1014e 0x34e2058c54112f1 0x1fac05887f70352))) (w 0x58c7e90f7e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,207993875794555023565875363844),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,80273342496796),(41,122060220211335),(83,69276346802261),(87,7121303500597706981538),(88,477895635509388851341563445300),(91,414377896640176147),(97,119989023840511190087385094),(99,968373436022988947),(117,2028404388097684947838993942331398),(119,56631425687559),(129,116560313360519),(142,47832917008403),(174,262466865186185465618499870747),(180,508942496181723153),(218,1143983580423331860),(219,1324114368627269638),(220,163425616602537183589726994436),(221,14647012062339038109700),(229,1315079681447600132),(230,1315106069726666756),(239,604186074244249544311061151885),(240,1026915284316102788),(241,1026919682631049348),(245,32038674285319895036256262),(246,1459221260487139332),(254,1040435979809603759),(256,1035923583082487942),(257,1035927981531652230),(260,47833118089236),(261,314470321470438058718614994988),(262,8265100717857529208985),(267,1769972931565568044),(271,67627347927078),(274,67075914080285),(276,1012666085185398941849200246788),(277,102266259734690),(285,1026918033095172228),(288,9002875904114224939156),(299,30239925592079),(301,120960574922900),(304,1035925232349929606),(308,1107986125795221654),(312,1108016912255041711),(314,9664471073),(316,1031427681043259561),(326,77378373754332164943773841),(330,77380661164111952100982929),(334,1108003719927357575),(336,14966317121),(343,47832447107091),(344,2150158273189152981948456065581074),(356,572019281996005414),(358,103366241058964),(363,1107989974220185750),(373,104465886920854),(377,8523595838),(404,782403796863485137507091390469),(432,1148522920622260386),(433,105565801275564),(434,134152566628500),(435,2251609936497483573855380341899308),(438,14905446628856040955950),(439,4685981961960171290686),(448,14905541226988472623148),(450,441403896880578610),(459,77378373745326065670439072),(460,80273342496835),(464,8264952076524132671509),(465,887298196832829572),(466,896305396087570564),(467,950348591616016516),(468,15436906723),(471,119860593524904),(473,1459212463857246212),(474,1459221259950268420),(475,1468220762757849094),(485,1026937276964839556),(490,1468229558850871302),(491,13503584177088541343790),(497,999917328669024391),(499,1035945575865442438),(503,69825297244231),(508,15053020595190753755202),(510,923326993851793540),(512,69824827506767),(513,932334193106534532),(515,6107603004),(516,986377388634980484),(517,67076987822125),(518,119860593524899),(531,108313439215748),(542,38387453479846891496267846),(544,9445818439365111021737),(545,125908847091925),(559,53331481591825),(562,1652879341253935148),(585,13503521126143398363182),(592,77380144857966263972266129),(605,120960574849172),(608,604181237950603191448037507108),(609,34088551882774),(621,122060220711062),(624,123709488226454),(629,11274821693),(631,50581561843748),(640,1098998719897100436),(643,123314344747336099095494722),(649,14942159953224739758086),(663,15034196180),(666,18777597050402363529304283675741339692),(674,572024229798355023),(684,32040297616812779986280454),(703,53332152950839),(716,222108194734179),(717,1144046262788145326),(719,4021845122213212553269),(720,4501496501875354517541),(725,56631627382820),(726,17614238560735380151424580822902341649),(737,2576121062515490093894552107974694),(739,1080995316034494638),(752,56631426015279),(757,67076048461901),(758,140200685887542),(759,414365254605529110),(760,46732935602205),(764,2292182188181463838263381710028846),(769,13429734148748914294828),(771,73752924623204367514050724),(772,131957302001836),(773,131957301805228),(774,130307430383788),(783,9371635123209427206198),(784,959382182505652377),(785,9408924972108614082722),(787,17614238560735380151424584671998345233),(789,436899746758729745),(791,1144046262788341934),(792,1080995317645164718),(793,1144045712428294318),(794,1144045712428351662),(815,124806717800596),(842,69825297096763),(845,139654822838458),(846,4021845122763840856114),(851,549494686051049532),(854,21103401202440462021043841292199944210),(860,35738289143825),(864,1153061708313116862),(865,963869838073323654),(874,1751936540138848260),(875,69822679662617),(876,1769950938648330244),(877,1787965337157812228),(878,1153027620096827559),(879,1751958533056086060),(880,1823994134176776196),(881,1842008532686258180),(882,959366236768223379),(884,3252489),(885,10847149441632870776838),(887,69826371133495),(888,8855247886883912065045),(890,3219749),(891,3252517),(893,3350821),(894,3186983),(896,3252519),(898,14646976032994075500562),(899,14352044320389790793794),(900,1783483730447679532),(901,1819512527466643500),(902,1842030525603495980),(906,14499618272979467206722),(907,14794766178158820032578),(908,262462633392378466706752110620),(909,3350845),(911,92364815900692),(913,108864805601361),(914,3252549),(915,3318085),(918,3252551),(919,3318087),(920,25994783133581884581265412),(921,14942340130748496445506),(922,14647120165776485146642),(923,14610298737421724516418),(924,125359158239381),(925,3318097),(926,80273342496875),(927,8523710524),(928,51682885672985),(929,92368775725188),(930,1026900988382969956),(931,954843394345042004),(934,864771401797632064),(935,959350843336884357),(936,1143994578694602878),(937,1080944183911415920),(941,963850593599782998),(944,819735405523927094),(945,1035908187637710950),(946,684627416702812184),(949,657604719426961424),(953,4169455102501000355844),(959,92364681191445),(968,1008886589873487968),(975,761192459732680837),(984,810728206269186100),(991,92369177993301),(994,9076622340864785719431),(997,140198672515126),(1000,69521167673649411661299865),(1004,869295345141883030),(1008,549501283724959829),(1009,69824827367449),(1016,539804728798110070748749037703),(1023,7248248891),(1029,7084373967159050666048),(1036,572024230267854903),(1040,98966247743509),(1047,30225949706249592599814150),(1051,1031441423663267900),(1058,508942495712141344),(1062,2150098844208105591415719610859524),(1064,73752887527039390570430612),(1066,7268841412844082880644),(1068,47833118335026),(1069,7896026202802442272901),(1071,15369306214),(1072,1148541615004549255),(1073,508966136890007569),(1075,1148555906575147156),(1077,32989040254996),(1083,6752310062980900307046),(1090,123314344729317302069723202),(1101,436899746759057433),(1105,7248289851),(1109,6752183940748373975134),(1111,9076667379610442629270),(1113,35738154885152),(1114,35738154885149),(1115,463924093772251215),(1116,8523595831),(1117,51682885672982),(1118,5704917069),(1119,1148524020670759074),(1120,69825297276990),(1121,9408852908468268966048),(1122,53332152991769),(1123,382838957635182617),(1124,382838957366747161),(1125,1148536116574019782),(1126,8523620407),(1127,53332622811168),(1128,247607957346947703477347958790),(1129,391843406298685460),(1130,7181320242),(1131,1031423831812767891),(1132,1153061708313116883),(1133,12483518613),(1134,67624126308374),(1135,572008833883758614),(1136,51682885394454),(1137,47832917008437),(1138,50583374045204),(1139,1148539965200285846),(1140,8523579452),(1141,5839020087),(1142,69824827531319),(1143,135802303979668),(1144,1098995421160833157),(1145,117112082702469),(1146,270245118056046617),(1147,60480052568134),(1148,1153045214430617760),(1149,13540387581146570522690),(1150,1153054010859307228),(1151,9408852909568585900192),(1152,7932847631706153353351),(1153,54432134520902),(1154,12885721152),(1155,10201382936),(1156,127008023134358),(1157,8523726942),(1158,572017632124526614),(1159,968383332164452484),(1160,1099002018432434381),(1161,15301697604),(1162,8523726910),(1163,83021651173426),(1164,1148541614467235975),(1165,69825297129527),(1166,689132662241525788),(1167,869296994543542434),(1168,30240126828564),(1169,1153054010859290784),(1170,756688860037677108),(1171,6715303975492518330420),(1172,9371635122109512581172),(1173,8855126288044705611828),(1174,262470492037476332793191841836),(1175,968374537145360519),(1176,1098995419684708499),(1177,1107986125593690175),(1178,990910129817165977),(1179,1148522370866495638),(1180,1148524020133937302),(1181,855784545856987271),(1182,572019281996005438),(1183,1098981675453816980),(1184,7932924198398115102855),(1185,6641553030194527731764),(1186,7895931627206777421888),(1187,69825498669118),(1188,116010759012502),(1189,1143983581094977621),(1190,46733808001044),(1191,1153061707239112815),(1192,9445818439365110866080),(1193,1098994319703179412),(1194,968374537145335958),(1195,64987068539191157731655734),(1196,9003038032051945513128),(1197,62129185718332),(1198,67076719345693),(1199,74357940935342691024781490),(1200,529901207450737286334504419344),(1201,87971199107217),(1202,14832607354),(1203,9408947493956988068030),(1204,45633759518740),(1205,6510272579),(1206,2271904730338006202848682145497134),(1207,69823350833184),(1208,69825498456112),(1209,262468981064678267941168398340),(1210,761196308224704657),(1211,32989040255012),(1213,62129185456164),(1214,572010484829143110),(1215,463901001477644326),(1216,34088551882790),(1217,508962289740324932),(1218,815232903998644316),(1219,8523710556),(1220,62129655373895),(1221,436895898602479645),(1222,4685909894469454929945),(1223,1080989267109191734),(1224,1148555905367113890),(1225,67077793128493),(1226,98961750958101),(1227,414377898519330836),(1228,9445602264931715989596),(1229,436895897461628953),(1230,67076383940677),(1231,1098981675453816996),(1232,58337607564899076342235246),(1233,9003042535651304448173),(1234,67623992074260),(1235,9408947493956987347007),(1236,59379802611732),(1237,67627213692996),(1238,869298644079460514),(1239,6174695484),(1240,50583239688252),(1241,30238717452308),(1242,1098977826827509908),(1243,382835108740366361),(1244,515045322516465967765447049350),(1245,436895898602283028),(1246,69825297104947),(1247,436900846605959197),(1248,436900847075696665),(1249,8523702364),(1250,30239925518361),(1251,69521167678161807717236870),(1252,30240126844950),(1253,1098995421160382485),(1254,139652338819167),(1255,391851654179504150),(1256,67077793423452),(1257,238708374114467845),(1258,1108003719926767639),(1259,53332153073729),(1260,6174507059),(1261,50581561843732),(1262,11275083869),(1263,1107989974219931699),(1264,75566940623001156706558099),(1265,35737819324454),(1266,382838957232504861),(1267,46732801359901),(1268,123156644626528),(1269,53332622934045),(1270,1108007568553975958),(1271,67077793030189),(1272,92919471218836),(1273,105557411733557),(1274,67626274054214),(1275,53332622934081),(1276,69825498677280),(1277,6510329885),(1278,1098996520874180756),(1279,35737349365785),(1280,8523595835),(1281,69827176357953),(1282,572019281391763503),(1283,67075913981981),(1284,59380406312996),(1285,1008905278953545780),(1286,495452589698629654),(1287,819738700769837077),(1289,572024230469492830),(1290,46734747344916),(1291,69521647356557570065367176),(1292,117657945956485),(1293,15944596504596),(1294,9076811512392852299974),(1295,1108009218089869510),(1296,1108003719121903763),(1297,118210789040275),(1298,1080947480969519125),(1299,77380661420849020926615742),(1300,9408965501208202059959),(1301,60480052568102),(1302,9408663734191759048854),(1303,1107994922022486151),(1304,815232903663026213),(1305,77379554490088414751883468),(1306,314470321470415540720478142508),(1307,69823350931488),(1308,292763116058705949),(1309,91819959591047),(1310,572019281996062758),(1311,8523538487),(1312,9408924951217087725728),(1313,67627347927110),(1314,1153045214430601376),(1315,118209782243481),(1316,9445818456958974943392),(1317,67077793423420),(1318,9076870067985174544455),(1319,87971199107205),(1320,117107921231941),(1321,633902377621486702610177392800),(1322,77380144655277889642840224),(1323,69824693108765),(1324,1148524020133937318),(1325,135802303979684),(1326,103366240837765),(1327,8855473099851636269140),(1328,8523538494),(1329,103366241058837),(1330,959359089875525766),(1331,69824827531286),(1332,8781690634858913120422),(1333,968391031027835033),(1334,77380661420849018577494191),(1335,1013430327111630998),(1336,1148541614467629206),(1337,72846082535909922618753184),(1338,9445881518350417797303),(1339,53332622876701),(1340,1040432131183132807),(1341,77380661380287484403196064),(1342,1144019871287713966),(1343,42540468498609103542788855944636022918),(1344,59379332644893),(1345,1031423832416747653),(1346,1108003720128938134),(1347,628947897897755379059177734292),(1348,1148541614467727510),(1349,9408695262138332397718),(1350,1148522920622260288),(1351,2576140873485902440565880637571116),(1352,9408965512753543241791),(1353,9445602261084432236694),(1354,56631627399206),(1355,1148524020133961878),(1356,633902378211985178799935684770),(1357,117110136438931),(1358,1153045214430232671),(1359,46734747541533),(1360,12685050031),(1361,9445881518900173586611),(1362,9002970490149545255045),(1363,8523538497),(1364,114362363740231),(1365,100059920703542),(1366,633902378211998707192077582498),(1367,77380661402821421431185430),(1368,14942340133497879494722),(1369,8855473082259450224692),(1370,47833118335029),(1371,508942496181780497),(1372,959366238378991749),(1373,12080128061),(1374,63777589254200074196631684),(1375,1148550411231920335),(1376,14610298739071461736514),(1377,824251101054427268),(1378,4362526749),(1379,6752319063033396625460),(1380,1098981675319574661),(1381,1747442840008957956),(1382,59380406648868),(1383,6936790978778857381956),(1384,118210855485468),(1385,3959857188),(1386,123314603042287727034376258),(1387,1130538760830238870),(1388,53332488708128),(1389,69825297047577),(1390,144128933447737351),(1391,7584178224),(1392,382836207043977241),(1393,490942942623146004),(1394,5192928275964061815782284467576980),(1395,34088551653395),(1396,123314529255310332684501058),(1397,53332421550112),(1398,46731391868947),(1399,391851654649405465),(1400,8855464099247370567740),(1401,959366236432547907),(1402,936862535100989575),(1403,140202162667727),(1404,990909030104211589),(1405,454892702778163205),(1406,69826572509251),(1407,1144034165945630846),(1408,508960090381459488),(1409,1783483730917580844),(1410,34088551858201),(1411,62129185767492),(1412,15301746755),(1413,53332018855968),(1414,876604),(1415,69826572492860),(1416,72543814187520866819375264),(1417,508962289740324900),(1418,132504036868160),(1419,876636),(1420,6174507067),(1421,6174498845),(1422,105560633278528),(1423,69827176046639),(1424,423388948615282714),(1425,69825296998447),(1426,277330608654923736974124138512),(1427,72539681652918763341316112),(1428,127008492937429),(1429,3099395315889445421062),(1430,77077913330981370322133154),(1431,56629546868774),(1432,30239858483222),(1433,123151745523797),(1434,6778691661),(1435,6174548027),(1436,56631627227183),(1437,59380540940324),(1438,262473817100029646078455365636),(1439,463924644199129120),(1440,30238717452296),(1441,1040432131384615062),(1442,59380540940356),(1443,55531578957860),(1444,8523702366),(1446,3431436709216217350150),(1447,56631627014151),(1448,572024229395554336),(1449,6778396717),(1450,69823350923296),(1451,4021845122763840700453),(1452,59380406452284),(1453,108312969494662),(1454,4362559520),(1455,1026940575633997924),(1456,127008023158934),(1457,8523620414),(1458,968378385771700374),(1459,14966317118),(1460,118207567093831),(1461,118210788319255),(1462,55531042119757),(1463,4362461201),(1464,7181475908),(1465,69826370846779),(1466,9003020034147855515796),(1467,8043748802220791185540),(1468,2271899778577775274351287710793772),(1469,15053047628335000698926),(1470,571992890025566240),(1471,981902380337037398),(1472,118211594346631),(1473,959381083598143624),(1474,90717293420604),(1475,77078097884006443927306402),(1476,508962287794004021),(1477,67076987953229),(1478,8191322725117680476198),(1479,53332622876704),(1480,53332622442525),(1481,1085473625552068770),(1482,135252682399907),(1483,134153036538019),(1484,1130537659036631188),(1485,959366236432547868),(1486,1080983771162443888),(1487,1010193228122421060965725913120),(1488,7859209291242790887558),(1489,118211795656837),(1490,7248511067),(1491,62126769414176),(1492,9002970490152766840979),(1493,633902378359595187678180262094),(1494,936857587298787463),(1495,122060220588167),(1496,8523395679379461947524),(1497,1842000837849948164),(1498,46734747344921),(1499,3800484178484821090336),(1500,83017490423858),(1501,35737819299865),(1502,1468220762757849127),(1503,33853944789819434383802372),(1504,55531914534989),(1505,463906499438460975),(1506,463901001544548359),(1507,144296838723706290810476723457673614475268),(1508,56631426162767),(1509,53331683303456),(1510,9076667379610442653865),(1511,140202431144134),(1512,10773353456489376153604),(1513,454914145603756037),(1514,67077457584181),(1515,1153045214564835488),(1516,69826572509278),(1517,9445881521098123124919),(1518,1035950524204638342),(1519,99516540985477),(1520,47832312815641),(1521,9076798001593969991833),(1522,8523620381),(1523,105011884204135),(1524,9076766467048917483670),(1525,59849059631501881341321236),(1526,508966138030718993),(1527,7785255666367503343748),(1528,572019281996030017),(1529,1031445275242807444),(1530,968361891083649159),(1531,77380661294713593589498018),(1532,51682885673015),(1533,87971199090823),(1534,9482513769128321556613),(1535,30225949706249592599789572),(1536,68916630846258663591714948),(1537,73752887527039391577047172),(1538,53332488675408),(1539,959370086871089300),(1540,959366237707739270),(1541,1080995317645303982),(1542,74357424264358147099312296),(1543,53332622934041),(1544,572019281391935567),(1545,123709689569415),(1546,1099004217925476562),(1547,69824827531289),(1548,69520245214845237038596230),(1549,53332421566496),(1550,50581897322528),(1551,1153054010859307168),(1552,52232909922324),(1553,391858252256043033),(1554,1098999269653364869),(1555,436899746758762521),(1556,6510256195),(1557,9002898420463094104198),(1558,238708374383042582),(1559,436884899660742676),(1560,436895897662758937),(1561,62129185718308),(1562,53332488675357),(1563,1153045214363123867),(1564,7248584771),(1565,67),(1566,83017490423861),(1567,1031427680908943508),(1568,1013430876867518624),(1569,5839020054),(1570,9445881514501254799550),(1571,9445881516150522241214),(1572,125908377288852),(1573,1040449725517054102),(1574,8523374642),(1575,92919001432212),(1576,292764214295207956),(1577,30240126771220),(1578,30240126771225),(1579,53332488618001),(1580,105007051849753),(1581,125908511531156),(1582,29140413816852),(1583,1108003719927685270),(1584,34088551882777),(1585,1098995421161300116),(1586,35738289086496),(1587,131398552535110),(1588,69822679785497),(1589,1013427027905642644),(1590,1108007568553951367),(1591,53330676473904),(1592,631424986976139917556459077794),(1593,81917643235378),(1594,292763116192899092),(1595,138003609215111),(1596,292768064666312729),(1597,14966317111),(1598,9445881516150522306720),(1599,69826572509246),(1600,69826572509239),(1601,35738289143833),(1602,35738154885145),(1603,125908847075476),(1604,1031445275242569881),(1605,37178380014216030353473580),(1606,125908376780947),(1607,9408852908469007302810),(1608,1153061706366836926),(1609,9408852908469007327386),(1610,32040223973969267557703684),(1611,122602056810521),(1612,127008022667411),(1613,270246217769000985),(1614,436884902144081949),(1615,53332488675360),(1616,53330676531260),(1617,1108007568822427798),(1618,125908376821907),(1619,87971199107207),(1620,100616052613255),(1621,7932955736241568268438),(1622,13503584177088541343783),(1623,1148524020133838998),(1624,9076798001592627814550),(1625,35737819324436),(1626,959366238378950809),(1627,1144037465621381325),(1628,508942496047562769),(1629,999917329071923353),(1630,1013430876397371487),(1631,11275051093),(1632,6752265023686293225604),(1633,62127776063527),(1634,92919471218838),(1635,32040223973969267557703701),(1636,1031424932129874068),(1637,959381083127947397),(1638,423386197419933718),(1639,815235655193903188),(1640,1040435979809603750),(1641,47830903496724),(1642,125908847075538),(1643,77077322904560024413290656),(1644,869283249036984348),(1645,10847149439983603335174),(1646,1008928926910300366),(1647,53332018757692),(1648,981897982155882520),(1649,1013398437112283152),(1650,423386197889835030),(1651,423386197889835033),(1652,29139004497942),(1653,20272877106370138091793196425368715270),(1654,69825498357789),(1655,67076383744045),(1656,999917328065290393),(1657,50581092057133),(1658,391858251249369095),(1659,1031423832416788613),(1661,9076766473646994022553),(1662,14832099388),(1663,292749920375586836),(1664,4362584093),(1665,9408852905718818726041),(1666,1004372544080191591),(1667,69826371133527),(1668,53332153114644),(1669,959366237774938265),(1670,959372835650085017),(1671,53332488675353),(1672,53332622835737),(1673,92919471218709),(1674,508960089911697440),(1675,1153027620231053373),(1676,761196308224721044),(1677,9408879915220948369577),(1678,122609573044256),(1679,9445881507354093740192),(1680,761196308224704645),(1681,1098996520873787525),(1682,9445881518899099844731),(1683,65894058146388948185825332),(1684,391843405828882440),(1685,1324087980348203017),(1686,423386199231766547),(1687,9371914347487110922366),(1688,9482770500696165826656),(1689,508962289807368260),(1690,604181237950603219490953248902),(1691,122105418783589787358388268),(1693,968373436425642131),(1694,1013416029299310728),(1695,1012660644244222222400554704913),(1696,121507578773645),(1697,8818336396986193051784),(1698,127008694296791),(1699,54432134520854),(1700,62129320009764),(1701,1144031959606591520),(1702,69826371084375),(1703,117654254493782),(1704,69826371051545),(1705,50033618206745),(1706,572017629976780822),(1707,30830486412040401280090116),(1708,67077793497165),(1709,47833118089224),(1710,69823350931481),(1711,30830043577577798159613956),(1712,8523620417),(1713,262463237744553761983627837444),(1714,1747451633954234372),(1715,10773389469341865779204),(1716,8523595841),(1717,2150158272886700134584118252052486),(1718,2435051291319650533380),(1719,1008926177124515936),(1720,262470492037476332790507159556),(1721,53332622712861),(1722,572013781216305199),(1723,122060220588179),(1724,73752924623181820545507388),(1725,116551789518869),(1726,968389931113570457),(1727,2150173130585465956269840052797468),(1728,1144013267573112852),(1729,2576128491062752248309297376059445),(1730,572024230469533775),(1731,47830702170132),(1732,1144038015041675390),(1733,119687567288493311217205314),(1734,13503521126143398363185),(1735,46733271146525),(1736,1035947774888738918),(1737,130305819279501),(1738,382841706011574301),(1739,981897982156111924),(1740,53332622876737),(1741,120960574496901),(1742,990909029970133125),(1743,8117526774614708363397),(1744,391847256133115929),(1745,69824827506713),(1746,1013398437112578076),(1747,77380661164111952570761376),(1748,314473646016356425058098823212),(1749,53332018872340),(1750,936857587298934929),(1751,1157565304919687264),(1753,84122707066913),(1754,262474119257666047147430658054),(1755,1013416030373093524),(1756,508960090381090833),(1757,9076766458802244731033),(1758,9408708777335999340706),(1759,87971199082632),(1760,77380661164108104280064160),(1761,81915763957782),(1762,436895898468089885),(1763,959354691828908165),(1764,382835107062530056),(1765,69826371108929),(1766,92364681658421),(1767,2292182188181057955849465059819566),(1768,59379802447925),(1770,1013427027099984005),(1771,9445746396615688069265),(1772,391843405828792327),(1773,423386199232012307),(1774,5645140587402198966357),(1775,103912372346909),(1776,689104075610579029),(1777,968391028141875336),(1778,968374535937269896),(1779,7342691439533838475398),(1780,69823350833177),(1781,68916630855267512113897604),(1782,2150170653798360943369593620054020),(1783,32038674276312695781498884),(1784,572008833883758630),(1785,35738289086512),(1786,720660063086321799),(1787,9076798001592157913238),(1788,144296838723706290810587421937615168020501),(1789,83015275585556),(1790,67623992074276),(1791,9003074083391570214949),(1792,6715430044946204893238),(1793,436884902144024601),(1794,1107989974220185766),(1795,119860593524764),(1796,55531914371117),(1798,15089914069593136472110),(1799,1108020211259728038),(1800,2150158270771006118245676865765422),(1801,436884902143983641),(1802,31133566390147655244570656),(1803,7248502869),(1804,35737685065760),(1806,122407539720160235898421252),(1807,69823350874137),(1809,6107603012),(1810,1643872141999194156),(1811,1013431976714305681),(1813,7248535643),(1815,53332622876697),(1816,123314603042287727302688800),(1819,7248240693),(1820,2150158270771006118243477641109550),(1821,9408965508355497377975),(1822,62126769553453),(1823,53332622417945),(1824,62129789706317),(1827,18777495598732707710884520403124232236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720568,get4 s2720568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x324058854117f1 0x5540828a668163 0x32405887f70352 0x6da058c71f0f7e) (w 0xabc08e820784aa 0x14862aa80a6855f 0x2c605380b10fd9 0x23ba38fc1f719a1)) (q (w 0xbac16b81ef135a 0x32408887870f1a 0x22ec08282f30666 0x2c42908bf9014e) (w 0x19642da85988163 0x1a543ff82fb0d3a 0x36d217dc68d0d5e 0x1ab42ccc6590b6a))) (q (q (w 0x10ec1cd804b0236 0x16d624484c90d5e 0x10ec2da82dd0b31 0x1324357839b0096) (w 0x22ec28f850d0956 0x122434682f311ca 0x79416442dd814e 0x148405882dc8593)) (q (w 0x2c43a0878e8163 0x305c3c540b18a42 0xb5a058c0a70162 0x3804185810511de) (w 0x295c51f8a670666 0x33642ccc2f30a46 0xd6c05745b59bc2 0x1a7606482dc815f)))) (q (q (q (w 0x148405880a70b6a 0x22ec08281548b6b 0x2c429085b50d5b 0x7c4035820e8b6b) (w 0x148434e85b483e3 0x3242cc87ac8b6b 0x16d429080a705ba 0x1ea428b8ddc85bb)) (q (w 0x2c429086ad1286 0x2a9c290869d05ba 0x37c37140b1814e 0x186435842dd819e) (w 0x16d611b82c08b33 0x1a763588d8d06e5 0xb1c11b80291acd 0x18fa356c31b0d46))) (q (q (w 0x1b6c56047418c32 0x12ac25380d501d2 0x1e1466c8cc48f7f 0x4443518601163a) (w 0x1ab43858bd90646 0x1bdc39682fb07aa 0x143456085150e66 0x1a342f58105094a)) (q (w 0x10ec3df825d153e 0x30ec264804b1216 0x3a46b142fb8912 0x12a4677869501aa) (w 0x12c12e82fb11d2 0x30ec45d84c91216 0x29c244868d05e6 0x2c2053c5210162))))) (q (q (q (q (w 0x29e05384891b9a 0x2282058c5230f79 0x17940f281f70b7e 0x2c435042fb8bce) (w 0x29e05385e90bc6 0x122623983bb07e9 0xacc4da88af150d 0x97411c87188a43)) (q (w 0x1ab65e689ac8bd7 0x2ec004812b0201 0x1ab615986ac8f7f 0x290a3ffc4830b25) (w 0xa141bb48918c22 0x22ee4d589d086ef 0x1d02472c06b0ea1 0x19443584979963e))) (q (q (w 0xad40e7822a9357 0x16fa508c2d1059a 0x299e30a8a4383ce 0x12aa54fc5fb1b9d) (w 0x9ec3a04b1d8046 0x119e0d184668e83 0xe925a5c54313ed 0x14344964a2f945e)) (q (w 0x168c2554bf98a3e 0x305e71286028b47 0x2c0a67cc19f1b71 0x11e42c94d398db6) (w 0x29d40f78c0a9acf 0x198c32e8a5917b6 0xf4c1e78d709817 0x36c60f48d629b1b)))) (q (q (q (w 0xb0c16283170399 0xa4c145822a9b9b 0xa4e0c9814a8517 0x34da6e7c28517d9) (w 0x4144554d37866a 0x1b746064dd38996 0x20844dd4ddd85da 0x99c3184de18f52)) (q (w 0x382e39983809c03 0x365270dc2a91259 0x9ec1b64e21854e 0x14d6309853486db) (w 0x364a01bc037084d 0xacc55c4427885a 0x33de1598cf69b27 0x389a5a6c4171699))) (q (q (w 0xe7c4b94e25834e 0x354e2478d5292e7 0x31c25ffc39b17fd 0x1a246fb4c718d06) (w 0x355e1ce8d569bef 0x29ea417c39d105d 0x2e5c5084a7b8d92 0x34d633e8d349423)) (q (w 0x36d24abc2d912ad 0x1b2c5724db5873a 0x2a7e2f18a9e95cb 0x36322fcc5e30bf1) (w 0x179429a4d8d873a 0x25fe0f3897e8a6b 0x20ba000c001055d 0xc946c742af808e)))))) (q (q (q (q (q (w 0x2a760bd8a9c905f 0x363e332866f05e9 0x389e0ad873907e9 0x1e92714c55d1825) (w 0x1e22716c78701b6 0x64693477f8efe 0x158c693c55d10c2 0xa0413d870c9c67)) (q (w 0x390e2ae8b9c9c6b 0x12ea722c0810f41 0xccc4ef4e498072 0xdd41b6837893bf) (w 0x392e21c8d5686db 0x393611b822f0c85 0x13c2131c2630455 0x393e2a5848f0d26))) (q (q (w 0x3342728c2a90585 0x183c19985cb0ce6 0x133c48688c1079a 0x1322486c6870996) (w 0x1ad4460860f149a 0x124446a82169183 0xbdc0db8d5f0dfe 0x9540108dd9046a)) (q (w 0x36841718d2910d6 0x45c61d82a71242 0xb1c117837a836f 0x1342674a4d862e) (w 0x172a092c12505c6 0x1f8c41f4e538892 0x395e06c87a69cab 0x103400a80190745)))) (q (q (q (w 0x204272cc3c90786 0xe7c4be4e5b8312 0xa9c5dd439d873a 0xfec1ff856892fb) (w 0x2eee09b82f48ad3 0x152c72ec48f0995 0x1b5437680ec8a97 0x12446ed40ed9876)) (q (w 0x376e142876c8ddb 0x397e07980f90f21 0x2bea5bdc70d16f5 0x3cc3a94e6181c6) (w 0x39961a685589cc7 0x399e333867505d9 0x1302734c123099d 0xda2260c4870ca6))) (q (q (w 0x3112735c219043a 0x6a447c435f86be 0xd7e316835e9cdb 0x2bbc5068333129d) (w 0x11a42c5462d822e 0x283631886c0929f 0x162a737c0bb01fd 0x10341d34e7188e6)) (q (w 0x18b429b84ce9ce7 0xeac5e8462d822e 0x39de0c187849ceb 0x15ea73cc5751a1e) (w 0x366c6f5451b8a36 0x39ee0ca88d29bd7 0xfd2076c6ed01d9 0x60c3e14e7d80fa))))) (q (q (q (q (w 0x284c3278dd29cff 0x2e5e5cb87c89ba7 0x146a740c50513d5 0xf3c47b451b88ba) (w 0x9742494e838c26 0x11b41d744938d5e 0xa64107447788ee 0x142c56a46af8ed6)) (q (w 0x3532742c5790aea 0xd4c35a4e878c22 0x398e07c8e629d13 0x215625d885502ad) (w 0x3a2e06e80cd0dc5 0x16ba746c72f0e05 0xe9a747c0210046 0x24a43d14e91801e))) (q (q (w 0x3a4e07e87649253 0x293c0ac80f311c9 0x34b62488d2c91cb 0x374a57ecafd10c9) (w 0x158c7214e958aaa 0x3a5e0be81489c87 0x8243c44e998222 0x7dc3438e049d37)) (q (w 0x3a7603587909c0b 0xf260ee83c90b61 0x18c274fc91d02b5 0x9b42e48ea1889e) (w 0x1b043368d8f09c6 0x13622e4c6830d7e 0x28a43368d8f8ac2 0x110c43a4ea38d12)))) (q (q (q (w 0x3a9658b85050a2a 0x3a9e45085d50ff9 0x1e74754c1890289 0x3aae0648105025e) (w 0x2ca2756cbd51085 0x1dc3a74eaf8ac2 0x179c2f285bc8e9f 0x1a2426c83cd1d63)) (q (w 0x7942e24eb38ac2 0xf342698df70b8b 0x3ad62b085e70bca 0x52407080470371) (w 0x3ac432c8aed028a 0x414099873d003a 0x210c0c38eb514e2 0x121c24a8a2910ea))) (q (q (w 0x17a46bb8eb30cda 0x20b442e85e7042a 0xf345f441b98ac2 0x17943fe88f705f6) (w 0x3a9444c42fb8d12 0x33a43de42fb85f6 0x3240c48dfa90bb 0x4cc39e82b31506)) (q (w 0x41442e88170262 0x2a0e28a86a490bb 0xb3455c830b10ea 0x2cec75581c50ffa) (w 0x1cf42f485e30566 0x226444181310266 0x23dc0238b2a97d3 0x384066814916e2))))))) (q (q (q (q (q (q (w 0x22645f48817028a 0xbec082818910ba 0x17941fb81b9111e 0x3a9c4568883105a) (w 0xbee24a84d88373 0x2a220dcc1b90f39 0x21760978d031d6a 0x136c6fb83cd0b89)) (q (w 0x171609785e70bca 0x171429b89fb0f79 0x3a9c0dc885d111e 0x6e6441882d115a) (w 0x1ad22e2cead102d 0xbac6fb83330a6e 0x21d405889c28bcf 0x198426c46b585f6))) (q (q (w 0x205c19287bc90bb 0x2c443a4be995f2 0x4cc269873d17d2 0x1ac41998cb10a0a) (w 0x17a42f186a31386 0x1ad46bb86890bca 0x5d40a240b18d12 0x2c40dc44d382e6)) (q (w 0x1ac2058c82d1106 0x14dc5a446b589a6 0x12a2058c1b90162 0x3840a241b992d2) (w 0x270e2a3857692d3 0x240e5e484351205 0x2fa6060830502c1 0x1b8a658c22702c1)))) (q (q (q (w 0x3a961fc8107021a 0x3a9e0e081c30ced 0x3aae42488b31065 0x383a658c0171961) (w 0x15745ed4e0f8cb6 0x3ac61ec84d89d5b 0x512759c55f129d 0x157c7584eb5830a)) (q (w 0x61467487689d63 0xd4c2cc4eb7828a 0x3aee2af8bd69d73 0x36465ce85d11b21) (w 0x172a67dc68919f5 0x3af634284d90ce2 0xeba75fc35105c9 0x196c42e4ec188f6))) (q (q (w 0x3b0e1a884c290bb 0x2b5a762c6811b1d 0x13ec2b54ad78cca 0x234227dc4db09be) (w 0x512763c5fd0bea 0x1c22764c149003e 0x252765cc1d166e 0x10c59e409588a6)) (q (w 0x3b365e981450296 0x12ec25f84f50a61 0x1f43b74ecf8cfa 0x396429584b89da3) (w 0x198c33a8c629da7 0x3b5e0cc8b909dab 0x25ca197c305065d 0x12bc25480430046))))) (q (q (q (q (w 0x170276cc1450296 0x52476dc045008e 0x2cc41bc4edd969e 0xab40228d629dbf) (w 0xb841728ec90292 0x1362770cae71dbe 0x1362771c6690cea 0x20ea772c3a5074e)) (q (w 0x24741684ee7814e 0x3ba615e830b063e 0xe54775c2b91725 0x1a3c54f4eed981a) (w 0x7441074eef8d22 0x3bc60ce814883a3 0x24b274ec0751d39 0xc6c1604ef384a2))) (q (q (w 0x19c46ff82c69deb 0x17cc6438c150192 0x19e435286a30a0a 0x26b45084c15877a) (w 0x159c2b28d969bff 0x1f9430887629def 0x3400b85dd0baa 0x6fc5344ef98026)) (q (w 0x5c3a14a698386 0xb5277dc013001a 0xc7c3e4891d0cfa 0x6f40e0830b0636) (w 0x4c00b800d0e8e 0x3bfe18f83749dfb 0x29a2780c5d50e85 0x14143544a6987ba)))) (q (q (q (w 0x17743a94f038976 0x1d145258f058f8e 0x1ec41618651182a 0x3400b80c901f6) (w 0x17743a14c158026 0x6f40e08cb49e0f 0x2e2452886a89e13 0x1f1c2ee87e50bea)) (q (w 0x3c243d888370e8a 0x29c3a38efd182a 0x3400b874d037a 0x3c0a41bc7870026) (w 0x1d0a60ac3ab0b4a 0x3c243e44efd8bb6 0x1d34562801a9e07 0x5c009800d0ec2))) (q (q (w 0x20dc3ad8787148e 0x20de0098017001a 0x7340f48b4f05c5 0x1f3c38486f70db6) (w 0x1c4c1434b4f8fbe 0x30a785c18b0e27 0x123425440c381aa 0x122c2f0892c9e1b)) (q (w 0x3c3e3ef87cf0ca6 0x2d3a62ecc5d0035 0x25dc6798b1b01a2 0x3984192851d10d6) (w 0x32462e4b4f854e 0x3176009800d002e 0x4e462e8c4f0f8d 0x5c15382d90f0e)))))) (q (q (q (q (q (w 0x2d3c00d4f118026 0x1f9469e8a670fae 0x165c3e385dd0102 0x3400b8c5b0e8a) (w 0x317441b87870026 0x1d1c7888b4f854e 0x31760098017001a 0x5c0068b4f0e8d)) (q (w 0x279c3d24b4f8026 0x1bba62ecc5d054e 0x1aea377c7c71df2 0x3be6318840d09ee) (w 0x14a429584690819 0x2912788c58f0b22 0x15742068a458a56 0x3c463658f110ac6))) (q (q (w 0x1f94789c55517b1 0x291c3ea8efb0bba 0x4c00b800d0ec2 0x20dc3c385ed0fce) (w 0x33f262ecc5d1e2b 0x1b341c8858f0616 0x1f5c29b87530352 0xda446688b918fe)) (q (w 0xd443558221044e 0x29c3ad8a470ec2 0x7040de8cb50fa6 0x4c0068787106e) (w 0x26ba1b4c7c9002e 0x12a267ec4a90616 0x32467e4f17935e 0x6f40e082d3172e)))) (q (q (q (w 0x17743e34f198f92 0xb2c4c28f049e37 0x5c33d87450a2a 0x32d43e98013001a) (w 0x3c760e081bd0f0e 0x47c1938f0f05cd 0x195c4d78b1b03d2 0xec4254801b12e6)) (q (w 0x3c741668acf0192 0x3c6433d8745166a 0x291c3b087df0a2a 0x32d43e980a70eb6) (w 0x7040de8c5d0f92 0x1e1c0098017001a 0x2b3e2108ef885cf 0x164460f8ebb0b1e))) (q (q (w 0x1f5c0d486cb0ac2 0xda43a8868105ce 0x29c3ad85b30442 0x1e1c41b8cb50fa6) (w 0x7040de8c5d0f92 0xb9e0098017001a 0x15ca377c6ef1e29 0x1d142cb85471792)) (q (w 0x1f4c28a8f190cf6 0x6f40e087c9196a 0x34009801705ce 0x11647824c5d8f0e) (w 0x5c5a785150ae6 0x2d3e1738013001a 0x2d3c3ea83cf1cd1 0x3174173854705ce))))) (q (q (q (q (w 0x5c37787510bda 0x1bbe41b800d0026 0xa9c3e389171989 0x1f5c0d483691e2a) (w 0xda63c388370dde 0x307c2c78acf0b21 0x29c3ad86810ac2 0x1d443658f110fa6)) (q (w 0x10c42d9822106d2 0x1bbc3eb81a905ce 0x5c0068787106e 0x15842c842e78026) (w 0x6242bd43698d96 0x1f245cd82d48ddf 0xd261a48b72922f 0x2b3e1738f010fb9))) (q (q (w 0x2d3e2df8bbd0b79 0x5c009800d159d 0x19f471687d2959f 0x3240de81c105a6) (w 0x2dce3e48acf0276 0x1d1c5668a510b5d 0x29460098017001a 0x294415f8c1516b1)) (q (w 0x17d45b980e10e8e 0x3240098017001a 0x14245d24a51959e 0x22dc11483f916e7) (w 0x103c2148bf3090e 0x1d8c2d885f30c16 0x173433c83bd0faa 0x374066874718b6)))) (q (q (q (w 0x3400b821b01c2 0x1f3c0e181bd0026 0x1e9210dc0c90fbe 0x16c42f986a90a3a) (w 0xb5418581c3077a 0x8a60de81c10cf6 0x1f4c28a8d791361 0x19ec16a830b0452)) (q (w 0x29443ed821b0f92 0x70431b80c9159e 0xb0a10dc1c3037a 0x3bf2114c6510d3e) (w 0x1a7e0098017001a 0x5c0068efd0fb5 0x2f9c3f348b78026 0x2d0c3b187cb05d6))) (q (q (w 0x4c00680170ec2 0xccc7014a51837e 0x1d845288cab0f62 0x35b408581090eb6) (w 0x4140218e8f1b9e 0x7040d081450296 0x17d456787cf037e 0x5c006821b116e)) (q (w 0x1aba528cefb0026 0x5c00681bf037a 0x29443e68efb0026 0x67c0a246af80c2) (w 0x86c56781070d5e 0x86c5678107028e 0x2a542ea87dc94a3 0x67c6b68045008e)))))))) (q (q (q (q (q (q (q (w 0x2d0e3e78145028e 0x15e431e850915d1 0x1abc231845f19f2 0x1f3c021813f0dc6) (w 0x3bec5288b430fbe 0x86c45b85f5159e 0x1abe0c4814a827f 0x4fe10d8acf027e)) (q (w 0x2b3c09f8e8f0d5d 0x4fe10d88b70bea 0x86e0e48a0915f5 0x245a357c56113d9) (w 0x704185831b063e 0x3c6245bc1bd0026 0x6c3e98523057a 0x245e00680170026))) (q (q (w 0x29a41ee8d8f0b35 0x198432d8eb10442 0xb2c4c287448b37 0x1f4c29189170cf6) (w 0x4c00b800d0036 0x156c294858e8597 0x141422187da922f 0x1a2c504c6a51496)) (q (w 0x1f9c3468a0894a3 0x2826165830b0d02 0x12545048a511d4d 0xb2e18582cb0cfa) (w 0xb4c0648d870035 0x3c243b281bd0382 0x3433e82cb0faa 0x19f45cb80170026)))) (q (q (q (w 0x3415e80a70e8e 0x402504c013002e 0x5c5cb82cd0cfa 0x4ec15e81bd001a) (w 0x34504875b0596 0x2e5a080c013002e 0x40417387dd0b36 0x18dc15e813f0fae)) (q (w 0x34504875b0596 0x2852080c013002e 0x1aa2165c523135e 0xccc545459b894a) (w 0x5141ba8761020a 0x6fc0e08187190a 0x28260098017001a 0x2946142819d06f5))) (q (q (w 0x14143f386cb1a3d 0x17d452586a90d1a 0x289a534c13f0fae 0xccc1a887e70d96) (w 0x32143b04a27960a 0x3400b80130636 0x2ba61998c82959f 0x2b3c34181c11776)) (q (w 0x4043d8874d0636 0x4ec00b81bf001a 0x70600984c5106e 0x20dc0e087e30fcd) (w 0x4c00b800d0e9a 0x19e41de85b08383 0x292c35187db0be6 0x1f9c34681c3037a))))) (q (q (q (q (w 0x5c00680a70e8e 0xc943d247db8026 0x4043d887db159f 0x1f6e0098017001a) (w 0x2d0e0d48be10ec9 0x2e5e29585290819 0x70c0df84451ca5 0x6c5a18f108387)) (q (w 0x4043d8813f0fae 0x7040098017001a 0x29c3e941c18fb6 0x3478041c18382) (w 0x138a3edc013002e 0xccc33686c11d42 0x88409a8b05144e 0x4ec36585610d02))) (q (q (w 0x3400b876305ce 0x18dc15382d90026 0x4043d8813f0fae 0x5c00681c10eb6) (w 0x138e3ed85ed0026 0x20dc070831b1411 0x1ec43e984e30e9a 0x4c00b800d0202)) (q (w 0x282406c87a489c7 0x1ec43a6831b106e 0x5c00680130202 0x4d41ae86c08bdb) (w 0x5c5948eb10c62 0x27b424a82210026 0x4ec36586810ac2 0x7043ad84e30c6e)))) (q (q (q (w 0x17b40098017001a 0x2e5a110c13f0fae 0xda43ee858f0386 0x8843c382e70352) (w 0x158427185ed0d96 0x1d6c09f87d70d02 0x4c00b800d0382 0x41476187608387)) (q (w 0x88663d89ed1976 0x29a44e88d851b05 0x1f4c2e687450bea 0x1a3452387610442) (w 0xb9c0d487dd0d0a 0x1f5c3ef87cf0f0e 0x1d6c08087b1027e 0x340e187e70382))) (q (q (w 0x31a4110c013002e 0x4043d881c30fce 0x138e0098017001a 0x1a6c2f6c52919a9) (w 0x89c24a86791d4e 0x31fc2698bd8844f 0x1f4c07085cd0ec6 0x1ec40e187e7044e)) (q (w 0x4fc3eb86890202 0x1d6c27187610442 0x3400b80130382 0x1d145678a4a827f) (w 0x70c3f3868d027e 0x4c00681010f62 0x387c3a6413f802e 0x4043d881c30fce)))))) (q (q (q (q (q (w 0x5c006813f106e 0xe9476241018026 0xfd209fc101074e 0x137a0e0c4d91a3a) (w 0x70e08083a7074a 0x2e7a110c5371dc9 0x17ec350422795d6 0x1a6e29b857489c7)) (q (w 0x36b23c3cdc30975 0xd443b047a588fe 0x88448547cf8d12 0x3c043b186110f9e) (w 0x1cb45a742218202 0x19f425c47cf8e6e 0x1d8c3428ee48fb7 0x404179853718fe))) (q (q (w 0x193c4e842218442 0x118c73e876a8fbf 0x4041d283a308ae 0x15e40c18e069413) (w 0x15846b78a090a6e 0xff420182210ea2 0x702504c1010812 0x70c082814900c2)) (q (w 0x1a041d383a50746 0x35bc50487650312 0x102411087510ac2 0x70608083fd0806) (w 0x4041d383a509b2 0x70e11087510d02 0x35b2110c0610295 0x52c0a28edd0216)))) (q (q (q (w 0xe6404c81890b2e 0x17543b1821b1ade 0x70c5bf85f50e86 0x40420483fd0806) (w 0xa0c29f892c8217 0x190c2bc850904fa 0x67c2318cf908be 0xc8c0e38dfc833f)) (q (w 0x42c3b5421b93de 0xe6439e8d6f033e 0x70c5bf85f51c6e 0x40420483fd0806) (w 0x1e940c2876a8217 0x334c08083a3074a 0x70c5bf87430216 0x40420483fd0806))) (q (q (w 0x149429a410b8192 0x1aa431e81c70d1e 0x17d459d8e371496 0x1b2c605419f864a) (w 0x17540cf876284fb 0x2041fa801b08ae 0x1d1425d810b19c2 0xe941d183990bb6)) (q (w 0x4041fe84030812 0xc94354410b8e86 0x1d142fa85050036 0x1d12085c10b0cf2) (w 0xfd422b85db033e 0x12fc00d80ff0102 0xe9c1d283a30732 0x4040858743057a))))) (q (q (q (q (w 0x67e2ed8b5e8217 0x1d0c08585d50ec5 0x70c0538b7e8217 0x4041fe84030812) (w 0x267a085c10b0e8e 0x2b3435481c50616 0x234c3b0819f0bea 0x14c43d2876b0322)) (q (w 0x1d9428280c91736 0x19f431084b9097e 0xe941d180a70e8e 0x10240e18b7f074e) (w 0x1ec408083fd0806 0x276a085c7430216 0x24b20cfc32501b2 0x144418a832712f2))) (q (q (w 0x196c3e241c38a4a 0x157c63642838cc6 0x1cf62ad8c6c8733 0x13323a2c1a911fd) (w 0xc9c351476b8c9e 0x375a3d2c70d153e 0x12fa241c6cd0906 0x16452c47c581f2)) (q (w 0x292a02cc2b3152e 0x1a344c38d850386 0x3dc3ad41c38bea 0x4ac3ad48ff81e2) (w 0x3ec6034a09824e 0x1ac03a875a944f 0x2b3e06686d894d3 0x2d0e2cb85e11c29)))) (q (q (q (w 0x30ec08e8da1000d 0x165c2f08bb6823b 0x2e74007810a96ff 0x11cc6098019172f) (w 0x36344e684c8973f 0x229c2ed889f0bfe 0x1a3c32784c5115a 0x34440186a90d4a)) (q (w 0xc9415e8d8101c6 0x174c4584ba58a3a 0x173c44f4bb78bea 0x1aa44018ba5176e) (w 0x15ea2e7c51d064a 0xf47244ba58a32 0x2eee2108484976f 0x292a5dec3250f85))) (q (q (w 0x3346af4be78ca2 0x22bc15c822a980f 0x22c44bd889e9817 0x1a24027813498bb) (w 0x138475883f50176 0x14a45bb8aff1b12 0x2bfe24a87e71222 0x6545f58b6b0289)) (q (w 0x2fae5c0883296d7 0x24a465289210ea2 0x32424a81c50f46 0x320e43d8c5b0072) (w 0x34760648bbd058d 0x1f0c3a883df16d5 0x225468e881d01ea 0x714641813b15fe))))))) (q (q (q (q (q (q (w 0x32422183bd0cf2 0x2bfe43d8c5b0072 0x2dae227845109b5 0xf8634283e11439) (w 0x2edc2958529001d 0x2ede2d588a6943b 0xfec1ff856b09b9 0x2ede5db889e8ad7)) (q (w 0x200a5d4c67d1751 0x35244584c838bba 0x320c2ea88a71a3b 0x2bfc401889f038a) (w 0x347e2958d6695ff 0x359e11c823306f5 0x3472472c8e502a9 0x38144538d1d8bba))) (q (q (w 0x7540e7889f015e 0x35e640181c50fce 0x1f0c06c8325058d 0x35e66bc81c5103a) (w 0x1f0c0658d1d1abd 0xb8c1c6817b1d92 0x2844152824d0512 0x21a40da80c905a2)) (q (w 0x2bfc4448117038a 0x75444f8d791066 0x19f449887510082 0x6d2508c1d310f6) (w 0xb8415282d10192 0x2844199867d022e 0x35e44198aff1112 0x2d1c35341b590f6)))) (q (q (q (w 0x1b8c17083f90ca2 0x153406b80cb008e 0x361c0a48aef0aa6 0x22b4199817d19ca) (w 0xc2c44f811710d2 0x2cec20c8b2a8d4f 0x37642e988a7176e 0x7140a281490196)) (q (w 0x2bfc444889f022e 0x62469883949423 0xc2c62e8a1102f6 0x26b414487c30d4e) (w 0x20cc0ea81b50fce 0x71457f88891af2 0x1a9e24c8ba8836b 0x1340a48173099d))) (q (q (w 0x2f1c6af81739bb2 0x33406e83230626 0xb8c490897704aa 0x6d440e82a71b42) (w 0x45c0e28869115a 0x35e44198aff1112 0xc9c2fe86a8836b 0x6d60da88029423)) (q (w 0xa1a5a3c2a71de9 0x1b84388811515ba 0xdd4128870b042e 0x320c4584ba986f6) (w 0x2ac44704bb78bea 0x94438586e1022a 0x61c6b3837b06ea 0xb1c27780dd0836))))) (q (q (q (q (w 0x207418d82ab0552 0x2edc44f880303aa 0x22240e28869115a 0x4560da884915fe) (w 0x1a8c5dbc31f0f85 0x6d44248651022a 0x6d45db8848822b 0x2edc0c3837a976f)) (q (w 0x2ea25dbc1b51092 0x227c62e863716a6 0x71443488ad03aa 0x82476480cb1006) (w 0xc7c0c9811116ba 0xcbe19786e498bb 0x20745db8c5d0f85 0x6d442481151dea))) (q (q (w 0x45657f8889038a 0x24b455883cf0991 0x8cc20d85110e16 0x1c7c35186a5114e) (w 0x22b415286510cae 0xcbc3a841b590d2 0x73c0e98a270c3e 0x6d477a881d0566)) (q (w 0x714419893b16ba 0xccc1b581150f46 0xc7c1bd837504a2 0x6d657f888910f6) (w 0xc7c1b582d91d55 0x90c01b41b5836a 0x1f0c0da8802806f 0x6d40c087c2836b)))) (q (q (q (w 0x90e01c8d20836b 0x24a2197c61f11c9 0xcbc6db80c91242 0x21ec0e281a90486) (w 0x4543d181b51092 0x20742e787c28487 0x22241218895041a 0x4543d1887b15fe)) (q (w 0x45640181b51092 0x6d618f819706f5 0x1f12121c55b1945 0x3d425e432f877e) (w 0x15ea264c67d0932 0x3fa2e7c515117a 0x288426f87b1025a 0x24446ce84bb0cb6))) (q (q (w 0x187e1dc84950a56 0x1f161fd84050a61 0x3a472c5410ae9 0x365a494cb7707b2) (w 0x111e27984470842 0x141428e891d0979 0xf0c635493b8946 0x2ac62948d968787)) (q (w 0x11ee23d84711b2d 0x1ffa57fc0a71019 0x4a43d847ff834e 0x2043f44b77825a) (w 0x31766ed81b4976f 0x1f3e68a8b3f0f9d 0x365a635c00901fd 0x156c23cc46f08f2)))))) (q (q (q (q (q (w 0x2012672c58f0b26 0x205440d8a3f1ba6 0x34763f485dd0aaa 0x1e9454f85270d41) (w 0x1c5c3a583530696 0x1d2e346871787f2 0x33945248d1f1561 0x33960c1891c9563)) (q (w 0xe3a698c5f51689 0xe3a6bcc6bd1c02 0x158c6cb4d819dd6 0x1fa26c1c4f30a56) (w 0x250c1b4429b8536 0x242a6c4c36b1022 0x2ac26d6c91502ea 0x365a558c8111286))) (q (q (w 0x3b4c6cb4db78772 0x366c5bb4dd78cf2 0x381677b88e69c03 0x1e2a5f1c68917c5) (w 0x35146cb4e158312 0x11a46cb4e2d88d2 0x394e21085291c93 0x11a4602cc051021)) (q (w 0x108428284571b2e 0x39f62238b29101e 0x203c73e85291809 0x111c28284571652) (w 0x14b427a84d89cfb 0x203c3428e2d07ba 0x111c73e880d014e 0x226c4034e7d8842)))) (q (q (q (w 0x3a8655d88b49137 0x2acc753c3511229 0x20145e7881d1d57 0x315c4084ed397c6) (w 0x115c240847d0ede 0x365c27a8ed29dd7 0xfb4775842108d2 0x13d62828e7d088e)) (q (w 0x1dbc5e7846d1b2d 0x15ec466818d103a 0x4bc40284f51022 0x141422b83ed09b6) (w 0x1bba1f6c421088e 0xfb43c5850508ae 0x16f4157814a888f 0x1a844e885fb0a6a))) (q (q (w 0x12bc3278653091a 0x2c6c50881910952 0x14a440687a91042 0x11fc6cb876f09ca) (w 0x206c223881108d2 0x205421085051012 0xabe1f6878b1cfa 0x11f43b7862b1021)) (q (w 0xfb43c582af0902 0x232a157c50508ae 0x394c40643ed91b2 0x3014157880f014e) (w 0xabc407850508ae 0xdde1bb876e855f 0xfb6224844507d9 0x204c3b785f510c5))))) (q (q (q (q (w 0x115c66a844788fe 0x18441b7446d855e 0x1e2c67f87a886df 0xfd227ac0c901f2) (w 0x15ec22b84631da2 0x3c5c25388210756 0x148c18f819b135e 0x69c19983768c57)) (q (w 0x19d403b815905de 0x35dc5f1812f0216 0xc7c0c08ea1100a 0x203c2b0868107be) (w 0x23a440e4377814e 0x148c18f83770ddf 0x14dc5ec881c86ef 0x3a844028cf11a06))) (q (q (w 0x2054053880f06ee 0x218e4108f1686ef 0xf64352868b1755 0x14dc40e862b0d02) (w 0x1b4c0cd857511d2 0x18dc1b583771022 0x148c43180a7101e 0xf743154377863e)) (q (w 0x18ae053880f06ee 0x3a844028d030ddd 0xddc1ee862b1022 0x148c43180a7101e) (w 0x24f440d4377863e 0x1fa2315c8150bba 0x3bc5e246ef8bba 0x218e5bb890881df)))) (q (q (q (w 0x27aa465c5491b95 0x15246884bc58a92 0x13641e685bc980b 0x2062678c4870ca6) (w 0x1340f54d1191ba 0x2fbe03b8bee9b97 0x32da729c54915b5 0x18ac3f44cb787f6)) (q (w 0x124e24986b28c57 0xdea73ec4790b15 0x17ac4854ed38342 0xbcc47482f70d42) (w 0x91c04545eb8d1a 0x3be62a18b909dd7 0x14744f88ce5193d 0x327e3d4880f014e))) (q (q (w 0x154c4968a671b69 0x13342fd864d0d1e 0x26bc35486a50996 0x163a4d7cb1b1422) (w 0x26bc28288c31c52 0x20743658da70616 0x1f2440b8809147e 0x2014082880f0082)) (q (w 0x327c4088159158e 0x206c00487a917ea 0x163a4d7c06b0bba 0x206a5fac591055e) (w 0x14742ee857b08c6 0xdac4a1817b0f52 0x26be4d781a50ede 0x13b627680b30561))))))))) (q (q (q (q (q (q (q (q (w 0x312a5c3c681170d 0x4c41784c4b87ca 0x128264fc6890576 0x2072250c29f0d9a) (w 0x1a0429b8ce59172 0x20141ef84df09b6 0x2aca6d3c4951702 0x20741a889150dde)) (q (w 0x2e0440286810d0a 0x22e44024db5892a 0x36d463685371702 0xabc3c34e29892a) (w 0xee440883f50312 0x38a440e8ef71b1e 0x4140278db518da 0x12541ef878b1b4e))) (q (q (w 0x20741a8862a9b1f 0x137c26d86810a6e 0x20146c78863025a 0x12540048b8107be) (w 0x218e07c8aa48c57 0x2fd2552cea10f51 0x369e2b08d8f8d96 0x1a446dace091bdd)) (q (w 0x2b344e886a914ce 0x1fa42ee881b0bea 0xfd41ee88150b2e 0xefc28282af1026) (w 0x3e44028e0118b6 0x205c5bb812f003a 0x322c4e84b77976e 0x305425d8e090a0a)))) (q (q (q (w 0x18ac0e04c8b8756 0x125447380f901e6 0x322c59d41c196ee 0x184c0e085f5168a) (w 0x381420788171012 0x7062cb8b77092a 0x8e410b8b1b0f51 0x1a3c28486a50d42)) (q (w 0x20241eb87590e2a 0x54c0bd8b3f102e 0x27ec48e4c8b881e 0x2a5412c81c11916) (w 0x38145db859711ee 0x2a2440884a30d56 0x137c1e688e70a6e 0x70624a8b770d02))) (q (q (w 0x137c0e083dd1029 0x7065bb84950d02 0x12fc25c8e811239 0x70440986791cb2) (w 0x20443408c5f0946 0x239c2b285371512 0x33940e0cb77092a 0x1b345584c5f900a)) (q (w 0x15245528811100e 0x70440e880518be 0x3e431583a49563 0x2edc3e48de302ae) (w 0x12545bb868909be 0x1372558cab1176f 0x245429b8ab30d0a 0x2edc40283511172))))) (q (q (q (q (w 0x70440e8b77092a 0x27043d441c19562 0x303c3c549c18a0a 0x2ac628285370382) (w 0x157c5bbc52b1b2d 0x2ac62798ab11022 0x12ec2ad855f1b6d 0x8d42d74bb79562)) (q (w 0x24b430086a30b5f 0x15d44678b510a12 0x242c12e81890696 0x1a345db881105e6) (w 0x12ec33c83ab1026 0x202429b8ab1097a 0x7043c58495102e 0x35dc72988049563))) (q (q (w 0x1e2c31583bf0f62 0x18ae4088ab10382 0x303a5dbc1950bd5 0x12ec2828c0f8a92) (w 0x7043c588110c56 0x24b42f086b08c57 0x204c2cb85ff146a 0x1a3440b880918b6)) (q (w 0x1b3414d864a8bc3 0x153c485860f1566 0x201c4c385f30bc2 0x23a455d8315064e) (w 0xf8440a84310f52 0xabc2948d97092a 0x102214dc62b0a0a 0x24a41df85030182)))) (q (q (q (w 0x13746368409892a 0x12ec32d865d10ba 0x12543e4829b097a 0x178612d829b9562) (w 0x14ac40885491381 0x7043c5829b0bc2 0x704729878a8537 0x15d40d08bb68bc3)) (q (w 0x2014344856a8c57 0x204435584950bc2 0x27060f28a948ad7 0xccc1a888051956) (w 0xf3426e853705e6 0x187c32d8663102a 0x204c488890908e6 0x12541fd856b1bae))) (q (q (w 0x1b3468f456b87fe 0x64c18f8a368c3f 0x70c40d861f100e 0x204c3c588171012) (w 0x12541fd8dd70f52 0x51230fc1c107fe 0x7043c5861f02f6 0xa6c2b581050192)) (q (w 0x24260e08e148c3f 0x512315c51d0c55 0x41430f88111212 0x3240e0878b0ad6) (w 0x44635456b8536 0x1a242f088048c3f 0x514082849509ba 0x1ea40ca829b0192)))))) (q (q (q (q (q (w 0x140a2f0c1c10f16 0x18aa484c4b91bce 0x205c3d485e10a6e 0x365a2f0c1c10f16) (w 0x2012558c55b0abe 0x41408789ed0d12 0x5f40a281c10f16 0xa6c0e080c90f16)) (q (w 0x15ac2f088111562 0x369c40e429b8f52 0x1e2c0bd8e5b0536 0x14743d4456b8382) (w 0x2ac634b8baa8bc3 0x38b423e8bb79b2e 0xbec2c5844508e6 0x207434085610d96))) (q (q (w 0x178440844458536 0x31ae282844518bf 0x317a645c2311dc1 0x32ae14d881d0ac2) (w 0x384c1bd83411c21 0x4fa672c1a116ba 0x31b461284bd0176 0x317c34084951512)) (q (w 0x32ac14d881d1036 0x1b1c73e413f8a0a 0x32ac282829b103a 0xffc09f8c5f1b6f) (w 0x12ec27a8e6e827f 0x206c2fa8b590756 0x20445448db7020a 0x12543d48abb0a3a)))) (q (q (q (w 0xffc0e0829b103a 0x204c63588070a0a 0x25a09fc13f0cf2 0x391c672426f84de) (w 0x1a5c204878689eb 0x4fc3e485051252 0x7043c587a90326 0x31b417d8c6b100e)) (q (w 0x2a240828cab0d02 0x317c24a829b103a 0xdd430789a6827f 0x204c55d88f70d4a) (w 0xa6c40e86810886 0x10265948815027e 0x358a4d3c52916ed 0x2dde2cb8b391dba))) (q (q (w 0xbb2567c0dd159d 0x32ae34186c50cde 0x1aa432680ef1d8d 0xa9c43580d10d4a) (w 0x10cc4814db7864a 0x4ac09387469207 0xc0411e82628e8f 0x374010892084c7)) (q (w 0x77c217430193a6 0x1e5406c87b483bf 0x375e01183b293a7 0x21e1e28087085d) (w 0x34e6083810d1a71 0x41e083810d0db5 0x379e1a083370dbd 0x1eca24fc49f12bd))))) (q (q (q (q (w 0x1d4a4afc839063e 0x4043f247538216 0x7741e385b09c03 0x64c77f43c78cf6) (w 0x19ec0ec86069c0b 0x2bc4d689a283b3 0x4ac53c46078cf6 0x26d45168a869347)) (q (w 0xc6c4f94a798566 0x2a1e2a189fa93e7 0x21b440789e70f69 0x384605387f293cf) (w 0x29c4074e138fea 0x14345904e15901a 0x139c4b64e298916 0x1ac4129863b087e))) (q (q (w 0x106c58683730d66 0xc6c474868d17aa 0x3cc07c84029c8f 0x14a429583ae9cfb) (w 0x3a4e07a8e929d03 0x1aa412884151259 0x307459b837b06ea 0x11c02289ce9d43)) (q (w 0xf547468206939f 0x204c583881a840f 0x133421c820687ab 0x195432982e105c6) (w 0x1a7420d88fa840f 0x139c34688e90d46 0xbcc21f868d0d4a 0x3c6c3f2469d922a)))) (q (q (q (w 0x1f9645f81018202 0x22dc18d867d0f91 0x5c18f801a916f 0x1f345748013001a) (w 0x32b447b48fb906e 0x13408e4ae9952a 0x2bbc46982e51d92 0x1a04357404d822e)) (q (w 0x1b2c2b08a0c823b 0x1a245e6835d1a36 0x193463386c48d5f 0x8cc3514a0d8d16) (w 0x242a119c31d06e6 0xd7a577c2f304ba 0x4bc504435f8d96 0x24c633e89309413))) (q (q (w 0x39c2656c0fb1d25 0x19ec1e44d1b8a56 0x3a360d483688793 0x1cf2749c6971d59) (w 0x159c1f6473d8936 0x181e1ad860687db 0x2502756cc891bd5 0x11cc71649418256)) (q (w 0x2dee2f28b7a9c5b 0x39e253cc36514f1 0xcec76f4e798a86 0x3b2e58b8eca9d8f) (w 0x25a750cb171d41 0x99605580a304ca 0x3b7e36681a9183d 0x129c2548b17198d))))))) (q (q (q (q (q (q (w 0x17162f185c4998f 0x6a476f84f31245 0x61c18e8ee09def 0x2ffe0118bfe9df7) (w 0x2ab634183611559 0x23ee3f288fb06c1 0x1afa77ec46f08a9 0x1cfa77fcdaf117e)) (q (w 0x8dc4bb4f018462 0x261a782c3230e7e 0x1a3454f87a50a4e 0x149e383874907f2) (w 0x1d821b1c21906c5 0x1d261d283a719f6 0x139e34784e70d49 0x31c23d2c22f0b51))) (q (q (w 0x87610e82230c62 0x20e267dc0af05d9 0x1a344e84ee79dce 0x18e421b8b7a9e13) (w 0x242c2b98a3504ba 0x1f942204f0f85e6 0xc9447a4f118d92 0x4a4096879091eb)) (q (w 0xbe417b82e09e2b 0x3c6607b82cc85f3 0x3c76340856118d9 0x138a1f7c43907dd) (w 0x10d448544e3882e 0xc6c35c4f1f886e 0x1f407d815a8d73 0x514376800680fb)))) (q (q (q (w 0x6240a489cf1d92 0x3c8628a851d0a86 0x2cc57382fd0cb1 0x1bcc36f86d5055a) (w 0x2d14012823717a2 0x17b2059c5970b56 0xeac05942fd892e 0x524616806107ea)) (q (w 0x65461645ed828a 0x130628284c0985b 0xf9a36ecaa10db9 0x10c4e74f238ba2) (w 0x1b8c6c58e84939f 0x254a6c5c0070db6 0x19f407d8863005e 0x3dc0788a2e92a7))) (q (q (w 0x19745cc4a2f8566 0x3a160968ca69733 0x237a4aac2b312a9 0x127454448df86a2) (w 0x32f445c4f258252 0x115c3fa85db0e72 0x16c41283f51112 0x21f44a281591952)) (q (w 0x3dc3ad806d08ae 0x247c0e8473981e2 0x2e920e8c357015e 0x14fc29c83f915aa) (w 0x2dfc23243579c62 0x32462d881315d2 0x205408283cd028a 0x10d459488e709b2))))) (q (q (q (q (w 0x307459b85750a6e 0xa6c40e86811136 0xdac40b813f092a 0x203a232c80d0342) (w 0x20125d2c4651a1e 0x24742bf87c910aa 0x2034282851d1b36 0x32f65a587e90102)) (q (w 0x10b6125842d0c19 0x38c63008e090e7d 0x15d447481670bd5 0x59e2a085091c9e) (w 0x1ccc3ae8ae916f1 0x39bc01c85b08bd7 0x19e462d83bd0b2a 0x274431c8813169e))) (q (q (w 0x105439b872d0bd6 0x1a9435082390be6 0x7042628809102e 0x2c1440240398536) (w 0x1944506833306ba 0x20541e6853d0072 0x10d459489ed09b2 0x31ac64b85750af6)) (q (w 0x1a040e0878b092a 0xe62b5829b103a 0x1ea22b5c46318ad 0x250c6c745958306) (w 0x1fa22f5c811100e 0x1d762fa88130bb6 0x1b1c47e4ae98d52 0x31ae14281b498af)))) (q (q (q (w 0x11c409876b1495 0x1c2c0648513190e 0xcdc08882091ab6 0x27fc702827b0502) (w 0x31ac3b78e250f16 0x258a64bc809102e 0x1c1c5654d8f834a 0x393e0d08b0a9597)) (q (w 0x3c9e2fa8b7315a9 0x158c70a89111b2d 0x1af4360866d0ac2 0x1a0c3658e9314ea) (w 0x1a443f04f2986ba 0x17d45b9892d1596 0x3cae2a0891a8fc3 0x3032796c3c50975))) (q (q (w 0x63c4fc4f2f84e2 0xfec202852c9e63 0x18c44c886c49e67 0x3cd66b3873e8d8b) (w 0x201c3d48abb18f1 0x3cde2ea87e898f3 0x351e08885551a8d 0x1a79cc0611ab5)) (q (w 0x1b2c74940079d92 0x309e28e8c269e77 0x93c129821f0d41 0xd045bf83790c06) (w 0x1d5c5ae8c1d125a 0xddc3d4421f8e66 0x203a127c6ef1036 0x93c406829b154e)))))) (q (q (q (q (q (w 0x70465e880e8537 0x1d5e127880d0f16 0xf4c6968d73000d 0x23142a181110412) (w 0x117427a40078342 0x226c60e84590a7a 0x203c09f846513ee 0x202440b8b5d000e)) (q (w 0xdac40a81a1101a 0x1176750857a800f 0x1a232c51d063e 0x20443ab824f1e6e) (w 0x6040ba8374800f 0x2aec40786a50ed6 0x14144d38eb10f52 0xa6c40e8683000e))) (q (q (w 0x7aa0bac24f101a 0x138c116876b0242 0x10245658c71101e 0x12e40bd80290cba) (w 0x16344518e2b1676 0x183c12c86130756 0x23dc583846d0bea 0x204c40d8597152a)) (q (w 0x205c0ba8cd518ae 0x1c29b82d91012 0x93c406829b103a 0x48679b88150f92) (w 0x32404081450f15 0x163425d83f502f6 0x2c1c23687e90756 0x315c409881b0b2e)))) (q (q (q (w 0x1b1c40d417599aa 0xccc12886bf1dde 0x1a2c404837b06ea 0x1a94354818103d7) (w 0x5d428287a91576 0x10e417d880f098e 0x3cdc40a8121079a 0x207434180070a6e)) (q (w 0x486127880d0536 0x325c43082831221 0x24740798abb0f62 0x366c56387e9189e) (w 0x203c003829b103a 0x206c127880d0382 0x141455d8ae882eb 0x10220bac81b02ea))) (q (q (w 0x13641e68eb1134e 0x93c4068561030e 0x1c14d881d0d06 0x44426742838f16) (w 0x1ea403082928813 0x312415783f50192 0xfd2149ccd5077a 0x203c20483cd1e72)) (q (w 0x10e63c582830242 0x141455d81eb0d49 0xf545a28c57030e 0x206a0f5c8130b2e) (w 0xeac21c847d08da 0xf341e7829303d6 0x1a0c127880d0812 0x484003829b103a))))) (q (q (q (q (w 0x2054141880f0f16 0x3b246c642939e6e 0x354c20784cf0873 0x158c6cb81870222) (w 0x203c69682930aba 0x205440b878b0506 0x1c14d881d1e6e 0x1e37781750242)) (q (w 0x1fa455e80f90f3d 0x203400384990f92 0x13340828121849e 0x1c24a880f090e) (w 0xfd20bac24f101a 0xa0e6cd83bf055e 0x2fbc1418ac70241 0x12643e48175079a))) (q (q (w 0x486127880d000e 0x365c322805508a9 0xefc1dc858b0f62 0x126423c83f50962) (w 0x7ac40e4175892e 0xfd43f183ab077a 0xf3424b86671826 0x132c29b84cd079e)) (q (w 0x203c08281210f16 0x20540038487092a 0x7ae127880d1e6e 0x1ea455d82af192d) (w 0x7ac3d883bf07ea 0x14dc24c81751036 0x41426683cd0996 0x1c2438495101e)))) (q (q (q (w 0x1ea20bac24f101a 0x5d403081490326 0x5d6090878b020a 0x199c1b5893318f1) (w 0x484003878b0cea 0x46c6c6412182ea 0x2d2c46784cb0a12 0x204c54a818f0a86)) (q (w 0x7d43d8801d0bb6 0x3cdc40a881703ca 0x12544078499090e 0x2044127880d000e) (w 0x2524003411b8242 0x5d408284ca82eb 0x125440784870a86 0x2044127880d000e))) (q (q (w 0x1e3f4811b0242 0x14642b984150d41 0x60c7688e9e8237 0x15d43c5817b031a) (w 0x10e2090c5431a1e 0x62446281111a5a 0x178409041758a86 0x2072090caff0946)) (q (w 0x206c2a487e914f6 0x63428a856b0aea 0x4844078039101a 0x1aa20f5c007100e) (w 0x3c5c141c0270ee6 0x2c4440d830b1362 0x1dbc2b7829914f6 0xe4406851503d6)))))))) (q (q (q (q (q (q (w 0x14f42a38121101e 0x1c4038549103a 0xa4e6be8be283d7 0x7ac3f4429b86ba) (w 0x14542ca857483d7 0x4844078039101a 0x7ac20ac007100e 0x2c9431c87ce83d7)) (q (w 0x193c32988bd0d42 0x202440b8de10af6 0x6940bd8f37102a 0x7ac3b787a90a2e) (w 0x4844078039101a 0x14f42a38007100e 0x1bbc40d41eb882a 0x20340f585150ad6))) (q (q (w 0x201c090880f0072 0x347440e4121800e 0x8f43188a9883d7 0xe441ca85631542) (w 0x1a0c1ae86cb0bd6 0x1bbc4088f370f92 0x4840038943100e 0x269c23988c2847b)) (q (w 0x1b2c5fa85631b2e 0x24b4780863e882b 0x155c1a58353153e 0x2acc63f8d590a9e) (w 0x205440488170d1a 0x10e679b86ef1036 0x20843c5817b1bf5 0x8f4236cda70b92)))) (q (q (q (w 0x10e440e835d0d96 0x1bbc2518e150a6e 0x1c40381211022 0x8f42b0846c8873) (w 0x2f6440e835d0d96 0x1c40388150872 0x1bbc2518e151036 0x8f609088111e6e)) (q (w 0x3a8c33783d90d5d 0x3ac44d344399452 0x1a24222c495088a 0x4844088007100e) (w 0x2b2a236c23d101a 0x1a345598d4d1ab2 0x3a0c13e8029103a 0x2c1c1d584b91676))) (q (q (w 0x11b44078809102e 0x17d479b88150b2e 0x204c3f48007100e 0x204411e880d19aa) (w 0x9f6377881b0242 0x250c6ea8ac71989 0x4844088007100e 0x207223cc23d101a)) (q (w 0x2f343188f291d2a 0x206c0038807102a 0x11b44078f370dde 0x20444d3827d0cea) (w 0x199c11e880d0242 0x20444d3827d0fd2 0x12c611e880d0242 0x15542c586cb1039))))) (q (q (q (q (w 0x121c08884cb0a6e 0x203c258846904fa 0x201c090881108da 0x247c68b427d800e) (w 0x2f6c34586990d4a 0x3c4c40e44c786ba 0x1f242be8587098e 0x1bbc236880f1036)) (q (w 0x4844088f37102a 0x9f42828007100e 0x7aa13ec4790f16 0x484408827d082a) (w 0x203479b8007100e 0x1014236880f047a 0x1b7a003c7e90962 0x9c1da41218676))) (q (q (w 0x193c66341eb9842 0x9f670b823d8d42 0x1e2c0648c510f51 0x1c40281c118b6) (w 0x105636489508677 0x204a232c19b08c9 0x132c2ed864f13a2 0x1c4028a0b0246)) (q (w 0x1bbc40d8c5f0fd2 0x11e62ca881088db 0x203440885150aea 0x12c6236880f0382) (w 0x204401c8e2f1019 0x12c43c5846d101e 0x13360d08b8e898f 0x1334406813f0ae9)))) (q (q (q (w 0x1e2c26388070342 0x11b440788110962 0x43c5988ce48963 0x1c3479344c7925a) (w 0x2e9419d88451026 0x4fc44d8b37183a 0x20144048817101a 0x684003846d101e)) (q (w 0x4fe3c58811100e 0x393c21a8aeb098d 0x145459b85cf183a 0x6842588809102e) (w 0x201c402813f0f16 0x2eca09fc0071022 0x19345898f271c12 0x1d7435086a904fa))) (q (q (w 0x2c2c21a8ed901be 0x12c440488170b9e 0xe440685150f16 0x204409f846d101e) (w 0x9f6408878b0312 0x2c9219dce5b0f15 0x14f408783f91a7e 0x173c58584351db2)) (q (w 0x203428a827d0676 0x205c3c5813f0072 0x204400388051012 0xe6258846d101e) (w 0x56c05580330f61 0x3b440d282991b7e 0x204422b84630ede 0x4fe3f48039135e)))))) (q (q (q (q (q (w 0x4fc13ec377100d 0x145c377881b0af6 0x70440688110f52 0x11e4236880f0072) (w 0x1584673880e8073 0xe400388050a6e 0x32140878efa827f 0x11b630789148677)) (q (w 0x207401c86810889 0x1d147368d26888b 0xe223cc0390d96 0x19e422344b19c66) (w 0x1bbc40d8497097a 0x29c40682af08ae 0x111e7248039101e 0x12ec20f8479100e))) (q (q (w 0xe440780a7101a 0x2aec64b441f855e 0x206c23c84b1100e 0x107c48e82af0dde) (w 0xe440780a7101a 0x2fd220fc03908e6 0x1b2c0d5847b0aba 0x81c26544798072)) (q (w 0xf542fa8b450ca6 0x12ec64383ab1026 0x52446989cf0192 0x203423c876f030a) (w 0x203c08b82af014e 0x1bbc40d841f0f16 0x111a103c007100a 0x67446980c908e6)))) (q (q (q (w 0x107c3c5880f0072 0x81c4038007100a 0x67423f876e833b 0x360c461419d8072) (w 0xe436581ab17ea 0x1c5528804840f 0x20340ce8207100e 0x201a103c80f014e)) (q (w 0x62c55b42af954a 0x1c40283d5867a 0x107e3b786ef1036 0x36346af4207840e) (w 0x354c376834d139e 0x5247648ccd099e 0x1e2c091840f027e 0x5ec0d485370962))) (q (q (w 0x202440b88c30b16 0x1c402819d101e 0xe410388070d96 0x17ec46e86a0827f) (w 0x1b8c38583f9069a 0x354c06589cf0dc2 0x45c0a281491d92 0x2c6c508878b02f6)) (q (w 0x158c3d485eb0b22 0x4fc28289a70862 0x67410388070d96 0x1c4028809102e) (w 0x203c053880d0ade 0x4fe377881b0072 0xcf40c38e3d1dc1 0x4fe09f881c833b))))) (q (q (q (q (w 0x81e09f8e2d0071 0x2eda223c47f0071 0x201c365847308d2 0x2014223876f07aa) (w 0xe42b0881b000e 0x1bbc103813f0d02 0x10145584207903a 0x16440d582ae888f)) (q (w 0x4fc2b08007100a 0xabe1038039103a 0x4fc0e0824f1019 0x6743c541c1900e) (w 0xabc36588070382 0x1c4028809102e 0x1bbc40d8039103a 0x5120e0c41f033b))) (q (q (w 0x20343d489950322 0x201c6c4878b088a 0x81c0ce876f0382 0x4fc40e80390ade) (w 0x706087878a833b 0x1bbc40d8da704f9 0x674082811d101a 0x1ea401c881d027e)) (q (w 0x20144a181c0840f 0xddc01c856f000e 0x2034377881b040e 0x4fc0ce8105023a) (w 0xe63d48039103a 0x136c0f281051d7d 0xe400388051d7a 0x1c4028c7b0c1e)))) (q (q (w 0x28fc402413f8072 0x4fc4078039000e 0x4fc7538038827f 0x20147558007100a) (w 0x4fe01c86ef000e 0x16f432683510d61 0x4fc1e68007100a 0x3cdc01c8ab3102a)) (w 0x34c6b140078dde 0x34e20689288073 0x184409fc5cd1101 0x33b)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1324114371378864147),(3,1474612),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,80273342496796),(27,13221798029),(28,17613995112392062015314716584002502660),(38,26297235908875983368978457),(41,122060220211335),(44,1148524020133961863),(62,959366237170901137),(67,71334740884036637108084869),(74,122607224619151),(83,712789),(87,869299743725289634),(88,7181353014),(89,144296839433615389063801394304989993803782),(91,414377896640176147),(97,14647097636781151133702),(99,968373436022988947),(105,981902930092851399),(117,2028404388097684947838993942331398),(118,1906761929699564155888179903250436),(119,463924641380319239),(128,163),(129,116560313360519),(131,1787965337627713540),(133,80273342496881),(138,139649050722388),(141,67076719624269),(142,1148541614467752086),(144,117571946960034927953240108),(146,423386197420032007),(159,125908443512918),(174,262466865186185465618499870747),(179,38387305919407300194861108),(180,508942496181723153),(185,26296461114090893613383687),(186,32040334685965505014628377),(206,8449572625905804501078),(207,50581091885081),(218,35737349365777),(219,3763527634444456501268),(220,414377898989232148),(221,14647012062339038109700),(225,4685981959761013784605),(229,1315079681447600132),(230,1315106069726666756),(232,477902588124312915239213531269),(236,8449626711987857039533),(239,40546241087151246336802813209816236200),(240,1026915284316102788),(241,1026919682631049348),(245,97926681165491703145660485),(246,1459221260487139332),(248,6494042136800291659911),(254,1040435979809603759),(256,1035923583082487942),(257,1035927981531652230),(260,47833118089236),(261,314470321470438058718614994988),(262,8265100717857529208985),(267,1769972931565568044),(269,62129185398829),(270,5172633491494854327308035040927906),(271,18611342131450266005122966177324736544),(272,75318694191124),(274,67075914080285),(275,1010193228122421060965390368800),(276,67626206666772),(277,102266259734690),(281,67074571878445),(285,1026918033095172228),(286,32644686892790379073617996),(288,9002875904114224939156),(289,1108009218089869462),(299,30239925592079),(301,120960574922900),(304,1035925232349929606),(305,105016045478050),(306,62871743399174749788635270),(308,1107986125795221654),(311,113262516625542),(312,1108016912255041711),(314,9664471073),(316,1031427681043259561),(321,34155549010389688790777877),(325,837766848812695697),(326,77378373754332164943773841),(329,999917327528419481),(330,77380661164111952100982929),(333,9408839394919601070233),(334,1108003719927357575),(336,14966317121),(344,2150158273189152981948456065581074),(356,752170964343382110),(357,46733270949908),(358,103366241058964),(363,1107989974220185750),(366,15089819494548301324294),(371,10939588632),(373,104465886920854),(377,8523595838),(380,33539064520726),(381,1108007568553976006),(382,125909182669013),(384,247727118711201797),(404,782403796863485137507091390469),(407,1098995421160874117),(413,3911007016940120498201),(420,69826370822199),(427,123314603042287726832926752),(431,1148541613930717359),(432,1148522920622260386),(433,12886450351),(434,134152566628500),(435,2251609936497483573855380341899308),(436,9408852905719489896608),(438,122105677222655503794348064),(439,572019281995808830),(448,14905541226988472623148),(450,441403896880578610),(459,77378373745326065670439072),(460,9076811512392852299911),(462,69825498636355),(464,8264952076524132671509),(465,887298196832829572),(466,896305396087570564),(467,950348591616016516),(468,15436906723),(471,119860593524904),(473,1459212463857246212),(474,1459221259950268420),(475,1468220762757849094),(481,1031448024021835924),(483,8707894651364148945029),(484,8707894651364685815941),(485,1026937276964839556),(490,62126769496081),(491,13503584177088541343790),(496,1040455223410835663),(497,999917328669024391),(499,1035945575865442438),(502,1153061706769506511),(503,8523472967),(508,15053020595190753755202),(510,923326993851793540),(512,69824827506767),(513,932334193106534532),(515,6107603004),(516,51682885550105),(517,67076987822125),(518,119860593524899),(522,9408924951217691762848),(531,15905980557),(534,15906668685),(540,77077876451016117084151977),(542,38387453479846891496267846),(544,9445818439365111021737),(545,125908847091925),(547,77380661402831324217852123),(558,240188176235980160128348815392),(559,53331481591825),(562,3579073717151499558941),(563,831929559901757939104627564577),(566,16040058942),(571,119860794556561),(577,1085491220019945617),(580,1013422629388877957),(585,110621398517234025747955790),(591,74357940935342691024519315),(592,8892402629996791210129),(605,120960574849172),(608,73752333976056056355905572),(609,34088551882774),(612,120960574726291),(617,52231030382612),(621,122060220711062),(624,123709488226454),(627,6376087612),(629,11274821693),(630,2150170652589545835751205056823317),(631,50581561843748),(637,76775866352537745550262422),(640,1098998719897100436),(643,123314344747336099095494722),(649,14942159953224739758086),(653,508960089374457885),(656,76775866442592144233513108),(659,172882219891450331054649270457350421430318),(663,15034196180),(666,279808000370424893023302664236),(674,572024229798355023),(677,69825095983126),(684,32040297616812779986280454),(692,123160269340877),(693,62128917282833),(703,53332152950839),(716,572024230469156911),(717,486435493631197205),(719,4021845122213212553269),(720,4501496501875354517541),(721,3726688205987186515988),(725,56631627382820),(726,17614238560735380151424580822902341649),(727,486444289657118765),(730,490925348289396781),(737,2576121062515490093894552107974694),(738,105565196861547),(739,1080995316034494638),(740,633902377990552206066352316566),(743,53332018831392),(755,7932924201696448471150),(758,19001729203373231901949348840186788812311213817862),(759,414365254605529110),(760,46732935602205),(764,279807395833728110513388732462),(769,13429734148748914294828),(771,8449478085502700003490),(772,131957302001836),(773,131957301805228),(774,130307430383788),(783,98966248267911),(784,959382182505652377),(785,9408924972108614082722),(787,17614238560735380151424584671998345233),(789,38387305919408947113205785),(790,77380660758732454125559833),(791,1144046262788341934),(792,1080995317645164718),(793,1144045712428294318),(794,1144045712428351662),(815,124806717800596),(842,69825297096763),(845,122602056810528),(846,314470623812604946517932359740),(847,1876131),(851,117111143178387),(854,74356059200793093166407842),(858,4686022494356280385556),(860,35738289086481),(864,1153061708313116862),(865,963869838073323654),(866,42374132432687432042625728914939805858),(874,1751936540138848260),(875,69822679662617),(876,1769950938648330244),(877,1787965337157812228),(878,1153027619559956647),(880,1823994134176776196),(881,1842008532686258180),(882,959366236768223379),(884,3252489),(885,10847149441632870776838),(888,8855247886883912065045),(890,3219749),(891,3252517),(893,3350821),(894,3186983),(896,3252519),(898,14646976032994075500562),(899,14352044320389790793794),(900,1783483730447679532),(901,1819512527466643500),(902,1842030525603495980),(905,14610325736477352624144),(906,14499618272979467206722),(907,172883715414947216924963805186948201988159),(908,262462633392378466706752110620),(909,3350845),(911,1040435979809603753),(913,108864805601361),(914,3252549),(915,3318085),(918,3252551),(919,3318087),(920,25994783133581884581265412),(921,14942340130748496445506),(922,14647120165776485146642),(923,14610298737421724516418),(924,5152261932373877142777910738427968),(925,3318097),(926,1108009218089869447),(927,8523710524),(928,572019282331312175),(929,92368775725188),(930,9408852909568585900185),(931,7822243730107432730708),(932,64985740238497216365363254),(933,21103786607843057990069491022625783871),(934,864771401797632064),(935,117108257243269),(936,1143994578694602878),(937,131951194325124),(941,963850593599782998),(944,819735405523927094),(945,1035908187637710950),(946,684627416702812184),(949,67625804152854),(959,92369177976853),(963,8117526766907119837206),(968,1008886589873487968),(978,486444291670286381),(991,954863736451145863),(994,15034196175),(997,140198672515126),(1000,69521167673649411661299865),(1004,869295345141883030),(1005,990909030104334517),(1007,62129185718355),(1008,153825244167971889534059072963844774395908),(1009,69824827367449),(1010,140200686117036),(1016,539804728798110070748749037703),(1023,9445818456959310045329),(1029,7084373967159050666048),(1036,572024230267854903),(1040,98966247743509),(1047,5704687645),(1051,12886237208),(1058,508942495712141344),(1062,2150098844208105591415719610859524),(1064,73752887527039390570430612),(1066,544757999337699798199070425220),(1068,47833118335026),(1069,7896026202802442272901),(1070,134705074331846),(1071,15369306214),(1073,9002970490149880799365),(1075,1148555906575147156),(1077,32989040254996),(1083,6752310062980900307046),(1090,123314344729317302069723202),(1096,572024780225306694),(1105,7248289851),(1109,6752183940748373975134),(1111,9076667379610442629270),(1113,35738154885152),(1114,35738154885149),(1115,117108927635517),(1116,8523595831),(1117,508966138299514948),(1118,5704917069),(1119,1148524020670759074),(1120,609136323133165828765366542398),(1121,9408852908468268966048),(1122,53332152991769),(1123,382838957635182617),(1124,382838957366747161),(1125,69826371133505),(1126,8523620407),(1127,53332622811168),(1128,247607957346947703477347958790),(1129,391843406298685460),(1130,7181320242),(1131,1031423831812767891),(1132,1153061708313116883),(1133,12483518613),(1135,69825297047574),(1136,51682885394454),(1137,47832917008437),(1138,572010485164728352),(1139,1148539965200285846),(1140,8523579452),(1141,5839020087),(1142,69824827531319),(1143,135802303979668),(1144,1098995421160833157),(1145,117112082702469),(1146,29140413816857),(1147,60480052568134),(1148,1153045214430617760),(1149,140200551833772),(1150,1153054010859307228),(1151,7896021699202881994838),(1152,7932847631706153353351),(1153,56630687965263),(1154,12885721152),(1155,10201382936),(1156,340322912878049595222002457726033773895814),(1157,8523726942),(1158,69822218338743175975985174),(1159,968383332164452484),(1160,1099002018432434381),(1161,15301697604),(1162,8523726910),(1163,9445746396066402181280),(1164,1148541614467235975),(1165,69825297129527),(1166,689132662241525788),(1167,869296994543542434),(1168,30240126828564),(1169,1153054010859290784),(1170,756688860037677108),(1171,6715303975492518330420),(1172,981902929958592674),(1173,8855126288044705611828),(1174,262470492037476332793191841836),(1175,968374537145360519),(1176,117110606307475),(1177,1107986125593690175),(1178,990910129817165977),(1179,1148522370866495638),(1180,1148524020133937302),(1181,73752334255307820823715892),(1182,572019281996005438),(1183,1098981675453816980),(1184,968374535937269895),(1186,7895931627206777421888),(1187,69825498669118),(1188,116010759012502),(1189,1143983581094977621),(1190,46733808001044),(1191,1153045214564942031),(1193,959366236701008005),(1194,968374537346662550),(1195,7932991765037983121540),(1196,9003038032051945513128),(1197,62129185718332),(1198,67076719345693),(1199,116561118134333),(1200,529901207450737286334504419344),(1201,87971199107217),(1202,14832607354),(1203,9408947493956988068030),(1204,382835107532316694),(1205,6510272579),(1206,2271904730338006202848682145497134),(1207,69823350833184),(1208,69825498456112),(1209,32039670540121858879045636),(1210,761196308224704657),(1211,32989040255012),(1212,572024230469533743),(1213,62129185456164),(1214,35737819324441),(1215,56628540219439),(1216,34088551882790),(1217,508962289740324932),(1218,815232903998644316),(1219,8523710556),(1220,62129655373895),(1221,436895898602479645),(1222,4685909894469454929945),(1223,1080989267109191734),(1224,1148555905367113890),(1225,67077793128493),(1227,414377898519330836),(1228,9445602264931715989596),(1229,436895897461628953),(1230,67076383940677),(1231,1098981675453816996),(1232,58337607564899076342235246),(1233,1040432131183157383),(1234,67623992074260),(1236,59379802611732),(1237,69826370846771),(1238,869298644079460514),(1241,30238717452308),(1242,1098977826827509908),(1243,382835108740366361),(1244,515045322516465967765447049350),(1245,436895898602283028),(1246,69825297104947),(1247,436900846605959197),(1248,91816133959750),(1249,436899746759172128),(1250,30239925518361),(1251,69521167678161807717236870),(1252,30240126844950),(1253,1098995421160382485),(1254,139652338819167),(1255,47832446869511),(1256,67077793423452),(1257,963853888912793621),(1258,1108003719926767639),(1259,53332153073729),(1260,6174507059),(1261,50581561843732),(1262,11275083869),(1263,1107986123713929267),(1264,75566940623001156706558099),(1265,35737819324454),(1266,382838957232504861),(1267,963886880570130482),(1268,123156644626528),(1269,53332622934045),(1270,1108007568553975958),(1271,67077793030189),(1272,92919471218836),(1273,12885401653),(1274,67626274054214),(1275,53332622934081),(1276,69825498677280),(1277,6510329885),(1278,1098996520874180756),(1279,35737349365785),(1280,8523595835),(1281,69827176357953),(1282,572019281391763503),(1283,67075913981981),(1284,824242854582845526),(1286,77078097798420454123036742),(1287,819738700769837077),(1288,62128581353501),(1289,572024230469492830),(1290,46734747344916),(1291,69521647356557570065367176),(1292,117657945956485),(1293,15944596504596),(1294,1013427027972497541),(1295,1108009218089869510),(1296,1108003719121903763),(1297,118210789040275),(1298,1080947480969519125),(1299,959370086871089305),(1300,9408965501208202059959),(1301,60480052568102),(1302,9408663734191759048854),(1303,74356280534699279129976981),(1304,815232903663026213),(1305,77379554490088414751883468),(1306,314470321470415540720478142508),(1307,69823350931488),(1308,292763116058705949),(1309,91819959591047),(1310,572019281996062758),(1311,8523538487),(1312,9408924951217087725728),(1313,495452590436704303),(1314,1153045213960839328),(1315,118209782243481),(1316,9445818456958974943392),(1317,67077793423420),(1318,292763115857379348),(1319,87971199107205),(1320,508942496047505425),(1321,633902377621486702610177392800),(1322,77380144655277889642840224),(1323,69824693108765),(1324,1148524020133937318),(1325,135802303979684),(1326,103366240837765),(1327,8855473099851636269140),(1328,8523538494),(1329,103366241058837),(1330,959359089875525766),(1331,508963389318815791),(1332,7895967656007152246870),(1333,968391031027835033),(1334,77380661420849018577494191),(1335,1013430327111630998),(1336,1148541614467629206),(1337,72846082535909922618753184),(1338,9445881518350417797303),(1339,53332622876701),(1340,74357940782199410422628500),(1342,1144019871287713966),(1343,42540468498609103542788855944636022918),(1344,59379332644893),(1345,67076719550524),(1346,1108003720128938134),(1347,6510272541),(1348,1148541614467727510),(1349,9408695262138332397718),(1350,1148522920622260288),(1351,2576140873485902440565880637571116),(1352,9408965512753543241791),(1353,9445602261084432236694),(1354,56631627399206),(1355,1148524020133961878),(1357,117110136438931),(1358,1153045214429700129),(1359,34156176199688194714189870),(1360,12685050031),(1361,9445881518900173586611),(1363,8523538497),(1364,114362363740231),(1365,100059920703542),(1366,77380661380303427321823394),(1367,77380661402821421431185430),(1370,47833118335029),(1372,959366238378991749),(1375,1148550411231920335),(1376,14610298739071461736514),(1377,824251101054427268),(1378,4362526749),(1380,1098981675319574661),(1381,262470492258846274375257702404),(1382,59380406648868),(1383,14499438108649850052614),(1384,118210855485468),(1385,3959857188),(1386,123314603042287727034376258),(1387,138003139313814),(1388,53332488708128),(1389,69825297047577),(1390,144128933447737351),(1391,7584178224),(1392,382836207043977241),(1393,490942942623146004),(1394,631417429234187251788138356884),(1395,34088551653395),(1397,53332421550112),(1398,46731391868947),(1399,8523595823),(1400,8855464099247370567740),(1401,959366236432547907),(1402,936862535100989575),(1403,140202162667727),(1404,990909030104211589),(1405,454892702778163205),(1406,131949919002691),(1408,508960090381459488),(1409,1783483730917580844),(1410,34088551858201),(1411,62129185767492),(1412,15301746755),(1413,53332018855968),(1414,876604),(1415,69826572492860),(1417,508962289740324900),(1418,132504036868160),(1419,876636),(1420,6174507067),(1421,6174498845),(1422,382851049645481989),(1423,69827176046639),(1424,423388948615282714),(1425,69825296998447),(1426,277330608654923736974124138512),(1427,72539681652918763341316112),(1428,127008492937429),(1429,3099395315889445421062),(1430,77077913330981370322133154),(1431,56629546868774),(1433,123151745523797),(1434,6778691661),(1435,6174548027),(1436,56631627227183),(1437,59380540940324),(1438,262473817100029646078455365636),(1439,463924644199129120),(1440,30238717452296),(1441,3800484178484686872608),(1442,59380540940356),(1443,35737819324452),(1444,8523702366),(1445,53332488675393),(1446,418872699906048006),(1447,12027772588649064611918),(1448,572024229395554336),(1449,6778396717),(1450,69823350923296),(1451,4021845122763840700453),(1452,59380406452284),(1453,108312969494662),(1454,4362559520),(1455,1026940575633997924),(1456,127008023158934),(1457,8523620414),(1458,968378385771700374),(1459,14966317118),(1460,118207567093831),(1461,131406069620886),(1462,55531042119757),(1463,4362461201),(1464,7181475908),(1465,7248552027),(1466,9003020034147855515796),(1467,144296839433610434885571216589253932892164),(1468,2271899778577775274351287710793772),(1469,33854018585804027250196524),(1470,571992890025566240),(1471,463926291318824992),(1472,118211594346631),(1473,959381083598143624),(1474,90717293420604),(1475,77077913330993465621053602),(1476,508962287794004021),(1477,67076987953229),(1478,8191322725117680476198),(1479,53332622876704),(1480,53332622442525),(1481,1085473625552068770),(1482,135252682399907),(1483,8855419053362740609158),(1484,138000857333908),(1485,959366236432547868),(1486,1080983771162443888),(1487,1080987620258488526),(1488,7859209291242790887558),(1489,118211795656837),(1491,62126769414176),(1492,1248986025297982627979650956592885315473129476),(1493,633902378359595187678180262094),(1494,936857587298787463),(1495,122060220588167),(1496,8523395679379461947524),(1497,1842000837849948164),(1498,46734747344921),(1500,83017490423858),(1501,8855446083207178076304),(1502,139646432944181),(1503,33853944789819434383802372),(1504,55531914534989),(1505,463906499438460975),(1506,69825498677277),(1507,144296838723706290810476723457673614475268),(1508,56631426162767),(1509,53331683303456),(1510,9076667379610442653865),(1511,140202431144134),(1512,10773353456489376153604),(1513,454914145603756037),(1514,67077457584181),(1515,1153045214564835488),(1516,69826572509278),(1517,9445881521098123124919),(1518,1035950524204638342),(1519,99516540985477),(1520,47832312815641),(1521,999917328870596761),(1522,8523620381),(1523,62129185456179),(1524,12684845207),(1525,9371914378822118522934),(1526,508966138030718993),(1527,950348592085876873),(1528,572019281996030017),(1529,1031445275242807444),(1531,77380661294713593589498018),(1532,262471398990104467996261335084),(1533,87971199090823),(1534,9482513769128321556613),(1535,3689691126247949672454),(1536,68916630846258663591714948),(1537,73752887527039391577047172),(1538,69825498578969),(1539,2068969203677620439441654931308548),(1540,959366237707739270),(1541,74356059173766546995822742),(1542,74357424264358147099312296),(1543,69825498677273),(1544,572019281391935567),(1545,123709689569415),(1546,7858979563675088027685),(1547,277331515939669825596911108140),(1548,69520245214845237038596230),(1549,53332421566496),(1550,50581897322528),(1551,1153054010859307168),(1553,391858252256043033),(1554,1098999269653364869),(1555,53331682893849),(1556,6510256195),(1557,9002898420463094104198),(1558,436878302859436054),(1559,436884899660742676),(1560,436895897662758937),(1561,62129185718308),(1562,53332488675357),(1563,1153045214363123867),(1564,7248584771),(1565,67),(1566,83017490423861),(1567,1031427680908943508),(1568,1013430876867518624),(1569,5839020054),(1570,9445881514501254799550),(1571,9445881516150522241214),(1572,125908377288852),(1573,1040449725516660871),(1574,8523374642),(1575,92919001432212),(1577,30240126771220),(1578,30240126771225),(1579,1148550411231936732),(1580,105007051849753),(1581,125908511531156),(1582,6198754589239519977489),(1584,34088551882777),(1585,1098995421161300116),(1586,35738289086496),(1587,131398552535110),(1588,69822679785497),(1589,62126769283089),(1590,1108007568553951367),(1591,53330676473904),(1592,77078245444448234050519202),(1593,81917643235378),(1594,292763116192899092),(1595,138003609215111),(1597,14966317111),(1598,9445881516150522306720),(1599,69826572509246),(1600,69826572509239),(1601,17047625854),(1603,125908847075476),(1604,1031445275242569881),(1605,17613609744134922034277388468646780950),(1606,125908376780947),(1607,9408852908469007302810),(1608,1153061706366836926),(1609,9408852908469007327386),(1610,32040223973969267557703684),(1612,127008022667411),(1613,270246217769000985),(1614,436884902144081949),(1615,118209782268051),(1616,53330676531260),(1617,1108007568822427798),(1618,125908376821907),(1619,87971199107207),(1620,100616052613255),(1621,9408911456361728368806),(1622,959366236432547864),(1623,1148524020133838998),(1624,1335451),(1625,35737819324436),(1626,959366238378950809),(1627,139653010940109),(1628,508942496047562769),(1629,999917329071923353),(1631,11275051093),(1632,6752265023686293225604),(1633,62127776063527),(1634,92919471218838),(1636,1031424932129874068),(1637,959381083127947397),(1639,815235655193903188),(1640,1040435979809603750),(1641,47830903496724),(1642,125908847075538),(1643,77077322904560024413290656),(1644,869283249036984348),(1645,10847149439983603335174),(1646,1008928926910300366),(1647,53332018757692),(1648,981897982155882520),(1649,1013398437112283152),(1650,2150175605558407404426254113701913),(1652,29139004497942),(1653,20272877106370138091793196425368715270),(1654,69825498357789),(1655,67076383744045),(1656,9076798001587258450003),(1657,50581092057133),(1658,391858251249369095),(1659,1031424932129742981),(1660,508960090381033489),(1661,74356059173768746019111074),(1662,103910023536660),(1663,292749920375586836),(1664,4362584093),(1665,9408852905718818726041),(1666,1004372544080191591),(1667,69826371133527),(1668,53332153114644),(1669,959366237774938265),(1670,959372835650085017),(1671,53332488675353),(1672,4685968426419525967894),(1673,92919471218709),(1674,508960089911697440),(1676,761196308224721044),(1677,1153045214564884685),(1679,9445818456958840709280),(1680,761196308224704645),(1681,1098996520873787525),(1682,9445881518899099844731),(1684,391843405828882440),(1685,1324087980348203017),(1686,51682885181459),(1687,9371914347487110922366),(1688,62129320009796),(1689,508962289807368260),(1690,66498779337645340180627590),(1691,14905446628856175190060),(1692,262463238002884740209696759812),(1693,968373436425642131),(1694,1013416029299310728),(1696,121507578773645),(1697,8818336396986193051784),(1698,127008694296791),(1699,69825632854041),(1700,62129320009764),(1701,1144031959606591520),(1703,117654254493782),(1704,69826371051545),(1705,6107619353),(1706,572017629976780822),(1707,3763487110841554223108),(1708,67077793497165),(1709,47833118089224),(1710,69823350931481),(1711,30830043577577798159613956),(1712,8523620417),(1713,262463237744553761983627837444),(1714,1747451633954234372),(1715,59927746158624),(1716,8523595841),(1717,2150158272886700134584118252052486),(1718,2435051291319650533380),(1719,1008926177124515936),(1720,262470492037476332790507159556),(1721,53332622712861),(1722,572013781216305199),(1723,122060220588179),(1724,42540468498610616544949466179386720444),(1725,116551789518869),(1726,968389931113570457),(1727,2150173130585465956269840052797468),(1728,633898145016045481903590367394),(1730,572024230469533775),(1731,47830702170132),(1733,10323037385189039406528903849940698339921562222596),(1735,106113140965521),(1736,981897982155554918),(1737,959367338091946117),(1738,382841706011574301),(1740,53332622876737),(1741,120960574496901),(1742,990909029970133125),(1743,8117526774614708363397),(1744,391847256133115929),(1745,69824827506713),(1746,1013398437112578076),(1748,314473646016356425058098823212),(1749,53332018872340),(1750,8523726871),(1751,1157565304919687264),(1752,17614360195764928077432756408097587204),(1753,84122707066913),(1754,2150185511495946056326714382131204),(1755,34155954847759911646306333),(1756,508960090381090833),(1757,9076766458802244731033),(1758,9408708777335999340706),(1759,87971199082632),(1760,77380661164108104280064160),(1761,81915763957782),(1762,436895898468089885),(1763,959354691828908165),(1764,382835107062530056),(1765,32039153918684608174850087),(1766,88255274473445787856699396),(1767,508966138030858257),(1768,59379802447925),(1769,6752080350259691896919),(1770,1013427027099984005),(1771,1459212463857246217),(1772,391843405828792327),(1773,756683909819277361),(1774,5192905994554511962466671706652840),(1775,103912372346909),(1777,968391028141875336),(1778,968374535937269896),(1779,1751958533525987372),(1780,69823350833177),(1781,68916889244793633252901017),(1782,2150170653798360943369593620054020),(1783,32038674276312695781498884),(1784,572008833883758630),(1785,35738289086512),(1786,720660063086321799),(1787,999917327058518166),(1788,144296838723706290810587421937615168020501),(1789,83015275585556),(1790,67623992074276),(1791,73751596254952032952402068),(1792,1966243),(1793,436884902144024601),(1794,35738288889881),(1795,119860593524764),(1797,2576128490155799620174094575067180),(1798,15089914069593136472110),(1799,134702926586022),(1800,14228455511),(1801,14363033768),(1803,7248502869),(1804,35737685065760),(1805,2150158270771006118239079124811820),(1806,122407539720160235898421252),(1807,69823350874137),(1808,382841706145816605),(1809,6107603012),(1810,1013431976714248337),(1811,68916926115772027462951048),(1812,51683154108442),(1813,7248535643),(1816,69825767161901),(1818,15089945617330784911409),(1819,7248240693),(1820,2150158270771006118243477641109550),(1821,9408965508355497377975),(1823,53332622417945),(1824,62129789706317),(1825,9408920465212465315952),(1826,1080956828496298008),(1827,4685932398172464201781),(1829,3763563672035219521540),(1830,62127776047141),(1832,32989308690452),(1833,69825498374169),(1834,8412580058565710635033),(1835,92362533707797),(1836,1031444175731146949),(1838,51683154124822),(1839,8265100695865148883040),(1840,454892702778236933),(1841,8855396506223854534768),(1842,262474118261451783627883208710),(1843,116011228913830),(1844,51682885550135),(1845,139650796011693),(1847,810731505945059460),(1848,1153045214564942029),(1849,65894242622850078675615876),(1850,10773785803704884428804),(1851,83569393541144),(1852,83569394024535),(1853,3579060193705750372372),(1854,7859245309593845407878),(1855,139646433239073),(1856,1013431426489106600),(1857,508963389520404559),(1858,118208238657671),(1859,572019281995980887),(1860,69826371108911),(1861,15089733919008555704326),(1862,9408852905719489896601),(1863,59380405968901),(1864,65894242622850079749456006),(1865,9445881507354026451127),(1866,824228558381310039),(1867,15944596504584),(1868,47830702170120),(1869,756688306120957972),(1870,8264902537481343279200),(1872,227808171048175156737998290976),(1873,9408852905718818807991),(1874,262470492037476332790977060868),(1875,8523726903),(1876,53327991848980),(1878,8117526759770294648985),(1879,1148544913673740501),(1880,1108009217821393103),(1881,1153045214430683343),(1882,13745371906065),(1883,648547485077389332),(1884,69827176570927),(1885,1153045214095073440),(1887,69822679662614),(1888,8302016732800855900305),(1889,69822679785494),(1890,1148541614467727558),(1891,292764215503224854),(1892,17593863946245),(1893,1783476034336047136),(1894,262473817100029646079260827668),(1895,8265100723905849893012),(1897,436884902009765913),(1898,117111747141780),(1899,53332622417937),(1900,262471096758649569834780794900),(1901,56631425572871),(1902,3800484196624749502471),(1903,1085491220154163353),(1904,2150098845719594947859730302967830),(1905,122060220711091),(1906,74357129229031411410845828),(1907,117661972824128),(1908,73751153519571914463911997),(1909,112162870763652),(1910,348490022376541597985392620583243331420320),(1912,292747721150963720),(1913,2150158270771006118244577152737324),(1914,35737685082148),(1915,9445818456959243264153),(1916,53332152680477),(1918,72846562295392469364818062),(1919,5172633493307947778201716880441440),(1921,117108928356404),(1922,69822679785517),(1923,132500950139012),(1924,69826572492892),(1925,119687788505281716136804385),(1926,50583239294995),(1927,21103705455921118287155139763268698156),(1928,9408924951217557569705),(1929,69826572509271),(1930,8265109703064537825376),(1931,50583239622676),(1932,846776246755074181),(1933,1974435),(1934,1148541614467727495),(1935,8523489359),(1936,240188478356700550099670081558),(1937,1085485171766517894),(1938,1148541614467260563),(1941,572010484829003831),(1942,990909029768396933),(1943,74357756485899307592335528),(1944,69825498677313),(1945,123160135106767),(1946,571992890830856224),(1949,1148541614736023735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21fc0ce87390c81 0xdac42788830386 0x1ed413b856f0d56 0x22e429b8ede8383) (w 0x6a43ea8a73104a 0x81c0e08886840f 0x67418589a08383 0x220c0e1887f0d4a)) (q (w 0x21b429181a9109e 0x1ed407d81c10d1a 0x6741038886833b 0x15e41188366833b) (w 0x2c8c4a38a01119e 0x63c1bc8a371196 0x290400341c1868a 0x8c62ae8744840f))) (q (q (w 0x2672127c9ad000d 0x36c78b427d882e 0x2f1a1b3c523055f 0xe6400a43778212) (w 0x1a5c35f43998e7a 0x14543d9441f8cfe 0x199c53c44458a3a 0x36cc45944798cc2)) (q (w 0x24b413d8b7888f7 0x131e62587528963 0x3cb2266c8911425 0x4b462544e38a56) (w 0x161e433800689eb 0x1d322cac2b31969 0x178633e84c9184a 0x17ae7218bd71739)))) (q (q (q (w 0x2cf231cc565088d 0x22c2322c51517a6 0x1114472467f947e 0x79c4bf825e8d33) (w 0x95e1a782570c3a 0x97e15388f50f81 0x2002357cd191001 0x4b473187531a42)) (q (w 0x398c35746df8252 0x1b7c26f83df0ddb 0x2002377c4950d02 0x137c1ef8e63189e) (w 0x8fc6a04739892a 0x7140f2803f041e 0x200415384ef05c6 0x4b43a983bf1b36))) (q (q (w 0x4140a8814d0252 0x6943e0851d0e72 0x2efa0a8c6810dde 0x13bc35485a50832) (w 0x193c07484a719e6 0xa9c28a8a8313b6 0x1ce661a87c08ddf 0x221c39c851d0f81)) (q (w 0x22c4377887902a2 0x54612f87a1119a 0x12bc01485a5177d 0x1f022d2c9211352) (w 0x36c20a8c151064a 0xa9c26182e304aa 0x1d5e0828ec28e73 0x4a47318d230ea5))))) (q (q (q (q (w 0x1594651475d825a 0x23dc44e476f8d02 0x1b7c3574773914a 0x1f042f888791cc6) (w 0x224c0d483df0d5f 0x17ac29487448dbf 0x19fc6d78a451c86 0x1b7c44380a710f2)) (q (w 0x1d7236fc8930352 0x221c537875d90ba 0x14a411888b1147e 0x156c51f88868f17) (w 0x14a411888b10f16 0x29bc09686ae8f17 0x1e2c43c80a7110e 0x136a357c7a10352))) (q (q (w 0x1d5e458875718f6 0x36bc74684730bd5 0x6a405388870eae 0x224c3d086df0d5e) (w 0x36bc52285ea8eaf 0x1d7427045eb9126 0x1d7651f88870abe 0xfd425d806d1cc5)) (q (w 0x2e74239852b0772 0x21e42f588b10eba 0x6a436f86af0eae 0x97c3d081511126) (w 0x96e295825a82a3 0x2f7c69d8e850ea5 0x2a6c5fd87528d5f 0x29c43c892b1a1a)))) (q (q (q (w 0x6a45ef86af110e 0xbc55446df800e 0x1a9418582d51846 0x141423488b10d1a) (w 0x125c25d8b9d0bd6 0xefc2718675090e 0x19f42b780fd11e6 0x24c23abc0a710f2)) (q (w 0x22c434686a50616 0x132428285290bd6 0x29c43c87570ea6 0x1b7c3d0856f000e) (w 0x2c6c105475782a2 0x17fc1a886b10d66 0x22943468b450c02 0x2e742f583e11162))) (q (q (w 0x141429483ab113a 0x1a9c64689110f82 0x219433e80f50992 0x2b82105c49d0ade) (w 0x1e2e3e0875d82fa 0x1e2c43c479f8f42 0x21e2105c7a10416 0x82c3a98ba30f3e)) (q (w 0x1b7c0038757110e 0x79c059420b82a2 0x27f444e83ab1d7e 0x219445480c918b6) (w 0x2294003867d021e 0x2e2c042841c8167 0x1b84292827d0bfe 0x2274718870b146a)))))) (q (q (q (q (q (w 0xab4400854f0bb6 0x22e435881e70b6e 0x22a436b8ae705c2 0x1a341a8810f10ca) (w 0x1ac60208085914a 0x1ac448886850731 0x19f424a8f1d1162 0x1c3e0879f10f2)) (q (w 0x324a3abc6df0f42 0x36bc2f58c370a52 0x29c43c867f0ade 0x5441058757110e) (w 0x14ac1dc87868417 0x3bfc25989b48bd7 0x17ac7218b9d129e 0x221c51f88b11b5e))) (q (q (w 0x19b433a8495092e 0x5ec2b78e010cce 0x20022f5c67d021e 0x199e33e8e011bfe) (w 0x199c33fc0c91b0d 0x2e741af8af7110e 0x19f448887c10a52 0x3c746c3888686bf)) (q (w 0x132425e87530192 0x19f447987c106be 0x2cc0f48ebe86bf 0x12f42be8b29114a) (w 0x1c33e810f0192 0x502059ca3f110e 0x212333c17b00c6 0x1f0425e857d1652)))) (q (q (q (w 0x28fc44386670cfa 0x43c2f5835f1162 0x1ac2042c1ab0f02 0x3d43a983990d0a) (w 0x28fc44380b3010a 0x23cc488835f1162 0x1f04003867d0bd6 0x512042c6df0f42)) (q (w 0x43c0428879144a 0x1b7c3d0820b02f6 0x29c443408582a2 0x45c7908d0e8167) (w 0x221c0a888650f42 0x2002105c0851126 0x2cc43c820b1a1a 0x37b2105c151000e))) (q (q (w 0x122c01184110226 0x5142bd814b091a 0x36c4dd8c31137e 0x1b8a1afc1950a2e) (w 0x18c03283f915da 0x524575845f0a8e 0x219445485150aea 0x17ae43c818d021e)) (q (w 0x151c36d845f0e6d 0x5242ba806300ca 0x2b4282853109ca 0x12543a984bd18c6) (w 0xd7c43c867d1746 0x1e8408788651152 0x224c3e0818d0d5e 0x22941f985ec8ccf))))) (q (q (q (q (w 0x93444e83df0baa 0x37fc4fe8c490cce 0x1254064880100c6 0x21e40a281490cfa) (w 0x21944548e0106be 0x63435787a1021e 0x20020c6c8930f82 0x32c3e0424d8bb6)) (q (w 0x22942cb8edd1ada 0x5240a28ec90baa 0x624126889d1002 0x1abc3d0810f031a) (w 0x224c0a8800710ca 0x35b20c6c20b010a 0x35c06585971dba 0x17540a48145114a))) (q (q (w 0x176c087889d10ca 0x2640d287a10f82 0x17aa1f9c18d02f6 0x4a462745eb8cfa) (w 0x14dc4df45ed81e2 0x199e1ef812d09b6 0x27e445886810d79 0xe2c4d6837f04da)) (q (w 0x74c1668b99041e 0x17b4333875301ee 0x34343e088790a2e 0x6bc0bd88931c02) (w 0x2d0472246b1800e 0x5441f986b100c2 0x6340bd820b010a 0x53427f8ca287e7)))) (q (q (q (w 0xc243d080bd02c6 0x296c167865d0bd6 0x1d4a0b1c2b5059a 0x17b43e088790cce) (w 0x6bc0bd88931a1a 0xa643c0816303a6 0xfcc1c18387123e 0x224c0a880071c02)) (q (w 0x20040c6820b010a 0x289c4df8878810b 0xb5c458837f0a92 0x5ec09786891272) (w 0x5463e080070566 0x5ec0a88ef9110d 0x29c43c41518f82 0x327c498888702c7))) (q (q (w 0x26fc2a488b0831b 0xb3405d87c1152e 0x24c40c68879040a 0x14f45e08b26831b) (w 0x26fc04c857b0a8e 0x21e43e081af0a3a 0x175445285971b26 0x1c0a8824d113a)) (q (w 0x214418889302f6 0x22c431587c0840b 0x22a44978059139a 0x1d4a105c0070566) (w 0x5443d0820b040a 0x54604288311126 0x1a24341851d1a95 0x5440c686ad0f82))))))) (q (q (q (q (q (q (w 0x224c0bd80071c02 0x54640080851062 0x23d4192851d13b1 0x2f8c29b8b8e831b) (w 0x22c2102c89302f6 0x81433a893913f2 0x224c28b817b025e 0x150c5c742058f82)) (q (w 0x5ec4498205110e 0x221c2a18ed6840b 0x2e043a9420b9126 0x4bc24a8de30e9e) (w 0x1f0410288790416 0x8160d280810f02 0x2c9422184370ee5 0x233c2bc85050a16))) (q (q (w 0x137c29b83cd0aea 0x21944548b6113da 0x125404288310d12 0x3640d780991bf6) (w 0x1f0444987a102f6 0x4340108d6c8417 0x265c6748aed0296 0x1f040d785170132)) (q (w 0x2194105887901c2 0x200410287a102f6 0x224c042883102a2 0x11c0ba8d568133) (w 0x5462bc88cf0866 0x52476484cf1a5a 0x221c2a181111836 0x200410287a10132)))) (q (q (q (w 0x21441888a902f6 0x54446240999126 0x3b240a485431836 0x6343e041518312) (w 0x12743e841759126 0x293c3a982bb1932 0x8160978e85198a 0x82e4498be50f81)) (q (w 0x398c0c18b8f10f1 0x1d4c03b815b0f82 0x221c2a1812b024e 0x8140594309840a) (w 0x1d3c65487528167 0x24e415d80b310f2 0x1e8410588b10612 0x224c042883102ea))) (q (q (w 0xe5c40040b38132 0x38043678a93135a 0x147473c4175952e 0x1f0409888870417) (w 0xe5e2a18e3e8613 0x221c0998ba30ea5 0x1f043d08309072e 0x2c9403186448613)) (q (w 0x50c59a8b0b0a8e 0x2bac3e08a25137e 0x93444e830910f2 0x219445487a10312) (w 0x93608280851062 0x4ac0938bdf0ea5 0x2cc0038175049a 0x224c04288310132))))) (q (q (q (q (w 0x2ce65486ec8133 0x58e1598ab902c5 0x5d602e805107e9 0x14ac6ce83dd0bbd) (w 0x4c43a9424d88e6 0xccc17943098266 0xaec6bb82ef0a6e 0x22c44ab83df0ea6)) (q (w 0xe5e21c86890612 0xccc1ae8a611161 0x1c67487c087e7 0x10da21cc6e5086f) (w 0x44421c80bd1bfe 0x1d4c15d82ef0cb6 0x38043ec82eb03ea 0x221c1f980a710f2))) (q (q (w 0x1be473a4437872e 0x3b7476485130d4e 0x2f840be8d87000e 0x229444e85970f82) (w 0x31405d871f1892 0x29c43c88650576 0x4141cb888707e6 0x2f42062c801086e)) (q (w 0x35c28985970df2 0x17545f08d87114a 0x312425f889d0756 0x29c43c880110ca) (w 0x1f0221bc7c10082 0x399c21b80c91b0e 0x3143a981f51c1e 0x20041cb888707e6)))) (q (q (q (w 0x28744db8878818b 0x1c48f820f038a 0xbb415282b30572 0xf6454a81e503a2) (w 0x1a2403c8e01079a 0x37fc37884aa83a3 0xeac01d8bcd10f2 0x3b8c17d885d090e)) (q (w 0x11a42af8eb107ea 0x380450f8489173a 0x74434480790276 0xee2ed889d114a) (w 0x58c0038be10f81 0x3142ea803b110e 0x1d4a01dc8311002 0x21e40598dd5024e))) (q (q (w 0x32a41028887014e 0xec3d040798352 0x214418809900f2 0x1e62b08aac8077) (w 0x2d9417586dd1815 0x3032042c0af0d12 0x26655083310606 0x1e8a059cd811bb9)) (q (w 0x10bc2f981490e7e 0x264539817b0afa 0x18401580b30616 0x3c1dd84890ba2) (w 0x11f42af855b09aa 0x1e405785dd0d12 0x34042812f020a 0x10a4306402b8d9a)))))) (q (q (q (q (q (w 0x3cbc159809880f3 0x1b341c3864b0ba2 0xbec299409988fa 0x1014062c55f1d66) (w 0x58e31a863307f6 0x7461ec855f08a9 0x3240a289a90f25 0xfc42828529007e)) (q (w 0x287c2c5810507d2 0x744007855b0486 0x17cc302842d048a 0xd6c04981630c96) (w 0x6ac1c180af06ba 0x2954059817b0352 0x3436686890012 0x24e2ee847d0ba2))) (q (q (w 0xdf412481630c95 0x11f436680af06b6 0xe1c77642fb8d12 0x8640b1428f851e) (w 0x1a2423e864b0132 0x23f204cc6cd072a 0x1b3412480790056 0xbec14780988057)) (q (w 0x3cba03cc6890d9a 0x158451486c10cde 0xaa04cc68906ba 0x1a2405980790bae) (w 0x17742e88099001a 0x175c049402b8d9a 0x1b3404c802b05f6 0xae2e885dd001a)))) (q (q (q (w 0x1e9c03cc3250e7d 0x10141ec80c48127 0xc943d340b387f6 0x1e520b1c8e9018b) (w 0x384a124c793014e 0xbee015828f8bba 0x14ac181cf231b39 0x2423e83fb05f6)) (q (w 0x311c00742fb8056 0xcc6366835d1d26 0x11f400785290605 0xe0c60c43038012) (w 0xe5e0888eb686fb 0x1e8a1ddc9871111 0x1c1dd8397130e 0x91401f80c901fa))) (q (q (w 0xfc42f9842d0c1a 0x28641be864b0bae 0x164447e81ab0a0a 0x1b345ee844f1dbe) (w 0x1774198800908fa 0xc0e1df83030ba2 0x3a640a481850ed1 0x2974003437d8222)) (q (w 0x23a41858325072f 0xfc6030837c8777 0xeee3da83bb1111 0x1dc1dd83f10f11) (w 0x367466583f50a0a 0x11f41df85dd0606 0x13cc2c943038662 0x29c43d43318b22))))) (q (q (q (q (w 0xa3a1f8c8890777 0xec01582fb0606 0x1ed405387b28057 0x311c2ee83ae85f7) (w 0xc0e366835d1d26 0x33821f9c56d1dbd 0xfd403083f31d32 0x6470383a3074a)) (q (w 0xc0c23e840d002a 0x261c2f984a087e7 0x18474c87c306fa 0x248c282847d07ea) (w 0x58c401437d8d9a 0x1c1b28a7282c7 0x12dc25a85dd02c6 0x1414228844d06fa))) (q (q (w 0x11f436689230b22 0xacc33e8c0282c7 0xd9472b800686cb 0x17742eb8cd30192) (w 0x13c175436582f6 0xd940b1405180a2 0x58e14783f30606 0x26621bec1a90f11)) (q (w 0x14dc34682f30666 0xdf449185910a0a 0x177423e86cd1006 0x10720b1c30302c6) (w 0x9f42ff8b8b0106 0x38c44858a350a4a 0x1a3417985970696 0x1e143cc87670f36)))) (q (q (q (w 0x17441b28c3b0f46 0xcc447e84830a6e 0x139477b852905fa 0x11f4366830302c6) (w 0x17743fa4163851e 0x58e015803b02c6 0x4c451182431251 0x138400a43038d12)) (q (w 0xcc634481330e7a 0x3c6c19883031e0d 0x58e015803b02c6 0x174432580990c69) (w 0x21410c82970c0a 0x17741fd847d0d9a 0x4c41fe40859e36 0x3c6c04281330133))) (q (q (w 0x22040538872810b 0x15b402c81368267 0x96c0d480bb1cde 0xfec3668d1b148a) (w 0x29d209bc28f07fe 0x2a2c488820104da 0xaec24c85dd0ba2 0xd7454b80ff0c3e)) (q (w 0x291412d81a90ada 0x21409b828f1a36 0xac0b183fb07fe 0x24b2015c03b0d9a) (w 0x8dc16340859c6e 0x58e191873f026f 0x8de1a583531259 0x12545c08b9b0979)))))))) (q (q (q (q (q (q (q (w 0x17743d3428f8cfa 0xa5e01d8c0f0a3a 0x59c4c3811b1e1d 0x1a344748327062a) (w 0x4c429041678a3a 0x2e8c5c08765195a 0x26fc3c9867d092a 0x59c3ca86890306)) (q (w 0xdac3ce87850a92 0xcc661d86ab000e 0x1d246278c990401 0x32dc1e54201999e) (w 0xb641008baf02ea 0x4bc1788269148e 0x3c621b2c2b30d12 0x11ac27d437d83ae))) (q (q (w 0xb64100836507be 0x4bc1788269148e 0x3b92100c2b30d12 0x15d429b8d77175e) (w 0xdf4100851504ea 0x302c4d68607144e 0x291c6c7826905ae 0x1aac1598689025e)) (q (w 0x20475687b28403 0x145428e891d02ae 0x363c13a85750a0a 0x1c1988201139a) (w 0xd9601d802b0d56 0x1d1c00d85151869 0xf2e093812b1412 0x289c1f9c4450ae9)))) (q (q (q (w 0xffe35589cd0566 0x239434c85051d59 0x8040bd87f5086f 0x11464fd87b48873) (w 0x9d403e84450d49 0x1a341858451086e 0x9d203ec6ab139a 0x2bc1ff838d053e)) (q (w 0xf2c0068f1903ae 0x10e403e82b3144e 0xcc410083650bba 0x1c015803b052e) (w 0x75e053886e80fb 0x1fda100c5dd0fed 0x1f410042978d5a 0x98203ec02b0076))) (q (q (w 0x8061c784410c46 0x36bc02c8a59052e 0x1f5c44a868306ba 0x2dd41f942618566) (w 0x26214bc17b029a 0x1834052856900e6 0x120432585d7085a 0x19b427e8297035e)) (q (w 0x2a5c53f8a750a6e 0xacc3648a41165a 0xcac5c9832d015e 0x9b413581fb03de) (w 0x7bc40181bf135a 0x26613081bf135a 0x14743448c351111 0x29643f387c319f6))))) (q (q (q (q (w 0x984159832d0132 0x6be641803a8133 0x16452c8b950401 0x6bc341835d0d92) (w 0xac01d807d0132 0x100a03ec0070566 0x10646eb4099805a 0x2a3a0d7cb3b0b56)) (q (w 0xc3446341bf8a32 0x8060708d0883f7 0x107a130c65117a9 0xc74386426b8aba) (w 0xa7e13082c2852f 0x131a0fec35b03f9 0x7fc4a443318612 0x42a0ffc3310216))) (q (q (w 0x56c5fd812700e2 0x10ec5bd433182aa 0xadc07a82d486cb 0xffe29c8e5c8797) (w 0x1a20cc5f51175 0x17ec258442d97fa 0xa043548b370bea 0xc6c0c788b2886f)) (q (w 0x2164f780848873 0x311221dc12d0ea5 0x10ec5d844418c52 0x23e42ae8ec088a3) (w 0x11560d3858f0b26 0x114622881291761 0xa3614a8dbd0519 0x17d45ac8c1512f5)))) (q (q (q (w 0x17d45188b12852b 0x304c74844818a2a 0x39ca241c47308d2 0x13ac3f644a1801e) (w 0x20ec18f87b4896b 0x28c11f808a898f 0x545cb408b8152 0x5425040a98032)) (q (w 0x128630b8a9e847f 0x309428180bd0745 0x392c26544fd8972 0x148613b80aa8a17) (w 0x14e619185b50d45 0x1aec1fd84491465 0xb0a224c4471756 0x14d22b4cb590b36))) (q (q (w 0x104e31f86430826 0x15a62fa8be70ad1 0x4822cdc33f18c9 0x31ac4004121866a) (w 0x16d623f847d0eda 0xeba2efc1870fd9 0x163c23985eb8ab6 0x111a302cebb0b26)) (q (w 0xa3400346078d02 0x3a0472c84b8851b 0x2bdc2b08baa8c1b 0x27aa311c6610cba) (w 0x130a314c51d0a6e 0x197435f86338666 0x299453589fd000e 0x1a0426e810518da)))))) (q (q (q (q (q (w 0x318c7674635892a 0x1e22322c67d1812 0x1914003818d0c6a 0x1a0424a8c6d0ade) (w 0x1afc31980068c6b 0x17ba319c65d0cfa 0x12f427b86bf0666 0xc943c48a6516ea)) (q (w 0x18cc636856f031a 0x1a0424a84dd020a 0xcb461545ef8a3a 0x12f427b86bf117e) (w 0x17bc0038c0916ea 0x15bc3e386350c66 0x1a0426e810518da 0x1abc09a44f7892a))) (q (q (w 0x1914615838b1536 0x31b416c856f1812 0x1b2424a868109ba 0xf743fd44dd89ee) (w 0x1fbc26e80071b6e 0x1a0424a84d90a3a 0x137627b86c91002 0x1c3fc832512b5)) (q (w 0x200426e867d0cf2 0x147431484f70d92 0x17fc39b44dd9006 0x38c67a86db11a2) (w 0x1aa4327868f01a2 0xc9467986a510d6 0x10cc4fa44f7854e 0x10ce19284f70d4a)))) (q (q (q (w 0x13742f7ca870fe9 0x1db40d286ae89bb 0x1b6a314c8010ad6 0x47c3528a150652) (w 0xb943288657016a 0xd343fd81e705be 0x8b438d870d0ba2 0x151c5c3873707f2)) (q (w 0x26fc2e785370a7a 0x2c6c3148a4102f6 0x20bc1af80070f12 0xdac3e387fd0fde) (w 0x2d654387f50a2e 0x1fca16fc0ef12e5 0x2d640184dd016a 0x1e9a26ec6af000d))) (q (q (w 0x4440a840b5816a 0xaec49c41519a5a 0x18ce4df87f28c53 0x24e414e8a651da9) (w 0x1254341812f195e 0x4c457c8742853b 0x6340038b6500b2 0xd7424a829d0f12)) (q (w 0x512319c5370c66 0x367a31ac7890efe 0x18d43f98495078a 0x16408281310e86) (w 0x1e240c6800716ca 0x1e9c1ae86330536 0x1c02c8644878b 0x125414e8789031a))))) (q (q (q (q (w 0x15bc1e2852f084a 0x1d0a14ec7a70306 0x2d9409880591746 0xd743d3818d000e) (w 0xf1431a87f2878b 0x6340038b65020a 0x1e9c0c1835d0276 0x15942b383ae878b)) (q (w 0xa741e287890536 0x2b24003429b8fd6 0x1e9c14d85ee853b 0x197433684be8537) (w 0x200c05a829a878b 0xa6e23983ae816b 0x200c05a83690fed 0x158c74088c286d3))) (q (q (w 0x1fdc05387f31006 0x200c3658591016a 0x2d43fb83690fea 0x164c2b18e8086d3) (w 0x351431c452f8b22 0x1b2c21083ed075e 0x1fd434083690c6e 0x200c05a87f7014e)) (q (w 0xd746fd85c88bdf 0x1b2c0be89b30fd6 0x1fdc2b087a70c6e 0x1812319c803016a) (w 0x1b2c05387f50bde 0x17be40180b50fee 0x114289c5130e15 0x52417282ad1986)))) (q (q (q (w 0x5f40878b051366 0x22fc1ae822d0fd6 0x1f1c3fe87ef0666 0x163c2ae829a8c0b) (w 0x1b2c3028c911d02 0x115c3d380b50fee 0x200c2f787f306d2 0xebc74082308537)) (q (w 0x1fdc401847308d2 0x1fcc14d8789016a 0x3242118c3690bde 0x1e243d386cb0c0a) (w 0x1fdc11884570352 0x58214dc803016a 0x183c26486c106b2 0x17d462a863d000e))) (q (q (w 0x140c17e87eb0ff2 0xebc7498697092e 0x200c365829b08e6 0x115c0d487890f4e) (w 0x1fdc11885810b0a 0x18cc3fa429b816a 0x1fcc1acc0a70efe 0x8c40d487890536)) (q (w 0x1e2214dc0b50fee 0x1fdc11881a906b2 0x72c5664359816a 0x1b84193816b0df2) (w 0x32c06b8063052a 0x2f8466981490192 0x17d475787f50222 0x1e9c3f785cd0ff2))))))) (q (q (q (q (q (q (w 0x1fcc3b6878902f6 0x8c40d481ab06b2 0xda640180b50fee 0xfd42be844f11b1) (w 0xef46438c49075e 0x72a2c0c25b05fa 0x1fe414a81af064e 0x1b8439486f90b02)) (q (w 0x32c03080630dc6 0x334c74c8ec90192 0x5ec3f7811117c2 0x162a0d7c7f30eda) (w 0x158434080b31d02 0xda43fd81af0fea 0x1e240d587a70d96 0x2d43fb82310352))) (q (q (w 0x200c1ac87f30536 0xebc2ae858e835f 0x347c297846f1d02 0x6a47468e130463) (w 0x200423e88030d96 0xa6e05a87f7035e 0x1fcc0538c7d0fe9 0x26ca1acc47d0a5e)) (q (w 0x1e2401587eb0efe 0x20041ac817b0536 0x1fdc40186cb035e 0x2cc7404369816a) (w 0x11be2b0868111fa 0x26cc1228a63000d 0xe0c1bf864b11c6 0x311c3128333117e)))) (q (q (q (w 0x9160bd847d0d96 0x15741d7867f04b5 0x1fd41228e8111fa 0x1e9c1b487f308de) (w 0x1fac14d878906b2 0x1b2c0d788010056 0x1f1c40180b50fee 0x2d451f87f4816b)) (q (w 0x6be31b802b0fd6 0x11f41a88b670b21 0xac3f580b50d9a 0x2d9c68d42458c6e) (w 0x18d43f980b506a2 0xac3f58789021e 0x5ec0d486cd0c6e 0x17ac47e429b848a))) (q (q (w 0x18d43f98e810536 0x5ec0d48789021e 0x18dc01587eb048a 0x5da122c1af0d9a) (w 0x18040e8815d011a 0x261c307861d0bfe 0x2ca43fc87fb122a 0x1fbc31a87f30bae)) (q (w 0x2d423e83510ffa 0x10c431b802b0fd6 0x14140d4817b0abe 0x1e9c27081051d66) (w 0x6bc36682451492 0x5762a489be811b 0x5de04689dd0fed 0x5dc2ba81830f4d))))) (q (q (q (q (w 0x2d404687f70a92 0x3c7c714892c82ef 0x46c11c835302da 0xbcc35285750ae6) (w 0x280428a868d130e 0x27e405a41af8a92 0x9163d3851d0306 0x14145838cd50ff1)) (q (w 0x121c329898704fa 0x28042658a9f0a4e 0x4446a986190c2e 0x1ff43f78d510aaa) (w 0x1a3425181771002 0x330214dc0b5048a 0x6a46548dd514ca 0x70c3d343598f12))) (q (q (w 0x3ac474084430ff2 0xa6c3fa84950d12 0x20043fe87ef06b2 0x9143fb80b502ee) (w 0x132463480068537 0x1fe42fa89870a0a 0x13821acc0b51002 0x316c30686a71cde)) (q (w 0xd6417e8679077a 0x9143fb81770e86 0x4ec24a829b0fd6 0x1c62a87a686b3) (w 0xa6c3f583591746 0x2d463f87fa86b3 0x13c5c143699002 0xf845b08c13075e)))) (q (q (q (w 0xf7c1a883691a8a 0x9143fb8177016a 0xda624a829b0fd6 0x1c3fc85f50125) (w 0x6a453286af18b6 0x2d41b483590f12 0x9143fb81771002 0x1fac51f80b4848b)) (q (w 0x91612287f50536 0x26da14dc0c918a5 0x38432a86530b46 0x7062a481c086b3) (w 0x3a821b4cf350701 0xa04400438389ce 0x14be2a1815088df 0x16062fa85cd0ff1))) (q (q (w 0x295a2c2c33f1a21 0x17ae3d385a3896a 0x1e9c3f684b51169 0x181612287f28bdf) (w 0x4b40ac8c7b00a5 0x6a407880f70e86 0x17c43fb87f5000e 0x1fbc30281af11da)) (q (w 0x26ca302c7a70ffa 0x32cc492460d8192 0x1836064860d0f12 0x183630681810f4d) (w 0x43c0a2817d0f4d 0x18343f686050f12 0x8c36d460d8192 0x155c25484ab1582)))))) (q (q (q (q (q (w 0x2b9c17980450cae 0x43c0a386d705c2 0x1ff43f786050f12 0x17ac30683510192) (w 0x2d42f740458c1a 0xcea022c0450bd7 0x18163c4833b867a 0x271a306c6010f49)) (q (w 0x2f8c6fb84db00ba 0xc6c4ed405d825e 0xade15b80068c2f 0x9445268e1b0585) (w 0x15d2312c37506f6 0x3e427146338a12 0xa946398ed489c7 0x37ac00389370c6b))) (q (q (w 0x19162718ac30b3a 0x1a8c06489a51249 0x19143fc86030786 0xccc13f8de70eaa) (w 0x1ffc3b6837506f6 0x1fac20786370ffa 0x200c36387a7116a 0x1fcc1b584b5146e)) (q (w 0x158410487f48787 0x1b1c05a858b0fda 0x35641fc46038d56 0x2f541178dfc8c8b) (w 0x192e18b8d6706f6 0xfb674686cb07d9 0x2fe05f80bb1511 0x1a0e7c1cf000d)))) (q (q (q (w 0xb4c00342cf859e 0xb5e16b800685a7 0x1a168c2d1000d 0xcb4003432b8656) (w 0x3ee07d8006865b 0x1a16ac2d5000d 0xaf407f42cd859a 0x3c6078800681ff)) (q (w 0x1a07ac0f5000d 0x3f400340f781ee 0x199e33e800681fb 0x1a33dc67b000d) (w 0xacc00341d383a6 0xad615a80068567 0x1a0eac1d5000d 0xaf40f141dd83ba))) (q (q (w 0x19f64cf800683c7 0x1a33fca97000d 0x29ac00346218c42 0x1abe4da80068d33) (w 0x1a120c241000d 0x197c003426984d2 0x1ac615e8aa08cbf 0x1a35dc959000d)) (q (w 0x235c00346c38d86 0x1b765b280068d9f 0x1a36fc93f000d 0x23cc00346e59536) (w 0x1be65cd80068ddb 0x1a38fcbdf000d 0x30fc003473d9912 0x1d5661580068e8f))))) (q (q (q (q (w 0x1a063c0c7000d 0x333c003475795e6 0x1dce42880068ecf 0x1a3c3cba3000d) (w 0x24d4003478b9992 0x1e9647780068f3f 0x1a3d4cd35000d 0x34ec003420d841a)) (q (w 0x1f2660080068f63 0x40a3e7cba1000d 0x342c0034103857a 0x1f6652d80068fa3) (w 0x1a3f3ccf7000d 0x261400347e995ca 0xe8615e83a08fff 0x1a402ca53000d))) (q (q (w 0xaf441046ad8d5a 0x1bc615e86f0900f 0x1a13cc279000d 0x3704003480999ae) (w 0x203e5398006901b 0x1a408ca27000d 0x3ba400343c98792 0x205615e8e6e9027)) (q (w 0x1a264c4c9000d 0x300c00347db8fb6 0x1a9e3538006902f 0x1a40dc931000d) (w 0xaf42e2405980b2 0x207653c80068b8b 0x1a1e3c3c7000d 0xaf40ef41d983b2)))) (q (q (q (w 0x208615e89e683bf 0x187a428ccad000d 0x255400342bd857a 0x21865cc80068c3f) (w 0x1a433ca2f000d 0x1654003489192a6 0x6760ce80068b2b 0x1a2f0c5e1000d)) (q (w 0xa3c003489b91fe 0x11e623c8006851f 0x1a1e5c3cb000d 0x17b4003437d86fa) (w 0x1e24080068bdb 0xec61d8894d15f5 0x842558657136d 0x26cc41240238046))) (q (q (w 0x12ae15389e48903 0x12060be80db0901 0x5540ac806d1135 0x40e0818bfa9177) (w 0x33f2046c5dd0119 0x6a43ca852301b6 0xaa461c2fb10da 0x1fd413c887f0bea)) (q (w 0x120429180db1352 0x21b441781a90f2a 0x2d3a240c8c305f6 0x212461c5970c22) (w 0x17d46c28e1712f2 0x153c11b40858d1a 0x6744f842378aae 0x12043ea880907e2))))))))) (q (q (q (q (q (q (q (q (w 0x232e689886a918f 0x2082042cb350109 0x20944638821854e 0x231c6348794918f) (w 0x43c75a48d1904a 0x31641c982990eee 0xc2c46883f10d96 0x120415388c901c2)) (q (w 0x231c3ca886d104a 0x195c5da82fa8727 0x1e54436882505c2 0xfc44128351118e) (w 0x1f5424083931012 0x20944638795021e 0xd3438543938fea 0x21fa404c6e1068e))) (q (q (w 0x20bc17d48c78bb6 0x22ea468c86d1193 0x286a45dc71f1412 0x17ec5ff48d781b6) (w 0x261c257814b0086 0x5f446b81c3016e 0x220c17d852301b6 0x120445d8795109e)) (q (w 0xe4c468867f07e2 0x235c17d40b790da 0x234445d879510da 0x2dc08284810726) (w 0x221c464880e816f 0x21b42408393016e 0x177444340b78faa 0x194c2df44818fea)))) (q (q (q (w 0xbdc58f8e389177 0x1cfc6c2863f1c56 0x1a346ac890b122a 0x153c2ab874a8c7f) (w 0x21f46ea80b68e97 0x3cc53487f491bb 0x2374504815502b2 0xdac4a2887d016e)) (q (w 0x13de28e84f691bb 0x13dc29f84330ae5 0x30ec28e86a50bd2 0x18444834433864a) (w 0x17d43ce8c3b0c7e 0x1e8c3d08c8d0f32 0x23be635877a89ef 0x1062479c469173d))) (q (q (w 0x385c5fc892d075a 0x9c431848ff8bea 0x13e627c816484e3 0x307c4798d450c0d) (w 0xa5a318c5610b22 0x125457b4297861e 0x24962b08c569247 0x3244ed85110f59)) (q (w 0x24d610c89b89263 0x93430481ad0516 0x1584492858d043a 0x10bc2f980791092) (w 0x3674016803307ba 0x1a24758844309c6 0x244432e87db08e6 0x96c3e687ad0772))))) (q (q (q (q (w 0x170a271c4951702 0x180417a893103ca 0xbcc03c83330696 0xf341ee88491082) (w 0x288405d80bf0a6e 0xc9427183fd1aee 0x20fc41a87cd0f5a 0x103c5c086890886)) (q (w 0x198c1dc87db04b6 0x225a271c4951222 0xccc2fa82f50592 0x1a2401582f300f2) (w 0x198c1dc87db0886 0x14dc05d84951222 0x1a2451083dd1aee 0x270417842c984b6))) (q (q (w 0x110c164889f114e 0x244432e8a290cc6 0xf741e680bb092a 0xb2612d86891442) (w 0x18442e1c5f50c7d 0x1ee43dd87c30056 0x28841ee82c90f5e 0xb6405886890886)) (q (w 0x1974514825b098a 0x1eea164c4951222 0x24c31f85d50c22 0xac3d787b90bea) (w 0x24c51487c28127 0xac0858c250cba 0x12545c08443051e 0x24e26282d90162)))) (q (q (q (w 0x227c3d18be711e9 0x1e1c32e83251452 0xac0858d9b184a 0x24c24a8b810886) (w 0x367450f88f2851f 0x2f643a58c7e8cc7 0x17d42fd8857112e 0x198c3c383dd00f2)) (q (w 0x15bc01586370216 0x2e0434484430946 0x131416c80b1092a 0xc0a049c28f0126) (w 0x24e04980170592 0xdd419989c105e9 0x1f0c44f88a70302 0xf74271831b0542))) (q (q (w 0xc0c15d8561079a 0x13246bb8a230262 0x24c3448443002e 0xa2c49a8608851f) (w 0x8740168033010e 0x38043a9824d035a 0x3abc4928be30b1a 0x3ac45c084430ac2)) (q (w 0x11cc14780930d12 0x1254488865d04b6 0x10bc2f9829e810f 0xc6c06487510066) (w 0x93624a83b90fb6 0x10bc2c586470da1 0x9341dc80330542 0x96c04984e3010e)))))) (q (q (q (q (q (w 0x12545c0828f08e6 0xff46ae88368517 0xee43ed831b0516 0x24c2718087049a) (w 0x2e04147847304b6 0x8743684087892a 0x16340d680a50c92 0x1b442c7424d8b16)) (q (w 0x11f423f821d035a 0x5841118097049a 0x156c281802d0066 0xefc007865d0976) (w 0x2e040068d9b184a 0x24c24a86891d62 0x3b9210ec087051e 0xbcc51b8537116e))) (q (q (w 0x1d92111c187068a 0x1d4411188370e92 0x8743a68753124a 0x12545c0868905b2) (w 0x2a2049c28f0126 0x351410ecd910c6e 0x3ac404380930b66 0x2102043c4950d12)) (q (w 0x229c366817b0b36 0x11f449288fd0b1a 0x21c6a2882b0ab6 0x72420b83b28127) (w 0x17d477a8b891ba2 0x229c36586068447 0x1c9c111884106a2 0x86c71b82550e16)))) (q (q (q (w 0x22942fa84c305c6 0x1ea408282a70126 0x128c1cc8a1f1946 0x110c44b88a1092a) (w 0x3514415855b0fba 0x155c2fc4093810e 0xab44de85990b4e 0x229417086510caa)) (q (w 0x1aea10dc351112e 0x177446d8be901fe 0x136c082812d0436 0xeac27e80bd07be) (w 0x12e425e8503114e 0x196c3328681184a 0x156c41587dd0126 0x110c24a84e51a8a))) (q (q (w 0x11b2049c0871876 0x1d8c02a81d106a2 0x196c25e80bb017b 0xf644538d9d1056) (w 0x138423483e11d62 0x86e04384951246 0x3b0c0828c7b13d9 0xee43ed80871056)) (q (w 0x88e24a89110cb6 0x1eec435831f1081 0x229c49286230d96 0x1f6c064865b0446) (w 0x12541dc825b1222 0x872111c0871056 0x88c049c21b0126 0xfd402787528437))))) (q (q (q (q (w 0x2d841ee86630176 0x244432d821b0ba2 0x24c23983b904b6 0x2eb45424093892a) (w 0x4d210ec3df0437 0x21c05d87531b36 0x244432d821d04b6 0x88e23983b9092a)) (q (w 0x13344198c530f85 0x22c445c8830849b 0x137c29b83cd049a 0x21c111811d13da) (w 0x96c06487db0126 0xee424a89110cb6 0x88e45c8c82823b 0x88e11185dd0fd5))) (q (q (w 0x366c07982e70749 0xb9c1fe424d8276 0x95609d8d9b01e6 0x47449280870445) (w 0x27b405d8134823b 0x95408e85370447 0x96c488865b043a 0x21c24a84730772)) (q (w 0x242400c411d8126 0x3fc27084db002e 0x196c3328c25102a 0x178210ec11d092a) (w 0xb3a12ac6f9158a 0x19240528eeb006e 0x14c33484db00aa 0xde23e839907be)))) (q (q (q (w 0x6b401b82550ec1 0x11f447e858d0d9a 0x199c29b811d010e 0x132424a87db0f0e) (w 0x1c5439588c2814b 0x9565a285e30bee 0x227a145c5570a9e 0xa3e01d8d311902)) (q (w 0x20fc44e86110b09 0x38143e042a1913e 0xd4412a87a1108e 0x22c212ac5570a9e) (w 0xa8412a82c99a62 0x41461d84c5051e 0x14dc3a983df09b6 0x20a4145883084ab))) (q (q (w 0x1d4c78e82551066 0x1f6c26483ab014a 0x110c24a84c50f0e 0x29604980871876) (w 0x29415e821d0445 0x137a052c0870a6e 0xe6409a824301a6 0x156c28140d39d62)) (q (w 0xe8c2708cb1081a 0x88e0698665026a 0xf7c2708a6f0029 0x1b3401b81ac8487) (w 0x47423e88fd0b1a 0xde24a84b9184a 0x162c2c7847f0359 0x2f6408a42558da2))))))) (q (q (q (q (q (q (w 0x95401d828b859e 0x5862518161060a 0x6b401d838b0515 0x18bc10c82670fe2) (w 0x23cc7598c4103a2 0xdc0b085030152 0x90c26b804f00aa 0x309425c80ff0446)) (q (w 0x196c33286690d02 0x21c24a84a301a6 0x29408e80930b66 0x156c10e8ca2806f) (w 0x132405d84e10032 0xde01b811d0022 0x2a142ee814f142d 0xe6412687530746))) (q (q (w 0x4742d98443092a 0x4ec17380f31b36 0x4b412140a58126 0x29432d84b90746) (w 0x4ec6cd80f305ce 0x29608e8093092a 0x20c2069cec30f45 0x227a07fc8291a62)) (q (w 0x29401b414f8592 0xc9464d82e6806f 0x21c3b083a30036 0x199c25d83bf0126) (w 0xdc25e865b0732 0x140a043c11d092a 0x642ad8ca30182 0x196c32e8eb1010e)))) (q (q (q (w 0x125408e8037097a 0xc4c2f18738806f 0x71c0e4886b168a 0x1f0a043c2a7058a) (w 0x34c04380d918d2 0x1ee462a8798810f 0x67c3c64087810e 0x21e61d80870f56)) (q (w 0xab4049c68d1b51 0x21c2ee86e4814b 0x4a442e84bf0756 0x248c2af8495020a) (w 0x2b400b83031252 0x138405d8c5b0a0a 0xdc29585290032 0xf2c0e285aa810f))) (q (q (w 0x177440b40ad8756 0x20ac3cd835118c2 0xc0c0058087114e 0x4a477183e11246) (w 0x24a42af885d18b6 0x6427080bb002e 0x125401b852b0a52 0x225c78488a4810f)) (q (w 0x106412f40c1914e 0x1a9418583ab015a 0x320444e40ad8d1a 0x3fc1d5814f015a) (w 0x21c27b80c10756 0x4a442e8c5b097e 0x13842af83e10176 0xc0c00c89291246))))) (q (q (q (q (w 0x14a42828495002e 0x26200bc0370a56 0x3124043c3f500a6 0x21a04cc495077a) (w 0xec4234087896e 0x3fc753814e815b 0xeac70080991246 0x30424a885d097e)) (q (w 0x1d4c02a81d10c1e 0x26404384bf077e 0xf84758885d0d12 0x24a449184e10abe) (w 0x125470080a911e6 0xdc29585290a0a 0xefc05e4099802e 0x20ac3ee8087097e))) (q (q (w 0x11f400b8037114e 0xf8427089230132 0x1a241ec855f10ba 0x1faa05dc4951d62) (w 0x248c2ee88031d4e 0x125475886890132 0x21c4788402817b 0x21e1ec885d092a)) (q (w 0x183c77e80550269 0x157c2708017017a 0x3ac4344809907b2 0xb9c0434055892a) (w 0x2ec02a813b07c6 0x11f400b80370abe 0x177474040178132 0x5e01b8099002e)))) (q (q (q (w 0x2a241e68c6711b1 0xde363856114e2 0x106458d80291bdd 0x22202ac5f5159a) (w 0x6941968427078e 0xf04166803f0cbe 0x21e0ee871f00ee 0x4f436d88cf0e6d)) (q (w 0x3b8c169409981ba 0x4bc23c40bb90ba 0x19a416940bd97c6 0x2b8c2d240c18cb6) (w 0x1f8420c40d39352 0x101429988f881ff 0x10843a2411d87f6 0xdd209ec5611d1a))) (q (q (w 0x2dc43e414f8632 0x19fa0b0c4a30a2a 0x141454e41ad9412 0x4860908d6483a3) (w 0x8760748ca112ee 0x1fd2111c18f0af5 0x314c3da424393e2 0x93612180c901f6)) (q (w 0x118c4b042559042 0x83c02b857b08ae 0x1fd40e7829114d2 0x1ed444385170306) (w 0x954103889b01e2 0x93443680b710fa 0x15e3f287d50486 0x1f5418588cb049d)))))) (q (q (q (q (q (w 0x96412e8980840f 0x2fb42fa88c68487 0xa6443e8777110e 0xe441c686cb04ee) (w 0x222402b8415040e 0x1ffc0648f16840f 0x176c222886d10fe 0x232c43e830b041a)) (q (w 0xe541c686cb0616 0x105444382070512 0x15e3fa888900ae 0x81e1fd84710115) (w 0x2022126c5db0fe9 0x92c01f42558232 0x216a0edc1db0b62 0xc6c474424b98e2))) (q (q (w 0x321c28287ed1006 0x19e433881db0496 0xf6c2268e7d074a 0x176c1de83f5089e) (w 0x19b424a8ca517de 0x37543e2424b8d3e 0x39f41d28c870496 0x1a7c5f783f507b6)) (q (w 0xf22125c3bd194a 0xe940ed824b0c16 0x19e41fd83db1cfa 0x2fbc2eb83f50ce2) (w 0x92e1de8ca50d3e 0xf9c02d80fb02ad 0xfd42e684950496 0x329434f8bef077a)))) (q (q (q (w 0x16c259815684bf 0xfd42e6849507ce 0x92c34f8bef077a 0x1944351405b994a) (w 0x32406282678586 0x16c64381df0be6 0x176c125823f04be 0x125c33883bd0cf2)) (q (w 0x1084298405b994a 0xc6c1228904818b 0x182c2d881c509de 0x14145f7859d03b6) (w 0xef4338869f0966 0x108411f846b0cf2 0x76e02d8ca5092e 0x1fdc2bd817b17f5))) (q (q (w 0x141425981db074e 0x1a7c02d848308ae 0x276a0edcca5092e 0x1e9c0efc3250a3a) (w 0x321c125c0c90fee 0x1a7c02d848303b6 0x76e2ed8ca5092e 0x120c0ed80c50e79)) (q (w 0x329434f849700b6 0x304c57a80a880b7 0x33541de82fd0a56 0xcbc652875300da) (w 0x92a0edc67900b6 0x76c62486210bb6 0x16e2eb83bd00b6 0x76e24c8497047d))))) (q (q (q (q (w 0xb4a125c2b70ced 0xc2436e425f81ea 0x1e1c07a87528517 0x24da147c5d718b6) (w 0x15040b342a1854a 0xaf654f863e82cf 0x10da164c36906e9 0x12d44ff86a50d1e)) (q (w 0x1e9c3f787fd0fda 0xbf612287ec85eb 0x5c3fa80c90412 0x1a4047808a8607) (w 0x1e2473e81a701f2 0x11c41fd87c70606 0x22e0d3815b00d3 0x1fac047ca3f0bd5))) (q (q (w 0x1c40aa83039586 0x1a400b87f50116 0x1f8c17e408b834e 0x81c01a82d2860b) (w 0xd615984710146 0x12d417a8c1d1751 0x2c6c3f787fd0fda 0x93c36f40a38f4e)) (q (w 0x2442c685050146 0x10c43e3803508a6 0x2afc237403588e2 0x14944018251125a) (w 0x27fc7028b5d0a0a 0x6ac3f680a30fc6 0x199c03087eb006a 0x5f404780d70196)))) (q (q (q (w 0x361c6a98be11d32 0x1e9c21887ef0ffa 0x1fd4034808b0f12 0x1b1c6234035802e) (w 0x14942888e0a80d3 0xccc034880311d2 0x6d41ba880104fe 0x1fb425a8c6b032e)) (q (w 0x1e9c21887ef0ffa 0xd601a876d048a 0x1a341228a030fd9 0x1e22034c0170fea) (w 0x96c06486030786 0x11f462b855d075e 0x200c363823102f6 0x128c12287ed00d2))) (q (q (w 0x376a034c0351d02 0x8241bd878908aa 0x2a412d80c9096a 0x5c3fa855d0b06) (w 0x1a440080351d02 0x22e0bd82450fda 0x38943d38c5d0ed9 0x12f45c48666811f)) (q (w 0x321c0ed83ab0ff2 0x1fb4740825b0976 0x23c74d4091848a 0x9143f68e810116) (w 0x1a440080910192 0x22e00b87f5006a 0xc0c0ba86351515 0x1fac6cd8a6501f6)))))))) (q (q (q (q (q (q (w 0x82402283b90f12 0x163435b855d0152 0x1fb4740808b0b26 0x200404884b50192) (w 0x1fd4122803500d2 0x2f643fd4045802e 0x1cfc2c585810a6e 0x3a0402288030da2)) (q (w 0xd40348801096a 0x16d43d34035848a 0xd612287ed006a 0x1fdc3fe853f02a1) (w 0x11c3714045806a 0x4442678ec90292 0x15d4467850907f2 0x6843f787fd1a5a))) (q (q (w 0x1fdc18280b50fda 0x1fdc2a18045006a 0x7044014045806a 0x1abc3f787fd145a) (w 0xd43fb80fb0cce 0x1143c482b30f8e 0x130426540698fd6 0x1f9c3fc854313ee)) (q (w 0x71403481051586 0x1fac2ca80fb0cce 0xd43fb80450f12 0x1a344ae87a680d3) (w 0xc2c03487ed016a 0x1fdc3f582b31022 0x1160228789006a 0x1fdc3f688cd0169)))) (q (q (q (w 0x1142bf8045006a 0xa1a022c0350fee 0x1c3c496845b08b2 0x18cc5ae8de704a2) (w 0x192c70c8375119e 0x150c18d818f13ae 0x1fdc3f787fd05fa 0xa1a022c045006a)) (q (w 0x17d42ff85770b5a 0x1c3c65d81cd0a6e 0x2c0c6f387eb0dee 0x32741bd88b50682) (w 0x1143fa87ef0ffa 0xd43fb819b0a3a 0x77c2778cf301c6 0x6343c4851d0636))) (q (q (w 0x194434780350fee 0x14746e88b1b0d4a 0x1fb418d80350fee 0x18ca034c7a7016a) (w 0x1524500408b8a76 0x1a467687a6811f 0x1faa034c0350fee 0x200c65d88e71772)) (q (w 0x1a9447484f30ca2 0x1e7c3f684b516ea 0x1a4333893b01f6 0x1fd424a80350fee) (w 0x35ca022c245008a 0x1a3c2bd8465086a 0x1e9c25a851d0d4a 0x1e2412287ed0342))))) (q (q (q (q (w 0xd43fb87ef008a 0x1fbc3fe81c0806b 0x2f640bb8800808b 0x1fb2034cd690fda) (w 0x1fcc03480b51b32 0x15847384091806a 0x12d43bf82ca8147 0x38e01a87f30f4e)) (q (w 0xeba0a8c56111f9 0x28c0a886391d66 0x3892051c6810b66 0x31ac3b680e30ac2) (w 0x20040a8c7ed0f4e 0x200c05a80a30d8e 0x1a604887f700d2 0x1a4048c0a70fe9))) (q (q (w 0x2812034c0350fe6 0x1a442f40a38686 0xd465f87f280d3 0x153c2ab83f882eb) (w 0xbdc1a9870d036b 0x1ff43088d5918fe 0x1a3435282390fde 0x175c4004207930e)) (q (w 0x1fec0348175040e 0x2a441bc41758b9a 0x376c3fb81a30c82 0x115c23b88f30eda) (w 0x54436942079002 0x175c40083d91756 0x200c34080b50cda 0x1a429b85cd02ea)))) (q (q (q (w 0x1e24778876c82a3 0x414030807700e6 0x81c0a884db07ea 0x1a429b83c10bae) (w 0x2d43f688030d02 0x1ce0ba849b0cda 0x524764827f1ad9 0x177c57683791dc2)) (q (w 0x414096833d0f12 0xf7c5d784db0fd6 0x127403983a70082 0x1fcc3f787c70ffa) (w 0x1fb40348537006a 0x1faa039c175016a 0x1ff46bb81290c0a 0x1e9a03bc7ed0fde))) (q (q (w 0xd43f9878911ae 0x14dc03988e7020a 0x5460ba880300d2 0xb8418582a505a9) (w 0x19ec0ee80f706ea 0xcf43d38181029e 0x1d0c0a88be30fd6 0x31b405a87ed00ee)) (q (w 0x1cc47381050d02 0x1a429b81751006 0x5243298eda80d3 0xb7464a8107094e) (w 0xfe439b8ed901be 0x14f40c7821e80e7 0x1fcc034809080ef 0xc242e44069806a)))))) (w 0x9191f6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1324114371378864147),(3,5460745208107767603252),(7,119860593524869),(10,119860593524871),(11,15101255893),(12,119860593524883),(13,80273342496796),(17,3136185197056112009221),(21,123708011634800),(26,1745064),(27,77077913344504261616918626),(28,17613995112392062015314716584002502660),(29,16107708528),(34,92367500353601),(38,26297235908875983368978457),(40,104465886683271),(41,122060220211335),(42,279806489139372392445768990749),(43,64684652513255174208929847),(44,1148524020133584948),(45,15369674905),(46,8486502191233452277913),(52,15369732264),(57,144296839413392407836697261576521259417625),(59,18611342131451777346927976695854547009),(60,69826236555293),(62,106115153920052),(66,38387564214362226198855733),(67,8449478064609629872180),(69,69825498669088),(70,16175079617),(71,8523620411),(72,633902377990552206065882464388),(73,38387195144353520189653036),(74,122607224619151),(76,1182071540700742911100902374766373612128714758),(81,572019281391788079),(82,314467902622544037393436401708),(83,712789),(84,131956026753228),(86,16107044928),(87,869299743725289634),(88,7181353014),(89,1153056759638319311),(90,12953387134),(91,1013427578131193942),(93,8191322751509583790132),(94,67103315953355358341333044),(95,1148541614467227795),(96,135800693096500),(97,14647097636781151133702),(98,123160135155921),(99,968358592548855860),(105,33853317532955387902656532),(113,12886278296),(117,2028404388097684947838993942331398),(118,1906761929699564155888179903250436),(119,463924641380319239),(120,84122639949876),(122,117107988783156),(123,84122639835188),(125,117108257234996),(126,117107988668468),(127,153825244167971893765373260116539115667460),(128,163),(129,954851092201529397),(131,1787965337627713540),(133,80273342496881),(138,139649050722388),(141,67076719624269),(142,1153045213893746848),(144,262473513872351470606270898180),(146,423386197420032007),(153,126458200227942),(155,490925348289355796),(158,9408852905719288570009),(159,125908443512918),(174,572010484694515741),(176,963876429371195477),(177,69822545502228),(179,314468810091766577252920623133),(180,508942496181723153),(185,26296461114090893613383687),(187,16174817448),(198,53329870954521),(206,557137702330902851482467090484),(207,50581091885081),(214,77076142267887915081842740),(215,572015433302581314),(218,15053115179580162408514),(219,3763527634444456501268),(220,414377898989232148),(221,14647012062339038109700),(223,314470321470447075263718572076),(224,572015433302425665),(225,4685981959761013784605),(229,1315079681447600132),(230,1315106069726666756),(231,95119098552372),(232,1153045206041075745),(233,92919806599220),(234,125905424130100),(235,123159530176599),(236,8449626711987856973876),(237,117112150016204),(239,53329870954516),(240,1026915284316102788),(241,1026915284114505781),(245,97926681165491703145660485),(246,1459221260487139332),(248,6494042136800291659911),(253,382841706414252057),(254,1040437629077045423),(255,594281042255989469686505963633),(256,436896998315434009),(257,1035927981531652230),(258,1080982120351137945),(260,47833118089236),(261,83569393983517),(262,8265100717856723771444),(267,1769972931565568044),(269,74356870965632472479989895),(270,17614299425296560176395398274246606869),(271,18611342131450266005122966177324736544),(272,75318694191124),(273,53332488618049),(274,67075914080285),(275,1010193228122421060965390368800),(276,67626206666772),(277,102266259734690),(281,67074571878445),(283,38387305910391853193617452),(285,1026918033095172228),(286,32644686892790379073617996),(287,981900731069595794),(288,9002875904114023366708),(289,61026586763311),(292,117661972496408),(293,75566940623001156504936500),(294,15369683030),(295,869298643609600052),(298,262463237929061735117705232388),(299,572013781216280623),(301,123709353992340),(303,9002970472558433034292),(304,59377990410291),(305,105016045478050),(306,62871743399174749788635270),(307,59377654865940),(308,1107986125392363572),(309,9445881510652964200638),(311,113262516625542),(312,74357793419941843433873586),(314,9664471073),(316,1031427681043161140),(318,8187912261),(321,34155549010389688790777877),(325,8855405533766356074548),(326,77380661164097658315481140),(327,1031442526463115316),(329,999917327528419481),(330,959348092074500156),(331,1842030526073380910),(333,81917307691037),(334,1098981675117879348),(335,486424497910882324),(336,1148522370866266163),(343,414377898989035545),(344,2150158273189152981948456065581074),(345,12282388532),(346,12550823988),(347,12013690932),(350,2576145827362011794296208691249198),(356,14905541226988472598560),(357,46733270949908),(358,103365100077108),(359,1098981675118133300),(360,1098981675118002228),(361,1098976176620339252),(363,1107989974219931700),(366,15089819494548301324294),(367,17614360275001251874141293657641598980),(371,10939588632),(373,104465886920854),(377,8523595838),(380,33539064520726),(381,14363033628),(384,247727118711201797),(388,1080982120351064196),(404,782403796863485137507091390469),(405,106115557187636),(406,106115557072948),(408,6752228991040647995505),(413,477417848747515929),(420,69826370822199),(427,123314603042287726832926752),(428,454917993894682649),(431,32040113270980228684161049),(432,1148522920622260386),(433,12886450351),(434,33854018585800178959499308),(435,46733270949913),(438,122105677222655503794348064),(439,572019281995808830),(443,144296838723706290810476723457673614516228),(446,846771847970201652),(448,14905541226988472623148),(449,235236415746797245701980389408),(450,441403896880578610),(457,8301998720050741559382),(459,103363288014900),(462,69825498636355),(464,8264825944947502260245),(465,887298196832829572),(468,15436906723),(472,454910295165534213),(474,1459221259950268420),(475,1468220762757849094),(477,139652204838999),(482,138003005079700),(483,8707894651364148551732),(490,62126769496081),(491,13503584177088541343790),(499,1035945575865442438),(502,9408852905719422787737),(503,8523472967),(504,139652339761278),(505,116554742874144),(508,15053020595190753755202),(511,53332421566486),(512,69824827506767),(515,6107603004),(516,51682885550105),(517,67076987822125),(521,2292179711394395754880083071205420),(524,62129185718340),(527,9445881510652762874046),(534,9482513769126442344500),(537,436896996302168093),(540,53330676473909),(541,8855405513423243591812),(542,38387453479846891496267846),(544,9445881510652964102334),(545,125908847091925),(546,14227873885),(547,77380661402831324217852123),(548,5192928283521803777459652908531924),(552,72544072572557129944342660),(558,240188176235980160128348815392),(559,53331481591825),(563,831929559901757939104627564577),(572,7785390790849267400756),(573,5645379307867451392055),(576,14362214486),(580,1013422629388877957),(585,110621398517234025747955790),(591,74357940935342691024519315),(592,314470926228558829303919755310),(597,382838957366747165),(600,148380726276937133354443399985792811409452),(602,12886278205),(605,120960574849172),(609,34088551882774),(611,117660629778493),(617,52231030382612),(621,122060220711062),(622,1080982118807576628),(627,6376087612),(629,11274821693),(630,2150170652589545835751205056823317),(634,1040449725516685447),(636,14832582811),(637,76775866352537745550262422),(640,1098998719897100436),(643,123314344747336099095494722),(645,252566065176379990021716885508),(649,2150098843603384418175927833501702),(653,508960089374457885),(656,7674566190327542120497),(659,172882219891450331054649270457350421430318),(663,58280626544665),(666,279808000370424893023302664236),(668,67073766473773),(674,572024229798355023),(677,69825095983126),(684,32040297616812779986280454),(692,508962288934813749),(693,62128917282833),(706,572017630178107414),(707,1148555906574876724),(714,959367336950964276),(719,4021845122213212553269),(720,4501496501875354517541),(721,864783495955390493),(727,486444289657118765),(737,4685981961960372871234),(738,105561304424501),(739,1080995316034494638),(743,53332018831392),(755,7932924201696448471150),(758,968366838886064180),(759,12886278199),(760,46732935602205),(774,55531914272813),(779,50581897388052),(783,968374536339898420),(786,17614096554156082120668584334258864148),(787,17614238560735380151424584671998345233),(788,1148524020133707923),(789,38387305919408947113205785),(790,77380660758732454125559833),(792,1153061707440644256),(793,53332622925856),(796,77380661402831324217827543),(799,4685981961960507129922),(802,1010195948463828165405040033858),(805,35737685041184),(819,16443416628),(829,16443547700),(830,1098981675453677620),(842,69825297096763),(844,968391031027605556),(845,122602056810528),(846,314470623812604946517932359740),(851,117111142899764),(854,74356059200793092361044020),(855,1098976177224319028),(856,12685008949),(858,4686022494356280385556),(860,35738289086481),(864,1153061708313116862),(865,963868736682508340),(866,42374132432687432042625728914939805858),(871,1031417233333706804),(874,1751936540138848260),(875,69822679662617),(876,1769950938648330244),(877,1787965337157812228),(880,1823994134176776196),(881,1842008532686258180),(884,3252489),(885,10847149441632870776838),(886,117112082309172),(887,4132507568408065663029),(888,8855121764102300934165),(890,3219749),(891,3252517),(892,959348643239198748),(893,3350821),(894,3186983),(896,3252519),(898,14646976032994075500562),(899,14352044320389790793794),(900,1783483730447679532),(901,1819512527466643500),(902,1842030525603495980),(905,14610325736477352624144),(906,14499618272979467206722),(907,172883715414947216924963805186948201988159),(908,262462633392378466706752110620),(909,3350845),(913,108864805601361),(914,3252549),(918,3252551),(919,3318087),(920,25994783133581884581265412),(921,14942340130748496445506),(922,14647120165776485146642),(923,14610298737421724516418),(924,17614360195764928077464281604348329988),(925,3318097),(927,8523710524),(928,572019282331312175),(931,1031427680103465012),(932,64985740238497216365363254),(934,864771401797632064),(935,117108257243269),(937,131951194325124),(938,9002898420460879396916),(939,959348643239321652),(941,963850593599782998),(942,46732935405593),(944,819735405523927094),(947,689132665597231156),(949,67625804152854),(951,140202431144086),(953,73752887513514847591628852),(959,92369177976853),(963,118211795263540),(965,1031424931324395572),(968,1008886589873487968),(975,990910129816936500),(978,135802303709236),(980,66498779337645338905329716),(984,968361891083739188),(991,954863736451145863),(994,15034196175),(996,68916630832742366144659508),(997,140198672515126),(999,7859209280796557885492),(1000,959359640101134388),(1004,135802303840308),(1005,990909030104334388),(1007,62129185718355),(1010,140200686117036),(1012,631417429234187241342173872180),(1023,666594874036551732),(1026,633902377621486702609304911924),(1027,83568588398613),(1029,7084373967159050666048),(1030,77380661164101506740518964),(1031,72846082535909921343668276),(1032,959370086669557812),(1033,73751042726479547096080436),(1036,572024230267854903),(1037,117110606028852),(1038,74357940782199408342237236),(1047,5704687645),(1058,508942495712141344),(1062,2150098844208105591415719610859524),(1064,959348643239198744),(1066,544757999337699798199070425220),(1068,47833118335026),(1072,137999716352052),(1073,9002970490149880799365),(1075,74356280534688833165500468),(1077,32989040254996),(1083,6752310062980900307046),(1090,123314344729317302069723202),(1096,959350842464444468),(1105,7248289851),(1109,6752183940748373975134),(1111,9076667379610442629270),(1113,35738154885152),(1114,35738154885149),(1116,8523595831),(1117,60480052420646),(1118,5704917069),(1119,1148524020670759074),(1120,609136323133165828765366542398),(1122,53332152991769),(1124,117661971947573),(1126,8523620407),(1127,53332622811168),(1128,117661971955765),(1129,391843406298685460),(1130,7181320242),(1131,46731190542358),(1134,7896075758891352981590),(1135,69825297047574),(1136,51682885394454),(1137,47832917008437),(1138,572010485164728352),(1140,8523579452),(1141,5839020087),(1142,69824827531319),(1143,8412363878087015276573),(1145,131956496613585),(1146,29140413816857),(1147,60480052568134),(1149,140200551833772),(1150,1153054010859307228),(1151,2292174759029480501603294006067244),(1152,7932847631706153353351),(1153,56630687965263),(1154,12885721152),(1155,10201382936),(1157,8523726942),(1158,69822218338743175975985174),(1159,968383332164452484),(1161,15301697604),(1162,8523726910),(1163,9445746396066402181280),(1164,1148541614467235975),(1165,69825297129527),(1166,689132662241525788),(1167,869296994543542434),(1168,30240126828564),(1169,140202162692303),(1171,6715303975492518330420),(1173,8855126288044705611828),(1174,262470492037476332793191841836),(1175,968374537145360519),(1177,1107986125593690175),(1179,1148522370866495638),(1180,1148524020133937302),(1181,73752334255307820823715892),(1182,572019281996005438),(1184,968374535937269895),(1186,7895931627206777421888),(1189,1143983581094977621),(1197,62129185718332),(1199,116561118134333),(1201,87971199107217),(1202,14832607354),(1203,9408947493956988068030),(1204,382835107532316694),(1205,6510272579),(1206,2271904730338006202848682145497134),(1207,69823350833184),(1208,69825498456112),(1210,761196308224704657),(1211,32989040255012),(1212,572024230469533743),(1213,62129185456164),(1214,35737819324441),(1216,34088551882790),(1217,508962289740324932),(1219,8523710556),(1220,62129655373895),(1221,436895898602479645),(1222,4685909894469454929945),(1223,1080989267109191734),(1224,1148555905367113890),(1225,67077793128493),(1229,436895897461628953),(1233,1040432131183157383),(1234,67623992074260),(1236,59379802611732),(1237,69826370846771),(1241,30238717452308),(1246,69825297104947),(1247,436900846605959197),(1249,436899746759172128),(1250,30239925518361),(1252,30240126844950),(1253,1098995421160382485),(1254,139652338819167),(1255,47832446869511),(1256,67077793423452),(1257,963853888912793621),(1258,1108003719926767639),(1259,53332153073729),(1263,1107986123713929267),(1264,75566940623001156706558099),(1265,35737819324454),(1268,123156644626528),(1270,1108007568553975958),(1271,67077793030189),(1272,92919471218836),(1273,12885401653),(1275,53332622934081),(1276,69825498677280),(1278,1098996520874180756),(1279,35737349365785),(1280,8523595835),(1283,67075913981981),(1284,824242854582845526),(1286,77078097798420454123036742),(1287,819738700769837077),(1288,62128581353501),(1289,572024230469492830),(1297,118210789040275),(1300,9408965501208202059959),(1301,60480052568102),(1302,9408663734191759048854),(1306,314470321470415540720478142508),(1307,69823350931488),(1308,292763116058705949),(1309,91819959591047),(1310,572019281996062758),(1311,8523538487),(1313,495452590436704303),(1314,1153045213960839328),(1315,118209782243481),(1316,9445818456958974943392),(1317,67077793423420),(1318,292763115857379348),(1319,87971199107205),(1320,508942496047505425),(1323,69824693108765),(1324,1148524020133937318),(1327,8855473099851636269140),(1328,8523538494),(1331,508963389318815791),(1334,77380661420849018577494191),(1339,53332622876701),(1342,1144019871287713966),(1344,59379332644893),(1346,1108003720128938134),(1347,6510272541),(1348,1148541614467727510),(1350,1148522920622260288),(1354,56631627399206),(1359,34156176199688194714189870),(1361,9445881518900173586611),(1363,8523538497),(1365,100059920703542),(1367,77380661402821421431185430),(1370,47833118335029),(1378,4362526749),(1381,262470492258846274375257702404),(1382,59380406648868),(1383,14499438108649850052614),(1384,118210855485468),(1385,3959857188),(1386,123314603042287727034376258),(1387,138003139313814),(1388,53332488708128),(1389,69825297047577),(1390,144128933447737351),(1391,7584178224),(1397,53332421550112),(1398,46731391868947),(1399,8523595823),(1400,8855464099247370567740),(1405,454892702778163205),(1406,131949919002691),(1408,508960090381459488),(1409,1783483730917580844),(1410,34088551858201),(1411,62129185767492),(1412,15301746755),(1413,53332018855968),(1414,876604),(1415,69826572492860),(1417,508962289740324900),(1418,132504036868160),(1419,876636),(1420,6174507067),(1421,6174498845),(1422,382851049645481989),(1423,69827176046639),(1424,423388948615282714),(1426,277330608654923736974124138512),(1428,127008492937429),(1429,3099395315889445421062),(1431,56629546868774),(1433,123151745523797),(1434,6778691661),(1435,6174548027),(1436,56631627227183),(1437,59380540940324),(1438,262473817100029646078455365636),(1439,463924644199129120),(1441,3800484178484686872608),(1442,59380540940356),(1443,35737819324452),(1444,8523702366),(1445,53332488675393),(1446,418872699906048006),(1447,12027772588649064611918),(1448,572024229395554336),(1449,6778396717),(1450,69823350923296),(1451,4021845122763840700453),(1453,108312969494662),(1454,4362559520),(1455,1026940575633997924),(1456,127008023158934),(1457,8523620414),(1460,118207567093831),(1461,131406069620886),(1462,55531042119757),(1463,4362461201),(1464,7181475908),(1465,7248552027),(1466,9003020034147855515796),(1467,144296839433610434885571216589253932892164),(1468,2271899778577775274351287710793772),(1469,33854018585804027250196524),(1470,571992890025566240),(1471,463926291318824992),(1472,118211594346631),(1474,90717293420604),(1475,77077913330993465621053602),(1478,8191322725117680476198),(1479,53332622876704),(1480,53332622442525),(1491,62126769414176),(1492,1248986025297982627979650956592885315473129476),(1493,633902378359595187678180262094),(1495,122060220588167),(1497,1842000837849948164),(1498,46734747344921),(1501,8855446083207178076304),(1502,139646432944181),(1505,463906499438460975),(1506,69825498677277),(1508,56631426162767),(1509,53331683303456),(1511,140202431144134),(1513,454914145603756037),(1514,67077457584181),(1516,69826572509278),(1517,9445881521098123124919),(1520,47832312815641),(1521,999917328870596761),(1522,8523620381),(1525,9371914378822118522934),(1528,572019281996030017),(1529,1031445275242807444),(1531,77380661294713593589498018),(1532,262471398990104467996261335084),(1533,87971199090823),(1538,69825498578969),(1539,2068969203677620439441654931308548),(1543,69825498677273),(1544,572019281391935567),(1547,277331515939669825596911108140),(1549,53332421566496),(1550,50581897322528),(1553,391858252256043033),(1554,1098999269653364869),(1555,53331682893849),(1556,6510256195),(1558,436878302859436054),(1559,436884899660742676),(1560,436895897662758937),(1561,62129185718308),(1564,7248584771),(1565,67),(1566,83017490423861),(1569,5839020054),(1572,125908377288852),(1573,1040449725516660871),(1574,8523374642),(1575,92919001432212),(1577,30240126771220),(1578,30240126771225),(1585,1098995421161300116),(1586,35738289086496),(1588,69822679785497),(1589,62126769283089),(1590,1108007568553951367),(1591,53330676473904),(1594,292763116192899092),(1595,138003609215111),(1599,69826572509246),(1605,17613609744134922034277388468646780950),(1607,9408852908469007302810),(1610,32040223973969267557703684),(1614,436884902144081949),(1615,118209782268051),(1619,87971199107207),(1620,100616052613255),(1621,9408911456361728368806),(1623,1148524020133838998),(1625,35737819324436),(1628,508942496047562769),(1629,999917329071923353),(1640,1040435979809603750),(1644,869283249036984348),(1645,10847149439983603335174),(1646,1008928926910300366),(1647,53332018757692),(1649,1013398437112283152),(1650,2150175605558407404426254113701913),(1653,20272877106370138091793196425368715270),(1654,69825498357789),(1655,67076383744045),(1656,9076798001587258450003),(1657,50581092057133),(1660,508960090381033489),(1661,74356059173768746019111074),(1663,292749920375586836),(1664,4362584093),(1665,9408852905718818726041),(1666,1004372544080191591),(1667,69826371133527),(1671,53332488675353),(1674,508960089911697440),(1679,9445818456958840709280),(1680,761196308224704645),(1682,9445881518899099844731),(1684,391843405828882440),(1685,1324087980348203017),(1686,51682885181459),(1687,9371914347487110922366),(1688,62129320009796),(1689,508962289807368260),(1691,14905446628856175190060),(1692,262463238002884740209696759812),(1694,1013416029299310728),(1697,8818336396986193051784),(1698,127008694296791),(1699,69825632854041),(1700,62129320009764),(1703,117654254493782),(1704,69826371051545),(1705,6107619353),(1706,572017629976780822),(1708,67077793497165),(1709,47833118089224),(1711,30830043577577798159613956),(1712,8523620417),(1713,262463237744553761983627837444),(1717,2150158272886700134584118252052486),(1718,2435051291319650533380),(1719,1008926177124515936),(1720,262470492037476332790507159556),(1722,572013781216305199),(1723,122060220588179),(1724,42540468498610616544949466179386720444),(1725,116551789518869),(1726,968389931113570457),(1727,2150173130585465956269840052797468),(1730,572024230469533775),(1733,10323037385189039406528903849940698339921562222596),(1735,106113140965521),(1738,382841706011574301),(1741,120960574496901),(1744,391847256133115929),(1745,69824827506713),(1746,1013398437112578076),(1749,53332018872340),(1750,8523726871),(1754,2150185511495946056326714382131204),(1755,34155954847759911646306333),(1756,508960090381090833),(1757,9076766458802244731033),(1759,87971199082632),(1761,81915763957782),(1762,436895898468089885),(1763,959354691828908165),(1764,382835107062530056),(1765,32039153918684608174850087),(1766,88255274473445787856699396),(1767,508966138030858257),(1768,59379802447925),(1769,6752080350259691896919),(1770,1013427027099984005),(1772,391843405828792327),(1775,103912372346909),(1777,968391028141875336),(1778,968374535937269896),(1779,1751958533525987372),(1780,69823350833177),(1784,572008833883758630),(1785,35738289086512),(1786,720660063086321799),(1788,144296838723706290810587421937615168020501),(1792,1966243),(1793,436884902144024601),(1798,15089914069593136472110),(1800,14228455511),(1803,7248502869),(1804,35737685065760),(1806,122407539720160235898421252),(1807,69823350874137),(1808,382841706145816605),(1809,6107603012),(1811,68916926115772027462951048),(1816,69825767161901),(1818,15089945617330784911409),(1819,7248240693),(1821,9408965508355497377975),(1824,62129789706317),(1827,4685932398172464201781),(1830,62127776047141),(1832,32989308690452),(1833,69825498374169),(1834,8412580058565710635033),(1839,8265100695865148883040),(1840,454892702778236933),(1842,262474118261451783627883208710),(1844,51682885550135),(1845,139650796011693),(1848,1153045214564942029),(1851,83569393541144),(1853,3579060193705750372372),(1855,139646433239073),(1857,508963389520404559),(1858,118208238657671),(1859,572019281995980887),(1860,69826371108911),(1861,15089733919008555704326),(1863,59380405968901),(1866,824228558381310039),(1867,15944596504584),(1870,8264902537481343279200),(1873,9408852905718818807991),(1874,262470492037476332790977060868),(1875,8523726903),(1876,53327991848980),(1880,1108009217821393103),(1884,69827176570927),(1890,1148541614467727558),(1891,292764215503224854),(1892,17593863946245),(1893,1783476034336047136),(1894,262473817100029646079260827668),(1897,436884902009765913),(1899,53332622417937),(1900,262471096758649569834780794900),(1902,3800484196624749502471),(1903,1085491220154163353),(1907,117661972824128),(1913,2150158270771006118244577152737324),(1914,35737685082148),(1915,9445818456959243264153),(1921,117108928356404),(1922,69822679785517),(1924,69826572492892),(1925,119687788505281716136804385),(1926,50583239294995),(1928,9408924951217557569705),(1929,69826572509271),(1930,8265109703064537825376),(1931,50583239622676),(1935,8523489359),(1938,1148541614467260563),(1941,572010484829003831),(1944,69825498677313),(1945,123160135106767),(1949,1148541614736023735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720568 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1264c080490985 0x185c1538cf30439 0x1944679414f8636 0x12bc2088ed882a3) (w 0x31bc258823c82eb 0x173c60e8b370a7a 0x1fbc3fe84350ae2 0x1fcc03485050b3a)) (q (w 0x1a428289f7006a 0x1a428282230fd6 0x141429b89f683bb 0xc6c1c1420780d2) (w 0x15ec2ba87ef086a 0x8760c780690a0a 0x10941e381d90121 0x2eac296866b0852))) (q (q (w 0x173434186d3088e 0x81c10e85d71e66 0x200c1b5856f00d2 0x1160ee8035008a) (w 0x14140228b4b0fe9 0x3414678404580d2 0x1e9a048c6110c9e 0x2d40348505178a)) (q (w 0x3842022c0450fda 0x13ac15741d9806a 0x77601a87f30f4e 0x200430886b51425) (w 0x12a43278177016a 0x1a428285cd0ff6 0x1fb2103c0350fe6 0x14143bf820703ba)))) (q (q (q (w 0xd43f9878900d2 0x15f42eb820483bb 0x7742e6806900ba 0x7643fa80450fee) (w 0x1742f787ea80bb 0x6a441784dc80bb 0x1fcc3d3805d02ee 0x1fdc0ec87f5006a)) (q (w 0x337a022c1dd008a 0x145418d8dd10b3e 0x1d641eb8b4e80bb 0x2dbc57587150e56) (w 0x165c2bd8b6d08b6 0x1ff40e085d10ff6 0x1fe401a87f30fde 0x1a631b84c5008a))) (q (q (w 0x2db45e48aeb1649 0x1fcc3f787fd0af6 0x1fe43fd8597006a 0x63c03485d1008a) (w 0x1a60bb87ed0c6e 0xdd435982970369 0x25bc48a8253166a 0x7761a281870d1a)) (q (w 0x23fa103c5051e11 0x264c45187411b0a 0x3a41d8421d8d1a 0x8c611c85ae8447) (w 0x27604e809f06f5 0x1fca04fc1770fd9 0x5dc3d380350b46 0x4bc55787ea8473))))) (q (q (q (q (w 0x1a0425a80e30d4a 0xdc08281d90fea 0x23f43fd85050b2e 0x8e440185610ba2) (w 0x1fd402287f902ee 0x1a43fa403783b2 0xd43f9851703b2 0xde01b87f70f4e)) (q (w 0x1b1c2758a571005 0xdc3d380350fe6 0x145c0344037813e 0xd43f980370fee) (w 0xde0ec87f50f4e 0x1143fc84eb12b5 0x1fcc29180371002 0x2d201ac7a7006a))) (q (q (w 0x200401a87ed0386 0x1143fc87a7006e 0xa2401ac7fd0fde 0x1160e982cc806f) (w 0x1a661d82a701d5 0xd204fc34711c5 0x154421e40b58f16 0x27f2071cf1f0c36)) (q (w 0x29843ca40eb805a 0xd743d18333002e 0x5dc5b1879682ef 0x5de1ae87a30666) (w 0xaa0ecc5d90069 0x176c01a42398c6e 0x1e1429189d0847b 0x1e4c11c87a10d1a)))) (q (q (q (w 0x6bc3cb42398f32 0x5dc3c9823d0472 0x1e7461d835d0f46 0x8e618d856882ef) (w 0xd2122c9cb0d49 0x34043c2425384f2 0x5de0bb878f0666 0xd20fbc1f70069)) (q (w 0x14544d442798ba6 0x42408986d4855f 0xbd628a882285ab 0x66623181990af5) (w 0xbde41180a71049 0xd217ec1a91a41 0x177401a407b80f6 0xa5c58f8b7c8607))) (q (q (w 0x22c39983f90592 0x22e34681a308be 0x21b20d1c20d0069 0x1ddc23181a31b8a) (w 0x6a44a281a50f6a 0xa5e41d848102f6 0x6b407b8d4f0ffd 0x120402b882511ba)) (q (w 0x20ec126887f0d56 0x5847848480835b 0x6b2164c24d10fe 0x21b20d6c889052e) (w 0xdac0d682c90346 0x1f443e442978ade 0x5545fd88910d86 0x23740ce83931a7a)))))) (q (q (q (q (q (w 0x6b414b887d128a 0x31a0cec36b049a 0x1d541d1832b09f2 0x1a643cf86671e06) (w 0x13cc29841ad81f6 0x2fec0ab81a900a6 0x1a6421280fb025a 0x34f40d140538f3e)) (q (w 0x125402981ad10c6 0x14e0ce866701f6 0x1af444a8a3d13d1 0x7940f9826d111a) (w 0xe1c1bf8035041e 0xb3443080c1049e 0x56c006803d085a 0x35c2006c88b01ee))) (q (q (w 0x377c166403d83d2 0x30607b815b19b2 0x3040d6c1d30069 0x13541fa40c190de) (w 0x108c1c586810d7e 0xfc196837f0112 0x22540d682cd10c2 0x56c0d2800d0182)) (q (w 0x3dc04380f702ae 0x3474e8034801b 0x11401a400b8016 0x14c005819c801b) (w 0x2c17e80348017 0xc0c3a9400b81ee 0x3060d487b1010f 0x2c06087b10f21)))) (q (q (q (w 0x107c22341f3833a 0x225214bc681170e 0x59427f829711d2 0xcb4195837f0716) (w 0x7820b2c7d70616 0xa5e1668f15189e 0xa5c164c1cf0069 0x59416682d10cf6)) (q (w 0x21bc0f98cd90a46 0x1e4407882b7018e 0x2c0ce80530182 0x1ae03580348017) (w 0xf7c26d853717b1 0x7e401a40c1825a 0x13ec3388b6b0b96 0x22343428c4b07ca))) (q (q (w 0x306355812d0182 0x3040b2c3031125 0x176c619888a8183 0xfd423a8893006a) (w 0x174444941f380da 0xeac25641f9911a 0x121c43781c503e6 0x8fc03681570192)) (q (w 0x1dbc00884db0ace 0x46096868109be 0x1af4136827300bd 0xb3c127838b06fe) (w 0x2b5c009806d0022 0x137c33085230cea 0x30444a812d0d02 0x2c1ef8cd910de))))) (q (q (q (q (w 0xd2008c053033a 0x44742405383aa 0x329a008c19d0016 0x2c09680110352) (w 0xb9c3ee400b833a 0x1b6196837c8023 0x4a405d8b5b07e9 0x23a444f40bb825a)) (q (w 0x243c34d84da8183 0xb340f9c14d1c02 0x1f941bf81cf00da 0x111426e85ed02f6) (w 0x7ca036c56f041a 0x7ce2f6817b01ee 0xe2c1c38d430d79 0x74c0228861049e))) (q (q (w 0x7cc627812d0ea6 0x13742f6808100da 0x15bc1068e01088a 0xd400585dd0d02) (w 0x10ec627406d833a 0x8342224045808a 0x1ffc06041d38ade 0x7cc05680450616)) (q (w 0x74c2f684dd0bb6 0xdac01a806d0606 0x9a2005c00b033a 0x83c01a4045825e) (w 0x3063a3803480db 0x320cec1a51be9 0xa240f8400d81ee 0x284458d803883a7)))) (q (q (q (w 0x197433782d08073 0x21e422287fe83e7 0x83e053886f10e2 0x2b401a81cf1e21) (w 0x18dc10741cf86d6 0x6f43f4800b039e 0xb4433d8811059a 0x8ac536838e839f)) (q (w 0xad436482c9117e 0x6f40e787a503e6 0x1d1c10741cf859a 0x2c3f481cf041a) (w 0x6f601a82cd037a 0x83a0e7c54310dd 0x209a11fc00b0346 0x30411f4269947e))) (q (q (w 0x784735838c8183 0xb44093867b0476 0x55401786c30ea6 0x2c2628bfb02b6) (w 0x3040d481bd059a 0x30606081a913e2 0x2fec0ad802f0ea5 0xd4106886e805f)) (q (w 0x2c44a882711da 0xd42ee80c0837b 0x78608e856c8183 0x8ee0d489f10069) (w 0x1f4a11fc0a70015 0x73c1f9426d9e06 0x5ec0d1800b10de 0xcb445f823b072a))))))) (q (q (q (q (q (q (w 0x9ce060823f04da 0x9d43db817f0ef1 0xcac48f803482ff 0x30411f826d04e6) (w 0xa260d2897484e7 0x68c2224297806a 0x1f0a15ac00b11ca 0x13144e682b51722)) (q (w 0x5fc13981bd0016 0x68a0dec23b052e 0x2c0eb82738476 0x7c409c42978476) (w 0x55410781d50d9e 0x8ec00584c5041a 0x3804127838b0712 0xd406081bd0d92))) (q (q (w 0x15d414482748273 0x273401a820d088a 0x2c26282970272 0x1ab401a41398476) (w 0x7560eb800a837b 0x9b443d86830d59 0xc2c00580a711d2 0x111401a81390182)) (q (w 0x20120d1c1a303aa 0x2a0eac6cb101a 0x21cc43c887b1e26 0x203c0fe81d504e6) (w 0x6a4053826d049e 0x30409c82b30346 0x6a465440c18016 0x30400580a70ece)))) (q (q (q (w 0x15441a782bc8273 0x284c7438c7f0692 0x3ec05388751876 0x4e441186110d1a) (w 0x30407d800b014e 0x3b7c77b81e08273 0x1aac09c892b0d9a 0x2c05381a9098a)) (q (w 0xd209cc0c101f6 0x4e41f886cb101a 0xb9c06080fb098a 0x2e0d4800b0276) (w 0xd41b585dd0159 0x15453388228273 0x70c43d8a1100b2 0x21d443884450b2e))) (q (q (w 0x42c11f891d10de 0x30ec01a85db0272 0x30407880fb01ee 0xacc4d1400b8016) (w 0x68e71385928217 0x30407d85d510e5 0x2e11f80350016 0x9bc04b86b10719)) (q (w 0x25e05080ab0896 0x20a2050c24510d5 0x147435440ab80b6 0x243c54240c1864a) (w 0x1d24096868103ab 0x7520ebc13b0022 0x4ec0088749025a 0x33b43d541d59bc6))))) (q (q (q (q (w 0x5640d488270016 0x4ec0088749025a 0x78c0e941e19bc6 0x7820e9c00b0432) (w 0x75c5f581d50d12 0x378c09d80110e92 0x1d8452387488023 0x75427a801083ab)) (q (w 0x74c04a40119bc6 0x37c40f2805f006a 0x16c0ce853706a2 0x4c6f1890f09b6) (w 0x398412a405f825a 0x79419089811392 0x74c04a890110d6 0x67402082a71876))) (q (q (w 0x136c02d81570192 0x4b40098de3121e 0x22b444f80350016 0x2a14340805b00be) (w 0x4b40098de3121e 0x17e18187c08083 0x1f0c3dd8351127a 0x1a0426d85370082)) (q (w 0x4c6f1890f150a 0x4600884f5025a 0x52c08481131ad9 0x10fc5bd4013828a) (w 0x19444de88190083 0x3241658784812b 0x6040c387848227 0x63c0c38796833b)))) (q (q (q (w 0x3c40c0801a83a7 0x60417d41d581ee 0x6c038876883af 0x56c09381810316) (w 0x6e0bd815517f6 0x1efc51d861f03ad 0x5ec00d80fb03aa 0xacc49780348037)) (q (w 0x62e0fa803480e3 0x2f2a00dc01b0339 0xc5c706892d15aa 0x704437419d831e) (w 0x75e0c489b283ab 0x1eca0f0c47d11e5 0x17a42e241e38df2 0x7d6340863883e3))) (q (q (w 0x33ea0fec00b08f1 0x3804228420d8566 0x8ee2f18c16841f 0x204a05ec00b0179) (w 0x199c49d423f8636 0x9561cf84ec848b 0x2de2136c5e512d9 0xe6c565426f8bc6)) (q (w 0xa260748afa84e7 0xa7a14bc6190941 0x634315429f8636 0x7fe18481fe856b) (w 0x8a071c3cf01c5 0x165c76e402381be 0xb643e58a2c857b 0xa4401a42e78566)))))) (q (q (q (q (q (w 0xa6614c80348523 0xd217ec5d50069 0x20401a407f80fe 0x1d603a80348103) (w 0xd2037c06f0069 0x322c1ba403583de 0x142456c41ef86f2 0x20fc02d8838860b)) (q (w 0xcbe34181148657 0xd2640f818b0e99 0xbb2130c2611de9 0x290a1a7c6831546) (w 0x194c2d442438486 0xab412c809486d3 0x117204ac2e105ca 0xb962bd843509ce))) (q (q (w 0xaf45bf86db1d95 0xdf6172857486f3 0xcfc40c840b0129 0x8416240958d1a) (w 0x21a162c0dd028e 0x36ea1bfc075193e 0xda425443838d12 0xe1e22c89c286d3)) (q (w 0x27221c4c08102a5 0x194c08b8c230b72 0xe3607981548717 0x36fc0ac812b010d) (w 0xe36093838c8723 0xe4e1c8806b010d 0xe561c88051010d 0xe361c68dd50725)))) (q (q (q (w 0xbc419986731181 0x7dc486810505d6 0x940e643938d0e 0xc4c1548ad30586) (w 0x293a1ccc6f5042e 0x391a1cdc4c3020a 0x1ac00843a3868a 0xe9607980868023)) (q (w 0x12e023804b028d 0x1e420a3cbcf1add 0x21a1d3c7870d4e 0x55a1d7c12b024e) (w 0xe221d8c12f0102 0x5345ba43b3987a 0x19b433786971272 0x269407d43bd8cba))) (q (q (w 0xf0614a8a4b0192 0x6ca1e1c1ad0b29 0x6ce0ab815500f6 0xccc17782a51b29) (w 0x32ba1e3c68106ea 0x222a095c12b0316 0xf26449805b170a 0xa521e5c0f30529)) (q (w 0x38ea1edc86b0192 0x121410c83f50b8e 0x1f142158cdd0112 0xefc01f81a5077a) (w 0x397c043815b1b36 0xf6c413835d0256 0x20444983c90796 0x222c00587b7064a))))) (q (q (q (q (w 0x148c6db408980b6 0x2c4298939104e 0x314c41342198cea 0x86441e800b025e) (w 0x21bc073888d1126 0x86641e800b0f6e 0xf3411e8a951115 0x4bc65784df03ca)) (q (w 0x1a04192886b104e 0x2c3db886f01ce 0x184c0238730877b 0x50400e85bf0b82) (w 0x2964082830903ca 0xa9432a82ab126e 0x5f417e888d0586 0xc94435882706ba))) (q (q (w 0x1e5c3db885301b2 0xa2a0a0c637098a 0x3141fa428b86ba 0x35bc1dc87db0557) (w 0xf264918495179e 0x127a1e5ca0d13a1 0xadc5ba83dd0752 0x1ea448787cf051e)) (q (w 0x199c37683c907be 0xf2624a86810fae 0x5941e481411079 0xee41f5814687bf) (w 0x110c44541479246 0x51c1d343e18a0a 0xb420a3c3c900de 0xb4633384bd12ca)))) (q (q (q (w 0xe9e1a889ab1609 0x2e32048c0910cb1 0x22ac2f3853703ca 0x125400843c98c22) (w 0x2da41b740098012 0x371c1c84011927a 0xc601880ea86df 0x8aa075c1f706fd)) (q (w 0xd8415c82eb006a 0x2f640b242b9945a 0x15541c942eb8aaa 0x9a4175888d06c3) (w 0x226181808884d3 0x9e01480271241 0x21ba175c3131ca1 0x225426280a70112))) (q (q (w 0x2cbc160408984d2 0xf8e093862886ff 0x222c053805b10dd 0x29c1e0886e87cb) (w 0xf96181889307ca 0x20f41f2831f0f6d 0x187448a40898112 0x71c2d443438686)) (q (w 0x3844d943e58c02 0xfae41c878f0312 0xc4436d82430e11 0xa240e381b91e1a) (w 0x39c2cb82a71242 0x1d3c08289c88373 0x378c036808703ca 0x2f643380bc87f7)))))))) (q (q (q (q (q (q (q (w 0x4f60fa813d0151 0x4f2146c1ab0519 0xf8c1ca413d87da 0xe561ae81a91baa) (w 0x9ae220826b0151 0x3c00c8015010d 0x1e6c62a87ba801f 0x6668f800e802b)) (q (w 0x621c6c1a90719 0x1b200cca49122e 0x14a40f0405180a2 0x3a1f6c5910b1e) (w 0x29141f685630aba 0xf74337827087db 0xd747518a290d82 0xdd2138c6810ac2))) (q (q (w 0x21a1fec2c313be 0xa82035c06b00ea 0x3c440e40758666 0x24cc1ba42a1824e) (w 0x1e3c0c489688807 0x22443e44059072 0x105671a83f8881b 0xc340ce441799ca)) (q (w 0x17428a814e883f 0xcf408781ee80bb 0x14541be414f9876 0xdda0f7cc3b0636) (w 0x13a41c24377949a 0x11144af837c870b 0x387439c437d9096 0xdd419a8d370242)))) (q (q (q (w 0x4865a3831b0c96 0x278c19e81e900d1 0x20c42b4882880d3 0x32cc06a80688843) (w 0xf461e885bc8847 0x44a0a7c187029d 0x2d612980b50616 0x19345e180ef0071)) (q (w 0x100a01cc0e50ca2 0x2f8c6f2867502f6 0x5ec45940e5825e 0x21ac0648c3d02a6) (w 0x3c9403580e51046 0x208a0a9c6810ac2 0x25ec438440392fa 0x3c9403580e4884b))) (q (q (w 0x1c4a072c6810ac2 0x12411780c30d72 0xcf45a3831b06e6 0x1eac55582ca8187) (w 0x1e3405a879886e7 0x1a943f28d24816b 0x263a196c30b065a 0x207c17a8dd1047a)) (q (w 0x2f8a213c303104e 0x262c4df84870a6e 0x10a60bd883d0f5a 0x2046f2817b03dd) (w 0x1edc18c83c683df 0x5ec097842903de 0x7be21380811bca 0x2bac68a841f06e9))))) (q (q (q (q (w 0x2f0c3de818f067a 0x30ec71087c10f76 0x3bc6b143c7854e 0xc84188802714ce) (w 0x12ac78684af0ca6 0x1eb407385171316 0xa9c4218841108e 0xc460f78c3b078e)) (q (w 0xc4441e8e210f6d 0x7c402e431183de 0xa9c67980d280bb 0x47c21a8d6a81a7) (w 0x173c2bd857515d6 0x1ce4082838902f6 0x34c06480d501d2 0x14543778cf30626))) (q (q (w 0x30ec0f8805d1082 0xc440f78637054e 0x2f0c0618cb280bb 0x18dc02e888d107a) (w 0x7bc1538c3b0622 0x30e22c8bca80bb 0xcdc0ce841506f5 0x30c399836d0682)) (q (w 0x34e5758c3b1a2a 0x1b846b68b6f0e15 0x52c526810d0046 0x6760fd896915da) (w 0x30ec06987a10de2 0x131405881d303df 0x1cdc01181068623 0x2bac0618d150296)))) (q (q (q (w 0x38461d84050312 0x2c418888470f1e 0x35b2188c05d098a 0x8c0218d3902d2) (w 0x52c0a28a4d15da 0xe843cb8c3b03a6 0x2c4188883d1126 0x1c220b4c05d098a)) (q (w 0x4340838d6d16de 0x5a2011c02315da 0x30ec01141698606 0x5140708a4d03f6) (w 0x8e0c380e10296 0x2cf20f7c18f03dd 0x165c0778b3f0a0e 0xc4661d82a71b9a))) (q (q (w 0x22920f7c79d03dd 0x29343848311108a 0x178c6e788a88623 0x6ec37986e30622) (w 0x4c16a80430212 0xc040fd814b028a 0x30ec0f781a101c2 0x79403640438606)) (q (w 0x10e02183ea8213 0x10c41e897d0f2d 0x1082021c05d02d2 0xc0c18d80e5047a) (w 0x4840bd83b280bb 0x8f444b40e59876 0x394452823902d3 0x32cc06480d501d2)))))) (q (q (q (q (q (w 0x1ae2072c05d03e2 0x1b1c2c88ce3067a 0x17471080e508fa 0x1e62021c0430ac2) (w 0x1e8411c805d847a 0x1314058802281cb 0xc6c211402381ca 0x8c3cd87a10472)) (q (w 0x10c181802312fa 0x10e24680b88047 0x8e011882f0f59 0xc6463a80751939) (w 0x4bc1d887b30192 0x21ac064847a80eb 0x2e641c8823187a 0x19a072c3d50ee9))) (q (q (w 0xb1c0a28021021a 0x11c1bf41bb8296 0x2ddc0a481cd1a56 0x33406e86e1020e) (w 0x1ba437b87010376 0x94419b8b030e16 0x7be18d88388377 0x1d641c80750172)) (q (w 0x5143848021020d 0x860a582eb058e 0x6ec69c8add0db5 0x33406e80b99606) (w 0x386432582510042 0x684425831b1c06 0x334090402190ea 0xa9c18081ef0586)))) (q (q (q (w 0x1d43c981a10042 0x8641c884b10ea 0x1d6175823b053d 0x8ec37b81cd04c1) (w 0x3743258b5d1606 0x1c44143845f00ea 0x3b4c1ba82510732 0x1d618d81a10c96)) (q (w 0x8c439802110dd 0x41e18d81528043 0x195429a83d1153d 0xa7c42685110a4a) (w 0x35ec0cf88f505d6 0xdec12882810f66 0x21c00e818706ea 0x212c43a8baf1aee))) (q (q (w 0x41c3c985610806 0x20e4439802110f2 0x8c41c831b0046 0x63c06940218606) (w 0x34e01088c88047 0x2d741ba89031de5 0x233c3258e190c66 0x21d40e7818f13ae)) (q (w 0x21cc18d886f1096 0x34c010883910da 0x28e40198520820f 0x69c19881810722) (w 0x204635877508fe 0x48418188788243 0x2ad4411412185f6 0x34c41c886d0242))))) (q (q (q (q (w 0x2e2083c1070042 0x38647648375019a 0x61c08882090c96 0x21b442588750636) (w 0x41c3c9833b10e6 0x34c41c884b10ea 0x1c3c14340218042 0xaf41db8cda8173)) (q (w 0xa0c16540d38b2e 0x2aac3d58cdf080e 0xbd42ba857b086a 0x21a083c17b104e) (w 0x1c41d880f701e2 0x41e31b84dd020e 0xde4090c23d1051 0x10d40ba80cf01be))) (q (q (w 0xbd40d08b0b171e 0x2c461d878d104e 0x3b643c240cf814e 0xc7c16482cd0192) (w 0xb9421a8bf70616 0x34542ba857b0a6e 0x18dc7008c290a2a 0xd9a0a9c01b0566)) (q (w 0x1e5c3db8175863e 0x1b4c08380cf02a6 0x18dc05380b10042 0x1b4c0838152819f) (w 0x84067888d1056 0x33e31b80a70162 0x15d421a88bd00ed 0x20c428a801b0af6)))) (q (q (q (w 0x29c058889310ca 0x2fe411682e680ef 0x41e0a28ecd020a 0x37c16e888506f1) (w 0xaf45bf8b35020e 0xc0c03b40df8036 0x229203bc0cf0042 0x1de06780770606)) (q (w 0xe0c07b80f10691 0x33e40f82b30762 0x24145898bd30395 0x14dc37d8bf7045a) (w 0x1b4c28a8b8f044e 0xacc3e688350c6e 0x34a083c83d0312 0x1ccc39b87030e5a))) (q (q (w 0x2e3c41f88bd0a8e 0x41c42381d91616 0x33c3c7818915d6 0x20d4420883d103e) (w 0x29c01080b100ee 0x9dc0e2810880ef 0x2b7c44c8b3b1456 0x4a083c5e30bca)) (q (w 0x4e61d814b163a 0x21145d3870d044d 0x18dc61d84dd02f6 0x54e28a8b37162e) (w 0x1c9449681eb1c45 0x2e9c2bd8ecb086a 0x30ec4228d150aea 0x74c28a8b37162e))))))) (q (q (q (q (q (q (w 0x299c6da418182a6 0x7362cb8b070052 0x68437b88451d95 0xa418e879b0396) (w 0x17d435481cd1306 0x2cdc0a981811626 0x1aa20a9c515162e 0x228c59d81cd1666)) (q (w 0x223411e888b0bea 0x1dc0108153111e 0xc0c11e889c82a7 0x2cfc575821e8303) (w 0x1e842cb84dd02f6 0x2cd428a8b17114a 0x53c0c08c3b0606 0x54c0b28515162e))) (q (q (w 0x34ca0a9c0770042 0xca41da41cf875a 0x165c6d584a70d4a 0x14d45a78cf10c9a) (w 0x1cb43d68a111636 0x1cdc29b871b0e42 0x2bac06182270e0e 0x13740bd8d150aea)) (q (w 0x210442186810f1e 0x1ca0ecc5150c6e 0x6241c38d1515d6 0x1ce28a88411086) (w 0x274435486910399 0x1cc0e6cb130bea 0x30ec053851503b2 0x1ce41e88411086)))) (q (q (q (w 0x1cc0ecc303108d 0x1ce010807702a6 0x1c2fa80c9055d 0x21f4126887f00ef) (w 0x12040398021014e 0x340a039c0a700e6 0x2d409080bd817a 0x2d608085610d02)) (q (w 0x2f45558a810f55 0x48608085610d02 0xf3430789671d89 0xbb40f28a951456) (w 0x1e343cd82b302ee 0x1a0405a85f50242 0x2b1467140b58ac2 0x48631b84dd07aa))) (q (q (w 0x89418f80390595 0x1e6c3ce87850a46 0xe661d80b50242 0x4042b086810179) (w 0x8401c8072816b 0x4ec50783728073 0x1bfc4c486ea817b 0x2bb45ae86d901be)) (q (w 0x1eec3dc85f5057a 0x6c6bb8087003a 0x2c240ba80bd00e2 0x158405380b1047a) (w 0xa142528012817b 0x22645b88cf106e2 0x2c5c5868adf1142 0x2f411e814f0bca))))) (q (q (q (q (w 0x1cc2b086810072 0x148c3ef40138042 0x1e3c41f87ad176a 0x21a01cc0cf047a) (w 0x3c9407b814d1232 0x91c151806c817b 0xfa41b1803f0406 0x21c05d81ad001a)) (q (w 0x55c224812d0b12 0x13740d380bd0b0e 0x1a043c780811e4a 0x14d205dc0210ac2) (w 0x33c458d8a1104fa 0x148c257864f0916 0x2ec3d680db176a 0x20d4420803905b2))) (q (q (w 0x1a0401086370026 0x1e82009c0730ac2 0xe61818831016a 0xe41818ac50f81) (w 0x1f0201cc1d90042 0xe4181884702ea 0x2a02009c0730026 0x21fc2fa82fb098e)) (q (w 0x29c24080a7049a 0xd7c3dd40138026 0x1ecc0cd837c8073 0x1ce009886f1072) (w 0x2d40d380e51045 0x21e441c802109ba 0x109205ac0730026 0x21c00e823d0396)))) (q (q (q (w 0x208c37980711aee 0xdd414088b51bce 0x1ecc4af819313fe 0x1cc2b080b50f26) (w 0x21d441c802110f2 0x9ca010c3030026 0x3a0c34780738a4a 0x292c3548029016b)) (q (w 0x165c43a8b0712f6 0x1b205dc8710bea 0x2ea05ec2e904c6 0x21e43d9895f047a) (w 0x4c010886d10e6 0x20bc3d540138606 0x25c01980868043 0x40c0ad8dbf0532))) (q (q (w 0x66204bc17b04ea 0x299c07f40cf8a2e 0x11643dc82230b2e 0x34542bd882f19e6) (w 0x41c2228097054e 0xef204bc0130102 0xdac01080970432 0x4c11e8c3b0076)) (q (w 0x8441787ba8043 0x1ed406787768043 0x103417b8057034a 0xec35580a70042) (w 0x4f405b40218026 0x4c01086cb014e 0x25e41787b68043 0x25a40618aeb1d49)))))) (q (q (q (q (q (w 0xd6411181cf0312 0x20b441388290f1a 0x3bc0dc40cf9876 0x1e743cc85170b2e) (w 0x30ec0eb82a70f0a 0x1e6a06dc021100e 0x30ec06d88a10072 0x31543cb40398042)) (q (w 0x8f406780390f6e 0xe601080130076 0x1e12067c0a710f9 0x2a240828145105e) (w 0x5ec40384490cda 0x2dc34085610c62 0x8401c86cb014e 0xef444640218026))) (q (q (w 0xa4c0bd853707e6 0x4c1ae8d7d040a 0x20bc4e887b88073 0x201c22284a90c9e) (w 0xec11e8039012e 0x9c201cc0210026 0xe43658ea307b2 0x12a2010c0210026)) (q (w 0x2c4c354864f057e 0x29c0b089d10bea 0x33c053823d10fe 0xe6009803b0042) (w 0xe404bc0a7016d 0x732010c0130042 0x1e6c3ce87990a2a 0x36aa01cc00b0f1a)))) (q (q (q (w 0x1a84003864f0192 0x1e28a898f1052 0x2c5c1af80770f71 0xec01c8445000e) (w 0x1e61d80130042 0x1edc2918a1100a9 0x209c445859714ce 0x8f4003888f111a)) (q (w 0xe600980210076 0x89c1938bb306d1 0x1e1408985f50306 0x3240058c3b0f32) (w 0x32546184077888a 0x5f40618aeb1a2a 0x1f7c6d540db8f72 0x4c222807701b6))) (q (q (w 0x1de06484c50162 0x36e02a86151455 0x1edc2918367064e 0x1dc44687971116) (w 0x740d681e5059a 0xa2c05882ed04a6 0xb641ae82b3037a 0x2c01d8e010072)) (q (w 0x1a0426280130042 0x2fc19681f28073 0x1de5448505026a 0x19b463b82710b16) (w 0x7d422480b303c2 0x1a0401c86cb0ac2 0xe600980210016 0x2fe34181bd04a5))))) (q (q (q (q (w 0x8f404b8007019d 0x1aa2003c0130072 0x2c4c5e980ff046a 0x185430981610bea) (w 0xacc17681e51456 0x73c003868306ba 0x22043ca887f0b2e 0x8f4053884f1106)) (q (w 0x2c01c8097019e 0x1e009803b0042 0x864e280c30079 0x6a40ad829b0f65) (w 0xe600980070102 0xf61c28e411afd 0x1ecc04bc5f50181 0x8f443880130076))) (q (q (w 0x2c02067c00710de 0x31543d940df8a32 0x1c06780390f26 0x68c08e83e68073) (w 0x20409e81a90256 0x39679d81e10d96 0x10c47418271016d 0x149428881c904e6)) (q (w 0x1e4c0cf8b451a92 0xe441187b301ca 0x21c406786cb0bea 0x1c4398875047a) (w 0x21c201cc0130076 0xec0e280531a92 0x4c01c800710e6 0x79406d887080a7)))) (q (q (q (w 0xa6403f806d047a 0x111467c8a110eea 0x21bc43a80530f66 0x21cc01c800b0f26) (w 0x14e009803b000e 0x19b463b80771ce1 0x2cc0fa84490152 0x1b2c00586810ac2)) (q (w 0x2ec0b587fe80ef 0x234c064823d10e2 0x1dd40c8807710da 0x14c365828d0f66) (w 0xec4398e011046 0x4c01c800b0f26 0x65428d4053800e 0xb3413981e300ef))) (q (q (w 0x2cec5b981c50052 0x28ac30985f5160e 0x164005879310ea 0x165c1598a5903ca) (w 0x158c6bc407f90e2 0xe3c148899117ee 0xd403f886f0d96 0xacc0de80bf14b2)) (q (w 0xe4029868306ba 0x380401d800710e6 0xbf4003c3030026 0xd60a788268027) (w 0x1e3201cc50d0825 0xb5a029c81f0016 0x2c3cc407f825e 0x2de1898b188167))))))))) (q (q (q (q (q (q (q (q (w 0xf02059c0b3107d 0x20c440f80ab0636 0x2ee6f1890e8157 0x10ac062803f07ea) (w 0x25dc06481c50976 0xee434c808110d6 0xee434c80ab13e6 0x248c36981f50152)) (q (w 0x30ba01fce010026 0x6841538bc306ee 0x32465988508157 0x1a046368bab078a) (w 0x2d7420a40bf892a 0x15d422c850918de 0x1e7405f85370af2 0x30ec00987a10f1a))) (q (q (w 0x2fe0fa80a9081e 0x30c5ae8305082d 0x30ec26288310162 0x248c0fa80a9081e) (w 0x1bc1fa40cf8026 0x1a9c062890f0ea6 0x380424a87870fb6 0x2fa037c0a90772)) (q (w 0x33a05fc79703a6 0xd40f881a1029e 0x2a41dc81f1017e 0x4c49186d303ea) (w 0x33e0c687ac817f 0x1bc05f883d0f1e 0xfc49186d303ea 0x77c3c2403f8026)))) (q (q (q (w 0x9940bf81450f2e 0xcc06481b1018a 0x19741e28c250062 0x32ec5d581050612) (w 0x12545c0868113da 0x1b4c0fa80a90772 0x137a018c0131246 0x4bc040874f0176)) (q (w 0x2e443c24033892a 0x2ee3c7879703a6 0x137c3d781bb15a1 0x2740c68e031da6) (w 0x5140a5831b020a 0x141425d80c9149a 0xb6405885790aea 0x74c1dc8495098a))) (q (q (w 0xcc05d80cf0066 0xc429b86811c02 0x1b4c0fa806f0152 0x276009803f1246) (w 0xa0405fc2850375 0x74c18d8e1906ea 0x214c449888d107a 0x14dc01980bb013a)) (q (w 0x1b4c0fa806f0062 0xfc16c80b11246 0x1a0426280131c02 0x21ac18680aa8063) (w 0x1b1201fc1a10602 0x40414880370fca 0x209c0c687aa813b 0xc1406f80208157))))) (q (q (q (q (w 0x75c0c482c5019a 0xf2010c2a7021e 0x3043d540bb8b76 0x4c3c6805b131e) (w 0x15ac19287688183 0xbc2828977034a 0xfec07c8d9b038a 0xec09a87530102)) (q (w 0x1e1428e8db6805f 0xbc00940cf8f36 0xec06080cf0252 0x4c00b80311876) (w 0x543de8020805f 0xbc09d8c2d0156 0xec0828923013a 0xc424a8c6d1876))) (q (q (w 0x4c34089ed002e 0x36dc1ed83e0802b 0x223441387b7064a 0x5c018803b002a) (w 0x17200acc3b0026 0x1e6c3c2851d0796 0x9cc69887b88043 0xc1406f80c31892)) (q (w 0x2b440c48ea90192 0x4142518021031a 0xd7424a84d9079a 0x7426282d90162) (w 0xc401d8cbb0282 0x27b400a8309002e 0x92a00ac0130d02 0xa3c48786970752)))) (q (q (q (w 0x54333878700de 0x5c4918c6d09b2 0x40400984950d02 0x764478034802b) (w 0x8613b806100d9 0xc0c0098b290029 0x8441378e36802b 0xd60878e96805f)) (q (w 0x378c0ad80f9010d 0x1760bd827500f6 0x524066810d0131 0xa1a037c1890296) (w 0x379c386870f15aa 0x189c1bd83750682 0xc1418d8b5d0c96 0x15e45c881f10f5a))) (q (q (w 0x1594007840f0a6e 0x26661d80150ace 0x1d3c6cd84d50555 0xee40408de3010e) (w 0x3c2b080130012 0x27600a85670aca 0x1e1411e80970f31 0xc0c04c809d0076)) (q (w 0x63c0c187ac8133 0x39dc004805c813b 0x1760098099013a 0x214448780c50435) (w 0xee463186a70fb6 0x1a0402e86670f0e 0x3c2b08013092a 0x40400a85670aca)))))) (q (q (q (q (q (w 0x2d84181803080bb 0x12ec0648145020a 0x17429b85750a0a 0x159400783b90ac2) (w 0x26600980150ace 0x1ee44f7853511ed 0x142411482eb15a2 0xc0c01d8b09031a)) (q (w 0x51408284df079a 0x141422184bb0192 0x14dc24a86810aea 0xee404c805d081e) (w 0x542b38565001e 0x86c04340998026 0x1f6c35380c5121e 0x62404c87870772))) (q (q (w 0x4c24a868100ba 0x159c2b2800f0ac2 0xf6a02ec101002a 0x1edc4458827064a) (w 0x4c340805b0066 0x17400a85611126 0x36411040998202 0xc41b587b707be)) (q (w 0x17404c879705fa 0xc0c00980150ac2 0x2ae0be87b68063 0xc405580990f2d) (w 0x542b0805d0606 0x542b0805d028e 0x252c43d40158026 0x179440c80b08063)))) (q (q (q (w 0x2c40e0405d8bd2 0x2ae02e81c08133 0x30651a8e891259 0x258a062c1190db5) (w 0x145441e40cf834e 0x37541d240db9072 0xc8c38440098012 0x40411540e58626)) (q (w 0x3fe080824e81f3 0x2152057c101015d 0x40410641038202 0x2f608080bc820f) (w 0x6f2086c1010519 0x40415c41138202 0xce0808032823b 0x312079c0f300d5))) (q (q (w 0xa413940c5823e 0x48636583ec8203 0x4d62a6815f1641 0xdba093c12700d5) (w 0x15ca03dc1a700f6 0x70209ec57508ce 0x5bc17f41419152 0xc4c1548a010696)) (q (w 0x372c2df41478d1a 0x19e4050414d8b7a 0x54419414f892a 0x544404153904a) (w 0x974136415b914e 0x242c17985091e3e 0x15246078c050236 0xac45ab41618d1a))))) (q (q (q (q (w 0x1794683888e82df 0x60e1ce885282ff 0x63642480151075 0x63e43e80151129) (w 0x666450852f1119 0xba0cdc2a71bf1 0x38dc05b850902de 0x22b2017c2a915a6)) (q (w 0x21a20b7c883002a 0x99a0cfc84f002a 0xe8a09bc323026e 0xaec45741a39876) (w 0xb020d3c6890262 0x5443f41b18b42 0x5445841b9913e 0x2bc17641bb910e))) (q (q (w 0x165c59f80d2815f 0xc5c186819a837b 0x7361538bc31876 0x25dc11783350335) (w 0xfc0e6837b06ea 0xa9c5e18c3b0342 0x225400b887a807f 0xc1449641cd802a)) (q (w 0x3ae405889ef01be 0x5840c4808f0186 0x5863468c3b18d2 0x5840e7c17f0a5d) (w 0x543da41618ade 0xbf40ad41d38f86 0x21ea0b0c16103af 0xbf40cc41df8026)))) (q (q (q (w 0x14ba0b0c1610ade 0x1b8a0ccc36b03e2 0x39343268ad501de 0x3be61d82a70a72) (w 0x3bc0dc85d70159 0x3341918977038e 0xc040a281e70336 0x27145828347060a)) (q (w 0x30ec1538189021e 0x3a2a077c8cd02de 0xfe4592816300c6 0x14645ec80c100de) (w 0x1524602808f060a 0x2b2037c189181e 0x30ec03741638606 0x3bc058868d0a8a))) (q (q (w 0x8f40dc406f82c2 0x1c0c39580d30337 0x30c06f87330e2a 0x2c40c48305033e) (w 0x584077806f02c6 0x17d459f802e80df 0x146411e81b90b2e 0xbac05b8e37019a)) (q (w 0x6f403a402f833e 0x85c39786ff017e 0x35840cf802f0e16 0x3b4c325803f04a2) (w 0x6844cd8e0303e2 0x584037836b0636 0xfe2b781ce805f 0x3245958bf31225))))))) (q (q (q (q (q (q (w 0x234c6968505090e 0x150c68783f711aa 0x27240f4852f0312 0xfc0ef82a7022e) (w 0x2384162406f8402 0x2de0a88cee80eb 0x26c38e835502f1 0x34b42bc8d6d159e)) (q (w 0x524764814507a6 0x25ac2a182150426 0x14bc0888189118a 0x584017803f00de) (w 0x2232017c02f0332 0x17fc5a2403f85fa 0x17d403c406f84fa 0x2fe17e88808137))) (q (q (w 0xbf443940c3802e 0xbf441540c38186 0x21417e816881a7 0x30ec017803f0186) (w 0x209400b8822810b 0x21604281628187 0x27bc57e82371425 0x18dc3088c7f1ab2)) (q (w 0x2140b180df8d1a 0x1ed44e98c52810b 0x10c6b640ef839a 0x7a40b682c5030a) (w 0x2c1407089b31b92 0xa9c08780ef138a 0x66a021c19f005e 0x274c19282670bea)))) (q (q (q (w 0x3be01781cd0f6a 0xe429a8b390299 0x17d459a89a91c2e 0x4dc175819b0b2e) (w 0x67c02180ef01c2 0x21417e815b02c6 0x2c4753816e8073 0x20a201cc0390bca)) (q (w 0x5a2021c2f71892 0x32458380430726 0xf4c025827d0926 0xfbc3af86e1125a) (w 0x1d429c870d0e16 0xd2c1a98b490812 0x121c1cf86530922 0x29842aa8a3f0cae))) (q (q (w 0x444262868d1b46 0xbf43dd40439aa6 0x183c74586448097 0x2f6c36080630d16) (w 0x10c42b181490ed2 0x484007817b0356 0x1f0c1ae86cb1e76 0x1f0a007c0c904b6)) (q (w 0x77c0a2817b0242 0x18c3de800e80c7 0x2f843d681df0f56 0x29c0888c431aa6) (w 0x3e0218be10f6e 0x6da031c11102e5 0x1ce203ac8eb180e 0xf3c3de803d016e))))) (q (q (q (q (w 0x23ac365862d0b76 0x29c1c582a7058a 0xf606687c30f5a 0x134c0c28d2d1ad9) (w 0x2ea042c8d31a52 0x17f4679876b1312 0xf4447873913de 0xe2c0538085019a)) (q (w 0xb141a6806300ea 0x23ac6d0809f138a 0x2f84088800f054e 0xbc01c81630086) (w 0x154c54f8bd4801f 0xc02384cf0ed6 0x9ec6f386e700ce 0x7c70c864b06ea))) (q (q (w 0x2d7410481111aa6 0xdac0f88d5b030e 0x2ea2001c31b14a2 0x2d74088864b1886) (w 0xdac0f8831b030e 0x3c00180cd01ba 0x3a001c00f0412 0xc0e9801f9c3e)) (q (w 0x19540a6403981b2 0xcdc14f82c30c76 0xdec1ba813704f6 0xc0c44382fd02b6) (w 0xc6c00b818710d6 0x61c0ce403d82de 0x63c01e801310f6 0xe400f816f033e)))) (q (q (q (w 0xe017800f0006 0x3e2a88c110801 0xc00fc3030f41 0xbf406f879a805f) (w 0x1e5400a87a30f3a 0xa7a017c003005e 0xc6c2fa82950192 0xa5406482668073)) (q (w 0xc943c2403d8bea 0x1e8411e8799007a 0xc26282490606 0x9e44404003805e) (w 0x2754261402f910e 0x6ea01ec3511172 0x3ac6f240438346 0xe6c10740479282))) (q (q (w 0x20c41a888b90a6e 0x10c42381a9008e 0xbc00182790376 0x11e0d1815a8087) (w 0x641928a5710e5 0x21040d486cd0f76 0x10c0ad88a5008e 0x7e400cc02f0006)) (q (w 0x225c04d87ba805f 0x552017c02f05fa 0x6a40048dd51a5e 0xbe01781d68013) (w 0x17340174043827e 0x6a4102882a80c7 0x53c43940758006 0x1eec19280750be2)))))) (q (q (q (q (q (w 0x18c02388410d1a 0x10c00c8637005e 0x642e6815a8033 0x17344464019805e) (w 0x20a200cc02f0032 0x6a4090402f8072 0x22c45de83da8087 0x11e05381df113e)) (q (w 0xc0aa80f302b1 0xc0c65c88a480c7 0x1ec1b7877d02f6 0xbf418d80890266) (w 0xc0408019098a 0x1d455a882a80eb 0x229a03ac01905fa 0xe344158a3f0242))) (q (q (w 0x4cc03a88410352 0x64262808905fa 0x379c05c40758006 0x26e21c8074810b) (w 0xc09d812501d9 0xa9c16182c1004a 0x9603a84330a86 0x48c4718e651391)) (q (w 0x1d41538543024a 0x9419183130f7a 0x9625180750866 0xfc205bcbe50f55) (w 0x30ec0d740b98026 0xbf404d88408177 0x3362a18e688137 0xf3c1fc864f0235)))) (q (q (q (w 0x33438684cb07fe 0xf9404f85430246 0x1ce2066c5970486 0x1eb46298e6101a2) (w 0x165c1f2809f0246 0x128c61d88430656 0x26c55a8003054e 0x1ee43de80cc8137)) (q (w 0x11a04fcc3b0866 0x10340d4808d0242 0x27c04d800300b6 0x96001805b004a) (w 0xe4023c3030375 0x26e02d81b91076 0x251204fc0250006 0x120402b87b5012e))) (q (q (w 0x940dc809f06d6 0x18a012c00300b6 0x15e001836f024e 0x5ec2a18b910f59) (w 0x2d2031c00306de 0x25ec52586a90392 0x211c2fa8597160e 0x10341818da513e6)) (q (w 0x207c195836f00c6 0x128c17e88411086 0x27e0018081004a 0xbc05ac3031061) (w 0x27c001805b004a 0x18940648102805f 0x117428285191b36 0x33618d80031876))))) (q (q (q (q (w 0x15e422c845b0109 0x7c412880cd0a7e 0x306c70c83750c96 0x15c0bd831b0102) (w 0xa1402f40858006 0x160c655405f99c6 0xf3c2e081e5069e 0x1c34307875f07ae)) (q (w 0x2d7413f8597029a 0x5ec3c0889d1162 0x33401c88ee819b 0x9440f8805f0606) (w 0x941ba837b0666 0x15c0bd831b00b6 0x214206807b00ea 0xbe001802f013e))) (q (q (w 0x10c0018a870819 0xe600188330f56 0x1f142bd83e70e45 0x21c1df8d9b0a0a) (w 0x20417e812b07c6 0x15c0bd838d081a 0x3b5c3c140438006 0x69402189cd0f86)) (q (w 0xe41c6840d00ae 0xbe001802f004a 0xfd201cc0030136 0x6943e283e71776) (w 0x18dc1df8d9b00ae 0xf8c240875b00d6 0x209401c812b072a 0xc012802f1112)))) (q (q (q (w 0xbe51f802585fa 0x940178aa7103d 0xe651f80b6805f 0x10340468f130075) (w 0x94017803900ea 0x214031402f8006 0x76201cc0030102 0xe403a855517b2)) (q (w 0x94553802f004a 0x10e6e981388073 0x15c0bd8b910f76 0xe41c6840d0a82) (w 0xc017802505fa 0x6c421f8254805f 0x21ac17989150bfe 0xcfc02d887f0e7e))) (q (q (w 0x220c2518003054e 0x28da01cc31b0d1a 0xe4412805702f6 0xe601780250636) (w 0x21ac2ff82550361 0xc9403c88b90aae 0xa9c02d887f0f6a 0x9434688830946)) (q (w 0x120202bc003005e 0x209446e89cd17b2 0xc01c883b00ae 0xbc44080250d56) (w 0x1c1f8402585fa 0xbda017c2fd004a 0xbe0178025147e 0xbf401280070775)))))))) (q (q (q (q (q (q (w 0xe605d8872800f 0x1c0128aa71dcd 0x228401c807480af 0xe6003802505fa) (w 0x1c01785410085 0xaa021c0570072 0x15c003802f1d2a 0xc021840d0072)) (q (w 0x51c119870c800f 0x30ec1a28a37036a 0x2342017c31b0d1a 0x632003c007004a) (w 0x1c26281530872 0x9600384a3039a 0x30ec055881f119a 0xe60128007098a))) (q (q (w 0x1a3432d89f30141 0xf640f8495007a 0x106c1a2802f05e5 0xd0c18d8bd511d2) (w 0x174017c0190d1a 0xe401e8007098a 0x11a012c025000e 0x5445684c50046)) (q (w 0x546b0887b000e 0x2122011c025000e 0x8c41c8843035e 0x9400380151876) (w 0x1c262802e8047 0x3141448b14805f 0x211c08c8ceb01ca 0x37c17080490aae)))) (q (q (q (w 0x7c461d83511172 0x207c3468d75054e 0x64012802f1072 0x1c0f884c50046) (w 0x2d4c0628f0a805f 0xb846328df30472 0xc6c61d833d00d2 0x3a406a82a71786)) (q (w 0x21ec0a9818d1966 0x940118019005e 0x8e0038015098a 0x194c013841105bd) (w 0x262c2bd8547095e 0x21ec0188a7701ce 0x5445688a7054e 0x1c26281d305fa))) (q (q (w 0xc0c04b81ba804b 0x39fc012805b0372 0x233400184c503a6 0x74a012c007002a) (w 0x12ba013c87b105e 0x1cd428f827d01d2 0xc4c0728093018a 0x16dc08c865919d6)) (q (w 0x1242ab854f0bca 0x22e448a898105c2 0x95c2628c3b06a2 0x1c782868d054e) (w 0xbe00384c50032 0xbc0c78009004d 0x542628003004a 0x20ca004c023000e))))) (q (q (q (q (w 0x240038015016e 0x131441780c28047 0x1c01188270f56 0x281c3d640098012) (w 0x1a344f98a371072 0x37940bd86890066 0x1c00180090102 0x5ec06483fc8047)) (q (w 0x4bc3448de502ae 0x1ac00380030012 0xc6400480030576 0x63c0678782804b) (w 0xccc1ba8c9d032e 0x74c18c802505de 0x542628023031a 0xc004812f0d12))) (q (q (w 0xf243dd4023800e 0x26fc5ec8872804b 0x363c13a8549004a 0xcc09783030076) (w 0xbf400380090d12 0x592012c0230006 0x131401280190792 0x1c0018009025e)) (q (w 0x6a40408de48033 0x8c00480070006 0x9d46dc81ba804b 0x363c18180310f06) (w 0xc09786890066 0x225401184c50012 0x1c00a80250032 0x161408280108007)))) (q (q (q (w 0x4d2003c611067e 0x1e52004c48f0a22 0x463c280150416 0x362a00cc2b704bd) (w 0x52458b80cb1bb2 0x147403b8e7b01ae 0xc08b8c3b032a 0x61c19e804c8047)) (q (w 0x2712013cac5004b 0x3fc15280370212 0x18406482cd05a6 0xc0be80351366) (w 0x962518024805f 0x62019c6cb0219 0x14944c340198006 0xc01940358bf6))) (q (q (w 0x27fc010814a8067 0x144a010c0030036 0x1c5a01cc20916ba 0xd43468a610012) (w 0x1e54005883a806b 0x20b40e0403b8006 0x10e00182ce807b 0xb32023c00305a5)) (q (w 0xc07840498006 0x16e00180f480af 0x3f202ec00301ed 0xc0e5405f8006) (w 0x18e001866680c3 0x249a034c0030565 0xc33e406b8006 0x1e600180fe80eb)))))) (q (q (q (q (w 0x1a6203dc003072d 0xc35740858006 0x24e0018240811b 0x1c1204bc0030b0d) (w 0xc14e409b8006 0x28600180c6813f 0x1dca05bc0030ead 0xc3c340bb8006)) (q (w 0x31e001879e818b 0x1ffa066c0030fb1 0xc38c40cf8006 0x356001881081a3) (w 0x91206bc0030fb5 0xc40d40d98006 0x166001805881bb 0x214206fc0031039))) (q (q (w 0xc08340e18006 0x39e001861e81cb 0x1f2074c0030b29 0xc0fe407d8006) (w 0x3b6001816681d7 0x152077c00301f5 0xc00540558006 0x3c6001810a8017)) (q (w 0x6a079c0030359 0xc164401b8006 0x116001804481eb 0xa82006c0030019) (w 0xc16840f78006 0x1c6001807081f7 0xf0a07ec0030225 0xc05940ff8006)))) (q (q (q (w 0x14e00180528167 0x102001c00300fd 0xbcc48a830f063a 0xc7c47440418d3a) (w 0x22ec5da407f8a46 0x41e19f8c7e8207 0x143c245815f09e1 0x2222084c6930a9e)) (q (w 0x2240c7410b8026 0x26c62640898f2e 0x1e740e04005800a 0xc0c0a088468137) (w 0x2b143db410d9876 0x4360868827107a 0xf2089c1d51071 0x207a01ecc3b1ca6))) (q (q (w 0x27c04341199ca6 0x262091c06301ba 0x2dc25e409985b2 0x2644fc80710a0a) (w 0x26600d8063092a 0x2c404c884b0381 0x17c043409985b2 0x3cc02340b780b6)) (q (w 0x432092c06300be 0x213c0e040998132 0x43416c80b10132 0x16c09880de8133) (w 0x1a40388125010e 0x21f402dc68900c6 0x266086809910de 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1324114371378864147),(1,1108003718585311385),(2,1787998875551219766),(3,7932671970977102962743),(4,6107619357),(5,1581209),(6,12617719941),(7,69826572378191),(8,140197933883416),(9,2089172),(10,2089175),(11,15101255893),(12,134154714120339),(13,12281454625),(14,1008906378532102169),(15,10201464856),(16,55314481305027831276970004),(17,34155733464322924599287833),(18,7858704824305669341209),(19,391859351432126489),(21,123708011634800),(23,9002880392861988397081),(24,1144030862041161821),(25,140202833617041),(26,2576145826152717026292605783654429),(27,12953460911),(28,17614035677213384938839891729365278726),(29,117653516058648),(30,819724957679886361),(31,15033221216),(32,314470623812604946517932359726),(33,134153036513444),(34,1108003718115483801),(35,134152365310100),(36,12617810068),(37,835612),(38,26297235908875983368978457),(40,7010587003509603074183),(41,100059853537304),(42,34156065568771043597058077),(43,10268876947),(44,140200686051463),(45,118211795746999),(46,10268876933),(47,14295408773),(48,160531650748420),(49,2007253),(52,1499315),(53,819739254820864054),(54,96768164659336),(55,67077122334797),(56,14429905031),(57,262471399174598936928928899076),(58,134153036554404),(59,508960089374433305),(60,12953559214),(61,12617588869),(62,12953510000),(63,69824693149725),(64,1253513),(66,118211795779737),(67,9798992004),(68,123153758814232),(69,38387305919400151960002577),(70,134152365383828),(71,8523620411),(72,609131483777233877574594871346),(73,1098983875013918868),(74,38387527302859678928003094),(75,140204578439316),(76,67706930020162269350625345),(77,5608382208891123408920),(78,12885696545),(79,134153036513413),(80,118207836004499),(81,572019281391788079),(82,314467902622544037393436401708),(83,712789),(84,131956026753228),(85,572010484761903169),(86,16107044928),(87,9076667379610442629286),(88,7181353014),(89,125351036977176),(90,12214730806),(91,14295408774),(92,14363033726),(93,9003038026552105418900),(94,7047507517102942773384),(95,14362132566),(96,21103644623547587729727411729937678380),(97,1013409977488539702),(98,14430150789),(99,120960709206169),(102,16577429668),(103,81371444584540),(104,32038895677780574146494492),(105,12214648886),(106,117110606282905),(107,120960574963908),(108,959382179619283037),(109,1008922877649199168),(110,14295728275),(111,9076897068139576213652),(112,117107988676632),(113,69825901289551),(114,1107991623487553702),(115,118209782268054),(116,117110270623897),(117,950360136958001300),(118,38387305919405099762319389),(119,14295441557),(120,127005875183751),(121,1351813),(122,1417381),(123,9076897068139576238227),(124,12483674284),(125,959382181297422458),(126,135252883775671),(127,117110270533765),(128,32039855012066195602448421),(129,4058747613709515071513),(131,572019281995767863),(132,69825095966749),(133,117661972283478),(134,1008911881862111344),(137,67707668182667441191157826),(138,139649050722388),(140,7084369449262147698713),(141,67076719624269),(142,140200014872726),(144,1148541614333370528),(145,117110606282886),(146,14295646341),(153,126458200227942),(156,1581168),(158,831929559901816493596499083329),(169,100064014549046),(173,126452293746774),(174,572010484694515741),(177,917568),(178,15033303136),(183,8456593494),(186,46733606494233),(187,105015642619928),(191,123153826013271),(192,917604),(193,123153825849411),(197,12282290311),(199,123153758814294),(211,968380035039068307),(217,1008911879916142740),(220,125352782102614),(223,314470321470447075263718572076),(224,572015433302425665),(225,4685981959761013784605),(232,1153045206041075745),(233,8456421404),(236,12885819456),(237,117112150016204),(238,38387305937418398760181785),(239,14228111444),(246,1459221260487139332),(251,15503646887),(255,72544072541014339292790897),(259,121504558620773),(270,314470926117864860111369420865),(280,55529901105197),(286,229),(287,9002812832822210338877),(301,123709353992340),(308,123153825923159),(309,77380661375804778315612350),(313,32039855012066195602448388),(316,1974503),(318,8187912261),(328,12953460909),(330,959348092074500156),(331,38387564236884622717763642),(346,4685950429615349800985),(350,463926289104052231),(377,8523595838),(378,954863183070994486),(379,117661972742198),(380,33539064520726),(382,231),(385,241),(388,1080982120351064196),(407,1112489724348448852),(427,123314603042287726832926752),(432,127005874970711),(434,33854018585800178959499308),(448,14905541226988472623148),(457,1040432127760121943),(467,69826370789401),(468,15436906723),(471,100615582834820),(480,959350840853569596),(508,15053020595190753755202),(516,51682885550105),(517,67076987822125),(524,62129185718340),(546,14227873885),(580,1013422629388877957),(611,117660629778493),(640,1098998719897100436),(645,252566065176379990021716885508),(659,172882219891450331054649270457350421430318),(663,58280626544665),(666,279808000370424893023302664236),(677,69825095983126),(684,32040297616812779986280454),(737,4685981961960372871234),(774,55531914272813),(799,4685981961960507129922),(842,69825297096763),(875,69822679662617),(881,1842008532686258180),(893,3350821),(894,3186983),(900,1783483730447679532),(925,3318097),(927,8523710524),(942,46732935405593),(1029,7084373967159050666048),(1068,47833118335026),(1083,6752310062980900307046),(1129,391843406298685460),(1131,46731190542358),(1135,69825297047574),(1140,8523579452),(1142,69824827531319),(1149,140200551833772),(1151,2292174759029480501603294006067244),(1155,10201382936),(1157,8523726942),(1162,8523726910),(1165,69825297129527),(1174,262470492037476332793191841836),(1207,69823350833184),(1208,69825498456112),(1212,572024230469533743),(1219,8523710556),(1220,62129655373895),(1222,4685909894469454929945),(1223,1080989267109191734),(1255,47832446869511),(1264,75566940623001156706558099),(1279,35737349365785),(1280,8523595835),(1284,824242854582845526),(1288,62128581353501),(1297,118210789040275),(1301,60480052568102),(1307,69823350931488),(1310,572019281996062758),(1311,8523538487),(1327,8855473099851636269140),(1331,508963389318815791),(1342,1144019871287713966),(1350,1148522920622260288),(1363,8523538497),(1365,100059920703542),(1378,4362526749),(1382,59380406648868),(1389,69825297047577),(1397,53332421550112),(1399,8523595823),(1400,8855464099247370567740),(1410,34088551858201),(1412,15301746755),(1415,69826572492860),(1421,6174498845),(1423,69827176046639),(1426,277330608654923736974124138512),(1434,6778691661),(1436,56631627227183),(1437,59380540940324),(1441,3800484178484686872608),(1442,59380540940356),(1446,418872699906048006),(1448,572024229395554336),(1450,69823350923296),(1454,4362559520),(1455,1026940575633997924),(1465,7248552027),(1479,53332622876704),(1508,56631426162767),(1522,8523620381),(1528,572019281996030017),(1543,69825498677273),(1553,391858252256043033),(1555,53331682893849),(1564,7248584771),(1565,67),(1599,69826572509246),(1607,9408852908469007302810),(1640,1040435979809603750),(1663,292749920375586836),(1664,4362584093),(1674,508960089911697440),(1684,391843405828882440),(1688,62129320009796),(1698,127008694296791),(1699,69825632854041),(1704,69826371051545),(1705,6107619353),(1706,572017629976780822),(1711,30830043577577798159613956),(1718,2435051291319650533380),(1730,572024230469533775),(1745,69824827506713),(1750,8523726871),(1761,81915763957782),(1769,6752080350259691896919),(1780,69823350833177),(1784,572008833883758630),(1816,69825767161901),(1833,69825498374169),(1834,8412580058565710635033),(1857,508963389520404559),(1863,59380405968901),(1880,1108009217821393103),(1891,292764215503224854),(1892,17593863946245),(1907,117661972824128),(1931,50583239622676),(1941,572010484829003831),(1944,69825498677313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720568 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x26441c805b1075 0x3140434099821a 0x3bc0d9812d0252 0x31461d809a818b) (w 0x47c2ac403d807a 0x2fc46f880a30502 0x15244b888df011e 0x21d4411808f867e)) (q (w 0x23a01ec099007a 0x26401e88251106 0x1e5c10380c6807b 0x21f400e823d1116) (w 0x7604c803d10de 0x31c2828419107d 0x8f43c780850756 0x20e441e883b0232))) (q (q (w 0x16c00ec099003a 0xf44258112807b 0xf600e82d90162 0x213c042c1c110f9) (w 0xb64058803d1076 0x30ec055401d803a 0xfa047c165007b 0x23c01e8827000e)) (q (w 0x20f404e815c800f 0x1e00e80070f5a 0x55c02b805d010d 0xf6038812f0102) (w 0x12418380f501f1 0x3404380570142 0x152400d8b8e801b 0x1e5a01fc007003a)))) (q (q (q (w 0x7744454057807a 0xb64058823d10a6 0x74003803f00ae 0xf601e878e807f) (w 0x20f425180db181d 0x1c00e803f007a 0x3653e800c800f 0x20ec42788830109)) (q (w 0x3d40364007800e 0x3cc024401d8522 0x1c407e8122807b 0x1e1201fc0690d12) (w 0xf202bc00b17ca 0x1eaa01ec08700be 0xad202ec03f1ca6 0x174729882d0a92))) (q (q (w 0x69c043405d807e 0x17e03880f501e6 0x15c02e8445181d 0x70c0b24057800e) (w 0x222c44788530f6e 0x37401e405d847a 0x15e02b805c807b 0x195459a8e311259)) (q (w 0x153c2ab8b05055a 0x43c6aa825915b6 0x1f202ec6d706a2 0x394c43e406d8386) (w 0x1c1b580570076 0x21fc427806c8077 0x20943da823d1106 0x1e02b80070076))))) (q (q (q (q (w 0xe00180450019 0x1c1818f2b108d 0x6fc39d813c801b 0x186c718811b0702) (w 0xbcc48583390bca 0xee34685410b2e 0x30ec01d83031139 0x3dc043403b847a)) (q (w 0x116078868701fe 0x8f403188971052 0x2294022883080af 0x3cc2022c0630606) (w 0x2e3c439406d85ea 0x1b400d82790a82 0x22941c9883080db 0x1162a0804500da))) (q (q (w 0x1a1c034817705d9 0x1143cd878d03ee 0x3400381d90076 0x22c2848b24801b) (w 0x5fc5a8898d0af2 0x15040d0811b0306 0x340ec868d000e 0xee51f8006801b)) (q (w 0x20a2006c1390019 0x15043cc80571ba6 0x102c3d64045847a 0x1a5408d892d0386) (w 0x9742f28b0f16e6 0x15046c282f31216 0x1142fa8c3b0d1a 0xee01d800d000e)))) (q (q (q (w 0x38c2022c23d1ca9 0x1a5408d892d1a8e 0x9742f28b0f16e6 0x2c246c282f31216) (w 0x8f42fa868d0a82 0x1c01d804500af 0x3cac41c403b801a 0xe4c52f404591da)) (q (w 0x131405382f71216 0xec02286370a82 0x14a01dc00d000e 0x3b43c24045947e) (w 0x2c1b58c3b0f3a 0x226407687b880db 0x15c11e836b10ae 0xec006800700da))) (q (q (w 0x1ed2003c00704d2 0x360038ac5002e 0x1e5450480ef0175 0x30c034805b024a) (w 0x18c251836b000e 0x24b2006c00d047a 0x10fc2a7804100de 0x25bc48a82f3163e)) (q (w 0x1a342058b55068a 0x1fc3e0403b8302 0x36006830310f2 0x254170806f0149) (w 0x1a34205803b02e2 0x1060c0891b067e 0x7c006800b03b1 0x7e0158052801b)))))) (q (q (q (q (q (w 0x30ec48a85e50081 0x143844041867e 0x37a45ae803b163e 0x604346840b030e) (w 0xe9c2f2805c800b 0x104002403b9876 0xc0c05688a9001a 0x1c43448002800b)) (q (w 0x2a9c00240038016 0x3ec40580ea801b 0x28fc029806901fe 0x2c77380ef0d1a) (w 0x28fc00f4041898a 0x1c00680410f1e 0x2804060400d800a 0x7e00285551aa6))) (q (q (w 0x354202bc39f1b45 0x38c400f405d8bca 0x1a342cb806f01c6 0x140c0805d00ae) (w 0x28045778364803f 0x142aa8d510812 0x15c3298e3080af 0x604002801f1b46)) (q (w 0x2c3d64005801a 0x2c421400d8f0a 0x41c025401f8f3a 0x7441ba404b800a) (w 0xc7c00382f311d2 0x1431b86d10096 0x12e19f86ab06d6 0x20a44c7821d0185)))) (q (q (q (w 0x1431b80070162 0x12e61d804b047a 0x2c243dc88ff0f65 0x155c30c830f063a) (w 0xbcc48a8a371a02 0xdac02d801b000a 0xb64058823d068a 0x131c39f404b8096)) (q (w 0x21fc00285f506d6 0x12025c23d0096 0x3ac40544057947a 0x27c03d86610912) (w 0x35141ee8a2303fe 0x1a40028637000e 0x210c2e1406d8d12 0x8f40028611107e))) (q (q (w 0x1e641d3882880df 0x1bc00580050c22 0x1be11e804b1876 0x20b406682db0121) (w 0x2cec31f830b038a 0x17d42cb8b0f00ae 0x1a343088c7f00de 0x1eb202bcc3b000a)) (q (w 0x12c41f88430386 0x1be11e8c3b000a 0x8f402b82fd112d 0x1ee005890680e3) (w 0x1c00b803b10e5 0x1c403d82fd1056 0x36b200bc05700de 0x2c6c46b8987052e))))) (q (q (q (q (w 0x21c43dc85230212 0x8f40028857007e 0x5c025883f0166 0x1b43dd403b847a) (w 0x142fa873f0616 0x30e431f86110386 0x2c4002803b0bea 0x2fa00bc01705b2)) (q (w 0x220c427863f0c22 0x1400b887f0bea 0xb41844017847a 0x1a2407280e7003a) (w 0xb65538016803b 0x8f400b8a3f1051 0xfe02280168077 0x149c068827d0461))) (q (q (w 0x1c053856f0386 0x17d434689791b0a 0x5a022c005002e 0xbe4022404b80ba) (w 0x1cfc01681170a96 0x34c00b80050bea 0xfc025863f0c22 0xb4002803b0bea)) (q (w 0x3c01a403b9876 0x15bc42b88990f72 0x5c00380a7000a 0x70c3c24007847a) (w 0x30e4016801f0082 0x5c00280070bea 0x1eec34380ae801f 0x10c0c580f50f5a)))) (q (q (q (w 0xd603480630246 0x184401a83610265 0x3c02581c30c7e 0x17d461c873f0616) (w 0x5c2628005000e 0xf2002c03b005a 0x2b143dc400781fa 0x3e11e8829047a)) (q (w 0x143ca80150f45 0x1456281d2802f 0x1f02016c00502a6 0x1e14181823f0782) (w 0xcf442c8d01054a 0x29c0ef8063014e 0xd6002800f005a 0x1ac55582950169))) (q (q (w 0x29c0ef80350f1a 0xd6002802d001e 0xe2013c0a7004d 0x27fc5a182bd0c1a) (w 0x20b43d58aab0326 0x165c61d8035004e 0x472007c02d001e 0x49404688891412)) (q (w 0x1a4031805b01de 0xc0854027800a 0xdac00b80270026 0x25c4f04003800a) (w 0x62c0708027810e 0x5dc3d1868305da 0x14034812500c6 0xebc19780de8073))))))) (q (q (q (q (q (q (w 0x49401c80ef01d2 0x1403484a300c6 0xe405381de8073 0x16cc1d4836b0006) (w 0xe002823d001e 0x82013c0b7004d 0x32405b87c30316 0x128c0348115008e)) (q (w 0x9a010c00500c6 0x24a013c68300c6 0xbc417681051b86 0x8434180270316) (w 0xea41b58063024a 0x3c00d80690b66 0x74a007c23d0006 0x3c0ef80a702ea))) (q (q (w 0x1d2001c0050006 0x13c47d80f5017a 0x9c0c582f105da 0x1a0c0348063024a) (w 0xc17e88a6801f 0x94009401b800a 0x195c2858c228043 0x32c4e78d5f05c6)) (q (w 0x33fc0a48ec71d92 0x30ec08b80210326 0x6c016800301a6 0x3c0094021806a) (w 0x8f400283a9114e 0x2f402780b6804b 0x18c07a8043008e 0x334400d801311f6)))) (q (q (q (w 0xdac01281f710ee 0x1401080690006 0x21c02780bc8007 0x1a403180190086) (w 0x1f0c031802e8037 0x212400587a3022a 0x20cc0ef80050006 0x40459d4021800a)) (q (w 0x962fa8d311d06 0x2c3d1875d0f85 0x8400280031092 0x142010c0051066) (w 0x1e40c5803706b6 0x49403a8019010e 0x21240ef811500c6 0x1401080690006))) (q (q (w 0x56c29a81028033 0x1f0c5758327062a 0x345478b81e503ee 0x62401880c9003a) (w 0x1a2402f80fd0092 0x21a431b80a70216 0x1e8c00c84a30042 0x1400188490016)) (q (w 0x84001884900fa 0x185402a4027800a 0x7dc193815b1456 0x18dc00e8f1703ca) (w 0x3f402f80490192 0xac00285230d12 0x225405380b90f86 0x8400c84a3004e))))) (q (q (q (q (w 0xc42488ad113e 0x1e3a00cc23d000a 0xc0b1401d8a5e 0xc2c33a80d48043) (w 0x3bc067829501b2 0x210c00e823d107e 0x840ef80031076 0x760028019002a)) (q (w 0x106456684590201 0x74c03b851d184e 0x5bc00b85f516e6 0x7400580210372) (w 0x4200bc23d000a 0x226429740118016 0x1ef42974027847a 0xa403040238046))) (q (q (w 0x10645088acd0df6 0x1eac0ca851d06ae 0x9c2fa8023105a 0x6400e80170022) (w 0x152008c0211876 0x144403940179422 0x299c59d8029002e 0x17d42cb8e831a62)) (q (w 0xc2c0e28048803b 0x8e2fa82951676 0x20fc07782fd1082 0xa52013c23d0006) (w 0xae06480cf02d6 0x35b437386fd0001 0x6444e78e8f00ce 0x7401588d31a52)))) (q (q (q (w 0x17d43d680270f1e 0x20ec40f883f1086 0x8461d81df0006 0x1411e8019002a) (w 0x2d340b58af08003 0x273c06480cb019e 0x45c31b8149028a 0x1411e818f1116)) (q (w 0x22441387b702fa 0x4600280110042 0x9cc5e486130c79 0xa400b85110a4a) (w 0x165c5a28b3b14ce 0x5bc0e980bf0bea 0x1400a81b902a6 0x118420e4015847a))) (q (q (w 0x9e2fd85250106 0x76c2948501191d 0x9c1fc843116be 0x96c371872903da) (w 0x273c06480cb0012 0x6440a4814500ca 0x20a43dc877b022e 0x30ec03188990166)) (q (w 0x26242684027847a 0x35c13984870aa6 0xa61d585050a4a 0xc00f801d120d) (w 0x54013800b001a 0x1eea005c0030066 0x32412d802304d6 0x61402681450666)))))) (q (q (q (w 0xcc36586370ed2 0xac0a2400d822e 0x45c006812102f6 0xcc00a80270016) (w 0x2ce4321400b8006 0x940148461002e 0x34c00485f51a62 0x444015814300ca)) (q (w 0x14c3d587710322 0x54013800b105a 0xc00080110066 0x1400c802103be) (w 0x2a3407a801a8003 0xc0fb8cd105e2 0xe03481250d06 0xea40078059000d))) (q (w 0x77c00086830006 0x6002823d0032 0x6400084a30025 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h15 h20 h28 h36 h44 h58 h59 h60 h62 h64 h78 h79 h92 h100 h108 h116
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720568 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4030 u20 20),(R u1 Z9 1),(R u1 Z9 1)⟩,Z985,(R u101 Z1892 101),(R u62 Z2771 62)⟩,⟨⟨(R u100 Z187 100),Z4126,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1197,(R u100 Z2056 100),(R u121 Z3037 121)⟩,⟨(R Z507 u78 78),(R u85 Z1475 85),(R u101 Z2320 101),Z3501⟩,⟨(R u15 Z780 15),Z1636,Z2470,Z3914⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4052,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1065 85),(R u101 Z1933 101),Z2830⟩,⟨⟨Z400,Z4148,Z400,Z400⟩,Z1230,Z2112,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u15 Z530 15),Z1517,Z2347,Z3632⟩,⟨Z796,(R u37 (R u1 Z1678 1) 37),Z2548,Z3936⟩⟩,⟨⟨⟨Z88,Z4072,Z88,Z88⟩,(R u85 Z1107 85),(R u37 Z1974 37),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u65 Z443 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2168,Z3261⟩,⟨(R (R Z586 u28 28) u140 140),(R u15 Z1561 15),Z2388,Z3690⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1754 100),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3957 u78 78)⟩⟩,⟨⟨⟨Z141,Z4093,Z141,Z141⟩,(R u85 Z1156 85),Z2027,(R u121 Z2933 121)⟩,⟨Z475,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2221 u108 108),Z3325⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1592,Z2414,Z3854⟩,⟨Z932,Z1808,Z2700,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4036,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1027,(R u101 Z1898 101),(R Z2801 u126 126)⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4132,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1213,(R u57 Z2067 57),(R u121 Z3041 121)⟩,⟨Z515,Z1496,(R u62 Z2332 62),Z3521⟩,⟨(R u15 Z784 15),Z1647,Z2481,(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4057,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1073 85),(R u101 Z1939 101),Z2849⟩,⟨⟨Z404,Z4154,Z404,Z404⟩,(R u57 Z1242 57),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z542,Z1521,Z2356,Z3641⟩,⟨Z822,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4078,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1111 85),(R u101 Z1987 101),(R u116 Z2903 116)⟩,⟨Z459,Z1320,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3299⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1566,(R u15 Z2392 15),Z3742⟩,⟨Z903,Z1758,Z2639,Z3984⟩⟩,⟨⟨⟨Z172,Z4101,Z172,Z172⟩,(R u85 Z1166 85),(R u100 Z2042 100),(R u121 Z2938 121)⟩,⟨Z479,Z1384,(R u37 Z2281 37),Z3353⟩,⟨Z684,(R Z1605 u79 79),(R Z2430 u79 79),(R Z3896 u78 78)⟩,⟨Z956,(R u116 (R u100 Z1847 100) 116),(R u37 (R u21 Z2720 21) 37),(R Z4017 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4041,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1046 21),(R u37 Z1906 37),Z2811⟩,⟨⟨Z336,Z4136,Z336,Z336⟩,Z1219,(R u57 Z2080 57),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u15 Z519 15),Z1506,(R u62 Z2339 62),Z3546⟩,⟨Z788,(R Z1655 u92 92),(R Z2486 u108 108),Z3927⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4061,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1078 21),Z1958,Z2855⟩,⟨⟨(R u1 Z414 1),Z4164,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1256,Z2148,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z554,(R (R Z1551 u78 78) u126 126),(R (R Z2379 u78 78) u126 126),Z3651⟩,⟨(R (R Z826 u78 78) u79 79),Z1732,Z2592,(R Z3948 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4084,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1131 21),(R u101 Z1998 101),(R u57 Z2925 57)⟩,⟨Z465,(R Z1337 u92 92),(R (R Z2196 u59 59) u171 171),(R (R Z3312 u124 124) u126 126)⟩,⟨Z596,(R u15 Z1572 15),Z2399,Z3773⟩,⟨Z921,Z1784,(R u116 (R u100 Z2679 100) 116),Z3992⟩⟩,⟨⟨⟨Z178,Z4116,Z178,Z178⟩,(R u85 Z1170 85),Z2046,(R u121 Z2942 121)⟩,⟨Z488,(R Z1391 u92 92),(R Z2299 u173 173),Z3420⟩,⟨(R u15 Z731 15),Z1620,Z2444,Z3902⟩,⟨Z968,(R u116 (R u100 Z1854 100) 116),(R u101 (R u85 Z2746 85) 101),(R Z4021 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4045,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1060 85),(R u37 Z1911 37),Z2815⟩,⟨⟨Z353,Z4142,Z353,Z353⟩,Z1225,(R u121 Z2100 121),(R u121 Z3144 121)⟩,⟨(R u15 Z524 15),Z1512,(R u62 Z2343 62),Z3598⟩,⟨Z792,Z1659,Z2511,Z3932⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4068,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1085 21),(R u37 Z1969 37),Z2862⟩,⟨(R Z429 u137 137),(R u121 Z1274 121),(R Z2164 u108 108),Z3256⟩,⟨(R Z564 u79 79),Z1557,Z2383,Z3666⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1749 100),Z2610,(R Z3953 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4088,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1142 21),Z2019,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z471,Z1341,(R Z2217 u108 108),Z3319⟩,⟨(R (R Z616 u92 92) u108 108),Z1583,Z2403,Z3820⟩,⟨Z927,(R u100 Z1796 100),(R u116 Z2686 116),Z4001⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4120,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1190,Z2051,(R u121 Z2980 121)⟩,⟨Z500,(R u21 Z1452 21),(R u101 Z2311 101),Z3495⟩,⟨(R (R u15 Z749 15) u143 143),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3909⟩,⟨Z972,(R u37 (R Z1888 u5 5) 37),Z2766,(R Z4026 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4033 u20 20),(R u1 Z11 1),(R u1 Z11 1)⟩,Z988,(R u101 Z1894 101),Z2776⟩,⟨⟨Z262,Z4127,Z262,Z262⟩,Z1198,Z2057,(R u121 Z3038 121)⟩,⟨(R Z510 u78 78),(R u85 Z1478 85),Z2325,Z3505⟩,⟨(R u15 Z781 15),Z1640,Z2471,Z3917⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4054,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1066 85),(R u101 Z1935 101),Z2837⟩,⟨⟨Z401,Z4149,Z401,Z401⟩,Z1232,Z2117,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u15 Z531 15),(R u62 Z1518 62),(R u62 Z2348 62),Z3633⟩,⟨Z797,(R u101 (R u65 Z1692 65) 101),Z2551,Z3939⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4073,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1108 85),(R Z1983 u167 167),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u65 Z446 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2169 u108 108),Z3262⟩,⟨(R (R Z587 u44 44) u140 140),Z1562,(R u15 Z2389 15),Z3694⟩,⟨(R u85 (R u65 Z875 65) 85),Z1755,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3960 u78 78)⟩⟩,⟨⟨⟨Z146,Z4094,Z146,Z146⟩,(R u85 Z1157 85),Z2031,(R u121 Z2934 121)⟩,⟨Z476,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2222,Z3327⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1597,Z2416,Z3866⟩,⟨Z934,Z1809,(R u37 (R u21 Z2710 21) 37),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4037,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u116 Z1028 116),(R u101 Z1901 101),(R Z2803 u126 126)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4133,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1214,(R u57 Z2070 57),Z3105⟩,⟨Z516,Z1500,Z2333,Z3524⟩,⟨(R u15 Z785 15),Z1648,(R Z2482 u108 108),Z3923⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4058,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1940 101),Z2850⟩,⟨⟨Z405,Z4155,Z405,Z405⟩,(R u57 Z1245 57),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3211⟩,⟨Z546,Z1527,Z2366,Z3644⟩,⟨Z823,Z1712,(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3945 u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4081,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1112 85),(R u101 Z1988 101),Z2909⟩,⟨Z460,Z1333,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3300⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u15 Z1569 15),Z2394,Z3746⟩,⟨(R Z904 u20 20),Z1763,Z2646,Z3986⟩⟩,⟨⟨⟨Z175,Z4102,Z175,Z175⟩,(R u85 Z1167 85),(R u100 Z2043 100),(R u121 Z2939 121)⟩,⟨Z480,(R Z1388 u92 92),(R u37 Z2284 37),Z3359⟩,⟨Z690,Z1606,(R Z2432 u79 79),Z3899⟩,⟨(R Z957 u20 20),(R u100 Z1848 100),(R u101 (R u85 Z2736 85) 101),(R Z4018 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4042,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1052 21),(R u37 Z1907 37),Z2812⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4137,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,Z1220,Z2086,(R u57 Z3117 57)⟩,⟨Z520,(R u62 Z1507 62),Z2340,Z3547⟩,⟨Z789,Z1656,(R Z2487 u108 108),Z3929⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4064,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1080 21),(R u37 Z1959 37),Z2856⟩,⟨(R u1 Z415 1),(R u121 Z1265 121),Z2150,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z558,Z1553,(R (R Z2380 u78 78) u126 126),Z3661⟩,⟨(R (R Z827 u78 78) u79 79),(R Z1734 u36 36),Z2594,(R Z3950 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4085,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1133 21),(R u101 Z1999 101),(R u57 Z2926 57)⟩,⟨Z466,(R Z1338 u92 92),Z2211,(R (R Z3316 u124 124) u126 126)⟩,⟨(R Z613 u108 108),(R u15 Z1573 15),(R u15 Z2400 15),Z3774⟩,⟨Z923,Z1785,(R u116 Z2680 116),Z3996⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4117,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1171 85),(R u100 Z2048 100),(R u121 Z2943 121)⟩,⟨Z489,(R Z1392 u92 92),(R u101 Z2304 101),Z3488⟩,⟨(R u15 Z734 15),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3905⟩,⟨Z969,(R u116 (R u100 Z1856 100) 116),Z2753,(R Z4023 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4046,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1061 85),(R u37 Z1913 37),Z2823⟩,⟨⟨Z360,Z4143,Z360,Z360⟩,Z1226,(R u121 Z2102 121),(R Z3155 u126 126)⟩,⟨(R u15 Z525 15),(R u62 Z1513 62),Z2344,Z3604⟩,⟨Z793,(R u37 (R u1 Z1666 1) 37),Z2537,Z3933⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4069,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1103 85),(R u37 Z1970 37),Z2863⟩,⟨(R u65 Z434 65),(R u121 Z1277 121),(R Z2165 u108 108),Z3258⟩,⟨Z565,Z1558,Z2385,Z3668⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1751 100),Z2613,(R Z3954 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4090,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1143 21),Z2020,(R u121 Z2930 121)⟩,⟨Z472,Z1352,(R Z2218 u108 108),Z3321⟩,⟨(R (R Z617 u92 92) u108 108),Z1584,Z2409,Z3823⟩,⟨Z928,(R u100 Z1798 100),(R u116 (R u100 Z2689 100) 116),Z4002⟩⟩,⟨⟨⟨Z184,Z4123,Z184,Z184⟩,Z1191,Z2052,(R u121 Z2981 121)⟩,⟨Z501,(R u21 Z1458 21),(R u101 Z2313 101),Z3496⟩,⟨Z777,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3910⟩,⟨Z979,(R u101 Z1889 101),(R u62 Z2767 62),(R Z4027 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4034,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u116 Z1019 116),(R u101 Z1895 101),Z2795⟩,⟨⟨Z265,Z4128,Z265,Z265⟩,Z1202,Z2061,(R u121 Z3039 121)⟩,⟨Z512,(R u85 Z1481 85),Z2329,Z3517⟩,⟨(R u15 Z782 15),Z1642,Z2476,(R Z3918 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4055,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1068 85),(R u101 Z1936 101),Z2840⟩,⟨⟨Z402,Z4150,Z402,Z402⟩,Z1235,Z2135,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z532,(R u62 Z1519 62),(R u62 Z2349 62),Z3635⟩,⟨Z820,(R u101 (R u65 Z1698 65) 101),Z2560,(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4074,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1109 85),(R u101 Z1985 101),(R u116 Z2890 116)⟩,⟨(R u65 Z447 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2170,Z3263⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u15 Z1563 15),Z2390,Z3701⟩,⟨Z883,Z1756,(R (R Z2620 u59 59) u179 179),(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z152,Z4095,Z152,Z152⟩,(R u85 Z1158 85),(R Z2033 u36 36),(R u121 Z2935 121)⟩,⟨Z477,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2276,Z3328⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R Z1600 u79 79),Z2420,Z3868⟩,⟨Z936,Z1811,(R u37 (R u21 Z2716 21) 37),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4039,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u116 Z1031 116),(R u101 (R Z1904 u69 69) 101),(R Z2804 u126 126)⟩,⟨⟨Z300,Z4134,Z300,Z300⟩,Z1216,(R u57 Z2074 57),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u15 Z517 15),Z1501,(R u62 Z2335 62),Z3525⟩,⟨(R u15 Z786 15),(R Z1653 u92 92),(R Z2483 u108 108),Z3924⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4059,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1076,(R u101 Z1941 101),Z2852⟩,⟨⟨Z406,Z4160,Z406,Z406⟩,(R u57 Z1248 57),(R (R Z2142 u58 58) u170 170),Z3231⟩,⟨Z547,Z1537,(R Z2376 u126 126),Z3645⟩,⟨(R (R Z824 u78 78) u79 79),Z1729,(R (R Z2566 u58 58) u178 178),(R Z3946 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4082,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1129,(R u101 Z1995 101),(R u57 Z2923 57)⟩,⟨Z462,(R Z1335 u92 92),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3310⟩,⟨Z592,(R u15 Z1570 15),(R u15 Z2395 15),Z3756⟩,⟨(R Z906 u20 20),Z1765,(R u116 (R u100 Z2676 100) 116),Z3988⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4114,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1168 85),(R u100 Z2044 100),(R u121 Z2940 121)⟩,⟨Z481,(R Z1389 u92 92),(R u37 Z2287 37),Z3412⟩,⟨(R u15 Z727 15),Z1609,(R Z2434 u79 79),(R Z3900 u20 20)⟩,⟨(R Z959 u20 20),(R u116 (R u100 Z1850 100) 116),(R u101 (R u85 Z2742 85) 101),(R Z4019 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4043,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1057 21),(R u37 Z1908 37),Z2813⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4140,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,Z1222,(R u121 Z2093 121),(R u57 Z3118 57)⟩,⟨Z521,(R u62 Z1510 62),(R u62 Z2341 62),Z3557⟩,⟨Z790,(R Z1657 u92 92),Z2488,Z3930⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4065,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1081 21),(R u37 Z1960 37),Z2858⟩,⟨(R u1 Z420 1),(R u121 Z1268 121),Z2160,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z559 u79 79),Z1554,(R (R Z2381 u78 78) u126 126),Z3663⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1735 u36 36),Z2606,(R Z3951 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4086,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1140 21),Z2009,(R u57 Z2927 57)⟩,⟨Z469,Z1339,Z2214,Z3317⟩,⟨(R (R Z614 u92 92) u108 108),Z1575,(R u15 Z2401 15),Z3810⟩,⟨Z924,(R Z1787 u36 36),(R u116 (R u100 Z2683 100) 116),Z3998⟩⟩,⟨⟨⟨Z181,Z4118,Z181,Z181⟩,Z1180,(R u100 Z2049 100),(R u121 Z2944 121)⟩,⟨Z495,Z1393,(R u101 Z2307 101),Z3489⟩,⟨(R u15 Z743 15),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3907⟩,⟨Z970,(R (R u100 Z1866 100) u108 108),(R u62 Z2764 62),(R Z4024 u20 20)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4049,Z35,Z35⟩,(R u85 Z1062 85),(R Z1931 u166 166),Z2824⟩,⟨⟨Z371,Z4144,Z371,Z371⟩,Z1227,(R u121 Z2106 121),(R u62 Z3166 62)⟩,⟨Z528,(R u62 Z1515 62),(R u62 Z2345 62),Z3608⟩,⟨Z794,(R u37 (R u1 Z1672 1) 37),Z2541,Z3934⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4070,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1104 85),(R u37 Z1971 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u65 Z437 65),Z1288,(R Z2166 u108 108),Z3259⟩,⟨Z566,(R u15 Z1559 15),(R u15 Z2386 15),Z3670⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1752 100),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4091,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1144 21),Z2025,(R u121 Z2931 121)⟩,⟨Z473,Z1353,(R Z2219 u108 108),Z3322⟩,⟨(R u15 Z621 15),Z1586,Z2411,Z3824⟩,⟨Z929,(R u100 Z1799 100),(R u116 (R u100 Z2692 100) 116),Z4004⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4124,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1192,(R u100 Z2054 100),(R u121 Z2982 121)⟩,⟨Z505,(R u21 Z1462 21),(R u101 Z2316 101),Z3498⟩,⟨(R u15 Z778 15),Z1634,Z2465,Z3911⟩,⟨Z980,(R u101 Z1890 101),(R u62 Z2768 62),(R Z4028 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4035,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u116 Z1022 116),(R u101 Z1896 101),Z2798⟩,⟨⟨Z286,Z4129,Z286,Z286⟩,(R Z1205 u20 20),Z2064,(R u121 Z3040 121)⟩,⟨(R u15 Z513 15),(R u85 Z1487 85),Z2330,Z3519⟩,⟨(R u15 Z783 15),Z1646,Z2477,Z3921⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4056,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1069 85),(R u101 Z1938 101),Z2841⟩,⟨⟨Z403,Z4153,Z403,Z403⟩,(R u57 Z1239 57),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨Z541,(R u62 Z1520 62),Z2351,Z3639⟩,⟨Z821,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2562 u52 52) u58 58) u178 178),(R (R Z3943 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4075,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1110 85),(R u101 Z1986 101),(R u116 Z2896 116)⟩,⟨Z455,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2188,Z3298⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u15 Z1565 15),(R u15 Z2391 15),Z3703⟩,⟨Z901,Z1757,(R u116 Z2626 116),(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4096,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u85 Z1159 85),(R Z2034 u36 36),(R u121 Z2937 121)⟩,⟨Z478,(R (R Z1367 u59 59) u155 155),(R u37 Z2278 37),Z3351⟩,⟨Z674,(R Z1603 u79 79),Z2425,Z3895⟩,⟨Z954,Z1817,(R u37 (R u21 Z2719 21) 37),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4040,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1036 u92 92),Z1905,Z2806⟩,⟨⟨Z333,Z4135,Z333,Z333⟩,Z1217,(R u57 Z2076 57),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u15 Z518 15),(R u62 Z1504 62),Z2336,Z3545⟩,⟨(R u15 Z787 15),(R Z1654 u92 92),(R Z2484 u108 108),Z3925⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4060,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1077 21),Z1957,Z2854⟩,⟨⟨(R u1 Z408 1),Z4161,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1251 57),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z548,(R (R Z1550 u78 78) u126 126),(R (R Z2378 u78 78) u126 126),Z3649⟩,⟨(R (R Z825 u78 78) u79 79),Z1730,(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4083,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1130 21),(R u101 Z1996 101),(R u57 Z2924 57)⟩,⟨Z463,(R Z1336 u92 92),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3311 u124 124) u126 126)⟩,⟨Z593,Z1571,(R u15 Z2398 15),Z3757⟩,⟨Z920,Z1782,(R u116 Z2677 116),Z3991⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4115,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1169 85),Z2045,(R u121 Z2941 121)⟩,⟨Z484,(R Z1390 u92 92),(R u37 Z2290 37),Z3417⟩,⟨(R u15 Z728 15),Z1614,Z2435,Z3901⟩,⟨Z967,(R u100 Z1851 100),(R u101 (R u85 Z2745 85) 101),(R Z4020 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4044,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1910 37),Z2814⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4141,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1223,(R u121 Z2096 121),(R u121 Z3143 121)⟩,⟨Z522,Z1511,Z2342,Z3560⟩,⟨Z791,(R Z1658 u92 92),(R u57 Z2490 57),Z3931⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4066,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1083 21),(R u37 Z1961 37),Z2859⟩,⟨(R u1 Z421 1),(R u121 Z1271 121),Z2161,Z3247⟩,⟨(R Z560 u79 79),(R u15 Z1556 15),Z2382,Z3665⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1736 u36 36),Z2607,(R Z3952 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4087,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1141 21),Z2011,(R u57 Z2928 57)⟩,⟨Z470,(R Z1340 u92 92),Z2215,Z3318⟩,⟨(R (R Z615 u92 92) u108 108),Z1580,(R u15 Z2402 15),Z3816⟩,⟨Z926,(R Z1788 u36 36),(R u116 (R u100 Z2685 100) 116),Z4000⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4119,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1182,(R u100 Z2050 100),(R u121 Z2945 121)⟩,⟨Z499,(R u21 Z1449 21),(R u101 Z2310 101),Z3491⟩,⟨(R (R u15 Z745 15) u143 143),(R (R Z1630 u64 64) u160 160),(R (R Z2459 u64 64) u176 176),Z3908⟩,⟨Z971,(R u37 Z1876 37),Z2765,(R Z4025 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4050,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1064 85),(R u101 Z1932 101),Z2829⟩,⟨⟨Z372,Z4147,Z372,Z372⟩,Z1228,(R u121 Z2109 121),(R u62 Z3168 62)⟩,⟨(R u15 Z529 15),(R u62 Z1516 62),(R u62 Z2346 62),Z3613⟩,⟨Z795,(R u37 (R u1 Z1677 1) 37),Z2547,Z3935⟩⟩,⟨⟨⟨Z87,Z4071,Z87,Z87⟩,(R u85 Z1105 85),(R u37 Z1972 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u65 Z441 65),Z1305,(R Z2167 u108 108),Z3260⟩,⟨Z570,Z1560,Z2387,Z3689⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1753 100),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3956 u78 78)⟩⟩,⟨⟨⟨Z139,Z4092,Z139,Z139⟩,(R Z1154 u151 151),Z2026,(R u121 Z2932 121)⟩,⟨Z474,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2220 u108 108),Z3323⟩,⟨(R u15 Z622 15),Z1588,Z2413,Z3825⟩,⟨Z930,(R u100 Z1800 100),(R (R u116 Z2695 116) u124 124),Z4007⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4125,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1196,(R u100 Z2055 100),(R u121 Z3036 121)⟩,⟨(R Z506 u78 78),(R Z1470 u157 157),(R u101 Z2317 101),Z3500⟩,⟨(R u15 Z779 15),Z1635,Z2469,Z3913⟩,⟨Z982,(R u101 Z1891 101),(R u62 Z2770 62),(R Z4029 u20 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
