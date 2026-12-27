import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2743594 : Store4 := (node (node (node (node (node (lf 57349) (lf 4094009373) (lf 8523833435) (lf 13087604776)) (node (lf 15944596496403) (lf 876621) (lf 3260709) (lf 15033417824)) (node (lf 10478020865789331144716) (lf 6376087635) (lf 3342685) (lf 10478020865789331144716)) (node (lf 7315365933) (lf 1603340847750594596) (lf 85772107743256) (lf 7315365933))) (node (node (lf 1409359877) (lf 4228243487) (lf 1153060608667254972) (lf 12080472116)) (node (lf 83417800140907063963435012) (lf 14832738501) (lf 3309867) (lf 1032299)) (node (lf 1351717) (lf 68725987057693) (lf 3342691) (lf 1351717)) (node (lf 3288719377) (lf 1925227) (lf 10469228572) (lf 3288719377))) (node (node (lf 2617319431) (lf 680003) (lf 3326211) (lf 1925187)) (node (lf 1237015) (lf 6510223437) (lf 3375425) (lf 1237015)) (node (lf 8412490009117514285188) (lf 53332690034775) (lf 3375481) (lf 8412490009117514285188)) (node (lf 29140480991253) (lf 1067481769849749676) (lf 11274616862) (lf 29140480991253))) (node (node (lf 2751602697) (lf 6912925767) (lf 3326229) (lf 138552693194836)) (node (lf 153933305790472) (lf 120960776315028) (lf 3260747) (lf 153933305790472)) (node (lf 1333091880732491784) (lf 105784551419033653416149022) (lf 3359103) (lf 1333091880732491784)) (node (lf 101716973658265) (lf 202317387923504) (lf 1335363) (lf 101716973658265)))) (node (node (node (lf 548871) (lf 68723570810925) (lf 2072701) (lf 125355600674856)) (node (lf 46731190509587) (lf 876635) (lf 3227943) (lf 15301804132)) (node (lf 34636696870935) (lf 1810525) (lf 3318163) (lf 34636696870935)) (node (lf 15906218149) (lf 129757943210148) (lf 10201096216) (lf 15906218149))) (node (node (lf 2483200005) (lf 69823216607263) (lf 1720444884832075838) (lf 12080627764)) (node (lf 99516071190675) (lf 7449747535) (lf 3277107) (lf 16912466044)) (node (lf 55528894308389) (lf 105180088500219139439820828) (lf 3424615) (lf 55528894308389)) (node (lf 3288702993) (lf 1007723) (lf 13087506460) (lf 3288702993))) (node (node (lf 4765048839) (lf 5704884293) (lf 3514795) (lf 1597560)) (node (lf 47830836387863) (lf 6510223377) (lf 3522881) (lf 47830836387863)) (node (lf 56627600613383) (lf 69825498701911) (lf 3473785) (lf 56627600613383)) (node (lf 1387137825643986964) (lf 7449927727) (lf 14227767326) (lf 1387137825643986964))) (node (node (lf 92919001325703) (lf 56630687883271) (lf 3293463) (lf 835670)) (node (lf 7969822190145161576596) (lf 52232641470535) (lf 3391829) (lf 7969822190145161576596)) (node (lf 483373) (lf 1585320401457348688) (lf 3506559) (lf 483373)) (node (lf 4228341811) (lf 811091) (lf 15033720928) (lf 4228341811)))) (node (node (node (lf 1335429) (lf 139100906021045) (lf 1711436586065690716) (lf 11275272232)) (node (lf 46731190542357) (lf 1794243) (lf 3424553) (lf 1925222)) (node (lf 88521223381137) (lf 68725718605909) (lf 3440993) (lf 88521223381137)) (node (lf 7449485359) (lf 56631493189671) (lf 123155503644696) (lf 7449485359))) (node (node (lf 13221568645) (lf 175926021685296) (lf 3162371) (lf 1597526)) (node (lf 86321931657349) (lf 7449862223) (lf 3506485) (lf 86321931657349)) (node (lf 88255274378863047984037892) (lf 121510733455517) (lf 3285391) (lf 88255274378863047984037892)) (node (lf 401425) (lf 7315693645) (lf 125354795368476) (lf 401425))) (node (node (lf 1140924423) (lf 6778560517) (lf 3293449) (lf 1597566)) (node (lf 10256524826167014998022) (lf 6107619411) (lf 3293509) (lf 10256524826167014998022)) (node (lf 11342766215) (lf 69825498701855) (lf 3219847) (lf 11342766215)) (node (lf 103366442524820) (lf 69826438291503) (lf 835614) (lf 103366442524820))) (node (node (lf 44533509398537) (lf 5436399625) (lf 3490073) (lf 16912449622)) (node (lf 17044376608787) (lf 1540278906820018198) (lf 3424599) (lf 17044376608787)) (node (lf 1417379) (lf 8302034753247350751392) (lf 13087408144) (lf 1417379)) (node (lf 1548349) (lf 3080313) (lf 1335403) (lf 1548349)))) (node (node (node (lf 1335443) (lf 1135011022429847708) (lf 1711436585126035516) (lf 116560312827956)) (node (lf 29139004465157) (lf 7315529805) (lf 3162411) (lf 983147)) (node (lf 319523) (lf 68725987057749) (lf 3539297) (lf 319523)) (node (lf 12819243183) (lf 1612345298024710182) (lf 15771828248) (lf 12819243183))) (node (node (lf 13221666949) (lf 21475328048) (lf 3252619) (lf 15302418532)) (node (lf 117108257235077) (lf 6510223439) (lf 3277117) (lf 117108257235077)) (node (lf 125906229469349) (lf 139103053717709) (lf 3482023) (lf 125906229469349)) (node (lf 11289668610479358230546) (lf 7315497005) (lf 10469965852) (lf 11289668610479358230546))) (node (node (lf 22541666164741) (lf 125908377247941) (lf 3178773) (lf 14227914836)) (node (lf 1253401) (lf 1531274456545771588) (lf 3490121) (lf 1253401)) (node (lf 26940786647049) (lf 69825364418639) (lf 3391869) (lf 26940786647049)) (node (lf 104465954029718) (lf 7315529777) (lf 16912449566) (lf 104465954029718))) (node (node (lf 82814444134824463330082835) (lf 180325276237832) (lf 3522845) (lf 15033262176)) (node (lf 10404369013426501148690) (lf 15034163352) (lf 3178845) (lf 10404369013426501148690)) (node (lf 7315267629) (lf 59930162520101) (lf 15771762704) (lf 7315267629)) (node (lf 68723570860085) (lf 3080313) (lf 16912769148) (lf 68723570860085))))) (node (node (node (node (lf 155653) (lf 8389107757) (lf 8523833403) (lf 116559507521576)) (node (lf 29138736029715) (lf 647235) (lf 3309861) (lf 15301656676)) (node (lf 8117288054694580748428) (lf 8255168603) (lf 3211615) (lf 8117288054694580748428)) (node (lf 12685025453) (lf 1603336999258325028) (lf 10200793112) (lf 12685025453))) (node (node (lf 2483101701) (lf 8523341871) (lf 69827243663455) (lf 15772057652)) (node (lf 83418980732527781374738436) (lf 1695823) (lf 3326251) (lf 1925246)) (node (lf 29140078370853) (lf 68725718556749) (lf 3391845) (lf 29140078370853)) (node (lf 401455) (lf 893035) (lf 10940022812) (lf 401455))) (node (node (lf 4764803079) (lf 811075) (lf 3350935) (lf 1597547)) (node (lf 17044108140563) (lf 663629) (lf 3408193) (lf 17044108140563)) (node (lf 1368103) (lf 69825498701915) (lf 3408249) (lf 1368103)) (node (lf 33538661720085) (lf 1135037413930401964) (lf 12080021534) (lf 33538661720085))) (node (node (lf 2751668233) (lf 5839052807) (lf 3211543) (lf 14228111444)) (node (lf 153933305774088) (lf 118761551593620) (lf 3293515) (lf 153933305774088)) (node (lf 101716168319113) (lf 105785658228184424664121374) (lf 3383707) (lf 101716168319113)) (node (lf 4228358203) (lf 1007715) (lf 14228414548) (lf 4228358203)))) (node (node (node (lf 548883) (lf 68723570810909) (lf 68727732019293) (lf 11275124776)) (node (lf 46732801122323) (lf 12175328519692063703106) (lf 3260711) (lf 138553766936676)) (node (lf 52231030431767) (lf 53332555817045) (lf 3342687) (lf 52231030431767)) (node (lf 1433647) (lf 127558718357668) (lf 13087473688) (lf 1433647))) (node (node (lf 4630683653) (lf 11732696719070832476190) (lf 1720444884831944766) (lf 14227767363)) (node (lf 117108257235091) (lf 6375989319) (lf 3309875) (lf 117108257235091)) (node (lf 55528088969221) (lf 105181121531399715726917660) (lf 3457383) (lf 55528088969221)) (node (lf 401453) (lf 1941739) (lf 116558702215196) (lf 401453))) (node (node (lf 10134560903) (lf 6778626117) (lf 3547567) (lf 16912449603)) (node (lf 47830433718279) (lf 663569) (lf 3547567) (lf 47830433718279)) (node (lf 10846892702916925472774) (lf 53332690001951) (lf 3506553) (lf 10846892702916925472774)) (node (lf 1387141674136010772) (lf 8523735119) (lf 704542) (lf 1387141674136010772))) (node (node (lf 92919001325701) (lf 98531217821735768159698950) (lf 3326231) (lf 876630)) (node (lf 7969822186296669536392) (lf 52232641372183) (lf 3424597) (lf 7969822186296669536392)) (node (lf 483375) (lf 193520556818524) (lf 85771570872336) (lf 483375)) (node (lf 94905178124558541550665754) (lf 811059) (lf 15302156388) (lf 94905178124558541550665754)))) (node (node (node (lf 1597573) (lf 139100905971885) (lf 1711436586065690684) (lf 138549740404776)) (node (lf 29138736029701) (lf 1053962173398220994) (lf 3457321) (lf 983142)) (node (lf 123705863938201) (lf 51133398294557) (lf 3473761) (lf 123705863938201)) (node (lf 4228243495) (lf 61029808136231) (lf 125354526933016) (lf 4228243495))) (node (node (lf 11074117765) (lf 21475344444) (lf 3187075) (lf 15033172035)) (node (lf 99516339658901) (lf 7449731087) (lf 3522869) (lf 99516339658901)) (node (lf 88255274414894044026257412) (lf 139103322218709) (lf 3375473) (lf 88255274414894044026257412)) (node (lf 3959857203) (lf 7315693613) (lf 10469818396) (lf 3959857203))) (node (node (lf 22541666164743) (lf 55531042086981) (lf 3293455) (lf 14227783764)) (node (lf 10256777031044682629126) (lf 5839151123) (lf 3342661) (lf 10256777031044682629126)) (node (lf 1384489) (lf 69825364451415) (lf 3309947) (lf 1384489)) (node (lf 101167217803412) (lf 7449976913) (lf 876574) (lf 101167217803412))) (node (node (lf 1543675923) (lf 5436383241) (lf 3522841) (lf 1032278)) (node (lf 32437673631771) (lf 1540282755446259734) (lf 3473751) (lf 32437673631771)) (node (lf 1053944579064430754) (lf 6913040483) (lf 9664380944) (lf 1053944579064430754)) (node (lf 4094124085) (lf 3080313) (lf 1925283) (lf 4094124085)))) (node (node (node (lf 1597587) (lf 1564735) (lf 140754468831420) (lf 12080300084)) (node (lf 46731190509573) (lf 6241755205) (lf 3195179) (lf 1925240)) (node (lf 417827) (lf 53332555767837) (lf 3162467) (lf 417827)) (node (lf 1450033) (lf 1612349146650951718) (lf 10201530392) (lf 1450033))) (node (node (lf 13221798021) (lf 1597507) (lf 3260675) (lf 835651)) (node (lf 117110136316053) (lf 663631) (lf 3211583) (lf 117110136316053)) (node (lf 125905424130181) (lf 121510330736797) (lf 3359091) (lf 125905424130181)) (node (lf 1482805) (lf 68726792429645) (lf 138548935098396) (lf 1482805))) (node (node (lf 1677795333) (lf 1026932878448541828) (lf 3227925) (lf 14227955796)) (node (lf 13745439023113) (lf 1531274456545771540) (lf 3162443) (lf 13745439023113)) (node (lf 1333091880732508196) (lf 52232641437727) (lf 3416479) (lf 1333091880732508196)) (node (lf 12416622761) (lf 202317522370640) (lf 1032222) (lf 12416622761))) (node (node (lf 10134659219) (lf 180325276221448) (lf 3522847) (lf 15772418144)) (node (lf 119859250946194) (lf 6376104027) (lf 3244381) (lf 119859250946194)) (node (lf 4094009381) (lf 55531981545509) (lf 9664659472) (lf 4094009381)) (node (lf 4094074925) (lf 8523849851) (lf 1335422) (lf 4094074925))))) (node (node (node (node (lf 548869) (lf 8389107741) (lf 8255135803) (lf 11274993704)) (node (lf 46730922074131) (lf 745551) (lf 3326245) (lf 15301697636)) (node (lf 8117414157133615939732) (lf 104576584825608357357961242) (lf 3244383) (lf 8117414157133615939732)) (node (lf 12684992677) (lf 1603340847750348836) (lf 10939990040) (lf 12684992677))) (node (node (lf 4630585349) (lf 8523341855) (lf 69826438225983) (lf 12080578612)) (node (lf 83418980840616371454885892) (lf 5436465223) (lf 3195187) (lf 16912449656)) (node (lf 55528357437477) (lf 51132995575837) (lf 3457381) (lf 55528357437477)) (node (lf 3288703017) (lf 909419) (lf 92369446043676) (lf 3288703017))) (node (node (lf 2617434119) (lf 1614019) (lf 3416479) (lf 1925315)) (node (lf 47830433718291) (lf 6510223437) (lf 3440961) (lf 47830433718291)) (node (lf 25841275035655) (lf 53332690034719) (lf 3424633) (lf 25841275035655)) (node (lf 1387141674136125476) (lf 8523735143) (lf 548894) (lf 1387141674136125476))) (node (node (lf 79790579942186610048679940) (lf 6912794631) (lf 3227927) (lf 15033172054)) (node (lf 6789122479188201341064) (lf 120960574849172) (lf 3342667) (lf 6789122479188201341064)) (node (lf 6789194545579406164104) (lf 1843297) (lf 3408255) (lf 6789194545579406164104)) (node (lf 4094124083) (lf 1007699) (lf 704547) (lf 4094124083)))) (node (node (node (lf 9518817198302440767492) (lf 68723570745373) (lf 68727731888189) (lf 11275165736)) (node (lf 15944596496389) (lf 1679555) (lf 3309863) (lf 15301853284)) (node (lf 10551816850382935736334) (lf 68725987057755) (lf 3375457) (lf 10551816850382935736334)) (node (lf 3288719399) (lf 129757741613220) (lf 116558433779736) (lf 3288719399))) (node (node (lf 4630814725) (lf 4228358193) (lf 1720444884026638398) (lf 14228676692)) (node (lf 117108525670547) (lf 7449731143) (lf 3391797) (lf 117108525670547)) (node (lf 55528894341157) (lf 105181121517887267174711324) (lf 3506535) (lf 55528894341157)) (node (lf 3288670225) (lf 1941613) (lf 10469687324) (lf 3288670225))) (node (node (lf 11208302727) (lf 6778691653) (lf 3383707) (lf 16913031292)) (node (lf 47830836371475) (lf 5839167571) (lf 3178821) (lf 47830836371475)) (node (lf 10847144907794593103878) (lf 69825498701903) (lf 3539321) (lf 10847144907794593103878)) (node (lf 103916265447589) (lf 8523735087) (lf 15033171998) (lf 103916265447589))) (node (node (lf 92919001391241) (lf 5436399685) (lf 3375385) (lf 1925206)) (node (lf 7969822190145161576584) (lf 1540282755446358086) (lf 3490133) (lf 7969822190145161576584)) (node (lf 876603) (lf 193520556818512) (lf 9663922192) (lf 876603)) (node (lf 12819341499) (lf 679987) (lf 835619) (lf 12819341499)))) (node (node (node (lf 1335431) (lf 139100905971869) (lf 1711436586065559612) (lf 11275321384)) (node (lf 46730922074117) (lf 5436448837) (lf 3506473) (lf 16912449638)) (node (lf 123705863905425) (lf 68725718605853) (lf 3490145) (lf 123705863905425)) (node (lf 7449468967) (lf 1612349146651181126) (lf 10201382936) (lf 7449468967))) (node (node (lf 13221601413) (lf 175926021685296) (lf 3195139) (lf 15033983072)) (node (lf 117108525703317) (lf 100949364644900102929432590) (lf 3359035) (lf 117108525703317)) (node (lf 99517413531813) (lf 123709890928797) (lf 3441009) (lf 99517413531813)) (node (lf 3557187603) (lf 8389501005) (lf 10469859356) (lf 3557187603))) (node (node (lf 1677795335) (lf 55531042021381) (lf 3326223) (lf 123159530176596)) (node (lf 10268893331) (lf 1744981) (lf 3293511) (lf 10268893331)) (node (lf 26940786663461) (lf 52232909938719) (lf 3342715) (lf 26940786663461)) (node (lf 103366241058964) (lf 7449976881) (lf 1925150) (lf 103366241058964))) (node (node (lf 3422724115) (lf 180325276237892) (lf 3277083) (lf 125359358771296)) (node (lf 50029859676187) (lf 123709622493337) (lf 3490135) (lf 50029859676187)) (node (lf 3288703013) (lf 106993846205060452603936802) (lf 125353990062096) (lf 3288703013)) (node (lf 4094124061) (lf 3080313) (lf 983075) (lf 4094124061)))) (node (node (node (lf 873787397950718084) (lf 4228341791) (lf 140754468700348) (lf 123157382692916)) (node (lf 46732801187861) (lf 7315497029) (lf 3244331) (lf 16912449643)) (node (lf 811043) (lf 68725987057741) (lf 3228003) (lf 811043)) (node (lf 3288719401) (lf 1908964) (lf 138548666662936) (lf 3288719401))) (node (node (lf 1105927) (lf 565315) (lf 3293443) (lf 1597542)) (node (lf 117110136348821) (lf 6510223439) (lf 3277119) (lf 117110136348821)) (node (lf 125906229436549) (lf 139103053717661) (lf 3391859) (lf 125906229436549)) (node (lf 33538661834789) (lf 68726792429613) (lf 10470015004) (lf 33538661834789))) (node (node (lf 2751537157) (lf 5839118407) (lf 3277077) (lf 15772319828)) (node (lf 153933305790484) (lf 1531270608053633044) (lf 3195211) (lf 153933305790484)) (node (lf 1333088032240467976) (lf 69825364418591) (lf 3441021) (lf 1333088032240467976)) (node (lf 12416622745) (lf 202317522370608) (lf 11275624488) (lf 12416622745))) (node (node (lf 84672462880915) (lf 647245) (lf 3178789) (lf 15033368672)) (node (lf 1286173) (lf 8255152219) (lf 3277149) (lf 1286173)) (node (lf 3020201997) (lf 59930162274341) (lf 138548129792016) (lf 3020201997)) (node (lf 4094074909) (lf 8389615707) (lf 98967321215016) (lf 4094074909))))) (node (node (node (node (lf 155655) (lf 33538661785629) (lf 114248139091603012690067514) (lf 123156577386536)) (node (lf 29139004465171) (lf 745539) (lf 3211559) (lf 15772450916)) (node (lf 8117414157133615890572) (lf 14832853147) (lf 3277151) (lf 8117414157133615890572)) (node (lf 11611185293) (lf 129757943210180) (lf 92369177608216) (lf 11611185293))) (node (node (lf 4630618117) (lf 69823216705567) (lf 1720444884832075870) (lf 138550545711156)) (node (lf 86321931657363) (lf 6376005711) (lf 3227955) (lf 1032312)) (node (lf 29139809902597) (lf 68725718556701) (lf 3359079) (lf 29139809902597)) (node (lf 3288703017) (lf 876643) (lf 98966515908636) (lf 3288703017))) (node (node (lf 4764917767) (lf 1613893) (lf 3449251) (lf 983107)) (node (lf 17044108140551) (lf 794705) (lf 3506497) (lf 17044108140551)) (node (lf 56628003282983) (lf 53332690001999) (lf 3449251) (lf 56628003282983)) (node (lf 1387141674136125460) (lf 7449927759) (lf 1597470) (lf 1387141674136125460))) (node (node (lf 92918464454791) (lf 56630687948871) (lf 3277079) (lf 15301640278)) (node (lf 7969714099905612644488) (lf 990910679573102740) (lf 3359055) (lf 7969714099905612644488)) (node (lf 385069) (lf 53332690051153) (lf 3441023) (lf 385069)) (node (lf 4094124059) (lf 1007667) (lf 1335382) (lf 4094124059)))) (node (node (node (lf 1204357) (lf 95509714816837451367415836) (lf 68726792364093) (lf 15771959336)) (node (lf 29139004497941) (lf 1695939) (lf 3326247) (lf 876646)) (node (lf 10551960982613777399822) (lf 53332555816989) (lf 3408225) (lf 10551960982613777399822)) (node (lf 4228259887) (lf 61029808365607) (lf 10201251864) (lf 4228259887))) (node (node (lf 11074084997) (lf 175926021685296) (lf 2105568) (lf 704579)) (node (lf 117110136283283) (lf 5302181903) (lf 3424565) (lf 117110136283283)) (node (lf 88253503491431971867082756) (lf 139103053766869) (lf 3309933) (lf 88253503491431971867082756)) (node (lf 401449) (lf 8389501029) (lf 123155772080156) (lf 401449))) (node (node (lf 1122313) (lf 5704818693) (lf 3211529) (lf 1032259)) (node (lf 47830836371463) (lf 6107603027) (lf 3227973) (lf 47830836371463)) (node (lf 11745435815) (lf 53332689936415) (lf 3187075) (lf 11745435815)) (node (lf 103366442524836) (lf 69826438291535) (lf 15301640222) (lf 103366442524836))) (node (node (lf 9961593105863934074886) (lf 4765294601) (lf 3424537) (lf 983126)) (node (lf 7969822190145161560200) (lf 1540282755446358038) (lf 3359063) (lf 7969822190145161560200)) (node (lf 10994736881380318609442) (lf 193520556802128) (lf 10939924496) (lf 10994736881380318609442)) (node (lf 12685107355) (lf 1666398938913718322) (lf 1335398) (lf 12685107355)))) (node (node (node (lf 1597575) (lf 1135011022429913260) (lf 14020088513050138345532) (lf 13087703092)) (node (lf 46732801155093) (lf 6241787981) (lf 3522857) (lf 1032294)) (node (lf 303139) (lf 53332555767885) (lf 3514795) (lf 303139)) (node (lf 7449600047) (lf 1612349146651181094) (lf 10201423896) (lf 7449600047))) (node (node (lf 11074183301) (lf 21475344432) (lf 3227907) (lf 15301640259)) (node (lf 99516071190661) (lf 1712209) (lf 3244349) (lf 99516071190661)) (node (lf 99517145063557) (lf 139103322218653) (lf 3457393) (lf 99517145063557)) (node (lf 3959840787) (lf 8389500973) (lf 15771861020) (lf 3959840787))) (node (node (lf 2751537159) (lf 97926681115943859833552900) (lf 3490067) (lf 125358553464916)) (node (lf 10268893319) (lf 51132995510293) (lf 3424585) (lf 10268893319)) (node (lf 26940786663433) (lf 69825364451359) (lf 3375485) (lf 26940786663433)) (node (lf 846777897163456660) (lf 7449747505) (lf 983070) (lf 846777897163456660))) (node (node (lf 3422740499) (lf 180324605132808) (lf 3293467) (lf 15033221216)) (node (lf 10404369013426501156891) (lf 15034163412) (lf 3359067) (lf 10404369013426501156891)) (node (lf 4094042157) (lf 1876069) (lf 9664512016) (lf 4094042157)) (node (lf 8389107771) (lf 3080313) (lf 1335416) (lf 8389107771)))) (node (node (node (lf 1089541) (lf 8523341883) (lf 139104060407996) (lf 12080431156)) (node (lf 46732801122309) (lf 7315628109) (lf 3260715) (lf 16913358972)) (node (lf 1351843) (lf 53332555702301) (lf 3309923) (lf 1351843)) (node (lf 3288719401) (lf 1908904) (lf 10201579544) (lf 3288719401))) (node (node (lf 1543577607) (lf 581699) (lf 3318163) (lf 876611)) (node (lf 117110136283269) (lf 53331750412305) (lf 3350935) (lf 117110136283269)) (node (lf 6641602578041397330052) (lf 1826911) (lf 3252619) (lf 6641602578041397330052)) (node (lf 33538661834773) (lf 110016824868412175078228012) (lf 1335326) (lf 33538661834773))) (node (node (lf 1677860873) (lf 6912860231) (lf 3293461) (lf 14228062292)) (node (lf 1261021641035644936) (lf 120960776315076) (lf 3244363) (lf 1261021641035644936)) (node (lf 1333091880732508168) (lf 69825364353055) (lf 3539325) (lf 1333091880732508168)) (node (lf 12416524441) (lf 202317522141232) (lf 12080930868) (lf 12416524441))) (node (node (lf 1220629) (lf 745549) (lf 3227941) (lf 138553498501216)) (node (lf 51131384569877) (lf 6241869851) (lf 3293533) (lf 51131384569877)) (node (lf 7315234853) (lf 1603340847750594628) (lf 9664708624) (lf 7315234853)) (node (lf 8389107765) (lf 8389615675) (lf 11274838056) (lf 8389107765))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbb2203c3a9080d 0xd1c17646ab84c2 0xfec21546ad84ce 0x1ac616682ee8d5f) (w 0x148a359c3e50855 0x13bc17946b58ab6 0x1ade070846d089a 0x156235cc56309dd)) (q (w 0x1af628786bb8ab6 0xc7435fc36b0822 0xf1421446c18776 0x41c0f780fa8d87) (w 0x1ae423640fb8206 0xfb417746c585de 0x1b2616682da8d8f 0x155c365c5630ac1))) (q (q (w 0x1b3604781c68aaf 0xe52245c5310915 0x158c2a046cf86e6 0x1b4e1fa86d18ac2) (w 0x130a36ac0bb05c1 0x154426e44c38ab6 0x15842b1850c8daf 0x14ec1f746d986da)) (q (w 0x14e4279453b889a 0x156c27444f38a56 0x1b6e28b85148a57 0xf9421346dd898e) (w 0x1302370c2ed0dbf 0x118c06846e38ac6 0x169c05d85aa8dcb 0x14ce2b185328b4f)))) (q (q (q (w 0x11a22d5c3e30705 0x2ec331443f887e 0x11242a544698c52 0x138a28ac51507ea) (w 0x5bc14584a10a12 0xabc15986e08dcf 0x5bc22184a2855f 0x12b42ad85428567)) (q (w 0x762370c3f50947 0xfac1c146e982a2 0x1bb629f84648dd7 0x169c05980b50c31) (w 0x1bbe19e82e08b4f 0x1bc60ee81df0bf9 0x1196232853f0a09 0x12b2235c44308d5))) (q (q (w 0x192400e44ad8ab6 0x8540e845058bee 0x1bce0a781d88c93 0x1732371c6e30ac1) (w 0x151c2a246f58226 0x1be61f986f7898a 0x14ac2a146fb846e 0x1bfe1fa82dd0dfb)) (q (w 0x158c2934701859a 0x1c0e200842a8a4f 0x5ba382c3ed05b9 0x14cc2b044a18942) (w 0x158637e83f08a67 0x171e2df85c70039 0x194406b80d50039 0x1c262a3855c8e0f))))) (q (q (q (q (w 0x1562385c1af0471 0x6c411c44c38986 0x1c3e05880ee8e1b 0x13c2388c2050471) (w 0xbb42b384f18a8e 0x1c5611282368e27 0x144426bc54709ad 0x127429f84368a23)) (q (w 0x84c0b94717801a 0x12462a384908427 0x84a38cc30905c9 0x1af420a42118422) (w 0x1af61f183808427 0x74238dc34905d9 0x4a41c1471d83e2 0x110622184408e3f))) (q (q (w 0x148c16c83e906fd 0x13d2221c44509d2 0x14341b544e98a2e 0x148e094815a89eb) (w 0xbb4277844d09e9 0x13be1fd8410889b 0xdaa27ac2c706dd 0xedc20942138426)) (q (w 0x1362391c1ff0e43 0x112c23944d98a2e 0x1c96031827888e7 0xb6a393c24d05b1) (w 0x1574276841507ca 0x12bc25884470892 0x10e421b800c8893 0x111c27582da886f)))) (q (q (q (w 0x10540e3855d07da 0x104221cc1ff0892 0x18c0714447875e 0x12c61d7837e895f) (w 0x10e2275c06304ed 0xa742084439812e 0x125e225849689db 0x5ba225c44b0965)) (q (w 0x143c27a44b38e2e 0x71a222c559088a 0x7fc04b83e70892 0x9d221cc3190872) (w 0x12740b74449858e 0x143e1f1837e893b 0x14da26fc4df0515 0x144e28985378a72))) (q (q (w 0x7422acc1af0a45 0xf9c215455d830a 0x10cc218800c8e2f 0x10ce29c84928863) (w 0x170a249c31b06d5 0x151c23747298696 0x1cae11285ca88df 0x1cb6049805b01c5)) (q (w 0x1cbe03f830905c1 0x10aa398c1ff0825 0x13c0724733844a 0xa2c36b85028e6b) (w 0x1cde0d682388daf 0x1ce6213853307b9 0x1cca39dc3cd033e 0xfac1c0473386ba)))))) (q (q (q (q (q (w 0x57a39fc1c90e7b 0xd74179474180c6 0xfa41ca474384c2 0xc9c364474585e2) (w 0x1d1e16582788d93 0xb6a3a4c3c5084d 0x3d4373474b864e 0x14cc1ef40f381e6)) (q (w 0x151c2b340f5884e 0xf3c1e886e68a67 0x1d3e1f483988e9b 0xe5229ac5470a69) (w 0x9b416c475187c6 0x14ce29985288ea7 0x104a07ac3fb01e9 0xd742ec4755875e))) (q (q (w 0x14923abc6710d52 0x2cc0eb45258a72 0x14e6384854483af 0xfec384c3f1082a) (w 0x1d6e35c85408eb3 0x1d7613083f105e6 0xb341f8875b05dd 0x1d8636986ae8ebf)) (q (w 0x1bf61f886fd05b5 0xb8a3b1c3c50cb1 0xd743af47658176 0x1106220800c8ecf) (w 0x3042ea87670cd9 0x1d5c3af86708ecf 0x9841cd47578182 0x4f609e81d28ed3)))) (q (q (q (w 0x8d43b5c6e30859 0xdcc1cb476d878a 0xb342b0874a8edf 0x15762ae81d28e97) (w 0x1db229ac5350a89 0x7622a2c35d044a 0x1dc60a1876d8436 0x13223b9c3c507b9)) (q (w 0x8d611a84c98996 0x9843bac3730731 0x1de61fd84148eef 0xb82294c5470a51) (w 0x132c23d45478666 0x1dee1fd842888f7 0x1bea3bec3fb0e65 0x91412d477f844a))) (q (q (w 0xf061d583c084b7 0x5021e1c3ab0785 0x47c09f4141823e 0xefe1d183be827f) (w 0x5320a5c1190295 0x46c0dc414d8232 0x6e611e82568237 0x4ba12bc23f04d5)) (q (w 0xe9c1ba412f822e 0x4c608b813084d7 0x1c1a08bc1170265 0x3243a141338bf6) (w 0xabe1ac82ae86eb 0x32383c3a50e99 0x10d4006443d887a 0x3621d800c886b))))) (q (q (q (q (w 0x5ba03cc45700f1 0x126c0b7443b8932 0x5be24f816e88af 0x46a24cc4a70235) (w 0x129408d449b8952 0x46e255811a893f 0xa2a0f5c4b503d5 0x137414544a589b6)) (q (w 0x12a6270828a894f 0xa2a255c4e30515 0x139c15a428b89ca 0xc1627b8304856b) (w 0x9aa25ac51d04d5 0x147c13544db8a42 0x9ae28d826a89bb 0x101a1f7c53d07dd))) (q (q (w 0x154c20344e18aaa 0x7ae2b181ea880f 0xc1215ac5630569 0x156c1f743058ac6) (w 0x11c628b847087df 0x11e203cc51700f1 0x153c21d44798996 0x12962a784a48877)) (q (w 0x10d2135c54f04d5 0x154422b44358aa2 0x127e2a8849e88af 0x116a253c551094d) (w 0x14fc23f445b8a7e 0x122629f848888ff 0x1262265c53f099d 0x14fc25a44998a7e)))) (q (q (q (w 0x12062988480896b 0x5ba006c5310019 0x14c4254416f8a62 0x114628484508953) (w 0x117a229c50908a5 0x142423b445f8a12 0x133e28484d088ef 0x13fa268c50909a9)) (q (w 0x142421e44d58a12 0x12ae28484aa887b 0x121222ac4bf08a9 0x12fc2474485897e) (w 0x118625f8460891f 0x7225fc6450039 0x91400e428f851e 0x138e321801c848b))) (q (q (w 0x7211dc23b0039 0xa4400e428d851a 0x1396300801c8523 0x72273c6390039) (w 0x193400e44f78c5a 0x1426328801c89ff 0x7228bc6310039 0x162c00e451b8c7a)) (q (w 0x147e31a801c8a3b 0x72290c6170039 0x16a400e45318ae2 0x6e00d8292803b) (w 0xa4a009c0130525 0x17cc25f4017802e 0x12fe2f884e28527 0x136a11dc5e10475))))))) (q (q (q (q (q (q (w 0x47426e44db823a 0x9ae08e826a89bb 0x139225ac11d0969 0x17ac27344e38bba) (w 0x139e2f184f689cb 0x142227bc5f909fd 0x179c28b44ff8bf6 0x145e2f7851a8a13)) (q (w 0x147a28dc5850a39 0x177c290451d8bd2 0x14862b785308a3f 0x1cfa00ec5a30039) (w 0xeb41c645318252 0x14fe37c82388a7b 0x153e09486eb0389 0x49c0da81b30965))) (q (q (w 0x153a2a8c1cb038e 0x9122a7c4ad0d6a 0x71a2a9c0d701aa 0x74a251c3f30946) (w 0x1bdc11945558272 0x158e112855b87ea 0x158a2b7c1fd0a7d 0x98430f457183fa)) (q (w 0xb4c13184368b17 0x12aa2d1c2ef05e6 0x1bea2d4c35b06aa 0x91c17245dd8362) (w 0xe041f184108bc7 0x10622f3c6b50d76 0x1c140e34445888a 0x12ca2f4c4ad0a56)))) (q (q (q (w 0x17222f9c1470292 0xd0c38146018efe 0xaf4162828a8c2f 0x18c604680e28c5b) (w 0x180231ac34506d5 0x7c43854639835e 0xe8c1d283dc8c7b 0x34c00684668c87)) (q (w 0x12ac29783be8c8b 0xfe42198548877f 0x14be1a1836a8867 0x12e6107816f0971) (w 0x14ba326c00d08b9 0x1dfc2e5452f861e 0x1bae040843c8ca3 0xdcc381c3c50729))) (q (q (w 0x153426482388e0b 0x1d0e0f8853e8e7f 0x1d36031824d04f5 0x1e0620f830905b5) (w 0x10aa3c1c3ad07b5 0xe941ed4785844e 0x18c07047878746 0x18dc258864a8f13)) (q (w 0x1a72258c23d0486 0x1e2e1d183a90826 0x10423c6c3fb0ea9 0xffc20a478f8752) (w 0x63c0c884288f23 0x90411e82d88f27 0x63c0c8842c8f2b 0x1e661d383808f2f))))) (q (q (q (q (w 0x1e6e0f484990939 0x10623c7c3a30f1d 0x94c221479d82ee 0x7dc3c8479f8776) (w 0x193632680a48f23 0x1dba3d0c0470731 0x38a3d1c191031a 0x15223d2c059012a)) (q (w 0x1143d045258a4a 0x1e9e239854c8f43 0xdfa3d4c3f701c2 0xa7c1c247ab86e6) (w 0x20419647ad8536 0x12a421b84fd010a 0xe9421347af89be 0x100c21547b18752))) (q (q (w 0x1e9c1fc47b3843e 0x1ede1b987a08f6b 0x109a3dcc1f50201 0x1eee1a6836d0552) (w 0x104a3ccc3a30f31 0x8ca3dec3bd02ee 0xde429d47bf843e 0x143c20947c18816)) (q (w 0x7dc10e82328a1f 0x1f16014815c8f87 0x4c00d801709c9 0x1e760bc879c89cb) (w 0x152a3e3c0bf09ed 0xfe413d87c989b2 0x10ce21981608f97 0x110e14a82990885)))) (q (q (q (w 0x8da3e6c221046d 0xe9c1bf47cf8216 0x100c21447d18746 0x12ce10184b28fa7) (w 0x12823dfc1f70f7d 0x7523eac19d034a 0x14223ebc0bd042a 0x19b400d8013002e)) (q (w 0xdb4288827a8fb3 0x1304365842a8a23 0x1f7625e822a8fb7 0x1f6e0fa87db0465) (w 0xb623efc7b30dcd 0x1dac11b42cf859e 0xb8c150825a8ed7 0x3e00780af05c2))) (q (q (w 0x12aa12dc14502bd 0xdaa150c34d0686 0xc641b543438dba 0x1f86190836a8dbb) (w 0x8e23f1c3fd0821 0xfec21344c38986 0x1f9e0ed86088fcb 0x14fa3e6c1a10f99)) (q (w 0x14541b547e98406 0x1fb628a836e8fd7 0xdfa3f7c7a3046d 0xe52125c24b0776) (w 0xdfa1ddc2a9054a 0x9d23f8c23d0486 0xdb23f9c23f047a 0x5fc097434f869e)))))) (q (q (q (q (q (w 0x1fd62a183f4825f 0x152a3fbc3e50e11 0x119c06847f98db6 0x3040ec47fb801a) (w 0x7423ffc1430ffb 0xfec39c48018166 0xb3437e4739878a 0x201619982e69007)) (q (w 0xb1c1f887f906d9 0xf1c12f83948ff3 0x20261e2842c900f 0x502405c22506a2) (w 0x1d3c35541418aba 0x76435c85270286 0xfc410d80c10a82 0x157613087610eba))) (q (q (w 0xb7413d807f0e69 0x1d3e1a5836c8e6b 0x109a406c54107e1 0x32c220480f8796) (w 0x137c14585a3018a 0xabe15782b49023 0x1b2c35c83cb04ba 0x13ce2798394856b)) (q (w 0x1d12409c24705bd 0xbc23a2c6b90a4e 0xdcc1c048158d72 0xc741da8444902f) (w 0x80c3ce8238888b 0xfec36984288f3b 0xbec18082da9033 0x206e3ad83f48603)))) (q (q (q (w 0x1c042a080db1029 0x8f4120823f07ea 0x12c429283f08e03 0x90404b86fe902b) (w 0xe417046ff847a 0x1ac387403985be 0x8f411f82768e1f 0x8f411f8448903b)) (q (w 0x124e1a484928893 0xdfa36ac2f50da9 0x8f4292c3f30a4a 0x206c178481f8486) (w 0x208e40d82ec9043 0xfd2412c1ff0465 0x8fc17848278f92 0x1f2413b48298482))) (q (q (w 0x2740e347c987ea 0x2076413881c9057 0x1bc087482d80c6 0x71c03f82e2821f) (w 0x20be03f81c685c7 0x1bba413c8270891 0xc1c1704831816a 0xfd43ad8828860f)) (q (w 0x20ce0d7853e9053 0x1c2a390c2030e41 0xb2c1ef4835840a 0x135c26248378362) (w 0x20ee0d783de9073 0xdaa41ec6d90859 0x7f4119483f8696 0x210e0e1853e9083))))) (q (q (q (q (w 0x11961b1846501a1 0x1192422c1ff0a7d 0xa1c00580090506 0x1094176862e8017) (w 0x1232141c241047e 0x1c40a5806508a2 0x16004800502ae 0x1fcc0ca8283046e)) (q (w 0x149c26c8399072a 0x15042a584c90d72 0x8fc1fb881d0a9a 0x2a004c0d90486) (w 0x18bc17882ed0f9e 0x364120823f06ca 0x65400284490c66 0x13641cc83950fe6))) (q (q (w 0x152c26486b90a4e 0xfdc40e854d0a82 0x364121823f0012 0xb7a002c6470c76) (w 0x2ec0e940098666 0xfe40d8873e8017 0xa0e19f837080e3 0x74a224c0ff0465)) (q (w 0x1c0a228c1390152 0x532232c243047e 0x61c09f463b8912 0x61e0ed81d0827f) (w 0x1622381c1db0aa9 0x139a39fc005105a 0x2082053c0a70162 0xbec14540b1859a)))) (q (q (q (w 0xfec35f47cf853e 0x6540a547f38632 0x1492410c3950732 0x27c2204525875e) (w 0x6c28d482d8116 0x211e2cc8013002e 0x105203ec0af00f9 0xb43fd48498412)) (q (w 0xb5c0e381cb036a 0x7140bf84188ff7 0x212e35d84ad0412 0x1aca426c34b0ff1) (w 0x89440d82ef0da6 0x1ed406e46d386ba 0xc8410282128f6b 0x213e12682dc8427))) (q (q (w 0x47408c82610731 0x476102855a8233 0x17942a085270231 0x4662fa83f10bda) (w 0x17961fa87a701c5 0xbba2f6c0c90da5 0xa7413a45f58dbe 0x1b7e13683688da7)) (q (w 0x1fe2370c6e10389 0x89411947a78692 0x214e20083ee90a3 0x1eec15283e50e35) (w 0x1eee0ef80e48e37 0x1622299c5330e91 0x90c26e4005800a 0x12d612184b489bb)))))))) (q (q (q (q (q (q (q (w 0x9aa26dc24309b5 0x1bfc002426b8486 0x1bfe38080048b13 0x1142380c3a30f9d) (w 0xc8c3cf445183c2 0xefe1d183be8f3f 0x110a15ac3590569 0xaec15a4443852e)) (q (w 0xc2c18b828a856b 0x1c7e1b9871e8f9f 0x1bae08c808d0dd5 0x85442ac33d0839) (w 0xfdc2f4854290af 0xb4c06282f08bd3 0xe5242dc26110b3 0x217e1b9885d84c2))) (q (q (w 0x52a272c68709c9 0x78440046878082 0x218e06282ee90c3 0x2196253850306c5) (w 0xbc2433c64f0d42 0x13b416c486984c2 0x13b635d852b0646 0xb6420a802b0965)) (q (w 0x46435d852b05b6 0x10c422c80a08967 0x5d408b486b8232 0x2ec0a0800a90db) (w 0xd441a586728283 0x172c1a485da90df 0x1af43aa486f90de 0x107a438c3af0d7b)))) (q (q (q (w 0x6541ef4337866e 0xf944074873831a 0x1b6636c8748901f 0x3a43ac2030829) (w 0x1b9a007c0af0aaa 0xe0c1c0829d0766 0xd4c21345558232 0xd5417748778802)) (q (w 0xd6437348798192 0x157a43dc11906a6 0x3240704235846a 0xdb414b836a8abf) (w 0x3ce08c80f290fb 0x1542383c1190e0d 0x4642f945518232 0x10c608c84308be7))) (q (q (w 0x10d2006c1190019 0x46422044358232 0x10de08c84368883 0x128221ec1190879) (w 0x46415944a18232 0x127608c849c8567 0x115a21dc1190875 0x4640b744578232)) (q (w 0x168e08c85a282df 0x1f7a322c1190c89 0x46437347df8232 0x1e6e08c879a8dcf) (w 0x12e23eac1190fa9 0x4643d744b98232 0x193608c864c8f5f 0x1fea408c1191021))))) (q (q (q (q (w 0x46441647fb8232 0x20b615c86e68233 0x128243fc4a909f9 0x33c1774881887a) (w 0x4c421e84829107 0x1274244814a910b 0x4c00b851c910f 0xa2a28ec67b0036)) (q (w 0x4a40e448898882 0x129427c83289117 0x71c0148884911b 0xa9c1ed4885838a) (w 0x150436583cb084e 0xbb2447c5490a6e 0x136a448c35904ba 0x224e13082630232))) (q (q (w 0x73a372c4350dc9 0x1cc435489583b6 0xd1c1a084de912f 0x2dc0ee813c9133) (w 0x20ae0fe882a9137 0x3ba44ec2491111 0xa4a03dc0ed00f6 0x1b0a149c0d501ae)) (q (w 0xedc373489f87f6 0x228e05c80ee9143 0x1752452c2250ba9 0x1c542ea48a78efa) (w 0x1c561fc854d0992 0x16da0a0c1dd0281 0xf8c42e48a9866e 0xb343c048ab8d86)))) (q (q (q (w 0x2ec102865d0d3e 0x21840e885b700fe 0x1e060f883ab03c2 0x1ae436586b30d55) (w 0x6cc0da85f28d67 0x22b610186e690c3 0x1c9a457c35d0ba9 0x18c0b048b1859a)) (q (w 0x1ff610d87fc9167 0x19b245ac40f0971 0x4840e248b784c2 0x22ee0e182389173) (w 0x74245ec3fb0825 0x149c42e48bf8176 0xdb436c850d07c6 0x23061a483c5058e))) (q (q (w 0x230e410843d0919 0x1aaa27ac30909e9 0xd0c11c48c587da 0xecc1d886e68687) (w 0x1c4e3898748918f 0x159c1f4852910b9 0x9841e287490e26 0x232609481c48e27)) (q (w 0x22222aec3490ab9 0x6cc0e248cb8106 0xd341e78426919b 0x110426981b8919f) (w 0x234e1a9888891a3 0xb3e1268311059d 0x984168835305d9 0x235e0da864491ab)))))) (q (q (q (q (q (w 0x236609281a502c1 0xdcc3db82eb1041 0x4ac12a838291b7 0x17a604b85e891bb) (w 0xf8246fc21f0fa5 0xbb21d8c3b10886 0xcda407c2a5101e 0x1c5219bc3ab042a)) (q (w 0x1c5634d860f035e 0x238607180590879 0xcde2db83370c45 0x1a8a2dbc1af07c1) (w 0x3242ea47158e2a 0xbec20848e38d62 0xc3431648e587fa 0x1102473c36b06da))) (q (q (w 0x1a42474c0c50196 0x23ae36584010e92 0xf7c476c3c50d21 0x7ec100833691df) (w 0xcdc16186e6866f 0x23ac11c88ef101e 0x132435c86cb0a6e 0xfe42a685410a92)) (q (w 0x1a6c33d86410742 0xcde351821f0446 0x150436588ed0859 0xcdc351869b07ea) (w 0xe5a19bc66d0d3e 0x17d41f180cb110e 0x1ecc34883c50e92 0x149c35c81530742)))) (q (q (q (w 0x1c541fa85410d96 0x68c351869b0b32 0xcde19b866d0356 0x10c16980210c99) (w 0xbbc3da81ff040a 0x157c064823905e6 0x11cc26486410baa 0x150435c88e30a9a)) (q (w 0x166434d833707ea 0xb4c01084368beb 0xbcc17787b50086 0x157c3e180c9093a) (w 0x132432083a10baa 0x150435c854d08e6 0xcdc34d859907ea 0xcde2fa81a30356))) (q (q (w 0x19b21d0c3fb0e91 0x6ac1184337866e 0x1a6c3fc83368b33 0x17d61318436866f) (w 0xcde19b88af0d45 0x19b2320c1fd1151 0xa5c1f04337866e 0x104414b83da8e2b)) (q (w 0x14dc2a186bb076a 0xf1440c480f8a92 0x88c10f84a09153 0x238e3a886c2915f) (w 0x14ac307878110a1 0x15342a181af0992 0xcdc34d83f90df6 0x1e0633688a50baa))))) (q (q (q (q (w 0xfcc2a086cb114d 0x13b616684ec914f 0x229411881f10c81 0xeac0ef860f035e) (w 0xfcc2a684c9066e 0x1a6c33d87810c46 0x1db436143ab8d3e 0x21741cd83e30286)) (q (w 0x149c34883c5116e 0x1a6c1f985410d96 0xb9c01880ee8c1f 0x197419982f50172) (w 0xeac30787670526 0x19ec34f869b066e 0x15e40d8877e8063 0x1a6c19b81150baa))) (q (q (w 0xc6336867b0062 0x19b401888a70d35 0xa4e156828a8063 0x1752018c0310d45) (w 0xfe42a086cb1016 0x1a8c348869b0062 0xcde1f183968063 0x1b9a1d5c3c50e92)) (q (w 0x116c05145798552 0x65c1cb45d5893a 0xafc373460f8326 0x14c06580de857f) (w 0x1906024815e8c47 0x197615882a707bd 0x19b629f8201115d 0x1d7c1768047112d)))) (q (q (q (w 0xfdc2a086b9059a 0xecc43d467b800a 0x10941ef83dd0886 0x1a46321821f0446) (w 0x1a6e010812b02c1 0xbc234fc0c90f69 0x5ec25046a38556 0x58421e819303c6)) (q (w 0x32c37d853f02be 0x9a4178476781b6 0x2c23b6c8e90882 0x524134815f007e) (w 0x2c61fb854d092e 0x46c0f481e50461 0xb64380837e8f03 0xaac18184df04a6))) (q (q (w 0xb343b386b105e2 0x1ad4295854d092e 0xfdc2a086b90a86 0x14ec1d48085012a) (w 0x1db421e84370f02 0x1ae42a684c9059a 0x21404a83f70a82 0x22d2129c3730162)) (q (w 0x51c37d853f03c6 0x1bfc3f8877511b2 0x94c11f863f0f2a 0x1ad4295854d092e) (w 0xfdc2a085270a86 0x126c29d42538122 0x8ca358c3a902da 0xffc0fb853b03d2))))))) (q (q (q (q (q (q (w 0x254166843d0942 0x13f4195476d810a 0x140419544fd8952 0xbc417688e90602) (w 0xa6c11e85410d72 0x14ac16682db05ba 0xb3442747758a86 0x1e061fb85430a56)) (q (w 0x94a3cac69f0b81 0x94e3c081bb035e 0x110417880530c81 0x83c117464191d2) (w 0x57c0a6816b0326 0x1ac2107c0db11b2 0x14c07046b1874e 0x7dc20947f18196))) (q (q (w 0x12740ae83e306f2 0x121c358814d0eda 0x32c21b8435001a 0x21404a82cd01b6) (w 0x1c221bcc19d034a 0x1d9a3b6c31107fa 0x8fc00686b1035e 0xb343af82ed0196)) (q (w 0x150435c854d092e 0x202e042809507ee 0x12dc24381af041d 0x83e0658437086a) (w 0x110c3e882fb0f5d 0x1d34126872704c6 0x150c35a852b059a 0xaac04a854b09b2)))) (q (q (q (w 0x1324166820f05e2 0x150435c854d092e 0x202c042809507ee 0x6ec3c082530122) (w 0x343588766841f 0x150416680cb06f2 0x1aec2a684970992 0xfdc2a18085012a)) (q (w 0xb3c3e8828a86f3 0x125c1668641049a 0x1ae435a852b0a9a 0x1e7c04280950a82) (w 0xaac0d783f70a86 0xb34107837905e2 0x202c1fb85410d72 0x83e0dd878104a6))) (q (q (w 0x14fc0c981e30971 0x149446c815f0df6 0x8f412186ff035e 0x125c0dd820f0c7e) (w 0x1e0404883f70a9a 0xa9418584de841f 0xdb4176887d06d6 0x17b42e04243859a)) (q (w 0xef420942538c2a 0x83e1078252859f 0x5321bcc1e90235 0x12de0ae8161031a) (w 0x1dd427c82ab0949 0xb7414d83010656 0x150c29582cd05b6 0x1ed447487ce8973))))) (q (q (q (q (w 0x14ac16682db068e 0x572292c3f70a86 0x5a408d46418092 0x12dc29d86ff822e) (w 0x2044243848305fa 0x10f426d806304ba 0x32c06288e9086a 0xa6c35c82ed047e)) (q (w 0x32c062800d0d62 0x1e9435c82ed047e 0xffe1ff84128e9b 0xb6c16e82610e99) (w 0x153424b84730376 0xb3417685430a56 0x1d7c1fb85410d72 0x57c0b3814c8e9b))) (q (q (w 0x1dd625b886d022e 0x59c0bd822b045d 0x5a6436811702d2 0x121c24182610ee9) (w 0x25406d8435087a 0x125c10781bb0e9a 0x1d7c06580c50a9a 0x1ae416682ed047e)) (q (w 0xa2a3a6c3f70a82 0x343588725054e 0xbac062823d11d2 0x1f4c1c7853a8f5f) (w 0x1e943d7438f83ca 0x11cc31182db0536 0x13643a683010a9a 0xb740dd85410a96)))) (q (q (q (w 0xfdc2a1852b059a 0xb5c13b47a58f6a 0x36c1fb854b09b2 0xe3c119480b85d6) (w 0x1f540ae821f0806 0xe3e1b1876710da 0x1d9e3d2880b0e99 0x5a4405c1af02c1)) (q (w 0x12ec06487af06a6 0x32c21a843d0906 0x1b2c1c741698376 0x3435885030192) (w 0x121c21e84830eea 0x6ec06580db086a 0x9f413f82950fda 0xb343b382d902d2))) (q (q (w 0x125c2648541041e 0x13642a1852b0a9a 0x2543a683f70a96 0x17143d280db010a) (w 0x79c08641698192 0x1f54037821d0466 0x101c29d406f833a 0x121c2418774821b)) (q (w 0x98c0f3c435087a 0xa2a13ec06304c2 0x9f4178427f8492 0x1ae404a80851052) (w 0xfdc2a684970a82 0x83c3d28169059a 0x18c2af41698376 0x574436815e841f)))))) (q (q (q (q (q (w 0xbc413780de84fb 0x101e01280e2871f 0xb742a684730a4a 0xfdc2a1852b059a) (w 0x5a60b482528a4b 0x94e1d183a90e61 0x1ecc3ea866d0df5 0x1d3613780e28cdb)) (q (w 0x170a3b3c3930859 0xa2419547a5812e 0x1ec415686e68f5f 0x12ba452c23f0fca) (w 0x12be1fb854d08e6 0x1e92453c43d0235 0xfdc2a68473041e 0xfec276828a916b))) (q (q (w 0x22d245bc35306b2 0xdb245ac4af02d2 0xa2a475c7cf054a 0x23b611f88e904ba) (w 0x10ac21682fd0525 0x2292149c43d115e 0x22963f28761032e 0x1e52477c8e90f69)) (q (w 0x5a445a85fd012e 0xb3e10182ce82d3 0x8ba0aac1550edd 0xab441d422f8faa) (w 0x12243ba42a5854a 0x17f625284df08fa 0x1dbe012802d1015 0x19223cac48f0ee9)))) (q (q (q (w 0x1e52478c0b303ba 0x1e5613584db08fa 0x1e5429d82fd0bf9 0x9bc13081e700ee) (w 0xa6c00282cd04ba 0x125c3af876f008e 0x150435c82ed0a9a 0x56a2fec2cd07ee)) (q (w 0x7dc1ff48f3822e 0x93c12e888891eb 0xb6c2fe82dc91ef 0xb341fb85430a56) (w 0x190a2fec1690f02 0x152429b8781835e 0x17f62fe88f987ee 0x1b9a149c4410525))) (q (q (w 0x127247dc267028e 0x23c42de463b8c76 0x23c647885a091fb 0x1dc61d587711011) (w 0x26c18983251111 0x1f1601087c491ff 0x2406010802902c1 0x241633d8903835e)) (q (w 0x34425b82250ecd 0x1f5424e843f0912 0x24040ae819d034a 0x11c03980210052) (w 0x153424b89048ecf 0x97447f490587ee 0x241404d800d0d62 0xbb40238073000a))))) (q (q (q (q (w 0xb341fb85410d72 0xe9c29d49058ebe 0x4542b649078752 0x17f40b489049213) (w 0x243647e859e9217 0x19b2487c1bb1215 0x10f436581bb0d62 0x1ae41768047001a)) (q (w 0x1f5437d46b1800a 0x225c03986b09223 0x150c29582d90056 0xbb40238005121e) (w 0xfdc2a082cd0d72 0x5a40dd85fd0ebe 0x48c0fd81ca8d63 0x5841168716921f))) (q (q (w 0x9401681c90396 0x56c0ca849c8e2f 0x8c421681c303f6 0x10f437287d5044a) (w 0x1404f808b086e 0xa6c38b82929227 0x19b2149c2dd121e 0x143b38897087a)) (q (w 0x18843d98073008e 0x125c35881690bfa 0x1ae417686cb0a9a 0x1d7c16683f70a82) (w 0x48c0bb81ca8cdb 0x1c5e20187848d63 0x1ac635887970939 0x10ac15684010515)))) (q (q (q (w 0x9bc0b04767885a 0x1d9c114849d0246 0x1d9a358c7170d62 0x1e160ce822d0566) (w 0x10b420082ad09f9 0x5340af49158856 0x1274244826f04c2 0x20ac3c289150446)) (q (w 0xa4c0da81c70f0b 0x125c00287b3121e 0xbb4023854d0896 0x1ec4204875f0d72) (w 0xb7414d85410d96 0x150c29582cd05b6 0x1ecc489491787ee 0x224c200853a9233))) (q (q (w 0xb34126824911ee 0x246448b491b8116 0x13240b4866d0f62 0x11c365854d092e) (w 0xfdc2a086b905da 0x79a48bc75f059a 0x1ac20f3c02b049a 0x1b2c2a6844b092e)) (q (w 0x14ac16d82dd0536 0x11c22084370a86 0xfdc2a086b905da 0x14372875f059a) (w 0x150435c82ed008e 0x1ac63af82cd07ee 0x24661378261096d 0x11c24b87b30f09))))))))) (q (q (q (q (q (q (q (q (w 0xa6c3af86b905da 0x14ac16682db05ba 0x150436587b10a86 0xfdc2a6844b038e) (w 0xc440fc88a48f0b 0x1ac40da81c70f0a 0x112c00281270246 0xa6c35c82ed0a9a)) (q (w 0x14ac16682db05ba 0x150436587b10a86 0x6d4149478587ee 0x1ec43c282938392) (w 0x15342258497000a 0x1ae417680470d96 0xb3416d875f0a82 0x1e161fb85430a56))) (q (q (w 0x22961d287e50d39 0x1b9445287171225 0x14023809f0116 0x153424b84c90f0a) (w 0x1d7c16686b905da 0x245c1fb85410d96 0x12da3c2c1690cda 0x57424e88fb0912)) (q (w 0x100c0f1842a914b 0x22bc0ca842c9227 0x1b9c137879702be 0xc5c18587b10956) (w 0x6d40e3825d1226 0x1409381230d62 0xbb42a6844b092e 0xb3416d82dd0d72)))) (q (q (q (w 0x1b2c3d885430a56 0xb6c14983f10a82 0x15342258497000a 0x1b2c3d885430a56) (w 0x150435c82ed008e 0xa4e3af82cd07e2 0x4641b587b111d5 0x152c36d80050526)) (q (w 0x1ae417680470d96 0x1d7c16683f10a82 0xa4e3c281690cda 0x12743ea82210461) (w 0x14ec0d981bd062f 0x98447b84dd05fa 0x4a43728437087a 0xa6c00282cd024e))) (q (q (w 0x121c48c466d808e 0x1ac60238005086a 0xa1417f810f01a1 0x8b44528453087e) (w 0x5840c687d5035a 0x6cc358802502ba 0x243c33681c90396 0x1324023829b000a)) (q (w 0x1534225847b092e 0x150c29582db05ba 0xfdc2a086b905da 0xf82087c75f059a) (w 0x173c1c683ad04da 0x6740948121048e 0x13e412e84a4850b 0x12d2229c29b0656))))) (q (q (q (q (w 0xa1429d849d04c2 0x7cc0ff845305fa 0x4a400282cd1056 0x12ac26e42858246) (w 0x14ec336c25d04c2 0x1e1614d8453081a 0x97433684ab0219 0x229626e853a821b)) (q (w 0x3340e48285038d 0x1534225810f036a 0xb6c16e85490a6e 0x1ae417685430a56) (w 0x1d7c16683f70a82 0x1e2c0ff869c821f 0x14dc3c0810e850b 0x5a42fe83f70a92))) (q (q (w 0x10f421b8316821f 0x8740f54317800a 0x22c17e82ff062e 0x70c0e08123013e) (w 0x7cc17e84e083d7 0x1eba17fc1c50a76 0x67c24e43178502 0xc4426f419f834e)) (q (w 0x7e446641a78646 0x874110849c89c3 0x98413781e68f5f 0xa5c0ac827a83cf) (w 0x7ac3d7832b0462 0x140404e81230386 0x7ae16b80050232 0x56c11882210299)))) (q (q (q (w 0xbfc0d981bf0faa 0x1408c82cd03d6 0x140418b889304c2 0x150404e80050232) (w 0x153422584970992 0x1b941f8854b09b2 0x10d4243843d086e 0x140398047013e)) (q (w 0x1e2c152828a83d7 0x10240ff876d0646 0x14dc2a186bb03d6 0x11c08c83f10a92) (w 0x21cc2ac41eb800a 0x7ec0f9849d04e2 0x1f4438f854f096e 0x125c16b81eb0252))) (q (q (w 0x14dc2a186b50a9a 0x121c21b83f10a92 0x1cc023809f086a 0x101411741eb800a) (w 0x241c29d88f70f5e 0x246409181c10386 0x10dc16688930492 0x27c21a8487087a)) (q (w 0x14039809f0dca 0x4a4358422f808e 0xb340f582d9045e 0x153424b84c90a82) (w 0x27c1f885430a56 0x43c149816900e6 0xfc42a086b905da 0xb620f5c75f059a)))))) (q (q (q (q (q (w 0x1416681e7120a 0x125c087807302d2 0x11c2a1852b0a9a 0xfc42a086b905da) (w 0x43e0f5875f059a 0x984145848f0299 0x9fc16c41eb84ba 0x9fe14e8418845f)) (q (w 0x6f40f989070219 0x1d3c1b4830b0ff6 0x9bc136824902c2 0x1ae41768047000a) (w 0x1e043e7410d859a 0x43416c82dd0232 0x15342258497000a 0x152c36d85430a56))) (q (q (w 0x1d7c02385490a6e 0x150435c82ed04ba 0xb62086c2cd07ee 0x6bc08641bd8dbe) (w 0x43418c81bc821b 0x152c36d85430a56 0xfdc2a086b905da 0x1b6c121410d859a)) (q (w 0x1cc04f84370a96 0x1ae41768047000a 0x1d7c16683f70a82 0xa4c086810e837b) (w 0x125c405410d82d2 0x1fac086890a8487 0x6f4427410d821e 0x43c09486b50f32)))) (q (q (q (w 0xfdc2a1852b02d2 0x1a6a0dec10d059a 0x5a418d867b035e 0x6f42fe810d021e) (w 0x4361fb854d092e 0x43608687eb021d 0x143fd81f1083d 0xfc13c410f8612)) (q (w 0x43e175810f037b 0xa4e124826311ed 0xa2c17880cf0231 0x22c16682490526) (w 0x1902152c35b06aa 0x33c17882ff8086 0xd6c1aa828b0232 0xfc0ae4317859a))) (q (q (w 0xbfe17f82f1008a 0x48c0e188af0465 0xd9c2b784fc880b 0x243c14d83bf07c2) (w 0x1e0416d82dd0602 0xf822fec1af0cba 0x19ee14a8641853a 0x1a6e27e829f0e29)) (q (w 0xb341aa82a505b2 0x4fa358c09d0cba 0xbec34d40338066 0x1ac42ed413f8cba) (w 0x1a6e0d786b9000a 0x190631686410515 0x1ac608c884305fd 0x150435c84970c82))))) (q (q (q (q (w 0x17f40d7865d0f02 0x150c29585490a6e 0xb341fb854d0896 0x1ac43e746418682) (w 0x1ae424b864105b2 0x6bc32e87810a82 0x14ac2a485370bfa 0xfdc2a6844b0a86)) (q (w 0x7ec1184641859a 0xf84212829d077e 0x1ac60d7865d1076 0x12ac08c840505fd) (w 0xd4c35882950516 0x190409f869b05b2 0x1e0432e85fd013a 0x5a400282cd035e))) (q (q (w 0x112c24b84c9021a 0x1ae42a1852b0a9a 0xfdc2a485370a82 0x17f602b8278880b) (w 0x81e09182070395 0x1c04320c1b50881 0xb7429881c904aa 0xbc2298c12905b6)) (q (w 0x6d4155835b0dca 0xb740e4853104aa 0x14c60948005059a 0x1eb417d88990655) (w 0x10dc280824d05b2 0x27404f808b0232 0x4a43cc82ff0a62 0x5a400282cd080a)))) (q (q (q (w 0x15342258497021a 0x1ae42a186b50a56 0xa2a195c3f70a82 0x11040ce84058cba) (w 0x72c093890f0aa2 0x96a280c1c7036a 0x12ac37380570faa 0xa9c158883a84b7)) (q (w 0x140412dc25b0a63 0x243c0e3878b0366 0xe6a280c40903fe 0x3340a383630e0e) (w 0x1b9c22084b50a06 0x197614584df094e 0xb6c18083230a01 0x15342258497000a))) (q (q (w 0x14ac2a485370d76 0x140616683f70a86 0xc5c372891905e1 0xb5c20b83a3053a) (w 0x10d424381bf07ce 0x27c16681c105fe 0x1a8a20bc0050116 0x10dc18b81a70dca)) (q (w 0x22c04f82cd05fe 0x1e2c18bc323000a 0x7040df841705b2 0x1ae435d854d092e) (w 0x150c29584090a82 0x6fe28082cd07ee 0x1db420c829d0809 0x1aec0ff87910faa))))))) (q (q (q (q (q (q (w 0x241c2a485370a86 0x10f416683f70a82 0x22c04f80050232 0x70628082d7037e) (w 0x1db420c829d04b5 0x1aec2a684970f22 0xfdc2a485370a86 0x1ae417f81230386)) (q (w 0xb5c0e0854d092e 0xfdc2a081bf120e 0x4341958501059a 0xbc20e0c169000a) (w 0x119c155835b01a2 0xb3408c800d0516 0x36045809f000a 0x96e131805704ed))) (q (q (w 0xb6418b81c31065 0x14040df89070382 0x153424b810d02d2 0x14ac19585410d72) (w 0x6fe16683f70a86 0xbc4434826f0ee9 0xc5e22080770383 0x46c1bc81e50465)) (q (w 0x120c24683170006 0x1ae400284ab0516 0xc042a684970992 0x14ac16d82dd0536) (w 0xe16683f70a86 0x9408dc48b096d 0x3443728467005a 0xd6c178839500ee)))) (q (q (q (w 0x1400182ab0562 0x125c29386b907d6 0x150c29582dd0a9a 0x1bfa001c2cd07ee) (w 0xa9c2fe432b8906 0xbfc19584ab0556 0xa6c00180070002 0x136416d82dd0602)) (q (w 0x150c2a584970a56 0x1416683f70a9a 0x6fc08681690d72 0xcae1ae85d28007) (w 0xe47c80031019 0x3c607880cd00f1 0x6943ea80f30f71 0x12dc0ae8161028e))) (q (q (w 0x11040168025004e 0x1234281836301e2 0x12ac253828b09fa 0x6bc09f40278536) (w 0x14c401340f1800a 0xf144524027800a 0x5fc0b040f38846 0x20ec1ee8273077e)) (q (w 0x241c25581af01e6 0x5a4002802706b2 0x153423c84970a96 0x14dc0018541120e) (w 0xa6c08683010a92 0x150c29582db05ba 0xbc2013c2cd07ee 0x3ce15582a7037a))))) (q (q (q (q (w 0x15c13e804505e1 0x12ac241826302bb 0x9c0dec00101e6 0xb6c16e83010536) (w 0x14ac35c890709b2 0x150c2a0854b092e 0x1416683f70a9a 0xc0df810d02d2)) (q (w 0xc6c48685c28007 0xfdc2a1852b05b6 0xd241a585d9059a 0x6fc08681690006) (w 0x9e07f853e8007 0x14dc3c081af01e2 0x2222078c3f70a92 0x3fe1aa835b037a))) (q (q (w 0x1cc241848d0381 0x3fc2d481bd0383 0x19ec139c3550056 0x143c08355835e) (w 0x150435c854d092e 0x152429b854b09b2 0x150c29580f105b2 0xbc2078c2cd07ee)) (q (w 0x1416686e503ce 0x3c42ed41e78056 0x12ac0e081e681e3 0xb340158249037a) (w 0x9c09f41c1800a 0x9e0d781c105b2 0xbfa1bcc35d0b85 0x229c202c1d30242)))) (q (q (q (w 0x165c48381dd00ea 0x1ae403f800502da 0x105e04488fe82db 0x141668781004d) (w 0x150c295854d092e 0x152c26c85410d72 0xd741fb85490a6e 0x5a4078835906a6)) (q (w 0x9e00181bf021a 0xd2c166816d0381 0xac35c8341068e 0xb6418d890c81e3) (w 0x1ca41a482cd01e2 0x14ac2a0854b09b2 0xfdc2a684970a86 0xc013834b0bb2))) (q (q (w 0xe0df810d02d2 0x5ca013c02104f5 0xc410840f18062 0x4e018801282e7) (w 0x6a00bc031002d 0xa5c013401b8062 0x54c2048002804f 0x8460bf81168063)) (q (w 0x9ac29d81e50935 0x1db4108847d0902 0x1e3c0e0830311ca 0x150c35d8003116a) (w 0xbfc003802b05ae 0x1ae42a584d901e6 0xfdc2a684970a82 0xb340a9810d037e)))))) (q (q (q (q (q (w 0x14ec137879481e7 0x79c039807505e2 0x54c0df88b5059a 0x150435c854d092e) (w 0x704181802b07ee 0x54c45a81bf021a 0x150435c854d092e 0x3cc1fb854b09b2)) (q (w 0x1403986e48383 0x5b60b686208423 0x3cc0e082110d45 0xac0b686b9021a) (w 0xfdc2a0854d092e 0xb340a988b5037e 0x1204155815c81e7 0x5b422c845d094a))) (q (q (w 0x1400380010142 0x1204436415d8d72 0x21ac22e82ff0162 0x140df82cd0142) (w 0x153424b8153116a 0x2c61fb85410d72 0x1b9a0e0c3191005 0x1aec3c8887509da)) (q (w 0x9cc0de81e684d7 0xb643b68419053a 0x26c193820502da 0x6fc08682cd0112) (w 0x153424b88b5000a 0x1ae42a186bb0a56 0xfdc2a584d90a82 0x7740e8416d82a6)))) (q (q (q (w 0x6fc1aa810c83cf 0x153424b88b5000a 0x152c26c85410d72 0x14ac16c85490a6e) (w 0xb340a983f70a86 0x2c4039886884e7 0x150435c827301e6 0x14ac16c802b02da)) (q (w 0x2c616683f70a86 0x14ec0ad839109b9 0x80c20687d5022e 0x12ac23f883303ee) (w 0x1d417882ab034e 0x6fc166886b112e 0x153424b88b5000a 0xbec1fb85410d72))) (q (q (w 0x240c1918153021a 0x2c417d832302ba 0x22d40df810d059a 0xfdc2a0854d092e) (w 0x1c72058c16d02a6 0x165c310878b03ba 0xc40df88b50162 0x54c1fb85430d76)) (q (w 0x12d429d40b180fe 0x3ce0fb840d093a 0x45c0ad81930df5 0x3cc26d819d090a) (w 0x3ce206853b0406 0x8ac13c81570df5 0xe6c0a3816f097a 0xbc4372807701e6))))) (q (q (q (q (w 0x219415582a70562 0x1435c81bd0a4e 0xbc203bc20303ee 0x123406683170f0a) (w 0x16a407f828b0906 0x1ae40de807706b6 0x22d40df8833000a 0x13642a684970a82)) (q (w 0x43418082dd0a96 0xb6c19186c90382 0x150c29582cd0162 0xb7203bc15307ee) (w 0x150c29580b10ede 0xb341fb854d092e 0x7dc101865c81e7 0x14ec33682f11066))) (q (q (w 0x22dc242848f062e 0x3cc03b835907f6 0x22d400281bf037a 0x149c35c854d092e) (w 0xb742a584d90a82 0xc8c0e0810d0602 0x14ac16680b105b6 0x1de0a983f70a86)) (q (w 0x16d40ee81f11001 0x1dc2cb86210f16 0x1aec01881bf116a 0x150c29580b10d92) (w 0x54c001815307ee 0x57c01f82f08007 0x23ec3d1815a8063 0x23741b984b680ef)))) (q (q (q (w 0x28400080210052 0x6dc03b84a08163 0xe0420583bd0a76 0x1c9a03bc3730a4e) (w 0x150c29582cd0632 0xc2079c3f70006 0x10ec3ea82ab028a 0x21ac22c845f094a)) (q (w 0x22c2018c0050142 0xfdc00185430a56 0x45e126800281ff 0xdcc03b87c106fd) (w 0x8c40c981ea80ef 0x103c030806f02b6 0x12242558385096e 0xaac145845509be))) (q (q (w 0x88437d406185f6 0x143c0fb86e70faa 0x1dc03081250f82 0xbc415584ab10ca) (w 0x1324003807300ea 0xbec35c847b092e 0x116c24480b0800f 0x8408d846680c3)) (q (w 0x1417f886b01a2 0x1f043cd823280df 0xc40b581f70a1e 0x1b3c0378029024a) (w 0xaac158835b05e2 0xb740038061034e 0x140df82cd022e 0x153424b84c9116a)))))))) (q (q (q (q (q (q (q (w 0x1e7c35d86b50a56 0x149c35c80030a86 0xbec07983f70a82 0x1e0a9810d01fe) (w 0x2442018c3af0709 0x1f04457850f03ee 0xb7403a8031024a 0x1ad429582cd022e)) (q (w 0xd6425585410d76 0x3fc17d80030f3e 0x43445a8005000e 0x1be0a983f70a86) (w 0xfbc20981f70931 0x10dc17f837b06fa 0x1bc03082dd04aa 0x1c1ac83fb09be))) (q (q (w 0x43416680ff05f6 0x125c45a8005037e 0x1aec35a852b0a9a 0x1ae400185430f3e) (w 0x1e0a983f70a82 0xb3400383270e4d 0xfdc2a1852b0006 0x7c40eb85b4800f)) (q (w 0x1e2c0ee8121064e 0x165c31087990f1e 0x150c35a86bb000e 0x54c0df88b507ee) (w 0xb72003c4090006 0x23c42c14061882e 0x176407f831b0b86 0xd2c00381bf116a)))) (q (q (q (w 0x160a037c153021a 0xf1441d407786ba 0x9ec0ac83b08163 0x105c27e87ad0886) (w 0x22d400282d704b6 0x13642a186b50006 0xfdc2a485370a96 0xd6c037800705f6)) (q (w 0x17644278153021a 0x150c2958003059a 0x1e00380ff07ee 0xb3403f8405082d) (w 0x153424b88b5000a 0x54c1fb85410d72 0x77429888fd109e 0x14ac00182cd000e))) (q (q (w 0xfdc2a485370a86 0x22d408680ff0b3e 0x54c0df862902a6 0x6bc34886fa800f) (w 0xc45a8005021a 0xfdc2a485370a86 0xe47c800702a6 0x1e00181690b0d)) (q (w 0x1bf2037c1c30831 0xa9c13a40f3812e 0xb1c3f640ff8556 0x45e3d28582821b) (w 0x4c208dc7a11041 0x10c178414586fa 0x23a407081478882 0x7120abc2cd010a))))) (q (q (q (q (w 0x76c003415987ce 0x51c2af415d83ba 0x51e16680850192 0x5a60f981fb0941) (w 0x10520b5c0030c29 0x1fc401416d82b2 0x6f60c58172836f 0x1a320dfc26305e1)) (q (w 0xb3438185610e4e 0x16820b5c16b036e 0x17742b541b78dea 0x176a0e0c113022a) (w 0x1ae416d82d9054a 0xfdc2a185410a56 0xb340b5864f0c52 0x149404a815682d7))) (q (q (w 0x1a7c04a814682af 0x5ac17d828b10ca 0x75e06480dc828f 0x45a0f5c0d70dd1) (w 0x101c25c425b8376 0x5d411086e684e7 0x72c29f855b0366 0xfc42a6844b1056)) (q (w 0xa7619281fd013a 0xa6c285811905b9 0xa9617d886506c6 0xdf40bf847d0261) (w 0xf9c01684130862 0x3142f484a30396 0xc0600180970196 0x9ec13a80430549)))) (q (q (q (w 0x13642a1852b01fe 0x33c0df42a58a96 0x71c1278640819f 0xb34067800d05ba) (w 0x36002835b0516 0x176a0dfc1391129 0xdcc410430386b6 0x33c34b8261062f)) (q (w 0x167c05987030d1a 0x219c0d381470912 0x11cc35c85270606 0x18a41f8854d0a82) (w 0xc30a82fb059a 0x16f418c83230c9e 0x1a5a18dc16b064e 0x10dc066835590d2))) (q (q (w 0xb34067864f049e 0x51c18086a286f7 0xc8c18c864f059a 0x112c23981ff02d6) (w 0x1ae42a186bb0a9a 0xc0618d83f10a82 0xbc413c803f0ff5 0x219415582a701fe)) (q (w 0x1ae426c8301001a 0x15042a5844b0a56 0x7fc1f8854d0a86 0x193c17d82cd0636) (w 0x360b583190646 0x11cc1a381570f9d 0xfdc2a086b90a9a 0x13f414d82dc81ff)))))) (q (q (q (q (q (w 0x3f4324830300fe 0x193c0b582fb059a 0x55e0ae800d0d52 0x1a340a581bd037d) (w 0x1a5c24388db0736 0x32c0628025086a 0x1ed407182ab0562 0xc94048814705ba)) (q (w 0x185416681570b7a 0x3435485fb0006 0x150c295854d08e6 0xfdc2a085270d72) (w 0x5ac327859f01fe 0x11cc006827282af 0x5ac32780ff0a9a 0x14ac166809705ba))) (q (q (w 0x1a5a0dec3f70a86 0x6f441583eb072a 0xa6c0a382ab0562 0x55c314809705ba) (w 0x14ac35c852701fe 0x150c2a084730896 0xb342cf83f70a9a 0x105a07fc64f02d6)) (q (w 0x33e32782cd019e 0x150c295837b05b9 0x33c1f885db059a 0x176c17d835b09be) (w 0x3435488fd064a 0x206c327816b01fe 0x16f41ad829c819f 0x193c17d81130bb6)))) (q (q (q (w 0x33c314886f0d02 0xd520a3c16b01fe 0xfdc2a086b90182 0xa6c1524157859a) (w 0x193c17d8867052e 0xa5c14d8734837b 0xa740ef864f09fa 0xbec1668157037a)) (q (w 0x150c295886f0c9e 0x18a41fb854b09b2 0x185400680ff019e 0x51e0a3816b0006) (w 0x193c1528783021d 0x1534225886f01b2 0x152429b854b09b2 0xbc41ad82b1054e))) (q (q (w 0x150435c81470556 0x3fc067862907ee 0xb340b5800d0d52 0x33e04f8210801b) (w 0xfe42a586db0db9 0x6c00b801c81ff 0x1c0c33a40138026 0x114429040178c3a)) (q (w 0x1a4036806b0aea 0x97414980608037 0x1eba030c313059a 0x43e29f82330352) (w 0x43a0a3c1750471 0x208a087c7cd02d2 0x34166869704c2 0x55e0d8856e801b))))) (q (q (q (q (w 0x8ba0b5c8e9116d 0x26c04484170882 0x6f6127889c8113 0xc006835d0b81) (w 0x7c42b185c08423 0xa4a117c6f103a2 0x169418985c1019a 0x1fc059880305ba)) (q (w 0x8443af82ed045e 0xc16685ff000e 0x150435c85430a56 0x1102003c00d07e2) (w 0x4ba042c085012a 0xdcc1c1837f0052 0x213a097c5930b2a 0x1c0c2e78263010a))) (q (q (w 0x150c29588b70b06 0xbc411f835d000e 0x341f885410d72 0x19242d94085859a) (w 0x19242d842118d2a 0x19242d0422f8d16 0xd742c185d90122 0xe3a12ec15d001a)) (q (w 0x14ac16e854d08e6 0xfc42a086b90a86 0x2142c1825d059a 0x23ba042c00d06ba) (w 0xa6c145825d880e 0x934242812e84e7 0xc0028593116e 0x341f885430d6a)))) (q (q (q (w 0x25440e816a825f 0xfc42a1812f01b6 0x1c0428703001a 0x16543db8316825f) (w 0x1c0c2e7429d8b26 0xa740b58255054b 0xb7411e88b7091e 0x14ac00182cd025e)) (q (w 0xfc42a085270a86 0x1c0c175800d06ba 0x127a097c007010a 0x108c29d823303ca) (w 0x1b3c1b98487084a 0x244117821111b6 0x15342648003059a 0xbac1f885410a4e))) (q (q (w 0x9ca048c0c502ba 0x24440182dd047a 0x214381812f0b06 0x14ac2a68473059a) (w 0xd7400383f10a86 0x216006835906a6 0x11cc12e80770019 0x200c14d828b0a9a)) (q (w 0xb7411e835906a6 0x150c29582cd00fe 0x216042800d07e2 0x22bc048c3cd0851) (w 0x1aec16b887504d6 0xfec27684ab0d96 0x5ae43485d0825f 0x2820f2c35d0d72))))))) (q (q (q (q (q (w 0x79403980d10002 0xb3409782d9064e 0xd4c1ae852b0a82 0x22dc235846106b2) (w 0x150c04280d9000a 0xa92050c00d07e2 0x79616e812f849a 0x150c29582cd0142)) (q (w 0x1c006835d07e2 0x39447887568143 0x152c26c827b009e 0x13f414b81e107e2) (w 0x8be06c8005036e 0x98c178803f04ed 0x152c26c85410d72 0xb5c117841704ab))) (q (q (w 0xd741a483f1059a 0x1c006835906a6 0x28404280d9000a 0x1c1ae812e8143) (w 0x150c29580a105b2 0x794166800d07e2 0xfc42a1852b059a 0x286003800d06ba)) (q (w 0x592097c74b0b41 0x7ac0a881730332 0x171c09c81bf00d2 0x7842ec85bf0b9e) (w 0x93405bc0b70152 0x14ac166807f05ba 0x2cc09783f10a86 0xd7405080b380fe)))) (q (q (q (w 0x2160428007001a 0x88c37681a70965 0x1df41fd876101a2 0x8fc36587b30a86) (w 0x1ae416682ed008e 0x343af83f10a82 0x13741e983848143 0x127c17e88770a76)) (q (w 0x10fc16c822f04f6 0x26c010802908c6 0x14ac37280d1049e 0x152c26c85430d6a) (w 0x8fc36587b3000e 0x2841768261008e 0xb34448875f00e6 0x341f885410d72))) (q (q (w 0x9ea04dc08501b2 0x9c48a412f852e 0x6f404482d9112e 0x26c39982250802) (w 0x136436585430a56 0xbb4023823f0a96 0x22443af80730142 0xfc42a086b9059a)) (q (w 0x9e04280d9001a 0xb2439985ab0035 0x84014851101a2 0x225c16b846b01d6) (w 0x124c3f587cf05ee 0xb54039802706ca 0x1b6c36585430d6a 0x11c11f80c10a96))))) (q (q (q (w 0x364042875f05da 0xb34448800703c2 0x341f885410d72 0x33403089148037) (w 0xa94010c77d044a 0x9b41b68047047e 0x200c16e829b049a 0x1b2c2a1852b0036)) (q (w 0xb34176854b0db6 0x1d7c1f885410d72 0x6e003800d010a 0x8fc36580210165) (w 0x150435c82ed008e 0xb3416e829b0ebe 0x200c1f885430a56 0x2da010c00d00fe))) (q (w 0x9b401080ff0e9e 0x6c03f82dd049a 0x152c36d85430a56 0x1ae4166808505da) (w 0x1e00383f10a82 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66526292647977),(2,548888),(3,54709538586242360145518644),(4,1139534415280120004),(5,959367887847719065),(6,567520080616415317),(7,7969952807730374058131),(9,981897982155915292),(11,8264902534729476866100),(14,702641815212294172),(24,1603350193599184932),(25,98967322140813),(28,120960776315013),(55,114852565035847539832954901),(56,8120664081),(59,684616968724733976),(60,129660319644891343849947155),(61,7969822190145161552008),(62,959366236768223379),(66,54708357927061601009705012),(72,1720444884831682607),(80,2535600813985968464553364584333330),(83,7822126636516986896468),(88,1657394488773574697),(103,25691629156803867679301638),(120,102266259734690),(121,4464526443738177118233),(122,4686036005155095838768),(125,66498963579883003948712076),(134,8120967260),(135,1000375247205190311413486444561),(139,810731501514899477),(140,15089819494550180372486),(141,108209708004949294739423255),(142,68727597416477),(151,1477231810236153864),(152,10773348923201055662084),(153,84122774044798),(158,1031425481885515909),(159,7464233775313633912863685140152348),(160,8412674663849263308932),(162,88255606532848564664836100),(163,175925887344677),(165,1324083581899038726),(166,1324114368627269638),(170,108202919603131817482592293),(171,66524010487825),(172,1387176309222187044),(174,833265444986740821),(180,1819512527668027438),(181,1540278906819690518),(182,114859316620739711664037924),(183,1806001728584532012),(185,1139514621721690274),(195,103366241099924),(207,1783483730447704105),(211,119688268305299409180672066),(219,725163659088871452),(220,11953940565911115702276),(222,262470492295739758674184388614),(223,125906699329705),(224,8301759996830065082396),(235,1261055726500126740),(243,103366240968852),(245,855785095612801159),(259,11363433064927097757716),(263,1261055727171264537),(264,6789217052029851844636),(265,563017030140936221),(282,209461126332464),(285,80273342496835),(289,238047019171848),(290,887298196832829572),(293,1603350193599430733),(297,208915598762037),(298,1697904893777969159),(299,12027736550504854511622),(301,684593876161511445),(318,732948758531360015135107252228),(319,14020088496555383365692),(321,8302025743848535490655),(322,208924121587765),(325,15053020595190753755202),(326,923326993851793540),(327,932334193106534532),(328,986377388634980484),(329,262470492369558261266127536146),(336,122408425186410819356295234),(343,68629144009654251201440942259461283910),(345,1842030525603495980),(346,227057674674255),(351,17614238560735380151424580822902341649),(359,1711436586065633325),(369,93095258063140765775077426),(383,103374078441400680801665031),(386,124826092304153396034289690),(387,986407079945396372),(405,69826169790551),(411,1612356293946564646),(417,436900847075950640),(423,1585320400517718047),(442,12618144960200696913945),(444,810717758291107892),(464,1720444885033345118),(469,14094924830806597419046),(477,1612345298024800335),(479,307042076661112988414421516332),(480,130307430383788),(481,138554371571884),(503,1878068121400131634),(511,1711436585125773371),(536,1751936540138848260),(537,544961945942654984),(538,1769950938648330244),(539,1787965337157812228),(540,563003285439946777),(541,1751958533056086060),(542,1823994134176776196),(544,1842008532686258180),(546,68725986926652),(547,1711436586065633372),(548,1441203012210237461),(549,3547445),(550,3579091739247999860806),(553,20605184107796781495978786224519790620),(555,1769972931565568044),(557,3252501),(560,3350805),(562,196821105041475),(564,689132665060360244),(567,3449113),(568,3514649),(569,3547417),(571,3318043),(572,3547421),(575,3252517),(578,3350821),(580,3252519),(581,3285287),(583,3350823),(584,3449129),(587,3547433),(588,1787960941393371154),(590,1783483730447679532),(592,1819512527466643500),(593,544968543817842708),(594,14352044320389790793794),(595,14499618272979467206722),(596,14794766178158820032578),(597,14942340130748496445506),(598,3416373),(599,66523205148692),(600,195729983045699),(603,89471357796387604540751878),(607,80273342496875),(609,25568968752),(612,3547457),(613,3252549),(615,3318085),(616,3318087),(618,3318109),(619,3449161),(620,3514697),(621,224307217989731),(623,14610298737421724516418),(624,1387177408666705956),(625,756685010740740136),(626,1026940575633997924),(627,954843394345042004),(628,3514711),(629,1477219165248233497),(630,15385147574503235821645),(631,1711437685778645084),(632,3449175),(633,1544795152240623686),(634,23624130657),(635,1134987379439861884),(638,2515281263158786803703400460992540),(639,80273342496894),(642,80273342496888),(644,80273342496854),(647,114861087508179586625601596),(649,3023201),(650,2891897),(651,80273342496870),(653,684627416702812184),(654,1008926177124515936),(655,810728206269186100),(657,10920927384338698674214),(659,3383655),(660,3449191),(661,3416405),(663,1585336894333083677),(665,1616862093402497118),(666,3088753),(667,3481969),(668,3121529),(670,125907236061293),(671,8120664112),(674,4685936913316628004895),(675,1139534415280119956),(679,15385039458423552778281),(680,51177427936563469212387987541813526534),(681,887298197302730884),(682,59152795997940253360276976861945643044),(683,3137917),(684,1333121018595975206),(685,8120680508),(686,55615273738284145050394711),(687,1261055726500126728),(688,2793593),(689,69827109027871),(695,66524010643485),(696,572023676686557213),(700,2251609936497483573855380341899308),(708,66526158282805),(709,98961885552692),(716,175926021685293),(721,119998505593084561080893444),(723,689132662241525788),(724,122407650373614628820762655),(731,202317387923497),(739,80273342496798),(746,17613974810171790883760327713186004996),(753,120960574455877),(754,66522131365896),(755,15385147566807594008612),(758,572023678968258585),(761,2150190453584585897409895756611588),(762,14647106646730057334788),(768,954832948111769648),(775,1612345298024652847),(779,1720444883154198590),(785,10330568516986596392967),(790,15053020599039849799746),(792,1261023840260128773),(794,1585320401323122719),(796,954832948111769641),(797,32040297616812779986280454),(798,21476384809),(801,24696938544),(802,25994340227052891329839108),(806,207993875794555023565875363844),(808,69827109240880),(835,1324083581899038729),(847,544983385748217876),(853,1540287703718486098),(854,12618036870511105556559),(855,1720444885033271358),(857,15237582618667923464254),(858,3416421),(859,3468379737509561810952),(860,3383639),(861,3416445),(862,114861087508179586625536036),(863,4612235516962065334364),(864,4612235513113774637133),(865,1720444884832018494),(866,1265563178176757782),(867,1540282755446104086),(869,3383679),(870,11363464594523139842073),(871,1612349146651205702),(872,3137913),(873,1477240606530576454),(874,1013430876733087897),(875,12950091770787864870978),(876,4686022490508124471376),(877,3514721),(880,544968543817842724),(881,3137857),(882,19948382936384840604368900),(883,262470492037476332793191841836),(885,14942159953224739758086),(886,3252503),(887,1139529467276009620),(888,101715093651496),(889,855785096015585430),(891,3088705),(892,2629753),(893,8120680496),(896,15053034108739421585474),(898,1612358492500041798),(899,314470321470415540720478142508),(900,563017031751532604),(901,21475328041),(902,21475328017),(903,65288783422205409042309253),(904,175930249445405),(905,572024229798330455),(907,1720444882952609823),(908,117111142907997),(909,945892588104301574292467490895),(911,13134545706772720951337),(912,208915598884909),(913,1711436586065240109),(914,1477224662940590105),(917,8523530303),(918,153935184863237),(919,118761550749717),(920,1711436586065690677),(921,1720444884831887391),(923,175925887311889),(924,4686036004056188305456),(925,4686022493256701829161),(926,1603340847750209572),(927,8120721449),(928,1333091880732508185),(929,12684566576),(930,15237506057473788264470),(931,180324604715016),(932,1720444884832018526),(934,1261046932957241364),(935,1585320400987488287),(936,1612356293946564678),(937,12544200348022960955463),(938,1711436586065633340),(940,572025880273715260),(941,3088727),(942,544992186069606422),(943,544987237797502998),(944,572025880273731646),(945,116556756279380),(946,972894630655205529),(947,8276168942867201469388755357417534),(948,1612349146651090982),(949,572017632124321840),(952,115465624470698665555320926),(953,1657394489109307440),(955,1612345298226176038),(956,1711437685778513980),(957,1720444885033402430),(958,1720444885033213983),(959,69827108929567),(960,24696938537),(963,24696938576),(964,153934379556886),(966,1711437685778587708),(967,208915598762076),(968,208915598639163),(969,1720444884831576111),(971,1720444882952527919),(972,195720251220004),(974,1711543788650594349),(976,1612345298024325127),(977,1612345298225864751),(979,69827109331031),(980,66522131382280),(981,1603340847884836932),(982,1603336998922854436),(983,1783483730783207455),(984,210015244607582),(985,210015244501051),(986,66522131382292),(989,6235720156976914792584),(990,14020088513049668231213),(991,175930384293947),(993,175930249535519),(994,1333088032240345093),(995,76170185763930494244798588),(996,66525151657992),(997,66525822746632),(998,175925014814737),(999,123314344747336099095494722),(1001,1720444884026376251),(1002,1819512527466668073),(1003,1139527815861141661),(1004,119860593524822),(1005,4686022485557973049373),(1006,14757962747159198941214),(1007,63473212927221098099327446318045315116),(1008,1585335794821480477),(1009,1711436585126035547),(1010,1720444885033402462),(1011,1026922432013565992),(1012,68727597301805),(1015,13209309965288424849455),(1016,1261055727171215367),(1017,4686036004055785652309),(1018,3407993),(1019,563016480049487932),(1020,8120967262),(1021,419243330046222858619203263263967698673670),(1022,101166210342935),(1023,104465952989207),(1025,544986138285875220),(1026,9335065929974743072916),(1027,196819494387791),(1028,1720444883556876350),(1030,3375225),(1031,1697925787183595597),(1032,56826646987983072070380302455355416580),(1033,120960776314949),(1034,138553766912067),(1035,1603340847884836900),(1036,572025880273862718),(1037,2809977),(1038,8120721416),(1039,66527702065219),(1040,108209708004949294739423238),(1042,175930249560117),(1043,8120967235),(1044,66526292500502),(1045,1387155418031472669),(1046,2150175605558518084890695901233196),(1047,1387190602873348146),(1048,1139529467276009625),(1049,8120664105),(1050,175930249388061),(1051,24696963089),(1052,2695489),(1053,202317522141225),(1054,4685968444013859700798),(1055,1585320401323089951),(1056,175926021627933),(1058,68727597342768),(1059,981897982155882520),(1060,14020088513049064284205),(1061,15385147558008279416877),(1062,66526963752991),(1064,175930383761439),(1065,15385156568508619440178),(1066,1153060607123488925),(1067,1153060607123431581),(1068,1540278906014343187),(1069,1540287703248216083),(1070,1612349146651181143),(1071,1612349146651205719),(1072,2150190453584401461496005454520324),(1073,12617996332616565071891),(1074,2555846082366163931527589801771038),(1075,38084705520614419095715870),(1076,1540287703248683030),(1079,794719),(1080,14021128846212858347556),(1081,202315508604967),(1083,1720444884026613847),(1084,12617982821817683009561),(1085,2576128491667288936085707345477676),(1086,193520556818509),(1087,12876304794493026664514),(1088,262463237744553761983627837444),(1089,12617996332616565121031),(1090,51177306242105847302383458256748167174),(1091,32038674249289998237229062),(1092,262470492037476332790507159556),(1093,11363649242107862130708),(1094,2150173130585465956269840052797468),(1095,1697926886695206991),(1096,1540300897388216399),(1100,119687567288493311217205314),(1101,125906229338245),(1103,1720444885033345086),(1104,2535571103424878000936832075251758),(1105,65289853400915678338285701),(1107,19949416080169151068422148),(1108,572025880273805374),(1109,115465624213971494951903294),(1110,2535563670948496279326199804018734),(1111,1819524075560099884),(1113,1333091880732491801),(1116,1387199398966370354),(1117,1441181021038223381),(1118,1711437685778645052),(1119,959370087072440473),(1120,69825901371479),(1121,7261357683376656222098046144528388),(1122,1540287703718486067),(1123,269902968825080357342314709038),(1124,11363649245956354228265),(1125,17614096554156082120614521895129235460),(1127,14093884496543895789647),(1128,247613398103503846055725809668),(1129,21103644603738431038246131261432184836),(1130,1540300898462031959),(1131,212945635988693620552458354692),(1132,1333121018059104264),(1135,210015244632123),(1136,1002816059063685925770140729350),(1137,115465624213971494951764030),(1138,1711436585126060123),(1139,123323420671528301392281666),(1140,15089828501747556081668),(1142,262470492369517728866528059396),(1145,6004316229888901275515296751599620),(1146,208915598770235),(1151,2150165700526935801809428260470790),(1152,1333091880732368901),(1156,1013398437112299536),(1161,1720444882952626235),(1162,4259615216966928964569845422441027113862021148),(1165,4605276764553005239723485886665544237253304326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743594,get4 s2743594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc44145809511d1 0x8fc1fd84ed0142 0xb642a086b905da 0x14ac16682dd00e6) (w 0x343af83f10a86 0xb7403f82108037 0xb342a1852b02ba 0xb6403988ff0036)) (q (w 0x14ac130804705ba 0xbb411f875f0a86 0x150435c82cd1122 0x214a00dc00d07e2) (w 0xa4c47488a709b6 0x6c062824f049a 0x1ecc2a182610b2a 0xbb4023823f0d96))) (q (q (w 0xfc42a086b9059a 0x1c00680850ebe 0x6e3798172800f 0x8600383790019) (w 0x1ae417680070b15 0x841f882cd0a82 0xb74067816a800f 0x150412a852b0d72)) (q (w 0x1c16683f10a86 0x8606c800d06ba 0x150c295811705b9 0x1c0dd82cd07e2) (w 0x86010800d06ba 0x1fc04e81b701c9 0x10a41ea8230804f 0x104c39188af00c3)))) (q (q (q (w 0x4c2042c3fb03fe 0x7fc0e5841302fe 0x3e40be81008113 0x72c0da81b30262) (w 0x153422584791056 0x1c00181fd07e2 0x12a423a82d706ba 0xd4c14d828b090a)) (q (w 0x93c11e800d06b2 0x22204ac4fd049a 0x1c001824f049a 0x1aec2a6844b07f6) (w 0xb5c00683f10a86 0xd4c14d828b090a 0x22611e800d06b2 0xd4c14d83590129))) (q (q (w 0x340448349047a 0x2563c982308113 0x5aa044c0890041 0x15b204dc0c11036) (w 0x13c03682790596 0x22c01384d90526 0x1c1f888030a96 0xb34044809b047a)) (q (w 0x341a9835d0692 0x512010c1df0042 0x104c0e5817f005a 0xf341ee402783fe) (w 0x22412d88028137 0x1c006835d0042 0x34001835d0b82 0x27c21b81a68043))))) (q (q (q (q (w 0x22616e82d90116 0xb5c0d3847f004d 0xab404483fb0d76 0xbb402386cb0fca) (w 0xb342c4852b0d72 0x22c04f8880804f 0x1d6416d88491226 0x1f940238197004e)) (q (w 0x1aec35c86cb05da 0x150c2a0844b0a56 0xfc42c4875f0a9a 0xc16683fb0ec2) (w 0x9e0108007001a 0x43c3b38065025d 0x10dc220844f044a 0x11c3728435087a))) (q (q (w 0xbb404b808b013e 0x1ae436584d905ba 0x15042a584c90a56 0x16243af854d0a86) (w 0x3400182cd07e2 0xfba032c021000e 0x7ec0da82b309b6 0x88c20087fb0dca)) (q (w 0xb3448a8453044a 0x1ecc023829b047a 0x226130824d049e 0x8f42b881fd0ff5) (w 0x3641b28089012f 0x1ae417680470d96 0x150c2a0844b059a 0x341f8875f0a9a)))) (q (q (q (w 0x1940138021000e 0xc4c4768096813b 0x27e12780470536 0x9bc04f80e30111) (w 0x11cc2a182d7001a 0xbb4365854d0896 0xb341f885410d72 0x22600380210ebe)) (q (w 0x160c04fc2d70e99 0xa6c11e8915044a 0x27c04b40a186ca 0x1c00680a1008e) (w 0x1b2c2a6844b08e6 0xfc42a086b905da 0x9c010875f059a 0x72204bc09d00ca))) (q (q (w 0x12140fd81b50262 0x1d3c3e787fb0dca 0x8f400380030112 0x1b6c2a6844b05ae) (w 0x93c3af80470a96 0x9b40068891049a 0xfc42a086b905da 0x1940138021059a)) (q (w 0x20442ca400381b2 0x224413086770616 0x8f412782cd05da 0xfc42a086b90536) (w 0x8403280970006 0x122426f4003801a 0xf9c0848304804f 0x224448d81bd0ece)))))) (q (q (q (q (q (w 0x1b2c04582d90492 0x1ae417680470232 0x11c06782cd05b6 0x1d7c2a086b905da) (w 0x14010800d07e2 0xb342b082db01e6 0x9d2001c0070006 0xcac2134007852e)) (q (w 0xea41f885410d96 0xc3508003074a 0x361ae85d68007 0xf7a010c0030d4d) (w 0x17c2bd40478a26 0x1961e2875080bf 0x26a044c2610e09 0x88c357408b8f26))) (q (q (w 0x2761da88a0812f 0x25204fc0030bad 0x68c04d40958446 0x28625580848137) (w 0x98435583e309e5 0x10dc3d740b38e26 0x3361bb839c816f 0x72a067c2251011)) (q (w 0xf1405940238046 0xf6c289836c8167 0xbbc060877081a3 0x3ae35c85270d96) (w 0x3ce29386cb0755 0x57a07cc299077d 0x20ea02bc0570292 0x68c0b440f981f2)))) (q (q (q (w 0x406059869281ff 0x7aa053c0b5014d 0xb4443c410983be 0x2761d1809c821f) (w 0x4fa08bc3a3118d 0x1e642aa41198c86 0x17602e8888825f 0xf7209fc35d019d)) (q (w 0xb3408041458302 0x406353800d0d4e 0x4020aec3370d85 0x17b42e741018006) (w 0x5ae0b9841c82bf 0xb4c06286c501b9 0x106020814c82fb 0x1bba023c04706d9))) (q (q (w 0xdc17340ad815a 0x53608085c8806f 0x3fe11980ff046d 0x88c04841a7915e) (w 0x49e09384b68123 0x1f720dec1af0efd 0x664078416f82de 0x7260d588ae81e3)) (q (w 0x7960fa82010941 0x72611981c90471 0x69c0e4816702d1 0x5a60d981c682cf) (w 0x51e0fd81470395 0x175a0d3c8bb02c1 0x58424a84710abe 0x207406d882883d7))))) (q (q (q (q (w 0x8fc12082ec8423 0x15413186b6845f 0x8fe26681b8847b 0x69a11ec0cb0479) (w 0x20fa0d3c4c9092e 0xb4417742498a2a 0x1164051424d86a6 0x15ba127c0050862)) (q (w 0x86c0e04255835e 0x77c034810901da 0xd407d41c181ae 0x24240ab81b6806b) (w 0x4a439e88c881f7 0xc1c01a8552836f 0x41405682e701d2 0xec0054035816a))) (q (q (w 0xbd40ee8141100a 0x1a7c2ed41058176 0x9441c1414180fe 0xce428e412b8256) (w 0x67411b425b865e 0x98e0f2853e84bb 0x2382135c155102d 0x98a137c6eb02fa)) (q (w 0x1fc413742638faa 0x11cc3d9826304df 0xfd42a086cb0a9a 0x976111825c84c7) (w 0x150436587330b85 0x1040ad427387f2 0x1dcc1e2826a8083 0x150429385430d6a)))) (q (q (q (w 0x3aa135c5490a6e 0x2ca075c74907ca 0x176a059c71307ca 0xb92149c7a7109a) (w 0x6bc3a142978176 0x110214ec2930c0e 0x56c04380990292 0xa2c1df8123040e)) (q (w 0x1dcc43b83df0532 0x15342258497078a 0x152429b85410d96 0xa4c340409987e6) (w 0xac2f98676840f 0x72c1d981b3036a 0x18cc0db88c90a9e 0x150c35a844b0cf2))) (q (q (w 0xfcc2a684970a46 0x21542d741b78252 0x6bc14e81b703fa 0x10720dbc2930c0e) (w 0x98c2c842a5853a 0x8dc0e7842503ba 0xf0404d83dd0312 0x6bc33c8633075a)) (q (w 0x152429b854d0992 0xa9419c841b07e6 0x6dc30e88570b5e 0x181c103829d0cea) (w 0x1dcc33b409b8526 0x181c0d78207075a 0xa4c1f985490a6e 0xa8c04c86768313))))))) (q (q (q (q (q (q (w 0x10240c4842104b6 0x81c14e86790c66 0xddc1498607035e 0x2ec0f340998136) (w 0x794212826e8137 0x8dc12e823907ba 0x152426484730a6e 0x26c2c883f90a9a)) (q (w 0x6bc33c8633075a 0xa7404c861d0836 0x2661498607040e 0x16bc19e81890841) (w 0x26614e82930132 0x23a204dc87f0659 0x164318418980b2 0xf1c13386ce836f))) (q (q (w 0x1ae438d836c83cf 0x10bc04c42078d96 0x4a43eb86288133 0xaf41b6425b8242) (w 0x8040d2823884c7 0x984409827684df 0xa761e288768527 0x9e413a80250371)) (q (w 0xa9643787f8804b 0xaae01284cb1131 0xab604980830881 0xe52166c2c70f0d) (w 0x3aa16bc3e905d2 0xb662a080eb8d96 0x11f4218863f0875 0x6cc0da80cb0262)))) (q (q (q (w 0x3740a381cb031e 0x23c29f8233038e 0x112c23984c903fa 0x38a16dc3f50a9a) (w 0x7f404782db0046 0xfd42a6844b08e6 0x7f613084ea8047 0x1ccc1ae83e50d55)) (q (w 0x173416dc6cb0d72 0x17cc0fa883285bb 0x173c3bb88d904a2 0x216c0fe855f0b42) (w 0x125c239873f00c6 0x150429386b90a9a 0x7d61fc854b09b2 0xa641df81810471))) (q (q (w 0xad43b9883b10ee 0x23a42694251878a 0x1824382861485df 0x218403f888a85ef) (w 0x205c12383b3100a 0xdcc094871f0256 0x1a3431482f50ab2 0x173a094c0050b3e)) (q (w 0x125c09482db0112 0x150c35a854d0896 0x14dc3c085410a4e 0x96a094c3f30a92) (w 0x110426981b90112 0x1d040b08149005a 0x7f43928295035e 0x1cfc0fa885b00c6))))) (q (q (q (q (w 0x98417b87810252 0x1ae42a684970202 0x152c26c85410a4e 0x2641f985490a6e) (w 0x7d412d81608253 0x1a34082859f00c6 0x14dc3c0854d092e 0xbdc09481af0a92)) (q (w 0x9841fc85410a4e 0x22cc2c9412b8132 0xa641df810502fe 0xad43b9883b10ee) (w 0x6bc09583c50112 0x1b2c29b82f70e7e 0x15042a484970a4e 0x102413083f90a9a))) (q (q (w 0x129a082c1290132 0x121c3b983df0532 0x88c443814b0356 0xf8c02286c3043e) (w 0x21743a2839b10ee 0x183430a82b5078a 0x1b2c29382610bfe 0x45414186aa8253)) (q (w 0x20ec2bf83e9056e 0xe1a095c83710ba 0x16dc13a83ad048e 0xb4c3d0805c83eb) (w 0x1d7414983e905a2 0x4541b8833f0d56 0xadc16182cb0afe 0xbd409583c703ea)))) (q (q (q (w 0x234202ec2610666 0x5841618149005a 0x7f4095c7250e82 0x526130885b00c6) (w 0x6bc0a4805d0b3d 0x153424b83770202 0x13642a085270d72 0x152429b87810a96)) (q (w 0x94202ec73f07f2 0x4a439f805d035e 0x152426486cb0a6e 0x10241fc854d0a82) (w 0x2641cf810506ee 0x2662f685d080bb 0x1a5c0d7877f0ba1 0x167a02ec05d0c16))) (q (q (w 0x4fc2e6410588d2 0xfc42a086cb0d02 0x2fc28d4129854a 0x76401c81328293) (w 0xbd419987770286 0x1c3c27f403983be 0x16f40e08113015a 0x7d60ef82f51082)) (q (w 0x94619986d50c51 0x149c0fa821b0071 0xfcc2a685410992 0x4a402e868d04a2) (w 0x149c04440398b3e 0x173a094c3f10a82 0x7d609480b306ba 0xe209fc13f0b05)))))) (q (q (q (q (q (w 0xb4c431403983ea 0x98442d88c283eb 0x96e152868084a3 0x1fc08b85e30f55) (w 0x1ad434f810f043a 0x1ae42a181e70bb6 0x149c1b9860f0666 0xe412d83f90a82)) (q (w 0x70c09742838c9e 0x8dc2ad87a303e6 0x1534264869f021e 0xdcc35c85430d6a) (w 0xfe42a0852703ce 0xa0c01c864f0bb6 0x7c40a08186825f 0xa0c09786290ab6))) (q (q (w 0x4be346803900ba 0x50606582690e89 0x4bc2f681290b9d 0x2e409940398072) (w 0x1b408a80ef01da 0xd205cc1df05ea 0x15bc0f885bd0226 0x2e42bf81b10472)) (q (w 0x167c2fd82f503be 0x1741f9854d0992 0xfc201ac25b0666 0xa9416e40b985b2) (w 0x3be1f98541006a 0xf143a287ff0735 0x86c293826103be 0x9d412380088253)))) (q (q (q (w 0x1acc19f8371056e 0x4a417a833304c2 0x150415282db01f6 0xd41f9854b09b2) (w 0x1dca004c05d01de 0x121c0d584a70772 0xe6c022814b110e 0x149c13082b50e8a)) (q (w 0x87c36583c510ee 0x2409f40ef8446 0xd41f985410d96 0x187405d80168013) (w 0xe400483770b22 0x151a00bc2a500ba 0x3ba01ac2f5020a 0x21741d383f10a6a))) (q (q (w 0x2034077c3c50a4e 0x149c36588aa81f7 0x3ec4068105878a 0x140a98101006a) (w 0x2602e80170012 0x242cf80770165 0x5e07781048013 0x15401ac3e904a1)) (q (w 0x1a7c2af88690126 0x1de06488290192 0x141c13c848b0d0d 0xe6443283630586) (w 0x1d7443483e905a2 0x1dc2ed40ef84c2 0x149c35c854d08e6 0x240a983f90a82))))) (q (q (q (q (w 0x119400b407780ba 0xfe42a08527002f 0x1de02e815300ee 0x15402d82410069) (w 0xd6064855f10d2 0xe941e483c701dd 0x1ae443487450482 0x6a077c2610a4e)) (q (w 0x7c4119821b0bf6 0x3bc06081bf03b6 0x54c15280350b86 0x1ae42a684730992) (w 0x152c26c85410a4e 0x149c03b801707f2 0xe40a983f90a82 0x1a5c004c00900ba))) (q (q (w 0x2b43878516802f 0xbd42d981c10226 0x15c42e8401b83be 0x19dc00b85950036) (w 0x6e004805d054a 0xccc00d86d50c3d 0xa9400486770b2a 0x6c04c80168037)) (q (w 0x1cc12740098012 0x1ae42938250802f 0xd629c83f28037 0xe5201cc0bf0279) (w 0x10b202ec3a7074a 0xfa41764077844a 0xf7204cc3bb054e 0x16c46b40ad875e)))) (q (q (q (w 0x1ed42f284a3007e 0x1864080861a81df 0x2408084e681f7 0x80c0fb887a820b) (w 0x14a40aa83808253 0x1ce42b285670d6a 0xebc1b983a1078a 0x4f60f78218825f)) (q (w 0x7c410285a703a1 0x7fc118413f8376 0x40400486548297 0x5560ff86e082a7) (w 0x3ee30d800901f5 0x8142ef85a703a9 0x6c608f81f103fe 0x6ee16882fb05d9))) (q (q (w 0x92003c29b000d 0x22320e0c3af07b2 0x1b5c1b041c3853e 0xb9c18484188433) (w 0x2e0ee800a8463 0x17e2120c11f0711 0x6400a8105075e 0x49408d42518022)) (q (w 0xac425586e7091a 0xf941fe886905da 0x94420983ff0702 0x217c3bb824b032a) (w 0x9842f885e106e6 0x1aec35a80030362 0x150429386b90a86 0x5408285f907e2)))))))) (q (q (q (q (q (q (q (w 0xf0a092c0110032 0x17ac120838b04b2 0x139c08f8171024a 0x6400a81050006) (w 0xf5c11c41258022 0xac425284cd004a 0xff4003885d05da 0x104c20c83e307ca)) (q (w 0xc13085f10bc2 0x150c35d854d0992 0x13642a085270d72 0x4142fc83f10a96) (w 0x5c60088019002a 0x223408e810b0b8d 0x1c2417681bb06ce 0xe543a283e307d2))) (q (q (w 0x26414c85f10bc2 0xeb41c6824704ea 0x17ac08f81b102e2 0x149c2a584d90006) (w 0x17e41f885410d72 0x4400c8015020a 0x91c13a83d304c2 0x17ac0b883ad071a)) (q (w 0xc0d88261023e 0x17e41f8854b09b2 0x642fb85ef020a 0x3342c280150022) (w 0x17dc2c285ef024a 0x91c1be82308133 0x640088508819b 0x7204cc099002a)))) (q (q (q (w 0x1ff43a2411d8416 0x47e36583c5113e 0x16fa092c30d0fc5 0x141404c85fb0bda) (w 0x142400a80190022 0x4600a80190022 0x139200ac3b50821 0xd2c2e340198a7a)) (q (w 0xbe427a82de8133 0xc27382450a3a 0x1f641f8854b0db6 0x44148828d051e) (w 0xf9c38441718a0a 0x82c04781b18946 0x761848335003a 0x4843aa80190e61))) (q (q (w 0x7fc25181cb07ce 0x8c61e2885c8033 0x74172807f0031 0x112c00184e7048a) (w 0xfc42a186bb0a9a 0xa3c3ec810509ee 0x14140088291051a 0x76200cc1710a36)) (q (w 0x3040a1821b03b6 0xb5c434839b113e 0x1ae413083c50e92 0xfc42a086cb0a4e) (w 0x141408284f707f6 0xa44146828f0fb2 0x138c27f85170022 0x171a00cc0190a3e))))) (q (q (q (q (w 0xfc42a684730abe 0xa44146828f0fb2 0x6403185050022 0x239417640198a36) (w 0x98428b401d85a2 0xed444c84cb004a 0x12fc223841106d2 0x150c35d80030476)) (q (w 0xfc42a586db09b2 0xa3c3ec810509ee 0x14140088291051a 0x29c1724171858e) (w 0x5c418483210026 0x13dc00184e7048a 0xa3414787d9020a 0x6428280110522))) (q (q (w 0x147417a82de8027 0xc27380190026 0xa3414787d90a0a 0x29e00882450522) (w 0xc2419a811d0829 0xbd43b2851f014e 0x139c12280130a3a 0xfc42a186bb0006)) (q (w 0xa3c3ec810509ee 0x14140088291051a 0x22e41c640138032 0x10641d683af09ca) (w 0x1aec2a6844b048a 0xfc400983e70a86 0x1f64282810509ee 0x44148828d051e)))) (q (q (q (w 0x141408284f703fe 0xa44146828f0fb2 0x2641b440a78022 0x1d9417a851d058e) (w 0x139c12280a70a3e 0xfc42a586db0006 0xa3c3ec85050032 0x2660088291051a)) (q (w 0x141400184e70e32 0xa44146828f0fb2 0x147c4178011048a 0x264184840d052e) (w 0x112c00c801307ce 0xc1f884e70a9a 0x1f64282810509ee 0xa44122828f051a))) (q (q (w 0xf9417840138022 0x27410684128033 0x183c3f740998566 0x1aec0b640a786e6) (w 0x15400d4105895a 0xc741b7401b80b6 0x176a0b6c2c1023b 0xec01b4171907e)) (q (w 0x1aa4438868c806f 0xc2408287f4841b 0x8ee17a8121006e 0x7fc082872f0395) (w 0x9062a6844b0a86 0x11602a804501c1 0x916410848f0e01 0x6060c081790a7d)))))) (q (q (q (q (q (w 0x1aa2128c86f06d9 0x19cc3318009075e 0x75c115425b8d4e 0x115c21e84bb00ea) (w 0x8dc0f481930942 0xbfc0b0815b00b2 0xfb4090864f0d42 0x11cc26481af02b7)) (q (w 0x150435c854d092e 0x604353867307ea 0x16a436341618d4e 0x10f425d80cb0456) (w 0x8cc0c784a108ae 0x24c14f81810472 0x6d40d981cb020a 0x185409c862903fe))) (q (q (w 0x1a8412d868d02c2 0x13242a181210c9e 0x150435c854d0896 0x198c00486a907ea) (w 0x3720b0c6a70ce6 0x127424c80c500ea 0x61c30a815b033a 0x81431485bd017a)) (q (w 0x1cc40f8820303ee 0x1a841f381610826 0x153424b84730992 0x150435c85430d76) (w 0x198c00486a907ea 0x22ca03ac6a70ce6 0x56e1fa854d092e 0x16f405e81870c2a)))) (q (q (q (w 0x55431481f1040a 0x24354812100ea 0x14fc33186a70ce6 0x6bc30a41618d4e) (w 0x18a405e81f1030e 0x1aa4090807502aa 0x198c35386730012 0x6bc0b0418782c2)) (q (w 0x83609c820c833b 0x1aec35a819d0c2a 0x55431483f50a86 0x24354812100ea) (w 0x61c35386730cc6 0x1ad4090820c830f 0x6761fa85430d76 0x185402986eb0fa9))) (q (q (w 0x157c3e181d7033a 0x11cc264864f0d42 0x1aa410283f50a9a 0x1f609e807c80a7) (w 0x61c2de80530bb5 0x1d40aa862902c2 0x19cc00486a90242 0xbb2029c6a70cc6)) (q (w 0x128437385a904ce 0x1a5c0bc829f062a 0xf9c1f684130e12 0x150c35d864f0d42) (w 0x1d61fa85410d72 0x22fc099807d09fd 0x5543148135026e 0x4242ed87c300ea))))) (q (q (q (q (w 0x14c2cf812103be 0x8cc0c7821b01fa 0x14fc1fa854d0992 0x198c00486a9040a) (w 0x185203ac6a70ce6 0x1aa410280751066 0x1a9c33186730012 0xfd4121854c80eb)) (q (w 0x13c090806d0c2a 0x18540d6843280fb 0x9043144109809e 0x942007c3f5001e) (w 0xbd434081358592 0xfd42a586db001e 0x4240b1806909fe 0x484017807d0afe))) (q (q (w 0x3e33980090d52 0x44c017c13301cd 0x1b6c09a868105ea 0x3c05a83f50a96) (w 0x6842ea81ca80fb 0x112c0d981b50352 0xfd42a681550a7e 0x7c09b862903fe)) (q (w 0x1aa409086a100fa 0x19cc00480530b3e 0x1d42de86a70cc6 0x21bc441816e80fb) (w 0x72c3de818f049e 0xfb40d981b50466 0x112c35d86b907ce 0x15040aa853f0992)))) (q (q (q (w 0x1a041fa854d0a86 0x18a434681ff0476 0x1a8400f81370276 0x19cc00486a90242) (w 0x14c2cf86630d4e 0x4cc3dd401f80ea 0x1f42bf8111003e 0x1d42de800f016a)) (q (w 0x198c35380530b3e 0x2d417a802e803f 0x3940ee8032805f 0x85a019c0b50266) (w 0x41c0f78185039a 0x4cc07280330206 0xc240b84033816a 0x19cc01786810066))) (q (q (w 0x80c18682be805f 0x20fc3a7887d0f9a 0x21bc2bf87370f86 0x44c08886810bb6) (w 0xce339864f0d42 0x1b6c2ed8719107d 0xee01d83f50a96 0x1a0417a8335006d)) (q (w 0x1b6c019802f0076 0xfd42a6854b0992 0x2d4007801f0c2a 0x167c35480750b7a) (w 0x198c339800900a6 0xa540dc400f8d4e 0xbe19882e0803f 0xce0bb81750395))))))) (q (q (q (q (q (q (w 0x205a01bc33505c1 0xee1d9877302ea 0x1f92029c2c707b5 0x13ba03ac8190216) (w 0x15421b407d806a 0x1b2c47140e580b6 0x1da073c3c50a4e 0x10c12b407786a2)) (q (w 0x1b9a021c27504f6 0x244c4564103868a 0xfec21587e5032e 0x42615c834e820f) (w 0x44635a86bb0a1d 0x139a099c349040d 0x3c209ac0d701aa 0x46a078c1ed0306))) (q (q (w 0x1ae417982ed07d2 0x894354411b8a4e 0x184c0d786f9046e 0x31c05b41378012) (w 0x3840d280b78186 0x153426484730472 0x10da09dc3f70ab6 0x18aa09ec0c3018e)) (q (w 0x17320aac64b0012 0x8433141618efa 0x58e03187c88043 0x5c62e0877d0c29) (w 0x5e6112835d0ed5 0x1b2c2a684c900c1 0x7fc1fd87310a82 0x522030c5430d76)))) (q (q (q (w 0xa643734149815e 0x8e41198419031e 0x10da0c1c79d0f22 0x20b20c2c1b70fe2) (w 0x21f41b5836d061a 0x13bc14c86d2830f 0x13642a186bb000e 0x5220cec3f10a96)) (q (w 0x8bc2d141498176 0x6e031801a8343 0x41a09dc0630275 0x1e3c0c141078f62) (w 0xfd4368877c8307 0x26419484ee835b 0x13e414583fb013a 0xbec20a4099894a))) (q (q (w 0x40432b41cd87fa 0x1df4371885083af 0x7be10586cc83db 0x81e08080090cb1) (w 0x1f9200ac29b0029 0x180a106c2a9054e 0xe6a10bc6130012 0x9da115c193032e)) (q (w 0x4ca00fc279003e 0x8be23684730a32 0x176211dc0030d49 0x1a9433881e1026e) (w 0x7c42b185d8826f 0x1aa43528137117e 0x198411d8670826f 0x6240714137826e))))) (q (q (q (q (w 0x18b408e40dd81ba 0x239c1a383410516 0x62600c8754823b 0x7dc10f823507fd) (w 0x8d613682ec83c3 0xb3a11dc2030e15 0x90610181a50986 0x130426386db0265)) (q (w 0xd04168844c8267 0x189c1fd82728487 0xdba07dc61b01f6 0x1892127c2c70642) (w 0x60c1b740fb81f6 0x6340c8839a8307 0x1504293822b0df6 0x3ec314418d87f2))) (q (q (w 0xfc43ad886881f7 0xda414c84108323 0x3241794251863a 0xdb40bb857884af) (w 0x1e5c30b871710fa 0x1b2c36d885100ee 0x15342a0854b0992 0x1f1a03bc2250df6)) (q (w 0x1f14326425b815e 0x9b600481d684d3 0x22f2032c0650e91 0x82e1058035806a) (w 0x19cc139c0030cc5 0x13402581d88507 0x19a400186588097 0x22f40bf81ca809b)))) (q (q (q (w 0x4dc2ce428d8412 0x26e43e809a851f 0x1992148c2070cd1 0x9b4333415382a6) (w 0xa4e04988ca84db 0xa560e380831109 0x172214bc3e70e61 0x1b2c0b0429983da)) (q (w 0xa86150816682c3 0x1afa152c1f50309 0xaca154c3fd0682 0xa5c0e342b78406) (w 0xae60f685ce852f 0x1af206ec0dd0239 0xafe1d786b50d76 0x172a056c1af0159))) (q (q (w 0x33415f42c98202 0x33635d83af0222 0x1e32088c4a5047d 0x1da11fc3a10aae) (w 0xc10b407786a2 0x46e130811a842f 0x90a05ec0bd01f5 0xd1c1314243861a)) (q (w 0xbcc42c88d284c7 0x1e4c1ef42bf833a 0x1e3414a42cb879a 0xfec39181f90366) (w 0x1e40f780f6852b 0xd4c17481b50106 0x68421b847706ba 0xb2c14a849d0942)))))) (q (q (q (q (q (w 0xfec39182bf04e2 0x112c2a5882900aa 0x1ae42a186bb0a9a 0xad42a485370d96) (w 0x196a03cc3f70a82 0x1dca07bc69d0012 0x5d40ac417f82fe 0x7ec0c082390e62)) (q (w 0x54161827a82b3 0x5d60e980fa802b 0x3ea0c0c1d101f5 0x75407d40bb8176) (w 0x2a605480fa8343 0x3ea057c0af01f5 0x76c07d40bf817e 0x74e0ee80fa83a3))) (q (q (w 0x3ea09cc13901f5 0x73c07d41d5842a 0x5ce0b980fa839f 0x3ea0edc7e701f5) (w 0x215c07d41dd8daa 0x85644d80fa83df 0x3ea0dfc1bf01f5 0x4fc07d416b82d6)) (q (w 0x8e645f80fa827f 0x3ea0a4c14901f5 0x4dc07d40398072 0x2e00580fa826f) (w 0x3ea138c28f01f5 0x48c0e540fb84b6 0x89c11480988247 0x2661ab835f0432)))) (q (q (q (w 0x17220a6c0090299 0xbd401b42198592 0x89e0fb82b6806f 0x131435c846f0549) (w 0x9bc45742298982 0x12ac26f82290466 0x96e18f830f0692 0x1fc421b86eb02f9)) (q (w 0x6dc10f88af093a 0x8bc119826f04ba 0x96e1a4825b0266 0x1464297887d0fbd) (w 0x11b4239822f0d96 0x5f2117c25d04de 0x8bc353417d8102 0x191c34c8229030a))) (q (q (w 0x1aec14b422982fa 0x7fc2b1422f895a 0x18140de867284df 0x6f60f8866f037e) (w 0x172a13dc07707e9 0x158c33941bd837a 0x6f62e581bd0cde 0x172a083c251020d)) (q (w 0x7aa03bc3f900ee 0x1b2c0b841eb8242 0x181410b83f30a82 0x12444341718c22) (w 0xb2c43983368093 0x15043658527078a 0x212a10bc5490a6e 0xf1441b425187ce))))) (q (q (q (q (w 0xa5e2998704851f 0x203c46f822310f5 0x1b2c1e2889f0742 0x150c35d87210a82) (w 0xd6415742a587f6 0x1b2c35c820d079e 0x149c365815c841b 0xf142ca415d878a)) (q (w 0x5c210dc21b1032 0x86c2cf41bf837e 0x61c08481028437 0x61e08086728207) (w 0x13240c142af8cc6 0x1b6c2a186bb0a9a 0x4e40b841838a96 0x2a605481748273))) (q (q (w 0xda034c06902e1 0x78c3e94037816a 0x1060208432816b 0xaba00bc029002d) (w 0x23409d42b78012 0x16c03c408d895e 0x4ee080815480f3 0x4fa07bc10101ed)) (q (w 0x7fc117413f83fe 0x8be18682a882ab 0x83204ac3fb0129 0xed40e0420d84ce) (w 0x1b603681708383 0x5c2035c06b02e1 0x77c0b8406780ce 0x7460e8817083bf)))) (q (q (q (w 0x5c20a7c14f02e1 0x5940b8415182a2 0x5c6186863482cb 0x6c211cc1d30471) (w 0x7340c142a983fe 0xdbc15385430d76 0x7620c1c54b0db6 0x1920ccc14f0332)) (q (w 0x1d1a032c5690a5a 0x4aa02fc57b00be 0x984278849110b6 0x4ae26b81fd00c6) (w 0x15ec02f88390e19 0x3600680b280bf 0x137c26982bb0049 0x16c02a80e50882))) (q (q (w 0x1a9c2a285d6804b 0x54402581650336 0x3b406b80128097 0x154414a407b80f6) (w 0x35e0fc80010126 0x54175806300f1 0x13642a186bb033a 0xd4c05083fb0a96)) (q (w 0x150c35d854d0992 0x17142e985830d96 0x150415a814d0bb2 0x35c373407987ea) (w 0x2861fd87231022 0x112c05083b50e61 0xfec15a86b90a9a 0x1b2c04b85430d76))))))))) (q (q (q (q (q (q (q (q (w 0x1f2a050c3f50a82 0x24c0e583d3005a 0x39421b81ff0e62 0x32c3d98723093a) (w 0x25c0fa80a1049a 0x17141fd80790fca 0x5342c185d90ba6 0x150c35d854d0896)) (q (w 0xfd42a086cb0d72 0x163204bc1ad00f3 0x17b4050c59d0012 0x1e60018079012e) (w 0xa442e881ad0d29 0x32e15283f6812f 0xd740a685d90ba6 0x1e406c80050166))) (q (q (w 0xa40984079812e 0x203c3358098812f 0x1aec1e288a90742 0xfcc2a086cb0a86) (w 0x7ec2cc409987f6 0xcec12c82e68167 0x1ee451807a81af 0x5d2098c1610a81)) (q (w 0x4c41fa414d8272 0x19f4098c1530cfe 0x5860fc816882a7 0x644355810b0ab5) (w 0x42e1fa85410d72 0x5d20a9c1530d01 0x1c2a0b4c1390de2 0x1dea09fc1d3027e)))) (q (q (q (w 0xe020d6c22307a2 0x4a096c3bd025a 0x592035c06900d6 0x3fa033c15100ce) (w 0x199207fc0b7087a 0x16c05b41cd82a6 0x14fc2f287b50356 0x3943d441ab8ab6)) (q (w 0x20c04980b7093a 0x6ac10e822102b2 0x1aec2a6844b0992 0x27205bc3f30a86) (w 0xfa41688731100e 0x1aec085821d07ca 0x149c130822b0a86 0x217204ec3f10a82))) (q (q (w 0xfa40a5873107aa 0x1324085809d07ca 0x149c2a186bb0a9a 0x1da204ec3f10a82) (w 0xebc04b410b8286 0xacc47a84e102c2 0x4740ac81a3090a 0x153422584c90a7e)) (q (w 0x152c36d85430d76 0x156a04bc1ff07ea 0x40a05bc1ff016e 0x2b4479410382da) (w 0x89c48081970326 0x47406e8203090a 0x13240d782370a7e 0x1b6c2a6849708e6))))) (q (q (q (q (w 0xfe42a485370a96 0x1534264823a815b 0x5640c7810281bb 0x40e2ad821d0a7e) (w 0x3fa08ec1a50fd1 0x13240a387b50186 0x16c1fc854d0896 0x11cc3da80e3018e)) (q (w 0x60a02dc3f90a9a 0x1b6c10287e10642 0x13c0b240c38a96 0x69c257404f8336) (w 0xfe42a681af00c6 0x38e0618580818f 0x89a07fc46109a5 0x1f5429f82370442))) (q (q (w 0x1f0c084828b0956 0x5b42a684c902e2 0x4261fb854b0db6 0x5ec0c985f30c75) (w 0x22cc11b890103c6 0x12bc0d7870b0e82 0x14c14f82a08287 0x2c616380b080a7)) (q (w 0x3ce079804900c9 0xa4a091c2090245 0x6e20a3c25f04ca 0x63c079402d805a) (w 0x143436d84030766 0x1b640688047107a 0x5ca023c3c506da 0x440b540d18022)))) (q (q (q (w 0x4600880f081e7 0x47a055c0ab00d5 0x9841e285270216 0xf9427486ac81e3) (w 0xd24133829700ca 0x42e0f685d680cb 0x1a9c006c00d0d25 0x70c209411f8cde)) (q (w 0x1a4a0b5c3fb0ef2 0x5ce33781719182 0x1dca035c0d500d5 0x6bc1e2829d01f2) (w 0x454036807a81ab 0x7d4396843c80db 0x132423986b902ce 0x8f41b685190a1a))) (q (q (w 0xdaa07cc2c70692 0x1bc2f3409b8136 0x4560ff829880df 0x5120bdc3670555) (w 0xa6c021414582ee 0x10e150834d09a2 0x43407c87f902ce 0x15342648827058e)) (q (w 0x47c1fa854b09b2 0xfd42a48537059a 0x9e207cc697023e 0x1fe20bbc26500aa) (w 0x13241e2810d00a6 0xfc42a485370a9a 0x15042938465023e 0xfc42a48537059a)))))) (q (q (q (q (q (w 0xadc3394053823e 0x7020c1c11f0d52 0xab40a388f509a6 0x1114077818f02de) (w 0x209404b80b7108a 0x60c0ff81590872 0x5dc08687f905f6 0xb34029864f058e)) (q (w 0x112c35d84d90a6e 0x150c2a585490992 0x47c07c83f10a9a 0x39409e87a880a7) (w 0x68c0498083093a 0x1dfc02d80b303e6 0x153426482250ac6 0x173402dc11f07e2))) (q (q (w 0x14c34086330cf2 0xdbc1a4804280a7 0x47c16387f902ce 0x1413d85828087) (w 0x14c2cf85910b2e 0x47c0638053823e 0x132426c8042812f 0x1b6c39f85970a9a)) (q (w 0x167c08f83f70a96 0x2c404b80530b22 0xfdc2a485370b3e 0x25c08f80530b22) (w 0x14e14886948087 0x25e2dd80090b59 0x19cc317805b0b95 0x5fc0e5405b8cd6)))) (q (q (q (w 0x1241cb40338066 0x51401940b1872a 0x49c21b4033878a 0x1e435440b78912) (w 0x31e08f805b040e 0x3be14180090d51 0x24405a80d5110d 0x5041f583e30946)) (q (w 0xad411880330ed2 0x31c07783c50112 0x153422580f70276 0x14dc2a086cb0a4e) (w 0x47c02d83f10a92 0x3941e987ca8067 0xb4194828710ee 0x25426784d5093a))) (q (q (w 0x1b2c2a684c9010a 0x94c0ff80030a82 0x47c1f885430d76 0x1a5c1da83af076e) (w 0x72c1d781b50046 0x7fc0aa82a9038e 0x112c0b0854306ca 0x8e08f83f10a9a)) (q (w 0x1a843c7820b0651 0x47c1d182810512 0x1d040c9814a805b 0x13ec016849d033e) (w 0x188c06f80c5016e 0x8c39f80630246 0x125c23984c906ca 0x58400185430d76))))) (q (q (q (q (w 0x47c1f8854d0896 0x37c1f4801a8047 0xdd4064864f0322 0x1aaa016c6b9023e) (w 0xfb4403823110ce 0x71c1da81bb07d6 0x150c0ff81550552 0x98429386b90896)) (q (w 0x15042a68473005a 0xcc011811f07e2 0x8e02d804306ca 0x47c02d807901dd) (w 0x137c2fa8276805b 0x47c00180150222 0xce108811e802b 0x1ba03cc079023d))) (q (q (w 0x1e434b406f8d76 0x9400a407980b6 0xad404488d5033a 0x1ae42a186bb07f6) (w 0x174001854b09b2 0xfc42a0852704c2 0x6c00a4025823e 0x64400c835b07d2)) (q (w 0x150c35d80c904ae 0x1742a584d90d72 0xfc42a0852704c2 0x1ae42ed810f023e) (w 0x47c1f880250a82 0x1bc00e888c802b 0xdcc1d781e70496 0x17400186bb0d6a)))) (q (q (q (w 0x7a00dc11f04c2 0x6c00a401d85de 0x20c016803300f2 0xd940118093011e) (w 0x149c35c85430086 0x47c02d83f10a82 0x6e06d801c802b 0x1c1c373822b1031)) (q (w 0x83446a819d051a 0x58413085270d72 0x542ca401d823e 0x9600a858e8047) (w 0x140ff809d0b05 0x47c01180030142 0x7a00ac015004a 0x120c21884cf00aa))) (q (q (w 0x1efc373402388fa 0xfec467830d004b 0x22bc224816a805b 0x6b400e84ab005a) (w 0x8340ce88d50eb2 0x112c264800304c2 0x1ae42a186bb0a9a 0x47c1fb85410d96)) (q (w 0x1c0bd401d83fe 0x9843ae81910fee 0xfdc2a584d90006 0x5ec4624007823e) (w 0x9840d881c7005b 0x1ae42a6844b0006 0xfdc2a584d90a82 0xb40824033823e))))))) (q (q (q (q (q (q (w 0xc1308017110a 0x1ae42a6844b0a86 0xfdc2a584d90a82 0x1c0198073023e) (w 0x9fc13a4043800a 0x19aa02ac2c1063a 0x9ec10c405b81ee 0x1aec128884880bb)) (q (w 0x172c137811e80df 0x33403f815480f3 0x47c3fa81ff075e 0x182041c01505ea) (w 0x2ac07640618e56 0x15da042c01501d2 0xbd40ef806d00e2 0x14c0ff8153009a))) (q (q (w 0x13600a811f0cd2 0x5406c800500ed 0x5c0e340718cd6 0x5e00a80d9038a) (w 0x212030c06107e9 0x1ae00a807b00d6 0x91c442805104ed 0x140e382e3010e)) (q (w 0x1742028c01501b2 0x112c35d86db0206 0x15342a1854b0992 0x14347804d07ea) (w 0x7fc08f801501b2 0x1ee1308188809b 0x1e8400b81b3110d 0x217c3bb819500f6)))) (q (q (q (w 0x1ae435d854d0896 0xdcc09685410a4e 0x47c1fa85430d6a 0x1406181ff05aa) (w 0x47c1fa801501b2 0x7c07f80a280f7 0x7e0398001007e 0x10c00b802d00dd)) (q (w 0x1c02a8033003e 0x5406c800504c2 0x150c35d854d0896 0x152c26c85410d72) (w 0xb5403d811f07ea 0x36400280c303fe 0xa1408f83f5002a 0x241fa85430d76))) (q (q (w 0x272003c04d023e 0x7fc00a80d9000a 0x7a40284017823e 0x5c2d0856d02de) (w 0x44c0ac8233031a 0x20c0ef806d00d6 0x5417a81ff04c2 0x13642a6844b0992)) (q (w 0x150c35d82850a96 0x73408f800907e6 0x9a003c04d000e 0x46c43e81bb04c6) (w 0x142ec834b0492 0x2402d801501b2 0x1b6c2a086b904c2 0x5e08f83f70a96))))) (q (q (q (q (w 0x15f408981570b75 0x73417a806d00d6 0x1c02981df002e 0x19cc08f8009002a) (w 0x77c2ae811e800f 0x6a400e4017802a 0x7b429f85d30ada 0x47c03680d9000a)) (q (w 0x540ef82f503fe 0x1c0268017039a 0x1c16d85d8802f 0x5c1f9854100a6) (w 0x1a00bc11f0012 0x7608f801700e2 0xbd4036828f0ae5 0x152429b801d0cca))) (q (q (w 0x540ef800707e6 0x1e08f80170cd2 0x45200bc11f04e6 0x5c003811f0006) (w 0x364002805c803b 0x150416d8218803f 0x74029801707ea 0x19ca00bc11f000e)) (q (w 0x7608f801700c2 0x5c335801f0ce5 0x7e08f8015000e 0x68c10b81190ea5) (w 0x2cc361804907ca 0x894067815d01ce 0x36400282190ae2 0x1534264866b0ca6)))) (q (q (q (w 0x152429b85430a56 0x7400f83c511be 0x15043658669002a 0x1c00b867307ea) (w 0x242ec4007823e 0x1a00bc11f0b96 0x760ff811f1066 0x16dc1d6863d083d)) (q (w 0x1534264833d058e 0x19c41fc85490a6e 0x25c0e6811f000e 0x1c12a811f0ca6) (w 0xbd4418401f823e 0x7c3298671002a 0x7c2b785ac803f 0x7e08f8007035e))) (q (q (w 0x47c0d7877f055d 0x86400f82d5000e 0x42200fc01f05aa 0x1c00a80d9000a) (w 0x7c2e5866b023e 0xdc2d64027839a 0x7a013c015004e 0x47c013828300f2)) (q (w 0x7c2b7811e803f 0x5a00fc007035e 0x1b6c0e682c70e9e 0x47c00f83f30a96) (w 0x47c00a8097006e 0x9540034015803a 0x198a00ac015023e 0x7c00180150c02)))))) (q (q (q (q (q (w 0x1e00381af023e 0x1c09b80090379 0x1c05d8168802b 0x19bc0b886a6802f) (w 0x73419981dc803b 0x4dc00a8007003a 0x5443fe4015800e 0x1fc07d82330f6a)) (q (w 0x7440df814d03e2 0x16741fc854d0992 0x6a00ec007002a 0x12bc13080e10056) (w 0x1534239806303fa 0x6e1fc854b09b2 0xddc3388053003a 0x192c00a859d05aa))) (q (q (w 0x2400a858e803b 0x7940e4401f803a 0x156c3fe87b4804f 0x34403f814f005b) (w 0x7440df814d03e2 0x7e003801d003e 0x7540d0812102b5 0x50a019c007017a)) (q (w 0x204264849700ae 0x18bc1fc84af0a9a 0x14c01985ad035e 0x7c2c7805b035e) (w 0x5600e8009002a 0x54006c00d0cdd 0x6f200ac0150d4e 0x2bc0ba401d800e)))) (q (q (q (w 0x1c134401f800e 0x7640a881488067 0x540e8814d0436 0x914209403f800e) (w 0x641f487f70562 0x9840c8803d0e8a 0x16540f881490eba 0x7440df814d0182)) (q (w 0x1ae42938017007e 0x542a185410d76 0xfd4003801d000a 0x132416a813e802f) (w 0x5400383f50a9a 0xa2c113870a8033 0xa8c0b6818d0486 0x2f406b802f108e))) (q (q (w 0x152c36d854d0992 0x9842cb801507ea 0x1400b80190b2a 0x6417c80e3000e) (w 0xfd400b8005039a 0x3a00cc015003a 0x7c40ee83090eb2 0x1c16a800b0472)) (q (w 0x23540ce8024805f 0x1ae42a684c9041a 0x9840c683f50a82 0x165c002811d0b3e) (w 0x5400c802f0b2a 0x172a00bc01d002e 0x93c339862f0132 0x1b6c16a86690b5a))))) (q (q (q (q (w 0x53405e83f50a96 0x66003801503a2 0x7442d980f10b79 0x13c2f24025800e) (w 0x153426481d10e22 0x94017c00707ea 0x53405e807f0032 0x540a883f50a82)) (q (w 0x74401c801f0026 0x1d200cc0070272 0x34c0b184b70726 0x401580290f8a) (w 0x116c3768489014a 0x1efc3d4849d00e6 0x19ac257811d04ba 0x1b2c2a684970992))) (q (q (w 0x1c03183f90a82 0x3f400a82d50003 0x9600b86730032 0x9f2000c0010b79) (w 0x191402282650046 0x81404681b70ba2 0x12bc07080730002 0x11cc39f80630cd6)) (q (w 0x152c26c854d092e 0xddc012800707ee 0x5c00c801505aa 0x83c00d85d08003) (w 0x1cfc1f9854d08e6 0x6416a83770002 0x42c00a4001802e 0x19bc353823903e2)))) (q (q (q (w 0x5e00380010b36 0x17c025801100cd 0x19bc0f8850504c2 0x7440df801f0072) (w 0x5c00086930272 0x43374011800e 0x2f40f581a08033 0x1c2c41a81f10b72)) (q (w 0xddc0d7812b098a 0x18c323801505aa 0x400c86930022 0x5d2000c007002e) (w 0x1c0c04011800e 0x5e00381a0802b 0x2ba00cc0070179 0x1c05f401b800e))) (q (q (w 0x8e00381ce803f 0x76a012c00701a1 0x1c0f74029800e 0xe600382148057) (w 0x2a01ec00701e5 0x1c138400b800e 0x10e00381d2807f 0x742022c0070271)) (q (w 0x1c0544049800e 0x13600381be8097 0x4fa027c0070299 0x1c0564051800e) (w 0x1560908016800f 0x11401c804b0025 0x6640b2404b8092 0xe4025813500d2)))))))) (q (q (q (q (q (q (w 0x53c02480450002 0xe4016858c8073 0x7c4012814f0cbe 0x124027807f009a) (w 0x32c33140258002 0x194c315865b0cbe 0x401286610cb2 0x94080801c804b)) (q (w 0x860008020804b 0x40bc81010ec5 0x9601281af003a 0x8601280210039) (w 0x27a000c0010b92 0x600e80010042 0x4e00d801f0025 0x19bc33580770cc9))) (q (q (w 0x4341401b8c5e 0x26c0c284de803b 0xd0a00fc87d0202 0xd240d2820104b6) (w 0x88c10f849c8043 0xb620187da804b 0x11bc36d8617003d 0x131426381330d96)) (q (w 0xb424e825d0982 0x94010834902fa 0x191c1a482290042 0x9b4345401f8d32) (w 0x14a010c0010d12 0x12435280258172 0xf40c58026805b 0x14bc1b584ab0612)))) (q (q (q (w 0x19416284c10a1a 0x1241a4804701d6 0x191c34c85b90d26 0xd2401680090056) (w 0x9e00d8021085e 0xb601f800902e1 0xe61a487f90d49 0x24015801f0b71)) (q (w 0x10bc013802d0072 0x124012401f8036 0x40400f865f0c72 0x2e200fc01b0692) (w 0xd24344801d0052 0x494083401d8002 0x1aec36586db0f1a 0x150c2a0854b111e))) (q (q (w 0xfec1a4802587f2 0x5cc002c3af000a 0x7600f801b003a 0x9e000815f0d11) (w 0x10241a488150049 0x9600083af07f6 0x540f8823f0d25 0x84c02485b90032)) (q (w 0xd2400e8027004a 0x5600f83fb0036 0x164c1f886f700a1 0x1a4a00ec0010d12) (w 0xd2400e812f000a 0x1c344400585aa 0x1e00086370d0a 0x1b9c1e582bd01e9))))) (q (q (q (q (w 0x1b04117824103c2 0x1cec3238699035e 0x1400383af004a 0xfec00d8349002a) (w 0x1fcc32f4005803e 0x5600081d6800f 0x541d78025000d 0x6c1a4801f000a)) (q (w 0x1e00d8131000b 0x19f200ac0c50f11 0xae2002c005000e 0x1401b85b1040a) (w 0x1792002c0010b26 0x5421b803300b2 0x1fc424b849d0c76 0x1e1f9854d08e6))) (q (q (w 0x29c01d88df0161 0x150c35a83c506e6 0x14dc2a086cb0a4e 0x19a400ac3f30a92) (w 0x19bc1f9854d0992 0x6e000866b0cce 0x6c0d786510cdd 0x237c08b826a8037)) (q (w 0x29c00a81e7053a 0x150426485270d96 0x3dc09d83f30a9a 0x14c00d83c50042) (w 0xc0028656802b 0x57c00080150036 0xf82002c0010036 0x4a4357822d046a)))) (q (q (q (w 0x1e641c087ad07d2 0xebc1fd808b0062 0x8a00ec01b002a 0x1b2c29b801d0242) (w 0x15240f886b50d72 0xfcc01a85430a82 0x141d7807d103e 0x5a002c0150092)) (q (w 0x10c2c685810032 0x122402081210046 0x1e04152849d000e 0x8140fb825d0962) (w 0x125c35a853703e2 0x152406e853f0992 0xfcc0d7854d0a86 0x102400d8003000a))) (q (q (w 0x60068001002a 0x42cf40038ce6 0x14007800a800b 0x9cc00082d5000b) (w 0x1aa2003c0010006 0xe00180090002 0x4c2de8151005d 0x3c008807f0032)) (q (w 0xc00082d50092 0x1a9c0008283000e 0x1433140038002 0x7c402a40058002) (w 0x12bc29f843300fe 0x6bc353800300c6 0x61c00280030002 0x2)))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  intro h16 h27 h28 h32 h36 h44 h52 h56 h58 h59 h64 h79 h91 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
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
  have good : Claims4 f s2743594 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u32 Z1514 32),(R u57 Z3117 57),Z4021⟩,⟨Z460,(R u37 Z1876 37),Z3493,(R Z4140 u127 127)⟩,⟨(R Z692 u16 16),(R u37 Z2287 37),Z3749,(R Z692 u16 16)⟩,⟨(R u21 Z1085 21),(R (R Z2563 u52 52) u58 58),Z3918,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z37 1),(R u32 Z1561 32),(R Z3210 u122 122),Z4044⟩,⟨Z480,(R u101 Z1936 101),Z3524,(R Z4160 u127 127)⟩,⟨Z883,Z2345,Z3774,Z883⟩,⟨(R u32 Z1190 32),Z2700,(R Z3940 u79 79),(R u32 Z1190 32)⟩⟩,⟨⟨(R u1 Z91 1),(R u37 (R u1 Z1677 1) 37),Z3327,Z4092⟩,⟨Z512,(R u36 Z2022 36),Z3614,Z512⟩,⟨Z932,Z2383,Z3858,Z932⟩,⟨Z1296,(R Z2802 u120 120),(R Z3963 u79 79),Z1296⟩⟩,⟨⟨(R u36 Z160 36),(R u36 Z1773 36),Z3420,Z4122⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R (R Z2166 u105 105) u122 122),Z3666,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R (R Z1015 u28 28) u52 52),Z2404,Z3880,(R (R Z1015 u28 28) u52 52)⟩,⟨Z1434,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3991,Z1434⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),Z1518,Z3158,Z4026⟩,⟨Z466,(R u37 Z1885 37),Z3501,(R Z4145 u124 124)⟩,⟨Z736,Z2329,Z3756,Z736⟩,⟨(R u85 Z1109 85),(R (R Z2589 u113 113) u122 122),Z3926,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z43 1),Z1573,(R (R Z3233 u59 59) u64 64),(R Z4049 u127 127)⟩,⟨Z488,(R u37 Z1961 37),Z3559,(R Z4167 u127 127)⟩,⟨Z898,Z2351,Z3787,Z898⟩,⟨(R u32 Z1196 32),(R u37 (R u21 Z2720 21) 37),Z3948,(R u32 Z1196 32)⟩⟩,⟨⟨(R u1 Z104 1),(R u36 Z1723 36),Z3337,(R Z4098 u124 124)⟩,⟨Z519,(R u36 Z2029 36),Z3619,Z519⟩,⟨Z946,Z2388,Z3862,Z946⟩,⟨(R (R Z1312 u28 28) u58 58),(R u56 Z2813 56),(R Z3970 u79 79),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z175,Z1785,Z3428,(R (R Z4126 u107 107) u115 115)⟩,⟨Z614,Z2181,Z3708,Z614⟩,⟨(R u21 Z1046 21),(R (R Z2456 u44 44) u64 64),Z3885,(R u21 Z1046 21)⟩,⟨(R u21 Z1458 21),(R u57 Z2926 57),Z4000,(R u21 Z1458 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1533,(R (R Z3179 u58 58) u64 64),(R Z4031 u124 124)⟩,⟨Z472,(R u101 Z1898 101),Z3510,(R Z4149 u115 115)⟩,⟨Z814,Z2335,Z3760,Z814⟩,⟨(R u21 Z1133 21),Z2610,Z3931,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z65 65),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z3317,(R Z4084 u107 107)⟩,⟨Z496,(R u37 Z1972 37),Z3569,Z496⟩,⟨Z906,Z2362,Z3823,Z906⟩,⟨(R u56 (R u32 Z1202 32) 56),(R u56 Z2765 56),Z3953,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R u36 Z148 36),(R u36 Z1728 36),Z3357,(R Z4102 u127 127)⟩,⟨(R Z533 u27 27),(R u57 Z2076 57),Z3639,(R Z533 u27 27)⟩,⟨(R u91 Z970 91),Z2392,Z3868,(R u91 Z970 91)⟩,⟨(R (R Z1337 u89 89) u122 122),Z2824,(R (R Z3974 u79 79) u115 115),(R (R Z1337 u89 89) u122 122)⟩⟩,⟨⟨Z372,(R u36 Z1825 36),Z3437,(R Z4131 u107 107)⟩,⟨Z619,(R (R Z2194 u44 44) u59 59),Z3719,Z619⟩,⟨(R u85 Z1061 85),Z2483,Z3905,(R u85 Z1061 85)⟩,⟨Z1500,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4007,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1550 u96 96),(R (R Z3184 u58 58) u64 64),Z4039⟩,⟨Z476,(R u37 Z1908 37),Z3517,(R Z4156 u124 124)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2341,Z3764,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1157 85),(R (R Z2618 u52 52) u59 59),Z3935,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z70 65),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z3322,Z4088⟩,⟨Z500,(R u36 Z2016 36),Z3602,Z500⟩,⟨Z924,Z2372,Z3830,Z924⟩,⟨(R Z1256 u27 27),(R u56 Z2769 56),(R Z3958 u124 124),(R Z1256 u27 27)⟩⟩,⟨⟨Z155,Z1755,Z3412,(R Z4117 u115 115)⟩,⟨Z565,(R (R Z2138 u44 44) u58 58),Z3658,Z565⟩,⟨Z1001,Z2399,Z3874,Z1001⟩,⟨(R u91 (R Z1388 u89 89) 91),(R u56 Z2875 56),(R Z3979 u79 79),(R u91 (R Z1388 u89 89) 91)⟩⟩,⟨⟨Z429,(R (R (R u36 Z1843 36) u44 44) u52 52),Z3458,Z4135⟩,⟨(R Z644 u5 5),(R (R (R Z2274 u100 100) u107 107) u124 124),Z3742,(R Z644 u5 5)⟩,⟨(R u21 Z1080 21),Z2548,Z3913,(R u21 Z1080 21)⟩,⟨Z1507,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4014,Z1507⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u32 Z1515 32),(R u57 Z3118 57),Z4023⟩,⟨Z462,(R u37 Z1878 37),Z3495,(R Z4141 u115 115)⟩,⟨Z719,(R u37 Z2290 37),Z3752,Z719⟩,⟨(R u85 Z1104 85),(R (R Z2565 u52 52) u58 58),(R Z3919 u79 79),(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z38 1),(R u32 Z1562 32),Z3225,Z4045⟩,⟨Z481,Z1958,Z3525,(R Z4161 u127 127)⟩,⟨Z894,Z2346,Z3776,Z894⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u37 (R u21 Z2710 21) 37),Z3942,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u1 Z92 1),(R u37 (R u1 Z1678 1) 37),Z3328,Z4093⟩,⟨Z513,(R u56 (R u36 Z2023 36) 56),Z3615,Z513⟩,⟨Z936,Z2385,Z3859,Z936⟩,⟨Z1305,(R Z2803 u120 120),(R Z3964 u79 79),Z1305⟩⟩,⟨⟨(R u36 Z161 36),(R u36 Z1774 36),Z3424,(R Z4123 u127 127)⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R (R Z2167 u105 105) u122 122),Z3668,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨Z1029,Z2406,Z3881,Z1029⟩,⟨(R u21 Z1449 21),(R u57 Z2923 57),Z3996,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1519,Z3166,(R Z4027 u115 115)⟩,⟨Z469,(R u37 (R Z1888 u5 5) 37),Z3503,Z4146⟩,⟨Z743,Z2330,Z3757,Z743⟩,⟨Z1129,(R (R Z2591 u113 113) u122 122),Z3927,Z1129⟩⟩,⟨⟨(R u1 Z44 1),(R Z1579 u27 27),(R (R Z3234 u59 59) u64 64),Z4081⟩,⟨Z489,(R u37 Z1969 37),Z3560,Z489⟩,⟨Z899,Z2353,Z3789,Z899⟩,⟨(R u56 (R u32 Z1197 32) 56),(R u101 (R u85 Z2736 85) 101),Z3950,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u65 Z116 65),(R u36 Z1724 36),Z3339,Z4099⟩,⟨Z521,(R u56 (R u36 Z2030 36) 56),Z3620,Z521⟩,⟨(R Z957 u27 27),Z2389,Z3863,(R Z957 u27 27)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u56 Z2814 56),(R (R Z3971 u79 79) u107 107),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z181,Z1791,Z3430,(R Z4127 u107 107)⟩,⟨Z615,Z2188,Z3710,Z615⟩,⟨(R u21 Z1050 21),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3896,(R u21 Z1050 21)⟩,⟨Z1470,(R u57 Z2927 57),Z4002,Z1470⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1544,(R (R Z3180 u58 58) u64 64),Z4032⟩,⟨Z473,(R u101 (R Z1904 u69 69) 101),Z3512,(R (R Z4151 u115 115) u124 124)⟩,⟨Z816,Z2336,Z3761,Z816⟩,⟨(R u21 Z1140 21),Z2613,Z3932,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z67 65),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z3318,Z4085⟩,⟨Z497,(R u37 Z1974 37),Z3570,Z497⟩,⟨Z908,Z2367,Z3826,Z908⟩,⟨(R u57 Z1242 57),(R u56 Z2766 56),(R Z3954 u115 115),(R u57 Z1242 57)⟩⟩,⟨⟨Z149,Z1729,Z3388,(R Z4114 u107 107)⟩,⟨(R Z538 u27 27),(R u57 Z2080 57),Z3641,(R Z538 u27 27)⟩,⟨Z989,Z2394,Z3871,Z989⟩,⟨(R (R Z1338 u89 89) u122 122),(R u56 Z2862 56),(R Z3975 u79 79),(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨(R u1 Z408 1),(R u36 Z1831 36),Z3439,(R (R Z4132 u107 107) u127 127)⟩,⟨Z621,(R (R Z2195 u44 44) u59 59),Z3721,Z621⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2490 57),(R Z3908 u107 107),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u32 Z1501 32),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4008,(R u32 Z1501 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1553,(R (R Z3206 u122 122) u125 125),(R Z4040 u107 107)⟩,⟨Z477,(R u37 Z1910 37),Z3519,(R Z4157 u124 124)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2342,Z3765,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1182,(R (R Z2619 u52 52) u59 59),(R Z3937 u124 124),Z1182⟩⟩,⟨⟨(R u65 Z71 65),Z1659,Z3323,(R Z4089 u115 115)⟩,⟨Z501,(R u56 (R u36 Z2017 36) 56),Z3608,Z501⟩,⟨Z925,Z2373,Z3833,Z925⟩,⟨Z1288,Z2770,Z3959,Z1288⟩⟩,⟨⟨(R u36 Z156 36),(R Z1761 u100 100),Z3415,Z4118⟩,⟨Z567,(R (R Z2140 u44 44) u58 58),Z3661,Z567⟩,⟨(R (R Z1011 u28 28) u52 52),Z2400,Z3875,(R (R Z1011 u28 28) u52 52)⟩,⟨(R u91 Z1422 91),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R (R Z3980 u79 79) u127 127),(R u91 Z1422 91)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3467,Z4136⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z2278 37),Z3745,(R (R Z670 u69 69) u79 79)⟩,⟨(R u21 Z1081 21),Z2551,(R Z3915 u124 124),(R u21 Z1081 21)⟩,⟨(R u32 Z1511 32),(R u57 Z3106 57),(R Z4016 u127 127),(R u32 Z1511 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u32 Z1516 32),(R u57 Z3124 57),(R Z4024 u107 107)⟩,⟨Z463,(R u37 Z1879 37),Z3496,Z4142⟩,⟨Z720,Z2299,Z3753,Z720⟩,⟨(R u85 Z1107 85),(R (R Z2567 u52 52) u58 58),Z3921,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z39 1),(R u32 Z1563 32),Z3231,(R Z4047 u124 124)⟩,⟨Z484,(R u37 Z1959 37),Z3555,(R Z4165 u124 124)⟩,⟨Z896,Z2347,Z3780,Z896⟩,⟨(R u32 Z1193 32),(R u37 (R u21 Z2716 21) 37),Z3943,(R u32 Z1193 32)⟩⟩,⟨⟨(R u1 Z102 1),(R u101 (R u65 Z1692 65) 101),Z3331,Z4094⟩,⟨Z516,(R u56 Z2025 56),Z3616,Z516⟩,⟨Z942,Z2386,Z3860,Z942⟩,⟨(R (R Z1310 u28 28) u58 58),(R u56 Z2811 56),(R Z3967 u79 79),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z162,(R u36 Z1775 36),Z3425,(R Z4124 u107 107)⟩,⟨Z612,(R (R Z2168 u105 105) u122 122),Z3670,Z612⟩,⟨Z1036,Z2435,Z3882,Z1036⟩,⟨(R u21 Z1452 21),(R u57 Z2924 57),(R Z3997 u107 107),(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1520,Z3168,Z4028⟩,⟨Z470,(R u101 Z1890 101),Z3505,(R Z4147 u127 127)⟩,⟨(R Z745 u16 16),Z2332,Z3758,(R Z745 u16 16)⟩,⟨(R u21 Z1130 21),(R (R Z2592 u113 113) u122 122),Z3929,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z45 1),(R u32 Z1608 32),(R (R Z3236 u59 59) u64 64),Z4082⟩,⟨Z492,(R u37 Z1970 37),Z3564,Z492⟩,⟨Z901,Z2354,Z3791,Z901⟩,⟨(R u32 Z1199 32),Z2753,(R Z3951 u107 107),(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z117 65),(R u36 Z1726 36),Z3341,Z4100⟩,⟨Z525,(R u57 Z2067 57),Z3632,Z525⟩,⟨(R Z962 u27 27),Z2390,Z3864,(R Z962 u27 27)⟩,⟨Z1325,(R u56 Z2815 56),(R Z3972 u79 79),Z1325⟩⟩,⟨⟨Z184,(R u36 Z1819 36),Z3432,(R Z4128 u107 107)⟩,⟨Z616,(R (R Z2191 u44 44) u59 59),Z3713,Z616⟩,⟨(R u21 Z1057 21),(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z3897 u79 79),(R u21 Z1057 21)⟩,⟨(R u85 Z1475 85),(R u57 Z2928 57),(R Z4003 u115 115),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1545,(R (R Z3181 u58 58) u64 64),(R Z4033 u127 127)⟩,⟨Z474,(R u37 Z1906 37),Z3514,(R Z4152 u115 115)⟩,⟨Z821,Z2339,Z3762,Z821⟩,⟨(R u21 Z1142 21),(R (R Z2615 u52 52) u59 59),(R Z3933 u115 115),(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z68 65),(R (R u32 (R Z1630 u16 16) 32) u64 64),Z3319,Z4086⟩,⟨Z498,Z1983,Z3589,Z498⟩,⟨Z920,Z2368,Z3828,Z920⟩,⟨(R u57 Z1245 57),(R u56 Z2767 56),Z3955,(R u57 Z1245 57)⟩⟩,⟨⟨(R u36 Z150 36),Z1732,Z3390,Z4115⟩,⟨(R u91 Z541 91),Z2117,Z3649,(R u91 Z541 91)⟩,⟨Z990,Z2395,Z3872,Z990⟩,⟨(R (R Z1339 u89 89) u122 122),(R u56 Z2863 56),(R Z3976 u79 79),(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R u36 Z1839 36) u44 44) u52 52),Z3446,Z4133⟩,⟨Z622,Z2262,Z3722,Z622⟩,⟨(R u21 Z1077 21),Z2511,Z3910,(R u21 Z1077 21)⟩,⟨(R u32 Z1503 32),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z4011 u124 124),(R u32 Z1503 32)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1556 32),(R (R Z3207 u122 122) u125 125),Z4041⟩,⟨Z478,(R u37 Z1911 37),Z3521,Z4158⟩,⟨(R u21 (R u1 Z849 1) 21),Z2343,Z3769,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u32 Z1187 32),(R (R (R (R Z2694 u100 100) u115 115) u120 120) u124 124),Z3938,(R u32 Z1187 32)⟩⟩,⟨⟨Z88,(R u37 (R u1 Z1666 1) 37),Z3325,(R Z4090 u115 115)⟩,⟨Z504,(R u56 Z2019 56),Z3610,Z504⟩,⟨Z929,Z2374,Z3835,Z929⟩,⟨Z1293,Z2771,(R Z3960 u127 127),Z1293⟩⟩,⟨⟨(R u36 Z157 36),(R u36 Z1770 36),Z3417,Z4119⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R (R Z2141 u44 44) u58 58),Z3663,(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R (R Z1013 u28 28) u52 52),Z2401,Z3876,(R (R Z1013 u28 28) u52 52)⟩,⟨(R u91 Z1423 91),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3982,(R u91 Z1423 91)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R u37 Z1873 37),Z3488,(R Z4138 u124 124)⟩,⟨Z671,(R u37 Z2284 37),Z3746,Z671⟩,⟨(R u21 Z1082 21),Z2560,Z3916,(R u21 Z1082 21)⟩,⟨(R u32 Z1512 32),(R u57 Z3111 57),Z4017,(R u32 Z1512 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1517,Z3129,Z4025⟩,⟨Z465,(R u37 Z1882 37),Z3500,Z4143⟩,⟨Z723,(R u101 Z2311 101),Z3754,Z723⟩,⟨(R u85 Z1108 85),(R (R Z2588 u113 113) u122 122),Z3922,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z42 1),Z1569,(R (R Z3232 u59 59) u64 64),Z4048⟩,⟨Z486,(R u37 Z1960 37),Z3557,(R (R Z4166 u124 124) u127 127)⟩,⟨Z897,Z2348,Z3784,Z897⟩,⟨(R u56 Z1195 56),(R u37 (R u21 Z2719 21) 37),Z3944,(R u56 Z1195 56)⟩⟩,⟨⟨(R u1 Z103 1),Z1712,Z3333,(R Z4097 u124 124)⟩,⟨Z517,(R u56 (R u36 Z2028 36) 56),Z3618,Z517⟩,⟨Z943,Z2387,Z3861,Z943⟩,⟨(R (R Z1311 u28 28) u58 58),(R u56 Z2812 56),(R Z3968 u79 79),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z173,Z1782,Z3427,(R Z4125 u107 107)⟩,⟨Z613,(R Z2169 u122 122),Z3680,Z613⟩,⟨(R u21 Z1044 21),Z2437,Z3883,(R u21 Z1044 21)⟩,⟨(R u21 Z1455 21),(R u57 Z2925 57),(R Z3998 u107 107),(R u21 Z1455 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1525,Z3178,Z4029⟩,⟨Z471,(R u101 Z1894 101),Z3506,(R Z4148 u115 115)⟩,⟨(R Z748 u16 16),Z2333,Z3759,(R Z748 u16 16)⟩,⟨(R u21 Z1131 21),Z2607,(R Z3930 u107 107),(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z64 65),(R u32 (R (R Z1627 u16 16) u28 28) 32),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R Z4083 u107 107)⟩,⟨Z495,(R u37 Z1971 37),Z3566,Z495⟩,⟨Z904,Z2361,Z3816,Z904⟩,⟨(R u56 (R u32 Z1200 32) 56),(R u56 Z2764 56),Z3952,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨Z141,(R u36 Z1727 36),Z3352,(R Z4101 u127 127)⟩,⟨Z530,(R u57 Z2070 57),Z3635,Z530⟩,⟨(R u91 Z967 91),Z2391,Z3866,(R u91 Z967 91)⟩,⟨(R (R Z1336 u89 89) u122 122),Z2823,(R Z3973 u79 79),(R (R Z1336 u89 89) u122 122)⟩⟩,⟨⟨(R Z323 u5 5),(R u36 Z1822 36),Z3434,(R (R Z4130 u107 107) u124 124)⟩,⟨Z617,(R (R Z2193 u44 44) u59 59),Z3716,Z617⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3899,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u85 Z1481 85),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4004 u115 115),(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1548 u96 96),(R Z3183 u58 58),Z4037⟩,⟨Z475,(R u37 Z1907 37),Z3515,(R (R Z4153 u115 115) u127 127)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2340,Z3763,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1144 21),(R (R Z2616 u52 52) u59 59),Z3934,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z69 65),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z3321,Z4087⟩,⟨Z499,Z2011,Z3601,Z499⟩,⟨Z923,Z2371,Z3829,Z923⟩,⟨(R u57 Z1254 57),(R u56 Z2768 56),Z3956,(R u57 Z1254 57)⟩⟩,⟨⟨(R u36 Z151 36),Z1737,Z3408,Z4116⟩,⟨(R u91 Z546 91),Z2135,Z3654,(R u91 Z546 91)⟩,⟨Z995,Z2398,Z3873,Z995⟩,⟨(R Z1340 u122 122),(R u56 Z2869 56),(R (R Z3978 u79 79) u124 124),(R Z1340 u122 122)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R u36 Z1842 36) u44 44) u52 52),Z3447,(R Z4134 u115 115)⟩,⟨(R Z642 u5 5),(R (R (R Z2270 u100 100) u107 107) u124 124),Z3733,(R Z642 u5 5)⟩,⟨(R u21 Z1078 21),Z2541,(R Z3911 u115 115),(R u21 Z1078 21)⟩,⟨(R u32 Z1504 32),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z4012 u124 124),(R u32 Z1504 32)⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1557 32),(R (R Z3209 u122 122) u125 125),(R Z4043 u115 115)⟩,⟨Z479,(R u37 Z1913 37),Z3522,Z4159⟩,⟨(R u85 (R u65 Z862 65) 85),Z2344,Z3773,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u56 Z1189 56),(R (R (R (R Z2698 u100 100) u115 115) u120 120) u124 124),(R Z3939 u127 127),(R u56 Z1189 56)⟩⟩,⟨⟨(R u1 Z90 1),(R u37 (R u1 Z1672 1) 37),Z3326,Z4091⟩,⟨Z505,Z2020,Z3613,Z505⟩,⟨Z930,Z2382,Z3854,Z930⟩,⟨Z1294,Z2778,(R Z3962 u79 79),Z1294⟩⟩,⟨⟨(R u36 Z159 36),(R u36 Z1771 36),Z3418,(R Z4121 u124 124)⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z2164 u105 105) u122 122),Z3665,(R (R Z589 u28 28) u44 44)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2402,Z3879,(R (R Z1014 u28 28) u52 52)⟩,⟨(R u91 Z1428 91),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3984,(R u91 Z1428 91)⟩⟩,⟨⟨Z459,(R u37 Z1875 37),Z3491,Z4139⟩,⟨Z690,(R u37 Z2285 37),Z3747,Z690⟩,⟨(R u21 Z1083 21),(R (R Z2562 u52 52) u58 58),(R Z3917 u127 127),(R u21 Z1083 21)⟩,⟨(R u32 Z1513 32),(R u57 Z3112 57),Z4020,(R u32 Z1513 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
