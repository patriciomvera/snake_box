import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2516781 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13423108168) (lf 57349) (lf 57349)) (lf 127005875314855) (lf 127007486189767) (lf 131407143297191)) (node (node (lf 4899282953) (lf 14362894422) (lf 4899282953) (lf 4899282953)) (lf 4228243495) (lf 15906611405) (lf 62129789829168)) (node (lf 3691175955) (lf 34638307680295) (lf 5839151123) (lf 3260675)) (node (lf 1318945) (lf 106115691405495) (lf 6510338127) (lf 3178845))) (node (node (node (lf 1089541) (lf 17046986878) (lf 1089541) (lf 1089541)) (lf 128105521160357) (lf 43985364631620) (lf 893035)) (node (node (lf 95118293082253) (lf 123159664394326) (lf 95118293082253) (lf 95118293082253)) (lf 26941189333009) (lf 16040730831) (lf 9445818463007429755056)) (node (lf 100065692762246) (lf 1531963) (lf 51682885550102) (lf 3178789)) (node (lf 53330676293661) (lf 35738289045536) (lf 1008928926708973774) (lf 3342703))) (node (node (node (lf 1105927) (lf 1597492) (lf 1105927) (lf 1105927)) (lf 10994736881380318609442) (lf 8560262142083443769480) (lf 132507057627309)) (node (node (lf 44533509398537) (lf 16107044964) (lf 44533509398537) (lf 44533509398537)) (lf 91882494649641645491191848) (lf 62128917192781) (lf 7315628093)) (node (lf 120409073885339) (lf 35738221977629) (lf 6241869907) (lf 3244337)) (node (lf 1351843) (lf 7121298999747529801888) (lf 141302345490593) (lf 126453501706256))) (node (node (node (lf 11208417415) (lf 126456051843126) (lf 11208417415) (lf 11208417415)) (lf 7315234853) (lf 1925339) (lf 140203907735783)) (node (lf 10403111059) (lf 132504104607889) (lf 132505178579145) (lf 140754602934462)) (node (lf 8117288054694580748428) (lf 4362592315) (lf 12839366271999406604316) (lf 3227975)) (node (lf 94569074278532) (lf 112713432342661) (lf 59930162520101) (lf 126454307012636)))) (node (node (node (node (lf 286739) (lf 15033720928) (lf 286739) (lf 286739)) (lf 8486285992611741450374) (lf 127008023109831) (lf 127558852591782)) (node (node (lf 92918464454789) (lf 1597547) (lf 92918464454789) (lf 92918464454789)) (lf 12819243183) (lf 5436465223) (lf 132507192107241)) (node (lf 712727) (lf 30239925518358) (lf 14564237461) (lf 3178761)) (node (lf 6509830173) (lf 140200686117039) (lf 8523604059) (lf 3342685))) (node (node (node (lf 2483200005) (lf 13087604776) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034123428) (lf 114912455614661) (lf 1941739)) (node (node (lf 112711552835717) (lf 15772336214) (lf 112711552835717) (lf 112711552835717)) (lf 62125695688721) (lf 13893165199) (lf 811091)) (node (lf 2214780937) (lf 4228341811) (lf 122060287959238) (lf 3326245)) (node (lf 53330676293649) (lf 106115691389105) (lf 53332690051153) (lf 85771570872336))) (node (node (node (lf 4764803079) (lf 819252) (lf 4764803079) (lf 4764803079)) (lf 1925293) (lf 876621) (lf 69826572574823)) (node (node (lf 7674566190327676371080) (lf 131956831289446) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318524493969) (lf 62127843385361) (lf 67077457805372)) (node (lf 119859250946194) (lf 4362575901) (lf 14967087323) (lf 3309875)) (node (lf 55528357437477) (lf 9445602264933327044768) (lf 123709890896033) (lf 139647641436176))) (node (node (node (lf 1140924423) (lf 139650191573046) (lf 1140924423) (lf 1140924423)) (lf 11879686285) (lf 6241787981) (lf 140203907735727)) (node (lf 3556941843) (lf 3557187603) (lf 132505178579089) (lf 141304358904001)) (node (lf 8117414157133615890572) (lf 69823350956087) (lf 15101305037) (lf 3195211)) (node (lf 56628003282983) (lf 1630279) (lf 59380406698020) (lf 139648446742556)))) (node (node (node (node (lf 1335429) (lf 15436374118) (lf 1335429) (lf 1335429)) (lf 26940786663433) (lf 8486430125394151096454) (lf 132506789404841)) (node (node (lf 756683911430455428) (lf 117661166649416) (lf 756683911430455428) (lf 756683911430455428)) (lf 11745419407) (lf 6375989319) (lf 141303419314353)) (node (lf 5838659603) (lf 104465954168998) (lf 120960776175764) (lf 3244301)) (node (lf 4362346513) (lf 1144019321196298414) (lf 8523604047) (lf 3178861))) (node (node (node (lf 11074084997) (lf 11275108392) (lf 11074084997) (lf 11074084997)) (lf 8560118009301034107016) (lf 128106595147913) (lf 62129722662989)) (node (node (lf 113809185431687) (lf 126458870415456) (lf 113809185431687) (lf 113809185431687)) (lf 35737416605713) (lf 8781650092566125265038) (lf 1040507)) (node (lf 1476558856) (lf 104466222637210) (lf 122060220711062) (lf 3326247)) (node (lf 123708011454609) (lf 141300197744801) (lf 436900847076114464) (lf 9664102416))) (node (node (node (lf 4765048839) (lf 16107044916) (lf 4765048839) (lf 4765048839)) (lf 1532067) (lf 1695949) (lf 69826572574767)) (node (node (lf 7674638256168252833928) (lf 17046683755) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390276241) (lf 101553901350691461298487312) (lf 69826438225983)) (node (lf 51131384602653) (lf 4094009373) (lf 1810525) (lf 3350935)) (node (lf 55528894341157) (lf 1613893) (lf 8302034753247350751392) (lf 10469408796))) (node (node (node (lf 40134925950983) (lf 123158187999296) (lf 40134925950983) (lf 40134925950983)) (lf 15906218149) (lf 7315628109) (lf 9372026984762365821102)) (node (lf 3556941829) (lf 33538661834773) (lf 132506252353681) (lf 141304291786944)) (node (lf 6375858209) (lf 4228341815) (lf 1826911) (lf 3342667)) (node (lf 56628540203047) (lf 47833655336967) (lf 61029808365639) (lf 1335348)))) (node (node (node (node (lf 1597575) (lf 1925283) (lf 1597575) (lf 1597575)) (lf 26391030841352) (lf 44535120453701) (lf 131957033582760)) (node (node (lf 42333143965709) (lf 13422649416) (lf 42333143965709) (lf 42333143965709)) (lf 16040452239) (lf 7449731087) (lf 9445818464107210014896)) (node (lf 5838921751) (lf 106115288719529) (lf 52232641372183) (lf 3277077)) (node (lf 4362346525) (lf 35738221944865) (lf 140202833862871) (lf 3211631))) (node (node (node (lf 13221601413) (lf 131952670539816) (lf 13221601413) (lf 13221601413)) (lf 385059) (lf 8560262142083443769540) (lf 62129722466349)) (node (node (lf 26939175854089) (lf 139653010145376) (lf 26939175854089) (lf 26939175854089)) (lf 62126769446953) (lf 62128917192783) (lf 8523833403)) (node (lf 3959660571) (lf 33539064504349) (lf 15101272265) (lf 3309867)) (node (lf 303139) (lf 106115557105825) (lf 123710025212121) (lf 109960827043856))) (node (node (node (lf 13355786375) (lf 109963377180726) (lf 13355786375) (lf 13355786375)) (lf 3288703013) (lf 1695939) (lf 69826438094895)) (node (lf 3422724115) (lf 132503030833297) (lf 132506252353743) (lf 69826371108926)) (node (lf 88521223348365) (lf 105565801365676) (lf 6510321741) (lf 3293509)) (node (lf 95119098552453) (lf 55530505150469) (lf 9445746396616225063072) (lf 109961632350236))) (node (node (node (lf 40134925950981) (lf 15772155968) (lf 40134925950981) (lf 40134925950981)) (lf 1433647) (lf 15906513101) (lf 62129856946225)) (node (lf 10537312389) (lf 32988906012692) (lf 8855446076609906966672) (lf 3187075)) (node (lf 423355958903881742) (lf 69823216672815) (lf 53332690001999) (lf 3293521)) (node (lf 88859811120685952352403462) (lf 12027664488512367419398) (lf 60480052543526) (lf 12886237248))))) (node (node (node (node (node (lf 286725) (lf 14362001443) (lf 286725) (lf 286725)) (lf 127004935774343) (lf 127008023060679) (lf 130857454854342)) (node (node (lf 79791760605864921497911300) (lf 15033983072) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449468967) (lf 15906480269) (lf 508967238280806448)) (node (lf 5838659603) (lf 34638307581975) (lf 1522266157846519826) (lf 3293443)) (node (lf 270365) (lf 140200686117051) (lf 8523620447) (lf 3244381))) (node (node (node (lf 1409359877) (lf 11274715176) (lf 1409359877) (lf 1409359877)) (lf 128105521225897) (lf 40136872591368) (lf 909419)) (node (node (lf 112710479126669) (lf 14362116182) (lf 112710479126669) (lf 112710479126669)) (lf 62125695688745) (lf 14027448463) (lf 1007715)) (node (lf 117657878806662) (lf 4228358203) (lf 122610110881943) (lf 3195173)) (node (lf 4362346513) (lf 35738154827808) (lf 1144037465621479630) (lf 3252619))) (node (node (node (lf 1006706695) (lf 13422362676) (lf 1006706695) (lf 1006706695)) (lf 1433773) (lf 8560262142083443753096) (lf 131957302050988)) (node (node (lf 2951695233922430500872) (lf 17046683748) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 91882494582086001678942224) (lf 53331750395921) (lf 8188166236)) (node (lf 102265051635858) (lf 4362575925) (lf 8255152219) (lf 3309873)) (node (lf 1368227) (lf 9445602264933595545776) (lf 123709890961617) (lf 9664552976))) (node (node (node (lf 13355901063) (lf 12214689846) (lf 13355901063) (lf 13355901063)) (lf 7315365933) (lf 1053962173398220994) (lf 132507192058063)) (node (lf 84672462880915) (lf 8855234388183685070992) (lf 114912724066449) (lf 1153061708313116862)) (node (lf 8117414157133615939732) (lf 69823350956091) (lf 15101305051) (lf 3293511)) (node (lf 1368103) (lf 13490495621) (lf 55531981545509) (lf 10469859356)))) (node (node (node (node (lf 1161947396767268868) (lf 819235) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 1384489) (lf 118211393151111) (lf 1071984270166769830)) (node (node (lf 110510650499205) (lf 1925315) (lf 110510650499205) (lf 110510650499205)) (lf 11879702671) (lf 6376005711) (lf 141303419363537)) (node (lf 3691175943) (lf 34088551759894) (lf 1777813) (lf 3211529)) (node (lf 270353) (lf 140200551866551) (lf 69825364418639) (lf 3318163))) (node (node (node (lf 4630683653) (lf 109962437656616) (lf 4630683653) (lf 4630683653)) (lf 8560081976655523119240) (lf 119310502125765) (lf 1958123)) (node (node (lf 918828892453707908) (lf 131955757547606) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416605737) (lf 16040845519) (lf 811059)) (node (lf 2214764553) (lf 4501284810151336230938) (lf 999917878962077846) (lf 3211559)) (node (lf 106113677893777) (lf 106115691389089) (lf 53332690051105) (lf 9663963152))) (node (node (node (lf 4764852231) (lf 15435874356) (lf 4764852231) (lf 4764852231)) (lf 1433763) (lf 876623) (lf 62129856897103)) (node (node (lf 7674638247921714299016) (lf 139653412798566) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751783057) (lf 62128917192721) (lf 7248511036)) (node (lf 1286173) (lf 33538661785629) (lf 14832853147) (lf 3178813)) (node (lf 29139809902597) (lf 9445602263833815416992) (lf 141302345441489) (lf 10469269532))) (node (node (node (lf 40133315338247) (lf 13087801408) (lf 40133315338247) (lf 40133315338247)) (lf 15906250925) (lf 7315529805) (lf 140203773452495)) (node (lf 29139004465171) (lf 3959873587) (lf 132506252353737) (lf 141304358772929)) (node (lf 6375612443) (lf 4362592303) (lf 15101304989) (lf 3244363)) (node (lf 30239321546759) (lf 47834058006599) (lf 55531914428452) (lf 11274616867)))) (node (node (node (node (lf 1597573) (lf 876579) (lf 1597573) (lf 1597573)) (lf 26940786647049) (lf 8486466154191170060422) (lf 128108608430249)) (node (node (lf 900799099506311300) (lf 123158724870216) (lf 900799099506311300) (lf 900799099506311300)) (lf 16040452263) (lf 7449731143) (lf 132506789224625)) (node (lf 47832446984211) (lf 104465954168982) (lf 1761367) (lf 3162383)) (node (lf 6509830161) (lf 1581121) (lf 123710025195735) (lf 3244397))) (node (node (node (lf 13221568645) (lf 126455112319016) (lf 13221568645) (lf 13221568645)) (lf 385069) (lf 114912455598217) (lf 62129722662957)) (node (node (lf 95667176464518) (lf 15033262176) (lf 95667176464518) (lf 95667176464518)) (lf 62126769446957) (lf 1712209) (lf 1007707)) (node (lf 2147663880) (lf 1548349) (lf 15101272279) (lf 3162411)) (node (lf 105563922071696) (lf 106115557171377) (lf 53332622934048) (lf 100065222246416))) (node (node (node (lf 9597689991) (lf 17046683700) (lf 9597689991) (lf 9597689991)) (lf 1925307) (lf 1679555) (lf 62129856700463)) (node (node (lf 1204243) (lf 17047576702) (lf 1204243) (lf 1204243)) (lf 132503030833321) (lf 123709085573321) (lf 69827176546398)) (node (lf 51131384569877) (lf 95507501207548606221221916) (lf 6510321755) (lf 3178821)) (node (lf 55528894275589) (lf 55530505183301) (lf 9445746397716005191840) (lf 100066027552796))) (node (node (node (lf 1140924421) (lf 12885721152) (lf 1140924421) (lf 1140924421)) (lf 12684992653) (lf 3984911095072614285324) (lf 9372022478413690945710)) (node (lf 29139004465157) (lf 29140480991253) (lf 8855446076609906966728) (lf 141304291655872)) (node (lf 4228046863) (lf 69823216705591) (lf 53332690034775) (lf 3178833)) (node (lf 56628540137479) (lf 56629748359175) (lf 56631493189671) (lf 12214255651)))) (node (node (node (node (lf 1335443) (lf 16107044899) (lf 1335443) (lf 1335443)) (lf 26391030824968) (lf 40136939708425) (lf 128108541313192)) (node (node (lf 9887797121271134789636) (lf 15772221512) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8781505959783715618958) (lf 4058707078566841466894) (lf 8892402629997261095088)) (node (lf 47832446984199) (lf 12886417590) (lf 51682885648454) (lf 3326229)) (node (lf 6509830173) (lf 292768064666468384) (lf 140202833862863) (lf 3244399))) (node (node (node (lf 11074183301) (lf 139649252048936) (lf 11074183301) (lf 11074183301)) (lf 483375) (lf 7969930299079227113608) (lf 7315693645)) (node (node (lf 44531361898505) (lf 15435874404) (lf 44531361898505) (lf 44531361898505)) (lf 62125695639569) (lf 53331750412305) (lf 8255283293)) (node (lf 6107144219) (lf 4094124085) (lf 123159866687688) (lf 3326251)) (node (lf 319523) (lf 106115288670369) (lf 123710025212113) (lf 117657408552976))) (node (node (node (lf 10134610055) (lf 117659958689846) (lf 10134610055) (lf 10134610055)) (lf 4094042157) (lf 1794255) (lf 110620845065368920025317422)) (node (lf 5570207763) (lf 106114751733905) (lf 123709085573265) (lf 140203773386943)) (node (lf 121506840682637) (lf 103916332482716) (lf 53332555702301) (lf 3342661)) (node (lf 94569275629730) (lf 1459208065542299652) (lf 6913040483) (lf 117658213859356))) (node (node (node (lf 2751602697) (lf 131954281152576) (lf 2751602697) (lf 2751602697)) (lf 3288719399) (lf 14027432077) (lf 62129856716849)) (node (lf 85771907383428) (lf 29140413874196) (lf 8855446076609906933904) (lf 3195139)) (node (lf 423372451980984342) (lf 8523341879) (lf 69825498701911) (lf 3342673)) (node (lf 100617059377319) (lf 12027736546106405347334) (lf 56631426072614) (lf 1597475))))) (node (node (node (node (node (lf 155655) (lf 14362632278) (lf 155655) (lf 155655)) (lf 127005875298439) (lf 118210990497927) (lf 130857454854310)) (node (node (lf 92918464454791) (lf 1597540) (lf 92918464454791) (lf 92918464454791)) (lf 7449600047) (lf 8707854109071898083468) (lf 62129789599792)) (node (lf 188423) (lf 34088551858214) (lf 1810649) (lf 3326211)) (node (lf 2214830097) (lf 106115691372719) (lf 69825364451415) (lf 3277149))) (node (node (node (lf 2483101701) (lf 100066832859176) (lf 2483101701) (lf 2483101701)) (lf 128105521160329) (lf 43985364631560) (lf 876643)) (node (node (lf 95118293049477) (lf 126458199326806) (lf 95118293049477) (lf 95118293049477)) (lf 35737416622097) (lf 14966972615) (lf 1007699)) (node (lf 2214780949) (lf 4094124083) (lf 119311441649815) (lf 3227941)) (node (lf 6509830161) (lf 106115691421873) (lf 1144036915530088654) (lf 3187075))) (node (node (node (lf 1543577607) (lf 14362001460) (lf 1543577607) (lf 1543577607)) (lf 1417379) (lf 647245) (lf 130307833036972)) (node (node (lf 2951695242168969052168) (lf 15435915366) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 91882494649641645491191824) (lf 62128917192777) (lf 8188166204)) (node (lf 119857237680274) (lf 35738221912093) (lf 6376087635) (lf 3326257)) (node (lf 1351717) (lf 9445602264933595545760) (lf 141302345474265) (lf 15771762704))) (node (node (node (lf 13356032135) (lf 15772074038) (lf 13356032135) (lf 13356032135)) (lf 11879686309) (lf 1679437) (lf 132507192058031)) (node (lf 1220629) (lf 3691421747) (lf 132506252353741) (lf 140203706269886)) (node (lf 8117414157133615939724) (lf 35738356211759) (lf 123709890977949) (lf 3342663)) (node (lf 30239724216359) (lf 13758931077) (lf 59930162274341) (lf 15771861020)))) (node (node (node (node (lf 1106053) (lf 1335396) (lf 1106053) (lf 1106053)) (lf 26940786663461) (lf 127008023044231) (lf 130857387475110)) (node (node (lf 110512261111941) (lf 16107724912) (lf 110512261111941) (lf 110512261111941)) (lf 16040468655) (lf 7449747535) (lf 132507191877809)) (node (lf 5838659591) (lf 105015777091735) (lf 1810629) (lf 3227913)) (node (lf 532513) (lf 140200551833775) (lf 6376054863) (lf 3228003))) (node (node (node (lf 4630814725) (lf 117659019165736) (lf 4630814725) (lf 4630814725)) (lf 8560118005452542083208) (lf 128106595147973) (lf 1941613)) (node (node (lf 1171471) (lf 139652339056726) (lf 1171471) (lf 1171471)) (lf 26941055115281) (lf 14966972559) (lf 679987)) (node (lf 17593662603272) (lf 12685107355) (lf 122060287959190) (lf 3227943)) (node (lf 123705863938193) (lf 106115691323553) (lf 53332555735073) (lf 10939924496))) (node (node (node (lf 2617434119) (lf 876596) (lf 2617434119) (lf 2617434119)) (lf 1532079) (lf 876635) (lf 62129856897071)) (node (node (lf 7674638256168252850316) (lf 16107044971) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607919) (lf 101553310987325458780586000) (lf 2089087)) (node (lf 33537319477269) (lf 4094074925) (lf 14967070875) (lf 3326269)) (node (lf 55528894308389) (lf 1614019) (lf 123709622460577) (lf 10940022812))) (node (node (node (lf 2751537159) (lf 109964048269376) (lf 2751537159) (lf 2751537159)) (lf 12684992677) (lf 6241755205) (lf 140203773452463)) (node (lf 1946329093) (lf 3691405331) (lf 123709085524113) (lf 141303419248833)) (node (lf 4228128791) (lf 69823350956079) (lf 123709890863261) (lf 3260747)) (node (lf 56628540153895) (lf 56630151028807) (lf 59380406452260) (lf 11275624488)))) (node (node (node (node (lf 1204359) (lf 1925155) (lf 1204359) (lf 1204359)) (lf 26391030841380) (lf 8486466157489704943750) (lf 132506789159081)) (node (node (lf 900812293645844612) (lf 13422592072) (lf 900812293645844612) (lf 900812293645844612)) (lf 12819226767) (lf 5302181903) (lf 141303419117745)) (node (lf 3691175943) (lf 101167352037526) (lf 52232641470535) (lf 3293455)) (node (lf 6510092321) (lf 35738356260897) (lf 140202833862875) (lf 3309933))) (node (node (node (lf 10000375941) (lf 11275165736) (lf 10000375941) (lf 10000375941)) (lf 368675) (lf 128107668971721) (lf 7584194637)) (node (node (lf 113261375774854) (lf 15772418144) (lf 113261375774854) (lf 113261375774854)) (lf 62125695672337) (lf 53331750412361) (lf 1007675)) (node (lf 2147647496) (lf 35738222026805) (lf 14564384969) (lf 3195179)) (node (lf 123156108116112) (lf 106115557171361) (lf 53332622835744) (lf 105562780467216))) (node (node (node (lf 10134560903) (lf 105565330604086) (lf 10134560903) (lf 10134560903)) (lf 1053944579064430754) (lf 1794253) (lf 69826438291535)) (node (node (lf 1543675923) (lf 139654083887216) (lf 1543675923) (lf 1543675923)) (lf 106114751766673) (lf 132505178595529) (lf 69827176546366)) (node (lf 2213753419977885646860) (lf 106115557187741) (lf 53332555816989) (lf 3195205)) (node (lf 88253503491431971867082756) (lf 42336097181701) (lf 9445746397716005126304) (lf 105563585773596))) (node (node (node (lf 2751537157) (lf 126456722931776) (lf 2751537157) (lf 2751537157)) (lf 15906349229) (lf 14027432133) (lf 1974385)) (node (lf 10182836931262867980292) (lf 33538661720085) (lf 8265082710607389065360) (lf 141303352131776)) (node (lf 6375858199) (lf 8523341883) (lf 69825498701915) (lf 3211601)) (node (lf 88858040197222780681601030) (lf 56630687948871) (lf 61029808136231) (lf 12215148598)))) (node (node (node (node (lf 1597587) (lf 16107462768) (lf 1597587) (lf 1597587)) (lf 101716168335525) (lf 44535120453641) (lf 131957033337000)) (node (node (lf 86321394720901) (lf 131954818023496) (lf 86321394720901) (lf 86321394720901)) (lf 1450033) (lf 14027448519) (lf 9445818464107209818288)) (node (lf 118209782145171) (lf 12416630952) (lf 51682885648406) (lf 3293467)) (node (lf 35736342732817) (lf 35738289143856) (lf 140202699612375) (lf 3285391))) (node (node (node (lf 13221798021) (lf 12214255668) (lf 13221798021) (lf 13221798021)) (lf 876591) (lf 8560226109437932765320) (lf 7315693613)) (node (node (lf 26940249612297) (lf 876644) (lf 26940249612297) (lf 26940249612297)) (lf 62126769446929) (lf 53331750395977) (lf 8255283261)) (node (lf 10404369013426366930962) (lf 4094124061) (lf 1794139) (lf 3178801)) (node (lf 417827) (lf 141300197695665) (lf 123710025212065) (lf 123154966773776))) (node (node (node (lf 11208351879) (lf 123157516910646) (lf 11208351879) (lf 11208351879)) (lf 7315267629) (lf 1925327) (lf 110621361578709332567638062)) (node (lf 5570224147) (lf 132504104607913) (lf 132505178595473) (lf 140754603065566)) (node (lf 121508719763613) (lf 1564735) (lf 6510321693) (lf 3162439)) (node (lf 774711505958748292) (lf 1459221259950268420) (lf 13060772241828668530722) (lf 123155772080156))) (node (node (node (lf 4899086345) (lf 139650862661696) (lf 4899086345) (lf 4899086345)) (lf 4228259887) (lf 15906480325) (lf 62129722499121)) (node (lf 1237015) (lf 32988905898004) (lf 8855446076609772716176) (lf 3227907)) (node (lf 423372451980984334) (lf 8523341871) (lf 6510338135) (lf 3227987)) (node (lf 127005338443943) (lf 12027736550504854511622) (lf 60480052314150) (lf 1597603))))) (node (node (node (node (node (lf 286727) (lf 15033172003) (lf 286727) (lf 286727)) (lf 6715398561535624495238) (lf 127007083520135) (lf 1071984270166769830)) (node (node (lf 110512261111943) (lf 15436636262) (lf 110512261111943) (lf 110512261111943)) (lf 11879702695) (lf 1695823) (lf 62129655382064)) (node (lf 450583) (lf 34088551858198) (lf 1777861) (lf 3350935)) (node (lf 4362346525) (lf 140200686117047) (lf 6376087639) (lf 3293533))) (node (node (node (lf 4630585349) (lf 105564391079976) (lf 4630585349) (lf 4630585349)) (lf 6789194545579406164104) (lf 43985364615176) (lf 1007723)) (node (node (lf 112710479093893) (lf 14362173526) (lf 112710479093893) (lf 112710479093893)) (lf 62126769446959) (lf 16040714439) (lf 1007667)) (node (lf 1543675913) (lf 8254890043) (lf 122609976533143) (lf 3309861)) (node (lf 6510092321) (lf 141300197744829) (lf 1843297) (lf 3219847))) (node (node (node (lf 2617319431) (lf 15033172020) (lf 2617319431) (lf 2617319431)) (lf 1532077) (lf 745549) (lf 1957999)) (node (node (lf 6493974569610265067656) (lf 15772467302) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751783081) (lf 53331750363153) (lf 8188035132)) (node (lf 119859250954395) (lf 4362575917) (lf 4501428942933745877018) (lf 3277107)) (node (lf 29140078370853) (lf 9445602264933595480224) (lf 141302345474257) (lf 131951059927056))) (node (node (node (lf 1122313) (lf 131953610063926) (lf 1122313) (lf 1122313)) (lf 12685025453) (lf 5436448837) (lf 140203907735759)) (node (lf 1946329107) (lf 3959857203) (lf 123709085556881) (lf 141304358904033)) (node (lf 8117414155484147122316) (lf 4362592311) (lf 14832853149) (lf 3162443)) (node (lf 25841275035655) (lf 918844288368394372) (lf 59380406698052) (lf 131951865233436)))) (node (node (node (node (lf 1204357) (lf 15435874339) (lf 1204357) (lf 1204357)) (lf 22542605918217) (lf 7896134315035445444742) (lf 132506789404873)) (node (node (lf 110512261177481) (lf 17047249022) (lf 110512261177481) (lf 110512261177481)) (lf 12819226791) (lf 5436465167) (lf 141303419347177)) (node (lf 5838921751) (lf 855785096552431766) (lf 1613973) (lf 3293449)) (node (lf 794657) (lf 1144019871287689390) (lf 8523604055) (lf 3342691))) (node (node (node (lf 10000343173) (lf 123156577386536) (lf 10000343173) (lf 10000343173)) (lf 8560118009301034123400) (lf 128107132035271) (lf 7584194661)) (node (node (lf 9961593105863934074886) (lf 15033204832) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 62125695672361) (lf 16040714383) (lf 67076786634802)) (node (lf 2147663892) (lf 12819325083) (lf 118761685827734) (lf 3309863)) (node (lf 123708011454621) (lf 141300197744817) (lf 53332622934096) (lf 92368640737296))) (node (node (node (lf 4764917767) (lf 1925172) (lf 4764917767) (lf 4764917767)) (lf 1925295) (lf 1486246157188972620) (lf 69826572574799)) (node (node (lf 7674638256168252850312) (lf 16108052592) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751766697) (lf 101553901283135817486237712) (lf 69827243532351)) (node (lf 51129505521685) (lf 4094074909) (lf 122060556427418) (lf 3211583)) (node (lf 55528088969221) (lf 1630403) (lf 9445746397716005191888) (lf 92369446043676))) (node (node (node (lf 4899020807) (lf 117660629778496) (lf 4899020807) (lf 4899020807)) (lf 11611185293) (lf 7315497029) (lf 8855513644349823500462)) (node (lf 3557007381) (lf 92484965266054652776169490) (lf 132505178546321) (lf 141304291786976)) (node (lf 6375612439) (lf 8523358271) (lf 14832738461) (lf 3293515)) (node (lf 56627600613383) (lf 56630687899719) (lf 1892455) (lf 426019)))) (node (node (node (node (lf 1335431) (lf 1335403) (lf 1335431) (lf 1335431)) (lf 22542538801160) (lf 1646665) (lf 131957033582792)) (node (node (lf 1155085) (lf 126457259802696) (lf 1155085) (lf 1155085)) (lf 16040583343) (lf 7449862223) (lf 9445818464107210014928)) (node (lf 5838659591) (lf 104465886920854) (lf 47834326425623) (lf 3227925)) (node (lf 2214830097) (lf 35738356162593) (lf 123710025162959) (lf 3342701))) (node (node (node (lf 11074117765) (lf 15771959336) (lf 11074117765) (lf 11074117765)) (lf 483373) (lf 128107668906121) (lf 7584194605)) (node (node (lf 1187857) (lf 131956428636256) (lf 1187857) (lf 1187857)) (lf 35737416572945) (lf 62127843434569) (lf 8523833435)) (node (lf 1269787) (lf 4362575931) (lf 123709622509769) (lf 3244331)) (node (lf 1335331) (lf 141300197728441) (lf 53332488618016) (lf 13087408144))) (node (node (node (lf 11208302727) (lf 13087719478) (lf 11208302727) (lf 11208302727)) (lf 1417261) (lf 1925325) (lf 69826438291503)) (node (lf 1812111379) (lf 132504104607917) (lf 114912858284177) (lf 69827176415294)) (node (lf 121506840682651) (lf 106115557073053) (lf 6241869853) (lf 3227973)) (node (lf 88255274378863047984037892) (lf 55530236715013) (lf 9445746397715736690848) (lf 13087506460))) (node (node (node (lf 4899020805) (lf 12885778496) (lf 4899020805) (lf 4899020805)) (lf 15906218125) (lf 14832771277) (lf 62129856946257)) (node (lf 10537312403) (lf 32988906012708) (lf 8855378520966094717072) (lf 3162371)) (node (lf 279240770828025870) (lf 4228309039) (lf 6510338139) (lf 3244369)) (node (lf 88859811084653856798556166) (lf 56630687883271) (lf 60480052543558) (lf 12885426211)))) (node (node (node (node (lf 873787397950718084) (lf 17046683683) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716168319113) (lf 44535120437257) (lf 1925227)) (node (node (lf 112709673787525) (lf 139651399532616) (lf 112709673787525) (lf 112709673787525)) (lf 35737416622121) (lf 14966989007) (lf 9445818464106941382832)) (node (lf 118209782145159) (lf 12886417576) (lf 47834259308566) (lf 3326235)) (node (lf 53328528777233) (lf 35738289143840) (lf 140202699579599) (lf 3309935))) (node (node (node (lf 7231862348606289805445) (lf 12885426228) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 876603) (lf 8560262138234951729288) (lf 110016382146554406048989228)) (node (node (lf 44532435656713) (lf 1925220) (lf 44532435656713) (lf 44532435656713)) (lf 91880723694654925561987088) (lf 62127843418185) (lf 8255152189)) (node (lf 120407060603027) (lf 35738221977645) (lf 6376104027) (lf 3211569)) (node (lf 811043) (lf 141300197695649) (lf 123710025179345) (lf 9664495632))) (node (node (node (lf 13355835527) (lf 12214632502) (lf 13355835527) (lf 13355835527)) (lf 4094009381) (lf 1794243) (lf 110621361574202983892762670)) (node (lf 10134659219) (lf 132503030800529) (lf 123709085556937) (lf 140754603065534)) (node (lf 6936696433977169445004) (lf 35738356244535) (lf 6241755165) (lf 3211591)) (node (lf 92370051022980) (lf 13758963909) (lf 59930162520133) (lf 10469802012))) (node (node (node (lf 40134926016521) (lf 13423370312) (lf 40134926016521) (lf 40134926016521)) (lf 7449485359) (lf 13758931085) (lf 62129789829200)) (node (lf 188435) (lf 1499191) (lf 6107619411) (lf 3252619)) (node (lf 423372451980951566) (lf 96114251527134608856891438) (lf 69825498701903) (lf 3277139)) (node (lf 100616656707719) (lf 118211393167559) (lf 128108608413863) (lf 13422362659))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe7a46bc43509e5 0x146a46cc18706ce 0x1ac436b48db87de 0x57a46fc37b11bb) (w 0x952470c26d04de 0x1b5a471c3830712 0x184c21e48e58d4a 0x23a637585d891cf)) (q (w 0x14a2475c57d0a41 0x1aac18448ed8b3e 0xfbc29048ef8bf6 0x23ce2c188de91e3) (w 0xc1247ac5590b65 0x75c120837903ca 0x1be437f87210e6e 0x23de00586f70dfa))) (q (q (w 0x52247cc6490da9 0x23ee0b08169065a 0xc1a47ec07d0265 0x240636b88ff8d4e) (w 0xc1a481c6ad0a39 0x241e08c890585ca 0x147a484c6b10d8d 0xffc295490b8232)) (q (w 0x424475490d8b2e 0x243e2ed85f691d7 0x1b7a488c7a70ed1 0x80430449138cc2) (w 0x245e201852e922b 0x146c48cc6a50da5 0x247616782549237 0xbea48fc3df0a21)))) (q (q (q (w 0x1e2c3b7492185ca 0x248e120844f0e72 0x246a492c1ff0629 0xf0a24cc4950932) (w 0x101400f491b85ba 0x24a61ae8312924f 0x1cee12087070e75 0x952495c6ab0bd5)) (q (w 0x3dc288492d84ca 0x182a497c3df0ade 0x7ec18749318402 0x24d61c582549267) (w 0x8b2493c3cf124d 0x1b5a49bc1c10386 0x1ce412049398d6e 0x24ee32486d88e73))) (q (q (w 0x19ca49ec54b0ba5 0x80418a493f894e 0x250e09f854e9283 0x1fd24a2c2dd0791) (w 0x8ba4a3c1c3062a 0x1b1a4a4c61505ba 0x25362ae894b869e 0x1e624a7c56f123d)) (q (w 0x244632d844f1222 0x1bf24a8c36f0741 0x254e00587370f46 0x1daa4aac2e505ed) (w 0x1a8c2f449578f46 0x256e172830492b3 0x17aa4aec0a30191 0x1c1c382495f839a))))) (q (q (q (q (w 0x1c1e0e682148e0b 0x219a4b0c3810789 0x22aa4b1c85f0c5e 0x13142db49658c5e) (w 0x1a7c135869692cf 0xe8a4b4c6970c8a 0x18dc362496b8686 0x25be084813292db)) (q (w 0x16d24b8c0fd0265 0x2d406749738996 0x1bfc37e800a92eb 0xa3c14383c28dfb) (w 0x1a7c23c86448dff 0x18bc44e49778d32 0x1ec0994979912a 0x25f6040842292f7))) (q (q (w 0x1b0a4bfc0fd025d 0x12cc34d498188de 0x20426284249307 0x261e16d83c0930b) (w 0x10824a9c9530481 0x1cdc1204989898a 0x262e35583048e6f 0x21624c6c35d0dc9)) (q (w 0x179a4c7c82b0402 0x1dac22749918d46 0x131426587b88ed7 0x20403e87ae9327) (w 0x265e083830a932b 0x2a4ccc6a70dad 0x265a37bc6f90dee 0xccc1e046f986f6)))) (q (q (q (w 0x26760cd85b29337 0x16ca4cfc3870dbd 0x1ec3dd49a18ae2 0x269608581329347) (w 0x4ba4d3c1cb042d 0xd9c18549a981ca 0x26b603b81349357 0xc224d7c2e50611)) (q (w 0x4ca4d8c51f0d5a 0x3c409a49b38102 0x26de0e68216936b 0x1b1a4dcc0a10199) (w 0x26f617c89bb8d4e 0x4ba4dfc2910169 0x2044db49c181d2 0x20b42bd883a9387))) (q (q (w 0x31c23d84f2938b 0x18bc36149c7819e 0x18dc1a686c49393 0xcb619683589397) (w 0x1b4a4e6c34f0fa9 0xf4428849cf8ca2 0x274e24e85d093a3 0x27561a481990745)) (q (w 0x275e2c7836f0dad 0xbec4ecc6ab0bd1 0x1a7c23c869893b7 0x277e040821893bb) (w 0x278600d80170245 0x278e1f7858f0a41 0x279628f86a90bed 0xf141e582d511c5)))))) (q (q (q (q (q (w 0x27a6264842493cf 0x248a4f5c6490da5 0x186209cc1390276 0x14dc21d843f09d6) (w 0x3c00681228277 0x27be050816893db 0xb8a4f8c66d04a9 0xf241e2828d04ce)) (q (w 0x27ce2cb852885c7 0x2a40a4835702cd 0x6bc1ad40a9848e 0x164c29449f58792) (w 0x27e608e852e93ef 0x27ee1c385990dc1 0x27f6040807b0f71 0x27fe1aa835704a9))) (q (q (w 0x1d52500c5db0bf1 0x19418a47558f4e 0x195c4914a0380c6 0x1aa42fd4a058caa) (w 0x28262c788de940f 0xf241e5838513fd 0x9544ff89609417 0x258650582d7059a)) (q (w 0x1762506c6a30bed 0x18f43644a0f89be 0x284635886d28d93 0x175a364c3510d91) (w 0x174a509c4d90b2e 0x1b1250ac5930aca 0x191c36e4a178c5e 0x286e1ae88dc9433)))) (q (q (q (w 0xc5250ec41f0bd9 0x14422ffc52f0bfe 0xb5c12a4a1f8aa2 0xf141e58381070a) (w 0x288e1c082549443 0x14b2512c3870621 0x1bac4fd4a278a66 0x28a6048844093f7)) (q (w 0x2272515c58f11b9 0x24b2516c8ab07de 0x16430442898512 0x28be336860c925b) (w 0x2a518c4c9084d 0x166429547058e0a 0xccc1ae83c49467 0x238c5158868946b))) (q (q (w 0x81418a4a3786ba 0x24d61c689349473 0x1a7251dc2930621 0x16642964a3d8c5a) (w 0x78c1ae830e947f 0x290e32486809483 0x342522c4c90d0d 0x176c2fd4a4789e2)) (q (w 0x31a525c3ef1493 0xd6a526c05700ba 0x275a1adc243049a 0x1ac436a4a4f8d62) (w 0x294e1ae86e094a3 0x1d5a52ac6a7060e 0x7724abc44f12ae 0x1b8252bc03704de))))) (q (q (q (q (w 0x1744df4a598712 0x26fe0e08a5680bb 0x1052339c62b0ce5 0x18ac3374415879e) (w 0x10461e784108cdf 0xf9a207c3cf081d 0x14dc48643e7879a 0x81e0e18206921b)) (q (w 0x104a104c1c30411 0x18ac3384413879e 0x190e31486428ce3 0x772322c6290c89) (w 0x7040ef41dd8382 0x7860e081e083bf 0x24fa0edc1c103b5 0x704144493f8c56))) (q (q (w 0x18fe310863e8513 0x7e20fac1bb03e9 0x6ec0fb41f98376 0xbbe0de82ee83ef) (w 0x19720eac1b903a9 0x188c32f465d8c46 0x196e311865a8cbf 0x75a2eec6250bb9)) (q (w 0x4244f141d78372 0x12662c5849893c7 0x2812054c4550151 0x219451b4a058c46) (w 0x23de0dc88f6946f 0x2a381c7030015 0x1c0400546fb8df6 0x1c0639982408017)))) (q (q (q (w 0xbba120c7350481 0x1d2417747338e8e 0x1cd63b3844e85df 0x113a3a3c769089d) (w 0x1dbc22747498eda 0x113e3b8844e8ecf 0x140a3b4c77d0a05 0x1e342ee45038efe)) (q (w 0x17763c785dc8edb 0x1d72389c7a50e25 0x1e94380475d8f4a 0x1cd63d287348e03) (w 0x1bea391c7a70e45 0x1e9c12046fb8f4e 0x1d1e3d387468483 0x1c5a386c7a30e19))) (q (q (w 0x1e8c39247178f46 0x1cb63d1872c8e4b 0x1d823abc7a30ead 0x1e8c3b447618f46) (w 0x1db63d1876c8ed3 0x1d22005c79d0015 0x1e2c38747498f3a 0x1c563c587148e1f)) (q (w 0x1d6238ec78b0e39 0x1e2c3b147598f16 0x1dbe3c587788ec7 0x1c0a3b8c78b0f0d) (w 0x1e2c3b347038f16 0x1ca63a887288ecf 0x1cc238fc7510e3d 0x1d4438d47318ea2))))))) (q (q (q (q (q (q (w 0x1d363a8874c8e37 0x7a3a2c7510e89 0x116400f47519116 0xf361e6801e88b3) (w 0x7a3bcc7fb003d 0xf3c00f477d9112 0x114e229801e879f 0x7a22fc45f003d)) (q (w 0x221400f477f9052 0x1e2e43f801e8f0f 0x7a3c6c86b003d 0x223400f478f911e) (w 0x1e8e440801e8f3b 0x7a3d2c857003d 0x220c00f47a7910e 0x20a6420801e8ff7))) (q (q (w 0x7a3dbc7b7003d 0x74231401f8fae 0x1f5e3fe8462803b 0x118a009c01308c5) (w 0x20643eb40198032 0x1d4640c875088c7 0x1df20dbc1b70ef1 0x6fc2ee4779902e)) (q (w 0x1db60df876c8bbb 0x1e1a3bec7ed0efd 0x20043c5477f901a 0x1e2e3fc878c8f0f) (w 0x1e723c6c8210f1d 0x20143d1478f903a 0x1e8e3fa87a48f3b 0x1fea3d2c8110f4d)))) (q (q (q (w 0x1fc441447a79012 0x1eb63d687b68faf 0x2a200fc7cd003d 0x1fd451b40a9801e) (w 0x1fee0e689da8f6f 0xbda3fec1cd0bd9 0x254a414c1cd1256 0x72c420c2e905ce)) (q (w 0xc1a42bc2fd05f2 0x62435c3670232 0xbe243fc5950b36 0x24d4189488185ca) (w 0x22161b7839e9107 0xaf4443c62f1489 0x222e1a088849113 0x223642183ef1095))) (q (q (w 0x223e30886610d31 0x148428083f10df9 0x161c3b34a378a3a 0x19244254a578b1a) (w 0xaf41d04a5b90a2 0xd0c1a487d094bb 0x166c26c85ce94bf 0x298e1b3885894c3)) (q (w 0x8b4188838b0511 0xa261008611045e 0x18121c5c34911b1 0x299e3308a658402) (w 0x29a615d807b0435 0x288a535c1cd05ed 0xf2c1e282cb05aa 0x285c3538a6a9447))))) (q (q (q (q (w 0x29be0d3896694db 0xf6a538c4b301a1 0x29ce39a81cf0ea6 0x29d62f486a30d85) (w 0x254a53bc4c5084d 0x95253cc1e903de 0x1bf253dc2d50596 0x15d449c4a7d8202)) (q (w 0x12e4260844e9273 0x2a06108830a94ff 0x16ca541c0ed0269 0xae41d14a858aee) (w 0x6ec0dc8214950f 0x1ecc0d587d29513 0x2a3617683069517 0x125c2274a8f8202))) (q (q (w 0x2a4e2ba85b29523 0x1c6254ac6ad060d 0x155454947198016 0x2a5e29a85289527) (w 0x1c0a54cc3ff11d9 0x19242fb4a9b81ce 0x743c54a9d8bb6 0x34254fc0130032)) (q (w 0x7ac1844aa1813a 0x4c00c878c9547 0x22c0684aa591a6 0x13042db4aa7813a) (w 0x2aae1ba86d69553 0x19fa556c1050265 0x202a557c6210c46 0x2ac60dc81bf0bd2)))) (q (q (q (w 0x29f2559c4970cfd 0x100c3f04a7d8216 0x2a040994ab58fb2 0x2ade08f878c9503) (w 0x179a55cc107060d 0x189c3624abb8c5e 0x1ac450b4abd8c42 0x2b063a58352957f)) (q (w 0x1bba193c3270e02 0x2b0e1e583c1070e 0xc9a562c3870dc9 0xc9e36586c30c4e) (w 0x11fc563c03907cd 0x2b2e31386c29593 0xcf4566c6b50d8d 0x9f413f86d4959f))) (q (q (w 0x9f413f86d895a3 0xb14380873c95a7 0x2b5e39a877295ab 0x100c2944ad9899e) (w 0xf6c382875a95b7 0x14d42964add8056 0x2b8631285e895bf 0x113a571c6ab0bf5)) (q (w 0x9ec1854ae58e8a 0x9f41824ae784fa 0x2b2e3108aca95d3 0x2bae0dd81b9042d) (w 0x2b32576c25b0d95 0x26443614aef866e 0x1aba578c63b08ce 0x1c6407a4af38bc2)))))) (q (q (q (q (q (w 0x2bd602785fa8e33 0x2bde13f827b1401 0x17da57cc5db0bd1 0x2bf62488afb892e) (w 0x4ca57ac04d15e9 0x1bf43a04aff820e 0x2c0623383da8e83 0x179a581c6610d3d)) (q (w 0x20410b4b058bb6 0x2c2625a876a960f 0xf0a162c73f0589 0x11c42f64b0b870e) (w 0x188c3694b0d88da 0x1ae436b4b0f8c4e 0x19843714b1186c6 0x2c5620186029627))) (q (q (w 0x2bd258bc6610c1e 0x13bc21e4b198bb6 0x2c7604084249637 0x15fc2da848d0da5) (w 0x2b863108ae0963f 0x2c8631e825b0d89 0x109a591c363073d 0x1aec5794b258bca)) (q (w 0x26464c886c48d77 0x1c62579c4b50849 0xf41e64b2781aa 0xcdc1b0839e9653) (w 0x2cb626384269657 0x2cbe31e89591641 0x1dfa598c06d1349 0x2cce009801d0032)))) (q (q (q (w 0x1bd2576c25d15d9 0x2cd637086e50cc2 0x2cde0e780750435 0x237259cc535122d) (w 0x19843054b3b8b06 0x2cf62b888dc8c17 0x2a7a594c1c11651 0x1e6c32d4a9f90f2)) (q (w 0x2d061b583a0967f 0x2d0e31086250bcd 0xf3a5a2c1070611 0x1e5431f4b47803a) (w 0x1e8432d4b498ece 0x2d3647186de9697 0x183c5a7c6610c09 0x2c8e19b8b2296a3))) (q (q (w 0x2d4e14f82ab0e71 0x1e725aac36d0741 0x22a400e80130032 0x2d6605a80ca96af) (w 0x10145adc11f0a5d 0x2c46588892296bb 0x2d7e37488e30dc1 0x2d3637482d71699)) (q (w 0x17aa5b0c3d70845 0x18ec3614b638bb6 0x183c33089dc96cb 0x2d9e3748661169a) (w 0xf0a56dc53515b5 0x100c2204b6986ba 0x18c0904b6b8c1e 0x160c2d94b6d8a52))))) (q (q (q (q (w 0x2dc600c8b2896df 0x1d9a5b9c01307cd 0x1daa5bac57f0aea 0x2a925bbc57f0aea) (w 0x4ca552c8d3003a 0x18bc3434b7982ea 0x2df625386e496f7 0x16da5bfc49d09e5)) (q (w 0x15742d94b818986 0xb5c16682549707 0x2e1e26385b4970b 0x2e2631586dd11a5) (w 0x3f45c5c3e90a61 0x2e3e17083ca971b 0x2d1e1ff8405168d 0x233c00e80190f1d))) (q (q (w 0x2e4e1f084429723 0x81a5cac6b30d85 0x81e30486030526 0x2e5e22080330871) (w 0x10ea5ccc2970cdd 0x11b41ed4b9b80aa 0x28041068680973b 0x199c4b44b9f8bd2)) (q (w 0x2e8e05181689743 0x11025d2c6690dbd 0x19245cf4ba787d2 0x1f45964b9f8bb6) (w 0x2ea624885b4965b 0x2d02394c72903a9 0x2bdc1d04b41854a 0x2bee1f68afa9757)))) (q (q (q (w 0x2eb61e9863b0bcd 0x2ebe0838367060d 0x16d25d8c47d07cd 0x1441fc4afd95fa) (w 0xd940f883049767 0x2ede0f98308976b 0x1ce439b870314fa 0x123424485f69773)) (q (w 0x8ba57ecafd1777 0x1e6432e4bbd853a 0x1844330869a977f 0x2f0e2c085b49783) (w 0x14a25e2c1fb0621 0x183c3014bc78b3a 0x18445334bc98cc2 0x26ae08389aa94cf))) (q (q (w 0x1b125e5c6a50d8d 0x149c2074bcd8686 0x5225e7c063094a 0x6945c34bd181c2) (w 0x2f4e26985d6970f 0x28425eac6490cfd 0x16c05a4bd78c92 0x10525edc4ad17b3)) (q (w 0x18bc4c84bdd894a 0x2f863308b4c97bf 0x165c5f1c0590821 0x24b25f2c52d0a5e) (w 0xd0c5ef492d80ae 0xa4c300820897bf 0x13142da4be780ca 0x2fae1f5876a97d3)))))))) (q (q (q (q (q (q (q (w 0x10425f6c4cb0d0d 0x2fbe297852d094a 0x192c5f8c3ed0bed 0x2fd6259843c97e7) (w 0x16ba5fbc4a90169 0xd5c1e04bf98afa 0x78c50388da97f7 0x23c41ae80fd061e)) (q (w 0x16d2503c3ef11ba 0x2ffe0ca8bfd8afa 0x19ba14bc2971475 0x1841044a3b8956) (w 0x300e32786d29803 0x28dc081810d0e09 0x126a602c76b089e 0x193c1f584998932))) (q (q (w 0x6ac53d83ca8937 0x30262ed8aba980f 0x1b82572cae5057d 0x1f45184c0b926a) (w 0xa1e14382089463 0x13ac3504c0d861e 0x27a603e89e8981f 0x30462a985730b65)) (q (w 0x304e1a38aed0745 0x134c2e783bf0ba1 0x13ac2eb43bf8b2e 0xc1260bc537182b) (w 0x29b2182c1bb037a 0x3bc0974c198686 0x4ba60ec19b1837 0x19a43714c1f834e)))) (q (q (q (w 0x308e2be899c9843 0x309627585370b9d 0x309e07c83e30a21 0x180a614c4f10ba9) (w 0x198436e4c2b8802 0x274e2cb89d2985b 0x1742617c0a711f5 0x1b8a618c59709a6)) (q (w 0x30d63338c338b36 0x10fa61bc57d0b65 0x63c2d94c398a6a 0x30f61a782f89877) (w 0x136c2eb4c3f81de 0x14b4252852e9883 0x31161728ab89887 0x16ca623c0bb0265))) (q (q (w 0xadc1d04c49832a 0x313632385f69897 0x3112627c56b0ba5 0x6bc2ea4c5186f6) (w 0x14a4031852c98a7 0x315e2a6814898ab 0x179a62cc2e5175d 0xb7c1154c5b8d7a)) (q (w 0x2e643704c5d80ce 0xb7c34f4b998dba 0x318625985ae98bf 0x318e0d580a311f5) (w 0x1742632c199073d 0xb9461e4c6789ca 0x24f62a6893c987b 0xe7a634c56b0ba9))))) (q (q (q (q (w 0x31b61b38c6b831a 0xe8a637c5990b9d 0x16542a7419d833a 0x127c25086e298e3) (w 0x31d61728c3e98e7 0xc1a4b6c34712d9 0x1a1263bc2e506d2 0xbda63cc2bd0992)) (q (w 0x28c0684c7b8686 0x16d263fc4e918fb 0x15c46304c818ae2 0x14a25b5cadb16d6) (w 0xd7418b4c618822 0x32160f182189907 0x1972643c4eb0885 0x78c2fd4c898506))) (q (q (w 0x32361c3830e9917 0x222a647c3431051 0x166436e4c91830e 0x325639681f89927) (w 0xe7a64bc13f01c5 0x22c21d4c998686 0x114426c8ba08117 0x240c1844ba18dce)) (q (w 0x327605181609937 0x2472146c28d0ce1 0x16420a491d858e 0x327e21c8443094e) (w 0x3286238853f089d 0x328e1b983791245 0x17dc2fd828303e9 0x1b0c2368420994b)))) (q (q (q (w 0x16d2653c635097e 0xc1a654c4250252 0x32b60878cab9206 0x2e4646780131721) (w 0x3282657c1831835 0xbe436280290e0a 0x2e42658c2f70d8e 0xbe2659c56f0ace)) (q (w 0x1ac44a648419082 0x32de1a686c6996b 0x8aa65cc1930b69 0x32ee04481d905a2) (w 0x19ba65ec2610d95 0xbda65fc299095e 0xd6265ec34d197a 0x147a660c243049a))) (q (q (w 0x330e08d830900a2 0x31ea662c48907f5 0x331e3f781b9037a 0x2f12664c2010621) (w 0xfbc2fd4ccb870a 0x2c1a666c1bf0376 0xfe2583c1b90376 0x17ec32a873509fe)) (q (w 0x183c3ae880f0bf2 0x18bc1ed881b0ea6 0x202c55885eb0c76 0xc0de81bb0d5e) (w 0x204c0df81b9000e 0x2492667c4170d62 0x255c5804cd1823e 0x334e3178a7492af)))))) (q (q (q (q (q (w 0x147266ac57b1971 0x33663728cd78ae2 0x203a48cc9190a39 0x6ec1f484031492) (w 0x1ec09a4cdb8882 0x337e03d821699bb 0x33860de81bb0611 0x4c00c801d036d)) (q (w 0x33860878ce099c7 0x1082182c37b0609 0x1d242814ce588de 0x28ce1f48a3299cf) (w 0x191c674c5710dc5 0x1ac42bd86d299d7 0x202c3178ab099db 0x33c60cb813499df))) (q (q (w 0xf6a679c4190b5d 0xc2f585e90c76 0x2512001c1bf0372 0x129c2074945870e) (w 0x191c33f4cf58c0a 0x2ac4317881a99ef 0xc4054cf99016 0x6942d947558eaa)) (q (w 0x15bc2b38ce299f7 0x4942904815902a 0x15e42d785b30912 0x20542888539100e) (w 0xf443a98735090e 0x17ac31d80030d82 0x13fc409880b1562 0xbdc07281bf0d5e)))) (q (q (q (w 0x6f417d80ef0f96 0x338e3ff87ef0372 0x24b467accf51229 0x33bc40d82dd045e) (w 0x33e267ec201082e 0x198c3024cff8c22 0x33f2680ccef1036 0x33343f5880f19fe)) (q (w 0x1fdc2898ce3160e 0x1d541624ccd998e 0x2c1c11c823519de 0x6ec10b807b1512) (w 0x333418c87eb0372 0x1fca11accc70fee 0x274211ac23519c2 0x63c61b4239902a))) (q (q (w 0xbdc35e8ab0858b 0x8d43f781b9037a 0x1d560ec8230846b 0x1fbc0dc81bd05f5) (w 0x274607289d0902b 0x1762544c49f0bb1 0x16d2666c4eb0a72 0x175a670c5710966)) (q (w 0x13945634ce389e2 0x176466681690a22 0x200c0d7856b0a66 0xccc66387f7046a) (w 0x6e417b834f0f96 0x1442563c7ef037a 0x202a564c1691592 0x14d411a880319b6))))) (q (q (q (q (w 0x1ffc3d58ccf09de 0x2bac583806700f6 0x2da2667c2351006 0x160c3f988dd0632) (w 0x333c3f582dd0df2 0xccc66387f70376 0x2b1c40381b905ee 0x205407281bd0fde)) (q (w 0x19842fc880e8df3 0x6fc0dd86df0c8e 0x1fca563c6f9103e 0x6f40dd8387168a) (w 0x1fdc37c881f158e 0x2b2237cccf9198e 0x1da45bb4ac78666 0x8d440980090aea))) (q (q (w 0x16bc32389828013 0x18b436080090da6 0x33fc4058ab1175a 0xb7440381b905ee) (w 0x8d440185330de6 0x6fc0de86b10d5e 0x1be43f78b070fd6 0x1b046794813903e)) (q (w 0x2eb457c85eb0012 0x202c004c1bf0372 0x204c4c1c80f0bf6 0x6fc0dd86b10d5e) (w 0x201c0dc81bd05ee 0x8d440187ef0a66 0x331c3fb4813903e 0x1be440986e916d3)))) (q (q (q (w 0x14d43ff481399f2 0x204e11a88031026 0x124c1fc875d0ea5 0x6ec5008a490006) (w 0x6da001c235000e 0x80408e8949011a 0x202c001880f1672 0xc6440987ff16ba)) (q (w 0x17aa003c2351006 0x6fc0dc8d010472 0x260c100880b1026 0x39435782f7000e) (w 0x201c4a688150f96 0x6e40de81bb0dda 0x1ac43f786f9037e 0x242fd400799f2))) (q (q (w 0x203c40586af05ee 0x1bbc30a86110ffe 0x6e40de81bb0b4e 0x1b3437c87ef037e) (w 0x1bb467c40098d62 0x1c00488070df2 0x1c18287f2800f 0x1ba467c400796d2)) (q (w 0x207c37c8cc70fee 0x13b45534007800e 0x1eac3e581b7035a 0x3bc08f811d0ffe) (w 0xc243f98b0700f6 0x2bac11a880301fa 0x85414e81bd05f6 0x1c3f587ef0376))))))) (q (q (q (q (q (q (w 0x100c3ff40098372 0xfa42fd880f160e 0x200c0df81bb0a5e 0x1c3f58813046a) (w 0x2c1c3f540098012 0x2dac40d41b7800e 0xc31786c1101e 0x6dc3ff880b1562)) (q (w 0x6f457582f700ce 0x204c11a88030372 0x201c3f780070fd6 0x1b9c53040038012) (w 0x2629b8c30800f 0x2d020dbc6211941 0x14dc1df41b98322 0x6f622e8ba08377))) (q (q (w 0x2cba0dfc46916c9 0x162c24d423584b2 0x13f422884fa8473 0xefe22b8b66860b) (w 0x8e224dc46915e1 0x37c2974239896e 0x13f62ed895e89f7 0xc19d834d15a9)) (q (w 0xc0768a9a8df3 0x1eae00e8b708ebb 0x254a3e5c59b0db9 0x9f419180d515ea) (w 0xc2410a82fb05ee 0xc0f682e512b6 0x85412d82f68fd7 0x1fae0f682e50fd6)))) (q (q (q (w 0xb943f5802305f5 0x7342ed81ed042e 0x1fbe3ab83da8fd7 0x74c17d47f38ed6) (w 0x7bc03682168fef 0x200e3738c288fff 0x147a403c4ed0bb1 0xfbc405c5010206)) (q (w 0x7c41918bb8901f 0x204e0018309060e 0x1d0600187410585 0x9fc13e898b0bf1) (w 0x206e31786ca902b 0x176c40fc3ef0bed 0x254e0878130929b 0x173a4afc8bf1665))) (q (q (w 0x7d24c1c4eb0a72 0x35456e498b808e 0x298600181350266 0x176254dc1030a39) (w 0x13ac29c856b035e 0xfbc28f4ab18dda 0xf4c31885e695d7 0xa0c32f4af18d52)) (q (w 0x2cbe0878c9a960f 0x1574263819f0b6d 0x160c2be88ac833f 0x2d062be8be89667) (w 0x1ea25b2c959142d 0x27c25b3c1890326 0x22724f8c60d0c56 0x1eb25b4c4cb098e))))) (q (q (q (q (w 0x1f1400c8013003a 0x2a2654485d296d7 0x2dc6272856d0ba9 0x2e862a085450b5d) (w 0x30a613d82830d09 0x2892601c6a51805 0x140a618c3190402 0x165c29645458a8a)) (q (w 0x1a1c11a89229943 0x18bc26285530ab2 0x100c4fb4cc78006 0x22e1f1808a999f) (w 0x336e35b85850da5 0x33be084858f1231 0x161e08485870a39 0xfea679c8ff0da9))) (q (q (w 0x162c4914cf98eca 0x4ca67ec0030b0a 0x34060848cff831a 0x281209cc0030271) (w 0xc42b4a058006 0x29e60018a7890af 0x2a37bc0030ded 0xc37d400b8006)) (q (w 0x1c1600187048df7 0x1c0a37ec0030df9 0xc39c47038006 0x1cee001873a8e73) (w 0x1c0239bc0030e6d 0xc12047018006 0x28de0018a368483 0x2c42193c003064d)))) (q (q (q (w 0xc4914b118006 0x2d4e0018b529247 0x2b7256ac00315a9 0xc38c4add8006) (w 0x2c9e0018b268e33 0x2ee253ec00314f9 0xc6024bb98006 0x328e0018ca2980b)) (q (w 0x32c2420c0031081 0x12d449140038006 0x340e1b78c6a9963 0x179a682c0f70ef9) (w 0x7da683c92307a6 0xe7a684c7030e5e 0x34361b78d0b832a 0x7d2687c7030e71))) (q (q (w 0x35457a87030e5e 0x35406b817a9a23 0x344e37e879a82f7 0xac656c82b11245) (w 0x345645181cd1059 0x345e04186f70e11 0x34660eb87030e4d 0x346e39b872d03e9)) (q (w 0x7400980190f4d 0x1c142274d1d916a 0x12d41f584209a3f 0x6860d08b829a43) (w 0x17e2691c1ab078d 0x256a692c3090d56 0x14b2693c1f106f2 0x73417d4d29823a)))))) (q (q (q (q (q (w 0x1acc31d89229a57 0x34b636386cb0d6a 0x34be11780310451 0x34c639a87810ac1) (w 0xbdc17c80291a31 0x9d413583c69a67 0x1ac417c885284d7 0x19fa69ac6c70d4e)) (q (w 0x34de32786d30916 0x1bf269cc2f50bd9 0x34f639b8d3b820a 0x1daa69fc1d105ed) (w 0x1b926a0c5790ae6 0xbc21d4d43926a 0x14726a2c3e30a22 0x35262c78d478212))) (q (q (w 0x18326a5c2010c19 0xe1c4694d4d83c6 0x234c59988dc9a9f 0x3546289835d070e) (w 0x35446a9c90710c9 0xb844674d5186ba 0x16bc26384c50f8a 0x2ce4296889b0ae2)) (q (w 0x3556172830701fa 0xd741c38b3b11a5 0x118422b845d1a3a 0x3e407b87509aaf) (w 0x183459c840d1592 0x256c18381e301fa 0x35542a8855d0fca 0x2d5c6ab886505ca)))) (q (q (q (w 0xeb41ae862b1aa2 0x115c22e8d1d074a 0x28fc1c8475188c2 0x2194172830701fa) (w 0xe461ae8253049e 0x15ac07e8caf0fc9 0x234c59e85d30a5a 0xe461ae8391070e)) (q (w 0xd741c38a2b11a5 0xe444548d531152 0xebc1d6875106ba 0x1d460e688be8723) (w 0x18146a9c1e3042a 0x1c043a94d558c56 0x1a040138b010506 0x1c1c10d85ed0d0e))) (q (q (w 0x18bc536834d0676 0x257c4678d57839a 0x115c41b8d550c1e 0x105c30f846108ba) (w 0x354429c88b49aab 0x35543098b151152 0xe461c8862b053a 0x29146aac62f117d)) (q (w 0x117416d8b6b053a 0xe4444d845708c2 0x34726acc2dd119e 0x86a6a8c8a91aa2) (w 0x86a3a8c0810ea2 0x1d4441b4d5b839a 0xa741c8889b1ab2 0x1d841fd4391909e))))) (q (q (q (q (w 0x16845c447518ed6 0x256a6acc46108ba 0x14e46a84d5d83da 0x118422e84570a6a) (w 0x35461c882dd0c2e 0x160c5ab85331169 0x117422b88dd1456 0x62c09a4d5f88c2)) (q (w 0x234a6b1c9fd1ac3 0x357443283871abe 0x231c1ae8d51106e 0x7b44cb4d518722) (w 0x23e635888f8932f 0x213a6a8cd51109d 0x21941ae8d5d988a 0x160c68e4d5f870e))) (q (q (w 0x233c2b886930bae 0xeb41ae88f911ba 0x115c22e8461075e 0x234c6a88391118e) (w 0x305c44d46939abe 0x160c2128b57116a 0x1ec10c85f51456 0x1a5c5b588370966)) (q (w 0x1b5446782e105ba 0x1ac446e857111f2 0x18ac14e8d5f11a6 0xebc1d6835d0c52) (w 0x231c22b845d08c2 0x28121c8c6930722 0x1a4e36a88dd0b12 0x248a60bc18b0265)))) (q (q (q (w 0xe4436f4d518c6e 0x7b45974d5f8c56 0x359e0e6884e9acb 0x1ba4467862f15f2) (w 0x357e41b88bf1abe 0x2b726b4c1ed0431 0xfa45fa4d6b81d2 0x18643248a9d0d0a)) (q (w 0x1f1444d82e1119e 0x86c033807b0102 0x213c0e684fd07a2 0x234c41b85ef053a) (w 0xc4a5fac8bf1abe 0x1b7a600c3111802 0x1a1c26588b50dd6 0x2dac14e862b0c5e))) (q (q (w 0x115c230845d05b6 0xe445fa82dd119e 0x357e2d086e48723 0x16da1c8c391117d) (w 0xfbc2104d6d834a 0x234c6aa8a429adf 0x2fd416e88cf0722 0x15444e84391853a)) (q (w 0x35c60f1831097eb 0x181a6b9c1b10bb1 0x18ac3014d7587d2 0x8044ef88369aef) (w 0x35e6315860503c6 0x1b0a67cc70519f1 0x35f62a88d7b8d62 0x6c4099807d16d5))))))))) (q (q (q (q (q (q (q (q (w 0x118422e84570302 0x360631786809aff 0xfa4432810f1361 0x181430181e30402) (w 0x360e3158b151152 0x226c4af807f1ab5 0x118422e84570c1e 0x361e31586049b0b)) (q (w 0xa746a98391118e 0x226a6c4c2dd106e 0xb6c5b58d8b910e 0x3624467895f053a) (w 0x362622e845708c2 0x219417281190611 0x22a46c381e30402 0xe444638d89162a))) (q (q (w 0x354c41b4b158c56 0x18ac14e8b150c0a 0x355a58ac391118e 0x187c6a9c61d082e) (w 0xa7445f8675106e 0xb846c28b6a9b0f 0x115c14e8d87119e 0xe44463846108ba)) (q (w 0xc1a6c2c837162a 0x1b944694d8786f6 0x3636089851c9b13 0xb6c5b586131b15) (w 0x257c16e88cf053a 0x115c2308b151b0a 0x213c1c888c708ba 0x29963158a648723)))) (q (q (q (w 0x2c560878a951215 0xa745b5c3430739 0x362e1a1884e9b0b 0x6341d04d8f873a) (w 0x352e3158d4a9b23 0x364e1c8834310f1 0x365631585990dc9 0x22d46ca836f11a5)) (q (w 0xe741d1835d032a 0xe4443c829d1b26 0xe441b788789b27 0x1a940b6851c9b2f) (w 0x15c41a18a170746 0x1b7c37386e5119e 0x18ac1ae8d9711a6 0x2dac1c88879053a))) (q (q (w 0x36661c88879053a 0xe461c88d8510f1 0xd746cb8d5f11a5 0x364c4548d990722) (w 0x118422e862b117e 0x97c13185e88723 0xe461c8884e9abf 0x29e26c2c62b1925)) (q (w 0x31826c9c2e705d2 0x1c143b24d9798aa 0xd1c4914d9987f2 0x367607e83169b37) (w 0x18ac36f4d9f86ba 0x368e0d383a09b43 0x1b7a6d2c7250e6d 0x36a63158da786ba))))) (q (q (q (q (w 0x3226d5c0810435 0x1cec3d04dad813a 0x10426d8c65d1b5f 0x71417b4db380ca) (w 0x36de32689229b6b 0x36e631781cd15f1 0x14826ddc6b10d89 0x36f626283ef1952)) (q (w 0x1cba6dfc1c50461 0x370e6528dc18e06 0x94c12489f50785 0x1aa440f49f58722) (w 0x18c44914dc591b6 0x12fc34346318c66 0x1ff45fa8a749b8f 0x2fd60e6862f05f6))) (q (q (w 0x1c626e4c05f0821 0x109c0f581830056 0x311418581330262 0x2044328107151e) (w 0x20dc44d835d070e 0x1a64447860f0dbe 0x18ac374869d0966 0x267a6e5c3910c52)) (q (w 0xfbc4544dcd8c56 0x13d403e8d85084a 0x12cc22e84570f8a 0x33a42da4dcf9136) (w 0x22d455c818f06ba 0x213c1728dcf09e2 0x1a7425986990c2a 0x231c1c886290c56)))) (q (q (q (w 0x1ba46e688651b96 0x359e6b382169ba3 0x36844cbc35d132d 0x37344328dd1106e) (w 0x36866e588c70dd2 0x22fc30681e31acd 0x12cc58e83e90102 0x226c30888370d3a)) (q (w 0x18ac1c886990c1e 0x29f26b3c8cf0c52 0x17d45bb842500ee 0x256c52888e5060e) (w 0x2ee26e5c2e50c3e 0x374e0788dd181d2 0x22d46d088f311a5 0x22a26eac8cf10f2))) (q (q (w 0x3f42b8857b0a56 0x1ec0d281330b6a 0x10d427788370f8a 0x12cc34c8615085e) (w 0xe44314862b0d3a 0x10d61ae8b3a885f 0x32d43f281ab0792 0x13d44328319109e)) (q (w 0x368446988b5085e 0x18a4315869d08ba 0x10bc30d84570722 0x368446988b51baa) (w 0x233c315869910f2 0x1b4a6eac3910c52 0x17d4357800b0a8a 0x4c418486b101d2)))))) (q (q (q (q (q (w 0xfcc2ed83d7020e 0x1cda005c2e507de 0x2c45f454594fa 0x234c2128427109e) (w 0x1f446384b31b42 0x13ac44d84f10f8a 0xe44314862b0d3a 0x375e1ae8b3c8017)) (q (w 0xc6429989f50a52 0xfa41f788a90c36 0x1f40058865084a 0x13ac278889b0f8a) (w 0x12cc6b388c71baa 0x18a431586990d3a 0x21e46d088d30722 0x33543e2400b919e))) (q (q (w 0x12cc20184ef1152 0xbe412f873693eb 0x1dc0938a7d1242 0xdcc21282e50c3e) (w 0x78c4ad830906f2 0x18ac42782e50c0a 0x27d444d83e90966 0x18ac1c8869b1aee)) (q (w 0x27d66d088d30c52 0x2ddc3b585530b5d 0x4040974cd58c3e 0x176c357876901b6) (w 0x15642bd8b77117e 0x6942db85b50aa6 0x1ac430f84ef0f8a 0x18ac1c8869b0966)))) (q (q (q (w 0xd3469f4d678c52 0x248c5028bf09a7f 0x2e846e583731a7e 0x187c2ed86af175a) (w 0x22fc3588d2705ca 0x213c1728d671136 0x18ac1c8869b0966 0x231c6d088d30c52)) (q (w 0xb9442749f593ea 0x6942c185b49743 0x1a6c25984ef0f8a 0x2fc6314862b0722) (w 0x180c04083e90849 0x349e3158a65106e 0xbf2503c57b140d 0xf5c2f286fd01d2))) (q (q (w 0x17ac0338dbe9a7f 0x78c5004d67884e 0xbdc1738311140a 0x176c31e8d670bca) (w 0x154c2ac88bf0722 0xf0419989090d8a 0x213c65a87e50356 0x10d435883910632)) (q (w 0x34fa6b3cd27118e 0x86c0f48cd50df2 0x7344db83d315f2 0xfcc04084270c3e) (w 0x36844698b1d07da 0x213c45f88cf10f2 0x13d46b38837016e 0x349c463845708ba))))) (q (q (q (q (w 0x18ac1c8869b0966 0x234c5f8889b0c52 0x22d44fa88651b42 0x115e46788790dda) (w 0xba409880dd0d5d 0x109c1eb86fd01d2 0x6ac4cd82f881bb 0x1bf43e280e905d2)) (q (w 0x335406e807700fa 0x1ac41c883f307da 0x1f9446385db175a 0x335227ac8d3196a) (w 0x1bc32a8ca50e5a 0x2eb427a84250bee 0x234c21a88c70bb6 0x1abc074876889eb))) (q (q (w 0x1dac502832905f2 0x154c31e88dd0da6 0xccc48486c50b52 0x131c3e281ab0782) (w 0xc6450384f5096a 0xe4430f8865086a 0x176c5d6820b0d62 0x234c65a87e5118e)) (q (w 0x22fc42788d311e6 0x1bb445a8da10c22 0x13d60748d1e8653 0xca420b85ef0c35) (w 0xb9c17b499b919e 0x1be637c8ad513eb 0x2ddc027876107f9 0x2c7c09983d30af6)))) (q (q (q (w 0x6945968b87163a 0x2b4411a86f9098e 0x266c45f81cd0436 0x234c358861f109e) (w 0x20437688b51b42 0x21e422b8329106e 0x19543694329919e 0x3c41ed46f98afe)) (q (w 0x2b4456a499b85f6 0x26d459b81a5140f 0xb9c17486fd00ea 0x234c30f87571336) (w 0x73446788791b42 0x133c2a98cfa9337 0x1ddc66a8b770ed6 0x1ffc31d863d1336))) (q (q (w 0x187c0e684fd15f2 0x368446986b10df2 0x231c42788cf10f2 0x185430788bf106e) (w 0x22d422b83291136 0x233c43c800b0dda 0xd0c4c6839e8017 0x15c442783298c56)) (q (w 0xac59344578b6a 0x1cfc5c382c29337 0x154c19487470ae2 0x8d45d68afd1a5a) (w 0x187c10588bf0bb6 0xd0c1d1839f04fa 0x34f2194c00b034e 0xf725f8c61f06c2))))))) (q (q (q (q (q (q (w 0x2fc266ac7050eb6 0x26d4099813501aa 0xca441b80810556 0xd0c1d1839f04fa) (w 0x1bcc427800b034e 0xca600583930b4e 0x181443281e31355 0x2fc6315861114ca)) (q (w 0xbdc15582e71a79 0x26dc0e683a304f6 0x35430f8343136a 0x213c04081350266) (w 0x231c5f88837117e 0x2c46781a70652 0x4cc58c80dc8653 0x90439f82c300fa))) (q (q (w 0x2c8c1d18ad10e6e 0x1b1431e85db0c3e 0x340a06ec6b10686 0x8d46874bf18686) (w 0x349e2c28d1e99f7 0xfbc27f85850a35 0x234c5f8884e9a5b 0x233c69ec8b50dce)) (q (w 0xa406a8d0e9a7f 0x4d41a3805106da 0xe8410d8b230266 0xadc0d183a313be) (w 0x12cc2788b1d0f8a 0x1e426b3c0810c3e 0xaac10d4d778e02 0x2b5c2684da18392)))) (q (q (q (w 0x2c1948d3e95af 0x115e0d384568653 0x12cc27588b50de6 0x18a431586150d36) (w 0x34fe44d83930722 0x4cc58c8a6109f9 0x36fe45f884f034e 0x1acc2a98d8b0d8d)) (q (w 0x2bf46df807b15b2 0x115c45f85db0936 0x2ff26dfc1a70c3e 0x2c5c34d88a90966) (w 0x1bcc6df88c70c1e 0x18a431585a7034e 0x20dc44d83930722 0x29225fec8cf1a7e))) (q (q (w 0x34f269fc1ef07ee 0x2c467832917fa 0x22d427887c48653 0x234a5fec1a70346) (w 0x13ac45a8457085e 0x18ac34e84b31136 0xe82217c3910c52 0x1f1446982b71b52)) (q (w 0x1a745fe84f11ace 0x10bc1c886290c56 0x1564248876a88af 0x22d42db85b50aa6) (w 0x35401586fd08ae 0x109c0998135009e 0x187c2178b1d0102 0x18ac34e8bfd0966))))) (q (q (q (q (w 0x213a217c3910c52 0x373c46980dd81ba 0x226c5fe84b309e2 0x22fc30888c70c2a) (w 0x1a6434e842f106e 0x233c314862b0722 0x15c406e8b8888af 0x22fc22b88b50b6a)) (q (w 0x1854308889b118e 0x12cc5fe842f106e 0x18ac19486990d3a 0x2c46783910c52) (w 0x109c23685b68017 0x2c1445f40dd897a 0x1bc37d873e8653 0x1742217c2c300ee))) (q (q (w 0x14fc46e44578a72 0xe54328849b1246 0x1a1c69b86c3066e 0x187c3178a170d02) (w 0xae445f86b112da 0xae44a888370016 0xc721cac00b106e 0x187c6a98d571af2)) (q (w 0x18a600588370cea 0x233e500820d15f1 0x2e26245864f0d09 0xf025fecd550015) (w 0x1f941a981af0c52 0x248c38085570e96 0xccc43c83910c3e 0x18a41a6884e8c53)))) (q (q (q (w 0x1a1c1918469117e 0x193c5fe86c30d8a 0x1b4c1ae88c70ca2 0x2c35888dd13d6) (w 0xcf41a889228c53 0x14fc32884691a62 0x1b0c36286810d0e 0x187c3148b8917fa)) (q (w 0x2c45a83950d62 0x1fec1788bf48c53 0x161c4548533117e 0x1b0c2a0855706a6) (w 0x1b1419187010e96 0x187c41b800b0d62 0x2fd604084269713 0x11b41a987fd117d))) (q (q (w 0x1d2c5c487670abe 0x237419187390e02 0x34dc15782a30c3e 0x2c35886c50d86) (w 0xcf4698474b906e 0x34f630f8b899246 0x14e46a9c4ed0ba1 0x11b42348bf51136)) (q (w 0x1d2c2b8853f1a7a 0x34dc36186c51afa 0xabc3e281b117fa 0x1ac431482bb0546) (w 0x2c41b839510f2 0xa0410c4395916a 0x1cdc0f586fc8c53 0xf1c0d587c483d7)))))) (q (q (q (q (q (w 0xd1c12f887914d2 0x273c1ae83231246 0x1bbc1c8861f11ba 0x34dc33a85a70d9a) (w 0x1b1419985590aa6 0x2ff4361855d0fca 0x213a3a5c6b10016 0xa8c15789230676)) (q (w 0x15643a585a90d0e 0x1b0c69b86c50aa6 0x187c1ca86b117fa 0x1bf21cac8370016) (w 0x1b439b8cd90a02 0x3404595810900ea 0x187c315818d06d6 0x3654454474b86ba))) (q (q (w 0x32b23a5c35d0e96 0x34c24e7c62b1b4e 0xe8c35984690332 0x1d2c1a3896d0d96) (w 0x12341ca88d30c3e 0x20dc5fe86870d02 0x21923a5c8b50016 0x36146e688a9139e)) (q (w 0x1d2c43c49cf8dd6 0xe5446988b5139e 0x22d44e788791b1e 0x21e415c839511a6) (w 0xe544698837139e 0x26323a5c00b116a 0x15c41ca88d30c56 0x1b0a5fec74b139f)))) (q (q (q (w 0x363a6aac6b30a7e 0x1bac36e4bfd97fa 0x18ac5fe8d6790f2 0x1d2c2b8839511a6) (w 0xae46b34bfd916a 0x22d43a5857117fa 0x234c41b800b0c56 0x355c45f474b872a)) (q (w 0x63c2da84c5109e 0x2c3a588370c3e 0x355e622886497fb 0x359e081810d0e09) (w 0x2ff26bcc0750df9 0x357443249cf939e 0x368c43c86e5070e 0x18ac5fe8571139e))) (q (q (w 0x273e3a5839511a6 0x2ff635a833b0d89 0x12e433e8d8f9246 0x16cc2da88f50aa6) (w 0x1d2c30f884f031e 0x20dc4e782af0546 0x41c5404da78016 0xd741c38865031e)) (q (w 0x21e46d385710dca 0x234c3a589cf0572 0x2c3158837072a 0x1d2e3288736872b) (w 0x1c6241bc25b1245 0x12428089cf8046 0x147409783430692 0x4241d18a818a42))))) (q (q (q (q (w 0x1bf26d3c18d1a02 0x4bc02485010046 0x42439b85210a3a 0xacc30f8d011656) (w 0x369c1cb800b054e 0x424540839e9b4f 0x2a066d3818d1a02 0x184c1878063081d)) (q (w 0x117453282011a96 0x36a63758dcc9b4f 0x369c4638bd711a6 0x2c45a83950632) (w 0x369e54088790a26 0x1d1c45f8af11135 0x7dc303872b0c26 0x18ac4f58c03118e))) (q (q (w 0xe54105800b0c3e 0x204a601c6a503c6 0x17a4340825b005a 0x22fc3178a171576) (w 0x234c4f888c70bea 0x1aa427f85011806 0xa0402883e90d4a 0x148428e890303c6)) (q (w 0x369c432810f1936 0x94c40c824906ba 0x353a124c00b0c3e 0x2a0443c8da711ba) (w 0x32b443242538492 0x35fa124c24904a6 0xc6418783c101fa 0x285c199836f10f2)))) (q (q (q (w 0x80430988bf1136 0xe444f588c714ca 0x234c358800b072a 0x22a445a835d1b2a) (w 0x362c1cf42538492 0x234c4fd8879031a 0x92445488b511ba 0x237c432425384a6)) (q (w 0xd746ca88d304a6 0x204e12488a9116a 0xc1a40cc6131b05 0x27c651380fd1742) (w 0xd1c532c2b30739 0x234c2cc89f09503 0x92445488b511ba 0x926409825310ca))) (q (q (w 0x226c29084c51951 0xe546a5881907d2 0x331a129c00b0492 0x18bc50b86c30646) (w 0x193c40c88bf1136 0x2f5c36988c70ca2 0x9241ca861f0d62 0x11742d048138016)) (q (w 0x234c1ae86e508c2 0x118612485a70c56 0x23c0d58b5d12e9 0x1f9444d87c50a6a) (w 0x2e0c25984c50996 0x11843e2c18f0b6a 0x204c46986df0dea 0x1174127862b06ba)))))))) (q (q (q (q (q (q (q (w 0x169c1ca86750722 0x3362230c00b0492 0x1a9c35282f9024a 0x2b0c19986c5109e) (w 0x19d41c8862b0302 0xc64124800b0b4e 0x255a3f2c387072a 0x16d447a8afd0aa6)) (q (w 0x356437a87e50b66 0x176c57c8abb005a 0x231c6de88bf0c5e 0x19d430f88a904a6) (w 0x118446e88d30b4e 0x3262129c00b0492 0x1f1443c47e5834e 0x1184129884f0fca))) (q (q (w 0xe541c8845d049e 0x231a127c00b0492 0x18dc40c8b010652 0x248c44d80230eae) (w 0x4cc2a984b90ed6 0x16d447a8be9025e 0xddc08383710b66 0x9241ca861f031e)) (q (w 0x357412788650016 0x2672124c24f10ca 0x11a4342424f8aba 0x187c0cc83971a62) (w 0x11c433f42538016 0xacc67e832988d2 0xdb41b182530746 0x162c005861f0da2)))) (q (q (q (w 0x1bf2129c2490b0a 0x163c469445d87e2 0x1f16153892288c3 0x204e02480471361) (w 0x9043954819821e 0x11866d4846092af 0x21e445488b50492 0x11a433f4975831a)) (q (w 0x328a4d8c6350d86 0x161436889b11396 0x92430f86b10b16 0x1b8a4f8c9070016) (w 0xd744f888d30dd6 0x21e44ba8865120e 0x9242b8862b031a 0x25d642788a9116a))) (q (q (w 0xd746c482531211 0x15c43158343073e 0x25d442788a90492 0x94c230887884a7) (w 0x94e45488b50492 0xc6c1a18db5044d 0x19c37186eb10f2 0x4cc1ae88d303c6)) (q (w 0x43c48389f10612 0x25d4129886505ca 0xe4431588a9109e 0x22d41248571072a) (w 0x122c248842084a7 0xe564ab81f68723 0xdf41ba89b11245 0x1ac4005861f0da2))))) (q (q (q (q (w 0x118612485890b22 0x285c6538d3d0d85 0x2b6c45f889b0c5e 0x1b5447c8651118e) (w 0xfa42c8858908c2 0x2c12485710a52 0x272c45a85330d62 0x213c129800b0d62)) (q (w 0x21e41a18c6a8017 0x36146ca86eb06ba 0x94c427800b11a6 0x160c124400b916a) (w 0x1ce2230c00b04a7 0x362230fc36d06c6 0x15c4315835d04a6 0x2b12129c00b0492))) (q (q (w 0x11844698d570c56 0x213c12987e510f2 0x2e12485710016 0x248a124c35d1455) (w 0x15c446f42538c7a 0xbf40e3885688c3 0x213e0f1830a8c57 0x1a72432c03902d1)) (q (w 0x1a8c2fc487989e2 0x22a632489eb1137 0x21aa45ac48d1245 0x2e0245fc1191206) (w 0xa142fc48c78ab2 0x83417b48d38502 0x248a106c39d12b6 0x14b20dcc1b90976)))) (q (q (q (w 0x101429749578b46 0x27c60d48c4a92eb 0x2e063b381c90e71 0x2e0e036810d0261) (w 0xfec02480510431 0x125c24586849743 0x328e084812e9807 0xfdc28f4ca9831a)) (q (w 0x1aba663cd670e0a 0x124c50845438a86 0x34f631e86c499b3 0x85c10d827b03f1) (w 0x353e02882169a97 0x23326abc6b50d89 0xa741e34d598cfe 0x35fe12d86869abb))) (q (q (w 0x1a1a6c1c5f50615 0x1c0c1774d85857a 0xcfc0e882fc85df 0x34f61a38d3c9b13) (w 0x362e30784eb0871 0x1cda6cac3371aad 0x290449d4c95992a 0x814304493b9152)) (q (w 0xe140e182549483 0x2c18983150702 0x189c31286ae9b4f 0x36d65a188bc9b53) (w 0x19fa6dec72b1a95 0x1cda6dfc4890926 0x18846bd42a18542 0x2aae35c8aaa9b97)))))) (q (q (q (q (q (w 0x86a6e6c6b7089d 0x71c47b4dcf84ba 0x1b5a47bc1cd05ca 0x1a0a35cc6b90646) (w 0x1a0e15182190506 0x2c1c387f91269 0xabc15187369bab 0x37566ea83169bb3)) (q (w 0x27d2150c2ad0541 0xdac39b49f58676 0x1246a74ddb86c2 0x13402282169a9f) (w 0x17f26eecd4f0a3e 0xe1c3704ddf940a 0xfc403884229bc3 0x378e130821a80e3))) (q (q (w 0x238a089c1131519 0x2c12a48e38016 0x25de005897684ab 0x25a24ffc00b13fd) (w 0x2c50549698016 0x24d600589349417 0x220a510c00b1441 0x2c14448838016)) (q (w 0x4e00580128513 0x279a511c00b1445 0x2c53d49e78016 0x66005801894f7) (w 0x21fa00ec00b0039 0x2c5a6487f8016 0x2d360058b5e951b 0x2e125afc00b16e5)))) (q (q (q (w 0x2c5f04b738016 0x25860058960970b 0x302a5a3c00b168d 0x2c6034be18016) (w 0x2476005891c980f 0x350a3d5c00b0f55 0xc04357400b8016 0x197c15186868603)) (q (w 0x4c3eb4c0b8cfe 0x379615c86869a87 0x379e141828114a1 0x248a560c7011581) (w 0x9f439c4de986e2 0x7400c87a49bd7 0x23c21d4ded8026 0x1bac37488b69bdf))) (q (q (w 0x338e0d88ce29be3 0x147a305c6110c15 0xb946614df387d2 0x37d635a8ac09987) (w 0x350a6fbc66913fd 0x238a6fcc01d0032 0x37ee1e283cb059e 0x11ca6fec0450849)) (q (w 0x743be40998132 0x24741e444738026 0xe0448e4dff91c6 0x1b2a700c3cb078a) (w 0x1a9c17b4e038686 0xcd419f87389c0b 0x38261a487ce9c0f 0x147a705ce050d8d))))) (q (q (q (q (w 0x191c3714e0d87e2 0x383608d8e0c9c1f 0x1b92708c615181d 0xcdc1cf4295852a) (w 0x385631785ec9c27 0x385e0e189e10629 0xf2270cc0e102c5 0xd5c6ff4e1b91c6)) (q (w 0xd563758dfb06aa 0x32ba6fdc0690265 0x60c0974dff8212 0x176c6524e1d8212) (w 0x220c1678bfa9c3f 0x387e3958e1e97f7 0x1a72710c4a70db9 0x6400f4e238cd2))) (q (q (w 0x30b2712c013003a 0x185434f4e278dce 0xb4c34c4e2989d6 0x11ca169c6110cc2) (w 0xe0412a44738032 0xd9415383a08d33 0x38b614081f69c57 0x89a34cc3850d31)) (q (w 0x194436a4e2f83c2 0x38ce13082f69c63 0x187c36a86790739 0x1ac41a186c51396) (w 0x38de26c85d49c6b 0xe724b0c6ed12c1 0x19443404e3995a2 0x38f6396876a9c77)))) (q (q (q (w 0x108271fc33305f1 0x17e44624e4188d2 0x189431181e30402 0x282c16389fe9c87) (w 0xf8421d4e459c02 0x37044c54e4789be 0x39261318ac09b83 0xfd409c4e4b850a)) (q (w 0x393e12483109c9b 0x4ba728c6991265 0x19245064e53821e 0x39560d583c0941b) (w 0x17e272bcad11c75 0x354272cc64d03e2 0x15b400e4d518c6a 0xa0c36a4e5b8aca))) (q (q (w 0x397e6148d089cbb 0x88e1128223019d 0x3912730c0471a11 0x19a44bb4e63835e) (w 0x1ec2732c9ff06ae 0x39a60998e6780fa 0x38e2735c181035a 0x1bc0984e3986da)) (q (w 0x39be32386069cdb 0x347a65fccbf0dc9 0xc646464e7187e2 0x39ce6bb863e991b) (w 0x39d60d284cb0b6d 0x376a1d7c3af0621 0x13942ec4e778dfa 0x39ee27086a09cf3))))))) (q (q (q (q (q (q (w 0xd52731c3191cc5 0x7ec51d4355835e 0x28ee5128de1133e 0x39f60e081c30451) (w 0x39fe1fb83f51a3d 0x39ba740c1f31a1d 0xb2412a4e6f87d2 0x36940eb42c985a2)) (q (w 0x1c2e391870a9b4b 0x2fb2741c2a70d0d 0x9417e4bed857a 0x23de0e588f69d0b) (w 0x3a1e252849d0ba9 0x24ea744c05f081d 0x17a249dc51d01fa 0x6944bd4e8b839a))) (q (q (w 0x33760d28cdc92f7 0x1bfe18886ff1801 0x1a7a746c6630c0d 0x1843044e8f8cc6) (w 0x24dc48e822e9d23 0x34bc02a8092926f 0x4c00c87869d27 0xc645124e95803a)) (q (w 0x10047464e978fea 0x3a3e26a8e8e9d1b 0x39ba615c6631855 0x12ec2da4e6f83c6) (w 0x3a6e03681329d33 0x36da74ec2a71c0d 0x71c17b4db78c96 0x333e29b8cce9d3f)))) (q (q (q (w 0x2b72746c60f1d19 0x183c6154ea188da 0x161e27f85869857 0x2582700c3191c01) (w 0x1ba44a24961835e 0x391618c8e44928b 0xeba51dc3191475 0x18846a843af877a)) (q (w 0x18c63108630877b 0x20526a8c6231b6d 0x1ba4732481583e2 0x251618c89449b6f) (w 0x4d2732c08112a5 0x3a960d18ea380fa 0x4ba5d3c067174d 0x36bc32f4ea78332))) (q (q (w 0x3aae0e582fa9d53 0x165443f801d1a85 0x1cea6a1c59b10ff 0x2082756c2b3054e) (w 0xc425a7c1c3169e 0x3ac61008eaf926a 0x16d2759c5951721 0x2044114eb5883a)) (q (w 0x3ae617482fa9d6f 0x362417e81d31081 0x3aee086851c9b13 0x144275ec1ab1415) (w 0x20409a4ebf8076 0x18ae13c862a9d83 0xe82761c33516a5 0x352a74ec39f1d3a))))) (q (q (q (q (w 0x14e44034ec58396 0x27407c8168900f 0x98412c86869d8f 0x33d61008cf49d93) (w 0xe7a765c5871809 0xd040cc8ea71b3e 0x13fc35b85469d9b 0xd2c39c45478b0a)) (q (w 0xf5c49543398672 0x1daa1a5c1d30fee 0x147451b84ff15e2 0x2bc623a83e69257) (w 0xbe2767c0270bd5 0x191c3064ed185ce 0x3b4e290891907d2 0x33cc3238d751629))) (q (q (w 0x213e087884f021e 0x9026bac4ed0885 0x342439585011b52 0x206412f832303ee) (w 0x254c4408281004a 0xb9449089070612 0x3dc3eb4ed5821e 0xbf412c83a29daf)) (q (w 0x1442904ed9867e 0x245276dc11b0612 0xf4441449159be6 0x10941e98e709be7) (w 0x124c59f4e71884e 0x2cfe2908919146e 0x36f276ec06f0265 0x6040994dbd8df6)))) (q (q (q (w 0x3b8609584269dbf 0x108a771c75307b9 0x43474d4ee588ce 0x3b760868edc9dcf) (w 0x211a774ca4f107d 0xa144724eeb831e 0x2cfe59f89190a3a 0x72776c1a311f9)) (q (w 0x48c18b4eef9286 0xe401980c88247 0x13fc28e4ef187ce 0x1d2a77ac5851de7) (w 0x12fc34386850c72 0x28da31cc76b1bb2 0x36323a5c6fd022e 0x2a4c5844d8d8a02))) (q (q (w 0x1eba549c8f50b6a 0x62584c2b9057a 0x2a8a77bc4750942 0x3942884aa38236) (w 0x20a44e882fc9df3 0x2d2e39d8b4a9df7 0xce407580f30e05 0xbf41748adc8673)) (q (w 0x3bfe0e88bb89dfb 0xc22780c3770729 0x3752781c2e503da 0x146a782c7f513c2) (w 0xfbc4154f078d52 0x3c2608c85211aca 0x2b52785c4ff089d 0xf443fe4f0d84f6)))))) (q (q (q (q (q (w 0x1fe03f84248ffb 0x3402787c5951859 0xf5c2f54f118102 0x65c47e4f13839e) (w 0x3c5e03e8d009e2b 0x279278ccd090611 0x37fc3e94ceb99d6 0x3a5e0e18e969e37)) (q (w 0x2c544f2835d1c1d 0x134c2e74e0f821e 0x3ea78fc5391e3b 0x137c2e74f2181be) (w 0x19cc34e4f238a72 0x2c2e18c8b0a9e4b 0x21ae43586ad15d5 0x43c70785710a41))) (q (q (w 0x2d4c6ee87029c1f 0x1ab417382e90056 0x2b84535882905fa 0x156c2db4f27839a) (w 0xa7c1d0455b897a 0x3cae2ed8afc9e53 0x65461b4f2d95b2 0x3a3e3078e8e986f)) (q (w 0x34721b6c36d1e51 0xa740674f2987be 0x6260c487d09e5f 0x24ee4f586a51275) (w 0x1d2a798c0fd0625 0x20a23a5ca370222 0x3bf60e68a6b1dfa 0x2a0a799c0751acd)))) (q (q (q (w 0x1d44da4a8380ea 0x192c1fa890e9e6b 0x3ce658788d09e6f 0xd161a282ab0745) (w 0x196a79dc6470d35 0x239479ec6d3050a 0x1bdc3a948e58d4a 0x15cc2aa85b29e7f)) (q (w 0x3d0e73f8cf89e83 0x1b627a2ca4f1075 0xfac4954f4786fa 0x188c4a688c49257) (w 0x18843118d589e93 0x1d1c1418bbe9ab3 0x2efe7a4894d1496 0x1094210802707b9))) (q (q (w 0x3d2e1f78e0e9e93 0x3c47a6c0e90e09 0x16d420e85209e9f 0x17c62f886ae9ea3) (w 0x1e3a7a9c7630e5d 0x3b3a7aac087011a 0x179a767c9b503a6 0x9c2f64f57805a)) (q (w 0x3bc7664f59804a 0xba40868d189d9b 0xbe40978ed905fa 0x4d268cc34101de) (w 0x3bc68c8e859d0a 0xe041884d198682 0xfbc4be4937926e 0x3d766b3875a9eb7))))) (q (q (q (q (w 0x12fc0f7802d19a9 0x3d6c58e89df0436 0x7be1f7880f0102 0x10e266ac4a9019d) (w 0x383a7afc44300b2 0x1b3c1804f61911a 0x2a54575430199e6 0x135427080128d9f)) (q (w 0x27864f08316952b 0x14825b0c07716c1 0x2a6a679c10d07ee 0x203c6e14a9b8a02) (w 0x6b46a94dc387de 0x34660cc8d189aa7 0x3d8e08683f713c9 0xc0e4f283030bf9))) (q (q (w 0x2c544f286d10a41 0x166c7594f65821e 0x3d9e3548dc29d67 0x3d9a435c10f10d5) (w 0x3404575806f00ee 0x1d744d64f678212 0x3da6395872f0df6 0x4ca7b5c8d910c1)) (q (w 0xcc27b6c1090306 0x1942074f6f8702 0x14827b8c6030c0a 0x26b4381492b9256) (w 0xa0c0fc49ad8eba 0x34ac19c8a6a83f3 0x3dce380873c8673 0x1a1c33f82b31d51)))) (q (q (q (w 0x14dc29446318c62 0x1ba44894f758b32 0x21327bcc3871eef 0x189431085e9039a) (w 0x23446188835117a 0x21327bdc8c510c6 0x21dc3138621179a 0x3dfe0d685d49efb)) (q (w 0x2f327c0c9ff0785 0x22f27c1c6270c42 0x184c3044e8b9d16 0x16645134f858806) (w 0x23342628d589f0f 0x14c436d86069ab3 0x3dec5e688768db7 0x3dee42686270c42))) (q (q (w 0x17da7c4c59915b5 0xfa47c5c6250c46 0x37027c6c5990a52 0x14cc7c64dc18102) (w 0xfcc0748dc09f1b 0x17dc2fc812f0266 0x8f429a8899109a 0x63c07e86250c46)) (q (w 0x1de40108f8d1166 0x3dec431811d023e 0x21da6e0c8a711a2 0x20d47218c8d1f06) (w 0x218c3108af9039a 0x3dec6e088bd109a 0xfa42974dc191a2 0x189431185f71c87)))))))))) (q (q (q (q (q (q (w 0x12420d8adc9f07 0x3a40998b43121e 0x63c45e884d025e 0x22cc6e08f8301fa) (w 0x229c31184491f1a 0x14a245ecf7b11a2 0x188c2fc4b438a66 0x1bb46294dc18c4a)) (q (w 0x6bc432851098a7 0x21341a787e301f2 0x1de41b788770666 0x1b542968551023e) (w 0x189c31086c51b96 0x4ba313cd290c46 0x189a432c17102ea 0x218c45388bd0a66))) (q (q (w 0x372e1b78c988c4f 0x22f43138571161d 0x1b342c18f388c4f 0x189e45e86271166) (w 0x22f60fd82dd1f01 0x3c1a0f5c1e503d5 0xc22783cbbb0916 0x3a407881eb14fa)) (q (w 0x41c0974f7b85ca 0x4cc5c684249f03 0x3fc0828704971b 0x4cc4da8f83889e) (w 0x3e3e18c89329f1b 0x3e460c6818b0f69 0x14a27c9c5951bc1 0x9ec10d4f9587fe)))) (q (q (q (w 0x26de0e68081136e 0x8ba78ec5971e39 0x4c2049cd2f0126 0x70c0e0822700ce) (w 0x165c29b8f949a5f 0x3e6653c82189f2f 0x3e6e4ca89fd1055 0x305a7cec37d1c61)) (q (w 0x2d1c6c54f9f80f6 0x4c5c88ded079a 0x37b629b8019003a 0x3e8624e80190821) (w 0x13ca620c5971881 0x1b9437084a10d16 0x19ac20486028d17 0x47c08e83cc9f47))) (q (q (w 0x18dc3178d329f4b 0x4cc011812e9f4f 0xd1c19b8cfc9f53 0x304c57787369f57) (w 0x21c45f4887a9f5b 0x6c40674faf90da 0x3a7e1a68e9e9f63 0x4cc02380490bf5)) (q (w 0xa9c56c4fb39632 0x47407142a5854a 0x3ede57383a09f6b 0x4cc17580471a1d) (w 0x3edc183830b1f52 0xf3c2944fb7951e 0x2f0437986a09f73 0x37d436146f38c22))))) (q (q (q (q (w 0xd9c6854bc18d96 0x34361a18d0c9beb 0x3eee35a86b30779 0xf127dec1d9044d) (w 0x18221e2c1af13fe 0x3efe40284030386 0x3f062cf859d1bf1 0x1cda73ec2dd1cf9)) (q (w 0x36fc12c83f90ec2 0x852521caf91486 0x3f0e0e48af904ba 0x35427e2c1c30c19) (w 0xb943f84fc78d66 0xd0c3f84fc9860e 0x13fc29f851a9f97 0x39062368e409f9b))) (q (q (w 0xe7a7e7c4711a61 0x16645a14fd18692 0x19fc317880c9fa7 0x3f162018fc49fab) (w 0x179428885510d95 0xfb42104fd787a2 0x167c2314fd99776 0x12444914fdb8b3a)) (q (w 0x3f7e2088b429fbb 0x10427f0c4110a61 0x134c2314fe3893a 0x174c2eb85630ad2) (w 0x283e2b48a0e9fcb 0x3f942cd859508c6 0xccc5e54fe58dd6 0x208437a86e29fcf)))) (q (q (q (w 0xd742b886470da2 0x13142d386751faa 0x1b461c981a717d2 0x15643608ab31245) (w 0x69c1cf88171c26 0x368c15382b30a7e 0x69c2628be914de 0xfac29046d18da2)) (q (w 0x384e67b860c9567 0x187405e820b057d 0x124c39f8605084a 0x354449182411022) (w 0x8d413f864717fa 0x154c31786870cfe 0x70c33a87d70ab2 0x1b442628417102e))) (q (q (w 0x5c008801b0efe 0x3dce7b982be817b 0xcec343867f04fe 0x2f42d74fe98c5e) (w 0x15f405ec4c517d2 0x1f43a282be9fd7 0x15645c6844f0102 0x1d162b888170b56)) (q (w 0x1d147f6c18f0b6d 0x4400d8feb0f3a 0x8d46aa86d1002e 0x19fc13f80bd092e) (w 0x1dfc31784c50d0e 0x2f600b80110036 0x17da368c1210a61 0x14723a2c5f91766)))))) (q (q (w 0x20146b38bb39a82 0xf6c29a875b0eae 0x15641e886a90a22 0x29d42f685e90aa2) (w 0x2eca7f5c801102e 0xf6c4028757021a 0x1a942ac8ea10a6a 0x264450b86cb1fae)) (w 0x3c40748feb05ea 0x200440b862f0fe2 0x5d9c0e5017a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2474716443648698470507902916509702),(3,9408924968811891458255),(4,8302025743298712903840),(5,9408911456361258516642),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(46,13825794191),(56,391853304319385607),(63,360328107062009873),(69,7969930299079226695813),(73,574464631308591724591334948998),(76,32644391690834856225513489),(84,66498484113164671900614789),(94,89617781760073),(110,436891499951816712),(137,47832917008403),(145,7896062248093343694982),(156,32039412254162035220389915),(157,569520428081633533429688893576),(189,423372451980943379),(196,85768416952353),(206,292766964349378577),(207,53331213131793),(208,53332622712861),(219,1837528577726980174),(220,2150175605558518084890146145402897),(221,68010194889103056108527801),(222,1148550411701723343),(223,67076987953229),(234,10773132750418941878276),(235,10773348923201055662084),(237,11544101029),(238,94569275629700),(239,11275640964),(240,11544076420),(245,262460819782225059435908317188),(247,34155954883800254745280553),(250,10846928735012546469894),(251,10847144907794660253702),(252,10847185470978571689990),(259,8560329690579020873862),(260,1035923583082487942),(262,19647332235249081842548777),(273,70427603671345663134802062),(282,6778396717),(284,572019280922140745),(288,1769972931565568044),(292,12818833495),(295,6510329885),(297,269902968825080357342985797678),(298,102266259734690),(309,9445800424966601416864),(323,1035925232349929606),(324,77077913371508819166044296),(326,1144046262788145329),(330,1148548761762783375),(331,131403989049519),(336,14610298719827592028177),(338,2150158271677774314972788417765423),(344,152464114477142015958780081212151097073710),(354,6510313559),(356,837766848812695697),(361,77380661380311127124451497),(369,5192891141994123632034088530215056),(375,17531416866987303042596868),(384,314470019054515717622022332438),(385,4058747614811174461495),(386,1080987069898621072),(403,32644391618763516815966236),(404,62129789706317),(406,105565801250971),(412,262473815661025964751375802374),(418,292758717542432797),(421,454903698095767557),(426,77077322904561673680732317),(429,12685009052),(438,571992889958408224),(453,4362526749),(456,52232104517700),(458,262474118076930293647676858374),(471,1157531219388670118),(478,4169455102501000265774),(479,77077913371520365246292130),(482,633893309312767021187264168093),(486,887298196832829572),(487,896305396087570564),(499,112163609419908),(519,963883583378350214),(520,1035941177416278150),(521,1035945575462789254),(522,1035945575865442438),(535,2271810629665761341916591130017801),(538,12818833505),(551,1837526928123871308),(553,923326993851793540),(555,8302034753246813823136),(556,932334193106534532),(558,14647106647829904506884),(559,986377388634980484),(560,14966317111),(561,119860593524899),(569,981897982156013608),(588,38387453479846891496267846),(589,6778658893),(634,262470492037476325643882905604),(637,972895730300788883),(638,463926291520200745),(641,1801489334743490578),(673,441403896880578610),(674,32038674289823494663495684),(675,572007736318550042),(685,436891499951816733),(707,745559),(750,224307217989731),(760,4501505510174121058354),(767,70428452361209932601024662),(773,9408924972108949561510),(783,14905541226988472623148),(787,7181353014),(788,283753167957860360),(789,52894415588128770270330886),(792,171521090423781435806034570468335582396462),(796,8032148673972105493696688813457449),(799,13429734148748914294828),(801,16108069036),(802,15906472108),(813,13503521126143398363182),(814,13503584177088541343790),(815,13503584176538181550126),(823,1080995317645164718),(824,1144046262788145326),(825,1144045712428351662),(833,4169450593401734242312),(837,77077286141691661699842238),(841,38387896242231008649756716),(844,869299743725289634),(860,69825297096763),(861,4021845122763840700453),(868,549494686050787357),(871,3800421132488084480022),(872,8191322751510791733382),(877,631419546256445733528854118550),(889,596758434082315238355125010601),(891,213856219611140),(892,572024229798355023),(893,216055242866692),(894,218254266122244),(895,633894820470041541673427067048),(896,1751958533056086060),(897,222652312633348),(898,224851335888900),(899,454892702644117542),(901,2400521),(902,3252489),(903,3318025),(905,3186959),(906,3318031),(907,3252501),(908,1918587496001439842308),(909,3350805),(910,3318043),(911,3350811),(913,3219749),(914,3252517),(916,15089670863666976956420),(918,3252519),(920,3350823),(921,14757656497436332810258),(922,1751958535203831884),(923,1783483730447679532),(924,1819512527466643500),(925,1842030525603495980),(928,2271751207637107473949635981131780),(930,98531513046213137300832328),(931,1769972933713313868),(932,1806001730732277836),(933,1787980734951661572),(934,3350845),(936,262474119257666047147497807878),(938,70124486732196270763475077),(939,3252549),(940,3318085),(942,222653050953734),(944,3252551),(945,3318087),(947,1824016129241759820),(948,1787978535861379090),(949,1783483732595425356),(950,218259904036963),(951,3318097),(952,3318109),(956,80273342496875),(958,756685010740740136),(959,80273342496868),(963,900800198816596040),(965,864771401797632064),(966,1143994578694602878),(967,1080944183911415920),(974,963850593599782998),(977,819735405523927094),(978,1035908187637710950),(979,1008886589873487968),(981,981897982156251301),(982,657604719426961424),(987,7121303500047816253494),(994,2292174755704676234238282831372332),(997,1153061708313141455),(1003,80273342496820),(1010,53330676531253),(1013,3911173669917072728105),(1015,1787970838340345860),(1017,32039854985043498058162180),(1019,454892702778163205),(1021,486444288650321940),(1022,887268506998317097),(1023,56627600588807),(1025,77077913344508114605703313),(1027,9445746396615218036881),(1029,5839044627),(1031,56630687899667),(1033,391843405627465735),(1034,56628540219439),(1036,47832446869511),(1037,62129185718332),(1039,495452590436966473),(1044,454900949786730537),(1051,262470492037476330044412796974),(1056,262461424171356899302904479748),(1063,8560329651539981877303),(1067,262461424171356899304313880582),(1074,6375858196),(1077,463918595274448951),(1084,77380144857966263972266129),(1087,9408852910117402279988),(1088,32989040254996),(1089,9408668240540165488790),(1090,69823350931488),(1091,508962288129409041),(1092,508962288129548305),(1093,571992890360987677),(1094,1035937871297044532),(1095,77380661380311127124476073),(1101,67627347927078),(1108,572019281996005414),(1114,274854728576352975323606138924),(1118,42540184403734073915308548990256300189),(1119,51682885509175),(1123,53331481591825),(1127,4058770141607484596265),(1129,56631426015279),(1131,72544146368541726703468748),(1132,35738154885149),(1133,463922444504809545),(1134,8523595838),(1135,8523595831),(1136,6383316631413488566420),(1137,1148524020670759074),(1138,110621398472192531379150926),(1139,69823140833611887920095368),(1140,77077323026176458423279776),(1141,6510272582),(1142,1148536666665377990),(1143,463909248217432086),(1144,463922444504735766),(1145,8523620407),(1146,53332622811168),(1147,2576128480483544409433133333757958),(1148,69826572509246),(1149,66498963579883003948712076),(1150,40134322077713),(1151,67624126308374),(1152,572008833883758614),(1153,51682885394454),(1154,34088551882774),(1155,47832917008437),(1156,8523579452),(1157,47834259308599),(1158,1013428127551529110),(1159,60480052568134),(1160,277332120402588647808677019694),(1161,1153061708514517182),(1162,70126220757662192326295574),(1163,1040450275608436886),(1164,572017632124526614),(1165,77380144655278989490192553),(1166,869296994543542434),(1167,990910679036272788),(1168,30240126828564),(1169,32039854985043497118449708),(1170,828762948092739719),(1171,7933005284632488460420),(1172,101167351906367),(1173,279806489139381418888288976900),(1174,127558852092039),(1175,972890232944042131),(1176,8781695141206178586793),(1177,7010591510958125162646),(1178,1148522920622260386),(1179,70124818809623892112752776),(1180,69825498669118),(1181,55617339782623201728381015),(1182,9445746396066468855963),(1183,1144045712428294318),(1184,1040432681274646678),(1185,999920078253432979),(1186,9408924951217222000800),(1187,101166009729078),(1188,72845197092194933510815880),(1189,67076383744029),(1190,495452590638293065),(1191,972890232944042132),(1192,69823350833184),(1193,47832446959624),(1194,32989040255012),(1195,76775054668777454925627542),(1196,67627213692964),(1197,34088551882790),(1198,62871706505693199774892168),(1199,119860593524836),(1200,72846082535910472508784797),(1201,131953610039350),(1202,1080981565628784726),(1203,508960090381426720),(1204,9445818464106941382860),(1205,35737685065760),(1206,67077793128493),(1207,5838733320),(1208,10133700616),(1209,508960090515308561),(1210,972895730502123655),(1211,9445818464106941120684),(1212,131954817998920),(1213,53329065590801),(1214,40136872591401),(1215,10133700628),(1216,67076383940677),(1217,9445818456959444811977),(1218,508960089106333737),(1219,58337681405931763667304593),(1220,508960089106333764),(1221,10846928735012546469897),(1222,140203706269759),(1223,8523296573793340145704),(1224,59380406452284),(1225,900799097895395409),(1226,92368641007625),(1227,105010273116201),(1228,69825297104947),(1229,2545884884747247853574),(1230,53332622934045),(1231,1153061708312879287),(1232,122602056810528),(1233,963849490866184201),(1234,30238717313031),(1235,238713322789208069),(1236,9999482902),(1237,4362526758),(1238,14942191480071667204102),(1239,30240126844950),(1240,67077793497165),(1241,40134926139414),(1242,29139205685253),(1243,454903698095988777),(1244,62870636653085369849487502),(1245,6174507059),(1246,50581561843732),(1247,11275640973),(1248,29139205799955),(1249,454903698095939622),(1250,9371909852130196578344),(1251,4868332964281059952614886513688712),(1252,67077793423452),(1253,67077793030189),(1254,864776894657568821),(1255,1918587496001439866886),(1256,120960775135253),(1257,68010194893611054185111712),(1258,4362469405),(1259,69827176357953),(1260,59380406312996),(1261,486444288650280980),(1262,9445818464106941358256),(1263,40135395975206),(1264,963874786144207011),(1265,69825901289545),(1266,495452589698629654),(1267,633902376256405123706014400657),(1268,62127306489873),(1269,572024230469492830),(1270,14362534021),(1271,66497856833787026402869393),(1272,436884902143926289),(1273,1013428677844263110),(1274,3959857188),(1275,1013430327178879174),(1276,972895730301067411),(1277,1148541614467588279),(1278,109960826789897),(1279,869298643609600157),(1280,60480052568102),(1281,109413756493959),(1282,38387490413869084560539692),(1283,2576168110887181723843884893962256),(1284,8523538487),(1285,633883637574137181230851162269),(1286,572024780225306694),(1287,9445746394416463552672),(1288,8523726942),(1289,77380144799408473029337248),(1290,77379554476576516559077533),(1291,67077793423420),(1292,140754602934383),(1293,12818833502),(1294,3984951628018747736073),(1295,118760410349661),(1296,633898145016036472505312231584),(1297,633883637721715641268445642897),(1298,1148524020201087142),(1299,123709958054038),(1300,4706053881015717925517961905356932),(1301,8523538494),(1302,8855401035659521876039),(1303,1148544911861473446),(1304,62127306473489),(1305,9408852906269715120199),(1306,9445602261633180622909),(1307,14647138180724011745284),(1308,1040432681274491015),(1309,77380661375804226412142761),(1310,9445818464105330507885),(1311,1148541614534877334),(1312,1044962120432017543),(1313,1416251145683270967233531559799948740932255750),(1314,508966136420106257),(1315,72846082459336082153635976),(1316,56631627399206),(1317,463926292795432998),(1318,6494006103054195196039),(1319,8523538497),(1320,8523726910),(1321,140754602934335),(1322,9445881505698315427862),(1323,1824016129577377868),(1324,1153061707239137455),(1325,1080990362929848372),(1326,508942496181780497),(1327,10469515325),(1328,2804229396312321228806),(1329,900819985864597567),(1330,508942496182009901),(1331,1148550411634270377),(1332,62125158727697),(1333,454896551270432809),(1334,508962287257034793),(1335,508960090381426753),(1336,6493974569610130817105),(1337,2150185509078721687471752109957157),(1338,59380406648868),(1339,508960089106317320),(1340,262474420308376188456381071364),(1341,869296994543485073),(1342,218256749289476),(1343,15053052129185513554001),(1344,62126769553453),(1345,22542136090629),(1346,53332488708128),(1347,508942496047636512),(1348,9445746396616225054880),(1349,7121262956098378498064),(1350,9408924975956904779938),(1351,4161200147),(1352,15053043121986124595276),(1353,980486898419940586668628901917),(1354,1085487370991116421),(1355,122060220735686),(1356,1148536666665377993),(1357,6308945939),(1358,572019281996062790),(1359,981897982156210240),(1360,62870636594536924620849285),(1361,391843407506776071),(1362,1144034165945630846),(1363,62871559003799854209179781),(1364,508960090381459488),(1365,8523595835),(1366,2147549191),(1367,7584178256),(1368,1085491218744877213),(1369,423386199030833174),(1370,7932996253789706584092),(1371,76774722469722402436710526),(1372,4161200178),(1373,62129185767492),(1374,876604),(1375,69826572492860),(1376,262462633392378466706752110620),(1377,594278925824170941534547869856),(1378,1148548761762930871),(1379,66498889973052344076763197),(1380,66498889973067737440952468),(1381,876636),(1382,6174507067),(1383,6174498845),(1384,69827176046639),(1385,69825296998447),(1386,277330607695589446404865884176),(1387,277330608876325199904686833680),(1388,277330608654923736974124187664),(1389,127008492937417),(1390,2804229396311583113222),(1391,122060220735638),(1392,7181475876),(1393,56629546868774),(1394,17614096554156082046809542748197421072),(1395,30239858483222),(1396,247725470584791078),(1397,463918595878494230),(1398,6174416941),(1399,6174548027),(1400,114912388489348),(1401,436892599463755784),(1402,56631425687559),(1403,56631627227183),(1404,59380540940324),(1405,463924644064911433),(1406,463924644199129120),(1407,3691249672),(1408,1459210814321369092),(1409,77380661380308928101482672),(1410,59380540940356),(1411,13503584176538181550119),(1412,756683909819277361),(1413,77380661164111953510400169),(1414,55531578957860),(1415,8523702366),(1416,2576128491365168170659189591752748),(1417,9445881516150925017278),(1418,47833453936695),(1419,1148550411634532553),(1420,56631627014151),(1421,72846340826363998915141768),(1422,43985364631593),(1423,572024229395554336),(1424,67076987691053),(1425,69823350923296),(1426,4021845115616411033608),(1427,1918587497101152796676),(1428,108312969494662),(1429,4362559520),(1430,53331213451281),(1431,51682885427238),(1432,30239321489415),(1433,139652338819167),(1434,9408879932265995960510),(1435,55528558764037),(1436,127008023060630),(1437,8523620414),(1438,14966317118),(1439,314470623664994976676645617668),(1440,508960090045882400),(1441,123709958054086),(1442,3691397158),(1443,65894390187793823386845316),(1444,277331515939669833294834925612),(1445,277332120402588641210264829996),(1446,9408924967160811716770),(1447,1085495069048594558),(1448,1148550411634417830),(1449,14905446628855839596585),(1450,571992890025566240),(1451,981902380337037398),(1452,515045322516465967765447049350),(1453,972895730301067399),(1454,972895730502393991),(1455,981897982156275909),(1456,55530236723205),(1457,56631627382820),(1458,508966138299252772),(1459,85771571437601),(1460,1080973868241920017),(1461,35738289086512),(1462,8191327264456267980946),(1463,69825498677280),(1464,77380144799411770892746909),(1465,1085473625552068770),(1466,14942434715138039472204),(1467,14610393321811267543116),(1468,52231030439944),(1469,62129185620016),(1470,1148539964663324862),(1471,8855446076609772716231),(1472,2150185509078721687464053985058853),(1473,47831507435527),(1474,9408924972108614082722),(1475,53332622778385),(1476,2150173130585465929247141770149932),(1477,122060220317767),(1478,8191322686632289894408),(1479,77380144655277889709932689),(1480,1080983771162443888),(1481,70125667467949770584162437),(1482,7248511067),(1483,8560262142083443769477),(1484,9445881515601102094542),(1485,65289669010057028514799751),(1486,1459217411391135748),(1487,4685981960860659916841),(1488,98531217785703672605704233),(1489,66498484090639526938181777),(1490,1153061708514181295),(1491,8560262142083442728969),(1492,436893149622231072),(1493,3800484178484821090336),(1494,55531914502217),(1495,4362526770),(1496,130305551278212),(1497,734148868447150101),(1498,463906499438460975),(1499,463901001544548359),(1500,2150190451166623604740542028726276),(1501,56631426162767),(1502,8560118005452541853745),(1503,38217860739756093822885803305158148169),(1504,267427088414351095580439445532),(1505,53331683303456),(1506,855785096552505513),(1507,1148538315999994054),(1508,1148550411634417862),(1509,6174695484),(1510,67077457584181),(1511,122608969900183),(1512,119859250946199),(1513,77379554490087314904653984),(1514,572019282331623504),(1515,69826572509278),(1516,113261375840399),(1517,122607224676495),(1518,1035950524204638342),(1519,508962287794004021),(1520,9445881505702342918306),(1521,1035941177416278153),(1522,69521536635570077278847113),(1523,131404995559591),(1524,508960090515644448),(1525,119687567256963715040878663),(1526,508966138030858257),(1527,8486475169636828758150),(1528,8523358261),(1529,508963389319012425),(1530,43985364615209),(1531,109413085077638),(1532,53332488675408),(1533,42373057341170530489616977655539933334),(1534,7248240693),(1535,53332153073729),(1536,8486358059002946240680),(1537,62128782958640),(1538,262471701406067351385574809604),(1539,633883637721724649017456173201),(1540,62129320009796),(1541,906210194089666827543739220009),(1542,569509848836932696514374058118),(1543,77380144848956865694474416),(1544,53332421566496),(1545,50581897322528),(1546,77380144799411771631280288),(1547,1476534280),(1548,508962287592579113),(1549,29139205857302),(1550,53329870954518),(1551,53330676203540),(1552,9445881516150320775343),(1553,53332488675357),(1554,77380144799411771899830473),(1555,990910678767476869),(1556,62127776063527),(1557,132506654990537),(1558,1153061708514517214),(1559,544759511306622050728527675525),(1560,1148544911525994665),(1561,9445881514501254799550),(1562,9445881516150522241214),(1563,53332488675393),(1564,8560257634635324358792),(1565,6510329948),(1566,30240126771220),(1567,3557179421),(1568,77379554463065167384281233),(1569,118761685901462),(1570,4161200181),(1571,364809163479588879),(1572,53332622934081),(1573,292768063391268881),(1574,131398552535110),(1575,9445746397715736297629),(1576,8523276341),(1577,72846082666534654589804701),(1578,122060287959175),(1579,122608030015634),(1580,4362526773),(1581,553998286080999485),(1582,72846340682231216505757705),(1583,77380144857964063808102545),(1584,69521425955105635424600198),(1585,544759511306770669516230901905),(1586,35738289143837),(1587,72846082666534655126773920),(1588,9445746397715199426717),(1589,4362584124),(1590,4362567735),(1591,77380661308244735987212496),(1592,1148541614803345562),(1593,1153061706366836926),(1594,3691421725),(1595,571992890495377430),(1596,508967235931873297),(1597,35737685082148),(1598,62871706577752443885592712),(1599,72845344589573134576918664),(1600,122602056712224),(1601,100616455241791),(1602,91812442480648),(1603,72846340934460285912645768),(1604,13503584177088541343783),(1605,91816133935174),(1606,9408708772936610529430),(1607,454900950122274857),(1608,69823350874141),(1609,1153061708313141463),(1610,262474118076966323544475885574),(1611,986374640124461203),(1612,35738289086496),(1613,423386197419933718),(1614,66498483964537087903039633),(1615,591805464962424588981524570308),(1616,1013428677844263062),(1617,5838733332),(1618,88859848212345678522023942),(1619,549501282114150470),(1620,5839003668),(1621,423386197889835030),(1622,51682885484599),(1623,3557007382),(1624,2150175605558518084894544191930412),(1625,1080985420429500528),(1626,69825498357789),(1627,67076383744045),(1628,53332622835729),(1629,8560068465856640852101),(1630,50581092057133),(1631,9408920467961177161871),(1632,12886450351),(1633,391858251249393671),(1634,12027736547755672788998),(1635,15089900570890291265540),(1636,1040435979876753577),(1637,869295895434617001),(1638,9445818456959310438560),(1639,1040455223679312073),(1640,968375087236718727),(1641,62129185718308),(1642,62871780468320326447669384),(1643,122601385639958),(1644,69825297244231),(1645,69826371084375),(1646,53329065574417),(1647,22542538801169),(1648,122609573044256),(1649,77380144799411771631214737),(1650,490936345016475718),(1651,32039855021076143770533906),(1652,1153061708312854623),(1653,633902376145341804362129260566),(1654,69826371133527),(1655,8523726935),(1656,15944260919304),(1657,56631157776391),(1658,70126220897290829648175238),(1659,131399223705680),(1660,30830486416546749686530052),(1661,262473815845488901887300255748),(1662,314468810017979606455237853228),(1663,4362256392),(1664,5839003656),(1665,8523358268),(1666,6198813155830516449320),(1667,17946728128607861300258961841545658412),(1668,30829305680793252013326340),(1669,53330676531260),(1670,69825498456117),(1671,32038674249289996760563716),(1672,2089330841746017833618149363326980),(1673,201761591705604),(1674,963862685005815845),(1675,21762140573662811898560516),(1676,3689740663647176556573),(1677,262460819745340580137078677510),(1678,1008926177124515936),(1679,32039854985043494433767428),(1680,436896997912944708),(1681,77378373754336014173970577),(1682,495452587550883862),(1683,2576128491667288945098401473675268),(1684,999917878961954963),(1685,454892702778335252),(1686,572013783632502857),(1687,6789194545579203674132),(1688,32040076413534073967443996),(1689,247606143699950350403966746630),(1690,139644151234580),(1691,572024230469533775),(1692,3984951620871116988437),(1693,218254601764868),(1694,67076987822125),(1695,463926292795170823),(1696,14610298741271156154444),(1697,1148541615004549172),(1698,8117540284314414530693),(1699,6308946002),(1700,8523538514),(1701,88859811120683203371794438),(1702,130857387474983),(1703,39035414544391),(1704,34156250045217882449068076),(1705,68010268698602296885616785),(1706,7248535643),(1707,7248248891),(1708,131948576776265),(1709,454892702644117512),(1710,9445602264933595349041),(1711,55531914371117),(1712,1342316552),(1713,900799093062926353),(1714,463922444504588329),(1715,224855966539780),(1716,463901001410486280),(1717,2804229396313730621446),(1718,53332488618001),(1719,463918595744276548),(1720,104465954168871),(1721,77379554481080115716956305),(1722,70125999545369695016329352),(1723,1643872141999194156),(1724,1787951593262489606),(1725,8523710556),(1726,14832099436),(1727,508966136889974829),(1728,62129789771824),(1729,4095641094161963606038),(1730,508966136890007569),(1731,69822679760918),(1732,262473816103792862365304913926),(1733,72846304040972138493558980),(1734,51682885427219),(1735,267427088340627182874993737772),(1736,4362584112),(1737,262474420123940274566078980100),(1738,7248289851),(1739,8486502191785355886792),(1740,25994783138088232987705348),(1741,262470492037476332243637452846),(1742,104465886920727),(1743,100616454529047),(1744,454899299512557576),(1745,53330676531248),(1746,262473513614020486333089488900),(1747,869295895434592406),(1748,7181320242),(1749,40135395975204),(1750,62870046285209169761992837),(1751,1652879341253935148),(1752,311994743918519647700338982956),(1753,1035941177416278183),(1754,876612),(1755,631422266376334270451305169053),(1756,508963389520125993),(1757,8523710524),(1758,252556090025577527100190015492),(1759,62129655373895),(1760,7181492262),(1761,255045269985431156331758272516),(1762,495452590168531017),(1763,508966136688746544),(1764,1035941177416278159),(1765,69823350874144),(1766,15053115188926749458508),(1767,490917101146767368),(1768,17614360175956980680733000241349042180),(1769,2150190451166623618253540068524053),(1770,9408663730892821413952),(1771,14966841471),(1772,14610330271413866733609),(1773,1783483730917580844),(1774,391858250309730311),(1775,314467903139097911851825332262),(1776,1153061707239137463),(1777,490918750682685448),(1778,508966136890007593),(1779,8523210791),(1780,262470492037476331143723073580),(1781,14905446627756327968812),(1782,4564081967666118052877509807964262),(1783,65289669010057028514947217),(1784,1157565304919687264),(1785,887264655956156457),(1786,53330676514871),(1787,77077913407542564389929117),(1788,119860593524788),(1789,17593662578695),(1790,360328107061862407),(1791,5838905373),(1792,77378373745326065670439072),(1793,59379802447925),(1794,67623992074276),(1795,14905446628856040955950),(1796,756690503667785768),(1797,50581561843748),(1798,391858252457369607),(1799,9445881440274957778999),(1800,77380144848953015792959657),(1801,8523287566047081496656),(1802,62129185521700),(1803,117660093702307),(1804,66497856775238581576958099),(1805,633902376256387104910129512608),(1806,5838708756),(1807,118478530806414892184436742),(1808,1153061707239252167),(1809,77380661380311125580972207),(1810,981897982155915292),(1811,1148550411634614494),(1812,77380144857960215047700649),(1813,508942495712141344),(1814,10847144917140509089798),(1815,55617081730898943580110980),(1816,572024230469156911),(1817,490925348289396781),(1818,14905541230839514800181),(1819,77380144799411771899764896),(1820,572024227247915055),(1821,572019282331172911),(1822,1328620170231005260),(1823,103907406004244),(1824,51132458672198),(1825,118761685434439),(1826,77378373722800370482413725),(1827,68010047270111171421732997),(1828,269902967459890680502558244892),(1829,2251617368972795316747496375877660),(1830,2150190459932110654773291521384475),(1831,828762947891224663),(1832,477900472504155614534926876822),(1833,47832447057940),(1834,58337681405931764137042065),(1835,572024230469533743),(1836,508963389318815791),(1837,1013431426018943123),(1838,572024227046481959),(1839,279805279438555332391464910852),(1840,30829305680793252013350916),(1841,77379554359464781218594973),(1842,391853303446970388),(1843,79169736572937),(1844,648558482005688342),(1845,8301759999025867030550),(1846,40133650972679),(1847,1044962114592628775),(1848,17614319690375608294463702585332269060),(1849,277331515939669825596911108140),(1850,62128917282833),(1851,32038932580268222359584772),(1852,77380144799410672119685280),(1853,77380144848956864352297136),(1854,8892375584756775329955),(1855,262474421489161483201370275844),(1856,2150190451166623586725043672072196),(1857,508966136890007599),(1858,270245116848013317),(1859,9445746396615621009568),(1860,963883583378350223),(1861,486447590205202473),(1862,1085494517682479270),(1863,9445818460256972906672),(1864,1044962120431755399),(1865,4706014259679983407852216372035721),(1866,981897982156275784),(1867,1148524019194290230),(1868,436900846203306001),(1869,22542136033287),(1870,122105677222655503794348064),(1871,29140413947945),(1872,3431418694817707868166),(1873,40134322061329),(1874,40136536653841),(1875,35736074240020),(1876,311994441502579288907440308268),(1877,238718270792957957),(1878,15089945617330784911409),(1879,9408668240540165521570),(1880,77077544224957611994587298),(1881,9408920465212465315952),(1882,3579091728801565245449),(1883,92363876106249),(1884,29139474219027),(1885,51682885648391),(1886,633883637574137181230851137681),(1887,990910678431998085),(1888,40134926139412),(1889,122105418783588687511167017),(1890,727939572700690847966047551493),(1891,8117414157133615865989),(1892,62127776047141),(1893,32040002599529584161005572),(1894,824249995636416541),(1895,454917441991213061),(1896,32989308690452),(1897,8523143429417253658646),(1898,3763527634444456624148),(1899,707147064107106356),(1900,292763115857379348),(1901,423386197420032007),(1902,47833655017479),(1903,10804707336),(1904,360328106927726613),(1905,1747451636101980164),(1906,364833905914200072),(1907,47831507533831),(1908,105561639804980),(1909,15032811553),(1910,40136536670225),(1911,8191345273908451582099),(1912,62871669792371028689821838),(1913,51683154124822),(1914,69825095983126),(1915,1076480171736342663),(1916,120960776175637),(1917,66498889527140998405496868),(1918,30528181174660752589791238),(1919,144296839433590626938395886775768493211652),(1920,2150187976797813011479619313131526),(1921,463901001746030614),(1922,77076916981606563887710262),(1923,463918595811434566),(1924,7379454290852376666167),(1925,15053020593541821874252),(1926,277330607695589446404731625488),(1927,9445881516150925041883),(1928,47833655287849),(1929,454917443333464069),(1930,40134120751121),(1931,47833655287825),(1932,2068941968090061800866585428148228),(1933,819740899927310389),(1934,77379554481080116186833097),(1935,9445746397716005118153),(1936,85772041625732),(1937,9445746397716005101769),(1938,5192925804921273132636621099106478),(1939,30528586971505176808398889),(1940,8265123243003834048608),(1941,463926293466570784),(1942,152464114740862864150737404476458675732496),(1943,7674566190327676338225),(1944,104465954168855),(1945,1842020079101992969),(1946,29139809861637),(1947,508963389520404559),(1948,17046528094),(1949,8892393620597372223599),(1950,906210496653181138927253831743),(1951,178671847522308),(1952,436899197472735261),(1953,17614096576439607659681649313578008580),(1954,1144006670167842856),(1955,69826371108911),(1956,11953940563712092479558),(1957,9445881440274957803575),(1958,1842001386062004228),(1959,224853684822022),(1960,29319919505393916785639433),(1961,2679079),(1962,8855342471824217809008),(1963,486444291670188037),(1964,59380405968901),(1965,463918595274473513),(1966,178676478173188),(1967,8560262142083443753095),(1968,633902377621518183820794716212),(1969,60480052453383),(1970,572013783363928119),(1971,3800421132488285798440),(1972,10883907783855565848582),(1973,8486321985118030757917),(1974,5838708744),(1975,869298094726373530),(1976,8781695141207252517064),(1977,262462633281657466569179332624),(1978,1148541614467653830),(1979,1148550411634352318),(1980,1148550411634352311),(1981,982956429866881765612858974229),(1982,1572971),(1983,77379554490089513994657937),(1984,3691249684),(1985,3911115110478942232580),(1986,1040449724912836774),(1987,140202833797270),(1988,1148544913673740489),(1989,7181492294),(1990,32039854985043496782790664),(1991,7121298996998146695318),(1992,12886081569),(1993,9445881507354026451127),(1994,999917878962151625),(1995,123709488226505),(1996,2150190451166365323299161806798852),(1997,109962438246409),(1998,69827176570927),(1999,2751643665),(2000,8486484173537817460935),(2001,1148545463832207567),(2002,7932987261437885997188),(2003,279807394320928447888084844550),(2004,2147663877),(2005,314468810017979606455707738158),(2006,14610298738520363483168),(2007,72543814219048257260617760),(2008,68009752068149049088393352),(2009,463926293533294599),(2010,968374535534575763),(2011,32038932575770671791210518),(2012,67103352950414751847989380),(2013,554004883889045550),(2014,55617081735402543207481477),(2015,1044962120633180246),(2016,1148540514956050484),(2017,463926289976598566),(2018,1071983719337238691),(2019,37178638417266694068584492),(2020,89614358863894),(2021,10939277373),(2022,51133398310982),(2023,32947139726638968994381852),(2024,35738288914461),(2025,140202833797318),(2026,89617781866576),(2027,7969660028117345337381),(2028,463924642991120452),(2029,1148540514956050595),(2030,262472003637472711597468532780),(2031,69521536662591675446132870),(2032,69521425950597087591841926),(2033,1035942826683719814),(2034,77077323008153812569710752),(2035,12684329043),(2036,18777495625967992595328311400316862480),(2038,6510313552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2516781,get4 s2516781 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2516781 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20325cac5531729 0x1afc17c4bb39766 0x1fec3f846bf8d4e 0x2ecc406862f0efa) (w 0x3fae00b801b0022 0xc5c3eb835d0fc9 0x2fb468b81010f46 0x4d407e80451eb2)) (q (w 0x18bc0e181a7025e 0x6c0088bb3101a 0x3fac10580bd002e 0xcec72c873897db) (w 0x248444085db03a2 0x184c3eb87a30f4a 0x1c3c113822b0632 0x7043d6808305b6))) (q (q (w 0x2f440088170386 0x6c008880d1766 0x1fe47f5820b002e 0x4ba387c06717da) (w 0x3fc002870f034a 0x2ecc07f81311766 0x29243098810800b 0xb6c02380490456)) (q (w 0x69403387ad1a2e 0x4400d812f0262 0x20040e181c1002e 0x154c5484e598416) (w 0x231c73a85b50cfe 0x4a4382870f0996 0x1472c8817008a 0x18bc7f58bed0ff2)))) (q (q (q (w 0x1605e8bb3101a 0x1405ec18f0269 0x3d6405e40059766 0x2ecc406862f000a) (w 0x74c4ec87f6800b 0x1c3e090852c817b 0x174a3fbc5971685 0x3f7a406c5930ac6)) (q (w 0x1e8a4ecc45b0b26 0x31b4097839f1b3e 0x68c1d14a91831a 0x31b43d14bb3857a) (w 0x4400d80170686 0x31ae1ae8c6a97db 0x1e2c1a18bed0246 0x6c0e180110fae))) (q (q (w 0x3aea5f6c0170a26 0x158438184ff0b0a 0x1dc407880ef01d2 0x70c12481229b3f) (w 0x5c00d88210a26 0x48c50487a28247 0x4400d80171042 0x396629c8fe48247)) (q (w 0x7bc58e867b13c9 0x37543be80fd1b72 0xfbc70787a31d2e 0x5c3eb81c3048a) (w 0x1bac1c980110036 0x144048bed0246 0x3a1e743840e83df 0x3a1c30686471fa9))))) (q (q (q (q (w 0x204428986eb0ad6 0x6bc72c878703de 0x44002880917da 0x70c091801b002e) (w 0x34c47f381649d2f 0x4242c380a30a3a 0x15c42ca8c5708c6 0x12dc2648c690f5a)) (q (w 0x19ac74b84b3097e 0x7bc4088e870c1a 0x6bc2b58e590f0e 0x205c12881c30296) (w 0x5c00d80110a26 0x20245f681230dd6 0x158c2314123800a 0x37fc00f41658ad2))) (q (q (w 0x443eb812303df 0x2a42091c0170036 0x70c00b80110036 0x17442768ac89523) (w 0x3bc3e6856b035a 0x2ecc54887ad01ca 0x1440485330b32 0xd0c128824506b2)) (q (w 0x1f5c091879d0f16 0x94600d8011002e 0x4841acc3870dc5 0x6c56d8f970cde) (w 0x1664513824b002e 0x129c1ac4a918dd6 0x1bac2cc84110e1e 0x6bc657801e86b3)))) (q (q (q (w 0xd6420481650ba6 0x14cc3eb86751522 0x166451380fd1686 0x6c00881230f3a) (w 0x202412886eb002e 0xb946c34251800a 0x94462888208e1f 0x5c00d80110fae)) (q (w 0x1fb418c89469523 0x1e8c0978ec101fa 0x2fb600d80170022 0x2374040816f0261) (w 0xc5c18c835d0efa 0x5c0e187a3128e 0x290a4a3c0110036 0x2a74500837d00a2))) (q (q (w 0x3f143d2864911f2 0x92c20b80090ce2 0x15443178bfd102e 0xd3c3e681af1392) (w 0x48c3ce877f142e 0x19d412888210d62 0x6c00b80110fae 0x34ba004c0051012)) (q (w 0xc643d680fd05b6 0x2fb43f6818b128e 0x14cc56480e50ff6 0x1f340d780090f0e) (w 0x2724199834f0aa2 0x1ac43bf862f142e 0x144048a910f46 0x2084091879d0fae)))))) (q (q (q (q (q (w 0x5c00d801104a2 0x20845f8878a800b 0x4400287d704a2 0x3f4a002c0170036) (w 0x10ea004c005079e 0x1e1a091c52919c2 0x14bc2b8853517d2 0x94600283cf0a62)) (q (w 0x11640048d1d031a 0x1f36002845f08a6 0x6341cf83430fad 0x251e29a8e94902f) (w 0x1442521c6350d85 0x2a762a88a919352 0x3f400283cd0b66 0xf3c294852f0ae2))) (q (q (w 0x11640048d1d031a 0x2fb6002845f08a6 0x1bd43e685230dc1 0x19d41c9800917da) (w 0x37ba3e6c81706ba 0xdbc40b4bed89da 0x1e8a3e6c7cd0f1a 0xa4c338481786f6)) (q (w 0x35e262bc6090c06 0xba41738dd900da 0x7346958707042e 0x10ec2dd85a299c3) (w 0x19c29a8adb0a22 0x734670821701ca 0x117c3bc861d0fae 0x1b3462b877f079a)))) (q (q (q (w 0x19d400283cf08b2 0x205c100877d03c6 0x32c0d580aa99c3 0x14dc46b8437019e) (w 0x14a42b88a108157 0x187453487ad0156 0x1f3454f877d039a 0xa34323845308be)) (q (w 0x183433882990486 0x1b3462b877f19c2 0x19d400283cf08b2 0x4cc0b88a108157) (w 0x24cc11380fd00ce 0x1f3454f80ab0632 0x191c1ae845308be 0x19c412181e1051a))) (q (q (w 0x1b341e78ce10c1a 0x205c33a800508b2 0x160c50840ab8fae 0xa3605587a50c92) (w 0x347450885711685 0x117c22c83cf051a 0x1e94324800508a6 0x2fa2055cb3d0156)) (q (w 0x1e1c146c583031e 0x14a45a185351a3a 0x11641e7845f0156 0x48a055c00508a6) (w 0x48e07e813300ce 0xf3c1e682510a6a 0x15c40c78be91d2a 0x2ac3c685991a3a))))) (q (q (q (q (w 0x14229845908be 0x48e091852e84a3 0x2605580090f19 0x19fc3238ac50241) (w 0x18bc0048d1d098a 0x1e3412883cf0a62 0x11643e68a9f0156 0x1dfc002845308be)) (q (w 0x114c22f8459128e 0x141e782510a52 0x2ae0728a1e8013 0x2b72128c62f0ff5) (w 0x11b407486a91bba 0x38541288a750bd2 0x117c0048b570efe 0x10de002845308b2))) (q (q (w 0x114c22c81cd12bd 0x257a40bc00508be 0x117c40b84370c5e 0x10de002845308b2) (w 0x10f440bc0670269 0x235e3d684f9034a 0x90439f8bff057d 0x19fc343823504fe)) (q (w 0x2dc047843d0966 0xf343bc867511ae 0x2ff468e877d079e 0x11640048b570c5e) (w 0x10f6002845f08a6 0x4bc7d981031a2d 0x63c46bc5db026a 0x1e9405e8d1d016e)))) (q (q (q (w 0x1df474a843d0c26 0x245ab862f086e 0x1422f845308b2 0x10f62bc8922817b) (w 0x16d42a982a9056a 0x132c73a88c70d0e 0x154c21e42b5834a 0x16dc2da827f0ab2)) (q (w 0x235a21ec67f0d0e 0x3b3c5308d1701d2 0x1e942ed8b051f66 0xf3425984c111ce) (w 0xad43d6808f079e 0x245ab862f17fa 0x116422f8e950ef2 0x10dc3be800508a6))) (q (q (w 0x1a1c11a843c91af 0x18bc5fe877911ae 0x114c22c800916ae 0x381221ec00508be) (w 0x235e4e5834d03a2 0x16b43558fe905ed 0x235c3178a750bd2 0x16ac092851c91cf)) (q (w 0x285c36586a50d7e 0xbd405e49338c5e 0x10f40d388e71266 0x18bc5fe82b50f5a) (w 0x2d5c3bc85391a3a 0x116422f8e950012 0x10f621b800508a6 0x347415a80bd0f59))))))) (q (q (q (q (q (q (w 0x2d5c3178bfd0ef2 0x117c22984590012 0x62c3d640bd800a 0x141e683cf17da) (w 0x1df474a80bd1946 0x11640048b57086e 0x394002845f08a6 0x10de3758a3a856b)) (q (w 0x1dfc21e82b50a21 0x1b2a15ac005079a 0x15442b5801f069e 0x1b2c17a80bc887b) (w 0x1dfc317843d14ea 0x2f63eb82b50aa2 0xad61a780ef1379 0xcf41a88e571245))) (q (q (w 0x7da21ec55f0aae 0x330a473c3eb1c7a 0x7dc25f84b71e16 0x1874323820b0cfe) (w 0x19d43d286090c1a 0x1f5c20b83cf0ef2 0x2d5c05e877f0c5e 0x117c22984590012)) (q (w 0x2ee20fbc1e3000a 0x7dc1f7880f16c2 0xa0439b873b0e5a 0x43c17289070612) (w 0x18bc5fe88d70ef2 0x2d5c05e87d70efe 0x117c22984590012 0x355467941f7800a)))) (q (q (q (w 0x2d841e98dc31aa2 0x36e4582894d0bb6 0x24ce3178bfd07de 0x183430182010c39) (w 0x8044e1877c928f 0x355428d495f83c6 0x30c454f4a1f89fe 0x19d413c82a70ce2)) (q (w 0x1acc5e682be9477 0x28ec12089230e7e 0x257c304861d0416 0x1a0426484bf096e) (w 0x1e944a386470cfe 0x2ff40fb87a31266 0x1f5c3bf862f11ae 0x105c1e787790cea))) (q (q (w 0x114c22c800916ae 0x2605e800508be 0x2bb413f83991781 0x2f635e867f0d0e) (w 0x31520fbc59718a9 0x1a9428f43998b26 0x4cc4cd81348d7b 0xef41a886c49267)) (q (w 0x13c46b9495f8e76 0x378c362499b8dda 0x25ea156c351055a 0x10f450b4a3b820e) (w 0x18bc3588d7b1a6e 0x2b1607486fa887b 0x176c4698af70735 0x176c4698baa8737))))) (q (q (q (q (w 0x754385808295db 0x2eae1a486ca8e17 0x248a5e0c9bb14d5 0x1bc6e14bed95da) (w 0x15642db4cc380ee 0x3c0a697c4bd19c3 0xd0c7054d73821e 0xf475f4d878aa2)) (q (w 0x34425180c69bc7 0x27fa6f7c1ab0947 0x7144aa42cb8596 0x2dae15c8b6a9c7b) (w 0x21a472cc2e518f5 0x3a5e3538a169d0f 0x342275dc0e91a11 0x3bc4904ebf86ee))) (q (q (w 0x180c25585289e17 0xb7c6d5883a9eb3 0x1bc5564fc5853a 0x1340994fd38dfa) (w 0x2045c64fd580de 0x2ade08e8ab69fbf 0x227a103ce91040d 0xc442989c31872)) (q (w 0x81408e8ab71652 0x230c304820703c6 0x159c00942079076 0x66c3f48c398ade) (w 0x2040ef8de30266 0x14942018409113e 0x81e07e883b040e 0x36ac4db833b15a9)))) (q (q (q (w 0x19d46c38e0b12f6 0x378c44f861d0aa2 0x71446885250806 0x214c10380fd1186) (w 0x20ec0ed825703be 0x1f240c080c6840f 0x2f6c2a8897b0b66 0x3f42948de30ae2)) (q (w 0x63c0994bdb8062 0x361e29a889f0102 0x90c132820717b6 0x26fc41d81df03b6) (w 0x10244f9420781fa 0x3a462b1801297b7 0x77c7f2cde30ad2 0x81c45c853317b6))) (q (q (w 0x1a6c53688d4840f 0x129c30d826504e2 0x214c0ed834f093a 0x165c3f485291f2e) (w 0x77c6f18fe50ad6 0x81c41d88c30a66 0x25ec6f787c8840f 0x21f42b78567154a)) (q (w 0x382c1a783430fd2 0x76c132855101fa 0x26fc41d81c510a6 0x3f9e01882071172) (w 0x3f47f38d871bc5 0x77c10388b91076 0x361e5b188ca840f 0xd3c7054fe7922e)))))) (q (q (q (q (q (w 0x1294552856f0fd2 0x1544297852d0a92 0x1fa26f1c1c51bc6 0x15c42a68167049e) (w 0x12b424f80ca9fd3 0x2e1c3e48fe90b46 0x32a7f4c5a70ae2 0x12cc26387c917ee)) (q (w 0x3fa429883e9163a 0x378c29a889f0a0a 0x76c121826504da 0x34018803b10a6) (w 0x81c4df883b03be 0x14cc6508fe497ef 0x81c5fb88b903be 0x81e2c9852c83bf))) (q (q (w 0xe3c7438201062d 0x51c0b481af10fa 0x51e3c6841101c6 0xf7c0a3840d1b0d) (w 0x91c136826f0f56 0x214c0f084a50486 0x714286852f0a5a 0x81c01e83d11186)) (q (w 0x230c0e28fe6828f 0x11544ab47ab87a2 0x1eac1f3895788a2 0x1fa20a3c03d028e) (w 0x2f443d5c1671e16 0x20847d28869038a 0x31543c64bd1807a 0x2f443d580e10a9a)))) (q (q (q (w 0x784123826d04de 0x21a40e2850d10a6 0x51c01e88211f4a 0x32c14c8670828f) (w 0x183430482db0c22 0x2ebc46581e310fa 0x1f2435585db168a 0x4cc033807d0bd6)) (q (w 0x3e942928869031e 0x14961e8882101fa 0x103468480d30f19 0x14c47d48fd50502) (w 0x63c0838b451572 0x176c46588b90b46 0x82c0e285eb0d56 0xe3a2d1c03d07a2))) (q (q (w 0xe3e4a083170632 0x8040f08243048e 0x14942d188691b0e 0x114422a847f08ea) (w 0x14cc44f83e71172 0x230c0e281470a6a 0xe3a0a3c03d07a2 0x91c78588690402)) (q (w 0x214c0f087e90486 0x14bc206878d01ee 0x51c284803d038a 0xf4446181c51b0e) (w 0x361c461438f83be 0x214c0e289208a13 0x3941c78fa510d2 0x77c410803d028e))))) (q (q (q (q (w 0x14442a88cd2807b 0x3944ed414791aa 0x2354429862f028e 0x33443c64147838a) (w 0x1fa443e80f70632 0x24841a7834310d2 0x8ba1c7c0e505fa 0x1034101852f00aa)) (q (w 0xe3c42942038c22 0xe3e0ef81c50076 0x36c2292c5711875 0x176c2fd890f0506) (w 0x23441f484091196 0x149429445a3890e 0x159c45c8aa50b46 0xcec3f4856b0ade))) (q (q (w 0x214c31e8e0b069e 0xe3c288855114ea 0xf40a38675038a 0x15a473c403d9186) (w 0xe3e63d887c828f 0x7642d1c6990621 0xc644108ab70ce3 0x1eae18c89410402)) (q (w 0x1dac2b885530b61 0x10641f686fd0a62 0x1e342fd80d307d2 0x3ecc18a8cd103c6) (w 0xf4c2ed831911a2 0x16c6461818f07ae 0xc642d881d91b4d 0xc4420d8c8a8b63)))) (q (q (q (w 0x76434c818f0266 0x176c2d880fd156e 0xc643d588cb0a12 0x14d444f81c51042) (w 0x16c646185331172 0x16d46528731036d 0x2bf420f841b0b6e 0x10642bb85b48f57)) (q (w 0x344437e85fb0ed6 0x1eac09a813301aa 0x2bf47d983d307ae 0x14242ed8aed15f2) (w 0x69c46188d11196 0x10646408b8c8f57 0x3f14379441b8836 0x131c26287c911aa))) (q (q (w 0x276e45c84250966 0x49c429834305f9 0x77c2d8887d038a 0x37ac1d14bd1807a) (w 0x1f9431e870305ce 0x214c074838f0686 0x276c0378bd1025e 0xbfc3d588d10c5a)) (q (w 0x106c1eb81c50416 0x230c2d8887d034e 0x14d444f85331172 0x17a42f581df007a) (w 0x16c4429838f0d56 0x77c461803d038a 0x98c12e83a2871f 0x16c603789a48837)))))))) (q (q (q (q (q (q (q (w 0x16dc42986c112a9 0x1eae2f485eb083e 0x38b439583710481 0x1aac2ed83090502) (w 0x82c46881330f56 0x230c44f81070b62 0x21a429988b9038a 0x77c01e8535071e)) (q (w 0xe3c0838868934b 0x4cc35587aa93b7 0x7144d289db060e 0x14cc45c8535113e) (w 0xe3c43488c3007a 0x34240748852934b 0x1eac35585db0612 0x82c7d4812f0266))) (q (q (w 0x269411981070b62 0x22e429a889f038a 0x77c461803d0a66 0x22e40c7838f10d2) (w 0x241201ec03d0a66 0x3840af41df86ba 0xd3c17e423381be 0x37bc5ec438f81de)) (q (w 0x90c132826f018e 0x77418c89868f57 0x62c3e487ab0d32 0x4c40c0806713da) (w 0x1fa407e8821025e 0x1eae0e28853071e 0x1bf42da84890ed5 0x1a459988c711d6)))) (q (q (q (w 0x6ac09988b90f92 0x161c4688181035e 0x152c0a44987915a 0x261c470823302d2) (w 0x3f40f0824704de 0x3940e2838f0fd2 0x214c3d580f101d2 0x370c750423393da)) (q (w 0x232c2848e0b07ee 0xbfc10583191992 0xba435582fd0042 0x1b12284c1c505ee) (w 0x37743828e0b036e 0x147c24885091076 0x1a9c35682e91206 0x3f445681c505ee))) (q (q (w 0x9b434c833310a6 0xf401088210466 0xf4119826d03c2 0x16d4623817e8467) (w 0x2ccc1ae87c90212 0x39141e18ebd0302 0x258445c82dd115a 0x232a284c3191042)) (q (w 0x23d41008fa91cfe 0x4242c388eb1536 0x6041d88b33061e 0x152e18c88ad11a2) (w 0x5fc24480bb15b1 0x4cc7a885b511ea 0x161c2be818f11d6 0x152c1e0835d0212))))) (q (q (q (q (w 0xb744b088b90a12 0x22b446888210cea 0x25cc3e445098632 0x39140c081ab1666) (w 0x235441085a70dde 0xdc13781e08a97 0x24943c647ab82d2 0x6bc3d5803b01ee)) (q (w 0x14242a588b90ad6 0x714429838f0fd2 0x39444ff45098632 0x208418c850904da) (w 0x714429838f0fd2 0x76e13681da8a13 0x1f242a5c1091f3d 0xb1445c47ab8356))) (q (q (w 0x23860b485510ad6 0xee4df81dd0076 0xe3c3f487ab11c1 0x1ec6b041dd838a) (w 0x13b444f48e19076 0x19c04088b901a2 0x42448181311666 0x39417d88e10f92)) (q (w 0x1eac01d826503ba 0x142441d89bf03b6 0x714429838f0fd2 0xee01e8233115a) (w 0x4cc0edc1710a41 0x34240eec81900a2 0x3c41a6833b1772 0x24844aa828101d2)))) (q (q (q (w 0x214c17289070612 0x43c0e288d10416 0xec434803d115a 0x3c419d81ea8467) (w 0x24844aa8e9f01d2 0x214c132c2e50612 0x20ec08781c511a2 0x1eae24887508a13)) (q (w 0x23861a886370d95 0xec43482330a11 0xb0a01dc03d115a 0x1c0c39f810d1bf6) (w 0xe7c13e87390482 0x3c40c682338746 0xd0c17482e705fa 0x22b40e288d110a6))) (q (q (w 0x36ac77e450990fa 0x377442983431e4e 0x22b401d887d0d5a 0x18ec28481c5007a) (w 0xec01e862f0c7a 0x2f34429403d9186 0xec43e86a7007a 0x16cc24584ce807b)) (q (w 0x31ec42945098b6e 0x71401d887d007a 0x2bbc24589228077 0x16dc2ad8f410342) (w 0xcb40b4403d8aba 0x119c1ee416182c2 0x6761a4819c865b 0x316a492c4031b15)))))) (q (q (q (q (q (w 0x15ac22b49738d46 0x261e0c88c4a88af 0xdb61b68b750e71 0x21224d2c6411cf5) (w 0x191c708888d121e 0x26fe42584e50d3a 0x387230dc6610c35 0x14443e889db81ca)) (q (w 0x186c29c83df1562 0x19843508569137e 0x3932599c4e50d3a 0x17dc1a281550736) (w 0x5642ed87d114be 0x604424809701ca 0xf7c66684850a22 0x186c41f85690a72))) (q (q (w 0x21344df8b331046 0x212c350864708ca 0x25e272869d0cc2 0x351428884fb01f5) (w 0x5561ef85350ad2 0x1ec20acc55d1845 0xffc0094345811e 0x2b6c421439b968e)) (q (w 0x127c23b8df88c37 0x158c6fc449f8a92 0x139c26d8df8937f 0x11542b68c2e9667) (w 0xa6614c80b4968f 0x37e2171c2e30dbd 0x2f462cb8b758ad2 0x3ea5ecca091089)))) (q (q (q (w 0x6ac5c74bf7801a 0x13642728df8971f 0x47c08e87d69847 0x17642c98c22985f) (w 0x284c5ba4c478ba6 0x311e6238563188e 0x223432384eb12d1 0x21244258a491402)) (q (w 0x210c2b88c149897 0x1ec260ac81f1422 0x13ac278884300fe 0x191c2fa89690966) (w 0x208c0a38c4b182a 0x1fe42588490bb6 0x1a5c3b5862d143d 0x191c32a84b30dfa))) (q (q (w 0x2eb44a68b1d1e26 0x14e4421888d101e 0x305642585db109a 0x152e0d8854b0f61) (w 0x212469f8c1500fd 0x2e7a03fc84b1046 0x1fc4288b9f8c5e 0x152c42588231092)) (q (w 0x1f4212407f9046 0x210c44687b1182b 0x14542f983009897 0x43c7b289191a4a) (w 0x33ba180c319107a 0x24ec41e451594b6 0x214452d83011412 0x2842180c58f1096))))) (q (q (q (q (w 0xb74714893b8c8e 0x42447888430602 0x1fe425807f0b1e 0x1fe03f86ed0a29) (w 0x257c1de85610d85 0x1d243c2837d06ea 0x311a180c6b1089e 0xb3433945158a66)) (q (w 0x1bfc41e46978d2e 0xee41dd807b1ad2 0xa74411884b075a 0x311e2068b5a8f0b) (w 0x7aa62dc9ff078d 0x1acc60241eb85d6 0x15a42cd8df89903 0x1a5c3504c8b8a92))) (q (q (w 0x83e10785ea8d2f 0x27fc1ab866512ed 0x25de15786868ccb 0xb2e50582cb1445) (w 0x328652881751421 0x248a668c1a50265 0xd2441f4cd395a6 0x361e7e0852c9a23)) (q (w 0x15c46d8c36f11b9 0xa6625782989b87 0x1dc257c06f0df9 0x11d421983e69bc7) (w 0x333c6fc4deb8a22 0x2fe44234e0b89a6 0x12cc6fc84d317f3 0x2b6c42284770aa2)))) (q (q (q (w 0x158c5fc4e4d893e 0x12cc56d88451c9a 0x38b2726c49f0aa2 0x394618483070e56) (w 0x12cc73ccfed108d 0x25c42954e7b8aa2 0x14ac4b788448a57 0x136c3d8807d0316)) (q (w 0x3934421849f093a 0x39ec4df8e7b0b86 0x69c2db452b88ee 0x1ba46164e4d907e) (w 0x6262b381889cf7 0x2362626cc4d0dc9 0x18bc42448d994be 0x135c2b38df89d0f))) (q (q (w 0x39d40cd87b10fa2 0x11dc2a884b30b6e 0x134c4df44d790a2 0x135e23b84d7108e) (w 0x13ac3d88d6d108d 0x154425984d709de 0x13740c48df889af 0x154425985b708ee)) (q (w 0x6240c987b08313 0x6262a884b30b6e 0x211c2e385c90a29 0x357441f41898312) (w 0xccc63c868506ba 0x214c4848a5b11f2 0x2ccc7d087b111da 0x171c2e485631bf2))))))) (q (q (q (q (q (q (w 0x214423b85510966 0x212c26b88430312 0x2dfc29441938a56 0x62423b849f0326) (w 0x170c73c418989ae 0x6262a884b30312 0x37e459984d31895 0x211423b84b30ac6)) (q (w 0x12cc5fc852b0312 0x6260c488450aa2 0x21120c9c62f1bc9 0x127e1f4888d178e) (w 0x17ec5938e531a35 0x1af40228027054e 0xd241a386a3017a 0x35bc2128de50d0e))) (q (q (w 0x21343658aef0d86 0x361c0318fe2817b 0x127c05e8845178e 0x12cc5ea88530bde) (w 0x127e22a88431d0e 0x14cc422888d0179 0x12cc42184f3093e 0x17bc33a845508b6)) (q (w 0xe4c72640bd9d0e 0x36143d8449f8966 0x127c42384d789da 0x2f674384b3017a) (w 0x21243d8862f1b09 0x1ca224fc4b309da 0x1a1c016844f0566 0x2c145d68bf30326)))) (q (q (q (w 0x21242ed862f15f2 0x210c29e84b3109a 0x1c2c49944dd893e 0x1a1c7d9802d0566) (w 0x176c57c8b050326 0x12cc0d388490c5e 0x13e405b84f3082e 0x157433a845b08aa)) (q (w 0x2f605e84dd108e 0x64e1998ec714bd 0x39407c8ea70fa1 0x297c0d6819289bb) (w 0x137428883d11322 0xe6407e80e108be 0x13cc27b8533144e 0x21242a78adb0c5e))) (q (q (w 0x116c0c487f11f82 0x34020c9c67508aa 0x2d406384f980ce 0x3e40b08cc104ce) (w 0xe4c006809d1d8e 0x18bc74186308a57 0x2cac54d858d1092 0x32a40c68fa90e32)) (q (w 0x1f5c020884d0212 0x52c4a181ad0a56 0x1b3429e81890966 0x115422d84f709e6) (w 0x212c33a8193108a 0x3a1c33f40bd817a 0x3f441ae86e50c8e 0x12cc05e87d1030e))))) (q (q (q (q (w 0x64e57a8bb6817b 0x1b62295cfc11859 0x16d22e1c58306de 0x18c62c185c7831e) (w 0x317a385c0fd1671 0x2922394c4ef0c2a 0xb8469148ed83c6 0x2bd679e86d6937f)) (q (w 0x12d436984930841 0x308c2e74b7f8afe 0x109c02483fc976f 0x196c36985a90842) (w 0x1dac3a387610f32 0x392c5084b7f96fe 0x237448483230d86 0x2245504bd58d62))) (q (q (w 0x175c0c485d29543 0x312e1bd883c97f3 0x148447a84891e85 0x3ea42be85b51b1a) (w 0xc6441e810f1822 0x14ec20b80871292 0x169c020884d108a 0x1a8437486729293)) (q (w 0x23cc4294c5f8d36 0x17c02d853098f3 0x35762bb8d1e9a47 0x33c0d587d101ce) (w 0x12f425a87b11a46 0x10442684b3098e 0x2d3463c4d6d8ae2 0x348c0d580c70142)))) (q (q (q (w 0x2c9c099807d0f62 0x35b42db855d0fa2 0x2c9e2b880410fe2 0x3e0459381071f51) (w 0x28c7e08c78964f 0x6ac06780d11a46 0x1ec4259855d0fa2 0x2c9c5c385b50b66)) (q (w 0x252416e85351086 0x20f408f8c8c964f 0x25242c18853164e 0x286c4294c79810a) (w 0xc6408f8c8d061e 0x3234593883c991b 0x2c9e4a4808518f2 0x1f402089331659))) (q (q (w 0x14d4421819f18f3 0x252459387b1033f 0x284471868a9293 0x6ac06780c708f6) (w 0x1ec416d80851a46 0x15c42ae819f0fa2 0x210c2628be90b6e 0x21442d387f10a6a)) (q (w 0x103429749499292 0x2aac49c8cd2964f 0xdbc1d08d0b04b6 0xff2646c583031e) (w 0x108c3588a110be2 0x140c39987050056 0x113c09a813301aa 0x140e3b587610e92)))))) (q (q (q (q (q (w 0x208c0ff83191c5d 0x95c28180670102 0xdf41bd8923107a 0x104006884d11ba) (w 0x160c0c785531556 0x12d4646883f05c2 0x16cc2628851109a 0x2e1c3d8818f11ea)) (q (w 0x17c628986310b06 0x89a399c11d0629 0x1ccc3eb80890ce2 0x1bb443c46718fe2) (w 0x14d44ba474985c2 0x2d7446f883c90f3 0x210c29a8c550ae2 0x63c0c48a9092eb))) (q (q (w 0x3dd41ef88470876 0x31544ba88531f82 0x101443c80fd00aa 0xe6a43cc8430a6a) (w 0xfa42114975840e 0x334e28883d10a5e 0x2fe246cc8d90fa1 0x248a6b6c5990dd6)) (q (w 0x3e476b4d858aee 0x15bc4ce87d09b0f 0x15442924e2f8aa2 0x392c5e888469c97) (w 0x80475b4bd18a92 0x14bc18b8cd31b66 0xd741bd883d1f4a 0xf941ef884311ba)))) (q (q (q (w 0x1fc42c985971bf2 0x334e5e885110ae2 0x18f4362825f0bd9 0x23d458f85531246) (w 0xa140c783750b66 0x334c42388dd1422 0x14441e888490d62 0x2f46426857117a2)) (q (w 0x2fa431e8b0516fd 0xf8c2a988431246 0xdf41ba8b1f0b66 0x1ac446e88f51f4a) (w 0x14b44798849107a 0x1fc4426851107a2 0x63c2c18bd10a26 0x2dbe0c08b6e96ff))) (q (q (w 0xc840d3836d0b65 0xb7c12a883f1046 0x34414582d905c2 0xcc01c8b6f1de2) (w 0x105c59683e70f62 0xdb61e887f1109a 0x34a45b7c8f31079 0x210c43c83e30fae)) (q (w 0x18ec1b64cd397a2 0x27246bd885104c6 0x334c42486b11212 0x2dfc42385510312) (w 0x66c5ea436d908e 0x30ee2c18c3a97ab 0x211c1b685110aa2 0x248c46986d486db))))) (q (q (q (q (w 0x21242ed863b140a 0x1e12669c6b1109a 0x14543d8869d05ba 0x191c52d87490dda) (w 0x18b466985891422 0xcf41a8883f1af6 0x121c3e8890914be 0x158c6fc8bdb1096)) (q (w 0xdb42a881890ad6 0x153c070845e8a2b 0x22123c2c39b07c6 0x6b40c0883f14be) (w 0x12cc3d885d10362 0x210c211842100fa 0x14b462a83e90f0a 0x1454288852907a2))) (q (q (w 0xdb65e887f106da 0x113c7d485b10e09 0x17442c885890302 0x2dfc1bd884711ba) (w 0x3ee4421883d01a6 0x11d41f283df1f4a 0x11943f8884d0a22 0x2f4429680fd18aa)) (q (w 0x160c717451586da 0x14545bfc569108e 0x69c5ea436d86da 0x1b344ab45158b66) (w 0xc4c18c882292af 0x60c41f883d1d82 0x23741ae836f06f6 0xdb4072852d0ae2)))) (q (q (q (w 0x2f56476831697a3 0x23741ae837b107a 0x212c1f4852d0ae2 0x212448b84df02aa) (w 0x2f44421415592ae 0x17420aac14b02aa 0x1ec459981ad1b86 0x255c5bf80e51d4a)) (q (w 0x1f446c3887908aa 0x296a5e8c36d02aa 0x2374528857118ce 0x334e376814698cf) (w 0x27245f9853f0601 0x319c669885117ae 0x21345e8883f035e 0x176c2d38b7f08ca))) (q (q (w 0x1ac44248b271096 0x1f446c3887912ae 0x25720aac36d02aa 0x6040c587b11666) (w 0x361c02a805b025e 0x255e07e845501ca 0x20fc0cc83491109 0x213421e885119a6)) (q (w 0x5544ab87d11092 0x604097495786da 0x55407e80e512ae 0x157428a495786da) (w 0x2c9e0c7812e8a2b 0x55407e8957108e 0x21e20aac36d01ca 0x255e1b68d870be2))))))))) (q (q (q (q (q (q (q (q (w 0x14b25bfc01517ed 0x3940978bd181fa 0x255c3e8819b06da 0x2fdc2b8851497ef) (w 0x255e42689570fa2 0x2fde2c985971bf1 0x4bc633c0fd144d 0x2fdc1b680e50306)) (q (w 0x38be0aa8957108e 0x38bc3e88c551b0d 0x5544ab884717ee 0x76401f415586da) (w 0x14cc318884686db 0x6ac66a495782aa 0x19c43e882011b66 0x1bf418c8a930a62))) (q (q (w 0x19c03b82db107a 0x3f4083804501fe 0x4bc09a883f1046 0x63c2f88c8d1d82) (w 0x131c25a87b10b06 0x21344ab84b3097a 0x14cc42385351086 0x6ac550467182aa)) (q (w 0x4743eb855d0fa2 0x208c41f8b6f05be 0x12d44288c8d0f62 0x23d45c389b30966) (w 0x17c43188c3b17d2 0x3f44268583031e 0x12be257876a92af 0x210a47ec1a511f9)))) (q (q (q (w 0x14cc423853512ae 0x2b46d6495782aa 0x18c40bc87d70966 0x1f4403385830be2) (w 0x1bc38c80d701a6 0x1ec40c78fa90266 0x211c29a884311fa 0x2a8633881550a66)) (q (w 0x20fc2c1836f02f5 0x1f4438c8aa10356 0x63c099806f1f52 0x211c33888fd0f62) (w 0x55429a88430a66 0x1bf45bb8a929543 0x1bc55080e70ab6 0x21340c78fa90266))) (q (q (w 0x211c33885351086 0x211a549c1550a66 0x2a860aa85330b06 0x14cc423884d0a29) (w 0x108a550caa102aa 0x2a8408289331716 0x255c5498127024a 0x55429a88430ce2)) (q (w 0xdb61b682548ce3 0x140a4abc9ff0781 0x1f5a281c133020a 0x378c06880d3013a) (w 0x1dac28181ab00ce 0xbfc28a85530fa2 0xb842598c3b1556 0x18c425a8c8d107e))))) (q (q (q (q (w 0x2e1c3d8884d11ea 0x312c0c78be910a2 0x15c428985f111ba 0x210c29988470ce2) (w 0x35b2281c1550a6a 0x145628188530a66 0x1f422f8c1811dd6 0x305442146718aba)) (q (w 0x2a4e3d884b307d2 0x137c70584eb1731 0x173c24e81b11526 0x16643758b4317f2) (w 0x2a4e28188530a66 0x361c28883df0f09 0x14d456f88790a52 0x482550c7f1082e))) (q (q (w 0xe1c0904b6f9bc2 0x2e2e67b86e496ef 0xe9c1d88e1916ed 0x2144262862f1716) (w 0x273c09943b18dd2 0x34c2d8812f16ef 0x3f46f08b6f107a 0x2dbc1d8884896df)) (q (w 0x140c429814b0be2 0x2a844218a93108e 0x378c09943b19b0e 0x214437486dc96df) (w 0x1dac6f18425098a 0x214c4268487094e 0xfa454988470a06 0x2fdc4a18df897ef)))) (q (q (q (w 0x14c4550884301a6 0x6ac7334bf78762 0xd5c0528169084a 0x13143178b8b11c6) (w 0x116c2088e7b10a2 0x211c28188530fe2 0xfa455088431526 0x752052cd871092)) (q (w 0x26142f4868704b2 0xa0c32e84c50c5e 0x1e7c2ed890f1492 0x1cd43b3884b0e42) (w 0x2946fc84870812 0x2fdc3eb80211092 0x21341d8853107d2 0x210c54988470a06))) (q (q (w 0x26cc41140a59542 0x214c07e80611292 0x29ec06743b18a06 0x2e343d884b30356) (w 0x153c040819f0282 0x1644a48df91046 0x14c4032805f0816 0x1fc40528c550762)) (q (w 0x211c28188530be2 0x29655088431526 0x1ec425981ab12b9 0x208c040819f171a) (w 0x19402f80591292 0x214c62a83b10a62 0x39ec42840658a06 0x211c2818853130a)))))) (q (q (q (q (q (w 0x1904169419f9526 0x2b92169c6e9169a 0x1f413f8235092e 0x2fa421286870cfe) (w 0xb4c42884c50c5e 0x1fc4426819f1046 0x17c41c9850310a6 0x67e4248a93108e)) (q (w 0x1042169c6e91625 0x114442183e9033e 0x6ac1828484833f 0x34c09043058c86) (w 0x16c40978fa90e32 0xec607e814b107a 0x2a447d8b4d0609 0x4743eb80a707ca))) (q (q (w 0x361c0cf85310762 0x210c052845500ca 0x214c2f887f11542 0x19654988470a06) (w 0x361c04a800f11f5 0x251406680d100a6 0x1ec40d580a305c2 0x21442da8b870966)) (q (w 0x211c2f8841717d2 0x16747e085711526 0x1442052c50310a6 0x21e429a83df1b0e) (w 0x34c63140a79086 0x8c03e87190f62 0x16c4097813301ca 0x29c052883d020e)))) (q (q (q (w 0x154c0328fc10b3a 0x211c338814b0ab2 0x140c42985f11526 0x96c7db40658aa2) (w 0x69c4268d0b1b46 0x41c2cc8847014b 0x140c429883d06ce 0x19c2054c065107e)) (q (w 0x211c7e08551014e 0x67e28188530b32 0x368c1d1836b1b35 0x2a2182c1a71656) (w 0x208c5f4885114ce 0x12d43b3830516a6 0x11940cf85710b6a 0x3f04595884d0aa6))) (q (q (w 0x214c2cc8847034e 0x2a6032883f0a06 0x21241d8c23517d9 0x12d418280a91096) (w 0x21342a98b2b0b6a 0x20fc0d384650ae2 0x3f042cc884700ca 0x2a60cf850310a6)) (q (w 0x214c29986e7176d 0x67e05485510a06 0x25f406582df1045 0x102e1f4805900be) (w 0x29641e83670149 0x19c629880fd023e 0x1ec4032883f0816 0x1812205c0a9165a))))) (q (q (q (q (w 0x1a3c1978255051e 0xa3e24281670c82 0x1ec437989f11045 0xa7414780a30906) (w 0xd7468583a10666 0x10443308c2d166a 0x214c29685310a0e 0x361c55084510a06)) (q (w 0x69c3f885510152 0x20fc22a819f108e 0x90c005428f80ca 0x34c05a81210532) (w 0x28c16f80cb0e32 0x1ec4411806700de 0x23f44d98fa90266 0x214c14780fd025e))) (q (q (w 0x29c0a584510a06 0x69c3f885510152 0x20fc22a819f108e 0x399c5c6428f80ca) (w 0x69c14784b309d2 0x29c22a819f108e 0x15440548065107e 0x19fc37a8a18851f)) (q (w 0x1b72197c4b309ce 0x211c37a84c519ee 0x6b42e8468f90a2 0xcbc34785330de7) (w 0x214431788890f62 0x140c42980a7051e 0x19441f85510152 0x1374790428f9092)))) (q (q (q (w 0x18bc4c883d10a22 0x28fc0cf80fd10a2 0x297c2ae88470a66 0x115428188530fa2) (w 0x2124032883f0aa2 0x2144317868e865f 0xb7c69180ca8d1f 0x24cc03380811046)) (q (w 0x28c34784e90816 0x211c0d38c790f62 0xa3c0208c550a66 0x2124197814b014e) (w 0x2a441f850310a6 0xc12053c0650aa2 0x176c57e8b2b0762 0x69c426840d1096))) (q (q (w 0x154c2ac8065107e 0x2a4032883f0ce2 0xa6434580ca851f 0x764090800b126a) (w 0x34c3eb809d007e 0x19c03782df0e32 0x3ea409987b11046 0x3f409788fd1366)) (q (w 0x211c0d3814b0fe2 0xc5a197c843107e 0x29449a8313043a 0x1f5c04e803f03b2) (w 0x19c037871901a6 0x26cc09987b11046 0x140c429812f11fa 0x19441f81a70296))))))) (q (q (q (q (q (q (w 0x15440548aa11086 0x12d45e140a58fe2 0x1bf41d8c76b043b 0x213405280ff020a) (w 0x210c032883f034e 0x2d842a880a91542 0x141c197853107d2 0x29c28188530a16)) (q (w 0x2a4550884300ca 0xa3c2a985590aa2 0xa6414a40a5908e 0xb7c06584a9016a) (w 0x25f421088230966 0x2cb401987b107d2 0x14a41e883e70072 0xa3c6c380a50a22))) (q (q (w 0x211c053850310a6 0x15440548aa11086 0x14ac4ec40339092 0x14cc0cf86e718aa) (w 0x29c28188530066 0xce2a880a91542 0x14cc6338e6b0ba1 0x154455080bd1086)) (q (w 0x19441f803310a2 0x29628188530152 0x2940cfc68f1091 0x140c42980650066) (w 0x15440548aa11086 0x194019819e814b 0x2a84421850310a6 0x39aa019c5510152)))) (q (q (q (w 0x28fc5a189d301fa 0x2946fc80330a66 0x210c053850310a6 0xce2a880a91542) (w 0x211a052c7c50609 0x67e01987d10aba 0x26444ea867d10a1 0x1b841e886e70842)) (q (w 0x3f4426e835d0a22 0x212407087d714be 0x1f440cc85510a9e 0x3154032883f0066) (w 0xfa42998a3f01fa 0x214c054819f1686 0x378c3b5428f8a06 0x155c197c0e7052b))) (q (q (w 0x121c09781330abe 0x29c426828f1bf2 0x20fc01987d10332 0x214c51f80fd00ca) (w 0xa3e0cf85330a06 0xa3c42187851521 0x66405387f10aa2 0x19441f80330fa2)) (q (w 0x3f40548c551686 0x14cc2818853147e 0x191c4c64033833e 0x212452f890f073e) (w 0x212c28188531542 0x158c5ba40a795b6 0x2ce20cfca930153 0x343a147c3e31f4a))))) (q (q (q (q (w 0x102e2ed8af71f66 0x3c1a26ec0f11589 0x10c45f145078912 0x2482218cc430a5e) (w 0x26d4295c0f1004a 0x181c5e783168ce3 0x4c2345c6110402 0x3bc3ed468f9f36)) (q (w 0x1ec23e2c8450f0b 0x21e607788431e2a 0x35ec6dd8a1f1711 0x24ce2f78bbe9113) (w 0x2df24a4c02707b5 0x12124aec40f094a 0x39da04fc3e5013e 0xaac4c2c0ff020a))) (q (q (w 0x6341cf83a30266 0x27c607f8d3a93a7 0x28661b583610e01 0x2a460d6856b100d) (w 0x40c54d85ab0265 0x29062038a409543 0x20723c7c0090f1d 0x6647e84005800a)) (q (w 0x28e608f8a38903b 0x24424e6c3431399 0x9fc33c84970a7e 0x2af41ce86d70daa) (w 0x24243588bcd08e2 0x15a42394ac58686 0xadc0ce4ae58ac6 0xf7c27084429627)))) (q (q (q (w 0x9f4235892296eb 0x2bbc1d1839f0d96 0xc8c7244b899826 0xfec7a98e2c976f) (w 0x212455d8850977f 0x147c2488bbe97c7 0x1aac35483070612 0x2fb60d88c40977f)) (q (w 0x1bf25fbc0ef19e1 0x3832541ca831dce 0x10647094c158d5a 0x17a4354851f07d2) (w 0x389c43d4c418bda 0x41c7e44c4b90e2 0xe1c47187f506ba 0x31e63f287f098c7))) (q (q (w 0x32265248c89121d 0x200a646c4f11efd 0x3f2c6354cd5835a 0x154c6584c6b8ff2) (w 0x32c647a85b30b6a 0x33c61838e2d0611 0x20fa665c3191995 0x7d42fe4cf799fe)) (q (w 0x31363518c4c83eb 0x108267fca4f1089 0x8e4246863f07ae 0x3392691c6230ece) (w 0x33967208d7b08d6 0x348c2468dfd0df9 0x146c27f85011246 0x33f43cb8a110a42)))))) (q (q (q (q (q (w 0x348e39c873b0e6e 0x366e46e82851421 0x125a7cb4f0009 0xe147c74da39cfa) (w 0x36ce2b48f229b5b 0x24926fec5371e39 0x14cc10349258a6e 0x2d1e0078b469c17)) (q (w 0x2eda706c4091eb1 0x188c5a54bb78c42 0x37b62318dec9697 0x22f2709c0e91d71) (w 0x8f415248bd8632 0x305e03e8c16854b 0xac2661c0811985 0x2b2c7d642a5854a))) (q (q (w 0xd661ac84128563 0x2e22209c08113a5 0x3dc48f49d39596 0x32414580b49713) (w 0xc6466440c981a2 0xc64114428b8d32 0x5047b74e1985ba 0x1b9c7874e2f93fe)) (q (w 0x392e1a38fb69c93 0x399e6318c6b1269 0x359c1778da9089d 0x36a60868103021e) (w 0x1e3a73ac1a30741 0x161457a4e778026 0x37366e687a1089e 0xd346dd826112a9)))) (q (q (q (w 0x257c2b08d7a9cf3 0x1e0422786b1077a 0x13f445847818e6a 0x14fc363495f915e) (w 0x19bc0054e7d8d66 0x3f82741c247049a 0x252743c015023a 0x272275bc00f002a)) (q (w 0x2ba410a4eb98d62 0xc941918306842b 0x2ba62cc8c54864b 0x3af62b185691d29) (w 0x43c48587ab0a39 0x136c2cb85d08f57 0x33662488cd89daf 0x1d9a521c46d1485))) (q (q (w 0x2cfc3cf84ff07aa 0x24221eacaf50a3a 0x13320a6c14d029e 0x53e234844f0aa6) (w 0x3bae246848b1421 0x83a783c11f062d 0x1aa406d830915ba 0x1b408787ab0d5a)) (q (w 0x363438c40db8102 0x4cc4098fa9025e 0x83e2ae857d031e 0x1eae14082850bf9) (w 0xcb6212832d0845 0xb941838a3505f1 0xc542ff82089027 0xcb22ffc5271406))))) (q (q (q (q (w 0x90c2ff4a039e7e 0x309a2ffc52f1b4e 0x2343aa4a358ad6 0xb8e1c382e28eab) (w 0x2402581c6e91605 0x80449b490186f6 0x1a6448e8fbc926f 0x15dc3b5491d8702)) (q (w 0x3934245884d1a76 0xac04080dd0726 0x35429883e912fa 0x15c456f88431d82) (w 0x69c07e80330b66 0x4bc799813481ab 0x338653f8ce09a77 0x21246448aed1b5d))) (q (q (w 0x2b6c294884b07d2 0x2bbc2d985710916 0x140c29a8e4d1826 0x69c1c9884d0066) (w 0xb144224f0b9086 0x30dc4234f0f9e16 0x120c3224c378ad6 0xffc054427784ee)) (q (w 0x214c2cc8b430b9e 0x1bb4275853702aa 0x281409c854682ab 0x28446cd86c90c76) (w 0x166c42986b11af6 0x2a42b88acf090e 0x33345fc87d10aa2 0x21142a585391562)))) (q (q (q (w 0x208c42686ed02aa 0x556307884b0c2a 0x151e31e8d5f1b75 0x1c12364c57b1b35) (w 0x16c409982ed00ee 0xe1c41e81071572 0x15dc22786e106ba 0x12f442886e9109a)) (q (w 0x140c429852512ce 0x17c42db85b30916 0x32245a44f1d80ca 0x2122791c7670f3e) (w 0x11ac7918f279392 0x213436386c304c6 0x2ae441e4f238a06 0x1a9c626835d070e))) (q (q (w 0x212c1f485771e46 0x210c29a8adb0a52 0x16cc2db848b1e3a 0x140c42980650a4a) (w 0xfbc47545f18be2 0x378c77284249e3b 0x19743cc879b0e8e 0x51c6a18bf88cbb)) (q (w 0x1b9c4c14ee58dce 0x67615e819c9e47 0x211a4b6c6b112d9 0xf444be4f338be2) (w 0x361c42183e90a22 0x15ac5748adb1686 0x186a79ec5330b32 0x3cf44238a6f0a4a)))))))) (q (q (q (q (q (w 0x14960198bab0fa2 0xe744b985ad1391 0x86414289490742 0x1e7c3a98b070cbe) (w 0x2e5426287670e6a 0x123415c862f109a 0x1fcc4b945ad8936 0x272436581cf0d66)) (q (w 0x1d9230dc62f14ea 0xfec28e8b371ace 0x150450f8d550082 0xd2452f8d311b0e) (w 0x2eae15c862f109a 0x1acc1428b810bd1 0x355c50b839d0d46 0x126c15c8d81091a))) (q (q (w 0x29721cec62f1bca 0x115c14284cd0302 0x1d842cd82410eee 0x253c5d08df90ebe) (w 0x297c2598bab143e 0x210c29c8347066e 0xd24698853d108e 0x1b342d6861b073a)) (q (w 0x126c15c8d81091a 0x212c29288451bca 0x181a5c0c84d0c5e 0x2e861f4841d190a) (w 0xa0c4b9841f0431 0x287c69889231392 0x2e0420b861d1742 0xe741a48337068e)))) (q (q (q (w 0x191c246849b0b5a 0x14944228d811bca 0x18bc33a820b109a 0x149636682b91096) (w 0x126c4918d551b61 0x365469b8de51c76 0x149442986b112da 0x149615c862f109a)) (q (w 0x1c046ec86531b01 0x25cc1ed87530eae 0x1b2c0e481cf0d6a 0x11143178a751392) (w 0x29841098c028b5b 0x1a945f185e90a36 0x36fc22286750d46 0x1c62329cee70c5e))) (q (q (w 0x73c109813502a6 0x34ec3ad89488ea7 0x25b67738add14c2 0x1aa43a98c030a35) (w 0x285c4b685e71c2a 0x2114773880b0ca6 0x11146df85ad00ca 0x2afa032c62f109a)) (q (w 0x1a1c6058d7b0ea6 0x1c143d0844f0936 0x18bc426880b143e 0x1a1a28dcee7039e) (w 0x355410987470936 0x1d7c0818a9b0266 0x3b9c28d83fb19f2 0x20fc032862f109a))))) (q (q (q (q (w 0x211a28dc1cf0a4a 0x2b6c2f888530b32 0x35543a845ad8a06 0x2c344b6880b1536) (w 0x3b9c28d8a751c2a 0x105c317884d00ca 0x20fc42585ad108a 0x2044b740658a4a)) (q (w 0x211a28dc0651086 0x140c2f888531f0e 0x4cc07e851b108a 0x20fc03288430102) (w 0x145442340658a4a 0x63c03245158be2 0x2724640861a8a37 0x1ad46d4851c8b5b))) (q (q (w 0x7e22f3c6a50d66 0x43c38182190e5e 0x287c28e804f0252 0x285c0a88d310a82) (w 0x126c24685ad0bce 0x213459b8d810d0e 0x211454d851b0c5e 0x20fc03281810a2a)) (q (w 0xe1c18e41298a4a 0x351a0a8c3c713ce 0xccc50b81f98d4a 0x16b63f886eb02a2) (w 0x2afc21e86b91581 0xabc3d885ad10a6 0x4a414e82bb0546 0x1454422820b109a)))) (w 0x149441f80650302 0x94c51b108e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2474716443648698470507902916509702),(2,1966243),(3,9408924968811891458255),(4,80273342496881),(5,9408911456361258516642),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(25,14429167668),(29,17047003262),(30,2150175604651528522723952710385693),(46,13825794191),(50,4169423583349177655328),(56,391853304319385607),(63,70126184053338426080682036),(69,7969930299079226695813),(73,574464631308591724591334948998),(75,5192928280801351680877521479065652),(76,32644391690834856225513489),(79,8707854109071897665669),(82,2292174757820739149434899954876460),(83,549711876295792860367298134048),(84,123709890871348),(85,118760409899029),(94,631416523499147818683400200244),(100,62871743399174749788635270),(106,7932536836596580032535),(109,17614340000020799763022603490863259657),(110,436891499951816712),(137,47832917008403),(145,65289927264474060448079904),(148,4169423583351996317737),(156,32039412254162035220389915),(157,569520428081633533429688893576),(163,9445818456959042035872),(166,69821203193877),(167,1010260625736846556095587090448),(168,5192928266292470737374171620442257),(170,72846377827940186456891444),(172,6510272541),(176,66498004403236016451911820),(178,123709890871459),(189,423372451980943379),(196,14832771124),(201,463924641380319239),(206,62126769283089),(207,1013428127484354612),(208,53332622712861),(219,1837528577726980174),(220,2150175605558518084890146145402897),(221,68010194889103056108527801),(222,1148550411701723343),(223,67076987953229),(234,10773132750418941878276),(235,10773348923201055662084),(237,391851654716334102),(238,3210017225841173512199),(239,105007051874326),(240,11544076420),(245,262459912940286395874350874628),(247,5756041750219114340405),(250,727941992360187564790974316550),(251,1013428677844263047),(252,8255160407),(257,596756922371597852265510412423),(259,1013430327178879126),(260,1035923583082487942),(262,19647332235249081842548777),(263,3579087232897445691414),(266,2029367053930694230052),(270,53331616145440),(273,70427603671345663134802062),(281,152464114416255167625737540604492534398980),(282,6778396717),(284,572019280922140745),(288,1769972931565568044),(292,12818833495),(295,6510329885),(296,508962286787174420),(297,269902968825080357342985797678),(298,102266259734690),(306,3910957470745740214294),(309,9445800424966601416864),(315,1941645),(323,1035925232349929606),(324,77077913371508819166044296),(325,8523265057398753403042),(326,69826572460105),(327,8523364146487838040226),(330,32039854985043498124853257),(331,131403989049519),(332,16040190086),(336,14610298719827592028177),(338,18611342099260499994968271632342663217),(342,4501208238510296932360),(344,1783476034336047136),(346,6174449693),(354,6510313559),(356,837766848812695697),(357,633883637574137173534135525521),(361,9408924972110560370878),(369,5192928280497533621323845277581456),(375,17531416866987303042596868),(384,314470926044032841772473876543),(385,4058747614811174461495),(386,32040113293504825300361264),(402,33539064520726),(403,32644391618763516815966236),(404,62129789706317),(406,11953940559863398596612),(407,262470492037476336639536177161),(412,262473815661025964751375802374),(418,905316443028357136),(421,454903698095767557),(426,77077322904561673680732317),(428,5172583969359294480625076112867462),(429,12685009052),(438,3975812848604850446953719545266309),(453,4362526749),(455,3557064733),(456,52232104517700),(458,262474118076930293647676858374),(460,1013430327178879111),(461,8043748802220925706402),(462,4169441597748559708201),(471,1157531219388670118),(472,119687567288490561699913760),(478,4169455102501000265774),(479,77077913371520365246292130),(482,633893309312767021187264168093),(486,887298196832829572),(487,896305396087570564),(490,172883715394664809134848451648333069983766),(499,112163609419908),(517,2150190464162686841557547969822724),(519,963883583378350214),(520,1035941177416278150),(521,3911038542137377759236),(522,1035945575865442438),(525,59927746158624),(535,2271810629665761341916591130017801),(536,8597218685024631701641),(538,12818833505),(539,77077876473539612779143337),(542,572019282197389341),(551,1837526928123871308),(553,923326993851793540),(555,8302034746649273958557),(556,932334193106534532),(558,14647106647829904506884),(559,986377388634980484),(560,14966317111),(561,119860593524899),(569,981897982156013608),(588,38387453479846891496267846),(589,6778658893),(591,8301976195999921086516),(593,7637744768020833730696),(599,262470492037476336638797881348),(619,557136191468596071847114055732),(622,216057591799814),(634,262470492037476325643882905604),(636,9194627137),(637,972895730300788883),(638,463926291520200745),(641,14429446196),(643,56630687965263),(644,831929559901807477600748306448),(650,118210453307444),(653,4169423583352197644329),(658,4169423583350050160681),(661,30240126607365),(673,441403896880578610),(674,32038674289823494663495684),(675,69825767161901),(677,8301904116413905666089),(685,436891499951816733),(707,745559),(721,7121271975400181121186),(728,40135865663495),(737,69826371133505),(739,6510329936),(750,224307217989731),(755,37177937332891758153334788),(760,118210452791348),(767,4726353624198287716819880534933654),(773,9408924972108949561510),(781,279806489139372406741433647145),(783,14905541226988472623148),(787,7181353014),(788,283753167957860360),(789,52894415588128770270330886),(792,8523620432),(796,8032148673972105493696688813457449),(799,13429734148748914294828),(801,16108069036),(802,15906472108),(813,13503521126143398363182),(814,20937612838342762561661906167821352978),(815,13503584176538181550126),(818,5192893615759983984532187396718749),(823,1080995317645164718),(824,30240126795781),(825,1144045712428351662),(833,4169450593401734242312),(837,596759038545220537671904321705),(839,900812294114689044),(841,38387896242231008649756716),(843,5192925804921273141655915116216513),(844,869299743725289634),(861,4021845122763840700453),(862,67625804152854),(863,67626206666772),(868,69825498636335),(871,3800421132488084480022),(872,8191322751510791733382),(877,631419546256445733528854118550),(889,68010268698602297355378833),(891,213856219611140),(892,572024229798355023),(893,216055242866692),(894,218254266122244),(895,633894820470041541673427067048),(896,1751958533056086060),(897,222652312633348),(898,224851335888900),(899,454892702644117542),(901,127008023060503),(902,3252489),(903,69822679785494),(905,3186959),(906,3318031),(907,3252501),(908,1918587496001439842308),(909,3350805),(910,3318043),(911,3350811),(913,3219749),(914,3252517),(916,9445818464104860688529),(918,3252519),(920,3350823),(921,968375087236694163),(922,1751958535203831884),(923,1783483730447679532),(924,1819512527466643500),(925,1842030525603495980),(928,2271751207637107473949635981131780),(930,98531513046213137300832328),(931,1769972933713313868),(932,8892402629996791210129),(933,1787980734951661572),(934,3350845),(938,70125113957525223443341445),(939,3252549),(940,3318085),(942,222653050953734),(944,3252551),(945,3318087),(947,1824016129241759820),(948,1787978535861379090),(949,1783483732595425356),(950,218259904036963),(951,3318097),(952,3318109),(956,80273342496875),(958,756685010740740136),(959,80273342496868),(960,2576145826152717039800105996599342),(962,963856087936049173),(963,900800198816596040),(965,864771401797632064),(966,1143994578694602878),(967,131951194325124),(974,963850593599782998),(977,819735405523927094),(978,1035908187637710950),(979,1008886589873487968),(981,56629546967087),(982,657604719426961424),(987,7121303500047816253494),(994,117658213859349),(997,1153061708313141455),(998,7932757550916841644097),(1003,80273342496820),(1010,53330676531253),(1013,3911173669917072728105),(1015,1787970838340345860),(1017,32039854985043498058162180),(1019,123709488226502),(1021,486444288650321940),(1022,887268506998317097),(1023,56627600588807),(1025,77077913344508114605703313),(1027,9445746396615218036881),(1029,5839044627),(1030,9445746396066469306528),(1031,56630687899667),(1033,633883637574033531911652163604),(1034,56628540219439),(1035,9194176532),(1036,47832446869511),(1037,62129185718332),(1038,4362584093),(1039,495452590436966473),(1044,454900949786730537),(1051,262470492037476330044412796974),(1056,262461424171356899302904479748),(1063,8560329651539981877303),(1067,262461424171356899304313880582),(1074,6375858196),(1077,463918595274448951),(1084,900799092257636373),(1087,9408852910117402279988),(1088,32989040254996),(1089,9408668240540165488790),(1090,69823350931488),(1091,508962288129409041),(1092,21103685195795039621009884146433376300),(1093,571992890360987677),(1094,1035937871297044532),(1095,77380661380311127124476073),(1101,67627347927078),(1108,572019281996005414),(1114,274854728576352975323606138924),(1118,5192893603971444565228516766138525),(1119,51682885509175),(1123,53331481591825),(1127,4058770141607484596265),(1129,56631426015279),(1131,62129185398829),(1132,85766269493300),(1133,463922444504809545),(1134,8523595838),(1135,8523595831),(1136,62128581353501),(1137,1148524020670759074),(1138,110621398472192531379150926),(1139,144296673057056455053620468507754268778502),(1140,77077323026176458423279776),(1141,6510272582),(1142,91816133959750),(1143,463909248217432086),(1144,463922444504735766),(1145,8523620407),(1146,53332622811168),(1147,2576128480483544409433133333757958),(1148,69826572509246),(1149,66498963579883003948712076),(1150,53331213074449),(1151,67624126308374),(1152,69825297047574),(1153,51682885394454),(1154,34088551882774),(1155,47832917008437),(1156,8523579452),(1157,47834259308599),(1158,1013428127551529110),(1159,60480052568134),(1160,277332120402588647808677019694),(1161,1153061708514517182),(1162,70126220757662192326295574),(1163,1040450275608436886),(1164,572017632124526614),(1165,77380144655278989490192553),(1166,3914978002217119378890358059499653),(1167,990910679036272788),(1168,30240126828564),(1169,32039854985043497118449708),(1170,8892371098751414640836),(1171,7933005284632488460420),(1172,101167351906367),(1173,279806489139381418888288976900),(1174,127558852092039),(1175,972890232944042131),(1176,8781695141206178586793),(1177,2555860939762476901350322098241609),(1178,1148522920622260386),(1179,70126220802706441380372616),(1180,69825498669118),(1181,16040058974),(1182,9445746396066468855963),(1183,1144045712428294318),(1184,1040432681274646678),(1185,999920078253432979),(1186,9408924951217222000800),(1187,8855509139098915356855),(1188,1459208065542299657),(1189,67076383744029),(1190,495452590638293065),(1191,972890232944042132),(1192,69823350833184),(1193,47832446959624),(1194,32989040255012),(1195,477902285929783029324777259165),(1196,67627213692964),(1197,34088551882790),(1198,9408803357876647608454),(1199,8486511133004046704681),(1200,72846082535910472508784797),(1201,131953610039350),(1202,1080981565628784726),(1203,508960090381426720),(1204,9445818464106941382860),(1205,35737685065760),(1208,10133700616),(1210,557138307605699110213405393046),(1211,508966136889843753),(1212,131954817998920),(1213,53329065590801),(1214,40136872591401),(1215,10133700628),(1216,67076383940677),(1217,9445818456959444811977),(1218,3911002512239773278212),(1219,35738288988177),(1220,508960089106333764),(1221,10846928735012546469897),(1222,140203706269759),(1223,8523296573793340145704),(1224,59380406452284),(1225,900799097895395409),(1226,92368641007625),(1227,105010273116201),(1228,69825297104947),(1229,8892344074404938391697),(1230,53332622934045),(1231,1153061708312879287),(1232,122602056810528),(1233,963849490866184201),(1234,77380144830927622167199917),(1235,238713322789208069),(1236,9999482902),(1237,4362526758),(1238,14942191480071667204102),(1239,30240126844950),(1240,67077793497165),(1241,40134926139414),(1242,29139205685253),(1243,454903698095988777),(1244,62870636653085369849487502),(1245,6174507059),(1246,50581561843732),(1247,77380144655278989489971345),(1248,29139205799955),(1249,454903698095939622),(1250,9371909852130196578344),(1251,4868332964281059952614886513688712),(1252,67077793423452),(1253,67077793030189),(1254,105563585749045),(1255,1918587496001439866886),(1256,120960775135253),(1257,27808614629904193870594080),(1258,4362469405),(1259,69827176357953),(1260,8486515704233505390726),(1261,9999933469),(1262,9445818464106941358256),(1263,40135395975206),(1264,963874786144207011),(1265,69825901289545),(1266,495452589698629654),(1267,633902376256405123706014400657),(1268,62127306489873),(1269,572024230469492830),(1270,14362534021),(1271,66497856833787026402869393),(1272,26642407428),(1273,1013428677844263110),(1274,3959857188),(1275,1013430327178879174),(1276,972895730301067411),(1277,1148541614467588279),(1278,109960826789897),(1279,869298643609600157),(1280,60480052568102),(1281,30225839030262361019695108),(1282,38387490413869084560539692),(1283,2576168110887181723843884893962256),(1284,8523538487),(1285,633883637574137181230851162269),(1286,572024780225306694),(1287,9445746394416463552672),(1288,8523726942),(1289,77380144799408473029337248),(1290,77379554476576516559077533),(1291,67077793423420),(1292,1751958533525987372),(1293,12818833502),(1294,3984951628018747736073),(1295,59379735519302),(1296,633898145016036472505312231584),(1297,633883637721715641268445642897),(1298,1148524020201087142),(1299,123709958054038),(1300,4706053881015717925517961905356932),(1301,8523538494),(1302,8855401035659521876039),(1303,1148544911861473446),(1304,62127306473489),(1305,9408852906269715120199),(1306,1013428676904329349),(1307,14647138180724011745284),(1308,1040449723772100743),(1309,53330005270545),(1310,9445818464105330507885),(1311,1148541614534877334),(1312,1044962120633344135),(1313,67077793226821),(1314,508966136420106257),(1315,72846082459336082153635976),(1316,56631627399206),(1317,463926292795432998),(1318,6494006103054195196039),(1319,8523538497),(1320,8523726910),(1321,140754602934335),(1322,9445881505698315427862),(1323,1824016129577377868),(1324,1153061707239137455),(1325,1080990362929848372),(1326,508942496181780497),(1327,10469515325),(1328,2804229396312321228806),(1329,900819985864597567),(1330,508942496182009901),(1331,1148550411634270377),(1332,62125158727697),(1333,454896551270432809),(1334,508962287257034793),(1335,508960090381426753),(1336,6493974569610130817105),(1337,2150185509078721687471752109957157),(1338,59380406648868),(1339,508960089106317320),(1340,262474420308376188456381071364),(1341,869296994543485073),(1342,218256749289476),(1343,15053052129185513554001),(1344,62126769553453),(1345,14647106630235101306898),(1346,53332488708128),(1347,508942496047636512),(1348,9445746396616225054880),(1349,7121262956098378498064),(1350,9408924975956904779938),(1351,4161200147),(1352,1153045213155139729),(1353,1013430876867403828),(1354,1085487370991116421),(1355,122060220735686),(1356,1148536666665377993),(1357,6308945939),(1358,972885277892935702),(1359,981897982156210240),(1360,436900296984256520),(1361,391843407506776071),(1362,1144034165945630846),(1363,62871559003799854209179781),(1364,508960090381459488),(1365,8523595835),(1366,2147549191),(1367,7584178256),(1368,1085491218744877213),(1369,423386199030833174),(1370,7932996253789706584092),(1371,9371914363979785339006),(1372,4161200178),(1373,62129185767492),(1374,876604),(1375,69826572492860),(1376,262462633392378466706752110620),(1377,594278925824170941534547869856),(1378,572013232131653685),(1379,66498889973052344076763197),(1380,66498889973067737440952468),(1381,876636),(1382,6174507067),(1383,6174498845),(1384,69827176046639),(1385,69825296998447),(1386,277330607695589446404865884176),(1387,277330608876325199904686833680),(1388,277330608654923736974124187664),(1389,127008492937417),(1390,2804229396311583113222),(1391,122060220735638),(1392,7181475876),(1393,56629546868774),(1394,1013431426019033128),(1395,30239858483222),(1396,1148541614534877319),(1397,463918595878494230),(1398,463926291318824992),(1399,6174548027),(1400,114912388489348),(1401,436892599463755784),(1402,110621398517234025747955790),(1403,56631627227183),(1404,59380540940324),(1405,463924644064911433),(1406,463924644199129120),(1407,3691249672),(1408,1459210814321369092),(1409,77077913376038258994585776),(1410,59380540940356),(1411,13503584176538181550119),(1412,756683909819277361),(1413,77380661164111953510400169),(1414,55531578957860),(1415,8523702366),(1416,2576128491365168170659189591752748),(1417,35736879603729),(1418,47833453936695),(1419,1148550411634532553),(1420,56631627014151),(1421,72846340826363998915141768),(1422,43985364631593),(1423,572024229395554336),(1424,67076987691053),(1425,69823350923296),(1426,4021845115616411033608),(1427,6509740052),(1428,108312969494662),(1429,4362559520),(1430,53331213451281),(1431,51682885427238),(1432,30239321489415),(1433,1013429776952729652),(1434,9408879932265995960510),(1435,55528558764037),(1436,127008023060630),(1437,8523620414),(1438,14966317118),(1439,314470623664994976676645617668),(1440,508960090045882400),(1441,123709958054086),(1442,3691397158),(1443,8301958159064376705157),(1444,277331515939669833294834925612),(1445,33854018585804027250196524),(1446,9408924967160811716770),(1447,127558852305022),(1448,1148550411634417830),(1449,14905446628855839596585),(1450,571992890025566240),(1451,981902380337037398),(1452,515045322516465967765447049350),(1453,972895730301067399),(1454,972895730502393991),(1455,981897982156275909),(1456,55530236723205),(1457,56631627382820),(1458,508966138299252772),(1459,85771571437601),(1460,1080973868241920017),(1461,508942496181952553),(1462,8191327264456267980946),(1463,1787969186388164626),(1464,77380144799411770892746909),(1465,1085473625552068770),(1466,8892375597402568597640),(1467,15717216372723782286196742),(1468,52231030439944),(1469,62129185620016),(1470,1148539964663324862),(1471,10470203527),(1473,47831507435527),(1474,9408924972108614082722),(1475,53332622778385),(1476,8117540282665146753171),(1477,9408839381170336399440),(1478,8191322686632289894408),(1479,77380144655277889709908113),(1480,1080983771162443888),(1481,70125667467949770584162437),(1482,7248552027),(1483,8560262142083443769477),(1484,9445881515601102094542),(1485,65289669010057028514799751),(1486,1459217411391135748),(1487,572019281996062761),(1488,589329584920139253104685482025),(1489,66498484090639526938181777),(1490,1153061708514181295),(1491,8560262142083442728969),(1492,436893149622231072),(1494,55531914502217),(1495,4362526770),(1496,130305551278212),(1497,62126769537041),(1498,463906499438460975),(1499,32945590051500394952376348),(1500,2150190451166623604740542028726276),(1501,56631426162767),(1502,8560118005452541853745),(1503,2069050920415447162142730443997190),(1504,454914143926263849),(1505,53331683303456),(1506,855785096552505513),(1507,1148538315999994054),(1508,1148550411634417862),(1509,6174695484),(1510,67077457584181),(1511,122608969900183),(1512,122060287959063),(1513,77379554490087314904653984),(1514,7010586989211723538502),(1515,69826572509278),(1516,117656267448372),(1517,1040455223477985487),(1518,1035950524204638342),(1519,508962287794004021),(1520,9445881505702342918306),(1521,131947972558900),(1522,69521536635570077278847113),(1523,131404995559591),(1524,508960090515644448),(1525,119687567256963715040878663),(1526,77379554463065167384551569),(1527,8486475169636828758150),(1528,8523358261),(1529,508963389319012425),(1530,43985364615209),(1531,29139004432392),(1532,9445746397715736297524),(1533,42373057341170530489616977655539933334),(1534,7248240693),(1535,53332153073729),(1536,8486358059002946240680),(1537,62128782958640),(1538,262471701406067351385574809604),(1539,633883637721724649017456173201),(1540,62129320009796),(1542,569509848836932696514374058118),(1543,77380144848956865694474416),(1544,53332421566496),(1545,50581897322528),(1546,391853303447052295),(1547,4899127313),(1548,508962287592579113),(1549,29139205857302),(1550,53329870954518),(1551,53330676203540),(1552,9445881516150320775343),(1553,1085491219885858868),(1554,77380144799411771899830473),(1555,990910678767476869),(1556,62127776063527),(1557,132506654990537),(1558,1153061708514517214),(1559,968374535333118004),(1560,1148544911525994665),(1561,9445881514501254799550),(1562,9445881516150522241214),(1563,8154167996304492863540),(1564,121509860581509),(1565,8523620444),(1566,30240126771220),(1567,3557179421),(1568,4685647648692717969927673024380950),(1569,118761685901462),(1570,4161200181),(1571,1040450275608289415),(1572,53332622934081),(1573,77077544396099341609861184),(1574,9408839381171007447110),(1575,9445746397715736297629),(1576,8523276341),(1577,72846082666534654589804701),(1578,122060287959175),(1579,9372026980913873797318),(1580,4362526773),(1581,633883637795466583818462560413),(1582,72846340682231216505757705),(1583,4888645092304779248445423617441966),(1584,69521425955105635424600198),(1585,140200686117036),(1586,35738289143837),(1587,123709958053911),(1588,9445746397715199426717),(1589,12886466723),(1590,4362567735),(1591,77380661308244735987212496),(1592,1148541614803345562),(1593,1153061706366836926),(1594,3691421725),(1595,571992890495377430),(1596,89616707756094),(1597,35737685082148),(1598,62871706577752443885592712),(1599,72845344589573134576918664),(1601,100616455241791),(1603,72846340934460285912645768),(1604,110621361578704934185582662),(1605,1148541615004688436),(1606,77380144799411771899355281),(1607,454900950122274857),(1608,69823350874141),(1609,1153061708313141463),(1610,262474118076966323544475885574),(1611,986374640124461203),(1612,35738289086496),(1613,423386197419933718),(1614,66498483964537087903039633),(1615,591805464962424588981524570308),(1616,8523726871),(1617,5838733332),(1618,88859848212345678522023942),(1619,549501282114150470),(1620,5839003668),(1621,423386197889835030),(1622,51682885484599),(1623,3557007382),(1624,262472608247942953555219284000),(1625,1080985420429500528),(1626,69825498357789),(1627,67076383744045),(1628,53332622835729),(1629,8560068465856640852101),(1630,50581092057133),(1631,9408920467961177161871),(1632,12886450351),(1633,3800470679781305139209),(1634,12027736547755672788998),(1635,15089900570890291265540),(1636,1040435979876753577),(1637,106115154436265),(1638,9445818456959310438560),(1639,1040455223679312073),(1640,53327790481416),(1641,8892344072205176938656),(1642,77077913344508114605678737),(1643,122601385639958),(1644,8523472967),(1645,69826371084375),(1646,53329065574417),(1647,22542538801169),(1648,123314603042287727034343456),(1649,77380144799411771631214737),(1650,69824156344390),(1651,32039855021076143770533906),(1652,1153061708312854623),(1653,633902376145341804362129260566),(1654,69826371133527),(1655,8523726935),(1656,88859811125191751070040070),(1657,56631157776391),(1658,70126220897290829648175238),(1659,105556606107656),(1660,30830486416546749686530052),(1661,262473815845488901887300255748),(1662,314468810017979606455237853228),(1663,117656267530292),(1664,5839003656),(1665,8523358268),(1666,6198813155830516449320),(1667,17946728128607861300258961841545658412),(1668,30829305680793252013326340),(1669,53330676531260),(1670,69825498456117),(1671,32038674249289996760563716),(1672,105557210333213),(1673,201761591705604),(1674,963862685005815845),(1675,21762140573662811898560516),(1676,3689740663647176556573),(1677,262460819745340580137078677510),(1678,1008926177124515936),(1679,32039854985043494433767428),(1680,436896997912944708),(1681,21103705478201922783735284258954395692),(1682,495452587550883862),(1683,2576128491667288945098401473675268),(1684,999917878961954963),(1685,454892702778335252),(1686,572013783632502857),(1687,53331481927712),(1688,32040076413534073967443996),(1689,247606143699950350403966746630),(1690,139644151234580),(1691,572024230469533775),(1692,3984951620871116988437),(1693,1842020079102066708),(1694,67076987822125),(1695,463926292795170823),(1696,14610298741271156154444),(1697,1148541615004549172),(1698,8117540284314414530693),(1700,8523538514),(1701,88859811120683203371794438),(1702,130857387474983),(1703,39035414544391),(1704,34156250045217882449068076),(1705,68010268698602296885616785),(1706,7248535643),(1707,7248248891),(1708,131948576776265),(1709,454892702644117512),(1710,262472608284858969594500530180),(1711,55531914371117),(1712,1342316552),(1713,900799093062926353),(1714,463922444504588329),(1715,224855966539780),(1716,463901001410486280),(1717,2804229396313730621446),(1718,77077323008161509151080500),(1719,463918595744276548),(1720,104465954168871),(1721,463918594066391081),(1722,70125999545369695016329352),(1723,1643872141999194156),(1724,1787951593262489606),(1725,8523710556),(1726,14832099436),(1727,508966136889974829),(1728,62129789771824),(1729,4095641094161963606038),(1730,262472608284858969597185212460),(1732,262473816103792862365304913926),(1733,72846304040972138493558980),(1734,51682885427219),(1735,267427088340627182874993737772),(1736,4362584112),(1737,262474420123940274566078980100),(1738,7248289851),(1739,8486502191785355886792),(1740,25994783138088232987705348),(1741,8523595823),(1742,104465886920727),(1743,1002769818758124531896023425045),(1744,454899299512557576),(1745,1044941228771451043),(1746,262473513614020486333089488900),(1747,869295895434592406),(1749,40135395975204),(1750,869295345141883030),(1751,1652879341253935148),(1752,8523595841),(1753,1153045214564819145),(1754,876612),(1755,631422266376334270451305169053),(1756,508963389520125993),(1757,8523710524),(1758,252556090025577527100190015492),(1759,62129655373895),(1760,7181492262),(1761,14966317121),(1762,495452590168531017),(1763,508966136688746544),(1764,1035941177416278159),(1765,69823350874144),(1766,1010197459584191178946355249228),(1767,490917101146767368),(1768,17614360175956980680733000241349042180),(1769,2150190451166623618253540068524053),(1770,9408663730892821413952),(1771,14966841471),(1773,1783483730917580844),(1774,391858250309730311),(1775,314467903139097911851825332262),(1776,1153061707239137463),(1777,218257957208073),(1778,508966136890007593),(1779,8523210791),(1780,262470492037476331143723073580),(1781,8117540284860613075076),(1782,557138912068617926376648736870),(1783,62569032400989367489888392),(1784,1157565304919687264),(1785,887264655956156457),(1786,53330676514871),(1787,77077913407542564389929117),(1788,119860593524788),(1789,17593662578695),(1790,9445746396616157946057),(1791,5838905373),(1792,77378373745326065670439072),(1793,59379802447925),(1794,67623992074276),(1795,14905446628856040955950),(1796,756690503667785768),(1797,123709756727446),(1798,1044962121640239311),(1799,9445881440274957778999),(1800,77380144848953015792959657),(1801,3557064723),(1802,62129185521700),(1803,117660093702307),(1804,72846340790326953747202212),(1805,633902376256387104910129512608),(1806,5838708756),(1807,118478530806414892184436742),(1808,1153061707239252167),(1809,77380661380311125580972207),(1810,981897982155915292),(1811,1148550411634614494),(1812,77380144857960215047700649),(1813,508942495712141344),(1814,10847144917140509089798),(1815,66195809909387146512580765),(1816,572024230469156911),(1817,490925348289396781),(1818,14905541230839514800181),(1819,77380144799411771899764896),(1820,572024227247915055),(1822,90713736273973),(1823,103907406004244),(1824,51132458672198),(1825,118761685434439),(1826,77378373722800370482413725),(1827,68010047270111171421732997),(1828,1148550411634614491),(1829,32038932575773971064291350),(1830,864744460943753268),(1831,828762947891224663),(1832,118478493705750165850341382),(1833,47832447057940),(1834,58337681405931764137042065),(1835,572024230469533743),(1836,35737819324452),(1837,1013431426018943123),(1838,572024227046481959),(1839,279805279438555332391464910852),(1840,30829305680793252013350916),(1841,77379554359464781218594973),(1842,391853303446970388),(1843,140200551833772),(1844,648558482005688342),(1845,8301759999025867030550),(1846,40133650972679),(1847,1044962114592628775),(1848,17614319690375608294463702585332269060),(1849,277331515939669825596911108140),(1850,35738289045521),(1851,8855419053362740609158),(1852,69822679785517),(1853,1148550411634589889),(1854,6376087612),(1855,262474421489161483201370275844),(1856,2150190451166623586725043672072196),(1857,631421964071223004234954236066),(1858,270245116848013317),(1859,69521425950597087592112275),(1860,963883583378350223),(1861,486447590205202473),(1862,1085494517682479270),(1863,9445818460256972906672),(1864,1013431426019328133),(1865,4706014259679983407852216372035721),(1866,981897982156275784),(1867,62129185456179),(1868,436900846203306001),(1869,22542136033287),(1870,122105677222655503794348064),(1871,29140413947945),(1872,3431418694817707868166),(1873,40134322061329),(1874,40136536653841),(1875,35736074240020),(1876,311994441502579288907440308268),(1877,238718270792957957),(1878,15089945617330784911409),(1879,9408668240540165521570),(1880,77077544224957611994587298),(1881,9408920465212465315952),(1882,3579091728801565245449),(1883,109962438271113),(1884,69826572492892),(1885,252555787978608090124245843972),(1886,1013431426019295304),(1887,252558810625198520023753211908),(1888,40134926139412),(1889,122105418783588687511167017),(1890,727939572700690847966047551493),(1891,8117414157133615865989),(1892,62127776047141),(1893,32040002599529584161005572),(1894,824249995636416541),(1895,454917441991213061),(1896,32989308690452),(1897,8523143429417253658646),(1898,3763527634444456624148),(1899,68010194893611054184792209),(1900,292763115857379348),(1901,423386197420032007),(1902,47833655017479),(1903,10804707336),(1904,360328106927726613),(1905,1747451636101980164),(1906,9408924968811622563892),(1907,47831507533831),(1908,105561639804980),(1909,8523489359),(1910,40136536670225),(1911,8191345273908451582099),(1912,62871669792371028689821838),(1913,51683154124822),(1914,69825095983126),(1915,1076480171736342663),(1916,120960776175637),(1917,66498889527140998405496868),(1918,30528181174660752589791238),(1919,144296839433590626938395886775768493211652),(1920,2150187976797813011479619313131526),(1921,463901001746030614),(1922,77076916981606563887710262),(1923,968378385771577479),(1924,7379454290852376666167),(1925,7932604408184519008308),(1926,277330607695589446404731625488),(1927,4132507572257161748532),(1928,47833655287849),(1929,454917443333464069),(1930,40134120751121),(1931,47833655287825),(1932,2068941968090061800866585428148228),(1933,819740899927310389),(1934,56631359103049),(1935,9445746397716005118153),(1936,85772041625732),(1937,9408924968812025708745),(1938,5192925804921273132636621099106478),(1939,67077793349684),(1940,8265123243003834048608),(1941,463926293466570784),(1942,152464114740862864150737404476458675732496),(1943,7674566190327676338225),(1944,104465954168855),(1945,123159732297780),(1946,29139809861637),(1947,508963389520404559),(1948,17046528094),(1949,8892393620597372223599),(1954,1144006670167842856),(1955,69826371108911),(1956,11953940563712092479558),(1957,9445881440274957803575),(1958,1842001386062004228),(1959,224853684822022),(1962,8855342471824217809008),(1963,486444291670188037),(1965,463918595274473513),(1966,178676478173188),(1967,8560262142083443753095),(1968,633902377621518183820794716212),(1969,60480052453383),(1971,3800421132488285798440),(1972,10883907783855565848582),(1973,8486321985118030757917),(1974,5838708744),(1975,869298094726373530),(1976,8781695141207252517064),(1977,262462633281657466569179332624),(1978,1148541614467653830),(1979,1148550411634352318),(1980,1148550411634352311),(1981,982956429866881765612858974229),(1982,1572971),(1984,3691249684),(1985,3911115110478942232580),(1986,1040449724912836774),(1987,140202833797270),(1988,1148544913673740489),(1989,7181492294),(1990,32039854985043496782790664),(1992,12886081569),(1993,9445881507354026451127),(1994,999917878962151625),(1995,123709488226505),(1996,2150190451166365323299161806798852),(1998,69827176570927),(1999,2751643665),(2000,8486484173537817460935),(2001,1148545463832207567),(2002,7932987261437885997188),(2003,279807394320928447888084844550),(2004,2147663877),(2005,314468810017979606455707738158),(2007,72543814219048257260617760),(2008,68009752068149049088393352),(2009,463926293533294599),(2010,968374535534575763),(2011,32038932575770671791210518),(2012,67103352950414751847989380),(2013,554004883889045550),(2015,1044962120633180246),(2017,463926289976598566),(2019,37178638417266694068584492),(2021,10939277373),(2022,51133398310982),(2023,32947139726638968994381852),(2025,1787969186388131844),(2026,40134791921671),(2027,7969660028117345337381),(2028,463924642991120452),(2029,1148540514956050595),(2030,262472003637472711597468532780),(2031,8191322686632289968160),(2032,69521425950597087591841926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2516781 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x109c42184ed08ad 0x2c3424d8a430426 0x10f42c587d11a62 0x211c42686b11af6) (w 0x1ec43178d550ae2 0x11b452b42138576 0x1b2c6ab89910e72 0x214c37581510666)) (q (w 0xa8c15787b10426 0x21343f8829d0576 0x1454422862f0416 0x149441f80650302) (w 0x84e094851b108e 0xa0c5838ba11111 0x36ac4ef861d0392 0x191c33a820b082e))) (q (q (w 0x18bc343849b1b02 0x13340cb8d3088af 0x1e7c3b984570c36 0x300c24d87670e6a) (w 0x4a46aa82130d0e 0x60428a88450a36 0x212c317884d00ca 0x3602032c525107e)) (q (w 0x2c02094c62f119e 0x17e2109c7390eb2 0x29fa22bc64d03d2 0x267a266c62f172a) (w 0x66c19345158dd6 0xc9e23385590b6e 0xfbc4078a1f1a3d 0x1bac649451b9a7e)))) (q (q (q (w 0x146c42285f1108e 0x214c582884d07a6 0x18bc57c81cf173e 0x194094864b0c8e) (w 0x20f44cb86e28a37 0x149637585150b32 0xc9c3178b950fe5 0x3592193c62f109a)) (q (w 0x20f4422899719d2 0x211c37585150a4a 0x191c325851b064e 0x115c09481c9039e) (w 0x2c145cf885315f2 0x1942ed862f0726 0xd1c1098de48253 0x18bc582839d066e))) (q (q (w 0xae459b884d0c9a 0x3604094883f00ca 0x726094883f0572 0xcc422810311e1) (w 0x277c53c8d551392 0x2eb46a886b3109a 0xae42ed8b370392 0x18bc0328129107e)) (q (w 0x20fc426839c8427 0x84c6c043278252 0x2046d08327066e 0x4a441f82b90392) (w 0x72628188448253 0x28fc77280fd1dbd 0x84e281853310a6 0x191c330894d1095))))) (q (q (q (q (w 0x30143548f12864f 0x4242c384650a3a 0x1b742b8859b1bf2 0xc9c373884d1c92) (w 0x21440408213108a 0x2d8468943278252 0x22344078d3f1912 0x105c42983271096)) (q (w 0x21440408213108a 0x151c53c439d8252 0x176c4078a4b16c2 0x105c426884b111a) (w 0x4cc0a680f488af 0x373438d8d670262 0x5364268ce51016 0x3734223849b1ce1))) (q (q (w 0x126c21344478e0a 0x177c6bd449b87a6 0x39c06c8d310d5e 0x2a6c28081310b0a) (w 0xfc41eb84471ace 0x37343588b1d17ea 0x53228ac0810936 0xd4a0a6c41907ae)) (q (w 0x35ec48481a30c7a 0x39c2c28d3115ae 0x111c0988133167e 0x126c6e6874d1ace) (w 0x2c8439d4353909a 0x1c41a98b3715a2 0x17bc6e68515029a 0x21341ce86b108ae)))) (q (q (q (w 0x84c422849b0b4e 0x1c6040812910a2 0x122c0a6c1090a41 0x211403883eb084a) (w 0x20409488510426 0xd4e1f58af280e3 0x1c6473d85711535 0x4c40d3819b107e)) (q (w 0x352a223c0811366 0x1cbc3578b950bc2 0x1c0c1778c050bce 0xd4c24d8f1d109a) (w 0xbbe0408071108e 0xd4e0e78d4d042d 0x43c28c851705dd 0xfc41a984470206))) (q (q (w 0x2144330808107d2 0x1c44238f1d1096 0x16141ce41038252 0x122c6a0876b108e) (w 0x204212884d029a 0x2b5a177c97d07a6 0x66c0cb848b09fe 0x43407a85210a3e)) (q (w 0x1c5c37e8b831dce 0x2d8421283d305de 0x4a4426880b12fa 0xf9428840f58102) (w 0xe761b3883c85df 0x25a214bc2971801 0x3c0904447894e 0x14560468b9288af)))))) (q (q (q (q (q (w 0x36ea28bc66f0dc9 0x12c662451b8836 0x4f457a8179098a 0x1d9c38f87610f3e) (w 0x2c7c318844f0ed6 0x4242bd8a9b11d6 0x213435885ef06ea 0x23742ae85590aa6)) (q (w 0x12e2bd85b30af6 0x1ac46bd8bb70d8d 0x214c0c7804a8a4b 0x162c66c814c8097) (w 0x1f4452f8c648b0b 0xc6472745ad907e 0x109a2efc2011dd2 0xf54292891108d2))) (q (q (w 0x28ac6778f6d1b36 0x2134084858f0b0e 0x333442180810d62 0x17bc1c986ed0a96) (w 0x3ba4423882310a2 0x21221eac5850bbe 0x208c363833d00e2 0x3442038c7d10d62)) (q (w 0x18444b489090dda 0x1f44615884300e2 0x15a4054856b0cc6 0x21441ea85510312) (w 0x9241e04071908e 0x1f440d78e63075e 0x212450b843d0666 0x1ac442687f10632)))) (q (q (q (w 0x211c774820110a6 0x926429804b00e2 0x92441180651091 0x214c02580710bde) (w 0x1742025c8530392 0x3bac56b406589e2 0x92649488dc80e3 0x297c0d6856b13dd)) (q (w 0x2d04654884701ca 0xcf6199818d108a 0xa7416888870f61 0x804144822710a2) (w 0x33da1d7c04b1092 0xebc1eac067144a 0x250442180fd0402 0x3f41ea43af8096))) (q (q (w 0x21143178c4087ab 0x1ccc08f87cc88d3 0x20fa292c0fd08d2 0xa2442885251862) (w 0xebc0e281d907aa 0x250442188490402 0x12c3f88eb10096 0xe840338bbc8513)) (q (w 0x20fc1ae818d19ee 0xa243098a251992 0x804025894101fa 0x59c2a88c368513) (w 0x12435e4167908a 0x376c1198a170dfa 0x21240b385ad14be 0x2134115826f04da))))) (q (q (q (q (w 0x19c12b86130416 0x6347d48b2b19ee 0x1bf21d7c845107e 0xe843d88ddb00d2) (w 0x3ea41d7829d05a2 0x37c070818d19ee 0x80442680fd023a 0x95c1448319107e)) (q (w 0x10c68b43af81a6 0x59c09b81770172 0x4bc137826d01ca 0xa7411585ad1f52) (w 0x42409983a100ce 0x184c20b820b108a 0x10e41f818d06ba 0xc5c02184030db5))) (q (q (w 0x80402580d3075e 0x10e30982890632 0xfa05cc6131481 0x68c09780e507c6) (w 0x3f464183a0826f 0xa7413481a3026e 0x23465d822b0f62 0x10c05c87d703b2)) (q (w 0xc6441f86130402 0x148442240438512 0x24c42b8852707d2 0x184c18b80fd0016) (w 0x1fc402189350402 0x3e144f640b98096 0x10c49a8201062e 0x2e209bc04b0fe2)))) (q (q (q (w 0x8aa0b3c04b0cc2 0x78414e82bd068a 0x212431781370d02 0x184c10080b90c8e) (w 0x10c1448319107e 0x211a021c16710a2 0x39ac01980b994de 0xdc3ae80c70fa2)) (q (w 0xacc153822b0e72 0xc846c0884d053a 0x191c336829904aa 0x19c097800d0fe2) (w 0xde0c6813300de 0xdc0058bcf1261 0xc5c07e8eed0f62 0x80402587f1126a))) (q (q (w 0x210c1448319107e 0x5cc1d040378086 0x1f415e81a3018a 0x1ec409bc4c91dda) (w 0x20fc10080371976 0x10c42182890632 0x18cc25b8686806f 0x1e6c6ed836b0cbe)) (q (w 0x21340c689f10742 0x20fc02586cd0bde 0x10c42182890632 0x2cac39b41679b02) (w 0xacc426818d13e2 0x21240108167054e 0x21441448319107e 0xcc7c380b882cf))))))) (q (q (q (q (q (q (w 0x1a1c12f8a1c8173 0x5ce15986330746 0xa9c0bb8391015d 0x1bdc1d080d702f6) (w 0x38520bdc7131432 0x21340bd872103aa 0x4cc0b9806f025e 0x16b20bdc849031a)) (q (w 0x1f440738de31bb6 0x5ec1e8803f013a 0x4bc09980e502e6 0x8841128167031a) (w 0x4dc3d88021006e 0x10c421884910a2 0xa241058319107e 0x30bc05c4037909a))) (q (q (w 0x20fc4218851006e 0x10c02582890632 0x11a201bc04b14ce 0x24b41158109038a) (w 0x1ec4168884519ea 0x20fc4218849026e 0x80401b82890632 0x107c680403f8086)) (q (w 0xf5c49585711716 0x18bc41f884d17c6 0x245205cc84910a2 0xc5c07e80b90d52) (w 0xc643f8803f126a 0x12c1008037108a 0x214414480431086 0x26c42d38d30807f)))) (q (q (q (w 0xfa44a38647166a 0x14fc1a485710722 0x272450b851d0a3e 0x24d435186a90bc6) (w 0xc5c07e84690172 0x21441008037108a 0x20fc02188431092 0x24d4144884d0632)) (q (w 0xa6a05cc04b0fe2 0x2ccc11141678cda 0x1bd402f85950b82 0x183437286df12ba) (w 0xa9c2c3892280bf 0x19fc34084b7097e 0x95c41f884d0c8e 0x365401f80b900be))) (q (q (w 0x18bc41f81370f62 0xdc42288511092 0xc6402188430402 0xe7a01fc04b0512) (w 0xfc1ae818d067a 0x214409b87b10172 0x20fc02180371086 0x12c53382890632)) (q (w 0x2a8438c8ec0806f 0xc9c42381a7007a 0xfc41a9823b15de 0x36841f4810307d6) (w 0x1984426808101ea 0xf6422812910a2 0x12c01e8bc91085 0xdc411812910a2))))) (q (q (q (q (w 0x15c47138846807f 0x4347738521034e 0x211438c8ca88087 0x1a6c3168d9480bf) (w 0x1ec414e8b5309de 0x1c0c02f8b1313aa 0x210c3078661109a 0x4a4428804b007a)) (q (w 0x85a01ec0371046 0xf403a81cf1ae2 0xfc1f4880b0086 0x4a4428804b063e) (w 0xdc42288230726 0xf47bc883e807b 0x208c025812910a2 0x1bac7c9403d806e))) (q (q (w 0xf601e8848807f 0x20fc0d380d51365 0x20410988470be2 0x10c58b88428087) (w 0x208c424812910a2 0x14c430086e48087 0xdc021804a80bf 0xae46c8403d807a)) (q (w 0xb644c387b08173 0x166c6fc8641012e 0x214472486e71c4e 0x4f204bc8450172) (w 0x123c0bf817d0222 0x32c42a9871d15b2 0x2ffc0d088f50e72 0xadc14f8b2b0b66)))) (q (q (q (w 0x6542be83a10572 0x10c4228097108e 0x20fc4118257109a 0xf41ae83871cce) (w 0x16d201bc04b006e 0x226c361403d896a 0xe8431f827b04fe 0x304c491836b15da)) (q (w 0x10e3b387951656 0x2dda025c50319fd 0x32a41fb8a9b0342 0x69c475857d0212) (w 0x15dc26080a4812f 0x31247268c130972 0x25c42280331e16 0x212c0d3884d1656))) (q (q (w 0x274c2db40978726 0x211c01b8096814b 0xcc78e8844812f 0x15dc02140b98b66) (w 0x29bc2db84bd096a 0x2e442688450066 0x212c42381a7012e 0x211c04b8f1d006e)) (q (w 0x3d9a021c0371096 0x14fc698876b1506 0xbfc426858d101e 0xfbc72080430b4e) (w 0xdc4258033108a 0x2d0c4224097831a 0x17f205cc3e9111a 0x322206ac27b04fe)))))) (q (q (q (q (q (w 0xe8207ac5db15f6 0x212206ac7ab01aa 0x35439d87a101ea 0x3d65778c13109a) (w 0x243c4e48bad1f8d 0x2bbc07a88490bb6 0x25c425818d1826 0x10c2b884170172)) (q (w 0xe7a04bc0370096 0x1b1c35e818702ea 0x3e5c3e88a5f108a 0x210c2a880a90ad6) (w 0x346a05cc043012e 0x290c12b86bd022e 0x29c3f9800b108a 0x355457c8181005a))) (q (q (w 0xa0c32585d11b2a 0x2aec24f862f0c8e 0x176c524890f0252 0x2e4791884910a2) (w 0x210c29c82ff109a 0x214c0218571012e 0xdc42587f10096 0x2e60c089a88017)) (q (w 0x127c1e885d10a22 0x212442885db1576 0x214207ac5391e46 0x9f43708fbb0dce) (w 0x40e1d1839f06ba 0x297c36386cb030e 0x3d42a8856b0fa2 0x12445a188450a32)))) (q (q (q (w 0x25c421800b07d2 0x10c2b880371096 0x29a005c04b10a6 0x14a41f48f970152) (w 0x35c0bc40978a66 0x1bc6f18487015e 0x25c42184111dda 0x304c15887390e2a)) (q (w 0x4bc0998b2b01aa 0x14a407e83e9031a 0x3e1c299859915d2 0xdc425884d0066) (w 0x2c021804b10a6 0x212c08488f0812f 0x13e421d40a7806e 0x210c0a683e90a72))) (q (q (w 0x25c0058845014e 0x40c36340af8086 0x6342a8856b14be 0x176c5f18b051e46) (w 0x127c42840d79092 0x35c1e880af09d6 0x29c421814d07ea 0x2c021804b10a6)) (q (w 0xdc4258097108a 0x2be7d48e7e814f 0x4242c384650a42 0x16542cd8df9031a) (w 0x25c4228a9b014e 0x214c01b884b109a 0x2e00580430096 0x15642d7846b0d85))))) (q (q (q (q (w 0x42454d80ae8087 0x25e2be818f11d6 0x213416285590aa6 0x2112053c0371096) (w 0x2c41f80a70be2 0xdd46918888814f 0x2eb451585470caa 0x292c2ed881f0506)) (q (w 0x2bc5128852815f 0x22344248a4b03c6 0x212c42686151086 0x20fc0538319006e) (w 0x1a9466b40af8016 0x18b413a86c5169a 0x308c19986a10212 0x1fc4298f931616))) (q (q (w 0xdc3f882dd015e 0x211c005883f0dda 0x3e7c56b40af814e 0x141c23381090b0e) (w 0x210c4468b1d12fa 0x19d44268ee50a72 0x20fc01b884b0a96 0x208c05388470016)) (q (w 0x55442440af815e 0x35c4f1884281af 0x212c057885300fe 0x211c005883f006e) (w 0x2be0e4807f814e 0x16643718667033d 0x21140578853070e 0x29c42386ed00fe)))) (q (q (q (w 0x20fa03fc00b107e 0x2112057c00b1bc2 0x1fc2818a5b19de 0x22340a640d7806e) (w 0x3d62b88599108a 0x214c07a86eb015d 0x20fc053884701ae 0xb8a057c0370016)) (q (w 0x35e37583550596 0x20fc5498f970151 0x2bc05388470016 0x336c4d887f281eb) (w 0xb442986b114b6 0x2aec57c8f37086e 0x3d44228417109a 0x18bc01b884b0bb6))) (q (q (w 0x4a4411800b107e 0x29c42380af1092 0x86a005c07f10a2 0x25da01bc027005a) (w 0xb14423407f8c6e 0x2c41e810f041e 0x3ccc42240a7908e 0xcc2d940af814e)) (q (w 0x211c057883f034e 0xc12057c0a7108a 0x3d6491810715ce 0x3d40578577108d) (w 0x122c41e884d097a 0x304c57780af1c9a 0x29c4228033034e 0x2be0058847107e)))))))) (q (q (q (q (q (q (q (w 0x38ac424873b0999 0x2bbc60980af1e1e 0x20f442680331c9a 0x69c00580a7108a) (w 0x211c2f88847107e 0x2c0a019c0a7108a 0x20fa053c2dd0c22 0x32b4422404b8096)) (q (w 0x2c41e85710b32 0xcc71380af8066 0xe72025c04b10a6 0x20fc02580f58016) (w 0x20f40f689aa8097 0x208c025884b0016 0x634725404b907e 0xd74081cc6d020e))) (q (q (w 0x2c41e884d0dc2 0x20fc01985990dce 0x212c43588428223 0x45e0058845107a) (w 0x327c4c183df10fd 0x45c27586150a72 0x20fc33381110152 0x44601986e70096)) (q (w 0x1ca414e8e750f61 0x3d402581171c52 0x20fc08880330dce 0xcc37381111926) (w 0x29446c18b148223 0x2c41e8845021e 0x44442983690a06 0x2c41f883d1096)))) (q (q (q (w 0xda442781c88223 0x1844005883f107a 0x364208bc04b0222 0x308c07a869f053a) (w 0x214c3738e490cc2 0x12c0888611022e 0x20f2025c033107e 0x3d6425800b1ec2)) (q (w 0x4bc3e88f9710f1 0x6040d781b10152 0x14cc6b68a93020e 0x214c005883d0066) (w 0x2a433387ca8223 0x45e019804b0dda 0x210c0c081b11cd1 0x13642cd8f1f0baa))) (q (q (w 0x4a6019804b0dda 0x1bb44c18e2701e9 0x212209bc0330096 0x1cac73f8e2d01b6) (w 0x37e437d84ff08ca 0x363464d85210a3a 0x4dc2b88595015e 0x4bc0998fa91032)) (q (w 0x45c0948033109a 0x12c0888845021e 0x36e005883d10a6 0x29c320831d1c35) (w 0x19846118df90d3a 0x333407a8b851c92 0x1bb43f880db0302 0x43c08b81290066))))) (q (q (q (q (w 0x20f40258111108a 0x140c025c8530016 0x12c005883d17b2 0x36e0858e6c8097) (w 0x2f208bcd430065 0x2144424862f09ae 0x11d408b84b30096 0x4a601981890a22)) (q (w 0x6c4599859517f1 0x147209bc0330dd6 0x18bc58286a9177e 0x14441e8884917c6) (w 0x394c40c807d01ca 0x1ec40c58f9f0266 0x21140878189026e 0x2c41e804b10a2))) (q (q (w 0x134c0948df8826f 0x394c42180e509be 0x43c01981a31dda 0x20fc005883d108a) (w 0x165405e4129826e 0x4a43d88b3309da 0x12c4288137107e 0x15ac37940bd8066)) (q (w 0x2c41e88d90253 0x22fa09bc0bd0066 0x2c41e81370ae2 0x322c4744137908a) (w 0xcc37581b117f2 0x4f409b883e827b 0x64452e4137817a 0x2144005883d06ce)))) (q (q (q (w 0x4de09b87b10096 0xddc40c8e7f1a11 0x326c29085871b1a 0x119405781331f52) (w 0x152c2b881170232 0x213447485cf0302 0x2c41e80bd108a 0xcc09b883f0dd6)) (q (w 0x18d447f86c2827b 0x1c1439c844f06ee 0x161c07388190e06 0x43c09781331f52) (w 0x175c56788e10302 0x15ac243859b0fa2 0x1bac09e85510152 0x213405e8137107e))) (q (q (w 0xcc422800b107a 0x1b7205ec04b10a2 0x2a42dc80f50cd6 0x211401985390b8a) (w 0xe2c41f40a9817a 0x4bc3e888790362 0x210c01981811cd6 0x3eda09bc00b107a)) (q (w 0x4f61b3818d1502 0x12c4288845021e 0x556426800b107a 0x191c362825b0d01) (w 0x13fc30683bd1246 0x78c1f483eb0d4a 0x1474232837706e2 0x45c0578c9b0a42)))))) (q (q (q (q (q (w 0x1bac07a85d50ae2 0x21340548155107e 0x4dc02588511086 0x14e4005883d021e) (w 0x214c05e8033108a 0x20f45298cac8153 0x96c6d740af8016 0x1b1433f8687160e)) (q (w 0xc1c61482eb077a 0x12cc4268a530616 0x3d42f7810f14aa 0x16fc005883d10a2) (w 0x14e402580a90b96 0x214c42280bd0066 0x206403b8f18822f 0x2c742128ae70d5a))) (q (q (w 0xfac601851f1016 0x14fc7934137821e 0x29540578137022e 0x172c2df80f50bde) (w 0x210c08780a90966 0x20f442280bd0a72 0x12c42880330016 0x116c5cc40a990a6)) (q (w 0x20f4426813c815f 0x12e02588510016 0x2a40258111107d 0x12c07e8f868097) (w 0xce01988530152 0x19fc342825d1ee5 0x2a628180328097 0xcc0058a091079)))) (q (q (q (w 0x3722005c0a9108a 0x118c1cd40338952 0x16d412d88b48153 0x2b4c49c8aab11ea) (w 0x6541d088850b86 0x79410a40bd86de 0x4461ae8ab881eb 0x38da08bc3711ba1)) (q (w 0x268c6b441378b36 0x260209ec29d05c2 0x1f14440415588da 0xccc40289ff0016) (w 0x16542cd8b5682e7 0x5e60808bb882eb 0x5ee1cc81f70031 0x20320bec02b0fe5))) (q (q (w 0x305455141898a66 0x67e0d383a28323 0x68649182a71691 0x39820e4c28f087d) (w 0x28344f541cf86ee 0x83e2b482ee83ef 0x2e420f5c2ed03d5 0x2ba109ceb317a6)) (q (w 0x1ec56a42158b3a 0x3e407b878e8443 0x8961d986648447 0x20ac11dc1cd071d) (w 0x2484093821684d3 0xdcc080810b11ee 0x9be0f6895b1e06 0xe6a144cc5111a9))))) (q (q (q (q (w 0x16647ba82151b66 0xa6e00288b71be2 0x1014091c18f0245 0x309c1ef8b890f1e) (w 0xade29a8a991966 0xaf62ce8943124d 0x309c15b8b91178e 0xa6c61f87e71966)) (q (w 0xb9400285351532 0x174c26f8eb28537 0x1f9c0d7856b0bb2 0x22dc6f8853918ea) (w 0x13fc021809685b3 0xb8e087851d0d4a 0xb8a176c33b1599 0xa6c45582d90afa))) (q (q (w 0x233444e88c90512 0x34242be8eda8537 0xa0476a80e901e2 0x241c172810f0612) (w 0x9940e688c085b3 0x17bc466810f05b2 0x9960e6826485c7 0xadc193c59d1721)) (q (w 0x184c303866b15b6 0x78c46082651072 0x30fc3f388cd0612 0x1c2c44e840305ca) (w 0xb8e44e82e31156 0xa6a19ec107164d 0x6bc62742e385c6 0xd1463a87e6868b)))) (q (q (q (w 0x2e447443538a72 0x137c1ef85690a22 0x43c29c83531d66 0x22dc6f88f891156) (w 0xa2414d889d05c6 0xa6e2a88bc08173 0x154436087fd0a21 0xc241408e8085c7)) (q (w 0x14b21a9c2e5120a 0x243c46043558b3a 0x283c10943919192 0x247a109c8b71be2) (w 0x158c638439d8ad2 0x169c6f88213127a 0x95463183308427 0x2e605c800a875f))) (q (q (w 0x30fc1a7855d1375 0x230427e88c887ab 0x4144558add1672 0x231c07e810901fe) (w 0x6ac3e3897b19ba 0x60444e83d50fce 0xf5e45b800b1072 0x155456c848d0721)) (q (w 0xfa42d988f50b6a 0x2ce456f852f0ae2 0x25fc44e8535119a 0x52c07781b5016e) (w 0xdb21c8c8b70302 0x56c0ae8ccb1ede 0xf8c61380f902ae 0x55e0028f550f1e))))))) (q (q (q (q (q (q (w 0x27e44a7813f0735 0x1f9c0ab80f71f6a 0x1429a8b5d0722 0xf5c05c8867113a) (w 0x25c67c413f8016 0x16d447a84890092 0x3ea42908a9b012f 0x15f40848c110266)) (q (w 0x23340c0813f1156 0x25c475413f916e 0x3ea4099857d1822 0x3e941aa4097831e) (w 0x32cc5c88c270a22 0x22ac15b85351532 0x4bc07280e9012e 0x63c466889d000a))) (q (q (w 0x2fea0abc3d50fce 0x1bbc1c3815701fa 0x219c00283191c8a 0xf543f3813f0172) (w 0x167c193413f916e 0x151a0adcadf056e 0x154c50288c10bb6 0x16cc47a8a111556)) (q (w 0x56c464857111aa 0x4244558b3915be 0x53a0adc18f01fa 0x284461d8631091a) (w 0x1c1446a87750b06 0x55c074806d0df6 0x3e7c09781331f52 0x1f9c09f883902b6)))) (q (q (q (w 0x219c466889d07aa 0x2c45b818f0172 0x53e6ff800a827f 0x33cc27e83d90df9) (w 0x2d2c39b8a051182 0x240c6cd8cd91d3e 0x33bc5558a9b0a42 0x2354084858f0b0e)) (q (w 0x53c3f381af0426 0x55e29c88cd0016 0xd7418b88ed1181 0xfa446a88c911ba) (w 0x27e47c389170ae2 0x56e29b811d1a52 0x100c0aec6190885 0x15a41078d45005e))) (q (q (w 0x84e1f1853709be 0x1f9c005823b1181 0x56c3c78537146a 0x1e3a0adc53716ba) (w 0x22aa11dc11f023a 0x55e433815702b6 0x1e3c6948dd70625 0x8ec46a852f080a)) (q (w 0x56e18c89fb0a6e 0xd741c38a2b11a9 0xadc18c8312856f 0x27fa193c15b1156) (w 0x6bc2b58163178a 0x53c3f3436d8632 0x1406f80e106da 0xc9c0ad88ab056e))))) (q (q (q (q (w 0x7fc18843279072 0xadc18c83270f1e 0x56e41c815b1156 0x29240f1891d0621) (w 0x23418c800507d2 0x391c3fb8b90856f 0xadc29b808d13ee 0x24da15bc8c11192)) (q (w 0x1f9a193c3190c26 0x2c29c8a351bfe 0x23419382b71156 0x219c0ab883902b6) (w 0x2e644e80b9027e 0x303c28a87550c89 0x1bb418c82dd0c2a 0x16645f0413f89d6))) (q (q (w 0x391c017820e82af 0x165c2c985270026 0x19120adcda70a6e 0x183c14b42b78902) (w 0x1bb41dc8c0f0d3a 0x100c5cb429789d6 0x19cc34f436d8c1e 0x1fda1c8c4eb1f2e)) (q (w 0x12c21ebc673127e 0x173a1ecc3ff0b2e 0xf6400985930ac6 0x2cc1eb869d0c82) (w 0xeb434c8387070a 0x3451086ff0362 0x13ac1b680110dda 0x1a7221bc537027e)))) (q (q (q (w 0xe9413a83d787ae 0x13ac3768699070a 0x11a61668c00874b 0xa5e37682970791) (w 0x9d415b815b1849 0x11a414b415b8dda 0x4437f815b074a 0x4fc275836d13f6)) (q (w 0x10da0adc6ed0a6e 0x444fd815b074a 0x56e275853706da 0x19cc00984810d39) (w 0xeac48682070bb2 0x1bb418683850752 0xa5e275853706da 0x6c405983d91d21))) (q (q (w 0x3415b848104d6 0x9ae1a78dba8167 0x514320833104a9 0x164c0d783b50026) (w 0x2cc61281bb0bb2 0x1bb4008800f0d12 0x13ac29b815b052e 0xdb4376839107ae)) (q (w 0x4a007c4eb0a6e 0x285450985d90ada 0x3a42059c6ed035e 0x51637685bd1b66) (w 0x6ee41d87fb1185 0x9ac3e787fb0fbd 0x83a0ddc1bb04ab 0xd410742b781ca)))))) (q (q (q (q (q (w 0xadc0dd862d090a 0xc36275853707c2 0x20ec46180ef0ff5 0xc3400943318fd2) (w 0x4fc0a28c250b26 0x2cc1ad83c70016 0x1bb400784eb0a6e 0x4a007c15b052e)) (q (w 0x175c2ec85930ad2 0x3e5c0ad800f0776 0x3e37684eb0a6e 0x16647c98db30025) (w 0x3e3768f97001e 0x1052059c2d71349 0x15a46a285a5077e 0x114422a85391b66))) (q (q (w 0x3400884eb0dda 0x30d40094145801e 0x56e37683871f26 0x1054017860f190d) (w 0x4c2b18d450a22 0xf8c29c800d09d6 0xc362008d8a852f 0xe461d683bb1819)) (q (w 0x22b2198cd7b0661 0xcc400543a59af6 0x27b41c8869d0c5a 0x129c2eb89830aa2) (w 0x3427586ed17ba 0xc3409f8a3502b6 0x4fe29c83e3052e 0x3db4099818b0f51)))) (q (q (q (w 0xd3c00542978212 0x19c14b430d9212 0x1f6c18688ac8663 0x22c21d85510662) (w 0x28d41f1813f1a8a 0x22e0ad84eb0a72 0x4fe2eb85490bb1 0x2e400781450115)) (q (w 0x30d40a78e24801f 0x22e37683871f26 0xf3c21d80671ed9 0x6400e8e25079a) (w 0x14e455884eb08c6 0x35ec3168748828b 0x19c7b687e9052e 0x2ac429c84eb0876))) (q (q (w 0x14343768ccd0aa2 0x33342eb84ab094a 0x56e29c84eb0dda 0x1ea40848f9f0f9d) (w 0x328c005829781de 0xea60c086150663 0x2ac40d881810661 0x327c28689828663)) (q (w 0xb747148e8f0956 0x13ac37683a90662 0x6c40a285391562 0x514558808b02b6) (w 0x19cc1008e18828b 0x3844322824304e2 0x1bb416e86151c52 0x8145f38a2882b7))))) (q (q (q (q (w 0x3f414b812e840b 0x2c643850f01c6 0x1824203845f0122 0x6045588645048a) (w 0x8144c1854d027e 0x266c22d815b12d2 0x13ac29c86ed0ac6 0x3dbc70b8b7281c7)) (q (w 0x38c60783b90776 0x14e409f8ab10116 0x158c4c1854d09d6 0x90c32240e38dda) (w 0x25a407186730d2e 0x2ac404584eb0dda 0x6fc04c408b88b6 0x28142af81550c76))) (q (q (w 0x266c1d4808a8133 0x1bb40a28563027e 0x22e558853909d6 0x25a430780991149) (w 0xdd41568a110c8e 0x1eec416807b11ba 0x228c0ad86b10ae2 0x158c45689831336)) (q (w 0x1bb422d853d1f26 0x2ac43ed853909d6 0x157c2ab8a728133 0x38e6bd8af9160a) (w 0x1f6c2f2838f0015 0x13f4005413f9562 0x2a0adc82d028b 0x1bb466685511296)))) (q (q (q (w 0x22b43588ab10fb6 0x8162758446837f 0x228c746815b1149 0x11041e8809100ae) (w 0x13ac37682050872 0x35f44c140578a72 0x38a470884ab0c5a 0x22b4376805705ba)) (q (w 0x38a02bc1bf0362 0x228c452815b027e 0x15c30a860f105a 0x1f6c17f8627115a) (w 0x30d202bc4871562 0x2645ab8057070e 0x3c05c86ed0116 0x3e941e7843880af))) (q (q (w 0x10e2045c11f023a 0xe6c00c801d079a 0x14dc7cb808b040e 0x4744ba89f88133) (w 0x243400c40e38a6e 0x4fe29b811f0732 0xf1c00583331781 0xb84403835d0aa2)) (q (w 0x1e3404888dd0362 0x1df42b885990276 0x183c7dc877f079e 0x26407183cd0c2a) (w 0x4fc29b84eb0dda 0x5942c98c248133 0x15c04c8f9708c6 0x15e00780b90dda))))))))) (q (q (q (q (q (q (q (q (w 0x368a04cc60f1f7d 0x144209dc3190c2a 0x2ac42b483df01f6 0x6ea09fc5370036) (w 0xc5c5f3869d0c5a 0x321c2ff83910756 0x39406f800b13f2 0x266c28884530122)) (q (w 0x283c1ef8b5d0b32 0x1bb45588db30ad2 0x17bc09f853709d6 0x56e29b8b5c8123) (w 0xe145b986411e49 0x6ee22883810d32 0x6ec18983190121 0x56c229811d147e))) (q (q (w 0x14dc27586ed0bde 0x22c6d34091827e 0x1bb418c86150166 0x1f020dfc53709d6) (w 0xa1c1488fb119be 0x6ec18b81e30412 0x20cc0e68a3f0862 0x1bb430788bb02b6)) (q (w 0x6fc005853709d6 0x6bc55a41bf827e 0x12044fc826b0bb2 0x232c34b84530c5a) (w 0x14dc22884eb02b6 0x6fc05981570016 0x14dc48b813f0dda 0x47c08e845282af)))) (q (q (q (w 0x24609f809102ae 0x3c8409fc5390739 0xb847d841579562 0x2cc441867282b7) (w 0x18544a08dad1c52 0x1144376831905ba 0x824149899e8167 0x6c05983bf062e)) (q (w 0x16941c380fb16fe 0x55c5588db3027e 0x15c22884550122 0x3e05c86ed001e) (w 0x15e41589fd0265 0x2460d7814f0fb1 0xb840a880f11c7d 0x2a6c29087b91cfe))) (q (q (w 0x20ac7cf85871206 0x15c42d289450212 0x225c04885d50016 0x224444c88010dda) (w 0x139422a846508a2 0x19844cf40b38ad2 0x114437685d50b4a 0x5462b484e508aa)) (q (w 0x250449b82011d25 0x15c18c82dd0c22 0x5440c081b10212 0x2e400788910166) (w 0x246048889080af 0xf2470c826d0d31 0xb743088e010402 0x28ac44f40b38632))))) (q (q (q (q (w 0x2d2a0a8c35d070e 0x240c2908e9f19b2 0x163c5558cef1b36 0x20ac2f7889f0212) (w 0x2004376800b0166 0x2e400780911122 0x3e4c61a8e948123 0x35e410c40b38dda)) (q (w 0x3e7c74f8ad50e6e 0x1f642fa8e631056 0x2a6c4818cf30a42 0x37fc5558cef1b36) (w 0x1bb41c981090b1e 0x225c44c88010172 0x544059889f0122 0x2e402b800b1122))) (q (q (w 0x62474a4057801e 0x2462998a13028e 0x50c123828b04d1 0x34a4005854f112a) (w 0x3af474a89d90b26 0x14cc0bd87d91002 0xa740738f988167 0x1a7409682ad159e)) (q (w 0x20ac4fe8d7b0c5a 0x1ac444b87b91132 0x2c316826a82a3 0x227c0a882dd0d3a) (w 0xd6425385510042 0x2d0c2e780fd0f0e 0x165c6218bdb1a52 0x14cc0bd80b309b2)))) (q (q (q (w 0x6bc3ec81b10302 0x9aa059c6ed0122 0xd6c0058673147a 0xc6422881bb0786) (w 0x804049415185ba 0xb740a882030c22 0x9a400540938632 0x22542cc889f0126)) (q (w 0x2cc27285690b9e 0x2440d781b10fb2 0x2e437680570a66 0x14a202bc00f1002) (w 0x358c3dc409186b2 0xe1c21a889e8127 0x27d44f882a08167 0x27f40e6897b0436))) (q (q (w 0x22543dc88991056 0x55e18c891a82a3 0x27c43b585811d31 0x1ee44fe81bb8266) (w 0x156444c81810356 0x20ac2ae87d90aa6 0xf1c1708150837f 0x2cc0ab80f1037e)) (q (w 0x24c41541519126 0x26fc66e87b88127 0x2cc0ab882b02a2 0x546449855d0fb2) (w 0x36b20abc9fd0269 0x27fc0ab882b12fe 0x6942ae87d91002 0xc420abc8930f72)))))) (q (q (q (q (q (w 0x6ea0dfc319117a 0x154c2ac81a51132 0x20ac4fe80f10f72 0x5440598157037e) (w 0x224c2ae87d91002 0x86c11a8ad482af 0x73477e89f500da 0x39144158899112a)) (q (w 0x9e40ab80b70356 0x15743ec880113fe 0xe4c2ac81510666 0x2de05c80571126) (w 0xbe431f82e71aed 0x63c58f41519b76 0x1ac40a8833b1246 0x15fc32c8a1082a3))) (q (q (w 0x6ee56c863082af 0x36ec0dfc26105f9 0x55c3b54203869a 0xba40e988410dfa) (w 0x3e0a102c2f905fa 0x4bc58f87b900e6 0x22640c081ab026a 0x1ee466e882a80e7)) (q (w 0x6ea134c2e105ba 0x33743fd815102ae 0x1b041e083191056 0x80c05988990666) (w 0x15743ec86b100e6 0x227c13485590aa6 0x15c44980b70dd2 0x55c5a440738172)))) (q (q (q (w 0x1b4a0a8c20302a2 0x225c7d98a050b56 0x73441583191992 0x1aac1738151040a) (w 0x1cc6dd82f905fa 0x156405988990406 0x1ba444f86b10aa6 0x15c44980b9016e)) (q (w 0x3ecc2bd88e480e7 0x178417986af0ed2 0x3ecc44b415181d2 0x54417b86ab1992) (w 0x1dac18c8dbb112a 0x113c38287670f3e 0x1ac4059818f163e 0x226405b86e9113e))) (q (q (w 0x15c44985590aa6 0x1cc07480f10172 0x1ee40828dfa82a3 0x54419983c10356) (w 0x63c58f844f0e0a 0x2cc44c831905ba 0x15743ec85530ab2 0x2dc374889f0d62)) (q (w 0x3c402b88930172 0x2ab20a8c07301d2 0x2c7c227870500da 0x5440c7882b1132) (w 0x1ac403980f101d2 0x154c05b86e9113e 0x15c44980b90ab2 0x227c2b88b4c80e7))))) (q (q (q (q (w 0x20041218c3b0b66 0x15dc22740b7831e 0x1c1425d84c30b66 0x3a409981050b6e) (w 0x26fc3dc809313fa 0x20ac05988990dd2 0x30ec4ff889f031e 0x224c05c8801016e)) (q (w 0x26fa0a8c07300ae 0x24c4ff889f0dd2 0x2cc40080b71876 0x224c05c815101e2) (w 0x2682049c07300ae 0x1ba44a28de10302 0x2cc61d889e8167 0x1cc1ea87d90126))) (q (q (w 0x2c02b88930172 0xdd41be892280e7 0x2ce2378d6a8127 0x13f43ff8af919ba) (w 0x20b44518d150f76 0x11bc3ff8adc816f 0xba407785e90fc2 0x29ac41482fd0d56)) (q (w 0x345457c4151839a 0x11bc4a441579146 0x2a9a0ddcaf916c6 0x81617084ef0356) (w 0x9a63f087c10f4a 0x2be45b1846f15b9 0x8143df426d839a 0x9a413687df0efe)))) (q (q (q (w 0x9a6074897b00da 0x30ec29a8551184d 0x9a441d87cf0efa 0x63c60e812f0266) (w 0x1f7410287bc84d3 0x20bc3d38caf1f3e 0x3f408f811d04d2 0x2aac2a38a04840b)) (q (w 0x27d4568822084d3 0x7347e18707042e 0x20bc45788b10d62 0x1ac450342219172) (w 0x1c1c31389f5046a 0x9b60e6821700f6 0x27d411a8af715a9 0x85c03d826d1196))) (q (q (w 0x9b631381cd0e0e 0x281403d81c7042d 0x154c5088aab15b2 0x160c31886f90ab2) (w 0x230c45d86b11876 0x9b6313822104da 0x28042ac855304d1 0x20c461d85830bb6)) (q (w 0x884136883b1066 0x81418b81e30c4e 0x1cc02b80b90726 0x1ce17f85130016) (w 0x34ca102c0f109e9 0x2f32110c2f901d2 0x165437042698d4e 0x1fec07282e284db))))))) (q (q (q (q (q (q (w 0x1762138c1cd14ea 0xd1c39d428789ce 0xa4613482f88517 0x1f5206bc1af01ad) (w 0x3bea149c7df1832 0x2d9214bc29b039a 0x3f546de429b8c5e 0xa142498b4a8543)) (q (w 0x22e0458916855b 0x3012171c5731de5 0x30e417743319566 0xfc429042ef8026) (w 0x18d40d0411b8236 0xacc3658aef0c5e 0x181c77b84408343 0xd0c6fa4347887e))) (q (q (w 0xe064e58d8e86b3 0x7ae18381eb0615 0x8321c2c66b1865 0x357c683420d85ca) (w 0x8361a1820c8723 0xb9407a8aa30671 0x3f5c14d4339839a 0x2f321cec62f1322)) (q (w 0x1841a343a992b2 0x3824413434780aa 0xeb600c8e768757 0xed62b68e5b0aca) (w 0xa1a1d6c01d0759 0x139c3794287835a 0xeee5b487c68773 0xef21dfc0e71bc5)))) (q (q (q (w 0x137c1d643d78c9e 0x10060c08f8087c3 0x79439b8f7b1cc9 0x796172810f0612) (w 0xeb2203c7351dc5 0x174c54484318b2a 0x139c2184435850e 0x10c60d885d90ba6)) (q (w 0x10de1a68e330d89 0x7961728e9f03c9 0x2204220cf7b0e6d 0x365a223c2e51d3e) (w 0x1664234c5291c42 0xda61b48c9888d7 0x11ca240c18d104d 0x16645cc44898b26))) (q (q (w 0xf44604448d9532 0x15c44ce448f9062 0x77c37044918aba 0x14b407e800b0927) (w 0x20c41a7881a893f 0x127c37488390016 0x124641d855d0922 0x12440acc1591059)) (q (w 0x4bc19781328923 0x16dc24581070aee 0x156c41a855d049e 0x56429a882b0336) (w 0x311400541598922 0x1b84197c35d0337 0x1b7a245c8390dd2 0xb8463e44919bee))))) (q (q (q (q (w 0x14d44a7449f8356 0x12cc24f89951056 0x19c09785b501ca 0x11cc0c781070266) (w 0x122c2b8859f0b3a 0x1212245c7cf1072 0xb542b783df0c86 0x12960d580a301a2)) (q (w 0x19d425984cb0f5e 0x20ec0ac87cf0916 0x129633a84a48953 0xf7c29a8adb02b9) (w 0x1ebc0d285b50ae2 0x1df20aec675094a 0x14d46138b8918aa 0x1ebc0d285b50ae2))) (q (q (w 0x12a40ae847709c6 0x20ec0ac87cf0916 0x15bc29a8b8882bb 0x19c0c78afe894b) (w 0x154c68f415d82ba 0x259c2d8821d1f52 0x2a254c18f020e 0x12a459384b181d2)) (q (w 0x20ac2328835020e 0x20ec0ac848b02ba 0x20ac1cd8a9682bb 0x12c425444c18fda) (w 0x4bc26089670ab2 0x11cc2cf818f020e 0x33a260c48b106a 0x29ec1ae85ef197e)))) (q (q (q (w 0x50406c8a8f19e2 0x113c2a784a90e62 0x13cc2a885590356 0x259c2d88995043a) (w 0x169c3f68835082e 0x4bc29e845b0cea 0x41c0c7813300ce 0x2b7c4a18b6c81b3)) (q (w 0x36441585670a6a 0x16743e7848b05fe 0x20ec0ac815d0982 0x31e14c80c681b3) (w 0x20d44158f0911cd 0x56420b809682b3 0xc1c35283770086 0x147417185211936))) (q (q (w 0x4646c689031db6 0x36441688350afa 0x5764f889c081b3 0x1604227876b0e0a) (w 0x2e3403b806f0917 0x1564005857d105a 0x15c42d485ab0a7e 0x26fa254c82b106a)) (q (w 0x1fb42ae87cf0922 0x63c5f488390dd2 0x12a41c38b870f5e 0x25a248c82b104a) (w 0x8ea04bca9b0212 0x12a656f8535184e 0x124420b8835012d 0xd541cd44c18afa)))))) (q (q (q (q (q (w 0x1df408e89f9094a 0xd5629a8b5d184e 0x15743e784c1105a 0x20943f685510922) (w 0x20943f683548923 0x159c54c847286ab 0xd561aa85350ade 0x2f843d78357137d)) (q (w 0x20e426385710dd2 0x63c4b385b70b66 0x209424883870fda 0x2a1aac3551056) (w 0xd561aa87cf07aa 0x12441aa82c51059 0x296206cc83b01b2 0x5a44ff85110b7e))) (q (q (w 0x62c4ca813501ca 0x11d423d87af1056 0xed423984e709be 0xe1c3758f9318e6) (w 0x36441781af1076 0x3c409843558fda 0x161c198847b80ee 0x119408485391056)) (q (w 0xed4239882d11d2 0x20d42b8859b0b32 0x36441781af1076 0x3e4c005835518d2) (w 0x6bc33a883b0dd6 0x31a21aac0d9105e 0x20bc0d7883b0dd6 0x46c0ac449181b2)))) (q (q (q (w 0x2cbc1bb85870a42 0x46429c882b195a 0x11cc41688e908ca 0x16542cd8599076a) (w 0x19d441d84910ae2 0x209406c882f035e 0x305c415415986aa 0x137c08c87af076b)) (q (w 0x16ec239882d086a 0x16542cd85990b7e 0x20bc0d7883b0dd6 0xc741e4449181b2) (w 0xfc461483948983 0xc2c367825705d6 0xd744718ab9162a 0x153c0a08a7b0982))) (q (q (w 0x1ebc27384db08e6 0x20b4415810f182e 0x15ac1a285330a72 0x20ec37587ed106a) (w 0x12cc06c882f035e 0xd5441281590922 0x14cc2eb41418cea 0x36441786eb0b32)) (q (w 0x14142ea41599076 0xcc441543558bae 0x11944748fa90a72 0x2b940c185870212) (w 0x15c42ca859b08e6 0x364417883b106a 0x1f3c41d86eb06aa 0x20bc0ac882d0282))))) (q (q (q (q (w 0x166c572415981b2 0xd562eb85d90663 0x19fc248c62f1061 0x20ec37586e30c8e) (w 0x20bc0ac85bf0966 0x16c472f44c381b2 0x3ea418586cf0226 0xe1c08488250306)) (q (w 0x20b441584c306ba 0x20bc41d85330a72 0x12cc0a087cf01b2 0x1d7439c411382b2) (w 0xc2c1758c29008e 0x41c55c8f810266 0xe1c12b88250306 0x1fb441a835d11c6))) (q (q (w 0xed608483b48617 0x1ebc239882d09be 0x174c21885950b32 0x1bac1858c7315ca) (w 0x1f3c33a80d9105e 0x44c0ac84b30282 0xc2c63941139076 0x12cc0a087cf0dd6)) (q (w 0x56641d80d9105e 0x265423a8ef90269 0x2a185c82b09ee 0x3e4c412843198ea) (w 0x56418584df08e6 0x1f3c33a883b0dd6 0x17240d881810282 0x36441781130b9a)))) (q (q (q (w 0x1c9c0ea8a7482b3 0xe74381835102a6 0x39407380ed00d2 0x4246ff8ca30266) (w 0x20c43178f89105a 0x1ebc0c081410f9e 0x36441781130362 0xd440ea40ed9076)) (q (w 0x1c9c418839d0376 0x1a438287030eb6 0x3db47d480e501ce 0x6040848dff1946) (w 0x173a0a9c4170f5e 0x20b42cc8f9715ca 0x1bac076883302a6 0x44c0d881410f9e))) (q (q (w 0x20ec0ac80d9105e 0x3f4519882c81db 0x132478a8f6d084a 0x20ec076882b132a) (w 0x6c43d781410f9e 0x3b606c882f0226 0x20b20a0c109182d 0x3b42998539076a)) (q (w 0x20bc08981b10f5e 0x50441640ed81b2 0x1ebc41785330227 0x3db43e7415381b2) (w 0xe0c13a814902be 0xbc36f87ed11c6 0x19c75b8053012a 0x1d2413b80d1019a)))))))) (q (q (q (q (w 0x13c43758e490cc2 0x20ac0a982e10362 0x20b441d80ed1072 0x52606c882f0a66) (w 0x2b942ea85710299 0x383c4128387186a 0x6c40a4883307de 0x14cc416815309e2)) (q (w 0x20ec06c882f0dd6 0x52641580ed1072 0x6c44cd83310bad 0x36441786eb09e2) (w 0x54e07688391076 0x2b9423985950ba5 0x5660a3835509b2 0x1eba0afc107182d))) (q (q (w 0x20ac0a481530226 0x6ee07e8c168227 0x54c3d781131f0e 0x20ec06c882f0292) (w 0x14e41aa41139056 0x3e5c572414989d6 0x2a0a9c599184a 0x1bac61a835d120e)) (q (w 0x11cc4ed813e84ef 0x9dc57289830b2a 0x6bc3e78153105a 0x105c02b88250292) (w 0x1bac07688390226 0x36641d80d9105e 0x209406c8a091059 0x3b633a8417001e)))) (q (q (q (w 0x3641bd8b3d1b65 0x19d420b800f104a 0x12244c141138dda 0x3b43768ae50226) (w 0x4e405681768227 0x195c31d863d07b2 0x20cc5288d7b0c8e 0xdec41a8adb1062)) (q (w 0x3c41280d909d6 0x165c2438675082e 0x3f46fe85510302 0x284c0d787cf121a) (w 0x3b429b86ed0226 0x2b646e80d8801f 0x1cc307836d0115 0x18c41ae88250966))) (w 0x1b343f680ad11e6 0x20bc2c18675082e 0x1ce29a80d9001e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2474716443648698470507902916509702),(2,1966243),(3,9408924968811891458255),(4,80273342496881),(5,52),(7,8892344063958034219048),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(25,126457260597391),(27,37936372719621),(29,17047003262),(30,436900846203641888),(31,1148541614736023735),(33,67076719624269),(37,2292184664060767528668248936874000),(43,1013416031312281672),(46,13825794191),(47,77077544396111991228653718),(50,72846082666534655126405265),(56,314470623812577938115381526544),(57,8892299027961760514088),(63,62127776047145),(72,42373807876993154364377917264560799878),(73,38387305887874955239481388),(75,477434893124165704),(76,1085494517279514710),(79,8707854109071897665669),(82,29319845731931171823517728),(83,9408924972109620846761),(84,8043748803320638677191),(85,118760409899029),(87,9445881515601102094555),(89,4021714505178561028102),(91,529889117011692789404218753077),(92,131954348261448),(94,572015433302655041),(99,72239811696543703319511174),(100,62871743399174749788635270),(106,463909248888594464),(107,631421963886624947013768462493),(108,106114147401768),(109,40135865565191),(110,436891499951816712),(113,68010010372119423368839315),(122,247725470450524196),(129,58278478856247),(136,12818243634),(139,17614360188336381073586802990340284420),(141,423386198628032519),(145,7969961824276618707041),(148,8302034751047790207121),(155,77380661380305079072579744),(157,8892235973168259735715),(158,596751783588143081378776801321),(159,123708817088660),(160,5839069201),(162,56631627382825),(163,9445818456959042035872),(166,6308945990),(167,712733),(168,69518990466895323735695401),(170,8187912261),(171,7895963127665627152437),(172,633902378027459205560932761640),(173,72846082603469412171366536),(174,1787958191271862276),(175,4899397649),(176,66498004403236016451911820),(178,123709890871459),(179,77077544251975361669415054),(185,7896075762191297069111),(186,9408852910117939150934),(188,2150190451166623604740542028767236),(189,1013428677844238471),(190,32039854985043498058162197),(196,1153045214363574432),(200,391853303446970375),(201,463924641380319239),(205,507959),(206,62126769283089),(207,53330676514864),(208,279806488807322006214668681265),(219,1837528577726980174),(220,2150175605558518084890146145402897),(221,10134036497),(222,1148550411701723343),(223,490925348289355796),(228,4706091021635264648516825269944456),(231,252558810625198520023753236484),(234,10773132750418941878276),(235,10773348923201055662084),(237,391851654716334102),(238,3210017225841173512199),(239,105007051874326),(240,11544076420),(242,32039744282051160918368297),(245,32038821863774984626946052),(247,5756041750219114340405),(250,727941992360187564790974316550),(251,572019281996005446),(252,8255160407),(257,69822545502228),(258,32039854985043496782700550),(259,1013430327178879126),(260,1035923583082487942),(262,292768064330965033),(263,1013428677172691077),(265,72543851180097553097359493),(266,9445881515601102069975),(270,53331616145440),(272,30225359338372845508296710),(273,131951932645510),(274,5192893615759983984532188000698525),(281,152464114416255167625737540604492534398980),(282,6778396717),(284,572019280922140745),(285,1080982120351064196),(288,1769972931565568044),(292,828762946817482846),(295,6510329885),(296,508962286787174420),(297,269902968825080357342985797678),(298,6198808640134515695636),(306,3911164637428916232214),(308,59377990410291),(309,69826236555293),(310,1153061707440677054),(311,4685950432911267635241),(312,7969479884131713589289),(323,77379554481080115515334801),(324,1144046254264082485),(325,15089914069593136513070),(326,69826572460105),(327,8523364146487838040226),(328,486424497910882324),(329,7084252347972301692956),(330,32039854985043498124853257),(331,972833048876195881),(332,16040190086),(333,62129185456164),(336,16949137695868661122944792735388860420),(338,18611342099260499994968271632342663217),(342,33854018585800179295141932),(344,1783476034336047136),(346,6174449693),(347,1013428677172568085),(350,5172559208745083154613084496306308),(354,6510313559),(356,837766848812695697),(357,633883637574137173534135525521),(361,9408924972110560370878),(364,3763572688033050697768),(369,53332421566486),(374,6174498869),(375,8043753306917111496837),(384,314470926044032841772473876543),(385,4058747614811174461495),(386,32040113293504825300361264),(390,8523579421),(402,33539064520726),(403,8523301091694068703368),(404,62129789706317),(406,11953940559863398596612),(407,1564727),(412,32040260853933970167242781),(414,6510010388),(418,9445746397715736567965),(419,574474001738252496559116836999),(421,454903698095767557),(425,2150190451166623618250239922814980),(426,633902377437122858407534264360),(428,53330676473909),(429,12685009052),(436,571992890495377440),(448,2474733778739290532369158518513710),(450,9445881510652964102334),(453,4362526749),(455,3557064733),(456,17946728128607861300258961841747083310),(458,262474118076930293647676858374),(460,1013430327178879111),(461,8043748802220925706402),(462,972858890956611644),(466,1144031960344789078),(468,486444289455726628),(469,864783497901350952),(470,131956026753228),(471,77076142290417460775764122),(472,119687567288490561699913760),(476,68010268698602297154052241),(477,8855337954478413062225),(478,4169455102501000265774),(479,1787969186186829833),(482,633893309312767021187264168093),(486,887298196832829572),(487,896305396087570564),(490,6509994013),(491,38387564236884622717698094),(496,8855450585157538005193),(499,112163609419908),(512,10804977684),(515,32040223973969267557703684),(517,2150190464162686841557547969822724),(519,963883583378350214),(520,1035941177416278150),(521,3911038542137377759236),(522,1035945575865442438),(525,59927746158624),(535,2271810629665761341916591130017801),(536,450589),(538,5192928280498714375092290679185553),(539,67073766473773),(542,572019282197389341),(544,262460819782265594581669453845),(547,32038748090315536790306857),(551,1837526928123871308),(553,923326993851793540),(555,100065692663941),(556,932334193106534532),(558,14647106647829904506884),(559,986377388634980484),(560,14966317111),(561,119860593524899),(564,77380661330763833635692744),(565,77380661330765482903134408),(569,981897982156013608),(573,40135731363845),(576,105564390883361),(581,2150175607070007400795160570806276),(582,633902377990588240362674512073),(583,887301493152866344),(584,92366560927784),(585,9445881505693752008726),(588,38387453479846891496267846),(589,55530505183240),(591,72845455400660107969831048),(593,7637744768020833730696),(594,968386633316671635),(596,72543740522156606535164061),(599,262470492037476336638797881348),(600,172051),(608,77378373754332715639177376),(622,216057591799814),(634,262470492037476325643882905604),(637,972895730300788883),(638,463926291520200745),(643,56630687965263),(644,831929559901807477600748306448),(651,77077876473537964384174254),(653,571992890830856224),(661,30240126607365),(673,441403896880578610),(674,32038674289823494663495684),(707,745559),(721,7121271975400181121186),(728,40135865663495),(739,6510329936),(750,224307217989731),(773,9408924972108949561510),(783,14905541226988472623148),(787,7181353014),(788,283753167957860360),(789,52894415588128770270330886),(792,8523620432),(796,8032148673972105493696688813457449),(799,13429734148748914294828),(801,16108069036),(802,15906472108),(813,13503521126143398363182),(814,20937612838342762561661906167821352978),(824,30240126795781),(833,4169450593401734242312),(837,596759038545220537671904321705),(839,900812294114689044),(841,38387896242231008649756716),(843,5192925804921273141655915116216513),(844,869299743725289634),(861,4021845122763840700453),(862,67625804152854),(863,67626206666772),(868,69825498636335),(872,8191322751510791733382),(891,213856219611140),(892,572024229798355023),(894,218254266122244),(896,1751958533056086060),(897,222652312633348),(898,224851335888900),(899,454892702644117542),(902,3252489),(903,69822679785494),(913,3219749),(914,3252517),(916,9445818464104860688529),(918,3252519),(921,968375087236694163),(923,1783483730447679532),(924,1819512527466643500),(925,1842030525603495980),(928,2271751207637107473949635981131780),(930,98531513046213137300832328),(931,1769972933713313868),(932,8892402629996791210129),(933,1787980734951661572),(939,3252549),(940,3318085),(944,3252551),(945,3318087),(947,1824016129241759820),(949,1783483732595425356),(950,218259904036963),(951,3318097),(952,3318109),(956,80273342496875),(958,756685010740740136),(959,80273342496868),(960,2576145826152717039800105996599342),(962,963856087936049173),(963,900800198816596040),(965,864771401797632064),(966,1143994578694602878),(967,131951194325124),(974,963850593599782998),(977,819735405523927094),(978,1035908187637710950),(979,1008886589873487968),(981,56629546967087),(982,657604719426961424),(987,7121303500047816253494),(1010,53330676531253),(1013,3911173669917072728105),(1015,1787970838340345860),(1017,32039854985043498058162180),(1021,486444288650321940),(1023,56627600588807),(1025,77077913344508114605703313),(1029,5839044627),(1031,56630687899667),(1033,633883637574033531911652163604),(1034,56628540219439),(1035,9194176532),(1038,4362584093),(1039,495452590436966473),(1044,454900949786730537),(1051,262470492037476330044412796974),(1056,262461424171356899302904479748),(1067,262461424171356899304313880582),(1074,6375858196),(1088,32989040254996),(1090,69823350931488),(1093,571992890360987677),(1095,77380661380311127124476073),(1101,67627347927078),(1108,572019281996005414),(1123,53331481591825),(1129,56631426015279),(1131,62129185398829),(1133,463922444504809545),(1134,8523595838),(1135,8523595831),(1141,6510272582),(1142,91816133959750),(1143,463909248217432086),(1144,463922444504735766),(1145,8523620407),(1146,53332622811168),(1148,69826572509246),(1149,66498963579883003948712076),(1150,53331213074449),(1152,69825297047574),(1153,51682885394454),(1154,34088551882774),(1155,47832917008437),(1156,8523579452),(1157,47834259308599),(1159,60480052568134),(1160,277332120402588647808677019694),(1161,1153061708514517182),(1164,572017632124526614),(1168,30240126828564),(1169,32039854985043497118449708),(1170,8892371098751414640836),(1171,7933005284632488460420),(1173,279806489139381418888288976900),(1175,972890232944042131),(1177,2555860939762476901350322098241609),(1181,16040058974),(1186,9408924951217222000800),(1187,8855509139098915356855),(1188,1459208065542299657),(1190,495452590638293065),(1191,972890232944042132),(1192,69823350833184),(1193,47832446959624),(1194,32989040255012),(1195,477902285929783029324777259165),(1197,34088551882790),(1199,8486511133004046704681),(1200,72846082535910472508784797),(1201,131953610039350),(1202,1080981565628784726),(1203,508960090381426720),(1205,35737685065760),(1208,10133700616),(1212,131954817998920),(1213,53329065590801),(1214,40136872591401),(1215,10133700628),(1217,9445818456959444811977),(1218,3911002512239773278212),(1220,508960089106333764),(1221,10846928735012546469897),(1222,140203706269759),(1223,8523296573793340145704),(1224,59380406452284),(1225,900799097895395409),(1226,92368641007625),(1228,69825297104947),(1229,8892344074404938391697),(1231,1153061708312879287),(1235,238713322789208069),(1238,14942191480071667204102),(1239,30240126844950),(1240,67077793497165),(1241,40134926139414),(1242,29139205685253),(1243,454903698095988777),(1244,62870636653085369849487502),(1246,50581561843732),(1247,77380144655278989489971345),(1248,29139205799955),(1249,454903698095939622),(1250,9371909852130196578344),(1251,4868332964281059952614886513688712),(1253,67077793030189),(1254,105563585749045),(1255,1918587496001439866886),(1256,120960775135253),(1258,4362469405),(1259,69827176357953),(1260,8486515704233505390726),(1262,9445818464106941358256),(1263,40135395975206),(1264,963874786144207011),(1265,69825901289545),(1266,495452589698629654),(1267,633902376256405123706014400657),(1268,62127306489873),(1269,572024230469492830),(1272,26642407428),(1273,1013428677844263110),(1274,3959857188),(1275,1013430327178879174),(1276,972895730301067411),(1277,1148541614467588279),(1279,869298643609600157),(1280,60480052568102),(1281,30225839030262361019695108),(1282,38387490413869084560539692),(1284,8523538487),(1285,633883637574137181230851162269),(1287,9445746394416463552672),(1288,8523726942),(1289,77380144799408473029337248),(1290,77379554476576516559077533),(1291,67077793423420),(1292,1751958533525987372),(1293,12818833502),(1295,59379735519302),(1297,633883637721715641268445642897),(1298,1148524020201087142),(1299,123709958054038),(1301,8523538494),(1302,8855401035659521876039),(1303,1148544911861473446),(1304,62127306473489),(1306,1013428676904329349),(1307,14647138180724011745284),(1308,1040449723772100743),(1309,53330005270545),(1310,9445818464105330507885),(1311,1148541614534877334),(1314,508966136420106257),(1315,72846082459336082153635976),(1316,56631627399206),(1318,6494006103054195196039),(1319,8523538497),(1320,8523726910),(1321,140754602934335),(1328,2804229396312321228806),(1329,900819985864597567),(1330,508942496182009901),(1332,62125158727697),(1333,454896551270432809),(1334,508962287257034793),(1336,6493974569610130817105),(1338,59380406648868),(1339,508960089106317320),(1340,262474420308376188456381071364),(1342,218256749289476),(1343,15053052129185513554001),(1346,53332488708128),(1347,508942496047636512),(1348,9445746396616225054880),(1349,7121262956098378498064),(1350,9408924975956904779938),(1352,1153045213155139729),(1354,1085487370991116421),(1356,1148536666665377993),(1357,6308945939),(1358,972885277892935702),(1359,981897982156210240),(1362,1144034165945630846),(1364,508960090381459488),(1365,8523595835),(1367,7584178256),(1368,1085491218744877213),(1370,7932996253789706584092),(1371,9371914363979785339006),(1372,4161200178),(1373,62129185767492),(1374,876604),(1375,69826572492860),(1376,262462633392378466706752110620),(1377,594278925824170941534547869856),(1378,572013232131653685),(1379,66498889973052344076763197),(1380,66498889973067737440952468),(1381,876636),(1383,6174498845),(1384,69827176046639),(1386,277330607695589446404865884176),(1388,277330608654923736974124187664),(1389,127008492937417),(1390,2804229396311583113222),(1391,122060220735638),(1392,7181475876),(1393,56629546868774),(1394,1013431426019033128),(1396,1148541614534877319),(1397,463918595878494230),(1398,463926291318824992),(1400,114912388489348),(1402,110621398517234025747955790),(1404,59380540940324),(1405,463924644064911433),(1406,463924644199129120),(1409,77077913376038258994585776),(1410,59380540940356),(1412,756683909819277361),(1413,77380661164111953510400169),(1414,55531578957860),(1415,8523702366),(1416,2576128491365168170659189591752748),(1420,56631627014151),(1421,72846340826363998915141768),(1422,43985364631593),(1423,572024229395554336),(1425,69823350923296),(1426,4021845115616411033608),(1427,6509740052),(1428,108312969494662),(1429,4362559520),(1430,53331213451281),(1431,51682885427238),(1432,30239321489415),(1434,9408879932265995960510),(1436,127008023060630),(1437,8523620414),(1439,314470623664994976676645617668),(1441,123709958054086),(1442,3691397158),(1443,8301958159064376705157),(1444,277331515939669833294834925612),(1445,33854018585804027250196524),(1446,9408924967160811716770),(1447,127558852305022),(1448,1148550411634417830),(1449,14905446628855839596585),(1450,571992890025566240),(1451,981902380337037398),(1452,515045322516465967765447049350),(1453,972895730301067399),(1454,972895730502393991),(1455,981897982156275909),(1456,55530236723205),(1457,56631627382820),(1459,85771571437601),(1460,1080973868241920017),(1461,508942496181952553),(1463,1787969186388164626),(1464,77380144799411770892746909),(1465,1085473625552068770),(1466,8892375597402568597640),(1468,52231030439944),(1469,62129185620016),(1470,1148539964663324862),(1473,47831507435527),(1474,9408924972108614082722),(1475,53332622778385),(1478,8191322686632289894408),(1479,77380144655277889709908113),(1484,9445881515601102094542),(1485,65289669010057028514799751),(1486,1459217411391135748),(1489,66498484090639526938181777),(1490,1153061708514181295),(1491,8560262142083442728969),(1492,436893149622231072),(1494,55531914502217),(1495,4362526770),(1496,130305551278212),(1497,62126769537041),(1498,463906499438460975),(1500,2150190451166623604740542028726276),(1501,56631426162767),(1504,454914143926263849),(1505,53331683303456),(1507,1148538315999994054),(1509,6174695484),(1510,67077457584181),(1512,122060287959063),(1514,7010586989211723538502),(1515,69826572509278),(1517,1040455223477985487),(1519,508962287794004021),(1520,9445881505702342918306),(1522,69521536635570077278847113),(1524,508960090515644448),(1525,119687567256963715040878663),(1526,77379554463065167384551569),(1527,8486475169636828758150),(1528,8523358261),(1529,508963389319012425),(1530,43985364615209),(1531,29139004432392),(1534,7248240693),(1538,262471701406067351385574809604),(1539,633883637721724649017456173201),(1540,62129320009796),(1547,4899127313),(1549,29139205857302),(1550,53329870954518),(1551,53330676203540),(1552,9445881516150320775343),(1555,990910678767476869),(1556,62127776063527),(1557,132506654990537),(1558,1153061708514517214),(1562,9445881516150522241214),(1564,121509860581509),(1565,8523620444),(1566,30240126771220),(1567,3557179421),(1570,4161200181),(1571,1040450275608289415),(1573,77077544396099341609861184),(1574,9408839381171007447110),(1576,8523276341),(1577,72846082666534654589804701),(1578,122060287959175),(1579,9372026980913873797318),(1580,4362526773),(1581,633883637795466583818462560413),(1582,72846340682231216505757705),(1583,4888645092304779248445423617441966),(1584,69521425955105635424600198),(1585,140200686117036),(1587,123709958053911),(1588,9445746397715199426717),(1589,12886466723),(1591,77380661308244735987212496),(1592,1148541614803345562),(1594,3691421725),(1595,571992890495377430),(1596,89616707756094),(1597,35737685082148),(1598,62871706577752443885592712),(1599,72845344589573134576918664),(1601,100616455241791),(1604,110621361578704934185582662),(1606,77380144799411771899355281),(1607,454900950122274857),(1608,69823350874141),(1610,262474118076966323544475885574),(1611,986374640124461203),(1614,66498483964537087903039633),(1616,8523726871),(1617,5838733332),(1618,88859848212345678522023942),(1619,549501282114150470),(1620,5839003668),(1621,423386197889835030),(1623,3557007382),(1624,262472608247942953555219284000),(1626,69825498357789),(1627,67076383744045),(1628,53332622835729),(1630,50581092057133),(1632,12886450351),(1633,3800470679781305139209),(1635,15089900570890291265540),(1637,106115154436265),(1639,1040455223679312073),(1640,53327790481416),(1641,8892344072205176938656),(1642,77077913344508114605678737),(1643,122601385639958),(1644,8523472967),(1645,69826371084375),(1646,53329065574417),(1648,123314603042287727034343456),(1649,77380144799411771631214737),(1650,69824156344390),(1651,32039855021076143770533906),(1653,633902376145341804362129260566),(1654,69826371133527),(1655,8523726935),(1657,56631157776391),(1661,262473815845488901887300255748),(1662,314468810017979606455237853228),(1664,5839003656),(1665,8523358268),(1666,6198813155830516449320),(1668,30829305680793252013326340),(1669,53330676531260),(1670,69825498456117),(1671,32038674249289996760563716),(1674,963862685005815845),(1675,21762140573662811898560516),(1676,3689740663647176556573),(1677,262460819745340580137078677510),(1678,1008926177124515936),(1679,32039854985043494433767428),(1680,436896997912944708),(1682,495452587550883862),(1683,2576128491667288945098401473675268),(1684,999917878961954963),(1685,454892702778335252),(1686,572013783632502857),(1687,53331481927712),(1688,32040076413534073967443996),(1690,139644151234580),(1691,572024230469533775),(1692,3984951620871116988437),(1693,1842020079102066708),(1694,67076987822125),(1698,8117540284314414530693),(1700,8523538514),(1703,39035414544391),(1704,34156250045217882449068076),(1705,68010268698602296885616785),(1706,7248535643),(1708,131948576776265),(1709,454892702644117512),(1710,262472608284858969594500530180),(1711,55531914371117),(1712,1342316552),(1715,224855966539780),(1719,463918595744276548),(1721,463918594066391081),(1722,70125999545369695016329352),(1725,8523710556),(1727,508966136889974829),(1728,62129789771824),(1730,262472608284858969597185212460),(1732,262473816103792862365304913926),(1734,51682885427219),(1737,262474420123940274566078980100),(1739,8486502191785355886792),(1740,25994783138088232987705348),(1741,8523595823),(1742,104465886920727),(1743,1002769818758124531896023425045),(1746,262473513614020486333089488900),(1747,869295895434592406),(1749,40135395975204),(1752,8523595841),(1754,876612),(1755,631422266376334270451305169053),(1756,508963389520125993),(1757,8523710524),(1758,252556090025577527100190015492),(1759,62129655373895),(1760,7181492262),(1761,14966317121),(1762,495452590168531017),(1763,508966136688746544),(1765,69823350874144),(1767,490917101146767368),(1769,2150190451166623618253540068524053),(1770,9408663730892821413952),(1773,1783483730917580844),(1774,391858250309730311),(1775,314467903139097911851825332262),(1776,1153061707239137463),(1777,218257957208073),(1779,8523210791),(1780,262470492037476331143723073580),(1781,8117540284860613075076),(1782,557138912068617926376648736870),(1783,62569032400989367489888392),(1784,1157565304919687264),(1785,887264655956156457),(1791,5838905373),(1793,59379802447925),(1794,67623992074276),(1795,14905446628856040955950),(1797,123709756727446),(1798,1044962121640239311),(1799,9445881440274957778999),(1800,77380144848953015792959657),(1801,3557064723),(1802,62129185521700),(1804,72846340790326953747202212),(1806,5838708756),(1807,118478530806414892184436742),(1809,77380661380311125580972207),(1810,981897982155915292),(1811,1148550411634614494),(1815,66195809909387146512580765),(1816,572024230469156911),(1818,14905541230839514800181),(1820,572024227247915055),(1822,90713736273973),(1824,51132458672198),(1825,118761685434439),(1826,77378373722800370482413725),(1828,1148550411634614491),(1832,118478493705750165850341382),(1833,47832447057940),(1834,58337681405931764137042065),(1835,572024230469533743),(1836,35737819324452),(1838,572024227046481959),(1842,391853303446970388),(1843,140200551833772),(1847,1044962114592628775),(1848,17614319690375608294463702585332269060),(1849,277331515939669825596911108140),(1852,69822679785517),(1853,1148550411634589889),(1854,6376087612),(1857,631421964071223004234954236066),(1858,270245116848013317),(1859,69521425950597087592112275),(1860,963883583378350223),(1861,486447590205202473),(1867,62129185456179),(1869,22542136033287),(1870,122105677222655503794348064),(1871,29140413947945),(1872,3431418694817707868166),(1873,40134322061329),(1874,40136536653841),(1875,35736074240020),(1876,311994441502579288907440308268),(1877,238718270792957957),(1878,15089945617330784911409),(1879,9408668240540165521570),(1882,3579091728801565245449),(1883,109962438271113),(1884,69826572492892),(1885,252555787978608090124245843972),(1887,252558810625198520023753211908),(1888,40134926139412),(1889,122105418783588687511167017),(1890,727939572700690847966047551493),(1891,8117414157133615865989),(1892,62127776047141),(1893,32040002599529584161005572),(1894,824249995636416541),(1895,454917441991213061),(1896,32989308690452),(1897,8523143429417253658646),(1898,3763527634444456624148),(1899,68010194893611054184792209),(1900,292763115857379348),(1902,47833655017479),(1903,10804707336),(1904,360328106927726613),(1907,47831507533831),(1909,8523489359),(1910,40136536670225),(1911,8191345273908451582099),(1912,62871669792371028689821838),(1914,69825095983126),(1918,30528181174660752589791238),(1919,144296839433590626938395886775768493211652),(1920,2150187976797813011479619313131526),(1921,463901001746030614),(1922,77076916981606563887710262),(1923,968378385771577479),(1926,277330607695589446404731625488),(1928,47833655287849),(1930,40134120751121),(1931,47833655287825),(1933,819740899927310389),(1934,56631359103049),(1936,85772041625732),(1937,9408924968812025708745),(1940,8265123243003834048608),(1941,463926293466570784),(1942,152464114740862864150737404476458675732496),(1943,7674566190327676338225),(1944,104465954168855),(1946,29139809861637),(1947,508963389520404559),(1948,17046528094),(1949,8892393620597372223599),(1954,1144006670167842856),(1955,69826371108911),(1956,11953940563712092479558),(1957,9445881440274957803575),(1958,1842001386062004228),(1959,224853684822022),(1963,486444291670188037),(1965,463918595274473513),(1966,178676478173188),(1967,8560262142083443753095),(1969,60480052453383),(1972,10883907783855565848582),(1973,8486321985118030757917),(1974,5838708744),(1976,8781695141207252517064),(1978,1148541614467653830),(1979,1148550411634352318),(1980,1148550411634352311),(1981,982956429866881765612858974229),(1982,1572971),(1984,3691249684),(1985,3911115110478942232580),(1987,140202833797270),(1988,1148544913673740489),(1989,7181492294),(1990,32039854985043496782790664),(1992,12886081569),(1993,9445881507354026451127),(1994,999917878962151625),(1995,123709488226505),(1998,69827176570927),(1999,2751643665),(2000,8486484173537817460935),(2001,1148545463832207567),(2002,7932987261437885997188),(2003,279807394320928447888084844550),(2004,2147663877),(2005,314468810017979606455707738158),(2007,72543814219048257260617760),(2009,463926293533294599),(2010,968374535534575763),(2012,67103352950414751847989380),(2013,554004883889045550),(2015,1044962120633180246),(2021,10939277373),(2022,51133398310982),(2023,32947139726638968994381852),(2025,1787969186388131844),(2026,40134791921671),(2028,463924642991120452),(2029,1148540514956050595),(2030,262472003637472711597468532780),(2031,8191322686632289968160),(2032,69521425950597087591841926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2516781 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20d403980971059 0x3c4178583082e 0x23cc412400f81b2 0xa3c091407381b2) (w 0x27aa045c7ed0806 0x20e404588330b06 0x25a045c0d9001e 0x22c056c82d138a)) (q (w 0x1ac420b86cd106a 0x2b2039c07301b2 0x1b3441a80730a6a 0x20c2039c0d9082e) (w 0x1e0435481551576 0x19443278aab0a3a 0x33bc2c781090b0e 0x1ac40078839106a))) (q (q (w 0x38a045c0d900e6 0x1f3c51a877d094a 0x20b45ae8831087a 0x20e43f688350116) (w 0x20bc29c80d9001e 0x3144005400f80e6 0x3e007882501b2 0x20e406c88f91065)) (q (w 0x22e2c180bc80e7 0x3412056c51b0c3d 0x15f404b40bd81f2 0x10a479d890e81db) (w 0x2a089c3e9085a 0xd9c0814123920a 0x4e61a1800a8207 0x378c4da4149904e)))) (q (q (q (w 0xf62bc803c82a7 0x16ca0bbc6350d95 0x328c41642778aa6 0xd542e781810b32) (w 0x26545fb428f8dce 0x19d402b899b0f5e 0x56427881b28617 0x324441d86e7051e)) (q (w 0x1f3c0778ae50726 0xcc418588268663 0x20b2185cae50f9e 0x62c09985930212) (w 0x174c3d7899508e6 0xcc6376899b19a6 0x3394290880b1a4d 0x1944568868486a3))) (q (q (w 0xb9c55f822086ab 0x88635889cb0676 0x88439b858f146d 0x272c1a8841d06aa) (w 0xd4611c806f0d62 0xd560cc80ef1db1 0xe8c5e682591c09 0x109a1b3c33f0836)) (q (w 0x28fa1b6c155097e 0x3e0442d438381be 0x6ac5d7886e876b 0x16442c4809287b3) (w 0x106e0e382fc8127 0x26fc199862b13fd 0x4c40c581050f76 0x20440288a71d82))))) (q (q (q (q (w 0x27fc1d98e228853 0xa7468a8daa885b 0x2014241842d078e 0x19a44cf442d905a) (w 0x394216816913fe 0x4dc5ab84e50852 0x20b42b583871f26 0x258437681af1c8a)) (q (w 0x28f46dd4429900a 0x2dc21d9c3330766 0x6bc22884550b4a 0x17d4196442d8dda) (w 0x121c3ad87a10cb6 0x72c0e38b570e76 0x8646ad83211c5e 0xa745b982cd1b56))) (q (q (w 0xa1432383b3078e 0x15c446e8a1106ba 0x2042b588a718a6 0x1bb40d78e45105a) (w 0x2584214842d115a 0x72e4558057100a 0xcec5a489b71245 0x34c46bd86c7196e)) (q (w 0x2d5c66c81550a7a 0x12cc26c8b1d17ea 0x22b4358842d0396 0x6bc722882d0852) (w 0x201445385a70296 0x72e02b88ab0dda 0x1eec190c07d17ed 0x24ec456442989e2)))) (q (q (q (w 0x18b42b881750e92 0x154436281b10baa 0xc844de86a70f76 0x1bb42148785187e) (w 0x3b02214c7db069e 0x2514416842d8306 0x15c43238a11115a 0x6c431685d50e92)) (q (w 0xc8435387bb0d8a 0xd3c3768785187e 0x10a42b484e50fb6 0x2c02b88ab0396) (w 0x6bc21887da8397 0x228a214c1cb10b6 0x1624175847104a6 0x237c55c86c70b22))) (q (q (w 0xe2445686b11b76 0xd74199817304f2 0x229c21483c90796 0xb740e5885b0dda) (w 0xd7462242539156 0x72c197885a8797 0x72c0cd885a8853 0xdc477f88a48337)) (q (w 0x5d427280a71146 0xb9437688a71842 0x1844112443184f2 0x39e41b98bb9114a) (w 0x9e40cd8431115a 0xa43c280e902e6 0xf1c19989551102 0x1bb440288a70852)))))) (q (q (q (q (q (w 0x2c17288ab05ba 0x72c42d882d04a6 0x6bc3c283b48337 0x2c0cd82538302) (w 0xddc220419b8396 0x41c55c83711026 0xb9418e82531d3e 0x216c45586ed114e)) (q (w 0x94e0cd820b0396 0xdce2b3856f0759 0x277a1dac0f11d55 0x2b4441b4429853a) (w 0x34dc3408d550646 0x26c45088a511b76 0x164418043238d62 0x10c64d883018b12))) (q (q (w 0xf82241c0ef0015 0xd0c5d943e189a6 0xa2e19b828a8913 0x30e20bbc55902ed) (w 0xcde29a8c271f2a 0x130e2ca856519a9 0x2a62265c6ed17d9 0x166479144cd8a6a)) (q (w 0x21cc6e5800a89a7 0x260c2e886ed0302 0x134c46184eb0a6e 0x15c6d8887289af) (w 0x15c40058c5110be 0x19d420b88c309ae 0x3dc22944d789a6 0x12143ea803509e7)))) (q (q (q (w 0x36ec4de862d0aae 0x13ca27bc0e50ff2 0x90c5ac44f3984e 0x190c0d982c90487) (w 0x134c2e88e830426 0x18b4135887d0b32 0xbc01a8403090a 0x2c26f8f971a8a)) (q (w 0x1fe427987d507be 0x13e629b8b5d027e 0xc5c27b81e31bbd 0x9ac1ae83750c7a) (w 0x100c43e887511ba 0x37c1c1857107d2 0x13e42298d2909f6 0x1fe427987d5069e))) (q (q (w 0x137c2328b5d10e6 0x14dc1ef800b027e 0x22ec0f188a889ef 0x9ac1ae862f062e) (w 0x2c20b805711ba 0x100c694857101be 0x13e609f853709f6 0x20ec18c88ed0629)) (q (w 0x232c02b834f14da 0x2c20b84f91186 0x100c1f480df13f6 0x13e609f853709f6) (w 0x15c324862f0645 0x13e43ef87e10fd2 0x105c25284fb0806 0x4fc28982ff0c4e))))) (q (q (q (q (w 0x1f8227cc9fb0a6e 0x95419183270c92 0x144431780e5005e 0x2451a83e30fbe) (w 0x1fa212ac41700ae 0x2451a825513f6 0x2d7420b800b00ae 0x144c17f86270a6e)) (q (w 0x230c74b8c3e84ab 0x15c005834f13f6 0xf82193c255082e 0x13ee29b8d4513ee) (w 0x22ec5eb830111f1 0x100c135862f0c6a 0x19d400484fb0016 0x2d7420b85a700ae))) (q (q (w 0x144c17f86270a6e 0x38a12ac32704aa 0x95612a801b09f2 0x61c1cf835d17a9) (w 0x370c3f488c31196 0x100c27b84a50686 0x474071859907d2 0x6c0058d2913f2)) (q (w 0x190a071c2550a6e 0xd404f82c90486 0x84c0d98e83005e 0x12a42e880050f1e) (w 0x2d742cc8f8909a6 0x38c12a8f970a6e 0xa4204fc13f09be 0x1e3401a84850c5a)))) (q (q (q (w 0xf7c005834301ca 0x61c5f8800a830f 0x4fc12a84f7013e 0x14dc5ae80e309be) (w 0x1a4474186f0813f 0x174422181b30196 0x1bc42e940cb8b9e 0x13ac2768e830366)) (q (w 0x50c12680b50196 0x164c2a7802f006a 0x28d41f180130a22 0x3e5c29b8b5d0022) (w 0xbe04f80e304aa 0x22142b88fcb1f71 0x1e340c6836f11ba 0xbc3c5878f09a6))) (q (q (w 0x38c12a853716ba 0x37b433a83ac805f 0xbc2f78ccf006b 0x21d2017cf97013e) (w 0x232c376818106d2 0x13ac26989830ba2 0x333c43085930a6e 0x74c5ce409f805e)) (q (w 0x18bc63d8bdf1c06 0x232c37580ae8197 0x1d64065887506f6 0x235c5fe82810e72) (w 0x232431789050612 0x2c07e82e5013e 0x231429b84170a5a 0x333c43085931176))))))) (q (q (q (q (q (q (w 0x1184513409f805e 0xbc430870f01fa 0xd2443a40af8016 0x13cc37587e11102) (w 0x232c57484d3091a 0x4fc00580e5015e 0x204401788610a6e 0x3e5c04f8034815f)) (q (w 0x1e3a04fc0af006b 0x13ec06f843b00aa 0x27c4928b390806 0xd426f83df027e) (w 0x2e6c29740358a6e 0x37c090409f880a 0x27c09f802f015f 0x32e29b84df07be))) (q (q (w 0x7dc4348c3d0fd1 0x235446f886681c7 0x14bc2b883e901c6 0x13cc0658f87144e) (w 0x2c01a802f000a 0xf7c04f813f01ca 0x1fa2065c53709be 0x2092071c8df18ea)) (q (w 0x54437686970c2a 0x9ac1a788550c5a 0x21a43e981831116 0x38e2f7841701c6) (w 0x3dc3d184610f19 0x27c09f802f184e 0x134c29b84df07be 0xbc07141438196)))) (q (q (q (w 0x135c269800b08a2 0xd601a84df0196 0x3dc0a18121144d 0xf7c04f802f006a) (w 0xd609f853709be 0xd42b880af144d 0x137c1ef813f013e 0x14ba01ac02f0a6e)) (q (w 0x5ec09082070152 0xd401785371f2e 0x14b4070854e805f 0x3e5c017801d0b26) (w 0x1a4a017c537006a 0xb7470840358d62 0xe6c4f9409f8dda 0x158c29b801b003a))) (q (q (w 0x21ea054c02f0ad2 0xc3455240af8172 0x4c71283cf1eea 0x2a47cb801902ca) (w 0x15442b185690ad6 0x39f47e7402f805e 0x1b72054c9091b76 0x23d43b540cb8b3a)) (q (w 0x38e07881250dfa 0xe740a1c3331d8d 0x1ed42b580f9035a 0x32bc60b88730faa) (w 0x289c07e85330476 0x21b42d38c4b1c4e 0xee45af4151805e 0x305c2888c710f6a))))) (q (q (q (q (w 0x115c7dc838301c2 0x215463a87d50ad6 0x31545ed87f902a2 0x21b451380fd0a66) (w 0x13c43784151805e 0x15ac0d681290ba6 0x305c3da8caf0faa 0x14cc017886d02a2)) (q (w 0x23ea0a8ca2701fa 0x191c072868b1d6e 0x2374508813106ba 0x6b405180c900ce) (w 0x32bc60b87d50f6a 0x15c454f84e510da 0x15c418f824882f7 0x41c42a859910fa))) (q (q (w 0x320c46e418781fa 0x8042cc887d0ae2 0x3f40838855030e 0xa1c0bd86f0830f) (w 0x32bc42a87d5188e 0x21b460b87b518a2 0x15a42cc887d005e 0x14cc5ed8593153e)) (q (w 0x2a0bdc00b030e 0x373a0a8c17b02a2 0x107c4a4417b838e 0x1fec2f5846f1852) (w 0x325417487050eb6 0x229c02382e71b26 0x34ac35582fd1abe 0x20b438381cd1242)))) (q (q (q (w 0xd0c7bc886e830f 0x1b5445681871156 0x229464a82830502 0x1c1c01b80471b26) (w 0xb9c35388a70436 0x248442d82fd1abe 0x73469586ab0bd6 0x1ba45854037905a)) (q (w 0x11c431f418785ba 0x81e58f89228367 0x84e37482cd0785 0x1b2c35a862f1b49) (w 0x6ca121c6c7197a 0x8dc4fa8bfd039a 0x1eec08388fc8367 0xb94200878507b2))) (q (q (w 0x5cc1e3424990b6 0x216c17281110492 0x22440cd88a10016 0x22ac16e820b0dd2) (w 0x24840598b628493 0x26a059c5db0bd2 0x125406280c3032e 0xb043a284451776)) (q (w 0x1c143a187110eca 0x1e7406987030dfa 0x23404780870f76 0x7440e9822b00ce) (w 0x185400580b3038a 0x7c40f98249082e 0x176c500890f03c6 0x21bc16e820b10b6)))))) (q (q (q (q (q (w 0x198445286690c8e 0x32e204dc8a31156 0x1ca434f87bb0966 0x12cc2e340c38c2a) (w 0x1b8c2b8869f018b 0x3162b880c4832f 0x32240998a7d0f35 0xb457e8419083e)) (q (w 0x1b342ed8b0515f2 0x31434e862d10b6 0x1b8c2b885b51156 0x1844452818f1146) (w 0x15c40618891032e 0x2c17281110dc6 0xb7404d819b1142 0x22ac43786e90416))) (q (q (w 0xd6c0b9409b90b6 0xc741e483c30356 0x154c07140c390b6 0x33744bd84bb01d2) (w 0x20b445380c30f76 0x15c42da85b30016 0x20b459886e90dc6 0x60426040c390b6)) (q (w 0x1ba442d832f0186 0x1eec0d884c08187 0x216c41681071f3e 0x30e06188a10dd2) (w 0x7ac4518f570bd1 0x44412b86ab020e 0x229c061835d18c6 0x1a74316882d10b6)))) (q (q (q (w 0x13940ba40c38dd2 0xcbc37180c51142 0x2292062c85b0dd2 0x216c4028b85027a) (w 0x314061413d905a 0x41c69240c3827a 0x191c33088a503da 0x216c04d882d0186)) (q (w 0x1f6a04dc8ab10de 0x30e40289ff07aa 0x2e1c2db853f0915 0x229c3dd80b7098e) (w 0x55c23785db1d9e 0x2de41688a309fa 0x1e1409a8211006d 0x28047d980b7137e))) (q (q (w 0xf1c0c088a30bb6 0x1984452800b0186 0x20b41c386e90c8e 0x2de4da89f0806f) (w 0xe1c37480370dbd 0xebc2a685a0806f 0x2c5f086670186 0x201401b82d7151a)) (q (w 0x1ba45d288a10dd2 0x21bc1c381cb1156 0x332c06140378136 0x228401b81870016) (w 0x22ac437809b0396 0x26e35386c4806f 0xd3c3e940c385f2 0x424083885a818b))))) (q (q (q (q (w 0x55e3748ba4827b 0x5ce69d8ee71e9d 0x354a0c3c57d11e9 0x3da40fa41978a72) (w 0x2b41cf419b9ec6 0x9740fc86c4815b 0x72c59587388397 0xe7c76e827d135a)) (q (w 0x20d40cc89d50692 0x26547b641cb9536 0xf241d983c683eb 0x7d417081b109e2) (w 0x284446e864706ba 0x72c41380d90dda 0x1f3c415824f105e 0x1a3c0c080648397))) (q (q (w 0x1f40384065825e 0x14441e884230842 0xfa4672806501ca 0x39242c989f71076) (w 0x20ac2d388350a7a 0x2f6c5728675005e 0x31dc41240718a66 0x209c41d800b1f4a)) (q (w 0x1bb43738511041e 0x1fb403285cf01ca 0x139407e8533005e 0x1df415b812e83eb) (w 0x266c623811d0902 0x305c48087af104a 0x7d42b885991076 0x2f6c572807108e6)))) (q (q (q (w 0x3f4017882b0a66 0x2c07c830a80e3 0x47c08e877d041e 0x20ec2398901104a) (w 0x14cc2b885990b2e 0x3a9c41341f981fa 0x4a457287cf0996 0xbc347806509e2)) (q (w 0x305c3d740658a66 0x136424187cf0252 0xbc41580fd00ca 0x7d423940658a66) (w 0x1960fc806515ca 0x19422d85931b2d 0x196017853300e2 0x6bc6694071944e))) (q (q (w 0xdbc41288270616 0x14cc00588dd11be 0x15c40328f871076 0x1c42cb859308e6) (w 0x3e465787ce80cb 0x14bc005877d01fa 0x1ce2038cb5b13f2 0x1c0c35882031f3a)) (q (w 0x4d408280ff00ee 0x2f43e78183195e 0x7dc419840d0016 0x237c412807107d2) (w 0x20ac29988351556 0x3940328839005e 0x1f3c62a80bc80e3 0x15c4633812f0306)))))))) (q (q (q (q (q (q (q (w 0x1c6072853300e2 0x3647c3848112fd 0x1c607280711076 0xd3c0d88ac90f9d) (w 0xe743d788270666 0xf444188a3117be 0x2b9403885110016 0x20e4017882b0a66)) (q (w 0x123c28840bd80ca 0x19242188bd683eb 0x20d406c80730d62 0x1ce41988390b4e) (w 0x275436386b30341 0x1f3c41a88270756 0x7d42a8856b00e6 0x20cc24380651072))) (q (q (w 0x1c429980bd17b6 0x366c1a88b4a80cb 0x33bc101847b1556 0x2c415858f13c6) (w 0x209c098800f01b2 0x39441a8ca90212 0x194416848700e3 0x209c0078ef080e7)) (q (w 0x166c256883b149e 0x15ac0d681290a22 0x19441684db08a2 0x2f40a787ce817b) (w 0x1ce032882d00e6 0x3c41581091e29 0x1b9c61a40bd8f5e 0xd74527883b029f)))) (q (q (q (w 0x209c0ce881d1072 0x1ebc032882d017a 0x4c205ec0730f9e 0x26540848a3113a2) (w 0x20ac54486ed1072 0x194416800f035e 0x2f42b580730f5e 0x6865278826833b)) (q (w 0x209c0d1896b0015 0x20ec00388391612 0x15ac0ce88270342 0x20b403987af017a) (w 0x6bc198407380ca 0x364415858f0396 0x2b94032882d001e 0x275c41340bd80e6))) (q (q (w 0x19441686b1017a 0x5241b38840833b 0x1ac288800b01ca 0x109406a83d1004e) (w 0x392441983ef0842 0x139427884730f5e 0x1cc57288350966 0x5640c080bd104e)) (q (w 0x20b40ce883b0dce 0x3c5c3d7406b80ca 0x173c2b881cb035a 0x194416882b00d6) (w 0x2f4413807315ca 0x67441d86e702b2 0x4fc072828e80d7 0x13ac791859508e6))))) (q (q (q (q (w 0x2b940ce883b00d6 0x2f7c005406b80e6 0x2f628883d11062 0x566007882715ca) (w 0x3940078ca9104d 0x1cc035883902b2 0xa420acc065105a 0x3940a4800b0922)) (q (w 0x20e457280bd104e 0x2f60358073104e 0x4c403b83510015 0x56441588350212) (w 0x2f406c806b1072 0x5260728065105a 0xfa4419861d18ad 0x14441e884211ade))) (q (q (w 0x2f406c86cd0292 0x1ac0398ae50966 0x19441681591056 0x3dc43238322817b) (w 0x20cc418861d0c5e 0x2b9441c883503ea 0x564032806b00e6 0x36411c807101b2)) (q (w 0x564415806b1072 0x273a038c065105a 0x32a46808edd17be 0x15c454d84811062) (w 0xf4451887af0252 0x1cc57281490a22 0x564415806b1072 0x209c05e8065105a)))) (q (q (q (w 0x376a039c14b00e2 0xacc6548d01077e 0x1f3c4ea881d017b 0x20ac038882700e6) (w 0x20d4035883902b2 0x20e2035c065105a 0x14e44158835017a 0x1ac0cc839f13aa)) (q (w 0x66a038c065105a 0x20cc1f78303101e 0x1b9c37186470cc2 0x72c2b88a4f1076) (w 0xe7c1ae827d00e2 0x1f3c1d589d50332 0x20b403585391056 0x11ca038c82700ca))) (q (q (w 0x265426181ad18fe 0x3d140a78d0100ce 0x1ac29c882b053a 0x1c44138065105a) (w 0x12041d1407186ba 0xe7a038c82700e2 0x4e441380710902 0xa6c4184071904e)) (q (w 0x1c0c39280e903aa 0x9f415987390e6e 0xe8c1cf8fa900de 0x32a468081091656) (w 0x20b441588350902 0x1c441c882700ca 0x209c09c806b0a72 0xd3423d8d0e80e3)))))) (q (q (q (q (q (w 0x14040a683f10016 0x35242c7837d06ea 0x20ac41a8a2b0212 0x194416806b0a72) (w 0x2442039c07101b2 0xdd40a683eb0f02 0x278c677858f06fa 0x11c405eca2b0b0e)) (q (w 0x1cc6dd86b10d8e 0x1c441a85a701b2 0x20b403585391056 0xa34417406580ca) (w 0x1ae007882b00ca 0xfbc03585871221 0x33b441a800f1056 0x15ec35880430d92))) (q (q (w 0x684032882f19b2 0x1ae032882f11d6 0x20d42bc803d012d 0x1ac06c8827034e) (w 0x1c12038c065105e 0x14847d481330092 0x23d42a9844f0212 0x69c41a8a9b0b66)) (q (w 0x20bc03580d9104e 0x20bc2be807100ca 0xf54417406b80ca 0x8740db407180ca) (w 0x32c41a18bcd0d8e 0x1ce13e873b034e 0x3a4419840b03ad 0x31ec17c8b3501e2)))) (q (q (q (w 0x15c439280730d4e 0x20ec41a8cb10e6e 0xd0c1d1827d06ba 0x20bc0d383670fca) (w 0x209a039c0d9104e 0x102c41840979656 0x3f43be8fa901a6 0xcdc56f8c551066)) (q (w 0x20b429a883515b6 0x12ec161406b80d6 0x16d447a8a7f054a 0x20ac035857104ee) (w 0x1c0439d80730e7a 0xe8c13e8367012e 0x1c43e781a70fca 0x20d406c88270686))) (q (q (w 0x81a035c065105e 0x15642a9825d1646 0x2f340d38e390746 0x1c635883431212) (w 0x113c39d837d1675 0x1ac458f855900e7 0x3f4a04bc8350aa6 0x80c06cc0f101d2)) (q (w 0x15642a9876b012e 0x209c007882b0d8e 0x1ac458f883500e2 0x25e0358065105e) (w 0x1ac458f883500e5 0x1ce1a68065105e 0x1ca09cc57504ed 0x20ac04b81391a5e))))) (q (q (q (q (w 0x1ac0388827001e 0x63c41a8065105e 0x2aaa007c065105e 0x20bc03580738b06) (w 0x3e005800f00ca 0x346a032c56f1745 0x12dc33f406b80a2 0x16242c8844e812f)) (q (w 0x2b4413d889a8293 0x6663538cbc82b3 0x2fe05f80c10745 0x256a060c371120d) (w 0x25aa0cdc3791cba 0x67643d88b7034e 0x3bac32a858b0931 0x32c410e8d848343))) (q (q (w 0x6de02884228347 0x2b41458ad116a9 0x231c09c8767089e 0x347a056c6b10352) (w 0x2a5421d41a983e6 0x756118800e8397 0x1a720fac9930775 0x6143de41f78c8a)) (q (w 0x14720c2cb670fba 0x1b2c5e58fbb0b1a 0x2e1c42c41f98d8e 0x846116800e840f) (w 0x73445989f50881 0x3d474f82e51a56 0x347207ac1cd05ca 0x29c30884791f46)))) (q (q (q (w 0x32c4048b85111e 0x2a116c6610dd2 0x3ddc1c3885d01ea 0x3d6116800f115e) (w 0xd7465585711cf5 0x217407a88a10232 0x1ba433086df070e 0xd941af85448233)) (q (w 0x8c60e683a8845b 0xe7c1aa827d1081 0x4d409783a3008a 0x2a2022c0ef0682) (w 0x237432b86551f56 0x232a054c6b10daa 0x92646a88c31812 0x93645c802f113d))) (q (q (w 0xd5c050850b02d1 0x1f4c3d98a8b0ad6 0x21640848dff182e 0x93e29c885b0f6e) (w 0x338c4cd84ab02c9 0x2a0b2c6ed0e92 0x3c3bc877f04ca 0x2a12ac79d021e)) (q (w 0x1eb400f807d17ee 0x1e3c6698165035e 0x1b9c63741658a66 0x1fe47e58d0284f7) (w 0x2ec43c383cd02ca 0xf9c2b4827b0f1a 0x1e3c0178af10a66 0x1de42d380bc82cb))))))) (q (q (q (q (q (q (w 0x1e741ef878708ca 0x31ac4f040bd82ca 0x9ee0b283cd0386 0x9543058f4b0f49) (w 0x103c0e1827b0f46 0x1e741ef878708a2 0x2f441086e702ca 0x279213dc78f079a)) (q (w 0x1e9434e83ef0c8e 0x95408780a705ba 0x5943ce878f0dce 0x208413d83931e0a) (w 0x11d423e8787017a 0xf340e1824507be 0xce400540a782ca 0x7c00780570f46))) (q (q (w 0x191420b8ab1013e 0x243c7877f07ce 0x1e741e682450ef2 0x1e7204fc0a702ca) (w 0x27c3fc8165149e 0x1654231409f879a 0x1e3c2868f23000e 0x1e29c80a7079a)) (q (w 0xf9c003809f0f19 0x31742114007814e 0xfa43d6897d001e 0xf443c78609165a) (w 0x1e9c1e681c31652 0x98c56a409f800e 0x17b44fa89b7191e 0x2cb40e688291b56)))) (q (q (q (w 0x27c308800f0016 0x243c780990f0e 0x1e9c3bf83d10ef2 0x33204cc3cd000e) (w 0xf5400f81ab016a 0x1e9c1e6824b0016 0xb7c228847f000e 0x39f413b409f8f1e)) (q (w 0xb0c39f8747014f 0x69c5768fcb0746 0x4040148704817b 0x4e40998135089e) (w 0x2f404f878a82cb 0x9841e687790012 0x2bc4582863b16c6 0x1eb41f385db1fb2))) (q (q (w 0x1e941e88787165a 0x3c00387a70efe 0x121c0b2878c813f 0x1a8462f81a50dd2) (w 0x23c21981930f5a 0x1e8c11582e500ce 0x1de40058e1905ba 0x1e9412581c31652)) (q (w 0x1e3c30a80070f4e 0x3f6c2944193879a 0xa7405681131042 0x3f2c57e83a3017a) (w 0x14d40c987f9034e 0x18b431d809f07be 0x5145828261001e 0x2643d285db16c6))))) (q (q (q (q (w 0xf443bc80090f1e 0x1dfc00387a7079a 0x4e458840998f3a 0x27e358857b163e) (w 0x105c04c877901d9 0x2a056c0070f4e 0x2d6205ec7f9191e 0x2cb43d680bd05c2)) (q (w 0x2bc404a845108fe 0x82c056878707ce 0xf3412583d10f1e 0x2b63bf80070f4e) (w 0x15f42c38fa91809 0x1de405ec18f0212 0xf443c384651a42 0x2641f380070f4e))) (q (q (w 0x43c66887ac8227 0x8ac3d18067011e 0xb7408986150276 0xf340e18b290f1e) (w 0x1e9c04c80ad001e 0xc5c3fa4113800e 0x4e60e180fd021e 0x1e1c2ed8fd91265)) (q (w 0x8ac30886150f4a 0x4e4171813300ce 0x97413e863b013e 0x67c4c8835d053a) (w 0x1fe40d38fcb18f2 0x1de4004878f0226 0xf340e18b2907a2 0x26400387a70efe)))) (q (q (q (w 0x3a003c0ad001e 0x13ac1f040998c2a 0x2b62cc8174813f 0xbba089c6e7026d) (w 0x13c40ad413781f2 0x4ee29c8a0e8273 0x65a0adc4e9093d 0xe2410941758ad6)) (q (w 0x55e1c481568327 0xb2a0cbc02f13b1 0x188c75442138356 0x92e3108e72848b) (w 0x2d2212ac6231221 0x6b421a425d8c42 0x56613f815884c3 0xa42131c65107ad))) (q (q (w 0x1ac471c427b8686 0x61e0c78186850f 0x8920d0c3f50341 0x176c7d94225876e) (w 0x9c613882968517 0x3a147c2cf001d 0x764007429185a2 0xa96163800e83b3)) (q (w 0x3a15bc2db001d 0x184400742c185ba 0xb26309800e858f 0x3a165c319001d) (w 0x23c00742cd85be 0x226044800e811f 0x3a042c085001d 0x7ec0074087810e)))))) (q (q (q (q (q (w 0x7f60fe800e83f7 0x3a100c201001d 0x87c007408d811a 0x7fe0ff800e843f) (w 0x3a114c229001d 0x8bc0074227844e 0x3e115800e845f 0x1872104c20b0411)) (q (w 0x82c30c422b8416 0x2561058094859f 0x1972105c20b0639 0x5ec6dd42d18c46) (w 0x154c54242db869a 0x14dc04f843885bb 0xb8e160822e85bf 0x14ba177c0ff1bc5))) (q (q (w 0x2c6a181c3cf12e2 0xc0a184c099011e 0x69429a843f00ce 0xb7c68e83090f5a) (w 0x1e3c00387870132 0x116422f8453079e 0xb7e34c8956834b 0x180a134c26918f5)) (q (w 0x1e3c3308b4f079e 0x13467d43038f1a 0x270c4db8d5b13ea 0x1dfc185c081039a) (w 0x1de476089b301d2 0x1ddc284430d9e6a 0xf6c530875700f6 0x2b6c3d284fd0ffe)))) (q (q (q (w 0x18ec36085b30ae2 0x1dfc14b8271039a 0x3cd418687870a6a 0xfe4644430d8012) (w 0x2cc3af879902ca 0x42c26e88c715fa 0x1e8c09a81330f5a 0xb2c033808f0bb6)) (q (w 0x1dfc114800f0f4a 0x2640e081c31f7e 0x243bc8787034a 0x1e3c18682c10a26) (w 0x804165830e8167 0x5963bc8f828217 0x59425a8ba90849 0x4cc06e82f5014e))) (q (q (w 0x3760e980b3026a 0xbd46f180a70761 0x706059877901d2 0x5920e1c21d0165) (w 0x154c0b243198aee 0xc6609783190b66 0x3740e981c10386 0x1aac36085e881bb)) (q (w 0xec20e0c2fb05fa 0x7040748b8d1bc6 0x16dc2da85530ae2 0x2cc69780dd0ef2) (w 0x378c0b281328387 0x5963b580f101d2 0x3743bc85530382 0x2cc0e184b51a5e))))) (q (q (q (q (w 0x5963bc816481bb 0x15dc0b2834b0631 0x70c25a80dd0b66 0x2ce3bf80b31a5e) (w 0x86c10b82351e19 0x5960fd89fe81bb 0x2ce3c5818f0165 0x70e3c782c70605)) (q (w 0x29407485591a3d 0xa2c57e8ecf1b12 0x29c0e187a50bb6 0x1dfc1d18d0b04fa) (w 0x69c1a1830d00e2 0x11aa038c7790166 0x296299802f0dce 0x1e3c0528d030f19))) (q (q (w 0x2961a180710f4e 0x1dfc14b8d030385 0x1e9c2998343014a 0x2c9417e40a580e2) (w 0x1eb407284b300fa 0xb1c4cd85110d42 0xa5c2a8862d0582 0x1e2c37689091b76)) (q (w 0x14cc3bf878f014a 0x1e9c0178787000e 0xab421240b380e2 0x12cc50888dd00fa) (w 0x266c2ec85710f5a 0x7c2b581af068a 0x2cc1a7834d0676 0x2943c586ed0012)))) (q (q (q (w 0x1e1c29985ef0f1e 0x2603887a7005e 0x243c685991cf5 0x1c43d380a50f16) (w 0x166404840098f1e 0x26f2048c533005e 0x1444077834f0aa2 0x14cc00380fb003e)) (q (w 0x14ba059c0710f4e 0x17647d087ad0376 0x6bc50a899b19a6 0x1bb400480b30ad6) (w 0x14cc3c380a50f16 0x1e3c03887a7005e 0x39403e8d608013 0x266c28887870f5a))) (q (q (w 0x1e3c003856b1562 0x246ff879c80e3 0x26f2038c071003e 0x3bc2a880a58686) (w 0x1c07d801f0a22 0x32a2059c0710f16 0x2cc2b5851101ca 0x1e7400380710f16)) (q (w 0x32a43ce40078012 0xb2c1e440718012 0xa6405081f68167 0xb04278813901a2) (w 0x19c04087ad02b6 0x4c400f81810316 0x1bb40848dff025e 0x1e743c780710f16))))))))) (q (q (q (q (q (q (q (q (w 0x1c29c87870012 0xfac5d68c0480e3 0x15c428e814d0d52 0x161c60b87ad191a) (w 0x1e743c787790212 0x3ee3c3877f0012 0x7c3c786ed01e2 0x1c29c807101de)) (q (w 0x3c429c80fa8273 0x1c03880ef003e 0x187c0548ac4800f 0xd0c4848dbb08e2) (w 0x7c69e877e803f 0x24246dd84711b3e 0x1c373878d0d62 0x3bc09c878b0686))) (q (q (w 0x169c3c7877900e2 0x7ba003c0090f3a 0x243ce80070ad6 0x24162879c800f) (w 0x87200fc0070f4e 0x1c607680bd031e 0xbdc77e86ad1bb9 0x7c2ac80708153)) (q (w 0x1e9c004879d0ef2 0x6cc1584007800e 0x3a438186fd16a6 0x3b9c79a879710ae) (w 0x2a004c34302e6 0x331c3d0401f800e 0xfbc4998c8909fe 0x6b452340fb901e)))) (q (q (q (w 0x342209cc09d059a 0x6ee02883ef08f6 0x3c4098802505f5 0x87c399801e83a7) (w 0xb2c17140318062 0xc440ec869883df 0x1120ecc2cb0422 0x11607783411d0a)) (q (w 0x7de298842b0a59 0x86e10082cb1449 0xcb204ac0950191 0x192c04b421f8eb6) (w 0x1d6c25b8f48812f 0x1bc6f187050ed6 0x14c066423580ee 0x36ec456405381a2))) (q (q (w 0x242c2f989ae855b 0x48a158c6a9021e 0xef46e3412386ee 0x1cf42c68de9057e) (w 0xd3439b87010e96 0x2c482847b03ca 0xe4c09181f9064a 0x7e62c3815f11a2)) (q (w 0x158415f86351b8d 0x1cec38087890e7a 0x1af407481ba857f 0xafc1a689cb05f2) (w 0xb9406089af03ca 0x48c005858702be 0x48e2d383930296 0x113c1f5858d0299))))) (q (q (q (q (w 0x16c47d480e70e0a 0x1fa40c18e1d0abe 0x23442c381f90246 0x1bac46a8869113e) (w 0x96c15f40e78dda 0x11b43438bf51462 0x35ec6dd855f097e 0xdd477a83bd0f02)) (q (w 0x246446e82390ca2 0x216443188670b1e 0x169c1c980e71412 0x35fc56040e78dda) (w 0xe94156855f097e 0xc1c17583bd0f02 0x193c328858918a2 0x22b41bd8a5111ba))) (q (q (w 0x229c448885b1156 0x1bb42d3839301ce 0xb7a073c13d0dd6 0x89c06881fb0142) (w 0x38418b4123856e 0x8e607e831483f3 0x5543a58abb1129 0x240c354892303a6)) (q (w 0x193c0848d490b0e 0x272c6cd87371422 0x2aac3668f390d62 0x8e476942ad8b1e) (w 0xb162c782398402 0x1d2c00080791d89 0xa40eb40798e5a 0xcec17389f505f2)))) (q (q (q (w 0x7a014c7230482 0x18bc13842df81ee 0xbae1b78ac485c7 0x26c41bd86270601) (w 0x1ac432488f917ae 0x7fc08f830e8603 0xc1e19f8a648607 0x22da186c15110e9)) (q (w 0x36f2187c53505c6 0x4c41748d93009a 0x2040e68d2b0696 0x14458e43159386) (w 0x17a46de867d0633 0x270c04086ab1b26 0xabc18a80f101d2 0x237218ec1cd1b56))) (q (q (w 0x34dc1c0835d1aaa 0x1ac4317836d078e 0xc7453583330dde 0xc5407787dd0356) (w 0xa7415c82af10e2 0x22cc04089b71b56 0x22dc53487bd0d9a 0x367c39c42b9839a)) (q (w 0xcec1288e57161a 0x18bc46b8eb9157e 0x224c18788a10d62 0x22dc0e688b30572) (w 0x2d7416f85108573 0x13c09842df8a6a 0x37c288430f8092 0x23468e87a70a92)))))) (q (q (q (q (q (w 0x10fc27084d5010e 0xe1c05940df8872 0x15342878fb48167 0x7dc3d3852f0736) (w 0x20241f183df1f4a 0x30e461341f796ba 0x2f1c2b382bc862b 0x21c215ec4cd062a)) (q (w 0xd0c14b431d8232 0x1a5434680ca863f 0x2204072839c864b 0x100c0e44327915e) (w 0x1246cc41c98592 0x842fc85fb0c96 0x3f411d81e3025a 0x1aac1748313144a))) (q (q (w 0x60c0e488b105f2 0x220442e82cb070e 0x1f7440480ef069e 0x4b633a88930a26) (w 0x2172197c00b10e2 0x16746f086e10796 0x37c404c8b751a3a 0x21c4005832f116e)) (q (w 0x37a197c893099a 0x2f1c29785291e52 0x22ba06fc099099a 0x73417e433194da) (w 0x2c077834f115e 0x7640f043378fba 0x8041178211051e 0xbac43841d98592)))) (q (q (q (w 0x3604141870683c3 0xac49042118546 0x734457402b805a 0xd0619d8ed08673) (w 0x19fa1a4c2e3115d 0x37a203fc07f048a 0x2b8c17b4351994e 0xd6e25f8d3086ab)) (q (w 0x3f721b4c80f1bc5 0x1b544878a1111a6 0xde635885db140a 0xdee31e81d10bd1) (w 0x22c21c0c57b19e5 0x22dc45c887101ea 0xc4c19c82ca81eb 0x27fa1c1c38705fa))) (q (q (w 0x3bc1c4c7dd02ae 0xe9619988090706 0xe9407e8caf0711 0xe221d2c00b1012) (w 0xe9442e800b18ea 0x38f400743899012 0x19c5dc8099069a 0x4cc1b8889301d2)) (q (w 0x1ef40c08c171f02 0x78c14089bf078e 0x26bc0e9835d0582 0x1f7445989051e06) (w 0x22c408382e5187e 0x8221d2c00b0232 0xb5c7578da700c2 0xe1c1e181930582))))) (q (q (q (q (w 0x4640ab820880c3 0x64e6ce8c1a82af 0x3e7a104c387062d 0x26fc3de820901fa) (w 0xb2c0ab81930fba 0x202408c800b00c2 0x62c3de4157870e 0x64e0c083c705c2)) (q (w 0x85a104c3871e0d 0x1ec10481e30672 0x46400580610596 0x3bc1c140619012) (w 0x1843de4119869e 0x47c08c87dd137e 0xe1c005819302ae 0x1861c483a510ba))) (q (q (w 0xc0a08cc387137d 0x7ba0abc3870596 0x64e043809903fe 0x1f220fdc1fb0621) (w 0x31a104c7e90642 0x3182006c00d0112 0x3ea063c59915d2 0x2eb45b084250a0e)) (q (w 0x3ee2ed83ef1986 0x9b61c2826d0759 0x316a16bcc750fc1 0x305c3e042e1835e) (w 0x3040f24303912e 0x64009801e8673 0x277426c8013803a 0x392416382c11606)))) (q (q (q (w 0x51c00940198cc2 0x762998a130312 0x1ab427f83b51809 0x158c04f414791b6) (w 0x27e29c85d70ba6 0x27c2cd85950025 0x214113409f8276 0x1c0c74e413b83fe)) (q (w 0xfa47204189930a 0xe0e6ac889883ff 0x113a1c4c0a10945 0x3a182c3051d5a) (w 0x2bf449143a58c2e 0xeae03381328753 0x150a0bcced902f1 0x3cac01443af8a82))) (q (q (w 0x9f4161873f0e8e 0x1f944b58367014e 0xeb21d8c1a70686 0x14c06780a30162) (w 0x139c26d83ac8767 0x3bbc36843b78766 0xee622d84550822 0x4bc15980771309)) (q (w 0x6341cf83a3026a 0x1cdc4c28b6e8777 0xdac1b380e901e2 0xeee0c683bb06c2) (w 0x18bc3268a1f0721 0xfbc4a68f370bb6 0x634529839e8723 0xa0c68d43bf8686))))))) (q (q (q (q (q (q (w 0x3542c682d08797 0x6340a6858713ca 0x35640783ef0212 0xfcc08a81f311dd) (w 0x35e16580d6822b 0xae015852b14ed 0x87469780e91ab9 0x63c19e811517d2)) (q (w 0x12e45e1402b8056 0x940828082879b 0x9609a82fd025e 0x75c4c5804906a9) (w 0x1c0c4f8840b0266 0x1cb401280e901e2 0x376c39c870d0e4a 0x2ecc012c27d06c2))) (q (q (w 0xd04125827a86ab 0x1c940eb8268879f 0xd9c5958ddb0496 0xb0c46383cf01e2) (w 0xe7c13e80290e7e 0xd0c0d38367033e 0xa2c1fc8ca48053 0xadc72a42698bb6)) (q (w 0xf3c0b2822e879f 0x2d141e681a882cb 0x8be798812e8353 0x6bc1e482a50789) (w 0xebc1948d30878b 0x2ae408b833c8653 0x1664616411785ca 0x80430243d78dce)))) (q (q (q (w 0xf86163866107b3 0x4a1f3c2b70f75 0x198437480cb1f46 0x21c04681c28197) (w 0xb1c4ee80ca8387 0x32e16086e90cc2 0x34221c4c2910711 0x2cbc1bb811b1b1a)) (q (w 0x73a08dc9070afa 0x2d147d4813301d2 0x63c19e8c45020e 0xeec1cf41cf85ca) (w 0x29c21ddc343031a 0x1016340867f053a 0xe7a205c5711809 0x3c0a1d0c3a11d86))) (q (q (w 0x17c18b440d97a2 0x2dac37a8a5280bf 0x376c1d044198726 0x1d437e87031db2) (w 0x4bc09a80ff020a 0xddc39b4075831e 0x4a0f5c1eb06e2 0x8ac73743a197b6)) (q (w 0x13244ef8b1d0d0a 0x34bc0d142bb8576 0x1c14670876a883f 0x4bc03680e90dfa) (w 0xb741e68f350266 0x10862ac8aa880db 0xf3416e8f8300d9 0x1b60c784211e6a))))) (q (q (q (q (w 0x7ac09883711ef5 0x1fa0f5c107188a 0x61c038407f8d06 0x186374806080e3) (w 0xb9474f418790e2 0xd7c1a184468857 0xa7c004436586ca 0x68e1b081a28013)) (q (w 0x22054c1cd0151 0x260d3819f06ce 0x26cc10e8d2f1f05 0x26d4218c18f05ba) (w 0x77a219c18f0102 0x77e370852d01fa 0xb945da8179183d 0x7fc3b54179834e))) (q (q (w 0x7fe07e89f10a62 0xfa420e89710a61 0x10be03e842e886b 0x22604280890f1d) (w 0x110600583830775 0x1104222c10310cd 0x40c42c44418706 0x11061c18441088f)) (q (w 0x22cc228c10310b9 0xaa220c44108a7 0x21ec42a887510ee 0x2c220886d10e2) (w 0x2cac16e83048883 0x219c31383cd060b 0x8541d684650a26 0x3df40d38103099a)))) (q (q (q (w 0x115637a8f7d08a2 0x1f544a780e50679 0x1154438885507aa 0x1bd410a83ad0016) (w 0x11062208535099a 0x1dc3818e071081 0x4bc09a810501fe 0x18bc11a44559db2)) (q (w 0x1bd41df800a88af 0x23d425c8304877f 0xc160d385710b6a 0xc1446483b10015) (w 0x15c447a85b516d2 0xbfc31381a7077e 0x622182c4410a26 0x62676c812f01fe))) (q (q (w 0xbfc31383bb0015 0x224c45b84410a26 0x1dc0c44305860a 0x6260978135020a) (w 0x378c0ff84b1025d 0xb743b58b8d00ee 0x63c4b38d2f079a 0x144c22082ff0c4e)) (q (w 0x21c443d886d098a 0x63c7d743b1860a 0xc1443883b10ae2 0x133437a8b98860b) (w 0x154461382de8763 0x14bc0128ab4877f 0x2fc1ea87e5033e 0x4bc09a834301fa)))))) (q (q (q (q (q (w 0x144407284f31db2 0x189c2da85b30aa2 0x2d7420b851305fe 0x2fe0c683df0a6a) (w 0xf542d983bf0fa9 0x1429a80bf031e 0xeb41ef83b10ae2 0x133437a82150016)) (q (w 0xd52002c441060a 0xd0c4b5839f0566 0x22dc4588871031a 0xc1420b800b000a) (w 0x144c22082ff0c4e 0x9f469781a2800b 0x25ac1b3839f14c6 0xe2c3ee40bf8686))) (q (q (w 0x69c7be80be842b 0x220419a81788567 0x11420bcc1a70ce2 0xace0058f7d0566) (w 0x6c0088017003d 0x5e4c689048023 0xa3c1528c630a2d 0x5c1dd88548037)) (q (w 0x129c7be8f8701fa 0x1429980c71686 0xe2e223886c860b 0xe2c182844510f5) (w 0xe743df43059efa 0x1ed21c5c12901f2 0x32bc60b87d50252 0x3df407e85330776)))) (q (q (q (w 0x2ecc1c587d88763 0xec44368343195e 0x1f9a1c5c0fd0a66 0x3bb465787c70252) (w 0x8ec1c5887b113a 0x12747c380fd060a 0x1429980c71686 0x3d3459340c78016)) (q (w 0x108416e81ff089e 0xf34212802712ce 0x21742628989031e 0x271a013c5130c4e) (w 0x1f0c01541298356 0x41c0af83030f7a 0x4a402083e9004e 0xce019841100b2))) (q (q (w 0xb5c3ee87e30055 0x1f4a02cc02718ea 0x162094c85d07aa 0xfa420880410066) (w 0x108407484ae8067 0x2c9c16e83cd0266 0x217402cc47b031e 0xc1607e85130c4e)) (q (w 0x271a1c5c38300b1 0x32721d8c05b00aa 0x4841d680f701c2 0x1ef40d583b10772) (w 0xc141b9838b02be 0x6c019853101fa 0xe2c3ee40e1818e 0x3f4070812918ea))))) (q (q (q (q (w 0x31c00d80330a62 0xb7421081a88067 0xcf40c781d301d2 0x2164070c2e5020e) (w 0x6a644988971132 0x34bc68f40338066 0x11ec07482dd043a 0x41c08a833d031e)) (q (w 0x22741d8c8670717 0xcc46688b71192 0x2e3403b81fe8067 0x63c02c82dd12ce) (w 0x189c42e81ff898a 0x7fa1dcc4870a26 0x14c21dfc4870706 0x1284372441196fa))) (q (q (w 0x15622d80550766 0x31341d9c5f50651 0xd4c65e84370d46 0x104402a812101a6) (w 0xdc43de82b70356 0x57c5a2847b06ba 0x22c43ee8107188a 0xb9424383bf1166)) (q (w 0x31c01983b918ea 0x22dc1d888c88067 0x2272019c033119a 0x1f4a019c0330352) (w 0x3f40ef8345195e 0xcc7c385330dd6 0x2240b24033818e 0x1f7460b87bd0c2e)))) (q (q (q (w 0x189c1658059195e 0x3f4008851305fe 0xe1c743801b1fc2 0x6e063803302ae) (w 0xadc044809d1bdd 0xbfc31381fe80ab 0x6c24385130066 0x1f7402a87bc82cb)) (q (w 0x6c0b28caf182e 0xc4c08e823b01fa 0xcc06383870596 0x4cc69782948037) (w 0x63c07482dd043a 0x189c00d88b7164e 0xc4c07e851305fe 0xcc06383870596))) (q (q (w 0x1fcc60488948037 0x63c16e83cd0842 0x6c44e8893112e 0x8428982ff0c4e) (w 0xe1c16583130476 0x4740488033018e 0xe1c16581570626 0x6e00580c70066)) (q (w 0xaf4090892f0759 0xce00884cd0a6a 0x4a416b87e301c1 0x105c05c80fd183a) (w 0x1429a8c550066 0x15600d8adf005e 0x21743ee834f064d 0x315456f803300aa)))))))) (q (q (q (q (q (w 0xbc00280b90a6a 0x1f7a019c01b082e 0x10841e687f31812 0xf5455a818f05ba) (w 0x144c17f86270a52 0x2e4046812d0042 0xc540178005082e 0x133456f80330476)) (q (w 0x6e005801b0a6a 0x863f2835d1669 0x73a019c01b10aa 0xce019801b0bde) (w 0x3df4019845110e1 0x109403780268067 0x1314182853107d2 0x6c56d886710b2))) (q (q (w 0x14c407e8016804f 0x9a00bc66b0812 0x9e00d85ef039e 0x1566988cbd1245) (w 0xe54048c0e501b5 0x1acc1d689cb00ca 0x12dc25f80550a7a 0x191c336804b13fe)) (q (w 0x1ef41ae81ab0dca 0x31141bb8371168a 0x22dc1c985ef02be 0x31d43ee82e51166) (w 0x5c56d88930022 0x24403240178036 0x2d143de83950356 0x22cc0af8c4506ee)))) (q (q (q (w 0x5c42e404b85ca 0x54200bc033004e 0x9e28986270776 0xba4720855708ad) (w 0x30fc09889bd0186 0xd143e980c501de 0x189c42c80270dd6 0x3f456d851310ce)) (q (w 0x14cc5a183e91f0e 0x542013c0170036 0x9c00b801b18b2 0x24637586e08067) (w 0x9c482835d0066 0x5e00b8f8701fa 0x6a013cde30845 0xf340ff40218042))) (q (q (w 0x2b6c010886d031e 0x144c17f86270036 0xd9c20f4021802e 0x1f9413e8b2b0067) (w 0x21ec44e819d034e 0x189c00d8adb0042 0x8600b851305fe 0x224c062c3bb10e1)) (q (w 0x6c56d8021116e 0x144c00b82ff0c4e 0x8600b801b0436 0x22543ec80f90739) (w 0x1b92063c3430776 0x6b41ae829d001a 0x1f1c1cf83a3013a 0x22743f38eed031a))))) (q (q (q (q (w 0x2b6c7668343018e 0x144c17f86270402 0x8ec10d815101fa 0x5c01085331f0e) (w 0x21d2006c00b0036 0x215443688770716 0xacc43840178566 0x24bc1cd4017802e)) (q (w 0x14d418a82bd124e 0x1f4a00dc011099a 0x3daa010c7d506b2 0xe7c1ae86c7189a) (w 0x2762ae834f032a 0x3ac65e8acf06a5 0x21d4172888101e6 0x157404e885510ee))) (q (q (w 0x21c2010c021069e 0x86010885d042a 0x14a407e83e90036 0x5e00b853515be) (w 0x19d43668c8910bd 0x3f44e08de2813b 0xfa421a8531171a 0x1d1c3cc809d018f)) (q (w 0x87416e8d2f0ed6 0x189c4308859031e 0xe2a04ec00d0a26 0xfa4070c1cf1f16) (w 0x19c41bb811681d7 0x225c44c818f188a 0x14c407e849281e7 0x1ba404e80f301d6)))) (q (q (q (w 0x440068b4d04ae 0xd744828128813b 0x14a407e801b0dc2 0x18404e853515be) (w 0x5e00680170dd2 0x342c1b0836b0065 0x216442a8343032a 0x144c0e780338c4e)) (q (w 0x2b6c00680cb0bde 0x217408180f4813b 0x19d4366809d1166 0x5e00680170bde) (w 0x2a04eca7d135d 0x9f40d14017802e 0xd0c1b383a3073e 0xbfc3138d2f01d7))) (w 0xf58a26 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,2474716443648698470507902916509702),(2,77077876473539064499798056),(3,80273342496821),(4,277330608913205168455922655273),(5,52),(6,1148549861274738728),(7,8560081975006121230376),(8,163),(9,14631420108),(11,9408848405968622895144),(12,77380661380308377942892584),(13,1148536115969974429),(14,1153054010859249824),(15,9798992004),(16,42373807874517273400214798191489884182),(18,9683596933707079088827605182379269480097612300304),(19,1787969188938678290),(20,33853834109366536730222632),(21,34156065577780993442897973),(23,15101255881),(24,64986515060305552884154408),(25,60453375350164227470311477),(26,4685936907269448351788),(27,1148535560240545856),(29,17047003262),(30,436896997912944672),(31,1148541614736023735),(33,67076719624269),(34,477417298186207261),(37,20463309011744717549179910944128975896157241049128),(41,7674638256168252833927),(42,17614218278324869805353414358240444444),(43,1013416031312281672),(44,4169441595550073266198),(46,13825794191),(47,77077544396111991228784790),(48,9408924968261799911520),(50,7564011834922329342097),(53,262464748901864310168371920935),(54,508965038519132201),(56,7114334295),(57,8523620411),(58,3911146628527964889108),(60,982955222269371850474635305001),(63,2555863417153749595076360365481992),(66,79723788034088),(67,110510113611816),(68,1080944184649654312),(69,69826102698049),(70,110510113595432),(71,110510650499112),(72,1148541614937350334),(73,4685950428514630492204),(74,4219251289307927616788253274832937),(75,508966138433626185),(76,132506789158952),(77,7248248883),(78,1787959292192931844),(79,1153061707440529568),(82,50581897388052),(83,53332421345312),(84,30528587021051370249035817),(85,118760409899029),(86,1148541615004549206),(87,131948912115776),(89,77380661164109204261437480),(91,1787958191271895048),(92,131954348261448),(94,3911146640624270803017),(95,60453006073009180189827104),(96,47832715681845),(97,59377654865940),(98,67706929957108576703553589),(99,119994078919434729454739488),(100,62871743399174749788635270),(101,9408924972110090608680),(106,4649083966363760402497),(107,631421963886624946462603321384),(108,1787969187797532693),(109,40135865565191),(110,2271892349425053977842513034215432),(111,5172611203737927371642560857243688),(112,3578997151559049453608),(113,17614238570641620622530166194289393670),(115,9482639881464035418294),(117,32040113230451680999809056),(118,58280626544712),(121,69520613762359411331211308),(122,64986514749506596228210720),(125,38085295852459622738239542),(133,8523265061247782141992),(136,12818243634),(137,9408924968811891384480),(138,56629748228103),(140,633902378027315074980700725393),(141,252569087675405492675294855172),(145,283147000636035615395183354857407562973224),(148,1008906382558543925),(155,981903479848280197),(156,72846082373759442292351016),(157,55617340003327623834951720),(158,14362787863),(159,123708817088660),(160,5839069201),(161,8117288054693976645693),(162,56631627382825),(163,2150190462048136699010206199619625),(164,1837538474069844044),(166,6308945990),(167,1148550411231813822),(168,1040455223410688064),(169,14647043586437387796485),(170,8187912261),(171,9408807857626910089256),(172,69825900978223),(173,8892253987565024190600),(174,1787958191271862276),(175,4899397649),(176,66498004403236016451911820),(179,77077544251975361669415054),(185,1842020079907446816),(186,1013431975439212689),(187,62128917159996),(188,32040334685951758971609108),(189,490921499461754888),(190,32039854985043498058162197),(194,123155772473377),(195,9408924968261799116864),(196,34156065442655411093372948),(200,391853303446970375),(201,8892235973168259457064),(203,1035951624051941510),(204,67626139557933),(205,572024226576769071),(207,53330676514864),(208,69825901289551),(210,64985740206965421769293864),(217,13429734139950069620777),(219,328800158810701831),(220,2150175605558518084890146145402897),(221,1764750396223819852622602906550290),(222,1148550411701723343),(223,490925348289355796),(224,454914693212176404),(225,8523301065852458090536),(228,571993588077110152815224881192),(229,596752993362621062023832731781),(231,459420491997159464),(233,29140413759493),(234,8560118009300698333224),(235,10773348923201055662084),(236,571989053793553297518934163496),(237,391851654716334102),(238,3210017225841173512199),(240,8265006105976168513589),(242,32039744282051160918368297),(245,32038563600350753438367748),(247,72846340790326953545629736),(250,1080973871396167761),(251,67707815860243510335037536),(252,855784545655677075),(253,855785096552505384),(254,127005338427432),(256,127005875298344),(257,69822545502228),(258,32039854985043496782700550),(259,7379517337948624699409),(260,9371648630159615533109),(261,12416630825),(262,292768064330965033),(263,1013428677172691077),(264,508962286787223593),(265,77378373727311666691154065),(269,1148544911525994536),(270,53331616145440),(271,15052993564246603268100),(272,4685981933919269093382),(273,131951932645510),(274,596757225156356001691671478429),(275,6789194543930004275240),(276,8560118009300832780328),(277,131957033336873),(278,32038932580274271418507268),(279,855785096551333908),(280,486444289455726633),(281,152464114416255167625737540604492534398980),(282,2292174758727433505137023648940041),(284,69822255308792517060386856),(285,1080982120351064196),(288,1769972931565568044),(289,18777495603679026853215480240188727300),(290,38085258954455229361668140),(292,1144046262183510084),(293,33853944789819433645621292),(294,1144032511308595272),(295,557138609800210980628679016501),(296,508962286787174420),(297,8301998709599944491061),(298,33854018585810625662386222),(302,33853944789827131569438764),(304,633902377990565719615758114961),(305,4685981962510329921594),(306,3911164637428916232214),(308,54172004111704972054859685249203634208),(309,69826236555293),(310,77380661375804778315612350),(311,4685950432911267635241),(312,972836899918356521),(315,53332622925856),(317,59377990410260),(323,69823350931503),(324,1144046254264082485),(325,56631627087879),(326,69826572460105),(327,106114751766568),(328,97318390079528),(329,7084252347972301692956),(330,32039854985043498124853257),(331,972833048876195881),(332,16040190086),(333,62129185456164),(336,16949137695868661122944792735388860420),(338,106114751782952),(342,900789752046477365),(344,463925193283657781),(346,6174449693),(347,106114751537192),(348,594278923388808862250136150057),(349,72544072473421857075568657),(351,10323037383828906981529018060424702212134383353872),(352,132504104607784),(354,8523224524999086497832),(355,132506789404712),(356,128108608430120),(357,106115288719400),(358,132503030603816),(359,131957033582633),(360,2555860942179922658159066190561298),(361,9408924972110560370878),(363,1035913683047735349),(364,3763572688033050697768),(365,571986292754423816),(366,6510305312),(367,66498853084087589239234692),(368,633893309312767016789217656989),(369,972839648697425961),(373,69825834000437),(374,6174498869),(375,218257957249033),(384,572019281996021846),(385,1035937875122503702),(387,508942496181952557),(388,8892235975917911023656),(389,262473816398909235748652859396),(390,1013428126544085056),(391,4764893191),(394,972890782699856005),(396,360328105115836423),(398,9408924972110693793856),(399,972833049211740201),(400,40135731421201),(401,572019282465882218),(402,9408924965513020973233),(404,2292184664061431755589334157639708),(406,11953940559863398596612),(407,42373686160250493913069072633379160104),(408,8264650304560357089321),(411,123155772080169),(412,3911101596929872011305),(414,6510010388),(416,3959857172),(418,9445746397715736567965),(419,574474001738252496559116836999),(420,8265114184670241005609),(421,454903698095767557),(424,166076572553016702877727030495962550616108),(425,2150190451166623618250239922814980),(426,10323037393353323524741359532081988483238980812832),(429,2292174757518618429041630098563100),(434,3911002512240511721513),(435,35737685041184),(436,1787985682753986569),(438,549501282114150408),(441,131956228079773),(444,314468810313190569727163318316),(445,55531914305581),(448,572013784035155975),(449,131954817982561),(450,9445881510652964102334),(452,62568294459168825069862952),(453,3911173667719257448501),(455,3557064733),(456,279806489213199920380519096378),(458,262474118076930293647676858374),(460,1013430327178879111),(461,8043748802220925706402),(462,972858890956611644),(464,8523409191831235911884),(466,594280739471100727417835159592),(468,17614360275004878909845537481636020256),(469,9194176534),(471,53882311630898),(473,153825244208539190062234402671772179947548),(474,29140413915141),(475,4868335443787030466444542472159367),(477,508965036908617781),(478,4169455102501000265774),(482,633893309312767021186458820648),(485,274854727395639739822861770758),(486,62128917176352),(487,58337681405931762861875240),(490,6509994013),(491,1148550411634614487),(492,1071984270166646824),(496,1148550411634270248),(499,7896075755588321345552),(512,10804977684),(514,48362382970945264964976748),(515,32040223973969267557703684),(517,552153297376305179599493996548),(518,67103352950382310147399721),(519,963883583378350214),(521,3911038542137377759236),(522,1035945575865442438),(524,631421963849862024214960578601),(525,270245117720600596),(527,32040113216932634505347104),(528,62128917159968),(532,97311678341158),(533,30240126902313),(534,40134926114836),(535,277320633504121257558177628169),(536,477434891714502660),(537,477434891714601001),(538,8191322687182046027808),(539,67073766473773),(542,572019282197389341),(551,1837526928123871308),(553,123157516910657),(554,32039227737185550648737812),(558,14647106647829904506884),(564,77380661330763833635692744),(573,40135731363845),(580,62126769479697),(589,55530505183240),(594,968386633316671635),(596,72543740522156606535164061),(609,9408924968811823866001),(614,140202162643145),(622,216057591799814),(633,544758906843896893748045586566),(634,262470492037476325643882905604),(643,56630687965263),(707,745559),(721,7121271975400181121186),(728,40135865663495),(750,224307217989731),(787,7181353014),(788,283753167957860360),(792,8523620432),(796,8032148673972105493696688813457449),(824,30240126795781),(844,869299743725289634),(861,4021845122763840700453),(862,67625804152854),(863,67626206666772),(891,213856219611140),(892,572024229798355023),(894,218254266122244),(897,222652312633348),(898,224851335888900),(899,454892702644117542),(914,3252517),(921,968375087236694163),(923,1783483730447679532),(924,1819512527466643500),(925,1842030525603495980),(928,2271751207637107473949635981131780),(931,1769972933713313868),(932,8892402629996791210129),(933,1787980734951661572),(939,3252549),(940,3318085),(944,3252551),(945,3318087),(947,1824016129241759820),(949,1783483732595425356),(950,218259904036963),(951,3318097),(952,3318109),(962,963856087936049173),(981,56629546967087),(987,7121303500047816253494),(1010,53330676531253),(1013,3911173669917072728105),(1015,1787970838340345860),(1023,56627600588807),(1025,77077913344508114605703313),(1031,56630687899667),(1034,56628540219439),(1035,9194176532),(1039,495452590436966473),(1056,262461424171356899302904479748),(1074,6375858196),(1088,32989040254996),(1090,69823350931488),(1123,53331481591825),(1129,56631426015279),(1131,62129185398829),(1134,8523595838),(1141,6510272582),(1144,463922444504735766),(1145,8523620407),(1148,69826572509246),(1149,66498963579883003948712076),(1153,51682885394454),(1154,34088551882774),(1155,47832917008437),(1156,8523579452),(1157,47834259308599),(1159,60480052568134),(1161,1153061708514517182),(1168,30240126828564),(1169,32039854985043497118449708),(1173,279806489139381418888288976900),(1187,8855509139098915356855),(1188,1459208065542299657),(1191,972890232944042132),(1192,69823350833184),(1193,47832446959624),(1194,32989040255012),(1199,8486511133004046704681),(1200,72846082535910472508784797),(1201,131953610039350),(1202,1080981565628784726),(1203,508960090381426720),(1205,35737685065760),(1212,131954817998920),(1213,53329065590801),(1214,40136872591401),(1218,3911002512239773278212),(1223,8523296573793340145704),(1224,59380406452284),(1228,69825297104947),(1235,238713322789208069),(1239,30240126844950),(1240,67077793497165),(1241,40134926139414),(1243,454903698095988777),(1244,62870636653085369849487502),(1246,50581561843732),(1249,454903698095939622),(1253,67077793030189),(1254,105563585749045),(1263,40135395975206),(1266,495452589698629654),(1267,633902376256405123706014400657),(1268,62127306489873),(1269,572024230469492830),(1272,26642407428),(1274,3959857188),(1276,972895730301067411),(1277,1148541614467588279),(1279,869298643609600157),(1281,30225839030262361019695108),(1282,38387490413869084560539692),(1284,8523538487),(1285,633883637574137181230851162269),(1288,8523726942),(1291,67077793423420),(1292,1751958533525987372),(1293,12818833502),(1295,59379735519302),(1297,633883637721715641268445642897),(1301,8523538494),(1302,8855401035659521876039),(1303,1148544911861473446),(1308,1040449723772100743),(1309,53330005270545),(1314,508966136420106257),(1316,56631627399206),(1318,6494006103054195196039),(1320,8523726910),(1333,454896551270432809),(1334,508962287257034793),(1338,59380406648868),(1340,262474420308376188456381071364),(1342,218256749289476),(1343,15053052129185513554001),(1347,508942496047636512),(1352,1153045213155139729),(1354,1085487370991116421),(1357,6308945939),(1358,972885277892935702),(1365,8523595835),(1367,7584178256),(1368,1085491218744877213),(1370,7932996253789706584092),(1371,9371914363979785339006),(1372,4161200178),(1373,62129185767492),(1374,876604),(1375,69826572492860),(1377,594278925824170941534547869856),(1378,572013232131653685),(1379,66498889973052344076763197),(1380,66498889973067737440952468),(1381,876636),(1384,69827176046639),(1388,277330608654923736974124187664),(1389,127008492937417),(1390,2804229396311583113222),(1391,122060220735638),(1392,7181475876),(1397,463918595878494230),(1402,110621398517234025747955790),(1404,59380540940324),(1405,463924644064911433),(1406,463924644199129120),(1414,55531578957860),(1415,8523702366),(1420,56631627014151),(1422,43985364631593),(1429,4362559520),(1436,127008023060630),(1439,314470623664994976676645617668),(1441,123709958054086),(1442,3691397158),(1443,8301958159064376705157),(1446,9408924967160811716770),(1448,1148550411634417830),(1457,56631627382820),(1466,8892375597402568597640),(1468,52231030439944),(1469,62129185620016),(1473,47831507435527),(1474,9408924972108614082722),(1475,53332622778385),(1479,77380144655277889709908113),(1491,8560262142083442728969),(1494,55531914502217),(1497,62126769537041),(1498,463906499438460975),(1500,2150190451166623604740542028726276),(1504,454914143926263849),(1509,6174695484),(1510,67077457584181),(1515,69826572509278),(1517,1040455223477985487),(1519,508962287794004021),(1522,69521536635570077278847113),(1524,508960090515644448),(1525,119687567256963715040878663),(1527,8486475169636828758150),(1528,8523358261),(1529,508963389319012425),(1530,43985364615209),(1531,29139004432392),(1534,7248240693),(1538,262471701406067351385574809604),(1539,633883637721724649017456173201),(1540,62129320009796),(1547,4899127313),(1552,9445881516150320775343),(1557,132506654990537),(1565,8523620444),(1566,30240126771220),(1567,3557179421),(1570,4161200181),(1571,1040450275608289415),(1573,77077544396099341609861184),(1576,8523276341),(1578,122060287959175),(1579,9372026980913873797318),(1585,140200686117036),(1588,9445746397715199426717),(1594,3691421725),(1598,62871706577752443885592712),(1599,72845344589573134576918664),(1604,110621361578704934185582662),(1606,77380144799411771899355281),(1610,262474118076966323544475885574),(1611,986374640124461203),(1616,8523726871),(1618,88859848212345678522023942),(1619,549501282114150470),(1620,5839003668),(1623,3557007382),(1626,69825498357789),(1627,67076383744045),(1630,50581092057133),(1632,12886450351),(1633,3800470679781305139209),(1635,15089900570890291265540),(1643,122601385639958),(1644,8523472967),(1645,69826371084375),(1646,53329065574417),(1650,69824156344390),(1651,32039855021076143770533906),(1653,633902376145341804362129260566),(1654,69826371133527),(1655,8523726935),(1657,56631157776391),(1662,314468810017979606455237853228),(1664,5839003656),(1668,30829305680793252013326340),(1669,53330676531260),(1670,69825498456117),(1675,21762140573662811898560516),(1676,3689740663647176556573),(1684,999917878961954963),(1685,454892702778335252),(1686,572013783632502857),(1687,53331481927712),(1688,32040076413534073967443996),(1690,139644151234580),(1691,572024230469533775),(1692,3984951620871116988437),(1700,8523538514),(1703,39035414544391),(1704,34156250045217882449068076),(1709,454892702644117512),(1715,224855966539780),(1721,463918594066391081),(1722,70125999545369695016329352),(1741,8523595823),(1743,1002769818758124531896023425045),(1747,869295895434592406),(1749,40135395975204),(1754,876612),(1755,631422266376334270451305169053),(1756,508963389520125993),(1757,8523710524),(1758,252556090025577527100190015492),(1759,62129655373895),(1760,7181492262),(1762,495452590168531017),(1769,2150190451166623618253540068524053),(1770,9408663730892821413952),(1773,1783483730917580844),(1776,1153061707239137463),(1777,218257957208073),(1779,8523210791),(1781,8117540284860613075076),(1784,1157565304919687264),(1785,887264655956156457),(1791,5838905373),(1793,59379802447925),(1797,123709756727446),(1798,1044962121640239311),(1799,9445881440274957778999),(1801,3557064723),(1802,62129185521700),(1807,118478530806414892184436742),(1816,572024230469156911),(1818,14905541230839514800181),(1824,51132458672198),(1825,118761685434439),(1828,1148550411634614491),(1832,118478493705750165850341382),(1833,47832447057940),(1835,572024230469533743),(1836,35737819324452),(1842,391853303446970388),(1843,140200551833772),(1848,17614319690375608294463702585332269060),(1854,6376087612),(1860,963883583378350223),(1861,486447590205202473),(1869,22542136033287),(1871,29140413947945),(1872,3431418694817707868166),(1873,40134322061329),(1874,40136536653841),(1882,3579091728801565245449),(1884,69826572492892),(1885,252555787978608090124245843972),(1887,252558810625198520023753211908),(1888,40134926139412),(1891,8117414157133615865989),(1892,62127776047141),(1893,32040002599529584161005572),(1898,3763527634444456624148),(1899,68010194893611054184792209),(1903,10804707336),(1904,360328106927726613),(1909,8523489359),(1910,40136536670225),(1920,2150187976797813011479619313131526),(1921,463901001746030614),(1923,968378385771577479),(1928,47833655287849),(1933,819740899927310389),(1934,56631359103049),(1936,85772041625732),(1937,9408924968812025708745),(1942,152464114740862864150737404476458675732496),(1943,7674566190327676338225),(1946,29139809861637),(1947,508963389520404559),(1955,69826371108911),(1957,9445881440274957803575),(1959,224853684822022),(1965,463918595274473513),(1966,178676478173188),(1967,8560262142083443753095),(1980,1148550411634352311),(1982,1572971),(1984,3691249684),(1987,140202833797270),(1989,7181492294),(1990,32039854985043496782790664),(1992,12886081569),(1998,69827176570927),(1999,2751643665),(2001,1148545463832207567),(2003,279807394320928447888084844550),(2004,2147663877),(2022,51133398310982),(2023,32947139726638968994381852),(2025,1787969186388131844),(2026,40134791921671),(2028,463924642991120452),(2031,8191322686632289968160)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2516781 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cac2ed88c70751 0x3d444b8895004a 0xe7c13e8367014e 0x189c0c683430746) (w 0x9600b851305fe 0x2ff207ac6e91bc1 0xf0a07cc23704ba 0x2d341c382cb06ae)) (q (w 0x1f7c081c2c10dd2 0x1b340638c8910e6 0x1dac1ea800d0cea 0x189c10e87470f32) (w 0xb74697851305fe 0x1f82063c011031e 0x45e00888750206 0x31c43681030fb1))) (q (q (w 0x3401283d5022e 0x4ca012c011002e 0x3c40748985085e 0xe7c13e845506ce) (w 0x31e0c6834312d6 0x224c030810390e2 0x189c0068675004a 0x96289801705fe)) (q (w 0x45e2598a9d0b6d 0x1f72090c6e90165 0x48408b8871008a 0x2a5419281b5030a) (w 0xf8c046844309de 0x34a407e80070036 0x14d456f8c550a52 0x189c00680250132)))) (q (q (q (w 0xf84289801705fe 0x1e0058017001a 0xbc1eb86e708d1 0x1e00680070a66) (w 0x219c4308db910bd 0x5e0368006801b 0x2ee43c981b305d9 0x8640808a7d102a)) (q (w 0x22740f68f030102 0x10ac1da80171192 0x1c1c1800d05ca 0x10ac1da81ea801b) (w 0x22cc42e808105ca 0x1c00680259126 0x4a420682d6801b 0x3429a85290036))) (q (q (w 0x1b4433400d800e 0x3456d80070706 0x2b6c1c18016808b 0xd941064017801a) (w 0x22741da84308203 0xe0c02282e5002e 0x94003800d15b6 0x36003800d15b6)) (q (w 0x144c17f862700d9 0x227200bc007001a 0x189c00380170866 0x5e289800d05fe) (w 0x6c1ea806d0fcd 0x1c00b85350a52 0x144c00682ff0c4e 0x1c20c88b6802f))))) (q (q (q (q (w 0x36e44574025802e 0x5c00388b71162 0x4141858a02808b 0x3b0479a813301d2) (w 0xe1c02f41178102 0x5c006802510e2 0xdcc0a14025808a 0x8ac4578fa314da)) (q (w 0x62c07787bd0fba 0x8ec09981310302 0x204022802501fa 0x1c45b800d1126) (w 0xdcc2544025802e 0x5c01284cd066e 0x10ca006c007001a 0x21b200bc0071efa))) (q (q (w 0x5c44c88590202 0x3e2c4624017800e 0x63c2198fdf086a 0x31143134025800e) (w 0x94169835d0866 0x1ee2012c0070a26 0x1f641ab8c071476 0x2d34123802510b2)) (q (w 0xf5410580170dd2 0x5e008800d000e 0x2414430890f10bd 0x1b74370864706ba) (w 0xfa400d80210dd2 0x2b6c56f852901fa 0x5e00680170a6a 0x144c17f86270865)))) (q (q (q (w 0x1bf2010c017000e 0x3c407489f11d36 0x342c03a82ab1bb6 0x961a181a7033e) (w 0xbfc313802110da 0x3d400380170a26 0x1f52010c017001a 0x1161ea87df063e)) (q (w 0x14d4294801b01ea 0x3400380170042 0x63479a8412802f 0x21c41a188b30043) (w 0x3400b800700c2 0x18418f887080bf 0x17c4498535115e 0x2c003800d002e))) (q (q (w 0x1bac14987e6801b 0x14442eb856b0dce 0x60407280ef0966 0xf440998131163a) (w 0x14cc003897d0102 0x2d0c1f48f8701fa 0xd1200bc00b001a 0x30fc43687d90dd6)) (q (w 0x2c17288990202 0xbc003801710b2 0x225202fc00d0a66 0x5c2998007063e) (w 0x21b4005800d005e 0xbc02f801713f6 0x2fa44334007801a 0xcc42e400d831e)))))) (q (q (q (q (q (w 0x63405f8452802f 0x3f5427a4033882e 0x19c416e821d025e 0x21c40c78107168a) (w 0x5c1728f7d0066 0x4c23285990a26 0x105c003859f0b3a 0x15c4006885c802f)) (q (w 0x342006c0070b32 0xadc05181ab0756 0x16d43e384b3020e 0x4c0c78b8717d2) (w 0x3400b859f0b3a 0x73a019c0070ae2 0x30fc01987e30716 0x185a019c00d05ca))) (q (q (w 0x714025800f0bde 0x24840428333069a 0x105c07282231102 0x2ae41b88c3f0fba) (w 0xadc1728b4503c6 0x3e0838c170f7a 0xa6c12186b3057d 0x22bc19988d7142e)) (q (w 0x1ef40d5800f00ca 0x11ec60b837706e2 0x22dc3ee81071572 0xb9461f80331166) (w 0x16740098599001a 0x5c1c980070b3e 0xb740338f8c801b 0x4a40c7815b043a)))) (q (q (q (w 0x189c42e82070f66 0x11942cc85710a26 0x1c2cf859d0026 0x3e00b800d082e) (w 0xce003859900c1 0x4cc2da841d01c1 0xcc025c107031e 0x15c400b800d001e)) (q (w 0x3ac43d400d800e 0x11942b8818f17d2 0x189c2cf859d0026 0x1c289800d05fe) (w 0x23ec02e8732801f 0xadc05181ab019a 0x2e1c2da87c70966 0x2fa43f383730446))) (q (q (w 0x167c2ce80130ae2 0x63c0ab82cb000e 0x3e00683d5001e 0x5e28885230625) (w 0x5a02ec23b0625 0x8ba00bc3730446 0x1f7402fc0ef0306 0xe1c02e83e5002e)) (q (w 0xeec43882cb02ae 0x4c2cc800f116e 0x189c003859f0b3a 0x3e289800d05fe) (w 0x4cc074810501c5 0x378a00bc18f026a 0x1dac00b807702ba 0x11940c7821d05ba))))) (q (q (q (q (w 0x167c2ce85710026 0x3417f8627000e 0x1c2cc81030a26 0x144c00682ff0c4e) (w 0x5a02ec00f0cea 0x874074876b1bc6 0xcc0c08277045e 0xb2c1c382c10242)) (q (w 0xbfc313800f00ba 0x11942b88513001a 0x1c2cf859d0026 0x37cc460400d8016) (w 0x41c313400f8666 0x3428989b30866 0x22ba019c18f0016 0x4cc79a80e90616))) (q (q (w 0x3404088b31d82 0x17600385990066 0x3c1c0f184291499 0x4c4083885d070e) (w 0x28c04080e50446 0x16642cf859d0026 0x194199833080eb 0x1ef403088b700ea)) (q (w 0x60c0c588710fba 0x4c02e8181031a 0xcc006859f0b3a 0x3600580070b32) (w 0x1cec39e8a7f0585 0xe8c1cf836b1432 0xd0c59583670372 0xb8c44a403385ba)))) (q (q (q (w 0x138c00d843a80bb 0xcc2da4061811e 0x167400984650ae2 0x3444c80070b3e) (w 0x12019c00d10da 0x19c59c84430132 0x394097813501fa 0x16d42a884b30a22)) (q (w 0x14d42cc85710b66 0x167c2ce801307be 0x13cc7904065800e 0xd1c04684771bd6) (w 0x100c59c843f0872 0x1d600883df0a6a 0x92019c0650065 0x196006886d1132))) (q (q (w 0x3f4297801b0089 0x154428880e5025e 0xf7c29a85710b66 0x1674009803300ca) (w 0x322019c0070b3e 0x6ac051806700a6 0xf5416e87d9002e 0x2e40fa83cd056e)) (q (w 0xcc2cf859d0026 0x16d4259800d1132 0x9a2022c0070ae2 0x1dac079872f0ec2) (w 0x176c57e837b0ece 0x32c44b82dd112a 0x4c2328513008a 0x1c019859f0b3a))))))) (q (q (q (q (q (q (w 0x243a022c00d1132 0x2ad43ef89cb1aa2 0xf542a986bf0682 0xfa400d80990172) (w 0x3f4033852f0886 0x1444072812f026a 0x16cc2da85510966 0xcc00684650ae2)) (q (w 0x4c02283df0a6a 0x116003859f0b3a 0x114019806d0171 0x3a82032c00d1132) (w 0x1b7a05cc1450516 0x2e1434e864118c6 0x384c05c88970cc2 0x1ba444a81cd0382))) (q (q (w 0x16cc2da84b300ca 0x167c2ce80130ae2 0x1140198007001a 0x3cb43ef40338022) (w 0xf542a987e3156a 0x110c00d82cf0cea 0x3f40338b390a5e 0x394097813519ba)) (q (w 0x16d42a884b30a22 0x3423285710b66 0xcc1ef8535008a 0x1c2cf859d0026) (w 0x1d2019c18f0016 0x3e0442e40458592 0x253c09b82df01ca 0x224c1ef85350ade)))) (q (q (q (w 0x167c2ce8013001a 0x19600385990066 0x1f7419780ef102d 0x114002839300ca) (w 0x14d42cf859d0026 0x166400680331126 0x2fdc3de4005800e 0x6c033808f0fba)) (q (w 0x14d404c80df16ea 0x166400680331126 0x1c2cf859d0026 0x61c45b4005800a) (w 0x22bc14b82e30686 0xcc00688930a6a 0x1ef200dc0070b32 0x60c0c587dd00c2))) (q (q (w 0x6c00283df0a6a 0x224c2cf859d0026 0x1c2cc800d0066 0x3d1c49140058016) (w 0x139c0094007940a 0xd3420d400d89b6 0xfb41f982048037 0x11601683dc8067)) (q (w 0xbea030cf4f025d 0x1961ee804501e2 0x1860838061089d 0x1d6399820117c9) (w 0x258205cc01101ad 0x7205fc0110596 0x8042d140c9835e 0x1a62065c0110596))))) (q (q (q (q (w 0x3460088a0b051e 0x23ea06bc6ed0039 0x28e40184015802a 0x159c00940318452) (w 0xd3439b40df8ade 0xffc0e540e18676 0xc5404683e308b6 0x22408e807481d7)) (q (w 0x444ff40758a66 0x3ce0088a0a8113 0x279a07ac0111445 0x445c241018022) (w 0x486008839a8207 0x36da094c0110d31 0x44109412d8022 0x51600882248287))) (q (q (w 0x48a0abc0110789 0x4417041238022 0x57600881c882b7 0x6920b2c01103b1) (w 0xa643a440118022 0x9cc13a8053019a 0x6c407a83c90252 0x89a066c6ed09e2)) (q (w 0x56410c40f5856e 0x3440ab412983d2 0x15a400940d1835e 0xf440478d7482af) (w 0xba40228026811f 0x1dac3ab8c3f071e 0x163c03c41598abe 0x6166a783fa80f3)))) (q (q (q (w 0x19fc343827f057d 0x70c0b24187982e 0x2e9c09841958596 0x1374728419d8a42) (w 0x2041f88dbc8347 0xb2c1008228834b 0x6ae2b58f228353 0x59a0dac20116a1)) (q (w 0x27a0b3c2a503fa 0x14c05a409f8dd6 0x99c029c0a11372 0x2d60b481611982) (w 0x21e0468087003d 0x58653a82f50d95 0x10520b4c2830bf5 0x22e20dcc4391ebe))) (q (q (w 0x14419641c398a2 0x1cdc1ca809c8393 0x72e0e781c2813b 0xe0c479802b11a9) (w 0xae0e581c3082e 0x1f9c0a181f50c61 0x219c1658cb50dde 0xac20b828d10f6)) (q (w 0x105c1c1808a8387 0x60420f408b8386 0x19fc14e827f01e6 0x2dec37787e917fa) (w 0x230c1ea88d70c5e 0xac43488d10596 0x3ce04588d5098a 0x234407983bb10f9)))))) (q (q (q (q (q (w 0x1092045c08b11aa 0xa52079c3f300de 0x2dc60b41c381fe 0x50c3de807d0316) (w 0x18bc72b87dd01c2 0x1bbc358843d157e 0x22e445982cb115e 0x3f4c39b40b7916e)) (q (w 0xcd415380f101d2 0x22144a88189060e 0x21c445c88b306de 0xac42e88b7016e) (w 0x2dc438818d0116 0xae045802b10ba 0x22e20b83830865 0x27c431c40b78056))) (q (q (w 0x2aac32786b7076a 0x5bc36c86d71332 0x3bc216414382da 0x1c0c0e482168313) (w 0x1b1c39c82f50eb2 0xae445741c985da 0x38c20eccc510397 0x22e20efc2a30c52)) (q (w 0xae01580b703b2 0x105c1c1813d00b1 0x42a05bc02b000a 0x16443780fd070e) (w 0xe0c00288a50776 0xe0c0158071082e 0x46a05bc0b7082e 0x2f2085ced501e2)))) (q (q (q (w 0x22ac4668d2f007a 0x2dc0c7802b000a 0xd0405582ec807b 0xf6045803c8157) (w 0x113c3b581530e09 0x34bc02c83cd01fe 0x105c1c189670aa6 0x22ac0c784c501e6)) (q (w 0xf401580051e3a 0x43c2d881a2807b 0x31202cc2e51daa 0x22cc02c885d0436) (w 0x22c445b80051142 0xa040dd81da8117 0x43c48380e9135e 0x63443840b79daa))) (q (q (w 0x22c05b885d0436 0x22c401580051142 0x12dc58e408b807a 0x14ec1a440bd87d6) (w 0xac002808b082e 0x113a045c03d116e 0x1af45f984ff194e 0x394c158890b1e9e)) (q (w 0x3fe1f785b1021e 0x22208dc0ef045d 0x46c3ee83cf03f6 0x217406282cb070e) (w 0x27a43de88b301fe 0x22dc00288a107de 0x13fc4e58350818b 0x242c35e88d317e6))))) (q (q (q (q (w 0xfbc08789070562 0x1ab40848aea81ff 0x109433b86c48237 0x49409589e50d7a) (w 0x2b0c199811b05f2 0x1ef443882b70596 0x3fc42e83ef13d2 0x22dc45980051142)) (q (w 0x33ac47841258302 0x634092415387de 0xf4015808b018a 0xad42ab8158818b) (w 0x2bac27f8406824b 0x12fc084815988f6 0x3d6c17180bd163a 0x228404583ef018a))) (q (q (w 0x14ec01e88b71166 0xae20b802b000a 0xf656483a70621 0x19c40cd82210139) (w 0x22e35889cb0b62 0xd5c6dd80cb12c5 0x3162b58ac90666 0x285c29783e90469)) (q (w 0xba407e855f0aae 0x32bc09a8d350d4e 0x66e077834f187e 0x4d409782ef0e6d) (w 0xe9c0fd41a38682 0x6bc2b58ac90112 0x21843f082cb01a2 0x14f402a40898a66)))) (q (q (q (w 0xbd469b8013161a 0x3ae4107833b05e2 0x1f7c00f8abf0c5e 0x8041658c470e66) (w 0x39435885a70fa6 0x3120ecc53317b6 0x39404481d9035e 0x22c7ce89cb0346)) (q (w 0x14cc0cd84170d62 0x2d140748ebe8117 0x16c43388f81188a 0x2b1c1ce41db85ca) (w 0x21a462388c30446 0x1fa40d7856b03b6 0x105c0cd808b1196 0xeec186408b8a66))) (q (q (w 0xd3404e408b8116 0x6da04ec88101b6 0x4ac2888d0907a2 0x15ac04e80e501d2) (w 0x1fa423d837706e2 0x31440838c45168a 0xeda04ec18305ca 0x88c15b80750732)) (q (w 0x1f8404487c10596 0x702044c53310c2 0x1f7c1138eb9038a 0x80416582b700ea) (w 0xeda095c7d30f52 0x30a042c399010a 0x88c564833312c6 0x14cc3d982b7010a)))))))) (q (q (q (q (q (q (q (w 0x88c01e419b8ad6 0xb2c62380d1007b 0x4ac2b5819b0402 0x3140ec412b8a66) (w 0x1ac47ce812b01ca 0x1d411340c58a66 0x4ae10082cb056e 0x31401d88690f92)) (q (w 0x62c0c1809d0112 0x6042998417061a 0x226045818d0116 0x395c39b80d90345) (w 0x228c55f862f0676 0x22445686b11396 0xf3c2c48a1a8117 0x1f6c0c587bb057e))) (q (q (w 0x10f4199833b1cae 0xb2c55f862f1d72 0x1ac44e5886f1146 0x6344568c5110b6) (w 0xac2d380890116 0xf44721897c8113 0xe843f0408b8a22 0x382c045856b0ad2)) (q (w 0x3bc07e809d8a66 0x204760813301ca 0xfa47068c56818b 0xf444be822b1176) (w 0x3a40e485510a22 0x105c23d813101ca 0x77c4e581430102 0xb8c06280810d62)))) (q (q (q (w 0x230c044802b0a66 0xac044853305c6 0x85c17983ae818b 0x1dc419680510ac2) (w 0x1ce43ab876d0dfa 0x14607480810e6e 0x2aac1ba816b0655 0x366358833b05ce)) (q (w 0xdb44e580510391 0x27c2028c0e90102 0x41439b8c95134e 0x3a418588a2820b) (w 0x20479a8ec10266 0xc8c33d831882d7 0x270c3178d5b0dfa 0x4c4028873701d2))) (q (q (w 0x5ac0a180d908f6 0x1ac40c489cb03be 0x22404080c5115a 0x2342028c02b0b4e) (w 0x144044c62718a2 0x17dc03585f880a3 0x14cc09d8bee80d7 0x21a415b82cb0076)) (q (w 0x4bc7c087c901fa 0x21f42f784171d46 0xf4412440c58776 0x1fa4299856b0a22) (w 0x31406cc0e501de 0x17bc2d38301115a 0x78c03383a4818b 0x24845a28131038a))))) (q (q (q (q (w 0x17bc20b82e5020e 0x1d430b81d48277 0x4ec43482cb0076 0x62c43e87c9056e) (w 0x22b406c80c5031a 0xac2d384170602 0x230a03ac0510bde 0x169c03a8db90602)) (q (w 0x14604480510056 0x2d1406d834d1e01 0x216c1728881188a 0x229c1dd886f0436) (w 0x1d61a08005114a 0x277c16a81e31ba9 0x1bac13c82a302b6 0x21bc3dd8387020a))) (q (q (w 0x1f6c07e813d020e 0x10b4098818d0316 0x1d40408ec10036 0x6e00288a70682) (w 0x1040ad840f145d 0x78c6848385056e 0x2d1408887bb06ee 0x216c172815f188a)) (q (w 0xeec43786eb0436 0x1445288a7082e 0x1d621581ea8083 0x1941fe84b717e9) (w 0x36f43ad876505e6 0x4cc027830b1e9e 0x20403a80e9022e 0x5404a404f81e2)))) (q (q (q (w 0x1eec00680a3002b 0x11945a3804f0316 0xe1c01f826d070a 0x39420b86eb035e) (w 0x20403a885b0ad6 0x3c407487850082 0x229c01588a50036 0x104a027c051000a)) (q (w 0x104027886f0686 0x6c07880e90f0a 0x14400288a70056 0x57c1f3813a8037) (w 0x10645383bb10de 0xb2c1c3805f0fb5 0x21bc020885b0172 0x10600288a70776))) (q (q (w 0x104027cdb91145 0x6c02880050056 0x25c359835a8083 0x3e9c4e58cbd1d92) (w 0xdc4070873712aa 0x45462286fd06ee 0x2e442d405f85ca 0x169c1dd886f00be)) (q (w 0x1e140278005114e 0x10407880ef01d2 0xac02880050036 0x80416580f48037) (w 0x21a443e87c900ce 0x305c098803b1196 0x3b5420b8109055a 0x378c33b84268083)))))) (q (q (q (q (q (w 0x1cdc022856119b6 0x38d414387590ee2 0x18dc1c98f7d0686 0x346446186350c5e) (w 0xbe417e862f05d2 0x1041a1827b014a 0x1582020c3410b4e 0x11344688acb04d6)) (q (w 0x4c2022c6210892 0x146040804f8212 0x3e2c07f40418082 0x1aa4661405f87de) (w 0x17c0848aeb0262 0x10600d802b0082 0x12cc25f840b18d1 0x49c10f40659ce2))) (q (q (w 0x1dac22e842280eb 0x2561b68089880e 0x16204bc4170559 0x12dc2124059816e) (w 0x2de24d8d3107d6 0x1f411382b70f91 0x5842c380b700ce 0x80416588c30c5e)) (q (w 0x2344077805910d2 0x31604b88cb0076 0x1ad425f863500fd 0x2f404080950112) (w 0x3a4078858700ff 0x25c06288d101b7 0xac2d3801b0082 0x248c29f892a81eb)))) (q (q (q (w 0xc2c24d833b14ea 0x18bc4db88d701ff 0x2f407a8a6d039a 0x3a407880c50102) (w 0x169c00d809711a2 0x1e0a062c0410056 0x1acc2b080b71bc6 0x18bc50b83d31c06)) (q (w 0x230c07ac34317be 0x25c46880c510fa 0x3a4077802b0b4e 0x25204bc01b0082) (w 0x1af42c686a91986 0x3e2c084814d15d6 0x17c2c3809587de 0x58450f8d30818b))) (q (q (w 0x176c3178f37175a 0xcb2082c3ef1f16 0x41406241119eba 0x3c407780e9012e) (w 0x6c01585a70082 0x1f4c19087b28083 0x1f8419087c0812f 0x45604b821b018b)) (q (w 0x6c415b80b31e35 0x1bac00d8ed5022a 0x13a08bc02b0082 0x31f2027c7b300fa) (w 0x24413680670b7e 0x984084824f0262 0x2e4430804f056e 0x1bac08b856b035e))))) (q (q (q (q (w 0x3b5402085130056 0x3464439404f8036 0xbe43538a170fbe 0x3a943df4091939a) (w 0xaa4122411790e6 0x27a4522867f07d6 0x235c13d87b50992 0x45e1a081170c5e)) (q (w 0x217a09dcca910e9 0x50e42a827b0c5e 0x58a0afcca910e5 0x58e111801f03f2) (w 0x19fc34084b31e5d 0x5ac323894682d7 0x58c18b806300b6 0x9fc343405b9d8e))) (q (q (w 0x14c20284b3048a 0xe3414880a10712 0x19c2c6805b1cce 0xccc08481311256) (w 0x18bc46b834b0186 0x4ec0a1820102be 0x2442b58117035a 0xd0476a804f1efa)) (q (w 0x1b3400d802b082e 0x16408a404f8082 0x2abc26487c280a7 0x2e40a087b280b7) (w 0x1832029c05300b2 0x7f433681671d12 0x984127838502b6 0x16443087d30ad6)))) (q (q (q (w 0x14c0d882b70166 0x14e28984170dd6 0x16343b584bf030d 0x42405b892b1bc6) (w 0x235c5fe81610b0e 0x3c42d388730c5e 0xeec7be80e901de 0x13c07780531efa)) (q (w 0x13e00d80410056 0x105c3f082bb0f51 0x161c032807e80a7 0x16c02981af00b3) (w 0x3c405e80810d9a 0x13c02880e901de 0xac02086eb0036 0x231402c87e080a7))) (q (q (w 0x3c405e80810d9a 0x1bac02880e901de 0x4f428e40598362 0x29b403f84ff1cfa) (w 0x82c0808333157a 0x3a407886cd0a26 0x16e0d886eb00a2 0x52031c7e31d95)) (q (w 0x15c403180a3168e 0xe1423285690baa 0xfc1c3800d04da 0x14c0d8805900b6) (w 0x39405e84170dd6 0x13c02880ef01e2 0x36015801b0082 0x14743578d670bb9))))))) (q (q (q (q (q (q (w 0x1fc35984ff1cfa 0x36ac6ad82f505e6 0x5607480f10102 0x14e7be80db00a1) (w 0x29b40e6862f01fd 0x5415782a300a6 0x3c4074800d1efa 0x13c04080bd00a2)) (q (w 0x3600d80410d9a 0x2e408d8c3f0f51 0x17c78d40158f66 0x54a027c01b001a) (w 0x15ac1308109049e 0x6c415b80b3009e 0x10428986eb002a 0xfbc4f4802b00be))) (q (q (w 0x34c200ac01b001a 0x3f34355804197e6 0x9ec05282f90c6a 0x13e1a183ef1f16) (w 0x2f2c3258ca71a61 0x2bac4f286bd1cfa 0x14e1f78f8b11e2 0x49202cc1270221)) (q (w 0x30c355862f17e6 0xfbc7c580ef187e 0x3d3c078807480b7 0x1f5408680f5009e) (w 0x203c4e6805b00a6 0x102027c3ef1f16 0x26f43558fcd1c82 0x1061f78f8b05f2)))) (q (q (q (w 0x42423d83910129 0x203c1a080410b0e 0x169c1f78f8b00be 0xcec02a40418296) (w 0x13fc325864d194e 0x279435e80530d5a 0x14e1f78f8b15d6 0x104078810500b1)) (q (w 0x52c1f785a700a6 0xac2d38015009e 0x14a00ac00d0036 0x2f46dc81250212) (w 0x341f78f8b002a 0x3601585a70036 0x219c3e381c50255 0x105c63a8321071e))) (q (q (w 0x15ac623803c802b 0x6e06881af0a66 0x105c43382cb0402 0x232462880150fce) (w 0x21ea00ac00511aa 0x2354015801517e2 0x237200ac00d000a 0xf6098816d02de)) (q (w 0x20400288d51d82 0x14440078ac88083 0x1f9c299856b035e 0x105c02080e501de) (w 0x14cc18f88c0801f 0xac00a800f10f6 0xb1446a400f801a 0x56433821b0596))))) (q (q (q (q (w 0x3f52027c8c91daa 0x6ec684852102e2 0x43c48389af0502 0x5402780e901e2) (w 0x31c43d40159192 0x22ac4668015009f 0x6ca00ac00d001e 0x7947a782ed0f2e)) (q (w 0xa029ce650322 0x86417a82f303ce 0x366c568858b1b56 0xe35880e90102) (w 0x6cc2388d9f0f29 0x1e439b405597fa 0x14c04081c900aa 0xc35880e901e2))) (q (q (w 0x27d467e8b3e80ab 0x1540e6830b0936 0x3c4040800305b6 0xfac0a6400381d2) (w 0x37842c38571180a 0x1bac1c3826d08ca 0x144078800311aa 0x14c43388c90b4e)) (q (w 0x3c4443d4003919a 0x3c45580150006 0xa22001c00d0056 0xf409a400f800a) (w 0x210432b8ca0802b 0x8ea01ec34f195e 0x3b5c0cb8bef026e 0x1f9c299856b010a)))) (q (q (q (w 0x1f1c0d882b7007a 0x54037807700fa 0x105c101800f10ce 0x1446a85ef119a) (w 0xbcc1d78d30801f 0x11c42ed8b631fb2 0xccc4848dbb1182 0x15ac2888ac907a2)) (q (w 0x3bc3f38533035e 0x169c20b800f01ca 0x13c00288d5119a 0x34466802b1156) (w 0x1eac528400f8006 0x33941018a051246 0xd041f781a11a5a 0x46c61f87e6807b))) (q (q (w 0x1bac7a588670172 0xbb465e8378809f 0x331c69880890d5a 0x113c07880ef06d2) (w 0x34b4672803d0ed6 0x14640783ef0342 0x235402780d510f5 0xac2d3800f00a2)) (q (w 0x3e001800d119a 0x4c402081091155 0x65c47d40418102 0x8ec08f811d0072) (w 0x9bc045851110ce 0x233400280d90a66 0x15ac0d780e50bde 0xe602080ef0fce)))))) (q (q (q (q (q (w 0x141c233805902b1 0x3d6c0288b1d01f6 0xe44558a2d1ae6 0x169c20b804101e2) (w 0xd0c0104039919a 0xc007803910f6 0xe015800d119a 0x21a2006c0371159)) (q (w 0x7ba007c85b000a 0xb1c16082cb0062 0x14452402b8402 0x5141e340319196) (w 0x18843128e8a806f 0x20479a82a08073 0x1060e68e131386 0x952027c47b167d))) (q (q (w 0x23742a98eeb050a 0x30ec31880431422 0x1aea021c6b10b06 0x18f46dd405599ce) (w 0x10c42e405b869a 0x17e001867518a2 0x782031c6750085 0x18c45888a10056)) (q (w 0x862031c00300be 0x1963588ad11bce 0x27d40c5818d01b9 0x10c45781cd0082) (w 0x20402f82ff0c4e 0x17e001867500c6 0xc33a825310dd 0x6bc0d8809680c7)))) (q (q (q (w 0x1e6376801d00eb 0x216c03c82eb10a9 0x1e602f800318a2 0xb2c01580cd0189) (w 0x18c18682c1017e 0x2fc403c805f0006 0x3f476f801c80fb 0x204186809d0dda)) (q (w 0x18c00a80e501de 0x1f4040805f0006 0x356c1cb804080bf 0x242423883630496) (w 0x17c1a18bcd158a 0xb6c032807905fe 0xc33a807d0102 0x163c02740418d62))) (q (q (w 0x33b4459404f8212 0x3f3c176405f8c46 0x1e24022406597fa 0x6440298e651e9e) (w 0x19d40278040808b 0x1443740418006 0xac456404f90fa 0x3f5403040539ef2)) (q (w 0x63c2bb85811a5e 0x144688b450096 0x3c1728675001a 0x322025c04f00a6) (w 0x12c45c80618dda 0x14c0078c750fd2 0x19d40068005009e 0x1446884328097))))) (q (q (q (q (w 0x14e0258675001a 0x1bb40c480c90fd1 0x1402580531172 0xc33a804f001a) (w 0x22e2025c0410062 0x31a029c8a1000a 0x31a03cc675114e 0x19d403c800511a2)) (q (w 0x1e47be802080f3 0xc02583930686 0xec0d440218082 0x12e465810b10d2) (w 0x241c1ae80370791 0x1bb405f81af10d2 0xb1c160804b1172 0xde465887d0fd2))) (q (q (w 0x12e46280711161 0x15f40c78eb50265 0x12a038c10911d6 0xddc0dd4079863a) (w 0x241c5a28a9b0a42 0x200c430857105ca 0xc0c05f81af0ad6 0x42420b88750fc2)) (q (w 0x37fc01b807100f2 0x1f600180210082 0x4c1f584651809 0x312c2b8859b0a42) (w 0x1f4724801910ee 0xdc03880790dce 0x37fc2c3810908f6 0x8402080030cea)))) (q (q (q (w 0x3a41b587408033 0x1bc1cf83a306ce 0x634654847b1dda 0x641a181091a02) (w 0x6601080030cea 0x1d2c0a6846517d5 0x323408985710026 0xc0c373856b0986)) (q (w 0x231446588b10fc2 0xde0848587082e 0x230c0a681cd0349 0x1bb42b58c8d0ae2) (w 0x22e43f480450f92 0x1c46ff867510fa 0x4c4074847b182e 0xce2022c0810212))) (q (q (w 0xd5c3db407d8072 0x3c6c3d98b8f1226 0x1fe373820b10aa 0x240c53583eb0111) (w 0x15c41998465029a 0x53c37183c70026 0x11ec2c38103070e 0x4c407481330302)) (q (w 0x1b9c33080810212 0x28c05a40859c92 0x15ac27881130026 0x2260c087d51f22) (w 0x1fc04480390109 0x11403c8e4900fa 0x4c40c080e5006e 0x1c460b847b0266))))))))) (q (q (q (q (q (q (q (w 0x1040018dff0212 0x3c4401080190102 0x374a00cc0210032 0x34bc003402185ca) (w 0x1be40c7858305ba 0x314431380378d62 0x10600c82030682 0x12f469781551dc1)) (q (w 0x154c02a80f8808b 0xb9c4fa8bfd05da 0x1dac203802680ab 0x16c65b85530066) (w 0x11407480f10df2 0x189c02a80370d62 0x1ac402280e90df2 0x646288041004f))) (q (q (w 0xd2019c0030cea 0xf042ed8bad06ba 0x1c941998e1303ae 0x1ce439b88410e06) (w 0x1dc03782030682 0xdf45284035802a 0x6040d140418cae 0xd60208203006a)) (q (w 0x305c6728eeb09a1 0x1c0c4f883f301e6 0x10439c87370ede 0x39f42c88064808b) (w 0x22ba032c33b1556 0x3a4032804500b6 0xb2c01a80f101de 0x3144313803310ba)))) (q (q (q (w 0xc16080190cea 0x68c0c0801c8067 0x189c10180410dda 0x3f46d3403598a2) (w 0xb2c0228c1704ae 0x6c403a80650f52 0x3bc074801d035e 0x3144313803501e2)) (q (w 0xcc2d380630dda 0x7600c80030cea 0x80c1a08877006d 0x4c29e83788067) (w 0x75c05885db175a 0x384c63f80cf003e 0xb34278813901a6 0x3e443928de30faa))) (q (q (w 0x19c03b81810306 0x10400a81a30e6e 0xd04101803310e2 0x16c022401f90ee) (w 0x3a4013806510e6 0x314400f80f101de 0xc33a801d10ee 0x35c45c401d8032)) (q (w 0x13c200833d003f 0x9e33a800d000a 0x4bc09a821d0385 0x23440c782dd1a5e) (w 0x3341044033800a 0xb2c01988b9017e 0x13c1608027001e 0x9e33a800d000a))))) (q (q (q (q (w 0x34bc10e8fd30ed5 0x18445c818f05ba 0x3c407780e90fd2 0x3400288d1004e) (w 0xc33a801d009e 0x9e1f9832c803b 0x72019c7590e06 0x14468403597e2)) (q (w 0xd40638037914e 0x760018675003a 0xd61f78f8b0079 0x3714478865501c5) (w 0x3e2c407857b0702 0xd40288d2d07de 0xcb201ac3ef1f16 0x1c9c37b875900de))) (q (q (w 0x1341e5403d8e42 0x1ab440f85fb15d6 0x3e2c0eb82fb0d56 0x97c1a9404587de) (w 0x43c490888108f6 0xd041f78f8b101e 0x207c1e585fa809b 0xbf417d834d0d56)) (q (w 0x403b8423005a 0x61a083ef1f16 0xb61a681bf0185 0x3ec000803d008a) (w 0x203c1f78341009a 0xb42000c0350cea 0x27943d584ff15f6 0x241c158890b11e2)))) (q (q (q (w 0xf640783ef021e 0x13fc24b816905a1 0x23c457589e50d52 0x387a022c80f07de) (w 0x114086805909ba 0xd400080f1007a 0xc00e83ef0cea 0x370413740018032)) (q (w 0x63c760401d83da 0xf60408014806b 0x13c0028035003d 0xf47608181001a) (w 0xc760818d0cea 0x270c019401f8002 0x3c40408a790e72 0x1d64013403381d2))) (q (q (w 0x6cc3c887950dee 0xb9c19d82ed14d6 0x3a407886750066 0x7431380810252) (w 0x1b4c0b88b78803b 0x1a9c19685f50daa 0x96c7a782f70eb6 0x36ac3ff821715f2)) (q (w 0x3c400e81c702f6 0x10cc45c401d8102 0x13c00287e900c2 0xdc0778675001a) (w 0xa7c10c4027803a 0x3c4040803314f2 0xcd4209403381d2 0xdc07880270066)))))) (q (q (q (q (q (w 0x26c17b401d803a 0x71c0bd8dab04b6 0x64001801f003a 0x14200ec0010102) (w 0x3d6c23381470af6 0xfbc7c58b1d0a0e 0x7c0848044803f 0x64000801d0cea)) (q (w 0x281450840018006 0x1b1c31d85570292 0xe1a786b11b76 0x1c1a00cc5db06f5) (w 0x763588ad11bce 0x228a00fc7330329 0x2162013c8c3000a 0x21a015c86d0056))) (q (q (w 0x2ada019c1650e66 0x2ce429a815d011a 0xf603d8bf6806b 0x1162ed8afd04d1) (w 0x2ed419f83350041 0xd7c010404d85ca 0xe8c1cf895504b2 0x2ed40d38179009a)) (q (w 0x19541fc404d85ca 0x1ce43b1806b194a 0x2922028c2410e56 0x11e1878131008e) (w 0x248a02cc0050499 0x189c4e5842105ba 0x63c03983cd1f3a 0x10e3588c510086)))) (q (q (q (w 0x10c02dc05f01d9 0x227a021c5a70002 0x1f6a02fc891000a 0x7a030c7e9000a) (w 0x22b200fc2cb0402 0x73c007801f0436 0x402f8031009e 0x8b4099401f8086)) (q (w 0x75403387e50ce2 0x67c0e2829d04b2 0xe4c17f8e590636 0xd2031c1a70686) (w 0xf340be4035800a 0x18bc4c8827b014e 0x6d4455802702ee 0x18c0078035115a))) (q (q (w 0xb2400f8343034e 0x4018803700be 0x86c468401f8086 0x3b40258f7d10c6) (w 0x7c2d3800105b2 0x3df4076401f8086 0x74401340358726 0x7c4010834d12aa)) (q (w 0x2d1455c8371025e 0xdc172818f020e 0x1a47a7404391e6 0x5c2278ad90406) (w 0xb742ac8bd7000e 0x30ec2c1863100e6 0x1be40218627031e 0x325c09040078d62))))) (q (q (q (q (w 0x4003801e8097 0x1d7c1348026800f 0x10843b387470e5e 0x189c0c782dd079a) (w 0x3dc02589f880c7 0x3ac0088ab7094a 0x2bc00285350326 0x13c0078063001a)) (q (w 0x10c003805f00c2 0x1600f83d50002 0x176c3178afd00a9 0x2ff40748559004e) (w 0xa2003c34105da 0x1d8c3958355008a 0x343400387390482 0x67c1b3804d04fa))) (q (q (w 0xd0c0d387e51efa 0x7c00080050726 0x1e2d3805a800b 0x394c54d8add1b69) (w 0x3b40c7857d0892 0x4608789af03e6 0x32da014c90303a5 0xdfc0bf40438332)) (q (w 0x345c26e80bb0e9e 0x4bc1fb8a9b0b6a 0x8fc11e81331f52 0x4240c788eb0afa) (w 0x14003801101da 0x1401a8001003e 0xac44b40058002 0x86c42e40079122)))) (q (q (q (w 0x4645888711172 0x7e436805710b1 0x227c42c80b90fb1 0x7c449402b90da) (w 0x11601788a6806b 0x217410082cb0065 0x22c444988711142 0x9ac00d87d88067)) (q (w 0x263c42c82cb12f2 0x19d4448889710da 0x12e01788a28037 0x229442d82c907b1) (w 0x18bc1918647005e 0x3144019801b0096 0x21ba00dc001000a 0x216a025c87502a2))) (q (q (w 0x12c02b804d805e 0x2bc62880070066 0x1e00280010036 0x26c44e5809313d5) (w 0x6e358864911f2 0x144418485670241 0x1f7407287bd129e 0xa2c00180470316)) (q (w 0x64028873b1632 0x7dc45780ab0bb6 0x10445088930a6a 0x6c0578c5110ba) (w 0x66628801e8007 0x13402b802f10dd 0xc00c8c510067 0x1400080070036))))))) (q (q (q (q (q (q (w 0x1f6c3c28c3c8007 0x164456809f035e 0x14029800100be 0x30c3178026800f) (w 0x2e43ed8785069e 0x14c0008059115a 0x1c0078675000a 0x1c02c800c800f)) (q (w 0x140008003009e 0x226402288b28007 0xe00280010006 0x21cc16582391175) (w 0x55457a8abb10be 0x1e84381892307ee 0x10dc39d873919b2 0xdf4587814d0052))) (q (q (w 0x1ab4354850106ea 0x3524515858f1412 0x1e2c381090d62 0x1f4c00dc1af013d) (w 0xa3c065404190d2 0x80410d803b0452 0x1f82022c2cb0592 0x10402288cb0172)) (q (w 0xe741e88d38808b 0x11e31780e50a22 0x13b40ba85710339 0x21cc023812f1f22) (w 0x21d43ea82c90ad6 0x440158539008a 0x11c46140458cea 0x12e29c87e90ad6)))) (q (q (q (w 0xfc009859b1bc1 0x39409f804b0dd6 0xec2768122807f 0x19c04f87c90fd2) (w 0x4bc09881810316 0xee020803f0596 0xfe29c804710e5 0x2a6c0148cf31a2d)) (q (w 0x62c7c881750ae2 0x15ac01f812f0262 0x37fc015803b0faa 0x5f2015c1090cea) (w 0x18bc604816108da 0x22cc2c388af1e6e 0x22bc31780c28077 0x62c3de83cf0666))) (q (q (w 0xe1c165803b025e 0x21c445c87dd10ba 0x37fc08480450056 0x4240ee402b800e) (w 0x11675d8ed48077 0x1f8c194804306a5 0x383c0d785f507ea 0xb940e986eb013e)) (q (w 0x15ac01f40438562 0x3a402580430faa 0x62c54d8d16807f 0x10e729895310ca) (w 0x32f42fa83f50651 0x227c07383531c1e 0x144c01f889910da 0xac417281d305fe))))) (q (q (q (q (w 0x36fc1d9403f81d2 0x272c31b8cbd0d7a 0x3a401f88b306a6 0xec02282b10086) (w 0x3045a281d306ee 0x42401582e5120e 0x102015c0071bfe 0x6d442a403f80ae)) (q (w 0x4401f887510fa 0x4a008c035015e 0x6ac0dc859507be 0xfc43e87d5037a) (w 0x2bc28984eb0a72 0x4b41e14013806a 0xb041c38df10596 0x21c445c87dd10ba))) (q (q (w 0x26400885ef0026 0x82008c0af006a 0x1f8c3ef801386f6 0x21dc0098872806b) (w 0x3082009c0351562 0x10dc0ad86a519ae 0x39c3ec80210582 0x4c44c886d113e)) (q (w 0xd7417282ff0a26 0x22ba009c2b1120e 0x4c459802106f6 0xec02280430562) (w 0x3045a281d306ee 0x2bc00882e5120e 0x4246ff80070056 0xe00280010006)))) (q (q (q (w 0x1af42c683bd1799 0x1c2404180490a42 0xd9c1cf82a71432 0x4242c3802312d6) (w 0x34040c68b2b1952 0xd0c5d983931efa 0x2cac1b38232800f 0xe4c7be8343031a)) (q (w 0xc00380e901e2 0x1e0018ca90002 0x2642008cbf10005 0x9c1e88f2312ca) (w 0x14e409f8511015a 0x18402c856b115a 0x14000801100be 0x39400380030686))) (q (q (w 0x2fc4029401381de 0x1c00180050026 0x6f42b181568027 0x1eea010c0991e46) (w 0x18bc2448991011e 0x9c29c802f0686 0xf7c05640238592 0x6f401083e10372)) (q (w 0x14e4017809909d6 0xae355806a8043 0x3c01080231155 0xbc45683431102) (w 0xbe433c802a8047 0xb4153836104f6 0x8c01883a3073e 0x220400780211156)))))) (q (q (q (q (q (w 0xd0c01788ad031a 0x4402f8053006e 0x1400180070026 0xb8c45140038002) (w 0x14e40008c510066 0x160018bf1005e 0x2244299805d0031 0x4001800517e2)) (q (w 0x1aac4a485ea800b 0x1e0e68d2b002a 0xf6c06f8c2b12bd 0x1c07280f10a22) (w 0x38431d87dd0eae 0x7414b8271071e 0x14d445781f7039a 0x22840e58c5110ba))) (q (q (w 0x5a003cc510c4e 0x154c2c18ad900f6 0x18c47758c3b0ab2 0x189c003800f80da) (w 0x14001800118a2 0x22640078892800f 0xc0008005000e 0x61417a8dba800b)) (q (w 0xfdc5c18af504c6 0x33643b187030f42 0x53474f87390e76 0x14041ba837d161e) (w 0x161c67780291206 0x4246a48a2b0b1e 0x1400180010d62 0x14e414b8026800b)))) (q (q (q (w 0xc02c800d0686 0x169c000800500be 0xd0c0c68a86800f 0x1f6c01e87ba801f) (w 0x22b404f81af0362 0x1c007804f005e 0x4002805f0006 0x2b644f8897a800f)) (q (w 0x16cc2db85810ed6 0xa5c13886c10c76 0xb74012800d0a6a 0x17c01b80271e6a) (w 0x11b43f7400d831e 0x3854070816101e2 0x734108862f04a2 0xdc036401194da))) (q (q (w 0x40038053001a 0x2a42003c0050006 0x21f43ea800d8dce 0x9947cf803f0f6a) (w 0x2b841c780af0212 0x4e29c81cd063e 0x23043ef800d0f7d 0x4246ff8f9f1186)) (q (w 0x11c4054400d8026 0x4e1a182311782 0x22640848265003e 0xc0028007001a) (w 0x400688950002 0x3600280070006 0x230c439801b0fbd 0x14e4171800f1bfe))))) (q (q (q (w 0x3400280070006 0x22640088894801f 0xc000800d001e 0xd0c00488ae801b) (w 0x1c00180010026 0x2c340544009801a 0x462007c1cd1782 0x1fac007885d0666)) (q (w 0x21c46f88079115e 0x2bc45c87bd0fba 0x14000800901da 0x4247cf8dff001a) (w 0x133a002c003000e 0x63c2da81730ef6 0x112c22488b30afa 0x40848f9f000a))) (w 0x1600680070006 0x400880ed115d 0xc0028007001a 0x580030072))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h12 h15 h28 h33 h44 h52 h58 h59 h62 h64 h76 h79 h106 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2516781 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3994,(R u1 Z3 1),(R u1 Z3 1)⟩,Z971,Z1797,Z2639⟩,⟨⟨(R u12 Z161 12),Z4084,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u21 Z1140 21),(R u101 Z1939 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u12 Z515 12),Z1352,(R u57 Z2080 57),Z3323⟩,⟨Z777,Z1580,(R u15 Z2391 15),Z3742⟩⟩,⟨⟨⟨Z35,Z4016,Z35,Z35⟩,Z1030,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z287,Z4124,Z287,Z287⟩,Z1188,(R u101 Z1987 101),Z2911⟩,⟨(R (R Z559 u76 76) u79 79),Z1447,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3488⟩,⟨Z793,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2430 u79 79),Z3825⟩⟩,⟨⟨⟨Z88,(R Z4037 u90 90),Z88,Z88⟩,(R u21 (R Z1059 u5 5) 21),Z1869,Z2795⟩,⟨⟨Z372,(R Z4144 u114 114),Z372,Z372⟩,Z1204,Z2025,(R u62 Z3178 62)⟩,⟨Z654,Z1512,(R u37 Z2281 37),Z3547⟩,⟨(R u85 (R u65 Z862 65) 85),Z1653,Z2471,Z3911⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4058,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1083 21),(R u101 Z1901 101),Z2837⟩,⟨(R u65 Z443 65),Z1228,Z2049,(R (R Z3260 u123 123) u125 125)⟩,⟨Z719,(R u15 Z1556 15),(R Z2351 u42 42),Z3645⟩,⟨(R (R Z934 u90 90) u114 114),Z1751,Z2548,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4000,(R u1 Z15 1),(R u1 Z15 1)⟩,Z985,Z1808,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z179,Z4093,Z179,Z179⟩,(R u85 Z1157 85),(R u37 Z1959 37),Z2886⟩,⟨(R u15 (R u12 Z519 12) 15),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u106 Z2158 106),Z3351⟩,⟨(R u15 Z781 15),Z1588,(R u15 Z2398 15),Z3749⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4021,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1037,Z1845,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z292,Z4128,Z292,Z292⟩,Z1192,(R u101 Z1997 101),(R u57 Z2926 57)⟩,⟨(R u12 Z570 12),(R u21 Z1458 21),(R (R Z2217 u105 105) u123 123),Z3496⟩,⟨Z797,Z1637,Z2437,Z3896⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4042 u90 90) u114 114),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1064 85),(R u37 Z1876 37),Z2811⟩,⟨⟨Z401,Z4150,Z401,Z401⟩,Z1214,Z2030,(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨(R (R Z670 u69 69) u79 79),(R u62 Z1516 62),(R u101 Z2304 101),Z3560⟩,⟨Z896,Z1657,Z2476,Z3917⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4064,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1105 85),(R u37 Z1907 37),Z2841⟩,⟨(R u12 Z462 12),(R u57 Z1245 57),Z2053,Z3299⟩,⟨Z723,Z1560,(R u106 Z2366 106),Z3663⟩,⟨Z943,Z1765,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4004,(R u65 Z22 65),(R u65 Z22 65)⟩,Z995,Z1814,Z2680⟩,⟨⟨(R Z188 u76 76),Z4104,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1167 85),(R u37 Z1969 37),Z2903⟩,⟨(R u15 Z525 15),(R (R Z1389 u89 89) u123 123),(R u106 (R Z2165 u105 105) 106),Z3375⟩,⟨(R u15 Z785 15),(R Z1605 u79 79),(R u15 Z2402 15),Z3810⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4026 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1041,Z1854,Z2765⟩,⟨⟨Z333,Z4134,Z333,Z333⟩,Z1196,Z2009,(R u62 (R u57 Z3106 57) 62)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R Z1496 u89 89) u125 125),(R (R Z2222 u105 105) u123 123),Z3506⟩,⟨Z823,Z1642,(R (R Z2457 u44 44) u176 176),(R Z3901 u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4046 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1069 85),(R u101 Z1889 101),Z2815⟩,⟨⟨Z405,Z4160,Z405,Z405⟩,Z1220,Z2035,Z3231⟩,⟨Z687,(R u62 Z1520 62),Z2329,Z3613⟩,⟨Z901,Z1712,Z2483,(R Z3944 u90 90)⟩⟩,⟨⟨⟨Z151,Z4070,Z151,Z151⟩,(R u85 Z1109 85),(R u37 Z1913 37),Z2856⟩,⟨(R u12 Z473 12),Z1294,Z2057,(R (R Z3312 u124 124) u126 126)⟩,⟨(R u15 Z734 15),(R u15 Z1565 15),Z2382,Z3670⟩,⟨Z954,Z1774,Z2606,(R Z3984 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4008,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),Z1819,(R (R Z2695 u114 114) u124 124)⟩,⟨⟨Z262,Z4108,Z262,Z262⟩,(R u85 Z1171 85),(R u37 Z1974 37),Z2907⟩,⟨(R u15 Z531 15),Z1425,Z2188,Z3417⟩,⟨(R u12 Z789 12),Z1620,Z2414,Z3820⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4030,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1049 21),Z1865,Z2769⟩,⟨⟨Z359,Z4140,Z359,Z359⟩,Z1200,Z2019,(R u57 Z3118 57)⟩,⟨(R u15 Z621 15),Z1506,(R u106 Z2260 106),Z3524⟩,⟨(R u21 (R u1 Z836 1) 21),Z1646,Z2462,Z3906⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4053,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1077 21),(R u101 Z1894 101),Z2826⟩,⟨(R u1 Z414 1),Z1224,Z2045,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z708,(R (R Z1548 u90 90) u126 126),(R u62 Z2343 62),Z3639⟩,⟨Z921,Z1731,Z2487,Z3949⟩⟩,⟨⟨⟨Z157,Z4074,Z157,Z157⟩,Z1129,(R u101 Z1934 101),Z2863⟩,⟨(R u106 Z503 106),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2061,Z3318⟩,⟨(R (R u15 Z746 15) u143 143),Z1571,Z2387,Z3694⟩,⟨Z962,(R Z1787 u33 33),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3997,(R u1 Z6 1),(R u1 Z6 1)⟩,Z972,Z1799,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z164,Z4086,Z164,Z164⟩,(R u21 Z1142 21),(R u101 Z1941 101),(R (R Z2882 u52 52) u184 184)⟩,⟨(R u12 Z516 12),Z1358,(R (R Z2086 u33 33) u42 42),Z3325⟩,⟨(R u15 (R u12 Z778 12) 15),Z1583,(R u15 Z2392 15),Z3745⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4017 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1033,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z288,(R Z4125 u114 114),Z288,Z288⟩,Z1189,(R u101 Z1988 101),(R u57 Z2923 57)⟩,⟨(R (R Z560 u76 76) u79 79),(R u21 Z1449 21),Z2203,Z3489⟩,⟨(R u12 Z794 12),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2432 u79 79),Z3854⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4038 u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1060 85),Z1870,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R Z376 u136 136),(R Z4147 u114 114),(R Z376 u136 136),(R Z376 u136 136)⟩,Z1205,Z2026,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z665 u69 69) u79 79),(R u62 Z1513 62),(R u37 Z2284 37),Z3550⟩,⟨(R u85 (R u65 Z868 65) 85),Z1654,Z2472,Z3912⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4059,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1085 21),(R u101 (R Z1904 u69 69) 101),Z2838⟩,⟨(R (R Z455 u89 89) u105 105),Z1231,Z2050,(R Z3261 u125 125)⟩,⟨Z720,Z1557,(R u106 Z2356 106),Z3649⟩,⟨Z936,(R u106 Z1753 106),Z2551,Z3955⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R Z4001 u114 114),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z989,Z1809,(R Z2645 u123 123)⟩,⟨⟨Z180,Z4094,Z180,Z180⟩,(R u85 Z1158 85),(R u37 Z1960 37),Z2893⟩,⟨(R u12 Z520 12),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u122 (R u106 Z2159 106) 122),Z3352⟩,⟨(R u15 (R u12 Z782 12) 15),Z1592,Z2399,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4022,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1038,Z1846,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z298 u69 69),Z4129,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1193,(R u101 Z1998 101),(R u57 Z2927 57)⟩,⟨(R u12 Z576 12),(R Z1470 u157 157),(R Z2218 u105 105),Z3500⟩,⟨Z817,Z1638,Z2439,Z3898⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4043 u90 90),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1065 85),(R u37 Z1880 37),Z2812⟩,⟨⟨Z402,Z4153,Z402,Z402⟩,Z1216,Z2031,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z671,Z1517,(R u101 Z2311 101),Z3598⟩,⟨Z897,Z1658,Z2478,Z3941⟩⟩,⟨⟨⟨Z148,Z4066,Z148,Z148⟩,(R u85 Z1106 85),(R u37 Z1908 37),Z2849⟩,⟨Z465,(R u57 Z1248 57),Z2054,Z3300⟩,⟨(R u15 Z728 15),(R u15 Z1561 15),(R u106 Z2368 106),Z3665⟩,⟨Z944,Z1770,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4005,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1001,Z1815,Z2683⟩,⟨⟨(R Z189 u76 76),Z4105,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u85 Z1168 85),(R u37 Z1970 37),Z2904⟩,⟨Z528,(R (R Z1390 u89 89) u123 123),Z2170,Z3382⟩,⟨(R u15 Z786 15),Z1606,Z2409,Z3813⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4027,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1044 21),Z1857,Z2766⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4135,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,Z1197,Z2011,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1500,(R u106 Z2250 106),Z3517⟩,⟨(R (R Z824 u76 76) u79 79),Z1643,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3902⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4049 u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1073 85),(R u101 Z1890 101),Z2816⟩,⟨⟨Z406,Z4161,Z406,Z406⟩,Z1221,Z2042,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z690,Z1521,(R u62 Z2332 62),Z3632⟩,⟨Z903,Z1724,Z2484,Z3945⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4071 u114 114),(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1110 85),(R Z1931 u166 166),Z2858⟩,⟨Z476,Z1296,Z2058,(R (R Z3313 u124 124) u126 126)⟩,⟨(R u15 Z741 15),Z1566,Z2383,Z3689⟩,⟨Z956,Z1775,Z2610,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4009,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z1822,(R (R Z2697 u114 114) u124 124)⟩,⟨⟨(R Z272 u5 5),Z4109,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1180,(R Z1983 u167 167),Z2908⟩,⟨Z532,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3420⟩,⟨(R u12 Z790 12),(R (R Z1627 u28 28) u160 160),Z2416,Z3821⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4033,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1050 21),Z1866,(R u62 Z2770 62)⟩,⟨⟨Z360,(R Z4141 u114 114),Z360,Z360⟩,Z1201,Z2020,(R u62 Z3166 62)⟩,⟨(R u15 Z622 15),(R u62 Z1507 62),(R (R Z2274 u76 76) u124 124),Z3525⟩,⟨(R u21 (R u1 Z842 1) 21),Z1649,Z2463,Z3908⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4055,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1078 21),(R u101 Z1895 101),Z2829⟩,⟨(R u1 Z415 1),Z1225,Z2046,Z3257⟩,⟨Z712,(R (R Z1551 u90 90) u126 126),Z2344,Z3641⟩,⟨(R (R Z931 u90 90) u114 114),(R (R Z1734 u33 33) u42 42),(R u57 Z2490 57),Z3951⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4075,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u21 Z1130 21),(R u101 Z1935 101),Z2869⟩,⟨(R (R Z506 u76 76) u90 90),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2062,Z3319⟩,⟨(R (R u15 Z747 15) u143 143),(R u15 Z1572 15),Z2388,Z3696⟩,⟨Z967,(R Z1788 u33 33),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3998,(R u1 Z9 1),(R u1 Z9 1)⟩,Z982,Z1800,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z173,(R Z4088 u114 114),Z173,Z173⟩,(R u21 Z1144 21),Z1957,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u15 (R u12 Z517 12) 15),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u122 (R u106 Z2155 106) 122),Z3327⟩,⟨(R u15 Z779 15),Z1584,Z2394,Z3746⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4018,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1035,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z290,Z4126,Z290,Z290⟩,Z1190,(R u101 Z1995 101),(R u57 Z2924 57)⟩,⟨(R u12 Z566 12),(R u21 Z1452 21),Z2205,Z3491⟩,⟨(R u12 Z795 12),Z1634,(R Z2434 u79 79),Z3866⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4040 u90 90),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1061 85),(R u37 Z1873 37),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R Z378 u136 136),Z4148,(R Z378 u136 136),(R Z378 u136 136)⟩,Z1206,Z2028,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z666 u69 69) u79 79),Z1514,(R u37 Z2287 37),Z3551⟩,⟨Z883,Z1655,Z2473,Z3913⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4060,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1103 85),Z1905,Z2839⟩,⟨Z459,(R u57 Z1239 57),Z2051,(R (R Z3263 u123 123) u125 125)⟩,⟨Z721,Z1558,Z2359,Z3651⟩,⟨Z941,(R u106 Z1756 106),Z2560,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4002 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,Z990,Z1811,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z183,Z4096,Z183,Z183⟩,(R u85 Z1159 85),(R u37 Z1961 37),Z2895⟩,⟨(R u12 Z521 12),Z1373,(R u122 (R u106 Z2160 106) 122),Z3353⟩,⟨(R u15 (R u12 Z783 12) 15),Z1597,(R u15 Z2400 15),Z3769⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4024,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1039,Z1847,Z2753⟩,⟨⟨Z300,Z4132,Z300,Z300⟩,Z1194,(R u101 Z1999 101),(R u57 Z2928 57)⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),(R u85 Z1481 85),(R (R Z2219 u105 105) u123 123),Z3501⟩,⟨Z818,Z1640,Z2450,Z3899⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4044 u90 90),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1066 85),(R u37 Z1885 37),Z2813⟩,⟨⟨Z403,Z4154,Z403,Z403⟩,Z1217,Z2033,Z3211⟩,⟨Z683,(R u62 Z1518 62),(R u101 Z2317 101),Z3604⟩,⟨Z898,(R u101 (R u65 Z1692 65) 101),Z2479,Z3942⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4067,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1107 85),(R u37 Z1910 37),Z2850⟩,⟨(R u12 Z470 12),(R u57 Z1251 57),Z2055,Z3310⟩,⟨(R u15 Z730 15),Z1562,Z2370,Z3666⟩,⟨Z945,Z1771,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4006,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1817,Z2692⟩,⟨⟨(R Z191 u76 76),(R Z4106 u114 114),(R Z191 u76 76),(R Z191 u76 76)⟩,(R u85 Z1169 85),(R u37 Z1971 37),Z2905⟩,⟨(R u15 Z529 15),(R (R Z1391 u89 89) u123 123),Z2181,Z3388⟩,⟨(R u15 Z787 15),Z1609,Z2411,Z3816⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4028,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1045 21),Z1861,(R u62 Z2767 62)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4136,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1198,Z2016,(R u62 (R u57 Z3112 57) 62)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1501,(R u106 Z2251 106),Z3519⟩,⟨(R (R Z825 u76 76) u79 79),Z1644,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3903⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4050,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1891 101),Z2823⟩,⟨⟨(R u1 Z408 1),Z4164,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1222,Z2043,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z692 u142 142),Z1529,Z2333,Z3633⟩,⟨Z904,Z1725,Z2485,Z3946⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4072,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1111 85),(R u101 Z1932 101),Z2859⟩,⟨(R Z484 u42 42),Z1305,Z2059,(R (R Z3316 u124 124) u126 126)⟩,⟨(R u15 Z743 15),(R u15 Z1569 15),Z2385,Z3690⟩,⟨Z957,Z1782,Z2613,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4010,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1017,Z1825,(R (R Z2699 u114 114) u124 124)⟩,⟨⟨Z284,Z4110,Z284,Z284⟩,Z1182,(R u101 Z1985 101),Z2909⟩,⟨Z554,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3447⟩,⟨Z791,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2420,Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4034 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1052 21),Z1867,(R u62 Z2771 62)⟩,⟨⟨Z370,(R Z4142 u114 114),Z370,Z370⟩,Z1202,Z2022,(R u62 Z3167 62)⟩,⟨(R Z643 u5 5),(R u62 Z1510 62),Z2276,Z3545⟩,⟨(R u21 (R u1 Z847 1) 21),Z1650,Z2465,Z3909⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4056,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1080 21),(R u101 Z1896 101),Z2830⟩,⟨(R u1 Z421 1),Z1226,Z2047,(R (R Z3258 u123 123) u125 125)⟩,⟨Z713,Z1553,(R u62 Z2345 62),Z3642⟩,⟨(R Z932 u114 114),(R (R Z1737 u33 33) u42 42),(R Z2511 u33 33),Z3952⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4078,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u21 Z1131 21),(R u101 Z1937 101),Z2875⟩,⟨Z512,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2063,Z3321⟩,⟨(R (R u15 Z748 15) u143 143),(R u15 Z1573 15),(R u15 Z2389 15),Z3701⟩,⟨Z969,(R Z1791 u33 33),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3999,(R u1 Z10 1),(R u1 Z10 1)⟩,Z983,Z1801,(R Z2643 u113 113)⟩,⟨⟨Z177,Z4090,Z177,Z177⟩,(R u85 Z1156 85),Z1958,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u15 (R u12 Z518 12) 15),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u122 (R u106 Z2157 106) 122),Z3328⟩,⟨(R u15 Z780 15),Z1586,(R u15 Z2395 15),Z3747⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4019,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1036,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z291,Z4127,Z291,Z291⟩,Z1191,(R u101 Z1996 101),(R u57 Z2925 57)⟩,⟨(R u12 Z567 12),(R u21 Z1456 21),Z2214,Z3495⟩,⟨(R u12 Z796 12),Z1636,Z2435,Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4041 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1062 85),(R u37 Z1875 37),Z2806⟩,⟨⟨Z400,Z4149,Z400,Z400⟩,Z1213,Z2029,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z668 u69 69) u79 79),(R u62 Z1515 62),(R Z2299 u173 173),Z3559⟩,⟨Z894,Z1656,Z2475,Z3914⟩⟩,⟨⟨⟨Z141,Z4061,Z141,Z141⟩,(R u85 Z1104 85),(R u37 Z1906 37),Z2840⟩,⟨(R u12 Z460 12),(R u57 Z1242 57),Z2052,Z3298⟩,⟨Z722,(R u15 Z1559 15),(R u106 Z2362 106),Z3661⟩,⟨Z942,(R Z1761 u114 114),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4003,(R u65 Z21 65),(R u65 Z21 65)⟩,Z992,Z1813,Z2679⟩,⟨⟨Z186,Z4102,Z186,Z186⟩,(R u85 Z1166 85),(R u37 Z1962 37),Z2896⟩,⟨(R u12 Z522 12),(R Z1388 u89 89),(R u122 (R u106 Z2163 106) 122),Z3357⟩,⟨(R u15 (R u12 Z784 12) 15),(R Z1603 u79 79),(R u15 Z2401 15),Z3774⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4025,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1040,Z1850,(R u62 Z2764 62)⟩,⟨⟨(R Z323 u5 5),(R Z4133 u114 114),(R Z323 u5 5),(R Z323 u5 5)⟩,Z1195,(R u101 Z2000 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u85 Z1487 85),(R (R Z2220 u105 105) u123 123),Z3505⟩,⟨Z819,Z1641,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3900⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4045 u90 90),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1068 85),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2814⟩,⟨⟨Z404,Z4155,Z404,Z404⟩,Z1219,Z2034,Z3227⟩,⟨Z684,(R u62 Z1519 62),(R (R Z2325 u105 105) u125 125),Z3608⟩,⟨Z899,(R u101 (R u65 Z1698 65) 101),Z2482,Z3943⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4069,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u85 Z1108 85),(R u37 Z1911 37),Z2855⟩,⟨(R u12 Z471 12),Z1256,Z2056,(R (R Z3311 u124 124) u126 126)⟩,⟨(R u15 Z731 15),(R u15 Z1563 15),(R u106 Z2373 106),Z3668⟩,⟨Z946,Z1773,Z2594,(R Z3983 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4007,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),Z1818,(R (R Z2694 u114 114) u124 124)⟩,⟨⟨Z247,Z4107,Z247,Z247⟩,(R u85 Z1170 85),(R u37 Z1972 37),Z2906⟩,⟨(R u15 Z530 15),(R (R Z1393 u89 89) u123 123),Z2185,Z3415⟩,⟨(R u12 Z788 12),Z1614,Z2413,Z3817⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4029,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1046 21),Z1864,(R u62 Z2768 62)⟩,⟨⟨Z353,Z4137,Z353,Z353⟩,Z1199,Z2017,(R u57 Z3117 57)⟩,⟨Z618,(R u62 Z1504 62),Z2254,Z3521⟩,⟨Z830,Z1645,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3905⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4052,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1076,(R u101 Z1892 101),Z2824⟩,⟨(R u1 Z411 1),Z1223,Z2044,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z701,Z1540,(R u62 Z2339 62),Z3635⟩,⟨Z906,Z1728,Z2486,Z3948⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4073,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u85 Z1112 85),(R u101 Z1933 101),Z2862⟩,⟨(R u106 Z492 106),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2060,Z3317⟩,⟨(R (R u15 Z745 15) u143 143),(R u15 Z1570 15),(R u15 Z2386 15),Z3691⟩,⟨Z959,Z1785,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3987⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4015,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1029,Z1831,Z2700⟩,⟨⟨Z286,Z4113,Z286,Z286⟩,Z1187,(R u101 Z1986 101),Z2910⟩,⟨Z558,(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3449⟩,⟨Z792,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2425,Z3824⟩⟩,⟨⟨⟨Z87,(R Z4035 u90 90),Z87,Z87⟩,(R u21 Z1057 21),Z1868,Z2776⟩,⟨⟨Z371,(R Z4143 u114 114),Z371,Z371⟩,Z1203,Z2023,(R u62 Z3168 62)⟩,⟨Z651,Z1511,(R u37 Z2278 37),Z3546⟩,⟨(R u21 (R u1 Z849 1) 21),Z1651,Z2466,(R Z3910 u114 114)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4057 u114 114),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1081 21),(R u101 Z1898 101),Z2832⟩,⟨(R u65 Z434 65),Z1227,Z2048,(R (R Z3259 u123 123) u125 125)⟩,⟨Z718,Z1554,(R u62 Z2349 62),Z3644⟩,⟨(R (R Z933 u90 90) u114 114),(R u106 Z1749 106),Z2547,(R Z3953 u114 114)⟩⟩,⟨⟨⟨Z160,Z4080,Z160,Z160⟩,(R u21 Z1133 21),(R u101 Z1938 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u15 (R u12 Z513 12) 15),Z1341,(R u57 Z2076 57),Z3322⟩,⟨(R (R u15 Z749 15) u143 143),Z1575,Z2390,Z3703⟩,⟨Z970,Z1796,Z2630,Z3993⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
