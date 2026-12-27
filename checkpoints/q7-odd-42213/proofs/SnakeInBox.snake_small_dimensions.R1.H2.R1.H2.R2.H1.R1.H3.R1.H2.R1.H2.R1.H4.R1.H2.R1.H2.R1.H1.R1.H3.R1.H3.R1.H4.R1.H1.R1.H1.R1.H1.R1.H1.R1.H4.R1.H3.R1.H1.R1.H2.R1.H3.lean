import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2569907 : Store4 := (node (node (node (node (node (lf 57349) (lf 7449468943) (lf 130857387475110) (lf 123155906297886)) (node (lf 86321394720901) (lf 68723839311931) (lf 140754603065534) (lf 13422362691)) (node (lf 819742003734659206) (lf 9445602264933595545776) (lf 3522871) (lf 819742003734659206)) (node (lf 1351717) (lf 53331750363153) (lf 3187075) (lf 1351717))) (node (node (lf 11074117765) (lf 11879702697) (lf 1958123) (lf 1015843)) (node (lf 26939175854089) (lf 35738356244535) (lf 3416479) (lf 123158724870216)) (node (lf 1286173) (lf 98531217785703672605851654) (lf 3424585) (lf 1286173)) (node (lf 56628540137479) (lf 188021991850006) (lf 86871082516496) (lf 56628540137479))) (node (node (lf 13355901063) (lf 3557187603) (lf 140203773452495) (lf 12885426228)) (node (lf 10403111059) (lf 96111964126363120197550110) (lf 3424537) (lf 983140)) (node (lf 122606352326811) (lf 1925325) (lf 3539287) (lf 122606352326811)) (node (lf 828755251310133384) (lf 140202833862875) (lf 100065759117336) (lf 828755251310133384))) (node (node (lf 84122371432583) (lf 104465954168982) (lf 8389615707) (lf 126456051843126)) (node (lf 1677910023) (lf 105015642808479) (lf 3195179) (lf 1677910023)) (node (lf 106113677910161) (lf 12322920481182758518798) (lf 3342701) (lf 106113677910161)) (node (lf 4094009381) (lf 1153045214564843680) (lf 105563585773596) (lf 4094009381)))) (node (node (node (lf 1204357) (lf 11745419407) (lf 8121016393) (lf 10604183582)) (node (lf 95118293049477) (lf 35738221977629) (lf 17249067233) (lf 819267)) (node (lf 153933305790484) (lf 9445602263833815416992) (lf 3309887) (lf 153933305790484)) (node (lf 55528894341157) (lf 14027448465) (lf 3416479) (lf 55528894341157))) (node (node (lf 4764803079) (lf 106114751766697) (lf 13429720636300764741676) (lf 11274838056)) (node (lf 10035389073414974177288) (lf 35738356211743) (lf 3383707) (lf 13422755912)) (node (lf 87971467575436) (lf 1646665) (lf 3244363) (lf 87971467575436)) (node (lf 100616656707719) (lf 1646745) (lf 109960827043856) (lf 100616656707719))) (node (node (lf 13745036271623) (lf 1387137825643986964) (lf 140753462198448) (lf 15033172020)) (node (lf 29139004465171) (lf 106115691405495) (lf 3359007) (lf 15772467302)) (node (lf 122608365592731) (lf 6241787981) (lf 3318163) (lf 122608365592731)) (node (lf 483375) (lf 140202833862815) (lf 123155503644696) (lf 483375))) (node (node (lf 110512261111943) (lf 106115288719513) (lf 1711436586065690716) (lf 12214829110)) (node (lf 2080563207) (lf 1581121) (lf 3326251) (lf 2080563207)) (node (lf 106113677893785) (lf 14027448463) (lf 3309935) (lf 106113677893785)) (node (lf 11611185293) (lf 1892455) (lf 10469802012) (lf 11611185293)))) (node (node (node (lf 106662426886276) (lf 1450033) (lf 8120999977) (lf 426019)) (node (lf 9961593105864873598982) (lf 33538661785629) (lf 3187075) (lf 876611)) (node (lf 10805780631) (lf 811075) (lf 3408193) (lf 10805780631)) (node (lf 94569275629700) (lf 15101206729) (lf 3359103) (lf 94569275629700))) (node (node (lf 9597689991) (lf 12953460909) (lf 69826438291535) (lf 11275108392)) (node (lf 114910844559501) (lf 69823350956063) (lf 3522833) (lf 126458870415456)) (node (lf 103364831715468) (lf 13490512009) (lf 3178833) (lf 103364831715468)) (node (lf 127005875298439) (lf 8255152219) (lf 9664659472) (lf 127005875298439))) (node (node (lf 22541666164741) (lf 34638307581975) (lf 140753327751344) (lf 983092)) (node (lf 10182728842672787832836) (lf 106115691372703) (lf 3195173) (lf 983147)) (node (lf 8191210140627843104910) (lf 15906480269) (lf 3490145) (lf 8191210140627843104910)) (node (lf 1433773) (lf 1144036915530023070) (lf 15771828248) (lf 1433773))) (node (node (lf 92919001325701) (lf 105565532897432) (lf 1711436585126035516) (lf 109964048269376)) (node (lf 87421443301523) (lf 175926223011888) (lf 3375413) (lf 87421443301523)) (node (lf 106113677861009) (lf 14966972559) (lf 3391859) (lf 106113677861009)) (node (lf 15906218125) (lf 56631493189671) (lf 139648446742556) (lf 15906218125)))) (node (node (node (lf 2483200005) (lf 35737416605713) (lf 909419) (lf 13422362659)) (node (lf 96217938911367) (lf 106115557073053) (lf 3260675) (lf 1015875)) (node (lf 87421711769747) (lf 6912811079) (lf 3522881) (lf 87421711769747)) (node (lf 30239724216359) (lf 679955) (lf 3506559) (lf 30239724216359))) (node (node (lf 10134610055) (lf 11879653521) (lf 16040911055) (lf 11275272232)) (node (lf 7674638256168252850312) (lf 34638307647519) (lf 3326229) (lf 15033401440)) (node (lf 1288063580369010710) (lf 876623) (lf 3408215) (lf 1288063580369010710)) (node (lf 3288670217) (lf 68725987057741) (lf 86871619387416) (lf 3288670217))) (node (node (lf 40133852274697) (lf 1396149973036613654) (lf 679987) (lf 13087719478)) (node (lf 1677910035) (lf 140200686117023) (lf 3211559) (lf 1015928)) (node (lf 106113677910173) (lf 7449747535) (lf 3457383) (lf 106113677910173)) (node (lf 1417261) (lf 23623114844) (lf 86871887822876) (lf 1417261))) (node (node (lf 110512261243017) (lf 12685107355) (lf 210015244730430) (lf 12885778496)) (node (lf 100615582834823) (lf 141300197744801) (lf 3522869) (lf 100615582834823)) (node (lf 303139) (lf 53331750412361) (lf 3424633) (lf 303139)) (node (lf 4228243495) (lf 15973802150) (lf 105563719991326) (lf 4228243495))))) (node (node (node (node (lf 155655) (lf 11879702695) (lf 8121016421) (lf 10604019742)) (node (lf 95117487743109) (lf 33539064504349) (lf 140754602934462) (lf 13423370312)) (node (lf 1253401) (lf 9445602264933595545760) (lf 3211583) (lf 1253401)) (node (lf 29140078370853) (lf 12396576851988690042896) (lf 3219847) (lf 29140078370853))) (node (node (lf 1006706695) (lf 106114751783057) (lf 1941613) (lf 11274715176)) (node (lf 44531361898505) (lf 35738356244511) (lf 3449251) (lf 13422592072)) (node (lf 51129237069845) (lf 127007486189767) (lf 3490121) (lf 51129237069845)) (node (lf 88859811084653856798556166) (lf 22951804950) (lf 92368640737296) (lf 88859811084653856798556166))) (node (node (lf 13356032135) (lf 3691405331) (lf 140203773255855) (lf 548916)) (node (lf 10335994003) (lf 96114251527134608856891438) (lf 3490073) (lf 1015908)) (node (lf 122606352326807) (lf 1925327) (lf 3178845) (lf 122606352326807)) (node (lf 828759099802173576) (lf 123710025195679) (lf 105563317338136) (lf 828759099802173576))) (node (node (lf 92918464454791) (lf 101167352037526) (lf 8389615675) (lf 12214689846)) (node (lf 3691192343) (lf 140200551833775) (lf 3244331) (lf 3691192343)) (node (lf 123705863954577) (lf 14027448519) (lf 3211631) (lf 123705863954577)) (node (lf 7315234853) (lf 6913040483) (lf 13087506460) (lf 7315234853)))) (node (node (node (lf 1597573) (lf 16040583343) (lf 8121016361) (lf 10604216350)) (node (lf 112710479093893) (lf 68723839311925) (lf 17249067201) (lf 1597540)) (node (lf 1261021641035644936) (lf 1597507) (lf 3326271) (lf 1261021641035644936)) (node (lf 55528894275589) (lf 14027432137) (lf 3441021) (lf 55528894275589))) (node (node (lf 1543626759) (lf 97318390276241) (lf 15906480301) (lf 13087604776)) (node (lf 10035389090457605734408) (lf 69823350956087) (lf 3178761) (lf 13422788680)) (node (lf 103364831715482) (lf 5436416071) (lf 3293515) (lf 103364831715482)) (node (lf 127005875314855) (lf 15034024088) (lf 123154966773776) (lf 127005875314855))) (node (node (lf 22541666164743) (lf 11363464594523139899412) (lf 130857723101360) (lf 819252)) (node (lf 29139004497941) (lf 106115691405471) (lf 3490079) (lf 15436021862)) (node (lf 122606218043535) (lf 7315529805) (lf 3375457) (lf 122606218043535)) (node (lf 876591) (lf 140202699612319) (lf 10201366552) (lf 876591))) (node (node (lf 84122371432581) (lf 101717107875993) (lf 1711436586065690684) (lf 139650191573046)) (node (lf 3691241495) (lf 1441187619047702576) (lf 3178801) (lf 3691241495)) (node (lf 106113677893777) (lf 14966972615) (lf 3342703) (lf 106113677893777)) (node (lf 15906218149) (lf 7449927779) (lf 126454307012636) (lf 15906218149)))) (node (node (node (lf 1089541) (lf 35737416622121) (lf 6778593321) (lf 12214255651)) (node (lf 87420906365063) (lf 68723570810925) (lf 3195139) (lf 1597547)) (node (lf 828750302635278472) (lf 1630403) (lf 3440961) (lf 828750302635278472)) (node (lf 11544101029) (lf 14027399313) (lf 3383707) (lf 11544101029))) (node (node (lf 10134560903) (lf 11879686289) (lf 69826438291503) (lf 126455112319016)) (node (lf 6493974569610265067656) (lf 34638576148511) (lf 3178773) (lf 15033262176)) (node (lf 1302559) (lf 647245) (lf 3293521) (lf 1302559)) (node (lf 1035923583082487942) (lf 14967070875) (lf 9664692240) (lf 1035923583082487942))) (node (node (lf 40133852209157) (lf 1396149973036711974) (lf 1007699) (lf 1015860)) (node (lf 10182836931262867980292) (lf 140200686117047) (lf 3227941) (lf 1925240)) (node (lf 8191210140627843072142) (lf 129756332400780) (lf 3514795) (lf 8191210140627843072142)) (node (lf 1532077) (lf 1843297) (lf 10201530392) (lf 1532077))) (node (node (lf 110512261111941) (lf 101717040758936) (lf 2089087) (lf 123158187999296)) (node (lf 100615582834835) (lf 106115691421881) (lf 3391797) (lf 100615582834835)) (node (lf 123708011454617) (lf 16040714383) (lf 3252619) (lf 123708011454617)) (node (lf 1433647) (lf 61029808136231) (lf 92369580261406) (lf 1433647)))) (node (node (node (lf 4630683653) (lf 35737416572945) (lf 876643) (lf 819235)) (node (lf 113811198828687) (lf 105565801365676) (lf 3293443) (lf 1597564)) (node (lf 102815008792731) (lf 4899528711) (lf 3547567) (lf 102815008792731)) (node (lf 30239321546759) (lf 5570617367) (lf 3539327) (lf 30239321546759))) (node (node (lf 11208351879) (lf 12953460881) (lf 16040911023) (lf 11275305000)) (node (lf 7674638256168252833928) (lf 69823216672815) (lf 3211543) (lf 139653010145376)) (node (lf 1288063580369010702) (lf 12175328519692063703106) (lf 3424599) (lf 1288063580369010702)) (node (lf 6789194545579406164104) (lf 68725987057693) (lf 10200834072) (lf 6789194545579406164104))) (node (node (lf 40134926016521) (lf 11437260579116744491030) (lf 1666398938913718322) (lf 109963377180726)) (node (lf 30238650343447) (lf 105015911309471) (lf 3227943) (lf 17046683768)) (node (lf 123705863954589) (lf 7449731143) (lf 3178861) (lf 123705863954589)) (node (lf 3288703013) (lf 23623114832) (lf 92369446043676) (lf 3288703013))) (node (node (lf 7379382255801213173892) (lf 104466222637210) (lf 210015244632126) (lf 12885884992)) (node (lf 100615985488019) (lf 106115557171377) (lf 3359031) (lf 100615985488019)) (node (lf 319523) (lf 53331750412305) (lf 3449251) (lf 319523)) (node (lf 7449468967) (lf 130857387475110) (lf 10603749406) (lf 7449468967))))) (node (node (node (node (lf 9518817198302440767492) (lf 12819243183) (lf 6913040457) (lf 126454441230366)) (node (lf 95118293082253) (lf 68723570860085) (lf 1153061708313116862) (lf 15033172035)) (node (lf 1261021641035644936) (lf 9445602264933595480224) (lf 3244351) (lf 1261021641035644936)) (node (lf 29139809902597) (lf 14027448521) (lf 3375485) (lf 29139809902597))) (node (node (lf 1543577607) (lf 12953460911) (lf 68726792429645) (lf 100066832859176)) (node (lf 44533509398537) (lf 69823350956091) (lf 3514795) (lf 126457259802696)) (node (lf 103914386186381) (lf 127007083520135) (lf 3162443) (lf 103914386186381)) (node (lf 100617059377319) (lf 1843401) (lf 9664102416) (lf 100617059377319))) (node (node (lf 7305658333200028598407) (lf 1387141674136125476) (lf 9372022478413690945710) (lf 1597492)) (node (lf 15944596496403) (lf 96114251527134608856825886) (lf 3522841) (lf 17046683748)) (node (lf 105014032031895) (lf 1053962173398220994) (lf 3293533) (lf 105014032031895)) (node (lf 828759099802157192) (lf 140202833862863) (lf 13087473688) (lf 828759099802157192))) (node (node (lf 110510650499207) (lf 104465886920854) (lf 8523833435) (lf 15772074038)) (node (lf 2080563219) (lf 140200551833759) (lf 3260715) (lf 2080563219)) (node (lf 123708011454623) (lf 14966989007) (lf 3244399) (lf 123708011454623)) (node (lf 7315365933) (lf 106993846205060452603936802) (lf 109961632350236) (lf 7315365933)))) (node (node (node (lf 1597575) (lf 16040452239) (lf 6912811049) (lf 139648580960286)) (node (lf 112711552966797) (lf 68723839311917) (lf 17248821441) (lf 15435874371)) (node (lf 153933305790472) (lf 581699) (lf 3350935) (lf 153933305790472)) (node (lf 88255274378863047984037892) (lf 15101206733) (lf 3506557) (lf 88255274378863047984037892))) (node (node (lf 2617434119) (lf 11879686313) (lf 130307833036972) (lf 109962437656616)) (node (lf 97316510998665) (lf 35738356146207) (lf 3211535) (lf 139651399532616)) (node (lf 846764701413228684) (lf 44535120453641) (lf 3342667) (lf 846764701413228684)) (node (lf 127004935774343) (lf 1794139) (lf 9664495632) (lf 127004935774343))) (node (node (lf 40133852209159) (lf 1387141674136010772) (lf 1153052362329948336) (lf 15435874356)) (node (lf 29138736029701) (lf 140200686117051) (lf 3522847) (lf 15436054630)) (node (lf 7010483411371519295630) (lf 7315628109) (lf 3408225) (lf 7010483411371519295630)) (node (lf 876603) (lf 140202699514015) (lf 126454038577176) (lf 876603))) (node (node (lf 92918464454789) (lf 106115288604825) (lf 1711436586065559612) (lf 12885450816)) (node (lf 3691175943) (lf 175926223028284) (lf 3211569) (lf 3691175943)) (node (lf 123705863938193) (lf 13893165199) (lf 3482023) (lf 123705863938193)) (node (lf 12684992653) (lf 7449927751) (lf 10469859356) (lf 12684992653)))) (node (node (node (lf 1409359877) (lf 35737416622097) (lf 8120770601) (lf 12885426211)) (node (lf 96217938927759) (lf 68723570810909) (lf 3227907) (lf 983107)) (node (lf 1269787) (lf 1630279) (lf 3473729) (lf 1269787)) (node (lf 11544076420) (lf 15101206673) (lf 3408255) (lf 11544076420))) (node (node (lf 11208302727) (lf 106114751733905) (lf 13503516619794991923246) (lf 11275165736)) (node (lf 7674638247921714299016) (lf 69823216705591) (lf 3277077) (lf 15772418144)) (node (lf 34636696838159) (lf 876621) (lf 3342673) (lf 34636696838159)) (node (lf 1384489) (lf 14899962010) (lf 139647641436176) (lf 1384489))) (node (node (lf 40134925950981) (lf 1396149973036711958) (lf 1007667) (lf 17046683700)) (node (lf 1237015) (lf 106115691307167) (lf 3309861) (lf 1015915)) (node (lf 88521357631641) (lf 1695823) (lf 3539297) (lf 88521357631641)) (node (lf 1532079) (lf 193520556802128) (lf 10201563160) (lf 1532079))) (node (node (lf 92919001391241) (lf 105565532782744) (lf 210015244730478) (lf 12885721152)) (node (lf 87421443301511) (lf 141300197744829) (lf 3424565) (lf 87421443301511)) (node (lf 123708011454609) (lf 8781650092566125265038) (lf 3375481) (lf 123708011454609)) (node (lf 4228259887) (lf 13208364209366475784230) (lf 10603626526) (lf 4228259887)))) (node (node (node (lf 4630814725) (lf 11215841098488869093392) (lf 1007723) (lf 15435874339)) (node (lf 927837190414786694) (lf 103916332482716) (lf 3326211) (lf 17046683715)) (node (lf 120407194837147) (lf 6912860231) (lf 3227975) (lf 120407194837147)) (node (lf 56628540153895) (lf 22951903302) (lf 83572547584016) (lf 56628540153895))) (node (node (lf 13355835527) (lf 3691421747) (lf 17114718415) (lf 139649252048936)) (node (lf 1204243) (lf 69823216672799) (lf 3375385) (lf 15435874404)) (node (lf 1288063580368977934) (lf 1695949) (lf 3473751) (lf 1288063580368977934)) (node (lf 828759099802173604) (lf 12839366271999406604316) (lf 92369177608216) (lf 828759099802173604))) (node (node (lf 40134926082057) (lf 855785096552431766) (lf 3080313) (lf 123157516910646)) (node (lf 2080579607) (lf 140200551866551) (lf 3309863) (lf 17046683772)) (node (lf 88521357598865) (lf 5302181903) (lf 3244397) (lf 88521357598865)) (node (lf 4094042157) (lf 193520556802128) (lf 10469408796) (lf 4094042157))) (node (node (lf 1155085) (lf 1548349) (lf 1720444884832075838) (lf 12885917760)) (node (lf 100615985488007) (lf 141300197728441) (lf 3424567) (lf 100615985488007)) (node (lf 417827) (lf 53331750395977) (lf 3506553) (lf 417827)) (node (lf 4228243471) (lf 15503769766) (lf 13087522846) (lf 4228243471))))) (node (node (node (node (lf 1106053) (lf 12819226791) (lf 6913040425) (lf 10604077086)) (node (lf 112710479126669) (lf 35738221977645) (lf 140203706269886) (lf 15033983072)) (node (lf 1261021641035644936) (lf 9445602264933327044768) (lf 3277119) (lf 1261021641035644936)) (node (lf 55528894308389) (lf 15101206735) (lf 3391869) (lf 55528894308389))) (node (node (lf 2617319431) (lf 11879702673) (lf 68726792429613) (lf 105564391079976)) (node (lf 10035244958226898321416) (lf 35738356211759) (lf 3547567) (lf 13422649416)) (node (lf 846764701413228684) (lf 927851487757353094) (lf 3195211) (lf 846764701413228684)) (node (lf 127005338443943) (lf 1843353) (lf 100065222246416) (lf 127005338443943))) (node (node (lf 1122313) (lf 1387141674136125460) (lf 17248936113) (lf 13422362676)) (node (lf 29138736029715) (lf 96114251522628260181950494) (lf 3244315) (lf 15435915366)) (node (lf 122606218076311) (lf 1679437) (lf 3342685) (lf 122606218076311)) (node (lf 483373) (lf 123710025097375) (lf 109961363914776) (lf 483373))) (node (node (lf 92919001325703) (lf 106115288719529) (lf 8523833403) (lf 12214796342)) (node (lf 3691175955) (lf 140200551768223) (lf 3309867) (lf 3691175955)) (node (lf 88521223381137) (lf 16040730831) (lf 3285391) (lf 88521223381137)) (node (lf 12684992677) (lf 7315693605) (lf 123155772080156) (lf 12684992677)))) (node (node (node (lf 1597587) (lf 8781505959783715618958) (lf 8121000009) (lf 11274616867)) (node (lf 918828891648401540) (lf 68723839311901) (lf 3162371) (lf 15436636262)) (node (lf 153933305774088) (lf 680003) (lf 3375425) (lf 153933305774088)) (node (lf 95119098552453) (lf 14027432081) (lf 3539325) (lf 95119098552453))) (node (node (lf 4765048839) (lf 106114751766673) (lf 1957999) (lf 123156577386536)) (node (lf 114908697043081) (lf 69823350956079) (lf 3457297) (lf 15033204832)) (node (lf 103364630364300) (lf 12101424440460528091144) (lf 3359055) (lf 103364630364300)) (node (lf 127005875364007) (lf 6241869907) (lf 126453501706256) (lf 127005875364007))) (node (node (lf 13745036271621) (lf 1499191) (lf 140753461969072) (lf 876596)) (node (lf 29139004465157) (lf 106115691372719) (lf 3178789) (lf 139653412798566)) (node (lf 8191210140627843104918) (lf 15906513101) (lf 3440993) (lf 8191210140627843104918)) (node (lf 10994736881380318609442) (lf 1144037465621479630) (lf 10201423896) (lf 10994736881380318609442))) (node (node (lf 110510650499205) (lf 105565532897448) (lf 14020088513050138345532) (lf 13087801408)) (node (lf 84022336846697872777953286) (lf 175926223028272) (lf 3244337) (lf 84022336846697872777953286)) (node (lf 123708011454621) (lf 16040845519) (lf 3359091) (lf 123708011454621)) (node (lf 15906349229) (lf 6912794663) (lf 10469965852) (lf 15906349229)))) (node (node (node (lf 2483101701) (lf 35737416605737) (lf 893035) (lf 548899)) (node (lf 113810124972175) (lf 106115557187741) (lf 3252619) (lf 1597560)) (node (lf 10404369013426366930962) (lf 5302198343) (lf 3506497) (lf 10404369013426366930962)) (node (lf 1368103) (lf 745555) (lf 3441023) (lf 1368103))) (node (node (lf 13355786375) (lf 12953460905) (lf 17114718439) (lf 15771959336)) (node (lf 7674638256168252850316) (lf 69823216705567) (lf 3293461) (lf 15033368672)) (node (lf 10551816850382935736334) (lf 745551) (lf 3359063) (lf 10551816850382935736334)) (node (lf 22542605918217) (lf 68725987057755) (lf 85772107743256) (lf 22542605918217))) (node (node (lf 22541666230281) (lf 1396146124410372118) (lf 811091) (lf 105565330604086)) (node (lf 30238247673875) (lf 140200686117039) (lf 3326245) (lf 17046683755)) (node (lf 88521357631633) (lf 5436465223) (lf 3228003) (lf 88521357631633)) (node (lf 128655344124076) (lf 193520556802128) (lf 139648178307096) (lf 128655344124076))) (node (node (lf 110512261177481) (lf 4228358203) (lf 1720444884832075838) (lf 126456722931776)) (node (lf 100615985504407) (lf 141300197744817) (lf 3506485) (lf 100615985504407)) (node (lf 8264866511433774596240) (lf 1712209) (lf 3408249) (lf 8264866511433774596240)) (node (lf 7449485359) (lf 15973802182) (lf 100066161770526) (lf 7449485359)))) (node (node (node (lf 11074084997) (lf 106114751783081) (lf 1941739) (lf 983075)) (node (lf 927837191354310790) (lf 1564735) (lf 3350935) (lf 17047249022)) (node (lf 120409073885339) (lf 6912794631) (lf 3342663) (lf 120409073885339)) (node (lf 56628540203047) (lf 22951903254) (lf 85771570872336) (lf 56628540203047))) (node (node (lf 11208417415) (lf 3959857203) (lf 17114718383) (lf 12214255668)) (node (lf 1543675923) (lf 69823216607263) (lf 3408153) (lf 1925220)) (node (lf 10551816850382935736334) (lf 1794253) (lf 3490135) (lf 10551816850382935736334)) (node (lf 792726454291169416) (lf 12839492372788972978204) (lf 10200973336) (lf 792726454291169416))) (node (node (lf 79791760605864921497911300) (lf 104465954168998) (lf 8523849851) (lf 12214632502)) (node (lf 30238247673863) (lf 140200551866527) (lf 3162411) (lf 30238247673863)) (node (lf 106113677910169) (lf 7449731087) (lf 3309933) (lf 106113677910169)) (node (lf 7315267629) (lf 15101321377) (lf 100066027552796) (lf 7315267629))) (node (node (lf 24740152582149) (lf 35738222026805) (lf 140754603065566) (lf 139650862661696)) (node (lf 711652314142883974) (lf 7121298999747529801888) (lf 3506487) (lf 711652314142883974)) (node (lf 811043) (lf 53331750395921) (lf 3539321) (lf 811043)) (node (lf 7449600047) (lf 130857387475110) (lf 109961766567966) (lf 7449600047))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe7236fc3190739 0x15ec2a746e1863a 0x1b8e1ec854f8982 0xaf4372c45f08f1) (w 0xb3416b81d68dcf 0x1ba62298478859b 0x12f425485370745 0x164c29b46eb821a)) (q (w 0x13ee2c984fa8ddb 0x16242c346ef897a 0x11a4379c54d0de3 0x10941dc86f587b2) (w 0xe7c37684bc8def 0x11e422a82548df3 0x128c252859709fe 0xe7a251c53b0a7e))) (q (q (w 0x8f412a46fb88b2 0x164237fc0eb0dfb 0x11e42c287018b26 0x91a381c45f08da) (w 0x116414487058196 0x1c2606e83a28e0f 0xb2e16582d503ad 0x191a385c3a90d51)) (q (w 0x164c2ba470d8752 0x19ea387c45d0b22 0x1c4635b860902ca 0x149a389c5890a21) (w 0x9b431c45278b06 0x164c2a547158cf6 0xf6c38cc5910e2f 0x12a42b7845a8e37)))) (q (q (q (w 0xe9c1d486a08adf 0x13d62bd84f48e3b 0x98238fc4fb09e1 0xea4338472185ca) (w 0x189c13586568e47 0x9a413686248e4b 0x99c2e147258e4a 0x1c9639285c10b7a)) (q (w 0xe7438bc7170a6d 0x1ca62a985508e4f 0x1c4c279472b8a2e 0x1cbe22984748e5b) (w 0xaac23c4731873a 0x1cd62c9850e8e67 0x176239bc4030d5d 0x12ec077473982d2))) (q (q (w 0x12ee27d850e81df 0x75a39dc1550299 0x8f4124473d8452 0x1174252857c8e7f) (w 0x152429544a58aa2 0x15460e7833b09ce 0xd761ae835f0e61 0xd7e0af82d9060d)) (q (w 0x13a60e7849f09d1 0x1cc627985890aed 0x1d0e39f874188ba 0x1d16311826b0c7d) (w 0x423a3c58909e5 0x154c27b46978d2e 0x1d2e0d583fe8e93 0x75a3a6c1a504b9))))) (q (q (q (q (w 0x1cd42c8474f85ba 0x1cd639682f08b23 0x15e23a8c2370389 0x1d5628987538af6) (w 0x73a3abc46508f1 0x6b40e144e789ce 0x1d6e0d582628eb3 0xe7a3aec237060d)) (q (w 0x17f4008475f8dd2 0x1d860f584488bfb 0xbb23b1c2370385 0x13d42c544bb8976) (w 0x162e2bd858a89eb 0x161a3b2c3bb08d9 0xecc1e747138e26 0x54c0a6836b0ecf))) (q (q (w 0xcec293856286d7 0x15ec29d4527886a 0x14862bd85208a77 0x13f62cb857b09f9) (w 0x16723b4c47904a6 0x15cc24a459d80b6 0xf523b5c00509c6 0x1bcc236476d8772)) (q (w 0x9123b8c3dd0edf 0x8f41294773847a 0x1dde38c84788eeb 0x14fa24ec49f0939) (w 0x14fe27f849f8aa6 0xf723bcc45f08d9 0xb2418146f38de6 0xf6439582ec8ef7)))) (q (q (q (w 0x1c9e39383d88efb 0xbb23bfc27d0609 0xf62396c2470e5a 0x14fc1d1476f8ede) (w 0x148e2a985228a7f 0x1122262c4a70989 0xa6416547818846 0x1e0e0ac8309060e)) (q (w 0x125624b84950009 0x125e10382030601 0x1124227834f0859 0x1e1e08d814e8f0b) (w 0x15aa3c4c0570219 0x108c225478b89d2 0x140625385008f1b 0x13e2096c11b0259))) (q (q (w 0x1dac0e744a7894e 0x138e27181ce89f3 0xed2294c5290675 0x1dae1e583b5823a) (w 0x1e3e2798589097d 0x11e23c8c4550e65 0x1bbc086479388aa 0x124424780048ddf)) (q (w 0x124606a83a2891f 0x1306289857b0981 0x7fc21a82a50f15 0x95a289c47508f2) (w 0x152c1ec457b847a 0xe8422c82568f17 0x1e5e22c83a08f2b 0x43a3ccc2e5090d)))))) (q (q (q (q (q (w 0x464095479b819a 0x91c22a846c8f3b 0x161e25084f30b0e 0x1d262618749048d) (w 0xf6a044c0890261 0xe723cfc3a30e2e 0x128429b84f30e0e 0x128625e84bf0952)) (q (w 0x30a0dcc1b905e1 0x6ac31344a98232 0x128408744f38cae 0x47409544a18196) (w 0x189e14a876e8a6f 0xa6a3d0c37d07a9 0x82404e427984f2 0x86e10d82f0813b))) (q (q (w 0xbc214dc4530739 0xac423c47a3851e 0x113c1a784488f4b 0x1e9e18c83a2869f) (w 0xc0c184822f0599 0x1eae04a80b88f53 0x1eb6004800701fd 0x16a23d7c0850261)) (q (w 0x75a2d4c05d00ae 0x15423d8c2970532 0x1ec23d9c4310866 0x1ed61838309059e) (w 0x8940eb87b10ef5 0xb2a3bdc7b50462 0x1ede18183090462 0x97a2acc56d0ab1)))) (q (q (q (w 0x162c2bc47b9835e 0x15d22c5c46d0af3 0xb240eb47bb8dda 0x1efe08d827a8f7b) (w 0x4aa3e0c2d304bd 0x102c35247c38236 0xdc1fe47c5882a 0x127624e80048f8f)) (q (w 0x2e23e4c09502a5 0xb8c3a747cb8126 0x24003810085c7 0x40628d85188013) (w 0x4c228cc3950175 0xb2c183474f8042 0x75414e47cd82ca 0x146c26641d583a2))) (q (q (w 0x133622f8476853b 0xbba3d2c45f0f49 0x19a23e7c45d0eaa 0x120a3e8c60b01d6) (w 0x2723e9c1d705be 0x1084222403b8076 0xc9e1898326813b 0x10a220fc41f0859)) (q (w 0x5ec0d14429882e 0xc8618683208347 0xf92216c4190869 0x5e40c643e58836) (w 0x10d60348758831b 0x1eca222c3bb0c4d 0x126c00246278832 0x124e24980048937))))) (q (q (q (q (w 0x73a002c4990009 0x13840e7449989be 0x73e27281ce89bf 0xcea270c5250675) (w 0x14b419d44e58a56 0xd8629783608677 0x116a1f2c55707c9 0x164c264445b8ae2)) (q (w 0xd862c983608993 0x12ba22dc58908b5 0x154c26144af8ada 0x132e2a984ca8987) (w 0x1262258c51b0961 0x160427044998b02 0x13462c184d089c3 0x137a249c5830925))) (q (q (w 0x15cc26944df8b06 0x136e2b984da89a7 0xf9228dc5730a39 0x159c00243e58ae6) (w 0x73e2b381ce800b 0x14ca25bc549096d 0x15242a2451d8a92 0x126e2a4849a8a4b)) (q (w 0x142a272c54909c9 0x143426b450b8a1a 0x12e628684b889af 0x42286c6930021) (w 0xc4c008430b8616 0x14ae31580108627 0x42296c68b0021 0x19bc008452f8d06)))) (q (q (q (w 0x151634d80108a67 0x422a4c69f0021 0x1a3c00845538cb2 0x159e2e280108aaf) (w 0x422b6c6870021 0x178c00845718c8a 0x3e00783448023 0xd12005c00b0689)) (q (w 0x5fc1f2400d801a 0x105420886a282ff 0x90411f84f8868b 0x934123818507cb) (w 0x34007869689f3 0x1a5a2b9c6d30016 0x9522c0c0f901e6 0xff22c1c2a901d6))) (q (q (w 0x140412a45898356 0xb8c13045938b36 0x178e21b84488b8b 0xe8c1cc831b0929) (w 0x8f42c1462b873e 0x1ab420786c48c8b 0x197c207865a8cb3 0xa2c14785dc8cdf)) (q (w 0x191c207864a8d07 0x1b0c20786aa8c8f 0x1a2e3aa845c8d0f 0x3e607c80f30ae1) (w 0x912347c2d7060d 0x8bc3de46938e6a 0x1a6e18483030446 0x1a7e117822303ad))))))) (q (q (q (q (q (q (w 0xbfa39ac0d70929 0x1c641ec4755853e 0x1ece12182548eb3 0x1ef633582d90bed) (w 0x1ef416882d30c19 0x1f5622c82548f7b 0x95a002c0050969 0x1bc05d44b58336)) (q (w 0x1943e5406f8102 0x1f2e16c830480cb 0x1cd23ebc2b708f1 0x36c12a40df81be) (w 0x166c14e81388e6b 0x107423586d48fb3 0x73c28347db882e 0x11a23eec277058a))) (q (q (w 0x118c23647df883a 0x1bc03286968fc3 0x7d40fb84768fc7 0x1f2e24587ca83ef) (w 0x14c2275c49909d5 0x1f7a298c38309c2 0x77423847df882e 0x1f9614087e083bb)) (q (w 0x34a3f3c1610f95 0x5643e54005800a 0x1fa6262857e81a7 0x113a277c49509dd) (w 0x106423a47eb886e 0x122c36e47ed883a 0xd6423a47ef8cfa 0xa9417647f187b6)))) (q (q (q (w 0xa0415182ec8fe7 0x3c006852c8feb 0x77c0ee47f78016 0x121e21b848683bb) (w 0x95a3fcc5650859 0xe2405b40db81b6 0x157c21447fb812e 0x15ac21647fd89ca)) (q (w 0x1fce14087f28fff 0x2006109821709cd 0x200e287870108f1 0xb1a3f1c1570fc5) (w 0x40417642c78a0e 0x200e40182ec8a0f 0x13ec380879104a9 0x8c416684808f23))) (q (q (w 0x1bbc12c48058916 0x201421b834e84b3 0x15ca377c48b086e 0x1b9a403c3850716) (w 0x1d64372480989fa 0x202e22f876e8eb3 0x412406c72b07b1 0xdfc1ee41058986)) (q (w 0x20461dd83d8901f 0x204e118822503ad 0x153e087854f07b5 0x95240ac23b0611) (w 0xbc240bc50f09f6 0xaac3c847138e26 0x1e4428782ee8f23 0x1c6423a47918556))))) (q (q (q (q (w 0x117c23a481987b2 0x2076207862c9037 0x94a275c4eb0439 0x95a40fc2a7033e) (w 0x138c24d80df0342 0x2074318482189ce 0x129625283d8903b 0x70a411c4030c65)) (q (w 0x10dc22548258422 0x20a610c82f0904f 0x20ae33a840f0ce1 0x15f2416c28b08d5) (w 0x156c214482f8e52 0x20ce1c083da9063 0xe61b88039013d 0x1f1a402c4371009))) (q (q (w 0x114c1cf47c7806a 0xf6438b839e906b 0x20be41783da906f 0x1c0a41cc45f0889) (w 0x532381c3bb052a 0x1024319483b812a 0x114c41b483d8c5a 0x122c1af483f8ede)) (q (w 0x1bce37984709083 0x2d2421c06b0225 0x5dc01c80ff0066 0xfc0d940398286) (w 0x3fe3bb83d8816b 0x18ac06c80e10939 0xd820a1c5290676 0xe5c41b417786ba)))) (q (q (q (w 0x774178435d876e 0x1c3c23b41dd851a 0x38c1d0436188be 0x1eee3dd845c8eef) (w 0x95422e84fb0ae9 0x32c0844845847a 0x212615584a2908f 0xe72425c43f0909)) (q (w 0x11742ba884d8dda 0x1172427c30f061a 0x213c34a48518aea 0x21561ca83e090a7) (w 0xc8e220832307ed 0xbb2220c43708fd 0x15fc22e48578516 0xc3c18683a090b3))) (q (q (w 0x10f41e2848490b7 0x217e2be845c90bb 0xe72430c23706bd 0x1bb4431c30f061a) (w 0x10f41e6848490cb 0x21a62bb845c90cf 0xbb239ac23d0e69 0x28c0864817902e)) (q (w 0x21b622f873290d7 0x432437c2bd0e69 0x8f4123487180b2 0x21d616582fe90e7) (w 0x217e08684c310bd 0x1cce22f870f0e65 0x952345c68b05e1 0x38c43bc23d0556)))))) (q (q (q (q (q (w 0x21ee145824490f3 0xe3c43ec0870175 0x22061c2844e90ff 0x13aa441c23d0e09) (w 0x642275c6910c2e 0xb94132419183d2 0x221603981c08c2f 0x1cf2443c6fb04ad)) (q (w 0x10dc1ff473d843e 0xad415d855087ff 0x38c37d82549113 0x91a445c6ed09f6) (w 0xa543b243e587ca 0xa4c236476588be 0x3b425a818c911b 0x139c271849b09a6))) (q (q (w 0x9140f18470911f 0x224637887470526 0x1bb412b802f0741 0x3b42bf85750a02) (w 0x2256155875e9127 0x5e60bc817d10f5 0x1ba243dc3a90c31 0xac43dd839f0e1e)) (q (w 0xeec147876e8e1f 0x22663f4810e912f 0xe7a387c0dd0e1d 0x15c087472f8e5e) (w 0x227622e861e9137 0x186a44fc4fd08ed 0xe041ee48a1881e 0x122c21b87849147)))) (q (q (q (w 0x21d60af8874914b 0x187a3aec2d30eb9 0x184243dc87b1142 0xcc43b1417982f2) (w 0x187430781ab0b12 0x185430d84030822 0x187c30c874702f2 0x186a198c61f1142)) (q (w 0x99c307861f0822 0x1d1c0bc86150662 0x13ec2ba889c82f3 0x5e430980e304ae) (w 0x5f40bd887b0b76 0x5ee21e888082f3 0x5e630f817910d1 0xbb20bec7410489))) (q (q (w 0xd241df43318562 0xa6e1ab829a877f 0x5e431045898fe2 0x5fe188817e82f3) (w 0xe2188c23b0fcd 0xd04377403987be 0xe608880388683 0x44620584110d79)) (q (w 0xf7e31c80770b61 0x102e31c80690d2d 0x171a2ddc7c51079 0x21522cec5a90b3a) (w 0x14742af45a98912 0x13ec37688868a3b 0x87427584ee8abf 0x38c08544eb82f2))))) (q (q (q (q (w 0x183e35f87f689df 0x18f2308c0d9073d 0x90c12b46138822 0x1c5c1d1424381ce) (w 0x1866217820e8c2b 0x117230dc38d07c1 0x374397458b8b16 0x187e06e839e8c3b)) (q (w 0x432310c51f0641 0xd241ec46ef81ba 0x5e4289434987b6 0x189e0bc86268a27) (w 0x123a27cc17909f1 0x5e4249448f82f2 0x12760bc849c8927 0x126a24ac1790929))) (q (q (w 0x5e4273449b82f2 0x13a60bc84e889cf 0x1262271c17909c5 0x5e426f449982f2) (w 0x73e0bc81ce89bf 0x1542315c1790c55 0x5e4400455182f2 0x160bc80048e2f)) (q (w 0x37a3a0c1790fb9 0x5e441040df82f2 0x50e0bc81428f8b 0xf923eec1791111) (w 0x5e444743e582f2 0x1f9e1bc855082f3 0x1cb615887930e59 0x68a3fbc3490675)))) (q (q (q (w 0x127226ec49b09ba 0x32409c813b0056 0x150c1df80cf0246 0xd241ac833b09c2) (w 0x132420c83d907b6 0xae28b87290a1e 0xaa091c49b09cd 0x1cb4176850f10ca)) (q (w 0xac423d86e50eae 0xac283859a8057 0x123c255402b8562 0x126c26a405f80be) (w 0x342b64139831a 0x4ee35a800f0016 0x1c5a158c49d0675 0xefe17682f10542))) (q (q (w 0xb642e086ff0b71 0x1dd2255c29f05a6 0x67c21982bb113e 0x4bc0a081308993) (w 0x70c03985668283 0x7c0de4435886a 0x150c1de45078386 0x6409c44e189c2)) (q (w 0x2ca09cc245048e 0x150e035869f0106 0x115422f82470ca9 0x124c07746b588da) (w 0x8f4071825481df 0x1d5e18a83fa8e5b 0x10841fc804307ed 0x97c05a82608087)))))))) (q (q (q (q (q (q (q (w 0x10e0218326816b 0xe8a400c0e30abd 0x1274310482181c6 0x99418a84908c43) (w 0x95c22c87768923 0x15d428086ed107b 0x1994071845d0afe 0xfdc0cb81ab062a)) (q (w 0x116a332c42107f2 0x39c1cf48558732 0x18dc20886be90cb 0x38c3c846378da6) (w 0x1c043c982528f23 0x1e4e2bf85750a02 0x10a3eac7d50eed 0x10841fb40438686))) (q (q (w 0x19941d485d08687 0x18dc1a180430da6 0x10c20186c88087 0x1b7a021c6d30d7e) (w 0xd0e37687010dd2 0x992210c1850489 0x1cb22e8c29f01aa 0x117c23544bb8976)) (q (w 0x1bec2c9847a8c6f 0x199607182ab1092 0x164a35fc80d05e1 0x1b2625185938df6) (w 0x1b4e15580e310da 0x1f12406c1870489 0x1172424c0cd018e 0x8fc122482f905e)))) (q (q (q (w 0x21ee218847490d3 0x12a22adc4990ab5 0x66c24a488181f6 0x38424e419b89c6) (w 0xa14235488981b2 0x99c183488f88c6 0xa4013883c913b 0x137c26c489f81c6)) (q (w 0xa9427348a18346 0xb4444e48a7855e 0x11361ca844c913b 0x22a62ba87010dc9) (w 0x1bec2c148ab88ba 0xee4407458381d6 0x22be0768494915b 0x342458c2a109c5))) (q (q (w 0x42a459c48f0966 0xe8245ac04b01c2 0x22de444849d063e 0x206a1d8c3b10add) (w 0x22ee1ce88b986b6 0x12122d4c3c90b51 0xf24242c2e50912 0x109c23548bd886e)) (q (w 0xd8614f8360917f 0x11aa460c5030589 0x62412648c388c6 0xa3445f48c5850e) (w 0xa0614088c2918f 0x230e13482d304c1 0x98416482cf03ad 0x106c2b748c98086))))) (q (q (q (q (w 0x119c3eb441b883a 0x1196232833a8adf 0xb8a3ebc0930089 0xa1443442e38086) (w 0xa8c15684e290d3 0x2460fe80908547 0x932010c0210321 0x12020c8c1830522)) (q (w 0xb4c24141fd886e 0x1ece07387b29197 0x75a166c0430599 0x10c16541d78086) (w 0x1e0e02187828597 0x1ec23c2c0430f09 0x10c3da47b18086 0x1ede02187b68f6b))) (q (q (w 0x1f4a3e6c0430f99 0x10c2e247d38086 0x2e021800a8b8b 0x1ea234dc0430d35) (w 0x10c34f47a98086 0x36021800c8d3f 0x204a007c043001d 0x10c40248138086)) (q (w 0x1dee021877a900b 0x21d239ec0430e79 0x10c45248758086 0x10e0218542914b) (w 0x3be42980bf01dd 0x139a2a1c00b0ae1 0x10dc1fb48cd854e 0x227611b889c919f)))) (q (q (q (w 0x17d2468c23d1125 0x108c2f1486190c2 0x3c00685428bc7 0xc2411482cc8a87) (w 0x3c29548d38606 0x57c39c48d58016 0xc0c164873c8e73 0xb9c42548d78612)) (q (w 0xb9e17381d69097 0x139a46cc4550489 0x11b246dc27f050e 0xc6c1d048dd91b2) (w 0x5540ae859e91bf 0x17640b385a08b3f 0x304095459f8b3e 0x2ce04a80b28b43))) (q (q (w 0x75a470c0490219 0x238e0df8221045a 0x75a472c0dd108d 0x3a446f48e78236) (w 0xb8416d81d691bf 0xa1c0c4824491d3 0x235600688d491d7 0x68a476c2c903ad)) (q (w 0x90c3d988ef83f2 0x23ce0d5825e91e3 0x23b247ac2290595 0x78c12248ed859e) (w 0x23e61c383e091ef 0x75a47dc48d0ef5 0xbaa3c3c8e90f0e 0x136c29441f783ee)))))) (q (q (q (q (q (w 0x3f407d869685d7 0x1d36476874c89b7 0x23f607880f50d2d 0x15ca47fc0e30211) (w 0xf2c2b94901878e 0x14b407886029207 0x1f340f38308920b 0x7ec23b47cd82ca)) (q (w 0xf041e2857283f7 0x240e1e6890288ef 0x1ec414c843f0f09 0x7de15781f6887f) (w 0x422483c42f07f5 0x65c12b49098f1e 0x24360a2812a9217 0x1cb412b81f90e81))) (q (q (w 0x156e2ad84288e83 0x1142487c4950545 0x474094438b8716 0x234e3d888d29223) (w 0x244e0b487b10611 0xc1a469c16911a5 0x5a446982d7043e 0xc7c18e82b091a7)) (q (w 0x48e0d081228563 0x1002483c315120d 0xa844664401864e 0x24560278888919b) (w 0x93248bc8e904c9 0xa7c3bf4919802e 0x45e08b813e8eff 0xc0a09fc0dd0211)))) (q (q (q (w 0x23d60ac878311ea 0x2d201ec03d064d 0x93205ac25f092e 0x1e3c0854327894e) (w 0x246e21c844e892f 0x1b0248ec09903ad 0x104435744138826 0x248639e81c2923f)) (q (w 0x172a309c6130d89 0x104431149238822 0x1ea492c64b0c47 0x14ba493c5070066) (w 0x24a6007800b001a 0x246a495c78f0499 0x89c3d54385870a 0x47404685728f57))) (q (q (w 0x241a046c12b0262 0xb7c173491b832e 0xb9e18a86ea85bf 0xf6a130c8e904c1) (w 0xf2c46a492d86f6 0x12e025810c925f 0x912498c23f0aa1 0x18434b49338306)) (q (w 0x2641068400926b 0x58c2d440998136 0x58e1cb861e8137 0x235a200c30d0c41) (w 0x5bc47d45a984ce 0x1d76245875c8c43 0xac2469c26d11a5 0x82404c42b1861a))))) (q (q (q (q (w 0x82613688608133 0x10fa186c00311e1 0x1fb4289443f8916 0x1d76133875c8a27) (w 0x43a021c1710085 0x20426d486180b2 0x23c61e1890091af 0x1e1e47487c90f0d)) (q (w 0xf823e4c11d029d 0x43247dc15b11e2 0xd143164901913e 0x4444118630926f) (w 0x208e49185bc8223 0x11ea40ec3451039 0x1bb41ce87931236 0x1b3a3c9c5750e02))) (q (q (w 0x193249cc6c50806 0x1ac249dc64b0806 0xc541fe47378e6e 0x42249ec6ed073a) (w 0x17323f4c45d0fd2 0x1a9249fc5cb0806 0x1af24a0c40f0806 0x1af64a086a30812)) (q (w 0x6ac4a0c2e304bd 0x71c13f81389287 0x251e19683da928b 0xe6406c86f90211) (w 0x9340c583e48df3 0x3841cf4949918a 0x253645382ec9297 0x113a3dac16b0f69)))) (q (q (q (w 0xe9435b494f8876 0x16262c483da92a3 0x54a4a9c0810261 0xd9405c4955812e) (w 0x6524abc09702a6 0x141e0de850703d6 0xfea0e7c1cf058d 0x11d414f842f0922)) (q (w 0x1bb449e84530dd2 0xa4427342c78e02 0xb1c42842838506 0x124611f82468523) (w 0x1c041d189070e5d 0xe6426e49078dda 0xe6420d84de927b 0x9dc0d184dd09b2))) (q (q (w 0x7e400b889f03c2 0x1cb412b84ef10e6 0x140426284a70dda 0x1d0c22e857f0aea) (w 0x7860718853047a 0x157c13bc91b0e5d 0xaec49e441b9042 0x1bb4445855f073e)) (q (w 0xbc248dc0e310a6 0x24f6143824d03b6 0x38c37687010835 0x83c47381508837) (w 0x12ea1b3c36706ca 0x1ba43c944bb8552 0xe8a3c9c5750e02 0x3b412b8959805e))))))) (q (q (q (q (q (q (w 0x18ac1ad87f892b7 0x1baa3fcc3a30e5e 0xeaa4aec04d0636 0x384025495f87a6) (w 0x2576070895c8097 0x1cbc1cf81ff0dd1 0x106c2ba46e98ff2 0x38c44a47f988ba)) (q (w 0x1374013810c912b 0x61c0c1817892c3 0x157c4ac891a8307 0x1ba248dc6ed01c6) (w 0x1c5a374c6ed0e02 0x256617882ed054a 0x60e429823d0305 0x13724b1c89f09b9))) (q (q (w 0x242a468c8d103f2 0xe5c1cf490b847a 0x22ce42988b292cb 0x3a624a80e90c55) (w 0xe7a432c39910c9 0x3be45980ef0732 0x259e15d81990ee9 0x1ffa25ac0ed0969)) (q (w 0x33c24d47ff89d2 0x157a141c2830192 0x1e3c439419d833a 0xae445049698212) (w 0x157c1f783a292d7 0x9b4180496d8dda 0x1d24084496f846e 0x1d2611e80e30196)))) (q (q (q (w 0x1d1c37686fb048d 0x211c4b8c4bf097a 0x1aa2423c0dd0196 0x101c3604973881a) (w 0x25c64b88108880f 0x18b20cec0eb0339 0x3ac1d1819d0632 0x14fc37f419d8dda)) (q (w 0x54a29fc2bd01d6 0x2544ab814d0ece 0x13ec37685828ecf 0x16c402c86a88b07) (w 0x3ac07185b892af 0x24ae495810e92eb 0x1c724bbc3c10881 0x219a4bcc6af081e))) (q (q (w 0x38c4b4486785b2 0x1bb418a87d492d3 0x65c25e83fb09f6 0x9660718259021a) (w 0xbba3eac2b509cd 0x164c3af497b8426 0x128e15e80eb0946 0x1e2a2c9c3a90b79)) (q (w 0xabc4bd475f8b06 0x25ee43288b28f17 0x3a631580e501d1 0x2222315c0610225) (w 0x1443cd497d80a2 0x1c04376858880a3 0xd161d483448b13 0x11d623a81ff0859))))) (q (q (q (q (w 0x11ea113c2270ecd 0x64459447b857e 0x22be07388ae92ff 0x12724c0c2a109bd) (w 0xe8a4c1c0cd018e 0x1962196c3db065a 0x258c08646598752 0x1314376825712c7)) (q (w 0x15fc2ba82a70a02 0x117442280cd018e 0x2616071823d03c2 0x133c24786910931) (w 0x8fc12080e1031a 0x42449e824d03ea 0x32c34582ed048e 0x129c26281010512))) (q (q (w 0x43a267c45d0afe 0xa2406584cf1232 0x11742bf84a7098a 0x2484164825e899f) (w 0x24861d285ba9233 0xe8a4c3c3a50d79 0x18424c4c0e1063e 0x8fc4a246118732)) (q (w 0x262e1e383e0928b 0x22ca13dc2c904f5 0x101436048b3817e 0x119c15a8478931b) (w 0xb4c24581fc88cf 0x26460b683e0931f 0x19e24c9c5791059 0x66a4cac64f105a)))) (q (q (q (w 0x60c122419b8332 0x60e11e8501094e 0x11ba44ec48d1139 0xf04465446f8f02) (w 0x1d2614a87488783 0x4223c0c2951105 0x138a441c10d002a 0x2ea0eec1dd0fca)) (q (w 0x24ca3f2c3930466 0x25ec07748cb8526 0x24ce1db833a81df 0xaa4cbc3d90692) (w 0xeec3be49998516 0x22760b2889c9337 0xf620bec28b02f9 0xd3427046158c2a))) (q (q (w 0x126c1cb894a89c3 0x33406580c7077a 0xa2c40b45258a4a 0x11542c5494b847a) (w 0xc5c17581a2933b 0xbae24484408347 0x1b6a1d0c4530741 0x31c249499f8946)) (q (w 0x1d1c37888dc8927 0xdf61be876c91bb 0x4323b6c8dd0a99 0x1e3e07187730f1e) (w 0x13724d0c3790f3d 0xb408649a3818e 0x77c34549a5809a 0xa7c37e41e583ca)))))) (q (q (q (q (q (w 0x1d8c023885e934f 0x184c49c82670356 0x304093461381aa 0x32c14a824c824f) (w 0x1bb437d82449273 0x11742bf8575094e 0x184e30986da9353 0x3741ed886b0279)) (q (w 0x1ed4306829f0b6a 0x1aec11b88f50602 0x1b3a3dac2670c42 0xd240d588830562) (w 0x3740b187090c22 0x56417c860d04ba 0x14c2435c2670dae 0xd2409e83570146))) (q (q (w 0x1c24086832d07b6 0xa7c3de80dd02c6 0x1aec3da886b05fe 0x1a7436b82370c42) (w 0xa742628267049e 0x15f439485750dda 0x15fc25389390be2 0x60436e865508ba)) (q (w 0x79c3a687b0865b 0x24e42f88267065a 0x195422e857f094e 0x64a196c1810dba) (w 0x3743c4419383ce 0x5640b5860d0b6a 0x1d3401081308e9b 0x17c4196863d0326)))) (q (q (q (w 0x15fc26284a71272 0x1b740c0865508ba 0x258a010c6db0c26 0x1cb412b819383f2) (w 0x31c28084c50dda 0x11743a1857f0aea 0x6d411e80e30d3a 0x33414982850f8a)) (q (w 0x1cfc3b981f9018e 0x1404253872d04ae 0x38c36e869d0dae 0x19540c08859047a) (w 0xcb636d80210cd6 0x3340cdc2850335 0x1cfc3b988cb018e 0x8f428084a704ae))) (q (q (w 0x1a7436b865510b2 0x18f407186dd0302 0x1b6c010866b065a 0xcb611e817c8043) (w 0x13b407088e10439 0x7d427384df0936 0x334309c2f105da 0xa2c120823f049a)) (q (w 0x60434e86d70caa 0x15fc25384c50202 0x104433f86dd08ba 0x1b6c01086dd084e) (w 0x20b432a474d8d8a 0x15dc37884550e9a 0x8433f86dd08ba 0x5f432a474d8db6))))) (q (q (q (q (w 0x604010867f0e9a 0x2042010c6db0dba 0x4c23a6c57d0e52 0x1b6a13cc12904f2) (w 0x8601085d70cb2 0xdac3b382030fad 0x12243f542038126 0xe2e215838a8cb3)) (q (w 0x2052106c20d013d 0x1ec4182442b82d6 0x5a434789128ecf 0x1ed640885dc8d1f) (w 0x1ec414c843b0f09 0x1b2636486e48faf 0x1ec240ac38f0a85 0x5643dbc7b7044a))) (q (q (w 0x38c36448598f06 0x226644c845c90d7 0x1102106c3730419 0xb9431f43738916) (w 0x110606e80e30bea 0x11e22a1c0970a85 0x122c04e447588ea 0x113204ec44b08a2)) (q (w 0x2ea226c23b091a 0xbfa47ac1710476 0x1ec409649138f62 0xf6a096c2230d3e) (w 0x334249422386f2 0x33400b87428927 0xec0a649638f36 0x1e524d5c11b04ca)))) (q (q (q (w 0x15fc2808029004e 0x43a3cac5750dda 0x3d431549ad8196 0xbae17586728c57) (w 0x1f9a4c8c3951321 0xd241ec83db076e 0x95447782568fcf 0x1b940ff881a91df)) (q (w 0x26c608d8150935f 0x10a433c48b10cd 0x10643ff404383a6 0x1e1e0ab87868fff) (w 0x4b24d0c3171341 0x218c074412d82d6 0xa3e147899a81d3 0x7721b3c36906cd))) (q (q (w 0x100c36141dd8fbe 0x19624cdc6cd0fbf 0x99c0de43918722 0x47c13d4659846e) (w 0x105c4ca411f8f62 0x25de244897684f7 0x265613e84230c6d 0x11d24d9c28d1051)) (q (w 0x1dca232c4650ad6 0x129c149863703c6 0x26d62bb86f10afe 0xcc63d285910661) (w 0x206a382c2950e09 0x26d422e47a586b2 0x26de145868a936b 0x1f261e581550f91))))))))) (q (q (q (q (q (q (q (q (w 0x16221f9c3f30e5d 0x26e625e84c50aaa 0x1e521e5c3cb0905 0xa0c39f4483804a) (w 0x122c3f542838ee6 0x160e2c188508f2b 0x18aa3f5c8330b65 0x6ac48c462b82ba)) (q (w 0x4244be810e9233 0x7c41a8841e92fb 0x1bb43cb82549377 0x1c4c463479789f6) (w 0x1622146c28d042e 0x1c4e28785170e52 0x11d2442c18f1109 0x117432849bd88be))) (q (q (w 0x13942b489bc937f 0x15f438087290fe2 0x190c32789bf0aea 0xee41db845f07d2) (w 0x195432884a50ca6 0x19441d286468ad3 0x190434182ec937b 0x15a44de8648937f)) (q (w 0x270632386508ad3 0x217c3e780471049 0x1f044798641053e 0x250c44280f90b7e) (w 0x19443ad80d51382 0x184a07cc1ab0ad2 0x7a40f3812f0d06 0x6d4321864f037e)))) (q (q (q (w 0x1fd442f804703b2 0x15fc26288830202 0x1944320865308ba 0xa8c02484948d07) (w 0x84411582ef0b4a 0x40426288830d06 0x17d442f845d0afe 0x193c06a80fb0182)) (q (w 0x1d142df81ab0c86 0x99c32081b5049e 0x2f40ec865101f2 0x284011805e85df) (w 0x79c0978115026e 0x6fc4df888303d2 0x84408084c5053a 0x217c3e7857f008e))) (q (q (w 0x6d4321844108ba 0xa7c32886530652 0x185c13285f50c82 0x6ac2b480bd05de) (w 0x3e43a285bf04ce 0xffa011c1b5049e 0x2860d58569064a 0x15c40c7807311c5)) (q (w 0x6ac0e980230142 0x1d2c18a83a28047 0xb8c0d5826501aa 0x10dc3dd85690046) (w 0x188c4e085690ca2 0x1942011c64b0ca2 0xac2011c0231276 0xd2c23440a19106))))) (q (q (q (q (w 0x28205ec3b907aa 0x28638480dd0c22 0x19611d839300c9 0x194207cc2a70931) (w 0x106c2df4137924a 0xca438680230c7e 0x1c320c7c65110a2 0x25b42ba41d38652)) (q (w 0x74c2df80e308ba 0x8c31f818f0c9a 0xe2440a418f8ca2 0xb8e1db852683a7) (w 0x63e328818f0c8d 0x1922177c1190251 0x12220c651094a 0x424441848310ca))) (q (q (w 0x1bb422083bb10be 0x11742bf8575098a 0x18fc32185bf01c6 0x192432886530046) (w 0x2e40438542800b 0x55411c80750176 0xddc1c085a50883 0x1c3441781370c92)) (q (w 0x140c786550ed6 0x194c32483bb0bba 0x122c46944698ca2 0x120c2c186408907) (w 0x8c31f84690bea 0x140c78655026e 0x194c32483bb0bba 0x1c3400244698ca2)))) (q (q (q (w 0x1dac0e984408907 0x1ed40c78655026e 0x17d439488a30b4a 0x18fc22e875f0afa) (w 0x192432886530046 0x1bd20e9c469000a 0x1024229864d0bc6 0x122c10480eb106e)) (q (w 0x4dc011863f046e 0x1944329818f0caa 0x1623480050c92 0x120c00281d30c81) (w 0x10bc1b04005937a 0x4de1e288f88047 0x121206bc0d70f89 0xa9c458418f886e))) (q (q (w 0x134c25b80d10f66 0x74e00c818d09aa 0x2ce3d8812d0165 0x3d609980f51209) (w 0x53404980c30a59 0x52c1da860e8187 0x14b2096c087012e 0x20020a5c88101fa)) (q (w 0xa5c34f820f032e 0x1bb444a86750f62 0xa5e22e86c08413 0x1dac36243618ea6) (w 0x10bc1b7881b0c1e 0x1dac1e6860e8883 0x1104104857488d3 0x11a436286c308ba)))))) (q (q (q (q (q (w 0x172c1b085970d82 0x5440a5865f01ea 0x55c04080c3025a 0x183a061c087024a) (w 0x1b0a096c3c3078e 0x197c36286c10e66 0xb2c47482df0cea 0xdd2061c0850186)) (q (w 0x84430c40af815e 0xdd2104c7910cca 0x1b14221820f0162 0xfc2e5865f0412) (w 0x51407a814b0082 0x2543ce852d001a 0x21c04080c302ae 0xdc0574041823a))) (q (q (w 0x1141b180b8806f 0x81c1058205006e 0x474006804102a6 0x55c3ce812b0a5a) (w 0x2540618081010e 0x2b401a820e806f 0x2540a481470406 0xdbc09684690256)) (q (w 0x55c06185370c1e 0x14b201bc037010e 0x2040ab80370f3a 0x1f0c0eb40378186) (w 0x55c0618085006e 0x20042ba8296806f 0x197c0a680f50b96 0xd429688810232)))) (q (q (q (w 0x1a7c05c820f032e 0xdbc1b287bf03ae 0x14dc30780970102 0xb2c04381570186) (w 0xd604280370cea 0xcc01f83670171 0x54c34f81190a5a 0xb2c01a89b102a2)) (q (w 0x183c04b80370cea 0x21c04281570a6e 0x1ec2019c0c30102 0xd60ab81251076) (w 0x46401981570251 0xde16a87b08067 0x1f5a020c7b70f05 0xa7c435404585f6))) (q (q (w 0x232c27a888c812b 0x2be404886e815b 0x8f406589090e09 0x30e31387fe8163) (w 0x334162828510e5 0x139415880a10a12 0x114c1cb831d017a 0x13141cf86110746)) (q (w 0x1bb42bb86f1094e 0x1cb42be87290aea 0x15fc2808257033e 0x3d611e80e308ba) (w 0x48a077c01901dd 0x8f437e825703f2 0xa541dd899c823b 0x5c02f41238e0a))))) (q (q (q (q (w 0xa40508400824b 0x1c241ed834906ae 0x1ca42ba86ed06ba 0x1314441810d0afa) (w 0x24b419d412d8afe 0x11743988122828b 0x53c1b8814c8247 0x123c1a68830828f)) (q (w 0x1ad40c88637030e 0x32c14a8939116a 0x90442a4149800a 0x536118838a8297) (w 0x1438282410291 0xf443ae89368293 0xcfc19e848d07c2 0x167442f4151871a))) (q (q (w 0x249a0c8c5c70c5a 0x8dc3ad89190356 0x171c06e819104ce 0x1af40a8817302ea) (w 0x8ec22741518bfe 0x26ac4094205891a 0x220429780fd089e 0x8142ce89ad0bca)) (q (w 0x1314380881b085e 0x1ab422e857f0aea 0xe9c00283c90b8e 0xb440b2862d07c2) (w 0x1aac2468151113a 0xd4a07ec38d067a 0x17940458141132a 0x131425386f10292)))) (q (q (q (w 0x1ab422e857f0aee 0x52600986810792 0x12341e882d303f9 0x18b20a8c33f067a) (w 0x171c0a8889d0292 0x1aac24683e1074e 0x261c1d280fd071a 0x644133875a8293)) (q (w 0x171c2ff87ad01ba 0x5240b9816502ea 0x3f61d280fd130e 0x140a4c295108d) (w 0x17942ff85c70d56 0x5460b9816f02ca 0xc1c32c81e711d9 0x99c11b85a90356))) (q (q (w 0x1ab20b2c48d126e 0x5ce14f82d31156 0x64618287c31025 0x5961d2815102c9) (w 0x12341e0885d1251 0x26b41da85e4840b 0x18b41f083950b3a 0x1234002889d0786)) (q (w 0xfb41d142078b8e 0x262a104c0dd0c3a 0x12341038929070e 0x1c0435282090bfe) (w 0x15d40b284c50dda 0x814356845d0afe 0x54435585c702e6 0xf4c38e83a501fa))))))) (q (q (q (q (q (q (w 0x54622f858a81fb 0x9320b2c7f10aa1 0xa4c31b817383c6 0x204c3d887c2840b) (w 0x16ea103c159044a 0x14742144209931e 0x1542105c34b0706 0x140c1604241857e)) (q (w 0x236c4ac429789be 0x31c09c42d58f16 0x1db41ec42df848e 0x91c22a882c85f7) (w 0xb3e16787b88697 0xbc410b82130fcd 0x1d843c243618fea 0x7fe0ff87fe86c7))) (q (q (w 0xd9642b85910dc9 0x205a1b3c1ef083d 0xa2c439436f919a 0x3b418d83a286e3) (w 0xedc230877086eb 0x91c07680ee8717 0x129c29d8877048a 0x1c0c2cd85970a02)) (q (w 0x126a1e0c86d0056 0x23ac46680ed0032 0x95c1218245048e 0x214c28084a70eea) (w 0xa4c0cd4243847a 0xaf407f419b90a6 0x41608284fe81ff 0x252a06fc0df0df9)))) (q (q (q (w 0x13d443943c78552 0x125c38243d188d6 0xa541e843ed8196 0x23dc23543d18196) (w 0xaac4a544018526 0x3e615080f8883f 0x125409c84250a51 0x118406480cf1126)) (q (w 0x162c439847108a6 0x129c11e82951122 0x3262bb86f10afe 0xa54064829b0b15) (w 0x18e2064c5750dda 0x33e31d874d08ba 0x21f214dc4030c71 0x68a220c16b0476))) (q (q (w 0x18d4314862d033a 0xca40968592833b 0x114c15c80bd033a 0x25941d1888704aa) (w 0x219437d895b073e 0x15fc280863501d6 0x15d437685770de2 0x18ec22e857d0e52)) (q (w 0xea4139419d8c72 0x93c0ac848b0082 0x33c2ed819d0be6 0x40c07741a38c7a) (w 0x9cc11e8873048a 0x3be127827d000a 0x3bc18888330b45 0x15fc253848b0082))))) (q (q (q (q (w 0x17cc0ac857d0e52 0x15d43768375033a 0x18b431c85db08ba 0x10631e80cf0346) (w 0x3be31c82090c49 0x4b622e80dd0259 0xd04088419d8c22 0x176c433876b11aa)) (q (w 0x68e31c863b0776 0x11742ba86ed0339 0x18d40d185f3033b 0x18ec2c983290c72) (w 0xf3449740ef81de 0x1ca407783d88347 0x34a077c45d0afa 0xf344aa42099026))) (q (q (w 0x18e402080ee84ab 0x33408540418c7a 0x207431c40ef80a6 0x106020862f074a) (w 0x14dc4888299011d 0x1e02047c33f02b2 0x1e32188c7350e3e 0x1534408433f885e)) (q (w 0x91a1e6c3bb0b0e 0xbc40fa893d1262 0xedc3b7444385da 0xdfc379446188c2) (w 0x32c49e437f884a 0x20b40ed88d8884b 0x79614381e505e2 0x26b21e3c0eb078d)))) (q (q (q (w 0x41412b446980b2 0x1ca406483d4820b 0x11742c5857d083a 0x32614a88530776) (w 0x225a062c0c50df1 0x1bc41a5448388a6 0x56c30d434b8e8e 0x157c13b83a2890b)) (q (w 0x205a13bc7010dda 0x10a2247c23d0512 0x11b44168429869a 0x89418044978516) (w 0x61c21442258916 0x129c0e38869111e 0x10a62bb86f10afe 0x2d6134896f0169))) (q (q (w 0x11aa24cc3bb0b15 0x1c0439744b788aa 0xfcc48d44d58dda 0x1bb407188011042) (w 0x13d606683f38e02 0x199a284c8110bdd 0x12c4c1451d8e42 0x58c050453b92fa)) (q (w 0x63c49086388143 0xea440e418f8792 0xb9424345438c72 0x15a60888638890f) (w 0xd4c0f7827504c1 0x6c4295808b0282 0x22041ed83770ad2 0x33c2be85db0e52)))))) (q (q (q (q (q (w 0x99431c81a308ba 0x1040c7862f05ca 0xa6c319404188e6 0xfa408840cf890e) (w 0x506244885c8223 0xb020c7c3a51039 0xe5c285839f01c6 0xb8a0d1c52708ca)) (q (w 0x18d445c83d90222 0x1c044d7881b0c52 0x15dc37880bd0aea 0x18bc22e857d0e52) (w 0x6c631d845f031e 0x18d408885890a4d 0x1c044d7881b0c52 0x15dc37880bd0aea))) (q (q (w 0x117c22e857d0e52 0x6c41ce83970c76 0x18bc22e85750dda 0x1040674111831e) (w 0x38c020c6250c62 0xd5c2f983a301aa 0x88c30883db025a 0x15d4376863b0c6a)) (q (w 0x40c22e857d0e52 0x63c31781110c7a 0x38c02085f2819f 0x10608180d501ba) (w 0x220c08680290939 0xedc19d80410746 0x18d430883d90692 0x15fc262863b0c52)))) (q (q (q (w 0x15f439485750dda 0x18bc088863d08ba 0x16f2014c0cf031e 0x592014c0290a86) (w 0xee41db81df0fe6 0x1de441681f70d16 0x15fc080845f0516 0x15f439485750e02)) (q (w 0x3ac247404188ba 0xa431c40cf8552 0x44613f84908053 0xb63ba802d0df9) (w 0x1aa2052c0a505e1 0x9b4014412d8f4e 0x1364153898082cb 0xc05f88ef0dfa))) (q (q (w 0xe9c35b4003847a 0x63e15986fe817f 0x13ec38081fb0ee9 0x18c34b41b18576) (w 0x5da0efc02900da 0x1c0437687a50862 0x99c41185d282ef 0x172c20780fc83f7)) (q (w 0x6ac283845084cb 0x1ca41ed893f06ee 0xb2439e86e50b32 0xa7c13285c903f6) (w 0x208c16985d70baa 0x7a409342658ba6 0x1c0c21a86590b6e 0x140d585c90eb6))))) (q (q (q (q (w 0x171c411893f074a 0x175c2e585d3081e 0xbd417b82f90baa 0x23b414f81fb04ca) (w 0xfa449f412785a6 0xaec4da87d483f7 0x9b6136875084cb 0x5540a3803b0e75)) (q (w 0xa6e3ec84788077 0xa2154c40f0d6d 0xeec07f41c5838a 0x117c33386090bde) (w 0xace1dd883e81ff 0x27a033c0670051 0x8bc02180bb06d2 0x10e035817103a2))) (q (q (w 0x27e14a83bb08e1 0xa20e0c1c10051 0x4bc2f341d18ec6 0x9b2117c6b90622) (w 0x1411785c900f2 0x180414f84110052 0xd9c4dd82d30cba 0xb3421b844903d6)) (q (w 0xdcc1d982d90d6e 0x201424583850276 0x1abc15486a10682 0x1e624584370902) (w 0x20f209dc0eb0abd 0xfdc1fc8315032e 0x7d41f241eb81c6 0x40425382ed084a)))) (q (q (q (w 0x1fa4345857f004a 0x32c144845d1132 0x8be00c88b2804b 0x50a016c845005a) (w 0x9b606e81631106 0x14b2154c40f0a5d 0x107413d42c9881e 0x59e0b3884284f7)) (q (w 0x4da032c16100c9 0xe3c22041378912 0x89616b822485c7 0x10a16bc4170ab5) (w 0x10642934007800e 0xbd620b87fc8087 0xd2a01ac0370069 0xb6c4d540378516))) (q (q (w 0x7de22f81f685b7 0x5da059c1610165 0xbf40224177863a 0x8a61148028808b) (w 0xa2115c22b0051 0x87c014422d845a 0x8d611a8028843f 0xa211bc2370051)) (q (w 0x8e4014426784ce 0x88611080288473 0xa203ac0750051 0x1c4014407780ee) (w 0x1b6036802880e3 0xa2031c0630051 0x9ac014406980d2 0x6960d2802884d7)))))))) (q (q (q (q (q (q (q (w 0xa20d3c1a70051 0x6ac01441ad835a 0x1ce03980288357 0xa20d4c1a90051) (w 0x6ec01441bd837a 0x70e0e180288377 0x6ca014c1bf0051 0x6d413a41b3836a)) (q (w 0x9ce0da8272837f 0xff20dac1b504dd 0x11544c9426f8356 0x155a0bec17d08ba) (w 0xc4c29688cf0806 0x59434742758d2e 0x14b41d482a885ef 0xbe6208852c8553))) (q (q (w 0xfda154c2a90d2d 0xc462a484370626 0xd2e0d5826704b9 0xd4e22e85790081) (w 0xd9e11b8267060d 0x9342a9818705a2 0x1cb42a9424d90e6 0xaa42b3829f05a2)) (q (w 0x14bc164869686d3 0x26cc4a642c9874a 0xb24252856c870b 0x474468857a871f) (w 0x9b208ec0e30e5a 0x15fc262819d0446 0x15f439485750dda 0x31c08e426d88ba)))) (q (q (q (w 0x11ac126855308a6 0x34c183827d04ce 0x62c11b83e7111e 0x1bc42538189030e) (w 0x48c00881590aee 0xee413685fd06d2 0xaa42b3848b071e 0x15fc280830b0a1a)) (q (w 0xb242b6854508ba 0x8dc069411d8a5a 0x99c3b98552849b 0x8dc069830704fa) (w 0x47417c81590916 0xee413685fd06d2 0x44286830b071e 0x140415485670246))) (q (q (w 0x151422e857f094e 0x1002069c2c90ada 0x124c26f80e10df6 0x3341f982c10a06) (w 0x1b944d7845f0dda 0x81414b411d8e02 0xbe408e87430583 0x26bc2bf84a710d2)) (q (w 0x9b42ba87010dca 0x117c2bb86f1017a 0x1ca429980d30a92 0xb242b6845d0afa) (w 0x14342a282a90ace 0xf9c31b411d8616 0x154c13382ff04fa 0x8dc296818b07e6))))) (q (q (q (q (w 0x15d438086e5053e 0x2f413685fd02b2 0x152422f85770de2 0x11742be872901a6) (w 0x48c008830b0a1a 0x159c164856d0a8a 0x14cc08e82f90552 0x10a40ee40118d2e)) (q (w 0x31c24d84950e2e 0x12c028856109f2 0x1314080828b0a76 0x15dc378857f094e) (w 0x8741dc814480a3 0x125424e84ed03ba 0x252406680c70926 0x215c0fa828b08c2))) (q (q (w 0xd4c13a854881a7 0x143418580110d2e 0x46164856d0a8a 0x1a5c15487f90acd) (w 0x154c189826e823b 0x100c2ab8311023a 0x476296869705f2 0x17a430180330b59)) (q (w 0x8e40b685188067 0x104436141458102 0xc6407784dc83bb 0x5c124426f805e) (w 0xa213ac0cd0216 0xb2611c82a98356 0xfe20e8c26703a1 0x266c14886dd086e)))) (q (q (q (w 0x15fc00b83268523 0xa2422e80251132 0x6ac14840258196 0x8b411081d68523) (w 0xbe60d581c2845b 0xc2e0d582670f81 0xc605d8031016d 0x38c3bb83f10af5)) (q (w 0x354131431188ae 0x632189c1ab120e 0x8fc43482470032 0xc9e26884df050a) (w 0x1dea03cc0790ce5 0x6b41fd436984d2 0x247434b4325864a 0x53c0a981190236))) (q (q (w 0x54e4bc86b6829f 0x1a1c7c0750225 0x6c39f40078106 0x137c460401d803a) (w 0xf9614284908107 0xb5a1f8c0f31185 0x10cc26643fd869a 0xfc0d94425855e)) (q (w 0x8dc11889411192 0xfe1698301044a 0x6a603481a903a1 0x17aa0d9c16f0c35) (w 0x89636685cd0f02 0x4720b7c16f0ecd 0x2e007800d0016 0x8dc3ca834f070e)))))) (q (q (q (q (q (w 0x83a006c43712ee 0x5bc21d81af0132 0x1c4008400f85a2 0x134c2ae406780ce) (w 0x9ec36a4071831a 0x35e49e80d68133 0x125a107c3af0761 0xf2c005407180e2)) (q (w 0x2a0a0c4890282 0x65c0de4097812e 0xf9416b80368463 0x134c0c6817c869f) (w 0x7943fa82a305ae 0x4042bb86f1094e 0x21a20bec45d0afe 0x5f40e7846300e2))) (q (q (w 0x874456834f019a 0xbb40fa832709da 0x7942be87290d16 0x4042bb86f1094e) (w 0x1c6145845d0afe 0x5743e482550015 0x129c08081e482bb 0x74c2bb86f10afe)) (q (w 0x129c1b8832d0a02 0x22620bec45d0afe 0xbe20e9c7e9122a 0x3cc16e8067045a) (w 0x6ac135826304be 0x21411580ba843b 0x69c0e1422b82ae 0x3e425941a78442)))) (q (q (q (w 0x15fc28080d1005a 0xe001801908ba 0x219426e402d8312 0x1bfc09d82b906ea) (w 0x237c48740f98dda 0x10dc1e4847e8277 0x6dc3a142218912 0x8b611e88ca836f)) (q (w 0x14212ac2850fc1 0x3dc0ae40518426 0x1a2c0f2805082bb 0x207c06b810880a3) (w 0x46400840d7847a 0x21c031806d0252 0x35a008c23910fe 0x35e4b1887304fe))) (q (q (w 0xb7632e81230bbd 0x214c2ef80250cad 0xb7616e85c0869f 0xdc21d7c2950931) (w 0x170c196874d0006 0xe2bf84a70a02 0x71e0e382f5111d 0x2e21d8c1ab07fd)) (q (w 0x25e0ab887f012e 0x10a603a80b98472 0x21fc04b83890015 0x59417f43898472) (w 0x11ec2a8443182d2 0x203416b44338c4e 0x129c49e44359196 0x55c1c444418202))))) (q (q (q (q (w 0x1d1c28b84428713 0x16c2221c4bf0986 0x10a61bb83810852 0x201c1ef80b90b61) (w 0x115e20686ca8173 0x2a031c0630239 0x56c09b8489090a 0xc1404482ca826f)) (q (w 0x2260ac8859008a 0x11961bc871b10f5 0x254c040806d0165 0xd409440b382b2) (w 0xd60ac81190f3a 0x1b43d881a503a1 0x255a08cc16b12a6 0x1882094c04705c6))) (q (q (w 0xd408e447b84ce 0xa1414984e2806b 0x121e3fd857288ff 0xc405b820d0899) (w 0xb4447681ed03de 0xe540ba869b060e 0xb2c1814031891a 0x5d624582f6816f)) (q (w 0x59e31581670d2d 0x2da0f7c4570d51 0x2de3c181590452 0x836071823d0e81) (w 0x21ca17bc14b0f89 0x12f43a387970efe 0x23ea181c10b097e 0x1aa219ec33d070e)))) (q (q (q (w 0x2642226c6cb131a 0x4a64ab812911e2 0x255c211839508a1 0x174c11e83ed07a2) (w 0xf9420088a087a3 0x12f43a386f10362 0x414085831b097e 0xf442f781290606)) (q (w 0x8f424686a90da2 0x8dc22f85d30cce 0x17ba082c6d907d2 0x17413983ed10b2) (w 0x174c333823d0d52 0x22611b80888253 0x6cc4c8808f0ae5 0x4c20d9c48d067a))) (q (q (w 0xe3402284511376 0x216404481b311e2 0x12342e980cb0bde 0x41436d41b3846e) (w 0x1b6409481b3001a 0x1bec3824105891a 0x12fc3a386d90ba6 0x3a094c4bd0dda)) (q (w 0x42a007c48d040e 0x3c2f780cb0252 0x414168836700ba 0x257c35b8711091a) (w 0x1aa4099867b089a 0x56448941058ba6 0x47e08f81d68217 0x204c08d814705b5))))))) (q (q (q (q (q (q (w 0x4a60ac82d10476 0x32c49581870d81 0x3c2f782950ba6 0x1b641b3805d03de) (w 0x257c35b8711091a 0x199c16886a90266 0x19ec2e9810501c6 0x199c3a486d8801f)) (q (w 0x9d420087c4820b 0x12f427885010296 0x13542cd85950b0a 0x117c43582b51036) (w 0x7cc3c286db085e 0xc143d88299087e 0x38c11e86d10d2a 0x1b041f185d30cce))) (q (q (w 0x26e42a841478db2 0x4241ae86f70526 0xaec22f80e312d2 0x26220d9c86b056a) (w 0x1f1424d84ff093e 0x1614278840109ce 0x8f406680c707e6 0x21ac15a82bb08be)) (q (w 0x1a5424586db0366 0x1b2c2e986670da2 0x1b6a0f7c6d90d82 0x51c14f82d910d6) (w 0x17bc0ac86d903de 0x1b2c2e98667020a 0x1b2c203867b046e 0x1b6a082c00f12a2)))) (q (q (q (w 0x1143e58305012a 0x2560ac86d910b2 0x1b0436886950365 0x1ec20a3c6670ba6) (w 0xf7c1c985370f56 0x126c47085b10172 0x10042738147018e 0x161425e84f104ea)) (q (w 0x21ac15d82b50836 0x25424586db08be 0x8f43688695046e 0x1d242f7815901c6) (w 0x2562e986d90cce 0x16c413e823b05fd 0x12f42788789101a 0x1b6c435841b053e))) (q (q (w 0x25413988590916 0x1d242f781590d82 0x174c33380e3047a 0x19ec08289510db2) (w 0x1cc0e84095801e 0x3ec01c4105834a 0x5341a885c50fa6 0xf2c4038573013a)) (q (w 0xeec40586db10ce 0xc0413e86d903aa 0x99c11b82d106ce 0x1b6201cc5ef0cf6) (w 0x122c04ec6db1072 0x3c33d85ef0072 0x41408e4039812a 0xb4401c88810216))))) (q (q (q (q (w 0x19ec0d48267046e 0x1b2a01cc095001e 0xe601c8105880e 0xd2c17c807309b5) (w 0x51e168823704ce 0xb4442c80450321 0x2340eb404582b2 0x26ec22584390876)) (q (w 0x4ac09888070236 0xb3c3d8414d8a6e 0x5640a6419185fa 0x11142f780450322) (w 0x1b644c786db08be 0x19ec04a8039001e 0x35402b82e6829b 0x111c09485b107ee))) (q (q (w 0x17bc022814d0476 0x263c36d845f088a 0xe40a385d30db2 0xe633d800f012a) (w 0x116246894f02dd 0x3e007803912a1 0xe606e896d0979 0x17a04ac0dd12d9)) (q (w 0x2844c483b9101e 0x28606e8883021a 0x1f1414981890ee5 0x14040c7872d0572) (w 0x13c42a580a10a82 0x42444180c7012a 0x8f436086d90072 0x174c06e86d10d2a)))) (q (q (q (w 0x257c194800f0c12 0xb4c36d40398d96 0x92c40d827d0602 0xac4227818b085e) (w 0x1b441ed834906ee 0x15bc1498432812b 0x25424586db0496 0xac40c5831d0d2a)) (q (w 0xac406686d10692 0x1bec0b186110692 0x1bb438085550e12 0x12fc25e84c50e8e) (w 0x18242e980dd0da2 0x19ec13386cb046e 0x3c01c86670db2 0x11142f740958d82))) (q (q (w 0x7a43f240a18db2 0x7142d8819502d6 0x3340838047009e 0x28437b82b10026) (w 0x58c308839f08a6 0x174c06e86d10e12 0x99c36582370c12 0xe433386d90cf6)) (q (w 0x257c04a86c1001e 0x28628486d8812b 0x15bc3138293117d 0xfa083c45f1036) (w 0x41c36d848b087e 0x1664050835d0692 0x1bb424f86f10a96 0x1a5436080950a72)))))) (q (q (q (q (q (w 0x8dc30485d301ba 0x1b6433d82670d96 0xe600780390cce 0x7c41b983b3025d) (w 0x229421f85730892 0x122c1a0843702f6 0x2bc3a486db0bde 0x3c30485d30cce)) (q (w 0x1b6433d823712be 0x7a4097403f8072 0x98c3d888ed0182 0x20e42f782cf04be) (w 0x6f436d80730816 0x99c0d5898f05f2 0x8dc01c86d9007e 0x41401cc95f0cf6))) (q (q (w 0xa7c02b8258807f 0x10fc21583010b62 0x17bc2458805086e 0x9cc05787490db6) (w 0x18242e9867b0cce 0xfc36c8039001e 0x13544d78042812b 0x12f44dc80a18e02)) (q (w 0x112c21d811e815f 0x2ec2b980851376 0x8ec0b582e306aa 0x11c2d8833b0726) (w 0x2bc08687890a76 0xd742f786c10dee 0x263c36d845f1072 0xfc1f486d9012a)))) (q (q (q (w 0x1b4434a895f0072 0x3c30480dd0cf6 0x80408b40398ba6 0x131c2b2842d0392) (w 0x58c308847d01d2 0x132c24f859b01de 0x222c27f8501097a 0x2c415e886f062e)) (q (w 0xfe22f80dd0a7e 0x6f400f87c700f5 0x99c0d582f90062 0x3436d803f0cce) (w 0x174c11b844d07d2 0x1b64246800f0c12 0x1aa433d80390d6e 0x2542007c6a90826))) (q (q (w 0x6f2007c00f0072 0xe2200fc2670356 0x12842f7403983be 0x4da01fc5d3001e) (w 0x107c36d807b8ed6 0xeac2e9866701c6 0x50204ac00f0db2 0x2c624482e5090a)) (q (w 0xe644083b50071 0x117c3bc84e108d5 0x25605880948177 0x245c36d81d90a25) (w 0xfc0d588bd062e 0x1c1436f84550d96 0x1d1c37687010e0e 0x199c06a84bf097a))))) (q (q (q (q (w 0x25a44b8810f0c12 0x1aa42f780cb0292 0x1b6414583ab0ba6 0x25241fe403f801e) (w 0x161c01b8517127a 0x43c25f84c30e8e 0xd6404840378516 0x12bc40d80a70156)) (q (w 0x86428785150e02 0xa9415784e7070a 0x23c2048c45f1006 0x2442d880390022) (w 0x139c0ec827900fa 0x31c249849b095a 0xabc1528037019a 0x1b4434a895d1006))) (q (q (w 0x4cc14586a905d2 0x117c1d5803f02b6 0x174c36c86d30cce 0x77c0a24011801e) (w 0x25201bc0fb09b6 0xeac00886db0792 0xec43334011807e 0xc6427d86cb0c8a)) (q (w 0x1bac36d84bd062a 0x182406e83310dde 0xa2c2e986a90022 0x1aa4209800f0db2) (w 0x11ac19f881a8023 0x229c220858f0b36 0x32c06288030936 0xa2c36886950bde)))) (q (q (q (w 0xeac1ca8053009a 0x4402e89570472 0x3c22f85d30d52 0xf0c3c340398db2) (w 0xe41c4822b006e 0xcc436986090cce 0x11c00786d90516 0x255c1ca86a900ba)) (q (w 0xde1d585d30022 0x17bc0a4809b0c11 0x174c00889570db2 0xe61d580370db6) (w 0x5b443f847707c1 0xdc36d84890072 0x255c02e83950472 0x1aa41d58011008e))) (q (q (w 0x1adc1d280118ba6 0xee41458442806f 0xf9c43440398dc6 0xe840e7882d007f) (w 0xac410a88cd1112 0xbc441484e50676 0x1bb428b83b910ae 0x130c37187470de2)) (q (w 0x14e14584bf097a 0x260c19d83b906fd 0xf3436c40498092 0x17bc065800f0512) (w 0x1f8a01bc0370ba6 0x30a02ec3930472 0x163c40d8589118e 0x13dc25387010e52)))))))))) (q (q (q (q (w 0xa9437b894909e2 0x1b6c1b2845f055e 0x38423086d10d2a 0x3c360828b12e2) (w 0xe2048c5d30db2 0x11842a7810f06f6 0x34c17840398516 0x1bc428b8555118a)) (q (w 0x12fc26184c50e8e 0xac442640958516 0x116430986f70a1e 0x118412383e508aa) (w 0x25c4070809501b2 0x2941ed40958516 0x13dc3a387290a22 0x13c04a86ca8137))) (q (q (w 0x1b4401c809b118a 0x2443b580b90d2a 0xdc4b880dd0c12 0x174c36c86c10516) (w 0x185a01cc00f0022 0x25a433380390356 0x374304809101aa 0x3c36c828b12e2)) (q (w 0x6fc39040398ba6 0x37430480910072 0x25a44b8866701aa 0x1b6414585d305d2) (w 0xe60088951001e 0x15544c189650fed 0x13144dc831f0dda 0x13e08686eb097a)))) (w 0xb1c24d850f0709 0x1b2c05781ab11c2 0x1b4c33386d10d2a 0x123)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,34438773408060909679794672557445414363538582208536),(2,52),(3,7121222422059109458053),(4,100066162565253),(5,14631420108),(6,9445881510652963987496),(7,83570937298997),(8,109961364308021),(14,1387146622072692741),(15,8523265057399021797416),(16,17047003262),(17,1076465322825851001),(18,36573917050359472051167257),(20,792724804889280552),(21,4685909879624235917343),(22,28317943562667428423004941529295202814494670782485),(24,8301904129064732852369),(25,662084122818347024),(26,58336537568168911918121092),(27,85772108496949),(28,83570937208852),(29,470467693448185180483509993616),(30,113263121064079),(31,11363757359288667299893),(32,7707630123941009700147670532235317),(33,33551455035463848864268334),(34,69823768054432842254778525),(36,11419163618633396122610823417095440630151009935369),(37,153934379556871),(39,21103644623548493538535789132576366600),(40,34714868012691474802039460739067757809755853496345),(41,115603023236691092694945293487469825134130004415837522698650656772),(46,60754389207395971244163112),(47,178283314408939000453610389508),(49,657605269384101928),(50,905329638645047431),(51,689131016530862120),(52,110510113611816),(54,79723788017704),(55,62871559003799854209179781),(56,171523084570021160452959997526519249698841),(57,110510113595432),(58,84122371432488),(59,110510650499112),(60,1148544913605656640),(61,1148541614937071773),(65,311992928795602617047980539934),(68,77379775720380470788137000),(70,62266616465135824425689208),(71,8080543186434577793156),(72,778601281827060467864215995830289819752318683711428239364),(75,65894131807252909323853960),(76,25502941291),(78,1143980282559766557),(79,14020088505352818434077),(80,8376949640860813775795090134417430),(86,37783433282871452972195881),(88,9408852909566102593693),(89,7121159371114033487912),(90,77379738826909367880048793),(91,77378373745326614755123240),(92,65893873476273581729316880),(93,63140905975320217622819762066220875804),(94,14021110831815758454861),(95,10268639328),(100,37783396411902403402858525),(103,292764215905869853),(105,19084547268777612254327993814042105663887450254678144900603910),(107,29233489781398232091543330195542810466743161659412),(109,11437229051169768464409),(111,983018085378861543177628884996),(116,1788117073453637636),(119,10330505473188882989061),(122,171523084570021161359654366746588450562073),(124,68627683081935247302133951045640118276),(126,1013416031312355400),(127,55011954666224288915193953),(128,3547457),(133,58337681387912967446847645),(136,1387144423317872660),(140,7121267457505090379816),(142,9798992004),(145,4612231007312170688537),(146,178283314409024569946511843334),(147,869299743725125656),(150,1540341031777394710),(156,51177306242105847302383458256748167174),(157,465523891882126314848059462815948990464004),(159,153933708468244),(161,6936846554940908761326601959055364),(165,1878068121399894035),(167,4503165401215313196312055503683704),(168,572025880273715260),(169,15033639008),(174,631411082262931280449613537425),(177,188022595510297),(178,106115288473640),(179,455609995051316395033530343544),(183,77379554359468629979152541),(185,11363685274753373151252),(186,9408708769087514419240),(187,1860056473481830479),(188,3456759802112509794809503356645026060241616900),(190,20771641868174866238558723643757789208),(191,218259904036963),(193,71946615355846894865994104837058478084),(198,10773348923201055662084),(199,1396148323769294879),(200,9482666891516189270173),(201,31243054494587022070383069002168034681112586502148),(205,2535563662182935433296210846433284),(206,37783396452457891068370969),(209,2341909112827688447965376571981026082930454265931313168409),(210,100617059360808),(211,1040432680737505320),(213,127005875298344),(214,127004801294376),(216,15237582629110666403887),(218,105565532897321),(219,36572035423903963441954825),(220,1441187618913329161),(221,6789194543930004275240),(222,828759099600830504),(223,105565532651561),(224,828753601908244520),(225,828759099600601128),(226,828759099466383400),(227,7707625164623922361790234163109941),(231,311992928758686608703401328670),(233,15089981624134886653969),(235,12483674284),(238,8322490409),(240,36573769426860688531464212),(242,940931155286215545140632002605),(245,12618969193159204462617),(251,115464222261430136812830767),(253,83571004727320),(254,140754603008190),(255,4095636594410694066220),(257,42207532596392408275597741237162016903),(258,114859316629765052390809620),(259,106114751651997),(260,9408708775686530392221),(261,32946918298147842523758608),(262,51510140682738183577860897397016870937),(263,1860040528415645746),(269,1441187618913329169),(270,9408879909721375940648),(271,106114751782952),(272,140203236532383),(273,193520556695625),(274,93095774315245464445182005),(275,5152286693895557650829802397114504),(276,106114751766568),(278,11363757329598632009769),(279,1365185175439756402694),(280,828759099465596967),(282,106114751537192),(283,12953460776),(284,11879456808),(288,21103644591356310488466181659103166495),(289,1072088114281894175589920055334),(294,9408708775684718436392),(298,1711436584052023349),(304,828762948294140054),(306,1000293939749591038855433609269),(307,106115288719400),(309,101717107744808),(310,309521583738535045833467093017),(311,381128381597127122400738468373592073748498),(313,101717040627753),(314,93097618525725993520513029),(315,1860113648220299286),(316,864785697193828492),(317,208920095203435),(320,1711436585125814331),(321,6247244621162348395399592877989894),(326,4612235513111626752041),(327,563003284097843229),(328,1040432127559016488),(331,262462633466165444101101944862),(333,4686022467963706359830),(334,3547423),(337,14610298723676822274079),(340,8523220017553651859496),(344,32040334654432609967423492),(345,563003283762028566),(352,34714098374253731756666083382361450205231007907860),(355,1860113651979305087),(356,8523220010955307024424),(357,106115691282591),(358,140200686117036),(362,122113314269300151913193513),(363,4021840609816753848364),(366,554652149480711595650594553909),(367,51177306242105847302383458256748224518),(373,9408879931164470280256),(375,720663362090983564),(378,32946918338680239438708780),(379,2556434542849311841009176557630626365853406802473046450180),(380,8523224525002375233576),(381,4612122918172804685860),(389,1148544911525994536),(390,11438305440069153259539),(392,103374595022301685495537689),(393,15238051037565363937320),(400,12027736546106405347334),(401,140203236384969),(402,1071983718397173800),(403,7971749583082149293950498632990760),(406,4612230989720119058468),(408,572025876515356703),(413,15053020595190753755202),(416,140203236368577),(417,1860056472005189694),(418,10268647465),(423,475423986966307636018745352217),(425,314474553374939047715043549237),(431,77380661164109754017243289),(432,479170744280076426255279550720858522984479),(433,140753461706917),(434,572025876515373109),(436,9445602261083425579161),(437,628941247145531512119742349454),(439,1000287590675154025591431594006),(440,11363757335096324431892),(442,188021387747335),(446,1585335794821341257),(450,1000352270494192435406595129361),(452,8043496574799511093288),(453,563003285842821180),(455,6789122479188201316392),(456,1148544913673625776),(464,188024743313430),(471,4612235524108890578973),(472,1148544911861538856),(479,122113314174702019414515753),(480,21104029974466010894749952900633870360),(483,562985691240636447),(498,1387177408666705940),(504,1148524020133732499),(511,140203236311206),(512,114859316620756203868667949),(521,8053661737),(528,11363464594523139940357),(530,14093884498193162969135),(532,4421959005984540567393955966689320),(536,58337681405927364815429672),(538,51177813408813617934255669873480155177),(543,1148524020536574109),(555,126451890855977),(557,1878068121400131634),(560,68725987041340),(562,4686022490508124348489),(563,210015244214327),(564,10330505473189151449105),(567,940911809890787226538344153148),(570,14094960859604891517006),(573,1013416031312650280),(575,14610384314609596538926),(577,563003285305827357),(579,539803518839200723250975965304),(585,14499438108649850052614),(586,1787965337157812228),(589,1823994134176776196),(591,3514711),(593,8523276319),(595,3547445),(596,87421711728787),(597,93701159728911094554992664),(600,3547409),(602,1396146124410396679),(603,1711436585125773363),(604,3350805),(605,2398346975800010727449),(608,2629913),(610,3547417),(612,4686022490505305563183),(615,36573695684920389966995481),(618,227057674862614),(619,3350821),(622,252559716987521837668862312452),(624,269902968640626434001976442908),(625,1783483730447679532),(626,14942340130748496445506),(627,1819512527466643500),(628,1842030525603495980),(629,1176501089039917271056484411686916),(631,1261038133911388168),(633,8523260544995784310824),(634,124826276595932303762595861),(636,51177427936563469212387987541813526534),(637,3383607),(638,3137847),(640,3547447),(649,115457101795687043277791276),(653,3252551),(654,9408668227344549216310),(656,3449161),(657,3514697),(658,8215222669483448829265337062203413),(660,14610298737421724516418),(664,262470492148165809933201719312),(667,986391683225870493),(669,15090697696477517783065),(680,262470492037476332793191841836),(684,3481959),(687,227052842434582),(697,119860593524856),(701,1396146124611698710),(704,824242854582845560),(707,15385147558008749203476),(708,1860180168674123855),(719,725163654659670032),(720,846764701413204115),(738,1148519072331563158),(744,100616454529047),(776,22951436307),(777,3568500365629460897859111363821633588982595588),(778,53332488536086),(783,188021991530521),(795,1711437685778645052),(802,1396151622304178207),(823,109963377582134),(835,13422788729),(837,66524816048176),(839,77380661164109754017226905),(841,2398346974700297912356),(843,80273342496888),(862,15436677241),(863,436899745752383536),(868,572025876313989142),(873,572025876515315737),(880,188023401234511),(882,210015244755006),(883,1720444885032951839),(884,124826276807612483110092804),(885,38484584873992),(886,3383639),(887,153933708468232),(888,3416445),(891,563017030409396301),(893,22951649302),(895,1396149973036736543),(896,3383679),(900,188021186224153),(901,10268639304),(903,572023677491863577),(905,176480139878479),(906,833250051756654632),(908,3137889),(912,1148519072331456662),(913,105563384512576),(914,833201119059836952),(915,53332488634438),(916,3514721),(917,2892097),(918,1396149973036736537),(921,572025880273494071),(923,126458870571104),(924,869283249036443676),(925,57429843203460139597349006),(929,544965795038658580),(931,3416373),(935,846767450393649285),(938,7121289990348714803263),(939,130857387212871),(940,572025878663102526),(946,14020097521897922011165),(948,4686022467965317169190),(949,140202430685341),(951,563017030140919868),(952,4612235510914415722556),(953,1387141674270367780),(956,1711437685778513980),(958,436899745752399932),(960,11363757329598631878681),(961,9445602261634255151261),(964,1261030437330010129),(967,2213857015964125831176),(969,1697984061635018807),(970,1148544912532709552),(972,1148548761762848927),(973,1261037034399662085),(974,846764701547470995),(975,53331683229718),(976,1585320401323008073),(977,1441220604597764125),(978,1720444885033164879),(980,77380661164111953577377937),(983,846771848440160401),(984,106115557081245),(990,869299739899117598),(991,855787295844065437),(998,77379554359465331444195487),(1000,100066162343959),(1005,25502244924),(1006,2576128490155799620174094440783916),(1007,8322490471),(1009,515043811359123902082040602744),(1011,7139717697535322551235190590914604),(1012,66522131382292),(1013,1585346241993908297),(1014,25636626539),(1015,141295700901952),(1018,1441220604597854239),(1023,4095636594410358423596),(1024,227052842434585),(1026,140203236270257),(1027,119860794826872),(1029,572025878663102524),(1030,11363649245956354228265),(1032,193522435891229),(1033,12953534641),(1036,572024230268117084),(1037,210015244755054),(1039,11437445232199360462895),(1040,188021186420761),(1043,1148547662855405744),(1044,1441187618913361937),(1045,109964048670784),(1046,14020088513050138124341),(1049,193520556646417),(1050,22952239126),(1052,572025878662783005),(1055,563003285909766166),(1056,9408708773486836048025),(1060,3456759802610970293228846919682433648594984981),(1061,1153061707238989983),(1063,991299),(1065,67),(1067,1441220604597878837),(1068,1153027619828261021),(1069,22951780374),(1071,66522131382280),(1072,1261048029516038161),(1073,2801731),(1074,22951682067),(1076,1387177408666705956),(1080,1261048029516054545),(1081,1387141674270367764),(1082,58337607600936672474423449),(1084,11437553318590417379353),(1085,1720444884832018511),(1087,7563957791726800871560),(1088,100615985537171),(1089,153933305790469),(1092,1842008533156159492),(1095,1711436585125765173),(1096,15385147558008279416877),(1099,563017030140698653),(1100,66522131365896),(1101,1261030437329993745),(1103,12618969092540065718279),(1107,14905541226988472623148),(1108,207266465685566),(1111,1787965339640979460),(1114,1261030437329993735),(1115,1012738319093416726301094592516),(1116,1720444885033148487),(1117,14094852773214035787855),(1123,14020088513049668362285),(1124,869295895434592406),(1125,11363757328498919055401),(1127,17114652870),(1131,55314223019132888737226872),(1134,15385147558008749203492),(1136,1261021641035620359),(1138,1261037034802487321),(1139,783720903834050715),(1140,105015642783903),(1141,11363649248705133297709),(1142,106115691372716),(1143,767611684168060962188527058950),(1146,7674714813513627435144),(1150,716156463525953656),(1151,153935319080980),(1152,103374595819414628270784519),(1153,1148540514217484408),(1157,1396207697397194774),(1158,7047503000858596188311),(1160,986376289995956364),(1167,123153423269929),(1169,83571004219416),(1174,193520556695569),(1177,1010196854899879905402200621122),(1178,5645361291824506896504),(1180,11363757328497979400217),(1186,6247229765882245932743214602797062),(1187,1585320400047890441),(1192,13489864800),(1197,1540401500554412039),(1200,46525048821673617330527434279240220676),(1201,10330721647072387473413),(1202,22951976982),(1203,11437553313092724973609),(1205,17614339905927684190041041413173665798),(1209,109959216685097),(1210,86871619592215),(1211,140203236532443),(1213,103365186845012887603298308),(1215,1365185175439622160390),(1217,15089733919008555704326),(1218,299612319550725181515109826585),(1220,188023400767495),(1222,8053907529),(1223,140203236270263),(1227,123323420671528301392150594),(1228,4686035998006323879967),(1231,139646030241823),(1232,53331616145430),(1233,16948995716527066676862577939511820292),(1234,1261048030455603207),(1235,1396220891536728086),(1236,544968543817728022),(1239,210015244754991),(1241,1441220604597739537),(1242,4686036011199792324653),(1243,563016478237302832),(1244,154489907322959)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569907,get4 s2569907 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569907 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x2563cf837b0091 0x1a5404882b1009e 0x118406380cd0da2 0x1b6c22f86f70516) (w 0x174c01c86c1001e 0x1c4c1c2404f8db2 0x384444849b0676 0x1a5402e85b1009e)) (q (w 0x118406380cd0da2 0x44360845f0dee 0xa2c19886091102 0x1b643698667006e) (w 0x174c01c800f0db6 0x126c4dc804a809f 0x13c14688a70aa2 0x118437b82af054a))) (q (q (w 0x1b64145845f06ca 0x33400786d10d2a 0x174c01c86c1018e 0x12e00889510db6) (w 0xc5418e88cf0d95 0x199a027c37b0f3e 0x1b2c1ff88010356 0x12f40298315005e)) (q (w 0xcec08686eb1306 0x20fc1dc804f0092 0x31c06686d10d2a 0xa2c360846108e6) (w 0x2e4099800f0db2 0x174c01c876b0022 0x1e62017c0370096 0x1264818573087a)))) (q (q (q (w 0x7d4271803f0501 0x1bc442b82f11052 0x15542a68101094e 0xd1c19d837b07b6) (w 0x222433384950092 0x2e401780e301c2 0x31c06686d10d2a 0xa2c00886c108c2)) (q (w 0xe43b5800f0db2 0xbe02580370ba6 0xfe10d84c10f11 0x1a4c0238211012d) (w 0x9e2024c23d0f1e 0x1f8c119826111ae 0x55c02486671102 0x12c01b876b100e))) (q (q (w 0xbc0c382e9037e 0x1b6414580110d82 0x147201bc5d3001e 0x15c01f878f01aa) (w 0x6fc0c380370b62 0x12c36082e9005e 0x3c36c85d30516 0xde0d583f8805f)) (q (w 0x254375403f886e 0xee441f404988c2 0xc541d886cb0562 0xfd2027c4610da2) (w 0x156401f86cb07c6 0xee42988359004e 0x1e7c024805f0a7a 0x13c37583a30c2a))))) (q (q (q (q (w 0x33419486d10d2a 0x1b04230804b018e 0x199c06e80110072 0x174c01786090976) (w 0x9e00786d90516 0x1d1c37686fb1019 0x6e201cc4bf097a 0x12e2aa80498202)) (q (w 0x1c22024c0490a81 0x12c1ed804906ae 0xe4377853b0676 0x9c0c382fb0772) (w 0x1184017860901ba 0x174c36086d10d2a 0x254400786d90516 0x1604089400f8022))) (q (q (w 0xdac1b6803c8023 0xbe1d4800e804f 0xe60af816901fd 0x1e0c05b821f0f61) (w 0xd6c3d08042807b 0x4b41d18965135e 0x1bb438084d50e52 0xeec3b285850b1a)) (q (w 0x12636d86a90d2a 0x92c06883eb0295 0x1f7419d81e30972 0x11ac372881b10f6) (w 0x127c25386f10b32 0x1a5409685410a72 0x117c00781030da2 0x1ec43a7404b847a)))) (q (q (q (w 0x12c36581a7038a 0x4c36d83b70772 0x44c07b866711fa 0x8dc42080490bde) (w 0x1ba2025c00f02be 0x11b42c286ed025a 0x44c47e80130096 0x117c0af86a90d2a)) (q (w 0x3c11b88410db6 0x19c07884a88097 0x210402485ef0096 0x712025c00f046e) (w 0x122c11b843706c6 0xc1c0f682cc809f 0x16c40b887a911ea 0x152c1eb83770702))) (q (q (w 0x13c365812d0dda 0x13e24586a9046e 0x1b2c229843708dd 0x1bc4376812d073e) (w 0xe041eb854d0a96 0x122c02780750b62 0x8dc00783bb0092 0x4642c0404f8d52)) (q (w 0x20cc37385b10cce 0x1bb424f854b0b32 0x6b42d0869680a7 0x69c0e180090f62) (w 0x14c09686cb05f2 0x44c30486a9046e 0x8dc0ba400982d2 0xee418c80a080a7)))))) (q (q (q (q (q (w 0x1dc44d0879f0a96 0x117c1c088330716 0x16c403a800880af 0x17bc02986db00ae) (w 0x1a54354804b009e 0x1c5400783a9001e 0x2636c867b001e 0x1202025c2f30f5d)) (q (w 0x13e245843705b2 0x152c23580bd0869 0x2b202ec58509e2 0xd6c02187ff0772) (w 0x1bb426a89650746 0x1b2415d82b500ba 0x1b6a02ec23d08be 0x1b2c34a805d009e))) (q (q (w 0x3c1348667081a 0x65c3ab404f8d52 0x13c4376855f0746 0x1b2c21b86c1101a) (w 0x246354823d081a 0x199c0278609133e 0x172027c00f04d2 0x3dc333805d881a)) (q (w 0x3c34a86db0226 0xacc2f740958d52 0x2542458859012f 0x256027800f02be) (w 0x204098819108ad 0x5a41b481130b02 0x15c2f786670b62 0x1a5436d80490946)))) (q (q (q (w 0x182402786a9001e 0x1a3c04b4095812a 0x122c4b986cb100a 0x256027800f012a) (w 0x204c08581af08ad 0x9740b3803b0236 0xee07b82d11102 0x1242f7805d0cce)) (q (w 0x13c00786950db6 0x2014365405d8d52 0x3c02e884112e6 0xa643d7405d809e) (w 0x5a403585811192 0x15c2f786670b62 0x1a5436d80490946 0x199a024c6a9001e))) (q (q (w 0x25cc04886cb131e 0x13c02e86090092 0x1b64004802f012a 0x19c08940098cf6) (w 0x44c25480668093 0x3c0af83bb0bde 0xe041c785b0809f 0x11b42c6872907aa)) (q (w 0x8dc42086db08be 0x1b64027815f0d52 0x2406a800f0e2a 0x1fc05440578cf6) (w 0x3a44d781350aa2 0x1bb43808343038e 0x14a420284b10de2 0x15542a6854b0772))))) (q (q (q (q (w 0x20cc1c5880b08ca 0x11c03a85b10702 0x20e42f781690226 0x354368869508be) (w 0x71202ec6cb001e 0x171405a806703ce 0x1b6c24582d307e2 0x199c06a800f00ba)) (q (w 0x98a02ec23701d6 0x199c02e807f8356 0x1b6402b860901d6 0x2406a867b0d52) (w 0x1c2a004c00f0e2a 0xbc00440578652 0x17620986a88013 0x22025c04b0595))) (q (q (w 0x53a004c02f00ba 0x2342b9808b11fa 0xa7c3ee8355079e 0x4c436d86d10d2a) (w 0xde400d832e80bb 0x1540c28249062e 0x66c25385210aa2 0x39c2cd85970332)) (q (w 0x17436486e50ed2 0x1b4434a83b70772 0xa4c142845f047a 0x3c14a85ef0a6e) (w 0x128c30486a904fa 0x206200dc6db07a6 0x1b2415d89a10ffe 0x1b6c22f86a9081a)))) (q (q (q (w 0xf5438c847480ab 0x75a02ec381081a 0x12c04280610406 0x4c08e805d0b62) (w 0x13a4273856b0936 0x57c1e986d10d2a 0x259a025c6db0d52 0x53a030c9af09fa)) (q (w 0xd541e7808d0596 0x4c4095811b0096 0x57c29b83d30f3a 0x1b44273849b0026) (w 0x39c07680610d2a 0x17bc00d805501aa 0x117c14a82850526 0x128c304815f0db2))) (q (q (w 0x3c38a82690cce 0x1b6c004827d0cf6 0xf54486804e8097 0xa542f785370852) (w 0xa7c37285990e52 0x3c127803905fe 0x2413e867b046e 0x1b6c35486d90096)) (q (w 0x65c03a81c2809f 0x3ac419825b0b62 0x1404394804f0c12 0xa7c372859b0b32) (w 0x8dc36c803905fe 0x19ec007824f047a 0x1b6c354800904fa 0x1c00840398096))))))) (q (q (q (q (q (q (w 0x1ca441985b100ea 0xb4447686e50b32 0x17bc0b48431053e 0x199c11b86d9052a) (w 0x9f433d800f0072 0x12c36d86a90012 0x2341aa805c800f 0x81c0b388750b62)) (q (w 0x57c36c845f0f3a 0x13a406a856b0d52 0x6c03085ef00aa 0x1b6414a82850526) (w 0x1b44251860902be 0x2413e867b001e 0x46003804b0db6 0xbfa00dc03b0d51))) (q (q (w 0xe611d808511da 0xee4d082410535 0x1c0405481350dc9 0x15542a5803b0962) (w 0x16c402d83811066 0x1f400d86090072 0xee40958131022a 0x1aa43688695076e)) (q (w 0xa6a01dc16908be 0x2a2027c9a103fe 0x13c3ac84b1026a 0x20cc20688190aaa) (w 0xe42d8805b0702 0x4ac098811500fa 0x117c354801b0c12 0xa542f7803b02d2)))) (q (q (q (w 0x199c36c82850526 0x1b6c02580070022 0x3c33d800904fa 0x17bc2098052800f) (w 0x1aa400386d9052a 0xbc004867b001e 0x1b6414583c0800f 0x3c081823d0556)) (q (w 0xc4a004c6db000e 0x9ac03f401184d6 0x55444080488037 0x1b6201cc26b01ee) (w 0x1c01c86091332 0x3c00486670db6 0x86a01cc09d0bde 0x24d201dc8330e56))) (q (q (w 0x21fc243404980d6 0x12e48882790466 0x12a027c2e1044d 0x1cea025c00705d2) (w 0x23a40eb80930236 0x12c04080850d2e 0x3dc4408049009e 0xec30485b10b3e)) (q (w 0x199c36d800f0056 0xe41e986a90012 0x2604e85ef000e 0x1c004828b0db1) (w 0x4e2004c00f00ae 0x9440ed84a70486 0xbec2aa80e701da 0x204441f877d0d7e))))) (q (q (q (q (w 0x1b4434a86d90776 0x1c333823d0512 0xa9c0c281828057 0xbec231855501ce) (w 0x225c408883f0efa 0x199c01586d90776 0xae00382890da2 0xe607b826b0e41)) (q (w 0x118c0fa8217039d 0xeec44b877d0d7e 0xac12780390db2 0x11cc00786d10266) (w 0xae00382890012 0x1b641dd84830e4d 0x3c10e86cb0632 0x33c33386a90012))) (q (q (w 0xe6003802b0c12 0x85c0c286ed0275 0x1afc17d854b01ca 0x120c408828f107e) (w 0xe436c82890776 0x1b4434a802b0c12 0x25fa015c6a9000e 0xdc43b9886506ea)) (q (w 0x15542a584a70dda 0x40c3b5842907b6 0x17bc3548009001e 0xf1c304828b0056) (w 0x8bc1b74039800e 0x12d411683710ee6 0x143c28884fb0e8e 0x13e145823d077e)))) (q (q (q (w 0x35404382ef02cd 0x5541aa89a10ae6 0x3b4117858680ab 0xdf441f82fb0a9a) (w 0x16c402a84e50772 0x1dac027803b08c2 0x3c08186d10d2a 0xf1c304828b0d52)) (q (w 0x17bc36c8039036a 0xba433380090056 0x26343654039800e 0xe43548009043a) (w 0x21c025404f801e 0xec2d8815d0092 0x3c0aa82e51102 0xe436c828b0d52))) (q (q (w 0x13c004802b0bde 0x6140744009800e 0xbb412288cb0546 0x152c08084a70dda) (w 0x3a2015c28b0aaa 0x14a437687470842 0xdf4111850f0a22 0xa2c230802b06c2)) (q (w 0x1bb4195839c8057 0xa2c1b083db0a1e 0x85c18b85508073 0x1bb4178839d0426) (w 0xe42aa854b0202 0x116411f876f0772 0x1824230802b08aa 0x1b64145804f0012)))))) (q (q (q (q (q (w 0x1aa400386d10d2a 0x1e00780bf005e 0x2c2004c0f300cd 0xedc12a400f8792) (w 0x9d44b282b08057 0x184411e80e31042 0x1cc034811c805f 0xee03680628073)) (q (w 0x1dca024c1f709f1 0x12e11e824712fe 0x13e30584a30cd1 0x11742ba84f503c1) (w 0x269426e4055800e 0x33406381f900af 0x784071872d04ae 0xeaa02dc007047a))) (q (q (w 0x20c06f405d8652 0x1bc412a889109c6 0xb4412f4061847a 0x11a42d7406384ce) (w 0x12dc12340698bd6 0x1b61a7800680d7 0x1a012c025000d 0x8e40de4073881e)) (q (w 0x1fe148866880fb 0x19a4040c1ab058d 0x11742ba86cd00aa 0xca43434083800e) (w 0x3bc3744085800e 0x22e3d28474810f 0x23614984270c6d 0xb5a048c56508e9)))) (q (q (q (w 0x8c0224093881e 0x24a011c48d089e 0x4040fb84a7040a 0xd342ba87010afe) (w 0x15dc378845f105a 0x1c145815108ba 0x2562468858808b 0xfec0d680b30069)) (q (w 0x169c14f80d5004e 0x20cc3728087085e 0x195c2fb881b02b2 0x15433082dd0cba) (w 0x131423980850652 0x1ca42ba87010afe 0x214c003845d0afa 0x15d406e8086804f))) (q (q (w 0x1c22e857f098a 0x31c02b857a806b 0x78407181b1019a 0x15fc262850108be) (w 0x156003845d0aea 0x8141f282970dc9 0x15dc378857f094e 0x1c22e85750e02)) (q (w 0xe34047800a80af 0x8c0448395070e 0x123400380cb0bbe 0x26bc02b4023846e) (w 0x198c32b85f70046 0xd401380550cc2 0x15d4380808510a6 0x206a011c00708ba))))) (q (q (q (q (w 0xc3c01a40278832 0x11742ba86ed0c3e 0x24e42ec4035800e 0x6ac0de81810f9a) (w 0x11ec133803100d2 0x952018c48d046e 0x21a02ac88f09c2 0x15fc26286e50ba2)) (q (w 0x1c22e85750e02 0xc433b84f30cda 0x214011824f00ba 0x11742bf84a7098a) (w 0x1c20a8035000e 0x129c1f280448047 0xd6003845d0afe 0x149445388c70d5d))) (q (q (w 0x15d437688a90082 0x5441a682e904f6 0x1bc422f882d0516 0x106003845d0aee) (w 0x15d4376803510c6 0x229a01ac00708ba 0xa94022852503ca 0x15fc25381011152)) (q (w 0xba413d85750dda 0x20b41458151069a 0x11742bb86f108be 0xd41e98853000e) (w 0x7a011c0850046 0x140402d866b0042 0x1c22e857f098a 0x19fc11b869d0d9e)))) (q (q (q (w 0x5bc1128660803f 0x212c11b82d90062 0x8841e484890cee 0x8c042801f00ba) (w 0x11742bf84a7098a 0x16c2fb4031800e 0x17e430685fb0616 0x140401180310c0a)) (q (w 0x1c22e857f098a 0xf641dc826c8063 0xd6363868d0d62 0x37438489470219) (w 0x16e03c8034808b 0x18441d182b904dd 0x198411e872d01b6 0x1a3433b85eb08f6))) (q (q (w 0x11402d80dd0a02 0x239400f85750dda 0xc4011857f098a 0x21422e857d0e52) (w 0xd1c0a14069800e 0xf141d1800b062e 0x3433c866d05d6 0x16c244806912ee)) (q (w 0x374077801f008a 0x8c042803102c6 0x15d4376857f098a 0x1c22e857d0e52) (w 0xf2403d85ea803f 0x1b3c3468605004a 0x65c03e85b48063 0x38c2bd827110e2)))))))) (q (q (q (q (q (q (q (w 0x13142808023049e 0xba4003845d0afe 0xec1644045803e 0x184c03989448077) (w 0x26cc3cd80c701c2 0x16d402c886110e2 0x11433588810076 0x183401080250be2)) (q (w 0x129c26281010d3a 0x174018828b0afe 0x15dc37882e904f6 0x8c00f808508ba) (w 0x14040f5403b800e 0x11742ba86ed0afe 0x17da022c437000e 0x10dc1108045006e))) (q (q (w 0x8c02e80310076 0x1bc400f82e904f6 0x1c042845d0aee 0x31c15684ea8047) (w 0x1fd417682f103ca 0x4fc0778871009a 0xa2c01180dd0dde 0x13140808085003e)) (q (w 0x15dc378857f094e 0x1c20a800708ba 0x8e11e8848803f 0xc6149817300d5) (w 0x7e0038409003d 0x1c940d5812704bd 0xcba01bc5c30b82 0x116c477839b0116)))) (q (q (q (w 0x5fc000801d002e 0x1d0c1f284e302f2 0x148c3808577047a 0x136418685630afa) (w 0x15d40d884a7064e 0x11742bf850108be 0x541974001800e 0x22bc45c87a5003a)) (q (w 0x119c13b847509c6 0x148c380857f094e 0x11742ba81b10afa 0x158c000845f000e) (w 0x117c20781b1064e 0x129c2ea85cf10a6 0xdc22e85750afe 0x6003801f0b9a))) (q (q (w 0x341bb83db00f1 0x170c11b848b0f2a 0x173422e857d0e52 0x2006c007003e) (w 0xdc00685d7136a 0x7c2ea80070b9a 0x24c04685ca8003 0x18dc0fb82a5069a)) (q (w 0x175414588a902a2 0x1bc42bf8101003e 0x11742ba87010aee 0x1722006c0070002) (w 0x191400185b90442 0xba42ea85cd0b9e 0x422e857f0a02 0x1c00f800d0bae))))) (q (q (q (q (w 0x540c485ca802b 0x175c01f85c1065a 0x17342ea8001001a 0x1c204801f000e) (w 0xe22000c007082a 0x213c003400d80ee 0x137444f885e802b 0x334063857b03f2)) (q (w 0x1a640f080e30e5a 0x15d4376857f0a02 0x19a200bc00708ba 0x1b7433e80170616) (w 0x261200bc6cd0106 0x1a00ec0070d32 0x1b3400b801d00fe 0x5c0ee8006802f))) (q (q (w 0x13140db84ee802f 0x15fc28080e30af6 0x8a00ec00708ba 0x207c429828704fe) (w 0xa84011401f847a 0x1a2c176877303b6 0x131408080d7003e 0x8f440f8853094e)) (q (w 0x1c22e857f0a02 0x1c3ef8016803f 0xe40d281c2802f 0x99c16888810216) (w 0x194037811c806f 0xda01dc1610476 0xf941604037846e 0x10c01581a2808b)))) (q (q (q (w 0x206c37280bd0b12 0x218c013819d135e 0x15dc378845f0002 0x1ca42ba87010dda) (w 0x1c00b845d0afa 0x9ec00a83528057 0x15dc378802b05d2 0x56003801708ba)) (q (w 0x33406381930af5 0x784429872d01c6 0x1bb42bf84c50a02 0xae003845d0aea) (w 0x1b3c133848b0079 0x17ac33b86050cc2 0xf601580070246 0x17c416e830b0bc1))) (q (q (w 0xd04005404d800e 0x19ac32b876b0646 0x8413381c08017 0x220401c803f0cfe) (w 0x17da005c00b0356 0x2c30685f90616 0x48c01583ab009a 0x5401e800707a6)) (q (w 0xc2c36b400b802e 0x67401a827b0cc6 0xf4c000802b0016 0x15dc2be87290de2) (w 0x1c00a801708ba 0xae06386128017 0x78442989630542 0x9ec42b828b098a)))))) (q (q (q (q (q (w 0x15dc37881e505d2 0x11742bf8101094e 0x23842d74035800e 0x1c4069800d01c2) (w 0x17ac30286cf0ed6 0x1ca426281230d1a 0x1a2c174827b0afa 0x15dc37881e50516)) (q (w 0x11742bf8101094e 0xa201ec035000e 0x19ac0d588810072 0x209a014c5f10c1a) (w 0x15f439483db06ee 0xa2c345821108ba 0xeac01e8029000e 0x21a444781810846))) (q (q (w 0x6741088035039e 0x9ec34581e503ea 0x2c174828b10ae 0x15dc08084a70de2) (w 0x400a845d0afe 0x1c00b812307a6 0x17a41c9803a8017 0x19d401985ad0c06)) (q (w 0xa62018070802b 0xcec23f83b702a1 0x1140668983092a 0x184437280bd005e) (w 0x9c4d78353033a 0x117c4c4886310f6 0x1bc42bf84a7098a 0x15d438086ed0aee)))) (q (q (q (w 0x1c22e857d0e52 0xb1424a8504804f 0x3d420e81cd0296 0xc4439688530aee) (w 0x131413a85750dda 0x67c0d0823d094e 0x15fc28080e30af6 0x1c22017c00708ba)) (q (w 0x38c2bd802f07de 0x15d4376857f0a02 0xbe003845d004e 0x17fa019c3b91265) (w 0x5433885e5049a 0x74c035827d006b 0x129c091803305ea 0x11742bb86f10afe))) (q (q (w 0xe61db83b9000e 0x11641bd81250491 0xf6201dc6e107b6 0x9c20186c50072) (w 0x1fa407080d90076 0x1bb42be87291132 0x11742bf84a70aea 0x129c0184039800e)) (q (w 0xc62bb86f10afe 0x1b1201dc6fb04e9 0xc401c4035806a 0x238201cc00708ba) (w 0x265c06689831112 0x11613e8034807b 0x11644d484010319 0x135c45b88890742))))) (q (q (q (q (w 0x129c1dc80330562 0x1bb42bb86f10afe 0xce003845d0aea 0x237423881e30415) (w 0x9f4230803307ba 0x1314091803d006a 0x15f439486f10afe 0x33422e8577004e)) (q (w 0x1c2018039018e 0x100402282de8067 0xf6c22c845306f6 0x100c01986e11312) (w 0x1bc42bf84a70246 0x15f439485750dda 0x1c22e8577004e 0x2c000801710a6))) (q (q (w 0x4ac11488e68067 0x56403182ff034a 0x17b43de826704fa 0x9ec3ed86630c0e) (w 0x9c37881230066 0xbc003845d0aee 0xce00080170016 0x28c28182c30279)) (q (w 0x18441ed805f0926 0x43444187e9063e 0x1c2443181cd0396 0xbc019819d01ba) (w 0x1bb42bf829d098a 0x11742be87290aea 0x5c0058027000e 0x7c014402f8002)))) (q (q (q (w 0x15dc37882e904f6 0x9c017800708ba 0x2e00b80010016 0x19cc35d830b0cb9) (w 0x1c044d7401f8d62 0xa6003845d0aea 0xbe33880fd0cb5 0xa402b4033874a)) (q (w 0x7a014c00703c2 0x1c0f080290066 0x179c01b865c803f 0xcc35086730c02) (w 0x15ec0fc89608053 0xa4429872d01c6 0x7c06680cb018e 0x140400580170002))) (q (q (w 0x1c22e857f098a 0xad413a82f6803f 0x38c18884c9136a 0x15dc11e88530e5a) (w 0x15fc25384c50a02 0x1c22e85750dda 0x1cdc003402988be 0xce003803307d2)) (q (w 0x83443940298052 0x15fc25385010062 0x15201ac00708ba 0x151c16283bd0666) (w 0xd424989830a06 0x6840cf8061041e 0xc443c082750af6 0x8f4429872d01c6))))))) (q (q (q (q (q (q (w 0x15fc25384c50a02 0x15d437685770de2 0x1a8201ac00708ba 0xd40194037805e) (w 0x5c000801f0052 0xe94359401f8016 0x2c000801f0d4e 0x126c18f8474803f)) (q (w 0x13a427388b90ad6 0x1fb4384803b0802 0xc3c1cc82b7057e 0x117c30f86e508b2) (w 0x15dc37884a701ba 0x1bb42bf84c50e02 0xa6003845d0aea 0x782019c0dd1201))) (q (q (w 0xd600388531346 0xc0201cc3a5006d 0xb4c2458267087e 0x1aec2f3865d046e) (w 0xe600380390ce6 0x1a9c01188350801 0x15dc37884a7074a 0x15fc2808853047a)) (q (w 0x1c22e85750dda 0xd447f83e90e6e 0x36c13a82b90066 0xe411e872d031e) (w 0x129c37688e50052 0x15fc2ba8501098a 0x400f80dd08ba 0x7e0058017000e)))) (q (q (q (w 0x25941ce80e10641 0xef4011c337072e 0x229c04686a28053 0xe9434088a90a4a) (w 0xba413d85750dda 0x15dc3788637069a 0x1c145815108ba 0x147c2a380288067)) (q (w 0xcc088803109d2 0xba413d86ed094e 0x4042ba870103ee 0x1bc431b834d0afe) (w 0xa2c0a8845d0aee 0x22ec2894029800e 0x104018824708b2 0x117c37684a70d0a))) (q (q (w 0x11742bf85750e02 0xaa201ac0070516 0x1a340c08899008e 0x9449c806d0422) (w 0xa409080cb0f46 0x14040808879006a 0x1bc413d857f094e 0x1c174845d0aee)) (q (w 0x1a041c8869c804b 0x79430982110d1a 0x40414587f5136e 0x9ec2bf84a7098a) (w 0xba422e85770de2 0xa606380cd000e 0x1a9435682210bfd 0xa60148035874a))))) (q (q (q (q (w 0x1314014813f0069 0xa6003845d0afe 0xa8413a88eb0055 0x8f439680e306e2) (w 0x1aec357803f0cba 0x9401486b10d0a 0x131428081010516 0x1bc413d857f094e)) (q (w 0x1c174845d0aee 0x400b800b003e 0xc420182d6804b 0x1c0421284a70222) (w 0x18dc1a685750afe 0x54422e85770de2 0x16aa014c0070516 0x14941d68385001a))) (q (q (w 0x1a8434286010176 0xa406580330bce 0x54431b8177069a 0x15fc080828b0662) (w 0x1bc413d85750dda 0x1c174845d0aee 0x79442d8612801b 0x40414587f501ba)) (q (w 0x1bb42bf84a7098a 0x15dc378827b0aea 0x33400382e908ba 0xf2403d4029818e) (w 0xe9435685ff0bca 0x196a014c0cb0052 0x1ab42ff85e5001e 0x100c267400f874a)))) (q (q (q (w 0xa41b8813f001e 0x11742bf84a7098a 0xfa40068737000e 0x2c0038001004a) (w 0x1a005c017003e 0x1044003400d923e 0xc41458048801f 0x129c2628101116a)) (q (w 0x11742ba87010afe 0x1c00e802f000e 0x761d286810d4e 0x20b41a6852505a9) (w 0x40422f828b0ef2 0x1bb42bb86f10afe 0x7e003845d0aea 0x19c407e82730129))) (q (q (w 0x7406585e5003e 0x1a04353800707a6 0x400b800b074a 0x7600083a50bfe) (w 0x7438784a3006d 0x1c00083d3074a 0x10c28d8022803b 0x9c2c480bd0122)) (q (w 0x1bc422f89af1036 0x15d438086ed0aee 0x1c22e857d0e52 0x15d43768863001a) (w 0x400e800708ba 0x2a00ec00b002e 0xe94351801f801e 0x1a2402840238002)))))) (q (q (q (q (q (w 0x1bc42bf84a70202 0xa2c003845d0aee 0x3e0058017001e 0xf2012c7bf0411) (w 0x48c00a889b125a 0x3c00f86af0d12 0x15fc262800b002e 0x1c22e857d0e52)) (q (w 0x942f6400f8046 0x1b5c04f82d904fa 0x1acc303827b0fb6 0x7400b800f082e) (w 0x1c22e85770de2 0x674006400f8046 0x3c01180170002 0xe0a006c00b000e))) (q (q (w 0x1acc1ed853b0a6a 0x3419c83350d22 0x400780dd0f12 0x1ca42bf84c50016) (w 0x8c003845d0afa 0x1722005c0230756 0x400585c7074a 0x25d40ac879c801b)) (q (w 0x4c08e804b04fa 0x256c13285c30936 0x8f4399886504ee 0x10bc19280810b82) (w 0x1c042db881b08f2 0xebc28084a70dda 0x3422e857f0aea 0x1c2e7885308be)))) (q (q (q (w 0x2c2ea80010b8e 0x170c4758002801b 0x15fc253800b0b9e 0xe11e800708ba) (w 0xc24584ab03f9 0x15fc280803f0b82 0x172c1d285c908ba 0xfa42ea800d0bae)) (q (w 0x400585c7000e 0x1c00581fa8003 0x248c00580010b9a 0xea4000c00b000e) (w 0x54c1d380008007 0x19c0e0400b8002 0x87400d802101e6 0x36000826b0356))) (q (q (w 0x34007c66f000d 0x34008866e801b 0x1c22e85750002 0x5f2008c0010752) (w 0x1c00081030192 0xcb40648371005a 0x129c28080010206 0x1c005845d0afe)) (q (w 0x15dc37880990d0e 0x1c17483e908ba 0x712008c0030022 0x4e0b28075046a) (w 0x44c0dd80d51215 0x40b28075046a 0x3e4305815f0fd6 0x91412381810032))))) (q (q (q (q (w 0x15d411e800110a6 0x1ca42bf84a70a02 0xfa4005845d0afa 0x269a00ac6ab000e) (w 0x20141af83010fa2 0x93c00a827d0fde 0x1c22e857f0a02 0x433e81650dba)) (q (w 0x256c4bd40158022 0x1bb428080010206 0x91c12280190aea 0x11742bf84a7047a) (w 0x1c0648017800e 0x20ac00340198016 0x25ac2bd401d8022 0x15fc28080eb0dfe))) (q (q (w 0x94a00fc00708ba 0x122c14f80210462 0x8611b830905fe 0x140411e895b003d) (w 0x11742ba86ed0afe 0x1ce4010401f800e 0x15fc280823d003e 0x9f400580c908ba)) (q (w 0x1c00c82850526 0x740b2801507d2 0x14c2f640198002 0x32400e80190dae) (w 0x1c0058001002a 0x41d4800d0006 0x1ca442987e6801b 0x26d43f689af0afa)))) (q (q (q (w 0x11742ba870108ce 0x433e8723000e 0x8dc17f40158016 0x5c39c829f04fa) (w 0x1c0425180c90dca 0x594003845d0aea 0x1d543c940198002 0x117400b827d046e)) (q (w 0x64027815f02ca 0x4003824f0016 0x5e008800d002a 0x1e4c0c082bb0505) (w 0x129c00088530026 0x8f42bf850112b6 0x15d438087ed0dda 0x20cc2d9800708ba))) (q (q (w 0x2c22e857d0e52 0xea43554013800e 0x5400c80170026 0x2c00680110002) (w 0x41d4801c8017 0x3e005800e801b 0x3c00d800905f1 0x440058725046e)) (q (w 0xea400680010206 0x1af400340098002 0x1a001c0030012 0x140008003068a) (w 0x0 0x0 0x0 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h43 h44 h47 h52 h58 h59 h64 h81 h106 h107 h108 h120 h122
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u110 := (R u122 (R u108 (R u106 Z2155 106) 108) 122)
  have u98 := (R u122 (R u108 (R u106 Z2157 106) 108) 122)
  have u74 := (R u122 (R u108 (R u106 Z2159 106) 108) 122)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2569907 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1145 21),(R (R Z2646 u113 113) u123 123),Z3972⟩,⟨Z284,Z1504,(R (R Z3259 u123 123) u125 125),Z4079⟩,⟨(R Z564 u107 107),Z1654,Z3579,(R Z564 u107 107)⟩,⟨Z883,Z2029,Z3866,Z883⟩⟩,⟨⟨(R u65 Z67 65),(R u120 Z1215 120),(R u101 (R u85 Z2742 85) 101),(R Z4013 u126 126)⟩,⟨Z359,Z1554,Z3331,Z4105⟩,⟨Z671,Z1788,Z3654,Z671⟩,⟨Z956,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3897,Z956⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1245 57),Z2849,(R Z4035 u90 90)⟩,⟨(R u65 Z443 65),Z1574,Z3434,(R (R Z4145 u114 114) u124 124)⟩,⟨Z754,(R u101 Z1892 101),Z3724,Z754⟩,⟨(R Z1039 u116 116),Z2411,Z3924,(R Z1039 u116 116)⟩⟩,⟨⟨Z172,(R (R Z1390 u89 89) u123 123),(R u57 Z3111 57),Z4058⟩,⟨(R u43 Z521 43),Z1596,Z3519,(R u43 Z521 43)⟩,⟨Z811,(R Z1983 u47 47),Z3817,Z811⟩,⟨(R u21 Z1081 21),(R Z2485 u110 110),Z3946,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1167 85),(R u52 Z2655 52),(R Z3978 u124 124)⟩,⟨Z290,Z1512,(R u120 Z3298 120),(R Z4087 u114 114)⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1658,Z3611,(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨Z901,(R u120 Z2047 120),Z3875,Z901⟩⟩,⟨⟨(R u1 Z92 1),Z1219,(R Z2776 u56 56),Z4020⟩,⟨(R Z375 u16 16),Z1559,Z3341,(R Z4111 u124 124)⟩,⟨(R (R Z719 u74 74) u110 110),Z1818,Z3665,(R (R Z719 u74 74) u110 110)⟩,⟨Z970,(R u108 (R u106 Z2264 106) 108),Z3906,Z970⟩⟩,⟨⟨Z146,(R (R Z1312 u28 28) u58 58),(R u120 (R Z2907 u116 116) 120),(R Z4041 u90 90)⟩,⟨Z465,Z1580,Z3460,Z4149⟩,⟨Z766,(R u37 Z1907 37),Z3756,Z766⟩,⟨(R u21 Z1050 21),Z2418,Z3931,(R u21 Z1050 21)⟩⟩,⟨⟨Z177,Z1426,(R (R Z3179 u58 58) u64 64),(R Z4063 u126 126)⟩,⟨(R u43 Z530 43),Z1606,Z3525,(R u43 Z530 43)⟩,⟨Z815,(R u101 Z1988 101),Z3824,Z815⟩,⟨(R u85 Z1108 85),Z2594,(R Z3953 u114 114),(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1182,(R u52 Z2662 52),(R Z3983 u90 90)⟩,⟨(R Z326 u5 5),Z1517,Z3318,Z4091⟩,⟨(R u108 Z598 108),(R u37 (R u1 Z1678 1) 37),Z3615,(R u108 Z598 108)⟩,⟨(R (R Z930 u81 81) u90 90),(R u120 Z2054 120),Z3880,(R (R Z930 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z115 65),(R u120 Z1223 120),Z2823,(R Z4026 u114 114)⟩,⟨Z395,Z1563,Z3399,Z4134⟩,⟨(R (R Z723 u74 74) u110 110),(R u108 Z1853 108),Z3689,(R (R Z723 u74 74) u110 110)⟩,⟨Z982,(R u37 Z2284 37),(R Z3915 u124 124),Z982⟩⟩,⟨⟨Z155,Z1358,(R u120 (R Z2911 u116 116) 120),(R (R Z4047 u90 90) u124 124)⟩,⟨(R Z481 u42 42),Z1585,Z3489,(R Z4156 u124 124)⟩,⟨Z774,(R u101 Z1941 101),Z3762,Z774⟩,⟨(R u85 Z1060 85),(R Z2434 u107 107),Z3935,(R u85 Z1060 85)⟩⟩,⟨⟨Z181,(R (R Z1443 u90 90) u124 124),(R (R Z3184 u58 58) u64 64),Z4067⟩,⟨Z539,(R (R (R Z1632 u16 16) u28 28) u64 64),Z3563,Z539⟩,⟨Z820,(R u101 Z1999 101),Z3835,Z820⟩,⟨(R u85 Z1112 85),Z2610,Z3960,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1196,(R u37 (R u21 Z2716 21) 37),Z3993⟩,⟨Z343,Z1540,Z3323,(R Z4099 u126 126)⟩,⟨Z645,(R u43 Z1773 43),Z3619,Z645⟩,⟨Z941,(R u57 (R u43 Z2080 43) 57),Z3885,Z941⟩⟩,⟨⟨(R u65 Z125 65),(R u120 Z1227 120),(R u120 Z2838 120),(R Z4031 u124 124)⟩,⟨Z404,Z1570,Z3420,(R Z4139 u126 126)⟩,⟨(R (R Z747 u16 16) u47 47),(R u37 Z1880 37),Z3718,(R (R Z747 u16 16) u47 47)⟩,⟨(R u52 Z1008 52),Z2343,Z3919,(R u52 Z1008 52)⟩⟩,⟨⟨Z159,(R (R Z1366 u28 28) u59 59),(R u57 Z2928 57),Z4052⟩,⟨(R u43 Z516 43),Z1589,Z3500,(R (R Z4165 u124 124) u126 126)⟩,⟨Z806,(R u37 Z1961 37),Z3789,Z806⟩,⟨Z1076,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3940,Z1076⟩⟩,⟨⟨Z187,(R u85 Z1481 85),(R (R (R Z3234 u47 47) u59 59) u64 64),Z4073⟩,⟨Z546,Z1642,Z3570,Z546⟩,⟨(R u21 (R u1 Z836 1) 21),Z2016,Z3860,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1140 21),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3966,(R u21 Z1140 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1156 85),(R u52 Z2649 52),(R Z3973 u114 114)⟩,⟨Z285,Z1506,(R (R Z3260 u123 123) u125 125),Z4080⟩,⟨Z565,Z1655,Z3608,Z565⟩,⟨Z894,(R Z2034 u56 56),Z3868,Z894⟩⟩,⟨⟨(R u1 Z89 1),Z1216,Z2753,(R Z4017 u90 90)⟩,⟨Z360,Z1556,Z3333,(R Z4106 u114 114)⟩,⟨Z678,Z1797,Z3658,Z678⟩,⟨Z959,(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59),Z3900,Z959⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1251 57),Z2852,(R Z4036 u90 90)⟩,⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z1575,Z3437,(R (R Z4146 u114 114) u126 126)⟩,⟨Z757,(R u101 Z1896 101),Z3742,Z757⟩,⟨(R Z1040 u116 116),Z2412,Z3925,(R Z1040 u116 116)⟩⟩,⟨⟨Z173,(R (R Z1391 u89 89) u123 123),(R u57 Z3112 57),Z4059⟩,⟨(R u43 Z522 43),Z1597,Z3521,(R u43 Z522 43)⟩,⟨Z812,(R u101 Z1985 101),Z3820,Z812⟩,⟨(R u21 Z1083 21),(R u57 Z2490 57),Z3948,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1170 85),(R u52 Z2656 52),(R Z3979 u126 126)⟩,⟨Z291,Z1513,(R u120 Z3299 120),(R Z4088 u114 114)⟩,⟨(R (R Z589 u28 28) u44 44),Z1659,Z3612,(R (R Z589 u28 28) u44 44)⟩,⟨Z903,(R u120 Z2049 120),Z3876,Z903⟩⟩,⟨⟨(R u1 Z99 1),Z1220,(R u120 Z2795 120),Z4021⟩,⟨(R Z379 u16 16),Z1560,Z3351,(R Z4112 u126 126)⟩,⟨(R (R Z720 u74 74) u110 110),(R u52 Z1824 52),Z3668,(R (R Z720 u74 74) u110 110)⟩,⟨Z971,(R (R u108 (R Z2274 u107 107) 108) u124 124),Z3909,Z971⟩⟩,⟨⟨Z149,(R Z1313 u58 58),(R u120 (R Z2908 u116 116) 120),(R (R Z4042 u90 90) u114 114)⟩,⟨Z471,Z1582,Z3465,(R Z4151 u124 124)⟩,⟨Z768,(R u37 Z1908 37),Z3758,Z768⟩,⟨(R u21 Z1052 21),Z2424,(R Z3932 u114 114),(R u21 Z1052 21)⟩⟩,⟨⟨Z178,Z1428,(R (R Z3180 u58 58) u64 64),Z4064⟩,⟨(R u43 Z531 43),(R (R Z1628 u28 28) u64 64),Z3545,(R u43 Z531 43)⟩,⟨Z817,(R u101 Z1995 101),Z3825,Z817⟩,⟨(R u85 Z1109 85),(R u52 Z2595 52),Z3954,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨Z35,Z1187,(R u52 Z2663 52),Z3985⟩,⟨Z331,Z1518,Z3319,Z4093⟩,⟨(R Z612 u74 74),(R u101 (R u65 Z1698 65) 101),Z3616,(R Z612 u74 74)⟩,⟨(R (R (R Z931 u81 81) u90 90) u114 114),(R u120 Z2056 120),Z3881,(R (R (R Z931 u81 81) u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1224 120),Z2824,Z4027⟩,⟨Z400,Z1565,Z3412,Z4135⟩,⟨Z724,(R u37 Z1873 37),Z3694,Z724⟩,⟨(R Z985 u81 81),(R u101 Z2317 101),(R Z3916 u126 126),(R Z985 u81 81)⟩⟩,⟨⟨Z156,(R (R Z1363 u28 28) u59 59),(R u57 Z2924 57),(R (R Z4048 u90 90) u126 126)⟩,⟨(R Z484 u42 42),Z1586,Z3491,(R Z4157 u124 124)⟩,⟨Z775,(R (R Z1957 u98 98) u110 110),Z3763,Z775⟩,⟨(R u85 Z1062 85),Z2435,(R Z3937 u124 124),(R u85 Z1062 85)⟩⟩,⟨⟨Z183,(R (R Z1444 u90 90) u124 124),Z3211,Z4070⟩,⟨Z541,Z1633,Z3564,Z541⟩,⟨Z822,(R u101 Z2000 101),Z3854,Z822⟩,⟨Z1129,Z2613,Z3963,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1199,(R u37 (R u21 Z2719 21) 37),(R Z4001 u114 114)⟩,⟨Z346,(R (R Z1548 u90 90) u126 126),Z3325,(R Z4100 u126 126)⟩,⟨Z647,(R u43 Z1774 43),Z3620,Z647⟩,⟨Z944,(R u43 Z2185 43),Z3886,Z944⟩⟩,⟨⟨(R u65 Z126 65),(R u120 Z1228 120),(R u120 Z2839 120),(R Z4032 u126 126)⟩,⟨Z405,Z1571,Z3424,Z4140⟩,⟨(R (R Z748 u16 16) u47 47),(R u37 (R Z1888 u5 5) 37),Z3719,(R (R Z748 u16 16) u47 47)⟩,⟨Z1036,Z2345,Z3920,Z1036⟩⟩,⟨⟨Z160,(R Z1367 u59 59),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4053⟩,⟨Z518,Z1591,Z3501,(R Z4166 u124 124)⟩,⟨Z807,(R u37 Z1970 37),Z3810,Z807⟩,⟨(R u21 Z1077 21),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3943,(R u21 Z1077 21)⟩⟩,⟨⟨Z189,(R (R Z1496 u89 89) u125 125),(R (R (R Z3236 u47 47) u59 59) u64 64),(R Z4076 u124 124)⟩,⟨Z550,Z1643,Z3572,Z550⟩,⟨(R u21 (R u1 Z842 1) 21),Z2020,Z3861,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1142 21),(R (R Z2643 u113 113) u116 116),Z3967,(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1157 85),(R u52 Z2650 52),Z3974⟩,⟨Z287,Z1507,(R Z3261 u125 125),Z4085⟩,⟨(R (R Z586 u16 16) u28 28),Z1656,Z3609,(R (R Z586 u16 16) u28 28)⟩,⟨Z897,(R u120 Z2043 120),Z3873,Z897⟩⟩,⟨⟨(R u1 Z90 1),(R u120 Z1217 120),Z2770,Z4018⟩,⟨Z372,Z1557,Z3337,Z4107⟩,⟨Z705,Z1801,Z3661,Z705⟩,⟨Z967,(R u108 (R u106 Z2260 106) 108),(R Z3901 u90 90),Z967⟩⟩,⟨⟨Z139,(R (R Z1310 u28 28) u58 58),Z2858,(R Z4037 u90 90)⟩,⟨Z460,Z1577,Z3439,(R Z4147 u114 114)⟩,⟨Z762,(R u101 (R Z1904 u69 69) 101),Z3747,Z762⟩,⟨(R Z1041 u116 116),Z2416,Z3927,(R Z1041 u116 116)⟩⟩,⟨⟨Z174,(R (R Z1393 u89 89) u123 123),(R u57 Z3117 57),Z4060⟩,⟨(R u43 Z525 43),Z1598,Z3522,(R u43 Z525 43)⟩,⟨Z813,(R u101 Z1986 101),Z3821,Z813⟩,⟨(R u21 Z1085 21),Z2511,Z3949,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1171 85),(R u52 Z2657 52),Z3980⟩,⟨Z293,Z1515,(R u120 Z3310 120),Z4089⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),Z3613,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z906,(R u120 Z2051 120),Z3878,Z906⟩⟩,⟨⟨(R u1 Z102 1),(R u120 Z1221 120),(R (R Z2804 u114 114) u126 126),Z4022⟩,⟨Z391,Z1561,Z3384,Z4113⟩,⟨(R Z721 u110 110),Z1825,Z3670,(R Z721 u110 110)⟩,⟨Z972,Z2276,(R Z3910 u114 114),Z972⟩⟩,⟨⟨Z150,(R (R Z1314 u28 28) u58 58),(R u120 Z2909 120),(R Z4043 u90 90)⟩,⟨Z473,Z1583,Z3467,(R Z4152 u126 126)⟩,⟨Z771,(R u37 Z1913 37),Z3759,Z771⟩,⟨(R u21 Z1057 21),Z2428,Z3933,(R u21 Z1057 21)⟩⟩,⟨⟨Z179,Z1437,(R (R Z3181 u58 58) u64 64),Z4065⟩,⟨(R u43 Z532 43),(R (R (R Z1629 u16 16) u28 28) u64 64),Z3546,(R u43 Z532 43)⟩,⟨Z818,(R u101 Z1997 101),Z3830,Z818⟩,⟨(R u85 Z1110 85),(R u52 Z2600 52),Z3955,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1190,(R u52 Z2667 52),Z3987⟩,⟨Z334,Z1519,Z3321,(R Z4097 u124 124)⟩,⟨Z618,Z1765,Z3617,Z618⟩,⟨(R (R (R Z934 u81 81) u90 90) u114 114),(R u120 Z2057 120),Z3882,(R (R (R Z934 u81 81) u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z117 65),Z1225,(R Z2829 u56 56),Z4028⟩,⟨Z402,Z1566,Z3417,Z4136⟩,⟨Z741,(R u37 Z1876 37),Z3696,Z741⟩,⟨Z989,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3917,Z989⟩⟩,⟨⟨Z157,(R (R Z1364 u28 28) u59 59),(R u57 Z2925 57),(R Z4049 u90 90)⟩,⟨Z512,Z1587,Z3495,(R Z4158 u126 126)⟩,⟨Z804,Z1958,Z3764,Z804⟩,⟨(R u85 Z1066 85),(R (R (R Z2456 u44 44) u47 47) u64 64),(R Z3938 u126 126),(R u85 Z1066 85)⟩⟩,⟨⟨Z184,(R (R Z1446 u90 90) u124 124),(R (R (R Z3232 u47 47) u59 59) u64 64),(R Z4071 u114 114)⟩,⟨Z543,Z1636,Z3566,Z543⟩,⟨Z823,Z2009,Z3858,Z823⟩,⟨(R u21 Z1131 21),(R Z2620 u59 59),(R Z3964 u90 90),(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1205 u56 56),(R u37 (R u21 Z2720 21) 37),Z4003⟩,⟨(R Z349 u69 69),(R (R Z1551 u90 90) u126 126),Z3327,Z4101⟩,⟨Z648,(R u43 Z1782 43),Z3645,Z648⟩,⟨Z945,(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),Z3895,Z945⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1239 57),(R u120 Z2840 120),Z4033⟩,⟨Z406,Z1572,Z3432,(R Z4141 u114 114)⟩,⟨(R (R Z749 u16 16) u47 47),(R u101 Z1889 101),Z3721,(R (R Z749 u16 16) u47 47)⟩,⟨(R Z1037 u116 116),(R Z2351 u42 42),Z3922,(R Z1037 u116 116)⟩⟩,⟨⟨Z161,(R Z1388 u89 89),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4056⟩,⟨(R u43 Z519 43),Z1592,Z3505,(R Z4167 u126 126)⟩,⟨Z808,(R u37 Z1971 37),Z3813,Z808⟩,⟨(R u21 Z1078 21),(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z3944 u90 90),(R u21 Z1078 21)⟩⟩,⟨⟨Z247,Z1500,(R (R Z3237 u47 47) u59 59),(R Z4077 u126 126)⟩,⟨Z555,Z1645,Z3575,Z555⟩,⟨(R u21 (R u1 Z847 1) 21),Z2022,Z3863,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1143 21),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3968,(R u21 Z1143 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1166 85),(R u52 Z2651 52),Z3975⟩,⟨Z288,Z1511,(R (R Z3263 u123 123) u125 125),Z4086⟩,⟨(R (R Z587 u16 16) u44 44),Z1657,Z3610,(R (R Z587 u16 16) u44 44)⟩,⟨Z898,(R u120 Z2045 120),Z3874,Z898⟩⟩,⟨⟨(R u1 Z91 1),(R u120 Z1218 120),Z2771,Z4019⟩,⟨(R Z374 u16 16),Z1558,Z3339,Z4108⟩,⟨(R Z718 u74 74),(R Z1813 u107 107),Z3663,(R Z718 u74 74)⟩,⟨Z969,(R u108 (R u106 Z2262 106) 108),Z3902,Z969⟩⟩,⟨⟨Z141,(R (R Z1311 u28 28) u58 58),(R u120 Z2894 120),(R Z4038 u90 90)⟩,⟨Z462,Z1579,Z3445,Z4148⟩,⟨Z763,Z1905,Z3749,Z763⟩,⟨(R u21 Z1046 21),Z2417,Z3928,(R u21 Z1046 21)⟩⟩,⟨⟨Z175,Z1425,(R u57 Z3118 57),(R Z4062 u124 124)⟩,⟨(R u43 Z528 43),Z1599,Z3524,(R u43 Z528 43)⟩,⟨Z814,(R u101 Z1987 101),Z3823,Z814⟩,⟨(R u85 Z1107 85),(R u52 Z2554 52),Z3952,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1180,(R u52 Z2661 52),Z3981⟩,⟨(R Z296 u69 69),Z1516,Z3317,Z4090⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u37 (R u1 Z1677 1) 37),Z3614,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨Z921,(R u120 Z2053 120),Z3879,Z921⟩⟩,⟨⟨(R u1 Z104 1),Z1222,Z2806,Z4025⟩,⟨Z392,Z1562,Z3395,(R Z4133 u114 114)⟩,⟨(R (R Z722 u74 74) u110 110),(R Z1840 u44 44),Z3680,(R (R Z722 u74 74) u110 110)⟩,⟨Z980,(R u37 Z2281 37),Z3911,Z980⟩⟩,⟨⟨Z152,Z1341,(R u120 (R Z2910 u116 116) 120),(R Z4044 u90 90)⟩,⟨Z476,Z1584,Z3488,Z4153⟩,⟨Z773,(R u101 Z1934 101),Z3760,Z773⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2429 u107 107),Z3934,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z180,(R (R Z1442 u90 90) u124 124),(R Z3183 u58 58),Z4066⟩,⟨Z533,(R (R (R Z1631 u16 16) u28 28) u64 64),Z3547,Z533⟩,⟨Z819,(R u101 Z1998 101),Z3833,Z819⟩,⟨(R u85 Z1111 85),(R u52 Z2604 52),(R Z3958 u124 124),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1193,(R u37 (R u21 Z2710 21) 37),Z3989⟩,⟨Z335,Z1529,Z3322,(R Z4098 u124 124)⟩,⟨(R Z643 u5 5),(R u43 Z1770 43),Z3618,(R Z643 u5 5)⟩,⟨Z936,(R u57 (R u43 Z2076 43) 57),Z3883,Z936⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1226 120),(R u120 Z2837 120),Z4029⟩,⟨Z403,Z1569,Z3418,(R Z4138 u124 124)⟩,⟨(R Z745 u16 16),(R u37 Z1879 37),Z3716,(R Z745 u16 16)⟩,⟨Z992,Z2332,Z3918,Z992⟩⟩,⟨⟨Z158,(R (R Z1365 u28 28) u59 59),(R u57 Z2926 57),Z4050⟩,⟨Z515,Z1588,Z3496,Z4160⟩,⟨Z805,(R u37 Z1959 37),Z3769,Z805⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R (R Z2457 u16 16) u44 44) u47 47),Z3939,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z186,(R u21 Z1449 21),(R (R Z3233 u59 59) u64 64),Z4072⟩,⟨Z544,Z1641,Z3569,Z544⟩,⟨Z825,Z2011,Z3859,Z825⟩,⟨(R u21 Z1133 21),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3965,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1213,(R u101 (R u85 Z2736 85) 101),(R Z4011 u124 124)⟩,⟨(R Z352 u69 69),Z1553,Z3328,Z4102⟩,⟨Z654,(R u43 Z1785 43),Z3651,Z654⟩,⟨Z954,(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59),Z3896,Z954⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1242 57),(R u120 Z2841 120),(R Z4034 u90 90)⟩,⟨(R u1 Z408 1),Z1573,Z3433,(R Z4143 u114 114)⟩,⟨(R Z750 u47 47),(R u101 Z1891 101),Z3722,(R Z750 u47 47)⟩,⟨(R Z1038 u116 116),(R Z2354 u42 42),(R Z3923 u90 90),(R Z1038 u116 116)⟩⟩,⟨⟨Z164,(R (R Z1389 u89 89) u123 123),(R u57 Z3106 57),(R Z4057 u114 114)⟩,⟨Z520,Z1595,Z3517,Z520⟩,⟨Z809,(R u37 Z1974 37),Z3816,Z809⟩,⟨(R u21 Z1080 21),(R u108 Z2468 108),Z3945,(R u21 Z1080 21)⟩⟩,⟨⟨Z259,Z1501,(R (R Z3258 u123 123) u125 125),Z4078⟩,⟨(R Z560 u107 107),Z1653,Z3578,(R Z560 u107 107)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2026,Z3864,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1144 21),(R (R Z2645 u116 116) u123 123),Z3969,(R u21 Z1144 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
