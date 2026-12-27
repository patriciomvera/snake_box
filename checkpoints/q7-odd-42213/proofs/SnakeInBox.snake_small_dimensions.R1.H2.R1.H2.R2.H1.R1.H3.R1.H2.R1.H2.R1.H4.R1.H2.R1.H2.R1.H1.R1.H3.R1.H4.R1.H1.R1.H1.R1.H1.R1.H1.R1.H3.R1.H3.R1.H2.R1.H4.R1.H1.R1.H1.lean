import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s2755667 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3195245) (lf 286725) (lf 286725)) (lf 385069) (lf 8486466157489704943750) (lf 909419)) (node (node (lf 918828891648401540) (lf 138548935098396) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318390276241) (lf 14027448519) (lf 16712114389)) (node (node (lf 120409073885339) (lf 125356540198966) (lf 120409073885339) (lf 120409073885339)) (lf 16845889723) (lf 136904298930391) (lf 3293455)) (node (node (lf 811043) (lf 136354475212896) (lf 811043) (lf 811043)) (lf 12953575613) (lf 106993846205060452603936802) (lf 3547567))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (lf 4094042157) (lf 119310502109321) (lf 15906480301)) (node (node (lf 44531361898505) (lf 138549069316126) (lf 44531361898505) (lf 44531361898505)) (lf 12550840499) (lf 14027448465) (lf 8389615675)) (node (node (lf 103364831715468) (lf 136352327729216) (lf 103364831715468) (lf 103364831715468)) (lf 106115557187741) (lf 6376087579) (lf 3178789)) (node (lf 125905424130181) (lf 46734412161093) (lf 9003074083391570215076) (lf 3162443))) (node (node (node (lf 13355835527) (lf 86871082516496) (lf 13355835527) (lf 13355835527)) (lf 3288719399) (lf 12175328519692063703106) (lf 16040960233)) (node (node (lf 237587) (lf 105564391079976) (lf 237587) (lf 237587)) (lf 1396149973036711974) (lf 14430150867) (lf 1139548161054703804)) (node (node (lf 855771900802154638) (lf 16643981379) (lf 855771900802154638) (lf 855771900802154638)) (lf 9298023808194401697964) (lf 51132995575837) (lf 3309867)) (node (lf 56628540137479) (lf 125908377247941) (lf 1071984270166769830) (lf 3359063))) (node (node (node (lf 79791760605864921497911300) (lf 86871887822876) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8781505959783715618958) (lf 100344827939109294114897932) (lf 811059)) (node (node (lf 100615985488007) (lf 109963242962996) (lf 100615985488007) (lf 100615985488007)) (lf 105565331554472) (lf 1761367) (lf 3162371)) (node (node (lf 87046201075363972919820304) (lf 126458065109076) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115691307167) (lf 6510338129) (lf 3473719)) (node (lf 22542605918217) (lf 98530627489893313900199942) (lf 16712016103) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 1204357) (lf 1204357)) (lf 385059) (lf 57729796874249) (lf 1958123)) (node (node (lf 9961593105863934074886) (lf 100066161770526) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879686289) (lf 1071971074416623758) (lf 16980549813)) (node (node (lf 981886983818403986) (lf 136351656640566) (lf 981886983818403986) (lf 981886983818403986)) (lf 1548349) (lf 136903762026697) (lf 3375385)) (node (node (lf 29139809902597) (lf 15772450916) (lf 29139809902597) (lf 29139809902597)) (lf 12953559201) (lf 55531981545509) (lf 3293509))) (node (node (node (lf 13221798021) (lf 3473785) (lf 13221798021) (lf 13221798021)) (lf 7315234853) (lf 8560226109437932765320) (lf 9298226494919463764140)) (node (node (lf 97317584773257) (lf 12885426211) (lf 97317584773257) (lf 97317584773257)) (lf 837769598330101906) (lf 15101206729) (lf 16980598971)) (node (node (lf 10551816850933027127310) (lf 14227767363) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 139100906021021) (lf 137453652033690) (lf 3326245)) (node (lf 125906229436549) (lf 55530236715013) (lf 61029808136231) (lf 3293515))) (node (node (node (lf 1122313) (lf 100065222246416) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 1695939) (lf 16040730801)) (node (node (lf 237573) (lf 116559507521576) (lf 237573) (lf 237573)) (lf 105015642742935) (lf 14430134419) (lf 139104597409980)) (node (node (lf 35736342749213) (lf 116561655005256) (lf 35736342749213) (lf 35736342749213)) (lf 35738356211759) (lf 53332690034775) (lf 3260721)) (node (lf 127005338443943) (lf 7822338331541218279556) (lf 57731273498697) (lf 3539287))) (node (node (node (lf 92918464454789) (lf 100066027552796) (lf 92918464454789) (lf 92918464454789)) (lf 35737416605737) (lf 13758931085) (lf 2007267)) (node (node (lf 819742003734659206) (lf 125356405981236) (lf 819742003734659206) (lf 819742003734659206)) (lf 136352328220840) (lf 188022327492678) (lf 3252619)) (node (node (lf 106113677910161) (lf 138552693194836) (lf 106113677910161) (lf 106113677910161)) (lf 12819325087) (lf 6510321697) (lf 3162431)) (node (lf 10920688686960707141640) (lf 127007486189767) (lf 16712016101) (lf 3539297)))) (node (node (node (node (lf 1597587) (lf 3309935) (lf 1597587) (lf 1597587)) (lf 10994736881380318609442) (lf 12101532530700077023240) (lf 68726792429645)) (node (node (lf 96217938927759) (lf 109961766567966) (lf 96217938927759) (lf 96217938927759)) (lf 1466419) (lf 53331750395977) (lf 2039929)) (node (node (lf 6241361947) (lf 109964048269376) (lf 6241361947) (lf 6241361947)) (lf 35738221977645) (lf 1117012018962530504) (lf 3490073)) (node (node (lf 55528357404677) (lf 15772467302) (lf 55528357404677) (lf 55528357404677)) (lf 581699) (lf 13134550210374361710628) (lf 3227975))) (node (node (node (lf 4764803079) (lf 3219847) (lf 4764803079) (lf 4764803079)) (lf 15906250925) (lf 647245) (lf 16040911055)) (node (node (lf 7674638256168252833928) (lf 15033172003) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685058213) (lf 8265082710607389065360) (lf 2072701)) (node (node (lf 10551960982613844549646) (lf 15033172035) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 106115557073053) (lf 68725718605909) (lf 3408169)) (node (lf 1026919682631049348) (lf 97926681079912863791333380) (lf 13208337187768711561254) (lf 3211601))) (node (node (node (lf 40134925950983) (lf 109960827043856) (lf 40134925950983) (lf 40134925950983)) (lf 12819243183) (lf 1053962173398220994) (lf 1071986469257216176)) (node (node (lf 696325) (lf 126455112319016) (lf 696325) (lf 696325)) (lf 16711606453) (lf 6241820741) (lf 1949886)) (node (node (lf 6509830175) (lf 126457259802696) (lf 6509830175) (lf 6509830175)) (lf 11732417495893935570990) (lf 53332689936415) (lf 3277107)) (node (lf 127005338427527) (lf 1630279) (lf 57731273269289) (lf 3277149))) (node (node (node (lf 756683911430455428) (lf 109961632350236) (lf 756683911430455428) (lf 756683911430455428)) (lf 11215908654132681343016) (lf 5436465223) (lf 2056403)) (node (node (lf 1269787) (lf 138550545711156) (lf 1269787) (lf 1269787)) (lf 4228341811) (lf 118761685926038) (lf 3350935)) (node (node (lf 123705863938193) (lf 14362173526) (lf 123705863938193) (lf 123705863938193)) (lf 12819226783) (lf 15101264080) (lf 3309887)) (node (lf 10920940892388331929608) (lf 127007083520135) (lf 136904835899561) (lf 3457381)))) (node (node (node (node (lf 303109) (lf 3391859) (lf 303109) (lf 303109)) (lf 1532079) (lf 119310502125705) (lf 15906676941)) (node (node (lf 927837190414786694) (lf 125354929586206) (lf 927837190414786694) (lf 927837190414786694)) (lf 3959873587) (lf 12396644407632502292496) (lf 16712016089)) (node (node (lf 87971467575436) (lf 125357211287616) (lf 87971467575436) (lf 87971467575436)) (lf 68723839311901) (lf 6376104027) (lf 3359007)) (node (node (lf 88255274414894044026257412) (lf 16644923512) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1630403) (lf 9003074085041039229124) (lf 3424585))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (lf 15906349229) (lf 745551) (lf 16040714415)) (node (node (lf 10403111059) (lf 16643981347) (lf 10403111059) (lf 10403111059)) (lf 1396149973036711974) (lf 5704933395) (lf 8389500989)) (node (node (lf 105014031999119) (lf 15435874371) (lf 105014031999119) (lf 105014031999119)) (lf 139100905971885) (lf 68725987057741) (lf 3162411)) (node (lf 30239321546759) (lf 112713432342661) (lf 131407143297191) (lf 3375445))) (node (node (node (lf 2751602697) (lf 126453501706256) (lf 2751602697) (lf 2751602697)) (lf 16040452263) (lf 7315529805) (lf 1007715)) (node (node (lf 10182981059645553131524) (lf 100067638165556) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 12953493673) (lf 134154915848402) (lf 8389402689)) (node (node (lf 6509830173) (lf 138551887888456) (lf 6509830173) (lf 6509830173)) (lf 12953575611) (lf 12913148743045081579550) (lf 3473717)) (node (lf 1035927981128999046) (lf 47833655336967) (lf 66527500509225) (lf 3277151))) (node (node (node (lf 112710479126669) (lf 125354795368476) (lf 112710479126669) (lf 112710479126669)) (lf 11879702697) (lf 6375989319) (lf 1728691)) (node (node (lf 87421711769747) (lf 109963377180726) (lf 87421711769747) (lf 87421711769747)) (lf 12685107355) (lf 123709622509781) (lf 3547567)) (node (node (lf 1008911880453079196) (lf 125359358771296) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 4362592305) (lf 123709555343520) (lf 3440961)) (node (lf 11879653541) (lf 127008023044231) (lf 15638012073) (lf 3457383))))) (node (node (node (node (node (lf 548869) (lf 3244397) (lf 548869) (lf 548869)) (lf 368675) (lf 1646665) (lf 876643)) (node (node (lf 918828892453707908) (lf 10603487262) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879686313) (lf 16040730831) (lf 16712114357)) (node (node (lf 102815008776339) (lf 126456051843126) (lf 102815008776339) (lf 102815008776339)) (lf 12550824091) (lf 136903762043081) (lf 3457297)) (node (node (lf 1351717) (lf 138553498501216) (lf 1351717) (lf 1351717)) (lf 12953575601) (lf 15504023779) (lf 3178821))) (node (node (node (lf 13221568645) (lf 3408249) (lf 13221568645) (lf 13221568645)) (lf 7315267629) (lf 119311039013001) (lf 139104127590605)) (node (node (lf 44533509529617) (lf 11274616867) (lf 44533509529617) (lf 44533509529617)) (lf 12148170899) (lf 14027432137) (lf 8255135803)) (node (node (lf 1302559) (lf 138551351017536) (lf 1302559) (lf 1302559)) (lf 139101174472891) (lf 104576584825608357357961242) (lf 3227941)) (node (lf 99517413499013) (lf 55530505183301) (lf 9003074085041038983332) (lf 3195211))) (node (node (node (lf 11208417415) (lf 9663963152) (lf 11208417415) (lf 11208417415)) (lf 4228259887) (lf 1695949) (lf 16040960209)) (node (node (lf 434195) (lf 11274838056) (lf 434195) (lf 434195)) (lf 12819292327) (lf 14698586323) (lf 139105000128700)) (node (node (lf 855771350710796430) (lf 16644595832) (lf 855771350710796430) (lf 855771350710796430)) (lf 1564735) (lf 68725718556701) (lf 3178801)) (node (lf 88858040197222780681601030) (lf 117111747289221) (lf 1071983720075411622) (lf 3408215))) (node (node (node (lf 92918464454791) (lf 10469269532) (lf 92918464454791) (lf 92918464454791)) (lf 1450033) (lf 14027432133) (lf 679987)) (node (node (lf 118208171532423) (lf 116560312827956) (lf 118208171532423) (lf 118208171532423)) (lf 136352328237236) (lf 52232641470535) (lf 3187075)) (node (node (lf 88521357631633) (lf 14227955796) (lf 88521357631633) (lf 88521357631633)) (lf 12953575599) (lf 53332689952801) (lf 3506487)) (node (lf 57727112241189) (lf 98531217785703672605851654) (lf 15638257865) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3211631) (lf 1597573) (lf 1597573)) (lf 483375) (lf 12101532530700077023300) (lf 1925347)) (node (node (lf 9961593105864873598982) (lf 105563719991326) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12953460905) (lf 1712209) (lf 16443547861)) (node (node (lf 981886983952621714) (lf 138550679928886) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738222026805) (lf 136904298930377) (lf 3408153)) (node (node (lf 55528894308389) (lf 136354743648356) (lf 55528894308389) (lf 55528894308389)) (lf 869299194305052832) (lf 59930162274341) (lf 3342661))) (node (node (node (lf 882795696314450053) (lf 3506553) (lf 882795696314450053) (lf 882795696314450053)) (lf 7315365933) (lf 8560262138234951729288) (lf 1957999)) (node (node (lf 6493974569610265067656) (lf 13422362659) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1482805) (lf 123709085524113) (lf 2056411)) (node (node (lf 10551960966121102983182) (lf 14228676692) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 106115557138605) (lf 53332555817045) (lf 3211559)) (node (lf 810742502202318980) (lf 55531042086981) (lf 13208364209916567371846) (lf 3342667))) (node (node (node (lf 1140924423) (lf 105562780467216) (lf 1140924423) (lf 1140924423)) (lf 7449468967) (lf 1794255) (lf 15906709713)) (node (node (lf 434205) (lf 117659019165736) (lf 434205) (lf 434205)) (lf 855784546461073558) (lf 14698569875) (lf 2048238)) (node (node (lf 53328528793629) (lf 117661166649416) (lf 53328528793629) (lf 53328528793629)) (lf 35738356211743) (lf 53332690034719) (lf 3309873)) (node (lf 127005875314855) (lf 8412634141899923931268) (lf 57731273498665) (lf 3359067))) (node (node (node (lf 110510650499205) (lf 105563585773596) (lf 110510650499205) (lf 110510650499205)) (lf 26941055115281) (lf 15906480269) (lf 2007251)) (node (node (lf 963857191810515078) (lf 126455917625396) (lf 963857191810515078) (lf 963857191810515078)) (lf 1531963) (lf 188022797295686) (lf 3260675)) (node (node (lf 123705863954577) (lf 123159664394326) (lf 123705863954577) (lf 123705863954577)) (lf 105015642808479) (lf 6510223393) (lf 3211583)) (node (lf 10920940892388331929636) (lf 113812943986823) (lf 15638241481) (lf 3342691)))) (node (node (node (node (lf 106662426886276) (lf 3342703) (lf 106662426886276) (lf 106662426886276)) (lf 1433773) (lf 12101532530700077006856) (lf 68726792429613)) (node (node (lf 113810124972175) (lf 116558836432926) (lf 113810124972175) (lf 113810124972175)) (lf 3691421747) (lf 53331750395921) (lf 25233924200)) (node (node (lf 103914654638235) (lf 116561118134336) (lf 103914654638235) (lf 103914654638235)) (lf 35738221977629) (lf 1117015867454570696) (lf 3522841)) (node (node (lf 55528894275589) (lf 136354877866086) (lf 55528894275589) (lf 55528894275589)) (lf 680003) (lf 13134568224772871192612) (lf 3342663))) (node (node (node (lf 4764852231) (lf 3375485) (lf 4764852231) (lf 4764852231)) (lf 12684992677) (lf 630851) (lf 16040911023)) (node (node (lf 221203) (lf 15301640227) (lf 221203) (lf 221203)) (lf 1098981675319574692) (lf 1728595) (lf 8389615709)) (node (node (lf 88521357615255) (lf 15033983072) (lf 88521357615255) (lf 88521357615255)) (lf 139101174472877) (lf 53332555767885) (lf 3424553)) (node (lf 1368103) (lf 97926681115943859833552900) (lf 13208364209916567142438) (lf 3244369))) (node (node (node (lf 1140924421) (lf 116557896908816) (lf 1140924421) (lf 1140924421)) (lf 16040468655) (lf 1679437) (lf 130857723101360)) (node (node (lf 696373) (lf 11275165736) (lf 696373) (lf 696373)) (lf 12953510057) (lf 1531274456545771588) (lf 16779165886)) (node (node (lf 53330676293663) (lf 13422649416) (lf 53330676293663) (lf 53330676293663)) (lf 11732417495893935505438) (lf 52232909938719) (lf 3309875)) (node (lf 127005875298439) (lf 47834058006599) (lf 66527500738633) (lf 3162463))) (node (node (node (lf 900812293645844612) (lf 116558702215196) (lf 900812293645844612) (lf 900812293645844612)) (lf 11215841098488869093392) (lf 6376005711) (lf 2056371)) (node (node (lf 32437673631771) (lf 105565330604086) (lf 32437673631771) (lf 32437673631771)) (lf 4228341787) (lf 972895731106496662) (lf 3416479)) (node (node (lf 123708011454621) (lf 15772336214) (lf 123708011454621) (lf 123708011454621)) (lf 7084410014100092207262) (lf 123709555343520) (lf 3350935)) (node (lf 10920940892388331913224) (lf 127008023109831) (lf 128108474212521) (lf 3539301)))) (node (node (node (node (lf 565253) (lf 3473779) (lf 565253) (lf 565253)) (lf 128655344124076) (lf 119311039013061) (lf 15906676909)) (node (node (lf 927837191354310790) (lf 126454441230366) (lf 927837191354310790) (lf 927837191354310790)) (lf 3691405331) (lf 123709085573321) (lf 136905574121688)) (node (node (lf 103364831715482) (lf 126456722931776) (lf 103364831715482) (lf 103364831715482)) (lf 68723570810925) (lf 6241869851) (lf 3490079)) (node (node (lf 95119098552453) (lf 16912449643) (lf 95119098552453) (lf 95119098552453)) (lf 1728707) (lf 9003074085041039229092) (lf 3457353))) (node (node (node (lf 13355786375) (lf 3211649) (lf 13355786375) (lf 13355786375)) (lf 15906218125) (lf 876623) (lf 16040911055)) (node (node (lf 12013756563) (lf 16912449571) (lf 12013756563) (lf 12013756563)) (lf 170428463505458) (lf 6107619411) (lf 8389369917)) (node (node (lf 7010483411371519295630) (lf 15436636262) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 139100905971869) (lf 53332555702301) (lf 3195179)) (node (lf 56628540153895) (lf 125908377215173) (lf 1071984270166999238) (lf 3391829))) (node (node (node (lf 4899086345) (lf 9664552976) (lf 4899086345) (lf 4899086345)) (lf 12819226767) (lf 6241755205) (lf 1007699)) (node (node (lf 100615985488019) (lf 105565196386356) (lf 100615985488019) (lf 100615985488019)) (lf 16711688373) (lf 1098997070630109380) (lf 8120967233)) (node (node (lf 4362346513) (lf 117661971955796) (lf 4362346513) (lf 4362346513)) (lf 106115691372719) (lf 1843297) (lf 3522869)) (node (lf 1035927981531652230) (lf 56629748359175) (lf 15638257893) (lf 3318163))) (node (node (node (lf 95118293049477) (lf 126454307012636) (lf 95118293049477) (lf 95118293049477)) (lf 106114751783057) (lf 7449731143) (lf 1126034062429536434)) (node (node (lf 102815008792731) (lf 116560447045686) (lf 102815008792731) (lf 102815008792731)) (lf 16845873339) (lf 119311441764553) (lf 3383707)) (node (node (lf 303139) (lf 126458870415456) (lf 303139) (lf 303139)) (lf 4362575905) (lf 123709555343520) (lf 3473729)) (node (lf 15637749925) (lf 7896134315035445444742) (lf 136904835670185) (lf 3506535))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309933) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483373) (lf 44535120453701) (lf 1007723)) (node (node (lf 1171471) (lf 92369580261406) (lf 1171471) (lf 1171471)) (lf 106114751766673) (lf 16040714439) (lf 16980549861)) (node (node (lf 837756402579759250) (lf 12214689846) (lf 837756402579759250) (lf 837756402579759250)) (lf 16845856923) (lf 123709622493385) (lf 3522833)) (node (node (lf 29140078370853) (lf 126459138850916) (lf 29140078370853) (lf 29140078370853)) (lf 12953575585) (lf 1053968771944571074) (lf 3195205))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (lf 4094009381) (lf 128107668906121) (lf 139104127590573)) (node (node (lf 82209907429028706310520840) (lf 12080021539) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 12550856883) (lf 15101206733) (lf 2072827)) (node (node (lf 52231030448159) (lf 13422362691) (lf 52231030448159) (lf 52231030448159)) (lf 103916399665309) (lf 14698569883) (lf 3260709)) (node (lf 125906229502117) (lf 55531042054213) (lf 1892455) (lf 3244363))) (node (node (node (lf 13355901063) (lf 92368640737296) (lf 13355901063) (lf 13355901063)) (lf 3288719375) (lf 1679555) (lf 16040960177)) (node (node (lf 696339) (lf 13087604776) (lf 696339) (lf 696339)) (lf 12819292311) (lf 14295916691) (lf 139105000063164)) (node (node (lf 1318945) (lf 16912449603) (lf 1318945) (lf 1318945)) (lf 35738356244535) (lf 105181121531399715726917660) (lf 3211569)) (node (lf 88859811084653856798556166) (lf 125907840311429) (lf 1908841) (lf 3473751))) (node (node (node (lf 110510650499207) (lf 92369446043676) (lf 110510650499207) (lf 110510650499207)) (lf 35737416622121) (lf 15906513101) (lf 1666398938913718322)) (node (node (lf 118209782210711) (lf 117659824472116) (lf 118209782210711) (lf 118209782210711)) (lf 136351657132200) (lf 1540282755446358086) (lf 3195139)) (node (node (lf 106113677910173) (lf 15772319828) (lf 106113677910173) (lf 106113677910173)) (lf 12953575583) (lf 6510338081) (lf 3522871)) (node (lf 26940786663433) (lf 98531217821735768159698950) (lf 15638257833) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3244399) (lf 1204359) (lf 1204359)) (lf 876591) (lf 12101424440460528091144) (lf 2056427)) (node (node (lf 87420906365063) (lf 10603749406) (lf 87420906365063) (lf 87420906365063)) (lf 11879653521) (lf 53331750412361) (lf 16443547829)) (node (node (lf 1286173) (lf 12885450816) (lf 1286173) (lf 1286173)) (lf 68723839311931) (lf 1008925627905638600) (lf 3424537)) (node (node (lf 55528088969221) (lf 138553766936676) (lf 55528088969221) (lf 55528088969221)) (lf 1597507) (lf 13134568226422340206660) (lf 3162439))) (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 8560262142083443769480) (lf 1648378493627121710)) (node (node (lf 7674638256168252850316) (lf 14227767331) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094074917) (lf 14027399313) (lf 2056379)) (node (node (lf 10551960982613844549658) (lf 14362001475) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 106115557138589) (lf 68725987057755) (lf 3309863)) (node (lf 1026915284316102788) (lf 55531042021381) (lf 13208364209916567371814) (lf 3539277))) (node (node (node (lf 2751537159) (lf 9664225296) (lf 2751537159) (lf 2751537159)) (lf 7449600047) (lf 1925327) (lf 130857723298000)) (node (node (lf 696349) (lf 123156577386536) (lf 696349) (lf 696349)) (lf 12953510069) (lf 8043744303020015894674) (lf 16779165886)) (node (node (lf 2214846481) (lf 123158724870216) (lf 2214846481) (lf 2214846481)) (lf 34638576148511) (lf 53332690001999) (lf 3326257)) (node (lf 127004935774343) (lf 8412670170696942895236) (lf 66527500755017) (lf 3178845))) (node (node (node (lf 110512261111941) (lf 10469531676) (lf 110512261111941) (lf 110512261111941)) (lf 35737416605713) (lf 1062963875027648652) (lf 2007219)) (node (node (lf 270345) (lf 12080472116) (lf 270345) (lf 270345)) (lf 4228358203) (lf 1540282755446358086) (lf 3293443)) (node (node (lf 123708011454623) (lf 125358687682646) (lf 123708011454623) (lf 123708011454623)) (lf 12819292335) (lf 12986944728738600452128) (lf 3244351)) (node (lf 89464347790445215167578120) (lf 127008023060679) (lf 15638241449) (lf 3375461)))) (node (node (node (node (lf 73733) (lf 3482023) (lf 73733) (lf 73733)) (lf 1532077) (lf 114912455614661) (lf 13429788191944845393964)) (node (node (lf 113810124955783) (lf 117658348077086) (lf 113810124955783) (lf 113810124955783)) (lf 3959857203) (lf 53331750363153) (lf 16712114409)) (node (node (lf 103914386186381) (lf 117660629778496) (lf 103914386186381) (lf 103914386186381)) (lf 68723839311925) (lf 1117015867454554312) (lf 3244315)) (node (node (lf 88253503491431971867082756) (lf 138553901154406) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 811075) (lf 13134568226422339960868) (lf 3375433))) (node (node (node (lf 4765048839) (lf 3391869) (lf 4765048839) (lf 4765048839)) (lf 11611185293) (lf 745549) (lf 1958095)) (node (node (lf 417811) (lf 15435874339) (lf 417811) (lf 417811)) (lf 1499191) (lf 5839167571) (lf 8389615677)) (node (node (lf 105014166282391) (lf 15301640259) (lf 105014166282391) (lf 105014166282391)) (lf 139101174472861) (lf 68725987057749) (lf 3457321)) (node (lf 30239724216359) (lf 117111747322053) (lf 131407277777095) (lf 3293521))) (node (node (node (lf 2751537157) (lf 117657408552976) (lf 2751537157) (lf 2751537157)) (lf 12819226791) (lf 5436448837) (lf 130857454665904)) (node (node (lf 5704687645) (lf 136350717116456) (lf 5704687645) (lf 5704687645)) (lf 16711688375) (lf 1098997070630109380) (lf 8389599329)) (node (node (lf 2214830097) (lf 15772221512) (lf 2214830097) (lf 2214830097)) (lf 106115691405495) (lf 52232641437727) (lf 3375413)) (node (lf 819750800968704134) (lf 56630151028807) (lf 66527500738601) (lf 3211615))) (node (node (node (lf 86321394720901) (lf 117658213859356) (lf 86321394720901) (lf 86321394720901)) (lf 11215908654132681342992) (lf 7449747535) (lf 1859795)) (node (node (lf 50031738740763) (lf 12214362166) (lf 50031738740763) (lf 50031738740763)) (lf 8254906427) (lf 118761685827734) (lf 3482023)) (node (node (lf 123708011454609) (lf 136353804124246) (lf 123708011454609) (lf 123708011454609)) (lf 1581121) (lf 15101264032) (lf 3375425)) (node (lf 97318121824421) (lf 118211393151111) (lf 16712016073) (lf 3359079)))) (node (node (node (node (lf 4630814725) (lf 3539315) (lf 4630814725) (lf 4630814725)) (lf 1417261) (lf 114912455598217) (lf 16980484301)) (node (node (lf 9346855575561) (lf 10604077086) (lf 9346855575561) (lf 9346855575561)) (lf 92484965266054652776169490) (lf 14027448521) (lf 2056315)) (node (node (lf 846764701413228684) (lf 12885778496) (lf 846764701413228684) (lf 846764701413228684)) (lf 95507501207548606221221916) (lf 6376087635) (lf 3522847)) (node (node (lf 125905692598437) (lf 16913358972) (lf 125905692598437) (lf 125905692598437)) (lf 1859779) (lf 8707908163813707907236) (lf 3490121))) (node (node (node (lf 10134610055) (lf 3309953) (lf 10134610055) (lf 10134610055)) (lf 8707709976289488437388) (lf 745539) (lf 16040911023)) (node (node (lf 14161240211) (lf 98967321215016) (lf 14161240211) (lf 14161240211)) (lf 170427993702438) (lf 5839151123) (lf 14020088513050138345532)) (node (node (lf 855771900802187414) (lf 876611) (lf 855771900802187414) (lf 855771900802187414)) (lf 139100905906333) (lf 68725987057693) (lf 3244331)) (node (lf 56627600613383) (lf 117111478853765) (lf 1071984270166999206) (lf 3473749))) (node (node (node (lf 40134926016521) (lf 136349106503696) (lf 40134926016521) (lf 40134926016521)) (lf 16040583343) (lf 7315497029) (lf 1007667)) (node (node (lf 118208171532435) (lf 12080144436) (lf 118208171532435) (lf 118208171532435)) (lf 16711590057) (lf 134154714497220) (lf 211114555015232)) (node (node (lf 6509830161) (lf 123159530176596) (lf 6509830161) (lf 6509830161)) (lf 106115691372703) (lf 6510338141) (lf 3359031)) (node (lf 1384489) (lf 56630687948871) (lf 136904835916005) (lf 3342687))) (node (node (node (lf 112710479093893) (lf 10469859356) (lf 112710479093893) (lf 112710479093893)) (lf 12953460911) (lf 5302181903) (lf 16980582645)) (node (node (lf 120407194837147) (lf 117659958689846) (lf 120407194837147) (lf 120407194837147)) (lf 12819325107) (lf 136903762043093) (lf 3178761)) (node (node (lf 319523) (lf 15033262176) (lf 319523) (lf 319523)) (lf 4362477601) (lf 1859683) (lf 3506497)) (node (lf 11879653513) (lf 8486430125394151096454) (lf 9150634525732254580904) (lf 3539303))))) (node (node (node (node (node (lf 1106053) (lf 3342701) (lf 1106053) (lf 1106053)) (lf 876589) (lf 40136939708425) (lf 1941739)) (node (node (lf 25840603766799) (lf 98966650126366) (lf 25840603766799) (lf 25840603766799)) (lf 12953460909) (lf 13893165199) (lf 16980549845)) (node (node (lf 981886983952629915) (lf 15772074038) (lf 981886983952629915) (lf 981886983952629915)) (lf 9224227824150620029082) (lf 136904298930389) (lf 3277077)) (node (node (lf 55528357437477) (lf 15301697636) (lf 55528357437477) (lf 55528357437477)) (lf 12953559217) (lf 1876069) (lf 3227973))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (lf 3020201997) (lf 8560262142083443769540) (lf 130307497500845)) (node (node (lf 82209907429036952849072136) (lf 12214255651) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12550824083) (lf 14027432081) (lf 16980599003)) (node (node (lf 52231030431759) (lf 13423370312) (lf 52231030431759) (lf 52231030431759)) (lf 139100906021045) (lf 16846119067) (lf 3309861)) (node (lf 125905692565637) (lf 46734143692805) (lf 57731273252903) (lf 3260747))) (node (node (node (lf 13356032135) (lf 98965710602256) (lf 13356032135) (lf 13356032135)) (lf 7449485359) (lf 1925325) (lf 16040927441)) (node (node (lf 5704687635) (lf 109962437656616) (lf 5704687635) (lf 5704687635)) (lf 12282290327) (lf 14698602707) (lf 1139548161054703804)) (node (node (lf 2214846493) (lf 16913031292) (lf 2214846493) (lf 2214846493)) (lf 35738356244511) (lf 105181121517887267174711324) (lf 3244337)) (node (lf 88859811120685952352403462) (lf 125908377182341) (lf 66527500755045) (lf 3490135))) (node (node (node (lf 110512261111943) (lf 98966515908636) (lf 110512261111943) (lf 110512261111943)) (lf 26941189333009) (lf 15906480325) (lf 2056437)) (node (node (lf 118209782145159) (lf 123157382692916) (lf 118209782145159) (lf 118209782145159)) (lf 136352328237224) (lf 188022797295698) (lf 3227907)) (node (node (lf 123705863954589) (lf 136353669906516) (lf 123705863954589) (lf 123705863954589)) (lf 12819325111) (lf 6510321745) (lf 3178813)) (node (lf 26940786647049) (lf 118211393167559) (lf 136904835915977) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (lf 876603) (lf 12101532526851584983048) (lf 1941613)) (node (node (lf 96216999387271) (lf 13087522846) (lf 96216999387271) (lf 96216999387271)) (lf 12953460881) (lf 44535523123217) (lf 16443416757)) (node (node (lf 4093878299) (lf 13087801408) (lf 4093878299) (lf 4093878299)) (lf 68723570860085) (lf 1117015867454570708) (lf 3473689)) (node (node (lf 55528894341157) (lf 15435915366) (lf 55528894341157) (lf 55528894341157)) (lf 565315) (lf 13134568226422340206628) (lf 3211591))) (node (node (node (lf 2617319431) (lf 3187075) (lf 2617319431) (lf 2617319431)) (lf 12685025453) (lf 8560262142083443753096) (lf 1958119)) (node (node (lf 7674638256168252850312) (lf 14362001443) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1387141674136125476) (lf 15101206673) (lf 16846119099)) (node (node (lf 86441664369572614550798350) (lf 14362894422) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 139101174472885) (lf 53332555816989) (lf 3375401)) (node (lf 1026919682362613892) (lf 97926090784102505085681668) (lf 108202919607636519910162470) (lf 3178833))) (node (node (node (lf 4899020807) (lf 13087408144) (lf 4899020807) (lf 4899020807)) (lf 11879702695) (lf 1794243) (lf 130857723297968)) (node (node (lf 434181) (lf 125355600674856) (lf 434181) (lf 434181)) (lf 12282405033) (lf 1744981) (lf 2048190)) (node (node (lf 4362346527) (lf 125357748158536) (lf 4362346527) (lf 4362346527)) (lf 34638307647519) (lf 53332690001951) (lf 3162419)) (node (lf 127005875364007) (lf 8412670172895966150788) (lf 66527500754985) (lf 3244381))) (node (node (node (lf 110512261177481) (lf 13087506460) (lf 110512261177481) (lf 110512261177481)) (lf 35737416572945) (lf 1695823) (lf 2056419)) (node (node (lf 18790744072) (lf 136351522422836) (lf 18790744072) (lf 18790744072)) (lf 4094124083) (lf 118761685926086) (lf 3326211)) (node (node (lf 106113677893777) (lf 126458199326806) (lf 106113677893777) (lf 106113677893777)) (lf 12819292319) (lf 123709622460577) (lf 3277119)) (node (lf 10920940888539839889416) (lf 118210990497927) (lf 136904835899593) (lf 3391845)))) (node (node (node (node (lf 4630585349) (lf 3359091) (lf 4630585349) (lf 4630585349)) (lf 1925293) (lf 119311039013063) (lf 16980484325)) (node (node (lf 783713206245908614) (lf 123155906297886) (lf 783713206245908614) (lf 783713206245908614)) (lf 3557187603) (lf 12396576851988690042896) (lf 16712114393)) (node (node (lf 846764701413228684) (lf 123158187999296) (lf 846764701413228684) (lf 846764701413228684)) (lf 68723839311917) (lf 1794139) (lf 3277083)) (node (node (lf 88255274378863047984037892) (lf 16643981419) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1614019) (lf 130307497435301) (lf 3408201))) (node (node (node (lf 9597689991) (lf 3416479) (lf 9597689991) (lf 9597689991)) (lf 15906218149) (lf 647235) (lf 1958063)) (node (node (lf 679955) (lf 1925155) (lf 679955) (lf 679955)) (lf 34638307680295) (lf 6107603027) (lf 8389501021)) (node (node (lf 105014032031887) (lf 15302418532) (lf 105014032031887) (lf 105014032031887)) (lf 103915996946589) (lf 53332555767837) (lf 3522857)) (node (lf 56628003282983) (lf 125907840344261) (lf 128108608413863) (lf 3342673))) (node (node (node (lf 4899020805) (lf 123154966773776) (lf 4899020805) (lf 4899020805)) (lf 11745419407) (lf 6241787981) (lf 129757943038128)) (node (node (lf 5704687621) (lf 138549740404776) (lf 5704687621) (lf 5704687621)) (lf 16711606441) (lf 118761551708356) (lf 8389599297)) (node (node (lf 4362346525) (lf 136352864600136) (lf 4362346525) (lf 4362346525)) (lf 106115691405471) (lf 12913153249393756454942) (lf 3391797)) (node (lf 1035923583082487942) (lf 56630687899719) (lf 57731139051561) (lf 3244383))) (node (node (node (lf 95118293082253) (lf 123155772080156) (lf 95118293082253) (lf 95118293082253)) (lf 97318524493969) (lf 5436465167) (lf 1859763)) (node (node (lf 10404369013426366930962) (lf 13087719478) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12819341499) (lf 118211594469526) (lf 3514795)) (node (node (lf 864779649745649808) (lf 138552827412566) (lf 864779649745649808) (lf 864779649745649808)) (lf 35738356162593) (lf 15101198496) (lf 3408193)) (node (lf 11879653543) (lf 127007486173319) (lf 16712016041) (lf 3408231)))) (node (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (lf 3288703013) (lf 128107668906181) (lf 16980484269)) (node (node (lf 26939175854089) (lf 136350046027806) (lf 26939175854089) (lf 26939175854089)) (lf 12282405043) (lf 15101206735) (lf 8389615707)) (node (node (lf 103364630364300) (lf 15772155968) (lf 103364630364300) (lf 103364630364300)) (lf 106115557187765) (lf 8255168603) (lf 3211553)) (node (node (lf 125906229469349) (lf 138555109113976) (lf 125906229469349) (lf 125906229469349)) (lf 1613893) (lf 9003056068993060733092) (lf 3539273))) (node (node (node (lf 11208351879) (lf 85771570872336) (lf 11208351879) (lf 11208351879)) (lf 1433647) (lf 876635) (lf 16040714415)) (node (node (lf 945853788618670227) (lf 100066832859176) (lf 945853788618670227) (lf 945853788618670227)) (lf 170428463505446) (lf 6107586579) (lf 139105000128748)) (node (node (lf 855771900802187406) (lf 1925187) (lf 855771900802187406) (lf 855771900802187406)) (lf 7084401006900703232156) (lf 68725718556749) (lf 3260715)) (node (lf 56628540203047) (lf 125907571875973) (lf 1044962122311188646) (lf 3539285))) (node (node (node (lf 4899282953) (lf 138548129792016) (lf 4899282953) (lf 4899282953)) (lf 16040452239) (lf 7315628109) (lf 811091)) (node (node (lf 118209782145171) (lf 13087703092) (lf 118209782145171) (lf 118209782145171)) (lf 16711688361) (lf 134154915848388) (lf 211114554818624)) (node (node (lf 6510092321) (lf 125358553464916) (lf 6510092321) (lf 6510092321)) (lf 12953575607) (lf 53332690051105) (lf 3408183)) (node (lf 26940786663461) (lf 56630687883271) (lf 128108608659657) (lf 3375457))) (node (node (node (lf 112711552966797) (lf 136349911810076) (lf 112711552966797) (lf 112711552966797)) (lf 11879702673) (lf 7449862223) (lf 16712114405)) (node (node (lf 120407060603027) (lf 123157516910646) (lf 120407060603027) (lf 120407060603027)) (lf 12819325083) (lf 123709622509769) (lf 3211535)) (node (node (lf 417827) (lf 15772418144) (lf 417827) (lf 417827)) (lf 11806208975238779502624) (lf 6913040483) (lf 3522881)) (node (lf 8560081976655523119240) (lf 8486466154191170060422) (lf 893035) (lf 3178861))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x139a4d0c3d709c9 0x8d408b49a3896a 0xd8c10d49a58466 0x20dc3f749a786b2) (w 0x1bec3e084ea9353 0x153c4d5c0ef0e12 0x26be2348080935b 0x1b1636486670d89)) (q (w 0x1f02364c54f09d5 0x26ce3ca89b19072 0x198415e49b589d6 0x1fe43b189b78b62) (w 0x1f143e386f50dee 0xf5c2e881bb09d6 0x1bde41c875c8deb 0x20dc41a49b98e12))) (q (q (w 0x167433485a29377 0x168e33b85bc8b3b 0x13624dec6710d95 0x270626189bf8d0e) (w 0x139c4e1c9b10e11 0x139a4e2c05b01de 0x19ac26b49c78cc6 0x19c426c44d789be)) (q (w 0x272634386bf09bf 0x1afa4e5c2930575 0x45a4e6c6870d4a 0x12d427449cf81f2) (w 0x274e1f384f493a3 0x275612a82c303b5 0x275e478861711d1 0x27664b4861712bd)))) (q (q (q (w 0x276e3418689133d 0xd5e1ab83610435 0x238a1b0c57f0b55 0x277647788e10a12) (w 0x248448885091225 0x278635286c293bf 0x1f063e088390f71 0x9824f1c8370eed)) (q (w 0x20c43d149e58c6e 0x27a6254857093cf 0x27824f5c32f13c1 0x27be19789ed8d12) (w 0x205e37d88170cc9 0x1a6a4f8c67d0d35 0xce436149f38d02 0xd9436749f58d4a))) (q (q (w 0x1fe440a87c493ef 0x27ee31786cc93f3 0x16fa4fec8370f75 0x1f9c3f249ff87da) (w 0x28061da84d48fcb 0x13d2501c6a50d81 0x171c4bc4a0587de 0x148428d856c940f)) (q (w 0x14864b289a68a37 0x135a504c61d1399 0x1d7415c43b5876a 0x2836254857a9417) (w 0x283e341867d11e1 0x259a508c6170d89 0x238a509c67d0d0e 0x1ea250ac6890d0e))))) (q (q (q (q (w 0x84422087410fb6 0x182431b821a942f 0x1b0432783230666 0x286e1f780129433) (w 0x1b0a50ec6370c9d 0x1b0a50fc689065e 0x20dc4114a218612 0x130426c4a238eae)) (q (w 0x289e1b28140944b 0x1b0a514c6610b21 0x10b2515c33b0d12 0x1d5a516c42b08c6) (w 0x250c0094757906e 0x28be30e86c49287 0x28c63f888150f79 0x86a519c6a51455))) (q (q (w 0xe6450d436786ce 0x28d630786c49437 0x1fd2412c8271049 0x28e63f68a379072) (w 0x84251dc6a70a51 0x1a1c4f047418e82 0x28fe33686be947b 0x290626580ff0a51)) (q (w 0x290e37d87f50b55 0x291630f82830cad 0x4a513c16d144d 0x278c41a488f911e) (w 0x1ccc4138778906b 0x278e1dd859e8e67 0x1a6a523c6af0cf5 0x279c4054a498a12)))) (q (q (q (w 0x209c3cc49e78882 0x292e35286ca8f33 0x1cf4526c81f0dcd 0xce410d4a4f800a) (w 0x29343d24339864e 0xaba526c441000a 0x20dc3cb4a518526 0x3f42944a538f76)) (q (w 0x295e14982b894ab 0x2966194833d0435 0x1bba52dc18b0b21 0xa8c05f46ef8de2) (w 0x134c32f858c8de3 0x1bce37987bb0fde 0x1f1a3ddc2a50cf5 0x29763b187ef8fce))) (q (q (w 0x195252fc6a70cf5 0x175c2c84a618916 0x105c32a4a638316 0x24641d2891094cb) (w 0x29a636c88f294cf 0x1142535c6190b31 0x195432784810c42 0x86c0fb8a6d8732)) (q (w 0x1aac356825503aa 0x11c36586d10c1a 0x1b422dbc5b90b6e 0x8c43264a6f8586) (w 0x29bc2db4a718caa 0x13f434d45b78b72 0x297427545b98d02 0x1934538862894df)))))) (q (q (q (q (q (w 0x29d636c891294e7 0xaf253bc6ad0435 0xa4c2758a7994ba 0x29f6240865494f7) (w 0x29fe426816310d9 0x1e72540c2630ca9 0x1be4389479d8fce 0x2a0e1d284d28e27)) (q (w 0x12542c0cd10cd 0x282a373c6e90dce 0x19fc2cc46e98df6 0x2a1e529840e9417) (w 0x193c32a84650c51 0x2a2e2eb840e9513 0x291a546c05901dd 0x17c5454a47898e))) (q (q (w 0x23841d288e89517 0x219402f8870951f 0x1cde37c87369523 0x86a3b2c6f90ec9) (w 0x1be43ad4a938392 0x1d6e52782108df3 0xa9e35682a70cf5 0x1b4a39ec73d0421)) (q (w 0x17c2074a4f8686 0x1e963d28440952b 0x86a18fc31f0435 0x21ac54bc337064a) (w 0x1aa43dd4a99923e 0x93c0fb821b03aa 0xaca54dc65514e2 0x295254eca2b0ce6)))) (q (q (q (w 0x1aac3654a9f8d56 0x2a8e30b859a9543 0x21c2552c9a90f2d 0x26a43984aa7819a) (w 0x1e6e40a879a9553 0x34c5424aab8e1e 0x2ee05d82a8950b 0x482556c0770479)) (q (w 0xa441594aaf80ea 0x17c02d88449563 0x2ad6312859a9567 0x2ade0af815910d5) (w 0x1c2a55cc9b901dd 0x1b840024abb93fa 0x34c47846e18dc6 0x283c0c5898c8dc7))) (q (q (w 0x205439a4abd8cfe 0x13a255fc70f0e6b 0x29e42744ac19386 0x29da562c2931587) (w 0x16442a4a778c1a 0x26b60a889ac958f 0xafa386c8270e19 0x1a9436648278696)) (q (w 0x2b2e1a182be9593 0x2b3648a82d511f9 0x2362567c0d510d5 0x32c4384ad181a6) (w 0x2b56065887495a7 0x103256bc2930579 0x2b6e26e8ad9873e 0x2b7627486630579))))) (q (q (q (q (w 0x3ba56fc3c70b3d 0xdbc3694ae180be 0x62c2eb81ee95c7 0x1bec3ae82bc95cb) (w 0x1d7603b80ac8df7 0x2b92573caab01dd 0xda43694ae980be 0x23cc0e588c095d7)) (q (w 0x2bbe065888095db 0x1cba578c8390f29 0x13042784af39072 0xc14181867a95eb) (w 0xd0617c834095ef 0x26257cc6ad15d5 0x2974274409984ae 0xc7a160c2c115f7))) (q (q (w 0x34c4ae431f8656 0x2bfe1cf84d695fb 0x136a580c73703d5 0x19842c74b038982) (w 0x1954232864e960b 0x2ae655c82be960f 0x16aa584c05f03e1 0x21a2585c4e90cbe)) (q (w 0x2440574b0d819a 0x2c4603b8120961f 0x104a589c63d0435 0x1cdc0f64a5394a6) (w 0x2c5626384ee83db 0x2c5e06f84c909e5 0x1b3a58cc0df1285 0x1644284b1b86be)))) (q (q (q (w 0x2a144714b1d80be 0x86a590c681163f 0x1e12190c3210662 0x27e427447859062) (w 0x2c96552840e9647 0x103a593c65f0b61 0x160c2de4b299366 0x1f9c3fd85b09657)) (q (w 0x13a416087c70cc2 0x1f1e518858c8583 0x1fe2518c5e91201 0x2bcc3fa47f9902a) (w 0x2cb62fa894895e7 0x1fc2597c3d10b85 0x24413047f1902a 0x2c9e59384e884c3))) (q (q (w 0x2cc627589b11041 0x2bd2599c0fb060d 0x173c4a84af589f2 0x10c0ea4b358bb2) (w 0x2ce612a82c9166f 0x25ba59dc6170d81 0x1b3259ec961096a 0x2d062e18b3f8cde)) (q (w 0x19525a1c62f0d95 0x125a2c5eb0952 0x6ec4c946ef8dde 0x160c2ed85be968f) (w 0x2d2e02e84129693 0x2ba5a6c3d70581 0xdb41b34b4f811a 0x2d4631586cc86cf))))))) (q (q (q (q (q (q (w 0x19ea5a9c57f0b59 0x1e043bf4b5585f6 0x2d5e25780b08eff 0x16c25acc0250241) (w 0x2d761eb8b5b8afe 0x12225afc2370d89 0x29dc3664b618126 0x1fd4578840e96c7)) (q (w 0x18641db85988feb 0xccc191821a95e3 0x2d9e2c185ba96cb 0x29da38ec7810e39) (w 0x2da636886cf0c6e 0x2dae4ca831910f5 0x2db64ac831910e1 0xaec5b7c3430d9d))) (q (q (w 0x2dce32e869d16e3 0x1b3a5bac66f0b41 0x2dde53b821b06d2 0x2de64ac83a51319) (w 0x2dee01282350359 0x2624d7c027135d 0xe642004099807e 0xff61cc83fc8803)) (q (w 0xfea2c2c39d0b09 0xe6c26643fb8732 0xf3e1cb83ce899b 0xf2a1e4c3970791) (w 0xe5c1e643cb872e 0x274e27f89d2879b 0x18a21ffc39907fd 0x19f455e46298c0e)))) (q (q (q (w 0x2ee18180ba957b 0x70a181c5ff0c29 0x5f40e341c382fa 0x7160be81c4838f) (w 0xeca14ec17f0539 0xe3c1d843b3871e 0xf861c883e08763 0xf8a1f2c39107c9)) (q (w 0x5ec0ca43e38722 0x1856300862c832b 0x16021d7c38f075d 0x5ec0cb45818c06) (w 0x6660bd8198832f 0x2812316c68913e9 0x38c50249f589fe 0x278e34589e2940b))) (q (q (w 0x2b7a55ac6851569 0x17245ae4adf8d16 0x85e10b8a6c96bb 0x269a536c6831641) (w 0x1bb40024b21920e 0x1b9637280048ddb 0x842002c6eb0009 0x1cec10846eb8e72)) (q (w 0x84639f82108e73 0xa7239dc7510539 0x1d3c14e473f8ea6 0x1d3e3d08440853b) (w 0x11023a8c7a30881 0x1ea422047538f4e 0x11063d584408f43 0x148a230c7ad08c1))))) (q (q (q (q (w 0x1fac2c045238f96 0x1e8e40c86648b03 0x19923d3c81d0cc9 0x20e438c46659036) (w 0x148e41c85228e33 0x1c0a3d1c8370f45 0x1f9c3884703902a 0x1c6e3f3871a8e23)) (q (w 0x1da2382c7810e09 0x20bc3c64769905e 0x1e3641787d28f03 0x1baa3d4c82f1011) (w 0x20bc14e46eb905e 0x1d3e417874e853b 0x1b923d5c8311001 0x20c439c46e59062))) (q (q (w 0x1d4641887508e73 0x1e1a391c81f0e45 0x207c3c84787903e 0x1c9640787248f23) (w 0x123a4c80f0e91 0x203c1084005901e 0x1d4e40787528423 0x1e22380c7db0e01)) (q (w 0x1f6c3da47898fb6 0x1bb63ed86ec8f5b 0x1ca23d0c7db0f41 0x1dcc3a647298ee6) (w 0x112622480128e9b 0x4a1cdc39b0025 0xe340094397872e 0xe661cc8012871b)))) (q (q (q (w 0x4a1cec39d0025 0x113c0094445888a 0x1dce4628012889f 0x4a3dac9370025) (w 0x24ac00947cb924e 0x1f6e48780128fa7 0x4a3f3c9470025 0x23dc00947eb925e)) (q (w 0x202649d80129003 0x4a407c9330025 0x213c009481591be 0x4e43780129033) (w 0x1142008c01108a1 0x3c228400b8016 0x11460c08580801f 0x18d4007800b0735))) (q (q (w 0x16522c0c4c5137a 0x28a4157481b8316 0x18742c0481d8316 0x13644e484c30c0e) (w 0xef41cd45818d0e 0x1a1c26c84d7098a 0x17642ea894e903f 0x17ac1dd842e905f)) (q (w 0x26a440e48318952 0x444a1481d8eae 0x20de4cc800b001e 0xaea41cc9a90b1d) (w 0x1d9415d484f8696 0x1864252864c90df 0x237e11c86c2918b 0x23de25485f90859)))))) (q (q (q (q (q (w 0x17fc111845d142d 0x23aa487c58f0b22 0x193a493c8e107ae 0xdca495c5e50c5e) (w 0x1a9452586cf04ba 0x12f41ec86e6925f 0x1e82499c4e709d6 0x23e249bc5550aa6)) (q (w 0x252249dc9010ba6 0x15c24a3c95f0ba6 0xd2c47c4a29893e 0x174c4744b7d9122) (w 0x174c4ac4b7f91c2 0x17942d14b81931a 0x72453b45a38c5e 0x24ac36685bd0c36))) (q (q (w 0x2e0e2f685830c5e 0xeba5c2c39f09b9 0x2dec0904b878f06 0x12e425b8a4c9713) (w 0x2e3658282ba9717 0x2e3e0db81bd0eb5 0x86a5c8c6a50d9d 0x2c213dc28504f6)) (q (w 0x60c5bd81f30092 0x6ec2d6428583ba 0x2e560dd8b529727 0x1b2a5cbc2a11665) (w 0xa643ad4b998c56 0x5f40bd81ea9737 0x29562638a54973b 0x37405f4b9f8d4e)))) (q (q (q (w 0x2fe07c82a30992 0x2e864cc827b10b9 0x9ee424890704f5 0x21a2483c71301dd) (w 0x1bba5d1c84902de 0x3140778055009a 0x2e9e14d82ba974b 0x134a5d4c2cd1211)) (q (w 0xd944444bab8a56 0x198c15d4bad86be 0x2ec60c182b2975f 0x2e425d9c6a90d85) (w 0x143834bb586ca 0x163c0c683ae8e0f 0x58c4354bb78b1a 0xa41e54bb99096))) (q (q (w 0x19cc27d84670566 0x1b0c36284d909ba 0x16c25ddc4c10d12 0x2efe2bf8bbd8376) (w 0x13ba5e0c68909b1 0x3043764bc387ce 0x3c00887da978b 0x5fc15e4bc78016)) (q (w 0x2f2e3b28bc982fa 0x2f3602f83a50825 0x2f3e03a806b0161 0xe2a5a7c065169d) (w 0x1dc0554bd186ca 0x2f56166886897a7 0x3ba5ebc159156e 0x163c4594bd9809a))))) (q (q (q (q (w 0x2f760bd818117b7 0xc725efc71d0259 0x3143734be18ece 0x2343f34be381a2) (w 0xd4c108876e97cb 0xd0c1c5421185da 0x11a401383ca85db 0x1dbe347812109ba)) (q (w 0x24445f3c4fb09b1 0x1c9a5f4c4c10d1e 0x250a5f5c1990dda 0x250a5f6cbcf169e) (w 0x2c6206ec0dd01c6 0xe3c2694b1981ce 0x2d3c3f34bef8726 0x217c05f84ad179e))) (q (q (w 0x2e425f8c8811142 0x280c5f9c61f134e 0xacc14f82e697eb 0x2fe63898bd897ef) (w 0x2e425fdc61f134d 0x5745f84bfd86de 0x2fc60a2815902a2 0x1d125ffc16517a1)) (q (w 0x300613a83030f56 0xc0a601c22308b2 0x7ba602c74f0ffe 0x9d41d7824100aa) (w 0x201c402874d0f12 0x88c2c5845d0606 0x30162ff8c04900b 0x301e1978bbb1125)))) (q (q (q (w 0x302630f83570715 0x8f4120818303dd 0x98c10e807704ea 0x9d437587429817) (w 0x303e00d8594981b 0x2eda608c74f0f5d 0x1ec43c28751072a 0xfb42774bb7892e)) (q (w 0x305611183029827 0x6c1d786ef0f15 0x183c5014c17871e 0x13c260cc32f0d12) (w 0x98260dc4c109f6 0x18bc525426186d6 0xaf260fc903183b 0x1c4c3b280ef03ca))) (q (q (w 0x303e0c68c0e9843 0x308e1c8838f1515 0x163a558c1831561 0x18bc2c24c258c06) (w 0x1a94525829f0cf6 0x244c48f88f30982 0x96419c4c278d12 0x2e5448d4c298c12)) (q (w 0x30ae525862b0c5e 0x26540f286610b61 0xf441f680ef1842 0x20b438984fb09de) (w 0x30b62608821146e 0x242c6168ae112b1 0x30b64168713059a 0xcb41668bd11111)))))))) (q (q (q (q (q (q (q (w 0x90c12082be985f 0x5f40bd81ee9863 0x12dc54184969867 0x18441d586f2986b) (w 0x30e60b48bd0986f 0x1d3c3d78ae1092d 0x36638380d88f5f 0x3ba383cc1f1215)) (q (w 0x222a60fc58f03ce 0x1c1c166892317fa 0x91c1208b529877 0x303414c8c20987b) (w 0x30ae6158922987f 0x20a2620cc31187d 0x1a4c2c78c438fe2 0x3143724c458afe))) (q (q (w 0xd9a623c2750e8a 0x2a640f38b911816 0x247c42580cd10d6 0x183c16685911246) (w 0xeac26986f30cbe 0x1bbc37284410e8a 0x9045a98707018a 0x1cdc623823f048e)) (q (w 0x3444108a371352 0x2f6441189fd17de 0x2412605c82d0e26 0x312648e8c47859a) (w 0x302e6248c0b0d25 0x134c1d580c51499 0x27f40688bd917de 0x312e41688230e26)))) (q (q (q (w 0x243a626c2cd1219 0x2fbc0f38c4b041a 0x3bc33086630532 0x1c4c61089fd1352) (w 0x836349882d1046 0x26a41c9865f121d 0x87c34988231896 0x312460582050402)) (q (w 0xcbc5fa420d841a 0x22ec4548bf58d12 0x77c6224c0b916e 0x185421a8b53182a) (w 0x208451b8c3d0ab2 0x11fc2d54c498d26 0x1ea462484791897 0x1d143a187ab0f1a))) (q (q (w 0x208451b8c3d04ea 0x9d23c6c57f0d26 0x15643ec87491862 0x30c22acc82d0eca) (w 0x1d26349882d0eca 0x15643a4843f187d 0x31022acc693105a 0x20b43b285590876)) (q (w 0x302c3c68c3b0d26 0x163c3308c208877 0x1a4c41688231352 0x88c10f8c451876) (w 0x309c491443b8876 0x1c1e16687068ab3 0xcb44404749987a 0x16cc383478d865e))))) (q (q (q (q (w 0x1e043d483e10c2a 0x7943a482750e86 0x28dc5ec80ef00be 0x1a4c41688210e26) (w 0x87c622870683cb 0x7962ac81e50446 0x79c2c888050b1d 0x26a4077866100be)) (q (w 0x208c38987371842 0x8340f28693105a 0x159421d854b0aa2 0x79636d86d51816) (w 0x1a4c106c9071059 0x251460c858c87c3 0xf8221dc38f072a 0x208c34945b380b2))) (q (q (w 0x1c4441586928e0f 0x15942d981e48e93 0x222c5fe88f283cb 0x2f5a3d4c9230f03) (w 0x307a3d5c145185e 0x1f9461e856d1806 0x20ac38989a9146e 0x1a4c41688231042)) (q (w 0x1ea43d58c3b0afe 0x1ea43d585b304c6 0x301c45047ab84c6 0x20163c6838b06ca) (w 0x88c10f83531719 0x1db43a38275040a 0x28cc55b4b8d9862 0x5640a288051246)))) (q (q (q (w 0xd4c3b48742900b 0xaf410f829904ea 0x3b40dc82bf03de 0x2fbc6188b8d17c6) (w 0x98c0ae8bcb100a 0x163a3a1c7370eca 0x30c40f386611806 0x1c4c3b280ef1842)) (q (w 0x201622a83ae8ed3 0x20142ca84591829 0x1b9c37788030f16 0x1b546168968971b) (w 0x8246018bdc9797 0x22845ff888097af 0x181e3038bfa97bb 0x2f743448b911406))) (q (q (w 0x2f761318c2b0f1a 0x178c5fdc62f0ca9 0x2f760668bdc980f 0x2f2a60cc57f0b19) (w 0x1b5436d8c2b13de 0x2f743498821146e 0x27f44d48a370e86 0x1a4c41688231042)) (q (w 0x1d0e36a86db0f56 0x11dc1a880f7025d 0x9d424b82050872 0x300c3798455074a) (w 0x10e421a8c3486a3 0x90c122812f01ee 0x1d1c3d983510416 0x334373876d0e2a)))))) (q (q (q (q (q (w 0x2fbc0688bd9018a 0x17c0f7412f93fa 0x31145c681c706a3 0x1d1c3958275043e) (w 0x1d1e60186e70dca 0x180c22a85230f5d 0x11dc2c785950cb2 0x2cc077812b03ce)) (q (w 0x303c5ec8747016e 0x308c5db40b39806 0x10dc49e8433087a 0x4c2059cc030166) (w 0x2cc122c243048a 0x1f942b68bd7025e 0x1cdc38e89a90f3a 0x208c410882b0e26))) (q (q (w 0x2ce0a88693105a 0x1a4a097c74504e9 0x27bc4794477904a 0x20a434945239216) (w 0x5441f047478e6a 0x22a2059c0b300b2 0x1643b4476d859a 0x26a43f280ef0ada)) (q (w 0x20b4411882b0e26 0x1d0c0a880b30d26 0x2ce36d86d503ca 0x79622d845f0b29) (w 0x1f4406280c10a8d 0x116e3d287530dce 0x2f9a3a1c2231801 0x302436247698982)))) (q (q (q (w 0xacc33986c28f57 0x2096344832f0f5f 0x24f64cd89ef1239 0xaf25c6c4d1182d) (w 0x2f2e6068bb78532 0x244a5ebc5690165 0x2f9e1668bdd97d2 0xb343d44be98a56)) (q (w 0x117e22f858c8f53 0x1b423d7c6890f5d 0x79c1f04c018c5e 0x302634789689807) (w 0x2fa422d853317cd 0x3bc02f8055009a 0x1e1c3e7854697cf 0x13445c683af0182))) (q (q (w 0x9143a185948a8f 0x20b4411871d1352 0x1f3e34787688e87 0x1a4a5f4c95912d2) (w 0x10e43d485470e86 0x15402680590862 0x1d240778be700be 0x15746018523127a)) (q (w 0x17c5c685908a8f 0x308407786610536 0x26a40f28bf90e26 0x151c349882d1046) (w 0x2ce0598bd71806 0x2cc4a289ef1219 0xfb42dd40b39816 0x13720f2c62f0bc6))))) (q (q (q (q (w 0x12b421445478982 0x2ce36d80b28e87 0x30923d4c05f0821 0x1f3c4924b8d8bfe) (w 0x10425ebcc231252 0xa41cb4be7891a 0x22443e7889297f3 0x23ec3e788f89807)) (q (w 0x302e24a84128f9f 0xb2a059c6d50165 0x640f74c0f839e 0x4400787b4983f) (w 0x2fd44c64c218016 0x24645fac9890daa 0x151a059c0b30db6 0x1540f94c25873e))) (q (q (w 0x1a246044c27831a 0x156616685589813 0x244c435833b1775 0x1e744154bbb9246) (w 0x148c36a85589857 0x1dba291c6db0daa 0x136427d885102de 0x17022acc32d0982)) (q (w 0x11a41e74c2d8c5e 0xfb40908bcf0852 0x5bc256828f0bc6 0x15644a4885312c2) (w 0x36414d82bd0376 0x3661968bd90556 0x23605f808d0fa5 0x21ca06ccc0901b1)))) (q (q (q (w 0x364617c8710ed2 0x12402f805917ba 0x309c5ce8bd701de 0x309420940d99812) (w 0x1da4488805f091a 0x247448986e70f4a 0x2f5e6048bd9121a 0x30245f4c9eb17d1)) (q (w 0x30d64f08958984b 0x30ee60489eb12d1 0x1e745eb805f1849 0x1a4c415882d0e26) (w 0x310624683e4987f 0x30941cf8413081e 0x30fc0f881bb0a8e 0x10ec372878f1876))) (q (q (w 0x14bc29d80c117ae 0x309c36a8c0901b2 0x26a43ce8bd9173a 0x20ac3b287130e6e) (w 0x148c349882d1046 0x248a06cc6db0166 0x14be43585239466 0x1e3416687af1215)) (q (w 0x2f5e3a381f28a77 0xa8c10d808f0fcd 0x1dc159899d0542 0x2f3c14280af0162) (w 0x217c0b784ad051e 0x164024878d1102 0x30960b2810a850b 0xa1261dc27d0435))))))) (q (q (q (q (q (q (w 0xa163c68c3513c2 0x17c349882d0e6e 0x2f9605f8be4986b 0x4ac09882f301ed) (w 0x2145f288a10aa2 0x12b41478bcf015e 0x256442f87a502de 0x30d4344899b1102)) (q (w 0x1c74024805f00b2 0x31400287170dce 0x2f640688737173a 0x3bc349882d0e26) (w 0x1c4c4d4852f0876 0x14ac349882d1046 0x36429a85330a6e 0x2ba06cc0b30db6))) (q (q (w 0x12b41478bcf011a 0x1564429808d9292 0x234439412b985e 0x236095868f10a6) (w 0x4ae024805f1806 0x2524032806b0fa5 0x30bc2ac80bf10a6 0x25842f189fe85e7)) (q (w 0xbcc334868f1292 0xb3404687cf0376 0x2fda046c1b31806 0x248c344833b1712) (w 0xbce0af8145156e 0x2144448828f0f55 0x2fc221dc95912aa 0x14be0ae885f051e)))) (q (q (q (w 0x2eea06cc56901b1 0x11c27b45598daa 0x278449145698596 0x247c5e347178daa) (w 0x1f3e31b8a4a8f57 0x1b5449189558672 0x1c5e36d891f0e2e 0x1c5c4ffc6d51811)) (q (w 0x16560c185948e2f 0x1b425c4c6d517d1 0x17c1f04bbb8c6e 0x27fc38b8b89178f) (w 0x115422c86f28e2f 0x27fe066886a88b3 0x1c5c36d86d50a46 0x1b6c36a89228a47))) (q (q (w 0x1cdc06682849713 0x1d240778693105a 0xe2c03b89a6850b 0x1e34440816f0162) (w 0x27dc450499d933a 0x12b4147899c97cb 0x12402c80cd10be 0x1a244ac874901de)) (q (w 0x1c5c05986d5050a 0x6ec62042858a46 0x7c45e6840f0f26 0x1cdc3ce8bd9174a) (w 0x1a4c416882b0e26 0x1b54412853b128a 0x3345eb818302f6 0x148c142805f074a))))) (q (q (q (q (w 0x7c2142c0b30e2e 0x4ac04685238e8e 0x57c2ac408d97ba 0x13043b7412b82b2) (w 0x27844b488810a77 0x4ac36a8c090f1a 0x514059808d0806 0x5740a8815f02b2)) (q (w 0x1b54179408d850a 0xd4526412b83ba 0x12dc25c8459091a 0x7c42698bcd081e) (w 0x20ac39b89fd0f3a 0xe9402f882d1046 0x10ec4f6852e85e7 0x5640a286d50f1a))) (q (q (w 0x4ae095815d02a2 0x1bcc5f785ff05e5 0x1a4c1d2882313fa 0x17c5eb817b031a) (w 0x2cc142808d0256 0x180c2c6408d81b2 0x18d452540b38bfe 0x4ae3fc882881b3)) (q (w 0xa1604984a10159 0x128431883f30911 0x441cc42f38126 0x14be36d89188877) (w 0xa1c1c54559811a 0x17fe1b2816516d2 0x1c5e03b861f0479 0x1d1e1f287910f49)))) (q (q (q (w 0x2360468bf50ab1 0x2fd404685d50a5d 0xce2046c08d0baa 0x25544f6452f8c6e) (w 0x99413487408ab3 0x18cc0e785bc92ab 0x23436d8914933b 0x2c00787ea949b)) (q (w 0x25da5d2c9730022 0x23452686d513de 0x13dc33a85ba811b 0x29362f183ed0c5e) (w 0x29342dd8b39167d 0x29361f6862f185a 0x2cfe04686d91241 0x1a9431683670d9d))) (q (q (w 0x2f7626084f697af 0x12cc1e88a8709a5 0x14541d284f109ea 0x2782543c95712ce) (w 0x18b41b38ac90a5e 0x14be4ed899f1332 0xb9a5f4c4b709a5 0x2340ee8b3f0a5e)) (q (w 0xafc2e18b468a5f 0x1b4433783431672 0x264a59cc1dd0d96 0x185459c862f172a) (w 0xf443a884f71016 0x30c420984110746 0x1c3c37b8a370f36 0x152c2a880ef0e12)))))) (q (q (q (q (q (w 0x17c2eb8941132e 0x195c23185469673 0x1aac2fe88370c42 0x1b3c5b486350c5e) (w 0x2ce444f83650da2 0x262c34784c10ac2 0x774166890912ae 0x2aac5e64b3984c6)) (q (w 0x2ce44b3856101de 0x255c02f898b0bae 0x2ce64d38b689557 0x6ec0dc83a30e8d) (w 0x1e6c0f884130822 0x1544077870f0e6a 0x152e02f85d70a96 0x2e542a8caf303e1))) (q (q (w 0x18ac31789930376 0x227c2b0854a8e8f 0x2aac3a386d106ca 0x262c2eb8941132e) (w 0xb34484895700be 0x152e046852f12ea 0x1586387879b0825 0x5bc42e80ef092a)) (q (w 0xcb42a3876f073e 0x259c43f868f0982 0x2aae4ab85350a7a 0x8842c786590d79) (w 0x26ec4d48223043e 0x4b407a87508443 0x303413a834d0e8a 0x125424684910442)))) (q (q (q (w 0x1c643f182450ada 0x3bc38587090e1a 0x1fec3f2856c81eb 0x5a442e8b95092a) (w 0x18ac317838b1326 0xd9459c86d10656 0x98c55580f5113e 0x25044cc89971172)) (q (w 0x17c4c585d706ea 0x3d6166890912ae 0xa1c13e89a716c5 0x20dc1f985c2848b) (w 0x1b2c310866f0d56 0x264c32989991672 0x15b40d981bb0916 0x1c3439a87e303e2))) (q (q (w 0x175c3a382450e1e 0xd94368470d9332 0x2aac38680ee8e33 0x17c4c585d701ea) (w 0x3d6166890912ae 0x3d44cf89db13d5 0x14bc04689750a96 0xcb40b2876e81eb)) (q (w 0x14f44b3887f0982 0xea4207454b8a6a 0x164455481ee8e1b 0x1b123a3c57f0376) (w 0x6ec0f747e38c3e 0x29362f18a4c93d7 0x194c11d83850161 0x1fe45ca862b0da2))))) (q (q (q (q (w 0x2ec40f74aa98ec2 0x2aae5ca87fd0e6e 0x2cfe14781690715 0x172c5ca847b0b61) (w 0x1d6a5a3c1bb0afe 0xafc14c829b069e 0x21742568aa9057a 0x12402a804d00b2)) (q (w 0x8744a089971172 0x2ce40dd85cb050e 0x199c159475b9332 0xa441a181830d9e) (w 0x1cdc15e82bf03de 0xd0c55c4aa98eca 0x2e5431586d11763 0xcac3ad8aa90ffa))) (q (q (w 0x6ec2e589991672 0x1d6e0ee8a4d1326 0x199c33980591555 0x1b44367885d0c56) (w 0x1d6c44f83651872 0xcac14385cb0376 0x7745268b391326 0x18bc583475b9332)) (q (w 0x2aa631782450bc6 0x262c166875b1211 0x3d4297808d12ea 0x13ec2608c1281eb) (w 0x16ec12c821a8a5f 0x187c33786a90b7e 0x15b23adc6c50d86 0x128c41b4aab8916)))) (q (q (q (w 0xcb429d4bf1893a 0x2a1c55780dc8a77 0xcb44c5855b0a96 0x2e7c517883681bb) (w 0xcb417980dd133e 0x1c5c1ab42f38a76 0x60c06e899f0716 0x266417989930e8e)) (q (w 0xe942eb828f065a 0x262c4ab853b12ce 0x2fb206ec95700be 0x2fc14780dd095a) (w 0x248444f8ba910ba 0x57c0a8815d10fe 0x25d407a814502b2 0x1aa4360408d811a))) (q (q (w 0x292c12e8b7681bb 0x256207ac62d1722 0x130427e86d91782 0x28ac54842f380be) (w 0x1b644ac86a5019a 0x17c0ee82f31292 0xbce02f8911011a 0x25a229dc6d912b1)) (q (w 0x18cc2e0454b8db2 0x1cd41bc81f08e2f 0x187c36043798e1e 0x3a24ccc21b0672) (w 0x1362543c4ef008a 0x1a0c548c4c109fa 0x2f8e5ec8be297db 0x2fe25fac2d111e5))))))))) (q (q (q (q (q (q (q (q (w 0x2c1e54bf9801e 0x1b64519890a9807 0x2fb447d80cd10d2 0x304e04682d111e6) (w 0x18bc365866f0b79 0x6ec4b08c2f8bc2 0x1c2437b82bf0366 0x16ea61ac34b01de)) (q (w 0x18bc2db86cb0cde 0x1ff2617c5e1185e 0xdc45b44c3f8eca 0x312619b8a971883) (w 0x224c4b280f50a95 0x30d60468bed186a 0x23461a8bed1225 0x14ea61acc1305e6))) (q (q (w 0x6ec55c83431722 0x2eaa627cc2f12a2 0x123424887a1096e 0x1e6c0f88bcd12aa) (w 0x1c2c38789fd0e6a 0xd1407783a50bae 0x2cc48387f28923 0x1d1c61788b48f43)) (q (w 0x18ac2d7490782f6 0x30bc3688a371272 0xe441ca8c230f2a 0xd0c3d089070922) (w 0x1cba248c3a50bae 0x1ccc1bf45af8dd2 0x1cce19d87ae8dd3 0x1562248c4911571)))) (q (q (q (w 0x1b6461789951322 0x124662784910376 0x1b644c68bb11721 0x6ec61789848f43) (w 0x124604684910f42 0x2da433983370565 0x2ec4066886b0d9e 0x30bc48d87470306)) (q (w 0x24642eb89190d06 0x6ec617891a8f43 0x12444888a670f42 0x304c179808d186a) (w 0x12461a58ab885e7 0x28ba3d0c73503dd 0x15442d849078676 0x15462e5857f0376))) (q (q (w 0x7c44c8cabf01dd 0x2eae1438c3a957f 0x304e304860d0d95 0x269a61ac6fb0e11) (w 0x204c30a4c3b8c5a 0x23416d82f2989f 0x314631e86d085e7 0x15b2629c5351215)) (q (w 0x91c5e547e18fc2 0x1cdc51b81f1172a 0x2f343cf87950eca 0x1d1c0dd81870ad6) (w 0xe942eb815d02be 0x30bc48d8bf500be 0x91e0af891d1152 0x244a5e5c9a90b19))))) (q (q (q (q (w 0x57c48c8911048e 0x23417982db17da 0xf9c1f7843a848f 0x10ee15082b285e7) (w 0x28b651683cf0855 0x16fc2dd825903a9 0x182e305858497db 0x31562168023084d)) (q (w 0x21a2543ca8709e1 0x1a6a62bc5371456 0x316e3418c598bea 0x2341238c5d8a06) (w 0x29dc575821a848f 0x29ca575c28904fe 0x18dc3664c5f8c6a 0x91c36c897698c3))) (q (q (w 0x91c48a89730ab2 0x9fc04880ac8ab3 0x18dc1b886cc92e7 0x2bae575865498c7) (w 0x31965bd86790565 0x21d2633c6831491 0xb6c2ac4c69819a 0x16c605408d811a)) (q (w 0x302e1ea8c4a8ab3 0xe8c635c6110b19 0x31b65f789288747 0x16aa637c4670795) (w 0xd2c0984c718c2a 0x31d60e082bc98e7 0x16aa63bc7410dda 0x185223ac47508e2)))) (q (q (q (w 0x102c4924c799016 0x65263dc391071e 0x18ac2d64c7d8452 0x16ec2db85bc98ff) (w 0x320624283fc8b6f 0x2e408545b58b6a 0x2bc00f80829907 0x1a0426d401f815a)) (q (w 0x321630b86be8107 0x192c35f4c878d0a 0x322e30d89a69913 0x195a122c62f0489) (w 0x185c5014c8d8c32 0x231c2e688d0991f 0xf5c5cc85aa9923 0x1b843c183b09927))) (q (q (w 0x325603b80b08f07 0x166a64bc4c309b9 0x166a64cc61b034a 0xcd44f04c9b8b06) (w 0x17742c185b6993b 0x24ce49987a4993f 0x328627589f90b55 0x1414651c3bb09a9)) (q (w 0x329e27c8a24994b 0x2c2e4d88a371615 0x195a654c7950821 0x6fc5cd4cab8952) (w 0x2e6e15f82bb174e 0x2832656c49b0ae1 0x5fc15c4caf89fe 0x16c42642b982fa)))))) (q (q (q (q (q (w 0x122c257840d1963 0x3ba659c38f0722 0x32d60a281711962 0x20822c9c5931269) (w 0x160c33d4cb78dee 0x32ee34084d89973 0x3f465ec0cb10d9 0x32fe29284f101d2)) (q (w 0x13f4660c0d31251 0x13c405c8cbe9987 0x24a265fc5251986 0x13c427e8cc3819a) (w 0x149c52080b910da 0x17bc34d4cc58a4a 0x3326066886c998f 0x3a407e84d91252))) (q (q (w 0x3314341852509e2 0x2fba662ccbf11ba 0x251429a80ef1576 0x57c066886d1456) (w 0x2494498892900be 0x3314281850109fa 0xb6c16e890d1186 0x2aee2938cbf11ba)) (q (w 0x16d265fc6d91289 0x14d45f74cc58bea 0x333606988dc9997 0xb744614ccf85b6) (w 0x21b407e888c99a3 0xa4c065884f19a7 0x335416e88dc99ab 0x57c077805f1186)))) (q (q (q (w 0xcd465e88dc99ab 0xa4c5b84cd7865e 0x13a43e487650a4e 0x334a5b8c3910726) (w 0x230a669c15102b2 0x336616e80ef00be 0xe4c27487c90e26 0x237466989250722)) (q (w 0x13625b8c92d16e2 0x122c2064cd38a0e 0x230c0a2805f0aee 0xe3c1c882dd19b2) (w 0x3376245857699b7 0x1e6c3e4871319b5 0xe441c984e90f8a 0x141c65d4cdf9262))) (q (q (w 0x337c46e80d31252 0x14944928b711262 0x142c4f44b71925a 0x14942848cba99bf) (w 0x338e5158ccc99c3 0x332c066894510da 0x1f0c4fe8ce11252 0x2dc466f893109d2)) (q (w 0x24b429383930722 0x24e45de88c296e3 0xe442e285e10bee 0x332a670c7f9072a) (w 0x339667089290f7a 0x2dc2673c6d91219 0x13a255dc8f51576 0x23725b8c3930722))))) (q (q (q (q (w 0x150c5f74ce985b6 0x33b61b18bba99d7 0xe34090807b0436 0x3fc080832d02e6) (w 0x1ee49f80cd10da 0x176407fc2d91185 0x13a44d888210d26 0x141427c8925125a)) (q (w 0x1ec494868f09b2 0x1ee29283930722 0x33be2e685051249 0x1f0c3b28b730f45) (w 0xe4c1c884e90f92 0x3a2678c293072a 0x13c40b68cf38172 0x33d629284f90aea))) (q (q (w 0x26c467bc8210d25 0x33c6678892c99f3 0x23d403d88dd19ea 0x23746608abb1282) (w 0x1ee55d894100f6 0x33d625484ff0ae1 0x13e467dc4e91259 0x33fe1de84d699fb)) (q (w 0x25145b28bf30d89 0x1ec49886d519da 0x1ee55d8941127e 0x185c49a85d30b19) (w 0x2fce1ca838f0c1e 0x8e410d86370d95 0x24fc36186bf05f2 0x34064a28ced8a4e)))) (q (q (q (w 0x2492681c4af0aed 0x33344944d058952 0x251468086870d12 0x250403d890d0dae) (w 0x2eec4cc407b9576 0x16ea55dc6a5127e 0x2432680c63b07d2 0x2f7c3e44d078db6)) (q (w 0x34265b8854f17bf 0x2512685c6db1261 0x2f7c2764d0d8dae 0x2512276c3930722) (w 0x18d43684bdf8b02 0x2dc43e08bee9a1f 0x44005838c9a23 0x1a1459d4d13893e))) (q (q (w 0xbe419681089677 0x1a4c62185909a2b 0x251268bc8c30baa 0x30ac3494d198daa) (w 0xe442ec840e9a37 0x160c5f64d1d871e 0x249449c893507da 0x17142ec85cf0baa)) (q (w 0x26a43834d1f9186 0x348611b81aa8e0f 0x18ac31785ab1271 0x349619a86c49a47) (w 0x349e1ca83911779 0x1a14694c3350d85 0x344e2528d129a57 0x34b636a89ef1289))))))) (q (q (q (q (q (q (w 0x13a22cbc59709b9 0x28ac0844d2f99f2 0xacc33982a10546 0x34c6197868900f6) (w 0xe3c49a82d91a2d 0x34ce0c18d17872a 0x34ca69ac5df17d9 0x34c61978d311422)) (q (w 0x2bdc10d89a718a1 0x28dc69389390b06 0x24fc68f86931042 0x2fea68fc8c311ea) (w 0x24e4699c4a9048a 0x17142ec85cf124a 0x13a44d888210d26 0x1b544988d1f125a))) (q (q (w 0x67c1c688c3017a 0xe4434681a9034a 0x34c44a28393127e 0x3fa68bc1831a2e) (w 0x1a4c4108a371a4e 0x3fa68fc9350b8e 0x1a4c415879d1846 0x34ca07fc9350ba6)) (q (w 0x24e436a89310bc6 0x24fc07f89251a3e 0x2eec18f40ff928a 0x347e49f82b30702) (w 0x42c5d58d1517fd 0x347c15082a30212 0x34c468b80ff0d1a 0x3fe47a807b127e)))) (q (q (q (w 0x5b45e8828b05c9 0x345634886d51262 0x249449685d31a5d 0x15d468bc50509f2) (w 0xe4436a893102e6 0x2fcc4924d1f8726 0x34c63438c9c97e7 0x347e49a8d1f128a)) (q (w 0x345e1c983911a2d 0x3fc46e8d1f1979 0x347e07f88dd1982 0xcd45b28c63020d) (w 0x1a143528c8f05f2 0x323e49f86d5128a 0x1a94699c3330d81 0x32bc1fe4d378d0a))) (q (q (w 0x320c0b980bd09ee 0x18d431781070216 0x320e36786cb06ca 0xe2c69cc3430575) (w 0x34540834d3b82e6 0x23d446e82931a76 0x34541988cbc9a2b 0x320c34e87a30ebe)) (q (w 0xa1c30d8d37128a 0xe4c49f8b39042a 0x237447a8293072a 0x347c647893101fe) (w 0x189469b4c8380f6 0x15d46778938991f 0x230c0b9828b1706 0xabc06581e310da))))) (q (q (q (q (w 0x1acc35a893118da 0x327443641e38daa 0x1a1464ec0cb18db 0x1a4c1a181e3128a) (w 0x27f43d188210576 0x1f0c4d887650df2 0x24b456284e90f92 0xe541c983911906)) (q (w 0x3fc46e88f50526 0xbe436140ff9a3e 0x320e6598d0483c7 0x32ce07f8d0d1219) (w 0x33be08382f913c1 0x40c4cc83711575 0x1a2449f86a519de 0x21be43787c88207))) (q (q (w 0x40a55dc5cd1271 0x40e659807b1466 0x1fbc3438cfd09b1 0x213c06987631252) (w 0xe4c1c880f9111a 0x26fa677c293017a 0x33bc65e4cfd89f2 0x40c46e86db1262)) (q (w 0x32cc07f890d11ea 0xf1c68b89348207 0x24d265ec4d909ba 0x33be3438d17190a) (w 0x33bc40f8bf31391 0x24b427487c31352 0x1a1c65e86710982 0x207e1c683930722)))) (q (q (q (w 0x1afa5f9c6350015 0x28ac4364cbd8c3a 0x1a9406980cd11ba 0x40c659881f1252) (w 0x3fe07f890d1a16 0x1a9433e81e30211 0x78e67087bc8207 0x207e1ca838f14b5)) (q (w 0x2782580cb010fe5 0x3fc4a08cb38cfa 0x34563528c629a0b 0x341417c8a590216) (w 0x3fc4a0893f0206 0xcec666410380f6 0x345e06588dc9a0b 0x330268fc4d91251))) (q (q (w 0x1e8c3af4d378a0e 0x237468a83389a77 0x2e405e84f09a7b 0x33266828cc89a7f) (w 0x341669f84fd1252 0x41c49f80cb1a79 0x24c2083c2f910da 0xd2c0a785071a12)) (q (w 0x41c07c888d09b2 0x34144968cc91252 0x41e05e867d01e2 0x2432669c67d19a5) (w 0x40c659810719ae 0x3fc4a0807b11ea 0x1b6416d890c80f7 0x21b449880cb11ba)))))) (q (q (q (q (q (w 0x33843324103928a 0x24c403d8cbe820f 0x308c16f88c28ccb 0xe4427487c50f36) (w 0x26a440f4cbf8726 0x175c54588dd0f2e 0x32fc16f88c3011a 0x249449a838f0722)) (q (w 0x243426b83c7077a 0x3fc4a0838d0cca 0x33c467446659262 0x199427e8ce7197f) (w 0x250403d8931128a 0x2432332c8f501fe 0x544276834b197e 0x24c427e892d0a9e))) (q (q (w 0x2f407c888d09b2 0x23d434081030cca 0x1ec07f894101e2 0x13b62e88d268207) (w 0x199618282ff0d9d 0x32fe36c8ccf1219 0x230c667c2dd1999 0x251465f893099d3)) (q (w 0x40c07f89411252 0x26c45b8407b80f6 0x344a081cccb0f72 0x178434d4cbf927e) (w 0x34162ee869a99e3 0xe4c1c8850119f5 0x34260b9857699f7 0x336e2858cdb1249)))) (q (q (q (w 0x344e34d86811981 0x1b3269ec0ff1282 0xaec34e83431a46 0x1f143b287a30ff2) (w 0xe4c1c887c90f86 0xe4427485c5072a 0x1a045484d238726 0x34fe06989291523)) (q (w 0x24b26a0c5f71185 0x34dc69e8d231a7e 0x1ec47a88dd0526 0x2492691c0ff1282) (w 0x1fec3ce85f51516 0x230c2f089391a4e 0x17141c7839105ba 0x13a44d98c229a6f))) (q (q (w 0x142c461892d124a 0x34dc34d82dd0a02 0x26ce34183930722 0x1f14389879b19b5) (w 0x1a0c34d8cfb0f92 0x24e45918d2699b7 0x17142f885dd1186 0x336e1c9839119b6)) (q (w 0x140467dc5e90d35 0x24d466d892d1a6f 0x1ec69186831366 0x1ee47a80ff1282) (w 0x12bc446816b0af1 0x9bc3b2884d104e 0x349c0dd85510ffa 0x3fe49a85c50722))))) (q (q (q (q (w 0x3fc2a8c5e11271 0x3fe280805f0bd2 0x281427784c70215 0x42a1f7c00d07de) (w 0x19c426386cf06ca 0x38c54349b38cca 0x3fc48689b309e2 0x23d433283ef124a)) (q (w 0x3fe280807b001a 0xfbe277804509e1 0x33920f1c1e31995 0x349c2a84a0589fa) (w 0x15462078795146e 0x78c49484c107dd 0x23d407f8931140a 0x3fe6a0894500f6))) (q (q (w 0xa4c33d869d020d 0x16145e088dd0176 0x130447a83950726 0x24fc07f84fd0cfa) (w 0x24c205dc5e10bd2 0x33342708501048e 0x19f417c86c0820f 0x42419d86c683c7)) (q (w 0x183c33884c703c6 0x207c2c683ef11ba 0xe541c78935020e 0x230c33e85c5001a) (w 0x349c3fb89a90bd2 0x24e42fb85c51186 0x3fc05d89290bc2 0xfba05dc07b11ea)))) (q (q (q (w 0x13b207fc4c109fa 0x249402f85d10fea 0x333c461869b0a06 0x24a41c783910cfa) (w 0x13b467441e381fe 0x249466587b9146e 0x91e28085031262 0xfbc2c2c66b0d35)) (q (w 0x24a40f18945048e 0x1c6c3b140ff81fe 0x1ec07f88f483c7 0x28bc1e440ff8176) (w 0x10c28184f4848f 0x160c31785ba8d8f 0x24942eb89350feb 0xfe40e688c30d8e))) (q (q (w 0x2816280869a903f 0x207e1fc881f1859 0x33a2543c6690d35 0x2a1c27e8929020e) (w 0x19ac5024a878b06 0x16fc021850109e6 0x16142794bc187f2 0x60c551894489e7)) (q (w 0x1cdc4fe81ef1996 0x19fc207879f0f2e 0x13f4494810700be 0x6cc1c7839109e6) (w 0x24945e089310b7e 0x10c0e686c71186 0xfe440f8a870b7e 0x1ec05d80ff1272)))))))) (q (q (q (q (q (q (q (w 0x3fe0b385748177 0x2782083ca111269 0x320c57544f38676 0x56c446884d0c5e) (w 0xb6c66c890d029e 0x1f24389893f0d32 0xe4c27487c50f36 0x161628589250722)) (q (w 0x327a40fc62f0b6d 0x19bc2db4a878c5e 0x13b46684bc18d9a 0x34c46e87c50ff2) (w 0x2494283892916e2 0x33464988c9f8a16 0x3ba66cc2b10b35 0x320c2b84cdb80b6))) (q (q (w 0x13a43e28ce58f36 0x334449883930722 0x24c2668c92d1272 0x1fbc5b84ce993d2) (w 0x23d405d8cd09a47 0x40c4944cd1985e 0x34f634d86810207 0x2b1269fc9450bea)) (q (w 0xb7c46e88c30376 0x35061c9839105b6 0x34fc6a1c5f513e1 0x34fe66880bb125a) (w 0x41e69385cb020d 0x21b419d82dd1186 0x34c066894511ba 0x1f144fe87f91996)))) (q (q (q (w 0x142449484e90f86 0x24b41c983911a7e 0x30bc49c88f50176 0x348c3fd4d2799a2) (w 0xa3432a4d2389da 0x122c24a862b109a 0xe3c1c8840b0b56 0x57c0774d3f872a)) (q (w 0x1c4c2048d41121a 0x1fe46708d3f0f92 0x10265b887c50f36 0x185c4a28d4119cd) (w 0xa346584ce78cae 0xb7c66a890c9963 0x213425384a1001e 0x10346588ce700b6))) (q (q (w 0x34fc2e489350812 0x1c4c3cd87f919c2 0x2dc43e487c50eca 0x349c4928d231186) (w 0x1ec1c7893f0722 0x24e447a80bb125a 0x328a05dccd1185e 0x1a1c50044098d16)) (q (w 0xfd61fa84f69403 0x328e35485270211 0x280c658c6450715 0x17643494cd18da2) (w 0x1b5464e894499ab 0x346264ecd2d11ba 0x31b264ecc9d0d0e 0x31b636a8945019a))))) (q (q (q (q (w 0x1a246664ce79252 0x24a436a894519ce 0x7ec1594c9d993a 0x250464e8d0699cf) (w 0x33b40844c9d8176 0x1a1c65186c305f2 0x21b4661807b001a 0x24a467785709947)) (q (w 0x320c51588dd01a6 0x13a43e2879b0d4a 0x328c676c3910726 0x327449880bb1282) (w 0x23743438cc09947 0xbfc5c84d078d86 0x348e00681091a33 0x348e691852507dd))) (q (q (w 0x24a406980f511b9 0x34640828d2309f2 0x338a68cc00d127e 0x13e44948ce38d4a) (w 0x1ec651892d1a32 0xfba691cc9d1262 0x44c6834d278ce2 0x348c69385751456)) (q (w 0x24c4651892d1a32 0xaea651c07b193a 0x34320f1c12d03c6 0x328e05d89411946) (w 0x17643498c2b1a39 0x341e0b685749857 0x15d2674cc9d19d1 0x19241c54d0d82e6)))) (q (q (q (w 0x3bc672870e9a33 0x15d40ba884d00b6 0x2234492886d028e 0x24346748d071a1a) (w 0x339664e89311946 0x24e43ca85cd1485 0x15dc315862f1906 0x199408585270d96)) (q (w 0x250449283950722 0x12a42bb4a4382e6 0x290e0b98a4319d3 0x2ce255dcabb0d25) (w 0x24fc5218105042a 0x20843178aba9487 0x13a44d883650da2 0xe4c1c884f9125a))) (q (q (w 0x26cc02084f69577 0x2aec28880e3144e 0x344a08a43124a 0x3394521816d19d2) (w 0x32744988ca3121a 0x1ee03d800d0176 0x2ee0b9832d0235 0x26ce36b8ced1289)) (q (w 0x34c46e80bb121a 0x24b449480cd10da 0x289e03d84ff0a0a 0x26ce27c89b31259) (w 0x290e36b8ce31289 0x33ba4d9c9b31252 0x330c36b89450d4a 0x21b24d9c9b310da)))))) (q (q (q (q (q (w 0x34c06688dd0176 0xa2c5fd4abb9252 0x17344618939193b 0x320c34985c50bb2) (w 0x1f144d8879b1042 0xe4427c892d09d2 0x1ec55d89250726 0x26ce4d9890d144e)) (q (w 0xe6a513c05f1855 0x8421384c50076 0x20c41dd8ca513c6 0x20c651389250952) (w 0x2514513c6a51909 0x21b40b9890d0dae 0x20c64188929019a 0x251436b82d91219))) (q (q (w 0x230c0cf859b0c2e 0x20c634689b31062 0x135a615c00f197d 0x20c42ba4c858776) (w 0x290c43648319366 0x1ec55d890d019a 0x19d468f8a43899e 0x20c634689b31062)) (q (w 0x2aee492805f1a39 0x230c27687fb0f3a 0x17ac2f68939124a 0x20c647a88310bb6) (w 0x1362651c5d50d25 0x27a265fc68f098a 0x290c4944cc39366 0x1eb402d84989487)))) (q (q (q (w 0x156c21984370e4e 0x10cc55d81948867 0x163463d840f0452 0x20ac4d4879d0b22) (w 0x24942e986931046 0xe4441889351986 0xaac1ca838f0006 0x37630b80dc8007)) (q (w 0x10ce24f893f1855 0x102221bc2510ca5 0x1b5c5ef47ad898a 0x26cc2ba8173121a) (w 0x1aac29448319486 0x21b40018d16927f 0x120c36840039062 0x26ce1f484269063))) (q (q (w 0x33ac4368cb50ae9 0x1e5c4fe879f0e26 0xe3c2b8848b081a 0x24fa206c05f0722) (w 0x1ec20689290986 0x290e26383ee881b 0x15c4254840d1249 0x14a2206c5710866)) (q (w 0x322255dc6670cd6 0x15c434d84330d4e 0x250420689450cfa 0x2aec34d440d8006) (w 0xc4a0807b0bee 0x15c4219840d1186 0x24e2206c571094a 0x34c46e8c9f0b0a))))) (q (q (q (q (w 0x24a447a8501125a 0xc4a0840d0a0e 0x23742848cc08007 0xaba206c2dd0d36) (w 0x1b1c2df4433862a 0x16162f383ed17da 0x237428185f51a25 0x142408145e798ba)) (q (w 0x179c49680031262 0x17d400189311a7a 0x23d2081c5e7125a 0x183c2c94107820e) (w 0xe3c3528a031676 0xaca2c9c67d072a 0x164c2db81830cee 0x230c08389390c5e))) (q (q (w 0x26a43fc88dd081a 0x33243e187c501a6 0x350c284892916e2 0x17d408189450cfa) (w 0x2c2081c5e7125a 0x1036253810780f2 0xa340ff89a516d1 0x16c436884d14fe)) (q (w 0x3bc065888d0092 0xb7c486815f109e 0x2b1415d81b30686 0xe4416e88dd0526) (w 0x1c4c3b2807b0726 0x2dc43e28ce10f92 0xc4988103124a 0x2a1c49a407b91ea)))) (q (q (q (w 0x230c2768c231272 0x1f143cd87f900f6 0x40c49288f516e2 0x164e19d8a1080f7) (w 0x28dc2768a871271 0x164c4a28ccb0f72 0x334436807b011a 0x2494001893111ea)) (q (w 0x16e44948ccd0206 0x1542276c07b125a 0xe4402f84ed0b8a 0x40c49288f5071e) (w 0x1ec2dc892c8207 0x1ee08188c30bee 0x230c03d8ccf1251 0x1a24636407b8206))) (q (q (w 0x1b544a280d311ba 0x1ec4a080031262 0x25040018d0a8207 0x40c48644ed80f6) (w 0x127432a410389da 0x40c51e892889db 0x195c241864e8207 0x251466b81028aa3)) (q (w 0xc49886d5121a 0x24c436d807b1282 0xe03d89410006 0x17f203dc6390c9d) (w 0x18d432a410383ba 0x1b1e1fe84ee8bcf 0xe541c785c70b19 0x223626384f0909b))))))) (q (q (q (q (q (q (w 0x166247ac6750b31 0x19ac33a859f1a42 0xe4c1c88d2e934b 0x2aee30d859c94ff) (w 0x1852513c685144d 0x1a1c26a4ac58496 0x186c1418caa97bf 0x30ae11a81aa97db)) (q (w 0xb2a62ec61b0b35 0x119c1e74c6d86de 0x317a62ac42718aa 0xaf262fc443093e) (w 0x443e94c7b938e 0x25964b2800f0016 0x2a5c5cbc369172d 0xa2413f821b14ee))) (q (q (w 0x327e03c81189913 0x10bc242803b0801 0x7842074cb5884e 0x27ca660cb5d07ae) (w 0x28ac46d49f38a0e 0x330e06680d310d6 0x8cc664c0290355 0x1afc337859b1416)) (q (w 0x21aa665c6171422 0x92c0e14ccd8676 0x2f42667c5ab0b62 0x131c51d4bd182da) (w 0x33861b38ac899af 0x1bdc671c9c70575 0xbdc10d4ce59362 0x33ae36186bf0472)))) (q (q (q (w 0x13a2676c6270b41 0x1d944d882bd006a 0xf8a677c82d1042 0x2c445bb4d0788e2) (w 0x58c3678371152e 0x153c43188431106 0x3bc4d180cd00b2 0x1e8c38887ef0d3a)) (q (w 0x12d415e875f0ec6 0x22c445688af02be 0x316c28585090a06 0xb7445488a71146) (w 0x5fc0be82db05a2 0x10ca62dc181116e 0x268a219c17b02fe 0x22d2685c7630fde))) (q (q (w 0x27e42754d138c5e 0x22c268bc3d716ba 0x2c8c2d84d1d8db2 0x17c1eb89ac9647) (w 0x34862fa88aa9a3f 0xd460bd817d06a1 0x22c2691c6d71151 0x1642696c5050daa)) (q (w 0x1b5c45c4d3d874a 0x348e69188ba9a7f 0x163a595c1cf1655 0x18dc6704d418c1e) (w 0x84c45b86d71176 0xb4445c82cd1152 0x9143178b449a87 0x16444594d459162))))) (q (q (q (q (w 0x35262c181e49a8f 0x22dc18f83391a45 0x348e6a182d11172 0x22e436b89ed1175) (w 0x1db63b68d2305a2 0x67c691c6171935 0x174c2e688b3116a 0x2e426a1c5c50d12)) (q (w 0x33da15cc2b90686 0x1fe42d64cf78dee 0x32dc15e4d4b8ec2 0x5f46a7c6931a9b) (w 0x12bc2bd4d5182fe 0x28ac06688629aa7 0x14144f44d558d4a 0x35566aa88ad1aaf))) (q (q (w 0x22ac6a185d91145 0x1bdc41086931aaa 0xae63b688a70572 0xd446a1c2d91145) (w 0x3566349882d0e6e 0x22ac2eb8a111165 0xae445c82dd1146 0x356e15c88b918b6)) (q (w 0x175c45a8d231165 0xac46aa88ab0ba2 0x171416e88a31ab6 0x348e15c88b90d12) (w 0x280c307862517b5 0x220c68a833916ee 0x1a240c088b7104e 0x1cbc37b87311352)))) (q (q (q (w 0x3554455805f03de 0x229c0bd817d1a46 0xb6c4544bdb8eda 0xae445c8bdb1a47) (w 0x2f6c16e88a297b7 0x139a15cc2b91172 0x69455a4a7994f2 0x17c62d88aa97b7)) (q (w 0xaf43b1871101de 0x5f416d88a902be 0x22c43b688a702fe 0x316e16e88a30572) (w 0x7bc690c05f1a41 0x130427d84089aab 0x228c65188b29ab7 0x22a419782d91676))) (q (q (w 0xae445886a50db6 0x22e415e86f71042 0x5f43b688a718b6 0x18bc56442b982fe) (w 0x5fc0be86fa98b7 0x35743978d549abb 0x5f4280869b0b8a 0x1a0c3b688a702f6)) (q (w 0x1b426aac2dd1146 0x355468e4d5d8c56 0xae445d82db1152 0x5fc25a87a29a3b) (w 0x344c3654d558302 0x3554274869d07ae 0x142c45688ab096a 0x1d7c341869b13e6)))))) (q (q (q (q (q (w 0x22bc15e87630fde 0x5f43b688a71a3a 0x348461948af82fe 0x1cd44578c338b8a) (w 0xb7445182bd0ec2 0x1db4453817f02fa 0x20e641c8730915f 0x22c415c86d91175)) (q (w 0x1b42457cd23115e 0x22bc69f4c7f98fe 0x350a689c2b91176 0x22a445788b90bb2) (w 0xb644544d1d9a26 0x34746ac4d219a26 0x22bc45c8d131152 0x1c5e0e487169a3b))) (q (q (w 0x22e43b68d51114d 0x1d9415e4d23915e 0x5fc0be8d4c9a7f 0x22ca3b6c76d114e) (w 0x328c36a8d439a8a 0x22ec45788b9116e 0x22ac68988a90572 0x1db469088a31a3a)) (q (w 0x1db63178a888573 0x348a689c5cf0d25 0x22d469088a30b9e 0xae645788b90572) (w 0xeba457c9e70c29 0x42c8858f0c22 0x2292000c18102f6 0x1022219c2b90866)))) (q (q (q (w 0x44f3c8b31a5a 0x12cc4d488ad0f0a 0x22ac0bf81810f46 0x1a2c1dd84dc8003) (w 0x17544f388aa8f0b 0x409749e78bb2 0x2e741a882090406 0x20b439b81ef00b2)) (q (w 0xb5445c89e70d26 0x5fc0c087a30966 0x228c0bd817d115a 0x1d5c21988a905a6) (w 0x10241cf8d468003 0x6040bd85090106 0xd4416f88a2825f 0x354445c812f1156))) (q (q (w 0x5f415e87610e6a 0x322c495412f82fe 0x22d4459828b1706 0xb7c45c85cd0ba6) (w 0x2c441ab4203916e 0x5440ae88831086 0x5141c589f31162 0x7a407788b904c6)) (q (w 0x80c451805f0bb2 0x17140bd88b702fa 0x80e3408a4883d3 0x8262e289e71172) (w 0x14141a8c1730af5 0x1b5445888438952 0x82445182df1172 0x1c4409781e91156))))) (q (q (w 0x1d843b188630e6a 0xabc15e80cb0612 0x10cc4548001114e 0x5fc0be87a30966) (w 0xae4452818102f6 0x64d48757115a 0xaba097c63509d9 0x22940bd817f0d6a)) (w 0x63ab80010572 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,229256563687459),(1,1491011),(2,14794586003383372529668),(5,1053962173398220933),(7,1053962173398220935),(8,1053962173398220947),(9,702641815212294172),(15,515044718053547161499015979150),(61,1062977069301235887),(65,1121515068766961860),(70,1026920227353051177),(76,113260906021007),(89,1603340298196131908),(93,1013416031178432666),(95,968373436358566035),(108,2072783),(110,1139544861512794299),(122,139103925870751),(127,123709554942109),(129,9150634525732254580777),(131,62871706577752443885592712),(149,3088743),(151,127557242003632),(202,10773132750418941878276),(203,10773348923201055662084),(204,10773348927599370608644),(225,10846928735012546469894),(226,10847144907794660253702),(227,10847144912193109417990),(241,28412044404934395033804826),(242,127008761372873),(246,130870057112246264401264648),(257,136904768659657),(262,25300303880),(264,262462633466178950501803245598),(267,8781695134059420057773),(272,126035128849273411609174061),(290,128658364178609),(291,9335007374382420426884),(304,71937838568131166416920721),(317,7121280982050014674960),(322,7637744768021773295756),(334,14351828127814722674706),(339,1099002567986733203),(348,1482787),(352,257522661221316976362241056806),(374,869298093987987519),(377,70730204196258027646017668),(385,1639378441399271468),(399,1053948428361834670),(400,1053948428361777309),(412,1139539361270243502),(416,9298023808193998979227),(424,1013428677374386333),(427,1053948428495978655),(432,13208364209916567396422),(435,128655679742124),(444,84930876043463644256976904),(454,80273342496835),(459,108311694327940),(460,109411205955716),(461,116008275722372),(462,124804368744580),(465,107599010100150317097787465),(471,11953868503918762827780),(472,11953940561512800755716),(473,11953940565911115702276),(474,118761551667401),(484,954875284611965060),(485,1026932878649892996),(486,1026937276696404100),(487,1026937276964839556),(496,66527433064456),(497,12027736546106405347334),(498,12027736550504854511622),(503,118761685926023),(506,968389382498336903),(509,963883583378350214),(510,1035941177416278150),(511,1035945575462789254),(512,1035945575865442438),(516,1031443076219551945),(518,7563957791726800871560),(539,1071986467646464175),(541,1098981675722252452),(544,15053020595190753755202),(546,112709740839044),(548,113809252466820),(551,120406322233476),(552,1837524729771876418),(556,126034354072506568654069837),(557,20605184100368234123130393487185330180),(559,107598235323386772811522116),(560,130567973429475023482552332),(570,13208337187768711651407),(571,28253823080),(584,2398324448454615752712),(614,981902380739747986),(619,14497259716),(623,138005085618389),(633,139104596959389),(653,12986944727088527310875),(656,954869236693827668),(657,4464580466589988864008),(663,127008023158985),(669,1135017063770292289),(675,134154848739524),(677,1135023660840157249),(680,129757943029936),(684,12101532540045925842961),(688,10367538587771379154952),(692,64987511292581822613078151),(704,16980312277),(706,75264155684704446714396840),(713,139103590326429),(714,13134824933800324931652),(715,9003078586990325285029),(718,1062977070777794724),(721,127005606879398),(727,1337603177880895526),(729,544992732268199953),(730,1076488417469587590),(731,130857454854370),(732,136904768676053),(755,127557309161648),(767,106115489849501),(771,139104127295679),(773,15436906723),(778,201218077605934),(788,1135037413527748780),(790,16980025517),(818,1532059),(866,16980476092),(867,69521204589670402503540870),(868,1540284404713701407),(880,14351864145614343290884),(881,138550545711189),(882,14499438098204019703812),(883,14647012050793696116740),(884,10957658747848140128288),(885,14352044302795457003554),(886,14942159955973048942596),(887,15089733908562725355524),(888,945855437886111891),(889,126034501659974905484714052),(890,3800452665382795665449),(891,3383607),(892,3547445),(893,227052842532902),(896,3318031),(897,3481873),(898,3547409),(899,23958855784),(902,99135754586070623149162501),(904,3514649),(905,3547417),(907,1044962120431952041),(908,15973490847),(909,3514655),(910,3547423),(913,3252517),(914,3285285),(916,3350821),(921,139100368961693),(922,3481897),(923,3547433),(924,14499618255385133416482),(925,14757656497436332810258),(926,14610298719827390726178),(927,14905230450026009223186),(928,14905446625006743552034),(929,8560194582591139094664),(931,257522661737762751783578664968),(932,18858582120),(934,3350833),(935,14352044320389790793794),(936,14499618272979467206722),(937,14794766178158820032578),(939,3416373),(941,76473561155703137218642108),(942,62870636653085369849487502),(946,3547447),(948,134154848739529),(950,76170960756910256521871532),(951,564565040962561218607280554141),(953,756685010740740136),(959,3547457),(960,1139516263136411678),(961,2028429149014349121198275170451460),(962,125908377288905),(963,3252549),(964,3318085),(966,869298644079050780),(968,3252551),(972,3449161),(973,3481929),(974,3514697),(976,15680200859556904206344),(977,1878068121400131634),(978,14610298737421724516418),(979,1945622115810689074),(980,12101532530700077023273),(981,981897982156210240),(982,1031443076219478163),(983,139100838863012),(986,1026900988382969956),(989,9224471039422762541239),(992,2810197),(995,12581165904211053658180),(997,900800198816596040),(999,2072751),(1001,954843394345042004),(1005,864771401797632064),(1008,15348127970173423058976),(1009,16980082861),(1010,3514721),(1011,1134987379439861884),(1013,963850593599782998),(1015,3514711),(1016,3481957),(1018,127558852845766),(1020,3481959),(1024,819735405523927094),(1026,11953868506667541897220),(1028,1035908187637710950),(1031,1008886589873487968),(1034,810728206269186100),(1035,1860053722890649650),(1036,657604719426961424),(1037,107598382910851808959569961),(1038,126034354072493372836585513),(1039,15571149026),(1042,139101174407332),(1043,1396151622304055327),(1047,1026930674324283433),(1048,14027448510),(1050,3121473),(1051,1117012568181407864),(1052,10957852425724613115940),(1057,1013427027637182621),(1062,13134626775416653520963),(1063,1396151622304153631),(1079,188570405363762),(1094,120411020517526),(1095,711649014467035166),(1111,33551602609416438540681262),(1122,1071984270032773325),(1135,1139548161054711981),(1146,9003074085041039106244),(1147,8302007721203017785480),(1155,139101979713693),(1159,3969674219586581375372662935562599130225475618),(1171,8486403092793753395252),(1173,129757875667113),(1175,1139516271324741790),(1177,465523892125557326400555437718122615029764),(1179,122407650373614628820762655),(1181,8412616117600708796470),(1182,99514124689472),(1183,14698561690),(1185,1116972980930379896),(1187,8412670170691841892436),(1194,122105418783587037975224354),(1202,981901280825409620),(1209,7674633752569565028492),(1224,19931594760),(1228,76473782561669114498556078),(1230,1044962122311065775),(1232,12618036868861838114889),(1233,188022797295701),(1234,70126147096801536703266948),(1235,128655814025388),(1236,3416421),(1237,423386198426517512),(1238,436896997308620808),(1239,108313439240333),(1240,3383639),(1241,70126220906302428560302276),(1242,180875971715142),(1243,108210298305266001851637798),(1244,2547993),(1245,3416445),(1246,1949907),(1247,139102718173394),(1248,139102919524565),(1249,2810137),(1250,3468379744109852885009),(1251,188022797295667),(1252,139104060375253),(1253,170428463505461),(1254,16980476117),(1255,6936696435076882391180),(1256,188022327517254),(1257,1013428127551529110),(1258,126456656355462),(1259,1067452076055625780),(1260,1067469668241670228),(1261,134702322122872),(1262,8006697641899207491636),(1263,8006751685094735937600),(1264,16980541628),(1265,8560320698775009566884),(1266,855780697969049742),(1268,15101264073),(1269,89464348038150891455676424),(1270,16980082869),(1271,16980123829),(1272,139104932921560),(1273,136904768757973),(1274,1013428127148458119),(1275,16778797215),(1276,2941271),(1277,16779108542),(1278,3416405),(1279,105563585945664),(1280,9335025395928628043977),(1281,139104597409980),(1282,1121530463204942039),(1283,8412724170455587283040),(1284,16980287693),(1285,9187541525778134745284),(1286,123709555286176),(1287,136905640345652),(1288,16980418748),(1289,139104663568468),(1290,139104663273524),(1291,2150158270771006118241827568320546),(1292,76473782561670217097289904),(1293,968384434159108228),(1294,129757942775983),(1295,139104999710901),(1296,139105000128573),(1297,3088693),(1298,134154915864789),(1299,2072805),(1300,15101264079),(1301,139104999612573),(1302,574473094970082794893887996036),(1303,16980222140),(1304,1121524412534521910),(1305,16980025501),(1306,16980082797),(1307,3383655),(1308,2941285),(1309,139102919475354),(1310,16980287676),(1311,139105000063155),(1312,137453651599507),(1313,120411020517511),(1314,1139538263033618601),(1315,9003029041897000100018),(1317,2072814),(1318,127008023060648),(1319,16779165759),(1320,1387141674270367780),(1321,12581147876616525348872),(1322,1126020317795573917),(1323,1396149973036736550),(1324,1139539361270186141),(1325,107598235323386771133603881),(1326,2810167),(1327,9335151503865624019122),(1328,130857454403665),(1329,107598124629397786098835497),(1330,8781695133509798650032),(1331,8412616123095850721344),(1332,864791192402665526),(1333,9003056068993060806852),(1334,136905640607796),(1335,170980367065158),(1336,130857454665901),(1337,76171108339870595209101516),(1338,954868682508214356),(1339,16845750444),(1340,3468379744108645072934),(1341,3468379737511575330854),(1342,1071984268556165296),(1343,66527433515075),(1344,130857454665777),(1345,12544240884268099321929),(1346,12080873557),(1347,16711999717),(1348,76171108339870595208839340),(1349,12101519016052702871593),(1350,153934379614225),(1351,8412616116498780954676),(1352,16711868629),(1353,8634116660276118233255),(1354,12101532526851584983081),(1355,1053946228801650845),(1356,7084401004151520624668),(1357,42041784863971444908761987249081737350),(1358,9335151482972352577693),(1359,120410617405597),(1360,1949915),(1361,9335151507164830122148),(1362,2924873),(1363,109961632456776),(1364,1053969320156668097),(1365,12987449133546267705376),(1366,71333560125763489279221905),(1367,846764701413154949),(1368,1098981675318534181),(1369,92368641007625),(1370,9335097462319832473764),(1371,105563586043937),(1372,279253416017133576),(1373,1044961020786090148),(1374,1121531005711491109),(1375,3837138962656239288328),(1376,154487222845510),(1377,3210102802481504731174),(1378,201218077605927),(1379,963849490866184201),(1380,16980492478),(1381,170437120548902),(1382,1121513960731312182),(1383,864776896066879541),(1384,100067638419510),(1385,109961632350261),(1386,117658213859381),(1387,170427993727014),(1388,12101951365465422479368),(1389,812162418105464728020863991816),(1390,12618969110135272038438),(1391,8560320698775009263749),(1392,153936527171616),(1393,137454926880927),(1394,89464237222577360865640456),(1395,22079078408),(1396,10920927395334150496294),(1397,8781704148955860033681),(1398,8523260544995784310824),(1399,138548935098421),(1400,9003056068993060806857),(1401,2941225),(1402,123709488275606),(1403,1099002567986733211),(1404,15973441695),(1405,170979897262150),(1406,123159530176565),(1407,14497259589),(1408,13171443669380897226788),(1409,1098997070764351684),(1410,13134568226422339821604),(1411,130857454641328),(1412,10920940906132697063462),(1413,15237506058024617959494),(1414,100066027806774),(1415,62870636662092569238446216),(1416,846771848440160401),(1417,1076488969305669804),(1418,120411020517574),(1419,972895730301067411),(1420,9150553435095270719608),(1421,16778797239),(1422,109960826789897),(1423,116560313417780),(1424,869299743658180662),(1425,31435871780660140451610662),(1426,13171443683126738976776),(1427,108211478896886720403914790),(1428,12654934849062871531528),(1429,8781695141208258961583),(1430,1121524414547656776),(1431,1071983720075149383),(1432,207264250781766),(1433,75564874335441879278280861),(1434,1035937873579024425),(1435,819750800968704151),(1436,15705055404),(1437,139105000005820),(1438,1035945576267300947),(1439,869299194304913553),(1440,1071983718196297894),(1441,2048231),(1442,1071982620496699568),(1443,13208332683068297371689),(1444,127008962560166),(1445,99135754491495030840434705),(1446,257522661221316978011508498470),(1447,62871559003799854343397511),(1448,16778772591),(1449,13208364209916567396390),(1450,9003029036947452944562),(1451,8301827554674377588872),(1452,846767450393649285),(1453,13208337187768912887846),(1454,13208332683068834390054),(1455,139100838797477),(1456,8781587041620981964945),(1457,130854635815084),(1458,1139539361538744494),(1459,1071984270167023814),(1460,1556652),(1461,9298194926832661831741),(1462,9298059818841827450941),(1463,2048063),(1464,22951944259),(1465,20804755511),(1466,9261364533069014925476),(1467,128654538801311),(1468,9298185943824139460677),(1469,125355601207437),(1470,7379517371482253041727),(1471,8412616116501197168692),(1472,9298185943824139755625),(1473,1040457420756091049),(1474,134154714497093),(1475,14315051745353585434628),(1476,138551350992993),(1477,2150145892881844370974053398265860),(1478,1603340298196131876),(1479,17614360195764927671581866039235985412),(1480,2072766),(1481,108202919607636519910039593),(1482,108202919607636520111366185),(1483,9224218816401206665373),(1484,2048111),(1485,51509735027119074808543427316129251332),(1487,1139531116677685405),(1488,9150454357554480742416),(1489,7121262956098378498064),(1490,981902380337037398),(1491,170428463505427),(1492,1116998822607650870),(1493,128655813984433),(1494,106115690315806),(1495,170429872848951),(1496,860217767947927560),(1497,139104597016763),(1498,16980123807),(1499,170428262178854),(1500,7084274891259944075280),(1501,1556655),(1502,108202698242201285109932073),(1503,108202698242202934377373737),(1504,130857454854334),(1505,972895731106570441),(1506,14942159955973787140100),(1507,544992734415757344),(1508,20804198435),(1509,15385071003414905503812),(1510,99135754586077220890550313),(1511,62871559003799854209179781),(1512,1013416031648350367),(1513,53199119357155448965939336),(1514,869294244354244636),(1515,139103925887157),(1516,153934379614215),(1517,9335097462319832539309),(1518,118211795796118),(1519,1139529467276443844),(1520,117268165960611931365933084),(1521,119996218156275477900443680),(1522,1135044558003863582),(1523,99135754568059523376398344),(1524,1531274456948449348),(1525,2028404384168011847711556643110916),(1526,8560320698224448217257),(1527,186923151433795),(1528,1117012568382709880),(1529,1076488968433401989),(1530,1121501872478748726),(1531,74962403692009473789198500),(1532,70730204155725630730969234),(1533,127558852673712),(1534,16980041887),(1535,869298093987979421),(1536,1892542),(1537,70730573144651400432124101),(1538,37480722203628425615786028),(1539,127007553298608),(1540,134702322122836),(1541,108202698242201286787850313),(1542,262462633281657466569179283472),(1543,8523251546600273993878),(1544,12433582936723997425730),(1545,235),(1546,1639378441399271473),(1547,25390246441303525124358150),(1548,13134568226422474448964),(1549,118211795820694),(1550,2072807),(1551,10920940888539839660037),(1552,8634103167071704154212),(1553,1477236208014221353),(1554,65893578449967793822720146),(1555,10920940921525859852293),(1556,1139542110049312935),(1557,810740302977540228),(1558,127558852591782),(1559,2040039),(1560,170427993694255),(1561,1333202394536026147),(1562,154485075099686),(1563,126035128849273411609469005),(1564,869298093987979409),(1565,1139539361538760885),(1566,13208337187768912715823),(1567,2941239),(1568,11745460383),(1569,3088741),(1570,4464598511778985189412),(1571,106115019661366),(1572,1053946228801527965),(1573,108202698242201286787850310),(1574,100617461194816),(1575,224307821789230),(1576,15503704239),(1577,9297978721614351212598),(1578,586853704731496090487578239174),(1579,626473224457558381117762609206),(1580,136905573990601),(1581,16980435134),(1582,9003056068993060544676),(1583,9298212983021070196943),(1584,16778772655),(1585,16778649759),(1586,73752887662152878828880013),(1587,1121523864859910325),(1588,117658213859413),(1589,107599010100150317097787460),(1590,824256599485046934),(1591,1067478469435760772),(1592,906280311455140562511805857838),(1593,86441664383096057883779086),(1594,1396172513025081351),(1595,3456759802610970293228846808983953707645419524),(1596,215511728767022),(1597,12618969113984703586342),(1598,10773389459995748507652),(1599,13208724497886757011494),(1600,1076486768202145926),(1601,180335008161859),(1602,125908578640073),(1603,16980590821),(1604,8633891475346074869905),(1606,1044961021591658672),(1607,139103590424749),(1608,8486403086198965608488),(1609,108208084695977158584754249),(1610,62870636653085369849487496),(1611,134155117174980),(1612,9003056068993060610221),(1613,9003074085041173471396),(1614,1044962121103188137),(1615,923325895078527121),(1616,33249297426094277889024070),(1617,206716307021865),(1618,9003042555994283065545),(1619,134155519844565),(1620,15200585535083281694728),(1621,1062977070509400240),(1622,123709555335369),(1623,123709488177312),(1624,8818611126460476784800),(1625,16980582588),(1626,591805464962424588981524570308),(1627,3088695),(1628,9224471042172816867506),(1629,136903694917842),(1630,139105000128717),(1631,118761551470739),(1632,59489605699247644798192750719882567717),(1633,1139548157563805760),(1634,1121527714492768390),(1635,1121530463003541705),(1636,887308094182588581),(1637,76473745668179870453498024),(1638,9334917296341484306460),(1639,7261830578286269596025549368918022),(1640,9335151485721735823520),(1641,1139547610023633106),(1642,206716306792489),(1643,139102919516314),(1644,73753182904656193364926645),(1645,153936527097873),(1646,15100805201),(1647,16711950537),(1648,1139541563313414316),(1649,12618969113984703643703),(1650,1860038328989499447),(1651,9003060550049679687849),(1652,15101141152),(1653,9335178535359999369390),(1654,73752924623204367514050724),(1655,13909236889828251287559),(1656,136905574113496),(1657,819742004003135622),(1658,15101255881),(1659,20871848040),(1660,23019331688),(1661,136905574097112),(1662,1139534415213011154),(1663,118761551634565),(1664,1044962122311262409),(1665,15100805265),(1666,1121530463137865944),(1667,12027736547755672788998),(1668,123709018349725),(1669,170980367065173),(1670,123709555220637),(1671,1695934),(1672,50583374045251),(1673,206716307038249),(1674,16979976351),(1675,3800484194429417627686),(1676,8818485025670910410912),(1677,22079807592),(1679,3800466176181677662239),(1682,139104060186781),(1683,138003206561927),(1684,1139548161054351517),(1685,1139548160047718557),(1687,544992735355617350),(1688,139102516682909),(1689,9335178535360133603501),(1690,571997517491852278229332459654),(1691,1121530463003615447),(1692,170437120548914),(1693,1400686560898859058),(1694,107598235323386772274618404),(1695,238047958810662),(1696,13135149190774271000612),(1697,70730683748547495218380835),(1700,127008962699465),(1701,11474370266987869519910),(1703,544992733207871526),(1705,123709554950289),(1707,15101239497),(1709,125908511531209),(1710,1556591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755667,get4 s2755667 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755667 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b544558d431169 0x1a4c2ec85cf0baa 0xb4c16a88a31172 0x142462c4181916e) (w 0x22c461989f283d3 0x22e416b88a30db2 0x22b40c088a90dae 0x60600088230e62)) (q (w 0x5f40c082bd114d 0x6000875f02fe 0x5f615c80d31149 0x20c0c50b0d35) (w 0x615c88a501a6 0x2d92104c67109b9 0xd9c5c844338c6e 0x22dc4f089cd0472))) (q (q (w 0x14142bd44ed8d0e 0x229a441c4a910c7 0x1d5437b8bc909da 0x5fc4f08309055e) (w 0x5f4456868702f6 0xae445280011176 0x19a434a881e8003 0x5f62f0881e82f7)) (q (w 0x195a0bfc0290791 0x33f215cc61d094a 0xcd451744ed8982 0x11461ca8450903f) (w 0x2d6a451c67d1405 0x171c5a948a58b8e 0x22a61478c38914f 0x372455c68b1949)))) (q (q (q (w 0x5c464f40dd8d0a 0x1c5e2f28716915b 0x31ca458c5c71889 0x13fc65648b3829e) (w 0x11362268c5e916b 0x332a45bc5d71799 0x1a244cc48b98cfe 0x1d1e2e587469177)) (q (w 0x2aa24ccc5cb1729 0x14fc61b4447888e 0x116622b845893cf 0x261245cc5e91171) (w 0x2172524c5cf0baa 0x1102554c8d500de 0x296a295c52b0a66 0x3245e24a5b8afe))) (q (q (w 0x19c42cb4b5b8002 0xcec36186c50f5e 0x2e560088bf88b2f 0x7e420d86550c72) (w 0x119c0d683cb03f6 0x136426e821b0052 0x19c435486a7046e 0x28ac3d786c50c1a)) (q (w 0x32420fdc6870676 0x1c1c52d460d966a 0x199c64947078b8e 0xa4c69f47f78fee) (w 0x16bc0f54b9d8376 0x6ec2e58c3d049a 0x1bec39745af9332 0x1e9a37dc1bb0526))))) (q (q (q (q (w 0x1bb41d7869f0972 0x5c203845d182a 0x1fcc2c8858f121e 0x7bc0f58031173a) (w 0x1bac3c487ff0df6 0x2d1c15a80030e82 0x15fc0dd85cb0b62 0x18040c582930b5e)) (q (w 0x1e9a2d7c0011332 0x1e9a25fc6a3097e 0x1e1c35083af1716 0x422e87a5180a) (w 0x1b8425b8b868d3f 0x1a7c35184bf0f4e 0x101c22e82230b5e 0x2e743f985910b1e))) (q (q (w 0x18045a382b50006 0x7bc01881eb1332 0x15fc0dd85cb0b62 0x203430a44b78002) (w 0x1a7e52984d2897f 0x1a8e0de804d03dd 0x195a37dc0010f05 0x3d444547838512)) (q (w 0x42a3c4c91f0a9e 0x47c090800902ce 0x28aa3d3cb7b035a 0x1640f64a538d4e) (w 0x60c2e581bb0f92 0x1ebc48d89a31096 0x16dc3c4826304fe 0x127448b89150caa)))) (q (q (q (w 0x284448c850b0a06 0x23cc16e88c10c72 0x60c3d741ed85a2 0x17c48c8a670e8e) (w 0xfdc54d4b7b9222 0x246c3ad85bd0902 0x247c34d81ed16f6 0x230431c8a110cfa)) (q (w 0x7b616888f305ba 0x17842fa8b7b1235 0xb4446088f303da 0x86c4898a1105ba) (w 0x19c435481fb0c3e 0x28ac50886c50cde 0x19320f6c33b123e 0x182c33d43f78836))) (q (q (w 0x294c0f687aa9537 0x33042c841ed920e 0x1ef451b879b0fe2 0x15fc25a8a830f72) (w 0x1fc606689128f7b 0x2e1e0f68b7b90d6 0x245a5e2c4670d89 0x2454260808d19a6)) (q (w 0x2f3624584109793 0x2d743fd879d0ae2 0x2fd402f83d70376 0x1e244d54bf58a0e) (w 0x7b45fa8917156e 0x2f241eb89190b8a 0x178448d85e9170e 0x23042fa891100be)))))) (q (q (q (q (q (w 0xce43ad4b878bee 0x31ec0d985c10c66 0xf4438486f71362 0x1bd44d580ef1236) (w 0x2adc33e891f00be 0x27cc48b878903da 0xb4447985b9122a 0x26c463d475b970e)) (q (w 0x319c48847898dee 0x1d6e5c388c10eb6 0x1d6a48fc62b14c1 0x12ac2bd475b85ba) (w 0x21ac3ad87f094c3 0x12f427441ed83da 0x14423f8c3d70eb7 0x2e1e2ba85770952))) (q (q (w 0x16aa4e1c9c31345 0x26644664bc987ae 0x2f225fac8ff12f6 0x26246104bf98afe) (w 0x8e46758b68980b 0x278435f8a4b0c6e 0xaea4c4c6a51312 0x155a610c693196e)) (q (w 0x30ce3a887d58faa 0x13da61bc3d709d1 0x14c42694c39898e 0x437786fb0882) (w 0x317e14d82bc988b 0x2faa633c21f0331 0x87c06880d3018a 0x402f81f103de)))) (q (q (q (w 0x328c3c4882097d7 0x31ee67c89a298e7 0x2c4a645c3cb09b9 0x15da304c5c30c12) (w 0x13e45ef4b13894a 0x324e2a984e69923 0x1bbc64fc79307c5 0x3bc0188ca581a2)) (q (w 0x3292660c001018a 0x49415f8ba7006a 0x1c4c4d884e91982 0x31ec41688210eca) (w 0x329600084b50d26 0x3306334867509b9 0x2e3a665c14f01dd 0x44874b8f8002))) (q (q (w 0x1b8600086e0921f 0x1b92002c0010009 0x45c546e58002 0x1bbe00086ee9717) (w 0x1bb2373c0010dcd 0x43a046ed8002 0x1cf6000873c8e83 0x1ce2375c0010dd5)) (q (w 0x450b47398002 0x25560008954942f 0x2f8a606c0011819 0x422d4be38002) (w 0x305e0008c1688b7 0x31da108c0010421 0x45cd4c778002 0x600089329737))))) (q (q (q (q (w 0x232a499c6ed0e81 0x47a669c96d0316 0x33e600480250216 0x33f603086e10df9) (w 0x65e0cb86ed0e4d 0x44005800f101d 0x128c326497f92fe 0x1bbc2204d1d8c3a)) (q (w 0x348e0b7838a9a43 0x28dc15e86610b59 0x34b641688210eca 0x28fa219c4331591) (w 0x32c4394a3f8ce6 0x4826a1c0d31a7f 0x17026a2c23b0472 0x2c942c64d479526))) (q (q (w 0xabc00c8196964b 0x8e4118838a832f 0x84c10c833e8463 0x7341fc85be9a9b) (w 0x15342a487a49aa3 0x35661b386d29aab 0x170a597c1b3165d 0x1b544bf4d5f8366)) (q (w 0x358e67b89ca9ac3 0x7ca6b2c5db0b79 0x11c2dd4d678316 0x1e441f14d698b7a) (w 0x6ec52b4d6b8f4a 0x35be0dd82be9adb 0x2f226b8c14d01dd 0x6ec6394bc98cc2)))) (q (q (q (w 0x35d61c186d09ae7 0x163a6bbc1bb03e1 0x5d42bd4b019602 0x327e3778c9e9af3) (w 0x35ee2cd8cc90b31 0x13a26bec3090565 0x20b43b28baf975e 0x32426bfc8211362)) (q (w 0x8ac2c74c918982 0xa5c5c74225844a 0xfbc363422b852a 0x1b1e1ef8b26852f) (w 0x1b42593c36f0d9d 0x1d946b74d818686 0x17c0f94d83905a 0x361e0c182ae9b0b))) (q (q (w 0x30da3dec5d10f79 0x1bb43964d899362 0x12d42694ccf999e 0x1634552840a9b17) (w 0x363e0c582ae9b1b 0x10426c8c04107f9 0xd0c4e54d1b9a36 0x36560618c769b27)) (q (w 0x31f62c88c7d0b19 0xaba6cbc0c31a41 0x1e2c1d94295852a 0xe942988be89b33) (w 0x61c13481f29b37 0x3046608849884d3 0xeb60c683ad0b21 0x6f46cec3df1149))))))) (q (q (q (q (q (q (w 0x1da634387689b3f 0x1b9a6d0c05f0825 0x2b726d1c73d0372 0x1bba56ec031005e) (w 0x271c4274da5806a 0x7043634da78a9e 0x92412685ac8d8f 0x6c60d881fe9b53)) (q (w 0x7c206bc0d70dcd 0xf8c6d5c031006a 0x1bbc27487931b5b 0x6e43724daf809a) (w 0x36b46d7878f03e2 0x34406289a308f2 0x1e3e5b884b509d2 0x36be37783df09d1))) (q (q (w 0x11041d8851917d1 0x95c0eb4be98f16 0x31b41b78141007e 0xcec3614db182ce) (w 0x21ec51989949b67 0xeac22f84d29b6b 0x36de4d889a288bf 0x36e64348c6d10c1)) (q (w 0xdfc6ddc1450aed 0x1dfc39f82f105de 0xf7423f8b0a9b7b 0x36f26dfc51f0f4a) (w 0x2f5c4c14dbd8952 0x16a46de8bf51b83 0xdfc07681f109d2 0x205c39f82f105de)))) (q (q (q (w 0x1cdc3bf8db71b7e 0x117c15589b1105a 0x208c4fe89a90afe 0x34437386ed096a) (w 0x1a4c4108a371b3e 0x31406686d71b6a 0x1cec40b40ed9826 0x3b4107c605041e)) (q (w 0x34415584b5000a 0x28dc6cf857f018a 0x1b5c6da86931042 0x1a244c440ed819a) (w 0x11ec30a45a9931a 0x22c40ef8b53114a 0x30f44038813182a 0x183c19d86c483bf))) (q (q (w 0x1cee426886d128a 0x26c439d8daf03bd 0x3440668821146e 0x26a42bf845f018a) (w 0x12d4349882313fa 0x198430a85ac83bf 0x268c1ee8c4a909b 0x14373820f0f4a)) (q (w 0x21b651b89b1096a 0x1f463a987d10a89 0x10ac21484a90a1d 0x2fd66e088fe9313) (w 0x15163e686d70a89 0x2de23e6c6d711ad 0x161c0768db90e66 0x1f9a076c6d7019a))))) (q (q (q (q (w 0x3841b786d117e6 0x2c4c399890b01b6 0x22025f9cc130dae 0x1b5c5f9886917fa) (w 0x218439988a097e7 0x3b45fa86d717e6 0x2d4c0a281830366 0xc0c30a837f1162)) (q (w 0xbc4102820b05de 0x134c40b82910e7e 0x1dfc6db85190a3e 0x201c37685a5105a) (w 0x145c21c8daf1026 0x1b5c39d886d1926 0x28dc6cf80c5019a 0x27f44d4845f01a2))) (q (q (w 0x26c4155857f1046 0x304c25a86931042 0x3b436b81de81db 0x1bbc6d584e881db) (w 0x13a423c83e283bf 0x13a423c8dac840b 0x77c3c984b51346 0x26c44168737096a)) (q (w 0x31406886931042 0x110428c89a285e3 0x11640598a8b07a6 0xbc445b83a51506) (w 0x1cdc25a8a7f03be 0x208c4d489fd105a 0x20ac3ce88211362 0x1cce06280d10d26)))) (q (q (q (w 0x18bc39dc36f0da1 0x83e301820e97e7 0x1bbc3c9820518f5 0x1a4c41089b1096a) (w 0x3ba102c0c501a2 0x1c4c102804d06fa 0x8163998693105a 0xf4c37787b70931)) (q (w 0xe9422c8a8b07b2 0x1e744118205116e 0x31406886931056 0x301a102c73304de) (w 0x24c449c89251906 0x1ccc13182051846 0x816349882b0f3a 0x1164059851908b5))) (q (q (w 0x22dc1d28a8307b2 0x208c4d489fd096a 0x11e4068882b0f3a 0x1b6c076820486fb) (w 0x11046cd83e281db 0x1f32102c6ef0f26 0x1cce06688651466 0xd2425f40ed81da)) (q (w 0x367c6c189990dce 0x81225fc821146e 0xe941be84590166 0x26a44fe8c9f116e) (w 0x11e4415879d1046 0x7c249cc0c501a2 0x6e402682bf06ee 0x31425f893917b2)))))) (q (q (q (q (q (w 0x1cdc389876501a2 0x13a423c8b71105a 0x20844d889a3096a 0x3b439984bf8d26) (w 0x1cce1978ccc81db 0x7bc0f98241038d 0x2fd6255857696e3 0xb3447c884911fe)) (q (w 0x308e5198868980f 0x2a3c0c781059a 0x1b443ed86351626 0x36c41b780db01c2) (w 0x245c435888b02ce 0x312e609851711e6 0x9ec641c05903e5 0x1af41c5858b04c6))) (q (q (w 0x242c47f832d02e6 0x312c5d682cd10d2 0x1cfc17782eb0f02 0x147c26988170522) (w 0x1bb42a48c930a32 0x117c06680c510da 0x16942bf8d9f075a 0x1cdc07682ab096a)) (q (w 0x26ec4d489fd105a 0x208451b89b11046 0x7ba13dcc7b0d26 0xbae02684e9006a) (w 0x12d4175893909d1 0x20844d8882d0e6e 0x1a243998bf6875b 0xbbc14e8be08f03)))) (q (q (q (w 0x162c2c486bd102e 0x208428c851f09a6 0xa7641189bb13fa 0x155c0a68d031095) (w 0x79c0778145122e 0x1f64349882d0e26 0x1cdc220875303be 0x34441089b1105a)) (q (w 0xa7441189e7123a 0x33406283ad030e 0xbbe25a82ab0d26 0xbbc2c4c47909d1) (w 0x1a4c41089b1096a 0x1a443c089231712 0x3b41d68183019a 0xbbe3498c7b04f6))) (q (q (w 0xb343998a9d10d1 0xb34485458b8d12 0x5340a28c068f03 0x79c2ab83d901de) (w 0x77c37787d909d2 0x311c2c484410ea6 0x26c441687370e26 0x208c4f380d11042)) (q (w 0x60c2c58781053a 0x33406283ad030e 0x1b5425a82ab0d26 0x60c177858b0f02) (w 0x31ec13d80cd075a 0xa0f3c69301da 0x324c1a9427b989a 0x93422082990ed6))))) (q (q (q (q (w 0x36bc22f82bd0dca 0x6ec6cf8d831332 0x27f441687650afe 0x11e451b88231352) (w 0x26c44d184b509d2 0x31406886931042 0x1ce43b58352853b 0x61c652824305df)) (q (w 0xf6415f829903e2 0x6e4677804d05d6 0x1cdc3b2829d1272 0x12d42748479105a) (w 0x1a4c41089b11346 0x51417682be8487 0x1e3c5ec81b904c6 0x26641d2832d1272))) (q (q (w 0x1804059891d10fa 0x13a44d180cd0486 0x26c451b827b03ce 0x1d9438987371352) (w 0x1a4c41688231042 0x22fa059c0ed096a 0x2cc07688c1059a 0x29dc599821a83cf)) (q (w 0x2d4c0df8741043a 0xe2c36882530c56 0x5cc148829906ca 0x147c4668885102e) (w 0x110437685491926 0x15fc6d783df08be 0x11e451b88d31186 0x26c44d184b509d2)))) (q (q (q (w 0x5cc5c342439826 0xeb61b28c5a853b 0xa74466854f110a 0x17fc442458b89c2) (w 0x8141ec8ca50ea7 0x235c25a84e908f2 0x31412188d10b16 0x33443289a901a2)) (q (w 0x230c469882313fa 0x1a4c41089b11346 0x235c4f38691099e 0xcb412188d10b16) (w 0x33406880c510ca 0x26a44d881e71346 0x1a4c411882113fa 0x1a4407680b31182))) (q (q (w 0x164c43440b3899e 0x8040e340ed9202 0x2dc4633819903e2 0x12ac2f58428838f) (w 0x5940b9889683cf 0x81621885568403 0x319c1754243886a 0x77e39481df0dde)) (q (w 0x1c94002819905d5 0x164d88207041e 0x29fc0ef87dd0aad 0x20b439b80d1018a) (w 0x13a423c82ab0166 0x146425a88211362 0x14295869318f6 0x77c63d84e908f2)))))))) (q (q (q (q (q (q (q (w 0x26c406880c514fe 0x1a4c41687371042 0x66625a82ab0166 0x664103c2b505cd) (w 0x164c49141998d22 0x2e1a107c91910d6 0x22044c1885f02e2 0x16434885a9144e)) (q (w 0x110429f820f1996 0x1c4c27084cf000a 0x31453f81df019a 0x1cdc41089b101a2) (w 0x12d41558693105a 0x83c29f84408b17 0x35bc64f420f923a 0x332c1a58bd900be))) (q (q (w 0x153c2c5820f029e 0x1c4c3b285190332 0x31ec2748479019a 0x3440628a7f03be) (w 0x20b439b88211362 0x12d415580b30d26 0x1cac39381c68333 0xf5c1ec86e50dda)) (q (w 0x155c21a8be900be 0x11e441189fd000a 0x29fc0ef87dd09d2 0x20844d880d1018a) (w 0x12d4349882d0e6e 0x2cc63d8691040e 0x1594077420f8556 0x1242f5842a8acb)))) (q (q (q (w 0x35dc63381ee8b17 0x1bb464f87270376 0x24442c585648e4b 0x246448e84410742) (w 0x13a423c83d10e26 0x3440628a7f03be 0x20b439b88211362 0x134c1cf82ab0166)) (q (w 0x1a4c41189fd0332 0x143c63d8549096a 0x1a44270820f0ab6 0x83e10786db099e) (w 0x5140a68bf51095 0x2444416871301de 0x208c4fe84d30742 0x212a2c5c4b50d26))) (q (q (w 0x162c024805903ce 0x245c22083a11222 0x13a41e88919123a 0x20b439b8a7f03be) (w 0x27f4269839f0556 0x20844d88c931046 0x2f5a0f3c4b50d26 0x17ac4c4458b9826)) (q (w 0x23e42c589588e53 0x1a4436b85a90e52 0xe7c1e884e1099e 0x208c4fe84d30092) (w 0x12d441089b109d2 0x20b43898ccb00be 0x6ec41345a98d26 0x17c0268c9f0b52))))) (q (q (q (q (w 0x83c2a781e71996 0x1c4c3b280b30332 0x29fc06280d1105a 0x20844d884e908f2) (w 0x66663d84b50d26 0x1cdc6778ab105d5 0x79e41089b1105a 0x13a423c85190aad)) (q (w 0x31453f81df0fba 0x1cdc41089b101a2 0x12d41558693105a 0xec421a8556841f) (w 0x1f743c584e908f2 0x20844d88a7f03be 0x134c155882d0e6e 0x12d4349882313fa))) (q (q (w 0x7cc11380a485d7 0x205c14c874104d6 0x22c2ab843f0a3e 0x1c9c0b081c7036a) (w 0x2fac37f871f0e56 0x3bc22886e50dda 0x17c1eb840507b2 0x1c4c10784d305d6)) (q (w 0x33441189fd0e0a 0x77c3ee84e908f2 0x26c406880c514fe 0x1a4c41687371042) (w 0x22e1ba84b50556 0xcb40f38b93193d 0x261c43e80050d1a 0x1cdc15586010c06)))) (q (q (q (w 0x164108a37105a 0x2132052c9ef1215 0x6ec6b782bd069e 0xb340528161994a) (w 0x1d9400284410a7e 0x77c40984e9146e 0xaac416873714fe 0x1a4c41089b11926)) (q (w 0x15cc4be4005896a 0x122c22b81450f4a 0x368428880ef0dce 0x14201805f07b2) (w 0x1384267869109a2 0x20ac3ce882d0e26 0x29fc06280d1019a 0x20844d88c9309d2))) (q (q (w 0x7c2002c4b50d26 0x23fa052c1ef18ce 0x1a445ea82cd053a 0x1d940b084e1099e) (w 0x29fc0ef8813146e 0x20b439b88211362 0x58625a86930556 0x11040a2857512f9)) (q (w 0x17c1d0851101de 0x1426981610806 0x133c348808b1926 0x208c4fe871309c2) (w 0x77c2748479019a 0x26c406880c514fe 0x1a4c41687371042 0x24f2002c4b50556)))))) (q (q (q (q (q (w 0x242a045c52b0a6a 0x3342076c2cd01da 0x26340b283650d12 0x5863c688791132) (w 0xa642d6824d06a5 0x6ec15f82bd0cc2 0x79c3728c9f0ed6 0x1e3407681610d1a)) (q (w 0x13a451b882d0eca 0x1b541ba88211362 0xcb445440ed94fe 0x21f444e885b02c3) (w 0xe84077844102ba 0x22c26980ed00be 0xdd400285490a9e 0x13a423c81df0332))) (q (q (w 0x33406880c514fe 0x1cdc4fe89b118f6 0x20b441188210e26 0x2cc15584b50d26) (w 0x22fc5fe87cc800b 0x23442c18d348117 0x1bec076c02d07be 0xf4446788c3118e)) (q (w 0x1a44103808a8333 0x1b943ea408b9182 0x22e0458884838f 0x1242038729118d) (w 0x1a441cf808b1996 0x2cc46784e1099e 0x13a41e8882d0e26 0x12d434988211362)))) (q (q (q (w 0x1512045c0051182 0x11e446988c30e9e 0x146446089b109d2 0x14fc27988d683cf) (w 0x1a3404584d303ce 0x208c4fe80b3119e 0x26c44d180cd10ca 0x1425a86931042)) (q (w 0x22e00288c10db6 0x1bbc2208c930ea5 0x234c461819907b2 0x13a423c80c501a2) (w 0x20844d889a3096a 0x2cc19682cd0d26 0x1406688650116 0x3e40d487728333))) (q (q (w 0x329414888850566 0x36bc01683d919de 0x146405d84410dde 0x234c461819909a6) (w 0x314068882313fa 0x268c25a84e908f2 0x22fc34988211362 0x334432832d059a)) (q (w 0x22c05988cf0d1a 0x71a05dc005119a 0x3b20ccc4791186 0xa3c1c540ed87a2) (w 0x2e6c10e89a7038f 0x230c0a68125108a 0x1ca20f3cc1311a6 0x79c07782078092))))) (q (q (q (q (w 0x231c0768c9f0332 0x133c348839f0742 0x1c4c3b288c309c2 0xf4406280d1105a) (w 0x268c25a84e908f2 0x22fc34988211362 0x2cc467832d059a 0x219404588cd02e6)) (q (w 0x2ec21a8005019a 0x1444255808081db 0x35142ba85770352 0x48446b8d25104a) (w 0x114c07684d30a7e 0x1a4446681730176 0x233c25a84e1099e 0x1a4c41189fd0166))) (q (q (w 0x334432808b065a 0x1b5446b408b800a 0x219404585930177 0x2cc00288cf019a) (w 0x221c5fe88f0800b 0x324c059c8d90117 0x13466580b281db 0x23b446e84410dde)) (q (w 0x51468140b381da 0x13413780ef108e 0x117c2bf893905e2 0x13a423c837d0166) (w 0x27f44168713096a 0x20844d888231352 0x239c46e80c50d26 0x1cfa059c4bf01a6)))) (q (q (q (w 0x1b5c05940ed8dda 0x17fc1988b688167 0x2cc14e88da8333 0x2a1427084cf0d22) (w 0x211a059c0d311ce 0x275c35f41e79a06 0x100c288420f8d4a 0x155c21a8be90aea)) (q (w 0x2374267888702ce 0x89e3ee88e711da 0x23a44788685041d 0x1b5c06980b3041f) (w 0x140698c7b11b6 0x12ac005808085d7 0x188c35385110936 0x15dc09085750476))) (q (q (w 0x349419a86850d86 0x89a178cc1302e6 0x1102113c4e10872 0x23744d884b50b12) (w 0x1f74113820511da 0xe2c11681aa840b 0x18d4184859f0016 0x117447086bd0bd6)) (q (w 0x14fc269839f0742 0x1554649844108a6 0x19bc34e86ab040a 0xd7c36786d10cce) (w 0x23c40b989bb13fa 0x138454288e905e2 0x26c405981df099e 0x31441687371042))))))) (q (q (q (q (q (q (w 0x31ec46e88ed096a 0xbac34886931046 0x304c00280d311ce 0xf7c1038724844f) (w 0xe7c1d088e1194a 0x324c220853f09a6 0x13a41e88479040a 0xbc4478822711b2)) (q (w 0x2cc47481df05d6 0x31446e88ed11ce 0x138426780d3150a 0x27f44168737096a) (w 0x1a4c41089b11046 0x34463d8691000a 0x77e1e984408167 0x23c2102cbfd05c9))) (q (q (w 0x221c10282078daa 0x143488c7b0a9e 0x22f2059c0d30166 0x1600280b301a6) (w 0x109a102c167170d 0x9345a942278952 0xbc614c874085d7 0xdf61d383d31a41)) (q (w 0x21e21d3c6db11b5 0xec63528a271456 0x1652202c1d30b7d 0x101e36287af0c1e) (w 0x340a213c015183d 0x178c616443582e2 0x99e133873c887f 0x23ca228c5db0fe9)))) (q (q (q (w 0x338222bc869066a 0x304c1b3449b9826 0x14fc29887a486cf 0x99e13582668957) (w 0xdfa135c30f0529 0x18544cc410f821e 0x248c5138918852b 0x23a46958866897f)) (q (w 0x299c21f891a89e7 0xfe01f81d68a8b 0x75e1d083d906f9 0x30aa1bec54f1141) (w 0x16562d08573804a 0x35922d4c35f1721 0x103a2ffc5830c5e 0x236a37fc3d900a2))) (q (q (w 0x1662382c8d90b52 0x18f4525471f8cde 0x1c9e2ed85988e4b 0x6cc0dd85ff1329) (w 0xf8e0dd83e28e7f 0x269a393c5830e4d 0x304c10d474f9826 0xd5e60983568437)) (q (w 0x29623a9cc131511 0x304c54b476b9826 0xc7e609831e8f1f 0x29ca190cc130641) (w 0x304c5b247cd9826 0xce660983388fab 0x2a3eccc1316ed 0x304c007400b9826))))) (q (q (q (q (w 0x466098010801f 0x22ea07acc1301e9 0x304c59c484d9826 0x21b66098c4890b7) (w 0x2eaa44ecc131805 0x304c57548bb9826 0x24f66098c3a9273 0xbca122cc130489)) (q (w 0x304c67542f39826 0x29666098c88934f 0x1db2539cc131729 0x304c6ac476d9826) (w 0x2a266098d4694ff 0x10ca549cc131525 0xa6440b44339826 0x236c1d688ea952f))) (q (q (w 0xd9460043ad910e 0x2a5e3508a96953b 0x1d02558c00b1029 0x89418e43498692) (w 0xc7638288f0844b 0x1c1600580111001 0x23aa575c3670d9d 0x340c4244b398c5e)) (q (w 0x2d9600887e696a7 0x20225b8c63b1495 0x2dde0058011001e 0x1102059c1dd0165) (w 0x2fbc06283ab1b5e 0x2e4e25a80d109a6 0x2e5648182cd1235 0x20fa5d5c66f0d95)))) (q (q (q (w 0x2ee65dc816902ca 0xb4c43481611091 0x584576854482c3 0xc4077815d172a) (w 0x1e9437384e907a2 0x2e4c06680c50756 0x9ec4d880d109a6 0x208c410871313fa)) (q (w 0x2cc25a8693105a 0x5862a4854d0b0e 0x140b086d51141 0x35ac018856482c3) (w 0x134c5c984e90756 0x1c4c4fe89b11506 0x1a4c41688231042 0x15240b082b50006))) (q (q (w 0x30020b0c4b50a9a 0x16246194545975a 0x9ec4d884d30756 0x1a4c411882113fa) (w 0x82c0e1427b896a 0xf7c37680ed0e5a 0x70e2bf83610b5a 0x82c1258d9d01d9)) (q (w 0x36bc40981c30c2a 0x1e8c51b80d1016a 0x2cc25a88231042 0x1a4c41089b10afe) (w 0xb3c47940b58556 0x2d45ca854501db 0x9ec21c843d0a3e 0xbaa05ac161000a)))))) (q (q (q (q (q (w 0x184c5cd8741056e 0xa643b382250d7a 0xf7c3d186e10dda 0x26a415a80030afe) (w 0x2c4c3d541c39376 0x21ac2fc8167089a 0xb6444589171222 0x27f40668a830b0e)) (q (w 0x145c25a86931046 0x13a41d584791866 0x20844fe89b109a6 0xad400186931046) (w 0x1425a8161016a 0x27f44d88b92816b 0x120b0c8231042 0x2e4c652422585b2))) (q (q (w 0x20844fe89b11506 0x12d468886931046 0x9ec11280ec84f7 0x2d42a98555000a) (w 0x2d40698206816b 0x34c16988d881db 0x2ce2175c005040f 0xd9428f86d10386)) (q (w 0x11e447888871866 0x34c06680c50756 0x28dc06884d309d2 0x20843b289fd1362) (w 0xc349882d1046 0x2d425a82eb056a 0x34c46d40ed81da 0x154c13d82068387)))) (q (q (q (w 0x2d40e180ed0aaa 0x1f0461b40b5800a 0x81e31b8b4481db 0x1b445ff86370641) (w 0x34c44383650516 0xbae002854f150a 0x2ac221cc61b0e9d 0x2e1a21ec011001e)) (q (w 0x239c0b984e1099e 0x1a441758a8501a6 0x67462e4225844a 0x2aea28fc5ed05d7) (w 0x1af22a2c5ed033a 0x183c5b982b30612 0x17b42cf859d0cee 0x134c1cf868d033e))) (q (q (w 0x208c3b289fd1376 0xb3c4798693105a 0x70c05988c11246 0x2d41128919096a) (w 0x8961b38b68816b 0xb6434981610759 0x15342a480d3000a 0x9ea0b0c0b50a9e)) (q (w 0xa74542427b8aa6 0x138416c84cf11ce 0x58406980050d22 0x34c16c84f282c3) (w 0x5843528005019a 0x443b94161816a 0x1a9466143ad8016 0x1f6205ac0b502c2))))) (q (q (q (q (w 0xdc45dd416198c6 0x163a2b2c33909e7 0xa8449745898afe 0x1b143218a4a8e5b) (w 0x34c44347678aee 0x1bbc01884e88ee7 0x2ac616780048f83 0x332a576c6db0169)) (q (w 0x1f0625a80c50f82 0x209c5d38da509d1 0x2ce661984410696 0x2d96005800f16c9) (w 0x17e43f3806d1311 0x4e409b85110de2 0x1b444de8579012a 0x2d9431a849f0912))) (q (q (w 0x154c45081671626 0xf4423c8b390a2e 0x133c06684e91102 0x260c34884b509c2) (w 0x332c0b088a0812b 0x1ca42cf80490cde 0x67c34685ed0a8a 0xe841e8898d12b2)) (q (w 0x6c04a84e90756 0x27f44d884d3073e 0x208c41087650e26 0x235c4858693105a) (w 0x12d427084cf0dae 0x2bb405a80b30d22 0xc443a040958006 0xda410d41378616)))) (q (q (q (w 0x1b5c371430b86e2 0x110204ac0b5012a 0x21921d0cc330f82 0x34c47347298632) (w 0x262636b80b48f83 0x26243718ab10129 0x262631b8338812b 0x22961b08ac51149)) (q (w 0xd4562cacb0d9d 0x58444b4acb993e 0x20fa576c62d0d4a 0x1bc0778b7382b6) (w 0x17e425484290092 0x9ec5768a2b10e2 0x308c27483d108f2 0x20b438980050d4a))) (q (q (w 0x33454188211362 0x208c4fe84d3073e 0x2d436d84b50d26 0x185c2ce406f812a) (w 0xec404a427b8bda 0x1be558806f019a 0x2ce2576c3d909d1 0x164259cc5550aa6)) (q (w 0x8143b94b938afe 0x138426783ab1672 0x2a1400d8691096a 0x34c4744b958f82) (w 0xc5ca8a2717ab 0x20844d8882d0eca 0x27f436d8ad109a6 0x2d403786931046))))))))) (q (q (q (q (q (q (q (q (w 0x1b1205ac095096a 0x187c5428b958ed6 0x1f8a5ebc36d06ce 0x2e425f0c3670ed6) (w 0x17e46554bd797ae 0xdb45f0887697d3 0x1bc5eb80b497c3 0x1dac3b3406f812a)) (q (w 0x3bc56e845a812b 0x157403740b581a2 0x2fae16c88f288b7 0x34ba5f7c4b51a5d) (w 0x146425a8c3308f2 0x2fd6037853f0006 0x34438989b10741 0x1464349882d1042))) (q (q (w 0xe862aa800300de 0x1bba5f5c00517d6 0x3bc06280d115ba 0xd406886e697ef) (w 0x2fdc0928ba7057e 0x20843b287131362 0x4965f78693105a 0x155422087a517d6)) (q (w 0x1bc28c853f0006 0x8144504beb97ea 0x22044c1869109c2 0x1a340cf8d7c97eb) (w 0x117c136898d06fe 0x327c14886611736 0x2b7402d834b109e 0x5c4077892310be)))) (q (q (q (w 0x2fbc25a814502e6 0x20b438987650efe 0x26c441189a913fa 0x2fd45c386931042) (w 0x11e43e880d1018a 0x242c4c1888117de 0x1a4427084cf17d6 0x14001806f0a32)) (q (w 0x3d44444005819a 0x2bb45654beb800a 0x34406286e71b5e 0x1f743eb87651362) (w 0x1a4c2ab882d1042 0x146425a8bef08f2 0xc5f586a500de 0xe822abc45b000a))) (q (q (w 0x27bc61188f30a82 0xec21d0c06f000a 0x330c427866108be 0x208c3b289fd1352) (w 0x12d43e88693105a 0x1a94358845b0a32 0xec62aa806f13de 0x15043d281250881)) (q (w 0x155c2aa83a10762 0x116c0378519000a 0x1b5c48b40058006 0xec636b886a8743) (w 0x30ca002cab10009 0x14fc2558441024a 0x11e403785190a6a 0x14cc05a412597de))))) (q (q (q (q (w 0x2fbc23c85190abe 0x26c441687130eca 0x83a05ac6931042 0x236c427866108be) (w 0x1f440b38173110e 0x146425a80cd150a 0x20b43b28bef08f2 0x1a4c41189a913fa)) (q (w 0x237409280b511ce 0x2d44738b8700de 0x1a4427084cf024a 0x2d600288dd00de) (w 0x22a092c6d711b5 0x2364037854f0a6a 0x3ba045c005016a 0x20b437787130096))) (q (q (w 0x1a4c22080d1018a 0x5c444388470aaa 0x2e1c46e814502ce 0x146434884e1099e) (w 0x219c29f808b11ce 0x1be002806f0a86 0x23c2045c9fd0fed 0x2d446c806f17ae)) (q (w 0xaac3e04005800a 0x9e4141821a80df 0x83e2fc81ff016b 0x116e0b381731115) (w 0x236a002c0d30009 0x17e4215453385a6 0x15063c088f08857 0x100620084850d95)))) (q (q (q (w 0x150e32186371729 0xce22abc6370ca9 0x3474360865704a6 0x94e344861d0946) (w 0x4a2afc6a51979 0x1f5e0058011001e 0x31ea558c079079d 0xce43614005800a)) (q (w 0x1952576c6891597 0xaba5cac4a90bf2 0x252188c311031e 0xa0c32740958e4a) (w 0xeb2392c5e50c5e 0x3c38243ad801e 0xd561aa821a8e0b 0xd520e2c2490389))) (q (q (w 0x384407435586b6 0x3443774bd781b6 0x15fc22f4beb818a 0x15da5f7c9a913fa) (w 0x1a1438f4bf5893e 0x1c7e64385ed0c2e 0x60c0cf8b8d130d 0xacc19d887c930f)) (q (w 0x1b5c4cd8689019a 0x26a43d18291130e 0xb64349891d1046 0x234c3018605096a) (w 0x34c00288ed0166 0x30dc4fc8b5c800b 0x180e066887e8167 0x21da302c39f0851)))))) (q (q (q (q (q (w 0x22c5414987819a 0x27e606688608117 0x16f255ac19d1569 0x29dc5cb4bf78c66) (w 0x34459c4b978436 0x1c244f386f71362 0x16c4e28ccb0e16 0x354a4e2c14f096a)) (q (w 0x29c453b4b3982e2 0x301e2a789a29807 0x194a609c4650aed 0x3b45414c1f8c72) (w 0x17b42cd40ed896a 0x189410d4c238c2e 0x30ce5f584409857 0xb061ef81c10581))) (q (q (w 0x221a3e3c7c709a5 0xcd446d4c3b93ee 0x14fc6194c4790ce 0x312e25a82c11893) (w 0x21744e280ff113d 0x133c4ab85111672 0x14301898109c2 0x1e3c33482b2938b)) (q (w 0x7e413c85a30b7a 0x17e43178b9503ee 0x3443098b9a83f3 0x1f0c3b289a90b1a) (w 0x312c1ee84e90f92 0x15fc29884b50582 0x81444f834b09a2 0x180c4e281f91326)))) (q (q (q (w 0xb6449084e1099e 0x1416e89811316 0x1a946d9860289a3 0x13442d1c9db133e) (w 0x13a2268c00505ba 0x56c0f34b299652 0x15840774c4b828a 0x292c12e89a68ac3)) (q (w 0x6841e44c4d9722 0x19bc505859b08c6 0x17c633f85f10d7e 0x228a620cc410fb1) (w 0x12d40454c5d8c3e 0xb3c484408b8afe 0x1c22633c2dd000a 0x1adc5e54c7b9b12))) (q (q (w 0x15fc04587f71797 0x30b44c9408b874a 0x13a461b81b307a2 0x1c241a589b11572) (w 0x16c0b380ef113e 0x17b442e857502b6 0x2714288898b1672 0x12d427084cf12ae)) (q (w 0x180c4c082b50006 0x184c35e47f7800a 0x213c5cd865d062e 0x33943e488330eca) (w 0xd2c15a80031346 0x18443e349c581a2 0x15542a984410756 0xd2c1608beb138a))))) (q (q (q (q (w 0x1344102857f113e 0x12d427084cf1316 0x7e44c982b50006 0x260416c89210c06) (w 0x9e45a241f9800a 0xdcc36742c18c6e 0xad415986730542 0x16721d5c6030f1e)) (q (w 0xeaa268c619076e 0x1a340cf82050582 0x133c30187f703f2 0xb64490898109c2) (w 0x28ac30141f9800a 0x7e42d143ab8d4a 0x24820fcc00518ce 0x168c00286d905b2))) (q (q (w 0x16320fcc00503f2 0x2f2c3e145a38d6e 0x7e616e81f88f8f 0xcc43fbc6370ea5) (w 0x153c61d49c58642 0x22c4f488e0968b 0x19a434b817d11d6 0x1436c88e711de)) (q (w 0x3b43e38c368117 0x23aa076c4b50afe 0x2a3c0768697985e 0x22c34d850b11c2) (w 0x239c00288ef11d2 0x1042045c8f10db2 0x340c245884700b6 0x1f143cd87c78aee)))) (q (q (q (w 0x211a547c4b5186e 0x5c40778b9b80b6 0x1c4c5478bcb828a 0x23ac4938c370f92) (w 0x142c47084b5150a 0x17dc045867f0d36 0xb7c46d86d911ce 0x7e400288ef11e2)) (q (w 0x236c2fb808b150e 0x140fc88ef05be 0x86c5498bf68117 0x1fe45e482ba951f) (w 0x30dc3e487c50eca 0x1b0c3e7876a9527 0x14477867d0d4a 0x22e0fc808b150a))) (q (q (w 0x292c1a1862b1525 0x92410841f99722 0x1b644cf4211857a 0xdae1b582ca8f9f) (w 0x195a549c14d10b9 0x142c5064bc98946 0x319e149884e9877 0x27464e88a5d109d)) (q (w 0x25e252ec6d912f5 0xf746904c898db2 0x59c61d4ca587be 0x24ce0e08932997b) (w 0x330e2a78d0b109d 0x9de14082770435 0x86a140c86f1345 0xd141a4486f8c3e))))))) (q (q (q (q (q (q (w 0x18f41b88ac8868b 0x321c3378c228693 0x18945014ccd8d0a 0x1dac05a807a8c4b) (w 0x2d42a84cd18652 0x17b430b8cd101ba 0x33465fb821a8aa3 0x269a670c76b0d85)) (q (w 0x318c6704ceb86e2 0x28dc25b4cef8d4a 0x347601281169a23 0x2d2a690c2ab1171) (w 0x17a44c24b4b892a 0x1cdc6884d2b8bc2 0x62c2c787f30fda 0x10ca688c2930afe))) (q (q (w 0x34be4f084338702 0x2a3269ac1ed11b5 0x35664238d4782ba 0x2a126b2c2d5117d) (w 0x32cc6b5c335065e 0xb6c16a88d89afb 0x367606688649b13 0x1dac19e86370935)) (q (w 0x188e31186be9b4b 0x1f626d5c5ef0301 0x2e441b883390c4a 0x35f40698d348c4b) (w 0x36b61e784289afb 0x1a9435f860718b5 0x23fc28588f89b67 0x36f606988ea9b6f)))) (q (q (q (w 0x19526dfc16d1109 0x2ccc45d4dc18c62 0x1f544f04b338716 0x1d3c564863d1b87) (w 0x2f12647c685191e 0xa466483c90666 0x185c2ed85990b36 0x1702664c5830d0a)) (q (w 0x181c3274dc5849e 0x181e122862f18b6 0xefe1df81a90b3d 0x16646e3c1a9048d) (w 0x262c2c186170b36 0x372620185c50bae 0xedc539849d0cad 0x166c2cc86a71176))) (q (q (w 0x23342ea897894e7 0x373631987d49b97 0x29ca551c6851545 0x1a1459d80dd0cde) (w 0x17143034a738c2e 0x1f5445d8a1c9b9f 0x292430b8b3b0646 0x22f250ec6a50b8a)) (q (w 0x23426e8c8e90baa 0xcbc6e34a1d943a 0x185c664859b0b32 0x183446786850b06) (w 0x91c2cc4cc98b8a 0x160c61186170342 0x1f7c55542478d0a 0x231c53988ce9557))))) (q (q (q (q (w 0x371e2f186069847 0x23ba6e9c2d911a9 0x375e6be8dd581a6 0x180a6ecc8a910b9) (w 0x376e267829d853a 0x2e5a539c5eb14e5 0x5941c5823104fa 0x26042a7889f06ca)) (q (w 0x280c27086031bb6 0x27bc6eb42318d12 0x7746e78a1c9bb7 0x1f2a6eec0050b9e) (w 0x377e008800b001e 0x308c6e785c71439 0x181c4754a1d8b8a 0x142e285c701a6))) (q (q (w 0x1a9459d8bd49847 0x1450e82d91846 0x28766b58ddb1bba 0xa2c1238dcd0c9d) (w 0x1ac45bf88eb13ae 0x173466480d30b8a 0x375c00285d90ba6 0x91e50e8403099e)) (q (w 0x101e1d289a9080d 0x122c2b185791301 0x3bc45b89a3028a 0x101c38587970f86) (w 0x138426784030a22 0x37244c9440780be 0x91a2b1c6890ba2 0x8c437a424785b2)))) (q (q (q (w 0x101c4c58c8f1326 0x133c6ea832f0ac6 0x375416689091ba6 0x3322118ca1d1afa) (w 0x142ec85d3048e 0x133c50e84030462 0x1a9c31887aa8463 0x8b45e28b3b0c9e)) (q (w 0x166c6bd85990466 0x246c34286170b06 0x7742ea85cf1232 0x8c40e1422d8b8a) (w 0x8ce30f87248387 0x195a123c49d1b81 0x91c3d584a30c3a 0x2d0c35386a9016a))) (q (q (w 0x171c46089111236 0x142e285d50ba6 0x101e6be82311242 0x1eac319849d0c99) (w 0x2cec06e86a70436 0x10546e240dd8c2e 0xce4319864d0c9e 0x2f6c2cc83b701ba)) (q (w 0x173c488891b0b06 0x185c34485c50bb2 0x30a420e820e81bb 0x9e4488864f0cae) (w 0x246c19c83270b9a 0x166c33785831676 0x374460819f04f6 0x171420389190c2e)))))) (q (q (q (q (q (w 0x35f41188921000a 0x255a06ec1c30d12 0x19520e1c5e10bc6 0x8bc327420f84fe) (w 0x9fc58742318c3e 0x199c080852884f7 0x125c2b6427f8cd6 0x10762e58588880f)) (q (w 0x32cc1708da51509 0xba22b1c0dd06ea 0x126a2c4c0dd06ea 0x158c2c446f58c82) (w 0x1626286869a8ac7 0x363237ac61f0de9 0x1c96245860f07a2 0x5fa50ec99d0435))) (q (q (w 0x19bc505859b178a 0x17a430b867d1676 0x2f162ed8c9a961f 0x1b0c36286a91855) (w 0x73c1b54bdb8ed6 0x6160c282ae86d7 0xc1c05e85250999 0x134205ec2a50f76)) (q (w 0x19fc68243078bd6 0x14962e58a5a89a3 0x340a2cbc68d0b2d 0x19fc6d547bb82d6) (w 0xefe34683be94b7 0x188a611c5e31a01 0xe4c5c546238d0a 0x2e2e25d8c928727)))) (q (q (q (w 0x35da37dc38f0df5 0xe4464f4c298b9e 0x2e5e3c78b969857 0x75a5edc68517b5) (w 0xa7c39641d78722 0xe461c88ca48e5b 0x34420ccc3650331 0x62c25b4c8f8b96)) (q (w 0x31161c98c44896f 0x2fe20fdc59703f5 0xe943de45978b92 0x271619a89c48f7b) (w 0x9541288a651859 0x316c2868cb30672 0x19f42f0869b0c5e 0x18f419c89e094cb))) (q (q (w 0x2fe62ee85830b6e 0x3162649c62b1495 0xda44264c9b8a16 0x146628c87d086d3) (w 0x1b0c36286a910dd 0x18e432a47d18ed6 0x195a652c49d193f 0x12da2f8c5f104f2)) (q (w 0x16c2659ca370e6a 0x262424d4cc9987e 0x316a4c4c68913c2 0xd26352834906d2) (w 0x2b0a09ec0fd0279 0x2ca1b4cb230cc2 0x1ef448140b38376 0x33c451888f918ae))))) (q (q (q (q (w 0x1384286869b05a2 0x315e34486a5099e 0x1c12682c0490851 0x2c341298a5301b2) (w 0x1a9462b85f505a2 0x3c3ec888e98af 0x18d431b800b0022 0x1332688c54f1496)) (q (w 0xacc33d81ad0012 0xd0c68882810522 0xcec52989071722 0x1a2435284cf09c2) (w 0x117c20342818c5a 0x172c5a387b70a56 0x21e443d8beb0afe 0x3345ec8d4710fa))) (q (q (w 0x1f7c15a800302be 0x1c4c4fe89a90ff2 0x1f243e187c51362 0x27e4661854f138e) (w 0x2994305828101ea 0x12d426784e10806 0x21ea203c0dd18ae 0x33443888790166)) (q (w 0x101c2868cf11466 0x12d426784e118ae 0x18dc1fb40b38d12 0x1a6c426859d0a1a) (w 0x2cec2f483270562 0x1a2435284cf0c2e 0x158c27080b307ef 0x1a940b088908167)))) (q (q (q (w 0x299430544078c5a 0x22fc26784e10502 0xb44066886507ee 0x2ce059856309c2) (w 0xdd4140c58b05cd 0x2ce059856301ba 0x316c1fbc2550bfd 0x241c06c897e8a57)) (q (w 0x158c059898714a6 0x177431d85b68167 0x8dc3d345b78b06 0x294c36287af0d52) (w 0x15da2eeca2b0676 0x17445a647a782ce 0x324c4cc47b78376 0x6ec56287610ff2))) (q (q (w 0x1a94066887910f6 0x36741688b0d183a 0x2fe2532c6a51456 0x3346da4ac58cfa) (w 0x27e41a587b7158a 0x36745868aa70c4a 0x37433e84b50d62 0x299452d86a51456)) (q (w 0x1896059856305a2 0x2ca3dbc2f706e5 0x189430185630bba 0x1dd4087812c8167) (w 0x5243b186f70e36 0x34c2c988ee821f 0x2ce05986250c06 0x526542867d19dd)))))))) (q (q (q (q (q (q (w 0x3dc03080a10a35 0x1b9c37087150dfa 0x209c459812d005e 0x1f7c3b2871d1996) (w 0x339414c87c90e12 0x2b441a58cc309ce 0x4340ee84b505ae 0x153c06e815f150a)) (q (w 0x1dcc06280d10f82 0x34c05988dd0292 0x14344f8402f8806 0x22c2e2802f00c3) (w 0x133c27080d311da 0x28666f802f8166 0x312c423871319b5 0x195427484af0f92))) (q (q (w 0x9e438b863307a2 0x2f542e488eb0fa2 0x171406e8a85096a 0xbc05988ed0116) (w 0x34c05088e10cfa 0x1ac44eb85f0805f 0x2a145ed8587099e 0x22c2e280a1005e)) (q (w 0xbe05980d311da 0xba050c0cd10f5 0x3754017c0b305ba 0x2cc01783aa8167) (w 0x2ce41788c6805f 0x292446785c711a1 0x23342e7897a8293 0x316c51381488757)))) (q (q (q (w 0xb9c002862d06ce 0x1a4406e837505d2 0x174c46740dd805e 0x1b02059c82f0166) (w 0x187c11885bd0cd2 0x316c31783670586 0x118c1e441498d4a 0x115437d4231882a)) (q (w 0x316c11983668a1b 0x2d410b8a8e8467 0x23a42e388ea8a37 0x164e503897a8ac7) (w 0x1460e80d30ac5 0x7d449545f1805e 0x185c3428bc50bfe 0x17c651385f083eb))) (q (q (w 0x21e21a4c3491111 0x2ecc10d46258b8e 0x254237dc6890672 0x261237ec5d30b8e) (w 0x1f0637e894f0b9a 0x36d24ebc011111d 0x3343588a330c4a 0x17c40178005183a)) (q (w 0xbc0cf8ccc805f 0x1b0a017c0dd0be2 0x23a206ec66f0cd2 0x25322f8c8bd0bae) (w 0xb5447d462593e6 0x1a9446f89cc93f3 0x9f41c548df8d0e 0x2982503c3350fa2))))) (q (q (q (q (w 0x24c0a04a338a0a 0x160c2ef89e294cb 0x2a9e128821a8bbf 0x19c43538a01106d) (w 0x160c0d08ade9403 0x28863438a20958b 0x21aa5a6c68719c1 0x9bc0f9445b88b6)) (q (w 0x3c00883969767 0x13725eac3c70782 0x22740088bdb8736 0x26aa44ec00f0016) (w 0x30aa5fcc04f07b2 0x115420740318062 0x315e0ad8cda9897 0xc2661cda5145d))) (q (q (w 0xc627384e90a9a 0x2aa666c4bd09cd 0x363c4c5408f811e 0x2c146c74ce191aa) (w 0x1afc4bc860f0316 0x2e1440e4b05990e 0x2bfc40e4b858d0e 0x2bfe1498d8e903b)) (q (w 0x16ba6b5c4c309b1 0x23d42044d7b946e 0x1a1c30b83bb0bd6 0x23d60dd87888813) (w 0x34c46bec0cb10fd 0x139c25989be9b1b 0x213c3b187ef1b57 0x21fa6dac2930a9e)))) (q (q (q (w 0x36d444f80cb19de 0x36946be4cef8d0e 0x1a1c677890913c2 0x1a944d34cef9242) (w 0x36346774db58d0e 0x24241b68db499df 0x183c15688b09b1b 0xc2459d8a0310f2)) (q (w 0x63c63b4a038d4a 0x33941578da9069a 0x20843b286f9146e 0x171c2bf8693105a) (w 0x33c0618a2710f2 0x21f4430854f1406 0xc14986870196 0x21ea43ec2b51a62))) (q (q (w 0x34c443e8db58196 0x165c237861490fb 0x17e44e088710fae 0x60c37681ff1022) (w 0xabc06780c30092 0x28243438a0301de 0x1be438982b50006 0x28dc6d489b10d8e)) (q (w 0x6cc2bf89cb1042 0x1a4c4168765057a 0xa2c51388790b8e 0x2792501c2931a62) (w 0x20fc3ea89e58122 0x280c0a2815d0716 0x20b43b282bd0366 0x289c43c85c70d26)))))) (q (q (q (q (q (w 0xd9469882930516 0x173c0dd8d4e907f 0x20fc4324a038526 0x34c4065887b1406) (w 0x26c46d5483f90fa 0x244243ec6931042 0x171c2e689190812 0x2e42204c54f10fa)) (q (w 0x353e279887d934e 0x20fc48d84091116 0x21a241fc6a50d0e 0x1a1c6974dab8196) (w 0x183c0c588b09b83 0x246c204888a9b8b 0x37044798bfd1b82 0x33bc36d8c1d107e))) (q (q (w 0x20fe19a8d7c8813 0x1b0a5fec2ab05c9 0x197c2724cef89be 0x278427987d489cb) (w 0x2cc43494dc98d0e 0x363c3c289189663 0x144c27389c70966 0x20b441086f91362)) (q (w 0x1384460822d0d26 0x222c2a782ab0ab6 0x1734598422d8612 0x358a259c91b07ae) (w 0xd0c48c88f30ba6 0x12cc62d81f50466 0x1eac20d8c9683eb 0x9e431b8ca50caa)))) (q (q (q (w 0x17e4065886b0fa2 0x1a1c11681f51222 0x1b0c445854f1412 0x1b6c6a786a50d0e) (w 0x370435284090d0e 0xa4c537884e83eb 0x1c5c3ab8ce0845b 0xdcc1e8875f0a56)) (q (w 0xad4149822d1396 0x316c1a1889f1242 0x288462d82f71b1a 0x27c13942338d4a) (w 0x332c18887451166 0x1d54372871b06fe 0xf7c3b187750e12 0x8b44e58c8f19ca))) (q (q (w 0x262c30782930696 0x289c4e68909047e 0x33c43f8da50fa2 0x8cc4c980cb0186) (w 0x248451089410d0e 0x54c361889f0d4a 0x2484343889f0a9e 0x1a1c43e409f8d4a)) (q (w 0x13cc119c6a502a7 0x37040fa809f0813 0x7d620d8654813f 0x12ce19c86371591) (w 0x20843b289b119c5 0xd0c38bc693105a 0x222c2a785c70966 0x12ce35884bf11b6))))) (q (q (q (q (w 0x15b225fc5d50e2d 0x1c743ef812d0222 0x122c27587c91362 0x1794544865507a2) (w 0x94448c84bf1182 0x246c62d852b0686 0xc9c19c86370966 0x21ac0a5854f0c5a)) (q (w 0x27b444588db03f6 0x2624479411191b6 0x370446d862d0222 0x1a4a088c6db013e) (w 0x372408844b39a5a 0x14ac07a88da8a57 0x44604f86db0222 0x23d43848bd916b5))) (q (q (w 0x1b7446a8993107a 0x1ac41ba82d91b66 0x7ec43f89410d0e 0x2552295c58b1212) (w 0x11f401980890e02 0x4b409884eb01e6 0xdfc38d87ef04de 0x23d441387750ec6)) (q (w 0x369a019c34b0376 0x255a044c6f71362 0x3bc00f805f095a 0xdfc137885d02f2) (w 0x264c62d825104b6 0xc2419c823f0066 0x52c2a789970ab6 0x18b450481fb10fe)))) (q (q (q (w 0x22438487750696 0x162c484892111aa 0x7e4778a3d113e 0x136428985f903e9) (w 0x16c4ab403389ba 0x26f4019413190ba 0x2d4343817989c2 0x156c00f8637064e)) (q (w 0x14ac51e88ef0672 0x21fc44f814b0a9e 0x44404f88ef03f6 0x44407a88ee803f) (w 0x19ea00fc01f013e 0x31743a7409f8986 0x353443e41118866 0x1a1c35282e11b4a))) (q (w 0x35343db8b908297 0x9460048c6e83eb 0x7d60fa8329125d 0x1a1c361814b05ae) (w 0x52e6e0801f0d4a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,56826646987983072070380302455825514500),(1,1491011),(2,66527433515093),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(15,1139547059461562455),(23,16979255381),(24,6936836653536546731024375380779012),(25,5030641768384136903015959205642409),(31,1035923583082487951),(48,76473745614132275872170184),(55,123151745458229),(61,1062977069301235887),(65,1121515068766961860),(68,15237447501881062907935),(69,6235476935654773530676),(70,1026920227353051177),(71,53199193144125146398785671),(74,1139537714418548893),(76,113260906021007),(79,9224471039423366734002),(80,126454307012693),(82,6004316231099598000573751083728900),(89,1026930677478531177),(90,12483698857),(93,1134999473195065384),(94,5071206583964293841118646878298295),(95,968373436358566035),(107,14647097636781151109126),(108,2072783),(110,16980402364),(118,309516445693139239664316129348),(122,16980025503),(127,123709554942109),(129,9150634525732254580777),(131,62871706577752443885592712),(135,93997450755691339590131741),(136,139104932602047),(146,864790092891234356),(149,3088743),(151,127557242003632),(152,1117002668415320073),(155,14905446628856040955950),(158,8080529676185585819798),(164,139103792062647),(165,9335011866984313528407),(169,139104999874734),(176,16778625183),(188,614092012742204211241701154903),(189,16712114407),(190,16711999714),(191,954875284611965093),(192,1121530463204942025),(194,11363464594523139973161),(202,10773132750418941878276),(203,51177306242105847302383458256748167174),(204,12953313437),(216,4706083583113257583045430704406660),(225,128108607766600),(226,10847144917140509089798),(227,869299194304921745),(235,262470492369558262365773406226),(239,1010191111911895880212456988738),(241,28412044404934395033804826),(242,127008761372873),(243,1013408882942705680),(244,136905573966025),(246,1139547607808778304),(250,9334917296341552365726),(252,76468395477311222765396023),(253,139102516584605),(256,869283249305419806),(257,136904768659657),(258,9150598488138068517021),(259,1031448023216292015),(260,138005085593796),(262,25300303880),(263,1071984268623077521),(264,6287809439765484010379097906970654),(267,8781695134059420057773),(269,12483674284),(272,126035128849273411609174061),(274,1499308),(275,8560302678878136615108),(277,2150190453584401461496005454520324),(278,28412966809700322802835487),(280,954878033323925636),(281,16980287662),(289,1576312652513779742),(290,15503728817),(291,1044962121036144816),(296,1067478469435760787),(297,9335178528760983527605),(304,71937838568131166416920721),(307,14610298719827592028177),(308,89464348029149190027550728),(309,1387177408666705956),(315,102266461036689),(317,7674633752569565028488),(319,134704872775837),(320,1139547058052964520),(322,7637744768021773295756),(330,906280311418238056168472035369),(331,8486475169637500305608),(334,74961702814827059572834389),(339,1099002567986733203),(348,1139538264174731440),(352,1031448023216283817),(373,9003056068993060544681),(374,869298093987987519),(375,32038895686787773401235486),(376,14905446623357811671084),(377,8043748802220925706372),(385,1639378441399271468),(387,125907840344228),(389,12819202207),(392,11363649248705133297709),(398,810716106943021108),(399,106115557138606),(400,106115557081245),(412,139100905971886),(416,9298023808193998979227),(418,14905446628856175190060),(420,9335092932878660976670),(424,1013428677374386333),(426,106115691372716),(427,106115691282591),(432,13208364209916567396422),(435,12819292332),(436,31435871731117794966036518),(437,8523220018653901873302),(444,84930876043463644256976904),(446,9297870650066969813079),(454,80273342496835),(456,262474421489161483201370275844),(457,32039670540121858879045636),(459,108311694327940),(460,109411205955716),(461,116008275722372),(462,124804368744580),(464,1008911878036856928),(465,107599010100150317097787465),(467,864790092622602292),(469,8486511172590022500448),(470,981897982156013608),(471,11953868503918762827780),(472,864776898751701020),(473,11953940565911115702276),(474,118761551667401),(479,8560320698774204096645),(484,954875284611965060),(485,1026932878649892996),(486,1026937276696404100),(487,1026937276964839556),(496,66527433064456),(497,807160482324201356930176049158),(498,12027736550504854511622),(503,118761685926023),(506,968389382498336903),(507,127008962502831),(509,963883583378350214),(510,1035941177416278150),(511,1035945575462789254),(512,1126026365042745478),(514,8560329705973257527431),(515,1139520669034807326),(516,16980287647),(518,7563957791726800871560),(526,13134568225872583925796),(531,1333122667058085893),(533,7969898772232433639560),(537,16980123837),(538,15100780689),(539,1071986467646464175),(540,130307497402559),(541,1098981675722252452),(542,981897982156111924),(543,127007083511974),(544,15053020595190753755202),(546,112709740839044),(547,127007351972033),(548,113809252466820),(550,1135034664748851407),(551,120406322233476),(552,15504023750),(555,9334903781686459678748),(556,15385052987366054699085),(557,8301899612812734611484),(559,881516070503235683983752314957),(560,130567973429475023482552332),(570,13208337187768711651407),(571,28253823080),(584,2398324448454615752712),(589,139104194322604),(597,119688268305299409180672066),(601,4464607518978239553574),(603,7261835529744121302002566739337220),(607,36573732709031619754123305),(614,981902380739747986),(616,136904701681880),(619,14497259716),(623,138005085618389),(626,1540285504695230534),(630,139103322169557),(633,1433759),(646,30226134187202777844858884),(652,2515281263158860604190494181310492),(653,589329584920792354773838282921),(655,1099004218327802025),(656,954869236693827668),(657,4464580466589988864008),(658,13134545706772720951337),(663,127008023158985),(665,824257699197222964),(669,1135017063770292289),(672,1135013217291386932),(673,139104261644445),(674,125907236135081),(675,134154848739524),(677,1135023660840157249),(680,1139536613699035293),(683,127557308907695),(684,12101532540045925842961),(687,16980541645),(688,3837283095438514454536),(689,8486529193585601749044),(690,139100905971871),(692,64987511292581822613078151),(697,98967322140813),(704,16980312277),(706,75264155684704446714396840),(708,75264635327076909601947848),(709,16980041909),(713,8486529217774857560160),(714,604186074244249544311061151885),(715,13208364209366677250121),(718,1062977070777794724),(721,107599010100150317097918532),(724,16980123831),(727,886396201694690895436865437737),(729,544992732268199953),(730,1076488417469587590),(731,136904701681871),(732,136904768676053),(750,9335079445719279796381),(751,1040457422299799716),(755,127557309161648),(760,8412526037910505988148),(767,15504023718),(769,136349911810133),(770,8560226109437932273733),(771,139103792062657),(772,8523413684433733386406),(773,15436906723),(774,1035937876733272169),(778,201218077605934),(785,139105000005837),(786,9187523500932317577288),(788,1135037413527748780),(790,16980025517),(818,1532059),(843,136901278089268),(847,257519336601526065335468851208),(849,10920940922624901677063),(866,16980476092),(867,108211478896886720403791879),(868,1540284404713701407),(880,1751936540138848260),(881,138550545711189),(882,1769950938648330244),(883,1787965337157812228),(884,10957658747848140128288),(885,1751958533056086060),(886,1823994134176776196),(887,1842008532686258180),(888,945855437886111891),(889,126034501659974905484714052),(890,139104127623351),(891,3383607),(892,3547445),(893,139100369043628),(894,1035937873579024485),(895,99135754523020228232028167),(897,3481873),(898,981897982156128310),(899,4464575992129231691817),(902,99135754586070623149162501),(904,3514649),(905,3547417),(908,15973490847),(909,3514655),(910,3547423),(911,139103590449321),(913,3252517),(914,586846752337617685906125824068),(915,1099008066954502340),(916,6198808639032118452264),(918,1139516270989172894),(921,1139514621720789020),(922,3481897),(923,3547433),(924,1769972931565568044),(925,15973408927),(926,1783483730447679532),(927,9298190405637694103591),(928,1819512527466643500),(929,8560194582591139094664),(931,31133566403654604560826376),(932,18858582120),(934,3350833),(935,12953575596),(936,14499618272979467206722),(937,9298230997419579277484),(939,3416373),(941,188022327394323),(942,62870636653085369849487502),(946,3547447),(947,139103321948320),(948,139102651064521),(949,139100905914525),(950,9298203975272059240620),(951,564565040962561218607280554141),(953,98966650396702),(959,3547457),(960,1135013221117165622),(961,1062977069368320145),(962,125908377288905),(963,3252549),(964,1860038328989442086),(966,869298644079050780),(967,103915996954781),(968,3252551),(972,3449161),(973,3481929),(974,3514697),(976,15680200859556904206344),(977,1878068121400131634),(978,14610298737421724516418),(979,123709018071197),(980,12101532530700077023273),(981,981897982156210240),(982,1031443076219478163),(983,139100838863012),(986,1026900988382969956),(989,15100797073),(990,31133566511758590756855849),(992,1035953272043544681),(995,812156674490111282880224739380),(997,900800198816596040),(998,9298230997419579539660),(999,1135043453593067585),(1000,139104596902045),(1001,954843394345042004),(1002,139101174472878),(1003,981897982155915292),(1004,11678351519),(1005,864771401797632064),(1008,15348127970173423058976),(1009,16980082861),(1010,3514721),(1011,1134987379439861884),(1013,963850593599782998),(1015,3514711),(1016,1540287703248609299),(1018,127558852845766),(1019,9298203973619302129836),(1020,3481959),(1024,819735405523927094),(1026,11953868506667541897220),(1028,1035908187637710950),(1031,1008886589873487968),(1034,810728206269186100),(1035,1860053722890649650),(1036,657604719426961424),(1037,107598382910851808959569961),(1038,1032507282617047744532183425065),(1039,139101979811997),(1042,139101174407332),(1043,1396151622304055327),(1047,1026930674324283433),(1048,14027448510),(1050,3121473),(1051,1117012568181407864),(1052,10957852425724613115940),(1055,9335169500120177639477),(1057,1013427027637182621),(1062,1139548157161939118),(1063,1396151622304153631),(1069,1581228),(1073,1013427028107010208),(1078,103915996831901),(1079,139104127238318),(1089,123709353959584),(1094,120411020517526),(1095,711649014467035166),(1102,73752887693691821793837256),(1105,139104932954300),(1106,906280312082334367367880622150),(1107,13208413752811003355174),(1108,106115489849489),(1109,1031448024021876937),(1110,1013422626637562001),(1111,33551602609416438540681262),(1112,544994935452770340),(1114,123709488226505),(1115,12101519022650443767849),(1116,1139547610291798184),(1117,12953534641),(1122,1071984270032773325),(1135,16980287661),(1146,15237474527328594223145),(1147,8302007721203017785480),(1155,139101979713693),(1159,484579372508127609298420768501293839138852),(1167,127555160891473),(1171,8486403092793753395252),(1173,129757875667113),(1175,1139516271324741790),(1177,17614360195764928077432756408097587204),(1179,122407650373614628820762655),(1180,1071984268622946449),(1181,8412616117600708796470),(1182,139101174489269),(1183,14698561690),(1185,1116972980930379896),(1187,8412670170691841892436),(1194,14905446628855839596585),(1202,981901280825409620),(1209,7674633752569565028492),(1215,1008926177124515936),(1219,123155772080213),(1224,19931594760),(1228,13208364209366676987945),(1230,1044962122311065775),(1232,12618036868861838114889),(1233,188022797295701),(1234,70126147096801536703266948),(1235,1139548161054335150),(1236,3416421),(1237,423386198426517512),(1238,436896997308620808),(1239,108313439240333),(1240,3383639),(1241,70126220906302428560302276),(1242,180875971715142),(1243,108210298305266001851637798),(1244,2547993),(1245,3416445),(1246,1949907),(1247,139102718173394),(1248,139102919524565),(1249,154487692648533),(1250,8560316177031829520541),(1252,139104060375253),(1253,170428463505461),(1254,16980476117),(1255,6936696435076882391180),(1256,26297272838398426908868639),(1257,1013428127551529110),(1258,126456656355462),(1259,65894058146376852752597022),(1260,1067469668241670228),(1261,134702322122872),(1262,8006697641899207491636),(1263,8006751685094735937600),(1264,16980541628),(1265,8560320698775009566884),(1266,7010555477762455625873),(1267,15385147564608570695757),(1268,15101264073),(1269,89464348038150891455676424),(1270,16980082869),(1271,16980123829),(1272,139104932921560),(1273,136904768757973),(1274,1013428127148458119),(1275,16778797215),(1276,1121512868400496694),(1277,16779108542),(1278,3416405),(1279,105563585945664),(1280,626473529124141192270933729400),(1281,544992183452082217),(1282,1121530463204942039),(1283,9335151485721735594141),(1284,16980287693),(1285,9187541525778134745284),(1286,123709555286176),(1287,136905640345652),(1288,16980418748),(1289,139104663568468),(1290,139104663273524),(1291,262470492037476332793191841836),(1292,76473782561670217097289904),(1293,968384434159108228),(1294,8560329705972452221100),(1295,139104999710901),(1297,3088693),(1298,134154915864789),(1299,2072805),(1300,15101264079),(1301,139104999612573),(1302,574473094970082794893887996036),(1303,16980222140),(1304,1121524412534521910),(1305,1013427027636912273),(1306,16980082797),(1307,3383655),(1308,2941285),(1309,139102919475354),(1310,16980287676),(1311,16980476083),(1312,137453651599507),(1313,120411020517511),(1314,1139538263033618601),(1315,9003029041897000100018),(1316,1035953266741813289),(1317,2072814),(1318,127008023060648),(1319,16779165759),(1320,1387141674270367780),(1321,139102919237789),(1322,1126020317795573917),(1323,1396149973036736550),(1324,815248850004713617),(1325,136904567431369),(1326,1035951067986968641),(1327,9335151503865624019122),(1328,1013428676904353937),(1329,107598124629397786098835497),(1330,7637807818416556523665),(1331,8412616123095850721344),(1332,864791192402665526),(1333,9003056068993060806852),(1334,136905640607796),(1336,130857454665901),(1337,1139536613296578748),(1338,954868682508214356),(1339,16845750444),(1340,3468379744108645072934),(1341,3468379737511575330854),(1342,1071984268556165296),(1343,137454926880940),(1344,130857454665777),(1345,12544240884268099321929),(1346,12080873557),(1347,16711999717),(1349,12101519016052702871593),(1350,153934379614225),(1351,8560329705972452130985),(1352,16711868629),(1353,1116971880478416927),(1354,12101532526851584983081),(1355,15237573608719084118071),(1356,7084401004151520624668),(1357,9224471041622993944754),(1358,15503728799),(1359,120410617405597),(1360,1949915),(1361,1139538264443338916),(1362,2924873),(1363,105015844151468),(1364,9150490359409638965264),(1365,15201058422391413899296),(1366,71333560125763489279221905),(1367,846764701413154949),(1368,68916594024816563794845828),(1369,92368641007625),(1370,9335097462319832473769),(1371,105563586043937),(1372,279253416017133576),(1373,1044961020786090148),(1374,1121531005711491109),(1375,3837138962656239288328),(1376,154487222845510),(1377,3210102802481504731174),(1378,8560329707623531487365),(1379,963849490866184201),(1380,16980492478),(1381,1139548161054253230),(1382,1121513960731312182),(1383,864776896066879541),(1384,100067638419510),(1385,109961632350261),(1386,117658213859381),(1387,170427993727014),(1388,12101951365465422479368),(1389,812162418105464728020863991816),(1390,12618969110134265028615),(1391,8560320698775009263749),(1392,153936527171616),(1393,137454926880927),(1394,89464237222577360865640456),(1395,22079078408),(1396,10920927395334150496294),(1397,16778715308),(1398,139104999612590),(1399,138548935098421),(1400,9003056068993060806857),(1401,2941225),(1402,123709488275606),(1403,1099002567986733211),(1404,15973441695),(1405,170979897262150),(1406,123159530176565),(1407,11363649245956488470569),(1408,267426484283635801780595769380),(1409,1098997070764351684),(1410,484613270905322764729207151215306231685161),(1411,130857454641328),(1412,10920940906132697063462),(1413,15237506058024617959494),(1414,100066027806774),(1415,9335174023512558469308),(1416,846771848440160401),(1417,15101173920),(1418,120411020517574),(1419,972895730301067411),(1420,9150553435095270719608),(1421,16778797239),(1422,109960826789897),(1423,116560313417780),(1424,869299743658180662),(1425,31435871780660140451610662),(1426,267426484283635815526437519368),(1427,16778715295),(1428,31435281412784490321313800),(1429,8781695141208258961583),(1430,1121524414547656776),(1431,1071983720074371111),(1433,619028357324096065914090545309),(1434,1035937873579024425),(1435,819750800968704151),(1436,123709554925713),(1437,139105000005820),(1438,1035945576267300947),(1439,869299194304913553),(1440,1071983718196297894),(1441,2048231),(1442,75564984979828040922751028),(1443,13208332683068297371689),(1444,127008962560166),(1445,99135754568056224505733137),(1446,1139548158973821085),(1447,62871559003799854343397511),(1448,16778772591),(1449,1013409982454349840),(1450,9003029036947452944562),(1451,8301827554674377588872),(1452,846767450393649285),(1453,222655534047238),(1454,13208332683068834390054),(1455,139100838797477),(1456,8781587041620981964945),(1457,130854635815084),(1458,1135026966690889852),(1459,1071984270167023814),(1460,1556652),(1461,9298194926832661831741),(1462,9298059818841827450941),(1463,2048063),(1464,16980435151),(1465,702640711069343772),(1466,9261364533069014925476),(1467,1035947774888738918),(1468,9298185943824139460677),(1469,116561118724160),(1470,7379517371482253041727),(1471,8412616116501197168692),(1472,9298185943824139755625),(1473,1040457420756091049),(1474,8458391266765672964624954918608937),(1475,1117016417009041568),(1476,138551350992993),(1477,188022595969055),(1478,1603340298196131876),(1479,2150190453584585897409895756611588),(1480,2072766),(1481,13134550211474074664996),(1482,1071980419862626473),(1483,815247201609703581),(1484,2048111),(1485,810727102663262217),(1486,1950115267191676969),(1487,1139531116677685405),(1488,9150454357554480742416),(1489,7121262956098378498064),(1490,981902380337037398),(1491,170428463505427),(1492,1116998822607650870),(1493,1949923),(1494,106115690315806),(1495,12618969110135272095799),(1496,860217767947927560),(1497,89464347867006408698503176),(1498,16980123807),(1499,170428262178854),(1500,725166955476254736),(1501,1556655),(1502,108202698242201285109932073),(1503,108202698242202934377373737),(1504,130857454854334),(1505,972895731106570441),(1506,1099008066954502308),(1507,544992734415757344),(1508,1062977069167222960),(1509,84633109218593665677074484),(1510,12102005421855090458632),(1511,62871559003799854209179781),(1512,1013416031648350367),(1513,53199119357155448965939336),(1514,1031444175731146949),(1515,8264965591174996852832),(1516,153934379614215),(1517,9002970482452829618308),(1518,118211795796118),(1519,1139529467276443844),(1520,9335061412629206269980),(1521,14647975849154721423392),(1522,1135044558003863582),(1523,99135754568059523376398344),(1524,1062973220607885481),(1525,224855832674310),(1526,8560320698224448217257),(1527,126034354081518715711144013),(1528,1117012568382709880),(1529,15503646879),(1530,15101190304),(1531,1044962122311000230),(1532,423386198627844103),(1533,127558852673712),(1534,136351657033781),(1535,869298093987979421),(1536,1892542),(1537,1130534363924660398),(1538,1026940575633997924),(1539,1540284404713824287),(1540,134702322122836),(1541,108202698242201286787850313),(1542,32038895664264827462058000),(1543,8523251546600273993878),(1544,262472305868950137102397882384),(1545,130307229065376),(1546,1639378441399271473),(1547,3099395317541934088198),(1548,13134568226422474448964),(1549,118211795820694),(1550,2072807),(1551,1062963875161702575),(1552,544992733677674546),(1553,127008761307337),(1554,65893578449967793822720146),(1555,10920940921525859852293),(1556,89464975227449398050234376),(1557,30830486416546749686530052),(1558,127558852591782),(1559,2040039),(1560,170427993694255),(1561,32039855016569795229794310),(1562,154485075099686),(1563,1540287703248683081),(1564,120410953269398),(1565,136904298799264),(1566,13208337187768912715823),(1567,2941239),(1568,1409183),(1569,3088741),(1570,3791296842547965798876687812898302277837701124),(1571,9334903780586948034588),(1572,309517049787064624808829927430),(1573,99135754496000829826842632),(1574,16980590836),(1575,224307821789230),(1576,15503704239),(1577,9297978721614351212598),(1578,586853704731496090487578239174),(1579,153936527368209),(1580,136905573990601),(1581,16980435134),(1583,170427993604115),(1584,16778772655),(1585,16778649759),(1586,73752887662152878828880013),(1587,1396151622304178207),(1588,117658213859413),(1589,107599010100150317097787460),(1590,824256599485046934),(1591,1067478469435760772),(1592,906280311455140562511805857838),(1593,36573732709031619284246566),(1594,1396172513025081351),(1595,421967749342159459622661963987299036446724),(1596,215511728767022),(1597,1265568125979082825),(1598,7221260807318735326679160785797124),(1599,13208724497886757011494),(1600,1076486768202145926),(1601,10920940892388331913233),(1602,125908578640073),(1603,16980590821),(1604,1026943868732211265),(1605,73752887671172174255292548),(1606,1044961021591658672),(1607,32644797613767974375989252),(1608,1139534415213011140),(1609,2072687),(1610,62870636653085369849487496),(1611,134155117174980),(1612,9003056068993060610221),(1613,136905574064329),(1614,1044962121103188137),(1615,1044949476652220591),(1616,33249297426094277889024070),(1617,206716307021865),(1619,134155519844565),(1620,15200585535083281694728),(1621,1062977070509400240),(1622,123709555335369),(1623,123709488177312),(1624,8818611126460476784800),(1625,8621046651157975999391358970568708),(1626,591805464962424588981524570308),(1627,3088695),(1628,9224471042172816867506),(1629,136903694917842),(1630,1121520015763562653),(1631,118761551470739),(1632,15235457220),(1633,139101979730077),(1634,1121527714492768390),(1635,1121530463003541705),(1636,11474343244840013709350),(1637,153935990218760),(1638,188022797295635),(1639,487301631484059930168359232224634370834436),(1640,8560329705972452130982),(1641,8412679160296561352741),(1642,206716306792489),(1643,139102919516314),(1644,73753182904656193364926645),(1645,153936527097873),(1646,15100805201),(1647,16711950537),(1650,1860038328989499447),(1651,9003060550049679687849),(1652,15101141152),(1653,1139548161054335135),(1654,73752924623204367514050724),(1655,1139544860640583868),(1656,136905574113496),(1657,819742004003135622),(1658,15101255881),(1659,20871848040),(1660,65893393982529255817584773),(1661,136905574097112),(1662,178283314408939000453610389508),(1663,118761551634565),(1664,1044962122311262409),(1665,15100805265),(1666,8560226109437932765193),(1667,12027736547755672788998),(1668,123709018349725),(1669,170980367065173),(1670,123709555220637),(1671,1695934),(1672,76472601789870321158578263),(1673,206716307038249),(1674,16979976351),(1675,3800484194429417627686),(1676,8818485025670910410912),(1677,4464580484184322654216),(1678,6936718953624775114885),(1679,3800466176181677662239),(1680,1139547610291699765),(1681,7121298999746992775313),(1682,139104060186781),(1683,138003206561927),(1684,1139548161054351517),(1685,136904834859108),(1687,16980541633),(1688,139102516682909),(1689,9335178535360133603501),(1690,1139547607807819828),(1691,1121530463003615447),(1692,170437120548914),(1693,1400686560898859058),(1694,107598235323386772274618404),(1695,116558702215221),(1696,13135149190774271000612),(1697,14228357173),(1698,130303739035805),(1699,153938137784337),(1700,127008962699465),(1701,11474370266987869519910),(1702,864795044384989340),(1704,8560329705974398263431),(1705,123709554950289),(1706,119687567288493311217205314),(1707,15101239497),(1708,10330987408381622779945),(1709,125908511531209),(1710,1556591),(1711,1071983720075411495),(1712,8265123243004034785401),(1713,544992733677674549),(1714,1121502421362065448),(1715,89464348029142593159110664),(1716,1071984270166999175),(1717,134155117199573),(1718,11437445230550093045801),(1719,1396172513494884393),(1720,153933708402696),(1721,36573806527536961952342057),(1722,15973490865),(1723,89464348038150891925479432),(1724,1013428677374386321),(1725,1022569606016082725675769102377),(1726,136349911810101),(1727,1697904892972613687),(1728,1949759),(1729,1697913688528707625),(1730,10920940906132697063460),(1731,1387199398966370354),(1732,136902150111284),(1733,1531274456680013892),(1735,11363649245956354228265),(1736,1035941177416278159),(1737,170437120548917),(1738,421967749342159459622661977500297076244484),(1739,262470492037476332792855969796),(1740,15052993570294320373764),(1741,12544348975607361216585),(1742,92369446412328),(1743,108203325431501441642864647),(1744,12101532530700077006889),(1745,17613609726801645310645872814238875652),(1746,139100905988253),(1748,13208337187768711503919),(1749,100066027552821),(1750,4706083592785844875715963922743428),(1751,1012738319093439253098075930628),(1752,569520426900938313425690534038),(1754,126454307012661),(1755,9187455929888497270838),(1756,53803323994527478711566364),(1757,15101198369),(1758,126455917625429),(1759,8301904120267162320926),(1760,16980287681),(1761,139104597057710),(1762,8744301683124866555945),(1763,139103724708033),(1765,8412724196295184293984),(1768,8412526037911579992116),(1772,9150454358652784410640),(1775,981897982156275784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755667 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11f6109821506e5 0x33aa0a5c4090295 0x1cdc213452b8d4a 0x62c647841d0fe6) (w 0x23e2213c1bb0b96 0x21e2380c8891a3e 0x1be46c747178196 0x2d745798ae48f6f)) (q (w 0x22ce3438d2890fb 0x2f524c4cae70821 0x1c7e643871f0d4e 0x2b0c15e865f1991) (w 0x271c33181f8938f 0x7e61eb81bb0ba2 0xeb2510c2550df5 0xaec2378291013e))) (q (q (w 0x2b2440883430c2a 0x18ac1258b5b0eca 0x13ac6508d170f92 0xc352868717f2) (w 0x169430583d7056a 0x27e467857f0b92 0x29be2a781611109 0x21945378a27013d)) (q (w 0x18b450486a503f2 0x27e16d81fb156e 0x43c09680f312a9 0x1d8c026871b16b6) (w 0x153c1a588271572 0x254c43881bb080e 0x2adc0f4809f118e 0xb6c00181ed03f6)))) (q (q (q (w 0x234204fc2b50d0e 0x130c54d40f3985e 0xaec6888291185e 0x1bdc5c8834319ca) (w 0x3cc02f80ef0e12 0x2adc3168a090d4a 0x3ce34382db03f6 0x3cc087cc2f12a1)) (q (w 0x289c04f868703d2 0x22fc0b08700813f 0x3ce31686a505a2 0x26b41e88a211859) (w 0x17c2f08c5b0692 0xb4445f890311f2 0x18b40f4809f01e6 0xde455c409f8d0e))) (q (q (w 0x198c4e340f381de 0x27c0a5416186d2 0x30fc4cc409f803e 0x27c16e814a83db) (w 0x19c4582401f803e 0x20b437c8687170a 0x206a04fc8231352 0x19c430784dd073e)) (q (w 0x52e18486c30d8a 0x1a1c41189a9013e 0x25e46e5801f0d26 0x7c4738981119a) (w 0x1f441ad8a06813f 0xb94065886502e6 0x350435f41f98d0e 0x2e146c786710cc2))))) (q (q (q (q (w 0x52c0c589a90d0e 0x1c5a0a5c9a90d0e 0x5cc38b4349866a 0x1aa41aa88bb0716) (w 0xd2436286c30c3e 0x20b441186f90296 0x1414343882f0d26 0xe2c0b98d7c8297)) (q (w 0x187c35483551176 0x52c41f86c50d86 0x27c0fc82e50d0e 0x33bc1c485748297) (w 0x27c343814b03f3 0x165c48f87a88297 0x22f42fe88eb124e 0x23844778dd111d2))) (q (q (w 0x221c13088468693 0x73c077814702aa 0x1f5443383490c66 0x17c1728335070e) (w 0x3ba1a4c8bd11c2 0xd5445d838b028a 0x1b14361861f0d52 0x1a1c470805f0692)) (q (w 0x211a1a4c8bd05ca 0x220c0a28175151a 0x1c4c51b879d0692 0x1a4c41688211056) (w 0x52c47788bd1ba2 0x32c43b409f813e 0x239c30b8d250297 0x1f5445d8c1e8693)))) (q (q (q (w 0x13745ea849f0646 0x1b1435f86710d4e 0x1a1c04f86170692 0xd9c5c8409f803e) (w 0x14ac42788968647 0x25ec3aa8c5b0dee 0x23fc1498427055e 0x237c4e6860f0646)) (q (w 0x239c0c589170d0e 0x33dc52b43498612 0x27e04f82e886b7 0x255c174c05f1995) (w 0xe2628984d886f3 0x27a203c9ef013d 0x164204fc4070502 0x175c140c18d0752))) (q (q (w 0x9641de81b08753 0xcc2898421083e 0xce10984d909ba 0xcc33888b30295) (w 0x1a1c6e1828b09c2 0x343a019c2d911ce 0xcc04f41b186ca 0xc8c1714033803e)) (q (w 0x18dc0bc425991be 0x237c12c86fb04f2 0xce04f80330d0e 0x2ad405a807b0435) (w 0x17b430b866f0d52 0x20c417b80b480f7 0x2cec31a864d0c9e 0x185c2f6871f00f6)))))) (q (q (q (q (q (w 0xce04f803300f7 0x5e631c83630da1 0x227212cc6871139 0x270434389c90c3a) (w 0x101e2528570877b 0x20b436887651b25 0x1f0410d86930c6e 0x130c49f8b4305f2)) (q (w 0x44c3e3441f913a 0xbe43ce8927067e 0x130c49f882b1686 0x2dfc470843d0d26) (w 0x28244f088df083e 0x1bb220fc6870d4a 0x3bc06180cf15ba 0x14142c04421868a))) (q (q (w 0x332a20fc41f0a57 0x23e45a9871300b6 0x44c416888908ae 0x1a4c279810d1b4a) (w 0xbe43e0821b067e 0x1a94261893f1686 0x96446f868713c2 0x96620f852b1412)) (q (w 0x24fc08280091915 0x3d444e833f8986 0x8640fd86871412 0x2e5220fc62d0df6) (w 0x1bec13c841f0c6e 0x108212cc2590c5a 0x1d9414989cb0622 0x26c441686f90e26)))) (q (q (q (w 0x96220fc6931042 0x7ec19f425981b2 0x18dc279849b05c6 0x130c49f823305f2) (w 0x28244f088df106e 0x27c01982590d0e 0x35ac41b41fb9b82 0x141450086bf0c3a)) (q (w 0x370412c868703f6 0x1ec06c809f0066 0x6ec0b04033813e 0x6ec1eb816080f7) (w 0x7ee1a18d5c813f 0x8ce4108d7f1616 0x47a12cc5051959 0xd24361433f984a))) (q (q (w 0x332a1a4c6870d4a 0x24ba210cce50e12 0x1b0c2048349064e 0xad44bc86870d4a) (w 0x6ec4bd4457919a 0x115e00f84568a57 0x102416e81f50d85 0xcc15a86870d4a)) (q (w 0xd220facdc108ae 0x23fc16b88cd05a2 0xcc4bc8dc103ea 0x19bc66c41f5803e) (w 0x185c6438a111172 0xcc0fa86870bd2 0x32c16e88e68693 0xd2438f855110ee))))) (q (q (q (q (w 0x7e0fa801f0066 0x27320fac68703f1 0x28a41de41f98dea 0xd26019801f0a0e) (w 0xd241dec5e913e5 0x1c2200fc033003e 0x7a400f43498f12 0x258200fc0330d0e)) (q (w 0x187c458852118b6 0x324c2cb40338c1e 0x115e5098d2e8813 0x25822a8c3351a7d) (w 0x8e411245819686 0x1bd635286c30d7e 0x208451b84090b01 0x7c01786a50d26))) (q (q (w 0x257c4a489670ba6 0x224a204c02f003e 0xaac170458181ea 0x26c41e88bae8e03) (w 0x6cc38485c10dee 0x1bea38fcab901de 0xb4447147c78c5a 0x20be3528c4c9037)) (q (w 0x1026204883f8cfa 0x286204fc5d1013d 0x276414586a50bda 0x161c35886db1226) (w 0xb7c4b3489d8d0a 0x289c204489d913a 0x238c49e86d08813 0x28dc4cc862b173a)))) (q (q (q (w 0x257c651882d1042 0x10246e389611192 0x1b1245cc01f005e 0x10cc471818b0066) (w 0x232445c88fb059a 0x115c017801f12be 0x32c4714033805e 0x29cc19a832f10e6)) (q (w 0xcc204802f003e 0x83e31b820e8067 0x83c19c843b1099 0x12b421483cf0052) (w 0x1641e8825310a6 0x3cc03d82e10092 0x244c20482b50376 0x257c46485cb0d4a))) (q (q (w 0x34fa129c02f003e 0xf3e017801f1b4a 0x23ec16888e30d86 0xbc00f86a504a6) (w 0x269c256820e84a7 0x23ec38f805910a6 0x316c0a4862f0686 0x284c464825312c2)) (q (w 0x259c596815f0d4a 0x257436d84090806 0x7c01780331226 0xa45164149944e) (w 0x3bc02481ff0856 0x6cc2a8838b028a 0x272c15e83d10686 0x1d94389850f0466))))))) (q (q (q (q (q (q (w 0xa4c2e38693105a 0x371c47188fb12c2 0xb6416985f90516 0x52420484e112ce) (w 0xb7c017801f12be 0xbc4ae889d0292 0x361a107c149003e 0x108c04481ff0eaa)) (q (w 0x2b2432a889304aa 0x1dac05a86371a2a 0x21cc14983090652 0xb5c47d89f10196) (w 0x100c59682dd11c6 0x244c36d89670812 0xbc4ae8149041e 0x284c35286c3003e))) (q (q (w 0x257410789130db6 0x20b2044c01f005e 0x328c1bd81498f6e 0x258c4948293083e) (w 0x23242ea80331226 0x209a107c01f005e 0x1754129c1bb19ee 0x238c60e89610b02)) (q (w 0xcc48988c9041e 0xce017801f12be 0x7c019883f12cd 0xf3c51a4033805e) (w 0x1bd450a818b1162 0x257c464803311f6 0xd9a107c02f003e 0x316c317832994e2)))) (q (q (q (w 0x12a410789610bc6 0xcc47d80890812 0x259a019c01f005e 0x10240198a131936) (w 0x289c00f802f0112 0x1a9429086ce8067 0x83e2fc84a9148a 0x138420f8145170d)) (q (w 0x1a444af89631252 0x224019820f1226 0xdee00f802f0812 0xbc1bd832311f5) (w 0x2242548a45003e 0xc8e01984090bf2 0x124214839f18f9 0xf7c37080ef0e42))) (q (q (w 0x30438989a907a2 0x20b441182330192 0x21cc47d81570d26 0x238c50a8a2b0dea) (w 0x25842bf85c70646 0x17e41078913183a 0x22420489290952 0xbc4af803303ba)) (q (w 0x27c2107c6a5003e 0x83c4b385fb0a16 0x224204801f005e 0x343a00fca270066) (w 0x1745d940338616 0x183c45840898306 0x178c123420f8d8a 0xc8e3998c46848f))))) (q (q (q (q (w 0x4821bdc26305d9 0x18521e7c76f18ca 0x16ac2d88813036e 0x102625e84e30dde) (w 0x108e3008597131d 0x2d743a8824b18f1 0xeca211c4230b2e 0x102e208840b002e)) (q (w 0x1bba215c3d70465 0x10a221dc0cf0186 0xe4222bc5f30776 0x17cc4f1405380a6) (w 0x119423185988a43 0x1e242d384ea8aa3 0x171c48c45819362 0x173447045ab9236))) (q (q (w 0xf5c54a45f391d6 0x1bd66df88c08bf7 0xb2a399c4c3153d 0x249c11947b781c2) (w 0xd1463a86ec909b 0x1c3602b870c913b 0x333a45cc3df09d5 0x3ba46fc3d70fe2)) (q (w 0x11c1fd491f828e 0x1bea49ec5bb0b7a 0x1eda37dc33916be 0x8643e347b783a6) (w 0x26c451b88de92ab 0x1341ef89aa91bf 0x16ec10b821a938f 0x19bc35586ad133a)))) (q (q (q (w 0xd7c31782450d9a 0x276616286ce933b 0x7a2500c17b19e1 0x13e42774a078d02) (w 0xb5448e4a198982 0x28b60a2857a9443 0x13ba318c63116cd 0x28e45c64a358cd6)) (q (w 0x18042e5818b06c2 0x29160da8da29473 0x139623a847309c9 0x30c0678a450579) (w 0x11c0ea4a6f8526 0x168a539c5bd0b76 0x168e1d28a830bae 0x2e417c81130209))) (q (q (w 0x27044b34a898266 0x335c099888c951b 0x15d4546802f12ea 0x1afc32589f0951b) (w 0x15c454686a70cfa 0x13d41e88d1a951b 0x16c4a38cd70266 0x2524643885312b6)) (q (w 0x7c24586a71382 0x15c42ba816b151a 0x31a2546c5710952 0x59c00f8133111a) (w 0x31a254ac575151a 0x59c00f8a9519ae 0x2392546c575151a 0x28741fe4a9581a6)))))) (q (q (q (q (q (w 0x223427783ef01d2 0x374362861f0c96 0x131c66b81010226 0x2a342b885750896) (w 0x2a52080c6a71482 0x5dc5158101005e 0x1a9c4f48a8d0aea 0x16f2080c571095e)) (q (w 0x1b143258643058e 0x2e454480e901ba 0x335c14b888d07de 0x2a120bbc44b098e) (w 0x40450f8a8982e6 0x15d2080c5750d4e 0x5de546857102ee 0x2704546c01f12b5))) (q (q (w 0x15c425481770202 0x252402d83e08203 0x5de429814d0952 0x5344a4805b0419) (w 0x107c57588fa9383 0x1a4c4e084ff12b6 0x187c0a6892912c6 0x5cc08989130d8a)) (q (w 0x4044af81770aee 0x214c3538a2b11c6 0x2a320bbc6a7190e 0x224c21a817719ae) (w 0x59c5cf8b8682ef 0x251a0bbc69102ee 0x7c4ad84ff190e 0x5de353810102ee)))) (q (q (q (w 0x215413b808f089d 0x12402d88cb078e 0x30642098da112da 0x208c41589a90f3a) (w 0x2544b785cd0d26 0x15dc26e848b073e 0xbe408981150c1e 0x1b0c35f8529169a)) (q (w 0x141426184f91296 0x29040bb801f0d0e 0x31ba047c1010d4e 0x25b204ac4dd190e) (w 0x32c4724113990e 0x7c047811590ea 0x1a9c2b286c282ef 0x414004809484ef))) (q (q (w 0x1414261852904ee 0x1afc193801f12b6 0x1ac40bb8c090d86 0x25604781010d4e) (w 0x9744d380cb1429 0x340a0bbcb911496 0x5dc439427782ea 0x1a9c047809509f2)) (q (w 0x53c420408f8202 0x534425409582b6 0xb2a0bbc0951116 0x39c2b44327808e) (w 0xcce19987e2883f 0x1596471802f11c9 0x17c572824103e5 0xe9460c42418316))))) (q (q (q (q (w 0x1b0e02c8d708ad3 0x232c4ba85d512d9 0x270633a84ee928f 0x10f2546ccf7057d) (w 0xfcc2dd4a95894a 0x540774a9b8c76 0x7041ef8160953f 0x6460c8858e956b)) (q (w 0x2b0e25682890161 0x17fa56ec175015d 0x612573c451008e 0x1a3c65341858636) (w 0xe641cd84ee95d7 0x1a6c66284ee95e7 0xbc47d4b058a02 0x1ba40f94b3191fa))) (q (q (w 0x8aa374c26f00ba 0x1fb41348d8f0502 0x17242bf872f0eaa 0x2d365cc8b0a8503) (w 0x10225a9c2d71191 0x13ac61b847f019e 0xa044d88a371616 0x232402f887d037a)) (q (w 0x258c494831505ae 0x25a41eb85c90afe 0x244a140c95f107e 0xa06140840985aa) (w 0xe8c61b851d0845 0x11cc4d489b1146e 0x3bc4c4870b0e12 0x17242bf85a51356)))) (q (q (q (w 0xa0440d447387ae 0x27ec337817c8503 0x12bc144865488ff 0x1ba442985e10c5e) (w 0xd9c4898315029e 0x62c2eb834306be 0x25a423f8bf31126 0xb5c464881b003e)) (q (w 0xa064af828112c2 0x100c2f0817b0b11 0x25a20bdc96109c2 0x244c0af801f08e6) (w 0x5ec5a9805f05aa 0x257c494828112ba 0xa0633f8cc682f7 0x8aa23fc6d70fb5))) (q (q (w 0x31c06b401b8036 0x35e1fe84f6818f 0x1b3c36886710c6a 0x162624083fc8a3b) (w 0x1d6240dc78b075d 0x2d4e14987551966 0x3a42c4816d0af1 0x1b425afc4f109de)) (q (w 0xff45af848506be 0x2d9e28084ee96bf 0x2e1606280d10dd9 0x1352041c4fd0105) (w 0x16a407444d589f2 0x1dc08b4b87976a 0x1ab428d85ba971b 0x18bc2f2866f0d56)))))))) (q (q (q (q (q (q (q (w 0x7c4cf451b9686 0x2ece3478c969733 0x1b925dac4af1af1 0x13c46f4c098186) (w 0x26440f948df80ae 0x18c61f9863083e7 0x2c0260fc68119e1 0x2b5a580c1bb0afe)) (q (w 0x17a45354c258376 0x70461a80ee94d7 0x13040414c35809e 0x311e24284f48107) (w 0x27aa512c68b1449 0x264457249eb80be 0xfcc277499180be 0x31361878a4495cb))) (q (q (w 0x12b41f880650851 0x31962ec8d8498bb 0xd0608c83410241 0xeca108c2110575) (w 0x13e426c43b388aa 0xb1458286d098df 0x14043388d2709e2 0x101c21e4b058d2a)) (q (w 0x1b2c1628c47111a 0x2c162808b050d9e 0x199c33589d909e1 0x2c162808b05140a) (w 0x2a5e4c6211791 0xafa179c2f307ce 0xff21f3c72f0dee 0x28d45a183ef089a)))) (q (q (q (w 0x1a56333866b0d2a 0xa6c62f84bd1a75 0x322e2f485b8988f 0x86a647c4c11975) (w 0x283c4d34c9384ba 0x24ba507c8f10d4a 0x283c10c8d1506da 0x2e44478811111e2)) (q (w 0x35dc6c4421991e2 0x2a52507c38b04c6 0x9bc0f84a95893e 0x32862fb89f2992f) (w 0x1a52652c1710af5 0xb842fb8a050cfe 0x100c10c86b1160a 0x5546a988468d2b))) (q (q (w 0x238a653c0ef028a 0x32b66788681019a 0x6ec15e866118fd 0x15d41c28cad11d6) (w 0x329c3848a370dee 0x22f402f8d0d10ce 0x1a5634a8d8905be 0x1b4463fc3850ae9)) (q (w 0x349c2da8b66994f 0x171434a45b58ce2 0x2d9e47085010d36 0x28d4656c3ef1901) (w 0x329c5b3866b1402 0x7b46b74a358a02 0x1b3c2c2834311d6 0x2c1446c86670cd2))))) (q (q (q (q (w 0x23a42808ca70c56 0x2c1651a82df117a 0x31625b3c3431add 0x28d62808a35160a) (w 0x28d4582c67f19f5 0x14045824a358a02 0x195411c8c92994f 0x15d2649c2f70cae)) (q (w 0xf6c2074cb389f2 0x32ee1b18c60881f 0x2912662c3210715 0x20e46134cc78532) (w 0x27c34b4839831a 0x23940b98c3b11c2 0x23bc16f88bd1b12 0x351c5a283488d2f))) (q (q (w 0x128c21e88470d56 0x33121a4c49d095a 0x211c366828f0c6e 0x1c243b28d4716ce) (w 0x2d144d187890f92 0x80c47181bb11ce 0x23ac04f88e10bea 0x36244728697185e)) (q (w 0x30ee47782df117a 0x10f431b8bc914ed 0x1aac45d812f0caa 0x1c246ac4bc98d5a) (w 0x2d1461d878902de 0x23842fa83491792 0x30bc475809f0376 0x362445e869711ce)))) (q (q (q (w 0xd2647788e505be 0x1a6c2e8850311c1 0x198433f85e90b5a 0x23ac4cc82bd11d2) (w 0x28dc366862b0c5e 0x2ae438483430dee 0x5bc42380591a8e 0xd2451a88e7028a)) (q (w 0x1744507469791de 0x18dc190862f11d6 0x1c3c1a187350d9a 0x54402f8ae11572) (w 0x6644438a3511ce 0x283e34b88ef0692 0x28dc5b38b511331 0x2ac42174b458dee))) (q (q (w 0xa3c2568bcf0162 0x351c07788470092 0x19fc4748b450e12 0x16e45008c5911d6) (w 0x283c47085f50a06 0x28d447381510d2e 0x23bc1a48199110e 0x283e2818c588d2f)) (q (w 0x15641ed801d0dd9 0x87c60685b10e82 0x27ac0f886610536 0x28dc39a879b057a) (w 0x1c3c1a6834f0dee 0x2b842e88ab90e12 0x199c50788e100be 0x23b446e81bb0d2e)))))) (q (q (q (q (q (w 0x54461788eb06ea 0x28d44738199110e 0x23bc6c488ef0692 0xd2416f88bc8693) (w 0x2a44477434991de 0x2a122acc349163e 0x2f0234bc8e30692 0x23ac317871f0686)) (q (w 0x1a6445e805f013e 0x156447282df1b12 0x239c0ac84cf13ba 0x1a5c1a488670a0e) (w 0x29b462c469791de 0x362445e809f11c2 0x2804475834905be 0x156447288ef0d2e))) (q (q (w 0xcc431987528693 0x17144ce45598642 0x1a6636a83488d2f 0x1a644738a891625) (w 0x1b443558635087a 0xad41af8b1b063a 0x1a440ee82e506ea 0x128c646431d8692)) (q (w 0x1d4e30c87268e3f 0x14bc2b14a3597aa 0x2a3a297ca2516fe 0x2b1440a82eb054e) (w 0x160c34588bd1aa2 0x23842f98b7f0bb2 0x1714260852f09f6 0xbae07284f6854f)))) (q (q (q (w 0x15e02b804f0dcd 0xfea290c1a10a41 0x2dfc297c45115ce 0x1b5c47848158be6) (w 0x12044de84ee944b 0x186c3934a6d8906 0x181630284d29513 0x2ac61dc807d08d9)) (q (w 0x21ba562c33310b5 0x10f43e886c504fe 0x348a3e8c76b145e 0x176c318486f851e) (w 0x1b1421983a68c63 0xe9a5a2c61d074f 0x28ec332821b0c3e 0x18dc5c889a70cd6))) (q (q (w 0x86447786a51496 0x2d1421e43a78d62 0x1ac410c88ef074e 0x3441c984d2874f) (w 0x19c1f58456934f 0x115e0ae8cda87d7 0x221a51dc4a70159 0x32cc47381510332)) (q (w 0x239c0ac8867028a 0x26225a2c1451966 0x122c1e888e100b6 0x15c40ba84a9108e) (w 0xa9c27c8a190aea 0x151a153cb450692 0x20ba5a2c68b078e 0x96c04d4b518d0e))))) (q (q (q (q (w 0x2f2617f8aa696ff 0x1874362876b1a7d 0x23c4178965142a 0x2e4406c8a4b04ba) (w 0x1b5c36d896912ba 0x9c23483c8979f 0x30260678c0888d3 0x2a9a272c47109c9)) (q (w 0x4ea117c2f7045e 0xa9407d82cb0132 0x1a2c2ca846c8133 0x2a040f8413b8c32) (w 0x18bc1fd81b30902 0x176c2288ae70bfe 0x108e2d28422854b 0x28ca00bc017075d))) (q (q (w 0xb1c378459582e2 0x4457883fa8de3 0x160c2df84851467 0x132c264800d0d1a) (w 0xf2461180109503 0xac42cf859b08ce 0x243468583017a 0x132c26484c50ce2)) (q (w 0xb0c54085bc817b 0x28ca05ec583017a 0x16f4165848501be 0xc04357800d0b7e) (w 0x160c14f80bd0cf6 0x2f457b86f10d1a 0x86a05ec68d0b06 0x1a342c181cf1932)))) (q (q (q (w 0x8e415941cf817a 0xb0e34681a50b36 0x160c05e81cf19a2 0x13345aa40bd853e) (w 0x186c22582b30436 0x6a41df859b07f6 0x25aa0e7c68d000e 0x73c1cc42cb8db2)) (q (w 0x16f42dd8b2b03a6 0x18bc05e829f0b06 0xa7c2c182c2839f 0xc063468c988587) (w 0x6a42cf8adf072d 0x16f42dd81d30732 0x73c05e868d0b06 0xfe420241cf8c5e))) (q (q (w 0x2c5238a1c83a7 0xe640d4859f078a 0x2f4346829f0586 0x1fd41f9858303a6) (w 0x131c52f40bd839e 0x2f62ed80bc839f 0x33b20e9c6ad0c11 0x2182161c68d034a)) (q (w 0x2f542cc4405829e 0xbc4ba44cb8d16 0x15cc23644cd92ce 0x166e36c89808ae7) (w 0x16fe34583bb1511 0x3260648bd90dcd 0x182633786ad151d 0x32e2357c51b1181))))))) (q (q (q (q (q (q (w 0x71415e46f18d16 0x2fac3c941c58576 0x12d457d82be8feb 0x28ce3558b1a943b) (w 0x1c7a52fc67f14d5 0x178c62e471f8bd6 0x17ee2e885fa94d7 0x74a540c22f1925)) (q (w 0xa4c25b41d38cde 0x27ae2e889ea896f 0x237a544c5cb1601 0x2d7c1ff48df80be) (w 0x25642e68994954f 0x26542e3898c95bf 0x2bde2548bfa95e3 0x2bee47c85cd1205))) (q (q (w 0x2c0644082c10f1d 0x15ce30c8573060d 0x1dce54281670ee5 0x11423a9c3b70ea5) (w 0x3c0058b2b8732 0x17146808b558022 0x29ca5afc583000a 0x194632885bd049e)) (q (w 0xedc3a9868d0ae5 0x2d7e28d84a916be 0x2d7c61dc6ab1685 0x219416c8a8496bf) (w 0x28400285cf019a 0x2d7c62ec4a91a12 0xa84180821a991b 0x2a64649c2b30cee)))) (q (q (q (w 0x34c46d868d033e 0x230416089ff021a 0x1b5c646891b0b9e 0x32365af80050b8a) (w 0x2c04346819f1925 0x235c16080cd0dc6 0xbc64689950b9e 0xb065af80050b8a)) (q (w 0x16aa580c39f1a09 0x145788c5d0dae 0x235a5afc2c1005e 0x246262ec98d0baa) (w 0x2fec12288c10baa 0x32362e28c5d0dae 0x3272649c24517f5 0x2d7c25480050b8a))) (q (q (w 0x47c1d888809933 0x1b3454082ff019a 0x29c405a846b0c12 0x18bc5fd87cd0c9a) (w 0x17140178c8d1932 0x2d7c16084a9000a 0xb060668880816b 0x19bc53b824f0b79)) (q (w 0x2d542e98c048763 0x29c424f84a51bbe 0x16f62e2862f1876 0x1aac0ff89d50d9d) (w 0xf24003800b0046 0x67432b849f094a 0x1f04141861b0a8a 0x8e2e285bd0c1a))))) (q (q (q (q (w 0x1b4405983f714ed 0xf26317851b1686 0x3a1fbc49f0911 0x127c25285459542) (w 0x3c2888a288b7b 0x195430c8bc9127e 0x1a4427085bd0c9a 0x26f41e487c10b8a)) (q (w 0x1405a80230da2 0x17346ef45bd899e 0xa3404b460996ee 0x127c244865504b6) (w 0x25c5508608812f 0xc2c2de83ff118a 0x18342e284e10da2 0x133c01183c90f82))) (q (q (w 0x21ea04bc005016a 0x35412dc8710b9a 0x11a408f45bd800a 0x9fc49f86750b3e) (w 0xaca4eac2f705fe 0x27542de85f30d1a 0x18d430487c10b8a 0x86c17e82f70792)) (q (w 0x133c01180970c6e 0x47a17ec005016a 0x17cc2de84350102 0xbdc17e819f0342) (w 0x86c3e0860d05fe 0x8c1e480970c6e 0x20600280b5099e 0x138434885110ae1)))) (q (q (q (w 0x8c0408b68812f 0x20605a8005099e 0x133c04084a5012d 0x176446b4081816a) (w 0x173c464409792b2 0x14944bd42fd92c2 0x13c5f543c992f2 0x1884236404f81de)) (q (w 0x87c2c745bd80fe 0x3406f80d68c13 0x244c040891481af 0x27c4a649d59242) (w 0x3fe28380fe96ab 0x6a40cf82310ca1 0x1c9c5e285830b76 0x1e920d4c68d0bb6))) (q (q (w 0x1c443f78be31716 0x8c63af876313ce 0x2dda328c01f12dd 0x1c9e08084071452) (w 0x2d7e2528bf516ed 0x15dc5af8a531b79 0x1c9c32884f912c2 0x9e46738c9e96bf)) (q (w 0x19cc67c81ad16ee 0x255431687af145e 0x1a2419d8a2b14a6 0x289c06988eb0f8e) (w 0x13e44b0856f02ce 0x15be5af86510e4e 0x199c355875316c9 0x17fc12b8a728e4f)))))) (q (q (q (q (q (w 0x31744ca862f0b06 0x1ebe0ee85c50b9e 0x25a2515c501191d 0x17d45024a5381a6) (w 0x2af469b898c96bf 0x276423e4abd8316 0x974082821b1a1a 0x1b3c09986650172)) (q (w 0x131c355893f0d96 0x15c45368b65111a 0x14042b884a50a02 0x11f63238570820b) (w 0x41628081050ae9 0x25a434889db0dc5 0x2f162fb8a0493b3 0x25a25e4c05b10bd))) (q (q (w 0x1b8c46b85f713e6 0x10825f1c8d705ba 0x359a210c34b00be 0x33428c4c058bae) (w 0x25144cd898d1506 0x26a469e4519896a 0x291413481870e62 0xaec15f86610532)) (q (w 0x116428c4a458bae 0x2ca445b89a307a6 0x175c2c384b500be 0x1e6c3af89fd074a) (w 0x156c3b187ef0ec2 0x18f453b451997c6 0xd1436786d1043a 0x29141ec86ed0686)))) (q (q (q (w 0x2ca406880c5132a 0xe9428c809f00be 0x2f8c4a2899b0bae 0x16dc2974519896a) (w 0x13845f1809f132a 0x146628c898d0806 0x31644ca809f12b1 0x19bc6af45b79402)) (q (w 0x4142db89768c7b 0x16de283868117c6 0x280602c815b157d 0x142c62c85b713b1) (w 0xf963fa83e493b3 0x256428c810512ed 0x4162db896913b2 0x1d8439a8abd13d5))) (q (q (w 0xb6c4788293057a 0x414491809f12ee 0x12da28ccbe30376 0x1d843fc8735019e) (w 0x16de16d8218896f 0xa4c3fac4b70579 0x248c52d898d0b6e 0x25645f181bb020a)) (q (w 0x294c2db45198a32 0x34c60f896893b3 0x265408289230b6e 0x141c4ec45198a32) (w 0x41608289230a32 0x146648582d10431 0x25a42dbc0d3020a 0x2a942fd49d98a0e))))) (q (q (q (q (w 0x135c4bb839f14c6 0x2654478857f1522 0x242c5f18cf105a2 0x26344ec8959020a) (w 0x2c142db89690d02 0x1b8c4b445b793b2 0x4144858a0705a2 0x28dc4db41058b6e)) (q (w 0x344c41688210eca 0x26de2e785b78376 0x2dc5d382f50f45 0x1c8437586e10532) (w 0x306400c822918fa 0x664d4857f1726 0x25a205bc4c31155 0x4144cf80811aae))) (q (q (w 0x57442f42f592ee 0x22ae03b8ac28f47 0x27660828081133d 0x13cc5ff8287172d) (w 0x25a529c54f1142 0xa3c3d780af095a 0x351c42f82cd02de 0x3bc02482d911ae)) (q (w 0x294c4d187c90e26 0x33437188810f1a 0x2e2400289d91306 0x1ebe4cf89d91306) (w 0xd9459f84f30641 0x57c491815d10be 0x54445081591102 0x1ebe4ec89830f5e)))) (q (q (q (w 0xa2c49584391705 0x294e61787ae8873 0x12b42a789391141 0x1643f7885f1346) (w 0x57c15f8ab90ec6 0x27644c182db1246 0x1ebc168890b0376 0x19bc18049399b02)) (q (w 0x209a552c7d90d9e 0x217a55ec54f1a16 0x167402c841b0f06 0xd0c30d81a51572) (w 0x2af44508aa50fb2 0x57c0dd89390c6e 0xb6c16889231216 0x19fc34d89d91306))) (q (q (w 0x256437187838f5e 0x26542e585d1131a 0x24e62e288d714a6 0x294e3d78c2f1329) (w 0x1e0a552cd4710bd 0x256437187af0bde 0x17be52988d7013e 0x313a3c1c1871511)) (q (w 0xafc2d686ef1b52 0x6ec37b8a3718be 0x117c6194a898afe 0x34454487b90fda) (w 0xda41ee8ab50a92 0xda62bf81bb096a 0x61c2c78c1503d5 0x1bb46d488070e82))))))))) (q (q (q (q (q (q (q (q (w 0x1fe406882bf0dde 0x1cbc3f6876517de 0x1f0c3e2829b0532 0x268c53c87890f92) (w 0x17bc4c6857f06d2 0x12d44a2899b156a 0x6ec49c89d91306 0x2c8a0f5c8d714a6)) (q (w 0x7ac28c436987be 0x18bc5e041eb8f5e 0x146635586ce88bf 0x7ac2a4c2ab0dc5) (w 0x34c16e821883d7 0x11420f5c7af03d6 0x1ac3f387ad0832 0x25c62e83bb14d6))) (q (q (w 0x106646b85cf132a 0x1e122f7c3bb1765 0xfa4371cb650986 0xeec3a984190852) (w 0x265462e85c50d16 0x235c04b84ad0b9e 0x1eb60f289768833 0x1a4420c89690f5e)) (q (w 0x173c4ca8583012e 0x114220ccc5d11ae 0x130c1dd84db082e 0x1a2c3a9849d16ca) (w 0x173c4ca81eb12d2 0x105e62e809711ae 0x2457c8ae30551 0x26b40d586f11142)))) (q (q (q (w 0x2d941e885ef0986 0x3404228862f0e4e 0x1d4c2df85df0b06 0x106442f80590d16) (w 0x173c4ca81eb12d2 0x171462e809711ae 0x14144d98b648553 0x105c1548983016e)) (q (w 0x25a434583bb0ea6 0x25c62e85c503d6 0x1eb446b85cf132a 0x25c2e789950b06) (w 0x1b8a04bc8d718ba 0x7ac4b4868b0ea6 0x11441f683e912ee 0x30c40518274816f))) (q (q (w 0x6e40f881ef043e 0x1104373874d009e 0x22dc54584710f4a 0x27f44f3879d1b36) (w 0x20ac3b287130e6e 0x23f4651882d1046 0x25dc16d8975059a 0x24b4046896b0bba)) (q (w 0x175c2c381dd12e2 0x314068805f074a 0x33443a80d311ca 0x17c52240a3922a) (w 0xd143b280d1018a 0x175c02f873704d2 0xaa64968971170a 0x23f416886d712e9))))) (q (q (q (q (w 0xaa606988e50552 0x6e415f83771611 0x25d416888fd17b2 0x23942eb82a90dae) (w 0x1cdc389876501a6 0x3342ee88748553 0x25ac0ee82a912ee 0x161c06988e5011a)) (q (w 0x2342ee896a8553 0x34c06688e510ea 0xdde4bb858703ba 0x15fc1ed83a31865) (w 0x14fc32f8a8287d3 0x9bc55f44178746 0x1d443d8849902b6 0xfa41f28035082e))) (q (q (w 0x22dc5458d9b08e2 0x2343cf87bf0fe6 0x23941bb80a30552 0x25c4496805f01a6) (w 0x28e1d285d70b0e 0x238c2b286d903d5 0x11ac31442a991ca 0x285469743778476)) (q (w 0xf96267869911e2 0x1d4402b8c4b0821 0xfa630a880b101a 0x105e21e83fd1629) (w 0x221a154c4cf0551 0x2f6460b4419829a 0x11ae0a285748883 0x142c4ee82a911cd)))) (q (q (q (w 0xd2446d88e10a06 0xca436642a98d22 0x18bc61d866f152a 0x140434a449982fa) (w 0x16fe1e98be68acb 0x19fc337851f16d1 0x2874474834316de 0x146c47589270b92)) (q (w 0x238c04588d90806 0x1b6447385f713e6 0x1a441a488db0432 0x12447b408b91da) (w 0x2dbc50e8ab907a2 0x142c62c846b0cce 0x27cc471808b11c2 0x1b6447388d90bee))) (q (q (w 0x864348834911b6 0x22e348834905c2 0x147e37b89b1175d 0x17ea2eec3c309ad) (w 0x7f45f445df873e 0x296c25488f718aa 0x17dc2d289270a16 0x23aa0fec3d11942)) (q (w 0x79a0fec1fd0a36 0x3344338bcb18ae 0x1c4c348834911b6 0x12d40fe84e90f92) (w 0xdfa0f3cca111c6 0xa643a0831704da 0x2e140628cfd0576 0x199c0778a9f16de)))))) (q (q (q (q (q (w 0x23842858c5908d6 0x23ac0e081bf03ce 0x1dfc3b287130a36 0x7f427487c90116) (w 0x86446e88ed11b2 0x774348834911b6 0xb5c65088e3096a 0x79e2f084988117)) (q (w 0x12bc423815b1311 0x100c493805f0916 0x221a0fec8eb0ba2 0x236c54281fd0f4e) (w 0x22c45e86910692 0x12665608cca88d7 0x27cc47184b508d6 0x17c348834911b6))) (q (q (w 0x100c493808b117a 0x1dcc2bb446b83ce 0x236c25a81fd0932 0x22f402f86910692) (w 0x79c20189270116 0x11f623e86d083fb 0x141c2ba814508e5 0x17a447481fd11c6)) (q (w 0x23740f388eb08d6 0x22c45e805f0432 0x22c348834905c2 0x238415489e88117) (w 0x13442f8408b8116 0x290c47084170aca 0x22c4728501087a 0x2394280857083cf)))) (q (q (q (w 0x4cc67941fd8116 0x2f1433382d70a52 0x15d44468a43098e 0x129424f8a9503ce) (w 0x239428081fd0952 0x2e143a0408b8116 0x239c36c82188267 0x1a441a488db0116)) (q (w 0x79e2fb869a8117 0x278a0fec7130d85 0x86633a89a50042 0x1ea2154c5351b15) (w 0x176c4ce42e18bb2 0x1b5c60e88f08693 0x23bc600835f11b6 0x2d4458f44178116))) (q (q (w 0x36431b843d8fa2 0x23bc36b88f11496 0x2a7c1c8446b8116 0x153c0a886c9199a) (w 0xa3c2568b4e89a3 0x14ce23585328acb 0x105c47585cf117a 0x22f220bc08b11de)) (q (w 0x5d442385330b66 0x11ac46d8417028a 0x2a542bb808b11de 0x105e23588db1466) (w 0x22f41f2831d11c5 0x236c20b88e705a6 0x3641d343e588d6 0x22c47786d511e2))))) (q (q (q (q (w 0x17945fd43a791ce 0x49447744178516 0x10f447841258116 0x49609286350c6e) (w 0x236c0928a4b1449 0x2132092c08b11de 0x236404588ef0be6 0x106221ec8eb07ca)) (q (w 0x1aac02d820d13ee 0x4942578a95108e 0xa9c1d34419874e 0x17145cd83e0854f) (w 0x1954470814502ea 0x18d412c85771aea 0x23bc1d38125093e 0x146c45e42598116))) (q (q (w 0x355c470843d00be 0xa9c47283e1074e 0x22c4778693024a 0x2a5420b82e488d7) (w 0x514441843d1876 0x23bc1d3869308d6 0x49415388e50116 0x205447743e587ca)) (q (w 0x9641f28d570116 0x96609282a7074e 0x17140118bed0ac5 0x23bc28d812510b6) (w 0x2a12153c3a70116 0x33d447084191a12 0x239445e82a70d26 0x9644718081063a)))) (q (q (q (w 0x22c47783a7024a 0x16c0a683e08117 0x9662438d90824b 0x109a153c5c712dd) (w 0x289c4e6896d0c1e 0xe9e06a8874863b 0xb641f2c0d30115 0x1a942e381128833)) (q (w 0x2824288857a8227 0xe9a21ecba5094a 0x1a24525808b0a86 0x15dc2b4860f0d7e) (w 0x1a445fa843d011e 0x26a4674894b0d4a 0x44c4b686931046 0x1b141178652874f))) (q (q (w 0x2dc45d284a50c3a 0x25bc62d8c3b0c5e 0x36521d3ca27074e 0x191c4e2443d869a) (w 0x34e443a86d10716 0x20b43b282930196 0xb64145808b0d26 0x1b5c48a8a3311fa)) (q (w 0x25bc2e383a712ee 0x2e942bb896d1876 0x22ba235cb1317ea 0xe8c4cc8b47187a) (w 0x1cdc4d48a3703e2 0x17441688231042 0x11ac4658d130376 0x12a42bf85c71296))))))) (q (q (q (q (q (q (w 0x15dc4b788fd10aa 0x145c61d8a331a06 0x25c45898bf5174a 0x25dc36b8915125a) (w 0x31a202ec96d074e 0x2d9c1c582e5065a 0xa944b78c2904c6 0x1a4c41687650e6e)) (q (w 0x106446585d900be 0xad43488ce91296 0x160c2ed8a72854b 0xb341f242e58c5e) (w 0xa9615288fd0833 0x2e9466084a50275 0xb345198bf517aa 0x11ae3488bfc8277))) (q (q (w 0x98c1478ac71851 0xc7e18f808a890f 0x1cdc243846b0716 0x4ec68988fd105a) (w 0x25bc152895b1196 0xc8408a413b9802 0x4ec16c828b0716 0x344a09dc6d10c6e)) (q (w 0xb944b78d6f196e 0x2152152c8fd1196 0x252c25785cd024a 0x17b45f6896f0cae) (w 0x22ec30d82a50872 0xd941ac874f112a 0x4ec1a1836306be 0x25dc36b891500ba)))) (q (q (q (w 0x1f543f1405d874e 0x23209dc3630e9e 0x20b2152c32f1676 0xa940458693173a) (w 0x316c4b785cf0d4a 0x215439b8c82854b 0x334c131828f105a 0x22c59d838b0d26)) (q (w 0xa9447e82cd0866 0x25bc35288cb0b9e 0x452152c13b18b6 0xb64145838b066a) (w 0x24544bb813b054a 0x1744b586db0daa 0x1a1c10488b280bb 0xa96069895a8277))) (q (q (w 0x25b44a38a8f054d 0x284406e862d12aa 0x3762e28691065e 0xa9e02e817318d1) (w 0x3741acc0cb0115 0x37602e817310ea 0x252c02c8b951195 0x2e9431c812507c2)) (q (w 0x287c36286a70c3a 0x514065808b065e 0x5d442a817310ea 0x9f402e816d112a) (w 0xa9c4ad86871b86 0x143c65a40dd81ba 0x30644a5839f0bf2 0x16945ce88cb0ad2))))) (q (q (q (q (w 0x316c4b7427d92b6 0x1d3c366864304fa 0x10cc362860f0c3e 0x1a4c41688231352) (w 0x25b404586a50d22 0x25ba13ec9ef144e 0x316c6698433041e 0x27bc045835f05a6)) (q (w 0x25ba107ca2712da 0x9f42e285c70c0e 0x25b46e0820f11fa 0x324a06ec0dd144e) (w 0x172107c4a90bc6 0x1734092427d870a 0x256c6ab82a79296 0x21540b98875019a))) (q (q (w 0x25ac0b6889502ea 0x17406e89770daa 0x11ae16c808a874f 0x9f41d38c0112dd) (w 0x1b143228a4a84fb 0x1b5c4bb8b91045e 0x1de21d3c27d122a 0x27b4184837f08ee)) (q (w 0x30744b78113028a 0x3d444a834b00ba 0x9f448a86d712ee 0x1a4c621856888ef) (w 0x183c5ca894b090f 0x1a943e386bf0c6e 0x25bc0898a2712da 0xe9c36d896b183a)))) (q (q (q (w 0x245436b89770d12 0xa6415d450f84fa 0x740ca87210dd6 0x26a42c7858d043e) (w 0x15fc41688230eca 0x1f1c307823f0d26 0x774287895b139a 0x44c513896d12e2)) (q (w 0x22541a58c1d12de 0x245436b897701ea 0x76045847704fa 0x44c00e82531195) (w 0x3d444a8c1d12de 0x245436b89770116 0x18dc565401d84fa 0x18b400e88fd0936))) (q (q (w 0x25dc352808b0d12 0x7613e89150dae 0x54c4ad411381a6 0x1b5c4bb86a50226) (w 0x21520a9c27d122a 0x5c45ca8895054e 0xc746a688cb02ce 0x23f4089895b147a)) (q (w 0x54c10986370936 0x25bc1d3801d0556 0x1b6c4bb896b183a 0x17413e89150dae) (w 0x176197808a803b 0x260a089c0a312b5 0x54e0ba816906fa 0x16442c7845d0881)))))) (q (q (q (q (q (w 0x2a345db8352832b 0x139c018854f0376 0x1e243b884e300aa 0x3045ad87651362) (w 0xf84126882d1042 0x1ec54684b30d26 0x5645e389450376 0x7840ca42539306)) (q (w 0x217a0cac65f057a 0x5140b782a78b66 0x217c0ae85b2863b 0x10c41d7432f9306) (w 0x1bbc61585910f16 0x333427581e10cbe 0x17c6398d7309ce 0xcba0f0c055009a))) (q (q (w 0x220418e878d038e 0xc020e3c8d7012e 0x217a197c5830bb6 0x351c02489591156) (w 0x5443a480ef15c2 0xc743a783651142 0x235c4c181c71102 0x8d43a741c7812e)) (q (w 0x1d9415d82910566 0x1a3c3498343105a 0x22ea18ec1730242 0xa3c42f435381f6) (w 0xe2c1a988a10d86 0xc743a481730236 0x235c3c68881038e 0x12ca0e3c781012e)))) (q (q (q (w 0x356c046431d8376 0xbd4129435389c2 0x25dc04f8ab512b2 0x164530885e84a7) (w 0x25c46b850507c2 0xdf65e3895885eb 0xbd646b809705ea 0xbd40aa8d0310bd)) (q (w 0x198c0ca4155838e 0x1c4c4d489b10062 0x208402a80c10eca 0x328c1f0882d1046) (w 0x2f1c4ac80b7131a 0x26540aa898302b2 0xdd4267897704a6 0x71c3c0809711ae))) (q (q (w 0xdf41a989828063 0x32cc4c1815902ab 0x71c04b88d70062 0x260c0ba82a68063) (w 0x6560a284e1011a 0x26c442f815303c1 0x208c41080591352 0x5144a28ca307c2)) (q (w 0x6544bb4153931a 0x1a4a0a9c4cf02a6 0x51402c820d012e 0x5520cac8d70062) (w 0x5140ca885f02ea 0x55646b80970062 0x94c4ca80b706f9 0xc40a2815302aa))))) (q (q (q (q (w 0x1e041ba8097038e 0xb6c4cf403191ae 0x14dc4b440318062 0x54e3158a70812f) (w 0x252a0aac1830479 0xa6c6634195803e 0x25dc0f58968838f 0x94e16d808a83c3)) (q (w 0x10cc5648cb11145 0x6ec3fa41118222 0xaf44dc8d46854f 0xa3c0dd885305eb) (w 0xd4e22f838b12c2 0x351c08b807710a5 0x78c388887301e2 0x1d8c0a8854f0196))) (q (q (w 0x1d3c1b289cb1126 0x23242fa83530686 0x155a0f1c29305be 0x21cc4298321095a) (w 0x1d8c38880cb1a8e 0x117c4b081bb057a 0xa4c0f183870702 0x34c4ad88c911f6)) (q (w 0x78e16a82df0bea 0x78a1a9c4930ad9 0x78e12985f50406 0xdf633686671665) (w 0x1b3a1c0c0d311f5 0x140c2fa869b0cce 0xebe25b8d6c874f 0x3a400880b90a51)))) (q (q (q (w 0x195c25183ef09e2 0xb541d3838306ca 0x1a6c3358bc30cce 0xe021c1c5030bea) (w 0x34c4af43a7884e 0xe0c30783a70863 0x17d42818b050b72 0x34c4b0438385aa)) (q (w 0x16142dc8383074f 0x17d4281869b0cd2 0x23221c1c2df05aa 0x16e41c1844181a6) (w 0x94c2fa82df03c6 0xe0e16a88f883c7 0x156223bc0d31291 0x1aac6ef4387870e))) (q (q (w 0x186c3a786cd1062 0x35d43278655160e 0xc84569449b8bd2 0xa3c17a8850896f) (w 0xbd646382930716 0x32c58e8b1110e1 0x1d3c44881511572 0x12dc17a834306ca)) (q (w 0x25440dd849b0c6e 0xb5447c894f150e 0xbb41d742f5918e 0x18bc31b89510642) (w 0xd0c1d7810e85db 0x363c5a98950821f 0xe2c337830902fa 0xa4c02a810f0d9a)))))))) (q (q (q (q (q (q (w 0x1e8202ac28f05da 0x17144a887590376 0xc244e2817d1b1e 0xa4c366838b0cde) (w 0x3ba087c18b0b0e 0x43c1b2889102a2 0x214414782ed00aa 0x351432740559a8e)) (q (w 0x18bc122876d021f 0x9ac2d789510386 0x1c243ab8a37030a 0xa4c34880550e16) (w 0x2b4c0c585870d62 0xb5447c88c705ea 0x15616f825303c6 0x78c02a811112b1))) (q (q (w 0x44614982a680ab 0x283457e417d929e 0x78c2858afc83c7 0xa9c46341e388ee) (w 0x2c140f38951129e 0xa4c4a6850719e2 0x94c02a81e30d02 0x94c02a81e3140e)) (q (w 0x23fc6db8a0c83c7 0x1540f1838305aa 0x78e12a81da80ab 0x17a44a882a7129d) (w 0xa4c16f88c70bc2 0x2b4a0f3c2d511f2 0x117c4a842a782e6 0x5f616f88c702fa)))) (q (q (q (w 0x2a1c4a881bb0579 0x21446a387090dee 0xa4c065887102de 0x79c0be82a7129a) (w 0x231c16a838511f2 0x25820bec05505be 0x214a0f3c5f508be 0x5cc0b7895d1a8e)) (q (w 0xa9e38480cb10e6 0xaf41a181bb03cd 0x34c15386f71396 0xe0402a817d0526) (w 0x17d410182d50882 0x15612982df02fa 0x5f63558a411435 0x272c15e82491265))) (q (q (w 0x1d9400c41e78526 0xa9e166808a8407 0xbb60458a851a7d 0x258409085e3070d) (w 0x23244af818b1162 0x183c17ac17301a6 0x350c03e8ab10ae6 0x16a41dc84a905a6)) (q (w 0x1b0c429407d8556 0xe0e04088c91126 0x33fa03ec07d054d 0x2a03ec07d0a0a) (w 0x1f41af8a331a1e 0x21d4040887280fb 0xebe2f58caa870f 0x343c5d2808112c9))))) (q (q (q (q (w 0xd621dcc35f1466 0x28cc68787d7059a 0xd6222fc84306be 0x117c1dc42d985b2) (w 0x117e27f8af28773 0x37c58b888d05e5 0x274c00742f389fe 0x11de27f80e71486)) (q (w 0xee423b82f308bd 0x39c4fa42f380fa 0x132427f84f08773 0xee61dc844501be) (w 0x258223bc5050769 0x83c24dc96f0102 0x1b0c42a44b788ee 0xe0e1c188951196))) (q (q (w 0x9f2271c28f15b9 0x20ac34982fd016a 0x2d62d283830e22 0xf401c84e305a6) (w 0xbb217ec4a901c2 0xb4c05a88ad059a 0xbf422280db0172 0xbd2176c477096e)) (q (w 0x18dc329860f06ee 0x350c0b9838b0642 0x12a41af82cd0116 0x2d217ac71f0b52) (w 0xb4c24d82f5051e 0x2646a140b5888e 0x22c17a828f1176 0x2d41ae816d059a)))) (q (q (q (w 0x11dc176844305a6 0x1f603e82f30772 0x231c3068b1d07c1 0x5cc0ba887105b2) (w 0x2662528577028a 0x231c58e869707c1 0x5b42bb40b585a6 0x26603e8098859b)) (q (w 0x2c4c0a281750169 0x377a04cc07d0132 0x2641af8a331a1e 0x2a9c50c407d80fa) (w 0x1374128833e8133 0x199c3388527060a 0x14f443940b5823e 0x7c06e411f8a6a))) (q (q (w 0x94600f896a81bb 0x22c45c9845d002d 0xb6622e8c16802f 0x65a176c0cf1b2d) (w 0x140408042f38186 0xbf6082898285eb 0x2522182c0d31225 0x27dc444417b82f6)) (q (w 0x2fac0ef433f8a9e 0x22a0efc6ff1516 0x544570408d811a 0x22a1aec9591142) (w 0x5ec4ad438385a2 0xee616d83e482f7 0xa9225bc0d30fa5 0xb441f242a5803e)))))) (q (q (q (q (q (w 0x13c63c7812089c7 0x2562287c6d913bd 0x281c4a74195832a 0xb7616e808a8a2f) (w 0x18a228dc40300a9 0xa8c15945278472 0x14de2ee800a8a67 0xc15d81c7057d)) (q (w 0x18ec3684543856a 0xc18d8c4c8aaf 0x128432a4559856a 0x15ce0c18a508ac7) (w 0x4fe0488371027d 0x4fc5cb878f1719 0x1dc5cb437181f2 0x150a08bc13f022e))) (q (q (w 0x2c1cd458581a2 0x230439488d68b1b 0x245418c88748b23 0x44e089896c8b5f) (w 0x2ae22d9c66f1685 0x26d42df45dd829e 0x235a2a6c54d07a6 0x3c2c645e18db2)) (q (w 0x142427e81948b1b 0xaac00f8114832b 0x17be02a8910822b 0x5444c880c30ab1) (w 0x15643ab8afe8ab3 0xb7c46445598e16 0x33c2ac8ae08be3 0xc537455982a2)))) (q (q (q (w 0xa4c0c286f7056a 0x17c62f889128be7 0x140436785b50da1 0x181e0ab8b728b6b) (w 0x2322314c5010ae9 0x22a1dcc3b91522 0x664442432d865a 0xcc442d463b8d92)) (q (w 0xd0c331c86f0c8b 0x115c42282531396 0x18ec3e487650e26 0x15461788d107ae) (w 0xd6231dc8cd1196 0x18ec432835985b6 0x11042838d0c8c77 0xd6443282db0116))) (q (q (w 0xb6e1dc8d650c76 0x7d21acc4410115 0x1bd42ba41f58a0e 0x370405d43b986ea) (w 0x2352220c2db11aa 0x232231dc2db0daa 0x235c4f7808b01aa 0x216a220c4410c76)) (q (w 0x18ee19a86c50c3e 0x85c329861b0bf9 0x41a334c48107e6 0x2ea083c16f051e) (w 0xb6c46a88650c76 0x267430640bb8882 0x19c426d44418b8a 0xf5c5e644db8cce))))) (q (w 0xd9460088d10aee 0x1e7409288850dea 0x232c1ba86931056 0xb6c46a88cd09f2) (w 0x18ee05d8ab3108a 0x17fc17282551801 0x2ce30680b30882 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,56826646987983072070380302455825514500),(1,1491011),(2,66527433515093),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(11,59157217612753264864292968906874978313),(12,38093843182739435180031860022050821613761566408710),(13,2150190454491575450563941530673191),(14,14362288214),(15,2072663),(17,8301989706253074374761),(23,16979255381),(24,9298118385985264091260),(25,13892944031),(31,1035923583082487951),(39,15090697706924220629024),(41,2150190460839210870385625299820553),(42,16711688264),(43,1787969188669833225),(46,139101174472756),(48,76473745614132275872170184),(55,123151745458229),(61,3837386685926659776553),(62,1013416031312355400),(64,123703179010133),(65,136903627808964),(68,89466598545441380863647761),(69,1474612),(70,1026874047126208553),(71,1139534415480692820),(74,86871082803233),(75,9298113844446847803421),(76,38219868955832237565177247475294158982),(79,463918595274367017),(80,126454307012693),(81,7895661374394757357609),(82,6004316231099598000573751083728900),(89,900826039621460073),(90,41709335863392841551842233949206323340),(91,1135034115059949692),(93,106114147164200),(94,127008962437301),(95,968373436358566035),(99,1787975785739886598),(100,119996218070693340481036306),(107,69521167673662057521537171),(108,2072783),(110,139102583791737),(118,309516445693139239664316129348),(121,31434469634430462828216328),(122,16980025503),(127,1121520016568869021),(128,139103322202328),(129,9150634525732254580777),(130,138555177050236),(131,7674768878700193783944),(135,8781695110967930912925),(136,463926290647785513),(137,8412679184485817327657),(138,139102583488565),(139,56826191963905616159916177),(143,954848891298914397),(146,544992734415675409),(149,3088743),(151,127557242003632),(152,1117002668415320073),(153,32039670463549668084514822),(155,14905446628856040955950),(157,1139527816868012189),(158,8080529676185585819798),(159,788217906391629969),(164,13909299928128272351273),(165,123155772080181),(169,127557308883055),(170,8707709976289488240677),(176,3837386685926659776550),(187,105563720646689),(188,13893116079),(189,75264044950195159594098772),(190,8080642288718942806148),(191,954875284611965093),(192,1121530463204942025),(194,11363757328498919055401),(200,107598382910851810972770309),(202,1121515618522071112),(203,51177306242105847302383458256748167174),(204,12953313437),(212,71939794170730649035915445),(216,13893116063),(225,128108607766600),(226,93702598165046504173404166),(227,262463237633895815541051154436),(231,9335151503865624060082),(233,1130530513351966886),(235,262470492369558262365773406226),(239,3657466509564609364549745778244066718161322025),(240,138552828133500),(241,1035932929870848134),(242,127008761372873),(243,51509735027119074660969479674926350340),(244,136905573966025),(245,138546787311701),(246,11474370266437979136041),(249,3837138962656105070600),(250,1139547610023633089),(252,139103859024055),(253,909375),(254,238047019130897),(256,869283249305419806),(257,39556537909938459486573617015694691320758068903942),(258,9150598488138068517021),(259,1031448023216292015),(260,138005085593796),(262,25300303880),(263,127008694149313),(264,767554863252613549362604507166),(267,8781695134059420057773),(268,4706086068968265568331064403099785),(269,12483674284),(272,126035128849273411609174061),(274,1499308),(275,8560302678878136615108),(277,2150190453584401461496005454520324),(278,28412966809700322802835487),(279,12819341489),(280,3467936037169352932579636176921313463501062175),(281,13909313462568936325175),(288,89464348029153588610981929),(289,1576312652513779742),(290,15503728817),(291,127007486189744),(296,139103255052384),(297,16711688244),(300,126457260597391),(301,8486403079601895841820),(304,71937838568131166416920721),(307,14610298719827592028177),(308,89464348029149190027550728),(309,1387177408666705956),(315,15101075601),(317,7674633752569565028488),(318,117660697174102),(319,134704872775837),(320,136904567357641),(322,7637744768021773295756),(330,906280311418238056168472035369),(331,8486475169637500305608),(334,74961702814827059572834389),(338,139102583947317),(339,12953509940),(340,12544348973408069525572),(348,1139538264174731440),(352,138548935098453),(353,8449626711987857039533),(357,1008923972664475713),(358,123709018349727),(364,4021768550024430632966),(365,136902151045160),(366,16711491636),(368,12101609091893742321705),(370,1040457420219203752),(372,1261048032200564767),(373,968389381894627487),(374,32039854985043497655377926),(375,32038895686787773401235486),(376,14905446623357811671084),(377,6247229765882061438279230744231942),(378,1139547610023682263),(382,138555176222816),(384,1044961022799421613),(385,1639378441399271468),(386,116561117970485),(387,125907840344228),(389,12819202207),(392,11363649248705133297709),(398,4464607518978239553577),(399,106115557081140),(400,106115557081245),(401,1139514613868953628),(403,7342659925882862485639),(404,1071984268623208631),(406,106115556941876),(407,127008962420909),(409,16980123821),(412,139100905971886),(415,75564984988835240177492022),(416,76169410996188444139692172),(418,14905446628856175190060),(420,127008962519223),(424,1013428677374386333),(425,106389051217826614702506001),(426,106115691372716),(427,106115691282591),(428,116560313516072),(429,4464580474287509905446),(430,84634105432843987058434089),(432,13208364209916567396422),(435,12819292332),(436,31435871780660140451348487),(437,8523220018653901873302),(440,6678442018044948668561),(443,138554371768461),(444,84633957858870502701211679),(445,869298092913451057),(446,74053827750395782869803165),(448,116560446799925),(449,16711606324),(451,8301998720048258031644),(452,74962403836138957664043208),(454,80273342496835),(456,262474421489161483201370275844),(457,32039670540121858879045636),(459,108311694327940),(460,109411205955716),(461,116008275722372),(462,124804368744580),(464,1008911878036856928),(465,107599010100150317097787465),(467,126458065109045),(468,13134536697924534214661),(469,8486511172590022500448),(470,981897982156013608),(471,1062975421241958576),(472,9261337509272361509036),(473,11953940565911451246596),(474,118761551667401),(476,8302007716802956951582),(478,136904567431381),(479,8560320698774204096645),(484,881482829618542753614930550825),(485,1026932878649892996),(486,1026937276696404100),(487,4949472508331601155733217711751325),(496,66527433064456),(497,807160482324201356930176049158),(498,1474645),(499,163281637924902),(500,446468910588905716490641411514944192888850),(501,69218862422775455957721223),(503,118761685926023),(506,968389382498336903),(507,1071980420265459854),(509,963883583378350214),(510,1035941177416278150),(511,1035945575462789254),(512,1126026365042745478),(514,711654507393851420),(515,15101264077),(516,1121512867729408064),(517,6653432566578965862614287772098630),(518,7563957791726800871560),(519,99135754595077822269685767),(523,127007553233065),(524,12953509973),(526,13134568225872583925796),(527,7933045812082742018183),(528,28412966823211121684848671),(529,7261357684284088551168453196193858),(531,3984960646211910934569),(533,13909313462568936349751),(536,125358553464885),(537,16980123837),(538,15100780689),(539,1071986467646464175),(540,127008962519209),(541,224854557499398),(542,3456759802610970305608247312536236397586276356),(543,127007083511974),(546,112709740839044),(547,127007351972033),(548,113809252466820),(550,1135034664748851407),(551,120406322233476),(552,15504023750),(555,153938138046481),(556,15385052987366054699085),(557,8301899612812734611484),(559,8302003217599900467332),(560,130567973429475023482552332),(564,116561655931021),(565,12953395252),(569,309516143387834301619544260616),(570,13208337187768711651407),(571,123709353992393),(574,128108205899966),(575,7084207323526202368121),(579,36573991008493446672064585),(584,2398324448454615752712),(588,3210102802482175664136),(589,8486515701484524347494),(597,119688268305299409180672066),(601,4464607518978239553574),(603,954843394345041973),(607,36573732709031619754123305),(613,71335183677961896652873934),(614,1139547059529613432),(616,6937277362911205783909408464011295),(618,9003024536098215444676),(619,14497259716),(621,138003206545604),(623,138005085618389),(625,16711606357),(626,108211478896886720404004943),(630,139103322169557),(632,815247200804380812),(633,1433759),(646,30226134187202777844858884),(647,65591309826833867824857160),(651,1121521665835827272),(652,1794238),(653,16711753921),(654,8486470657790193090694),(655,1860034479557951543),(656,8449626716386238996613),(657,4464580466589988864008),(658,13134545706772720951337),(659,1135037413527748797),(661,8486511133003174191143),(663,1040457422366949576),(665,1098981675319459987),(667,981903480318443653),(669,1135017063770292289),(672,1135013217291386932),(673,93695662009130803884531716),(674,130855709802631),(675,134154848739524),(676,138546787295285),(677,1135023660840157249),(678,3837359664329499680776),(680,9003056068993060839629),(683,15503843518),(684,2535563674273743246024384264347679),(687,16980541645),(688,3837283095438514454536),(689,1071984268555976849),(690,7416460400330923974791),(692,107598382910852910686052425),(695,1139537164662710374),(697,1387199398966386741),(704,15237483539476121313335),(706,93695662112717444342972457),(708,1035942826683719814),(709,16980041909),(710,981900731069595794),(712,9298023796647515365416),(713,8486529217774857560160),(714,1013427027636887697),(715,13208364209366677250121),(717,1117015861279785025),(718,1062977070777794724),(721,7221379655909367276171702131302441),(724,16980123831),(725,8486529200182671515712),(727,7896071240446439505981),(729,1892579),(730,9187528011130022199486),(731,4464580496828504924201),(732,136904768676053),(734,936861435589664925),(735,99135754568063921825587208),(750,2398355982998258835464),(751,12101951378110745747497),(752,1134999471584190504),(755,127557309161648),(759,136902620020800),(760,1121512861085466664),(761,1022631564349997865390546788393),(765,12101528030948740333609),(767,15504023718),(769,136349911810133),(770,6896593732291355463455466140115026),(771,85771571175457),(772,107598382910851810972803117),(773,15436906723),(778,201218077605934),(785,139105000005837),(786,9187523500932317577288),(788,136904298913952),(790,16980025517),(792,127008962699471),(797,537330359470949414670875303976),(798,1130534363857469479),(802,12953559197),(808,139103657705574),(817,106115624050833),(818,1532059),(820,41210895622624905686661880343103381672),(847,257519336601526065335468851208),(849,10920940922624901677063),(855,127006478434344),(865,153934379606033),(866,16980476092),(867,108211478896886720403791879),(868,1540284404713701407),(880,1751936540138848260),(882,1769950938648330244),(883,1787965337157812228),(884,2109551357672841624852033526038545),(886,1823994134176776196),(887,1842008532686258180),(889,126034501659974905484714052),(890,8301791526421677801502),(891,3383607),(892,3547445),(893,139100369043621),(894,1035937873579024485),(896,105565331456053),(897,3481873),(898,981897982156128310),(899,4464575992129231691817),(902,12101532542244949114885),(904,3514649),(905,3547417),(907,125354795368501),(908,15973490847),(909,3514655),(910,3547423),(911,125907840344240),(913,3252517),(914,586846752337617685906125824068),(918,1139516270989172894),(921,120410818732189),(922,3481897),(923,3547433),(924,1769972931565568044),(925,15973408927),(926,1783483730447679532),(927,9298190405637694103591),(928,1819512527466643500),(929,8560194582591139094664),(931,31133566403654604560826376),(932,18858582120),(935,12953575596),(937,1099005318041018569),(939,3416373),(941,188022327394323),(942,62870636653085369849487502),(946,3547447),(947,139103321948320),(948,139102651064521),(949,139100905914525),(950,9298203975272059240620),(951,564565040962561218607280554141),(959,3547457),(961,32644797613767974040477737),(962,125908377288905),(963,3252549),(964,1860038328989442086),(966,869298644079050780),(967,103915996954781),(968,3252551),(972,3449161),(973,3481929),(974,3514697),(977,1134986279256858657),(978,14610298737421724516418),(979,123709018071197),(980,12101532530700077023273),(981,981897982156210240),(986,1026900988382969956),(987,8523251546600273862791),(989,15100797073),(990,31133566511758590756855849),(992,1035953272043544681),(995,16980025518),(997,900800198816596040),(998,9298230997419579539660),(999,1135043453593067585),(1001,954843394345042004),(1002,139101174472878),(1004,11678351519),(1005,864771401797632064),(1008,15348127970173423058976),(1010,3514721),(1011,1134987379439861884),(1013,963850593599782998),(1015,3514711),(1016,1540287703248609299),(1019,9298203973619302129836),(1020,3481959),(1024,819735405523927094),(1026,11953868506667541897220),(1028,1035908187637710950),(1031,1008886589873487968),(1035,1860053722890649650),(1036,657604719426961424),(1037,15052921508301967499268),(1038,1032507282617047744532183425065),(1039,139101979811997),(1042,139101174407332),(1043,1396151622304055327),(1047,2072820),(1048,14027448510),(1050,3121473),(1051,1117012568181407864),(1052,32644834507279760959545349),(1055,2072825),(1057,1013427027637182621),(1063,1396151622304153631),(1069,1581228),(1073,1013427028107010208),(1078,103915996831901),(1079,869299194304897169),(1086,255046176679795866753950859272),(1095,711649014467035166),(1102,421967749342159461738577318738276605116420),(1106,906280312082334367367880622150),(1107,13208413752811003355174),(1108,106115489849489),(1109,7416370328338242347144),(1112,544994935452770340),(1113,1139548158973976733),(1114,123709488226505),(1115,12101519022650443767849),(1116,1540287703718486023),(1117,12953534641),(1122,1071984270032773325),(1135,8376892688969767052955846305038345),(1146,15237474527328594223145),(1155,139101979713693),(1159,484579372508127609298420768501293839138852),(1167,153933708501000),(1173,129757875667113),(1175,1139516271324741790),(1179,122407650373614628820762655),(1181,8412616117600708796470),(1182,71939646596776410226475208),(1183,14698561690),(1185,1116972980930379896),(1194,16980074677),(1202,981901280825409620),(1209,7674633752569565028492),(1215,1008926177124515936),(1219,123155772080213),(1220,3837283095438648672264),(1224,3726571094801937383456),(1228,13208364209366676987945),(1230,127558852550839),(1232,12618036868861838114889),(1233,188022797295701),(1234,70126147096801536703266948),(1235,841831266642862133021472489478),(1236,3416421),(1237,423386198426517512),(1238,436896997308620808),(1239,108313439240333),(1240,3383639),(1243,544992184458731561),(1244,2547993),(1245,3416445),(1246,1949907),(1247,139102718173394),(1248,124809067028678),(1249,154487692648533),(1250,8560316177031829520541),(1251,3800452665380647993351),(1252,139104060375253),(1253,170428463505461),(1255,6936696435076882391180),(1256,26297272838398426908868639),(1258,9150598488138068787264),(1259,65894058146376852752597022),(1261,134702322122872),(1264,16980541628),(1265,8560320698775009566884),(1266,7010555477762455625873),(1267,15385147564608570695757),(1269,10920936402533539455012),(1270,16980082869),(1271,16980123829),(1272,139104932921560),(1273,136904768757973),(1275,16778797215),(1276,1121512868400496694),(1277,16779108542),(1278,3416405),(1279,105563585945664),(1280,3837215527698396659729),(1281,544992183452082217),(1282,1121530463204942039),(1283,16711852233),(1284,16980287693),(1285,9187541525778134745284),(1287,136905573982409),(1288,16980418748),(1289,139104663568468),(1291,262470492037476332793191841836),(1292,123709488275654),(1293,968384434159108228),(1294,3210116313280856645670),(1295,139104999710901),(1296,136901479456832),(1297,3088693),(1299,2072805),(1300,15101264079),(1301,136904298914005),(1302,123709555343393),(1303,16980222140),(1304,1121524412534521910),(1305,14698422455),(1306,73752998423698609201070285),(1307,3383655),(1308,3948067158065498464297),(1309,7563957791725995540620),(1310,16980287676),(1311,16980476083),(1312,137453651599507),(1313,120411020517511),(1315,9003029041897000100018),(1316,1035953266741813289),(1317,2072814),(1318,127008023060648),(1319,16779165759),(1320,1387141674270367780),(1322,1126020317795573917),(1323,1396149973036736550),(1324,815248850004713617),(1325,136904567431369),(1326,1035951067986968641),(1327,1121522216464916676),(1329,107598124629397786098835497),(1330,7637807818416556523665),(1331,8412616123095850721344),(1332,864791192402665526),(1334,118761685917903),(1336,130857454665901),(1338,954868682508214356),(1339,16845750444),(1341,3468379737511575330854),(1342,1071984268556165296),(1343,137454926880940),(1344,127557309030589),(1346,12080873557),(1350,544992733677674534),(1352,16711868629),(1353,1116971880478416927),(1355,15237573608719084118071),(1356,7084401004151520624668),(1357,1044962122311327951),(1358,15503728799),(1359,18790744069),(1360,1949915),(1361,1139538264443338916),(1362,10331311667556605763625),(1364,9150490359409638965264),(1365,15201058422391413899296),(1366,71333560125763489279221905),(1367,846764701413154949),(1369,92368641007625),(1370,468430991934283783),(1371,105563586043937),(1372,279253416017133576),(1373,1044961020786090148),(1375,3837138962656239288328),(1378,2072769),(1380,16980492478),(1382,1121513960731312182),(1383,864776896066879541),(1384,100067638419510),(1386,117658213859381),(1387,170427993727014),(1388,12101951365465422479368),(1389,812162418105464728020863991816),(1391,9298194951023394496617),(1392,153936527171616),(1394,1040450275608510671),(1395,15504023687),(1396,10920927395334150496294),(1397,123709488275637),(1398,139104999612590),(1399,138548935098421),(1400,9298194966416557285481),(1401,972895726811005060),(1402,123709488275606),(1403,1044962122244104368),(1405,8486403093895547002934),(1406,123159530176565),(1407,11363649245956488470569),(1408,8560226109437931724809),(1409,1098997070764351684),(1410,16711983320),(1411,130857454641328),(1412,10920940906132697063462),(1413,15237506058024617959494),(1414,100066027806774),(1415,9335174023512558469308),(1416,846771848440160401),(1417,15101173920),(1418,120411020517574),(1420,9150553435095270719608),(1421,16778797239),(1422,109960826789897),(1424,869299743658180662),(1426,267426484283635815526437519368),(1427,16778715295),(1428,31435281412784490321313800),(1429,1040457417802956932),(1430,1121524414547656776),(1431,1071983720074371111),(1432,1139528367697477686),(1434,1035937873579024425),(1435,819750800968704151),(1436,123709554925713),(1437,139105000005820),(1438,1035945576267300947),(1440,1071983718196297894),(1441,2048231),(1442,125908511531141),(1443,13208332683068297371689),(1444,127008962560166),(1445,99135754568056224505733137),(1446,15238136561972449828934),(1448,2072789),(1450,67707225059972261620408361),(1451,8301827554674377588872),(1452,846767450393649285),(1453,222655534047238),(1454,13208332683068834390054),(1455,1121530462735098057),(1456,8781587041620981964945),(1457,130854635815084),(1458,1135026966690889852),(1460,1556652),(1461,9298194926832661831741),(1462,9298059818841827450941),(1466,9261364533069014925476),(1467,1035947774888738918),(1468,9298185943824139460677),(1469,116561118724160),(1470,7379517371482253041727),(1471,927846537203146886),(1472,9298185943824139755625),(1474,222656809418758),(1475,1139516818731450502),(1476,138551350992993),(1477,188022595969055),(1479,2150190453584585897409895756611588),(1480,2072766),(1481,13134550211474074664996),(1483,815247201609703581),(1484,136347764326487),(1487,1139531116677685405),(1488,9150454357554480742416),(1489,7121262956098378498064),(1490,981902380337037398),(1491,170428463505427),(1492,1116998822607650870),(1493,1949923),(1494,106115690315806),(1496,860217767947927560),(1498,123709555220625),(1500,725166955476254736),(1501,1556655),(1502,108202698242201285109932073),(1503,108202698242202934377373737),(1505,972895731106570441),(1507,544992734415757344),(1508,1134986279256662025),(1511,116556353404993),(1512,1013416031648350367),(1513,53199119357155448965939336),(1514,1031444175731146949),(1515,8264965591174996852832),(1516,153934379614215),(1517,9002970482452829618308),(1518,118211795796118),(1519,1139529467276443844),(1520,9335061412629206269980),(1522,1135044558003863582),(1525,224855832674310),(1528,1117012568382709880),(1529,15503646879),(1530,15101190304),(1531,1044962122311000230),(1532,423386198627844103),(1533,127558852673712),(1534,136351657033781),(1535,869298093987979421),(1536,1892542),(1537,1130534363924660398),(1538,89464237222577361335427080),(1539,1540284404713824287),(1540,216058464477190),(1541,108202698242201286787850313),(1542,32038895664264827462058000),(1543,8523251546600273993878),(1544,262472305868950137102397882384),(1545,130307229065376),(1546,1639378441399271473),(1547,3099395317541934088198),(1548,13134568226422474448964),(1549,118211795820694),(1550,2072807),(1552,544992733677674546),(1553,127008761307337),(1554,1396172513025105961),(1555,10920940921525859852293),(1558,127558852591782),(1559,2040039),(1562,3800358072196891148295),(1563,1540287703248683081),(1564,120410953269398),(1565,1892571),(1567,2941239),(1568,1409183),(1570,3791296842547965798876687812898302277837701124),(1571,4501446954581060010003),(1572,309517049787064624808829927430),(1576,15503704239),(1577,9297978721614351212598),(1579,153936527368209),(1580,136905573990601),(1583,170427993604115),(1584,16778772655),(1585,16778649759),(1586,10921017467326362361892),(1587,1396151622304178207),(1588,117658213859413),(1589,107599010100150317097787460),(1590,824256599485046934),(1591,1099002018566676690),(1592,906280311455140562511805857838),(1594,1396172513025081351),(1595,421967749342159459622661963987299036446724),(1596,215511728767022),(1597,1265568125979082825),(1599,123709555220671),(1600,1076486768202145926),(1602,125908578640073),(1603,16980590821),(1604,1026943868732211265),(1605,136904567349461),(1608,1139534415213011140),(1610,62870636653085369849487496),(1611,89464347867006408832720904),(1613,136905574064329),(1616,136904298897577),(1617,206716307021865),(1618,1013428677374091409),(1619,136904567431383),(1620,15200585535083281694728),(1621,1062977070509400240),(1622,72241804197143730688950471),(1623,123709488177312),(1625,123709488275616),(1626,591805464962424588981524570308),(1629,16778797231),(1630,1121520015763562653),(1631,118761551470739),(1632,15235457220),(1633,139101979730077),(1634,7121298993149788815517),(1637,153935990218760),(1638,188022797295635),(1641,8412679160296561352741),(1642,206716306792489),(1646,15100805201),(1647,16711950537),(1650,1860038328989499447),(1658,15101255881),(1662,178283314408939000453610389508),(1663,118761551634565),(1664,1044962122311262409),(1667,12027736547755672788998),(1668,123709018349725),(1670,123709555220637),(1671,1695934),(1673,206716307038249),(1676,8818485025670910410912),(1678,6936718953624775114885),(1679,3800466176181677662239),(1680,1139547610291699765),(1682,139104060186781),(1683,138003206561927),(1685,136904834859108),(1687,16980541633),(1688,139102516682909),(1689,9335178535360133603501),(1690,1139547607807819828),(1693,1400686560898859058),(1694,107598235323386772274618404),(1695,116558702215221),(1697,14228357173),(1699,153938137784337),(1700,127008962699465),(1701,11474370266987869519910),(1705,123709554950289),(1706,119687567288493311217205314),(1707,15101239497),(1712,8265123243004034785401),(1713,544992733677674549),(1716,1071984270166999175),(1718,11437445230550093045801),(1719,1396172513494884393),(1720,153933708402696),(1722,15973490865),(1725,1022569606016082725675769102377),(1726,136349911810101),(1727,1697904892972613687),(1729,1697913688528707625),(1735,11363649245956354228265),(1740,15052993570294320373764),(1741,12544348975607361216585),(1742,92369446412328),(1743,108203325431501441642864647),(1744,12101532530700077006889),(1746,139100905988253),(1748,13208337187768711503919),(1749,100066027552821),(1750,4706083592785844875715963922743428),(1751,1012738319093439253098075930628),(1752,569520426900938313425690534038),(1754,126454307012661),(1755,9187455929888497270838),(1756,53803323994527478711566364),(1757,15101198369),(1761,139104597057710),(1762,8744301683124866555945),(1765,8412724196295184293984),(1772,9150454358652784410640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755667 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ea104c6670411 0xb6c46a80b304ee 0x110646380bb119a 0x183605d8bb51199) (w 0x21141dc80b30249 0x2ec46684410c1a 0x2ce16d88d5118e 0x216c0118125118d)) (q (w 0x233405982db11aa 0x70409940b38176 0x9dc4224133837e 0x2ce05d88cd0166) (w 0x6c428c8b130759 0x2cc44286f506ca 0x2ce05d88cd06ea 0x232a1dcc0811191))) (q (q (w 0x218c4648081195e 0x5cc6ce44418952 0xb6c46a80b30882 0x2322220c0bb119a) (w 0x233405984411aae 0xec2c440b38176 0x96403b875d0156 0x14141dc88d48177)) (q (w 0x178c57b42598a16 0x1106575808a8773 0x3164503868306b1 0x1a6c34183e486b3) (w 0x1f0c0df82028c1b 0x13a455a81610f92 0x34c04582d1117e 0x234c46183d7096a)))) (q (q (q (w 0x80e1d28c2f11a2 0x6231dc1710c51 0x1c240df81c10dee 0x56c62b8ab90e16) (w 0x367431d88451566 0xb6c46088d31186 0x231c61788d1074a 0x22c16888bf06b2)) (q (w 0xb6c46086d9119a 0xd0c2f488cf0b8a 0x1b6446683590b6a 0x232c06982db1182) (w 0x17142f488cf0406 0xd6446388c90c1a 0x183651588c88407 0x18ee6ce890707c9))) (q (q (w 0x140431d8a290759 0x235a17ac60d05ea 0x133c17a82038406 0x80a17ac5010c1a) (w 0x1822101c8cb003e 0x2d6c3a582730c26 0x147c3ba87ed06fe 0x21942c888850696)) (q (w 0x16c559817102d6 0x2ad40b08473037e 0xf5c16d88c11186 0x23442bf88d7028a) (w 0x5c45594591985e 0x22c065847310ca 0x233c2c888bf05a2 0x15d42e285e9028a))))) (q (q (q (q (w 0xd64463820313e6 0x235c61788d11186 0x4a2101c8cb003e 0x1af4042853101ee) (w 0xdfc1318223015e 0x15c0998715062e 0x31432e82990092 0x27441a58499104e)) (q (w 0x1c743b2877f029e 0x1f0c06689bb0f92 0x21625a83d709d2 0x5c404287a71109) (w 0x3344228865095e 0x13a43e4871318ae 0xb6c46088d31186 0x12d461788d107ae))) (q (q (w 0x22fa042c8cb1192 0x231c464808509c6 0x235c10182590a0e 0x21617a88cb003e) (w 0x40406c84070759 0x21446a86d711ae 0x2ce05988c081ef 0x2bb41f240f781ee)) (q (w 0x2e4412e86a51192 0x3de07b84f91496 0x232a101c6d70165 0x80c46b801f01ee) (w 0x2ca042c08511aa 0x2ce04288cd0db6 0x3de31b84370d99 0x1784059883f11a9)))) (q (q (q (w 0x2cc46a82db1182 0x22a042c085119a 0x199c5ba40b38546 0x9663458a348407) (w 0x22a12ec36f0a31 0x68c04542a3866e 0xb46195808a8347 0x22a159c2b30115)) (q (w 0x1a2404542db8d06 0xcae347808a85eb 0x22a19bc68d0115 0xa7c04542cf859e) (w 0xa86150808a853f 0x22a192c3250115 0x694045419f833e 0xb8e15582e2834b))) (q (q (w 0x6ba0d5c2ab0355 0xac404541af8556 0xcee19d808a8563 0x22a1acc9db0115) (w 0x1e3c04543ad9532 0xce619c808a87cb 0x22a21bcba90115 0x162c04540bf817e)) (q (w 0x138e316808a8933 0x22a07ac0f50115 0x1dbc045458b93da 0x178665f808a8b23) (w 0x22a306c9ef0115 0x1e34045462d90da 0x19ae412808a8c77 0x2692336ca1f0115)))))) (q (q (q (q (q (w 0x296404546838556 0x1a36396808a8d13 0x22a347c2ab1509 0xefc0454695972e) (w 0x1a5e37d808a877f 0x22a1e7c3cf0115 0x1f1c045469992aa 0xd0615583408dc7)) (q (w 0x22a05ec0bd0115 0xc0404542c38586 0x6a60d4808a8603 0x22a10cc2ab0431) (w 0xc404545338a66 0xcbe197808a8063 0x22a155c2ab15a1 0x45c045437186e2))) (q (q (w 0x22e278808a822f 0x2582278c01d12e9 0x2dfa375c967185e 0x27ac02a46f18272) (w 0x109c690896c8deb 0x94c56a8d250c1e 0xb7c4658375159a 0x1bd2213cc2f12de)) (q (w 0xb7c46587590e6a 0xdd45668c2f12de 0x195c231859c8deb 0x7c430c826308c7) (w 0x343c2e8805f174a 0x334c28c80550bd2 0x295c1a186f50306 0x1d543ac86f70e6a)))) (q (q (q (w 0xdd456681bb04a6 0x30bc4b782df1196 0x118e30c84628deb 0x256c2b389f312d5) (w 0xe2c18480d30d7a 0x186c2d683570cb2 0x195432b862b0c1e 0x1542e881bb0916)) (q (w 0x30bc4b782df1196 0x25dc065887502ca 0xdd45668253084e 0x1fe43af89bb0bd2) (w 0x33c63b43578ec2 0x9ac6bd872e8acf 0x6ec4b68cd315d2 0x19664658293030a))) (q (q (w 0x225411f832117fd 0x3bc22b8151181a 0x6144b889f312d6 0x98c2f480cb10ea) (w 0x17c3b0873503e2 0x1c44069895b0ba2 0x6ec14982bd0ec6 0x109c4bb86f50cb2)) (q (w 0x30bc4b78375159a 0xb7c465805504a6 0x1b941ed87a8847f 0x9d444a874506ae) (w 0x3bc22b80c302a2 0x27cc11f896b0416 0x34c0c4826312b6 0x1e6c38889eb03e2))))) (q (q (q (q (w 0xaf43b087630e6a 0x174402f86590bd2 0x25bc0dd892d00aa 0xa4c37a8185185e) (w 0x109c4bb8375159a 0x62612982df1196 0x7c6007800b13ad 0x82e375802f12dd)) (q (w 0x8fe35682a10cf5 0x9d615083250565 0x45e08b813f07c9 0x4fe26084fb1785) (w 0x2c4a192c01f0f9d 0xb6c5af435782ce 0x88e1118608884f 0x94a304ca2315fd))) (q (q (w 0x196661789610222 0x54415e89b915c1 0x329c129895d0526 0x23240dd865912be) (w 0x30bc4b0805505be 0x1bd60cc88928cb3 0xc8a0f5c02f03d5 0xe1c43f4323819a)) (q (w 0x21745d08bd2870f 0x17ac2cc4215842a 0x243a1dbc3b70c32 0x62448a46fb84d6) (w 0x6260c489748dff 0x8be564822f0c9d 0x163c5c980c305b1 0xb662bf85c701a6)))) (q (q (q (w 0x62648a801d0311 0xaa38ac27d12e9 0xae0d385a10476 0x2a62bc80a90ca9) (w 0x1a0c1cd849d07d5 0x17ac1dd84c50b1a 0x1c7636a890a87d7 0xc636a80311711)) (q (w 0x1632390c01f0039 0x1e14393c4c50986 0x245a394c4a3093a 0x18d436b812f1aea) (w 0x9444c185eb0e5b 0x1d36642850509f6 0xedc29083eb033d 0x1e1433a84c313c6))) (q (q (w 0x23fa3a8c5eb0d16 0x12144bd8a0314fe 0x163401584291846 0x130c3418219076e) (w 0x1a2c3388675098a 0x233439485eb0776 0x1e1464285050ea2 0x1aac1db897e8057)) (q (w 0x11419342198cde 0x260c15383a0864f 0x321428284fb04a2 0x293c15f43a18056) (w 0x20b425987650c56 0x25ec1d58d130376 0x2cc33d44c5919a 0x11441df87270732))))))) (q (q (q (q (q (q (w 0x13142c1875315ce 0xe8447f874d0432 0x321428285eb0d16 0x1672015c02b0ea2) (w 0x2652059c61b034a 0x1b5401880b71406 0x74015801f010a 0x3302018cc8509f6)) (q (w 0x130c1f540b78776 0x67c1dfc7850743 0xc429085eb13c6 0xc634580b7076e) (w 0x2e2464284fb0e41 0x23f400f871c816f 0xc40158c8509f6 0x10a42428a7e8063))) (q (q (w 0x1c9c1d0861b0042 0x278c2cc83b70ce2 0xeec3458cc10f0a 0x8601887290bd6) (w 0xc401082a7016d 0x100c28740218056 0x14240108981099e 0x166a015cc850a0a)) (q (w 0x321428285090042 0x2de15389208063 0xeec2f580b310b5 0x6ec2ff89928743) (w 0xe8449043eb8366 0x321428480210062 0x142401089751732 0x25d2018cc8509f6)))) (q (q (q (w 0xac5cc43a1803e 0x13ec284802112ea 0x1c7c1df4021990a 0x8414581a10062) (w 0x17ac34187848057 0xae01580310776 0x8401581a710b5 0x8466089e28043)) (q (w 0x10ea010c3bb0bd6 0x2e2c268402b97b2 0x6860d182b28063 0x69415941a38546) (w 0xefe10f8a508777 0x15da0d4c0bd0351 0xff221dc31f1a32 0x12162808b151486))) (q (q (w 0x1212261c26d19f9 0x20ba242cc2f0896 0x11dc41b44c585ea 0x14143ea810102f2) (w 0x5e628d84cd147a 0x5e213ec02f04f9 0x4520bcccf501ba 0x15d40b984d90982)) (q (w 0x13e406e41158d0e 0x141c27c83a1022a 0x27c4a440dd822a 0x11de0698966822b) (w 0x1d9a16fc2df0109 0x3746a18173066a 0x20dc6178b7681bb 0x142660986c489a3))))) (q (q (q (q (w 0x1764287c46b0109 0x2592290c9490a37 0x23c02e850917ea 0x21402f80ef028a) (w 0x11ac12989671292 0x94c4b385210e92 0x1c52047c17901ba 0x13b44df8507003e)) (q (w 0x23c06e866d0ce2 0x11ae06e846a8a13 0x187400581ad0cd5 0x19b43538a110666) (w 0x11ac06e805d0d8a 0x17f41f984f68a43 0x1c0b6865501d2 0x127c45d86390012))) (q (q (w 0x185c11b81ad17ea 0x5e415a866b0d2e 0x19c402e86c504a6 0x11ac06e866d0d52) (w 0x94c26641798a42 0x1424267817904fa 0x7c278417981ba 0x32844ba427d85ba)) (q (w 0x7413e82a5003e 0xc3f8889c84fb 0x7c13e42a5856a 0x2724325857084fb) (w 0x25d4235c50713e2 0x27c1054509803e 0x14242668113185e 0x44e390827d010a)))) (q (q (q (w 0x272a105c6ef1035 0x1e1c205427d869a 0x212205c7a51822 0x17242b44509859e) (w 0x15a662988fa8a43 0x25e08f80971101 0x23fc47d808111f9 0xac61588b0e823f)) (q (w 0x13c216ec2dd0109 0xa2c042458d907e 0x67e0cf80848517 0x7aa2fecc3f1779) (w 0x325434a42a98552 0x1f2a325c27b0d12 0x1b54407466b8a36 0x17de2fb80848ceb))) (q (q (w 0x18bc297824514f9 0x25fa341c5db08a2 0x1a5e31885db160e 0x25fc354c5b31535) (w 0x24ac20b85e508ca 0x105e3178aa1048a 0x19bc27b8b370b85 0x2d0c4de836306be)) (q (w 0x119631783f31802 0x194c253812510ad 0x216c1b28621112e 0x91434b8dcb1802) (w 0x111c4a68c2f1302 0x2a8420b846512fe 0xcc40a544178c5e 0x2d0c31e82be88cb)))))) (q (q (q (q (q (w 0x20b46bf876507a2 0x260431785d30d26 0x105c4b58343185e 0x25fa31ec35f11fe) (w 0x111c12282471876 0xb92123c63d129a 0xd7c12389790872 0x340410c424786c6)) (q (w 0x199c20b85db0d06 0x18bc12386cd0cde 0x2fec418897e8433 0x1b343558245160e) (w 0x2572172c62f048e 0x199c6e580050712 0x18bc12386cd0ce2 0x25ac17285e30432))) (q (q (w 0x17946178981082e 0xfb44e0421985ca 0xcd40a541e583ca 0x91e30e897e8297) (w 0xe2a172c2870479 0x187c69943ed8e9e 0x18f6617896e8873 0x22c048824f1475)) (q (w 0x1ac2898536849f 0x1d413080ab0c7e 0x2c42055c0910e66 0x24401f42618546) (w 0x36e41b78141059e 0xa7c15a860710c2 0xfe0ab814f028a 0x1dc1b681450115)))) (q (q (q (w 0x252045c09506ce 0xa7c6d88141886a 0x93a01fc2cf007e 0x4f4532897f00f2) (w 0x215c44b836f18da 0x51414f803f10ee 0x55c0a7815f02b6 0xe0c34480aa807f)) (q (w 0x1a541f281a08157 0x144ae832b0156 0xb1c1c189810756 0x3944b58bd7053e) (w 0x21dc42b8897059e 0x4f63dd88188157 0x343c1ab85190015 0x28e051894a8343))) (q (q (w 0x38406d81a10279 0x55c01f80ab06de 0x5140ad815f029e 0x55c01f80ab0282) (w 0x5140ad815f029e 0x181c3dd886081b7 0x55c01f80ab01b6 0x5140ad815f029e)) (q (w 0x170a055cbf3007f 0x3ac02180451756 0x116055803f0c5e 0x46c06dcc5107c9) (w 0x51402280b9058a 0x55c2024045807e 0x11605580450173 0x9841b380db155d))))) (q (q (q (q (w 0x2e40a7888f012a 0x2ac02280df01ce 0x225a022c03f028a 0x2e2055c15f029e) (w 0x7c205cc03f17e6 0x2c4c14484f70cd2 0x30bc1128a4d137a 0xf9206dcc3b0c5e)) (q (w 0x16541e7808b181e 0x225404088930656 0x53c04a889f01b6 0xb3c05e8c2f053e) (w 0x51401f804517e6 0x2abc407408b8172 0x57c42b8077139e 0xdac34a83e502b6))) (q (q (w 0x22c055836f0f6e 0x1140a2829f0172 0x204429403f807e 0x215a022c85510ba) (w 0x53c44f408b82be 0x2e60ab887e812b 0x1b0459d808d048d 0x141c1c040db85ea)) (q (w 0x24ec3418afa81c3 0x46e1988b1081d7 0x49443488491746 0x3ac59088f90196) (w 0x384484811f0a0a 0x280c04640e18ab6 0x86c065823e827b 0x10e4009874f18c2)))) (q (q (q (w 0xe6c1ce86a51a62 0x250a0a0c7e70d0e 0x7c3f341578db6 0x55c27e8bde8343) (w 0x1f6c648880f0736 0x1fac3f383970282 0x17e404241418342 0x5060a084b682af)) (q (w 0x14ca01ec03d0de1 0x56c04541a18656 0x7c60b485648117 0x41a123c44304b1) (w 0x175c1204107894e 0x35e26480d68483 0x2292127c1c106d1 0x5941be42598b8e))) (q (q (w 0x45e0b1811682cb 0x482054c4af0151 0x172407640b5816a 0x212076c3a503d6) (w 0x66c04242618506 0xa0e2f680848337 0x212144c5e50109 0xb4c04242c585ae)) (q (w 0xa361468084858f 0x21213cc2790109 0x1a404241f783ee 0x18e031808480d3) (w 0x212033c0670109 0x73404241c98392 0x72e0e58084839b 0x2120cec19d0109)))))))) (q (q (q (q (q (q (q (w 0x7fc042406d80da 0x7660ee81d8810b 0x6b20eac1dd03a9 0x7740d541ad83ba) (w 0x6be0ee81ae8357 0x1c20ffc1dd05cd 0x774039407183ba 0xb3e0ee8bfc80e7)) (q (w 0xfa20eec1dd0e01 0x50426242d38c02 0xa9c3ed41418fce 0xb9e36a814085af) (w 0x34c1f0803f05ad 0x1f2c4a187d300be 0x17142f582830bd2 0xdae07484f686d3))) (q (q (w 0xda61b4839b0732 0x31021b6c6d70281 0x27ac0c185a10c36 0xdb61b6894286fb) (w 0x2004167833706f9 0xda41418397073a 0x2024349882d0e6e 0x17a44a185c50bb6)) (q (w 0xe6417585eb0f96 0x13521b4c3690736 0x13e4579437d8d16 0x17a44a182e7101e) (w 0x12dc19b436986d2 0x27ac0c1859f0d16 0x20b439b8397073a 0xbac40043ab8d26)))) (q (q (q (w 0xda41cd83990756 0x13fc11342eb911e 0xf3e3e58d610757 0xe5c595880905d6) (w 0x112422784450732 0x167a175c14106d2 0x12da1f2c337033e 0xf94173880f06fa)) (q (w 0xe6c1cb839d05d6 0x114440442eb86d2 0x203c1d587cb0b9a 0xdf61b48399072e) (w 0xdf21d5c6d90fb5 0xbae0a082eb0daa 0xeaa1bec5030501 0x25fc0a083e985be))) (q (q (w 0x1114224844f194e 0xeaa202c2eb1286 0x8dc20281ab04a6 0x329c505859f12fe) (w 0xe7417589430cfe 0x113c2228141072e 0x502175c3690892 0x8941b544058db2)) (q (w 0x281436b894286d7 0xcdc0a08405101e 0xa9c400440586d2 0x6cc5a4880913d6) (w 0x167c0c1839903de 0xda41cb839d066e 0x7be20287db00be 0x94c4048d131285))))) (q (q (q (q (w 0x7bc39a882908a2 0x7be1cc84050fb6 0xdaa202c2370355 0x10e6091839b0732) (w 0x113c30d84cb096d 0xbac21c839d0892 0x16620f7c36903de 0x250a202c59f080a)) (q (w 0x7bc0a086d507d2 0xdac0ce8aba8873 0xda41cd8399072e 0x7ba175c2eb0246) (w 0xe5c1e782eb0bb2 0x113c22283990282 0xfa20f7c3690892 0x13440a084390ba2))) (q (q (w 0x11242278ca712fe 0x250c1be87cb088a 0x22a404d41ef83de 0x149c31b8175015a) (w 0x195c32a87db06ee 0x11140a086b10dae 0x203a175c4af0892 0x843e5436985ce)) (q (w 0xdae2ea85d90f6a 0xf921e7c25503a9 0x7bc3f543e58506 0x7be0f787b487d3) (w 0xe7431783990b75 0x1f4c1cb80828733 0xa241cc408381a6 0x20c17389428733)))) (q (q (q (w 0x20e041836c85cf 0x13e41cb84db1685 0xb9c40780d30fa6 0x355c260809886db) (w 0x20c3ed836d09f2 0x34c3e982e7101e 0x2661cb84d68107 0x174c09284351031)) (q (w 0xb9c4fb888e85cf 0xe5c10487cb0f6a 0x141c4a180cb0026 0x2f6a104c0990a0a) (w 0x11fc1cb82090d16 0x26428389430282 0x2002104c3690133 0x202416f809f05aa))) (q (q (w 0x8244a18c2f00aa 0x1b6404187eb0fb6 0x20e04c880f0282 0x12da04cc0810ce9) (w 0x2a403840838106 0x142c16e842f196a 0x20c1cb85f50952 0xe0c4004071985e)) (q (w 0x1f2c04180a9813e 0x30bc40484e100e2 0xf9407687b48413 0xe5c03887cb0412) (w 0x30bc4048083073a 0x20c16e407189c2 0x202404180a90413 0x1541d540a9985e)))))) (q (q (q (q (q (w 0x504038880f0152 0x27c0f487ca80e3 0x202404182db0412 0x1c603887d3185e) (w 0x2004054c0830705 0x250a038c94300e2 0x1c41f442098412 0x2a6054894285cf)) (q (w 0x2062074c13501d1 0x14040a2815b1aa6 0x23440782530fb6 0x1c43f582e70412) (w 0x17c07980831286 0x94c21387db0f96 0x200404681bb101e 0xb9c3da85cb0152))) (q (q (w 0x202403887eb0412 0x1c60418943185e 0x1b5c3ed845f0cd5 0x1c40a0808307c2) (w 0xd94600851c8153 0x4d636b82d681e7 0x82603880830282 0x143a16bc45f0f95)) (q (w 0x1f6c16b82e780be 0x20c0a080a90dae 0x33400940a980e2 0x22dc2458d088027) (w 0x7bc349882b0f3a 0x1c4041851b0a1e 0x32bc3e540138026 0x11fc05481450026)))) (q (q (q (w 0x1f4a009c14100e2 0x19d404180130882 0x1c2009c14100e2 0x4c3f581410132) (w 0x171c1cc88088133 0x2643e9807106d6 0x12ec60584228153 0xf5c4d884e909d6)) (q (w 0x204a0f7c57f146e 0x108c12c84bb1b5e 0x26c43f883d7146e 0xe341d181ee84b3) (w 0x20242bf88231352 0x2a434988210732 0x1c400987eb0282 0x19d4282822683df))) (q (q (w 0x2643e9839707a2 0x5040f787cb02ae 0xe64404823300e2 0x4c3f580a90d26) (w 0x4d440041ef80e2 0x1c4041814103de 0x18bc1bb8652826b 0x1ac403981030162)) (q (w 0x1f6c0ba84af0d22 0x50436a880f0dae 0x5d4175886300e2 0x22ec36a880f095e) (w 0x1f4c195839b047e 0x1f6c041839d0132 0x5043da81350dae 0xb445b4407380e2))))) (q (q (q (q (w 0x1b0c447836517a2 0x8fc45d80731032 0x1f4c195839d0736 0x20b438980830132) (w 0x1ed409a80a90d26 0x1b5440786d70fb6 0xafa038c0710282 0x6ec4cc807383f6)) (q (w 0x27c59588088153 0xf943e582091002 0x2643e980710042 0xe7404180130fd6) (w 0x5c45ab4013872e 0x4ac4534071851a 0x1e2204cc98d0d26 0xb1c042890b0366))) (q (q (w 0x1502095c28b02ae 0x60c09580a90316 0x1bbc3c58b89002e 0x12400a88b9199a) (w 0x25140a8854f07c2 0x20b43b2898d03d6 0x28dc4d888231352 0x169457886931042)) (q (w 0x13840f089590042 0x9840ce8084802b 0x4ae19582b2802f 0x16ec2e181d50511) (w 0x4d65a1862f0cde 0x50633986670345 0x5d64cb8c2f131d 0x68e13082790435)))) (q (q (q (w 0x255c4ba83d709d5 0x13041e184dc83ab 0x8262808a2883df 0x89e30c83c10b39) (w 0x186414582830cad 0x95c2e1423f894a 0x2c401b80ac84af 0x8d401281aa806f)) (q (w 0x1864012c5a108da 0x309c10540ad894a 0x2c52105c5d518ca 0x245a0beccff02fa) (w 0x2a8216bc6d70432 0x7342e042eb8c92 0xf1c581436987e2 0xdb60c1808486d7))) (q (q (w 0x139a1c6c0211299 0xa921cbc4e908f2 0x63c2c742a5856e 0xab435e42b78c26) (w 0x196c4d489bb0b1e 0x105c4bd42ad8cbe 0x17341c64399922e 0x1b121c6c97b0b26)) (q (w 0x260a1cdc61d045e 0x13ba1cec2d7183a 0x167432b84150836 0x131c42d819d0c36) (w 0x245c145871f12fe 0x289c4c186d70e5a 0x25342e785930b8a 0xeae1ce897b0b9a))))))) (q (q (q (q (q (q (w 0xe344ae806f0a1d 0x1be00f898305ae 0x7216bc0d30a1d 0x1be48b806f0756) (w 0x1b5c4c183ab04a1 0xe744bd406f80de 0x3022037c06f0b9e 0x20b43b2829318ea)) (q (w 0x1b7c41d860d0d26 0xdd403789310732 0x28f21c6c2510d62 0x23fc1538afd0296) (w 0xb9c4a6414b871a 0x261c4ae84d909f6 0x51c333867107c2 0x310443b8cbb112e))) (q (q (w 0x51e168832d063e 0x51c065864510ed 0xc6c2b98084828f 0x30c0248c7702ae) (w 0x4941f0834d129a 0xe2c42b81450402 0xa2c0d9824910de 0x280c56b80cf0686)) (q (w 0x1d944be89311396 0x20b437c80cb10ee 0x8644bd82930d26 0x2a7c5ec86e48403) (w 0x18541c5880b028a 0x93414d83431aea 0xaf415f862b08f6 0x1c4c3b289b7063a)))) (q (q (q (w 0x9260dd8693105a 0x24c4100824d8a1e 0x225a100c21912f6 0x66443788570d86) (w 0x20b438980cb10ee 0xd7c15382c70d26 0xe360238bdc85cf 0x80610082e711fd)) (q (w 0x1ca0a3c983028e 0x6ec18e80738eca 0x1fdc18f42e7905a 0x271443b80cb05a2) (w 0x25e4054828b02ae 0x28dc1eb894d0042 0x20b441082330eca 0x257410c897b0d26))) (q (q (w 0x164c18201000a 0xa9c42d84650401 0x51c4b5800511fe 0x16037814b1306) (w 0x282419d898712b9 0x1a9400f897f01b6 0xc7447f40db81b2 0x36c55082250c56)) (q (w 0x2a8406d414789c6 0x260c0a3897b0c5e 0x51e17a855e81b7 0xf246c7801b114d) (w 0x1be44be893112f2 0x28dc41189a9105a 0xc4c4bd8d131042 0x8945f0821d144e))))) (q (q (q (q (w 0x20b43b28d6d11fe 0x18ac1a1897b1a26 0x1a945508b911686 0x282406a895c8037) (w 0x52e06c801b12fe 0x23fc4bc86090d25 0x28bc66186230612 0x6c4bf814b10ee)) (q (w 0x364352891701b6 0x2f845c8401b9306 0x24bc13f882e81b7 0x14844a6414b973e) (w 0x31c40184a30606 0x28bc4ae876b01ee 0x25fc2298a090c3a 0xa4c63a83110296))) (q (q (w 0x24c443b80db11fe 0x1be43b280d90d4a 0x1a4c41189a9105a 0x94460e897b122e) (w 0x25744bc80d51306 0x1daa06dc98316a2 0xa0c11788770c6e 0x36c30b8a1101aa)) (q (w 0x260c5a8895d0036 0xbdc508860a8037 0x1264346892f0cf6 0x51c4bf84c71722) (w 0x307400d80f505ea 0x260c12886a501b2 0x1bc00289170dae 0x6e31b8aa0800b)))) (q (q (q (w 0x3640a383390f56 0xe6c3d5406f8866 0x36431782891542 0x2824182814681b7) (w 0x29045a88b7a8403 0x36435282010f56 0xc7447d42018026 0x2b14100421992c2)) (q (w 0x1a4c5c385aa8403 0xd0c4e586f71042 0x2636d80091722 0x212117c4330d89) (w 0x1b442d819b8336 0x29243e085ab0516 0xa2c0cd42338b8a 0xb8c036815710b6))) (q (q (w 0x145427a406d8d22 0xe9a0cdc3fd17ba 0x306c036835b0376 0xd0c0f182330336) (w 0x289c06c86911722 0x741008a270012 0x2600286db003e 0x1b6c0048ac511e5)) (q (w 0x2d444894009800a 0x243528b1b01a6 0x1a32004c0050db6 0x51c00581cf10b6) (w 0x2407a82f509c6 0x80451380d90c16 0x1436d801f003a 0x51c6618ace8013)))))) (q (q (q (q (q (w 0x328a036ca091226 0x28bc06d83090292 0x246403688f30526 0x1b630e822f028e) (w 0x243178aa10016 0x1b6c51380d90402 0x1b40074009800a 0x1b606c862f1542)) (q (w 0x36e4798da50d1d 0x128c1818a671831 0x1dac00780f708a6 0x31c43588030296) (w 0x26a452880d5031e 0x1a4c41688230df2 0x1b1418480db056a 0x16ac486802d0d4a))) (q (q (w 0x36448c806d1236 0x24bc17f852880db 0x3c2638b91044a 0x1b430f861d1882) (w 0x1b651380d90d4a 0x244c036806f0b15 0x740048ac516a2 0x1436a86db003e)) (q (w 0x26542e782488013 0x1be36a854880db 0x1d944c68b790031 0x208c1418157037e) (w 0x1a4c18e84b3105a 0x265403782a71216 0x194c2e2862b0c5e 0xb44cd89450cae)))) (q (q (q (w 0x49200cc6d51712 0x2e240cc88a115be 0x328a063c6d512b2 0xa245a5879d1056) (w 0x193c4c68b8116f2 0x217c063862f15ce 0x6425184a712b2 0x127428a40c78daa)) (q (w 0x2a84329800f14da 0x3c28a8a4281ab 0x31c34880d50c6a 0x1b5400484cf03c2) (w 0x4f428740db800a 0x36c20d80d30166 0x216c5218b1b1216 0x6400786470d56))) (q (q (w 0x3543178635132a 0x7ac5c48691018e 0x1b5400484cf03c2 0x186c6d64019800a) (w 0x3c61c885b0072 0x190400680071436 0x4f403340c78c86 0x31c23386190852)) (q (w 0x286c0f586410c86 0x3426781e1000e 0x2c1c09e8156800f 0x1c550800f0c32) (w 0x1bc153400783d6 0x2e244ca80071216 0x111c2a240078daa 0x2e2400380c78c5e))))) (q (q (q (q (w 0xa9c126890a800f 0x25144ca8adf00de 0x2d8a037c6d51712 0x2a8400786210e9e) (w 0x2e24003806f0c5e 0x42c1c2811c81ab 0x1b4442d86ad0476 0x3422586350d96)) (q (w 0xfe40e940db8332 0x1bc1098cbb03a2 0x6406d800701aa 0x245c484cf03c2) (w 0x242a003c0050daa 0xa9c04685230e7e 0x217c2e7854900b2 0xa2c122828f132a))) (q (q (w 0x2e240f5800704c6 0x1e00480050daa 0x26544c68dc50ca5 0x31c38f84a302ae) (w 0x66550800f160e 0x43400380d30c75 0x1436a80091712 0x1400486d50582)) (q (w 0x2140c182d8800f 0x264315801880df 0x208c4d4806f0366 0x19c201802d0d26) (w 0x171c1458157025e 0x18bc1b44019931a 0x64287406782ae 0x660108067132a)))) (q (q (q (w 0x1e22033c0430719 0xd0c437406f8a9e 0x228409289cb10be 0x32c184888117fe) (w 0x20b437c876514a2 0x2f7204cc5cd0d26 0x60c042803b0072 0x10ac00e80670132)) (q (w 0x143c16386931216 0x644ac85cd0516 0xe636a8b8912d2 0x2f7408480410285) (w 0x66428c80e30d5a 0x344508be506ca 0x272c1a7843c801b 0x740c9818f001a))) (q (q (w 0xa4c21580990eca 0xb1c349890b105a 0xa2c4cd89450a1e 0x2e2400c89590b9a) (w 0x63c0f340198daa 0x272c04c80c3069a 0x2632020c99b128a 0x25a401c82830032)) (q (w 0xec04240198daa 0x1db43278c2d046e 0x18bc5738289039a 0x1b541458019132a) (w 0x16cc6b440199712 0x12fc48540398c5e 0x153c600834306be 0xee573898d0312))))))))) (q (q (q (q (q (q (q (q (w 0x6cc04681511321 0x150a033c4e1131a 0x208c3b289a90752 0x242c10e8ca3105a) (w 0x15f41a1835f0e9e 0xfe403385c31682 0x2634317899b0076 0xe42f1895915ce)) (q (w 0x199c33883888077 0x228400683650d9a 0x18bc01c85e30076 0x2a201cc9690d22) (w 0x20b44108765146e 0x33c370403b9946 0x30c1058c150ffe 0x114c416873700cf))) (q (q (w 0x1c1c0078d131162 0x242c153825d0316 0x2a601689450076 0x15ac01580cf1b31) (w 0x31e1eb87a90bf6 0x20ac22987130f3a 0x97466a800f105a 0x3560d885cf054e)) (q (w 0xf5c06a85b71215 0x2a44c6802112b2 0x228400681b10312 0x25a44a28b890db6) (w 0x3600c85cf0daa 0x2f1a054cd1f0311 0x25642e780d582a2 0x26544b4898d0042)))) (q (q (q (w 0x117403340db8072 0x62c41688b10e6e 0x138404687071a26 0xb62c3802d128a) (w 0xb40c480a90029 0xe44ca800d01b6 0x1b5436d80070032 0x1e00280091712)) (q (w 0x18bc366866709bd 0x341b2835c801b 0x1764349882d0e26 0x3634884030a26) (w 0x1e741d485bf04b1 0x208c410882b1352 0x25144c686930afe 0xa9a00cc05f0bb2))) (q (q (w 0x20ac389879d018e 0x642c38cd5105a 0x6c428c8b6508a6 0x347c48588a1175a) (w 0x17640068995013e 0x1b6c0c48969128a 0x1436a80091712 0x660618c16801b)) (q (w 0xa9c5b2870708a6 0x228448581b104ba 0x28dc00a803b1b3e 0x26342ea86931042) (w 0x564b489590042 0x178c3e684ad1549 0x544ca862f088e 0x1754349882d0e26))))) (q (q (q (q (w 0x344ac8021131a 0x25a45c486db0312 0x3600286d50012 0x18bc2238aa116c9) (w 0x1cdc3518018802b 0x1c1c458882d08ba 0x1384046818b1a26 0x544ca898d0baa)) (q (w 0x25a44ac8021027e 0x6607988a0802b 0x4aa016c12306b9 0x2f94620867305a2) (w 0x60c501802d1142 0x20b4389873713d6 0xb201cc9950806 0xb645082bd1372))) (q (q (w 0xe64ca80391a25 0xd7409180e50031 0x242c689882d0e26 0x6620189950072) (w 0x300201cc1b31321 0x2a74450403b86be 0x2a62ec80d480cf 0x25a400a801900ce)) (q (w 0x245c486d5001a 0xc72006c007000a 0x18ac31789950b9e 0x352403640158da2) (w 0x2564069808d063e 0xd941b188a10152 0x7840f58945002a 0x10644854015899e)))) (q (q (q (w 0x2e2436a800d002a 0x242a006c0050012 0x1d940204015858e 0x2640c98693105a) (w 0x22840cc8aee8033 0x1b544ac8b890032 0x55c4c68995002a 0x1b542e282830512)) (q (w 0x2b7a00acb890516 0x2bc200ccaf10042 0x43c31781db002e 0x1c4444080ef0092) (w 0x272c3b180cb1842 0xd0c3a78363070a 0xb1c48582930516 0x8416c898c802f))) (q (q (w 0x217c0c1805b12b2 0x26a4190886f010a 0x208c44080490382 0x1a4c06583e10966) (w 0x18bc4ca81db0032 0x242c145862b0c6e 0x10ac3494041858e 0x5c02086d080cf)) (q (w 0xc8431b8b06802f 0x6c439988a916ca 0x1e8c0a888811142 0xa2c00a801702b2) (w 0x1c00682d712d2 0x1436a80091712 0x245c4800d0a1e 0x9c05a4005800a)))))) (q (q (q (q (q (w 0xa240e48bf6800f 0x1b8c0698bce8013 0x5fa006ca4b0c6e 0x68c2cc8aa30572) (w 0x284464382fb0cde 0x5614186850c2e 0x15f432787250ca9 0x18cc00482790b82)) (q (w 0x244a00bc2890392 0xc8c5084027811e 0x1060068005004e 0x28fc22981cf0f55) (w 0x201c30782290606 0x26a402785211a7a 0x1a4c41688230e26 0x15fc2e6890d0d62))) (q (q (w 0x34013801f003a 0x146dd82f5000a 0x1e5c4d48520809f 0x16c35f84130c1e) (w 0x12bc3d5884b0d4e 0x9c027848b094a 0xbd42e68005001a 0x194c08181a2809f)) (q (w 0x183c243406d8c9a 0x13c24f863900da 0x104305891914ce 0x173406986e30d32) (w 0x9c34889111236 0x2c32020c005001a 0x28bc382849f1a12 0xaac336805d0d4e)))) (q (q (q (w 0x9c02081790b52 0x6aa020c005001a 0x34c01340298052 0x6a2027c00d000a) (w 0x5141f0406d8c2e 0x1e746d0848b0aee 0x5c02f86931056 0x1b448c8a670ba6)) (q (w 0x244402786e30c66 0x104002800d004e 0xfcc12b848880db 0x18cc5178705093e) (w 0x1b8c02e866f0d4e 0x5e42d482ab0cda 0x14006802700da 0x10600f801d0082))) (q (q (w 0x1eac517804f0645 0x22d4080800d004e 0x10400f801d09fe 0x5cc586404f800a) (w 0x15ec02781790b52 0x7427f800d004e 0x1402084a9003e 0x1400f801d09da)) (q (w 0x186c1308656801b 0x10d442f40278506 0x140668c571102 0x20b4389800d0dae) (w 0x3436b89590d26 0x3436b8bcf15be 0x10d4092884a8083 0x15dc066886b08b6))))) (q (q (q (q (w 0x13e48885cd000a 0x11a411e80cd0759 0x17648981a50166 0x1adc1ed83d5134d) (w 0x279c51b8c1906c2 0x1e5c3ca89fd1352 0x17453389190826 0x191c32186650436)) (q (w 0x16c49f862b0c6e 0x212c2638aa105d6 0x127c25284af0f56 0x1734069804f0916) (w 0x247448889231236 0x3400280411226 0x2752020c00519ea 0x1a4402081e10dae))) (q (q (w 0x28a2020c00d000a 0x28a414b404f89f2 0x1426084f91aae 0x1e2c1d9405d8082) (w 0xb842fd802b019e 0x142bb8027028a 0x1042015c58707ae 0xac24584af1792)) (q (w 0x1c4c3ce890b044a 0x1a4c416882b0856 0x251402084cf000a 0x265402e801d07ae) (w 0x72015c00d0dae 0x1b5c4ca805d00ce 0x343c5ea406d801a 0x9741b78b270406)))) (q (q (q (w 0x9c257885e811f 0xfc1f0805f00b6 0x3436b8005044a 0x1cec450402b8056) (w 0x237c2cb8ccb0c56 0x20b44108713146e 0xac4c686930afe 0x26544a2805d003a)) (q (w 0x1b5c006806d1216 0x3436b895915be 0x173403388f28057 0x1b60a28bc680cf) (w 0x2660028577004e 0x1aac02d8b4d1951 0x129425787ab1096 0x1404c848b093e))) (q (q (w 0x19c11285cd07ae 0x17400e89111236 0x139412c40998056 0x1e741d1870d0822) (w 0x26a44d88a3711be 0xf5c41188211056 0x1a4c054c57f0b9a 0x173448680991232)) (q (w 0x246c4918067056a 0x17400e802b1222 0x355c020402b801a 0x2d92015c0050056) (w 0x1062ed8631118a 0x68c2dd821714ed 0x19bc3178289002e 0x1b42bb40178d5a))))))) (q (q (q (q (q (q (w 0x2d0c5bc8b81002e 0x7843178041131a 0xac61d895912d2 0x3400284a50dae) (w 0xb2409c8372802f 0x170c1fb84f704aa 0x1ab400b8b6507e6 0x2d0c4de86d10cde)) (q (w 0x18bc0028c3b03c2 0x5e36b800d0056 0xfec24082551805 0x2b9c22885ff0082) (w 0x1b445a18c3b0bb6 0x2f1c14440418c5e 0x15dc27c8145127a 0x30ec5b284a50ae2))) (q (q (w 0x19bc00b89590c5e 0x1401586d71686 0x2fcc0ff4017801a 0x1c4c02f8ccb1142) (w 0x11341448693105a 0x1b5c0208959002e 0x3400286910056 0x3400280411702)) (q (w 0x1b2a00bc6d70056 0x178c1dc8a710762 0x1400b80418952 0x231200bc02b0c5e) (w 0x17641f0405d8bb6 0x24442bb805f028a 0xac25280170d5e 0x5c61d87ab000a)))) (q (q (q (w 0x1b45fa40678056 0x29c41d8406d8bb2 0x31e3178bfb0133 0x14357806d00cd) (w 0x10400b89110056 0x5e002802b0c5e 0x80a015c6b70a41 0x10631381a7078a)) (q (w 0x19e4ca809f1215 0x13e450c8cad0da1 0x3c041406d8982 0x21ca06ac00b0022) (w 0x5cc58940db81a6 0x35406580db01cb 0x343c00b86cf0d56 0x358c1c040db800a))) (q (q (w 0x36c3a780230686 0xc72011c005002e 0x5a06dc6d10c56 0x1c12011c0230a1e) (w 0x1b3c3558b7701b6 0x53410640f39a1e 0x344c58684351092 0x23e44818bad00be)) (q (w 0x5c59a80f311f6 0x258207bc0050046 0x1d946c1898f0b0a 0x1d3c10e8693105a) (w 0x5c07980f70686 0x23ea079c023166a 0x3cc07280f7961a 0x2582080c005002e))))) (q (q (q (q (w 0x2cd406d80a18142 0xd0c6c180a08213 0x39408086930212 0x140118b3501e6) (w 0x31fc0364023802e 0x8c00b800509f2 0x3ce3158b0a80db 0x23e448183d70da2)) (q (w 0x1b400e86931042 0x4260b98cc48203 0xa2c21580cb10e2 0x42e0028bbb002e) (w 0x2eec08581091b69 0x40400280170516 0x406036801d0d26 0x2eec08480cb04b5))) (q (q (w 0x1400b828b0202 0x32c68688688203 0x1d944e58bad01c2 0x1b40028693105a) (w 0x1d02070c0170686 0x4b40948937010e 0x1ae435d814d08c2 0x254c4488851061e)) (q (w 0x35c2043c5cd05e6 0x254444d885900b6 0x12c04e80868213 0x21440a680ef0252) (w 0x3c408485cd1122 0x1d5c388871b127e 0x1d9406a8727073e 0x12bc2ce875f0ec6)))) (q (q (q (w 0x186c4e5848b093e 0xa4c11f819d004e 0x3ac00c87c10dfa 0xd9410e80e10b8a) (w 0xc08083430e9e 0x1400680170046 0x5c287806d003a 0x122c6848daa8033)) (q (w 0x240c02f83d70822 0x1a4c415879d11f2 0x6459a801d002e 0x226a025c06d000a) (w 0x36d42f98733069a 0x280c4e58995131e 0x20b437c8765001a 0x21e59a86931042))) (q (q (w 0x226c04ec27d0be5 0xb346128995131e 0x12c04380d5094a 0x20b441087650df2) (w 0x5c0068d0f0d26 0x6459a80050046 0x12e00c8b3501c2 0x22243618b8b0815)) (q (w 0x115424584e5059a 0x28dc3ce85fb05c2 0x20ac05487131362 0x344c1eb882d1042) (w 0x241448588f91206 0x133c001800d0ab6 0x6459a80050046 0x8e036801d002e)))))) (q (q (q (q (q (w 0x2eec36881450875 0x36c4a8805f07c2 0x8c00b8005166a 0x2a32025c04b0032) (w 0x9dc084406d8376 0xd94011874900da 0x6459a804b0686 0x4a00cc017000a)) (q (w 0x2e008800f0016 0x2fec583800f893e 0x18bc61d82890516 0x170c02184f68023) (w 0x19bc31789bd026a 0x188432940239686 0x12e0058043894a 0x8a036cc010031))) (q (q (w 0xe142bc851107e6 0xa1c0258363093e 0x5c348806d0e9e 0x6431780051876) (w 0x194c23384dc8047 0x1ab400588bb094a 0x27ec2ab86670ce2 0x2fd2025c62f1876)) (q (w 0xa1c021800b070a 0x18bc011804b0e9e 0x5c00280191876 0x8e00b82c70033) (w 0x40c020841f0105 0x19cc11286210cae 0x129458d80d70ce2 0x28cc1af8d0f0016)))) (q (q (q (w 0x186407986528087 0x24a441080a912be 0x126c0408cd507ae 0x2cd4021801d03c2) (w 0xad400686910046 0x343c00584a500fa 0x5c00c8a3306be 0xa1c112400d800a)) (q (w 0x5c00c800d0087 0x199c1e080ac801b 0x40c32b404b8cde 0x2c6c42d804b0c42) (w 0x343c00584a5054e 0x340118a3306be 0x5c00c8691054e 0x5c00c8043000a))) (q (q (w 0x5c00c835f1802 0x12ec0678000801b 0x342400b40019342 0x350c00680050952) (w 0x143c00680051aae 0xb9c6894019802e 0x5cc07b80a10b9e 0x1f427f81e5195e)) (q (w 0x64002800d0806 0x1cc4164023802e 0x6ec2e78d130432 0x47c040820f12c2) (w 0x6403e8023003a 0x3420180050ab6 0x355c0024017802e 0x13ba002c00d002e))))) (q (q (q (q (w 0x1b443388d271902 0x59c420400d8d9e 0x1464005401782e2 0x2a00ecd0f0033) (w 0x127c2f340238126 0xa0c0cf84630016 0x1b63558a548087 0x2a039c6d911fd)) (q (w 0x19bc0638a9b094a 0x2a03ecc3b1686 0x2063178aa10d52 0x3640a38aa10015) (w 0xa245838080810f 0x10a049c28b0c5e 0x28661d85ff03ee 0x1cf2054cb590565))) (q (q (w 0x2b62a1834d069e 0x19c43558ae50015 0xcdc15183ba81ab 0x36e1508a4681af) (w 0x38614d84b9102d 0xbba075c0fd022d 0x3c615f82bd0532 0x27ec1dc85e30131)) (q (w 0xf3a04cc4a90c5e 0x612079c5ff15ce 0x18dc19c40f78526 0xeba043ca11010e) (w 0x17400540fd8c36 0x202ec62f1876 0xfd2000c05f0b7e 0x3e404140e381c6)))) (q (q (q (w 0x1e403180690232 0x1f2034c28d081a 0x1a2c1b5407d8512 0x3e664b88508107) (w 0x58c2068023015d 0x40619a886e8047 0x103401184a10015 0x40e0b1828d0047)) (q (w 0x2a085c2831315 0x19bc31c810f8aa2 0x20da08bc6570c9e 0x13ec5e1817d076a) (w 0x91c41b41198982 0x2d444cf411d8c62 0x25a208fc4770db2 0x4a65488125907e))) (q (q (w 0x19bc55180290b31 0x4a408f4029990e 0x185c014412d8db2 0x4b2014c67d0bd2) (w 0x15bc4bd412d81a6 0x4e667a8484826b 0x82409c84070015 0x2a444ae813d8a02)) (q (w 0x350a09fc0d3025a 0x3545a141439522 0x28a42b88297094a 0x35627c8d570982) (w 0x4b409f898112ce 0xd5c005412d81a6 0x248a09fc16717ea 0x244c0a4c9170a6a)))))))) (q (q (q (q (q (q (w 0x321c30b81168297 0x265429a8960822f 0x1ac4069812882cf 0x52e548814a8253) (w 0xb20bec6590de9 0x6ec0cc817d0a6a 0x100c16a85690526 0x30bc0b3809700aa)) (q (w 0x4a40a582df1522 0x2a4457e402d825a 0x1a9c08b402d805a 0x370c1458c870506) (w 0x45e1638908812f 0x4a60168b5108ed 0x89c24180770961 0x674013864f047a))) (q (q (w 0xa0c14583310c36 0x30e20a5c11910b6 0x21bc10a8837007a 0x4c40b781070176) (w 0xf544c4804900b6 0x30d4176846f091a 0xcc416389090526 0x255c1458941132e)) (q (w 0x227c0a880931326 0x14b429c885b0332 0x255c0a5898b0b92 0x259c29e887f0232) (w 0x2604094899f0a6a 0x4b449080931326 0xc9c28e403d805a 0x2c6c1a48bdd0ce6)))) (q (q (q (w 0x2d14167835f1632 0x6bc17240bb8232 0x20dc03f862103de 0x1b4433386ab0c6a) (w 0x1564484835f1636 0x216c19880bb1316 0x227c08c8957132e 0xf409689210332)) (q (w 0x14d44b3853d10fe 0xb44c08129133e 0x2041228b06805b 0x16a4484403d8c5e) (w 0x32cc23b407f82f2 0x4b44908d7d02e6 0x5cc0a140bb805a 0x4e400584a50af6))) (q (q (w 0x2ec01685010412 0x41e2dc8304805b 0xb4094ca910609 0x25a016c12d0176) (w 0x1d44d740978d0e 0xccc3b480b50796 0x22cc69280970276 0x207c19a80d312ce)) (q (w 0x6646be40759afa 0xc3c18d873c812f 0x29c093856c816b 0x5444ab8131092a) (w 0x2d452840a790ba 0x29c1a78271043e 0x1bdc38187e91396 0x1c2438787130eae))))) (q (q (q (q (w 0x265c42e84570e16 0x46c3a740a792ae 0x1d14053816f0cc6 0x255c61a8c090dce) (w 0x33c06189670232 0xdd44a0802d01a6 0x24c4c981510526 0x35f44c08097113e)) (q (w 0x1d608b8075133e 0x1d44c0811f1241 0x22cc00383ca80eb 0xcd45088d250a8e) (w 0x216a003c81f0d0e 0x24e2f586570c36 0x1e49080071af9 0x132c00586470049))) (q (q (w 0x19bc355863517aa 0xb3c1af8b1b0da2 0x1a2c03a885b0c36 0x1b9c01a8410804b) (w 0x884606873d092a 0x9ac1208c0515d2 0x1c3c3ab87350f36 0x175c0c5805f0e16)) (q (w 0x30c012898b15c2 0x66444f8151019e 0x265c0168007133e 0x255c6be80751282) (w 0x47c23b89211302 0x46423b40079302 0x1e06a80071afa 0x11da012c43510b9)))) (q (q (q (w 0x13c14b4007800e 0x17dc16f8106805b 0x19644494035800e 0x1d65488006809f) (w 0x27e2053cc2f074d 0x43c32b40bb81a6 0xa1c30d866f0d56 0x17a462081b113ee)) (q (w 0x34c02741078cfe 0x13e16a8381020e 0x29c05d81110861 0x46c1f6404f809e) (w 0xd403a804e814f 0xd60038129000e 0x2652027c1351b69 0x34c2a540758db2))) (q (q (w 0x1c01a8a91107e 0xd409e8afc806b 0x1012003c0071522 0xd63338a770082) (w 0x1c020cb9912e9 0x41e3dd89808177 0x248204bc0971241 0x42c042410f858e)) (q (w 0xc6c5288183031e 0x30c6988c77133e 0x33c0d981bf0092 0xa4c13e8a7b135a) (w 0x227c2a789971282 0x1c4ba83d7012e 0x21fc08b89210516 0x347c4b389210196)))))) (q (q (q (w 0x1f243b286f901a6 0x227c2a7899303aa 0x1c4ab8975012e 0xf4c29c82ec8217) (w 0x1f943648b8b0ada 0x1cac0e287630fde 0x2fe45fd848b1812 0x265c4a089090526)) (q (w 0x25c44f854f02a2 0x7c4cf85a512ae 0x2484145800712ea 0x2484163810b0512) (w 0x27637b809c822f 0xd7c5a080391315 0x27448486830c5e 0x1c2c38483d10eae))) (q (q (w 0x45c02f8ae1135a 0x255c085801f133e 0x227c0a88921132e 0xe60038975012e) (w 0x33340df82b70acd 0x26c43c4858104fa 0x1c2c38489a90dee 0x42e2bf82930a9e)) (q (w 0x33f415684930fc1 0x1b1c27385390c22 0x26c451b85810062 0x30c54f80ef0a9e) (w 0x8bc1510216 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,31243254964457614526550465528636101085502569357353),(1,1491011),(2,121),(3,14429388853),(4,127008761045032),(5,14631420108),(6,1035946675981058238),(7,123709689569484),(8,127008694083624),(9,9798992004),(10,9335083949320987803688),(11,1013398437380734992),(12,13826097342),(13,1794223),(14,1671358),(15,2072663),(16,15369674953),(17,65892951143574597874622600),(18,1117016413183082512),(19,125908041441320),(20,9335174023509872910377),(21,107599010095646717134938185),(22,69521536635570078151753928),(23,16979255381),(24,846835615589746799793427546143),(25,13892944031),(26,5091459283914139717462837663539241),(27,7674638256168252833927),(28,9150485846462619451445),(29,15503728823),(30,127558852731073),(31,100609676443681),(32,136353804157048),(33,8449622215533712015400),(34,9150598488138068394000),(37,75868544803030767591923753),(39,1139537156407820341),(41,2150190460839210870385625299820553),(42,16711688264),(43,1787969188669833225),(46,127008962781390),(48,76473745614132275872170184),(49,79723788034088),(51,76170812957718852141654057),(52,61963351929511994406117416),(54,120410952949917),(55,15237447501880391680031),(56,8301741978034784763944),(57,1008906380478259254),(58,1135033556780458049),(61,3837386685926659776553),(62,127008694263848),(63,1139547060267655288),(64,127558852731084),(65,1031443076353794181),(66,8560081975006121230376),(67,16980418612),(68,89466598545441380863647761),(69,123154966519841),(70,1026874047126208553),(71,8707894644215846830239),(73,1031438677367595184),(74,1116979577060073505),(75,1116980126815879221),(76,127008694149310),(78,1022631564349997863741145030687),(79,463918595274367017),(80,1040457423103885352),(81,7896107239004271452201),(82,6004316231099598000573751083728900),(83,7121289985949594525841),(84,73751411773992799587835956),(85,123155906043937),(86,980542206775998777279083962372),(89,1044961020786090036),(90,14610384314609596538926),(91,1116993320955412532),(92,1116978477548445729),(93,136347764326453),(94,127008962437172),(95,968361341596360756),(99,138004280434896),(100,119996218070693340481036306),(106,15101255893),(107,1031422182813835316),(108,2072783),(109,9003029041897000099892),(110,139103321989173),(112,15237560097920403300371),(113,968389382498410631),(114,123708817023133),(116,7047475979810050818182),(117,986375740105826356),(118,463926292795531337),(120,767554863252586522816635256862),(121,1040457420823248937),(122,16979845172),(123,11363757329598632009769),(124,6004088462221775350787237956861960),(126,1031448023216292013),(127,1121520016568869021),(128,1139516821348786321),(129,8043496574799511093288),(130,138555177050236),(131,1116980128494059616),(132,10331212619153411276902),(133,382498151756759436407473039482803676684319),(135,1116993320955412520),(136,463926290647785513),(137,9335079445721493610551),(138,64080447601123426092638249),(139,37726404954475679173766156660448847659050782228511),(142,74961924243313238510051448),(143,1116958684795641909),(146,136903425753172),(149,959370086669647924),(151,127557242003632),(152,1117002668415320073),(153,262474421304599456975421800487),(155,14905446628856040955950),(158,16711950551),(159,123709689159837),(160,1130498624762978356),(163,16980222004),(164,9298167925025503092800),(169,127557308883055),(170,8707709976289488240677),(171,15638011944),(176,3837386685926659776550),(178,9039773895311985205405),(186,8053940326),(187,105563720646689),(189,75264044950195159594098772),(192,1121530463204942025),(196,14362001472),(200,107598382910851810972770309),(202,1121515618522071112),(203,51177306242105847302383458256748167174),(204,12953313437),(206,125905692565544),(207,125905154768936),(208,959370085729984564),(209,12483698728),(210,125905692565556),(214,1026915284114505769),(216,13893116063),(225,128108607766600),(227,262463237633895815541051154436),(229,127005875298344),(231,9335151503865624060082),(235,262470492369558262365773406226),(236,1035927981061619753),(238,105565330513961),(239,3657466509564609364549745778244066718161322025),(240,138552828133500),(244,136905573966025),(245,8322211925),(246,11474370266437979136041),(248,905329638645047431),(249,3837138962656105070600),(250,1139547610023633089),(252,139103859024055),(253,909375),(254,238047019130897),(255,136352328237097),(257,1130533264211607716),(258,9150598488138068517021),(259,1031448023216292015),(263,127008694149313),(264,767554863252613549362604507166),(267,8781695134059420057773),(269,12483674284),(273,13134550210374361554989),(274,1499308),(275,1044961021927202980),(277,2150190453584401461496005454520324),(278,28412966809700322802835487),(280,3467936037169352932579636176921313463501062175),(289,1576312652513779742),(290,15503728817),(295,31435871780660140451487751),(297,16711688244),(302,14698340511),(304,11879686184),(307,14610298719827592028177),(308,89464348029149190027550728),(309,1387177408666705956),(314,1098981124422737972),(317,7674633752569565028488),(318,1396148323769294879),(320,136904567357641),(321,15638241320),(322,7637744768021773295756),(324,15638257704),(325,12953460776),(326,11879456808),(330,906280311418238056168472035369),(334,74961702814827059572834389),(335,12282388532),(336,12550823988),(337,103915459944500),(338,3813849396698078768660245977389816738876809220),(339,12953509940),(340,1531277205459083332),(344,76473745600614878980382772),(345,1098981675118133300),(353,8449626711987856973876),(354,16711606312),(357,1008923972664475713),(359,136351656091689),(360,106115557072948),(361,54500599432166288004794450710660235282),(365,16712114228),(366,16710533160),(367,16711688232),(370,8707732500884695056524),(372,1261048032200564767),(376,14905446623357811671084),(378,16980549684),(382,138555176222816),(384,1044961022799355956),(387,125907840344228),(389,12819202207),(399,106115557081140),(400,106115557081245),(402,1116958684795822145),(404,1071984268623208631),(405,16443416628),(406,106115556941876),(407,127008962355252),(409,16980123821),(411,16443547700),(415,75564984988835240177492022),(416,76169410960153049849495605),(418,14905446628856175190060),(424,1013428677374386333),(425,106389051217826614702506001),(426,106115691372716),(427,123708816744605),(428,134698496884788),(435,12819292332),(438,8560081975004241395749),(440,5903674262249337397300),(443,138554371768461),(444,84633957858870502701211679),(445,869298092913451057),(446,136904567349449),(448,116560446799925),(449,16711606324),(451,9150598488138068492316),(456,262474421489161483201370275844),(457,32039670540121858879045636),(459,188022327492687),(464,139104865665144),(468,13134536697924534214661),(475,1099004218328064201),(478,136904567431381),(479,11363464595622852960301),(486,1026937276696404100),(497,807160482324201356930176049158),(498,1031448572635545640),(499,163281637924902),(501,9150616450848994435111),(502,869298093988085920),(503,118761685926023),(511,1035945575462789254),(512,1126026365042745478),(516,1121512867729408064),(519,99135754595077822269685767),(526,13134568225872583925796),(528,28412966823211121684848671),(538,15100780689),(539,1116998818513469492),(543,127007083511974),(544,123709488275508),(547,127007351972033),(550,1135034664748851407),(556,15385052987366054699085),(564,116561655931021),(565,139104932864213),(569,309516143387834301619544260616),(570,13208337187768711651407),(571,136353669906485),(574,128108205899966),(584,2398324448454615752712),(588,16980041780),(597,119688268305299409180672066),(609,11964390762045099975159079520547422212),(614,1139547059529613432),(623,138005085618389),(632,16644751446),(633,1433759),(644,12281348136),(646,30226134187202777844858884),(647,12952436776),(651,1121521665835827272),(652,1794238),(655,1860034479557951543),(658,13134545706772720951337),(661,8486511133003174191143),(663,1040457422366949576),(669,1135017063770292289),(677,1135023660840157249),(678,3837359664329499680776),(683,15503843518),(688,3837283095438514454536),(689,1071984268555976849),(692,9298113876332685008950),(708,1035942826683719814),(710,16980295766),(712,564565040962561218605871243316),(715,13208364209366677250121),(717,1117015861279785025),(718,1062977070777794724),(721,7221379655909367276171702131302441),(727,7896071240446439505981),(730,9187528011130022199486),(734,936861435589664925),(735,99135754568063921825587208),(750,2398355982998258835464),(751,12101951378110745747497),(752,118761551192116),(759,136902620020800),(760,1121512861085466664),(761,1022631564349997865390546788393),(763,16712015912),(765,12101528030948740333609),(766,93997819861729392307134505),(769,136349911810133),(770,6896593732291355463455466140115026),(773,15436906723),(778,201218077605934),(786,9187523500932317577288),(788,136904298913952),(790,103914520420404),(792,127008962699471),(798,136903559790678),(802,12953559197),(805,62870046294222966287826996),(808,139103657705574),(833,1040457422366900417),(836,797224555756265524),(838,1139516270854783028),(842,783720903834050612),(847,257519336601526065335468851208),(865,153934379606033),(866,16980476092),(868,1540284404713701407),(883,1787965337157812228),(884,2109551357672841624852033526038545),(885,116556286443604),(886,1823994134176776196),(887,1842008532686258180),(889,126034501659974905484714052),(891,3383607),(892,3547445),(893,32521845915531629119176253086813916266607652749348),(895,136903559659584),(904,3514649),(905,3547417),(907,125354795368501),(908,15973490847),(913,3252517),(915,117112150016204),(921,120410818732189),(922,3481897),(923,3547433),(924,1769972931565568044),(927,9298190405637694103591),(929,8560194582591139094664),(931,31133566403654604560826376),(939,3416373),(941,188022327394323),(942,62870636653085369849487502),(946,3547447),(950,9298203975272059240620),(961,32644797613767974040477737),(964,1860038328989442086),(968,3252551),(972,3449161),(973,3481929),(974,3514697),(990,31133566511758590756855849),(999,1135043453593067585),(1004,11678351519),(1010,3514721),(1015,3514711),(1020,3481959),(1026,11953868506667541897220),(1038,1032507282617047744532183425065),(1043,1396151622304055327),(1047,2072820),(1050,3121473),(1051,1117012568181407864),(1052,32644834507279760959545349),(1055,2072825),(1057,1013427027637182621),(1063,1396151622304153631),(1069,1581228),(1079,869299194304897169),(1086,255046176679795866753950859272),(1108,106115489849489),(1109,7416370328338242347144),(1115,12101519022650443767849),(1116,1540287703718486023),(1117,12953534641),(1146,15237474527328594223145),(1167,153933708501000),(1183,14698561690),(1185,1116972980930379896),(1209,7674633752569565028492),(1219,123155772080213),(1220,3837283095438648672264),(1228,13208364209366676987945),(1230,127558852550839),(1233,188022797295701),(1235,841831266642862133021472489478),(1236,3416421),(1237,423386198426517512),(1238,436896997308620808),(1240,3383639),(1246,1949907),(1249,154487692648533),(1251,3800452665380647993351),(1253,170428463505461),(1258,9150598488138068787264),(1264,16980541628),(1266,7010555477762455625873),(1267,15385147564608570695757),(1269,10920936402533539455012),(1272,139104932921560),(1273,136904768757973),(1275,16778797215),(1277,16779108542),(1278,3416405),(1279,105563585945664),(1280,3837215527698396659729),(1283,16711852233),(1284,16980287693),(1287,136905573982409),(1289,139104663568468),(1291,262470492037476332793191841836),(1292,123709488275654),(1294,3210116313280856645670),(1296,136901479456832),(1299,2072805),(1302,123709555343393),(1304,1121524412534521910),(1307,3383655),(1308,3948067158065498464297),(1309,7563957791725995540620),(1317,2072814),(1320,1387141674270367780),(1325,136904567431369),(1326,1035951067986968641),(1327,1121522216464916676),(1329,107598124629397786098835497),(1332,864791192402665526),(1338,954868682508214356),(1341,3468379737511575330854),(1344,127557309030589),(1352,16711868629),(1353,1116971880478416927),(1355,15237573608719084118071),(1358,15503728799),(1359,18790744069),(1361,1139538264443338916),(1364,9150490359409638965264),(1365,15201058422391413899296),(1366,71333560125763489279221905),(1370,468430991934283783),(1371,105563586043937),(1372,279253416017133576),(1375,3837138962656239288328),(1386,117658213859381),(1388,12101951365465422479368),(1389,812162418105464728020863991816),(1392,153936527171616),(1402,123709488275606),(1407,11363649245956488470569),(1408,8560226109437931724809),(1410,16711983320),(1412,10920940906132697063462),(1413,15237506058024617959494),(1414,100066027806774),(1420,9150553435095270719608),(1422,109960826789897),(1426,267426484283635815526437519368),(1427,16778715295),(1428,31435281412784490321313800),(1430,1121524414547656776),(1431,1071983720074371111),(1432,1139528367697477686),(1436,123709554925713),(1438,1035945576267300947),(1440,1071983718196297894),(1441,2048231),(1443,13208332683068297371689),(1446,15238136561972449828934),(1450,67707225059972261620408361),(1453,222655534047238),(1454,13208332683068834390054),(1456,8781587041620981964945),(1460,1556652),(1461,9298194926832661831741),(1462,9298059818841827450941),(1470,7379517371482253041727),(1474,222656809418758),(1479,2150190453584585897409895756611588),(1491,170428463505427),(1493,1949923),(1494,106115690315806),(1496,860217767947927560),(1500,725166955476254736),(1502,108202698242201285109932073),(1503,108202698242202934377373737),(1514,1031444175731146949),(1516,153934379614215),(1525,224855832674310),(1528,1117012568382709880),(1529,15503646879),(1530,15101190304),(1535,869298093987979421),(1536,1892542),(1538,89464237222577361335427080),(1539,1540284404713824287),(1540,216058464477190),(1547,3099395317541934088198),(1558,127558852591782),(1559,2040039),(1562,3800358072196891148295),(1563,1540287703248683081),(1565,1892571),(1568,1409183),(1570,3791296842547965798876687812898302277837701124),(1571,4501446954581060010003),(1572,309517049787064624808829927430),(1579,153936527368209),(1580,136905573990601),(1583,170427993604115),(1585,16778649759),(1587,1396151622304178207),(1588,117658213859413),(1589,107599010100150317097787460),(1591,1099002018566676690),(1592,906280311455140562511805857838),(1595,421967749342159459622661963987299036446724),(1596,215511728767022),(1597,1265568125979082825),(1603,16980590821),(1604,1026943868732211265),(1605,136904567349461),(1613,136905574064329),(1618,1013428677374091409),(1619,136904567431383),(1621,1062977070509400240),(1625,123709488275616),(1630,1121520015763562653),(1632,15235457220),(1637,153935990218760),(1646,15100805201),(1647,16711950537),(1650,1860038328989499447),(1658,15101255881),(1662,178283314408939000453610389508),(1667,12027736547755672788998),(1668,123709018349725),(1671,1695934),(1678,6936718953624775114885),(1679,3800466176181677662239),(1682,139104060186781),(1685,136904834859108),(1687,16980541633),(1690,1139547607807819828),(1693,1400686560898859058),(1695,116558702215221),(1697,14228357173),(1699,153938137784337),(1701,11474370266987869519910),(1705,123709554950289),(1706,119687567288493311217205314),(1707,15101239497),(1719,1396172513494884393),(1726,136349911810101),(1735,11363649245956354228265),(1741,12544348975607361216585),(1746,139100905988253),(1748,13208337187768711503919),(1755,9187455929888497270838),(1772,9150454358652784410640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755667 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22e429c835319f9 0x2a7c077854f0062 0x63c528403182a2 0x272c1a78c770636) (w 0xc43e4876504fa 0x30c08b87550fbe 0x262c05d810b153e 0xa4c06989670042)) (q (w 0x227c0a889971282 0x264c01c8403012e 0x2422018c00712ea 0x20da018c031021e) (w 0x55c223812f1876 0xc4490828b0072 0x1fcc0fe885c8063 0x183c1aa841d0202))) (q (q (w 0x305a080cd250666 0x149420e88b90c22 0x1c2c38489a91362 0x97c190410b8316) (w 0xd54147886f0ca6 0x2c4057807706ee 0x2174256828f02de 0x42c07786c30092)) (q (w 0x32c43f8101133e 0x4440c589090186 0x34c4b380211316 0x153c0a889211326) (w 0x1c4ba8097113e 0x2be01880390806 0x70c4ce82cf0061 0x248401c8403015e)))) (q (q (q (w 0x1a2c3cd8ada8063 0x11cc077898b0e1e 0x10d4393848b0262 0x2fd44a080e50aee) (w 0x21fc0b9895707ae 0x267c00389750196 0xc44c0892100fe 0x342443f403988ee)) (q (w 0x217425789210196 0x25c44f8039029a 0xe64c980311302 0x248401889810022) (w 0xec01c4011859e 0x11da008c9210022 0x2604065887f1086 0x4600889210062))) (q (q (w 0x1b640204031823e 0xe600380111302 0x4fa01dcda513c1 0x34c4b380418e66) (w 0xd5c00e407f8072 0x1fc6be409786de 0x16742458ad880ff 0xa0c013861b033a)) (q (w 0x25041eb84731316 0x30ec10b8c2c815f 0x264c14481cb0c5e 0x24241128261015e) (w 0x1c3c37b879b18ce 0x444ab8ccb0e12 0x2be05d800712ea 0x25405784350261))))) (q (q (q (q (w 0xe46be807f113e 0x177c10140af8022 0x12c35588368163 0xd0c4c58d0f0d9e) (w 0x2174137837f180a 0x21fc0698967086a 0x1c4439a877d0196 0x227c04a82e90e1e)) (q (w 0x255c057805f00fe 0x4405d83150072 0xe66ab89808023 0x4406989670062) (w 0x153c0cc889e8023 0x133c509803a8063 0x1d7401b809a8077 0x2074398403780ee))) (q (q (w 0x20fc4bb404b980a 0x27c16a8b3080ff 0x25a461786511292 0x240a04dc07f03d6) (w 0x2be617891b05aa 0x2ee285828112bd 0x4400382df1229 0x3944f982ca81cb)) (q (w 0x1c4ad807f0bee 0x1c37f40e58022 0x330452f41018022 0xdbc687800b17aa) (w 0x1b64080410f84ba 0x446003801100fe 0x12c1378b3910a9 0x1744283807f062a)))) (q (q (q (w 0x1c0088c2f12de 0x17a44b6805f15aa 0x4444b5810113e6 0x394003801112b6) (w 0x394503894a81cb 0x34c003801112b6 0x1c328899481cb 0x242a080c011185e)) (q (w 0x248a088c011107e 0x4416f8011107e 0x46616f8010822f 0x1af208dc83f0021) (w 0x147c307869d1066 0x18d41a1864f0d96 0x1574229800b1a1e 0x40c425411f9aaa))) (q (q (w 0x1f62093c04900b6 0x1b9c279811f04c2 0xf5c2fb8c351356 0x33c07282930022) (w 0x12845b0411f8186 0x18c00583ff0c6a 0x574425810300d2 0x446178007028a)) (q (w 0x1bdc10840638e66 0x3bc08f87090636 0x48c399812700c6 0x21ac149891d0806) (w 0x44617891b0196 0x2944146836c80c7 0x6fc37c884b016a 0x12402d80570366)))))) (q (q (q (q (q (w 0x1b244d68a7b0f92 0x30c031888b0a9e 0x246c48e88f307ae 0x17c40018119122e) (w 0x17dc0728c2f058a 0x244a02bc1170022 0x18e02a8911140e 0x244a02bc01100ae)) (q (w 0x17dc02b811913e6 0x2a8a02bc0d30022 0x217a05acc870cde 0x40e024805b0206) (w 0x1f6415e821d0549 0x13cc37b89b10a3e 0x1ccc08180ef0e12 0x8b2081c99b07ae))) (q (q (w 0x57c08188a10a9e 0x33c08d82fd1102 0x40406583d70526 0x40602b80e50022) (w 0x404030c06112d1 0x442fb80070806 0x1a040ca869a8203 0x40409280110bee)) (q (w 0x1b6402b41018022 0x2d740df82728207 0x1fe41bf8c57032e 0x1d843ba87090eaa) (w 0xf5c1a289cb0a3e 0xdfa08bc293186a 0x1d5c3ba82af043e 0x213c1a5875f0dee)))) (q (q (q (w 0x45c10e8c41112e 0x30d460486ed0e8a 0x25f406180cf0526 0x2c31a85628233) (w 0x22c399828d00d2 0x21dc08c81450156 0x17dc065810312f6 0x4461780e50006)) (q (w 0x2532034c057062a 0x440348a070db2 0x152c4ae406980ae 0x15c08086b100d2) (w 0x22e340882e80d3 0x23fc36c80690221 0x52034c05700d2 0x17dc003811313e6))) (q (q (w 0x27ca00ac4030022 0xdfa080c0110bee 0x147c3ba8755077e 0x40c1a18b688207) (w 0x1bb43a28117043a 0x30d406780c31812 0xf5c4b183150526 0x56c21a88528207)) (q (w 0x258406588730206 0x15c00a82fd0202 0x156c0088c2f0006 0x41200ac0e500d2) (w 0x40e0348011107e 0x10b404280470801 0xdfc0c1804904c6 0x1c443ba8a511996))))) (q (q (q (q (w 0x1d7c3b186f70eae 0x199c449884f0696 0x1c6a1869b197a 0xc541498c2f0bee) (w 0x12a4008850b00ae 0x5408181011292 0x142c2548a2d00d2 0x4400a81011292)) (q (w 0x40447d401580d2 0x441628069002a 0x37448d401581a6 0x11e0088c2f12f6) (w 0x23cc47f81f51661 0x440038047013e 0x15d2023c01501ca 0x1a60a280578a0e))) (q (q (w 0x772042c05503b9 0x1a0469740dd86ea 0x2614113800a8203 0x6c428c81831a56) (w 0x226c135834315fe 0x2742f989cb0422 0x1c243ab86f701ee 0x246c4c780150e16)) (q (w 0x4461789030526 0x24403c8a3a813b 0xd9428c83210016 0xa3c44d8bff0362) (w 0x2b8442c814502a2 0x32c43d809d1a8e 0x34c4b0810100ce 0x540088c2f1236)))) (q (q (q (w 0x282404d409181ca 0x26e2018c2f00ce 0x2f54279866f0069 0x26ac5188901067e) (w 0xf5c02f800308e6 0x2eb428c800b0136 0x27c68f88890362 0x1c00880e5002a)) (q (w 0x1e743f78000806b 0xc82000c5d10ff6 0x22a403c84a712e6 0x5740ac884910d2) (w 0xd41c0409b828a 0x6c428c800b0136 0x347c4798889175a 0x540728091013e))) (q (q (w 0x3fc6a98108806b 0x21ec04e850702e6 0x25ec06980cb12c2 0x11c03384031236) (w 0x4461780e5006a 0x11cc4804091802a 0x23fc00183bd00d2 0x19c048809f0702)) (q (w 0x446178035008e 0xd600a805f01ca 0xd2023c6d900cd 0x44042801501ba) (w 0xad40574035802a 0x2542042c011006a 0xcf40144091940e 0xa630b80110d8a))))))) (q (q (q (q (q (q (w 0x26e01a82d50021 0x17a44d48a631269 0x24c42fd89f30f2e 0x54072838f072a) (w 0x42c077409d8022 0x17a431240dd8186 0x40628b80f78042 0xb54445810f1231)) (q (w 0x165c2a686148207 0x2c2298d550002 0x222c12e836f1a1e 0x3024373880b05aa) (w 0x40c43e81b7037a 0x102402f80cf0186 0x347c2e88011006a 0x28840728015010a))) (q (q (w 0x2432000c0350022 0x216008803505aa 0xb5448b83bd1231 0xd426f8b268207) (w 0x42600885070d02 0x11cc0a28d5302ed 0x27cc0fc82fd0212 0x40c04d89170a0e)) (q (w 0x10240428001015e 0xad400a80e500be 0x440318011006a 0xec03a400181a6) (w 0x30bc4b080cb10f6 0x18e00080350022 0x228203aca271101 0xd403a8029021e)))) (q (q (q (w 0x21e2014c011002a 0xd4014898d0076 0x18c36c8d1f0196 0xa607280150002) (w 0xa40bd85e900c1 0xd400880070db2 0xa62ad84030002 0x1be4134822b1b1d)) (q (w 0x16fc63840618e6e 0x4dc030879f0ffa 0x33c37786ed1026 0x28e406181b7037a) (w 0x17c014857f10fa 0xf5c00a85d10002 0x2b82014c0e500c6 0xe3c2fd879f0e26))) (q (q (w 0x3940af80630052 0xba2014c001002a 0x25c44d881d0e16 0xbf4065831510f6) (w 0x141c02789850b8a 0x25844bd83bd13e6 0x40088035185e 0x225a027c029002a)) (q (w 0x1c5a031c3bd021e 0x18c4bc8899012e 0x18e0088029006a 0xb4c32f824b0b61) (w 0x28dc585879b186e 0x15542a980c31362 0xba44d587090e1e 0x17c0008063029e))))) (q (q (q (q (w 0x13c1eb80150ba2 0x25c69f406381ca 0xa4031895d006a 0x2c2c0a9822480eb) (w 0xba44c487090916 0x17a403a8893029e 0xd4003806302f6 0x17c20180010022)) (q (w 0x13c1eb80150ba2 0x17c239406381ca 0x16f43cf85de80eb 0xdd4067834100c2) (w 0x28e402f887d0ba2 0x21dc253807907ae 0x5140ad805710ae 0x282417e831500ea))) (q (q (w 0xdbc12e8d0f0016 0xd4003858702f6 0x13c03180cb0806 0x39400a80010052) (w 0x5c6a940618022 0xc54025826f1082 0x2184283803b05fa 0x17c0008035112e)) (q (w 0xbf200bc011002a 0x5c0a784730116 0x161c065817b00c2 0xd4008800700c6) (w 0xa402f84030002 0x39402780150ba2 0x5c04e8928802f 0xca200bc029009e)))) (q (q (q (w 0x5a014cd0f0c6a 0x2444b0401781a6 0xec29d404b985e 0x5c50380cb10e2) (w 0xee0088001006a 0xec08d86d903c1 0x214201dc001000e 0x207438586c31672)) (q (w 0x42444880cb10e2 0x27cc0fc82fd062a 0x172c503894d0a0e 0x12c00080150202) (w 0xec0088035002e 0x1d5c4d486fa809f 0x1c2c2aa855304ca 0x62c66580dd03e6))) (q (q (w 0x1860a7857f0b96 0x18402c8ca510a5 0x78459388931a86 0x2ec34d89f10cce) (w 0x25244ae850b0952 0xec0278929165a 0x5407280070096 0x5c0008011006a)) (q (w 0x25da000c00501a6 0x129400740078b1a 0x155c01480f2801f 0x4629785db093e) (w 0x2d0a00ac3070015 0x17424f8017818e 0xd6028840e8053 0x2f5410d800101b5)))))) (q (q (q (q (q (w 0xcbc318800907ca 0x2600083370b06 0xb7201dc0010a1d 0x322c4cf404f8002) (w 0x1460008087000a 0x176002899f0742 0x172030c09f1325 0xe0c0334063809e)) (q (w 0x1fc617802112b2 0x4031805100ba 0x14441f805c80a3 0xa440c1812a80a3) (w 0x147c59782be80bb 0x46008899280c7 0xafc15d81b505e1 0x1d636c805080cf))) (q (q (w 0x260403a850f1241 0x68203cc001000a 0x28644a185891502 0x89c004801d07de) (w 0x1304010819f0506 0x25d403c84f90106 0x2602004c001000a 0xec490408580ea)) (q (w 0x2461a1801c8117 0x24fc15082f90255 0x18d4021821b0e4e 0x12bc01386550c6e) (w 0x1c2462b885d051a 0x244ab83d70a3e 0x67c11380910042 0x400280790506)))) (q (q (q (w 0x24601489928013 0x1e400282830012 0xf8a004c0050116 0x12f462f875b072e) (w 0xad400187910dce 0x14220808480f3 0x1744f540858002 0x1c3c37b8735057a)) (q (w 0x3bc00081bb0e12 0x17c0cc889f02a2 0x21fc19684411302 0x176c01e405d8002) (w 0x214490805d1326 0x1401089570012 0x2f5433782c2807b 0x27dc62085190016))) (q (q (w 0x17600083650362 0x16b439c83d518f1 0x27ac330821f177a 0x1bdc51b8735057a) (w 0x1c24387834f069a 0x227c48f8ab9157e 0x14436c892100ba 0xf40ac805f132e)) (q (w 0x844ab85d10376 0x1b4a01ec009000a 0x47431780f30d56 0x2415a803d1326) (w 0x260201ec00512ea 0x25d4260803d18de 0xf60008005066e 0x138415a868303fd))))) (q (q (q (q (w 0x2401e809f1326 0x26002802112ae 0x20c06f80e70025 0x242201ec4f915ea) (w 0x400280090a12 0x25d401e859a80bb 0x14400280091212 0x240028909016e)) (q (w 0x1e6c058403d8002 0xba4384870f169a 0x227a041c3d70ba2 0x69430d8083011e) (w 0x255c01e805d044a 0x242405e89930042 0xf600080050012 0x2da02ec001054d))) (q (q (w 0x140048909007a 0xf664580098002 0x25aa041cb050011 0x24041850700ea) (w 0xf40c44075807a 0x94c48b403d80ea 0xb7400440758002 0x1b6407b40838002)) (q (w 0xf40418051013e 0x1441de8a5d0012 0x1ca042c009185e 0x240428051077a) (w 0x27c129891a80a3 0x30bc01085ef0106 0x14401e80010012 0x8412988f28043)))) (q (q (q (w 0x86000800900a2 0x401083830011 0x8600083828013 0x4180867701ad) (w 0x40b1864a807b 0x1b64043899e80a3 0x401d89210107 0x40028082810b)) (q (w 0x2174454889e8107 0x216a047c15d02a2 0x2ec4367409b850e 0x2fc442e86ab00b2) (w 0xfac04d8093095a 0x24e000832d011e 0x2ae41a18c010019 0x255c02f832d011e))) (q (q (w 0x1a0c030408f8002 0x255c28a808f12ea 0x20c49083eb0126 0x2424004855b010a) (w 0x244b38603000a 0xcc00c4061800a 0xcdc1db83010616 0x186c55640198002)) (q (w 0x3104344862d034a 0x2451389688067 0x7ac1be807e8107 0x2d2041c0610106) (w 0x17a44b480858562 0x2562047c0010012 0x2202049c001010e 0x228462080cd007a)))))))) (q (q (q (q (q (q (q (w 0x17c043873f0922 0x17a40af804f0126 0x248a043c001011e 0x412980871a6a) (w 0x21c042890a810f 0x1842f480090106 0x18d436540838002 0x21e0048a74810b)) (q (w 0x6434a866f18c5 0x14342b640198002 0x1f7c06880c50552 0x153c03789c70f72) (w 0xf400c888b02a2 0x6ec1be891513fe 0x14d436c891b009e 0x17a46178587010e))) (q (q (w 0x154534840300aa 0x21e04180610806 0x182047c00104a5 0x222a049c00105ba) (w 0x54455b884b0066 0x2b2019c00102ba 0x27ac052821f0e46 0x1c3c06886f70e6a)) (q (w 0x17c5708abf0e12 0x26e00085d10376 0x3104066803d10d5 0x24c019809b1116) (w 0x17bc489891d1236 0x20c61785870db2 0x1842f48087011e 0x20c0478a690012)))) (q (q (q (w 0x7ac03f403380c2 0x194035801280c3 0x1ae002896680cb 0xb4203fc0010545) (w 0x415940838002 0x24e00082da810f 0xcaa04dc00105e9 0x419b409d8002)) (q (w 0x2be000829e814b 0x692058c0010541 0x41ac40b58002 0x2ee000831e816f) (w 0x2fa05ec001086d 0x407a40bf8002 0x31e00085908187 0x18b2065c0010bc1))) (q (q (w 0x404640cf8002 0x34e0008688811b 0x1a5206dc0010d19 0x424c40dd8002) (w 0x396000830081bf 0xdc2073c001065d 0x413a40f38002 0x2ce00080b281eb)) (q (w 0xfa07bc001033d 0x4284403f8002 0x40e00081468203 0x4aa021c0010085) (w 0x40a041098002 0x35e00080d68217 0x3aa054c0010151 0x405040eb8002))))) (q (q (q (q (w 0x28600289808003 0x43e6208bab01c9 0x44644b80ab0921 0x1cdc11e82631611) (w 0x16b443b87fd00fe 0x18ac234857d019a 0x2d430d80b301ca 0x17440888c41021e)) (q (w 0x6ec507894d00be 0x2940478917009e 0x25ec2f4800912ba 0xcc0028981185e) (w 0x146405a80148167 0xd2c44b80191a1e 0x215a00ac5e90686 0x1b0c024839f0e86))) (q (q (w 0x14fc121811109a6 0xf462287dd0032 0x3440628beb1346 0xf7c4fe87110fde) (w 0x1d7c3b183d107ba 0x253400a82bf143a 0x21dc02781bb013e 0x25f40018587019a)) (q (w 0x12d4617897b0bd2 0x1d4004803312ba 0x2604059806112d6 0xcc004895d000a) (w 0x86c00d8042802b 0x29401e80f50346 0x259c301828301ee 0x546538009000a)))) (q (q (q (w 0x227c04a84908033 0x329c0ff80188037 0x1332021c375002a 0x2ce00481e1107e) (w 0x372072c11512b5 0x130c1bf40dd89e6 0x314388877501de 0x4cc3b186f701a2)) (q (w 0x197435a86a10576 0x86a087c1c10696 0x12a401381a3040e 0x259c066838701ea) (w 0x3dc00480a5009e 0x1c4c62b8024804f 0x264c1c38c370f92 0x255c25a8001019a))) (q (q (w 0x9c027896712ea 0x81444f40018012 0x134a07ac34b004f 0x374255801b1602) (w 0x344062803d0dce 0xf741ef875f13fa 0x3d450e82bf07a2 0xa40668993070e)) (q (w 0x265c4ba84b507d6 0x4059800912ce 0x17ac0c084a90bd6 0x27c0084029814a) (w 0x2252008c97512ae 0xf406e40f58bba 0x244ad8c69007b 0x22541a580f481ef)))))) (q (q (q (q (q (w 0x25bc02f81bb01ee 0x3d62f48c2f1296 0x53c55c84351639 0x21c401e889116fa) (w 0x6ec072809f019a 0x312426940f78012 0x147c0dc8ba703ae 0x15542a989fd0dee)) (q (w 0x108438587091572 0x226c174834b029e 0x17c066887b007a 0x5d459e86eb12a2) (w 0x30bc2f480f501ee 0x2cc00080290022 0xc0048043000a 0x140454001802a))) (q (q (w 0x18ac6a58d6e8053 0x15f436786cb0686 0x255c2d082030ba2 0xb944c980fd08d2) (w 0x39c143861b0106 0x24841f5885b016a 0x2946538019000a 0x6600080150012)) (q (w 0x10e4ba809f12ad 0x20e48d8c2f13a9 0x13c04f8a5b0bdd 0x22e0c4800913aa) (w 0x27c02a829d12cd 0x54002808b0076 0x2400c80010312 0x17ac02a80908117)))) (q (q (q (w 0x23c00840918806 0x22c04180910076 0x240008019000a 0x31ec1744001802a) (w 0x2c32008c8fd1112 0x23cc25a8011007a 0x240c04788fd1b6e 0x17a4653804f160a)) (q (w 0x23fc0028909185e 0xcc004800111f6 0x4617e899e8003 0x56489808f12cd) (w 0x660f080610999 0x259a019c63d12e9 0x2401dc0050042 0x35c30140098002))) (q (q (w 0x241128001015e 0x2004c0050002 0x2482000c0090042 0x38c009400980ba) (w 0x88c13940138216 0x20e000808c807b 0x13bc1e885fd057d 0x34740d6408b8376)) (q (w 0x296002898a8123 0x2ce43f80cd12cd 0x214c13783e71611 0x252431481bb02d6) (w 0x71a05ac9670dd6 0x279c4d340d784d2 0x33742b040e393fa 0x6b2073c3a500be))))) (q (q (q (q (w 0x4840548109046a 0x31c33c8001013a 0x40b986451086 0x404880868153) (w 0x22ec14380b101f6 0x19140b681650716 0x2c64e180ee8123 0x136058804d1709)) (q (w 0x30bc04f808f1235 0x3d635b8b24818f 0x73a052c0010149 0x364081800b01b6) (w 0x169430583750136 0x30c0008975133e 0x267c00f8005133e 0x36636c809b800a))) (q (q (w 0x25d406c8cf50141 0x13e401640db800a 0x28406d85a50982 0xb6002897501b2) (w 0x123c4d4802b01c5 0x12442b0870b0382 0xe942e4805b18ae 0x265c0528025029e)) (q (w 0x36c4ab809b1212 0x284002802d00d6 0x26f4009402581b2 0x3740058635010a) (w 0x227c05f806d06ae 0x25d406c80a1004a 0x1401680b3000a 0x26c36c80388027)))) (q (q (q (w 0x311c0294025800a 0x48c4cb801b143a 0x6441c8402b8696 0x147c07089a90b4e) (w 0x9b41bf87750eee 0x34ec427402d8afe 0xb401cc1330532 0x1acc29f86b70056)) (q (w 0x12d42bf86bb0a62 0xae4cb834b029e 0x1241e889fd0c09 0x209c00d8a1d0ebe) (w 0x6e1a58123096a 0xb618683170265 0x9b435e883506fd 0x43c01680390c26))) (q (q (w 0x100c2bf802b0036 0x12a41a5814f096a 0x1ac0ab80d91302 0x26c4cb8909004a) (w 0x4c0028003014a 0x1c41bb8caa8037 0x6c42e8aa9051a 0x33443f86b102ae)) (q (w 0x260404d802500d6 0x9c000800501b2 0x33443f80d91302 0x14270802500d6) (w 0x1d2c01e401b8026 0x21fc18c8b5b06fe 0x1fb462b885d086a 0x147c4c087750e12))))))) (q (q (q (q (q (q (w 0xc0a7834b0db2 0x6fc55a809b0afe 0x172400983d702c2 0x2424052801b12ae) (w 0x16c2394025800a 0xc94083402782b6 0x9444f802710ba 0x4c002801b12ae)) (q (w 0x40400180a50136 0x6e1e8843e8027 0x18bc0508a4b0f9d 0x25d4009899300fa) (w 0x960028325000a 0xa2461d800f002d 0x144c980251302 0x13c014804f0026))) (q (q (w 0xafc6d480f08027 0x14200bc0130376 0x2802012c4ad00ca 0x2ea013c01304de) (w 0xa6454816904f6 0xc92015c0830025 0x29a016c02b140e 0x351c42e816f051e)) (q (w 0x264a01cc0130c8a 0x13ac00dc1b30036 0x1c244d8878911ea 0x4c50380310072) (w 0x42f1876c8063 0x107447a87ec8073 0x184c0c380391326 0x4c4c586b1043a)))) (q (q (q (w 0x172c63540398002 0x341c4028471092e 0x13ac273856d0cbe 0x1d8c4d487ef0fca) (w 0x153c01c80ad0ebe 0x1ecc42e828f132e 0xe600080131316 0x14f401c8029113d)) (q (w 0x20f43c587930dba 0x12425680c90dde 0x3bc42e80c116b6 0x5646a38bd9153e) (w 0x281c490803110fe 0x6c36440298026 0x26c42a7806f11ea 0x184c3c1401b8026))) (q (q (w 0x172c2bf80170446 0x6c44f8a9d1326 0x1bdc51b801f133e 0xa438587091352) (w 0xac001802d1242 0x4c503898b132e 0x1450389090002 0xa60f48980802f)) (q (w 0x5e04e8005002e 0x1b6450380df133d 0x22016c017000a 0xb40144009940e) (w 0x27400b80050012 0x4c00f808c8013 0x34c01140178002 0x5c29d401f82c6))))) (q (q (q (q (w 0x144ab894d0bde 0x8e6ab80098012 0x32cc2da83ef01d1 0x27434d84c115ea) (w 0x3e2014c5070196 0x2042016c013163a 0xdfc132861516b6 0xb40b8887116da)) (q (w 0x2efc4cc8b4707be 0x1bdc39a87f90eea 0x2df40a788270ec2 0x6ec2e589251122) (w 0x4009894f11f2 0x5ac0138850805b 0xa44a58575005a 0x11ac02585cb0376))) (q (q (w 0x253c00289570a0e 0x4c01188f90012 0x144ab40098002 0x8c00485ef0053) (w 0x2401080288013 0x20fc2a540098046 0x244c285895d00d6 0x2524049805518b2)) (q (w 0x232004c00900d6 0x8e0008013064a 0x2340118c2f008d 0x4c00080090053) (w 0x444617852a805b 0xb4018c8ff1302 0xb6009800900be 0x17c01680170061)))) (q (q (q (w 0x5e0098009000a 0xa600980010051 0x2a444bd809f12d5 0xa447f8981185e) (w 0x2400280170186 0x844c040178026 0xa401080228053 0x2d0200bc017000a)) (q (w 0x1bc67281b30686 0x18bc07783d10e12 0x264c0a8854f135a 0x13844848043113e) (w 0x31c00940238026 0x222468f89028053 0x8c0098c2f0052 0xa6009840300be))) (q (q (w 0x264c1b284df13f5 0x242402189210a26 0x4c01584e1013a 0x23cc04f891a805b) (w 0x30bc04780318026 0x100c0158029005a 0x1d44c04029800a 0x5c00480050052)) (q (w 0x17401089208053 0x5c014802b800a 0x4c04f808c802f 0xa600286eb0002) (w 0x5ec016c4e10119 0x1ac4ae802911f6 0x40048403002e 0xd0c03140178026)))))) (q (q (q (q (q (w 0x18bc5a186d10cde 0x17c0a784908053 0xdfa01cc0130376 0x28dc3bd899903f6) (w 0x9bc584872f0e6a 0x16bc0a2816b10aa 0xe444a80ff00ae 0x25b400385c90376)) (q (w 0xdd44ba88fd0066 0x1e000801301aa 0xa638486f70051 0x264c04a803381de) (w 0xe6009809f00be 0x19841d485c501ad 0x26a437b8735109e 0x332c38587090e1e))) (q (q (w 0x226c4c2814f0922 0xe461785070d36 0x27c0ba809d00be 0xca01cc0010026) (w 0x11f2019c9930172 0x9bc3be837f0686 0x5ac07788590e22 0x1a6c02b8b6b028a)) (q (w 0x1040198c2f0a0e 0x17c04f81130072 0xce0008013013a 0x41403484731205) (w 0x24044848c2f08d6 0x1406a80070066 0x4009800300be 0x209c31581ec800f)))) (q (q (q (w 0x2d40458893137a 0x6ec280800d0686 0x39461785c90afe 0x14375895f11f6) (w 0x24201800700d6 0x1e0008013002e 0x4402f84731325 0x262c4a0855b01be)) (q (w 0x3600080130042 0x10d4043808910b9 0x262c2eb809d00fe 0x21a019c0010026) (w 0x98c32982370472 0xcc43f831906fe 0x8404e803f015e 0x18bc2ad80df0022))) (q (q (w 0xd0c1b38c3b001e 0x1c4439a877d1802 0x2fcc44f8ccb0e1e 0x1406a8975001a) (w 0x5c004805f0042 0xec0098007007e 0x10c4c94007800e 0x100c018808f1212)) (q (w 0xa448f400d8026 0x1c64054889f10fe 0x30bc31789091242 0x3540c48005001a) (w 0x52006c01300be 0x5c004800d000a 0x1e003802b000e 0x4c000808d0141))))) (q (q (q (q (w 0x3626780068013 0x260449083250011 0x5667a8011800a 0x113200bc0f30049) (w 0x178c1944025884a 0xa625480990c5e 0x144cf80b7105d 0x42c1e685bc8057)) (q (w 0x3400e86cf094a 0x7fc009401d8002 0x1cc45c78b088063 0x1ae43798839018a) (w 0x175c1d286bb061a 0xce00380130afe 0x22dc01a84750725 0x26a44f387990b46))) (q (q (w 0x1de40c68a3713fa 0xdfc37487750eee 0x15fc42e826f0066 0x25044cb8993086a) (w 0x2cc10e85d7074a 0x1c01580051316 0xae000800d0026 0x13dc1f985bd0015)) (q (w 0x26f408583cd1632 0x30ec3178b43001e 0x2cc00e83430056 0x2484018803f044a) (w 0x1400a89570022 0x8c2007c001001a 0x172c03d8d6f07ba 0xdfa00ac013000e)))) (q (q (q (w 0x1df450b830d068e 0x1c442aa855313ce 0x1b0c05881b70e16 0x11402c826f004e) (w 0x265c1128435043a 0x172c01f80191282 0x227c4c580291326 0x1c2788005012e)) (q (w 0x180c000800d0026 0xc4007801112ae 0x7600380051242 0x27f43cd8d9b03bd) (w 0x1584385870f08b2 0x2cc04b889f06f2 0x100c1d285d700be 0x64018803f003a))) (q (q (w 0x2504008800f09e2 0x1449089971316 0x1c009800d0002 0x4c046894c801f) (w 0x5543a340118002 0x7c00580490c42 0x58c0698077050a 0x310406780eb0026)) (q (w 0x2c01388568017 0x6ec066811110ee 0x25ec47f83a50bae 0x30bc046805f12f2) (w 0x13840498a0f0022 0x840008013000e 0xb448b400b801e 0x4f400980010016))))))))) (q (q (q (q (q (w 0x3224030400b801e 0x4003800f0016 0x225c1a580148023 0x5a00ec97d0156) (w 0x9c42b801d02c6 0x2c03086d912d6 0x8400180110b96 0x1c00981bb001e)) (q (w 0x744c38006803b 0x3c00580610db2 0x1846178a5d000e 0x1cc003800f0016) (w 0x3c00580610042 0x1b645aa401d800e 0x2c03080110146 0x1c009801d001e))) (q (q (w 0x2c0308c2f14ba 0x1ef2008c007001e 0x23fc47e88f90ad2 0x18435880211202) (w 0x4400e800f0016 0x40068013000e 0x2c0308c2f14ba 0xa52008c007001e)) (q (w 0x1341a787f91022 0x153c0a880150f8a 0x172c03d83dd180e 0x1e200ac0070026) (w 0x26c454b826701a2 0x5743848abf0dee 0x4c25a8d4700b2 0x2ee400b401d800e)))) (q (q (q (w 0x54445801d1096 0x2ad40dd89ff021a 0x2474486802111e6 0x244448b857f0b96) (w 0x18435881490f7a 0x3c617891b1232 0x1c008800b122a 0x28a008c0010026)) (q (w 0x2c049896d1936 0x1c0098011001e 0x326c4a740178002 0x24c6178985013e) (w 0x400b8011001e 0x337c007401f8026 0x3b400340298022 0x21c421a88508057))) (q (q (w 0x4401480cd004e 0x7c01585cb0376 0x460098007002e 0x1cc4134834500cd) (w 0x1b9c25580e30ebe 0x3441e983d90dda 0x175c02f8b29018a 0x2c25a8061074a)) (q (w 0x5d400f82b50006 0x5c00780110d22 0x254200fc0070026 0x30bc008801f0052) (w 0x844804011801e 0x7e0008011001e 0xf5c1d2805f01e9 0x3c00580610f7a))))) (q (q (q (q (w 0x5c00f857f0b96 0x23e200bc0070026 0x4401480170042 0x844814017801e) (w 0x3c6178011002e 0xac01489108023 0x3c617891b1232 0x40058011122a)) (q (w 0x25d467a80088017 0x2c2018055000a 0x7644f280ba801f 0x7c41b288a9051e) (w 0x5400e889f10ba 0x6ec2d282b50006 0x93c0f58005132e 0x2942bf84b50b96))) (q (q (w 0x2c2018055001e 0x2a001c0070026 0x9401b401186a2 0x21bc1f683631156) (w 0x19140b984a9051e 0x2ae2000c00b0002 0x1640a68abf06f6 0x6ec44f8001008a)) (q (w 0xbc27080a50b96 0x443228173001e 0x1400189810952 0x4c005840300aa) (w 0x242000c007001a 0xc4c0800106ca 0x2c2018055000a 0x3341c340018026)))) (q (q (q (w 0x138400189810002 0x100c02a8005001e 0x6003800d0016 0x6c00c85351555) (w 0x2432a854f02a2 0x178c44f80811302 0x111c10782450c5e 0x40028993153a)) (q (w 0x34003840300aa 0x23c00540018016 0x12546ec80228007 0x21fc29a869f0c8a) (w 0x17c06681eb096a 0x260400483a50bae 0x415a80a512ae 0x4c003800b000a))) (q (q (w 0x2a4a004c00b011e 0x66444f80e7086a 0x400289570bae 0x4c0048173014a) (w 0x14059800b000e 0x2f2000c003001a 0xc000800b000a 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h11 h12 h28 h44 h58 h59 h64 h81 h92 h110 h111 h120 h123 h127
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755667 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3811,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1044 21),Z1817,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z296 u69 69),Z3959,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1220,(R u101 Z1985 101),(R u121 Z2975 121)⟩,⟨⟨Z654,Z4057,Z654,Z654⟩,(R u85 Z1488 85),Z2255,Z3388⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4138,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u92 Z1633 92),Z2511,Z3620⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1078 21),Z1859,(R u120 Z2795 120)⟩,⟨⟨Z360,Z3979,Z360,Z360⟩,(R u121 Z1268 121),(R u120 Z2047 120),(R u57 Z3112 57)⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4076,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,Z1529,(R u37 Z2291 37),Z3488⟩,⟨Z925,Z1723,Z2592,Z3661⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3897,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1130 21),(R u37 (R Z1888 u5 5) 37),(R u120 Z2886 120)⟩,⟨⟨(R u12 (R u10 Z460 10) 12),Z4019,(R u12 (R u10 Z460 10) 12),(R u12 (R u10 Z460 10) 12)⟩,(R (R Z1367 u11 11) u59 59),(R u121 Z2093 121),(R Z3206 u128 128)⟩,⟨⟨(R Z775 u111 111),Z4097,(R Z775 u111 111),(R Z775 u111 111)⟩,Z1548,Z2347,Z3524⟩,⟨Z956,Z1755,(R Z2645 u123 123),Z3716⟩⟩,⟨⟨⟨Z164,Z3940,Z164,Z164⟩,Z1180,Z1931,(R u57 Z2927 57)⟩,⟨⟨Z555,Z4038,Z555,Z555⟩,(R u92 (R Z1441 u76 76) 92),Z2170,Z3317⟩,⟨⟨Z801,Z4117,Z801,Z801⟩,Z1587,(R u64 Z2443 64),Z3577⟩,⟨Z992,Z1787,(R u120 Z2678 120),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1049 21),Z1837,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z323 u5 5),Z3965,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u120 Z1224 120),(R Z2009 u111 111),(R u121 Z2979 121)⟩,⟨⟨(R Z669 u69 69),Z4062,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1500,Z2263,Z3432⟩,⟨⟨Z897,Z4143,Z897,Z897⟩,(R u92 Z1644 92),Z2551,Z3639⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3862,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1083 21),Z1867,Z2804⟩,⟨⟨Z396,Z3987,Z396,Z396⟩,(R Z1282 u81 81),(R u120 Z2054 120),(R u121 Z3138 121)⟩,⟨⟨(R Z745 u11 11),Z4081,(R Z745 u11 11),(R Z745 u11 11)⟩,Z1536,(R (R Z2325 u110 110) u111 111),Z3496⟩,⟨Z929,Z1728,Z2613,Z3668⟩⟩,⟨⟨⟨Z141,Z3902,Z141,Z141⟩,(R u21 Z1140 21),(R u101 Z1894 101),(R u120 Z2895 120)⟩,⟨⟨(R u12 (R u10 Z470 10) 12),Z4023,(R u12 (R u10 Z470 10) 12),(R u12 (R u10 Z470 10) 12)⟩,Z1384,(R u121 Z2106 121),(R (R Z3210 u110 110) u128 128)⟩,⟨⟨Z780,Z4103,Z780,Z780⟩,Z1558,Z2383,Z3548⟩,⟨Z969,Z1760,Z2650,Z3724⟩⟩,⟨⟨⟨Z179,Z3945,Z179,Z179⟩,Z1193,(R u101 Z1938 101),(R u121 Z2932 121)⟩,⟨⟨(R Z559 u76 76),Z4042,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u92 (R Z1446 u76 76) 92),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3322⟩,⟨⟨Z811,Z4122,Z811,Z811⟩,(R u127 Z1595 127),(R u64 Z2451 64),Z3606⟩,⟨(R Z1010 u28 28),Z1797,(R u120 Z2684 120),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3824,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 (R Z1059 u5 5) 21),(R Z1843 u44 44),Z2770⟩,⟨⟨Z334,Z3969,Z334,Z334⟩,Z1235,Z2022,Z3052⟩,⟨⟨(R u10 Z678 10),Z4067,(R u10 Z678 10),(R u10 Z678 10)⟩,Z1511,(R Z2273 u76 76),Z3437⟩,⟨⟨Z902,Z4149,Z902,Z902⟩,(R u37 (R u1 Z1672 1) 37),(R Z2565 u58 58),Z3645⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1106 85),(R u37 Z1873 37),(R u120 Z2838 120)⟩,⟨⟨Z405,Z3999,Z405,Z405⟩,(R u92 Z1325 92),Z2059,Z3158⟩,⟨⟨(R Z749 u11 11),Z4085,(R Z749 u11 11),(R Z749 u11 11)⟩,Z1540,Z2335,Z3509⟩,⟨(R Z934 u81 81),Z1735,(R Z2618 u59 59),Z3690⟩⟩,⟨⟨⟨Z151,Z3906,Z151,Z151⟩,(R u85 Z1157 85),(R u101 (R Z1904 u69 69) 101),(R u120 Z2908 120)⟩,⟨⟨(R u12 (R u10 Z474 10) 12),Z4027,(R u12 (R u10 Z474 10) 12),(R u12 (R u10 Z474 10) 12)⟩,(R u92 Z1424 92),(R u10 Z2135 10),(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128)⟩,⟨⟨(R u12 Z784 12),Z4107,(R u12 Z784 12),(R u12 Z784 12)⟩,(R Z1575 u63 63),Z2391,Z3559⟩,⟨Z981,Z1765,Z2657,Z3746⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3949,(R Z188 u76 76),(R Z188 u76 76)⟩,(R Z1204 u56 56),(R u37 Z1959 37),(R u121 Z2940 121)⟩,⟨⟨Z618,Z4048,Z618,Z618⟩,(R u21 Z1458 21),(R (R Z2219 u111 111) u123 123),Z3328⟩,⟨⟨Z818,Z4127,Z818,Z818⟩,(R u127 Z1599 127),(R (R (R Z2482 u110 110) u111 111) u128 128),Z3611⟩,⟨(R Z1014 u28 28),Z1801,Z2688,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3835,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u85 Z1066 85),Z1853,(R u120 Z2791 120)⟩,⟨⟨(R Z349 u69 69),Z3973,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1248 57),(R Z2035 u56 56),(R u92 Z3098 92)⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4071,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,Z1516,(R u37 Z2278 37),Z3460⟩,⟨⟨Z908,Z4157,Z908,Z908⟩,(R u101 (R u65 Z1698 65) 101),Z2588,Z3654⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1111 85),(R u37 Z1879 37),(R u120 Z2842 120)⟩,⟨⟨(R u65 Z443 65),Z4011,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1363 u28 28) u59 59),(R u57 Z2074 57),(R u64 Z3173 64)⟩,⟨⟨Z767,Z4089,Z767,Z767⟩,Z1544,Z2343,Z3517⟩,⟨Z944,Z1751,Z2639,Z3707⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3911,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1168 85),(R u37 Z1908 37),(R u57 Z2923 57)⟩,⟨⟨(R u10 Z484 10),Z4034,(R u10 Z484 10),(R u10 Z484 10)⟩,(R u92 Z1431 92),(R (R Z2166 u74 74) u110 110),(R u64 Z3280 64)⟩,⟨⟨(R u12 Z790 12),Z4112,(R u12 Z790 12),(R u12 Z790 12)⟩,(R u127 Z1583 127),(R Z2408 u63 63),Z3568⟩,⟨(R Z986 u81 81),Z1774,Z2667,Z3754⟩⟩,⟨⟨⟨Z288,Z3953,Z288,Z288⟩,(R u120 Z1215 120),(R u37 Z1969 37),(R u121 Z2944 121)⟩,⟨⟨Z645,Z4053,Z645,Z645⟩,(R u85 Z1481 85),Z2250,Z3339⟩,⟨⟨(R Z826 u76 76),Z4133,(R Z826 u76 76),(R Z826 u76 76)⟩,(R u64 Z1615 64),(R (R Z2486 u111 111) u128 128),Z3616⟩,⟨(R u92 Z1026 92),Z1811,(R u120 Z2692 120),Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3813,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1045 21),Z1818,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z298 u69 69),Z3961,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1221 120),(R u101 Z1987 101),(R u121 Z2976 121)⟩,⟨⟨Z656,Z4058,Z656,Z656⟩,(R u85 Z1490 85),Z2257,Z3395⟩,⟨⟨Z883,Z4139,Z883,Z883⟩,(R u92 Z1637 92),(R u121 Z2516 121),Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1080 21),Z1862,Z2796⟩,⟨⟨Z373,Z3981,Z373,Z373⟩,(R u121 Z1271 121),(R u120 Z2049 120),(R u57 Z3124 57)⟩,⟨⟨Z724,Z4077,Z724,Z724⟩,Z1530,Z2299,Z3491⟩,⟨Z926,Z1724,Z2593,Z3663⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3898,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1131 21),(R u101 Z1889 101),(R u120 Z2888 120)⟩,⟨⟨(R u12 (R u10 Z462 10) 12),Z4020,(R u12 (R u10 Z462 10) 12),(R u12 (R u10 Z462 10) 12)⟩,(R u92 Z1372 92),(R u121 Z2096 121),(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R Z776 u111 111),Z4098,(R Z776 u111 111),(R Z776 u111 111)⟩,Z1553,Z2348,Z3545⟩,⟨Z957,Z1756,(R Z2646 u123 123),Z3718⟩⟩,⟨⟨⟨Z173,Z3941,Z173,Z173⟩,Z1182,(R u101 Z1932 101),(R u57 Z2928 57)⟩,⟨⟨Z556,Z4039,Z556,Z556⟩,(R u92 (R Z1443 u76 76) 92),Z2181,Z3318⟩,⟨⟨Z805,Z4118,Z805,Z805⟩,(R u127 Z1588 127),Z2444,Z3578⟩,⟨Z993,Z1788,(R u120 Z2679 120),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3820,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1050 21),(R Z1839 u44 44),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z326 u5 5),Z3966,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u120 Z1226 120),Z2011,(R u121 Z2980 121)⟩,⟨⟨(R Z670 u69 69),Z4063,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1501,Z2266,Z3433⟩,⟨⟨Z898,Z4145,Z898,Z898⟩,(R Z1656 u128 128),Z2560,Z3641⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3863,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u21 Z1085 21),Z1868,Z2806⟩,⟨⟨Z400,Z3993,Z400,Z400⟩,Z1288,Z2055,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R Z746 u11 11),Z4082,(R Z746 u11 11),(R Z746 u11 11)⟩,Z1537,Z2330,Z3500⟩,⟨(R Z930 u81 81),Z1729,(R Z2615 u59 59),Z3670⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3903,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1142 21),(R u101 Z1895 101),(R u120 Z2897 120)⟩,⟨⟨(R u12 (R u10 Z471 10) 12),Z4024,(R u12 (R u10 Z471 10) 12),(R u12 (R u10 Z471 10) 12)⟩,(R Z1393 u123 123),(R u121 Z2109 121),(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z781,Z4104,Z781,Z781⟩,Z1559,Z2386,Z3550⟩,⟨Z971,Z1761,Z2651,Z3733⟩⟩,⟨⟨⟨Z180,Z3946,Z180,Z180⟩,Z1194,(R u101 Z1941 101),(R u121 Z2933 121)⟩,⟨⟨(R Z560 u76 76),Z4043,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1447,(R (R (R Z2195 u11 11) u44 44) u59 59),Z3323⟩,⟨⟨Z812,Z4124,Z812,Z812⟩,Z1596,(R u64 Z2455 64),Z3608⟩,⟨(R Z1011 u28 28),Z1798,(R u120 Z2685 120),Z3774⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3825,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1060 85),(R Z1844 u44 44),Z2771⟩,⟨⟨Z335,Z3970,Z335,Z335⟩,(R u57 Z1239 57),Z2026,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z700,Z4068,Z700,Z700⟩,Z1512,(R Z2274 u76 76),Z3439⟩,⟨⟨Z903,Z4151,Z903,Z903⟩,(R u37 (R u1 Z1677 1) 37),(R Z2566 u58 58),Z3651⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3873,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1107 85),(R u37 Z1874 37),(R u120 Z2839 120)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4001,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,(R Z1339 u74 74),Z2064,(R u64 Z3161 64)⟩,⟨⟨Z751,Z4086,Z751,Z751⟩,Z1541,Z2340,Z3510⟩,⟨Z936,Z1737,(R Z2619 u59 59),Z3691⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3907,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1159 85),Z1905,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u12 (R u10 Z475 10) 12),Z4028,(R u12 (R u10 Z475 10) 12),(R u12 (R u10 Z475 10) 12)⟩,(R u92 Z1425 92),(R (R Z2138 u44 44) u58 58),(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨⟨Z787,Z4108,Z787,Z787⟩,(R Z1577 u63 63),Z2395,Z3560⟩,⟨Z982,Z1770,Z2661,Z3750⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3950,(R Z191 u76 76),(R Z191 u76 76)⟩,(R Z1205 u56 56),(R u37 Z1960 37),(R u121 Z2941 121)⟩,⟨⟨Z621,Z4050,Z621,Z621⟩,(R u21 Z1461 21),(R Z2220 u123 123),Z3331⟩,⟨⟨Z819,Z4128,Z819,Z819⟩,Z1600,(R (R Z2483 u110 110) u111 111),Z3613⟩,⟨(R Z1015 u28 28),Z1808,Z2689,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3839,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1855,(R u120 Z2792 120)⟩,⟨⟨(R Z352 u69 69),Z3974,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1251 57),Z2042,(R (R Z3099 u123 123) u128 128)⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4072,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,Z1518,(R u37 Z2285 37),Z3465⟩,⟨⟨Z921,Z4158,Z921,Z921⟩,(R u101 (R u65 Z1703 65) 101),Z2589,Z3656⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3888,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1112 85),(R u37 Z1880 37),(R u127 Z2849 127)⟩,⟨⟨(R u65 Z449 65),Z4013,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z1364 u11 11) u28 28) u59 59),(R u57 Z2076 57),(R u64 Z3174 64)⟩,⟨⟨Z771,Z4090,Z771,Z771⟩,Z1545,Z2344,Z3519⟩,⟨Z945,Z1752,(R Z2641 u123 123),Z3708⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3912,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u85 Z1169 85),(R u37 Z1910 37),(R u57 Z2924 57)⟩,⟨⟨Z550,Z4035,Z550,Z550⟩,(R u92 Z1433 92),(R Z2167 u74 74),(R u64 Z3283 64)⟩,⟨⟨(R u12 Z794 12),Z4114,(R u12 Z794 12),(R u12 Z794 12)⟩,Z1584,Z2435,Z3570⟩,⟨(R Z988 u81 81),Z1775,(R u120 Z2674 120),Z3756⟩⟩,⟨⟨⟨Z290,Z3954,Z290,Z290⟩,Z1216,(R u37 Z1970 37),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z647,Z4054,Z647,Z647⟩,(R u85 Z1482 85),Z2251,Z3341⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4134,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u64 Z1622 64),(R (R Z2487 u110 110) u128 128),Z3617⟩,⟨(R u92 Z1030 92),Z1813,Z2693,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3816,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1046 21),Z1819,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z300,Z3963,Z300,Z300⟩,Z1222,(R u101 Z1996 101),(R u121 Z2977 121)⟩,⟨⟨(R Z665 u69 69),Z4059,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1493 85),Z2260,Z3399⟩,⟨⟨Z894,Z4141,Z894,Z894⟩,(R u92 Z1638 92),(R Z2537 u81 81),Z3633⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1081 21),Z1864,Z2797⟩,⟨⟨Z376,Z3983,Z376,Z376⟩,(R u121 Z1274 121),(R u120 Z2051 120),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z734,Z4079,Z734,Z734⟩,Z1532,(R u101 Z2320 101),Z3493⟩,⟨Z927,Z1726,Z2594,Z3665⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3900,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1132 21),(R u101 Z1890 101),(R u120 Z2889 120)⟩,⟨⟨(R u12 (R u10 Z463 10) 12),Z4021,(R u12 (R u10 Z463 10) 12),(R u12 (R u10 Z463 10) 12)⟩,(R u92 Z1373 92),(R u121 Z2100 121),(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z777,Z4099,Z777,Z777⟩,Z1554,Z2353,Z3546⟩,⟨Z959,Z1757,Z2647,Z3721⟩⟩,⟨⟨⟨Z174,Z3943,Z174,Z174⟩,Z1187,(R u101 Z1934 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z557,Z4040,Z557,Z557⟩,(R u92 (R Z1444 u76 76) 92),(R (R Z2191 u44 44) u59 59),Z3319⟩,⟨⟨Z806,Z4119,Z806,Z806⟩,(R u127 Z1589 127),(R u64 Z2445 64),Z3579⟩,⟨Z995,Z1791,(R u120 Z2680 120),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3821,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1052 21),(R Z1840 u44 44),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z331,Z3967,Z331,Z331⟩,(R u120 Z1227 120),Z2016,(R u121 Z2981 121)⟩,⟨⟨Z671,Z4065,Z671,Z671⟩,Z1504,(R Z2271 u76 76),Z3434⟩,⟨⟨Z899,Z4146,Z899,Z899⟩,Z1659,(R Z2562 u58 58),Z3642⟩⟩,⟨⟨⟨Z88,Z3864,Z88,Z88⟩,(R u85 Z1103 85),Z1869,(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z403,Z3995,Z403,Z403⟩,(R u10 Z1305 10),(R u120 Z2056 120),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R Z747 u11 11),Z4083,(R Z747 u11 11),(R Z747 u11 11)⟩,Z1538,Z2332,Z3505⟩,⟨(R Z932 u81 81),Z1732,(R Z2616 u59 59),Z3679⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3904,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1144 21),(R u101 Z1896 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u12 (R u10 Z472 10) 12),Z4025,(R u12 (R u10 Z472 10) 12),(R u12 (R u10 Z472 10) 12)⟩,(R u92 Z1421 92),Z2112,(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨(R u12 Z782 12),Z4105,(R u12 Z782 12),(R u12 Z782 12)⟩,Z1565,Z2387,Z3551⟩,⟨Z972,Z1762,Z2655,Z3742⟩⟩,⟨⟨⟨Z183,Z3947,Z183,Z183⟩,Z1196,(R Z1957 u110 110),(R u121 Z2934 121)⟩,⟨⟨(R u12 (R u10 Z576 10) 12),Z4044,(R u12 (R u10 Z576 10) 12),(R u12 (R u10 Z576 10) 12)⟩,(R u21 Z1449 21),(R (R Z2196 u11 11) u59 59),Z3325⟩,⟨⟨Z813,Z4125,Z813,Z813⟩,(R u127 Z1597 127),(R Z2457 u44 44),Z3609⟩,⟨Z1012,Z1799,(R u120 Z2686 120),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3830,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u85 Z1062 85),Z1845,(R Z2777 u56 56)⟩,⟨⟨Z344,Z3971,Z344,Z344⟩,(R u57 Z1242 57),Z2029,(R u92 Z3093 92)⟩,⟨⟨Z705,Z4069,Z705,Z705⟩,Z1513,(R Z2275 u76 76),Z3445⟩,⟨⟨Z904,Z4152,Z904,Z904⟩,(R u37 (R u1 Z1678 1) 37),(R Z2567 u58 58),Z3652⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1108 85),(R u37 Z1875 37),(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z4003,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,Z1341,(R u57 Z2067 57),(R u64 Z3162 64)⟩,⟨⟨Z756,Z4087,Z756,Z756⟩,Z1542,Z2341,Z3512⟩,⟨Z941,Z1749,Z2626,Z3694⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3908,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1166 85),(R u37 Z1906 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u10 Z478 10),Z4031,(R u10 Z478 10),(R u10 Z478 10)⟩,(R u92 Z1427 92),(R Z2164 u110 110),(R u64 Z3276 64)⟩,⟨⟨(R u12 Z788 12),Z4109,(R u12 Z788 12),(R u12 Z788 12)⟩,Z1580,Z2400,Z3563⟩,⟨(R Z983 u81 81),Z1771,Z2662,Z3752⟩⟩,⟨⟨⟨Z284,Z3951,Z284,Z284⟩,(R Z1206 u56 56),(R u37 Z1961 37),(R u121 Z2942 121)⟩,⟨⟨Z634,Z4051,Z634,Z634⟩,(R u21 Z1462 21),(R (R Z2221 u111 111) u123 123),Z3335⟩,⟨⟨Z823,Z4130,Z823,Z823⟩,Z1606,(R (R (R Z2484 u110 110) u111 111) u128 128),Z3614⟩,⟨Z1016,Z1809,(R u120 Z2690 120),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3841,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1076,Z1857,(R u120 Z2793 120)⟩,⟨⟨Z354,Z3975,Z354,Z354⟩,Z1256,(R u120 Z2043 120),Z3105⟩,⟨⟨(R Z721 u110 110),Z4073,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1521,(R u37 Z2287 37),Z3467⟩,⟨⟨Z922,Z4159,Z922,Z922⟩,(R u101 (R u65 Z1704 65) 101),Z2590,Z3658⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3891,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1128,(R u37 Z1882 37),(R u127 Z2850 127)⟩,⟨⟨(R u65 Z450 65),Z4017,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1365 u11 11) u28 28) u59 59),(R u57 Z2080 57),(R Z3183 u58 58)⟩,⟨⟨(R Z773 u111 111),Z4091,(R Z773 u111 111),(R Z773 u111 111)⟩,Z1546,Z2345,Z3521⟩,⟨Z946,Z1753,(R Z2642 u123 123),Z3712⟩⟩,⟨⟨⟨Z160,Z3915,Z160,Z160⟩,(R u85 Z1170 85),(R u37 Z1911 37),(R u57 Z2925 57)⟩,⟨⟨Z551,Z4036,Z551,Z551⟩,(R u92 Z1435 92),(R (R Z2168 u74 74) u110 110),(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩,⟨⟨(R u12 Z795 12),Z4115,(R u12 Z795 12),(R u12 Z795 12)⟩,Z1585,(R u64 Z2438 64),Z3572⟩,⟨Z989,Z1782,Z2675,Z3757⟩⟩,⟨⟨⟨Z291,Z3955,Z291,Z291⟩,(R u120 Z1217 120),(R u37 Z1971 37),(R u121 Z2973 121)⟩,⟨⟨Z648,Z4055,Z648,Z648⟩,(R u85 Z1484 85),Z2252,Z3351⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4135,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u64 Z1626 64),Z2488,Z3618⟩,⟨(R u92 Z1032 92),Z1814,Z2697,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3817,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1048 21),Z1822,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z308,Z3964,Z308,Z308⟩,(R u120 Z1223 120),(R u101 Z1997 101),(R u121 Z2978 121)⟩,⟨⟨(R Z668 u69 69),Z4060,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1496,Z2261,Z3417⟩,⟨⟨Z896,Z4142,Z896,Z896⟩,(R u92 Z1643 92),Z2541,Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1082 21),Z1865,Z2798⟩,⟨⟨Z378,Z3985,Z378,Z378⟩,(R u121 Z1280 121),(R u120 Z2053 120),(R u121 Z3137 121)⟩,⟨⟨Z744,Z4080,Z744,Z744⟩,Z1533,(R u101 Z2322 101),Z3495⟩,⟨Z928,Z1727,Z2604,Z3666⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3901,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1133 21),(R u101 Z1892 101),(R u120 Z2891 120)⟩,⟨⟨(R u10 Z469 10),Z4022,(R u10 Z469 10),(R u10 Z469 10)⟩,(R u92 Z1375 92),(R u121 Z2102 121),(R Z3209 u110 110)⟩,⟨⟨(R u12 Z778 12),Z4100,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1556,Z2354,Z3547⟩,⟨Z962,Z1758,Z2649,Z3722⟩⟩,⟨⟨⟨Z177,Z3944,Z177,Z177⟩,Z1188,(R u101 Z1937 101),(R u121 Z2931 121)⟩,⟨⟨Z558,Z4041,Z558,Z558⟩,(R u92 (R Z1445 u76 76) 92),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3321⟩,⟨⟨Z807,Z4121,Z807,Z807⟩,(R u127 Z1592 127),(R u64 Z2449 64),Z3598⟩,⟨Z1001,Z1796,Z2681,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1057 21),(R Z1842 u44 44),Z2753⟩,⟨⟨Z332,Z3968,Z332,Z332⟩,(R u120 Z1228 120),Z2018,(R u121 Z2982 121)⟩,⟨⟨(R u10 Z677 10),Z4066,(R u10 Z677 10),(R u10 Z677 10)⟩,Z1507,(R Z2272 u76 76),Z3436⟩,⟨⟨Z901,Z4148,Z901,Z901⟩,(R u37 (R u1 Z1666 1) 37),(R Z2563 u58 58),Z3644⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1104 85),Z1870,(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z404,Z3997,Z404,Z404⟩,(R (R Z1310 u28 28) u58 58),(R u120 Z2057 120),(R u121 Z3150 121)⟩,⟨⟨Z748,Z4084,Z748,Z748⟩,Z1539,Z2333,Z3508⟩,⟨(R Z933 u81 81),Z1734,Z2617,Z3689⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3905,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u85 Z1156 85),(R u101 Z1898 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u12 (R u10 Z473 10) 12),Z4026,(R u12 (R u10 Z473 10) 12),(R u12 (R u10 Z473 10) 12)⟩,(R u92 Z1422 92),Z2117,(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128)⟩,⟨⟨(R u12 Z783 12),Z4106,(R u12 Z783 12),(R u12 Z783 12)⟩,Z1570,Z2389,Z3553⟩,⟨Z980,Z1763,Z2656,Z3745⟩⟩,⟨⟨⟨Z186,Z3948,Z186,Z186⟩,Z1199,Z1958,(R u121 Z2939 121)⟩,⟨⟨(R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44),Z4047,(R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44)⟩,(R u21 Z1452 21),(R (R Z2217 u111 111) u123 123),Z3327⟩,⟨⟨Z817,Z4126,Z817,Z817⟩,(R u127 Z1598 127),Z2479,Z3610⟩,⟨(R Z1013 u28 28),Z1800,Z2687,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3833,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1064 85),Z1849,(R u120 Z2790 120)⟩,⟨⟨(R Z347 u69 69),Z3972,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u57 Z1245 57),(R Z2034 u56 56),(R u92 Z3094 92)⟩,⟨⟨(R Z718 u74 74),Z4070,(R Z718 u74 74),(R Z718 u74 74)⟩,Z1515,Z2276,Z3446⟩,⟨⟨Z906,Z4156,Z906,Z906⟩,(R u101 (R u65 Z1692 65) 101),Z2586,Z3653⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1109 85),(R u37 Z1878 37),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4006,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,Z1352,(R u57 Z2070 57),(R u64 Z3172 64)⟩,⟨⟨Z764,Z4088,Z764,Z764⟩,Z1543,Z2342,Z3515⟩,⟨Z943,Z1750,Z2630,Z3696⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3909,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u85 Z1167 85),(R u37 Z1907 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u10 Z479 10),Z4032,(R u10 Z479 10),(R u10 Z479 10)⟩,(R u92 Z1429 92),(R (R Z2165 u74 74) u110 110),(R u64 Z3277 64)⟩,⟨⟨(R u12 Z789 12),Z4111,(R u12 Z789 12),(R u12 Z789 12)⟩,Z1582,(R Z2406 u63 63),Z3564⟩,⟨(R Z985 u81 81),Z1773,Z2663,Z3753⟩⟩,⟨⟨⟨Z287,Z3952,Z287,Z287⟩,Z1214,(R u37 Z1962 37),(R u121 Z2943 121)⟩,⟨⟨(R Z643 u5 5),Z4052,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u85 Z1475 85),(R (R Z2222 u111 111) u123 123),Z3337⟩,⟨⟨(R Z824 u76 76),Z4131,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1614,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3615⟩,⟨(R u92 Z1020 92),Z1810,(R u120 Z2691 120),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1077 21),Z1858,(R u120 Z2794 120)⟩,⟨⟨Z359,Z3978,Z359,Z359⟩,(R u121 Z1265 121),(R u120 Z2045 120),(R u57 Z3111 57)⟩,⟨⟨(R (R Z722 u74 74) u110 110),Z4074,(R (R Z722 u74 74) u110 110),(R (R Z722 u74 74) u110 110)⟩,Z1527,(R u37 Z2290 37),Z3470⟩,⟨⟨Z924,Z4165,Z924,Z924⟩,Z1712,Z2591,Z3660⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3896,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1129,(R u37 Z1885 37),(R u127 Z2852 127)⟩,⟨⟨(R Z455 u74 74),Z4018,(R Z455 u74 74),(R Z455 u74 74)⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),(R u57 Z2083 57),(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R Z774 u111 111),Z4092,(R Z774 u111 111),(R Z774 u111 111)⟩,Z1547,Z2346,Z3522⟩,⟨Z954,Z1754,(R Z2644 u123 123),Z3715⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3916,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u85 Z1171 85),(R u37 Z1913 37),(R u57 Z2926 57)⟩,⟨⟨Z554,Z4037,Z554,Z554⟩,(R u92 Z1438 92),(R (R Z2169 u74 74) u110 110),(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩,⟨⟨(R u12 Z796 12),Z4116,(R u12 Z796 12),(R u12 Z796 12)⟩,(R u127 Z1586 127),Z2439,Z3574⟩,⟨Z990,Z1785,Z2676,Z3758⟩⟩,⟨⟨⟨Z293,Z3958,Z293,Z293⟩,(R u120 Z1218 120),(R u37 Z1972 37),(R u121 Z2974 121)⟩,⟨⟨Z651,Z4056,Z651,Z651⟩,(R u85 Z1487 85),Z2254,Z3384⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4136,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R Z1627 u28 28),(R u57 Z2490 57),Z3619⟩,⟨Z1038,Z1815,(R u37 (R u21 Z2710 21) 37),Z3810⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
