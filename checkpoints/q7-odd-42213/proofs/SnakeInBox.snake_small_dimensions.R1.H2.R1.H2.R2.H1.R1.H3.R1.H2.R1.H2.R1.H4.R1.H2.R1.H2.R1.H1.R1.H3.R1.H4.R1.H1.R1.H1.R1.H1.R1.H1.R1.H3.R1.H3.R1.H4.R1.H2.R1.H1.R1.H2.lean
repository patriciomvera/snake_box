import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s2755596 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1532083) (lf 2056411) (lf 3211631)) (node (lf 927837191354310790) (lf 12819325087) (lf 127008761233574) (lf 12080021539)) (node (lf 1318945) (lf 8486466154191170060422) (lf 1859763) (lf 116561655005256)) (node (lf 10920940892388331913224) (lf 123709085573321) (lf 3522845) (lf 10920940892388331913224))) (node (node (lf 13221601413) (lf 104465551376534) (lf 14295867549) (lf 3506557)) (node (lf 117110136283283) (lf 565315) (lf 1941739) (lf 109962437656616)) (node (lf 106113677910173) (lf 972891882211819716) (lf 2072827) (lf 123159664394326)) (node (lf 4094009381) (lf 5839167571) (lf 3424565) (lf 4094009381))) (node (node (lf 13356032135) (lf 16845856923) (lf 6510223393) (lf 136349106503696)) (node (lf 14429642899) (lf 97926090784102505085681668) (lf 130307497500845) (lf 126455917625396)) (node (lf 29140078370853) (lf 1679437) (lf 8389599329) (lf 136354743648356)) (node (lf 11879702695) (lf 186922681647172) (lf 3162443) (lf 11879702695))) (node (node (lf 900812293645844612) (lf 139100906021021) (lf 1099008066820260036) (lf 138548935098396)) (node (lf 981886983818403986) (lf 43435608825863) (lf 130857723101360) (lf 13422362691)) (node (lf 1368103) (lf 6376005711) (lf 3514795) (lf 1368103)) (node (lf 11879702673) (lf 123709622509781) (lf 3408225) (lf 11879702673)))) (node (node (node (lf 1204359) (lf 1387141674136125476) (lf 16980386011) (lf 3252619)) (node (lf 7674566190327676371080) (lf 1564847) (lf 57731273498697) (lf 14227767331)) (node (lf 4362346527) (lf 57729259986953) (lf 16712114389) (lf 126457259802696)) (node (lf 11342749833) (lf 14027448465) (lf 3309863) (lf 11342749833))) (node (node (lf 1105927) (lf 1581225) (lf 1008926177527169180) (lf 3309953)) (node (lf 810733704834072708) (lf 1614019) (lf 1941613) (lf 125355600674856)) (node (lf 123708011454623) (lf 972891882211819656) (lf 2056379) (lf 15772336214)) (node (lf 11879686309) (lf 5839151123) (lf 3408193) (lf 11879686309))) (node (node (lf 2751537157) (lf 33539064504349) (lf 15101206689) (lf 92369446043676)) (node (lf 14429642887) (lf 112713432342661) (lf 1958119) (lf 12885450816)) (node (lf 55528088969221) (lf 5167947789) (lf 211114555015232) (lf 138553901154406)) (node (lf 16040452263) (lf 1761367) (lf 3342667) (lf 16040452263))) (node (node (lf 95117487743109) (lf 139100905971885) (lf 9003074083391570215076) (lf 10603749406)) (node (lf 6936696433977169445004) (lf 56630687948871) (lf 1007699) (lf 14362001475)) (node (lf 10846892702916925472774) (lf 16040730831) (lf 3178765) (lf 10846892702916925472774)) (node (lf 11879686289) (lf 136904298930391) (lf 3375461) (lf 11879686289)))) (node (node (node (lf 872488965) (lf 169328817643556) (lf 16980336797) (lf 3473785)) (node (lf 7674638256168252833928) (lf 4362575921) (lf 57731273269289) (lf 15435874339)) (node (lf 4362346525) (lf 12101532530700077023240) (lf 16980549813) (lf 117661971955796)) (node (lf 1433773) (lf 123709085556881) (lf 3506473) (lf 1433773))) (node (node (lf 2617434119) (lf 16711688361) (lf 1135030265628426396) (lf 98965710602256)) (node (lf 2080563219) (lf 1613893) (lf 13429788191944845393964) (lf 138549740404776)) (node (lf 123708011454609) (lf 1679555) (lf 16980598973) (lf 126458870415456)) (node (lf 15906218149) (lf 14698602707) (lf 3178821) (lf 15906218149))) (node (node (lf 40134926016521) (lf 68723839311901) (lf 15504023779) (lf 109961632350236)) (node (lf 153933775552520) (lf 125908377247941) (lf 1958063) (lf 117660629778496)) (node (lf 95119098552453) (lf 1679557) (lf 3187075) (lf 138555109113976)) (node (lf 1450033) (lf 1540278906820018198) (lf 3424597) (lf 1450033))) (node (node (lf 112711552835717) (lf 9298023808193998979228) (lf 61029808136231) (lf 117658348077086)) (node (lf 52231030431767) (lf 113812943986823) (lf 679987) (lf 15302418532)) (node (lf 15503515783) (lf 16040714383) (lf 3375385) (lf 15503515783)) (node (lf 7084346957107568115856) (lf 136903762026697) (lf 3539301) (lf 7084346957107568115856)))) (node (node (node (lf 9463472261) (lf 1564839) (lf 16980385997) (lf 3219847)) (node (lf 10403111059) (lf 12953575601) (lf 66527500509225) (lf 98967321215016)) (node (lf 4362346513) (lf 119311039013063) (lf 2039929) (lf 14227955796)) (node (lf 128655344124076) (lf 14027399313) (lf 3309867) (lf 128655344124076))) (node (node (lf 11208351879) (lf 12819325107) (lf 53332689936415) (lf 116557896908816)) (node (lf 5838659591) (lf 46734143692805) (lf 16980484301) (lf 116560312827956)) (node (lf 319523) (lf 1794255) (lf 16779165886) (lf 138553498501216)) (node (lf 1433647) (lf 1744981) (lf 3408201) (lf 1433647))) (node (node (lf 110512261111943) (lf 106115557187741) (lf 59930162274341) (lf 125354795368476)) (node (lf 87421711769747) (lf 8412670172895966150788) (lf 16040960209) (lf 12885778496)) (node (lf 125906229502117) (lf 1679501) (lf 3293443) (lf 125906229502117)) (node (lf 35737416572945) (lf 118761685926038) (lf 3359063) (lf 35737416572945))) (node (node (lf 113810124972175) (lf 12953575583) (lf 13208364209366475784230) (lf 10604077086)) (node (lf 855771900802187414) (lf 127008023109831) (lf 2056419) (lf 16643981379)) (node (lf 57727112224777) (lf 53331750412305) (lf 3522841) (lf 57727112224777)) (node (lf 3959840787) (lf 1117015867454554312) (lf 3539303) (lf 3959840787))))) (node (node (node (node (lf 1106053) (lf 12550824083) (lf 1794203) (lf 3285391)) (node (lf 44531361882121) (lf 1564859) (lf 130857387475110) (lf 12885426211)) (node (lf 2214846493) (lf 8486466157489704943750) (lf 1126034062429536434) (lf 117661166649416)) (node (lf 97318121824421) (lf 14027448521) (lf 3178789) (lf 97318121824421))) (node (node (lf 11074183301) (lf 1581237) (lf 16980287645) (lf 3539325)) (node (lf 99516339626117) (lf 581699) (lf 1958123) (lf 116559507521576)) (node (lf 123705863954589) (lf 7969930299079227113608) (lf 16980599003) (lf 125358687682646)) (node (lf 7315234853) (lf 6107603027) (lf 3473717) (lf 7315234853))) (node (node (lf 1122313) (lf 9224227824150620029082) (lf 1585320401457250336) (lf 138548129792016)) (node (lf 10671546503) (lf 97926681079912863791333380) (lf 9298226494919463764140) (lf 12080472116)) (node (lf 55528357437477) (lf 5436448837) (lf 8389599297) (lf 138553766936676)) (node (lf 12819243183) (lf 22817710148) (lf 3195211) (lf 12819243183))) (node (node (lf 1155085) (lf 106115557073053) (lf 1099008066820260004) (lf 92369580261406)) (node (lf 981886983952621714) (lf 56630687899719) (lf 130857723101360) (lf 13423370312)) (node (lf 25841275035655) (lf 7449747535) (lf 3547567) (lf 25841275035655)) (node (lf 11879686313) (lf 119311441764553) (lf 3490145) (lf 11879686313)))) (node (node (node (lf 1597575) (lf 1387141674136125476) (lf 15101288605) (lf 3375481)) (node (lf 7674638247921714299016) (lf 1564831) (lf 57731273498665) (lf 14362001443)) (node (lf 6509830175) (lf 12101532530700077023300) (lf 16712114357) (lf 13422649416)) (node (lf 792726454291169416) (lf 14027432137) (lf 3375401) (lf 792726454291169416))) (node (node (lf 1543577607) (lf 2040001) (lf 1135030266031145116) (lf 85771570872336)) (node (lf 954862087519248530) (lf 1630403) (lf 68726792429645) (lf 126455112319016)) (node (lf 106113677893777) (lf 972891882211803272) (lf 16846119099) (lf 136353804124246)) (node (lf 12685025453) (lf 14430150867) (lf 3440961) (lf 12685025453))) (node (node (lf 4899020805) (lf 35738221977645) (lf 123709555343520) (lf 98966515908636)) (node (lf 153933775552520) (lf 125908377215173) (lf 16040911055) (lf 13087801408)) (node (lf 55528894275589) (lf 7315496973) (lf 211114554818624) (lf 16643981419)) (node (lf 16040583343) (lf 52232641470535) (lf 3293521) (lf 16040583343))) (node (node (lf 95118293082253) (lf 139100905906333) (lf 1099008066820014244) (lf 13087522846)) (node (lf 1302559) (lf 56630687883271) (lf 1007667) (lf 14362894422)) (node (lf 127005338443943) (lf 14027448463) (lf 3244301) (lf 127005338443943)) (node (lf 12953460905) (lf 136903762043081) (lf 3391845) (lf 12953460905)))) (node (node (node (lf 2483101701) (lf 12685058213) (lf 15101239501) (lf 3506553)) (node (lf 5570224147) (lf 4362575905) (lf 66527500738633) (lf 1925155)) (node (lf 6509830173) (lf 12101532530700077006856) (lf 16443547861) (lf 123159530176596)) (node (lf 1532077) (lf 14027432081) (lf 3522857) (lf 1532077))) (node (node (lf 4764917767) (lf 136352328220840) (lf 53332690034775) (lf 105562780467216)) (node (lf 5838659603) (lf 46734412161093) (lf 16980484325) (lf 105565196386356)) (node (lf 864779649745649808) (lf 1794253) (lf 16980484285) (lf 15033262176)) (node (lf 15906349229) (lf 14430134419) (lf 3293509) (lf 15906349229))) (node (node (lf 4899282953) (lf 33538661785629) (lf 1053968771944571074) (lf 116558702215196)) (node (lf 18790744072) (lf 125907840311429) (lf 16040714415) (lf 123158187999296)) (node (lf 125905692598437) (lf 15906480325) (lf 3227907) (lf 125905692598437)) (node (lf 26941189333009) (lf 1540282755446259734) (lf 3473749) (lf 26941189333009))) (node (node (lf 87420906365063) (lf 1564735) (lf 13208364209916567371846) (lf 123155906297886)) (node (lf 52231030431759) (lf 127008023060679) (lf 2056437) (lf 15436636262)) (node (lf 1035923583082487942) (lf 1071971074416623758) (lf 3408153) (lf 1035923583082487942)) (node (lf 1466419) (lf 136904298930377) (lf 3359079) (lf 1466419)))) (node (node (node (lf 10000343173) (lf 1564823) (lf 15101173917) (lf 3391869)) (node (lf 14161240211) (lf 12953575585) (lf 893035) (lf 105564391079976)) (node (lf 6509830161) (lf 114912455614601) (lf 25233924200) (lf 15772319828)) (node (lf 1417261) (lf 15101206673) (lf 3326251) (lf 1417261))) (node (node (lf 13355835527) (lf 12819325083) (lf 52232909938719) (lf 117657408552976)) (node (lf 10256777031044682629126) (lf 55530236715013) (lf 16980484269) (lf 117659824472116)) (node (lf 417827) (lf 1925327) (lf 2048190) (lf 126459138850916)) (node (lf 3288719399) (lf 186922681647172) (lf 3457353) (lf 3288719399))) (node (node (lf 110510650499205) (lf 139101174472891) (lf 13134568226422340206660) (lf 126454307012636)) (node (lf 102815008792731) (lf 1630279) (lf 16040960177) (lf 15772155968)) (node (lf 125905692565637) (lf 15906480269) (lf 3326211) (lf 125905692565637)) (node (lf 11879702697) (lf 972895731106496662) (lf 3408215) (lf 11879702697))) (node (node (lf 96217938911367) (lf 1581247) (lf 131407143297191) (lf 136350046027806)) (node (lf 855771900802187406) (lf 127008023044231) (lf 2056403) (lf 16644595832)) (node (lf 10920940892388331929636) (lf 53331750395977) (lf 3391773) (lf 10920940892388331929636)) (node (lf 1482931) (lf 6376087635) (lf 3178861) (lf 1482931))))) (node (node (node (node (lf 1204357) (lf 1482805) (lf 14698569883) (lf 3342703)) (node (lf 82209907429036952849072136) (lf 12819325087) (lf 1071983720075411622) (lf 1597475)) (node (lf 53328528793629) (lf 1646665) (lf 16980582645) (lf 123158724870216)) (node (lf 11879653541) (lf 15101206735) (lf 3227941) (lf 11879653541))) (node (node (lf 13221666949) (lf 1482921) (lf 16980222109) (lf 3383707)) (node (lf 117110136348821) (lf 680003) (lf 1925347) (lf 117659019165736)) (node (lf 106113677910161) (lf 936859236700815496) (lf 16980598971) (lf 126458199326806)) (node (lf 7315365933) (lf 5704933395) (lf 3506485) (lf 7315365933))) (node (node (lf 2751537159) (lf 1548349) (lf 15101272273) (lf 86871887822876)) (node (lf 118208171532423) (lf 97926681115943859833552900) (lf 1957999) (lf 136351522422836)) (node (lf 29139809902597) (lf 7315529805) (lf 8389402689) (lf 15435915366)) (node (lf 12819226791) (lf 14564368581) (lf 3244363) (lf 12819226791))) (node (node (lf 9887797121270329483268) (lf 139101174472877) (lf 1062975421309026468) (lf 98966650126366)) (node (lf 1279055281669775386) (lf 47833655336967) (lf 15973613744) (lf 14227767363)) (node (lf 56628003282983) (lf 7449862223) (lf 3383707) (lf 56628003282983)) (node (lf 106114751766673) (lf 136903762043093) (lf 3514795) (lf 106114751766673)))) (node (node (node (lf 1597587) (lf 169328817643570) (lf 16980336853) (lf 3408249)) (node (lf 7674638256168252850316) (lf 12819226783) (lf 66527500755017) (lf 15033172003)) (node (lf 53328528793617) (lf 12101424440460528091144) (lf 16980549861) (lf 136352864600136)) (node (lf 876591) (lf 114912724066449) (lf 3424553) (lf 876591))) (node (node (lf 2617319431) (lf 2039977) (lf 1135030266031079580) (lf 86871082516496)) (node (lf 954862087519248516) (lf 1728707) (lf 68726792429613) (lf 11275165736)) (node (lf 123705863938193) (lf 12175328519692063703106) (lf 2072701) (lf 138552827412566)) (node (lf 15906250925) (lf 14698586323) (lf 3506497) (lf 15906250925))) (node (node (lf 2751602697) (lf 35738221977629) (lf 1859683) (lf 105563585773596)) (node (lf 18790744086) (lf 117111478853765) (lf 16040911023) (lf 109964048269376)) (node (lf 88253503491431971867082756) (lf 1712333) (lf 1729450434685042752) (lf 16644923512)) (node (lf 16040452239) (lf 1540282755446358086) (lf 3375445) (lf 16040452239))) (node (node (lf 112710479126669) (lf 7084401006900703232156) (lf 1892455) (lf 109961766567966)) (node (lf 52231030448159) (lf 118211393167559) (lf 811091) (lf 15033172035)) (node (lf 15503532199) (lf 16040714439) (lf 3457297) (lf 15503532199)) (node (lf 11879653521) (lf 123709622493385) (lf 3457381) (lf 11879653521)))) (node (node (node (lf 4630585349) (lf 12148056213) (lf 16980386005) (lf 3539321)) (node (lf 10134659219) (lf 11806208975238779502624) (lf 66527500738601) (lf 16643981347)) (node (lf 53328528777233) (lf 114912455614661) (lf 16443547829) (lf 125358553464916)) (node (lf 1925293) (lf 15101206729) (lf 3162411) (lf 1925293))) (node (node (lf 11208302727) (lf 12819341499) (lf 53332690001999) (lf 13087408144)) (node (lf 2080563207) (lf 55530505183301) (lf 15906676941) (lf 13087703092)) (node (lf 1008911880453079196) (lf 1925325) (lf 1139548161054703804) (lf 15772418144)) (node (lf 15906218125) (lf 14698569875) (lf 3342661) (lf 15906218125))) (node (node (lf 79791760605864921497911300) (lf 68723570810925) (lf 1876069) (lf 117658213859356)) (node (lf 1269787) (lf 125908377182341) (lf 16040911055) (lf 125357211287616)) (node (lf 125906229469349) (lf 13758931085) (lf 3252619) (lf 125906229469349)) (node (lf 35737416622097) (lf 119311441649815) (lf 3490133) (lf 35737416622097))) (node (node (lf 113809185431687) (lf 12953575611) (lf 13208364209916567371814) (lf 125354929586206)) (node (lf 105014166282391) (lf 118210990497927) (lf 2007267) (lf 876611)) (node (lf 1384489) (lf 1712209) (lf 3473689) (lf 1384489)) (node (lf 3959857203) (lf 1008925627905638600) (lf 3408231) (lf 3959857203)))) (node (node (node (lf 11074084997) (lf 1368215) (lf 16980385949) (lf 3416479)) (node (lf 7748434236364146507923) (lf 12953559217) (lf 909419) (lf 11274838056)) (node (lf 6510092321) (lf 119311039013061) (lf 16712106200) (lf 136353669906516)) (node (lf 4094042157) (lf 8265082710607389065360) (lf 3375413) (lf 4094042157))) (node (node (lf 11208417415) (lf 16845889723) (lf 1843297) (lf 123154966773776)) (node (lf 10671546515) (lf 55531042086981) (lf 15906480301) (lf 123157382692916)) (node (lf 811043) (lf 1794243) (lf 1949886) (lf 15301697636)) (node (lf 7449485359) (lf 22817710162) (lf 3490121) (lf 7449485359))) (node (node (lf 110512261111941) (lf 103916399665309) (lf 13134568226422340206628) (lf 10469859356)) (node (lf 120407194837147) (lf 47834058006599) (lf 15973843152) (lf 136352327729216)) (node (lf 125906229436549) (lf 1695823) (lf 3350935) (lf 125906229436549)) (node (lf 106114751783057) (lf 118761685827734) (lf 3539287) (lf 106114751783057))) (node (node (lf 113811198828687) (lf 12953575599) (lf 130857387704518) (lf 138549069316126)) (node (lf 855771900802154638) (lf 7896134315035445444742) (lf 2056371) (lf 16912449603)) (node (lf 10920940888539839889416) (lf 53331750363153) (lf 3440925) (lf 10920940888539839889416)) (node (lf 12550840499) (lf 6376087579) (lf 3309933) (lf 12550840499))))) (node (node (node (node (lf 1597573) (lf 33538661834789) (lf 15101288661) (lf 3482023)) (node (lf 97317584773257) (lf 12819226783) (lf 66527500755045) (lf 13422362659)) (node (lf 2214846481) (lf 44535120453701) (lf 16712114405) (lf 125357748158536)) (node (lf 97318121808009) (lf 123709085573265) (lf 3309861) (lf 97318121808009))) (node (node (lf 13221798021) (lf 2039989) (lf 1135030266031145164) (lf 3244417)) (node (lf 117110136283269) (lf 811075) (lf 2056427) (lf 123156577386536)) (node (lf 123705863954577) (lf 972888033719779464) (lf 2056411) (lf 14362173526)) (node (lf 7315234829) (lf 6107619411) (lf 3522869) (lf 7315234829))) (node (node (lf 4899020807) (lf 68723839311931) (lf 15101272225) (lf 10469269532)) (node (lf 14429708439) (lf 125907840344261) (lf 1648378493627121710) (lf 138550545711156)) (node (lf 55528894308389) (lf 7315497029) (lf 8120967233) (lf 136354877866086)) (node (lf 11745419407) (lf 9002984002601856041108) (lf 3293515) (lf 11745419407))) (node (node (lf 86321394720901) (lf 103915996946589) (lf 1099004218327990436) (lf 105563719991326)) (node (lf 1279055281669775372) (lf 56629748359175) (lf 15839396016) (lf 14228676692)) (node (lf 56627600613383) (lf 14027448519) (lf 3178761) (lf 56627600613383)) (node (lf 12953460909) (lf 123709622509769) (lf 3539297) (lf 12953460909)))) (node (node (node (lf 106662426886276) (lf 169328347856932) (lf 14698586269) (lf 3449251)) (node (lf 7674638256168252850312) (lf 1581121) (lf 66527500754985) (lf 15301640227)) (node (lf 2214830097) (lf 12101532526851584983048) (lf 16980549845) (lf 138551887888456)) (node (lf 10994736881380318609442) (lf 15101206733) (lf 3457321) (lf 10994736881380318609442))) (node (node (lf 4764803079) (lf 16711688373) (lf 1135026967093543068) (lf 92368640737296)) (node (lf 1237015) (lf 1859779) (lf 13429720636300764741676) (lf 136350717116456)) (node (lf 123708011454621) (lf 1695949) (lf 1711436586065690684) (lf 125359358771296)) (node (lf 12684992677) (lf 14295916691) (lf 3547567) (lf 12684992677))) (node (node (lf 4899086345) (lf 68723839311925) (lf 6913040483) (lf 13087506460)) (node (lf 18790662152) (lf 125907571875973) (lf 1958095) (lf 116561118134336)) (node (lf 88255274378863047984037892) (lf 15906513101) (lf 3162371) (lf 16912449643)) (node (lf 8781505959783715618958) (lf 1540282755446358038) (lf 3391829) (lf 8781505959783715618958))) (node (node (lf 112711552868493) (lf 9298023808194401697948) (lf 61029808365607) (lf 116558836432926)) (node (lf 52228882915351) (lf 127007486189767) (lf 811059) (lf 15033983072)) (node (lf 15503581351) (lf 13893165199) (lf 3277079) (lf 15503581351)) (node (lf 12953460881) (lf 136904298930389) (lf 3506533) (lf 12953460881)))) (node (node (node (lf 4630814725) (lf 9002857884217955877012) (lf 15101239453) (lf 3187075)) (node (lf 12013707411) (lf 12953575613) (lf 57731139051561) (lf 16912449571)) (node (lf 53330676293661) (lf 119310502125765) (lf 16443416757) (lf 126458065109076)) (node (lf 1532079) (lf 123709085524113) (lf 3244331) (lf 1532079))) (node (node (lf 13355786375) (lf 16845873339) (lf 53332690001951) (lf 109960827043856)) (node (lf 5838725143) (lf 55531042054213) (lf 15906676909) (lf 109963242962996)) (node (lf 303139) (lf 1695939) (lf 2048238) (lf 136354475212896)) (node (lf 8707709976289488437388) (lf 8043744303020015894674) (lf 3375433) (lf 8707709976289488437388))) (node (node (lf 110510650499207) (lf 68723570810909) (lf 55531981545509) (lf 123155772080156)) (node (lf 50029859676187) (lf 7822338331541218279556) (lf 16040714415) (lf 126456722931776)) (node (lf 99517413499013) (lf 1941709) (lf 3260675) (lf 99517413499013)) (node (lf 35737416605737) (lf 118761685926086) (lf 3539285) (lf 35737416605737))) (node (node (lf 96217938927759) (lf 12953575611) (lf 13208337187768711561254) (lf 126454441230366)) (node (lf 7010483411371519295630) (lf 127007083520135) (lf 2007251) (lf 1597547)) (node (lf 22542605918217) (lf 53331750412361) (lf 3490073) (lf 22542605918217)) (node (lf 3557187603) (lf 1117012018962530504) (lf 3457383) (lf 3557187603)))) (node (node (node (lf 13221568645) (lf 12819161239) (lf 16980287693) (lf 3441021)) (node (lf 117108525670547) (lf 869299194305052832) (lf 876643) (lf 13087604776)) (node (lf 88521357631633) (lf 114912455598217) (lf 2056315) (lf 138552693194836)) (node (lf 7315267629) (lf 1728595) (lf 3391797) (lf 7315267629))) (node (node (lf 13355901063) (lf 12550824091) (lf 6510338129) (lf 125353990062096)) (node (lf 118208171532435) (lf 55531042021381) (lf 139104127590573) (lf 125356405981236)) (node (lf 1351717) (lf 1053962173398220994) (lf 16779165886) (lf 15772450916)) (node (lf 7449468967) (lf 186922681647172) (lf 3539273) (lf 7449468967))) (node (node (lf 756683911430455428) (lf 139100906021045) (lf 13134550210374361710628) (lf 136349911810076)) (node (lf 981871590655615122) (lf 56630151028807) (lf 15973843120) (lf 138551351017536)) (node (lf 810742502202318980) (lf 5436465223) (lf 3416479) (lf 810742502202318980)) (node (lf 12953460911) (lf 118211594469526) (lf 3318163) (lf 12953460911))) (node (node (lf 927837190414786694) (lf 12953575583) (lf 130857387704486) (lf 11274616867)) (node (lf 855771350710796430) (lf 8486430125394151096454) (lf 1859795) (lf 16913031292)) (node (lf 10920940892388331929608) (lf 12396576851988690042896) (lf 3490077) (lf 10920940892388331929608)) (node (lf 12148170899) (lf 1794259) (lf 3342701) (lf 12148170899))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf323a9c2e30799 0xf3a174c2e9086a 0x9f40cc47558742 0x18742f5427784ee) (w 0x15942ec83d28eaf 0x1d6606885658ae2 0x18942ec475b886e 0x186e30e861a8ebb)) (q (w 0x119623284f508d5 0x15c2235c4fb0a6d 0x1d861e7875f8eba 0xef23b1c4f1079d) (w 0xbb41ee47658742 0x29c16683c68ecf 0x1da6126820c859b 0x12cc35f476b89e2))) (q (q (w 0x12cc38a476d8d8e 0x113c239476f8e3e 0x1adc1f886b88ee3 0xfc436747738d8a) (w 0x15ea3bac6dd0d9a 0x18942e6457b8c3a 0x4a436e45d98bb2 0x15f23bbc7370cf6)) (q (w 0x82407385a10c1e 0x1de6282851c8413 0x6623bdc5090a39 0x183c2d0477d851a) (w 0x1dfe13f853a8b43 0x148413d84c90a71 0x1e0e276845e8f03 0x11823c2c61d0b9d)))) (q (q (q (w 0x17942f147878966 0x1e2617983da8bc7 0x15f42e8c60f0ba1 0x1e3607383c10f17) (w 0x1cba3c7c5210a69 0x16841084791890e 0x110a3c9c2950b56 0x141436343fd87fa)) (q (w 0x15842bf450b8a16 0x16642ef85c68ac3 0x6622bfc18f065a 0x1e56251859989a2) (w 0x166e0c7855d0b35 0x1e5e2cf861d0c19 0x3a3ccc61d0b3d 0x17942d246fb8df6))) (q (q (w 0xefc107879b8baa 0x17b430385d28f3b 0x6623cfc45f077e 0x13c41e042838506) (w 0x17562f285d48783 0x17ca3d0c7850c19 0x1e962f487a38c4a 0x139a3d3c35309b9)) (q (w 0x3a3d4c4bb03c6 0x183c2d5466b8cd6 0xb2c233458d8b1a 0x183e29585028b57) (w 0x14723d5c4f10419 0x148429b47ad87e2 0x1ec630485528f5f 0x6622cbc0010b2e))))) (q (q (q (q (w 0x17123d9c25f04d2 0x1ec619680010f62 0x1ed62e7861d0b71 0x6623dbc06d0111) (w 0x117a3dcc26104d6 0x15742ad47bb828e 0x7fe0ff809c8ab7 0xcb42b486170b81)) (q (w 0xeec276845a8abb 0x15a62af85cf0bd6 0x5ea2f5c2010a05 0x148c281417b828e) (w 0x1b5415b86cc8f7b 0x1f06283851c8f7f 0xa7a3e1c4b508c1 0xe841e647c5848a))) (q (q (w 0xd9c25e833e879b 0x1f1e15584e509be 0x13723e4c2190a79 0x1f223e5c4e5035a) (w 0x13cc28e47c988f6 0x14241f2851c8f9b 0x13743e584c28f9f 0x1f4e29481988fa3)) (q (w 0x1d6a3eac36709c9 0x17942de475b816e 0x15e62b185788b7b 0xadc1dd47d781a6) (w 0x17462e8861e8fb3 0x154e2aa85530001 0x34a2aac50708c1 0x13c41de461f8ae6)))) (q (q (q (w 0xa7a3eec20f0fb7 0x3e23efc1c50382 0xec430747e181b6 0x1adc15b86be8c1f) (w 0x164e2b185928fc7 0x169a3f2c16b0331 0x165c0c745638ac6 0x169e029830e8b2f)) (q (w 0x6622e2c5c50659 0x17aa12ec26704ba 0x149c29b47e78a4a 0x1fae25984628fd3) (w 0x167e2cf861d0ae5 0x13722dcc7570b71 0x18230ec4b9069a 0x181c2dd47ed803a))) (q (q (w 0xefa3f7c5750b77 0x173c1e147f18f6a 0x13c31747f38abe 0x12fc23147f580a6) (w 0x474089864c8fef 0x1fee3c285728ff3 0x153e2a8854f0001 0xef22a8c22b0dbd)) (q (w 0x163a2afc55f0b9e 0x173e2ba858f8c0e 0x83a3fec75f07a1 0x129c3e947ff8ac6) (w 0xef43fd80cc8fa7 0x200e3fd83bc9003 0x201609b813b041d 0x90a3adc10b0eb5)))))) (q (q (q (q (q (w 0xe8440048078402 0x202e29085389013 0x83a406c22b0da1 0xc32407c0d30b3e) (w 0xb54233430d8562 0x204e02980d09023 0x20560a3849702f9 0x205e072857b0ae5)) (q (w 0x19b23f7c7ef01a1 0x7a40464819816e 0x207605780fc9037 0x14fa40fc0531029) (w 0x18942c54821850a 0x208e1d583d88c4b 0x8fe120823f0a05 0x1fa120c5291041))) (q (q (w 0x64c138407f838e 0xeac1e3426f84de 0x83c277845c84e3 0x13941a784de904b) (w 0x209e029817e869f 0xf44414c4ed08e5 0x20b603b808e9057 0xf5a3dac7b50625)) (q (w 0xecc1ed482f8762 0x30437d43db8182 0x20ce13d853a9063 0x18da41ac5d90779) (w 0x66231bc053009a 0x32a12cc25904c6 0xe5419540cb9006 0x20e6228847e906f)))) (q (q (q (w 0x38241dc16108e9 0x17641e8483d8806 0x20fe1d082e30eca 0x17ba2e8c5d10a5d) (w 0x181c2fb45ef8bca 0xe843f183be8bef 0xe142254841860a 0x17ce31285f29087)) (q (w 0x17b2312c2db0909 0x1dc0e745ed8c0e 0x211e06d8242908b 0x1c22424c3e11045) (w 0x14d2425c499091e 0x13e429c484d8966 0x132429b484f890a 0x214e1ca84e490a3))) (q (q (w 0x3f22adc55b0001 0x1cc047485580ee 0xa0e144828290af 0x140a42cc44f08e9) (w 0x113c23b4237846e 0x14e242ec2e310b7 0x17bc2bb485f8fa6 0x12d416384608bdf)) (q (w 0x99412d819890c3 0x2196228846890c7 0x218a433c45108f9 0x13443e9486983be) (w 0x1df4435c53d0a76 0x11a23bec4c90482 0xa1429d486d89f2 0x1d0a437c7d30332))))) (q (q (q (q (w 0x1fa438c70f056e 0xaac181407f8072 0xbfe15582fe8607 0xbf2229c2af08a5) (w 0xab41db42fd8556 0xb6615482d8876f 0x1d9a16bc2a905ad 0xaac180476787ce)) (q (w 0x130e25084c28603 0x12ba258c49b0961 0x4e40b444af8936 0xb1615082c482d3) (w 0x532161c2a10585 0x1274263414d826e 0xb0615082c0898f 0x16aa0a7c137029d))) (q (q (w 0x14343fb45ab8a26 0x204628988108fef 0x1f1a42ec48910b9 0x15640004195832a) (w 0x62ab80008ab3 0xcb20c7c595031d 0x170c19645578b82 0x17062e3832c8b2b)) (q (w 0x15b2196c5c90659 0x17942bb456d8c0e 0x16062d785808aef 0x155a0c7c617031d) (w 0x18642ca45578c2e 0x161630485848b2b 0x16ca000c6030001 0x177c2e545af8bbe)))) (q (q (q (w 0x15662ef85588b67 0x3a2e0c5df0b81 0xab40074337866e 0xaa6154800e855b) (w 0x3a2e1c685001d 0xaac00745c78dee 0xabe157800e8557 0x3a198c331001d)) (q (w 0x1a7c007433d867a 0x172e378800e8b93 0x3a2efc6e3001d 0x1b2c00745e58dce) (w 0x181e37f800e8c07 0x3a304c6eb001d 0x1bbc00746178de6 0x1a1635a800e8c33))) (q (q (w 0x3a31ac635001d 0x3419f400f8c9e 0x1e003833e801b 0x2092005c00b067d) (w 0x93c330433f828e 0x1254383464f849a 0x7d42cb469f8932 0x8340a286b583ee)) (q (w 0xb2c19546cb8422 0x3437d46e3872a 0x1b9e3a680070016 0x1bae25a838f09b9) (w 0x1b02377c7970419 0x137a378c6b705c6 0xb942a946f38992 0xf3e1e783d30752))))))) (q (q (q (q (q (q (w 0x1bde3a184930e1d 0x1bfe2d185ed08b9 0x1e5e1d283a30f61 0x34c3d8c7fb0785) (w 0x1e141e0820c8f8f 0x59c2cb48258f32 0x148429d459782ca 0x7940ee819890e7)) (q (w 0x7960fe884683bb 0x15ba0fec4c50a6d 0x1e3a000c0bb0002 0x2c406640bb8952) (w 0x211e13f88728adf 0x180a43ac2ed07ad 0x21de003800b001a 0x21e6033805b0121))) (q (q (w 0xa7a42bc05710ad 0x2d4068487b84fe 0x215c37d487d808a 0x103c373485790f2) (w 0xb3628b82cc90ff 0x2fe05f80c50df5 0xeea418c0c91061 0x1e3a440c2a50542)) (q (w 0x12ec13b48838976 0x21ee090887a910b 0x126c2ab85fb0961 0x22260cf84b0910f) (w 0x222e1d583e307b1 0x1eba422c2871089 0xa2c439488d8992 0x224602480d2911f)))) (q (q (q (w 0x1eca449c49f08b9 0x11da44ac4a30392 0x6ec42c48978066 0x17b43084899837a) (w 0x226e227851b08ba 0xef41e182bd0f2d 0xc444b42bd9102 0x146c3eb8614912f)) (q (w 0x146a44fc04d113b 0x15e430a48a18c1a 0x14ea451c51b01a2 0x223c33348a58516) (w 0x2212454c6df114f 0x1286439878f0942 0x116a442c4c909c9 0x13406948ab889e))) (q (q (w 0x22be029817c915b 0x22c62c786110a35 0x17fa459c2230d05 0x166e24d88890b36) (w 0x11f245ac4c90a79 0x225a45bc4c905e6 0xa2c33e48b9889e 0x22f602983109177)) (q (w 0xc42449c49b1125 0x9c15448bf86ee 0x230e02980d29183 0x172a049c0930779) (w 0x2316003800d0016 0x231e0a480490301 0x602464c5770199 0x120a465c0d30b9e))))) (q (q (q (q (w 0x77c0cc48cd8992 0x21de36d8876919f 0x23461a183450ad1 0x234e2a385410dbd) (w 0x33246ac77f0cf9 0x235e28d86150af2 0x227246cc4cf0f5d 0x17dc30848db80a6)) (q (w 0x9a444145f78a36 0xd5c3c742698a22 0xa0c134886a8c23 0x234c36d88dd84d2) (w 0x23236dc2230a8e 0xaaa46fc0790712 0x79c14f48e1801a 0x238e13f812110d6))) (q (q (w 0x23962e085fd095d 0x239e266816f08fd 0x34003800b0c11 0x47c42b47298e52) (w 0x1b6c2a286dc90af 0x23ae1d583de91d3 0x2372476c16708ed 0xeea3a6c7510e9a)) (q (w 0x104437348ef8746 0x23a43a648f1884a 0xd3427346db8db6 0x23a613b886a8e9b) (w 0x217a36dc2230db5 0x217e0f381df04ee 0x23ce38e82b70f8d 0x23d60f78125053d)))) (q (q (q (w 0x132442f84c9069d 0x21fe210887e91ef 0x1b6a292c5250a69 0x151438746db844e) (w 0x23ee2a2871e91f3 0x154a2f7c5ef01a5 0x21f643e856f1122 0x23020b1c16302fd)) (q (w 0x13e423f48c18016 0x23fe264853711fb 0x240629b84f908f9 0x23fe47f84c90f92) (w 0xa52481c28d10d5 0x104443b458d8b1a 0x173e2e780d0920b 0xf7a467c1e7119d))) (q (q (w 0x2382483c0af05b6 0x114a470c2ed05ea 0x7c1904453894a 0xb6419043298652) (w 0x129605083c685b3 0x242617a80c907b9 0x7843e988210331 0x133c3e8482183d2)) (q (w 0x243626885389217 0x1ca2410c82109c9 0x12ac22d490f91b2 0xd7c23942b5856a) (w 0x1804263435f86c6 0x23c00c808c86c7 0x23615f83c28033 0x11fa300c4c508e9)))))) (q (q (q (q (q (w 0xbfa3e4c47d0f92 0xccc215491186da 0xe0422543338862 0x10c6274852e8857) (w 0xc3a274c4c910bd 0x12d42734913856e 0x72423d8172922b 0x1574032447b8082)) (q (w 0x1a8424686aa8abb 0x153c2d882c2922f 0x246603580908587 0x246e25b815908c5) (w 0x155248ec45108c5 0xadc1e1491f88a2 0x248e22887c89243 0x156a443c1a3110d))) (q (q (w 0xcb41e780b30172 0xadc3cf43cf8b8a 0x1d743d1882a924b 0x249e1ca84e69057) (w 0xf9c494c3950895 0x24b61fd83bc9257 0x1692497c4510a05 0x24c610688c99192)) (q (w 0x332499c1130f8d 0x1e141dd47b18f62 0xef43cd820c926b 0x24e6268853c926f) (w 0x24ee26a82ef08f9 0x1bcc231818308fd 0x60e28684510992 0x3f2379c4cf0a79)))) (q (q (q (w 0x21321b5c44b06d6 0x1d5c450484d8a1a 0x24f60d8815e9143 0x221249fc2cb078d) (w 0xca24a0c39509d2 0xb624a1c2f3072a 0x99429a42d98652 0x12fc286852104cb)) (q (w 0x17c62b185f0928b 0xf624a3c75f0199 0x251c1e8494987ca 0x252e1f483d8928f) (w 0x14724a6c4c508e5 0x49c225494f87d2 0xf5c01f83d892a3 0x25561d583e512a7))) (q (q (w 0x11f24abc42505ad 0x256e22889598992 0x1f22071c40301c5 0x132449147c98992) (w 0x24fe289893e9247 0x146a4aec2570419 0x13ec4a9495f8932 0x258e20b83f692c3)) (q (w 0x14924b2c4950a35 0x132426e49678966 0x25ae0e184e292d3 0x14f23d0c7a10a35) (w 0xec44a9496d86d2 0x25c6290884c92df 0x13924b9c4cf1015 0xb2c19049758706))))) (q (q (q (q (w 0x137a4bbc2ed0706 0x133c26e497989a6 0x25f626784e492f7 0xf624bfc2ff07ad) (w 0x13fc23049818762 0x119c49e84609307 0x119249ec4f709fe 0x14343c34985896e)) (q (w 0x261e0df84c68f0f 0x8824c4c4b708c5 0xe14485498b8516 0x21a426f490b865e) (w 0x1792434c4b3109a 0x1c6c0058007001a 0x79614281e48e37 0x7840cc87d304ba))) (q (q (w 0xdc181498d83d2 0x263e190832b06da 0x21741718177061d 0x264e1f7877a9323) (w 0x118c013835105ad 0x265e2598461132b 0x5a24ccc02702bd 0x266e2398477037e)) (q (w 0x3324cec2831015 0x1ad4106499f8206 0x26862a2868c8d6b 0x268e02982e30eb5) (w 0x22be09b8139115d 0x1a524d2c5410d19 0x5bc41c49a78a86 0x26a605788d69073)))) (q (q (q (w 0x1a324d5c4c910a5 0x1e841de49419282 0x150c46e8696935b 0x22cc11386950d26) (w 0x2c00685c29167 0x105434445c3800e 0x26c608880d2935f 0x1fda4d9c3f30a39)) (q (w 0xf8c49f47f782b2 0x132440549b58756 0x26e61a982d6936f 0x34a4ddc6010a79) (w 0x123c28d49bd821e 0x22cc1078680937f 0x1e644e0c1370276 0x25d626789749387))) (q (q (w 0x1a423d6c5090f59 0x2716248868f1246 0x150434389410d21 0x1a5428d8499091e) (w 0x1a4c114822b0cfe 0x15144c9868c9283 0x250434185430d2a 0x25064e1860d0d12)) (q (w 0x20142d285d50779 0x22cc34089410742 0x175c2b189c09283 0x1a5c4d789c38eca) (w 0x15dc06949af9282 0x20544e249c780a6 0x4e44e38591115e 0x19fc02988b30d02)))))))) (q (q (q (q (q (q (q (w 0xfc408e8687045a 0x270c344850f0a3a 0x26bc34689410d2e 0x218a2c8c22b0d06) (w 0x21a4426868989a2 0x1a42434c6930a42 0x21a4264868f090e 0x146c341827b1016)) (q (w 0x1e64306868f8a8e 0x1a544a0869710d3 0x83c4d7868d0b22 0x22cc34081370276) (w 0x22be13d880a8b23 0x14ea27ac4f50f91 0xfa41ec89418436 0x13dc27985910d16))) (q (q (w 0x268628286971342 0x1a34343811d1185 0x164434583e907d6 0x26842d285770a3a) (w 0x1a04402822d0cfe 0x8ac34145919166 0x1a4c2e145918b22 0x1074347868c8b87)) (q (w 0x1a544e087990c1a 0xe3c273467f8b22 0x11d418486868d17 0x12ec348892708f2) (w 0x34c3c981d10992 0xa0c341824d0222 0x14dc13984c51066 0x4f4349813910e6)))) (q (q (q (w 0x16942bb859d0f46 0x4ec33f8647041e 0x148409b88b30d02 0x4ec434820e8273) (w 0x1a3409b88b30d02 0x1a5c2c886950272 0x4dc2c889a6826f 0x4ee25e84e68273)) (q (w 0x14f426785c3071e 0x14a4467852711d2 0x1a0c349827b0a76 0x164434a89a50272) (w 0x14143c74137826e 0x4f61d589488273 0x216a184c3ed0dc5 0x121c45c4479890e))) (q (q (w 0x170e28689668b23 0x226a323c3e312ed 0xcec485467f890e 0x2ac00280ac8677) (w 0x2b619a88f68157 0xcd624784950e75 0x2302340c44f0f75 0x212c48b4683801a)) (q (w 0x121c45086808d0f 0x146c412860c8d1b 0x1a46377851a8d1f 0x5f2349c14b041d) (w 0xb0a0bec167008a 0x7a427342c3826e 0x84234bc4bb0d2b 0x14d412283bd0f36))))) (q (q (q (q (w 0x1bbe20e864c8dc7 0x12cc42684f908c5 0x16ce2d985fc8f27 0x16ec2f6899108bd) (w 0x1f642e685d30f46 0xf423ddc44f0742 0x201617183a90166 0x212e10785f108bd)) (q (w 0x1d56066875f0ea9 0x216e22782e308e5 0x140a39fc73f1189 0x106439f48698a42) (w 0x5a244dc8d90812 0xb8c1e84169805a 0x22ce1d883de9143 0x45631681150c89))) (q (q (w 0x454082810d0c55 0x4563ab833e821b 0x34245cc2f3105d 0x1b2a460c0b70212) (w 0x4dc2cb46cb826e 0x153e09b854e8b2f 0x156a3cbc1370f2d 0x4dc2a9455b826e)) (q (w 0x156609b85588aa7 0xaf20c7c137031d 0x4dc00042bd826e 0x15fe09b857e8003) (w 0x166a43ec13710f9 0x4dc1e7459b826e 0x4de09b86b4879f 0x1ad639181470d49)))) (q (q (q (w 0x13860d881a909c1 0x15602a854f0acd 0x159e0a785590b0d 0x18622c3c44f1249) (w 0x1cd400680070016 0x23162ad832c8e6b 0x11d247bc12b053d 0x3041ec490b89de)) (q (w 0x12cc27349178766 0x14d42918428924b 0x14d60a3820e8853 0xa7a344c6891015) (w 0x11920d6c1b3035a 0x2dc3aa494982b6 0x9b24bbc10912cf 0x17124c8c191032e))) (q (q (w 0x14fa21ac4350866 0xacc46249a18506 0x269e1d089ac934b 0x18342b187850fb9) (w 0x10423e47dd8c2a 0x41c06849ad88fe 0x25541d5897e935f 0x270609f846292ab)) (q (w 0x2666231899908c1 0x6860d081a508b9 0x128e25184a70a6d 0x129e0fa81f70b2d) (w 0xbfa4e1c0530301 0x12443dd49c58082 0x271e3ae88a08f77 0x266c4e4c5590b11)))))) (q (q (q (q (q (w 0x16942ea87649397 0x116c2dc830a939b 0x82e0a3820a8b73 0xb124e7c03b05fd) (w 0xadc41249d18b6a 0x27562cb847693a7 0x50e0a181d70301 0x75e0a482bf08bd)) (q (w 0x275e0b382eb08f1 0x156a4ecc0530625 0xf624edc0b30172 0xae41e149dd89ee) (w 0x1e0e15b878293bf 0x33a4f0c7db0ed1 0xf424f1c0450172 0x27964ed855b05d6))) (q (q (w 0x3f401c81c702e5 0x48e091898b0516 0x1d924f3c98b0c89 0xa2c29e49e98f0a) (w 0x21da4f6c4c913d7 0x6024f7c40b0836 0x4bc33949f1809a 0x128c46e49f38242)) (q (w 0x51c126821091bb 0x27de006868493eb 0x69610881a50961 0x238c258c26310d5) (w 0x1c00589f691c7 0x27e6447866c93ef 0x23124fdc3950641 0x882462c2b905ba)))) (q (q (q (w 0x5c424049fd8a02 0x504125821093ff 0x51c0d2833e9403 0x280e4478674834b) (w 0xa0a4cec4a31339 0x107432c42838946 0x10743284a058e5e 0x12cc2324a078e0a)) (q (w 0x1bbe37786d29413 0x11a6286853308d1 0x2312505c03902e5 0x1662172c2b305ca) (w 0x6bc43587af046a 0x128c290884d1412 0x231644786728b33 0x1b54506c27b10e5))) (q (q (w 0x7d42cb8474941f 0x94c1084a1183ee 0x132423f4a138282 0x23644fb4a1588a2) (w 0x128c35e84090832 0x285e1b684dc93ef 0x118250cca0d0d65 0x128c13b4a1b88a2)) (q (w 0x666251819884ef 0x9723dcc4a30f71 0x128c12c425d8946 0x1f4625187d084b3) (w 0x218a3bec4a30ef9 0x128c3d948638946 0x21be251886e8f67 0x772003c4a3000d))))) (q (q (q (q (w 0x128c00541dd8946 0x36251800c8017 0x23a242fc4a310bd 0x128c46748e98946) (w 0x20862518820919f 0x2382274c4a309d1 0x128c4c648e18946 0x1a0e2518682931b)) (q (w 0x1f924d0c4a31341 0x128c34447e58946 0x1a262a0874e8947 0x1b1a50ec0070d09) (w 0x343034a1f9432 0x288e27c85369443 0x19122ecc5d91141 0x27ce4f986570252))) (q (q (w 0x2876006800b1439 0x21aa512c1531309 0x342e4486b8506 0xa3449c45c9800e) (w 0x1176227845c944f 0x28824cdc8971335 0x662510c0070016 0x1922142c28d050a)) (q (w 0x261c23c4a2984a2 0x46431544798ee2 0x28ae227845e930f 0x1b4a516c4110e69) (w 0x78c0cc4a2f8a86 0x28ce0c58a3183b6 0x235a51ac0b7133d 0x14da51bc0b70206)))) (q (q (q (w 0x28ee1818a3986da 0x1c006800b001d 0x28fe4fb86c6947b 0x290635382290da5) (w 0x159a2e4c00b0b91 0x214a00bc0170496 0x26922b3c1eb131e 0x30c30c49a58572)) (q (w 0x1f840cc4a43817a 0x23743a74a45850a 0xef412b85d0948f 0x30c05e86fa8ba3) (w 0x5a64e481689493 0x1b9a4e4c4cd08fd 0xe443734a4b8816 0xcec5254391870e))) (q (q (w 0x1f4c0f24a4d8836 0x1f2c3e941e58332 0x294626984e2949f 0x17661d085d90fb1) (w 0x119c23180251371 0x294e2dd83109373 0x2956088841d0c95 0x15c2481c90310dd)) (q (w 0x1e8c3b84a57938e 0x106c5254a598b9a 0x12d416384649497 0x2976084880094b7) (w 0x287252fc7b31099 0xc0a530c4090832 0x298e193832b06ce 0x1da2532c8c90421))))))) (q (q (q (q (q (q (w 0x181a3cdc3bd0f36 0xefa533c0bd0186 0x15143a8445788ae 0xa1e143822094d3) (w 0x139a535c1031001 0xfcc4944a6d8716 0x29be08480cc9253 0x20023ebc7d70bad)) (q (w 0x12dc2734a71816e 0x25de21b897694e7 0x5e1068017041d 0x29d620484190dcd) (w 0x197a53bc2fd0909 0x21ca3cdc41d0f36 0x28c44bc4a798506 0x2972130c2610f72))) (q (q (w 0x297633d8979816e 0xadc412804f0c3d 0x66253dc111049a 0x223c33d4a7d9392) (w 0x4fc1074a7f886e 0xb8c41a83cc9503 0x17d42c4899a879b 0x24d405980b90ab2)) (q (w 0xadc22785d90296 0x161e17183a10b0e 0x14722c4c0b714dd 0x20d621e85d987ea) (w 0x1e72482c4251209 0x21ca49ac147056e 0xa5c251499b84ee 0x128e22a876c852f)))) (q (q (q (w 0x1db605b810b0ea9 0x692537c1e709cd 0x22b20d2c7990eae 0x13bc3cf411b8236) (w 0x51c15b89351507 0x269615089a4926b 0x174c2b185ed067d 0x10dc3b6433f8bae)) (q (w 0x2a1650986ca8edb 0x8424a2c9451335 0x15ca4cdc147139a 0x13444ce49cd93d2) (w 0x25ca4f4c7b904d6 0x1db445349738512 0x2a2605b88a6950f 0x842543c22b150d))) (q (q (w 0xfcc3664a8b8ac6 0x33c1c380530896 0x40408785790c66 0xef440088770bae) (w 0x1b4c20c86ef0812 0x2a1c116869b0742 0x1bbe1158a890456 0x33a543c22b0db1)) (q (w 0x14344cb4a898b3e 0x704241499788a2 0x2a3e24b8740951b 0x2a46167815d08cd) (w 0xb1c341838309cd 0x118c2308523119e 0x1fae28687ea8d07 0x21342e184f90d05))))) (q (q (q (q (w 0x10a2341c4b30a1a 0x10a628684b30e9a 0x177a3a6c04d1379 0x2a4e00680070016) (w 0x24d254ac59f0421 0x170c4674935892e 0x148c2658876952f 0x6a41a8884d09be)) (q (w 0x118c4cc8461035e 0x1b5c28684b308a2 0x5d424a848f0daa 0x98613089049533) (w 0x148424388510dad 0x283437786dd134e 0x15e451a88a69537 0x9841de864d0bae))) (q (q (w 0x2a6c36a84b3109a 0x148454c869b0742 0x283437786dd134e 0x6643f289c884c3) (w 0x13341c184dc8fcb 0x170c291819910ee 0x2a32291c4b3109a 0x133426e84df062a)) (q (w 0x118416385230f66 0x1b3436b84510fee 0x12cc2888499091e 0x225418f8a328a47) (w 0x76c36684df09ce 0x1b5c3d9825f091a 0x118c27c8451109a 0x148c34d81551412)))) (q (q (q (w 0x269c54d86d50966 0x14443778a0d0dba 0x784272415584c2 0x9860f0882c84bf) (w 0x4e418fc4bb14f1 0x170e1f987308a47 0x1bbe1d085330dc5 0x280a3fbc2451335)) (q (w 0x1fde0aa87f712ee 0x1c2222ec48b08b9 0x17b422e45c38b86 0x84437185a30952) (w 0x226c397482d828e 0x141429085c3105a 0x22341d087f70a3a 0x170e29182450a0a))) (q (q (w 0x200405b888f0cc9 0x1af40aa811d0742 0x14143fbc51d07e6 0x8ca2e1c5c30d6e) (w 0x170c416c155051e 0x22560d484e68b87 0x226e4cc8463063a 0x19da48fc451123e)) (q (w 0xfd448f8589111e 0x12cc0aa83c90772 0x175c2bc850d0a3a 0x27e248fc3a1077a) (w 0x55448f89b30b12 0xef42eb85790a1a 0x12cc09c491f8742 0xc7426284dc92ef)))))) (q (q (q (q (q (w 0x5e4277846508ea 0x1bbc106813f02ee 0x34c4bb82450a62 0x15e40aa84b3023a) (w 0x17343d185d70ac6 0x10f41fa83a1077a 0x143428e83c90772 0x23144d989f88ddf)) (q (w 0x226c2aa48c58a1a 0x1bbc2c488c49137 0xe841de85d70af2 0x1bbe2e18155123e) (w 0x143437787f70d6d 0x225423145c38b86 0x6a423146ef9332 0x170c41647f79332))) (q (q (w 0x1db444786628b87 0x231628289b2905b 0x1a84462882d0d4d 0x27522e1c5c30d5e) (w 0x1762416c1f703ea 0x170c18283c90772 0x16e2462c43d0a0a 0x16e61ba84a905b6)) (q (w 0x1f5a48fc8e70331 0x28143ebc7650222 0x24d24bbc05302aa 0x23144bb89358742) (w 0x295406949778b86 0x55442085d70af2 0x23144bb86bd00a6 0x26542aa48418b86)))) (q (q (q (w 0x12cc282884d09f2 0x1c1b88088918b 0x119416b8021003e 0x1b8c0d581f1027e) (w 0x111c4c884dd09ce 0x1064204841d088a 0xa3c1d083c90bb2 0x141428e84b302aa)) (q (w 0x25de1dc88c50a62 0x10f44fb4991860a 0xc141e483b90bb2 0x170c42089910a0a) (w 0xf241dc88349083 0x207241ac505060a 0x18bc066828500f2 0x132c53d81110f96))) (q (q (w 0x111422385c90c92 0x198c20c8409083a 0x5542eb85790b12 0x20761d082b7077e) (w 0x14722c3c4890b0d 0x1a9c2c386ab103a 0x1a6434e8505106a 0x161c4bb86a88b0f)) (q (w 0x170c18288410d32 0x9c4ab84288b0f 0x118423187f7035e 0x12cc28684511332) (w 0xe8453f83cc804f 0x1d0401387470e6e 0x1abc1dc8305126a 0x9e2e185870d8a))))) (q (q (q (q (w 0x175c2b189c10421 0x107432f824d077a 0x5541d0884d09f2 0x24d43a084b30a1a) (w 0x124417189d4879b 0x5143d1891d0e8e 0x1b8c2e6813f0282 0xef427781f703ea)) (q (w 0x1d2c1d0879b0a62 0x12cc28681550df2 0x1b141e689350e82 0x170c2c386af004e) (w 0x13408c88ca804f 0x10a62b9811a879b 0x5fa298c04501a1 0x8d4136458782ce))) (q (q (w 0xa1e0b7828684db 0x90c04d8405076d 0x29da04dc2010bd6 0x1ee03e807b039a) (w 0x22e203ec5050c21 0x122c340424387ce 0x170e28389b2880b 0x1e5a2f5c5151521)) (q (w 0x67c2cd42a5854a 0xb0e15082c2833f 0x7922cdc3e512a9 0xa8c17241e584ba) (w 0x1ee0e3807a8547 0x226a0e3c27f11c5 0x122442d42e58a0e 0x1e5e15b87ba8d03)))) (q (q (q (w 0x1eba013c227004d 0x134452f479b898a 0x9a3ddc5210f5e 0x134c2724027845a) (w 0x13c06947f78706 0xac441b481d8232 0x1ea443548358086 0x13f411047a9872a)) (q (w 0xe844478a5c9083 0x2912013c02702aa 0x3e242ac28510aa 0x51410740dd81ba) (w 0x226e01a832490b7 0x1a8245cc3f50ef1 0x121c35548e38d3e 0x1cc219ac3350d52))) (q (q (w 0xcd249ac6a7091e 0x9a414189b70f76 0x5541478233134e 0x1aa2134c0270a32) (w 0x1a7e34f88e30926 0x238e013854702a9 0x114448e81af1331 0x28c40ca87e4923b)) (q (w 0x25561d089788fcb 0x151c3c8c7910e61 0x22340138155134e 0x121c3d4870882ab) (w 0x1ea438349578926 0x9a44ab873b091a 0x55401389a7111a 0x554259818282ab))))))))) (q (q (q (q (q (q (q (q (w 0x15e451a418384d2 0x195c1de85d70f53 0x238c339878f13d2 0x554259850d0742) (w 0xabc3f548e3911e 0x4fc003800b001a 0x1b8c204841911b2 0x12cc28683a10a42)) (q (w 0x2982371c8e302aa 0x1adc1ca84dd099e 0x238c37186c1091a 0x269c0aa84b30306) (w 0x9e1348225004e 0x55624984870e11 0x554383848d0e75 0x60e006866a82ab))) (q (q (w 0x2c0068007055d 0x162405b876084d3 0x1cee02686408dc7 0x194a3b0c9930e09) (w 0x51c40747eb883a 0x2324107480f80a6 0x332471c1f70166 0x1e6408a45658aca)) (q (w 0x255e0f98220822b 0x3f208ac4950229 0x106438d497780f2 0x11442d549798812) (w 0x103420f86e69323 0x70e0e18198932b 0x28f24ccca530ae9 0x108c4d9c40d083e)))) (q (q (q (w 0x1fae20a87ea9383 0x270a4eac2bb1095 0x3415449f7828e 0x27e616a82d10016) (w 0x222298c0b90a61 0x222501c021003e 0x260c49f4a0580e6 0x260e28784b30596)) (q (w 0x1b8c2b987990ed5 0x23644ca46e3946a 0x28ce0a3867e8ed7 0x1e643ae87630419) (w 0x291606685730ae2 0x2472214c4290c81 0x2dc522491d8966 0x5ee0e8817a94a7))) (q (q (w 0x128628782970941 0x199c21b810b14a5 0x133c4ce4a55848a 0x1e3c25d840d10ee) (w 0x267620f850f14aa 0x151c4ce80eb114d 0x235a453c76b0942 0x2374359499d8216)) (q (w 0x29562a388a70942 0x1c3252ec8dd0d89 0x297252fc641009e 0x2912453ca55114e) (w 0x45c33580b7086e 0x21dc00680070016 0x107c4f4840d1366 0x229c46c8523048a))))) (q (q (q (q (w 0x236450e41178942 0x45c20f840d0943 0x1d743b14117911e 0x232429a49b38ae2) (w 0x266406948c98226 0x21742f988149333 0x295654a80d28be7 0x1fbc1884a5d849a)) (q (w 0x229c11381168fdf 0x17c62f88210822f 0x96c43188cf14a1 0x1cd2453c38504b7) (w 0x45c20f840d11b2 0x294602988c0822f 0x105408b4a778e1a 0xe261c4863c822f))) (q (q (w 0x5260a482bb08bd 0x9fc3794a7b892e 0x103420f8734951b 0x2a5604a80a89523) (w 0x2a66088814714b9 0x182c3d1879b0d01 0x1c5a3cdc4930a36 0x151c367879b0f02)) (q (w 0x22e23c0c027022e 0x1e043cdc71d0792 0x45c38087150e26 0x23644bc4781804e) (w 0x45c01387811537 0x2a7627888a08f03 0x1b3a54fc2270d71 0x45c3c08547128a)))) (q (q (q (w 0x45c389879b004e 0xe144bd479b804e 0x9c296876f12f2 0x1e6c3c08455022e) (w 0x97e268825e8edf 0x101422e83470581 0x168c2a785ed0b62 0x114024821111c6)) (q (w 0x9144f486531532 0xc1401381170dca 0x1ae429181470ede 0x1c5436786a3044e) (w 0x1c5a291c027022e 0x1c7408e852311fe 0x283436787130a8e 0x1b8a291c117004e))) (q (q (w 0x194c447866f086e 0x1eec42686b913d2 0x283436785210a46 0x148e08b80270e26) (w 0x8b438e46e38452 0x1b8c36785470a46 0x2a6c08b80270e26 0xa0a08bc117004e)) (q (w 0xa1437945238f96 0x7860f081988dc7 0x27e400682af08d1 0x107c206800b000e) (w 0x1dbe03c80fa88d3 0x8423c0c4c50d01 0x1244ed479b828e 0x18140b284c6928b)))))) (q (q (q (q (q (w 0xf2c2ad847308ee 0x1a043a243a98752 0x6fc1b143cb893a 0xf2c340885d0b2a) (w 0xd8e1658324837f 0x1b521e5c88f0cf1 0x1ada263c6d7090e 0x169a2cac6c1091a)) (q (w 0x276c2da45a785c6 0x44444880d1058a 0x25ee1b7808e90bb 0xde19580370641) (w 0x276e1c1838b000d 0x272e17188051395 0x27a605b810301a1 0x272a13ac275100d))) (q (q (w 0xf5a4e5c75d0f46 0x6540cc4aa187ce 0x149c29488e708fa 0x1324274853909f2) (w 0x2a8e3a288e784f6 0x1b642a1888d0e9d 0x1b0a551c7451546 0x341554aa5844e)) (q (w 0x2aa627a851c954f 0xadc42584f10f3d 0x1cf23cfc147092e 0x1c2c38c879f1246) (w 0x1ab455483eb07ca 0x1c9c552849f045a 0x2a94551874a954b 0x13cc4a74aa38e8a)))) (q (q (q (w 0x17de2fb8472954b 0x29e425f826b0271 0x1e643c289e10cba 0x14c39e80d30ae6) (w 0x1d3c08e849f0f3e 0xfac3bc426b8a8a 0x1d3c135870b0cbb 0x1f3c38c426b8a8a)) (q (w 0x1ab436186d904d6 0x9ae11682270456 0x1c9c13586890e95 0x2134519873c8d13) (w 0x8a414b86c30d5a 0x14842a386d90446 0x126c135874b0d12 0x33a135caa30e4e))) (q (q (w 0x1c2c057868980a6 0x11cc16d8aa107be 0x185430585790f46 0x1ab427d848f0a36) (w 0x8ac11488330e96 0x8ca361c49f093a 0x1b6428c8543148e 0x2c00385c693c3)) (q (w 0xf6427b894e8b8f 0x2a9429d4a3387d2 0x1d2c519ca330436 0x171a4f0c17513c2) (w 0x171e48b89810832 0x34c23a804b02d1 0x2d405885790f46 0x146c46b86150c16))))) (q (q (q (q (w 0x171c1f3870b091a 0x21cc46c81090436 0x1d2c2a1874f0796 0x6344f086ad045a) (w 0x1b6437a849f093a 0xf841eb40b18d86 0x2c439941698756 0x2c6551872704d6)) (q (w 0x219a0c6c0c712ed 0x13dc1eb426b8996 0x3b407880cc8797 0x3c602987ee81db) (w 0x224a24fc7ab0779 0x122c0a387710f4a 0xd2c032449d893a 0x1ab64a982fe8b8f))) (q (q (w 0x16f406889070621 0x1b0e30a86130af2 0x22722afc4f10abd 0x18b237ac04d021e) (w 0x1a62385c1190212 0x40c44e80530452 0x1e9635b86650c96 0x1aea3d5c0410441)) (q (w 0x2272433c6b9004e 0x12cc4534893891e 0x6ec0c048a7909a 0x6ee0a38053102a) (w 0xb0449581011121 0x63c2d781bb0e02 0xd1c0d285fb0bfa 0x284c27781f508be)))) (q (q (q (w 0x158c3ab81150a6a 0x185430685790b26 0x1fac24a81470a36 0x1a8c38a86b90e3a) (w 0x14b411584150e22 0x69608b82230162 0xbb41eb84fb114d 0x25da0ddc3e712f2)) (q (w 0x2bc31c866f04f2 0x33c080810f0206 0x15e43f58979113a 0x1264029851b0c2a) (w 0x6ee35181bb0e02 0x1c440dd822b0e39 0x8a420a81a5022e 0x6ee15b88aa834b))) (q (q (w 0x1c8c286891d0d05 0x123c24a87030e4a 0x15dc309851b12be 0x249222fc0270d4a) (w 0x125439185af83de 0xa7429281dc8bfb 0x1c0c1cb85ae853b 0x34c026863b00a6)) (q (w 0x8ac395822308be 0x69401382290d4a 0x16be37f85348a4b 0x17f437fc7dd0a35) (w 0x18ec0298703072e 0x1cac22f80d3009a 0x149435a86a50456 0x9c11186bb0452))))))) (q (q (q (q (q (q (w 0x1f6c348445f834a 0xa74292c29f048a 0x1e143ee86b50a1a 0x18ec080851b0c1a) (w 0x17f214ec027021e 0x8ac395829d0736 0x40c31d867104f2 0x1a9420e8655021e)) (q (w 0x9c11186bb0452 0x1c8a14ec45f034a 0x17f624a845f8966 0x1a94306811508bd) (w 0x12a411186bb0452 0x146c0d28027053a 0x9c11486a50bfa 0x1caa08ac29d034a))) (q (q (w 0x9c08a829d8456 0xf9c43a4115834a 0x1e143ed853488bf 0x1fae2b985fd8f32) (w 0x26942bf81d302c5 0x117c124870d0566 0xe7c1d283a3041a 0x163c50983bd09e2)) (q (w 0x15cc2ba87990f0a 0xd7408780d30f8e 0x1be420e8a750cbe 0x2c411186c5009a) (w 0x8ac32081a5004e 0x18a42a64163822a 0x1e141de83a30b82 0x34c3e385730566)))) (q (q (q (w 0x9e40c641d380a6 0x74c081867b031b 0xd7422583e70e1a 0xe4420e8a750cbe) (w 0x14b421e81630262 0x9c0588409051e 0x45411586f9034a 0x58e11582290d5e)) (q (w 0x242448b83290559 0xf9c1c082ed08be 0x12444cb874683a7 0xee453a81d30e1a) (w 0x8a43578163034a 0x1c3454781150456 0x1abc0b18a7503a6 0x58e08a822b0452))) (q (q (w 0x40c31f818d0ce9 0x196444e8101021e 0x9263d083c2831b 0x9243f181470dfd) (w 0x1c1c029818c8493 0x1e84490418d8492 0x1a7c0c686a10d52 0x45411481a50446)) (q (w 0x9220c6c41d02c6 0x6342e4873f0446 0x1a7c0d284090832 0x1a820c6c22902c6) (w 0x92644e87f50c6e 0x31c08789770c61 0x1e9444e812904f2 0x1adc325849900a6))))) (q (q (q (q (w 0x58c08a869914c2 0x4a61148223083a 0x40c08381dd0c55 0xc411080010402) (w 0x2274067817f02c2 0x74428d86150af2 0xc40f786368063 0xe943488245053e)) (q (w 0x51444083bd09e2 0x146c30687dd0f0a 0x94c0a740319162 0xe8c2e286910b0a) (w 0xef415c82b309e2 0x18343ee87850786 0x1a8434e835d0a36 0x19b20a7c5c90c92))) (q (q (w 0x33c02986510206 0x146c46b86150af2 0x94e05780c703bb 0x2a4c1c3897b07bd) (w 0x92402180530532 0x1e141de839f113a 0x94c018851b0c1a 0x115420c8129029e)) (q (w 0x107408a84090162 0x58c0138229031a 0x219433b4299834a 0x413b8897097e) (w 0x2692000c2790a1a 0x2d45038a3d06ba 0xe8c14c80010206 0xef404982b109da)))) (q (q (q (w 0x4fc0a288810786 0x182c3ee87850f46 0x9e428d81dd0c1a 0x10f40a782530062) (w 0x58c08a80b10812 0x63420e841908aa 0x4a40d280270452 0xc64cb86868003)) (q (w 0x408081310491 0x8a41dc818d0062 0x26ba000c1a502c6 0x23844fd4031809a) (w 0x2c00680070552 0x1722081c41907ce 0x74c08141298832 0x608a80010812))) (q (q (w 0x1a9439584950e45 0x1ca4013871a8207 0x53e1c78a1c822b 0x109a0b1c3e713f5) (w 0x11920c6c5270a42 0xf5418041a58596 0x135417c847c83a7 0x32406082a883bb)) (q (w 0x34c01582bc8493 0x2852129c08d019a 0xa92020c95b0082 0xf0c1de802b002a) (w 0xf5a14cc0cd01a6 0x602152c2ab055a 0x6060ec80510b1a 0x50c1058149094d)))))) (q (q (q (q (q (w 0x113c2c5859d0bd2 0x7f441541498912 0xace11686a283fb 0xd9427889d50751) (w 0x1e8c41583d31142 0x17cc0b381490eba 0x8b43518053028e 0x113c38c86e5049e)) (q (w 0x2a6c38f82e30912 0x8ac36741678e2a 0x6fa0b3c1670573 0x1e8c15a88a107f6) (w 0x15c41b087570eba 0x1d6406887ef0ae6 0xb8c244844f08da 0x59e0b38a9e856b))) (q (q (w 0x8b435180530be5 0x210411381610d72 0x2dc337828b0a76 0x59e38a8167015e) (w 0x13241cd81e909c9 0x93c08481810c72 0x9cc13d82830d9e 0x27b43378147092e)) (q (w 0x2a7c08b871f116a 0x59c38b822d0d46 0x13d42ec41678e2a 0x60638b83c9060a) (w 0x21043d187810a71 0xad412780af0292 0x1b3c08e81170e3e 0x19bc0b0828b0456)))) (q (q (q (w 0xacc029875b0be6 0x60417182270d72 0x1c6437281670e26 0x13b43ec41498e2a) (w 0xb7c18541678f3e 0xef2159c35f0303 0xbfc1ef4301874a 0x14f427d84cf0617)) (q (w 0xd9c17f43658a76 0xe7e2da82c08723 0x22b21d4c0c71315 0x9ec29e43d58232) (w 0x125e17f836d07f7 0x21a225fc0c710a9 0x11f227ac1fb0a22 0x13e429385290fca))) (q (q (w 0x1d422a6c8510992 0x15c502457f822e 0x162e12b89368b0b 0x1e143ab87830775) (w 0x12c02389ca8777 0x9ae17c826a8b1b 0x24f22cec11114b9 0xcaa2e0c93f0596)) (q (w 0x173c40a45c593b6 0x103c00345cf80a6 0x113c42545d98842 0x129628b84a48bd3) (w 0x26604a809901d1 0x1292315c2570421 0x7e42a744a5875e 0x63e16085b1031e))))) (q (q (q (q (w 0xb120fcc4991385 0x51c2f442c18686 0x13ac27885d0858b 0x14c1a482c28ba3) (w 0x39c1e18093008a 0x1754066889101a6 0xaaa161c5770ac2 0x29b204bc023012e)) (q (w 0xce42164349897a 0xbb400345e9865e 0x45c363463991c2 0x24ca34ec7cf0d76) (w 0x1194158869f80a6 0x8b434c86b90d6e 0x1b1c34e88670cba 0x10444b98a1c8e33))) (q (q (w 0x1c6432584250f72 0x66238cc6c70272 0x1ebc11a87598396 0x4e438c81af10e6) (w 0x1af209cc6c70946 0x219c2858139129e 0x253a09cc6c70d3a 0x1b1c34e88670a16)) (q (w 0x109420884a08947 0x1f8c34f864a8943 0x1ae432e84a10d6e 0x4e4363869d10ce) (w 0x8b434c84a30d7a 0x128600180a88273 0x53a251c84314c1 0xfa43bc414f870a)))) (q (q (q (w 0x1a761f487c08a17 0xb66190835105b1 0x139c27281b30eb1 0x9f44864719846a) (w 0x1d6612c829e84fb 0x1b123c0c4c91445 0x202435c47838456 0x150435e47a18d76)) (q (w 0x22ca3f1c6c70f4b 0xd7c22147e585b6 0x20262a087828feb 0x12f4404868b0d79) (w 0x14f429384cf143a 0x9ec4358833143e 0x79c47444bd851e 0x245225ec4bd0d17))) (q (q (w 0x218c54b48098716 0x12d450d481583be 0x20bc4b782fe9097 0x21a606383de90cb) (w 0x220602580470aa5 0x1b1a2cac3950b29 0x128a453c5410f5e 0x229a251c4450892)) (q (w 0x128c35e48a786d2 0x151c50c44a3914e 0x128e2518a610d7a 0x229e4ad804105f9) (w 0x1b1a3f1c4a30fc5 0x3e2456c4a30a86 0x2bc05b866504f2 0x192c087804f0196)))))))) (q (q (q (q (q (q (q (w 0x1adc0a7840b0806 0x1f8c1cd86310892 0x1acc35c86bb0742 0x32e3f18395115a) (w 0x90e1c082431439 0x1adc24c854d0d31 0x1f8c2ca80cb0486 0x101c0a740cb869a)) (q (w 0x32e3f180cb0487 0x53c1c0c40110a1 0x165625186c70f4a 0x128c36383950f49) (w 0xb9c16f89a48fc7 0xffc4a9839085cf 0x1af4222814f105e 0x165425186c70a82))) (q (q (w 0x11ac1eb43ff8fc6 0x1b1c12187a48b2b 0x1aec4d386b90946 0x1992065c0cb07fe) (w 0x175c2bc828b0b12 0x24a2121c3a1077a 0xffe06586c50892 0x101c29d82430d71)) (q (w 0x1af43c186b30802 0x90e35e814f0196 0xda61b483670b29 0x11261828aa90721) (w 0x20bc22483ff0d6d 0x1aec1b48a1d12de 0xd3435e84450486 0x4e42a280cb0d8a)))) (q (q (q (w 0x32c3c186b30d8a 0x90e1cb89508197 0x12fa1cbc1ef11ed 0x32c22543ff823e) (w 0x16417883628197 0x112600484a086c7 0x2682250c06b11bd 0x158c24f44a38f2a)) (q (w 0x12fe2f087850bce 0x151c38f8a9b0e25 0xd5416b47958a86 0x14a451840218042) (w 0x70a1aac4e50a6e 0x16120d5c2350356 0x1fc07b41c3871a 0x1fe10080db0442))) (q (q (w 0x27fa06dc46d037d 0x8740ff41bf85ee 0x20e40e5822083ff 0x218417e42f782de) (w 0x12041b6838d801a 0xecc004851508a2 0x24ec0064585876a 0x118c1a982d70f4b)) (q (w 0x114404d821308ce 0xebc27d80050a2a 0x11fa04dc3b50766 0x114404d82190b0a) (w 0xdb4060838c8137 0x24240847f0442 0x26c281823d0a56 0x84e28a845103f6))))) (q (q (q (q (w 0x119c23183530f49 0x7fc05082151372 0x140c11f852b0426 0x14540fd84510136) (w 0x5bc48d81988137 0x28604d851508a2 0xbdc0cc82151311 0x26c28a81fb012a)) (q (w 0x6cc10b41ff88a2 0x6ce28a815908c6 0x26c05081ff14fa 0x8da04dc1fb08a2) (w 0xce410b8199076e 0x118c17e89b9096e 0x1454001815d0bd6 0x7fe2a287208143))) (q (q (w 0x20e40b880a10555 0x7ec228847f08fa 0xaa2050c4c90136 0x119c01289b9037e) (w 0x7ec22881590366 0x246a012c09b0a2a 0x204415441b38a2a 0xaac0ae81bf88ce)) (q (w 0x114423f847d02e2 0x1324050809b0a2a 0x57415589588143 0x1454228809b037e) (w 0x6fe17d89fe82e3 0xb4c003860f123d 0x94155815d08ce 0x5c404d851503f6)))) (q (q (q (w 0x256c17c8451037e 0xec43de40258142 0x1a8c01386a48137 0x144c4fc84608143) (w 0x1c74013872a82bb 0xf1c207844882e3 0x104c2e44213875a 0x151439b4237880e)) (q (w 0x22442988552847b 0xbde2a6869a847f 0x1f6217dc513125d 0x12c2c1854f074a) (w 0x104c3734353808e 0x1054548438d880e 0x69e0d385c6876b 0x25da0e9c03f03a5))) (q (q (w 0x149c41943b7824e 0x140e28387c28903 0x169a295c4931225 0x6ac38c45318922) (w 0x160e08f88548a9b 0xb121ddc2b70775 0x7641e642c58916 0x63e150818e879b)) (q (w 0x5a2c2c0530b19 0x1e643cd40178542 0x169e150885c8b1b 0x171e387848d0e91) (w 0x183e3a484870e85 0x212a38cc1e714e5 0xaac4ad479b858e 0x1e96006800b000e)))))) (q (q (q (q (q (w 0x24ec3d284b512d1 0x162a3dec451072a 0xe043de45d18ba2 0x1ac424787488f7b) (w 0x1b5c247869a8f87 0x1f642a187c28fb3 0xa0c25b892703c6 0x9c24085270a76)) (q (w 0x21aa3e1c7bd134e 0x133c51082c7144a 0x1ac43e1839506aa 0x269c3de8749091e) (w 0x133c42f47d9804e 0x1c6436b47e392ea 0x1ef41ca854310d6 0x296c2e447198fb2))) (q (q (w 0x249c26781e30352 0x21ac1ca84b70f96 0x269c38c87c3091e 0x269c11483348e33) (w 0x150c26343358e32 0x9c4d3860f066a 0x1e9c3e843358e32 0x1ef627488848f4f)) (q (w 0x13243e8835709b9 0xcd438c8395004e 0x1f4c0e0847e866b 0x124c39f41c189f2) (w 0xe141c78a930f4a 0x1c6626483810f96 0x62c10cc2190a75 0xb5c003801f0a4e)))) (q (q (q (w 0x54c2738385071e 0x5540f184b7144a 0x21ac00fc7190d0e 0x5561dc89a7066a) (w 0xc2a19ac38506e5 0x1b42185c0090182 0xdce36e86cf02aa 0x1434259886d1099)) (q (w 0x1b603681c28d0f 0x112a0e1c5630ed1 0x45c3304719869a 0xc44160830e8e7f) (w 0xc3e3fd86888583 0x190a356c6ad0795 0x105c33047a5809e 0x1f4611686b08f87))) (q (q (w 0x1e723ecc4131441 0x4e23fdc79f09de 0x1d7c3444811844e 0x2692344c3a11142) (w 0x1d4c45e892d06c2 0x1e143ae85bb077e 0xe842b985710aea 0x14c21b0c2e30922)) (q (w 0x48a3afc3a10fe2 0x198427ec8a509fa 0x34c11586df0222 0x2e405b867d06c2) (w 0x1d2434480af0166 0x1f4402981750e9e 0xfbc38f83e90e5a 0x288425a86ee86c3))))) (q (q (q (q (w 0x1f440ba839b0816 0xd842288507040a 0x160a377c70f1022 0x132c3e5847f043a) (w 0x198433e86ef070e 0x46408881090c86 0xd86387836108a2 0xd8423fc9cd01a5)) (q (w 0x1f4438780530aa2 0xfbc38f83e90e5a 0x21c40a387fa86c3 0xe8440883610e86) (w 0xfa41f7872d0e3e 0x1ffa1b0c70f0fa2 0x59c3cf85d709de 0x1c3c4088167828e))) (q (q (w 0x1f0a265c7430fa2 0x14c11386c71532 0x154438787d10e86 0xd843e084cb0e3e) (w 0x33c41a83be86c3 0x17742ed85790f0a 0xca41d082db07a2 0x2bc0638a670e5a)) (q (w 0xfcc3d6871f072a 0x200c1ea432986c2 0xe8411586df0fa2 0x13dc194894b0e5a) (w 0x1eb438f83f30a3a 0x49c494432986c2 0xca61b083290c86 0x28cc39683a114e1)))) (q (q (q (w 0x1b7c194867d0212 0xd843d6822b0e3e 0xd86541879c8653 0xefe21b88bb0a75) (w 0xf4619481550ea1 0x1d2424782290d61 0xf4439c88d311ce 0x89c265c751134e)) (q (w 0x13e425b82e48aa3 0x1ce41df82e590d6 0x14ea1dfc4cb07a2 0x2dc33e828b05ca) (w 0x1b7c08e83bf0eaa 0x141c28e85510456 0x122c24887430e1e 0xf4439c88ff0e92))) (q (q (w 0x132a172c6b10996 0x132a1dfc6df0456 0x149c29d45519022 0x11ec44d81728bb7) (w 0x6640f4834888f7 0x190c23d82210402 0x51c1b083cd0562 0x27f2363c38b0d62)) (q (w 0x12d4163855508f6 0x28841c586c70e86 0x22d44f584d10bb6 0x19f4363c28b0de6) (w 0x4743aa80af016e 0xb941e887390742 0x1bbe26583bf0aa2 0x47436380af1001))))))) (q (q (q (q (q (q (w 0xe8437784370cfa 0x132c17283d10e72 0x1d0a172c3bf0aa2 0xf241fa81670f82) (w 0x154426583d10772 0xb96172870f0d62 0xb96172822d0995 0xef41d183a51349)) (q (w 0x4443e343bf8786 0x1aec11383f687a3 0x132e1dc830502ce 0x40431d839b0895) (w 0x14c26580d307aa 0x59c35d86db0e42 0x1fcc30644cb8af2 0xadc117872b12ca))) (q (q (w 0x132c2eb83c2845f 0x8bc36844cb856e 0x8be0b386bb0996 0x1ae4433854505c9) (w 0x251406944cb8d76 0xd6c2614551819a 0x264c36241b5836a 0x130e1dc84ca86b7)) (q (w 0x1af2265c1010195 0xfac1f987730986 0x14643c186b30d6e 0x53c29185388987) (w 0x1f24264838109f2 0xb7616e88be829f 0x78235bc2b10a61 0x15e41ea41e183d2)))) (q (q (q (w 0xe6c45e86310b7e 0x124418286f106ea 0x46423f46c78d82 0x14c28c87830d66) (w 0x230223fc22d0d32 0x1282377c0b70ffa 0x160c20d8a1d03d2 0x192a250c1270816)) (q (w 0x14643c186b30fae 0x136c3f684648b07 0x6450183350112 0x1a1403c86bf00ce) (w 0x30c05e8a1d0f2e 0x32c250841b03a6 0x18c409385830816 0x1b1c377866508fe))) (q (q (w 0x1acc4c986b90742 0x1a6402985190f06 0x1b0418286f1045a 0x2dc3d04067829e) (w 0xf2426588a50cca 0xd6c261851d09e6 0x14da033c0670a32 0x13dc356407989e6)) (q (w 0x19c51986ba8113 0x1af42a2813880cf 0x14643c186b300ce 0xcbc19c842680cf) (w 0x24f400e85aa8197 0x12dc34a413989fe 0xcd624c88bc829f 0x14fa1adc06b1035))))) (q (q (q (q (w 0x151c51f44279082 0x840db447f8a86 0x1286063888a8043 0x11dc2628161084d) (w 0x2dc1e9442788e6 0x1b1423f86b287a7 0x2452033c4bd00ce 0xdbc4e7447f871e)) (q (w 0x102420c890e897b 0x1ca426783fa8987 0x1bfc3888413080e 0x1b4411481030d6a) (w 0x1464261872d0a86 0x132e111806687f7 0x1cb42a186d107f6 0x41c33843fb8986))) (q (q (w 0x14a4026877f113a 0x136e0f788cf0c76 0x123c30687850a4a 0x19c3528725137e) (w 0x88c13d822911ce 0x51425389ba89ef 0x1a4410884ef0282 0x1f1424786e90e4e)) (q (w 0x182c2b187a309b6 0x1c944df848f0c2a 0x1a9411188e700ce 0x11fc203872889b7) (w 0x1c4426784db03d6 0xfec13d853d09ee 0x130c39685430da2 0x18ec2c989f087f7)))) (q (q (q (w 0x1ad40e881ef0c2a 0x19c426829f0a36 0x1a942478223052e 0x9ec4db87250a42) (w 0x1504368872d0452 0x88e1fd87210a8e 0x88a1fdc3950f79 0xe542b3429b8536)) (q (w 0x1a94026889288ff 0x4c431d81010452 0x1cb42a087210446 0x22d43924223941a) (w 0x1cb2111c29b0446 0x151c39085430832 0x243a14dc2230da2 0x151c390829b0812))) (q (q (w 0x88c36885430e5a 0x8be11787108447 0x1f2a14dc11311b5 0x111c1ec44c3898a) (w 0xb9438f44db81f2 0x167c4de44f78e5a 0x1f3c352452592ba 0x105c328453f8d46)) (q (w 0x160e0a3862a8acf 0x10ba178c2f10641 0x106c003463182d2 0x192e097840b1086) (w 0xcbc19c82ed0c61 0x18c60f3834885db 0xbb4240886b000e 0x192e00083e70c96)))))) (q (q (q (q (q (w 0xe5419283fb0605 0xb24001801d065e 0x1a8c24a87148593 0xb2452d810302aa) (w 0x95c0a38a8a8207 0x194c35187150c2a 0x296a332c1550a36 0x40c11186650592)) (q (w 0x192c27b82290836 0x40e20984cb0002 0x9ec24086f3000d 0x194a081c22b0206) (w 0x1c6a164c65502aa 0x1204379872902aa 0x1ea4335464b84f6 0x17c4df82430c2a))) (q (q (w 0x11fc19185c90c2e 0x28f41fd82a90556 0x1204379800b001a 0xfb420b839504f6) (w 0xc8e08182230c96 0x30412482ab0641 0xf9c15242498192 0xf6c4c08638854b)) (q (w 0x2a1fdc3e70182 0xf9c064896f0ece 0x11fc1fd82a488ff 0x21aa081c1030646) (w 0x218a081c1030c62 0x16cc25742a584c2 0x1c82191c34506fe 0xca439c4345822e)))) (q (q (q (w 0x5260a487008653 0xdfe26a82f90b29 0x1c8c38881670e05 0x59c36640a18142) (w 0x18aa1fdc6d50d9e 0x59c32c447f8ac6 0x59c3a144d58ca2 0x192e36d80668b67)) (q (w 0x19a071c0e301d1 0x52438840e9844e 0x89e2a287748293 0x199620884250e35) (w 0x1e22342c7ad0e0d 0x8e443942498492 0x195211cc5050136 0xa3407d46918846))) (q (q (w 0x1c15640fb80ee 0x1a6c51486b0851b 0x8be11787228d2b 0x1a6636983e90da1) (w 0xa32356c5450d61 0xf94381428d8016 0xfac38846b387e2 0x195a359c6b30e02)) (q (w 0x106c38d46b9945a 0x1af6544895c8d77 0x13cc1e58a390111 0xf2e08889868113) (w 0x198c35fc7cd1149 0x23fc355883f016e 0x2dc27e86628d83 0x1aac41f88ff015e))))) (q (q (q (q (w 0x2244a744fd91fe 0x1472044c8ff07d2 0x283435846c593ba 0x1b1e11586af0a82) (w 0xf1a36dc8cf10f5 0x8da1e3c4f309f6 0x1b1c353827b0de6 0x13c083889c846f)) (q (w 0x1abc474801f0d42 0x1b1c35382370456 0x9ec0d684e6803f 0x4c41cd88e903ce) (w 0x7c31786c70d4e 0xc2c07084da803f 0x22d42ed84fb018e 0x9fc3bf8a8d038e))) (q (q (w 0x23a40c9801f0cc6 0x8dc35181550d4a 0x1b1c353822b0d5e 0x4c60aa86a2803f) (w 0x8ac3578103003d 0x83a00fc6c70d4e 0x158c27784ed08ae 0x40e30687850c2a)) (q (w 0xe44047801900c1 0xe4c0484019897a 0xfb409886ae835b 0x294033413187e6) (w 0x1a944aa8662814b 0x13cc3518a33114a 0x8ac34d851d0f5a 0x22436086a4846f)))) (q (q (q (w 0x1a8c35382370d42 0x8de115869b0a8a 0x1ac2185c3c90a7d 0xee42858237846e) (w 0x8da185c3e90616 0x8de4c986a5022e 0x7a41cd81270121 0x21bc317804300c6)) (q (w 0x207406980e7144e 0x2dc2bc85810cc6 0x4443b2883f0bae 0x1a8c27e86490d2a) (w 0x8dc09883ef0d42 0x23fc35586a5022e 0x18e185822b0d36 0x4a620488d90251))) (q (q (w 0x150c00fc01f0d35 0x4c409486b08263 0x7a031c0630d5e 0x7e03186a70a8e) (w 0x4a6268896b0a71 0x1abc03e834d0a99 0x70a03ec873003e 0x248404d85d703e6)) (q (w 0x1a8c35086a908a6 0x23fc32e88d90b36 0x8ac34d84110c92 0x1abc28281170d4a) (w 0xc00c4131803e 0x86c16b813507be 0x139c232839d111e 0x66403381af0262)))))))))) (q (q (q (q (q (w 0x14cc11a81ab0f66 0x23fc32e859b0762 0x10443d788730396 0x45c35288d90b92) (w 0x18c00f86af0456 0x114c11c81988033 0x72c00c88c51106 0x172443987af0b36)) (q (w 0x197446c850511fe 0x45c352801f0d5e 0x8ac34d86ad00fa 0x18c353801f0d5e) (w 0x7e19c88648033 0x176a031c4f310d9 0x99c033407d8516 0x55e0ab80668263))) (q (q (w 0x2a20e1c21700cd 0x28c03340a9840a 0x29e05380668147 0x19a0e5c21500cd) (w 0x145c03342158a22 0x8d628a8066842f 0x19a112c22500cd 0x56403341fb83f6)) (q (w 0x8ce102823282b3 0x9ba0afc20502bd 0x9740334237840a 0x9763d980668473) (w 0x19a133c8dd00cd 0x81449e426f859a 0xb5e4c68066859b 0x19a055c2050155)))) (q (q (q (w 0x17ac03341e583ca 0xce63dd80668617 0x2a52136c20504d9 0x12940334391840a) (w 0xe7627a80668727 0x19a012c02500cd 0x81410940678366 0x84e10284488367)) (q (w 0x170209cc2050271 0xf043494205840a 0x88c39542bf857e 0xfa60a082108783) (w 0x1552224c04f1379 0x115e42684b309f2 0x60e00580070305 0x1c32252c5890db9))) (q (q (w 0xf8c43a44db9186 0x101c00684f58756 0xeac22f44fd8826 0x1c1558aa088bf) (w 0x104c27e845f0016 0x1aea22fc3ab080e 0x253423544fd8816 0xf9c1ee83d905b6)) (q (w 0xb9601382e48a17 0x1446209840710ed 0x127a164c2c90cbd 0x15aa24fc7990f0a) (w 0xef2032c0650aa6 0x158c2ea86230862 0x1a4439644318b4a 0x137a28ac24f049a))))) (q (q (q (w 0xa720d5c80b0356 0x1b4214ec6d10446 0xd3421645158a2a 0x9a4259815c8a2f) (w 0x136429b4533885a 0x14fc0c481a48a7f 0x100449f801b00be 0xe641c18533075a)) (q (w 0xc9c190834d072a 0x25c17d41a58596 0x25e1d68401127e 0xc0c4c8879b085a) (w 0xf2408b82fb8bd2 0x166e21e81a50a26 0x191c20f840d0a65 0x8c0f5815e8b83))) (q (w 0x172652d88090c62 0x23a41c884b71291 0x234c2e4842d1302 0x10f416589b50b82) (w 0x2cdc59b0446 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16980385985),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(11,6247229766788940270430939452162054),(12,1376296),(15,1035948325315731656),(16,584371778990724007074964283556),(18,15504023604),(19,16979255381),(24,1261030437732663313),(27,972891882211803271),(32,15504023687),(42,178283314408939000453610389508),(49,1130533264211607716),(50,188186834870795995242748231684),(51,125909249400884),(54,61964864567030738534408327),(60,2007278),(61,69823804974946434722029711),(62,1794207),(63,510088727061811315073701036176),(68,136904298913992),(70,186923755413509),(73,186922681163795),(75,4685803661178187148815743591948422),(76,6936696433976968110220),(77,9335151503865624060082),(80,626466576546281789593043517493),(81,86321663090740),(82,117108525670452),(83,117107988668468),(84,702643465285042229),(85,116558702747701),(86,15503827137),(88,876630),(93,139104597016685),(95,9150553421901131186296),(101,138553499222223),(109,7261357684284088551168453196193858),(110,8080529676185585819798),(113,465521675725584822268471689356),(116,2039860),(118,153938003746847),(120,31435023117833410527363094),(125,788217906391629969),(129,1697912591500353589),(134,711654512695975969),(138,9335034403677772824780),(139,2072663),(141,153938137784337),(145,69521536464407450164109462),(148,137454792868015),(152,103915459944500),(155,6247244621162532862840330510188548),(156,567040921078029975301299183669),(157,114362968047789),(158,136903627808918),(161,89464348029149190027550728),(164,9187505487084370067540),(166,10773132750418941878276),(167,125908041441425),(170,123703179010133),(171,95118829854772),(172,125905692565556),(174,8707894651365021622478),(175,774711505958502453),(177,1013428127148851396),(179,454910296507981865),(180,123709488275654),(184,1139547059529613432),(189,89467041267314542250369062),(190,10920940922624901677063),(192,99135754595081671299113028),(193,981897982155931678),(198,138003743408332),(199,17613974854745491238302311272268480516),(202,1071976571437711533),(204,12483674284),(207,4575283464424686755886),(208,13134550210374361653293),(210,69218973125754597615566982),(211,1207024624592855044),(213,139104194756797),(214,7563957791725995524232),(217,73752555643291295095513141),(218,138554371768461),(221,107598382910852910686052425),(223,127008761372807),(224,1130534363857297580),(225,9002857882567748780084),(227,12953313437),(229,11074183220),(233,1035947224730230935),(235,107598235323386772274356229),(238,127008761372879),(240,12483698833),(242,783720903834050612),(252,10921017467326362361892),(253,1466420),(254,124830814715678308998627350),(255,1008923972664475713),(258,567041827846181647173513412661),(260,18135842874291025558609932),(261,11363649245956354228265),(265,85771907293237),(266,16980549684),(267,16443416628),(268,2048167),(273,14362288214),(274,1384500),(275,65591309826833867824857160),(279,8412679184485817327657),(281,136352328122421),(282,16443547700),(283,1135012671898484789),(284,103915527053364),(286,1117015861279785025),(287,119996218165282677155168274),(288,15973441695),(289,1013428676904345745),(292,69823436044574059931443332),(297,102769025321361848742297632),(300,106115557081245),(301,9335115465172194959549),(302,139100905914420),(303,13960077457),(304,7674633752569565028488),(306,9335178535360133603501),(307,2072628),(308,124809201172684),(309,127008962699471),(310,7084410015748688412725),(311,7969952822025367101492),(312,9002984003701568995476),(314,1126006022332702874),(315,12953575596),(318,16778797231),(321,1564844),(322,12819202207),(323,1040429382202810518),(326,981900731069595794),(331,16980123837),(332,102769025321353052179496992),(333,4464580493530171252765),(334,14362001472),(337,262470492369558262365773406226),(338,626460531142316860569103245448),(340,108311694327940),(341,109411205955716),(342,116008275722372),(343,124804368744580),(345,886464203882927368394676707396),(346,2535556246633138598867306583080968),(348,136903425425472),(350,102762605831897403118108676),(351,12545173134338767101957),(352,6653432566578965862610439078215684),(353,129660983885322677324611613),(354,3800484180133484576809),(356,9150598488138068492316),(358,8449559153043764707381),(363,797224555756265524),(364,8412688191693260398790),(366,99135754568063921825587208),(370,8322211925),(371,262474421489152474352848510994),(372,12618036870511105556559),(374,9298172441277165543580),(376,7969930302377963323527),(379,127006478434344),(381,343045171955403872768927972884394286481542),(382,963883583378350214),(383,1035941177416278150),(384,22817710099),(385,1035945575865442438),(388,1031448024021803144),(389,1031448572971753524),(390,12101951365465422479368),(391,187471631818774),(399,2072813),(401,32946918298147842523758608),(404,138555176222816),(406,15053020595190753755202),(408,112709740839044),(409,138553499222172),(410,12101609091893742321705),(411,113809252466820),(412,16980418612),(413,138553767764175),(414,120406322233476),(415,12581165904211053289513),(418,139103255052384),(420,112713432170669),(423,15973589168),(425,102769504914180970155360265),(426,15973613737),(429,7674624745370176069774),(431,13208337187768711651407),(432,31435797935134300738854948),(433,69218862422775455957721223),(434,8486470657790193090694),(436,118761685917903),(437,68010047279112320812572822),(441,9150598488138068787264),(447,127008090284239),(448,1892571),(452,1008921229388414992),(454,1117016416941883512),(456,702644564997996597),(457,972894630654926900),(459,869299194304897169),(462,139103389237300),(463,15052921508301967499268),(468,118209446723743),(474,139102516789344),(475,8301967182756440096913),(477,15385052987366054633508),(479,12544263398417475641350),(480,16644751446),(483,1130522268021588116),(485,85771571175457),(486,468410098126192657),(487,56826646987983072070380302455825514500),(488,382843356084150280),(489,1540282755446259743),(490,153935990300689),(493,118761685827731),(500,1387141674136084521),(509,68916594038346598693904425),(510,12986944727088527310875),(511,968368488556241041),(514,13134545706772720951337),(531,108205871293854446389051462),(532,15348808041206825885737),(533,1013428677307343008),(536,1391681011582672956),(538,119687567288493311217205314),(548,153936527073297),(553,15436906723),(555,1139547610291929276),(558,13134568225872583925796),(559,123709488275657),(562,129757741613220),(564,9335083942723515293860),(565,1949907),(572,906280312082334367367880622150),(573,591804859687790478531419766951),(575,1950127361685225501),(576,1794241),(587,1035937878814236806),(590,3948067158065498464297),(591,229253879136309),(592,118211795820703),(593,16778739884),(594,10331293679546106830879),(595,2150190453584401461496005454520324),(599,1639370194458083372),(600,106115624312989),(606,126457260597391),(607,194069507047477),(609,13960061039),(611,8486529200182671515712),(613,1581108),(618,68916151118271621449981980),(621,10331293683944152965152),(624,130855843766437),(628,15503728817),(634,118211795869897),(635,138552828133500),(638,1013426478216618068),(641,1121522216464916676),(645,886433078138690857409411080290),(648,1013427027972718656),(650,7896165835827206135861),(651,1135030266031120540),(657,15973613759),(658,4611924736697375531016),(661,99136381775375726545518600),(664,12101528030948740333609),(665,69219268296184372712276124),(666,1387164214124494889),(671,16779157713),(678,13960208573),(679,1751936540138848260),(680,15090697708023262289952),(681,1787965337157812228),(682,1121526064957112516),(683,14352044320389790793794),(684,1823994134176776196),(685,1842008532686258180),(686,2150158270771006118234128973406212),(687,27985092659),(688,3514653),(689,3547445),(690,423386198426517526),(691,1013427027569082396),(692,15385071003414905397316),(694,3481873),(695,153933775626259),(699,3514649),(700,3547417),(701,3416349),(703,136347764326487),(704,3547421),(705,11363757354887399415837),(706,1022569908321504767206524207113),(707,89464348038147043164749831),(708,153937466892319),(709,4612068869479248314397),(710,1878056573977665577),(711,3481897),(712,13208413748962577801223),(713,3547433),(714,130856380981446),(715,2150190453584585897409895756611588),(716,16980418756),(717,4645206653715919999594529028841525),(718,292763115253374984),(719,2531609),(720,3449141),(723,46525008308859377800759600195077120008),(725,1031448573777617060),(727,267426484283635804529978843172),(729,76170738909512337499529257),(732,586846752337617685906125824068),(733,3481929),(734,3514697),(736,76473007708335582601617564),(737,136904567431369),(738,8043753304170949574789),(739,9298194951023394496617),(741,1026900988382969956),(743,30528070408617471045271574),(744,4612172453921891459101),(746,3514709),(748,117111814070405),(749,1794238),(751,900800198816596040),(753,3514721),(754,954843394345042004),(756,138553499181212),(758,3481957),(759,23958126600),(760,196266852524068),(761,255046176679795866753950859272),(763,4464607518978239905862),(766,1878056575655387177),(768,13208945174268498165798),(769,864771401797632064),(771,1134987379439861884),(772,963850593599782998),(775,9298194966416557285481),(776,139104597156028),(779,1035908187637710950),(780,1008886589873487968),(781,3416445),(782,16980492493),(783,27917549576),(786,1071983720075149383),(789,1387177408263913501),(794,657604719426961424),(795,109960826789897),(796,981902929958609095),(805,794676),(807,1134992872366907445),(814,139104932782281),(818,1139527267782991956),(821,711649014467035166),(831,544994935452770340),(832,13208364209366677250121),(833,1139536613296578748),(834,1121521665835827272),(835,1139536612960993444),(836,3800421139085892329494),(837,1581233),(838,4464575992129231691817),(839,4464580486932766097461),(843,139102180974737),(844,9187455935386055524416),(846,136904567431383),(847,3579051196404717658141),(857,1121515609998917704),(858,8412679160296561352741),(859,12101951378110745747497),(860,9335061420876952764444),(862,4611924736697375571976),(863,16711876767),(865,933471777132081942896702652424),(866,136903694934166),(869,6247244621162532862840330510475270),(877,869298094659068061),(881,13892944031),(883,1117012568181407864),(885,130857253478605),(889,1695934),(890,544992732268175377),(891,9298185943824139755625),(893,1116972980930379896),(895,544992735221162020),(901,86871082803233),(908,123709555318944),(916,981902380337037398),(922,1008926177124515936),(925,1116971880478482441),(927,85770229178396),(934,153934379589649),(937,12618036868861838114889),(939,3416421),(940,7121298993149788815517),(941,436896997308620808),(942,3383639),(943,3800421139085892550697),(944,1121513418626170952),(945,1540282755446104086),(946,22817726549),(947,1013428127551529110),(948,1387144422915194909),(949,139104865656952),(950,53332153114655),(951,7637807818416556556433),(952,13208364209916567396422),(955,9150310206077084893214),(956,16980582616),(957,16711876821),(958,15503556767),(960,1892579),(962,3416405),(963,139103590695108),(965,2793757),(966,25692699239116720486719500),(967,139104597409980),(968,8486529217774857560160),(969,1139544861512794276),(970,116556353404993),(972,3416373),(973,1099005318041018569),(977,3383655),(978,1134986279256662025),(979,1135037963283595461),(981,896320791397974151),(982,16711852233),(983,2072814),(984,46733807845398),(986,12581147876616525348872),(987,62871706505693199774892168),(988,139100905914525),(991,8412616123095850721344),(992,16711983320),(995,46733807845384),(997,15973613741),(999,16711868629),(1001,16845750444),(1002,130855776870576),(1004,9298172442926835679356),(1005,22817710131),(1006,207263646523428),(1007,869298093920936096),(1008,7010605009111549714582),(1009,13893181633),(1010,120410952876103),(1011,1139544861311647931),(1012,1949915),(1013,1265567026332999721),(1015,31435023117833409923301384),(1018,7261974179330826700152283758977056),(1019,113812943798447),(1020,105563586043937),(1022,1265559329550417942),(1024,46734747369494),(1025,18858287186),(1026,1540287703248609299),(1027,1126004373065261210),(1028,125907840344240),(1029,16980492478),(1030,136903559659584),(1031,3726571094802541387808),(1033,1261048030589878294),(1034,139103590424753),(1035,1265544482787663898),(1036,900806792731754519),(1037,7674624745369370738828),(1038,153936527368209),(1039,10920927395334150496294),(1040,130855843651729),(1041,118761685950614),(1042,1878047778421571637),(1043,10920940906132697063462),(1044,13208364209916567248966),(1045,124825649627337670324174870),(1046,3991977687542609296293890848427492571015880708),(1047,120411020517574),(1048,1117010915222388856),(1049,2048193),(1051,1013428676904648840),(1053,13208620918393929523298),(1054,102265051635858),(1056,138001461330070),(1057,123709555335328),(1058,8781442908838572581009),(1059,16980123807),(1060,123709488275606),(1063,1071983718196297894),(1064,2048231),(1065,130856984846512),(1067,5030552625516973389041000359534712),(1068,13208364209916567396390),(1069,1387137825644027909),(1071,15973490865),(1072,1099004218328064201),(1076,118211594469535),(1077,172),(1079,11678351519),(1080,9298185943824139460677),(1081,2072766),(1083,981897982156210240),(1084,62871559003799854209179781),(1086,14647975838707683164191),(1087,1117009819401953400),(1088,1787969188669833225),(1090,15503851696),(1091,37480722203628425615786021),(1092,1639378441399271473),(1093,118211795820694),(1094,2072807),(1095,2072735),(1096,153934379614213),(1098,129756332138661),(1099,13208337187768711176199),(1100,13208337187768912715823),(1102,66527433064456),(1103,544992732268199953),(1104,12618036865013211799574),(1105,544992731664138248),(1106,2048159),(1107,1040457422366949576),(1108,105561438289950),(1109,13134568226422474448964),(1111,16980492481),(1112,19932323944),(1113,120410953269398),(1114,1892542),(1115,127008761372873),(1116,9335174020763913715912),(1117,138551283908638),(1118,12101532530700077023273),(1120,1261055728781877256),(1122,9335174023512558469308),(1123,10920940921525859852293),(1124,30528955852337957107376150),(1125,3837138962656105070600),(1126,15503769766),(1127,12953534641),(1128,15385052987366054699085),(1129,138551350992993),(1130,1135044558003863582),(1131,66527433064470),(1132,2072783),(1133,544992734415757344),(1137,391842307055550483),(1138,269902968788186869195566759980),(1139,1892545),(1140,1581228),(1141,118211795796118),(1142,108202698242201285109817351),(1143,186923084324932),(1144,1139547058992291960),(1145,74961222776081747202539528),(1146,869299194304913553),(1148,1135017063770292289),(1149,1135023660840157249),(1150,138004683088038),(1151,231),(1152,15973802182),(1153,1409183),(1154,1139523968308584512),(1156,118761685852295),(1157,13208364209916566986790),(1160,1076486768202145926),(1163,14497276051),(1164,62870636653085369849487496),(1168,186923755413577),(1169,1892581),(1171,129757473218736),(1173,123709488177312),(1176,270245118056071190),(1178,8486511172590022500448),(1180,1556655),(1181,127008761307337),(1183,8449581680390569533588),(1184,2048151),(1185,8523409190731657060485),(1187,391858252255854614),(1190,13208945174268498165830),(1191,136905574064343),(1193,118761685926023),(1195,104464745938995),(1197,15504023750),(1198,1387177408264028189),(1199,206716306792489),(1200,138003206561927),(1201,9150598489787470512285),(1203,423386199433150495),(1206,14027448510),(1208,16980418748),(1210,13893181616),(1211,7637807818416556523665),(1214,13960339632),(1215,69521204589670402503540870),(1216,120411020517526),(1217,9335083944373252595860),(1218,125907236135076),(1221,97867676246166),(1223,72241804197143180798927044),(1224,1040457422299799716),(1225,16711950549),(1226,1139547059462455416),(1228,3837283095438648672264),(1229,3726634162790181806121),(1230,544992736026288150),(1231,153933708501014),(1232,16779165868),(1233,3800466176181677662239),(1234,262470492295739760873408970758),(1235,66527433515093),(1236,83021248921632),(1237,127008694149296),(1238,130857387704455),(1240,153935990202376),(1241,1265563178176503830),(1242,1031442526463664276),(1243,16980435134),(1247,206716307038249),(1248,139102516789276),(1250,1035941177416278183),(1251,15237474523479968129046),(1252,127008761045158),(1256,15052993570294320373764),(1257,15385039467770274086965),(1259,108203325431501441642864647),(1260,12101532530700077006889),(1263,186922681573381),(1265,153937466695687),(1266,1012738319093439253098075930628),(1267,6567788573550717419548),(1268,1261055726500159496),(1269,1949855),(1270,1892511),(1271,1013423178742210624),(1273,869283245211238428),(1274,11363649248705133223965),(1275,89464348029153588610990121),(1276,1031444175731146949),(1280,1387144422915153961),(1284,139103590449316),(1285,1035923583082487951),(1286,2072769),(1287,139103522553920),(1288,3991983132392807325053001755908692344842821636),(1289,1387137825308483613),(1290,15504023718),(1291,129756332417223),(1293,1099008066954502340),(1296,1135026966690889852),(1298,125907236135081),(1299,1433759),(1301,13134550211474074664996),(1303,1008911878036856928),(1305,16711950551),(1306,153937466613789),(1307,544992735355199517),(1309,1126026365042745478),(1310,981897982155915292),(1312,123151745286184),(1313,1008893737839919200),(1314,3468379732013882802198),(1316,1116980128896811128),(1317,1117016416471720056),(1318,9298276031216628244600),(1319,138004682899630),(1320,10330568534581466963999),(1321,3468379732013882802207),(1322,270245117116547080),(1323,10367534088020646502422),(1324,12581174911410442641478),(1325,125907840344228),(1327,1117002668415320073),(1329,69521204585161854402232454),(1330,270245117116547094),(1332,1135043453593067585),(1333,382851050383843350),(1335,129756332302509),(1336,391859902328602655),(1338,1139547060267761784),(1339,693321382779867170224564674591),(1341,13134536697924534214661),(1343,9335169459981829005399),(1344,169335864074290),(1346,6247244621162532862840330309050374),(1347,16710983744),(1350,13893116063),(1353,981897982156275784),(1356,3726535066004918345736),(1358,12618036865012607639574),(1360,1013428127752855750),(1363,8043708269824144621700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755596,get4 s2755596 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755596 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbea2e4c4150689 0x166c2e481a50a26 0x24ec00e8aa685f7 0xd522cdc4511322) (w 0x21c27245c9872a 0x172402f80878896 0x166c1658395131e 0xbec18484070826)) (q (w 0x4e449f459b834a 0x4e6165805d0036 0xbee17d83090b36 0x26d409c83911045) (w 0x254411459b85f6 0x13643f44095936a 0xcf401184d988ca 0x166c1958517012a))) (q (q (w 0xbec4da845f0b82 0x136419540958596 0xb2c00d80230b8a 0xe441ec401b936a) (w 0x6e1d589b50036 0x8e197879b0605 0x13840af818710a5 0xc6c09c85e906da)) (q (w 0x6941658a630606 0x25c29941878036 0x8c0c382ef071a 0x6c04a8513034a) (w 0x6c04a872b022e 0x21c1aa805e8047 0xc6c09c85e906da 0x26445048a630606)))) (q (q (q (w 0x6c0d282cb0046 0xc24216401b8f5a 0x81427f805910c2 0x84c0d9893f1306) (w 0xb2c289801b0006 0xab41c183628007 0xb2c1d7828d059a 0x2c1c182f08037)) (q (w 0xe640c4805e8047 0xabc19383210b56 0x6c49f809f0556 0xc210840f0046) (w 0x4e42e2401b8596 0xb2c001840f0036 0x8c18583368007 0x24fc20784ff051a))) (q (q (w 0xc1c980a50842 0xe54299401b8596 0xaac19883370642 0x6c16580030726) (w 0x8c1c580368037 0xc2c27f826e8047 0xb2c011801a80b3 0x119200dc00300b2)) (q (w 0xb2c001893f0396 0x100429f801b075a 0xe4c02c833d006e 0xe00d82cb0006) (w 0x18f435389350de9 0x132c469401b8cae 0x234c2408a208047 0x1661c583830a82))))) (q (q (q (q (w 0xf8c02c81170445 0xeb414640598006 0x103c32b405f875e 0x150c47486d2812b) (w 0xd1439c82cb144a 0xfb402c809787c6 0x41c339409f8006 0x256c207801a814b)) (q (w 0x1641cc87350632 0xc1f6838b0706 0x217c369401b813e 0x166267854312ea) (w 0x25a04fc1eb1011 0x21aa04bc00307da 0x285c1924107896e 0x57a00ec2cb003a))) (q (q (w 0x6c083801d14de 0x1ce404b85430da6 0xc1f683e3068a 0x195c23f8614803b) (w 0x1e6c3988421137e 0xf8c1a287390a26 0xc1f680970d4e 0x158c3158094820f)) (q (w 0x1a9c39889bf0c2a 0xf8c1a28739012e 0xfb409f81070e6a 0x1cd41c0801d0006) (w 0xfb409f801d020e 0xa0c2ed401d8006 0x741658465096e 0x1cd426789a0812b)))) (q (q (q (w 0x119427c84b7012a 0xb2c00e8a5b0b56 0x1eaa00ec00307da 0x132c517403f807e) (w 0xfb41f183450e72 0x119200ec01d0006 0x166204ac4b702b2 0x8dc40340978596)) (q (w 0x103c20188e90946 0x9a2083c2830a4e 0xa0c0838539099e 0x16ac23284b709f2) (w 0x4e61658a5b1412 0x6c43584b71129 0x8c00e401b8272 0x23a200dc0970036))) (q (q (w 0xc1411382cb012a 0x6c1f687370772 0x1b7200ec00307e2 0x742bf40238996) (w 0xf8c1f8801b0e56 0x45c395401d8006 0x151447486dc8273 0x1cdc1658465096e)) (q (w 0x6c04b875107da 0x20ca0c3c00307e2 0x144c25b846109f2 0x1cec52a41898596) (w 0x27c40486af03de 0x197c216811304ae 0x1b9a04fc7510e6e 0x41c04f84210fc6)))))) (q (q (q (q (q (w 0x25c00e83ed0312 0x4fc00183f10036 0x25c3a88227030e 0xfb439b83b9060a) (w 0xe00183f10036 0x83a00dc1651509 0x70a00ec177094e 0xd0c14c409782ae)) (q (w 0x133c2ca409f8786 0x15ac0d341078c72 0x59620a817082af 0x620c3c30f0779) (w 0x6960b381898462 0x620d9c55b073d 0x12240dd41c3844a 0x19542b989b08377))) (q (q (w 0x14c122841d093e 0xfcc0508703118a 0x3a44c9851d0e22 0x1b4411680190a0a) (w 0x108c11740a18002 0x5ec27341cb88aa 0x164c2b184a9003a 0xd7412985d7067e)) (q (w 0x18ec1cc84110e52 0x1ba439380d307aa 0x23fc392848b084a 0x141428e86b30e06) (w 0x92c12686550396 0x1fac0508721023a 0x141428e81cb0d66 0x1c420bdc24d0caa)))) (q (q (q (w 0x1e643c282bf0a2a 0x1c8c0bd88910ae6 0x1c8408e824512e2 0x29520bdc28f0142) (w 0x2ec22e40498092 0x1c9410885a30bda 0x1ad40bd850511fe 0x2ee0ba89710e46)) (q (w 0xf0c11082b108f5 0x97c40581990402 0xe64057854d0d2e 0x18ec38186b3019a) (w 0x13402985770baa 0x23fc1088a550b4a 0x14740508721023a 0x2ec0bd850502ea))) (q (q (w 0x5dc30084dc8177 0x1f1c18e85f502f2 0x113438883f5093e 0x119423182b1078a) (w 0x2ec09f86b50966 0x1c94282851d02f6 0x284390811d11fe 0x192c39040bb82ea)) (q (w 0x62050c0bb0142 0x203405080bb845a 0x5de24f860c8143 0x7920bdc1eb0031) (w 0x72e13082d71232 0x2a0f5c5410c31 0x1f52100c41f081a 0x256c26488a709d2))))) (q (q (q (q (w 0x84e3c081dc840b 0xd3c442896d0e69 0x9ec29c852709d2 0x59c00c42278992) (w 0x8c625d8264845b 0x114c02f87e70331 0x143c4db84b909a2 0x644039817280bf)) (q (w 0x1ce14583ff01fa 0x92e42284d70bb1 0x1bcc1cd87b70015 0x1ac04c80e284a7) (w 0x282a04cc1930262 0xa2c07e822500ee 0x7ec1e5864513ce 0x38e08881090202))) (q (q (w 0x5cc14481c90a79 0xdbc23583de81fb 0x554338835b06e2 0x105c0c1866f070e) (w 0xa0c33d840b0836 0x40407e822101d2 0x7ec07181230e16 0x1d440d40fd8212)) (q (w 0x102c20d800b070e 0x94a03ac28300d6 0x19bc4d386711166 0xe433d8417091e) (w 0x884074803f006a 0x1c2c33b80fd00ea 0x4040fd80190246 0xd611280e30212)))) (q (q (q (w 0x24d44d384210e25 0x1cc39b87350e42 0x3740748977044a 0x18f4339828b1316) (w 0x4040fd80350cae 0x444084811d0232 0xe616b824a806b 0xe40f28239012d)) (q (w 0x24d44d38713042e 0x7ec10e80e90e6e 0x31c3908a430146 0x195c31e8673044a) (w 0x55407488568073 0x72c27e82d700c2 0x1824379839b082e 0xfe112828b0c6a))) (q (q (w 0x1bcc20d85db000d 0x30c05e803f00c3 0xd401c828b018e 0x46408e81090222) (w 0x3a433d403f8202 0x19c420b866f02aa 0x264141806080e7 0x304064866b0146)) (q (w 0xe401f870b00e6 0x4740848111006a 0x1dba01fc1010232 0x104c2038a3d01c2) (w 0x1860c980e90592 0x1ce0cb883d01f5 0xa2c039806110dd 0xf2c32280c7017a))))))) (q (q (q (q (q (q (w 0x44401a8039007e 0x40408c811d0212 0x4740848672806b 0xd647f80348073) (w 0x197a01fc1090cf5 0x108c33240618222 0x25c402f878e80e7 0x8c413b82971016)) (q (w 0x181c28783370a42 0x1d62a386fa80bf 0x1d204bc1170c0d 0x180c20a86190f9e) (w 0x25c304860700be 0x1d6114801880bf 0x1f742a381470c06 0xaac1568aa10c32))) (q (q (w 0x1e1c2e584870a36 0xabc45b86170552 0x454549865d0df6 0x181c19b8331067a) (w 0x172a04bc05f0bca 0xa5c4b88229045a 0x179430385470c06 0x172a04cc09700be)) (q (w 0xaa415784930f0e 0x44420e800e8147 0xaac1ef80af11ae 0xcc419e8115055a) (w 0x25c051805f066e 0x26430c80010c06 0xadc3d840998c0e 0x2bc1ef40a3823a)))) (q (q (q (w 0xaac4a786190146 0x2643738505055a 0xcc4303833d022a 0x17c2f28097066e) (w 0x28c0d286028147 0x26437387870b96 0x179415482af012e 0xcc4303833d00be)) (q (w 0x45c050405f866e 0x1b608f806c812f 0x1fa04cc49b11c9 0x121c23c407f8502) (w 0x21e1cd80868147 0x6205ec1e30031 0x7b400c40c382a2 0x38e0ed801881bb))) (q (q (w 0x6207dc16b0031 0x54c00c40fd82da 0x17602e8018822b 0x6208fc1850031) (w 0x5d40b940198316 0x4c60ba815e8247 0x8ca0a8c17503e1 0xabc1ce415382ea)) (q (w 0x17e303805f055a 0x17a0afc4cb0c05 0x5b639a816b8a82 0x5ce37d854300bd) (w 0x180a0bac95b0c2d 0x60e02f81890a8a 0x1bea0c2c54500bd 0x61430c894f0a86))))) (q (q (q (q (w 0x6160af823500be 0x155423381b10261 0x1f742f241898a0e 0x12dc232815d027e) (w 0x1bec4df8337067a 0x21ac15782a90312 0x5761558175030a 0xaa443581151309)) (q (w 0x58c0b6415d82ba 0x177c1988337067a 0x18620b1c2a90556 0x28cc30c416d82d6) (w 0x8ac301854502eb 0x146c37d418580be 0x6163cc860d030a 0x180c11586ff0df5))) (q (q (w 0x51c0c28211049e 0x172a0c2c05f0916 0x6160c2818b82ba 0xabc0b388b70bbd) (w 0x6160c581850c2e 0x62e2e5849302c5 0xf0a0cbc15d0a36 0x18343c287dd08b2)) (q (w 0x116c15b8162834b 0x18340818757034a 0x5742e5818b032e 0x6140c181748207) (w 0x1792081c1030df6 0x1bea0aec1030f9e 0x5ca0b1c15d02d6 0xe441e3415d82ba)))) (q (q (q (w 0xaa41ec8851082e 0x40c2f283e10756 0x5a20b5c1630c32 0x180c0b5845f092e) (w 0x17940b1861902ba 0xf1c41941038206 0x2a615484170152 0x17c2a1877b0df5)) (q (w 0x1d2054c0a90c06 0x5ea0aec211028e 0x91414f81d113ee 0x158c2c9849302ba) (w 0x8142e5415d84f2 0x146c24684930c2e 0x18a0b1c1030bbe 0x20cc29785cb0952))) (q (q (w 0x19ac275813f02ba 0x186c51a895d0c56 0x185430685790ac6 0x95c2a1860302c6) (w 0x1bec2238417001e 0x2a41f683ef0bbe 0x40c304805f0552 0x1bea054c16d001f)) (q (w 0x151430180a90456 0x3e007861900be 0x182402f815503d5 0x2a600785e50206) (w 0xfcc195898f010d 0xf3430c8635072a 0x177c11586030a8a 0x172c0b381470916)))))) (q (q (q (q (q (w 0x23fc05d86170312 0x3c2f280a90df6 0xabc154805f0206 0x21e37d80e9001f) (w 0x2a613f88b506c9 0x3c02f854302bd 0x2794302400f810e 0x1e8c06d80a3074e)) (q (w 0x17e3ae880505c6 0x11b430780b71339 0xf2427b870f0006 0x28e07e8018810f) (w 0xb62c8802d019d 0x156206dc0dd0359 0xc5c1ec41038602 0xb3c05f846507be))) (q (q (w 0x13c43c640bf88ca 0x4c00a80110412 0x4e543874a8023 0xef427884ed0b5d) (w 0x66200ac147067e 0xf4a0aac0bd01c6 0x576386872b05c6 0x57e32080dd09cd)) (q (w 0x12540fc88c70365 0x5ae0fb820e82c7 0xbe0178033019d 0x1b4a019c5431481) (w 0x109a0b6c543044e 0x9c20b9c46f08e2 0x1ff44f1417585aa 0x1cc20c1c0b905d6)))) (q (q (q (w 0x1ce20c2c6d311ce 0xf5a0c4c16d111a 0x15340c5c315063a 0x1cd41d888730b32) (w 0x16620cbc97111b2 0x139a0cbc197058e 0x45425b84650316 0x202439a83b111d2)) (q (w 0x150c02c86d302f6 0x123c3c881970e72 0x624398848d0e0a 0x2024240873480b3) (w 0x23a20bdc17b12ea 0x65e273818b896e 0x1ce40b6817b0f21 0x164111416d822e))) (q (q (w 0xd120b6c6d302da 0x5b42a1873900b2 0x5b60c4873080b3 0x5b202cc059091e) (w 0x16602c8705091a 0xed20b6c0af12ad 0xb4081417b91b2 0x1e143d182bf10b2)) (q (w 0x183430585790ac6 0x1314397851b0c2a 0x152c45789710c52 0x14b414786ed030a) (w 0xb602c817b0e26 0x914081c1770a35 0x5ec389802d030b 0x127a016c4cb00b2))))) (q (q (q (q (w 0x6f44134189848a 0xbc00186cb0e0a 0x50423b84750e5e 0x88403a8161028e) (w 0x83410881f309de 0x89c39887330dda 0x624389802f84f6 0x12c432b4189848a)) (q (w 0x2bc0638673133e 0x164c2b187a30312 0x1854306860b0af2 0x626265827b0a36) (w 0x6661cb889f0c79 0x66432b82571509 0x40433988d7016a 0x6440dc87df1206))) (q (q (w 0x158c39986ed0246 0x2d6113851b0c2a 0x158c46b816d12b9 0x195a0b6c51b0c2a) (w 0x1d405a816d0332 0x29205ac27b0996 0x7bc0f3863d1206 0x227c052c101053e)) (q (w 0x1c4a0b6c07504f6 0x95c4ae802f0fb6 0x18343c285630b26 0x18542bc860b0f46) (w 0x5b431e41998a36 0x3240cc8657072e 0x9ec26580a5016a 0x1b6a05ac7390312)))) (q (q (q (w 0x19cc4f98a8d00fe 0x18f402688a3016e 0x9ec0cc8657072e 0x29203fc0750996) (w 0x26a403f40a584f6 0xcc39c407f814a 0x20243824033805a 0x2bc450872f0e6a)) (q (w 0x13c40a38a8d00fa 0x25743158673005e 0x79c1318657146e 0x1fc12289a70e26) (w 0x18542b185930af2 0x26fc30587a30eba 0x1c8447482270e62 0x1ce405a80330996))) (q (q (w 0x4a2016c059005a 0x12e4308825d069a 0x1ae2017c2150a42 0x1ce432b88d9084a) (w 0xcc126849e8067 0x146c306817b0e26 0x1ce413386d30e72 0x16401686d30a86)) (q (w 0x21dc26887e8805b 0xa5c46c802f04ba 0x1194158868e8067 0x1fe0bb89be80b3) (w 0x1b3c13681af00b1 0x914259840d10e6 0xcc14b88d9120a 0x47c27340a592e2)))))))) (q (q (q (q (q (q (q (w 0x286c36b807f00b2 0x107c1a8834d0d9e 0x143425980a510ee 0xcc14b88d9048a) (w 0x20bc43b405992e2 0x15341638315063a 0x123436688730b32 0x1640d584c90dae)) (q (w 0x25c425988d9052e 0x22cc16d85f680b3 0x1fa426287f91352 0x20ec110407f920a) (w 0x274305823b0f46 0x434055851b1352 0x37426289030406 0x139c26e80bd02aa))) (q (q (w 0x1b5422784870766 0x107c25c802f069a 0x121c227807f10ee 0x236448280590daa) (w 0x1fa430e8876813b 0x236404e86d70992 0x113c03f409d801e 0x236429088510dae)) (q (w 0x1fe02c86d5092a 0x2960a384950dfd 0x21dc20f802f0d9e 0x236436a809d00fe) (w 0x1fe290883300b2 0x221a04ec0c30031 0x113c0dd8a2b0566 0x2bc3f287708157)))) (q (q (q (w 0x42c30588d70f46 0x1b5c26386670a36 0x1f44198a0f098a 0x6da05ac5210fd2) (w 0x1c406180bd030a 0x1b3c05284b910d6 0x1c36a84c7083e 0x139a038c8d9016a)) (q (w 0x37c13a834d119e 0x10940388847052e 0x148405a80070972 0x1fc002805911b2) (w 0xb42a381170446 0x1c0fd809a800b 0x114c0028215005e 0x88c03f805911b2))) (q (q (w 0x160168547022e 0x1c017c4c90c39 0x1fc00284c90fd2 0x151c08b822311b2) (w 0xbc0054005805a 0xbe46c84c90fd2 0x52c15e84390fe9 0x1f743c287a30bc6)) (q (w 0x146c306860b0c26 0x19344548105089e 0x131c36c8029120a 0x16436a802f0dae) (w 0x2364100402f91b2 0xcc18f878e80b3 0x164367802f042a 0x45c1118005141a))))) (q (q (q (q (w 0x1601685410a8e 0x190c017c27b072d 0x26fc30a85790236 0x632019c0750e92) (w 0x77c268827d069e 0x1fa41a7800a80b3 0x96401984c909d2 0xee419980cb00b2)) (q (w 0xb42a0800511a6 0x1d0c052864a8067 0x1c624c829a80b3 0x3fa03fc07511a5) (w 0x14a447580e10076 0x9fc0e385db018a 0xee004867d11aa 0x26e26487811359))) (q (q (w 0x67c2a781f510b5 0x58c44488990bf6 0x158c3d180a582d6 0xd0430a860b0b26) (w 0x1a3400589bf0cfe 0x1bf4265807d028e 0x274205ac48f0052 0x14c422085511122)) (q (w 0x15e42de82e3117a 0x185430983410187 0x123c03e895f0016 0x1d0c001870f151a) (w 0xec546829d016a 0x1bf446985470cfa 0xee03f85410e3e 0x1c3c247810b11b5)))) (q (q (q (w 0x1d2438f87430006 0x17fc44440b58136 0x22440b5855b02c6 0x15e42c98563068e) (w 0x26fc0a386150cfe 0x1bf4325810b0d1a 0x1d2401d80b50052 0x1504019807f0136)) (q (w 0x17a014c02d000a 0x1d5c2de8a7b05ba 0x113c306860b0c26 0x126437e87430a36) (w 0x30c309403380a6 0xcc22a895f0c2a 0x2a342ed8a210682 0x1d244d1867d04f6))) (q (q (w 0xa7437e849911ce 0x150400288d30a8e 0x29433f4033805a 0x28840a3868d0682) (w 0x19f4546807d0996 0x164c37e808713ae 0x182c3d186150ac6 0xc3a184950a36)) (q (w 0x1d2201dc71f0e1e 0xcc01d805f91ce 0x144698547053a 0x2882019c02d0a82) (w 0xee26480ad0fd2 0x68429a8899031d 0x42c2c681631122 0x1e8c33e817d02d6)))))) (q (q (q (q (q (w 0x15e42c985630eae 0x183430583470942 0x26fc346867f0c2a 0x1d3c37e864b028e) (w 0x113c24a870f0e3e 0x13d401d87490e86 0xee38f870f0006 0x34a03fc0a90cf9)) (q (w 0x1fa043c67d0216 0x15e404380eb018e 0x1d2402989bf0c2a 0x5842e7407f860a) (w 0xec473807e810f 0x1446985410066 0x65a014c029005a 0x190c019c1ef0732))) (q (q (w 0x26fc30a85790236 0xee02c88e70e92 0x42c33081c70cf9 0x1c3c029889d00e2) (w 0x123c02f403b8076 0x234c2a080290076 0x1392014c02d000a 0x1d201dc4cf06d2)) (q (w 0xb400288d30052 0xa607d89c8800b 0x1c005800d001d 0x236420c8409000f) (w 0x16e4272400b800a 0x38c241844d09be 0x3607d84cd0052 0xef41df84ed112d)))) (q (q (q (w 0x15e43c287a3019e 0x26fc30a860d0c16 0x139a014c48d00a6 0x1b0a016c4b7017a) (w 0x190c1d8804f0232 0xdd41c7839b1442 0x11c00b4059870a 0x81c15b889d11b6)) (q (w 0x1f741e183010526 0x1e1430a85630206 0x21aa00bc51b0c1a 0xd444e4047805a) (w 0x53202fc04700a6 0x23444ec831306a6 0x23447781a30156 0x1d0c43883bb0ad2))) (q (q (w 0x1d5c3c2870f0dfa 0x1c402c805e80e3 0x184c3d185bd002e 0x171c28d860d0c16) (w 0x150c3ca87490e1e 0x25fa00bc00b000a 0xb7c45e405992a6 0xef401484ed06be)) (q (w 0x18343c286d9008e 0x184c2de860b0f46 0xf0a014c48d0a36 0x10ba02fc7850f7e) (w 0xe141c7801f13de 0x183402f8029088a 0x1b3436b848d0a36 0x2c00280170d9e))))) (q (q (q (q (w 0x102c31c83dc802f 0x235c32780af0836 0x24ac08083e70206 0x183a00fc0050016) (w 0xa6247886b005a 0x1d240028395003e 0x11a00fc00b0a86 0xb3c007405f872a)) (q (w 0x21ac4848917012a 0x142a038c00507ce 0x1d0c05787a3089e 0x146c03888d70c16) (w 0x2c002892b0202 0x1e543a4801f0052 0x2c00b83950a86 0x1d9c4f7401f800a))) (q (q (w 0x235c12b80af0c9a 0x11c26340298206 0xe540148047891e 0x1b7c002892b0202) (w 0x2962014c6d70016 0xac43d383c3098a 0x245c007805d106e 0xf9c16c82db05ea)) (q (w 0x1b3c0058005072a 0x26a4285407f8daa 0x1fc4df860b0f46 0x40403886d5089e) (w 0xa402380051256 0xe5400f86cf0dae 0xdca00bc005002e 0x146400b84f70a86)))) (q (q (q (w 0x139200bc00b000a 0x3d41b3813303c2 0x105c42188490de6 0x5a41b685370a52) (w 0x117c1f083ab00b2 0xc4200fc005002e 0xa61ba839b0f4a 0x105c1a185a70e7d)) (q (w 0xb402983350a62 0x15e42de886b0052 0x1428d86150c26 0x88c17180170772) (w 0x2c2a18749003e 0x27ac33e402988aa 0x161434088c1098a 0x185430585790f46))) (q (q (w 0xa43a1851b089e 0x1d2437e801f0446 0x1c3c2e385430016 0x199a014c00b0a86) (w 0x1bcc326828b146e 0x5c0028511082e 0x88c36686d7091a 0x288200fc029003e)) (q (w 0x104c2a184070676 0x2c00f80170006 0xcec2884029800a 0x7c00b80030052) (w 0x288200bc0050016 0x1f4a00fc26b0dd6 0x340aa847d032a 0x3629484f90992))))))) (q (q (q (q (q (q (w 0x14c20d83d10cc1 0x21c43a186f7001a 0x13dc42884c9003e 0xe042a1870f0e3e) (w 0x360058017000a 0xbe4242821f07bd 0x14f427c800d1442 0xe0427b885108d6)) (q (w 0x150c00580170992 0xd9c0e28a4e801b 0x256c50a801f05fa 0x14f442883810082) (w 0xe043ec401f8992 0x1400b8543001a 0xf841bf400d8016 0x7c19d800c8053))) (q (q (w 0x2c00280170a86 0x1f2c0e085368017 0x2c006c3951356 0x2e00b84c9000a) (w 0x16ec0b086250a55 0xf0c45885d302fe 0x7440f0863300a2 0x1efc36a835709c6)) (q (w 0xe0443b838f0dd6 0xbdc24c84c90d9e 0x214429484f90d9a 0x84c00b80050016) (w 0x5c28c800506e6 0x14288801f8016 0x1f2c0e040418016 0x199a023c4c9110a)))) (q (q (q (w 0x193402989e913da 0x146c30a8579082e 0x126402080290446 0x1b3400b800505ee) (w 0x1324006801f0016 0x1c7a005c005002e 0xb4c031400d8b66 0x25f200bc4c102b6)) (q (w 0x4bc3ac401f870a 0xe3c09d886a8053 0x120413d86f3000e 0x1a2c002800b0083) (w 0x210c00340058016 0xf84005c719080e 0xe9c42d83ce80e3 0x1a03fc75309e2))) (q (q (w 0x24441eb408d8836 0x14ec29e84fb12c2 0x26e2ed8006812b 0x7c00340a58de6) (w 0x104421280068153 0x41c00340ab91b2 0x2b61f3841b0816 0x11c0ee838f000d)) (q (w 0x11e1c0885109f2 0x1df448081550329 0x2d61c084c90482 0x249a061c3a50b2d) (w 0x106c05440c5896e 0x1fa054c1e90816 0x10203fc05305ba 0x1a020c86b03ce))))) (q (q (q (q (w 0xf41ef40cb881a 0x24070403d938a 0x12f40e982ff01fe 0x14a40aa803a8013) (w 0xeac02c84cf0a6e 0xee02383e108be 0x22023c51302e9 0x23a40c98869038e)) (q (w 0x22d404a88330a4e 0x2613d853d099e 0x1d04158813f1411 0x1e644e988250422) (w 0x454010846481bf 0x1012010c0bd096e 0x2102070c1470be2 0x14ec1b284fb007a))) (q (q (w 0x23fc14580c70de6 0x31e4a086c4807b 0x51c16284f106c1 0xa3c0a940e38916) (w 0x3ee12a83e881eb 0x3fe20280530bdd 0x40e1d283a305cd 0x416210840f000d)) (q (w 0x110a02ec05d0139 0x1a042c08501e6 0x13d4082409d8842 0x15143b5875081e7) (w 0xd6406d41078dba 0x23644c081350dce 0x19040578043111e 0x15cc22480cd01a6)))) (q (q (q (w 0xfe42a2849f0ea2 0x197c12681070e3a 0x1cdc03a86dd023a 0x236447840db8e1a) (w 0x36c083c5450ea2 0x36e03a86dd0e6e 0x7542be85a1026d 0x21ac14a80e50336)) (q (w 0xac12680ed01de 0x1e2c07340ed81a6 0x110c1bc8083013e 0x19ec2b7805501da) (w 0x34c0158011111e 0x127c2d48573019a 0x1d443b5871d097e 0x1be43a5824d0a8a))) (q (q (w 0xae18286dd023a 0x36c01581070cbd 0xae03a86dd0e6e 0x1a02ac27911e9) (w 0xbc32040839302 0x35c2ae402f8236 0x295407280e7028a 0x15cc3cc8a130af6)) (q (w 0x2a04343409f81a6 0x1d04158824509e2 0x59c34f849f077a 0x1e143cc876b0e3a) (w 0x44c02980d30ae6 0x11dc170854e81b7 0x124425385fb0132 0x19ec3a384af01ae)))))) (q (q (q (q (q (w 0xeac00488e70696 0x51c0a2871d0a5e 0x39c27584ef03ee 0x2574315849f01ca) (w 0x284c06d875104ae 0x15ec3cc861b0f46 0x14c06985730ae2 0x44c37c874b0e1a)) (q (w 0x127c1cc84288013 0x12cc40a824509ce 0x49415240998d06 0x189c2a440d780aa) (w 0xe6406b867b10fa 0x46c06986410086 0x2643a085fd0ae6 0x1be4296876b0e3a))) (q (q (w 0x197c36e80090226 0x222a04cc7370056 0x16942bb80cd015e 0xc3a081470c56) (w 0x39c049806481af 0x15842ea84ad0956 0x51c31585a50862 0xe640f781970e82)) (q (w 0x46c0698641008a 0x127c2b98891019a 0x1d4412b80d70e3a 0x1be436e80090132) (w 0x197c39b81130056 0x272004c02b01ea 0x20cc29e8527099e 0x11636e800904f6)))) (q (q (q (w 0xfe413d88e70129 0x1cdc08386dd008a 0x62c23240458012 0x13c4158820f027e) (w 0x1e643c283bd0786 0x46c019864080cb 0x24e2019c0650ae6 0x15cc017825904f6)) (q (w 0x1c7401987410bfa 0xac39b86dd01e6 0x2408380450012 0x1d9c04140098e6e) (w 0x129c0bf402b87ce 0x1b740208008805f 0xe1440e815e8067 0x1c7406f8a750ae6))) (q (q (w 0xcc00484b3082a 0xec00440418e1a 0xec010886a8077 0x9341478041046e) (w 0x22aa010c0330cbe 0x15ac3a381a70912 0x7dc09f88810146 0x1da410880e701ba)) (q (w 0x10c52f804b009e 0x1f1c2b185810bda 0x248415b85d70ba6 0x106126870d0df2) (w 0x1d04020803b0e39 0xcc32f80610042 0xee20b80088043 0x37427284cf1495))))) (q (q (q (q (w 0x15cc40e86410736 0x93c01d871d093e 0xcc004841d0ea2 0x22010c0210e1a) (w 0x127c2b94041883a 0x7a022c71d09b6 0xa2c141813303d2 0x1c4209838d014a)) (q (w 0x197c030824d008a 0x84019828f0012 0x1902020c041003f 0x464513886f0152) (w 0xec022804b807e 0x7c0208751049e 0x7e01980090042 0x8600f805f0011))) (q (q (w 0x3c015821d00b9 0x21ac48b80bd0692 0xe5401082d905ea 0x2400f845f07ce) (w 0x7e0f4808a8013 0xcc14781530011 0x861bb81808013 0xdf402880850529)) (q (w 0x13b4476402b83b2 0xf0a019c3bd077e 0x20a41de403b8f6a 0x15cc2b887850f46) (w 0x1063e380d3060e 0x16ec1de81031179 0xec2b985750f0a 0x106020803b80a6)))) (q (q (q (w 0x444022c49f0c3d 0x104069404f849a 0x2ec004404180a6 0x129c2c7881e80a3) (w 0x203c15d819d0aea 0x3fc52a88cb01a6 0x1c4a02ec053028e 0x17202fc72f02ce)) (q (w 0x1b9438a866f0216 0x8ac00440658922 0xddc183803280e3 0x15c401d87850f46) (w 0x42c3e380d30ae6 0x1a6401e86cf0cce 0x1b641e487c107ca 0x23fc36b849100a6))) (q (q (w 0x86c09e40338d9a 0xeac1f280590de6 0x144038803307f6 0x1372019c00911fe) (w 0x15cc269881d0712 0x1094208849f000e 0x231425982450f72 0x1c14029804f0cae)) (q (w 0x1d22028c69d0e26 0x69c07340598a8a 0x27a041c56b00e3 0xac44ec802106f6) (w 0x16b42f384650056 0x15e409f856d0b76 0x34c52a85750aee 0x19bc32980530922))))))))) (q (q (q (q (q (q (q (q (w 0x47438087170dca 0x740bc890a8043 0x16941088a010ed2 0x1b8438486510586) (w 0x17d444880d300a6 0x1314010849f0ae6 0x12cc05582450356 0x1f3c08e88ff118a)) (q (w 0x2ec058803d08aa 0x161c1df401d8792 0x127c2c783770522 0x15cc2ba803b0f0a) (w 0x14c24888fb01a6 0x2c400e88f900b2 0x1f3c08e88ff0792 0x19438b401d8176))) (q (q (w 0x158403840218e02 0x27d443e85a50ad6 0x1c1c336848b002a 0x14c2b986e10e12) (w 0x13c008849f009a 0x2c401084d5049a 0x23fc1e4803d0156 0x7405d87cf023a)) (q (w 0x32008c0090066 0x7400888f90a8a 0x2401987cf0176 0xe41278044801b) (w 0x14c028803d0652 0x1a7438987050176 0x17c38240118f9e 0x3400880bb0112)))) (q (q (q (w 0x3600480330f9e 0xfac28e84f3018d 0x1d2004c009001a 0x15fc395400d81e2) (w 0x291200ac0090023 0x271a00ec11d049a 0x24c4010c57109e2 0x2dc127828f094a)) (q (w 0x33a015c0090e56 0x1d402986bd0042 0x86004870d0e56 0x32019c87f0cbd) (w 0x1d42488565087e 0x2439582e30226 0x2a341c6400d8e1a 0x1cdc00680328077))) (q (q (w 0x1b743a38a8d0076 0x3447386dc801b 0xe840c38074801b 0x1b74395800d0e3a) (w 0x1b72006c0090e1a 0x96c4ca403380ea 0xdf4259864111ea 0x1744cc874106ea)) (q (w 0x1be4211865f0226 0xb8c36e82790e96 0x124402980090e56 0xee38687470066) (w 0x1d742dd843500fd 0x15c42ba85530f32 0x34c0a2837b0ae6 0x95c0898a551332))))) (q (q (q (q (w 0xf6248805305c6 0x14632f8a8d0209 0x1cac3a586f9007a 0x1d443a3870d0012) (w 0x2cc05c80330076 0x2436e872b001a 0xf610287408077 0x95c0898a55028e)) (q (w 0x2439581170ea2 0x1ea032c70d00a6 0x5bc14381cf0a02 0x9e414f8259099a) (w 0x1f8446740718242 0x1c403dc12104f2 0xec03a80650cbe 0x1b74004800d015e))) (q (q (w 0x5043d1882c8077 0x29542b884ef028a 0x14c08784490a4a 0x1122032c2570922) (w 0x190406a810f102e 0x95c1c683b701f2 0x43a884170cbe 0x3ac01d87370eee)) (q (w 0x3413c80af0e1a 0x14c403a403b8dba 0x1d4c1748433134a 0x17342e9875d0b76) (w 0x2e436e874b0eca 0x2439583a10166 0x158c00d847680e3 0x127c2eb84ef0bea)))) (q (q (q (w 0xe8412b87650b16 0x292c32f401b85ca 0xdac03a84910036 0xb8c03887370eee) (w 0x3ac3a586f90e8e 0x9e405c80af0e1a 0x1c7436e872b001a 0x36004803b07ee)) (q (w 0x3403a81670079 0x24386803b0e3a 0x8fc041400d8dba 0x15dc2b0804d08ba) (w 0x169452a80490bda 0x238c31582570b46 0x5401dc1470226 0x1d1c004872b0df2))) (q (q (w 0xc3a080510066 0xcb201ec00d0dba 0xc8c1a580e507fa 0xec12b855101ce) (w 0x17842c081130ba2 0x3ec2bc811b0f0a 0xba417285d70ac6 0xe843b285cd0eba)) (q (w 0x1dc12c80548077 0x215c52480d901ee 0x49401d865f10f2 0x46c320839903de) (w 0x1c743b285d70af2 0x1be43a38033007a 0x9e400683050e96 0x239c004872b0dba)))))) (q (q (q (q (q (w 0x10ac1c6403d8dba 0x1d34320405187da 0x12a42bc892703de 0x1d443b285d10bae) (w 0x2439583a10002 0x20243fb86e680ab 0xa4122899b0e82 0xa6004872b053e)) (q (w 0x1ec0578803019d 0xa40f78641009a 0x1d402a865f0816 0x14438e83a104f2) (w 0x1cdc3bb80090e56 0x1b74075800d007a 0x42c05b80cc801b 0x24395800d0cf6))) (q (q (w 0x1d1c0ae85dd0af2 0x1cac006867b086e 0x21c3a0403d8012 0x814264827b109e) (w 0xcc029875b05b6 0x2dc36e870d007a 0x1cac006867b0216 0x26cc51a403d8012)) (q (w 0x14621b80b71192 0x1e643ae87630a69 0x962038c5730ae2 0x7bc1cb84e3039a) (w 0x23c03581b504ee 0xe640f7812b0122 0x34401880430c82 0x14432f842300e2)))) (q (q (q (w 0x259c38e80030e82 0x10dc08580b70dba 0x24395800d0cf6 0x1c72018c033007a) (w 0x197c3868689082e 0x43a887470042 0x3433d80b70066 0x1cdc36e80090e56)) (q (w 0x8636e88e70062 0xc3cc85830e81 0x15451a871d0ae6 0x3433d80090e56) (w 0xc439b80010ea2 0x601980210dba 0x9ec240868b0051 0x197c20b812f0e3a))) (q (q (w 0xc439b80330002 0x4e2000c0210dba 0x4534800d8012 0x1cdc2a280108043) (w 0x1d02008c0090002 0xe3c262802d0d02 0xa2c3a380a50a7a 0x15c43d180b510d6)) (q (w 0x2439580110e1a 0xa2c03780a48053 0xe6c06e809110d6 0x34c3208043024e) (w 0x4438680290892 0xa600080610cbe 0x132442880fd11f9 0xa433d802b0e8e))))) (q (q (q (q (w 0x400a870d00c2 0xa2c20d80a48053 0xce00880290063 0x1e643ae8a9d0419) (w 0xf606785730ae2 0x45423283750619 0xad43a0802d096e 0x2332028c6f905c6)) (q (w 0x3f42648381032a 0x21ac05e80510e8e 0x1c3446085750b76 0x243958001016e) (w 0x258c2254051802a 0x14452f839b025a 0xa4019867b007e 0xa600080110012))) (q (q (w 0x1d1c019c6b700c5 0x27b445285bb096e 0x1d0409f857510d6 0x18454c859d01a6) (w 0x4004872b0cbe 0xc4386802900a6 0x1e423140118022 0x1d042648451096e)) (q (w 0xac09f81470e8e 0xa4435805314aa 0x4401f867b0e1a 0x4600a8001049e) (w 0x1cac0b28a7f0e6d 0xcec1c640298012 0x1d9438e80030057 0x1cac06985730f0a)))) (q (q (q (w 0x862028c0110012 0x6c437380190a4e 0xb449383490676 0x664358395017a) (w 0x15dc12184a50cf5 0x27d438e85a507da 0x7a406287411336 0x10c00c804d0c82)) (q (w 0x24395886b00a2 0x41268011051e 0x1d442a287370023 0x432f80610052) (w 0x1d4421181708033 0x400480190a8a 0xc4538867a8053 0x1cdc20b871d0742))) (q (q (w 0x2439580190052 0x1cdc0258000805b 0x6601680190052 0x403080110cbd) (w 0x3600680210e6e 0xc433d803f14a5 0x3400c80090e56 0x1cdc0008015049e)) (q (w 0x51402440018042 0x46050872c801b 0x5647f822b0dad 0x661f987c10e29) (w 0x8600080091019 0x2400080110a8a 0xa44c987208053 0xa600480010e22))))))) (q (q (q (q (q (q (w 0x832016c0bb0001 0x5043cc858f005e 0xf3400685730aea 0x124408c81d9103a) (w 0xd44281402f80a6 0x1f401884f9085e 0x424022403f914a 0x8bc029803f0ce2)) (q (w 0x7fc127802d0142 0x4401483b90042 0x28ea014c0090002 0xde1588321006e) (w 0x147439184f301c2 0x1c0c1f983950b86 0x8412781ff0052 0x243928011005a))) (q (q (w 0x25a010c00111fe 0x1b3a014c0010012 0x10e11586cd0f5a 0x1ca022c8b90e3d) (w 0x133c065404991b2 0x2a025c41f0f5e 0x27e4281400b87de 0x54000404d800e)) (q (w 0x1461158000802b 0x1bb202ac00b0e5d 0x1d82030c0011326 0x2792035c6850006) (w 0x16c42da8557074e 0x1d742dd88050582 0x15c42ba837b06ee 0x17400680d31332)))) (q (q (q (w 0xb8c24880530226 0x1b7c024864c80df 0x5403780498456 0x1c60008021005a) (w 0x1ce11584570dbd 0xac4039822b0da9 0x34c2ba85bb0a62 0x14c010800100ba)) (q (w 0x122039c02d0922 0x1c412280730226 0x412024c0150002 0x193414580718de6) (w 0x1464d180510cce 0xae40378021005a 0x8401680150002 0xb4028801480e7))) (q (q (w 0x12403982570042 0x454380010572 0x411586c88093 0x8ac4c986d280a3) (w 0x415c80510092 0x1f02021c0010086 0x199c1fd803107ea 0x6c05b822b0c9a)) (q (w 0x124417186890306 0xc140288015150e 0xee401680010012 0x5602180210742) (w 0xc0c098805b0649 0x1b452d82c703d2 0x1bcc03e80071012 0xb447f80090516))))) (q (q (q (q (w 0x75c508401b8732 0x1b54245844f0a6a 0x199c410801b098a 0x3ec31983990eda) (w 0x158c3d185ed0236 0x175c2e685d30af2 0xb401d87650c9a 0x1b24009804305ca)) (q (w 0x5411586d70d9a 0x4e010800111fe 0x1b54279803701c5 0xfcc1ca85c30a3a) (w 0x1b3436b80130da6 0x2402180150456 0x4e000802d11fe 0x1f4003841f00b1))) (q (q (w 0x23fc009828b0de6 0x196c2118058802b 0x19dc05b8437003a 0x23fc0098021002a) (w 0x1ba00ac8ff0e2e 0x23642344037849a 0x1d3c09f873d0f26 0x4c2a2859d006e)) (q (w 0x84016801500a6 0x270201bc0010a12 0x1c201dc66111b2 0xdc01d84231176) (w 0x4c00a85451346 0x15140228021005a 0xc1400980010012 0x129c1054037887a)))) (q (q (q (w 0xee2c985630286 0x47401b849d00b9 0xb8c01684910026 0x5ca01bc021002a) (w 0x204c2398477015e 0x16fc2db85790f46 0xa9c33485310516 0xb8c4d180370542)) (q (w 0x8408e80150922 0x1cc200ac013005a 0x447f87171326 0x13e429d4037802a) (w 0xa2c03e86f3009a 0x18fa021c9930ce6 0xc4093865900ca 0x1cf4397867500aa))) (q (q (w 0xb8c02583290086 0x54010802d006e 0x2dc01e40438002 0x12c194824f0086) (w 0xdc01680530026 0xf600080150042 0x240a4888f007d 0xf43898001060a)) (q (w 0x130c4354043802a 0x1fbc2b883751056 0x19bc05b810914a2 0x14c009803d0086) (w 0xdc171802d0922 0x253429c403d8042 0x2bc01d88410bf2 0x113c24882b5001a)))))) (q (q (q (q (q (w 0x17cc0b082e3093a 0x195a006c24f00a6 0x34080800b020a 0x1bcc003841f0652) (w 0x11540a4828b00fa 0xf454c83050012 0x4c0298015006e 0x360008021005a)) (q (w 0xee33984170c89 0x42415a804b0651 0x524006803b016e 0x2401e84551532) (w 0x14c18280130002 0x8401b802d002a 0x3403086e4801b 0xa8c4a3400d802a))) (q (q (w 0x15cc21d81f7104a 0x4245288a531262 0x196c0188677016e 0xe8447f87450e62) (w 0xb940278545049e 0x4c029800d0042 0x13e44524015805a 0xa2c37980070a06)) (q (w 0xc426a403780fa 0xb4000803700be 0xb942a283b9060a 0x148a018c0130042) (w 0x23401bc6f3099e 0xbc316839b0816 0xc433986450cf2 0x1d7c05b82b10542)))) (q (q (q (w 0x151402780150d12 0x14c00682e5049e 0x36009802d0042 0x1bcc003841f11f1) (w 0x1eb4009828b00fa 0x23e200ac00d0002 0x10dc00e86510846 0x1eb400a866d1032)) (q (w 0x40098021001a 0x13e40948150802b 0x296c43084b50352 0xb4283801b1012) (w 0x1c1c58013051e 0x403e828b0de6 0xa42a284f6800f 0x560098009002a))) (q (q (w 0x49c32886371531 0x4c016800b082e 0x2e00087ad001a 0x159c51a859f13e9) (w 0x1eb4382800b0cda 0x4c016802100d6 0x2e00a8001001a 0x19bc05b810914c9)) (q (w 0x13cc27b88a5049e 0x6428e8779028e 0x2c380871307e6 0xb40108009002a) (w 0x2600680130002 0x1c144cd803f0e0d 0xee4006802d0002 0xb942a2824f004e))))) (q (q (q (q (w 0x2e00480130042 0xcca00ac3f30d7d 0x544cd872f000e 0x9c1dc802d0016) (w 0x841728545049e 0x1e00080090026 0x1624498855f0ae5 0x206400ac1090017)) (q (w 0x66172824f0cda 0xe433980b70015 0x2e1728545049e 0x170c33a80b70029) (w 0x266c172824f0016 0xb9412780070032 0xb4010800d0012 0x600280130002))) (q (q (w 0x1d42003c1bf001d 0xce2004c0050f9e 0x29c023400b8002 0x4e40058008801b) (w 0x407480050ea2 0x2e000800c8013 0x2c06080c9001d 0x70a005c3e11092)) (q (w 0x2c11e400d8002 0x8c00480050e56 0xca004c001000a 0x15c42ba81fd0b76) (w 0xb8c24880b714a2 0x18c16880a48017 0x2c33d88a50516 0x344358159096e)))) (q (q (q (w 0x1d1c001870d0012 0xe0008005004a 0x8a004c0010995 0x3a400080050006) (w 0x407440038002 0x4e19c87508017 0x4a00ac4ff017d 0x1b8c04d40138002)) (q (w 0x8d44308067050a 0xb9400840198002 0x15c02d800e8023 0x76002871c8037) (w 0x7ea010c0010469 0x40ac40238002 0x9e000864a804b 0xd2014c00104cd))) (q (q (w 0x1439b40018002 0x9425b8014805b 0x5c200ac9030032 0xb22008c4f70022) (w 0x6639583a114d6 0x1c72012c0050021 0xc017c0050016 0x4e00280128063)) (q (w 0x4ca019c005047a 0x2b41ca892b029e 0x1314020403590d6 0x764320839b09c6) (w 0xf24058800103a2 0xcc018886b096e 0x143a3870d0922 0x30a01cc00d1246)))))))) (q (q (q (q (w 0xa5412383bd13be 0x1e142c785ad104e 0x12442b985750aee 0x4386803909b6) (w 0x1be400983c90162 0x66c00689230e8e 0x4e018800510d6 0x88200ac0150069)) (q (w 0x209c00b81611062 0x9cc2c780a50a76 0x136c00984910aea 0x21ac00a870d0072) (w 0xa3c00680230066 0x1449187470002 0xc00e40138016 0x5e00983c0802b))) (q (q (w 0x141ca80371495 0x1c3452b8a768063 0x1cdc00c8031016e 0xe8400287470a8a) (w 0x7401283c1016e 0x3400989230006 0x2c00b40038016 0x175c2bc84da8027)) (q (w 0x229427c876510c2 0x1433d828b014a 0x40068021002a 0xe00580130006) (w 0xc00280090db9 0x13fc00340038016 0x250c179824907b6 0x1cda003c39507ce)))) (q (q (q (w 0x4e00280270016 0xc00584150055 0xbc009c013000a 0x5e013802c802b) (w 0x204034801b003d 0x24ac09183a90266 0x2b443582ed0322 0x8c1ca8029000e)) (q (w 0xf9c4848917001e 0x2932003c00d002e 0x62007c003000a 0x4c00a83c1016e) (w 0x402988f28033 0x1c38687410dba 0x340018013000a 0x140b8800e8007))) (q (q (w 0x55c29740078026 0x8fc44883d501ce 0x15e42c086210a3e 0x175c2ea88a50166) (w 0x9441de867b1002 0x1be400382c90032 0xf041d08011002e 0x1436e80010006)) (w 0x2c0098015001a 0x12 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h12 h28 h44 h58 h59 h64 h81 h91 h92 h110 h111 h116 h120 h123 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755596 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 (R u91 Z1274 91) 121),(R u110 (R u101 Z2310 101) 110),Z3820⟩,⟨(R Z352 u69 69),(R u91 Z1591 91),(R (R Z2644 u116 116) u123 123),Z3983⟩,⟨Z777,Z1815,(R u121 Z2943 121),Z4103⟩,⟨(R Z1015 u28 28),Z2042,Z3458,(R Z1015 u28 28)⟩⟩,⟨⟨(R u65 Z68 65),(R (R u91 Z1393 91) u123 123),(R u110 Z2373 110),Z3878⟩,⟨Z495,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2736 85) 101),Z4022⟩,⟨Z806,(R Z1865 u116 116),(R u127 (R u121 Z3132 121) 127),Z4124⟩,⟨(R u21 Z1081 21),(R u57 Z2067 57),Z3566,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1493 85),(R u64 Z2455 64),Z3915⟩,⟨(R u91 Z554 91),Z1734,Z2798,Z4043⟩,⟨Z894,Z1905,(R u64 Z3276 64),Z4145⟩,⟨(R u85 Z1156 85),(R (R (R Z2142 u10 10) u46 46) u58 58),Z3661,(R u85 Z1156 85)⟩⟩,⟨⟨(R Z191 u76 76),Z1536,(R Z2588 u116 116),Z3959⟩,⟨(R Z669 u69 69),Z1772,(R u120 (R Z2908 u116 116) 120),Z4079⟩,⟨Z936,(R u37 Z1960 37),Z3337,Z936⟩,⟨(R u120 Z1218 120),Z2250,Z3759,(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1309 u10 10) u28 28),(R u110 Z2358 110),Z3854⟩,⟨Z401,(R u127 (R u91 Z1597 91) 127),Z2650,Z3995⟩,⟨(R u12 Z783 12),Z1828,(R u121 Z2975 121),Z4107⟩,⟨(R u92 Z1029 92),(R u120 Z2047 120),Z3505,(R u92 Z1029 92)⟩⟩,⟨⟨Z88,(R u92 (R u91 Z1425 91) 92),(R u110 Z2377 110),Z3891⟩,⟨(R Z506 u76 76),(R u101 (R u65 Z1692 65) 101),Z2753,Z4026⟩,⟨Z813,(R Z1869 u116 116),(R u127 (R u121 Z3144 121) 127),Z4128⟩,⟨(R u85 Z1103 85),(R u57 Z2080 57),Z3615,(R u85 Z1103 85)⟩⟩,⟨⟨(R u12 Z155 12),Z1506,(R u110 Z2476 110),Z3943⟩,⟨(R u91 Z558 91),Z1751,(R u127 (R u120 Z2837 120) 127),Z4065⟩,⟨Z899,(R u37 Z1912 37),(R u64 (R (R Z3286 u56 56) u63 63) 64),Z4152⟩,⟨(R u85 Z1168 85),Z2170,Z3670,(R u85 Z1168 85)⟩⟩,⟨⟨Z285,Z1544,Z2592,Z3967⟩,⟨Z718,Z1782,(R u57 Z2924 57),Z4083⟩,⟨(R Z957 u27 27),(R u101 Z1987 101),Z3372,(R Z957 u27 27)⟩,⟨(R u120 Z1224 120),Z2255,Z3775,(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z1314 u10 10) u28 28) u58 58),(R u110 Z2365 110),Z3862⟩,⟨Z405,(R u64 Z1621 64),Z2657,Z4003⟩,⟨(R u12 Z789 12),(R Z1843 u44 44),(R u121 Z2979 121),Z4114⟩,⟨(R u85 Z1060 85),Z2052,Z3514,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u92 Z1438 92),(R u110 Z2381 110),Z3901⟩,⟨(R u12 Z513 12),Z1712,(R Z2777 u56 56),Z4032⟩,⟨Z823,(R u101 Z1890 101),(R u110 Z3194 110),Z4134⟩,⟨(R u85 Z1109 85),(R u121 Z2102 121),Z3632,(R u85 Z1109 85)⟩⟩,⟨⟨Z160,Z1516,(R u121 Z2516 121),Z3949⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z1755,(R u127 (R u120 Z2841 120) 127),Z4069⟩,⟨Z921,(R u110 (R u101 Z1936 101) 110),Z3318,Z4165⟩,⟨Z1182,(R (R Z2194 u44 44) u59 59),Z3710,Z1182⟩⟩,⟨⟨Z292,Z1552,Z2613,Z3971⟩,⟨Z743,Z1798,(R u57 Z2928 57),Z4088⟩,⟨(R u91 Z982 91),(R u101 Z2000 101),Z3432,(R u91 Z982 91)⟩,⟨Z1229,Z2263,Z3783,Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u92 (R u91 Z1372 91) 92),(R u110 Z2369 110),Z3868⟩,⟨(R u65 Z443 65),(R u92 Z1637 92),Z2667,Z4017⟩,⟨(R u12 Z794 12),Z1849,Z3052,Z4118⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u120 Z2056 120),Z3524,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1484 85),Z2391,Z3907⟩,⟨(R u12 Z521 12),Z1727,(R u120 Z2793 120),Z4039⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1895 101),(R (R u127 (R Z3259 u123 123) 127) u128 128),Z4139⟩,⟨Z1129,Z2117,Z3653,Z1129⟩⟩,⟨⟨Z177,Z1529,Z2560,Z3953⟩,⟨Z645,Z1763,(R u120 Z2888 120),Z4073⟩,⟨Z927,(R u110 (R u101 Z1940 101) 110),Z3325,Z927⟩,⟨Z1199,(R (R Z2219 u111 111) u123 123),Z3716,Z1199⟩⟩,⟨⟨Z335,(R u91 Z1585 91),(R Z2620 u59 59),Z3975⟩,⟨(R Z773 u111 111),Z1808,(R u121 Z2939 121),Z4097⟩,⟨Z1005,Z2020,Z3439,Z1005⟩,⟨(R u57 Z1254 57),(R Z2275 u76 76),Z3792,(R u57 Z1254 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1280 121),(R u110 (R u101 Z2311 101) 110),Z3823⟩,⟨Z366,(R u127 (R u91 Z1592 91) 127),(R (R Z2645 u116 116) u123 123),Z3987⟩,⟨(R u12 Z778 12),Z1817,(R (R u121 Z2945 121) u123 123),Z4104⟩,⟨Z1016,(R u120 Z2043 120),Z3488,Z1016⟩⟩,⟨⟨(R u65 Z69 65),(R u92 (R u91 Z1421 91) 92),(R u110 Z2374 110),Z3879⟩,⟨Z502,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2742 85) 101),Z4023⟩,⟨Z807,Z1866,(R u121 Z3137 121),Z4125⟩,⟨(R u21 Z1083 21),(R u57 Z2070 57),Z3568,(R u21 Z1083 21)⟩⟩,⟨⟨Z141,Z1496,(R (R Z2457 u44 44) u46 46),Z3916⟩,⟨(R u91 Z555 91),Z1735,Z2804,Z4044⟩,⟨Z896,(R u37 Z1906 37),(R u64 Z3277 64),Z4146⟩,⟨(R u85 Z1157 85),(R (R (R (R Z2143 u10 10) u44 44) u46 46) u58 58),Z3663,(R u85 Z1157 85)⟩⟩,⟨⟨Z247,Z1540,(R Z2589 u116 116),Z3963⟩,⟨(R Z670 u69 69),Z1773,(R (R u120 Z2909 120) u128 128),Z4080⟩,⟨Z942,(R u37 Z1961 37),Z3339,Z942⟩,⟨(R u120 Z1221 120),Z2251,Z3762,(R u120 Z1221 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1310 u28 28) u58 58),(R u110 Z2359 110),Z3858⟩,⟨Z402,(R u127 (R u91 Z1598 91) 127),Z2651,Z3997⟩,⟨(R u12 Z784 12),(R Z1839 u44 44),(R u121 Z2976 121),Z4108⟩,⟨(R Z1038 u116 116),(R u120 Z2049 120),Z3508,(R Z1038 u116 116)⟩⟩,⟨⟨(R u1 Z90 1),(R u92 (R u91 Z1427 91) 92),(R u110 Z2378 110),Z3896⟩,⟨(R Z508 u76 76),(R u101 (R u65 Z1698 65) 101),Z2770,Z4027⟩,⟨Z817,(R Z1870 u116 116),(R u121 Z3150 121),Z4130⟩,⟨(R u85 Z1104 85),(R u121 Z2093 121),Z3616,(R u85 Z1104 85)⟩⟩,⟨⟨(R u12 Z156 12),Z1511,(R (R Z2486 u111 111) u128 128),Z3944⟩,⟨(R (R u12 (R Z587 u10 10) 12) u44 44),Z1752,(R u120 Z2838 120),Z4066⟩,⟨Z903,(R u37 Z1915 37),(R u64 (R (R Z3288 u56 56) u63 63) 64),Z4156⟩,⟨(R u85 Z1170 85),Z2181,Z3694,(R u85 Z1170 85)⟩⟩,⟨⟨Z287,Z1546,(R Z2593 u116 116),Z3968⟩,⟨Z724,Z1785,(R u57 Z2925 57),Z4084⟩,⟨Z969,(R u101 Z1988 101),Z3375,Z969⟩,⟨(R u120 Z1226 120),Z2257,Z3776,(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u92 Z1325 92),(R u110 Z2366 110),Z3863⟩,⟨(R u1 Z421 1),(R u64 Z1622 64),Z2661,Z4006⟩,⟨(R u12 Z790 12),(R Z1844 u44 44),(R u121 Z2980 121),Z4115⟩,⟨(R u85 Z1062 85),(R u120 Z2053 120),Z3515,(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u92 (R Z1446 u76 76) 92),Z2383,Z3903⟩,⟨(R u12 Z516 12),Z1723,(R u120 Z2790 120),Z4035⟩,⟨(R Z824 u76 76),(R u101 Z1891 101),(R u110 Z3204 110),Z4135⟩,⟨(R u85 Z1111 85),(R u121 Z2106 121),Z3639,(R u85 Z1111 85)⟩⟩,⟨⟨(R u12 Z161 12),Z1517,(R Z2537 u81 81),Z3950⟩,⟨(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),Z1757,(R u120 Z2842 120),Z4070⟩,⟨Z922,(R u101 Z1937 101),Z3321,Z922⟩,⟨Z1188,(R (R Z2195 u44 44) u59 59),Z3712,Z1188⟩⟩,⟨⟨Z331,Z1553,(R Z2615 u59 59),Z3972⟩,⟨Z744,Z1799,(R u121 Z2931 121),Z4090⟩,⟨(R Z985 u81 81),(R Z2009 u111 111),Z3433,(R Z985 u81 81)⟩,⟨Z1235,Z2266,Z3784,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u92 (R u91 Z1373 91) 92),(R u110 Z2370 110),Z3874⟩,⟨(R u65 Z450 65),(R u92 Z1638 92),(R u37 (R u21 Z2710 21) 37),Z4019⟩,⟨(R u12 Z795 12),Z1851,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4119⟩,⟨Z1076,(R u120 Z2057 120),Z3525,Z1076⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1487 85),Z2395,Z3908⟩,⟨(R Z538 u27 27),Z1728,(R u120 Z2794 120),Z4040⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1896 101),(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128),Z4141⟩,⟨(R u21 Z1130 21),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3656,(R u21 Z1130 21)⟩⟩,⟨⟨Z180,Z1530,(R Z2562 u58 58),Z3954⟩,⟨Z647,Z1765,(R u120 Z2889 120),Z4074⟩,⟨Z928,(R u101 Z1941 101),Z3327,Z928⟩,⟨(R u120 Z1215 120),(R Z2220 u123 123),Z3718,(R u120 Z1215 120)⟩⟩,⟨⟨Z343,(R u127 (R u91 Z1586 91) 127),Z2639,Z3978⟩,⟨(R Z774 u111 111),Z1811,(R u121 Z2940 121),Z4098⟩,⟨(R Z1011 u28 28),Z2022,Z3452,(R Z1011 u28 28)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u37 Z2287 37),Z3810,(R u121 (R u91 Z1265 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1288,(R u101 Z2320 101),Z3825⟩,⟨Z378,(R u127 Z1595 127),(R Z2646 u123 123),Z3990⟩,⟨Z781,Z1818,(R u121 Z2973 121),Z4105⟩,⟨(R u92 Z1026 92),(R u120 Z2045 120),Z3491,(R u92 Z1026 92)⟩⟩,⟨⟨(R u65 Z70 65),(R u92 (R u91 Z1422 91) 92),(R u110 Z2375 110),Z3881⟩,⟨Z504,(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2745 85) 101),Z4024⟩,⟨Z811,(R Z1867 u116 116),(R u121 Z3138 121),Z4126⟩,⟨(R u21 Z1085 21),(R u57 Z2074 57),Z3569,(R u21 Z1085 21)⟩⟩,⟨⟨(R u12 Z149 12),Z1500,(R u110 Z2472 110),Z3940⟩,⟨Z556,Z1737,Z2806,Z4047⟩,⟨Z897,(R u37 Z1908 37),(R u64 Z3280 64),Z4148⟩,⟨(R u85 Z1166 85),(R u110 Z2154 110),Z3665,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z270 u5 5),Z1541,(R Z2590 u116 116),Z3964⟩,⟨(R (R Z694 u10 10) u46 46),Z1774,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z4081⟩,⟨Z943,(R u37 Z1972 37),Z3341,Z943⟩,⟨Z1222,Z2252,Z3763,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1311 u10 10) u28 28) u58 58),(R u110 Z2361 110),Z3859⟩,⟨Z403,(R u127 Z1599 127),Z2655,Z3999⟩,⟨Z786,(R Z1840 u44 44),(R u121 Z2977 121),Z4111⟩,⟨(R u21 Z1052 21),Z2050,Z3510,(R u21 Z1052 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u92 (R u91 Z1429 91) 92),(R u110 Z2379 110),Z3897⟩,⟨(R Z511 u76 76),(R u101 (R u65 Z1703 65) 101),Z2771,Z4028⟩,⟨Z818,(R u37 (R Z1888 u5 5) 37),Z3158,Z4131⟩,⟨(R u85 Z1106 85),(R u121 Z2096 121),Z3618,(R u85 Z1106 85)⟩⟩,⟨⟨(R u12 Z158 12),Z1512,Z2488,Z3946⟩,⟨(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),Z1753,(R u120 Z2839 120),Z4067⟩,⟨Z904,(R u110 (R u101 Z1933 101) 110),(R u64 (R Z3290 u56 56) 64),Z4157⟩,⟨(R u85 Z1171 85),(R (R Z2191 u44 44) u59 59),Z3707,(R u85 Z1171 85)⟩⟩,⟨⟨Z288,Z1547,Z2594,Z3969⟩,⟨Z734,Z1796,(R u57 Z2926 57),Z4085⟩,⟨(R u91 Z971 91),(R u101 Z1996 101),Z3395,(R u91 Z971 91)⟩,⟨(R u120 Z1227 120),Z2260,Z3780,(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u92 Z1328 92),(R u110 Z2367 110),Z3864⟩,⟨(R u65 Z434 65),(R Z1627 u28 28),Z2662,Z4011⟩,⟨Z792,Z1845,(R u121 Z2981 121),Z4116⟩,⟨(R u85 Z1064 85),(R u120 Z2054 120),Z3517,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1475 85),Z2387,Z3905⟩,⟨(R u12 Z517 12),Z1724,(R u120 Z2791 120),Z4037⟩,⟨(R Z826 u76 76),(R u101 Z1892 101),(R Z3206 u128 128),Z4136⟩,⟨(R u85 Z1112 85),(R u121 Z2109 121),Z3641,(R u85 Z1112 85)⟩⟩,⟨⟨Z164,Z1518,Z2541,Z3951⟩,⟨Z618,Z1758,(R u127 Z2849 127),Z4071⟩,⟨Z924,(R u101 Z1938 101),Z3322,Z924⟩,⟨Z1190,Z2205,Z3713,Z1190⟩⟩,⟨⟨Z333,(R u91 Z1580 91),(R Z2616 u59 59),Z3973⟩,⟨Z756,Z1800,(R u121 Z2932 121),Z4091⟩,⟨Z989,Z2011,Z3436,Z989⟩,⟨(R u57 Z1242 57),(R Z2271 u76 76),Z3786,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u92 (R u91 Z1375 91) 92),(R u110 Z2371 110),Z3875⟩,⟨Z455,(R u92 Z1643 92),(R u37 (R u21 Z2716 21) 37),Z4020⟩,⟨(R u12 Z796 12),Z1855,(R (R (R Z3099 u116 116) u123 123) u128 128),Z4121⟩,⟨(R u21 Z1078 21),Z2059,Z3563,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1488 85),Z2435,Z3909⟩,⟨(R u91 Z550 91),Z1729,(R u120 Z2795 120),Z4041⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1898 101),(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128),Z4142⟩,⟨(R u21 Z1133 21),(R (R (R (R Z2140 u10 10) u44 44) u46 46) u58 58),Z3658,(R u21 Z1133 21)⟩⟩,⟨⟨Z183,Z1532,(R Z2563 u58 58),Z3955⟩,⟨Z648,Z1770,(R (R u120 (R Z2906 u116 116) 120) u128 128),Z4076⟩,⟨Z929,Z1958,Z3328,Z929⟩,⟨Z1216,(R (R Z2221 u111 111) u123 123),Z3724,Z1216⟩⟩,⟨⟨Z346,(R u127 Z1588 127),(R (R Z2641 u116 116) u123 123),Z3979⟩,⟨(R Z775 u111 111),Z1813,(R u121 Z2941 121),Z4099⟩,⟨(R Z1013 u28 28),Z2029,Z3454,(R Z1013 u28 28)⟩,⟨(R u121 Z1268 121),(R u37 Z2291 37),Z3816,(R u121 Z1268 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1293,(R u110 Z2356 110),Z3830⟩,⟨Z396,(R u91 Z1596 91),Z2649,Z3993⟩,⟨(R u12 Z782 12),Z1819,(R u121 Z2974 121),Z4106⟩,⟨Z1027,Z2046,Z3495,Z1027⟩⟩,⟨⟨(R u65 Z71 65),(R u92 (R u91 Z1424 91) 92),(R u110 Z2376 110),Z3889⟩,⟨Z505,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2746 85) 101),Z4025⟩,⟨Z812,(R Z1868 u116 116),(R u127 (R u121 Z3143 121) 127),Z4127⟩,⟨(R u21 Z1086 21),(R u57 Z2076 57),Z3570,(R u21 Z1086 21)⟩⟩,⟨⟨(R u12 Z150 12),Z1504,(R u110 Z2474 110),Z3941⟩,⟨(R u91 Z557 91),Z1750,(R (R Z2830 u56 56) u63 63),Z4048⟩,⟨Z898,(R u37 Z1911 37),(R u64 Z3283 64),Z4151⟩,⟨(R u85 Z1167 85),Z2167,Z3668,(R u85 Z1167 85)⟩⟩,⟨⟨Z284,Z1543,(R Z2591 u116 116),Z3966⟩,⟨(R (R Z697 u10 10) u46 46),Z1775,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z4082⟩,⟨Z946,(R u101 Z1985 101),Z3351,Z946⟩,⟨(R u120 Z1223 120),Z2254,Z3764,(R u120 Z1223 120)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R Z1312 u10 10) u28 28) u58 58),(R u110 Z2362 110),Z3861⟩,⟨Z404,Z1606,Z2656,Z4001⟩,⟨(R u12 Z788 12),(R Z1842 u44 44),(R u121 Z2978 121),Z4112⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u120 Z2051 120),Z3512,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u92 Z1433 92),(R u110 Z2380 110),Z3900⟩,⟨Z512,(R u101 (R u65 Z1704 65) 101),(R Z2776 u56 56),Z4031⟩,⟨Z819,(R u101 Z1889 101),(R (R Z3183 u46 46) u58 58),Z4133⟩,⟨(R u85 Z1107 85),(R u121 Z2100 121),Z3620,(R u85 Z1107 85)⟩⟩,⟨⟨(R u12 Z159 12),Z1513,(R u57 Z2490 57),Z3948⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),Z1754,(R u127 (R u120 Z2840 120) 127),Z4068⟩,⟨Z906,(R u101 Z1934 101),Z3317,Z4158⟩,⟨Z1180,(R (R Z2193 u44 44) u59 59),Z3708,Z1180⟩⟩,⟨⟨Z289,Z1549,Z2607,Z3970⟩,⟨Z737,Z1797,(R u57 Z2927 57),Z4086⟩,⟨(R u91 Z980 91),(R u101 Z1997 101),Z3427,(R u91 Z980 91)⟩,⟨(R u120 Z1228 120),Z2261,Z3782,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1339,(R u110 Z2368 110),Z3866⟩,⟨(R u65 Z440 65),(R u92 Z1633 92),Z2663,Z4013⟩,⟨Z793,Z1846,(R u121 Z2982 121),Z4117⟩,⟨(R u85 Z1066 85),Z2055,Z3521,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1482 85),Z2389,Z3906⟩,⟨(R u12 Z519 12),Z1726,(R u120 Z2792 120),Z4038⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1894 101),(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128),Z4138⟩,⟨Z1128,Z2112,Z3652,Z1128⟩⟩,⟨⟨Z174,Z1519,Z2551,Z3952⟩,⟨Z622,Z1760,(R u127 Z2852 127),Z4072⟩,⟨Z926,(R u110 (R u101 Z1939 101) 110),Z3323,Z926⟩,⟨Z1193,(R (R Z2217 u111 111) u123 123),Z3715,Z1193⟩⟩,⟨⟨Z334,(R u127 Z1583 127),(R Z2618 u59 59),Z3974⟩,⟨Z771,Z1801,(R u121 Z2933 121),Z4093⟩,⟨Z992,Z2016,Z3437,Z992⟩,⟨(R u57 Z1245 57),(R Z2273 u76 76),Z3789,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u91 Z1384 91),(R u110 Z2372 110),Z3876⟩,⟨Z492,(R Z1656 u128 128),(R u37 (R u21 Z2719 21) 37),Z4021⟩,⟨Z805,Z1857,Z3105,Z4122⟩,⟨(R u21 Z1080 21),Z2064,Z3564,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1490 85),(R u64 Z2443 64),Z3910⟩,⟨Z551,Z1732,Z2797,Z4042⟩,⟨Z883,(R u101 (R Z1904 u69 69) 101),(R u127 (R (R Z3263 u111 111) u123 123) 127),Z4143⟩,⟨(R u21 Z1142 21),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3660,(R u21 Z1142 21)⟩⟩,⟨⟨(R Z188 u76 76),Z1533,(R Z2565 u58 58),Z3958⟩,⟨(R Z666 u69 69),Z1771,(R (R u120 (R Z2907 u116 116) 120) u128 128),Z4077⟩,⟨(R Z930 u81 81),(R u37 Z1959 37),Z3331,(R Z930 u81 81)⟩,⟨(R u120 Z1217 120),(R (R Z2222 u111 111) u123 123),Z3756,(R u120 Z1217 120)⟩⟩,⟨⟨(R Z349 u69 69),(R u127 Z1589 127),(R (R Z2642 u116 116) u123 123),Z3981⟩,⟨(R Z776 u111 111),Z1814,(R u121 Z2942 121),Z4100⟩,⟨(R Z1014 u28 28),(R Z2034 u56 56),Z3456,(R Z1014 u28 28)⟩,⟨(R u121 Z1271 121),(R u110 (R u101 Z2307 101) 110),Z3817,(R u121 Z1271 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
