import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s2695665 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123157382692916) (lf 57349) (lf 57349)) (lf 1044931881915957412) (lf 101553901350691461298487312) (lf 141304224751809)) (node (node (lf 756683911430455428) (lf 15301697636) (lf 756683911430455428) (lf 756683911430455428)) (lf 91882494649641645491191824) (lf 68725987057749) (lf 3424565)) (node (lf 5838659591) (lf 4362592315) (lf 1612345298024710182) (lf 3391845)) (node (lf 15100813465) (lf 5436383241) (lf 62129856946225) (lf 138548129792016))) (node (node (node (lf 2483200005) (lf 15772155968) (lf 2483200005) (lf 2483200005)) (lf 1925307) (lf 51132995624981) (lf 3252619)) (node (node (lf 26939175854089) (lf 16644964464) (lf 26939175854089) (lf 26939175854089)) (lf 1482805) (lf 6510338139) (lf 3227975)) (node (lf 1261025489527668744) (lf 1441187619047604256) (lf 132506789388457) (lf 3211631)) (node (lf 29140078370853) (lf 1794243) (lf 9445818464107209818288) (lf 16644243480))) (node (node (node (lf 4764852231) (lf 1925315) (lf 4764852231) (lf 4764852231)) (lf 8707709976289488437388) (lf 122060287959238) (lf 3408153)) (node (lf 10403111059) (lf 12752044182) (lf 123160269373646) (lf 3178833)) (node (lf 14832378005) (lf 680003) (lf 62129722662957) (lf 3449251)) (node (lf 8412490009117514285188) (lf 1695823) (lf 2072757) (lf 15301640227))) (node (node (node (lf 2751537159) (lf 123159664394326) (lf 2751537159) (lf 2751537159)) (lf 16040583343) (lf 1008925627905638552) (lf 3408169)) (node (lf 14295408787) (lf 11658630518499585720364) (lf 9445746397715736690848) (lf 3490139)) (node (lf 10551960982613844508694) (lf 5839118407) (lf 7584211047) (lf 3539327)) (node (lf 1384489) (lf 16040714439) (lf 68727731888189) (lf 13087604776)))) (node (node (node (node (lf 1335429) (lf 15772057652) (lf 1335429) (lf 1335429)) (lf 385069) (lf 132506252353741) (lf 141303956250849)) (node (node (lf 9731940485) (lf 138553766936676) (lf 9731940485) (lf 9731940485)) (lf 106114751766697) (lf 12839492374438441861196) (lf 3178813)) (node (lf 118207768879239) (lf 516155) (lf 130857454854342) (lf 3539301)) (node (lf 106113677861009) (lf 180325276237832) (lf 13577312605488510795824) (lf 98966247473176))) (node (node (node (lf 10000343173) (lf 14227767363) (lf 10000343173) (lf 10000343173)) (lf 4094042157) (lf 1531270608053633044) (lf 3416479)) (node (lf 82209907429036952849055752) (lf 33538661720085) (lf 6510338127) (lf 3424585)) (node (lf 720660063086346376) (lf 141300197744817) (lf 1080992019110461608) (lf 3342703)) (node (lf 55528088969221) (lf 5436448837) (lf 1007699) (lf 12080021539))) (node (node (node (lf 9597689991) (lf 2031811) (lf 9597689991) (lf 9597689991)) (lf 3288719375) (lf 122060220711062) (lf 3522841)) (node (lf 46730922074131) (lf 12819341499) (lf 53332689952801) (lf 3473749)) (node (lf 990879889287708812) (lf 1613893) (lf 68726792429645) (lf 3391869)) (node (lf 25841275035655) (lf 5436465167) (lf 17249018089) (lf 1925155))) (node (node (node (lf 22541666230281) (lf 15772336214) (lf 22541666230281) (lf 22541666230281)) (lf 35737416622097) (lf 6376104027) (lf 3522857)) (node (lf 99516071190661) (lf 12685107381) (lf 1876069) (lf 3318163)) (node (lf 2214797329) (lf 5839052807) (lf 7584210991) (lf 92368640737296)) (node (lf 1333091880732508196) (lf 1712209) (lf 1711436586065559612) (lf 125355600674856)))) (node (node (node (node (lf 1597575) (lf 12885450816) (lf 1597575) (lf 1597575)) (lf 1433773) (lf 1080987069898670284) (lf 1157563659344281824)) (node (node (lf 13758505101) (lf 16644882534) (lf 13758505101) (lf 13758505101)) (lf 132504104607913) (lf 15101305045) (lf 3440961)) (node (lf 963853893275631750) (lf 105565935583406) (lf 130857387475110) (lf 3457383)) (node (lf 1335331) (lf 12175328519692063703106) (lf 141303419363537) (lf 116558433779736))) (node (node (node (lf 11074117765) (lf 15033172035) (lf 11074117765) (lf 11074117765)) (lf 7315365933) (lf 52232641372183) (lf 3547567)) (node (lf 7674638256168252850312) (lf 11363464594523139899412) (lf 6376087639) (lf 3162443)) (node (lf 972865490711117960) (lf 1153027620231151792) (lf 909419) (lf 3457393)) (node (lf 99517413531813) (lf 7315497029) (lf 679987) (lf 1597475))) (node (node (node (lf 11208351879) (lf 123159530176596) (lf 11208351879) (lf 11208351879)) (lf 7449600047) (lf 136904298930391) (lf 3522847)) (node (lf 46732801155093) (lf 1548349) (lf 12986944728738600452128) (lf 3408215)) (node (lf 990895282853150860) (lf 5704818693) (lf 110016824868412175078228012) (lf 3506557)) (node (lf 10846892702916925472774) (lf 7449862223) (lf 140754200363224) (lf 16107462768))) (node (node (node (lf 84122371432583) (lf 125359358771296) (lf 84122371432583) (lf 84122371432583)) (lf 62125695672361) (lf 104576584825608357357961242) (lf 3260715)) (node (lf 7822230218758660702340) (lf 12953559213) (lf 1603336999258325028) (lf 3473761)) (node (lf 6509830161) (lf 98531217821735768159698950) (lf 110620845065368920025317422) (lf 116557896908816)) (node (lf 97318121824421) (lf 62128917192783) (lf 1153060608667254972) (lf 131952670539816)))) (node (node (node (node (lf 1089541) (lf 123158187999296) (lf 1089541) (lf 1089541)) (lf 1433763) (lf 5704933395) (lf 3162371)) (node (node (lf 3154255887) (lf 2031723) (lf 3154255887) (lf 3154255887)) (lf 8855301943827497320616) (lf 16980353229) (lf 3547567)) (node (lf 10330320810210796666888) (lf 11806208975238779502624) (lf 136905372803303) (lf 3195245)) (node (lf 811043) (lf 1925325) (lf 141303419314353) (lf 126454038577176))) (node (node (node (lf 1543577607) (lf 15435874371) (lf 1543577607) (lf 1543577607)) (lf 15906250925) (lf 1540282755446259734) (lf 3490065)) (node (lf 1812127763) (lf 12752044182) (lf 778327) (lf 3293515)) (node (lf 14698111123) (lf 1153027620096835744) (lf 1958123) (lf 3359091)) (node (lf 125905424130181) (lf 15906513101) (lf 2040021) (lf 14362001443))) (node (node (node (lf 13356032135) (lf 15772319828) (lf 13356032135) (lf 13356032135)) (lf 16040468655) (lf 123709622493337) (lf 3227943)) (node (lf 10268876947) (lf 35738221977645) (lf 9445746397716005191888) (lf 3539287)) (node (lf 6375858209) (lf 97926681115943859833552900) (lf 139104127590605) (lf 3408255)) (node (lf 15503532199) (lf 14966989007) (lf 1007707) (lf 16912769148))) (node (node (node (lf 92918464454789) (lf 131956428636256) (lf 92918464454789) (lf 92918464454789)) (lf 62125695639569) (lf 53332555817045) (lf 3211569)) (node (lf 1677910023) (lf 16980091053) (lf 1892455) (lf 3228003)) (node (lf 53330676293657) (lf 1035941177349128326) (lf 1080995317913600174) (lf 126453501706256)) (node (lf 128104447402121) (lf 7584096337) (lf 210014103650366) (lf 12080144436))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125356405981236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044928033423917192) (lf 132506252353743) (lf 141304224686305)) (node (node (lf 756688309476966532) (lf 15772450916) (lf 756688309476966532) (lf 756688309476966532)) (lf 106114751783081) (lf 68725987057741) (lf 3473717)) (node (lf 10268893331) (lf 4362592303) (lf 1612349146650951718) (lf 3424613)) (node (lf 12953329809) (lf 180325276237892) (lf 62129722499121) (lf 10200834072))) (node (node (node (lf 4630683653) (lf 131954281152576) (lf 4630683653) (lf 4630683653)) (lf 1053944579064430754) (lf 51132995510293) (lf 3293443)) (node (node (lf 44531361898505) (lf 138554572243056) (lf 44531361898505) (lf 44531361898505)) (lf 33538661834789) (lf 53332690001999) (lf 3342663)) (node (lf 119307817394327) (lf 1441187618913386528) (lf 136904835899561) (lf 3244399)) (node (lf 55528357437477) (lf 1925339) (lf 9445818464106941382832) (lf 138548666662936))) (node (node (node (lf 2617434119) (lf 16107044931) (lf 2617434119) (lf 2617434119)) (lf 1433647) (lf 999917878962077846) (lf 3424537)) (node (lf 84672462880915) (lf 1531963) (lf 122610177982670) (lf 3375445)) (node (lf 14832377997) (lf 811075) (lf 68727060930637) (lf 3187075)) (node (lf 8412526037914533249156) (lf 5436465223) (lf 1876181) (lf 15302156388))) (node (node (node (lf 22541666164741) (lf 125358687682646) (lf 22541666164741) (lf 22541666164741)) (lf 1450033) (lf 1117012018962530456) (lf 3424553)) (node (lf 10268876933) (lf 106115557187765) (lf 9445746396616225063072) (lf 3178845)) (node (lf 10551960982613844508686) (lf 6912860231) (lf 62129856897103) (lf 83572547584016)) (node (lf 26940786663461) (lf 13893165199) (lf 68726792364093) (lf 116559507521576)))) (node (node (node (node (lf 1597573) (lf 131953475846196) (lf 1597573) (lf 1597573)) (lf 483373) (lf 123709085556881) (lf 141303956250817)) (node (node (lf 95117487743109) (lf 15435915366) (lf 95117487743109) (lf 95117487743109)) (lf 106114751766673) (lf 12839492372788973043788) (lf 3350935)) (node (lf 14429659287) (lf 516143) (lf 130857454854310) (lf 3359079)) (node (lf 123705863905425) (lf 180325276221448) (lf 1657386792661942320) (lf 105563317338136))) (node (node (node (lf 11074084997) (lf 14228676692) (lf 11074084997) (lf 11074084997)) (lf 7315267629) (lf 1531274456545656852) (lf 3449251)) (node (lf 6493974569610265067656) (lf 1387141674136125476) (lf 6510338127) (lf 3457353)) (node (lf 972865490711134356) (lf 141300197744801) (lf 1117024664621449384) (lf 3375473)) (node (lf 55528894341157) (lf 6241787981) (lf 1007667) (lf 12080930868))) (node (node (node (lf 10134560903) (lf 16912449603) (lf 10134560903) (lf 10134560903)) (lf 7449485359) (lf 123709622509781) (lf 3244315)) (node (lf 46732801122323) (lf 12685107355) (lf 1585320401457348688) (lf 3490133)) (node (lf 990895282853200020) (lf 5704884293) (lf 68726792429613) (lf 3416479)) (node (lf 56628003282983) (lf 6375989319) (lf 17249018073) (lf 1335403))) (node (node (node (lf 1677860873) (lf 131955757547606) (lf 1677860873) (lf 1677860873)) (lf 62126769446959) (lf 6241869907) (lf 3162411)) (node (lf 117108257235077) (lf 16980091067) (lf 59930162274341) (lf 3375457)) (node (lf 4362346521) (lf 6912794631) (lf 7449927759) (lf 98965710602256)) (node (lf 1333088032240467976) (lf 6510223439) (lf 14020088513050138345532) (lf 126455112319016)))) (node (node (node (node (lf 1335443) (lf 13087801408) (lf 1335443) (lf 1335443)) (lf 1417379) (lf 1008921229322190992) (lf 1157563659344281792)) (node (node (lf 112711552868493) (lf 138553901154406) (lf 112711552868493) (lf 112711552868493)) (lf 132503030800529) (lf 15101305037) (lf 3473729)) (node (lf 1253401) (lf 1581121) (lf 132506789404901) (lf 3506535)) (node (lf 303139) (lf 1695949) (lf 141303419363505) (lf 117657945423896))) (node (node (node (lf 13221601413) (lf 15033983072) (lf 13221601413) (lf 13221601413)) (lf 11879686309) (lf 1540282755446358086) (lf 3383707)) (node (lf 7674638256168252833928) (lf 1387141674136010772) (lf 778331) (lf 3195211)) (node (lf 1269787) (lf 1153027620231151776) (lf 876643) (lf 3482023)) (node (lf 95119098552453) (lf 7315628109) (lf 1666398938913718322) (lf 1335363))) (node (node (node (lf 13355835527) (lf 125358553464916) (lf 13355835527) (lf 13355835527)) (lf 7449468943) (lf 123709622509721) (lf 3227941)) (node (lf 46732801122309) (lf 35738222026805) (lf 1585320401457250336) (lf 3424599)) (node (lf 2214813719) (lf 6778560517) (lf 139104396091621) (lf 3539325)) (node (lf 10847144907794593103878) (lf 7449731087) (lf 1024123) (lf 2031651))) (node (node (node (lf 92918464454791) (lf 126458870415456) (lf 92918464454791) (lf 92918464454791)) (lf 62126769446957) (lf 14832853147) (lf 3309867)) (node (lf 1237015) (lf 139101174472877) (lf 13134568224772871192612) (lf 3490145)) (node (lf 6510092321) (lf 127008023109831) (lf 132507192058063) (lf 117657408552976)) (node (lf 92919941079177) (lf 6510223437) (lf 210014909087838) (lf 16644374568)))) (node (node (node (node (lf 1409359877) (lf 125357211287616) (lf 1409359877) (lf 1409359877)) (lf 1532079) (lf 6107619411) (lf 3187075)) (node (node (lf 5301739535) (lf 2031851) (lf 5301739535) (lf 5301739535)) (lf 8855234388183685070992) (lf 1826911) (lf 3227973)) (node (lf 1261025489527685140) (lf 1441187619047702576) (lf 132506789404841) (lf 3244397)) (node (lf 1351843) (lf 1695939) (lf 9445818464107210014928) (lf 10201423896))) (node (node (node (lf 2617319431) (lf 15436636262) (lf 2617319431) (lf 2617319431)) (lf 11611185293) (lf 122610110881943) (lf 3522833)) (node (lf 5570224147) (lf 1556646) (lf 778319) (lf 3342667)) (node (lf 14698373275) (lf 1597507) (lf 1941613) (lf 3391859)) (node (lf 99517413499013) (lf 14027432077) (lf 2039989) (lf 14362632278))) (node (node (node (lf 1122313) (lf 131955623329876) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 136903762026649) (lf 3309863)) (node (lf 99516071190675) (lf 68723839311925) (lf 8302034753247350751392) (lf 3359067)) (node (lf 4228079639) (lf 117111747289221) (lf 8855504637150434525356) (lf 3441023)) (node (lf 15503581351) (lf 16040730831) (lf 1007675) (lf 98967321215016))) (node (node (node (lf 92919001325701) (lf 16644833376) (lf 92919001325701) (lf 92919001325701)) (lf 62126769446929) (lf 68725987057755) (lf 3244337)) (node (lf 5838675991) (lf 9298023808194401697964) (lf 61029808365639) (lf 3309923)) (node (lf 53330676293649) (lf 5436399685) (lf 1076488969238724782) (lf 15771762704)) (node (lf 97318121808009) (lf 6510223377) (lf 1720442135247568958) (lf 13087703092))))) (node (node (node (node (node (lf 1106053) (lf 126455917625396) (lf 1106053) (lf 1106053)) (lf 1044931881915957384) (lf 123709085573265) (lf 141304224686273)) (node (node (lf 1155085) (lf 131956697071716) (lf 1155085) (lf 1155085)) (lf 106114751783057) (lf 68725718556749) (lf 3506485)) (node (lf 118207768879251) (lf 4362592303) (lf 128108608413863) (lf 3457381)) (node (lf 15100813457) (lf 1477224662940811272) (lf 1657386792662171728) (lf 10939990040))) (node (node (node (lf 4630814725) (lf 16644571200) (lf 4630814725) (lf 4630814725)) (lf 1417261) (lf 1531274456545771588) (lf 3326211)) (node (node (lf 82209907356971112272592904) (lf 16913465468) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 33538661834773) (lf 6510338135) (lf 3375433)) (node (lf 119307280507017) (lf 106115691421873) (lf 136905372803241) (lf 3285391)) (node (lf 29139809902597) (lf 1053962173398220994) (lf 9445818463007429755056) (lf 11274616867))) (node (node (node (lf 4764917767) (lf 16107724912) (lf 4764917767) (lf 4764917767)) (lf 3288719399) (lf 122060287959190) (lf 3473689)) (node (lf 1220629) (lf 4228358203) (lf 1843297) (lf 3391829)) (node (lf 14832607373) (lf 1614019) (lf 68727060930605) (lf 3219847)) (node (lf 8412526040113556504708) (lf 6376005711) (lf 1876149) (lf 15435874339))) (node (node (node (lf 1677795333) (lf 126458199326806) (lf 1677795333) (lf 1677795333)) (lf 35737416622121) (lf 1117015867454554264) (lf 3457321)) (node (lf 12147957909) (lf 12953559227) (lf 6913040483) (lf 3277149)) (node (lf 10551960982613844475918) (lf 5302181895) (lf 62129856897071) (lf 9663963152)) (node (lf 22542605918217) (lf 14966972559) (lf 1711436586065690716) (lf 117659019165736)))) (node (node (node (node (lf 1204359) (lf 16644472884) (lf 1204359) (lf 1204359)) (lf 483375) (lf 132505178579089) (lf 141303956119745)) (node (node (lf 112709673787525) (lf 15772467302) (lf 112709673787525) (lf 112709673787525)) (lf 132504104607917) (lf 15101305051) (lf 3375425)) (node (lf 14429642899) (lf 12953575611) (lf 127558852591782) (lf 3408231)) (node (lf 123708011454617) (lf 647245) (lf 1657386792527724592) (lf 10201096216))) (node (node (node (lf 13221568645) (lf 14362001475) (lf 13221568645) (lf 13221568645)) (lf 4094009381) (lf 990910679573102740) (lf 3482023)) (node (lf 7674566190327676371080) (lf 1387141674136125460) (lf 794719) (lf 3490121)) (node (lf 972861642219094152) (lf 141300197728433) (lf 1925227) (lf 3408241)) (node (lf 55528894275589) (lf 7315529805) (lf 811091) (lf 12885426211))) (node (node (node (lf 11208302727) (lf 16913031292) (lf 11208302727) (lf 11208302727)) (lf 4228243495) (lf 136903762043093) (lf 3326235)) (node (lf 29138736029701) (lf 12819325083) (lf 12986944728738600452128) (lf 3539285)) (node (lf 990895282853200012) (lf 6778626117) (lf 110016382146554406048989228) (lf 3441021)) (node (lf 56627600613383) (lf 7449731143) (lf 16712016089) (lf 1925283))) (node (node (node (lf 2751602697) (lf 16644751446) (lf 2751602697) (lf 2751602697)) (lf 62125695688721) (lf 6241869851) (lf 3195179)) (node (lf 12147925125) (lf 106115557138605) (lf 1603340847750594628) (lf 3408225)) (node (lf 6509830169) (lf 56630687948871) (lf 7449927727) (lf 105562780467216)) (node (lf 1333091880732508168) (lf 7583965263) (lf 14020088513050138345532) (lf 11275165736)))) (node (node (node (node (lf 1597587) (lf 116561118134336) (lf 1597587) (lf 1597587)) (lf 1532077) (lf 5839167571) (lf 1157563658807279808)) (node (node (lf 13758472325) (lf 16107044971) (lf 13758472325) (lf 13758472325)) (lf 132504104607889) (lf 16980386013) (lf 3506497)) (node (lf 18143619768341) (lf 35738356260913) (lf 136904835916005) (lf 3539303)) (node (lf 319523) (lf 1679555) (lf 132507057856721) (lf 123155503644696))) (node (node (node (lf 11074183301) (lf 15301640259) (lf 11074183301) (lf 11074183301)) (lf 12685025453) (lf 1540282755446358038) (lf 3244301)) (node (lf 1204243) (lf 103366241058964) (lf 6376054863) (lf 3244363)) (node (lf 1270064576834265106) (lf 9445602264933595480224) (lf 1007723) (lf 3506545)) (node (lf 125905692598437) (lf 7315496973) (lf 2072825) (lf 14227767331))) (node (node (node (lf 11208417415) (lf 126458065109076) (lf 11208417415) (lf 11208417415)) (lf 11879702695) (lf 136903762043033) (lf 3309861)) (node (lf 10182836929063844724740) (lf 68723839311931) (lf 1585320401323032608) (lf 3473751)) (node (lf 4228128791) (lf 55531042086981) (lf 139104396091597) (lf 3359103)) (node (lf 11745435815) (lf 100949364644900102929432590) (lf 8389615707) (lf 2031779))) (node (node (node (lf 92919001325703) (lf 15033262176) (lf 92919001325703) (lf 92919001325703)) (lf 35737416572945) (lf 14967070875) (lf 3326251)) (node (lf 1677910035) (lf 16980123837) (lf 1603340847750348836) (lf 3514795)) (node (lf 35736342700049) (lf 127008023044231) (lf 132507192058031) (lf 123154966773776)) (node (lf 97318121824393) (lf 7583965261) (lf 210014909087806) (lf 138549740404776)))) (node (node (node (node (lf 4630585349) (lf 126456722931776) (lf 4630585349) (lf 4630585349)) (lf 1925295) (lf 5839151123) (lf 3195139)) (node (node (lf 113809185431687) (lf 16912449643) (lf 113809185431687) (lf 113809185431687)) (lf 3959857203) (lf 53332690034775) (lf 3293509)) (node (lf 1261021641035644936) (lf 1441187619047702560) (lf 136904835915945) (lf 3309933)) (node (lf 1368227) (lf 1794255) (lf 9445818464107210014896) (lf 15771828248))) (node (node (node (lf 4764803079) (lf 1925187) (lf 4764803079) (lf 4764803079)) (lf 15906218149) (lf 119311441649815) (lf 3178773)) (node (lf 10134659219) (lf 1556630) (lf 123710025195735) (lf 3359055)) (node (lf 119859250946194) (lf 565315) (lf 68727060930661) (lf 3506547)) (node (lf 125906229436549) (lf 13758931085) (lf 2072805) (lf 15033172003))) (node (node (node (lf 22541666164743) (lf 16644735060) (lf 22541666164743) (lf 22541666164743)) (lf 11745419407) (lf 136904298930329) (lf 3326247)) (node (lf 117108257235091) (lf 68723839311917) (lf 9445746397716005191840) (lf 3391835)) (node (lf 4228046863) (lf 1026932878448541828) (lf 9298226494919463764140) (lf 3473791)) (node (lf 15503515783) (lf 14027448463) (lf 2072701) (lf 105564391079976))) (node (node (node (lf 92919001391241) (lf 138553498501216) (lf 92919001391241) (lf 92919001391241)) (lf 91880723694654925561987088) (lf 68725718605909) (lf 3375413)) (node (lf 47830433718279) (lf 1564735) (lf 1612349146651181126) (lf 3342691)) (node (lf 10805780625) (lf 4765294601) (lf 1974385) (lf 131951059927056)) (node (lf 128104984289417) (lf 7583965201) (lf 141304224751857) (lf 116560312827956))))) (node (node (node (node (node (lf 1204357) (lf 12080472116) (lf 1204357) (lf 1204357)) (lf 1044931881915941000) (lf 132505178595473) (lf 141304224555201)) (node (node (lf 1207006484530044932) (lf 16644866148) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 132504104607919) (lf 12839366271999406669900) (lf 3522869)) (node (lf 10268893319) (lf 532543) (lf 131407143297191) (lf 3506533)) (node (lf 15101075617) (lf 180324605132808) (lf 1657386792662171696) (lf 92369177608216))) (node (node (node (lf 9463472261) (lf 138551351017536) (lf 9463472261) (lf 9463472261)) (lf 3288703013) (lf 1531274456545771540) (lf 3350935)) (node (lf 82209907429036952849072136) (lf 29140480991253) (lf 6510338135) (lf 3408201)) (node (lf 119307280490633) (lf 106115691323553) (lf 1117024664621465828) (lf 3309935)) (node (lf 55528894308389) (lf 1679437) (lf 1007715) (lf 11275624488))) (node (node (node (lf 4765048839) (lf 2031683) (lf 4765048839) (lf 4765048839)) (lf 4228259887) (lf 118761685827734) (lf 3490073)) (node (lf 29138736029715) (lf 4228341787) (lf 53332690051105) (lf 3424597)) (node (lf 846764701211852940) (lf 1630403) (lf 62129722466349) (lf 3375485)) (node (lf 1368103) (lf 7449747535) (lf 1745077) (lf 15436374118))) (node (node (node (lf 2751537157) (lf 14362173526) (lf 2751537157) (lf 2751537157)) (lf 62125695688745) (lf 1794139) (lf 3506473)) (node (lf 14295441557) (lf 139101174472891) (lf 106993846205060452603936802) (lf 3293533)) (node (lf 1318945) (lf 6912925767) (lf 7584211023) (lf 10939924496)) (node (lf 10920688686960707141640) (lf 16040714383) (lf 1711436586065690684) (lf 123156577386536)))) (node (node (node (node (lf 1335431) (lf 138550545711156) (lf 1335431) (lf 1335431)) (lf 10994736881380318609442) (lf 132506252353681) (lf 141303419248833)) (node (node (lf 11611021453) (lf 131956831289446) (lf 11611021453) (lf 11611021453)) (lf 106114751733905) (lf 14832853205) (lf 3408193)) (node (lf 14429642887) (lf 12953575599) (lf 1071984270166769830) (lf 3424615)) (node (lf 123708011454609) (lf 745551) (lf 132507192107241) (lf 13087473688))) (node (node (node (lf 10000375941) (lf 14362894422) (lf 10000375941) (lf 10000375941)) (lf 7315234853) (lf 1761367) (lf 3514795)) (node (lf 7674638256168252850316) (lf 1387137825643986964) (lf 6376087639) (lf 3539273)) (node (lf 972865490711134344) (lf 869299194305052832) (lf 893035) (lf 3441009)) (node (lf 88255274378863047984037892) (lf 6241755205) (lf 811059) (lf 12886237248))) (node (node (node (lf 13355786375) (lf 117661971955796) (lf 13355786375) (lf 13355786375)) (lf 7449468967) (lf 119311441764505) (lf 3359007)) (node (lf 46730922074117) (lf 104466222637210) (lf 1585320401457348640) (lf 3359063)) (node (lf 990895282450497676) (lf 6778691653) (lf 110016824881924623630434348) (lf 3473789)) (node (lf 56628003266567) (lf 5302181903) (lf 141303956185305) (lf 16107044899))) (node (node (node (lf 2751668233) (lf 138552827412566) (lf 2751668233) (lf 2751668233)) (lf 35737416605737) (lf 6376087635) (lf 3244331)) (node (lf 14295408773) (lf 12953559221) (lf 1603340847750594596) (lf 3440993)) (node (lf 4362346513) (lf 56630687883271) (lf 7449731119) (lf 13087408144)) (node (lf 1333091880732491784) (lf 5436465169) (lf 1711436585126035516) (lf 15771959336)))) (node (node (node (node (lf 873787397950718084) (lf 117660629778496) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925293) (lf 6107603027) (lf 1157561459784024256)) (node (node (lf 1140973575) (lf 16108052592) (lf 1140973575) (lf 1140973575)) (lf 7084346957107568115856) (lf 14832804045) (lf 3522881)) (node (lf 13745439023113) (lf 35738356260897) (lf 128108608659625) (lf 3178861)) (node (lf 417827) (lf 1794253) (lf 141303419314385) (lf 125354526933016))) (node (node (node (lf 1105927) (lf 15302418532) (lf 1105927) (lf 1105927)) (lf 11879686285) (lf 1540278906820018198) (lf 3457297)) (node (lf 1543675923) (lf 12819161239) (lf 6376054863) (lf 3260747)) (node (lf 12550627475) (lf 1153027620231053472) (lf 1941739) (lf 3539313)) (node (lf 99517145063557) (lf 14832771277) (lf 2040037) (lf 14228414548))) (node (node (node (lf 13355901063) (lf 14227955796) (lf 13355901063) (lf 13355901063)) (lf 11879702671) (lf 136904298930389) (lf 3211559)) (node (lf 10182981044251920580612) (lf 68723570860085) (lf 141302345490649) (lf 3490135)) (node (lf 6375612439) (lf 55531042021381) (lf 139104396091565) (lf 3383707)) (node (lf 11342766215) (lf 14027448519) (lf 8389615675) (lf 16912449571))) (node (node (node (lf 84122371432581) (lf 15772418144) (lf 84122371432581) (lf 84122371432581)) (lf 62126769446953) (lf 1810525) (lf 3178801)) (node (lf 47830433718291) (lf 12685058221) (lf 1062977070777794724) (lf 3539297)) (node (lf 53328528744465) (lf 963883583311200390) (lf 131407143362735) (lf 125353990062096)) (node (lf 128104984289447) (lf 62128917192781) (lf 210014908956734) (lf 105565196386356)))) (node (node (node (node (lf 1409392645) (lf 12885778496) (lf 1409392645) (lf 1409392645)) (lf 1532067) (lf 1744981) (lf 3227907)) (node (node (lf 113261375774854) (lf 16913358972) (lf 113261375774854) (lf 113261375774854)) (lf 3557187603) (lf 6510338139) (lf 3211591)) (node (lf 1261025489527685128) (lf 11806208975238779502624) (lf 136905372803301) (lf 3342701)) (node (lf 1351717) (lf 1925327) (lf 8892402629997261095088) (lf 131951596797976))) (node (node (node (lf 1543626759) (lf 1597547) (lf 1543626759) (lf 1543626759)) (lf 15906218125) (lf 122609976533143) (lf 3375385)) (node (lf 10403094675) (lf 1360022) (lf 123710025162959) (lf 3457359)) (node (lf 14832378011) (lf 581699) (lf 62129722662989) (lf 3252619)) (node (lf 6641602578041397330052) (lf 15906480269) (lf 2072789) (lf 15033720928))) (node (node (node (lf 1677795335) (lf 138552693194836) (lf 1677795335) (lf 1677795335)) (lf 16040452263) (lf 1117015867454570708) (lf 3375401)) (node (lf 12147925139) (lf 68723570810925) (lf 9445746397716005126304) (lf 3440987)) (node (lf 6375858199) (lf 1630279) (lf 1957999) (lf 3506559)) (node (lf 8486285992611741450374) (lf 14966972615) (lf 68727732019293) (lf 11274838056))) (node (node (node (lf 684626317392527492) (lf 126459138850916) (lf 684626317392527492) (lf 684626317392527492)) (lf 91882494582086001678942224) (lf 53332555767885) (lf 3391797)) (node (lf 5838659603) (lf 4362592315) (lf 1612349146651181094) (lf 3375461)) (node (lf 12953329817) (lf 5436399625) (lf 62129856946257) (lf 16644177936)) (node (lf 792726454291169416) (lf 62128917192721) (lf 141304224751841) (lf 117659824472116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bba453c3670865 0x22ae32188a98e82 0xbdc15a48ad899e 0xad2457c0ed0376) (w 0x17da458c0ed036e 0x105421a48b38ba6 0x17942d48424916b 0x18b43a686c9116f)) (q (w 0x13d438187050c56 0x17da45cc53d069e 0x1d2c38048bb8b52 0x10e245fc72d117b) (w 0x47c31f86330d9e 0x10e2461c4a71183 0x34415648c5894e 0x23263ab86ce918f))) (q (q (w 0x1d2c3a448cb8d4a 0x1794467c6ed119b 0x120c469c4cf11a3 0x15842fa48d58a92) (w 0x544165813c91af 0x232431f48d98292 0x23762d8843491b7 0x1d5246fc415084d)) (q (w 0x238e3a388e18eae 0x174c25c85e90bee 0x239e466872c91cb 0x2312474c5850bca) (w 0x1d542fc48c581f6 0x170445248eb8c66 0x17fc40c48ed8b76 0x183441345ff8c02)))) (q (q (q (w 0x13f2477c5ff10fa 0x1d5c36148f189ca 0x1d2c34748f38d9e 0x23de3a286b291eb) (w 0x1d5447cc7570dd5 0x10a247ec4d311f7 0x1ce42d948ff91e6 0x1d542fb47398c66)) (q (w 0x1a02480c68d0c66 0x1ccc36a49038e82 0x16b427849058e22 0x24263a586c4920f) (w 0x23e4367490b8dda 0x1baa486c43311f3 0x18cc33e490f91d6 0x244e37a86f29223))) (q (q (w 0x245e26989158d2a 0x17ca48cc8f50cfd 0x1d04363491b8ba6 0x18bc34282ae923b) (w 0x16a42f9491f8d96 0x1352491c4331243 0x249636286290dda 0x17d2493c8fd0bed)) (q (w 0x1a3c19149298ba6 0x24b648b83229257 0xc82497c7570d19 0x24c63aa86330d1a) (w 0x88a499c7570e8d 0x1d5c39549358512 0x24e62da880e926f 0x154c2f8493b8b76))))) (q (q (q (q (w 0x24fe2df885c927b 0x1d2c39649418b6a 0x19cc37486b89287 0x20324a2c20f0722) (w 0xafa4a3c5c10b6a 0xf4c491494983ae 0xbf415e43cf879e 0x83c31386749247)) (q (w 0x20540bf812e8ceb 0x25362d784f09297 0x1ff24a7c9170641 0x17e24a8c0e501ce) (w 0x1d2c33f49538ac2 0x1f54424801692ab 0x12642aa85f09093 0x1b2c37a86848aab))) (q (q (w 0x247e48f842892af 0x256638287330d91 0xae24adc4f10852 0x24bc3aa495d83aa) (w 0x258649885f892bf 0x1b2a492c9250855 0x12043d149638dea 0x20040c687f692cb)) (q (w 0x21440c6881492cf 0x21840c6881692d3 0x25b629d85f092d7 0x1c2a4b7c181025d) (w 0x25ce37f89718eae 0x17da4bac5d90bed 0x36400b49778b56 0x25ee2d8842892f3)))) (q (q (q (w 0x1d524bec673041d 0x25fe2c58937926e 0x24dc2fa49818bf2 0x17dc2d582ae9307) (w 0x18cc31487550cfe 0x261e49888d6930b 0x5a4c4c19d057d 0xce24c5c1070206)) (q (w 0x1d324c6c17f05ea 0x1d043a649039206 0xacc48185e8931f 0x25e607189789323) (w 0x4c24c9c5d30bd1 0x16324cac16700b6 0x1d5445949978e5a 0xc724ccc7470c66))) (q (q (w 0x14f442d499b8d1a 0x120440a88530c16 0x4aa4cec5e90bce 0x23d43a4499f92f2) (w 0x19824d0c31d11eb 0x7a44d1c67f0e96 0x26960d382770556 0x4c24d3c0c50259)) (q (w 0x1d0434849a981c6 0x129421949ab8cc6 0x26be31986cf135b 0x133a4d8c5b10559) (w 0x23dc39049b382e6 0x1e1a47bc5710722 0x1d0436949b583b2 0x10cc4dcc75b136f)))))) (q (q (q (q (q (w 0x5cc18383209377 0x26fe3a086a8937b 0x270e1c489c18dde 0x1aa41c449c589a6) (w 0x1b43b149c78c56 0x272e39f861e9393 0x198a4e6c0030cde 0x274639789cf8e82)) (q (w 0xe4400189cb0d69 0x274e29d85e69397 0x1bbc315866303cd 0x234646884ca83cf) (w 0x1354467c8cf0bd1 0x275e2d384ee93ab 0x10944ecc9af0d85 0x1b143a586a693b7))) (q (q (w 0x134a4efc38313bb 0xbe411149e1895a 0x97404f42eb85d6 0xbe60d384f084bb) (w 0x17da4f1c7010f0e 0x12b449349e591f6 0x1892493c30702e6 0x16b427646258c4e)) (q (w 0x1b1438084250c4f 0x244c26549e78c52 0x1bb426749e98ebe 0x1d240b984ad0c52) (w 0x182c3c582db1326 0x1e5c0d388b90f3e 0x1e1c2dd85b70f12 0x16d43d1848103b2)))) (q (q (q (w 0x1d1a4f5c5b90f22 0x27be2f289ed9192 0x7a24f8c6f50dad 0xc5c45949f3834e) (w 0x1d1c3ad84cf0bd2 0x1b4c319862b0dd6 0x174c20a84330d9e 0x174c2f249f58902)) (q (w 0x27e62d6842893ef 0x17da4fdc59b0f3d 0x69c27a49fd895a 0x28061fc84d293ff) (w 0x1a0415581a71369 0xb6c2f4874d0c56 0x1b1c21285b10ba6 0xb6c2f4874d0c56))) (q (q (w 0xbe44da4a038ba6 0x1b1c38184250b5a 0x12041a7874d0c56 0x16ec3c485b70f2e) (w 0x16e43c885b50f46 0x28161868332936b 0x167412a828d0446 0xb4429d853d0f3e)) (q (w 0x1e740ce85e90bca 0x27ac2838505136a 0xd3c501878b0ba6 0x1e242db87970902) (w 0x1e442da87a30b76 0x14ec4fd49b58b72 0x13542f283e907f2 0x18a431586ed0e9a))))) (q (q (q (q (w 0x278a4fdc6c50d8e 0x134c376862903b2 0x60c3b184ad07f6 0x59c4fd84250b5a) (w 0xd3c501878b136a 0x1e243cb84810ba6 0x16d42dd85b70f46 0x16e43c885070a0a)) (q (w 0x243426749b593d6 0x278e1a7881a921b 0xab44f5c9190639 0x280e1fc84d493f7) (w 0x166a503c8cf099d 0x166c2ae85a30472 0x282647a85e68abb 0x179a505c2db0646))) (q (q (w 0x3ec4614a0d8a8a 0x1bd435648c382da 0xe24508c667141f 0x192631886489427) (w 0x14f45054a158242 0x1bc4e34a1784ee 0x98c1f483230d22 0x271e1af859d0b36)) (q (w 0x1a9c50cc06f0711 0x1d242d1862907d2 0x14ec50585e704c6 0xd7c50b885b138e) (w 0x7643f149c785b6 0x14140bc89c71417 0x27ca4e3c5d30a0e 0x3cc08f4a1b84c6)))) (q (q (q (w 0xc340bb8069057a 0xa3414a82230ee2 0xfe42c64a1d90b2 0x191450e885b0a7a) (w 0x1994315862d0e5e 0x98c12a8a1b0cc6 0x286e3f181c7033a 0x12b450ec3ff09a5)) (q (w 0xce40b381830ee2 0x1bc43a785e705a2 0x1bc0f54a1f8ba6 0x71c50f862d0cca) (w 0x7643f1853d034e 0x284e50981ea943f 0x216c2d183e900de 0x1f8c0d38a1b143e))) (q (q (w 0x141c0e3835f03b2 0x16dc42989c7102a 0x14142dc85bb0ffa 0x167440549c7936a) (w 0x109250dc53b0a7a 0xfa426a4a1f869e 0x288e48e874c9443 0x28962f485a9084d)) (q (w 0x18ac317874d0d96 0xa513c6810d0a 0x109a30fc6210c3e 0x1d342d8862b0d8e) (w 0x188651385e9055a 0x69c514c5b710c5 0x10544ec84269457 0x104e209859a93b3))))))) (q (q (q (q (q (q (w 0x7aa516c5b1084d 0x22b40904a2f838e 0x1bc0b684ad115b 0x26d406884811463) (w 0xfa42cd4a33938e 0x14ec29e87f10706 0x18ac353874d0bca 0x10ac36286c70c52)) (q (w 0x28d62db87e9069e 0x28d251bc5b70fd1 0xd7c06885d31466 0x76424085070a0a) (w 0x133a519c9b5138e 0x98c0f64a35895a 0x1d2433385e51436 0x1a9c35686290c5e))) (q (q (w 0x1bc2e9834f070e 0x16ec2db87db1006 0x141c28281c706be 0x26d44e381d90902) (w 0x126c22249c79466 0x47c26780f31437 0x1d2431486410dda 0x28e603783869467)) (q (w 0x188251dc34f1005 0x288251ec0d105b6 0x14ec315859f0dde 0x28cc1c385e50d52) (w 0x2886240835f00de 0x1792519c6750e51 0x16ec51d4a3f8762 0x174c2408a3d0b6e)))) (q (q (q (w 0x7641a787e89483 0x18ac35483829487 0x291e26a8a458dde 0x198a524c0c50855) (w 0x18c433448a99152 0x98c35781ed0cd3 0x1f6c0378a21070e 0x71c2e5817906be)) (q (w 0xc4c30a85070a0a 0x28f452084c50bba 0x16ec0ec85d30902 0x290627688029443) (w 0x28864e38a211369 0x1c0c21580d11481 0x17943a6862b0d8e 0x292e305880a9483))) (q (q (w 0x293640187f70a7a 0x1f72527c2f90fe1 0x14f4527860b05f2 0x293c51c87e8949f) (w 0x18a431686a70e0a 0x34421586c50d92 0x16b42db8a41149a 0x18b60ec85d306be)) (q (w 0x1fa4305853d0fe1 0x16dc51c8a418fba 0x18ac353874d0bca 0x109436286c70c52) (w 0x7642e9835f0c5a 0xcbc17e85f48c5b 0x7b40b382630b02 0x1d54377866709aa))))) (q (q (q (q (w 0x1ab4319862b0c5e 0xfe41c486a50d52 0x293e24085d300de 0x1854527834f1109) (w 0xe22527c5dd098a 0x294e0378a5187f2 0x16c415781a7110a 0x1a9c34086c7084e)) (q (w 0x1d243a686290c56 0x278c3058a4f0bca 0x290c068862105a2 0x12042e981c71476) (w 0x12041af862d0b6e 0x18c631886868c5b 0xe0a340c9cd041d 0x1d241fc86290d4e))) (q (q (w 0x28ec30585e51016 0x1b1e24087f7149a 0x28844e3862d1369 0x27364e084d48c5b) (w 0x28862d58a270559 0x28f651e82db01a2 0x83a521c3f90705 0x288c213466f8cde)) (q (w 0x16a42f24a4d8bca 0x293e3618747084e 0x29562d585b11499 0xe4252bc5a709d9) (w 0xb8c11146b58d6a 0x18b62dd862c85c7 0xba617b82e90445 0x1d2421285a90bd1)))) (q (q (q (w 0x1cc217bc6290d8a 0x296637887318e66 0xd3c1c14a5b8b1a 0x297e02d812094bb) (w 0x298633f874b0c81 0x27ca531c8bd0d4d 0x25ec1574a6584ee 0x18a4533c67f0d8a)) (q (w 0x29ae090864114d3 0xaba536c8bd0cc1 0x1ccc3554a6f81a2 0x484538c6450d57) (w 0x2974538811a94e7 0x29de4ee842894eb 0xc8253cc08902a1 0x10440594a7b8d22))) (q (q (w 0x27860b689e094fb 0x29fe037806b0ed1 0x2a060378a7314a1 0x1092541c9090c81) (w 0x18640014a8588fe 0x69c53546198c36 0x24ec44480d1069e 0x1fd40b6806f0b6e)) (q (w 0x69c444461b83b2 0x186a535c5b71276 0x186e4da862d0b6a 0x1914316c7330cc9) (w 0x2a1e20a89ac8ccb 0xaf417e84a50bed 0x16ac0b6811b01e6 0x18fc33e875b14de)))))) (q (q (q (q (q (w 0x1b3c36986330c56 0x1fd453589ad01a2 0x21bc20a893b03b2 0x18ce30d89b506be) (w 0x1204544c0d113b1 0xc4c2e986c69517 0x2a362dd85b706be 0x10e24fac4a513e9)) (q (w 0x27d43fb4a8f81e6 0x16ec1af8a8b151a 0x2a363188a6e9517 0x14f42f28a550ea6) (w 0x205c305886b0ba6 0x218c0688a3d034e 0x76454587ff0fca 0x29562db85bb0902))) (q (q (w 0x29ba545c0f31245 0x271a548c193032e 0x186e4da861b14aa 0x18ca52ac49b099d) (w 0x1d04321461b8c36 0x46c321c6910c67 0x243254ac3211527 0x16d430d4a97894a)) (q (w 0x2a661a383768c37 0x9442b883011465 0xaba54dc5f30bee 0x1b3a54ec12114c2) (w 0x69c509492f925e 0xfe452284d29427 0x2a7e321811e948b 0x133a550c06f023d)))) (q (q (q (w 0x16dc4294aa3894a 0x2a9e0668120954b 0x2aa60f581a71549 0x2944356862f0cce) (w 0x214a317c06f06be 0x167c2db83e91426 0x69c0f54a1386be 0x47c545831c9557)) (q (w 0x1d2431486410d1e 0xb6c037853b0bce 0x2ab62e9860b102a 0x1a4431586631551) (w 0x2ab450982630646 0x182c40a817905b6 0x71c037862f10b6 0x1ff44da85070a0a))) (q (q (w 0x16d442f89c70b76 0x186e30d8a0b0c36 0x17a2315c08f015d 0x1d24156862f8b56) (w 0x134a314c6290cfe 0x47a331c43911f2 0x16e430d49b594e2 0x271e01380168c37)) (q (w 0x2aaa505c06f0241 0x7643ee4a1380de 0x285650a86f69553 0x13522f5c5d30bd5) (w 0x1d5c3524915922a 0x14ec2cd88a2955b 0x1bfc1c184f507f2 0x2a1c36787570d4a))))) (q (q (q (q (w 0x1fd44448a6b069e 0x16d42db885f10de 0xcac4cf4aaf8b96 0x2aac06289948657) (w 0x1bbc3338a6709a6 0x1a9c3a086f50e96 0xd3c1c186a90d5a 0x26560be812a8d5b)) (q (w 0x1c1c27a499f818a 0x167c365853b0dea 0x7a445d82630852 0x299c3a586610eb2) (w 0xfa41fd8781133e 0xd3c19586150d5a 0x1fd4444849b14d6 0x16dc17e844510be))) (q (q (w 0x115408582bd0b6a 0xd1c1af819d038e 0x1314283850500b2 0x1b2e30d81d91276) (w 0x1ab24cfc6d1150d 0x1c5c2a783f9094a 0xaac35882310e86 0x11e423f85af0722)) (q (w 0x1c0421282f909ea 0x267c3a5867f0d8a 0x222420a8a6b069e 0x212c44e886f0fea) (w 0x172c2da85b710be 0x1ab60b38a968cff 0x19fa380c0f30251 0x71c36583770782)))) (q (q (q (w 0x76402c834706be 0x2aba33fc61b1276 0x174422a837707ae 0x1641a3835f0cfe) (w 0x186c0ec85070a0a 0x1b2e2da889e8cff 0x197a33fc5b90cfd 0x5cc503499f8eae)) (q (w 0x289c1584a6785b6 0x1ed41a782f8955f 0x1c64107854d0332 0x15c439087450cda) (w 0xb5c18583c70afe 0x17cc29783ad0462 0x17942f484cb0bee 0x1d1c37586ff0eb6))) (q (q (w 0x1b3c36987570e82 0x1c6625685d30872 0x182c0d388b910d5 0x1c64427881710c6) (w 0x12b42e9835f14ce 0x542558c10b01e6 0xb44559c131004e 0xc1c40a899d02fe)) (q (w 0x1d043a3875b0bee 0x10e436786d30eae 0x11dc240884f12f2 0x3cc085898b1562) (w 0x12b42e9834706be 0x30c4e3814e9317 0x5fc18882cd0592 0x11dc4bc812b025a)))))))) (q (q (q (q (q (q (q (w 0xb3619588148593 0x1b1445d89e30849 0x1bb437a874b0ebe 0x59c0bf84cf0de6) (w 0xb3417e89790256 0xd1c15e82c914ce 0x174c2e585b90b6e 0x29044f742c9895a)) (q (w 0x1f8c4fa84390902 0x3cc085898b0fca 0xd7c27c84ad0592 0x174c2e585b90b6e) (w 0xb3629e85e48593 0x6740ec81db0591 0xb2633f861b00b2 0x16cc2b881991465))) (q (q (w 0xb5c15283c704a2 0x22cc29782310afe 0x17942f484cb0be6 0x1d1c375875b0e7a) (w 0x1b5c3ab87410dea 0x2a1c4ec86cf0da6 0xcae24085d3082a 0xb7c2f346d7894a)) (q (w 0x83c2b8873d8a8a 0xc2c18487210ce6 0x17cc45987450dd2 0x1d1c3ad86b30d72) (w 0x11ec3ab87410722 0x1c6436786d30906 0x20a442b85d30872 0xcae256832b0f6a)))) (q (q (q (w 0x4a2339c8f90995 0x294406280f300b6 0x1b3c35488df0872 0x1d2c3ab87410d8a) (w 0x132c37686eb0dde 0x26dc21946b387f2 0xb2e16582fa8e33 0x10924bcc2750645)) (q (w 0x1d7c362898b9176 0x1bcc37686f50e96 0x12b41838173099e 0x16ec24085b71476) (w 0x1bcc2db86c68de7 0x1b1e2dd835f0ba6 0x1b1c379c5b90ff9 0xb26164867f0b76))) (q (q (w 0xb8a363c7510599 0x22e443142e385da 0xbc4111499d90d6 0x59c35949c785ca) (w 0x129436b8a971016 0x1f92359c481082a 0x1acc3ff899d1456 0x120422a835f09f2)) (q (w 0x17cc49b85868d67 0x27be2b48267133b 0x1b4c27785ad1359 0x1d6c3ab87410dfe) (w 0x3cc19546d38eaa 0x1b4c2fb82fd057a 0x129429e81a70ba6 0x213c429885b0fc6))))) (q (q (q (q (w 0xf5c2ae86b30ffa 0xddc1cf83930782 0x17442db85bb08aa 0xd7c27c81d90b72) (w 0x141c2828059068e 0xb2433f85dd0c36 0xcae1a4842c8593 0xc8a1bbc9d103d9)) (q (w 0x1d5c37f45079526 0x12e418385f68c37 0x1ace2d784ee8cff 0x1a1c38186d3855e) (w 0x1d4c3a686990e82 0x28ae51185e88d0f 0x161a519c06f03d9 0x3c08849839306))) (q (q (w 0x12e421c4a418026 0x16b427e4a6786ce 0x28ae51584269527 0x1d52558c5610be5) (w 0x25fc2f94ab58c36 0x2ade3a0875a92ff 0x2ae610882150621 0xe2a55dc5150a19)) (q (w 0x263c3814abd93ba 0x13d455fc5e7131f 0x2b0e25f84409583 0x1102562c187066d) (w 0x4342234ac7897a 0xd3c48384289593 0x2b3608688489597 0x1b3a567c5a70bc9)))) (q (q (q (w 0x23cc2134ad1933e 0x123409e4ad3916a 0xce411b814702a2 0x278c2144ad5830e) (w 0x179c499870a95af 0x24ce272853d09fe 0xe2456cca710231 0x2b763a5870c95b7)) (q (w 0x2b7e02b8059057d 0x15e2570c19f0569 0x15b44a24ae387c2 0x16b42804ae58ad6) (w 0x2ba6465838695cf 0x161c575c7410e5d 0x96c0ef4aed8e1e 0x2bc6395858a95df))) (q (q (w 0x2bb629e8aed09fd 0x2bba579c04d025d 0x111c15f82bd15be 0x15844994aef8216) (w 0x158457649338ba6 0x22fc2c34aed89ca 0x2bde2b084fc95eb 0xcdc19c830f138d)) (q (w 0x88c4e38a0495f3 0x281657c828d050e 0x1c0a57dc5a709f9 0x1bd438347038e82) (w 0x2bfe4ac84ec95fb 0x1c3a3aac9110ea9 0x174c4bf4911956e 0x1c46399871092ff)))))) (q (q (q (q (q (w 0x10a2362cadd0d89 0x262255bc4151476 0x2bbe5778add8216 0x2c0620184bf09c1) (w 0x2c0e204849309c5 0x2c1625e848d09b9 0x77a4cfc99f0e15 0xaf40ce8255020e)) (q (w 0x14f42f34b078576 0x157c1af85109613 0x22ca586c1c71617 0x14f45604b0f85fa) (w 0x12e44374ac1869e 0x88c1458af89623 0x13d44c785ec9627 0x111c28282be8bdb))) (q (q (w 0xafa58ac10b0a0b 0x2c660e38b1781e6 0x24dc2c64b1b886a 0x2c7e2d385f6963b) (w 0x4aa382c7330e09 0x1742590c12f0052 0x2c963048b238a32 0x1634354caeb0d51)) (q (w 0x2bae03683fd0716 0x88a593c255066d 0xce4186830f051a 0x76c15d4b298666) (w 0x2cb618682229657 0xad2597c9b91169 0x2b82598c0290056 0x158442a4ae1818a)))) (q (q (q (w 0xd9c4354b3390b6 0x13c430d86ce966b 0x13941b3834f086e 0x1b3e027850c8c37) (w 0x2cde2f288e70b19 0xe2a59cc7590be9 0x18940014b3b87fa 0x2cde2e98b368c4b)) (q (w 0x1b41c54b3d87fa 0xb4417e8332967f 0x2d0e14382e29683 0x2c9e1878b270575) (w 0xb8a5a2c1dd057d 0x2d1e19c8337061e 0x23925a4c2790ee5 0x97c15d4b4b860e))) (q (q (w 0xaf412d82be969b 0x162c3548388969f 0x13fa5a8c3fd0ac2 0xbf415c4b5389ca) (w 0x161a5abc1c716ab 0x1df23a4c7491286 0x1a5a4a1c27704ea 0x1d8418f86978d32)) (q (w 0x2d6617e82ba863f 0x16325adc2550571 0x103c0594b5d87fa 0xd9c272850096bf) (w 0x19fc4dc843496c3 0x2d962e98b638972 0x9e43cf4b6781e6 0x9e44514b698ec6))))) (q (q (q (q (w 0x9e442d4b6b8f02 0x2bf43234b6d8ee2 0x13402880aa95fb 0x221413c877696df) (w 0x1c2c556838696e3 0x17e2385cb61069e 0x1d043874aad9222 0xbcc17382228e1f)) (q (w 0xc3c5ad83368e83 0x2b4e20a8ad296b7 0x2dce21983671121 0x1c663ad84b90e31) (w 0x19fa5bac2791045 0xc7e18385d3063e 0x1942560c5d31581 0x174c33f46518d32))) (q (q (w 0x2ddc183893096ef 0x2d1c5a18b289263 0x2d1e1a788889687 0x7025bcc4b91165) (w 0x972018c0310476 0x66c018423b80a2 0x97629c857a8063 0xd721bcc34706f1)) (q (w 0x6740ef4345868a 0xd7629c857883bf 0x7022adc5370ab5 0x66c0df41c18336) (w 0x70e0cd81c2837f 0x29aa0e2c19b0389 0x14e457145798b6a 0x154629785508af7)))) (q (q (q (w 0x15322a7c52f0a9d 0x6540e8454d8a5e 0x74e0ca81d283a3 0xdc21acc33d06b1) (w 0x14c42b84371867e 0x139e29984e68ae3 0x299a0d7c193035d 0x12d41e74a6781f6)) (q (w 0x29ae13c8aea879f 0x2b52571c53115c9 0x60c5894ad5842a 0x188e311800295cb) (w 0x83a001c61d0005 0x19b4107461d8cd6 0x83e338820e8cd7 0xe42336c6b10721))) (q (q (w 0x1ae41c846718d6e 0xe4635d83908d63 0xf5235bc6bd07a9 0x1b6c23843d58d7e) (w 0x1aee36e84708d73 0x11c235ec6e108e1 0x1be427344718dbe 0x1b6e37e84e68d7f)) (q (w 0x16ca273c6fb09cd 0x1d5c32745b38e76 0x1ade3ab86b68c9f 0x1aea35cc7570d71) (w 0x1d2c2d946bb8e96 0x18de39986368b67 0x18e21eac73307a9 0x1bd432346398dea))))))) (q (q (q (q (q (q (w 0x1af637a86bc8c8f 0x187231dc6990c75 0x1d0c336461d8e86 0xe3a280028cdb) (w 0x194a335c7450cd5 0x1cfc32c46538e7e 0x1a6639f869a8cb3 0x1afa34dc73f0d41)) (q (w 0x1c9410746a18e7e 0x19c63928670841f 0x1b9a34ec6e90d39 0x1ba431146bf8dd2) (w 0x1ac637486b08c47 0x1972326c68b0c99 0x210400b465d8d16 0xe6e1cd80168d17))) (q (q (w 0x5a36ec7b1002d 0xcec00b46df907e 0xd1e1a380168677 0x5a1cac395002d) (w 0x1f8400b43a18742 0x1b9e41b80168dc3 0x5a374c82b002d 0x213400b46f59026)) (q (w 0x1bee42280168df3 0x5a37ec82f002d 0x1e3c00b47259076 0x1cee41980168e67) (w 0x5a39fc7fb002d 0x541d240178ede 0x2e00583a4802b 0x1a2a008c0110749)))) (q (q (q (w 0x64436e43a58f9a 0x1b763e586de8d17 0x1b6a19dc7b30675 0x66427346db8332) (w 0x1a860cc86a089cf 0x1b9a36fc7a70dc1 0x1edc37446e18f86 0x1ba63d786f48dcf)) (q (w 0x1bea37ac7d90df1 0x1eec37e46f98fa2 0x1bf63e387248df7 0x1cea392c7850e65) (w 0x1eac39f47338f7e 0x5e3b380168e77 0x1b4a39fc2f115a9 0x40c37446d3834e))) (q (q (w 0x25341554743820e 0xa743404745834e 0xab40d2874b853e 0xac0e047578566) (w 0x255445e87448ecf 0x4400a88488e8b 0x13ba3b7c89b0016 0xc8c2d3868f117a)) (q (w 0x1e3e0d3853d142e 0x1ec608381031091 0x1c0c3e6c6b30555 0x179c3a9874d0c62) (w 0x14323f0c1a70a7a 0x14f45ae47fb83b2 0xd9c402481384f6 0x10741b4861e9057))))) (q (q (q (q (w 0x2012417c4350872 0x1b7a419c80b0ac2 0x1cea41bc1070206 0x142a41dc1070206) (w 0x27442c6483f83b2 0x1a41ff81ef1083 0x1c14277484584f2 0xaac2d3884d8d06)) (q (w 0x253629e81a70fc2 0xccc142828b1659 0xc3c19b49d18672 0x27443a08285142f) (w 0x9dc16d878e95ab 0x1f842d5894c8f1f 0x280a4a6c2d10fc3 0xfa40594aeb82f2))) (q (q (w 0xad401881509627 0x233456784ee8063 0x105c4e54acf917a 0xfe41c549cb8832) (w 0x2a0e541842a965b 0x27341c54b5d8242 0xad40cf84f0939b 0x10ac21280c50b5a)) (q (w 0x11225bdc909117a 0x25ec1564b7d8936 0x18825bfc9551212 0x73434046219442) (w 0xa1411146818396 0x16c0594a218516 0x2e0e17e832e9703 0x16125c2c49f12e9)))) (q (q (q (w 0x12842674b878a7e 0x2e2e13b83229713 0x2e3629785310b0d 0x2e3e0ca819303d1) (w 0x1dfa5c8c6490e6d 0x2e4e3ea889b1442 0x2e56358871d0aa1 0x2e145cbc8fb099d)) (q (w 0x46a5ccc479093e 0x10925cdc0c901ea 0x11e45c44b9d88f2 0x238445d84269713) (w 0x133c37686eb1212 0x19b4371848a973f 0x2e8e03781ee9743 0x2bda354c6a90715))) (q (q (w 0x543744ba589ca 0x2ca5d3c00b0022 0xd3c1c54ba98112 0x23c0554bab80de) (w 0x2ebe18485f6975b 0x4825d8c5db095a 0x3e408f4b819702 0x13bc3e0405d80ba)) (q (w 0x18fa5d9c1930332 0x19440b04bb591c2 0x14f42764bb78ec2 0xd0c41a884b1773) (w 0x120426a4bbb867a 0x14d42f3889c977b 0x174c5844bbf8a5e 0x2f0e42f88531783)))))) (q (q (q (q (q (w 0xd12170c68905c1 0xc821dec3bd0066 0x175c2f446898606 0x27de29e89f6978b) (w 0x2172566c10f1599 0x17d25e3c4810b8e 0x10925e4c2470496 0x17e25e5c341067a)) (q (w 0x28d25e6c2470496 0x1c5c2a74bcf82da 0x19da5e8c52f0cda 0x13d2140c2810c3a) (w 0x19b43604bd38046 0x2f56115854e8d83 0x7aa5ebc53309dd 0x279a5ecc1950326))) (q (q (w 0x14025edc54906aa 0x9145a94bdd808a 0x33c0904bdf8496 0x10c5ee4be180c6) (w 0x2f8e27284ec97bb 0x13d25e9c1a917a5 0x17ca5f2c3af0766 0x17da5f3c5350a62)) (q (w 0x13b25f4c3010bb6 0xecc2764beb8b5e 0x2f5638d8bd497db 0x12a426983c70be5) (w 0x2f5e2978bd697df 0x2fc62a582290bcd 0x179a5f9c3010639 0xfac1c44bf594ae)))) (q (q (q (w 0x2fe62f184f497ef 0xe2a5f9c2d517e5 0x275c5f84bfb87f6 0x13042244bf18a96) (w 0x32405d842697fb 0x5400886e08177 0x191c08d4bff8016 0x300e33281ee9803)) (q (w 0x57c08d4c058242 0x2e9e4108ba6980f 0x13b2604c7230ae1 0x17d2605c52f0a66) (w 0xeb445b4c0d8bb6 0x1c742a64c0f8752 0x1ca42b8471d8d62 0x304e455811e9823))) (q (q (w 0x3056132826f12f9 0x15d460bc1db0a15 0x2c00886fa9833 0xe2a60dc869002a) (w 0x307626989c19382 0x307e19089ab03d9 0xc72610cacd0889 0x270c26a4c238d2e)) (q (w 0x30960e685009387 0x2512613c9010639 0x105c2124be997d2 0x18cc348831c9853) (w 0x190e32181209857 0xe2a616c649023d 0xe1a617c6450d56 0x29b40f54c3186a6))))) (q (q (q (q (w 0xafc0cf8a2e9867 0x47c06280f3056a 0xb4432486690242 0x2f1c2678a070dee) (w 0x23b403785d3095a 0x2f1e4c784ec945f 0xcc261ac35f0885 0x2ba61bc2d105fa)) (q (w 0x5b45174c398112 0x26864d08992945f 0xaea5cbcb971165 0x2bf40904c3b8622) (w 0x30f60798a9e95fb 0x187a61fc6430641 0x17602e8b9b17c2 0x68c16e854b0bd9))) (q (q (w 0x31062e98a0697c3 0x282418e4c43895a 0x12a424f86b09413 0x12a424f86b4988b) (w 0x2e7620b8b9c988f 0x13c218cc9ab0631 0x64c0cc8bd914da 0x312647085f497b3)) (q (w 0x133a332c665023d 0xa1c1114c4b8902 0xd7c2244287851a 0x22ac2694c4d81e6) (w 0xdd42234c4f8242 0x28be2dd8a2e98a3 0x279a4e0c9c10995 0xce2629c4810a7a)))) (q (q (q (w 0x4437c4c55852a 0x134262bc897002a 0x1792268c58d14b2 0x23d41914c598baa) (w 0x29ee3198a7a98b7 0x2dd262ec90b0855 0x12b44b04b7584ea 0x242c2134c5f860e)) (q (w 0x174c4c34c61899e 0x2d4c0f18586930f 0x1c3c631c73109de 0x1d643ad875d117a) (w 0x13942e984ad0be6 0x17ca632c53d0ac2 0x1a42633c4cf11f6 0xf6c1ae4c698e1e))) (q (q (w 0x31b624088b898d7 0x134a5fdc06b17f5 0x31be1f583830796 0xc82134c2690d11) (w 0x1524276468997be 0xd7c2204c71869a 0xf1c1e184fc98e7 0xcfc19e838298eb)) (q (w 0x12ae25584d298ef 0x179a63cc1d50575 0x10fc54c4c7b85b6 0x4f221fc05707be) (w 0x182c2e840c18182 0x5dc1fd84d298fb 0x15842e988e898ff 0x15842e9899c9903))))))))) (q (q (q (q (q (q (q (q (w 0x14f42e98982933b 0x17c411c829a9307 0xa1c50b4c838672 0xa1e59482e70e82) (w 0x2392642c75f0bf1 0x1aa44094c8788ee 0x42c09546a987fa 0x322e1b38b509913)) (q (w 0x12fc646c04f06f1 0x1b3a647c445088e 0xd9c4e246cf809a 0x324e46484349923) (w 0x1340964c958dd6 0x16a421a4c97857e 0x14f45e385ee9933 0x32542674c9b85b6))) (q (q (w 0x32760858444992b 0x4c2143c605050d 0x32860718c9f80ee 0xde2651c10b088d) (w 0x3296223844507be 0x329e2b1836309f9 0x238418384ad12a5 0x296426a4ca98dd6)) (q (w 0xd3c4924cab8b16 0x32a665484d4995b 0x32be095804b0261 0xf342b485db1289) (w 0x238421985f90bee 0x2b9c4534cb19192 0x32ce1f480b095cf 0x132a65ac8c91169)))) (q (q (q (w 0x38c36f4cb78dd6 0xb242854cb981b2 0x27c46424cbb8a12 0x287a642c8a70ac2) (w 0x140265ec8a711e6 0x233438885e90b4e 0x105445386d10daa 0x4a265fc3670902)) (q (w 0x2d32660c0e300ee 0xbf45bc4b4d84c2 0x1bac2d48c929987 0x1682649c4d3124e) (w 0x10e2662c53b07d2 0x1540ef4cc786ce 0x27964f284ce9993 0x109a665c5151975))) (q (q (w 0x159c2f94ccd81a2 0x3dc07e8624999f 0x334635a8391105e 0x159c1b083cf0d6d) (w 0x11821e7c8e11192 0x13f235bc5d10b72 0x335621c8cd3920a 0x16125dcc4e51771)) (q (w 0x15845588cd7926e 0x13941a7895a99b3 0x33760358b3a99b7 0x10a266fc6a50711) (w 0x63c56a4ce195fe 0x338e087844695ab 0x10aa672c6270851 0x13942774ce7869e))))) (q (q (q (q (w 0x127420d8c9499d3 0x11bc2134ceb88f6 0x3004342446f88d2 0xb6c3f04c01855a) (w 0x33be355838699db 0x46a678c60d09b9 0x6346784a839506 0x33d603d89a899e7)) (q (w 0x2f2a67bc51d06f1 0x157c6654bcb8902 0x33ce22e8cf299f3 0x290a67dc1711439) (w 0x136a521c33d067e 0x103c26f4cfd830a 0x25446c4cff8c06 0x340602d8386812b))) (q (q (w 0x1ce2681c2d114f1 0x341e3618d058ba6 0x34261a1833d05f1 0x253a685c2f50be1) (w 0x1014270494f895a 0x343e31887089a1b 0x344622283df088d 0x344e22e818d0255)) (q (w 0x345639c867d0559 0x4aa68bcab509d9 0x9d41904d1982fe 0x117430685d09a37) (w 0x347e16d8b089a3b 0x34863898a0f1471 0x1112691c16b0641 0x1134692c44100ae)))) (q (q (q (w 0x13b445f85849a4f 0xd0406884289a53 0x298c5dd4d2b867a 0x298e19e833f0706) (w 0x2bde1a1833f15ed 0x47a696c1810261 0x5dc50e4d2f80d6 0x34ce0b384ce9a63)) (q (w 0x138a69ac16b0639 0x1c0c5dd4d378302 0xb745064d398e9a 0x34ee24984d8941b) (w 0x34f613d83fd0b15 0x31da69fc5251085 0x31de27e8713141e 0xaaa6a0c2770b15))) (q (q (w 0x158463b4d4385b6 0x17e263bc343067e 0x2440594d4591fa 0x11026a4c40d1a8f) (w 0x12e42194d4b86f2 0x353e0ec82029a9b 0x4aa64bc107192d 0xfa426f4d518302)) (q (w 0x16dc4234d538936 0x355e15385b29aab 0x20a45e585b51095 0xcfc4d786c30b72) (w 0xde24d7c8470682 0x42c15e4bcb80b2 0x2b7c16483789ab3 0x42c222844707be)))))) (q (q (q (q (q (w 0x26bc416884708aa 0x26bc416810b057e 0x26be4708b76905b 0x356e19e83410851) (w 0x34245dd8d3f0fbd 0x3146a84bbb906a 0x34fe22e8d5b1a13 0xcfc0c08d010261)) (q (w 0x40c19d80e3067a 0x283c4b18d3f020e 0x16d422e8bbb0e0e 0x1fe46aa882d1062) (w 0x2eee2dc88290b76 0xb6c2e98d391611 0x347430488111086 0x16ec3fc8bbb0ba2))) (q (q (w 0x20d422e85b51096 0x211c41688311aaa 0x2eee0ec82be905b 0x19fa680c04f1945) (w 0x59c0974d3991c2 0x355632c81d29a7f 0xb3a09cc1390185 0x38c37342cf826e)) (q (w 0x9641ae4d5b81b2 0x24d6141893484b3 0x2d841b381e5070d 0xecc234839083cb) (w 0x12042e988d29abb 0x140412781d09abf 0x174c6334d6189fa 0x34c3124d638902)))) (q (q (q (w 0x120417b4d658196 0x4400a87249acf 0x315a6b4c79d0016 0xab262bc8970016) (w 0xb7c2f4474b8e96 0xfec0b884d29ad7 0x35be22f812a9adb 0x110e08584530885)) (q (w 0xbea6b8c5170ff5 0x350a17dc2110436 0x32da6a1c193032e 0x105425284810e72) (w 0x116c3dc87b507f2 0x174c0cc819708aa 0x9e40f38a1c996f 0x1ec3b287a502e2))) (q (q (w 0x654081868b00ee 0x1294025805b0326 0x4ac098810b0f72 0x1f5c3e78cb702fe) (w 0x1834300860b0f7a 0xb6c4f58d428097 0x5cc18385bb0f52 0x16d43eb41e78f5a)) (q (w 0x79e062804b03ce 0x35421dac3b5010d 0x79c3de89eb88ba 0x16ec3d441e7818a) (w 0x350c4d7867c996f 0x42c3dc85b50fae 0x79c65b804b0f5a 0x105430d404b818a))))) (q (q (q (q (w 0x2d84482843883cf 0x76415d461b86ce 0x354620a8b64996f 0x1f3a615cc2b0235) (w 0x2f626b9c7c11172 0x230a5ecc06f069e 0x270a461c06f06ce 0xc3c63c49c387f2)) (q (w 0x1a413a8c3e98f3 0x6541b38500987f 0x14f42774d758332 0x2ecc4c785e49aef) (w 0x2bba6bcc7c10a7a 0x16ec3e94b15962a 0x35f61a784f09af7 0x35f26bfc10f1291))) (q (q (w 0x2e3a6c0c1990326 0x40c3454d8384f2 0x25c46ba468b820e 0x248649084349aeb) (w 0x4826c2c183065d 0x34040974d8780d2 0x362e6c087b49b13 0x2e3a556caad09fd)) (q (w 0x148c6b94b8f8cc2 0x12040c985251ae7 0x363e24d8ab09b1b 0x17cc5588cf90f89) (w 0x174c25285f29b23 0x365624088de9b27 0x2eca6cbc3fb1389 0x2a626ccc7c10a7a)))) (q (q (q (w 0x4a26cdc50b07c2 0x1f4a6cec10700ea 0x14f43e74d9f8b72 0x148c29287c11766) (w 0x35ec6a187a89767 0x368e2af8d929b43 0x2a8a6d2cd9b0ff5 0x367c3da4aa382da)) (q (w 0x12946c88d789b3f 0x367c24087590ba6 0x1f046838a1e9b23 0x10540cc81970b6e) (w 0x3602683cd9f0902 0x1f043e28b6112e6 0x369e0ca851f0a32 0x1ea40c98197155d))) (q (q (w 0xa3c1024aaf9af6 0x5c43e2876503b2 0x36342538c95197e 0x1ec098845d0f7a) (w 0x10540ca80f30d16 0x367c0bf8aaf018a 0x129465f468b8fa6 0x2eec68987c50f7a)) (q (w 0x65455780c50d16 0x1f02345cd9f0fa6 0x148c3e78cbf9582 0x12043de8d1d1b4e) (w 0x367c3e981930d16 0x347437f8bb28d17 0x12042f087bd0e72 0x35ca2f0c199032e))))))) (q (q (q (q (q (q (w 0x1ef26b9c1931b4e 0x1f4c68e8d079a0e 0x1a2c2f08d731b1b 0x17863e98d9f082a) (w 0x147437f8d750f89 0x16cc6c8468b9766 0x10540cc81970ba6 0x1f4c6c68da70f9e)) (q (w 0x16cc5c74bb39b3e 0x183457c85d304c6 0x65c0bf8bb30f7a 0x10540cc87c90322) (w 0x17843d287d31b3e 0x1e944d287c08323 0x369c34585b70f9e 0xb6c0cb81950ba2))) (q (q (w 0x341a2f0cd7b0f52 0x1f4c6cf85e108ba 0x2c222f0c1910f5a 0x1f3c2e987390e8e) (w 0x1a2e0cc81970c12 0x1ef4240804b155d 0x1ea416d84150d16 0x1f4c0c887ad1af6)) (q (w 0x1f020c8c5e11b3e 0x6463e981910b6e 0x35ec3d4867d1521 0x10540cc81971a0a) (w 0x6466cf81910f06 0x156a2f0c2d112d9 0x132a11fc3bf047e 0x16d43e943bf894a)))) (q (q (q (w 0x1e0a0c8c1910fae 0x65c54882af0096 0x12e6bd87a90326 0xcaa2adc5b90f69) (w 0xf64271432b818a 0x1f261d5848a8d17 0x2fbc1e185a91359 0xecc1d5858c934b)) (q (w 0x36046878da0955f 0x16dc3e085b90f6a 0x24925c7c5b50fae 0xce42d2816707d2) (w 0xac427982d10a76 0x1b3436486310e0a 0x12041a780d119ce 0x1f5c3e087bd0f06))) (q (q (w 0x1ed42db845108aa 0x14942dc85d10b6a 0x6640c981970522 0x6443dc8d7b0f52) (w 0x6665c787ad0c16 0x11543e08bd90f05 0x6443dc85d10b6e 0x1e945c787ad0c16)) (q (w 0x2a443d444f38332 0x11545774a919af6 0x1c243188a910f06 0x147c28c87c11b02) (w 0x6640c887b909e6 0x174c6bc41918ab6 0x13ce24086208333 0x16dc3e085b91b15))))) (q (q (q (q (w 0x1ed22adc6830e0a 0x12e2ad85b90096 0x156c2dc8a910f69 0x16d46a187d68f73) (w 0x1f3c2db8cbe9767 0x16d43eb81930322 0x2bb25ecc5b90f6a 0x2f64168833904c6)) (q (w 0x65428e87c502fe 0x1f3c02585b70f82 0x1eb42da87d70322 0x62419c47c1971e) (w 0x360c16882630eca 0x1f043d282ab03d2 0x1f5c6cc87090cd2 0x65c0ca85b50b6e))) (q (q (w 0x1ea40c887cf0326 0x1eb4025855b1af6 0x2a443c1404b971e 0x156c2dc87b50096) (w 0x64e18782b88097 0x1ef42db84810331 0x1e0c2da8d1d0fae 0x1ed40c887cf0f72)) (q (w 0x1eb2025c04b0b72 0x1ea42ad804b1766 0x1ec098404b9af6 0x6561ed825c8323) (w 0x269a0cbc59d0b4a 0x103c270419980b6 0x170c1de41e98316 0xe5212ec151085a)))) (q (q (q (w 0x244455843bd9a02 0x12e02587d287b7 0x139a2adc82d0f19 0xd0c35044e78686) (w 0x1b6e1a186da8d43 0x35723b2cd2b0ab5 0x12145ed47838a5e 0x1e960068ca48f1b)) (q (w 0x2e52134c16f04d1 0x5cc62f47a98a5e 0x1ed63038ad48f5b 0x2fc23dcc175187d) (w 0x12d41e747bd844e 0x1f062528c92879f 0x32123e2c485181d 0xfb41e747cf894a))) (q (q (w 0x11e423f8390879f 0x1f5e27282f88fa7 0x10a2416c06f1391 0x8fc0a849a79aae) (w 0x6b4157423f8be2 0xd3c55e84249393 0x255c1594a91882a 0x2e3e3628b6095ab)) (q (w 0x1aac38281e509e1 0x287c36186c912e2 0x1f4a5cac4e5082a 0x12c50f84291aca) (w 0x107407b84369767 0x13c25edc36717b3 0x22d25f7c2af1a1e 0x303e08d8bf191b6)))))) (q (q (q (q (q (w 0x139461fc36709f9 0x2ffe4418bfe98bf 0x138a642c0f70869 0x2b3c3764c93830e) (w 0x10da652c53d1406 0x14fc2764cbf86ce 0x1092682c5ad069a 0x23344848485147e)) (q (w 0x186431e80d49a0f 0x3a464f40d58096 0x11640c68130993f 0x275e4eb8b089a57) (w 0x13c4276822f0a9d 0x5400b4d438b5a 0x5e3bd80110016 0x22d2345c68b09b9))) (q (q (w 0x357624084cb11f2 0x109c21583511395 0x35ce02585e30a86 0x35d6204849309bd) (w 0x1b4a667c5a9199d 0x8ac3d44d79917a 0x2ac26bdc5850b16 0x15044a24d8191fa)) (q (w 0x12c27884ef0762 0x176425785f28763 0x3ec25884349b07 0x1d4c34b831a9b17) (w 0x231e14e88c69b1b 0x364620584050015 0x366626983ab099d 0x2b8a54dc04b1535)))) (q (q (q (w 0x12c3ab4ae38096 0x1a0602586808eaf 0xa30cc04b0c31 0x12c4e540038096) (w 0x189602586249397 0x188a30fc04b0c3d 0x12c4be46238096 0x19d6025867492fb)) (q (w 0x1872337c04b0cdd 0x12c335461d8096 0x83e025820e8cd7 0x2fa2417c04b105d) (w 0x12c4a24be98096 0x30560258c14928b 0x172140c04b0501 0x12c658405d8096))) (q (q (w 0x33460258cd09963 0x35923a5c04b0e95 0xfa42d2404b8096 0x367e1f589449acb) (w 0x21b269ac3071a69 0x1e4a6d0c7a1089e 0x36866d0844d08b6 0x369e28e852310fd)) (q (w 0x36a64a2834d09d9 0x36ae42784550f21 0x36b63cf845b10b5 0x36be06c80e31091) (w 0x27ea6d8c0f30869 0xc1c256897702e6 0x1f2433886e49b67 0x58401f81629b6b))))) (q (q (q (q (w 0x32c0258135007f 0x19b432686e30f92 0x134c6cc83c70722 0x1a343278531099e) (w 0x211c3e4c6951226 0x22cc2fc8173063a 0x12b42fb85db170a 0x25f26dbcdb3060e)) (q (w 0xdac2804db98c46 0x15c430f87229b77 0x229c4d683cd06d2 0x36f62da87a28e47) (w 0x36aa6dfc1010869 0x16e44144dab9b42 0x1a3c3e489090eca 0x176c6d98db7063a))) (q (q (w 0x5cc4598b850bee 0x1d9625683070bf2 0x142a3e4c10b1775 0x1f926d9c1d90a2e) (w 0x1e026dbc863034e 0x12c1c84dc187f6 0x13c41bd85009b87 0x1c3c3ac88bd09ca)) (q (w 0x308c3b04dc58eb6 0x5cc18387651847 0x13942b08aac8ecb 0x372603e812e9b8f) (w 0x372e337865903a1 0x162a6e6c3f91301 0x12945cf4dcf87f2 0x127423c8c609ba3)))) (q (q (q (w 0x212403a812e9ba7 0x1cca6eaccf50f62 0x21dc00a800b0022 0x376631283909baf) (w 0xfac6edc3610705 0x377e0c183349bbb 0x1f5a6f0c1a7055d 0x339c1a786c90e0a)) (q (w 0x81401582009bc7 0x19b437184869bcb 0x288404580aa890f 0x12c36d466d80ee) (w 0x303a371c36706d2 0x3526f3c16b01f6 0x92c2b840d5816e 0x37ae1a58dd89bd3))) (q (q (w 0x31b24d9c4811365 0x273c3ad4c6d834e 0x12e407d84349bdb 0x37c636188c91bdf) (w 0xd3c6f9c5b71105 0x35a40688df10852 0xe8c1cf839908ba 0x173465d4df5882a)) (q (w 0x37d44344df78a72 0x37d66fb887708a2 0x37d46fbc5b910b1 0xe926fac5bb1012) (w 0x4bc07180d900ae 0x1bc288879d0262 0x27cc0f781c700b6 0x69c4ff87090cd2)))))))) (q (q (q (q (q (q (q (w 0x225c3f7853d069e 0x146428e889f10b2 0x17442da85b917fe 0x16ec4048df50b6e) (w 0xe7c1cc853904c6 0x37d619483270746 0x227a6fcc5af05f1 0x14dc23b84810be2)) (q (w 0x1dec14a88969bf7 0x37fe27b88829bfb 0x7ba700c539107d 0x37d444d4e03834e) (w 0x142c02c85089beb 0x79c42c4e058a72 0x6f45ff819f0b8e 0xad41cf83990746))) (q (q (w 0x42c60d41bd81d2 0x3a409480f3037a 0xe8c1cf83991662 0x2cc608582be837b) (w 0x1c02703c4551135 0x67c0e081e703f6 0x21645ff80e5056a 0x381c43485c70b8a)) (q (w 0xe8c1cf8399042e 0xc9c6fa888d037a 0x7ec0e04701864a 0x85c07282b50262) (w 0x1c046fa888d037a 0x6f62e28327064a 0x70609780bd0261 0x7ee08181070749)))) (q (q (q (w 0xafc02681fd03bd 0x226c2e881fb025e 0x37d41948327043a 0x2ffc0d381e683f7) (w 0xe642dc85b710b2 0x3cc44d83a3073e 0x33d43f741fd9642 0x2234085886903fa)) (q (w 0x2c840de88091bea 0x1f3a0dec32703f6 0x21646eb8869082a 0xe6422d845d08aa) (w 0x7ee17e83a3073e 0x104a0fec5611b9d 0xe7c1cc8539052a 0x11740fd88970a6e))) (q (q (w 0x6f46fa888d0652 0xfec54843279136 0x21a40368bff1bf6 0x115428f88591bae) (w 0x1fbc44d845b08ba 0x225c14a8291002e 0xca41d1839f0732 0xc9e19381bd064a)) (q (w 0x6f419381fb1135 0x235a0decdf5111a 0xca647083278ba6 0x98c209c5611305) (w 0x1c066fa888d05fa 0x22f43eb834f1bed 0x20240d381ef0cc2 0x2a463f780690b76))))) (q (q (q (q (w 0x17d445984b315c5 0xa4454880169bf7 0x98c3808897052a 0xe7c1d181bd1ad2) (w 0x227c6fa888d0732 0x226c6f9889b0b6a 0x1c06068811c837b 0xaea548c4ad0995)) (q (w 0x352a6fac1ed038e 0x30d42814d279a4e 0x381e2a28944986b 0x267e281899f1465) (w 0xaf2704c10b025d 0x874664c2bb1992 0x2e52705c4f9037a 0x16d444d4e0d869e))) (q (q (w 0x11a44a24e0f913e 0x1794277822d058a 0x31c45848ca7049a 0x14b42728aed0a7a) (w 0x16dc5ff85d3107a 0x23344b888e10bea 0x162c396872b117a 0xe7c1cc83fd12fe)) (q (w 0x226c2e985610746 0xe7c147801704c6 0x225c70783990746 0xaca00bce0b0522) (w 0x63c2714025804a 0xfa41fc88770c1a 0x1cdc2f2858d08ee 0x98c3308669119a)))) (q (q (q (w 0x87410b851d0536 0x146444b853d0ba6 0x5c446851517fe 0x37d41cf83990746) (w 0x6f413185b5113e 0x223428e87ef00de 0x63c43b4e0b802e 0x163416883f90666)) (q (w 0x98c2e9853d1612 0x1cdc33088cd037a 0x98c6fa86cb0cd2 0x14545ff8897037a) (w 0xa6c1cf83990746 0x1bc28c821d042e 0x5c446851d0fde 0x17420c7ce0b0b9e))) (q (q (w 0x21dc3068df588a2 0x14247028cbb1532 0x22341cf8539031e 0xfec6fe418f802e) (w 0xd7c5474dfd87f2 0x71c5194a8f8582 0x35a40c7889a9c0b 0x63e1cc839f0746)) (q (w 0x375a705c53d0b0d 0x2022707cd1d1976 0xb44708c5bb0fc2 0x18342da8333113e) (w 0x4c401683449c27 0x216422d80e7085a 0x174c46884770902 0xe641d18bff0a7a)))))) (q (q (q (q (q (w 0x375c6fe84ad073e 0x16d40c4889f1c26 0x225c14d8bff0fde 0x383c28c85150a3a) (w 0x6f410e8539042e 0xe641cf83a3031e 0x5e44d8017111a 0xe920c7c06d1c05)) (q (w 0x38c09441bd81c6 0x15602a8af29bfb 0x21dc304840f0b35 0x2bce29b85391976) (w 0x14dc1a4834f1bfd 0x384e34b89bc9bff 0xa5c14c8af31135 0x2bce00b821d042e))) (q (q (w 0xa6457985191135 0x2bce10e8017042e 0x2a6270ac1731041 0xc1c6914e1788a2) (w 0x380428e889a9a47 0xc1c4104af395e6 0x8b411884ee9c33 0x386e5bf870c845b)) (q (w 0x387616982d90ce9 0x30ee110821d1875 0x30ea48cc9190635 0xa7c3404c3b802e) (w 0x120451e4e1f853a 0x388e30f8c469c43 0x38960bc806f183d 0x2b9a713c34f0fad)))) (q (q (q (w 0x12043654ae786ce 0x38a60bc83208d97 0x38ae2ea847d0bc9 0x2302716c0fb1169) (w 0x2d72717c16b01f6 0x28bc037880901a2 0x38c6441834f02f2 0x287a719c5bb1011)) (q (w 0x7d40ef4e35882a 0x16467141f5809a 0x23244b88ae69c6f 0x38e62d3867e95cf) (w 0x226a71dc5651289 0x172c44d4e3d8b76 0x4c40e081bc9c7f 0x87457981f51c7e))) (q (q (w 0x6f60b38c3b03ae 0x88408583110579 0xc7a0fac21d002e 0x98c2da889f05b6) (w 0x38f440480171042 0x7d443481bd1136 0x7d61548322837b 0x10541b38dff13b5)) (q (w 0x21dc42c88690d96 0x174422e845b08aa 0x226c579888d037a 0x6f661d81f103ee) (w 0x22346ff8e1b16c1 0x7c40fb81c715e6 0xb6c2db88831876 0x5c41085b5113e))))) (q (q (q (q (w 0x226c2dc885901a2 0x6f43ce8e3d1012 0x1b2c51e889e83e3 0x114442c88770b6a) (w 0x17440f888690b72 0x1e7461d81f71136 0x202400b8821037a 0x16dc44d41f19c7a)) (q (w 0x182457688968443 0x227c42c8e2110ee 0x88444185b50b72 0x20240de879d03e2) (w 0x5c41082631c7a 0x30ec0e38af3111a 0x29b44f941bd9136 0x98c28f88831c4e))) (q (q (w 0x30ec0e38af3111a 0x85c14c87ef1136 0x7c600b81bd043a 0x5e43658dff1249) (w 0x166c1f4840f10ee 0x226c41085370a72 0x6fc00b8299052e 0x8740ef80050542)) (q (w 0x85c0de8af31876 0x227a110c0d103e2 0x18242fe88771c42 0xa6444d88210442) (w 0x87400b8217037a 0x18243b288768443 0xa642da889f05b6 0x226c10e81bd042e)))) (q (q (q (w 0x2e524edc0171042 0x21a444186cb1bfe 0x103c22a85b710ee 0x1e744ed859b0ba2) (w 0xa840df81f10442 0x1fbc44685370a72 0x5c10b8299052e 0x8740de81df000a)) (q (w 0x38cc44d8af31876 0x5e44d8df71136 0x10541b386ad066d 0x216443481fb0d96) (w 0x116c22a888d10ee 0xe7c1cc8e0f1a3a 0x5c2ce88970746 0x6f62e885370a72))) (q (q (w 0x25120dfcdf10851 0xfdc63a8327049a 0x105c16f82d709fe 0x1584640897111c2) (w 0x293c526862109ca 0x14b465d86cb111a 0x16dc441853d107a 0x14dc00b859d112e)) (q (w 0x16d444f85390ba6 0x20240de879d01a2 0x7c62dc88590b76 0x21a41a78415037d) (w 0x3440f8887708a2 0x20242e881bd0f3a 0x21642db88830b76 0xd3c64d41bd8b72))))))) (q (q (q (q (q (q (w 0x105467041bf8d96 0x1e7443480d1069e 0x6fc43b845d08a2 0x1fbc700888d09ca) (w 0x6f441082db0fc2 0x21642dd88090ba2 0x16dc441853d0b72 0x14e400b859d112e)) (q (w 0x6f62da889f0a6e 0x6fe24083f911d1 0x16e444188590a7a 0x180444f85d30b6e) (w 0x21dc65d888d0ac2 0x182c44b85390c1a 0x9cc4a241f1837a 0xb6c3b241fb860a))) (q (q (w 0x20842da889f042f 0x8862dd880903e2 0x24cc19381c716b1 0x1d1c4708e01111a) (w 0x202416d85d31612 0x225c0f888210b76 0x227c11088770c12 0x1fba14bc1bd0b6a)) (q (w 0x182444b82970fc2 0x16ec40482db037a 0x16d444f822110ee 0x6f66f981f11042) (w 0x7c66b086230cb5 0x3202110c47b15c5 0x13fa14bc53d07f2 0x22f43878ce903c6)))) (q (q (q (w 0x25c43818c6283c7 0x13943a3874d0e9e 0xe6617e83268533 0x14643f78c6d112d) (w 0x1e72296c1bd0a3a 0x378c43480d115de 0x14941a787ef172a 0x166e44681bd112e)) (q (w 0x1b2c296888d052e 0x16e42e6880910b2 0x16d444f81bd0b76 0xce41688ac08a5b) (w 0x1fbc44b81a7030e 0x6f400b851d0a32 0x16e442c85b5113e 0x202429688770c1a))) (q (q (w 0x328c43446ad8b76 0x2eac1af83670f3a 0x1c1c0368a0f070a 0xfa420787d70ef6) (w 0x14942d0834f0fde 0x5c29b8539112e 0xd9c5d24385837a 0x1bfc47083988ef7)) (q (w 0x139429e834f09da 0xe6400b8ac48733 0x2024356888d070a 0x16e442c85bb0b9a) (w 0x6f429688770c1a 0x358a1ccc5b5113e 0xe646f9452d895a 0x229c2d68c3e8733))))) (q (q (q (q (w 0x364c3ad89b70e1e 0x130469346ad894a 0x36021cfc3a3073e 0xefa1d1c4ad02da) (w 0xc5446b483d87f2 0x1cac3ae8b090b0e 0x1c344b88711119a 0xc562e985610a7a)) (q (w 0x345a474c0d116fd 0xc1c42c8327069e 0x16d444f853d0b72 0x149444b83991042) (w 0x2234291888309ca 0x17e2499c1bd0a3a 0x24cc3f749db860e 0x22f47138e328fdf))) (q (q (w 0x21641a783830d4e 0x1fbc43483670b72 0x147c4418519111a 0x14e42d083e9037a) (w 0x5e00b8537112e 0x16ec22a859b1011 0x14643658e310f3a 0x21641cc88210fde)) (q (w 0x147c44180170b72 0x202229bc1bd112e 0x21dc22885bb070a 0x5c2dc88590a6e) (w 0x147c4418519111a 0x38ca00bc1bd112e 0xe161cc882105b6 0x227c1b389f51bed)))) (q (q (q (w 0x5c30488770bfa 0x208444b8519111a 0x4aa29bc1bd0732 0x173c1cf453981ce) (w 0x5c0de85190c12 0xe7e29b8869112e 0xb6c3768b7b1011 0x120450384cf05a2)) (q (w 0x21dc1cc8e148a6f 0x166e44b80170c12 0xe7c42c834f0a6d 0x174c28f88831042) (w 0x21dc25685fd113e 0x6f444b80170c12 0x386200bc59b0732 0x9dc1fc894f0732))) (q (q (w 0xe6441080170fde 0x150429f8944873f 0x20840b9839e8a6f 0x1e3c719439f8732) (w 0x33222cdc5b5113e 0x8742b0896105fa 0xe64410801704ee 0x87644687ef03c2)) (q (w 0xe64410859b002d 0x261a2cdc8830fde 0x16dc2cd46cb860e 0xe661cc882102d6) (w 0x17942cdca23143d 0x20264dd8ab08f1f 0x1fbc00b83851c21 0xe162da889f1106)))))) (q (q (q (q (q (w 0x1d6c2d6870f187d 0xd9c2b08ab11012 0x2234410c4b90fdf 0x34041d248598ba6) (w 0x42c3d2812f1642 0x6f428a821d02ce 0xe643ce845d070a 0x327210ec39f10ee)) (q (w 0x1e7422e821d0936 0x8761cf88770732 0x21a21ccc071025d 0x16d444f821d10b2) (w 0x6f41c28515002e 0x6f60d382aa802f 0x87619189ab03dd 0xc6a1c2ca151405))) (q (q (w 0xde21cfc32712be 0xc1c1cf43a580a6 0x13940d38d768f3b 0x21a61a7842890b3) (w 0x17ca43bc1c716a5 0xa74155488395c6 0x12a42b585f2911b 0x3441a78b7e912f)) (q (w 0x24ce3de8db8913f 0x253e1a7847d1851 0xd9c20d84af0865 0x1c5e30e87169357) (w 0x7ba4ddc6231829 0x100250ac1a304de 0xebc26a44018d82 0x19e2360c3f30716)))) (q (q (q (w 0x9fc032805f0006 0xf142b3858a949f 0x29b61fc84ca878b 0x2b162ea84690bc9) (w 0x2bb607b80fd0c49 0x2bce2eb82d70bcd 0x15a43374b95928a 0x318e2e98ab09877)) (q (w 0x161264dcbbb06f1 0x226a664c58b0456 0x1b942444017802e 0x226e1d786718ce2) (w 0x25f268bc47f09a9 0x235a693c3050602 0x341a6bbc56115f6 0xb42164de3882a))) (q (q (w 0x181c24a8d0a9be3 0x37ce5c48bd09a17 0x2ac46fbc5a709fd 0x11ec4a24dff8ac2) (w 0x37f603d8dfc9c03 0x383e126825109fd 0x1632708c3510855 0x5fc29c4e158462)) (q (w 0x241e1a789068a73 0x34c30f4e19943e 0x18941b784369c37 0x2fb4212436f95da) (w 0xf3448d4bed86aa 0x1222718c4b50866 0x253c1c84e33871e 0x152c2f34e3d8c4a))))) (q (q (q (q (w 0xd561aa84249c7f 0x74a720c5d90e71 0x390e0f581ef048a 0x7aa722c06903dd) (w 0x175c2f34e47808e 0x39262b08d7a8baf 0xaca725c5851129 0x38fa726c2d90356)) (q (w 0xbbc0184e3f85ba 0x24244344e4f81ca 0x394e16a85d69ca3 0x39561a883611bb1) (w 0x393a72bcd550cdd 0x5fc1974e4f82fe 0x37fc5ab89529cb3 0x396e0ee850c96af))) (q (q (w 0xc34187819d0445 0x397600b82bd057e 0x6e00d802103dd 0x161272fc6571c85) (w 0xaca730c3c3079a 0x2eba731c1a105b2 0x17641c84baf8bb6 0x17e42fb83cd1ccb)) (q (w 0x39543718e409ccf 0x32c20a834f0696 0x39062ad80d48dc7 0x17da734c15509a5) (w 0x1622735c5db058a 0x162613381ed049e 0x39b613882670cdd 0x39be242847d0d69)))) (q (q (q (w 0x19ba446c2d71119 0x38ca17fc2ff0606 0x19740e94e33871a 0x39c61b083670722) (w 0x3952739c5ab0bc9 0x391a73ac34b06d2 0x391e0808437007a 0xf142348aaf0ce1)) (q (w 0x2abe0ce82ba878b 0x39de1b48061070d 0x88a73cc1070de9 0x5c1754223802e) (w 0xba600b82e885d7 0x271a171c01705c5 0x5c2ae49c7802e 0x2be600b8af88abb))) (q (q (w 0x2d0a572c01715c9 0x5c5944b43802e 0x1d0600b87409653 0x2742005c0170015) (w 0x5c51049d1802e 0x4600b80109443 0xa1a00ac0170029 0x5c5024287802e)) (q (w 0x1ed600b87b4940b 0x364249ac0171269 0x5c3364d91802e 0x19b617182b4802f) (w 0x1cea5a1c60f1685 0x40406a4e7b8016 0x9dc2c640d58ab6 0xb8630e82e09cfb)))))))))) (q (q (q (q (q (w 0x32fa73fc0150de9 0x4473d48f391e6 0x1b7a740c0151cf7 0x24d2741c00b002a) (w 0x3a1619c8333061a 0xb9c3a08935142d 0x2f746b042e79d0a 0x17be16d85ee926b)) (q (w 0x39fa50bc5ab0555 0x25f26b0c00b0022 0x200273fc2d305b2 0x17a2743c79501a2) (w 0x154c27b4a17942e 0x154e1b4843689ef 0x202a744c4e509e1 0x1e5a745c79f01a2))) (q (q (w 0x3a3e4018e8d81a2 0x13d2748c07d0261 0x290415f4e938a7a 0x35c44154a41833a) (w 0x38c3994e9586be 0xc0c4a24e9781b2 0x154e08085529d33 0x3a6e15a81b11cb9)) (q (w 0x10a274ec18705cd 0x175435d49df93be 0xb640d582aa8d77 0x3a862058d609d3f) (w 0x88a741c0111d05 0x15942c54ea3861a 0x2bb41e183909d4b 0x33c2698b891b32)))) (q (q (q (w 0x45619f84a5022a 0x10cc19e80ff1ce9 0x3a763038e9c9d4f 0x4ba751c30f1d45) (w 0x37aa754c07508be 0x33c3124deb86a2 0x15a42fa4eab8192 0x3abe5dd87989d5b)) (q (w 0x3ac66b8857b1b65 0x349c2fa85810635 0x174c16d85e70e7a 0x180c20184de9d67) (w 0x3ade3078a049d6b 0x161a75ccbc90635 0x187c7374ebb8ad2 0x10a421280cb01a6))) (q (q (w 0xd9c57484329d7b 0x1b6e36d85b295d3 0x1ad275fc0d90de9 0x1d046414ec18cb2) (w 0x2be414189c68e83 0x3a160bf8c839d0a 0x3b0e3d585bb0fa9 0x3b1665f890516c1)) (q (w 0x14746cdcd9b0a19 0x3b262bd850a9d8f 0x60422e8cf51075 0x3b3652c858a9d97) (w 0x8445e8e891121 0x3543ac8bbb06ae 0x2d9433f80f301f6 0x174c2e28887082a))))) (q (q (w 0x229206ac5c1114a 0x3b3e07985c116ca 0x40c768c5b50de9 0x16ec06a4ed3820e) (w 0x3b5620a8b6681ab 0x3a541b08e3d1005 0x26dc45a843301fa 0x1d643ad89091bc6)) (q (w 0x32406789231166 0x174c76a89eb0f12 0x1fe425c80c5082a 0x203449d80d5101a) (w 0x20ac4fa4e3d81aa 0x20ac28e87fa9057 0x415c9f506be 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,3914965619491405717356738423931013),(13,1333091880732368901),(18,11363505130768278126597),(24,68916889132202542184530068),(31,10551960982613844508679),(37,15089819494550180372486),(42,972869339471618183),(46,119996218156275477900427289),(74,66498963782546636447826053),(93,12544200348019135275027),(96,119859250946199),(106,54710128728918785171816469),(138,7139670653093377731816296682807317),(156,120406590783635),(199,10920927384338698674193),(200,7969754636150751002757),(201,106114617491606),(202,131407076270254),(203,77380144848956866029813934),(204,972861642218053641),(215,10773348923201055662084),(222,11363649245956354228265),(223,37783433377478385121108053),(224,972865490711109768),(225,1026919682362613892),(226,1026919682631049348),(232,1324083581899038726),(233,1324114368627269638),(239,1035923583082487942),(241,8539926918379562255679575762018345),(242,886464203846024866999950450725),(243,3800484190580992409622),(244,77380144799411771630887057),(248,7261357683376656222098046144528388),(250,96716463884617087231197205),(253,18777495598732707710884520403459850289),(254,1657386792192319536),(263,1806001728584532012),(267,68725986828341),(270,19647258394221893753503752),(272,2535576054278599099717986134999084),(273,102266259734690),(278,1603336999258267693),(285,13825794191),(287,633901773527669423098173849748),(300,131957436039345),(302,8117540287062320873620),(308,175926222905361),(320,277330607695589446404865884176),(323,1139543209829220512),(331,4612194981816908390492),(332,115154353777909426801123369),(356,1121523314164293729),(357,9298023808193998979227),(358,14020088513050473963612),(359,104466222637203),(368,32038895677780574549164076),(369,869298644079460514),(371,9445872482559229968544),(372,103915996954786),(373,139100905914530),(379,15385147558010427047996),(380,13134536697924198768681),(381,1135012671898681519),(383,1783483730917580844),(394,13245325257006199382081),(396,10957658747848140128288),(399,4612077867333123964960),(403,1720443784716410942),(404,1860055373164896318),(405,990910679572062229),(413,80273342496835),(418,125358017388676),(419,896305396087570564),(426,12544240884268099321933),(428,11953940565911115702276),(430,131957436039342),(439,8296352310013454361379438493581316),(440,12027736550504854511622),(443,1661854653530554376),(444,126457663250566),(450,34155733486812333420478472),(456,15053020595190753755202),(458,923326993851793540),(460,7969714099905612619911),(461,932334193106534532),(463,37783101291024319976538160),(464,986377388634980484),(465,4501514517374382506009),(466,126457663250575),(472,484580867991042345405566264820243863289892),(474,1207024626471903236),(478,534855084297983302557550846084),(479,1585320401323090000),(482,7464233777429623036575461338005552),(487,227056735150159),(490,128452427041132916653998094),(493,1616859344019447902),(512,2271892347914856037619194541916176),(521,4612194981816908103728),(543,14966907031),(545,1013431976379072665),(567,1531276106215890964),(568,126941712488478997090025498),(579,262472305979671137239970709570),(597,1585320400517718048),(616,279807093454717276362448961568),(627,222108194734179),(633,4612122914324513988628),(635,9335137996365947764900),(642,1049465721267609750),(643,19647258394216945212899348),(662,563010433071095840),(667,2292182188181463838263381710028846),(668,972894630453649558),(678,13429734148748914294828),(679,13429788193594314162220),(680,13429788191944442740780),(681,188022327492615),(682,1153060609002676412),(685,548888),(686,633901471333153050184327495884),(696,13503521126143398363182),(700,136897519493157),(701,131957435981998),(708,911213333594141958286417928200),(717,1715926989540073554),(729,1878068121400131634),(747,1711436585125773371),(752,1153060607592603709),(757,1711436585126035516),(758,309521886043794948980335935524),(759,14020088505352482988085),(767,1157564209166024768),(780,1751936540138848260),(781,3800484194429417340950),(782,1751958533056086060),(783,1787965337157812228),(784,4612100396326377136148),(785,1823994134176776196),(786,1842008532686258180),(787,1603340847750471748),(788,15385147558008749203476),(789,7674638263316085088398),(790,3481897),(791,1711436584052031539),(792,3547445),(793,3449113),(795,3481873),(796,3514641),(797,3547409),(801,1445673074249859080),(803,3514649),(804,3547417),(806,3350811),(807,3383583),(808,3547423),(809,3252517),(812,3252519),(814,3350823),(817,29319919505397767626555414),(818,1337586683192983560),(820,3547433),(821,1769972931565568044),(822,7121258459652959781012),(823,1783483730447679532),(824,307041169819187842248950251586),(825,1544788004811014224),(826,1842030525603495980),(831,210014908899393),(832,2150190453584585897409895756611588),(835,14056905428455328612372),(836,886461785994385625646570528800),(837,9445746396616225054880),(843,3547457),(844,3252549),(845,3252551),(846,3318085),(848,218259904036963),(852,37783101282018770190213128),(853,3481929),(854,563010433473847383),(856,14942340130748496445506),(857,1603340847750209572),(858,14610298737421724516418),(859,9445854489604888641688),(860,124826092304153396034289690),(861,126035128804232467466305562),(862,129661795582611912733114394),(863,3318109),(864,12987985061900783452168),(866,2941269),(867,15790975944126590918748),(869,4612194981814492069920),(871,127558852092039),(873,107605761626495690282967060),(875,37782695435645196773670965),(877,126045569787484474801012786),(878,80273342496875),(879,756685010740740136),(880,1026900988382969956),(881,562164084189114598562163914559529102254086),(883,954843394345042004),(884,864771401797632064),(889,136901277941812),(890,1134987379439861884),(892,1080944183911415920),(893,963850593599782998),(894,1035908187637710950),(896,10330559516384411435016),(897,3449189),(898,3481957),(901,31133566489239492101455880),(903,3449191),(904,3481959),(907,1643872141999194156),(908,210562315862086),(910,2271899778577775274351287710793772),(913,465524889391372461626040760841045643771908),(914,684627416702812184),(920,3481969),(921,1008886589873487968),(924,1860053722890649650),(925,810728206269186100),(926,14020088513050473570349),(927,9445746381769931915410),(928,42540427909024748703827352296633925776),(929,864775251229179968),(930,15385039458423552778281),(932,1715933587817988144),(933,51177427936563469212387987540404125700),(938,3137845),(939,51177427936563469212387987541813526534),(946,53330676514869),(947,1026915284316102793),(951,136354073264332),(957,1612350795918647383),(961,15053034108739421585474),(966,1878069770868924493),(967,37783433354955438108090450),(974,4612194981814492168240),(978,1035946675980648595),(980,307042076661112988414421516332),(982,60479649620016),(984,136349710737540),(986,1139534413736198289),(988,2398355975300804935697),(990,14021128846212858257453),(992,3579060207452061696022),(994,14021056788617746849869),(996,127008022798489),(998,107605761626495690752827428),(999,4169428084752130916414),(1001,123314344747336099095494722),(1003,13134545706772720951337),(1008,4612194980714644938793),(1015,549501283859152983),(1021,127558852591785),(1028,36876406926329292692013126),(1033,13577366650332836798481),(1040,67077793439831),(1045,5050765700805136674095337589710900),(1046,83572547723273),(1047,119998505593084561080893444),(1049,1080990366486618164),(1051,756688860172288040),(1053,810732055700734004),(1054,1585329197751697495),(1055,130857454854313),(1056,1337631218984419376),(1058,34156139337704901708029969),(1060,136349240836228),(1062,1391671665264181284),(1068,107599010140683813456879657),(1076,1531279404348096532),(1083,1612380483202375781),(1089,7748182557097831983063236356816940),(1094,1387177408666705956),(1099,1720442134777831503),(1101,307041169819187842248950194242),(1103,15385039467769401614361),(1107,1540287703718486098),(1108,2892073),(1109,2892057),(1110,29319919527889374464344072),(1111,12148121733),(1112,103366241099909),(1113,210015110283326),(1114,1540282755446382614),(1115,114860497212369227316109380),(1116,4612194980716792684580),(1117,210013029818430),(1118,3416421),(1119,3023205),(1120,28412966809682178847457288),(1121,463924093771915289),(1122,1540284404713701401),(1123,11363577188362718978073),(1124,3383639),(1125,2810185),(1126,3416445),(1127,1589839396126556220),(1128,37783433354953239219109968),(1129,37783433354953239219109920),(1130,37783433323428041827393568),(1131,1720442135448969278),(1132,8117549265121833009292),(1133,2810137),(1134,1540282755446104086),(1135,1531274456680013844),(1136,3383679),(1137,3137917),(1138,563000536795168828),(1139,3121521),(1140,15384967400829514850329),(1141,227056533880894),(1142,1482876),(1143,1157562001754161216),(1144,1612349146651205702),(1145,1535784103621312534),(1146,3121473),(1147,2271904730338006202848682145497134),(1148,2892119),(1149,3137889),(1150,1724931989905735712),(1151,1544781406935744532),(1152,176479804309566),(1153,3121461),(1154,2941271),(1155,1603336998386032676),(1156,3416405),(1157,2892117),(1158,29319919527919614859722784),(1159,194071185047614),(1160,3137895),(1161,3514721),(1162,1445708812874547232),(1163,1445708813008764960),(1164,1391648023146627120),(1165,210015110414430),(1166,3449173),(1167,25692699239112873404039188),(1168,14094852763866106617878),(1169,1228863),(1170,29319845709414273399390228),(1171,67076719509569),(1172,210015110414398),(1173,1873533183140954144),(1174,29319919473864323226796064),(1175,2810177),(1176,562997786539589664),(1177,4237626170582651432904893260144566382616428548),(1178,108209708004949294739423255),(1179,3137905),(1180,136901278269492),(1181,16711122996),(1182,9445872508951536042172),(1183,16980574292),(1184,2072660),(1185,1080943079768596521),(1186,262470492037476332793191841836),(1187,2072628),(1188,11342626951),(1189,65289816367810443771281472),(1190,6973432271944817221673),(1191,1531292599561445461),(1192,84122639433780),(1193,1720437186975481918),(1194,3416373),(1195,2793781),(1196,2924885),(1197,30528992889958886600376340),(1198,104465350074518),(1199,3137857),(1200,4058707070319363227680),(1201,3514709),(1202,9297843613625530097688),(1203,6641553030194527731764),(1204,7822144650911939199040),(1205,7895931627206777421888),(1206,1153060607593250925),(1207,1013428673683046536),(1208,3383655),(1209,2941285),(1210,210013029883966),(1211,210013029646387),(1212,11806208974137992675345),(1213,1531270607113969684),(1214,1819512527466643500),(1215,4612194985664729186352),(1216,4169459608299785142320),(1217,4612194985665198800944),(1218,126045754128802428943106068),(1219,37783101291024319976439840),(1220,1335446),(1221,115464959982556156892053566),(1222,1153060605781213337),(1223,3121509),(1224,37783433282875301464145940),(1225,208915598639164),(1226,972861642219094161),(1227,1873559574641508400),(1228,209465354469438),(1229,1855518784765788192),(1230,4612194984565821653040),(1231,33249260383959851418828825),(1232,4612100385331395133472),(1233,2531625),(1234,945892588104166460805685567520),(1235,8458606640825314068308624958464037),(1236,972865490711019653),(1237,188023401308247),(1238,1540284404713799750),(1239,227057540456513),(1240,1387154318989631508),(1241,12987070831177568526401),(1242,1481701871268839432),(1243,3449175),(1244,3137879),(1245,2150098845719447346883892655210500),(1246,175928370536496),(1247,3449161),(1248,3579091739247529984008),(1249,4169401060404446363656),(1250,3579091732649788833800),(1251,106115557081250),(1252,11363649242107861958661),(1253,262468981064678267941168398340),(1254,3579082725450399875080),(1255,3449129),(1256,9445602263832338890897),(1257,1711498158918287420),(1258,37783433305410893599178784),(1259,940942028867029695485570416676),(1260,3579082729299831734292),(1261,210014103650369),(1262,2793801),(1263,3136315831685231443988),(1264,193520556703769),(1265,1026926273861558336),(1266,4501442454832206561312),(1267,15385071001765033975876),(1268,1724931989905834064),(1269,1121520012542263444),(1270,3121495),(1271,4501514520122959978537),(1272,3514711),(1273,10920927384338698674214),(1274,4612122915425703477313),(1275,1711436585461653596),(1276,1531278304836354068),(1277,19647332235247982129446932),(1278,210014908981310),(1279,13134568224770857803817),(1280,1585329197751713824),(1281,1585329197751697440),(1282,1153054008711332000),(1283,37783433305411993916112928),(1284,37783433354935644885319712),(1285,1261030437799796756),(1286,14020088513050473668653),(1287,3514697),(1288,2695465),(1289,10920927384338228887577),(1290,10920927390935567114248),(1291,114859316620739711664037924),(1292,1477224662940590105),(1293,118761685434463),(1294,12987016787982039646225),(1295,1531279404817883218),(1296,869296994543485073),(1297,3121493),(1298,114860497212360430753120276),(1299,11400650838089163833364),(1300,136903559774294),(1301,37783433282889047305846804),(1302,1531274456545517588),(1303,99512312209433),(1304,436899744141484052),(1305,1333091880732508185),(1306,193520556802080),(1307,136900472766504),(1308,1477219165248233497),(1309,1026919676791791668),(1310,4612100396326712680473),(1311,14020088513049064480837),(1312,14362632344),(1313,180327491051587),(1314,4169401061503958286368),(1315,3579082725450534387744),(1316,1531305793096949828),(1317,9482747956308877377588),(1318,37783433354950489835978772),(1319,18610530701354691351287750754771795977),(1320,1477242806694625288),(1321,12101573072442370629657),(1322,1585389670891225120),(1323,1603349094557589572),(1324,3023201),(1325,1589832798117167152),(1326,1477236208819634246),(1327,1261083214357930004),(1328,2531609),(1329,1135032458006888515),(1330,89464680070542517336350758),(1331,188023401275417),(1332,15384967400829044949012),(1333,508966136084504593),(1334,1585329197751713884),(1335,11363577184513824161817),(1336,2695449),(1337,1481701871268823048),(1338,250089580561107947760893739028),(1339,1481731012152557588),(1340,8117414157133011886213),(1341,1265547233580154912),(1342,4868332964281207526567476190085256),(1343,92368640614409),(1344,34155733387738089890455572),(1345,27808430103891370167156756),(1346,12544222866021097775172),(1347,1540284404713824326),(1348,29319845718424221567590425),(1349,516119),(1350,15975263202941212065817),(1351,12618469267207925514327),(1352,193520556802128),(1353,1612349146651058246),(1354,19647332181193240051105812),(1355,3579082729299630407712),(1356,117661570228358),(1357,7748182559818357853107012967604268),(1358,16020111946448387969286152),(1359,1445673074249875464),(1360,1261030437799796758),(1361,1585320401323089945),(1362,136903425556564),(1363,10330415389651463372805),(1364,1040437078246555688),(1365,10920927384338228887560),(1366,4058747620860099018790),(1367,1556643),(1368,1720442135448969310),(1369,66498889919009148279881861),(1370,3137893),(1371,102767107193236858792738836),(1372,12886466733),(1373,1121523316177813670),(1374,187472101801992),(1375,1607853794636169276),(1376,4612194980716322717732),(1377,1013428677844263110),(1378,1711436585126060123),(1379,1013430327178879174),(1380,118761685827731),(1381,13135613059885548470292),(1382,136353871487108),(1383,15385147566807594008612),(1384,2810153),(1385,3468402264857574031380),(1386,1535760461839237140),(1387,102767107247278954608328724),(1388,12138101729434332725256),(1389,24181099080591836279111688),(1390,14429741209),(1391,1630343),(1392,103366240018453),(1393,33551491928950896100589612),(1394,9445602262733632585873),(1395,1860043277261791270),(1396,3800452665383399751688),(1397,12987016787981905698841),(1398,15089828501747556081668),(1399,1035946675980796057),(1400,1855545176266244144),(1401,1711436585125765173),(1402,1607847196761096240),(1403,196820165517379),(1404,1153027619291414688),(1405,1612356293946564678),(1406,1607802660835196936),(1407,1535786853340037188),(1408,77380144799408473029337248),(1409,9445818456959042035872),(1410,9445746396066469306528),(1411,1035932379779498137),(1412,14020088513050473963580),(1413,127004733988935),(1414,127001042673703),(1415,210019539722334),(1416,138552827412575),(1417,6493974569610130817105),(1418,1049457474862907545),(1419,1359895),(1420,319511),(1421,1540282755446358055),(1422,1724940786938282032),(1423,210013365452862),(1424,972865490711134341),(1425,1153058409979633880),(1426,1121528813870391512),(1427,140750441799840),(1428,9445818439364976591008),(1429,15503704239),(1430,1477242806694608904),(1431,1724930340168572950),(1432,14429765785),(1433,1080990368634101844),(1434,1080981565830127687),(1435,4612194984565083340848),(1436,228706606759998),(1437,1477242804748034056),(1438,4612194984565083078673),(1439,1477224662806372369),(1440,1153027618216861757),(1441,8892344059559182352544),(1442,15503376519),(1443,1135032458745126981),(1444,7895855044022208176169),(1445,563000536795193404),(1446,1958063),(1447,1433750),(1448,4169428069906106163208),(1449,1612349146651205670),(1450,11141300287),(1451,14094924843451652300894),(1452,1359935),(1453,1153027619224289430),(1454,27808430103891370167140360),(1455,72846082459336082153635976),(1456,1612345298226176038),(1457,549486988798468118),(1458,562997787680579606),(1459,680112269048823873),(1460,8855121781692070961176),(1461,9298239956233342033961),(1462,8855391997672062066729),(1463,6494006103054195196039),(1464,8855464055267173736489),(1465,12618689965575067328594),(1466,1080969466973855761),(1467,210015110225985),(1468,210015110225982),(1469,126037453485803870320500804),(1470,118210788769887),(1471,15384967400829514850324),(1472,5679589725277450111145773069705236),(1473,869298093987987519),(1474,210013231210558),(1475,13577312605488041033805),(1476,1585320401255964704),(1477,11806425149670160670752),(1478,202317723689008),(1479,1535784104560877606),(1480,3023129),(1481,1116998822943662096),(1482,517249969098023311461261407400700556984364),(1483,4612122919274463871008),(1484,436899197338763296),(1485,1261054627055607827),(1486,1531277205727518788),(1487,29319919527918514005606420),(1488,307041169708493863709275947074),(1489,1333091880732491801),(1490,1612350795918647366),(1491,981897982156210240),(1492,7674638256168252801157),(1493,12101519022650443505689),(1494,6494033124651959435400),(1495,25636356155),(1496,25636380731),(1497,462801633332184016474644802299873380966406),(1498,3137817),(1499,14130629332913497522198),(1500,13134644792563942072388),(1501,15503532182),(1502,12987070831176964505632),(1503,208924121587772),(1504,1711436585461653564),(1505,114857251049340192068108348),(1506,1711436584052031547),(1507,1715930838434857028),(1508,210014908588079),(1509,126457663250599),(1510,210013029539887),(1511,193520556802073),(1512,307042983687519092713074475052),(1513,13134568224769045602309),(1514,14610379814311725465649),(1515,195720251220004),(1516,1540278906014343187),(1517,1540287703248216083),(1518,1612345298024325127),(1519,1612345298225864751),(1520,309521885785499986357414895657),(1521,1603340847884836932),(1522,1603336998922854436),(1523,25636462686),(1524,63472786966907651102848931733105393708),(1525,1603340847750348851),(1526,107606942186589563183054925),(1527,30528992813381748808515604),(1528,1265563178176782358),(1529,1441220604597854240),(1530,114861087508179586625601596),(1531,1477234009393643528),(1532,107599010086635118155767844),(1533,1477234008655077393),(1534,8265123247951971926166),(1535,1026940575633997924),(1536,18135842874288826065534996),(1537,1265537886321934344),(1538,14508622630536774728974344),(1539,10330604557878713065492),(1540,14610325770565971460142),(1541,195720251220036),(1542,210014103388219),(1543,28412966877236173258014740),(1544,15053047628335000698926),(1545,1589788262325731336),(1546,14905446628855839596585),(1547,130857454854319),(1548,132506722295983),(1549,981902380337037398),(1550,3579091732649654616072),(1551,19647332181198188725927944),(1552,1117014767875842180),(1553,1724914395572043808),(1554,13208332681418425835527),(1555,4501428928088392564768),(1556,1531274456948449348),(1557,19647332235236435579551764),(1558,1950076232515371016),(1559,154486752968712),(1560,1477236207812411397),(1561,1607807609510068232),(1562,886432171481282684980134993958),(1563,1153027619290603581),(1564,7674638256168252850309),(1565,14610330274165867102252),(1566,1445738495661514760),(1567,1612349146651181143),(1568,4612122919274463854624),(1569,563003285909766176),(1570,14942340134597927993410),(1571,14610298741271156064322),(1572,227057339318334),(1573,12987070831177568526368),(1574,122060219670551),(1575,29319919473846178935898120),(1576,1040450275608019079),(1577,126035128889805808591347780),(1578,9445818439364976574609),(1579,1080983771162443888),(1580,1711436585126035547),(1581,1715907196182986784),(1582,1589821251701473300),(1583,1612349146651205719),(1584,29319919527918515347783700),(1585,1720443784716410974),(1586,4612194981816908390441),(1587,4501501003276764282912),(1588,2941249),(1589,131957436063918),(1590,37783101282034714451288105),(1591,12987985061900917964832),(1592,1603350193599430733),(1593,122060287959111),(1594,1612345298024800335),(1595,62129319837763),(1596,12953444521),(1597,14020088513050138124341),(1598,1121528813937426625),(1599,1585320401456799761),(1600,4612194984565821636688),(1601,1153027618821652640),(1602,12617996332616565071891),(1603,995364242964594748),(1604,972895727750684820),(1605,4169428079251954999304),(1606,126457663250569),(1607,8486515702584237539465),(1608,31133418946813199999303688),(1609,9445746396616225063105),(1610,29319919527919614859411478),(1611,118757524668551),(1612,1540298698834763798),(1613,927850935987912838),(1614,122060287959193),(1615,7969808679346279424133),(1616,972865490711093381),(1617,118761685827737),(1618,37783101282034714920910880),(1619,1612350795918622799),(1620,34155954870292205112139808),(1621,34156213124709237045723168),(1622,30528956027997586645581844),(1623,972865490711117959),(1624,562165247648998981496703378317034425663532),(1625,6493974569610265034833),(1626,1860038328989687830),(1627,15503704233),(1628,756688860038086696),(1629,1121527164670107745),(1630,31133566520768538924982354),(1631,1540287703248683030),(1632,720660063086321797),(1633,210019539722327),(1634,9445818464103182475345),(1635,1540287703718486038),(1636,1657386792661942317),(1637,1121527164602982497),(1638,12544200348022960726041),(1639,1720437186371412047),(1640,56826646987983072070380302455355416580),(1641,1544795152240623686),(1642,33249260510085932839911446),(1643,1724940787072729168),(1644,4501514520123564343376),(1645,3800484189481279455252),(1646,1477242804748099601),(1647,226504764604424),(1648,32644723813297375276466196),(1649,118761685827719),(1650,107606942218116409841975316),(1651,1531279404817883156),(1652,1603340847884836900),(1653,4612122917624860639254),(1654,4612194980714980483113),(1655,233650919079944),(1656,75263934305763913476087968),(1657,9187491980684071280793),(1658,972870438983245957),(1659,9187528000683587739782),(1660,1121523316177100897),(1661,1585329197751713809),(1662,8302034753247350751377),(1663,76473450434700800018350225),(1664,972895727280791687),(1665,8117288049746174320701),(1666,1603343596529541197),(1667,15385147574503101579341),(1668,1013428673683046421),(1669,139104060448961),(1670,77379554490087314904318097),(1671,2924853),(1672,118761685901462),(1673,9187491964736656031892),(1674,36875853429412795251048468),(1675,12986944723789992796192),(1676,972883632652992660),(1677,11806208975237504303121),(1678,1121523865665151129),(1679,114852565098909482709688373),(1680,1616830753696718873),(1681,175926222913561),(1682,122060287959175),(1683,1819512527936544812),(1684,34156213174253781957345348),(1685,8301994206003069091976),(1686,1013428673683030152),(1687,1261025489527685137),(1688,12987016787982039588881),(1689,1585355586030780508),(1690,175926223011865),(1691,9445746396616225063065),(1692,227057339129921),(1693,9445746397715736690893),(1694,1657386792661819409),(1695,972861642218995745),(1696,13577312605486631624745),(1697,901327947572999531092253442116),(1698,4058720597062372016160),(1699,7674768869354546274440),(1700,8892253978219376681096),(1701,8486502191785355886726),(1702,188022327492678),(1703,1044962118485704840),(1704,562997787881906198),(1705,9445746396612466040913),(1706,1787985130246430726),(1707,126035018141776923609833493),(1708,14429962393),(1709,954847243642388564),(1710,37782510954693660796125206),(1711,4612172460519766794272),(1712,1135026966690889852),(1713,4612181467719021535264),(1714,9445818463007429492817),(1715,15385147560759206117436),(1716,981897982155882520),(1717,14020088513049064284205),(1718,193520556818449),(1719,614085967227608350223638904980),(1720,127008962560169),(1721,462804790492092637801577076495751718273030),(1722,9445818456959444689056),(1723,14094924823110015828030),(1724,126041880375618785197236244),(1725,61147003104704680988997221355635703874),(1726,1603336999258464292),(1727,14429790343),(1728,36876406926330942429200416),(1729,210014103625815),(1730,869299194305052817),(1731,10330361346455935025169),(1732,7969961801733610061959),(1733,1540281106178916377),(1734,1715907196317302832),(1735,1720497661390233703),(1736,1013429776952729733),(1737,1720443784515035223),(1738,12544348973408069525524),(1739,3579091727149680435208),(1740,1585320401457225760),(1741,1044962121505620102),(1742,761196308224704647),(1743,2150175605558518084890695901233196),(1744,119311306506264),(1745,1720506457684451415),(1746,8560329699374241464454),(1747,1121524411662123108),(1748,484580037223544979833145699940831188074540),(1749,1121515609998917656),(1750,9187559531922454118424),(1751,136349710721158),(1752,1540314091997552722),(1753,130857387729065),(1754,2515281262251981731508037960171586),(1755,8412679160296561352741),(1756,262463237744553761983627837444),(1757,1612345298024448007),(1758,136899399221272),(1759,1540282755446358023),(1760,1134986279256858705),(1761,2150158272886700134584118252052486),(1762,14130669886753909030948),(1763,4169428086951623770150),(1764,7969754636150751019153),(1765,32038674249289998237229062),(1766,4169459609949992108080),(1767,1657386792662081584),(1768,29319845718424221030547476),(1769,29319808824936074953621524),(1770,9150557930998920847506),(1771,1008926177124515936),(1772,262470492037476332790507159556),(1773,1477228511902687300),(1774,1477234009930588228),(1775,9445602264933595480209),(1776,11363649242107862130708),(1777,15385147574503235821645),(1778,1044931881915957381),(1779,3468379745758583398420),(1780,13503521126143398363185),(1781,262470492295739758674184388614),(1782,3137833),(1783,188022327492633),(1784,8117540287059636330629),(1785,479138177930515798609600180125229056884768),(1786,1153058409375604951),(1787,1612356293946564646),(1788,13134536681430517702697),(1789,7748189990480797316851808493584428),(1790,761196308224721029),(1791,14094924823110016024614),(1792,20771337609745775615891122542405337132),(1793,10920927384338698674184),(1794,1333157302144147481),(1795,20771479616327491572077834781940203566),(1796,972895727750684808),(1797,13577366650333441073200),(1798,3800484193329906098217),(1799,1612345298024652847),(1800,1531274456545263621),(1801,238050777505840),(1802,13577312588992682000429),(1803,9187491977934352736390),(1804,13135613059886018633764),(1805,119989023840511190087385094),(1806,15089914069593136472110),(1807,2150190453584401461496005454520324),(1808,4612122914324849532953),(1809,262472608284849956897687650308),(1810,29318849481633907656146969),(1811,13134545706773861802025),(1812,11806353092076257017881),(1813,1711436585126027349),(1814,1540282755446382617),(1815,3468379737512246190088),(1816,14094852772111974023247),(1817,1567320846489067599),(1818,1531279404817899605),(1819,118761685573767),(1820,210013365395521),(1821,18777597050402363529304283675741339692),(1822,557124098705401445314850095125),(1823,14020088513049668362285),(1824,1918569482702643314692),(1825,89471357796387604540751878),(1826,10920688686960572833809),(1827,103374078441400680801665031),(1828,61147003104702565368812895754579968066),(1829,13577884562641187070032),(1830,11363649248705133256724),(1831,8412706195644597207193),(1832,1878056575655624724),(1833,1711436585125814331),(1834,17614096576441723279861470218716069894),(1835,32040297616812779986280454),(1836,869299194305052825),(1837,127558852591751),(1838,12953419926),(1839,118485651254114999571906566),(1840,1657386792527716423),(1841,11363487112520941248532),(1842,15053097165180512075842),(1843,1010274528383776625181474701374),(1844,12986944728737795006487),(1845,210013029638203),(1846,14610330271413866733609),(1847,119688268305299409180672066),(1848,2150158273491089234897139394732038),(1849,1711436585126035507),(1850,262470492369558261266127536146),(1851,1477228511097069575),(1852,9297848146915528573052),(1853,8043708269822869651508),(1854,13577312604387119996969),(1855,14905446628856040955950),(1856,981897982156111924),(1857,981897982156013608),(1858,1153027618821652633),(1859,8264952076524132671509),(1860,1603338098971279396),(1861,8855247886883912065045),(1862,8412399899736201928725),(1863,8412526029114077519893),(1864,7969754636150751002769),(1865,13134644792563807584292),(1867,1008890439170834528),(1868,2150158270771006118245676999983148),(1869,7121289988698977517716),(1870,1139534413736255650),(1871,11363649248705133297709),(1872,76170628652454438862200956),(1873,106115691282594),(1874,13577312601638340788271),(1875,6936846556150277352345194207944727),(1876,5030592243528567645568295047970951),(1877,15089819494548301324294),(1878,1720442135448633391),(1879,761191909976490008),(1880,1080990919531282601),(1881,8195039380925048224413741102932021),(1882,76473450434700800018735264),(1883,1085491218207752352),(1884,115464222238879153125818415),(1885,1657386792527462447),(1886,56494725384528362084999568864028565510),(1887,9297848145815211638908),(1888,10884056434532395089986),(1889,1335348),(1890,3800484190580791099414),(1891,9187518997880366219398),(1892,8855482117501083828390),(1893,75263934116584687351816244),(1894,1589832798251384880),(1895,9150400295111458701377),(1896,1121476580557750396),(1897,1121480429989298300),(1898,680112269048848449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695665,get4 s2695665 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695665 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ca74ac2610af5 0x27c448988b5022a 0x20ac49d4115882a 0x3544068e3d1002) (w 0x88c167811081ab 0xbf415d81d503ae 0x22d44f8875f1166 0x6c472e80f30f62)) (q (w 0x10bc17782b51162 0x31441285c1114a 0x44676185bb0972 0x3792167cecb1a25) (w 0x2cc1ee85cf0476 0xa3c04480ab15f2 0x23243758d6d0ed6 0x20ec45a807b19ea))) (q (q (w 0x292a415c17f01e6 0x201417e8af90f9e 0x39745dd82bd0512 0x5fc16788011056) (w 0x320a167c4b9082a 0xb823e7c1870c1a 0xb1412882e18462 0x22cc48d85e90bca)) (q (w 0x24e4415c5d30902 0x200408a87510ebe 0x12e416787890f9e 0x44440687f7018a) (w 0x31e417141119d86 0x35606a8110822b 0x12e402d834f15d1 0x221c20a81810252)))) (q (q (q (w 0x4465dd88910b8a 0x12040b383071ba1 0x3b3c088887b1ade 0x229420a842f083e) (w 0x3ec5b241118b82 0x229408887a1059f 0x44606a84150b82 0x17e41e9846d1135)) (q (w 0x1d7c0b281610852 0xc1c0b586511212 0x1b6436889f116ca 0x10540798ad3116a) (w 0x131425c82bf108e 0xe0421443d383ae 0x1f0432489090232 0x3cc45a86d90da2))) (q (q (w 0xafc0bc84a5082a 0x21240eb83d310f6 0x39406f80ed0f42 0x1aa2088c0d50222) (w 0x4421e9c34f00d6 0x394436841118b76 0x3cc25c889b916a 0x292e2e28887082a)) (q (w 0x3a6c06f89491091 0x209417788b11496 0x44608880d50b76 0x23e645a88f91439) (w 0x3cc20a8b651275 0x252615f8111101a 0x2ada38cc71916ed 0x20342db8803171e))))) (q (q (q (q (w 0x7640e380d5100a 0x2e924a4c1111292 0x1d4441546c58d8a 0x109c361896311c2) (w 0x12e4400893b0902 0x1fdc3d584150f9e 0x354088880d1292 0x17cc67c880481ab)) (q (w 0x239c58441119562 0x2526035877e9057 0x2876202840b0edd 0x3252525c1370445) (w 0x287a55bc4a702e6 0x3252479c41511e6 0xd8466f4b8f82da 0x158457d4c79879e))) (q (q (w 0x166e2cd85e895f7 0x149466fc6090ba1 0x295e52b82cc9ba3 0x38f603d80750de9) (w 0xad274dc3290e8d 0x10a2761c0e505d2 0x15fc1c146c58d8a 0x3b3e4858a1e9d97)) (q (w 0x3b5e50f890b1079 0x1ab276cc1c70405 0x241462f4edb8ac2 0x3b765e48eba920b) (w 0x128c1f8836d0cc5 0x381e2a18e0687e3 0x8cc76380050389 0x3b140cf8ed89dbf)))) (q (q (q (w 0x812762c41503ce 0x5276cc2031dbe 0x109276fc48d0926 0x169c3634aff95fe) (w 0x14f42128aff12c6 0x2e3e2538b8e8d8f 0x37721d8c5a70761 0x161a770c3cf0d4a)) (q (w 0x47a771c58d078e 0x30bc08f4a7b94f6 0x3b9622e8dd0985f 0x287a641c1871905) (w 0xd3c57f4ee792c6 0x123476f8e7a95ff 0x1b4448489a69cf7 0xd3c20a8cbf03ce))) (q (q (w 0xa9c27849a789ca 0x242445e85b30852 0x67c0258cda9dbf 0x71c0ff8ee98722) (w 0x2d845ee805b18ea 0x1a9c38683870706 0x121423e89a71dbe 0xd3c1b3859b09ca)) (q (w 0x105428d85991122 0x80a2ccc84701aa 0x16c63a81c71dd2 0xe1c1c18b6117ba) (w 0xd9c76f86a70e1a 0x35420a84e5134e 0x3cc5dd4bdd869e 0x2f744488d511dd3)))))) (q (q (q (q (q (w 0x10542cd848508fa 0xb6c2e98599108e 0x3ae22ccc88701aa 0x39340d6874b060a) (w 0x1d6436686310566 0x39362148b7f0d1e 0xc4c45285990c25 0x3145b389ea8b33)) (q (w 0x39443ac4613882a 0x184e20a86130cfe 0xb6c5848d390e8d 0x9ac75d4d3981aa) (w 0x184e2e986129ca3 0x190407e805f0239 0x10541a7889f1c9a 0x3a2c421879f0ba6))) (q (q (w 0x35416d86090542 0x34e62e98d389c9b 0x27aa726c6131c9a 0x3140c08cf51da6) (w 0x36471e4eb988ba 0x60422e812f13d6 0x11740c08cf51da6 0x10bc5888de69c7b)) (q (w 0x1e8c06a8ebb81a2 0x38f62cc8e4d1c7a 0x1b82726cebb0f45 0x33d44f58caf0206) (w 0x314747845d0302 0x39542194ebb8542 0x11f448489b70852 0x4043ac875b090a)))) (q (q (q (w 0x2d945a584b901fe 0x10542e988350cfe 0x35416d8e559d76 0x16662cc8e3d1112) (w 0x1d6c5dd89b716e5 0x2d9425c8b7701e6 0xafa5b9c8a5082a 0x3aee0948e3d83f2)) (q (w 0x3762167c415059d 0x7647634eeb86d2 0x2dcc2db85989ddb 0x7645b088908b33) (w 0x27b445a4b73838e 0x27b624084ad1326 0x3bbe242847d17b9 0x2512778c6a714b9))) (q (q (w 0x5942fc83c704a6 0xb4c23f84790f82 0xc1c328875f05b2 0x27c43b28ab702e6) (w 0x105407988b50db2 0x229a779c4a51096 0xb4c5718905920a 0x11fc23c876505b2)) (q (w 0x1294444884b082a 0x32f620a8cbc9deb 0x23fc4534ef59dea 0x277a77bc415069e) (w 0x10541a783f906ce 0xd9c20a871893bf 0x3bee2d782ac9df3 0x3b545dd8ef910e5))))) (q (q (q (q (w 0x3bf606a82170b32 0x366477fc2d915c5 0x17e40b98765175e 0x1d7c15e82fd170a) (w 0x26b446489f10dd6 0xd9c425887d094a 0x3c0e5dd88929e03 0x35420a8ef31e02)) (q (w 0x166677e859910fa 0x36cc4a2894f110d 0x2244185855f0ace 0x2ac45bc891b175e) (w 0x23346f1875f0e7a 0x22d436889f11212 0x44c2ad80f30972 0x149c5ee4ef38ba6))) (q (q (w 0x11f45dd88871122 0x221c1a786c7090a 0x2284089855b082a 0x64c7584efd8ba6) (w 0x12e43f7889103b2 0x22842e98ef31dfa 0x35443d88250c1e 0x3bce0c08cf48327)) (q (w 0x1d0e306845d0e86 0x2de443982fd196d 0x22d44f8875f1562 0x182c43c85d30972) (w 0x1d0e07987431032 0x2eec40e85d31041 0x3bf630686091046 0x21ca780c9c7065d)))) (q (q (q (w 0x2eec43c85d31042 0x1d0c77e88190c16 0x25120c9c5990326 0x2ebc18587438ace) (w 0x1d7c39e8b790be6 0x27c4242847d119a 0x12e445a8ad30da2 0x2512410c5d301a2)) (q (w 0x379277ec48508fa 0x3c1619689c703aa 0x2284410c0fb1041 0x211c41287a10c1e) (w 0x2084411460f81aa 0x166430688110c12 0x183c306878b01aa 0x208443c460f8b32))) (q (q (w 0x20c440c87950c16 0x3540c9860f10f6 0x23bc45241938b32 0x2e0a0c9c5990326) (w 0x183e2f488b305a2 0x1b444f888cd0ebe 0x325445a829102ce 0x10542e984a50c22)) (q (w 0x22942408825098a 0x1b1e1a786c69043 0x20825c1c3e30edd 0x20860c9859901e6) (w 0x258c47087510c1d 0x35bc06284270d86 0x174c20a842f083e 0x1844252829102fe))))))) (q (q (q (q (q (q (w 0x1e844528481098a 0x20842cc88250326 0xb440b3832e8c1f 0xa442f48c4b05fa) (w 0x18442e984a51166 0x1b0c4708825098a 0x258c3a889090dda 0x229424080d1084e)) (q (w 0x166406a860f082a 0x1c5c2a6460f8326 0xd3c16b82511043 0x17946b58d931166) (w 0x378c3af84250bd2 0x1b444f88909119a 0x174c2408415116a 0x5544724c4b894a))) (q (q (w 0x5542674de39886 0x242447086ed1166 0x188c06984270d86 0xb7c356856d12fa) (w 0x3fc0808de305ae 0x35420a8bbb103a 0x3cc25284811022 0x18542be80d51896)) (q (w 0x64c2cc8827098a 0x185633988a68b33 0x1ec3be828f1751 0x1be40b3817107d2) (w 0x41c0818c951aba 0x19ce240841501e6 0x4a41fd807d0ef9 0x32546ae80c502ce)))) (q (q (q (w 0x2ea6240841515a6 0x187c337856d0d59 0x2762356c0d501a6 0xb5c16f86ad166a) (w 0x2ea407f81011bc6 0x12943398bbb111e 0x182c06a842f0f3e 0x3572339c4810ab6)) (q (w 0x1b8a356c4a507f2 0x26b42a98de3054a 0x242446488df084a 0xfe426586ed0dd6) (w 0x2932371c481082a 0x10542e98d930afe 0x238437684cb0902 0x15fe21386c31212))) (q (q (w 0x12940c986e301a9 0x183c2cc86730d5a 0x368a339c1930ab6 0x10542bf46ad91c2) (w 0x29e43c0457f8902 0x3c1441e8d6d08ee 0x39e467a80e30b9e 0x182c45187d90206)) (q (w 0x2eca371c17f094a 0x3b845968383007a 0x242420a8b471112 0xfe436a86ab0da2) (w 0x232437586e29753 0x183c2cc80f3116a 0x64c33984a50f46 0x229c2d38cd28dc7))))) (q (q (q (q (w 0x1294625c7ef06ce 0x2eec4498cd38ac2 0x1c5a6aec60b1146 0x8ac5e685510bb6) (w 0x11fc6e785850be6 0x13a4665883d0abe 0x2ea439886eb0ebe 0x129436a88c913e2)) (q (w 0x1054669889307f2 0x19cc3718d5c8e2f 0x183c2cc8193082a 0x15fe252857e8ce7) (w 0x109c48486ed1545 0x1b8e06884150902 0x212c07987171169 0x19cc37184a51146))) (q (q (w 0x35430785990c16 0x1d7c5ab47178326 0x38b436a89f10e22 0x228c38b8bbb1126) (w 0x182c33986e3094a 0x3540c9860f0b32 0xd8473a8ebc8327 0x11f448489b70866)) (q (w 0x3fc08087590eb6 0x2d945bb84b91696 0xb6c42384150b33 0x13b2307c0d5114a) (w 0xd3c4d388f30bbe 0x32fc36888bd09ca 0x183c4124673882a 0x1c5e3ea8e848c1f)))) (q (q (q (w 0x242c26549a78f42 0x269c307490b884e 0x5a43bf49a78326 0x61c271840f181e) (w 0x3ec25c8ad308ee 0x44c217846301a2 0x157c6624463883e 0x12946c985e50996)) (q (w 0x258c3a88aa38ba6 0x1b0c47089090dda 0x120420a80d1084e 0x354148846310f6) (w 0x269c30788a50326 0x64c3ea8c8288c7 0x15fc43d460f8c1e 0x34423188a10c1e))) (q (q (w 0x118e45280d5134e 0x3aba307c6430639 0x121423e80f317ba 0x1e5c16d8b4b16ca) (w 0x35420a855b0f16 0x32d436149a78ba6 0xb3c56b80fb0972 0x269c5d4c0d1082a)) (q (w 0x3b9429285b701aa 0x3b9472649a788c6 0x269c41380d508c6 0x184c69c879e934f) (w 0x184e06a82db1caa 0x20725e6c51d0ba1 0x12e42e887ef0a3a 0x1e2c41185d308ba)))))) (q (q (q (q (q (w 0x118c2db89a70c26 0x41c37046138326 0x1b120e0c12f0382 0xd9c5a384151d72) (w 0x148c444851d1126 0x228c3d1845d0ba2 0x269c23181930c26 0x16dc5d480d48c27)) (q (w 0x3b62362c61308c6 0x14740ec8eed0d9e 0x3b2c67046cf8b6e 0x224c272836718be) (w 0x1b244b886ab0d9e 0x22245a384290d86 0x228c20a842f0b6e 0x269c30980d10d8a))) (q (q (w 0x184e23180d50542 0x85c2cd8eef10e5 0xb6c2ad84150ba6 0xa8421786cf01aa) (w 0x166e231852501aa 0x166c362c21710e1 0x166e23185b701aa 0x21cc43c83150ef5)) (q (w 0x10bc36780d5042e 0x166c23180d50542 0x118c2db80d50d8a 0x24d46388ec08b37) (w 0x1c14362c4a3093a 0x13941b38cbd12e2 0x207436186c90ce6 0x206c24086cf143e)))) (q (q (q (w 0x10bc2ad859b1032 0x35415081e1082a 0x166e23185b70c26 0x277c35b85251045) (w 0x206c0898819085e 0x368c65d49a78b6e 0x23844d3881d0a3a 0x206424084270d86)) (q (w 0x10542cd80d1059e 0x184c231819301aa 0x269e2528ad28b37 0x184c43e84a51de9) (w 0x224c2db8889104e 0x35415084630d9e 0x1f3a2cdc59b085e 0x277e43986138f8e))) (q (q (w 0x11740c68e3d025d 0x1e143e74ba99a3a 0x2ea633980f31752 0x2ea43ca87bf1d09) (w 0x2ea436789de9753 0x64c06a82a1085e 0x1b1a4efc4630b36 0xa445514ba98902)) (q (w 0x2a8e21786cf111e 0x2f760bf89c70671 0x2a8a65ac53b1ac9 0x166c0c980d50542) (w 0x1bb436188e108c6 0x287c4b187511212 0x10544ef8ba90902 0x19cc3628cbc9547))))) (q (q (q (q (w 0x3540f084e506ce 0x1b2438286c312e2 0x2a8c2408415143e 0x184a362c9df0ab6) (w 0x67410046138d9e 0x184c439419b8336 0x3542cd82a1085e 0x19ca4efc4630a3a)) (q (w 0xa84309467381f6 0x107c21785d108c2 0x64c33989df0226 0x35436284630b36) (w 0x184e06a86c50dc6 0x66c2db8e850f2d 0x166c0c982910a4a 0x1f3a339c61308c6))) (q (q (w 0x1b162db88710f86 0x277e4388d1d0f2d 0x118c2cd86130d89 0x369c76d88848d8b) (w 0x1f0c7424aa38a46 0x2a8c2e884610b6e 0x64c262842f083e 0x19cc30984630b36)) (q (w 0x1b8c36246138d8a 0x3a12309c0d50c26 0x166c0c987a30fb2 0x299c44941938c26) (w 0x1b0c464842f0d9e 0x16dc5a3459b8542 0x118c20a859b0852 0x3540c980d10c26)))) (q (q (q (w 0x118e0b68c0e8327 0x17642b38bed0ce1 0x287c33f85f90b4e 0x27c448488bd0ebe) (w 0x12e418388b50da2 0x3140c08ebb01e6 0x211c0c985dd082a 0x3ba445a459b90f6)) (q (w 0x10a436188c90972 0x13a420a85270b36 0x22843038825069e 0x166e0c9887b0c06) (w 0x184e3bd891112a5 0x22f43af8e3909e1 0x353c36889f1033e 0xd3c0798125116a))) (q (q (w 0x2eec0818dd50972 0xc1c30988910302 0x2094450859b0972 0x64c43d86070c06) (w 0x3bdc0cc8ae88b37 0x666252834f082a 0x1d7c5f485ab1d3d 0x15ac41286311dbe)) (q (w 0x1b6436889f10ada 0x2414302847f08f2 0x149c2728cbd114e 0x64c06a84151122) (w 0x149e1a784e9108e 0x3754309c1031775 0x146c339c61702fe 0x10bc262845f0a4e)))))))) (q (q (q (q (q (q (q (w 0x149e2cd84a7083e 0x66402d80f31d89 0x12941a7841515d2 0x5f41fd877e8333) (w 0x40c0b98dd50f82 0x18145dd882501e6 0x117c0cc88910ce6 0x149c20f842f098a)) (q (w 0x6663d081930b36 0xae2293ca771659 0x36cc758859b84c2 0x16f4443467383b2) (w 0x6660cc81930d8b 0x17e41e4825317d1 0x27c4328875f02ca 0x2adc45a83ab0db2))) (q (q (w 0x2e6425284150f82 0x142a129c30702e6 0x129443d46e38abe 0x379a3e1c8250c0e) (w 0x181c41280d501a2 0x66425c819310f6 0x3440bc8c0e920b 0x1bac0b68a0094ef)) (q (w 0x181445088b51192 0x241407d8a77104a 0x64c06a81990972 0x2eec57488908333) (w 0x2a64288490580b6 0x19c457183c11122 0x176474f855f17da 0x19fc4bb85f90b4e)))) (q (q (q (w 0x177406a842f175e 0x105450f88470326 0x1d7c6ce8b73060e 0x18c448488bd0e22) (w 0x1b6436886d513e2 0x21ec0c080c5116a 0x226a53bc4b90f42 0x226e25c8a77082a)) (q (w 0x125417a8291047d 0x21a40c680c5131a 0x209445a86d11212 0x6640c984151136) (w 0x21ec25c84e90f42 0x10544828128847f 0xd3c0c080c50972 0x1e8443d823f01e6))) (q (q (w 0xd9c5dd88909137 0x10a436188c90866 0x12e40798415069e 0x94a11fc89b047e) (w 0x354423876505b2 0x1dfc67d88a084a7 0x1bac4c6828f0522 0x94c41288b51192)) (q (w 0x12e43d081990326 0x193c0b14253847e 0x26413481350d1a 0x188c30f897d0c96) (w 0x40416c82d31732 0x5f43bf8765060e 0x34c065884702ce 0x10bc20f80c51ade))))) (q (q (q (q (w 0x9a606a80f3098a 0x35bc06c8ea91091 0x107c21784c51bfa 0x13945718aac8c97) (w 0x2eec15f8891038e 0xb4c5cf847f108e 0x374c3b2830705b2 0x1054134864b02ce)) (q (w 0x2092134c0f301aa 0x8fc12982690e2e 0x8fe3d081990972 0x542129c30712a5) (w 0x8fc362426985a2 0x12e46f3423f8326 0x35411f864b81a2 0x1c5e3ea8e9c8c9f))) (q (q (w 0x21ec0c9864f104a 0x241675183309137 0x22842f882910aae 0x1dfc56988f908ee) (w 0xb9c0b382f50306 0x34407d84a50faa 0x8fc32788251136 0x6660c980d50332)) (q (w 0x8fe0cc85b50325 0x332a327c3690705 0x1cac2c2489b8af6 0xfd433848f9879e) (w 0x2a8e22e84e094ef 0x2eca5b9c5611895 0x1b5448486ab0c9e 0x193e1a784150da2)))) (q (q (q (w 0x29662c28a5909a5 0x2e7e0d3834f123d 0x25b25f6c8a903dd 0x3b3c2654c4b85ea) (w 0x20f2669c477198b 0x12c48487d30dda 0x193c4d683691766 0xd3c20a83f91dc2)) (q (w 0x2cfe1fd8b3e99c3 0x34e628c851f10fd 0x27fa6a7c06d14a1 0x105476b4d5d92b2) (w 0x34407d84629acb 0x35be0bb8d8688c7 0x2e7c6c3c5af12b5 0x7bc32c8e6c973f))) (q (q (w 0xd3c5cf4d9d9c86 0x300c08e4da3834e 0x369e19e8dea9807 0x1b2431887050da5) (w 0x14ec3694db38d9a 0x1b442f88631117a 0x2b4c21a84770db2 0x17843694dd3882a)) (q (w 0xd5465845e18566 0x1bb437584771212 0x8e45cc84d30be2 0x3a8c0b883ff044a) (w 0xccc450877f05fa 0x5fc4c6828713a2 0xbd425287d5082a 0xd562da87a10ab6)))))) (q (q (q (q (q (w 0xce475182391a15 0xbd40c687d50666 0x16d41aa87a110f6 0x251211cc5b50d8a) (w 0x159c1d843558ad2 0x2ebc2fc85f70ad2 0x193c6d8812e8763 0xd3c2938ee100b6)) (q (w 0x1b141fc841519c2 0x1f0c3d0855b02fe 0x117c43d86051142 0x10bc11c8607083e) (w 0x132a11cc9470b6a 0x226411c45278dda 0x23846ff42398b6a 0x6643f9464f92e2))) (q (q (w 0x3386764850c8da7 0x2032685c8990331 0x21ec3e1823908c6 0x374c36244638c0e) (w 0x8e407d880d01a2 0x1b4c2e084b90b6a 0x16d423185b51132 0xaca11cc2f50b82)) (q (w 0x8e4412446394c2 0x15bc4b042398b6a 0x1f0e4af89768da7 0x3532530c1c71555) (w 0x2eca6a6c50f06be 0x283c4b18ddd1cee 0x37725d9c34f082a 0x2a6c2b787231196)))) (q (q (q (w 0x169c74f84a50be6 0x1c1c17c8e270b5e 0x15f45d9875f0d0a 0x34c1a788471132) (w 0x105411c8da30196 0x15d43688d4c8e47 0xb44175874503b6 0xf7c28445758faa)) (q (w 0x4ec3b785731d6a 0x52c2ab8c190446 0x1f542ba85550be2 0x15c209dc4950c06) (w 0x126c2fd843306c2 0x305467f8d270bb6 0x1b44f9877f04de 0x1ca432d8e4303a6))) (q (q (w 0x1d6473b804b0c46 0x90c33086a70da2 0x15f416882eb0e8a 0x69c3ea88471132) (w 0x125406580d3069e 0x1e84391887b0302 0x105411c8da301a2 0x88c1618c1485d7)) (q (w 0x14440e381db13e6 0x10cc723835f0c46 0x1bfc24d86691192 0x163c4ff84df0e12) (w 0x17c429d85570b2a 0x211c44c813b05d6 0x3141a781a70faa 0x125430180cb01a6))))) (q (q (q (q (w 0x1e84391887b0302 0x105411c8da301a2 0x354c1c1413b89f2 0x1c1c4648a0f0866) (w 0x22441b38e270dfe 0x180c24a81810276 0x3443d0872310f6 0x1b1420a834f1b46)) (q (w 0x4ee2da880d0fe6 0x391a161cad103dd 0xbae02586691192 0x2f5a2aacaf519d1) (w 0x1a322bacbe7156a 0x26f418382d91962 0x11fc23c84a50eca 0x19843688e468b1f))) (q (q (w 0x19a44db8e468b2b 0x163a2fdc7610eb6 0x69c2ba8277082a 0x163e068855b094a) (w 0x2a02391c6411add 0x117469b4a8182f2 0x163e2c78d649537 0x2ad641e8e130ded)) (q (w 0x150429f82ff1ccd 0x10cc4ff804b0c3e 0x232447087050b2a 0x105436186c91212) (w 0x156c069834f034e 0x370a2cac0cb01a2 0x11fc23c8e771bba 0x1845284ad18846)))) (q (q (q (w 0x12746f58e7514a3 0x2b4421284cb0946 0x1cd448489bf1226 0xfe420a872d0e5e) (w 0x684175449d8196 0x1ea41c886af0d4a 0x11fc23c8ad10ace 0x127455a8d410b1a)) (q (w 0x156c13b85dd082a 0x8e42c783f901a2 0x2f9c49b8b8c85d7 0x8e413b84a505d6) (w 0x14fc57a8be485d7 0x10cc1bf8d40893b 0x19a44db873103de 0x360c3b0875b0eba))) (q (q (w 0x127613b849d0ce2 0xfd45f288bf1cf9 0x17ec33f458f8a7e 0x2bc22fdce7f0c46) (w 0x1ea61f683cf0ace 0x2cb249bc26b1cfd 0x355417f4a119422 0x158c71d42ff8606)) (q (w 0xb6401d82fe8607 0xc8c1908a6503de 0xbfe0d082aa8077 0x27ea532c0e314f1) (w 0x11d409e47c38f86 0x10546d186c488eb 0x29e62da880d0fe6 0x19c42b485d90bf5))))))) (q (q (q (q (q (q (w 0x165450f858f093a 0x177420a88870972 0x32c06988471132 0xbac13b87a90552) (w 0x16f411c87f31142 0x16d44068a790276 0x12762ac888685d7 0x15a415581a112f9)) (q (w 0x2ebc2fc89770c46 0x232447089551b7e 0xc1c18d868d0d1e 0x34c06582770972) (w 0x226442387f31142 0x4ec17584150472 0x4ee2da880d14f2 0x272a11cc0e71ab5))) (q (q (w 0x106c6c542eb8682 0x163e0c38eb68ab3 0x1f022cac4ad19f5 0x2400b45fb82e6) (w 0x1f0619f8e74802f 0x14da4e5c52f1c0d 0x14c418145378a5e 0x29e61f68c788607)) (q (w 0xf1255ac3691ce1 0x62400b43c5971a 0x2b4607d8b8e802f 0x35ca55ac33f1569) (w 0x33e46e64af18a5e 0x1ac0904af5894a 0x5ac3d04b8d82ea 0x2ece3878502971f)))) (q (q (q (w 0x4aa157c1a5055d 0x261432f4be59b5e 0x1f0c18e49858cc2 0x1a40ba8a7a8f87) (w 0x2f9e3a2866094f7 0x13c2508ca1103dd 0x197c45e88e1163e 0x15a44b044f18cc2)) (q (w 0x2d8e07d8b62963f 0x22d209dc5c10275 0x37dc46b492f925e 0x9cc135867498f3) (w 0x22640cc813a9963 0xd7c286413b8b6a 0x1f0a67cc8c9135a 0x69c54e4cfb860e))) (q (q (w 0x178269bc06f153b 0x17860d38955117a 0xb646938b1f12f9 0x35e258fc93705a6) (w 0x9944a24d4d92aa 0x355609d89409aa7 0x46a6adcecd09a5 0xbd44e84d659156)) (q (w 0x1e140b381710ec6 0x35ce0c18af89adf 0x35e603783f9189d 0x2ba4d2c9a509a5) (w 0x24dc1904a219442 0x362e6938937863a 0x5426d1c1a51c85 0x2c26d8c08901de))))) (q (q (q (q (w 0x15c3fd4dc387b2 0x7126e9c51d1dda 0x7161008de5047a 0x10bc6eacdd31775) (w 0x36960ec8da49bbb 0x349a6f1c3f50b09 0x2a3c2874de784e6 0x22ec2f982fd0abe)) (q (w 0x23242528cf90b52 0xd1c3fd450f91c2 0x33e614f82ac951f 0x379e18e8de70645) (w 0x12bc20d85d908e1 0xe4429f8de288e3 0x341435a4de39b06 0x37ae21a882f0836))) (q (q (w 0x362c6f382091cfd 0xab26f3c6231b17 0x2c2c4904dfd853a 0x2c2e46488e10872) (w 0x33fa3e6c1a70f99 0x9d40f74cff830a 0x381e0798b0a9bff 0xe2c1c4834d1dd5)) (q (w 0xcfc1a084329c27 0x20bc1e68c08867f 0x397a1a0c4391242 0x94445d4c098006) (w 0xd061a08921086a 0x1a540fac1f503dd 0x47c32286470c5a 0x23841a04e2d84ee)))) (q (q (q (w 0xc0460a43419192 0x38b271cc323063a 0x19a40fa4e2d80de 0x10c426941f58d2e) (w 0x7d435786f714a6 0xfe40bc82771c5a 0xb405641f580de 0x35a016c3450066)) (q (w 0xce2ad86190c7a 0x16342c585471875 0x35e35a8e6d07ea 0x40630f8101105d) (w 0x24b22a3c5b10555 0xaca30cc3f904ee 0x3042195c7450656 0x3a8c15e463d8cea))) (q (q (w 0x7bc4d182b2925b 0x246648c81bc9347 0x255446488dd0559 0x304608d86410c7e) (w 0x1c8e2f087230efd 0xaf40e380f30c35 0x9141404c3b8576 0x118e23181208503)) (q (w 0x27fa4dac9b50711 0x343c1594e2d8692 0x10e458c8b609a1f 0x2c661b388c912e2) (w 0xa1a608c0fb1821 0x31408e4e3b831a 0x38be25c8e2e9c7b 0x37fa723c2650641)))))) (q (q (q (q (q (w 0xc147234dff80da 0x1fbc2d48b729c8f 0x2dce1fd877c8fdf 0x3fe41780ff0201) (w 0x40603383531659 0x2692553c063154d 0x15c24d2c8e11192 0xcda2f9c5f304a2)) (q (w 0xc2c2fc4e4d82ce 0x37ae1b08dea9cab 0x392e29785311c95 0x397e06680c70c49) (w 0x19fc25c85a9114d 0x1fba33fc8e11192 0x1946184e678972 0x107620e8c849863))) (q (q (w 0x7c61b38bdb03e1 0x10e25edc2791c89 0x18144124c859bd6 0x12943f74deb8bfa) (w 0x23244b881f09c8b 0x7d60fa8a8083e3 0x1e82540c61d0ced 0xbf44cd4e718b6a)) (q (w 0x134a4cdcc3b1632 0x9d41fd806d17da 0x13ac0f74bed82f6 0xfe413b8b2d1cfa) (w 0x39d639886ab0c5a 0x373a1d8c9750761 0x1cb44f98383161a 0x25d61fc86610d4e)))) (q (q (q (w 0x314a495c7451255 0x61426f4c53869e 0x22541fc8e4a9cfb 0x3a7e22a84469d3b) (w 0x256a754c48110e9 0x69c1a78bef0b62 0x21a44ac8be292b7 0x112c2204959869e)) (q (w 0x12042dc88569d5f 0x36468086dc9d63 0x6040958b21025e 0x17e275ac4530216) (w 0xae422282fd0936 0xb3475a8ea89d6f 0x182c44a4ea98a6a 0x215c63d881f1d52))) (q (q (w 0x16ec2dc8881100e 0x17e43ac88cd0b6e 0xbf429885350a5e 0x286c2da889d1ab2) (w 0x33da50dc4550216 0x11142238e3707be 0x42c50d85d1162a 0x3ac443a4a1b88aa)) (q (w 0x1d6446685e51d6a 0x16d444e8a1b1d6e 0x14c429a852f08aa 0x302a50dc8990216) (w 0x15cc2844c0b869e 0x302c4c78bbe99ef 0x1d4c34b8d34931f 0x356663d82db177f))))) (q (q (q (q (w 0x17943a687031815 0x33c2754c5350a5e 0xb6c4034cf1830e 0x33c440f898f0b76) (w 0x22742288ea908ee 0x3aa62db8880931f 0x263e2dc8857131e 0x2262603c159180d)) (q (w 0x22624c7c867131e 0x263e4c78eb18b6a 0x15d40d387cf0fd9 0x22043e585bb100e) (w 0x201c6ac881f0b6e 0x227429a852f0b76 0x126c44c879b1d62 0x14d64338a1b131e))) (q (q (w 0x215c6af85b51139 0x14bc0b684ad0b72 0x26c421345759132 0x26c63988d7a931f) (w 0x69c478897317ad 0x15d443a4eb18a62 0x219c50d879b0a6a 0x464066861e8a6b)) (q (w 0xf2402080a30d6a 0x594462841d09a6 0x19444db89130083 0x1d6c3af87710c92) (w 0x17dc6758ae50ec2 0x3ec0b685d311aa 0xbf4187830d095a 0x1edc4148857057a)))) (q (q (q (w 0x1043b840a3909e 0x26dc48988d519d6 0x5b457286490ca2 0x17dc3b0875b0ebe) (w 0x215c17e830f061a 0x174c25287b71052 0x187c73780328083 0x1824451441d8ab6)) (q (w 0x1d745bc48c590fa 0x214c42f8b610e22 0x71c17e85b70b6a 0x215415f82bd109e) (w 0x1b9c30981030f4a 0x2f0a309c07b00ea 0x286e2ee8b7711c6 0x15cc21e8adf1531))) (q (q (w 0x10f6285850d057e 0x21b22b9cd2506f1 0x3e43124eb58b6a 0x200a75cc39101ea) (w 0x1db275dca3b19ca 0xb0275ec16b02d2 0xbcc2f8405980b2 0x355443642f38aae)) (q (w 0x3b1603587709d83 0x3b263dd813b0f6d 0x1eda765c5b51d81 0x163c42d4ecd8b7e) (w 0x2aac12281ee9d9f 0x2f8a76bc1a700de 0xd3c5f14ed9917a 0x1c5e2da87169db7))))))))) (q (q (q (q (q (q (q (q (w 0x28b2426c84d1bc1 0x24242f08de108ee 0x5a4090864112aa 0x16f44a3888701a2) (w 0x250430380690b6a 0x1f543da85b50efe 0x16d438b87f30b6a 0x189a2f0c5b50f42)) (q (w 0x22f42f884290a76 0x2c9c3a046279212 0x181c71d82e70f6a 0x3b22173c5e1031a) (w 0x16fc2f082e715ba 0x12fc68642e7892a 0x12a42b385f88bc3 0x9bc16e821c8c0f))) (q (q (w 0x185c2f8421d82f2 0x1c5e28a85088c2f 0x26743ac81e30eb5 0x14f42728c630ac2) (w 0x85410d829a83c7 0xbfe16f82fe8437 0x109c01c801d05d5 0x7608d81210856)) (q (w 0x11023a0c10d0185 0x1a3c69a47b5868e 0x1d542fa4a2d913e 0x19d438f85509a1b) (w 0xfde1fb8b868aa3 0x2e1e15f81dd0471 0x8e269fc05b1a7d 0x1dc25c3cb87020e)))) (q (q (q (w 0x59c0b8812900ee 0xec4185866e9c77 0x232447080ff175e 0x134c37686eb117a) (w 0x129442b88291c76 0x4a271dc01907f2 0x2b940bf8ec98102 0x89415f81dd1c76)) (q (w 0x1edc4968211042a 0x69c28c885b170e 0x16ec3fe851510a6 0x44c6d5851d0fc6) (w 0x1dc271dc45d10a2 0x2c2c3758ae50b2a 0x1edc15b830d061e 0x2144252851910b6))) (q (q (w 0x3cc0898dab08ba 0x76c4e3430d9c76 0x48c18683330576 0x542186c7b71c76) (w 0x2c9c3738027138e 0x5fc23b81030262 0x12941fc88d11a32 0x1454429853d0f6e)) (q (w 0x217c2e9851910b6 0x213c5c38c970b6a 0xc36186851d162a 0xb44199873f1d45) (w 0x25a468987e10206 0x16d442f830d10a2 0x2e1c2dd87fd0f6e 0x14743f1851910b6))))) (q (q (q (q (w 0xc3640a851510a6 0x1dc45b68a5b0b29 0x1b9c0bf813100ee 0x214c29e81070206) (w 0x214468c885b07f2 0x173c300860d10be 0x14645c38815061a 0xc3628a851d0fc6)) (q (w 0x33b452dc5b510bd 0x1f8c28a8853061a 0x216c2dd87fd0a3a 0xb5c700430d8a32) (w 0x179439e83f713de 0x1f8c46687311786 0xf043fd87590eba 0xd742bd853d1b26))) (q (q (w 0x32ec429855f169a 0x16d442f85d30b6e 0x20a4085884f095a 0xc342dd87fd10ae) (w 0x5fc31543f78afa 0x20541318b6d125a 0xbf467683e71306 0x214c2af835d18d6)) (q (w 0x1ff42db8cbb057a 0x1f8c2be830d0b76 0x15ee3db83f71776 0x15ec5a6c1db057d) (w 0xafa1fbca5b07ee 0x213a164ce9f0592 0x33b450d87e30f92 0x16dc40a885305b6)))) (q (q (q (w 0x21442da8d1d10be 0xc342dd87fd07ee 0x15ee22e8b2487ef 0x31f45c3c2171029) (w 0x217c2dd87fd061a 0x216c2bd88510b6a 0x85c42f430d87ee 0x216c2bd88510b6a)) (q (w 0x2f0e2dd87fd07ee 0x182c496828d17b9 0x1edc5a68bc3102a 0x28125e1c3f710b6) (w 0x48c5c38bdd8c16 0x15ec428830d1786 0xfdc42d85b510be 0x48e2dd87fd0f6e))) (q (q (w 0xfac1f98db51219 0x2ddc2fd8b851176 0x27c43af8173060e 0x21441b384a70872) (w 0x3cc42b882908ba 0x48c42a810b109e 0x5bc13a831e861b 0x4c43f180770ee2)) (q (w 0x1b9c085884f19ea 0xb6c08382390206 0x1ff418685b510be 0x1d94428430d8b76) (w 0x217c16d830d0302 0xc362dd87fd0b6a 0x9d4036831903dd 0xc7e0bf8bdc8633)))))) (q (q (q (q (q (w 0xc363db830d102a 0x296c5c387b7063d 0x1521fbc5bb0ffa 0xafc12d81df0302) (w 0x96e22e8ee5057a 0xc3412d83f710a1 0x5f43b8430d8246 0x12b41838dcd04f6)) (q (w 0xc3442d81231666 0x184c4a58613025e 0xfdc0c0885087ef 0x213a1fbc613025e) (w 0x243624d84b9088a 0x2a924a5c2db0635 0x215442d87e303c6 0x48c1fb890d061a))) (q (q (w 0x391442843f794b6 0xfdc22e8dab121b 0x216c09188550226 0x391442a43f7861a) (w 0x213c186885b0246 0x2c1a552c3f70216 0x183468e833703ee 0xadc552885112d2)) (q (w 0x7de40a83f70246 0x1f8c30981b303fd 0x12e44ce81e304c6 0xaec4298ea30a7a) (w 0x16d422e885f0b6e 0x1b9c186885b0f6e 0x42c4278103020e 0x2054091885507ee)))) (q (q (q (w 0x48c42a890d03ee 0x42c427830d10b6 0x9dc1cf412387ee 0xb6c2db8a1a83ef) (w 0x213c09185b510be 0xc3442d83f70216 0xcca15bc5bb0ffa 0xe7e0c3830d938e)) (q (w 0x1e440bc82db1335 0x1021fbc4a5056e 0x182c0518c3b01e6 0x217c3fe83f7102a) (w 0x391442d85b50b76 0xadc3c8842f10a6 0x5b46164041894a 0xbf4459876101f6))) (q (q (w 0x31c44a240a3894a 0x16b420d8251058a 0x17dc1b081bd05fe 0x10e446e84351242) (w 0x255445e88c911c2 0x3cc55586610cbe 0x28c15d82bd038e 0x1ff425288571052)) (q (w 0x16d442f85d30b76 0x1f8c15b879100de 0x215421785bb0d9e 0x2de2020c8530082) (w 0xbf413181ef1bda 0xb440c3833315f2 0x28e3db81a70fc2 0xbfe2af849b1235))))) (q (q (q (q (w 0x1f321fbc9af0cbd 0x1d4c3a686310e06 0x103c2d2853b18f6 0x7bc13182750ee2) (w 0xb6c2e981a707ee 0x14643048ced10b6 0x355442f8ced10b6 0x28c76743f78ffa)) (q (w 0x1ff41fb88150c1a 0x1edc2da85bb10be 0x214415b879100de 0x1ff21fbc8530082) (w 0x163c42d80a30b76 0x1edc765860d10be 0x1bc0208851085e 0x28e42982b70f22))) (q (q (w 0xd9c0518e2f1029 0x1e4403783f710aa 0x5d408f40a3856e 0xa4c40a87711d8a) (w 0x14f46ac43f78522 0x12e466a46138ba6 0x21541b384e51666 0xfdc0e2859c8d9f)) (q (w 0x14940e3855f0c7e 0x186c66a8b190c12 0xd9c07d84b90d9e 0x1e4442984f909ca) (w 0x1f8c0208851056e 0x30c2020c5bb0146 0x71649a8713141e 0x1f8c6ee804110a9)))) (q (q (q (w 0x11446e840418146 0x256c2d688688147 0x66e148819a87ef 0x2aea30dc19d0a21) (w 0x1b3e10c819d1136 0x87c10c8311155d 0xd9c1fc86628433 0x6740078d9a843f)) (q (w 0x226e1d984868f9b 0x13ac21684770bd5 0xd8c1c145eb8692 0xf2c4a2490d98ea) (w 0x25a60658e1a926b 0x31ca4cdc419084d 0xf5c1bc49af8936 0x286e062813087af))) (q (q (w 0xbf400488b31da5 0x10e44f8875f155e 0xd9c1098e5d01e6 0x1e1410c8add0f76) (w 0x1e1456e87bb0972 0x3c00480131092 0x17062e087aa8427 0x1a32552c3130431)) (q (w 0x294c36f43298652 0x142c30d851d06be 0x17e44a9855f0f8e 0x1bac37788e1137e) (w 0x2b74392816d09a6 0x12b417e83f9033a 0x3c00487d5155e 0x26dc642461b8026))))))) (q (q (q (q (q (q (w 0x1cec0d383b10eb6 0x40441e84771c9e 0x1b8435286eb0dfe 0x374c3678b0b0dbe) (w 0x1eec52087ef0f8e 0x1f544c480f30c36 0x15f455782fd095a 0x67400780090026)) (q (w 0x2a943d787cb0f66 0x120462985268c37 0x2a06540827c8d9f 0x132a367c3f90d9d) (w 0x3441fb4aa598ba 0xd2c2a188b6955f 0x170606885c0916f 0x272255dc47b18b1))) (q (q (w 0x6b44aa88bd0d66 0x11742288a408d67 0x2e52520c61b0f7e 0x9141388e6107ea) (w 0x2aac0f783870716 0xfdc062813100b6 0x69c3e587b3129e 0x1cb450787090cd2)) (q (w 0x1e14382874f117a 0x27fc3838963155e 0x1cec0c3834f0a7a 0x16e43db8a410b76) (w 0x186c3df85b50fb2 0x3c00480130dc2 0x3444ac86fc8f67 0x10bc20a80d51d8e)))) (q (q (q (w 0x3c00487cb033a 0x126c63147cb8026 0x61c215847709ba 0x1bfc38388e112c6) (w 0x1cec37e80d11db6 0x11442e885bb0a3a 0x1f6429e87cb0df6 0x16e43db834f0b6a)) (q (w 0x2430d87bf0c1a 0x1f1a3dbc013001e 0x1e141098d1d0a3a 0x1efc3d987a70f6e) (w 0x2400986e10c36 0x1244216461b801e 0x8642db861a8f67 0x174c41585868c37))) (q (q (w 0x3b6a3dbc53d0ac2 0x13b23e5c74d0e06 0x186c424495992da 0x186e00780130012) (w 0x328a4b6c4510881 0xe840b58d6908a6 0x186c1ca839b068e 0x29040b98dd69483)) (q (w 0x186c1ca839b0742 0x2b7623e85e89483 0x1792583c1330295 0x2eac36f4b198a86) (w 0x32ec38b851d0dc2 0x94c2fc86fd0abe 0x1bac37788e1137e 0x113437383f909a6))))) (q (q (q (q (w 0x131425684c10f6a 0x186c1cd83470742 0x144238bc3071482 0x1bf42af89cf1c0a) (w 0xc844c389610d22 0x144630d834704ee 0x13b24c3c51d151d 0x347c39d49cf86f6)) (q (w 0x23342db85bb0dc2 0x261c37e82530eb2 0x1bd42e985110dbe 0x375c4b6849b0b6a) (w 0xd1c1d083070e2e 0x290430d83950736 0x1bf428e85088a23 0xd1c2fc89530abe))) (q (q (w 0x121445b47178c36 0x14462888848916f 0x14446b484551091 0x186c1d0839b072a) (w 0x29061a38ca2930f 0xe6c1ca85111ad2 0x14464c3861b0742 0x13024c3cca71289)) (q (w 0x186c1d0839b08a6 0x186c1a38446951f 0x42c2248a8f0216 0x188a547c61b068e) (w 0x17925c3c0c9019e 0x14544244bc39396 0x142412f835c8a2b 0x1454295425f8a1a)))) (q (q (q (w 0x186c1a3839b04be 0x1cea616c1d90afa 0x16e437380d10b76 0x353429e8ed09863) (w 0x16ec39d8aab0cc2 0x1b7c616806f1862 0x2a3c39281c703b2 0xe6c12f85150dc2)) (q (w 0x2d642be861b068e 0x2a3e1fc83a28a2b 0x1b8414bc481052d 0x16e42db86f50dce) (w 0xe6c1d0876f0b6a 0x145437e861b072a 0xaec3878876985b 0x1bd43708c630eb6))) (q (q (w 0x25b42da85b70936 0x1bf42b082fd068e 0xe6c6168dd70a2a 0x212430d83a1072a) (w 0x1c0603787008a2b 0x1b7c6658bab0dc1 0x17e438b86fd0abe 0x1bbc47089bf12a6)) (q (w 0x1b9c1fc84d30dd6 0x12b40b687b5089a 0xe8408587250982 0x131428a861b0736) (w 0xe6c1a384c517fa 0x2aba28ac61b0742 0x1c5e068853d1b66 0x1c9438b87cf0dbd)))))) (q (q (q (q (q (w 0x1cec373810b0dc2 0x16e437a84470b6e 0x375c17384510b76 0x14445d383470a2a) (w 0x186c1ca83a10736 0xcca28ac8490a23 0x169c42647179986 0x69c34382cd1ce6)) (q (w 0x147412f46878a7a 0x1f3e2dc86e68f6b 0x14f4426c5b717fd 0x14547338c1a90ef) (w 0x186c1d083950736 0xfe46298ef097fb 0x13d41548bf4985b 0x242445e88cd10d2))) (q (q (w 0x344c6b44c31869e 0x1b7a61dc0c501a2 0x1bd436e8ced047e 0xe6c28a8c1b0276) (w 0x316630d83a1072a 0x1c1c61d896310d1 0xd3c63689ff1bae 0x1b7e3da86de9877)) (q (w 0x15f462c8ba71876 0x10542dd873b068e 0x2ff437e887701e6 0x145460d813b0dea) (w 0x186c1d0839b072a 0xe841ca839b109a 0x130c67847b58c36 0x22e46b4845d08ee)))) (q (q (q (w 0x31b40d387011bae 0x190462c8ba70f6a 0x16dc370853d1862 0x306c20a813b0dea) (w 0xe841ca839b0a2a 0x1b7c2dd873b0c36 0x30c43688cbf0dfa 0x1ed42db86e10a7a)) (q (w 0x15f409d84150dea 0xe6c28a8c1b068e 0x1cec30d83a1072a 0x30fa28ac7cf0b76) (w 0x3b744a246df8ac2 0x145628a88488f6b 0x34923d9c4590f65 0x12f4692484d897e))) (q (q (w 0x22e60b7893090ef 0x2bfa5d3c5671235 0x179457fc5a90b4e 0x40c08386fa97fb) (w 0x1dc03886fa9837 0x139470786889877 0x30460688c108d13 0xac42d585b11455)) (q (w 0x18bc0de4a27944e 0x25e2317c955119a 0x233450b497982f6 0x241c2124a1792aa) (w 0x7c2483c909117a 0x7ba0f8c06500be 0x120c26a4a2b8cca 0x8f40cb4c3f87e6))))) (q (q (q (q (w 0x373a0cbc2110466 0xf74055423384ee 0x31660c1823d8166 0x25e2142c285138d) (w 0x252a48ac3fb122a 0x129c10f494b84ee 0x128c1f58662843f 0xaac2d58b088947)) (q (w 0x1c2438286310e9e 0x47a4bcc53d19d2 0x2aaa62ec05f0086 0x2a332c06f0cca) (w 0x2b0a638c497091e 0x11cc09e4ac386e6 0x5241658150827b 0xea61d483588597))) (q (q (w 0x11ce304851f0ba1 0x10a416885ad12b1 0x256648488bd11d2 0x111253bc3ed14ed) (w 0x182426c4c73897a 0x39c3d94c758806 0x325e22d812a8f67 0x89e11482270565)) (q (w 0x346a651c5b50d89 0x4142234cc382de 0x31062528c409997 0x22ae26988ab1541) (w 0x1ede3db8b410825 0xb4417e8e9b0bcd 0x1edc1318339066e 0x3a023dbc5d30a7a)))) (q (q (q (w 0x2525a0c40b080a 0x2aca04ac3970926 0x2ace071818108ba 0x2b0c48e8e350ffd) (w 0x12342f28e810e9a 0xb4455984770926 0x14f42dc87fd08ba 0x16dc401893b0ba6)) (q (w 0x23845bb87fe9567 0x2acc2f387470216 0x174c2db88030a7a 0x62c0984ab39276) (w 0x9ec103876b006a 0x1fda66ac07b04c6 0x202a559cd1d1566 0x2c82559cab30af6))) (q (q (w 0x2acc22e8cf18302 0x9dc5ac89829567 0x1fdc18a8b53038e 0x1744304880b1a3a) (w 0x260e2db880308ba 0x3354101819f0aa9 0x71c4c187db00f6 0x20cc29e831516a6)) (q (w 0x11742e886091016 0x34743fb85b71006 0x260e49d8ab3100a 0x1c07180951cf5) (w 0x4c401780b29567 0x62c03b840f005f 0x3b943ed82750ed6 0x33d266ac26308ba)))))))) (q (q (q (q (q (q (w 0x9ec3ed876b0316 0x117466a880b04ee 0x1dc59e876a99ab 0x38c66a845d0262) (w 0x24e423b88030a7a 0x268259ec1810b6e 0x100c5594cd5860e 0x1daa551c6091546)) (q (w 0x1d8434b8cc31942 0xc1c551849b0bee 0x1f6c49c845d0ba6 0x2cf440581811dca) (w 0x259c25f8ab29547 0x1bca59ecaa3098a 0x16dc40187ff1c1a 0x2c0459e8d4a9943))) (q (q (w 0x15ec3ed88051942 0x183423b80051dca 0x131455189670fee 0x2b0c5594b3d88ba) (w 0x105457f878e9567 0x16e43fe8ab30ffe 0x202c29e847708ba 0x24e42db8803167a)) (q (w 0x2ace2628aa312ce 0x200c55987b71009 0x1fdc30684c512ce 0x202c49c85b71546) (w 0x20ac2c64967967a 0x54413c83fd05a2 0x14f403b80270ed6 0x117409885d301c6)))) (q (q (q (w 0x259c49c85b71006 0x1e3a415c0e30302 0x1d3438184ed0b5a 0x2a8e2e984ed859a) (w 0xd7c559c4430ffd 0x1fdc18a8ba50ef6 0x16dc401896719e6 0x260c28e88051272)) (q (w 0xba57fc82b0fb6 0xff4131876b0316 0x126c66c899d07d2 0x1ec40285d315fe) (w 0x14f441587db0a3a 0x260c2db880308ba 0x6044d4402f9272 0x117420a8ae900b6))) (q (q (w 0xbc4058519100a 0x16e43fe8a3b1306 0x2a6a415c5b70936 0x12fc25e8e810812) (w 0x18244b3882b0ffe 0x2aca415c02f1016 0xde43b582751172 0x33cc63a81e90fee)) (q (w 0x24e4002845d1056 0x1f6c4c1851912ce 0xbc40586091dca 0x7a62498e80805f) (w 0x1dac51d8a6b0fb5 0x254439d807100ea 0x6044f5812f01b2 0xbc41d85b708ba))))) (q (q (q (q (w 0x20ae2db88030a7a 0xbf41318b1d0bed 0x3bf24a8c3330672 0x9d445c49678ace) (w 0x96e2bd825a9173 0xbc415880b1076 0x3644f5402f9272 0x20ee2d88a1e9057)) (q (w 0x31524c1c1830ed5 0x348428049a98306 0x1024740450189ca 0xf5c2704ab38806) (w 0x114425f884d12da 0x138c25e8b4089c3 0x17840f4484d89ba 0x21360c2884d091a))) (q (q (w 0x39ec26e496d8ed6 0x2aca574cb011aea 0x2ace26e84e3097a 0x2ba455984bd03d1) (w 0x25b20f4c1871602 0x1f6c3798a3b14d6 0x16dc401853d179a 0x2ace22889390c1a)) (q (w 0x7a6228860d03d1 0x202c574c1870f6d 0x200c306880503d2 0x163a57fc9390b6e) (w 0x399c4054b1d8f56 0x201457f87ff163a 0x238425c8c6295ff 0x2cf61b58386963b)))) (q (q (q (w 0x25c438189cf11e1 0x273e27287470e9a 0xb4417e82f71671 0xbde2e98339066e) (w 0x44259ccc490d85 0x132c40186eb11c2 0x24e42e984810d9e 0x4444014bcd87f2)) (q (w 0x1bac46688e1059a 0x24e42e9883d0dda 0x3156032838a9893 0x444668880306a6) (w 0x232447083cf137e 0x201c3fc86eb0dde 0x11ec24183f90ba6 0x2812088c9391892))) (q (q (w 0x12b46b18c4982ce 0xa542d04ca18f56 0xfa41fd853b0ed6 0x12b40b689c11abe) (w 0x32ea2d0c7fd0902 0xdd46714cf38a32 0x233e46784ca99c7 0x182c5914d138902)) (q (w 0x1bce5e686f29647 0x1bca5e6cbcd0ff9 0x134a379c80d095a 0x4463c4816d0222) (w 0x1bc650855f0b41 0x38343ff8aef0f12 0x200c3fe8481069e 0x2c8c2db88050b72)))))) (q (q (q (q (w 0x24e4379880b0c16 0x1ff22d0c1e1101a 0x32ec2dc855f037e 0x200c29e85d30a3a) (w 0x12b466c41bf9272 0x14f40df880507f2 0x203449c85d31006 0x20342db85a10fb6)) (q (w 0x182c29285d0837f 0x1f6c0df880b0de7 0x20320dfc80d0b42 0x16e440645a18b6e) (w 0x1f2e3e58bfc9943 0x33cc2ce88050a76 0x120429282910c16 0x59c2964d1b9272))) (q (q (w 0xd3c68d855f05ee 0x182c65087fd0902 0x24e42d088030522 0x260c5ee42f7901a) (w 0x1eac03789c107f6 0xbdc49c84810fb6 0x1ff440685b71476 0x33ca296c4ad1942)) (q (w 0x287c40286c30d5a 0x11543ff84151c1a 0x16dc401852d0f12 0x24e465087fd0902) (w 0xbdc3ed81bf101a 0x14b620a8ad085ef 0x2f1a2d0c2710b19 0x287c16686ad8b5a)))) (q (q (q (w 0x260e4018a3b0a7a 0x6fc22684ad1799 0x270640682f71016 0x12945e6845b0221) (w 0x6fc1fc89c10ffe 0x44640682f71016 0x6fe57c828513a1 0xaf412a8e070e8d)) (q (w 0xb4419289c71612 0xff44a842558ba6 0x14f40df876b04aa 0x1eac2c78af91016) (w 0x200c49c81870ba6 0x20043068aff0b6e 0x200212ac80d0222 0x7a6406811103d2))) (q (q (w 0x2bfc0f48ab31015 0x44640681111002 0x4443ff84b904a9 0x7a66b284d48223) (w 0x187a12acc5d03a1 0xd12142c06500be 0xd8c6d342f78b86 0x62c6e4432586d6)) (q (w 0x254625689da868b 0x16b4220835f09f9 0x276e14a8dde9383 0x17da542c34b1509) (w 0xf41b845f38be6 0x132a01ec3830716 0x559c4a907d6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,58337533764408135539343493),(13,1333091880732368901),(14,56497869158019043824780075127055523860),(18,11363505130768278126597),(22,68916446482411162749247630),(23,1121520014354227252),(24,68916889132202542184530068),(25,3099161102320341663748),(29,3568522144864829722236675130468442409221259296),(30,99143944944950097314693188),(31,10551960982613844508679),(32,1121521665768611924),(37,15089819494550180372486),(42,972869339471618183),(44,109414158876807),(46,119996218156275477900427289),(74,8301958159063772708997),(81,1121528813467656361),(93,12544200348019135275027),(96,119859250946199),(106,761166616981053492),(107,8032745361071041046989189721571369),(127,14648255077280830210052),(128,12101573074643205824517),(136,12953485364),(138,869298644079419554),(145,1121512865716142144),(156,120406590783635),(157,16979255381),(158,121508518387858),(199,10920927384338698674193),(200,7969754636150751002757),(201,1135000021944164437),(202,131407076270254),(203,9445818460808271995045),(204,1116985623434682453),(205,1085495066498506915),(215,10773348923201055662084),(222,11363649245956354228265),(223,1153027618351874193),(224,68916741432133767631241316),(225,1026919682362613892),(226,5963283469650676715358920657526789),(232,1324083581899038726),(233,1324114368627269638),(239,1035923583082487942),(241,4612194981816908365865),(242,886464203846024866999950450725),(243,3800484190580992409622),(244,29319845686869884097708052),(248,1022569605905532871669146918921),(250,279803768539670353421751623705),(251,37783101291024319976538153),(253,18777495598732707710884520403459850289),(254,1657386792192319536),(263,1806001728584532012),(265,10939588632),(267,68725986828341),(268,1573027),(269,1080966726785761424),(270,309514328670750137590145556488),(271,4169428084752130506774),(272,2535576054278599099717986134999084),(273,102266259734690),(275,1387137825576951828),(278,1603336999258267693),(281,13577312605487772475433),(284,84122639843412),(285,13825794191),(286,7637744768020833730696),(287,92915846799445),(297,1720437186975481921),(298,88866378125544097398915097),(300,131957436039345),(301,1121528813467148438),(302,8117540287062320873620),(303,1080991469421576390),(308,990879888884990013),(320,277330607695589446404731625488),(322,1787965337627672585),(323,1139543209829220512),(331,4612194981816908390485),(332,115154353777909426801123369),(343,11363433067675876753413),(347,136903425990740),(353,1544761063218905096),(356,9187518998429048160353),(357,623988277804270929959900577932),(358,14020088513050473963612),(359,562997787881906201),(368,32947139582506186584784942),(369,869298644079460514),(371,16980385985),(372,103915996954786),(373,32039670540121858879045636),(377,9445872508950931841197),(379,117111680180356),(380,13134536697924198768681),(381,1135012671898681519),(383,210022761750653),(385,279808000370424893023302664236),(390,9445602264932655841440),(394,13245325257006199382081),(396,19647332235241384120156177),(399,1121528811319738521),(402,32040334654437557770166290),(403,1720443784716410942),(404,1445724207446810686),(405,69292256807205571728195901653097193508),(413,80273342496835),(415,188022797295683),(416,1022572326136232493918474911748),(418,8302007703607811686545),(419,896305396087570564),(426,2292187139941215097370564656316460),(428,11953940565911115702276),(430,131957436039342),(439,8296352310013454361379438493581316),(440,12027736550504854511622),(443,1661854653530554376),(444,126457663250566),(450,34155733486812333420478472),(456,15053020595190753755202),(458,923326993851793540),(460,7969714099905612619911),(461,932334193106534532),(463,9445746381771072979106),(464,986377388634980484),(465,4501514517374382506009),(466,126457663250575),(468,11953940565911451246596),(472,7748761916058974861475722618716196),(474,1207024626471903236),(478,534855084297983302557550846084),(479,1585320401323090000),(482,911161349783844494285801537584),(487,227056735150159),(489,37783101282028116039114769),(490,128452427041132916653998094),(491,126457864577158),(493,1616859344019447902),(504,34155954870289456265691158),(507,12544240880417660805140),(512,2271892347914856037619194541916176),(521,4612194981816908103728),(526,2535563671855190409825249164050436),(542,1085495069049036966),(543,14966907031),(545,1013431976379072665),(561,18135842811238431282331656),(567,1531276106215890964),(568,1891562427138105370),(569,1121528813736173784),(570,122608030015634),(579,262472305979671137239970709570),(590,1139547061073059940),(593,3579060206902641426454),(597,1585320400517718048),(616,279807093454717276362448961568),(624,77380439969836598321340576),(627,222108194734179),(630,309521886228293919864236187716),(632,10957820895027448496164),(633,4612122914324513988628),(635,9335137996365947764900),(640,31133566412668950641164313),(642,1049465721267609750),(643,19647258394216945212899348),(647,15238055567002373464151),(648,9187446902900583858289),(650,80273342496881),(659,1873550777609060432),(662,436899747228983321),(666,876630),(667,279807395833728110513388732462),(668,972894630453649558),(675,1387154318989631524),(678,13429734148748914294828),(679,13429788193594314162220),(680,307042076882518952194490089516),(681,188022327492615),(682,34156213174254881670037540),(684,188022595969049),(685,548888),(686,633901471333153050184327495884),(696,13503521126143398363182),(697,8486502191785355886791),(698,7181443097),(700,136897519493157),(701,1121528813870391449),(703,4612194978517433884692),(708,911213333594141958286417928200),(711,132506252222626),(714,193521630584849),(716,2535563670042060196053857889386549),(717,131403384930454),(720,13577312604387119833129),(729,1878068121400131634),(736,1139500321626857493),(747,1711436585125773371),(752,77379554463065167384281233),(757,7707850503865366739109016880250917),(758,309521886043794948980335935524),(759,14020088505352482988085),(761,115465919339359775612452942),(765,436896997979987990),(767,1157564209166024768),(771,1720437186572705854),(775,19647332235236435579535368),(777,4612194980714980483097),(778,31133418946815949248544848),(779,626472622134718654160500687036),(780,34155733495837676966060064),(781,1335409),(782,1751958533056086060),(783,1787965337157812228),(784,4612100396326377136148),(785,1823994134176776196),(786,1842008532686258180),(787,8458398706495536186236740628414484),(788,15385147558008749203476),(789,7674638263316085088398),(790,3481897),(791,126035128835757662777286697),(792,3547445),(793,3449113),(795,3481873),(796,3514641),(797,3547409),(798,277332120402588641210264829996),(801,1445673074249859080),(803,3514649),(804,3547417),(805,391859901187923993),(806,3350811),(807,1860048775423967270),(808,3547423),(809,3252517),(812,3252519),(814,3350823),(817,29319919505397767626555414),(818,30527332484809677464608790),(820,3547433),(821,1769972931565568044),(822,7121258459652959781012),(823,1783483730447679532),(824,307041169819187842248950251586),(825,1080990919531241622),(826,1842030525603495980),(831,227056064061505),(832,2150190453584585897409895756611588),(835,37783101282031963524636692),(836,108210667235642776568061984),(837,9445746396616225054880),(843,3547457),(844,3252549),(845,3252551),(846,3318085),(848,218259904036963),(852,37783101282018770190213128),(853,3481929),(854,1715930838434734148),(856,14942340130748496445506),(857,15385071001762416197637),(858,14610298737421724516418),(859,9445854489604888641688),(860,124826092304153396034289690),(861,126035128804232467466305562),(862,129661795582611912733114394),(863,3318109),(864,12987985061900783452168),(866,16980574308),(867,4612194980716792684626),(869,4612194981814492069920),(871,4612194980717128302677),(873,28412671639275495575904288),(875,37782695435645196773670965),(877,126045569787484474801012786),(878,80273342496875),(879,1612350795918622807),(880,1026900988382969956),(881,127558852329583),(883,954843394345042004),(884,864771401797632064),(889,1121528812863496361),(890,1134987379439861884),(892,1080944183911415920),(893,963850593599782998),(894,1035908187637710950),(896,10330559516385485201430),(897,3449189),(898,3481957),(901,31133566489239492101455880),(903,3449191),(904,3481959),(907,115461861375460918388826199),(908,562997787680620609),(910,2271899778577775274351287710793772),(913,348491185592990003398932198676129231609876),(914,684627416702812184),(920,3481969),(921,1008886589873487968),(924,1860053722890649650),(925,810728206269186100),(926,14020088513050473570349),(927,9445746381769931915410),(928,118207835963539),(929,2292187139941215088357867306467372),(930,15385039458423552778281),(932,1715933587817988144),(933,51177427936563469212387987540404125700),(938,3137845),(939,51177427936563469212387987541813526534),(946,53330676514869),(947,1026915284316102793),(951,136354073264332),(957,1612350795918647383),(961,15053034108739421585474),(966,1878069770868924493),(967,37783433354955438108090450),(974,4612194981814492168240),(978,1035946675980648595),(980,62128246087728),(982,60479649620016),(984,136349710737540),(985,123709353918617),(986,4259943248836475756883808318666123194986348588),(987,77378373619193386508279909),(988,2398355975300804935697),(990,14021128846212858257453),(992,32039855025580842439712786),(993,28412155116929533650141204),(994,14021056788617746849869),(996,127008022798489),(997,4612172463818771497045),(998,127558852722851),(999,1121476580557750356),(1001,123314344747336099095494722),(1003,13134545706772720951337),(1008,4612194980714644938793),(1015,62129319952471),(1021,127558852591785),(1028,36876406926329292692013126),(1033,13577366650332836798481),(1040,277331515939669825596911108140),(1045,1121520012542263443),(1046,83572547723273),(1047,119998505593084561080893444),(1049,1080990366486618164),(1051,756688860172288040),(1053,1531279404817883187),(1054,1585329197751697495),(1055,130857454854313),(1056,1337631218984419376),(1058,34156139337704901708029969),(1060,136349240836228),(1062,77379554463065165572218932),(1068,107599010140683813456879657),(1076,1531279404348096532),(1083,1013430327178879111),(1089,7748182557097831983063236356816940),(1094,1387177408666705956),(1099,1720442134777831503),(1101,269902968640626434002379194434),(1103,15385039467769401614361),(1107,1540287703718486098),(1108,2892073),(1109,29319919473851127208026134),(1110,29319919527889374464344072),(1111,12148121733),(1112,103366241099909),(1113,210015110283326),(1114,1540282755446382614),(1115,14021056788619625930829),(1116,562997786539532305),(1117,210013029818430),(1118,3416421),(1119,3023205),(1120,28412966809682178847457288),(1121,463924093771915289),(1122,9482761497890326970464),(1123,11363577188362718978073),(1124,3383639),(1125,2810185),(1126,3416445),(1127,37783433305411993916276796),(1128,37783433354953239219109968),(1129,37783433354953239219109920),(1130,37783433323428041827393568),(1131,1720442135448969278),(1132,8117549265121833009292),(1133,2810137),(1134,1540282755446104086),(1135,1531274456680013844),(1136,3383679),(1137,3137917),(1138,563000536795168828),(1139,3121521),(1140,15384967400829514850329),(1141,227056533880894),(1142,1482876),(1143,1157562001754161216),(1144,1612349146651205702),(1145,3800484193329906098198),(1146,3121473),(1147,2271904730338006202848682145497134),(1148,4169459615996836446287),(1149,3137889),(1150,1724931989905735712),(1151,1544781406935744532),(1152,176479804309566),(1153,3121461),(1154,9445602263833278513314),(1155,15385039471619370156068),(1156,3416405),(1157,29319919527918515348176916),(1158,13209345994085242626116),(1159,194071185047614),(1160,3137895),(1161,3514721),(1162,29319845619331283923763217),(1163,1445708813008764960),(1164,250083535267882063511752671273),(1165,210015110414430),(1166,3449173),(1167,25692699239112873404039188),(1168,14094852763866106617878),(1169,1228863),(1170,29319845709414273399390228),(1171,67076719509569),(1172,210015110414398),(1173,250084442072927238925756735520),(1174,106114416132246),(1175,1445707163271602198),(1176,562997786539589664),(1177,4237626170582651432904893260144566382616428548),(1178,2150170653798176453410861072367660),(1179,1000352269977598010409617891360),(1180,136901278269492),(1181,16711122996),(1182,9445872508951536042172),(1183,16980574292),(1184,2072660),(1185,1080943079768596521),(1186,262470492037476332793191841836),(1187,2072628),(1188,136349105725449),(1189,96718677764131257546350633),(1190,6973432271944817221673),(1191,1531292599561445461),(1192,210014103674945),(1193,1720437186975481918),(1194,3416373),(1195,2793781),(1196,69291202203611429227845843461616115732),(1197,3726683702385613021204),(1198,104465350074518),(1199,3137857),(1200,4058707070319363227680),(1201,3514709),(1202,9297843613625530097688),(1203,20771479621279251839931340023090495532),(1204,14647097636781151133702),(1205,7895931627206777421888),(1206,77379554463065165571457040),(1207,1013428673683046536),(1208,3383655),(1209,2941285),(1210,8438054357573125825351774252695593),(1211,210013029646387),(1212,37783101291044111051563044),(1213,1531270607113969684),(1214,1819512527466643500),(1215,4612194985664729186352),(1216,4169459608299785142320),(1217,6896583820305756195725442808455220),(1218,10957789352236864012308),(1219,487303126926414804873430394193598350737452),(1220,1335446),(1221,115464959982556156892053566),(1222,1153060605781213337),(1223,102770058275970783923052564),(1224,37783433282875301464145940),(1225,208915598639164),(1226,972861642219094161),(1227,1873559574641508400),(1228,209465354469438),(1229,1531274456545263635),(1230,4612194984565821653040),(1231,33249260383959851418828825),(1232,4612100385331395133472),(1233,18135842865286575351300104),(1234,124834577819939200553312288),(1235,3579082729299831341076),(1236,1153054008711544977),(1237,188023401308247),(1238,1540284404713799750),(1239,118761684983879),(1240,70617752574672206583436846660133158978),(1241,12987070831177568526401),(1242,2951794321361308139528),(1243,3449175),(1244,3137879),(1245,2150098845719447346883892655210500),(1246,175928370536496),(1247,3449161),(1248,108207052182773762571952211),(1249,4169401060404446363656),(1250,3579091732649788833800),(1251,106115557081250),(1252,11363649242107861958661),(1253,309519165997544756919495245870),(1254,3579082725450399875080),(1255,14056914439506230026321),(1256,9445602263832338890897),(1257,1711498158918287420),(1258,37783433305410893599178784),(1259,940942028867029695485570416676),(1260,3579082729299831734292),(1261,9445818439365111021713),(1262,2793801),(1263,75264192587187691981635608),(1264,193520556703769),(1265,1026926273861558336),(1266,4501442454832206561312),(1267,15385071001765033975876),(1268,1724931989905834064),(1269,1121520012542263444),(1270,4612122915425703395350),(1271,4501514520122959978537),(1272,3514711),(1273,10920927384338698674214),(1274,4612122915425703477313),(1275,1711436585461653596),(1276,1531278304836354068),(1277,19647332235247982129446932),(1278,210014908981310),(1279,13134568224770857803817),(1280,1585329197751713824),(1281,1585329197751697440),(1282,1153054008711332000),(1283,37783433305411993916112928),(1284,37783433354935644885319712),(1285,1261030437799796756),(1286,14020088513050473668653),(1287,3514697),(1288,34155733378734739530481672),(1289,10920927384338228887577),(1290,10920927390935567114248),(1291,15385147558008749203492),(1292,1477224662940590105),(1293,972865490711019541),(1294,1117016417277452433),(1295,1531279404817883218),(1296,515041393876433066745964642444),(1297,3121493),(1298,114860497212360430753120276),(1299,37782326446705681499455508),(1300,136903559774294),(1301,14508622630536774728990728),(1302,3726625144595810787353),(1303,99512312209433),(1304,436899744141484052),(1305,1333091880732508185),(1306,193520556802080),(1307,136900472766504),(1308,1477219165248233497),(1309,1026919676791791668),(1310,4612100396326712680473),(1311,14020088513049064480837),(1312,65289927088808932613865604),(1313,180327491051587),(1314,4169401061503958286368),(1315,3579082725450534387744),(1316,1531305793096949828),(1317,783720904035360915),(1318,37783433354950489835978772),(1319,18610530701354691351287750754771795977),(1320,12101573072442370629639),(1321,12101573072442370629657),(1322,1585389670891225120),(1323,940942028867029695485570678852),(1324,34156213174251582665654304),(1325,136903425753172),(1326,1477236208819634246),(1327,1261083214357930004),(1328,10921224648302719737864),(1329,1135032458006888515),(1330,8117414157133347430533),(1331,188023401275417),(1332,15384967400829044949012),(1333,508966136084504593),(1334,1585329197751713884),(1335,11363577184513824161817),(1336,2695449),(1337,1481701871268823048),(1338,250089580561107947760893739028),(1339,307043285808320561773151920194),(1340,62128246087688),(1341,19647332181198187853430801),(1342,4868332964281207526567476190085256),(1343,92368640614409),(1344,262462633281657466569179332624),(1345,27808430103891370167156756),(1346,1531277205324841037),(1347,1540284404713824326),(1348,29319845718424221567590425),(1349,516119),(1350,15975263202941212065817),(1351,549501283859177497),(1352,193520556802128),(1353,1612349146651058246),(1354,19647332181193240051105812),(1355,3579082729299630407712),(1356,117661570228358),(1357,9445854485756329459865),(1358,250079908047615781915729231880),(1359,1445673074249875464),(1360,1261030437799796758),(1361,37783101313562111336161348),(1362,29319919527918515213860884),(1363,10330415394599735599109),(1364,1040437078246555688),(1365,10920927384338228887560),(1366,4058747620860099018790),(1367,12544240880417660805145),(1368,1720442135448969310),(1369,193520556802127),(1370,32039855025575894637199399),(1371,3579082729299630366742),(1372,12886466733),(1373,1711436585126076507),(1374,187472101801992),(1375,1607853794636169276),(1376,4612194980716322717732),(1377,1040455223477985487),(1378,1711436585126060123),(1379,1013430327178879174),(1380,118761685827731),(1381,13135613059885548470292),(1382,136353871487108),(1383,15385147566807594008612),(1385,3468402264857574031380),(1386,1535760461839237140),(1387,102767107247278954608328724),(1388,12138101729434332725256),(1389,24181099080591836279111688),(1390,14020088513048997437500),(1391,1630343),(1392,103366240018453),(1393,33551491928950896100589612),(1394,9445602262733632585873),(1395,1860043277261791270),(1396,77379554359432891622809701),(1397,12987016787981905698841),(1398,15089828501747556081668),(1399,1035946675980796057),(1400,56494725401866776300593043830074408966),(1401,1711436585125765173),(1402,616563963479319867583623577648),(1403,196820165517379),(1404,1153027619291414688),(1405,1612356294147891270),(1406,1607802660835196936),(1408,77380144799408473029337248),(1409,9445818456959042035872),(1410,9445746396066469306528),(1411,990895282853150747),(1412,14020088513050473963580),(1413,15238051027663786270742),(1414,127001042673703),(1415,210019539722334),(1416,138552827412575),(1417,6493974569610130817105),(1418,1049457474862907545),(1419,1359895),(1420,14020088513050473889869),(1421,1540282755446358055),(1422,1860055373164896343),(1423,1000289707808124493122297569312),(1424,972865490711134341),(1425,1121528813870317761),(1426,1121528813870391512),(1427,140750441799840),(1428,9445818439364976591008),(1429,15503704239),(1430,1477242806694608904),(1431,1724930340168572950),(1432,14429765785),(1433,1080990368634101844),(1434,1080981565830127687),(1435,4612194984565083340848),(1436,187474920718398),(1437,1477242804748034056),(1438,1477237307189821447),(1439,1477234008655208465),(1440,8302016732799110881332),(1441,8892344059559182352544),(1442,15503376519),(1443,1135032458745126981),(1444,7895855044022208176169),(1445,563000536795193404),(1446,15503581334),(1447,1433750),(1448,4169428069906106163208),(1449,1612349146651205670),(1450,11141300287),(1451,14094924843451652300894),(1452,1359935),(1453,1153027619224289430),(1454,27808430103891370167140360),(1455,72846082459336082153635976),(1456,1612345298226176038),(1457,549486988798468121),(1458,562997787680579606),(1459,680112269048823873),(1460,8855121781692070961176),(1461,9298239956233342033961),(1462,8855391997672062066729),(1463,6494006103054195196039),(1464,8855464055267173736489),(1465,1080943082923106385),(1466,1080969466973855761),(1467,210015110225985),(1468,210015110225982),(1469,126037453485803870320500804),(1470,118210788769887),(1471,15384967400829514850324),(1472,5679589725277450111145773069705236),(1473,1117012568047149199),(1474,210013231210558),(1475,14942245541958624911366),(1476,1585320401255964704),(1477,11806425149670160670752),(1478,1261043631469527057),(1479,136349642924065),(1480,3023129),(1481,1116998822943662096),(1482,517249969098023311461261407400700556984364),(1483,4612122919274463871008),(1484,436899197338763296),(1485,1261054627055607827),(1486,1531277205727518788),(1487,250089580634885928402423152660),(1488,307041169708493863709275947074),(1489,1333091880732491801),(1490,1612350795918647366),(1491,1720443784716337231),(1492,4612194980717128228946),(1493,12101519022650443505689),(1494,6494033124651959435400),(1495,25636356155),(1496,25636380731),(1497,1896075923175292966),(1498,3137817),(1499,14130629332913497522198),(1500,13134644792563942072388),(1501,15503532182),(1502,12987070831176964505632),(1503,209461327659033),(1504,1711436585461653564),(1505,63140865403075485556377005533702864942),(1506,1711436584052031547),(1508,210014908588079),(1509,126457663250599),(1511,193520556802073),(1512,307042983687519092713074475052),(1513,13134568224769045602309),(1514,14610379814311725465649),(1515,195720251220004),(1516,1540278906014343187),(1517,10920981420936351916049),(1518,1121528811319738528),(1519,1612345298225864751),(1520,309521885785499986357414895657),(1521,1603340847884836932),(1522,9150557926050648735878),(1523,10957820880733260390441),(1524,63472786966907651102848931733105393708),(1525,1603340847750348851),(1526,3579091724401505501201),(1527,30528992813381748808515604),(1528,1265563178176782358),(1529,1441220604597854240),(1530,114861087508179586625601596),(1531,1477234009393643528),(1532,107599010086635118155767844),(1533,1477234008655077393),(1534,14020088505353087189077),(1535,1026940575633997924),(1536,18135842874288826065534996),(1537,14508622630532926236950536),(1538,14508622630536774728974344),(1539,1261060126694121492),(1540,6003845802397697481859374094794756),(1541,195720251220053),(1542,210014103388219),(1543,28412966877236173258014740),(1544,28412966877251568299933721),(1545,1589788262325731336),(1546,14905446628855839596585),(1547,130857454854319),(1548,132506722295983),(1549,963854443031330902),(1550,3579091732649654616072),(1551,19647332181198188725927944),(1552,1117014767875842180),(1553,1724914395572043808),(1554,13208332681418425835527),(1555,4501428928088392564768),(1556,1531274456948449348),(1557,19647332235236435579551764),(1558,4612194980717128228934),(1559,2951785314162053398536),(1560,126035128867287809649164341),(1561,1607807609510068232),(1562,886432171481282684980134993958),(1563,1153027619290603581),(1564,7674638256168252850309),(1565,7895895594564756512854),(1566,1445738495661514760),(1567,1585335794821341216),(1568,4612122918174616682528),(1569,563003285909766176),(1570,14942340134597927993410),(1571,14610298741271156064322),(1572,1153054008711331873),(1573,1153060607593291885),(1574,122060219670551),(1575,29319919473846178935898120),(1576,1040450275608019079),(1577,15385147569556373119061),(1578,1477224662806241285),(1579,1080983771162443888),(1580,7637821338010592051336),(1581,1715907196182986784),(1583,1612349146651205719),(1584,29319919527918515347783700),(1585,1720443784716410974),(1586,4612194981816908390441),(1587,4501501003276764282912),(1588,2941249),(1589,131957436063918),(1590,37783101282034714451288105),(1591,12987985061900917964832),(1592,121510330744965),(1593,1013430327178879126),(1594,75264524615086170844102863),(1595,62129319837763),(1596,115465624150921100168511526),(1597,14020088513050138124341),(1598,1121528813937426625),(1599,1585320401456799761),(1600,4612194984565821636688),(1601,1153045212618367138),(1602,59157582676319694354885823030234365956),(1603,995364242964594748),(1604,972895727750684820),(1605,4169428079251954999304),(1606,126457663250569),(1607,8486515702584237539465),(1608,31133418946813199999303688),(1609,9445746396616225063105),(1610,29319919527919614859411478),(1611,9187437903399185727636),(1612,1540298698834763798),(1613,927850935987912838),(1614,122060287959193),(1615,7969808679346279424133),(1616,14295662644),(1617,2072676),(1618,37783101282034714920910880),(1619,1612350795918622799),(1620,34155954870292205112139808),(1621,34156213124709237045723168),(1622,30528956027997586645581844),(1623,972865490711117959),(1624,15089945617330784911409),(1625,6493974569610265034833),(1626,9445818460804647592017),(1627,15503704233),(1628,756688860038086696),(1629,1121527164670107745),(1630,3800484194429753286741),(1631,1540287703248683030),(1632,720660063086321797),(1633,1441187619047546897),(1634,30528956037008634526974032),(1635,1540287703718486038),(1636,1657386792661942317),(1637,972895730300821651),(1638,12544200348022960726041),(1639,1720437186371412047),(1640,56826646987983072070380302455355416580),(1641,66796878212911997838311504),(1642,563000535318757408),(1643,1724940787072729168),(1644,4501514520123564343376),(1645,3800484189481279455252),(1646,1477242804748099601),(1647,1121528813937500376),(1648,1080991469421314214),(1649,127008090284167),(1650,107606942218116409841975316),(1651,1531279404817883156),(1652,1603340847884836900),(1653,4612122917624860639254),(1654,4612194980714980483113),(1655,233650919079944),(1656,1013428673683046533),(1658,972870438983245957),(1659,1085495069048955078),(1660,1387141674135879699),(1661,3468280652822080651284),(1662,8302034753247350751377),(1663,9335137992517187502225),(1664,972895727280791687),(1665,8117288049746174320701),(1666,1603343596529541197),(1667,15385147574503101579341),(1668,1013428673683046421),(1669,136350783955029),(1670,169882734673982),(1671,1607818055877165076),(1672,118761685901462),(1673,37783433305411993446514748),(1674,36875853429412795251048468),(1675,12986944723789992796192),(1676,972883632652992660),(1678,1121523865665151129),(1681,175926222913561),(1682,122060287959175),(1683,1819512527936544812),(1684,34156213174253781957345348),(1685,8301994206003069091976),(1686,1013428673683030152),(1687,1261025489527685137),(1688,12987016787982039588881),(1689,1585355586030780508),(1690,175926223011865),(1691,30527332525343723378384916),(1692,1121528814003601508),(1693,9445746397715736690893),(1694,1657386792661819409),(1695,972861642218151945),(1696,13577312605486631624745),(1697,901327947572999531092253442116),(1698,4058720597062372016160),(1699,7674768869354546274440),(1700,8892253978219376681096),(1702,15385071001762416369684),(1703,12101573072442370629649),(1704,562997787881906198),(1705,17614096554156082120668583234478899241),(1706,2072663),(1707,126035018141776923609833493),(1708,4612235516959917514777),(1709,34156213124710336557350944),(1710,12581165902559571255337),(1711,4612172460519766794272),(1712,1135026966690889852),(1713,4612181467719021535264),(1715,15385147560759206117436),(1717,14020088513049064284205),(1718,193520556818449),(1719,77380587377115861690359832),(1720,127008962560169),(1721,1153027619291414673),(1723,14094924823110015828030),(1724,34155733495824480947347476),(1725,61147003104704680988997221355635703874),(1726,1603336999258464292),(1727,14429790343),(1728,36876406926330942429200416),(1729,210014103625815),(1730,869299194305052817),(1731,30528513261094473547677716),(1732,7969961801733610061959),(1733,122113314206249757130006560),(1734,1715907196317302832),(1735,1720497661390233703),(1736,1013429776952729733),(1737,1720443784515035223),(1738,12544348973408069525524),(1739,3579091727149680435208),(1740,1585320401457225760),(1742,6003873049170070558240544252821510),(1743,2150175605558518084890695901233196),(1744,119311306506264),(1745,732949363068061302342146899973),(1746,1044962121505644678),(1747,32039855016569794759639046),(1748,484580037223544979833145699940831188074540),(1749,1121515609998917656),(1750,9187559531922454118424),(1751,136349710721158),(1752,8117526762517664243845),(1753,12581165902558564524052),(1754,2515281262251981731508037960171586),(1755,8412679160296561352741),(1756,262463237744553761983627837444),(1757,1612345298024448007),(1758,136899399221272),(1759,1540282755446358023),(1760,1134986279256858705),(1761,67405252188283597323616392),(1762,14130669886753909030948),(1763,4169428086951623770150),(1765,32038674249289998237229062),(1766,4169459609949992108080),(1767,1657386792662081584),(1768,1121528813467664553),(1769,1121523315170943127),(1770,136904701558953),(1772,262470492037476332790507159556),(1773,1477228511902687300),(1776,11363649242107862130708),(1777,67798376576657329583401236832008650818),(1778,1044931881915957381),(1779,53171412006145085557749886066492489732),(1780,13503521126143398363185),(1781,141304224686144),(1783,188022327492633),(1784,8117540287059636330629),(1785,479138177930515798609600180125229056884768),(1786,1153058409375604951),(1787,1612356293946564646),(1788,13134536681430517702697),(1789,7748189990480797316851808493584428),(1790,1387141674538803220),(1791,1333101226581327889),(1793,10920927384338698674184),(1796,972895727750684808),(1797,13577366650333441073200),(1798,3800484193329906098217),(1799,1612345298024652847),(1800,1531274456545263621),(1801,446468079719961639672241948649216935002116),(1802,13577312588992682000429),(1803,9187491977934352736390),(1804,13135613059886018633764),(1806,15089914069593136472110),(1807,2150190453584401461496005454520324),(1808,4612122914324849532953),(1809,262472608284849956897687650308),(1810,29318849481633907656146969),(1811,13134545706773861802025),(1812,11806353092076257017881),(1813,1711436585126027349),(1814,13134969048988199067689),(1816,14094852772111974023247),(1817,1567320846489067599),(1819,118761685573767),(1820,122113314174702019414401056),(1822,1261089810957910024),(1823,14020088513049668362285),(1824,1918569482702643314692),(1825,89471357796387604540751878),(1826,62129319977047),(1827,1441187618040913952),(1828,61147003104702565368812895754579968066),(1829,202326246514768),(1830,1153027620231053345),(1831,8412706195644597207193),(1832,1657386792527601711),(1833,1711436585125814331),(1834,210014103650351),(1835,32040297616812779986280454),(1836,869299194305052825),(1837,127558852591751),(1838,12953419926),(1839,15089733919008555704326),(1840,1657386792527716423),(1841,11363487112520941248532),(1842,15053097165180512075842),(1843,7584145495),(1844,12986944728737795006487),(1845,210013029638203),(1846,14610330271413866733609),(1847,119688268305299409180672066),(1848,16979787800),(1850,128452537753131901211975688),(1851,1477228511097069575),(1852,9297848146915528573052),(1854,9445746397716005126289),(1855,14905446628856040955950),(1856,981897982156111924),(1857,981897982156013608),(1858,1153027618821652633),(1859,8264952076524132671509),(1860,1603338098971279396),(1861,8855247886883912065045),(1862,8412399899736201928725),(1863,8412526029114077519893),(1864,7969754636150751002769),(1865,13134644792563807584292),(1866,131957435982015),(1867,1008890439170834528),(1868,2150158270771006118245676999983148),(1870,202326246514785),(1871,1121514518004048022),(1872,76170628652454438862200956),(1873,106115691282594),(1874,13577312601638340788271),(1875,6936846556150277352345194207944727),(1876,16710983780),(1877,15089819494548301324294),(1878,1720442135448633391),(1879,1013431976379195590),(1880,3948067158065498464297),(1881,8195039380925048224413741102932021),(1882,16980295766),(1883,14094285368042250748014),(1884,262470492037476332790977060868),(1885,881516075078384004131841277972),(1886,105562780213273),(1887,9297848145815211638908),(1888,16980574422),(1889,815247201072857241),(1892,415996215878051665405847584900),(1893,2072790),(1894,16979877972),(1897,1121480429989298300),(1898,680112269048848449),(1899,10920927384338631565337),(1900,1878060425154437188),(1901,1603340847884836949),(1902,14094969864054763257903),(1905,1657386792527716400),(1906,1121528813467279513),(1907,1932099771653857362),(1913,1013428674756812933),(1916,563006584109310017),(1917,1387163115082653716),(1918,2535563671855448907461402672087084),(1919,2251602508857063349096448023543861),(1920,7121298993149788831904),(1921,1135000024897257574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695665 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b4606782eb0849 0x14b257fc10d057d 0x3ac6f8452d8902 0xd7c24d89c4978f) (w 0x1cb25e6c447088a 0x204c29e8c5d9db2 0x1286250894499e7 0x346e25e84bf1d01)) (q (w 0xe1a68fc1771a5d 0xfac2554c4d989a 0x22f44668bf48957 0x986130835c9a43) (w 0x31762b08c5d0b0d 0x60400380e30129 0x200c29e8eba812b 0x3392697c8bd1212))) (q (q (w 0x22f4484834f0a7a 0x94c4888ba499cb 0x349c1d986b09223 0x17d42f385e9096a) (w 0x23843a98d831236 0x352e2e9867d0c62 0x213a4d2c4a51349 0x323422340418082)) (q (w 0x3e430f4c8d9a22 0x9842854d6581ea 0x76c2cd8c1684c3 0x166e28a86f883b7) (w 0x1f4237cc3751cb5 0x2a7c5c5461b8c36 0x2a7e0838b448fa3 0x305e06f80ed0b35)))) (q (q (q (w 0x35a63c8813b0f25 0x35d63f1813b0fc9 0xb826cdc16f0ee9 0x103c73e42e1858a) (w 0x134c23d8d9e9b93 0x2b226cfcd99099e 0x2b266bf810d1936 0x35fc5dd8379088d)) (q (w 0x2b46568842a9937 0x375e45982511235 0x186a56acad50851 0x42c60d419b8336) (w 0x2576187895c9837 0x299200bc215002d 0x125467f4a6582fa 0x37760858e9e99ff))) (q (q (w 0x154267bc51319ed 0x41c6c445518a5e 0xb8629782e09b13 0x128a31ec5310c79) (w 0xd3c48344a386c2 0x20be19f882e920f 0x3fa53dc27514f5 0xeac6da40ff867e)) (q (w 0x7c603781f09b6b 0x32120bdc17b1229 0x3444ac433f867e 0xec65eb83b0922b) (w 0x2cc0568257013d 0x12e45978b78815b 0x1e8c068880e84af 0x2cbe005859a92b3))))) (q (q (q (q (w 0x1ca41c884af0be5 0x257c69a47299cca 0xfcc68b495f96ee 0x3a607482b4990b) (w 0x345e03180cf0239 0x377e09d85bf10a9 0x136a6f6c5510b09 0x21926f8c405097e)) (q (w 0xc1c6134ddf9bbe 0x381648a86409c03 0xb0258cc3af1631 0xb1431e42c1821e) (w 0xe241d483869c0f 0x386e2db88888753 0x139466d85b117dd 0x2b6466e4bef81a2))) (q (q (w 0x6143c04ad980d6 0x38be068816715b2 0x1a2c27184bd1d41 0x105423b886f09ba) (w 0x2cf226ec8690856 0x243435a82eb050a 0x2b259ec4170832 0x2b1c6c88d61011a)) (q (w 0x32fc43784e106f2 0x1c1476d853f167a 0x1b2446489710d56 0x227403c84dd0d86) (w 0x13942e485cd1096 0x344444851d1126 0x2d1c29288a31c5e 0x24ec2dc885f0b6e)))) (q (q (q (w 0x320c413408d800a 0x2343c08ad902ea 0x16dc5a385c90fb2 0x24ec06885251146) (w 0x472046c5b910be 0x5d60358cdd14e2 0x13846bf8ac90a21 0x228c28e85c90b9a)) (q (w 0x23fc65f44dd8a4a 0x137443744e1882a 0x34471784e1011a 0x14944518bef035a) (w 0x217c5a3851d1126 0x24ec2db88890b72 0x17346888c9a811b 0x21ba26ec08d01e6))) (q (q (w 0x23604684dd01f6 0x227426ec23f10dd 0x25ba2e4c5b910be 0x14742e685c9191a) (w 0x144247fc08d0f46 0x173408281091de6 0x2343d185251146 0x217c44e84dd11fe)) (q (w 0x33d4769408d8b72 0x256422e818109bb 0x1fd42dc885f11da 0x137622e84dc8b9b) (w 0x2a0c61584771a05 0x434288816b060e 0x23140ba87811afe 0x114404684c50ba2)))))) (q (q (q (q (q (w 0x16dc5a384e110de 0x13743d185b910be 0x13762b9844082eb 0x11440ba88ef0ba1) (w 0x23426284e110de 0x16e442f85b7168e 0x1446270886e82eb 0x217c2db8b4708a2)) (q (w 0x144442f45738b72 0x38bc0c087a28a23 0x217c49d84c5118a 0x5d42b985d10b72) (w 0x16e442f85b7168e 0x5d62e687f5011a 0x1e8c5a3810b0a21 0x17342dc885f0b6e))) (q (q (w 0x2d4c6348d228a23 0x23140e382630ac2 0x1744101820711de 0x16dc44484c50ae6) (w 0x3c40148035011a 0x5d405e85110226 0x17343fa85b911da 0x32dc6e88260806b)) (q (w 0x2342288ac303b2 0x105443440bd9ba6 0xd405e889282eb 0x326c3fa40358fea) (w 0xd622880351a22 0x2f647789111189 0x16e442f889d047d 0xd601a886f0fea)))) (q (q (q (w 0xd7c24d80bd1e05 0x114422384450ba2 0x2342e480f3098a 0x1fd401a85b71112) (w 0x2360688868806b 0x2e7a05ec18b1d21 0x16dc2bc8889168e 0x217c01a886f082a)) (q (w 0x203c58a823f8b72 0x62c09580c501b6 0x784003800d0102 0x62e22e85d1006a) (w 0x111c1ba8cf10de9 0x62e0c5845d191a 0x62c49d8d09047d 0x15ec449418b88ba))) (q (q (w 0x7bc44481e716d6 0x19a403b85b70af2 0x2c4445a86d91da6 0x16e442f803510de) (w 0x42c0c580f300b6 0x78458a418b8316 0x98622e85d1006a 0x24ec11f81811435)) (q (w 0x62e22e818b04c2 0x1dc3c0892f1985 0x2c4418380e30262 0x11740858ed310de) (w 0xd4262818b11de 0xafa0c5c18101e6 0x2c8475f812f009a 0x62c22e81810256))))) (q (q (q (q (w 0x8fe2dc885e8317 0x9dc691418b8316 0x32fc46d870084c3 0x16bc5464375882a) (w 0x69c557895b0d9a 0x22f4565451181a2 0x144449d45739212 0x22240c587a3006a)) (q (w 0x1a546914035847e 0x16dc01a418b8c8e 0x15e66c3891e806b 0x26922e4c1d90879) (w 0x173631f86490dee 0x203e25283eb09a5 0x2324543837d0851 0x203c37686eb1212))) (q (q (w 0xd4452480f882a 0x17344078120918b 0x21f22e6c8c510fa 0x3312407c8c5094a) (w 0x9d460f48db87f2 0x1bac50088a291df 0x231443e88b51192 0x21f425280fb02da)) (q (w 0x236c70d48ff918a 0x1bd406c815108ee 0x330404782f116de 0x105472e82bf0516) (w 0x21f445184a5114a 0x36476448db918a 0x334c0a84911800e 0x24b42db82f11112)))) (q (q (q (w 0x1f640718129004e 0x21f425288a5082a 0x244437a491f918a 0x2d1c0b88c1c9223) (w 0x77415c82fd15ea 0x1fd4722806d1126 0x21f41ff84a5114a 0x247c488492f918a)) (q (w 0x231443e878107fe 0x236c3c08b6b125e 0x29f246dc8a30fea 0x2364196839d072e) (w 0x6fc41e847702a2 0x38c3c080770112 0x22d446486eb0b2a 0x236c07981031cf2))) (q (q (w 0x21f445184a50fb2 0x23fc3d1817f118a 0x1f6418f432d904e 0x236e41388a5065a) (w 0x23fe30587d91409 0x23246f084a711b9 0x46c320863f12aa 0x16dc44480d101f6)) (q (w 0x236c47f81670f46 0x22943fa8827065a 0x229449d88c510fa 0x236e49d88a4865b) (w 0x25640bc880f181d 0xa84462887d0f46 0x2992407c32d11b6 0xb446e088ff88ee))))))) (q (q (q (q (q (q (w 0x39e43b285fb156e 0x1054079880f0206 0x236c19688c510fa 0xafc2788a608bf7) (w 0x5f4094805b060e 0x2fb42bc8781018a 0x13c64448b47034e 0x17ec27885b71149)) (q (w 0xcb420a87f511b6 0x13c6462887d094a 0x237c2e684791b4d 0x3f432089090852) (w 0x5e4037812101ee 0x13c43d18959101e 0x231443e8415113a 0x1fd419688db0542))) (q (q (w 0xd3c4848974865b 0x22740c9832c89e3 0x105c20c8da68327 0x2cea2e6c42b084e) (w 0x121420045fb8d4e 0x16ec436480f88fa 0x22b2462c5110ffe 0x32843fe48ad80de)) (q (w 0x2446073813091b7 0x2b1a48fc4a51bad 0x175a1bcce8106f2 0x175e16a83011b1a) (w 0x3a4c2c683811429 0x1d3c33487030e62 0x28340d187530e9a 0x20320d1c5d30a7a)))) (q (q (q (w 0xbc3c443819272 0x314c4df88011756 0x14f42c6872d0e5e 0x292c39d492f8702) (w 0xdc044808f0486 0x187c0a581510cea 0xe4416882d505ba 0x2f4c06484771cde)) (q (w 0x279c4a78bf5018a 0x242445e88cd19ca 0x14f43fc88070f56 0x2c34705473b8702) (w 0x1a9c3968a331472 0x1cea3d5c2770cc2 0xbc3c487ab030a 0xfb41fe88010ed6))) (q (q (w 0x28ec49783f907ea 0x236c13b838109d2 0x1fda39dc805101a 0x13fa39dc73b0222) (w 0x1ac22b2c5650396 0x349c56283cb1632 0x20cc20981e30532 0x201c2e981a3174a)) (q (w 0x13e429e857d0ff2 0xc5413b83810e76 0x1cec1c0853d18ba 0x120446d41a384ee) (w 0x4440d187f68533 0xe062288b248347 0x1e3a1e5c94f1aa5 0x2fda39dc549090a))))) (q (q (q (q (w 0xd6c21647ab86c2 0x16e416787fc86b7 0x4443fb802f0f12 0x10545b142cf9272) (w 0x16dc1f0855c900b 0x182422885250882 0x29ec079844487c3 0x1ffc228802f0f12)) (q (w 0x4443fb8307059e 0x1dac74083e10fb6 0x24e42ee884d091a 0x11443048d1b09b2) (w 0xde21f0c2cf0ffe 0x114474088770702 0x1ffa1bcc2cf0ffe 0x25b2051c2cf0146))) (q (q (w 0xb3c3ff84511986 0xc1c48081110fee 0x1fdc49c85d30936 0x28c3ed8d3b0222) (w 0xb3c3ff845107c2 0x100c1bc40a38c12 0x27da051c0a30812 0x200c2e989831446)) (q (w 0x22cc25d8efc86f3 0x23845068e531d5a 0x297435386a5119a 0xfa45a08ac706be) (w 0x14f42e987f9100e 0xf4c3b58379060e 0xbc3c485b71006 0x28c4058ca10ffa)))) (q (q (q (w 0x24e416787ff08a2 0x9a21c0c1110fee 0x23346978b09018a 0x147441f42699006) (w 0x1d642fc855f1066 0x126c68d809104d2 0x614183838109b6 0x1f6c3b5837908ee)) (q (w 0x16dc40181a307a6 0xbc3c481110fee 0x174c051880b08a2 0x1ffc65087fd1272) (w 0x12b44f2402f859e 0xa6449c40a382e6 0x28a0d1c02f1002 0x9a62e980a3860e))) (q (q (w 0x4443fb802f1002 0x38fa017c9390346 0x44616e826f18b6 0x68e24084150849) (w 0xa661f58363148d 0x1c7c1c8854d1c55 0xbe017880c859f 0x2f3a1bcc0fb0871)) (q (w 0x12fc22143818902 0x2c3c15d43d386e6 0x1a8c1e1837087c3 0x45c75583870716) (w 0x47c07c8eaa822f 0xe4435a82850242 0x2e2464284ab1736 0x91412585028873)))))) (q (q (q (q (q (w 0x132c1d685e48887 0x120451a43ad8906 0x10e60b68438891b 0x1682167c675059d) (w 0x8ac2a845a18a8a 0x124467e4551848e 0xe961f183a48e3f 0x28fa171c2e3005d)) (q (w 0x231442743e3875e 0x5b425388aa8ed7 0x2514756871c8f13 0xf4645985f507a2) (w 0x7e118801f0769 0x2ac2118cc510b35 0xbbc01743b595f6 0x21bc0c9885e85df))) (q (q (w 0x3bc070859a8fb7 0x1fe63768bce8fef 0x34427947fd9212 0x1ffe0688ad289e7) (w 0x123205dc0bb0d01 0x12366ca89090dda 0xb5c12880451b71 0x32c06989e505be)) (q (w 0x174c6208d63192a 0x1054252848d152e 0x105c571448d8902 0x16fc09d885a9003) (w 0x178c716842c9007 0x22c4017442d88ee 0xc365ad830c900f 0x202e087810d0b35)))) (q (q (q (w 0xbc40a3813d02a1 0x51e2e3802e827b 0x25122e3c22f0565 0x6ec074480d8616) (w 0x6ee6cc8ba081d3 0x218a110c4830441 0xfe4367890b082a 0xd3c6ae48338902)) (q (w 0x21c43f381750a7a 0x23846c9483f90c2 0x21de2e98d58909b 0x31ac1ae83e70c55) (w 0x2134361435d8422 0x2774215484d9b2a 0x231616988c69163 0x231e7238e7f1c71))) (q (q (w 0x1e4246dc217005d 0x388442d492f856e 0x17249cc79f1146 0x3446ca405d8c92) (w 0x16ae2d58c7a9277 0x257a4b6c03510f9 0x243c267496f85b6 0x1fec74a850a921f)) (q (w 0x14760ec851d0576 0x33435986a71659 0x1b1a4bac06506a6 0x2df24c1c481082a) (w 0x269661686cf06be 0x1b3a4eecc451b15 0x2f6a4f3cc2d135e 0x10b2420c2791082))))) (q (q (q (q (w 0x22f45678d4d018a 0x11c529442d834e 0x19843538aab1b3a 0x2512500c1a700de) (w 0x102c2714a0d93de 0x286e0368a10942b 0x2d7432084770c4d 0x2fac15646278242)) (q (w 0x1d4c3a686310e06 0x288e29e8bc1069e 0x258c382875117e9 0xb6c5114a3b8d92) (w 0x1da41a786a89447 0x4c441b805b00ee 0x288c062818113d6 0x24bc28e8ced0f0e))) (q (q (w 0x16ec01746a98b72 0x28fe16e8674906f 0x20da354c6a9106d 0x36cc0ba4a478542) (w 0xb4438b4a4b8fba 0x30c40ba87591476 0x6343068415069e 0xa6a38bc53d1496)) (q (w 0xa6e30d8af90e7e 0x1cfc14d8ea31655 0x1db214dc61b0c1a 0xa6c3ee89e314d6) (w 0x4ac081851500ee 0x3140c08131195e 0x14f4523802f0e2e 0x1aa428e85b7125e)))) (q (q (q (w 0x29ac3b147178b72 0x18341a78187037e 0x186c38b87870f16 0x24bc354853d0a3a) (w 0x340452047178b72 0x604590812f1056 0x186c3c588170216 0x63a354c6a90e2e)) (q (w 0xce4334877304c6 0x3a4c168870913a2 0x1f946db8ac1069e 0x7ba0c7c18d162a) (w 0x61c0df882d16d2 0xd3c74987090cd2 0xbc0c78787034e 0x1aa430685bb0ba2))) (q (q (w 0x16dc2dc892f0e2e 0x7b20c7c51d0c36 0x1d6c33489b71636 0x1b417e8b790ec2) (w 0x271c5b887770666 0x218c20a84b9037e 0x16e44978b15164e 0x186c4ef860d031a)) (q (w 0x7b63cb87e9098a 0x2d14590882b0a29 0xce620a8b670302 0x2540978d010dc1) (w 0x31cc5ff81811056 0x218a04ac3d30216 0x16e449780950672 0x63c3cb81ed1036)))))))) (q (q (q (q (q (q (q (w 0x380a04ac51d0b6e 0x6fc334882d16d2 0x1e2c384860d030e 0x16ec0178ced13fe) (w 0xd3c29e87870c36 0x115c22e892f0f2e 0x25628e85b7012a 0x2e2a0c7c5ab0559)) (q (w 0xb6c037816b0c86 0x1fa42dc885301a2 0x12e44c041ed8c26 0x89417e897d0ad2) (w 0x2c9c4e382230666 0x1ac43508d15053a 0x20d420a87a91cde 0x6fc3bb83fd1102))) (q (q (w 0x188423e84850ba6 0x271c060814c8447 0x2c9c2828bff0776 0x2c142e8868b09c6) (w 0x11dc111886308a2 0x214c0c384f90c42 0x2bc2060c60d0b72 0x29c2c680970136)) (q (w 0x191448486370e62 0x3040b481210c82 0x86c42983fd01a2 0x16e45b88777105a) (w 0x18340c381bf15f2 0x186c41a87e91036 0x265a04bc1ed0226 0x98c3b483fd19ca)))) (q (q (q (w 0x18340c38af913a2 0x186c16885110fba 0x147404b853d03da 0x26e04a80d10b6e) (w 0x227c1a78a7f0bf5 0x18340c381bf0ed2 0x186c04d87e10fba 0x16dc28e809703da)) (q (w 0x16e440a409b812a 0x2540f6809b014f 0x2102060c5b70a3a 0x6fc2dc877107fa) (w 0x69c060860d030e 0x25404b853d0c36 0x25604d85b70a3a 0x25404bc5b90fc5))) (q (q (w 0x25641b851d0136 0x25404dc5b50069 0x206c2888814812b 0x7b62df885a8183) (w 0x3304097882b0779 0x1a3c18d89430302 0x186c16d83070e8a 0x2c5210dc10b08ba)) (q (w 0x86c411422388ba 0x31cc62b82231a3a 0x11743f883d30216 0xb6c5f38e028437) (w 0xa6c3be882316ea 0x40c02d859b00ee 0x6044f58caf0262 0x21ac20a8579018a))))) (q (q (q (q (w 0xd3c3cf845d0436 0x221401781a70a22 0x216c3f885b5006a 0x69c4aa832a8437) (w 0x88c23b862e8447 0x16ec2dc821a8447 0x25628e85b7012a 0x2ad210dc30f1655)) (q (w 0x230467588d5048a 0x174c0b686651456 0x21e407d806f094a 0x16ec01781a7112a) (w 0x228c3f88885012a 0xa6e2db851d1006 0x210c2dc848d10b5 0x22ca187c879112a))) (q (q (w 0x1b443ac88b502aa 0xcae2538481120e 0x4c408180770b35 0xadc6d682390a72) (w 0x59c0b8877d0656 0xbc0d38879061e 0x228c3f888850b76 0x8e63cf8a9f1006)) (q (w 0x12044d9862f0dd9 0x367a187c4a705b6 0x2fcc191826f04ca 0x36b4111868f0dda) (w 0x129c0b9830f056e 0x1e7c11c882305b6 0x210c43c88850536 0x16ec01787f1112a)))) (q (q (q (w 0x147440188a3012a 0x3b9c34242238b6e 0x1c142408e188473 0xa6e34289630d06) (w 0x1df2118c80b0461 0x289c0bd80c5132a 0x24e424084550216 0x22140d385b910b6)) (q (w 0x21e4111886b0fe2 0x16ec01788a305b6 0x208c2db851d012a 0xd7c665417b8b6a) (w 0x1a9c02d859b070e 0x241c590812f1b12 0x16d4451848102fe 0xd3c3cf84550216))) (q (q (w 0x5ec2dc885b0a22 0x69c43c822310d6 0x221404a85bb005e 0x5ee28e87f10b6e) (w 0x244c26984310fa1 0x1a541fc806f03ea 0x33b416d8b8b10c6 0x1bc4269422382f2)) (q (w 0x7d473a8a2b0862 0x21bc0d383f900de 0x88c0bc82771112 0x384a0fac02f0b6a) (w 0x198401d42238f56 0xee13b81a70d1e 0x32c187c5b9125d 0xce6069830e8657)))))) (q (q (q (q (q (w 0xeee13b834f1255 0x349c2b48c4712c1 0x13d21dec55b0a7e 0xb6473f83bd069e) (w 0x188c30f80330776 0xcac13b81a70ab6 0x241c3ac40338672 0xce627883f68657)) (q (w 0x3cc45589af1369 0x22221ddc06f179a 0x8ac13e43bd8a22 0x39844a88dcf0616) (w 0x1a7c1b885670c0e 0x297414280030cf6 0x23844df87311736 0x1ac032805f0c92))) (q (q (w 0x1bdc37586ef0de2 0xfe425689e1183a 0x10bc27c816d069e 0x1fa42dc87e30fbe) (w 0xf4e2da87f48457 0x11542dc892f13ce 0x16dc3f4822b0f0e 0x26f2115c17b0a3a)) (q (w 0x10c60b984ad122e 0x24bc3cb89e71b79 0x5ec2db82c90b72 0x3074572882c89eb) (w 0x35bc1088215095a 0x14161a78601125a 0xce03088bd0065 0xbc60e803b0672)))) (q (q (q (w 0x14d427c85bb095a 0x1e5c2178dab069e 0x5ec13b83f90b6e 0x11543c581730456) (w 0x8ac30d850509ea 0x16dc3cb842f1b56 0x5ec27a845507f2 0x14144d287a28a0b)) (q (w 0x13d422a8dab0f2e 0x13d6217817b0b6e 0x2ff45d4834f0d59 0xc3c3cb853d0902) (w 0xce40198a108a0b 0x1e2c13b81730076 0xd3c217853509f2 0x69c0bd85b9125e))) (q (q (w 0x16dc27a810b0f2e 0x11dc62540338456 0x1bb445e890713fe 0x18046b784ad09a6) (w 0xd3c1fc81a70066 0x14143d185b9125e 0x42c3cb817b0456 0x1e8c4a385b709ea)) (q (w 0x16dc27a810b0a0a 0x22a44f0403382f6 0xbc15f81c71556 0x214c2dd806f07f2) (w 0x144441b4339889a 0x5ec11580330672 0x3a3c6bc44f58b6e 0x13d4256816d0b76))))) (q (q (q (q (w 0xcc089817b0672 0x2f3219cc22b0b6e 0xce41fc806f02da 0xce6115803302f6) (w 0x22aa27aca2f005d 0x3cc1fc816d095a 0x9140238e568a0b 0x1bc4da86651456)) (q (w 0xca29cc1a707f2 0xce40bd822b0a0a 0xfe407d87888067 0x5ec01988630457) (w 0x2aec11143398b6e 0x22f44668a0f17ae 0x196c72186610cce 0x1bc07b80fd0c46))) (q (q (w 0xd742e78cba8a0b 0xa2c0c181bf085a 0x213c3b98a01125a 0x3cc2828535102e) (w 0x1444019861b09f2 0xfe42db85dd14c6 0x69c29e884512ea 0xd760bd87e105ae)) (q (w 0x13e429a816d0a71 0x5ec3f082d705be 0x232c19f450586ba 0x131c55d80c70446) (w 0x22f44668acf1a9a 0xfe40d38a010a72 0xb7c29e897500de 0x2f5a111c7e105ae)))) (q (q (q (w 0x14141118e4b117e 0x13e42ee8a6306ba 0x5ec1fc81a70b6e 0x213c2df886e8447) (w 0xce411185110456 0x5ec150803303ea 0x16fc49741f58b6e 0xc0448c42238276)) (q (w 0x21ba19cc29d05a6 0xc3a1aec81719da 0x1dc28a44c783ea 0x14160988caf0206) (w 0x39c22d817d192e 0x1416282812a8a73 0xb6c25381730c31 0x206c431813b1112))) (q (q (w 0x241c16888fe8a7f 0x306c0b9803b1256 0x1dcc062817d0252 0x13c402d806d07ee) (w 0x14d440b82771422 0xd3c3ed813b1ad2 0x107c29f81a718da 0xcc0fa84f9098e)) (q (w 0x1dca01dc5b702f6 0x26340df82631436 0x16b42bc43f782fe 0x18041fb44c792b6) (w 0xd3c3ed813b1ad2 0xfde0d3841f18da 0x1cb429c8b490b19 0x21bc29e87e1085a))))))) (q (q (q (q (q (q (w 0x24bc3c98dab0b6a 0x11ec133874289e3 0x3a742c685850906 0x10b4376872d0996) (w 0xb7c29e83f908b6 0x23e2216c7e105ae 0x120c23d86b10ace 0x174c4f788d112fa)) (q (w 0xb5c216879b07f2 0x156c29e87e105be 0xfdc27884a7125e 0xcfa216c3f90c36) (w 0x244c5e983b11cd2 0x22f46a688c911c2 0xfe4396872b0e6a 0x2daa29fc4a7034e))) (q (q (w 0xfe429f858d0a72 0x3fc337453f913a 0x2ebc1d881010616 0x22f446488e1137e) (w 0x129c37686eb0dde 0x35b429c87808203 0x1e8c29f85410202 0x156c253842d113a)) (q (w 0xfdc278892f034e 0x24bc2df83f90c36 0x7d401d861b07ee 0x149a080c17b0066) (w 0x123418743b1920e 0xc3e44081710ab6 0x20f402586db0dd9 0x12046898369054a)))) (q (q (q (w 0xfe420a86d71066 0xfde2e98863094a 0x3740e080710a29 0x24bc22d850501d6) (w 0xc3c3bb818907ee 0x218c3cb855b09f2 0x40443182231112 0x5ec2db81f50076)) (q (w 0x16fc6ba403b8066 0x16e44c187e280e3 0x1fa43f280710fea 0x5ec28e85b70076) (w 0x275a019c8370066 0xee29e88bd119a 0x42c6c48e971a31 0x376a038c17f08aa))) (q (q (w 0x12c242839107da 0x105473b8425129e 0x258c0388861107e 0xd3c7498707141e) (w 0x20640d388751062 0xbc43887e719da 0x144443840718b76 0xbc03880eb8f2a)) (q (w 0x21f2038c7e70b76 0x2142038c0710b6a 0x147403881018b72 0x2542db803302f6) (w 0x1c60b587948067 0x7aa04ac51110a1 0x1a3c330831d1a7e 0xb6c1a781c70e8a))))) (q (q (q (q (w 0xaf44b682fd057e 0x1e5422a810b0b6a 0x21c408081a70a22 0x1cec394417b8b6e) (w 0x39dc02585d31c62 0x1d1435386d10eb2 0x10541a782db15aa 0x15f427c813b065a)) (q (w 0x7840d388751062 0x7d64af87948383 0xcc43881c10201 0x5ee2db817b10c2) (w 0x2144288831f0f29 0xcc0bd88190b72 0x5ee2db88710f7e 0x21443e48a2d0f29))) (q (q (w 0x16d44b682db0b72 0x16e46a882b68383 0x2eec43081f501e6 0x16dc43882db0382) (w 0x5ec3f385b512da 0x20642e48b228383 0x14640bd87e70382 0x15720bdc8370066)) (q (w 0x142470b83930806 0x2c9430485190b6e 0x3043c541c18066 0x218c28887928183) (w 0x88e183831883eb 0x1f72187c5110e49 0x35442c783198182 0x1144079832d8082)))) (q (q (q (w 0xfdc0fa87e487ef 0x11446e987cd0082 0x16d42bd8b25006a 0x16e42db85bb005e) (w 0xfde0bd80330a32 0x16d401a80fb0659 0x1044c48bbb03ea 0xfdc12d8b2508a2)) (q (w 0x5ec2dd802f0b72 0x1d620fac5b70066 0x1e2c16d85f50e8a 0x7d43cb834f0b1e) (w 0x26242e982bd05fa 0x96c59284510082 0x16dc2dd802f0b72 0x2d140e0855f006a))) (q (q (w 0x5ec01985b507ee 0x34459c817483eb 0x7d43f287870fd2 0x70417e85d30abe) (w 0x1045dd8b45057a 0x16d4592803508a2 0x16e41fb825b0b6e 0xcc0bd85bb005e)) (q (w 0x7060b58cfa82f7 0x7d620a84a51989 0xd3c06887fd0855 0x14642e485d0865b) (w 0x213440b43f78066 0x1ada201ce2101a2 0xcc28c817b098a 0x218c41d81bc885b)))))) (q (q (q (q (q (w 0x238448e8d930fca 0x1d4c3a3874d0c62 0x13c616d84811326 0x205c0d3832b1b25) (w 0x120427887dd1036 0x16dc21682b7063e 0x157c1fb85bb005e 0xcc28c817b1976)) (q (w 0x1f342da85b90fb6 0x2812195c0330a32 0x12b448386ed1a66 0x12043c38797034e) (w 0x2d744d48a7e885b 0x22b2278c0d1069e 0x59c27887e9095a 0x34427982d11652))) (q (q (w 0xf2a216c481085a 0x27cc559888d0a92 0xa6c5f085ed123a 0xd3c3a686610dda) (w 0x1e5c4c9862f034e 0x388416d855b0f0e 0x12042e9842d0632 0x367c3608c448797)) (q (w 0x5e410e88c71c8e 0x35b43b8421d80de 0x20545028183095a 0x244c349888d043a) (w 0x199c3168955141e 0x1bc0d381eb0cc2 0x24bc42988290fc6 0x10f40e3819d0796)))) (q (q (q (w 0x5ec2db85d108aa 0xfdc28c85bb005e 0x10bc29a80330b72 0x11542e8419d8656) (w 0x1fd442f85110f46 0x16d4195819d1112 0x16ec01785b70b72 0x6761fb80330a32)) (q (w 0x8761a781a7098d 0x16dc2dc8319106d 0x44c019819d0c16 0x94431e431983c2) (w 0x164c6f2834684a3 0x146465d87fb0df2 0x2bfc0ce817b0066 0x1f745548dd50657))) (q (q (w 0x67430587af0632 0x381c2f443198066 0x1d444598d931bae 0x152c361896311c2) (w 0x10541f5878f143e 0x12042e984a503ea 0xb2608582c883eb 0x16e415b81f5102e)) (q (w 0x206c41383190f16 0x5ec2be85b709f2 0xcc0ce860b0bfa 0xb26164817a8633) (w 0xc640bd85bb11b5 0xf2e2dc82b6868f 0x28bc0178511047d 0xb243d185b71112))))) (q (q (q (q (w 0xcc0ce85fd10de 0x764195423f82f6 0x1f64437823f0fea 0xcc0ce85fd068e) (w 0x10bc2dc87da847f 0xcc0ce85fd047e 0xcc10b817a8067 0x21ba019c8370632)) (q (w 0x1f144a2417b842e 0x8fe0688a22833b 0x14f445e88cd14ad 0x2c638835a8593) (w 0x11ec2ea88ce8633 0xd1e39e8b948657 0xb2467284211861 0xd3c69042c98a7a))) (q (q (w 0x178c535435b8a7a 0x8b61168da887ef 0x174c1a7853d09d9 0x2cfc48386a68843) (w 0x34842f5803a885b 0xba01dc8cd0a7a 0xfe421840e581ca 0x126446c443d84ee)) (q (w 0x131e1a787e28933 0x218a276c011165d 0x5427644f18ed6 0x13ce0c28a1489db) (w 0x2a8a28cc40b19f9 0x39841c1451d8a7a 0x149e39686a707da 0x351229cc5671a89)))) (q (q (q (w 0xb44570453f87d6 0x22f41ad8ce51d26 0x114440b435b869e 0xba401745499032) (w 0x15760628ce485d3 0x38a22bdc5671395 0x15bc6a245938d2e 0xb4c4fd456f87d6)) (q (w 0x16ee710884e8b57 0x172606886411719 0x2f021d4c3690751 0x17ae63185cf91c6) (w 0x161c2c683ab0605 0xc1c1948d348bdb 0xca22fdc8850653 0x3bf44fb432985b6))) (q (q (w 0x6ac2aa4613919a 0x14a22aac2730a82 0x186601985d10b6e 0x22f42d985df1db5) (w 0x23cc0f386d1054e 0x131c07984e1086e 0x18643f4825b09ca 0x105420f845d0b6e)) (q (w 0xd9c262813b12da 0x1fc20f3c0330fd6 0x1fac0f386091cce 0x13ca0f3c8370066) (w 0x2c1474182a78926 0x35da21bc4510bc2 0x2fea279c7610e2a 0x60c3b48a7f14e6))))))))) (q (q (q (q (q (q (q (q (w 0x182c3d3816d140a 0x17c43fa45e181a2 0xb4423b853b0bc6 0x22f444f842b1db6) (w 0xb8230dc0d11212 0x234c3c3830b0bc2 0x59c0bf89e51886 0x28dc26385d30626)) (q (w 0x12b42dc87e30902 0x1e9c50287e707a6 0x1e9c2c742e18c16 0x2c0c74142e185c2) (w 0xb8430686188bc3 0x399c3f2462f88a2 0x1fc401987eb0c5e 0x27a4631462f85c2))) (q (q (w 0xb841fc87f08c6f 0x18da32dc62f0fce 0x1fac32d8665895a 0x120417087f10066) (w 0x319a170c62f0fce 0x18be2b085d3095a 0x18de25683f90c6d 0x25e1e982e1012d)) (q (w 0xb862d68ca70b99 0x351a1e9c5a918cd 0x47232dc183052a 0xf5a33dc065019a) (w 0x23c31580ab009e 0x61421b43a5874a 0x1a2e25f8c74886f 0x120404b82690fb9)))) (q (q (q (w 0x1882354c7e30fea 0x16e435446ad85b6 0x1b064848a848d53 0xbca36dc16f0d95) (w 0xfd41c542f38c0a 0x1d4c51243e387c6 0x6c401747158d9a 0x1c5e457802e8363)) (q (w 0xba176c2ed005d 0xa8407842b5856a 0x3b6076802e81e3 0xba06fc0df005d) (w 0x171401740db81b6 0x6de0db802e8b8b 0xba0e1c2a10385 0x2dec017472991da))) (q (q (w 0xc6018802e8ed7 0xba17dc2a105f5 0x393c0174789993e 0x1ea61508e868f4f) (w 0xba08ac115005d 0xa84745466d8cda 0x1ebe5a1802e8f57 0xb2a3dfcec3005d)) (q (w 0xa844ac42cb8542 0x1f1660b802e8543 0xba074c0e9005d 0x25ec4e4402f86b6) (w 0xcc42a435786ae 0x15c6d2435b90ba 0x19ce28b86731ae2 0x25123e4c1a10565))))) (q (q (q (q (w 0xe123e6c71d1dae 0x334157438580de 0x1540fc81de855f 0x21aa02ac12f057e) (w 0x16dc43187b7140a 0x21b4019860d10ca 0x21bc18987bb12d6 0x28fa0fcc86105ce)) (q (w 0x6ac4bc47b785aa 0xedc3b747d185be 0x2554466818e876f 0x1f660e087a0831f) (w 0x64a3edc5d31bf5 0x18d400f41938276 0x1344054861f0656 0x5c413c83690f82))) (q (q (w 0x4c43bf805b1a9e 0x68c3d0817f0a0a 0x26fc06880d30196 0x3142e2863b1212) (w 0x242c37b86ed0dde 0x1b3c1fc88870996 0x211c44c84151142 0x131422f81930902)) (q (w 0x342c3f9841f085e 0x1ec409541a3894e 0xa546d785911872 0x1dfc0ee823b13a2) (w 0x33dc2868509138e 0xd7c0b381710f42 0x306436b848d0a5a 0x22640c985130b8a)))) (q (q (q (w 0x132e44887d5108e 0x221c0c9857d03e9 0x10bc262845f0996 0x17120d1c1a3083e) (w 0x7d60c987a11276 0x1ec46b680770efd 0x7d40bf812b0262 0x24243758d95018a)) (q (w 0x229c44386d11192 0x342c3f981a31c1a 0x1314253848108be 0x64c20a842f083e) (w 0x154c03082c28347 0x139c35086231cda 0xb5c15482a50b66 0x2de20fac8cd0bd2))) (q (q (w 0x1b443ac88b51516 0x1fbc274841503ea 0x34c0c985d30972 0x2ebc06b41f58196) (w 0x1cb43ac80ff1c62 0x107206bc4b90da2 0xa966df843306c2 0x39dc48d85670839)) (q (w 0x1b544f886ab0ebe 0x32c0fa8423054a 0x12e40c9841501a6 0x2ebc6eb874283eb) (w 0x22d2152c4b91236 0xa943ad89b71d4e 0xd4406b88cd0e7a 0x237c214848508fa)))))) (q (q (q (q (q (w 0x174c25c841503ea 0x11c45e141f58326 0x375c39e815b1dfa 0x1d4445a8b79175e) (w 0x247446488e1079e 0x1fcc0fa86c312c6 0x1fbc2e988910ce6 0x10bc2c788a10972)) (q (w 0x1f5442388990326 0x56e0d1887b0226 0x17120face671121 0x11dc3d3415b82b6) (w 0x1ebc45081990d8e 0x1f5444c8193082a 0x163a152c887031a 0x39dc4b442c38faa))) (q (q (w 0x1fcc3538e6f043a 0x664618878f0a4e 0x174c16188a10a7a 0x56c443834f054a) (w 0x211c44c8193082a 0x1c020adc1a310f6 0x3ec25c87f317e2 0x56c3d088990332)) (q (w 0x190468b80d68333 0x2284363802f08fa 0x22640c984150b1e 0x21ec07d87d5108e) (w 0x66468587f30346 0x221a017c15b0f42 0xbe0cc802f0b8a 0x163c018855d1141)))) (q (q (q (w 0x2294240887b030e 0xbbc3b58477128e 0x7841a787d50c82 0x38f401840d7910e) (w 0x120443d82ef030e 0x1474450403188ee 0x56e1a787d50b1e 0x28e41af8a550881)) (q (w 0xbbc3b586a70dda 0x56c43d846502da 0x44c1a7841f0062 0x35c443806f03c2) (w 0xc44a388a48063 0x6c406f82b48063 0x201c424810d1cba 0x1fcc3ea81151afe))) (q (q (w 0x1714017886d0062 0x201c06f88488063 0x1fcc6bf81b1056a 0xbc4368e5d05da) (w 0xe0206bc03101e6 0x163c484887b0dda 0x3a4c2d688a10852 0xd3c3ea8c331afa)) (q (w 0x19a4604411580de 0x45408b80cf0d5e 0x37c45282b5033e 0x77c42484f9128e) (w 0x3d407c834f108e 0xbb415f81c7169e 0x221c06b806f03c2 0x3cc72e87170b8a))))) (q (q (q (q (w 0x1cfa08bc02f0062 0x21ec71b844909ae 0x397415f80c509ea 0x21b456f800d01e6) (w 0x163c63188a0801b 0x1dac232849b0eb2 0x35947378e370892 0x211c20f81150352)) (q (w 0x397417681130faa 0xd3c280836315be 0x2d1444882bf038e 0x45c006872901e6) (w 0xc42e288870a6a 0x3606b802f10da 0x114c3ac89fd10f5 0x11dc09585d30ed6))) (q (q (w 0x5fc3d380e50e52 0x1f545a782e3069e 0x1e8408582bd05fa 0x21b42e2888703c2) (w 0x19b2018c00d005e 0x35fc0d8884901b6 0xb8c07480310fe6 0x1e840858b4f1cba)) (q (w 0xbc43687d5001a 0x102c0498a20801b 0x27c64d876f0102 0x114c639812f1a22) (w 0x85410887d5031a 0x2f92018c10b1cba 0xedc31540938216 0x18aa06bc211013e)))) (q (q (q (w 0xdcc22483d907ca 0x4e4047815101ae 0x212408581270102 0x36e6d7812881af) (w 0x77c04982f101ae 0x212472e821115fe 0x20406d40938216 0x42c72e80930516)) (q (w 0x22cc30288a48103 0x1bac2b088e11142 0xfec6b681711a8a 0x36bc094807d0efe) (w 0x2045dd88911d0a 0x12b415e82fd0faa 0x5fc085803110f6 0x1dfc5c98bac8063))) (q (q (w 0xa1c4524081842a 0x193c2e688a10902 0x1bb4375890906c6 0x5c40368d6d138a) (w 0x3974062808107f6 0x77402688910252 0x12b459881c700a2 0x114c43d80370faa)) (q (w 0x42c018817f1b12 0xc60188d7f0fe6 0x9c72e82150279 0x140038daf0252) (w 0xc60bf80310216 0x13622384d70891 0x1464aa8909131d 0x2264017803110d9))))))) (q (q (q (q (q (q (w 0x22f45fc8906805f 0x2e246a94031869e 0x1a9c376832118de 0x1532040c1730d1e) (w 0xb6c2f48c7b0766 0x35e13b81fc8127 0x21aa06dc17f102d 0x219422e84730db6)) (q (w 0x9d42da886f0066 0x7e440b40e98fca 0x30ec3b980e9022b 0x3a6003886100f6) (w 0x1cb41a7803b109d 0x2f43b9881319e6 0x38c22e8d2c8077 0xb6c0b78222817b))) (q (q (w 0x20dc40b886f1b6e 0x30ec3b981f90b6a 0x1f9426280e9000e 0x21aa05ec0bd00f6) (w 0x16d460d835d04b6 0xc4c43180bd0fca 0x204c1a2877281d3 0xec062818f0e5a)) (q (w 0x306c43782db0a7a 0x117401988650b6a 0x3a4772886b017a 0x21b441b886d10c6) (w 0x2f62e783268077 0x16dc262803b0229 0x85c430403b90da 0x14f43e540e98076)))) (q (q (q (w 0x3a60748816822b 0x3a408bc5b510dd 0x329c72440e990da 0x4f60b98ca8824f) (w 0x20da0adcecb10dd 0x3a22074c86d01d2 0xc7c43541998e0a 0x71c17e8dc70347)) (q (w 0x1eec15f82bd095a 0xec430803310ca 0x21b42db886301d2 0x3a142e581908353) (w 0x1eec0d48c1b02fe 0x306a074c86d01d2 0x3a607481a901c6 0x21840ad821701b5))) (q (q (w 0x36e43688370076 0xec4308eb502f5 0x12042dc884e82b7 0x9a4436803b10c2) (w 0x251a0bdc03b10c2 0x56e0bd886f02b6 0x56c40b87bb0345 0x170c427417b90da)) (q (w 0xcc31b88648323 0x2184240817b10da 0x319443141a38076 0xec43081a30322) (w 0x2194074817b0fca 0x3732074c86d0066 0xccc13184ad05fa 0x21bc30082f5131a))))) (q (q (q (q (w 0xec430856101d2 0x5ec0ad881701b6 0xee436803310ca 0x2d2a046c2eb0119) (w 0x15943a540db85b6 0xab40d081a50b5e 0x99c75240e98566 0x6460b8876282f7)) (q (w 0x248202bc05700b1 0xaf202cc8c911c2 0x158449041a39016 0x6a646488e1094a) (w 0x238446484a51241 0x1d7c6c18ba08363 0x325437589f11b32 0x12942b08059086a))) (q (q (w 0x12ec243405987e2 0x12f426e41df8966 0xf942e1802c83f3 0x7f6127863c805b) (w 0x1fca111cd65023d 0x1d4c39e425b8b72 0x9a62e986311a96 0xa965bb83071845)) (q (w 0x14140978d011971 0x16dc3f942c38216 0xbb60238dca85c7 0xbbe3ee80970fe5) (w 0x1fca1a2c0d11719 0x16121aec7eb0066 0x11440fc436187da 0xd2c1f983828703)))) (q (q (q (w 0x12cc25d8390876f 0x2f241228df687b3 0x11065c88d3c8847 0xe06019839d0701) (w 0x261a1cecb910241 0x434224445f9c1e 0x11c635487f288cb 0x15842d48d8f1381)) (q (w 0x359c2758a1688e7 0x233424082db0bde 0xf663db83d88997 0xd5a268c3f914ed) (w 0x20dc3f9435781a6 0x1da40c082c289bb 0x1fd411f8cf30f0e 0x131c3f184510b6a))) (q (q (w 0xcc3f587e904b6 0x1fcc04b87dd05c6 0x16d4354409789ba 0x1fcc04b87e7047f) (w 0x8fe11f87f2812f 0x1fc43048b010bc1 0x1f9c2288381012e 0x186c2e442c3847e)) (q (w 0x1fa412d84c70fc6 0x6043c3883705c6 0x182421b87690586 0x8fc3f380970fe2) (w 0x10aa04bc35d0fe6 0x25c177423f8bc6 0x3241428e6e812f 0x5d42128387121a)))))) (q (q (q (q (q (w 0x1b5448486ab0e22 0x139420a81930da2 0x7141b742c386ce 0x12d439d83910cba) (w 0x32fc5ec85d3095e 0xd9c3c382c30866 0x1f7c3f684c703ce 0x1fac27284150326)) (q (w 0x96c3f187f30066 0xb8c3f480970fca 0x9cc16a8612838b 0x1f9a0f3c75904d6) (w 0x25c6ba81c508e2 0x331c436409784b6 0x96e25e876e838b 0x109a161cc0b1101))) (q (q (w 0xf6c5d242e388e6 0xd3c0cc86c885df 0x188c463419999ce 0x238463c435d954e) (w 0x1e821b7c56112e2 0x16dc3d043db8b72 0x1e543c2858e8867 0x2ba42c7879e886f)) (q (w 0x1e14019860d0f32 0xb32238c7a10f2e 0x2792263c5d31332 0x12b43c2860b1892) (w 0x120426387a10f3e 0x1e5c2388795095a 0x174c1ed87910866 0xf6e17e8e710f46)))) (q (q (q (w 0x13fc27e826b05d9 0x11c62ea8adc8867 0x131e6cf84ab0941 0x36ea26ec06d11dd) (w 0xa7c0d280e90d02 0xab415985af053a 0xa7e23b8b4a81d3 0x11644368d5110b9)) (q (w 0xb6c2cc44e788a6 0x16dc27844eb882a 0xf4e1e98c6089e3 0x3002280ccd70be9) (w 0x11c1c3450581a2 0x17da284c061008f 0x81c04b451d976e 0x84e10987c6840f))) (q (q (w 0x2172296c3f916e5 0x1e243bf400d801a 0x10b61a7842c8a9b 0x3641b81470019) (w 0x1cd21ccc1890731 0xbf45cb455d8c72 0x1d603a80968acb 0x84c18f8e850c31)) (q (w 0x164622e81130066 0x1dd4131806d1915 0x6fc57c8879012e 0x1644439831f1d0a) (w 0x44c019821302fe 0x19a41548c088b23 0x344c1b480cb01a6 0x1b5c2bf806d0dee))))) (q (q (q (q (w 0x1de42e9883d094a 0x3a140df80971c8a 0xcc109800d0ab6 0xda61fc84810226) (w 0x6fc447852d0c29 0x84c1b484a5063e 0x120420a81130066 0x17da18fc17f0b22)) (q (w 0x2324470843502aa 0x12341fc83bf0dd6 0x174c2528e451116 0x105401981130ab6) (w 0xb3a1b4c00d0902 0x35ac559891f1cd6 0x341c375875f0bd2 0x1b4446489f1119a))) (q (q (w 0x174c25289ad197a 0xda4447889506ce 0xcc089855b0902 0xc7c3058415001a) (w 0xcc7338872859f 0xb3c306860b10f2 0x2c8428a42cf863e 0xcc0858d890f4a)) (q (w 0xda601d831f88aa 0x166a216c1a70859 0xcc3d28b210732 0x27a1ccc18908aa) (w 0xa2c00b80b307ba 0x5e03b81890422 0xcc0c4c6f315dd 0xa2e167803b08aa)))) (q (q (q (w 0x115401981e115dd 0x1e921eec2cf0076 0x41622a8033020a 0xb3c01d817f063d) (w 0xec41548d12863f 0x1204256852d154a 0x34721d8c34f0ba6 0xec443c818d00aa)) (q (w 0xc7c085895d0732 0xcc00683dd012e 0xa2c167803b08aa 0x6362db888480ab) (w 0x15618f828b00aa 0x5fc02a819306d1 0xa2c0c488a28517 0x64c01d84550b6a))) (q (q (w 0x16e415b803300aa 0x626101809680ab 0x19d2101c2c51819 0xc74191830104de) (w 0xc9a137ce471c3a 0x2384579873d08be 0x1cb439588cd12e2 0x32042c2848308f6)) (q (w 0xfe42e9853d09ca 0xcc432428b8ac2 0xb3e2a68848858b 0x1d9a038c17300e1) (w 0x17143df8ab903e6 0x8645a782bd057e 0xb3a18fc31303e7 0x49441b816702de)))))))) (q (q (q (q (q (q (w 0x49618f81070206 0x4c4079845d09cd 0x39439481250252 0x1054428412582ce) (w 0x251c4b6845b16ca 0x3cc092817310f6 0x1cca0adc10b02b6 0x5cc6cd42cf82e6)) (q (w 0xc7c0ad8788863f 0x4940838103059e 0x7cc094410782ce 0x59c189810701ca) (w 0x39441b8b8e81cb 0x41e1cb849881cb 0x2122092c5b71091 0x14940cd415b80aa))) (q (q (w 0x7ce76686f48337 0xb3e2e0821d09e9 0xb3c04b819b1091 0x166c0f9815b0e4a) (w 0xb9c39985bd0dc2 0x10e20adc6f50432 0xd3c48a419b9226 0xe842da876e83e7)) (q (w 0x56c1cd83950dea 0x8664fa819282b7 0xc62167c93b0325 0x124c28c431981de) (w 0xda6206865a863f 0x20820dfc183037d 0x1400b43958a5e 0xe6629888f6802f)))) (q (q (q (w 0x108a1cdc52f0e39 0x15a42bd43a18496 0x63e16d818e8763 0x355a1eec481101d) (w 0x13944798edb0bbe 0x1aac0f2809701aa 0x13a416186d50e22 0x1b4445e8e8909c2)) (q (w 0xd3c0c98415197e 0x796292809681ab 0x25a144c289012d 0xa0c04b41b38366) (w 0xa3e14780968507 0x25a148c291012d 0x148404b42c38a46 0x108e28b8096881b))) (q (q (w 0x25a21ac51b012d 0x1f404b42938526 0x1ee03d809680fb 0x25a03cc079012d) (w 0x6dc04b407380e6 0x7560ea8096836f 0x25a0ecc1d9012d 0x6e404b41b5836a)) (q (w 0x75e0eb80968373 0x25a100c201012d 0x81404b41ff83fe 0x70e0f081c2812f) (w 0x14a2102c1e10a55 0x784041443983c2 0x78629783d08107 0x143202cc19300b1))))) (q (q (q (q (w 0xa4404b43d183b2 0x12367518f0088bf 0x13945b089731af9 0x126603089ba8927) (w 0x241c6b382a919cd 0x13861a784811212 0x139e0f2845d19bd 0x1ccc37383670431)) (q (w 0x115422e845b0df6 0x15437480330dfa 0x20dc42444f59092 0x1bec27587ce8a1b) (w 0x84c36e833b1482 0x56c27a81130066 0x212402a86e90a1a 0x1b82187c30f0427))) (q (q (w 0x227a187c30f024a 0x3441a78edb047e 0xe2a11fc8bd1212 0x1c1402d8edb196a) (w 0x1a9c0cf86c9040e 0xd3c11f819919ce 0x120437482910c16 0x1c94068815b1c42)) (q (w 0x1bf42cd81e50426 0x18246fa415b8066 0x1b840ad8733047f 0x166c18781e5024a) (w 0x24ca092c7cf1092 0x3b5c701888d0086 0x10e03781a71426 0xa020adc9130955)))) (q (q (q (w 0xa060f781eb0f7a 0x2122187c1251091 0x3ec06a433b8b72 0x84c39285b70dc2) (w 0xcec373830f0df6 0x84e42480330dfa 0x6145af430f8a1a 0x188a19dc0890526)) (q (w 0x167a27acb871336 0x15440e450d881a 0x249a28ac0330f32 0x185a28bcbd107d6) (w 0x169c29d85170afa 0x11fc16882d9114a 0x2e7417c89ff08ee 0x22f448387450996))) (q (q (w 0xc4c089855b1212 0x132e0d3834f10f6 0xd3c04084ab1d31 0x20644c81730dda) (w 0x1266555849913e5 0xb4c16c84790101 0xb4c16c80808957 0x1c142a789fe8103)) (q (w 0x30a401e86c907f2 0xd3c2558081071e 0x126434082db0d4e 0x32c16982d90cc2) (w 0x25a438d80d31132 0x20610e804b0d46 0x2041c683f30079 0x1a9c1a7804b0d46)))))) (q (q (q (q (q (w 0xb6433084990d02 0x34c44c80cb05a6 0xb4c24c8509043a 0x34c065834f1132) (w 0x2063538661043a 0x1984030804703d5 0x8e415540478d4e 0xf0c14e82eb0fa6)) (q (w 0xe2c1c38c1507e6 0x12c0d3834f1c06 0x87406580d30c46 0xf34119854e83d7) (w 0x389c4ff8371071a 0xaac341829b0e0a 0x69c1a7820b053a 0x74c126831a8417))) (q (q (w 0xc32b868f06c6 0x82c24c8623182a 0x25a438d804b0d46 0x2041a781a7008e) (w 0x32c06986610e5a 0x44c2ad8899043a 0x1a0c2a38a1e8007 0xf43eb87050d92)) (q (w 0x1a8c1bf80030fa6 0x11c0f5821d0096 0x1a9c040834f034e 0x44c2ad88990cc2) (w 0x1c146fc82aa8007 0x109436686c90c62 0xedc1f582eb0fa6 0x11c02580030706)))) (q (q (q (w 0x44c2ad86a70102 0x34c0d3834f1132 0x24f2001c4cb043a 0x1c4c1da40819bd6) (w 0xd9c1bc41d38ebe 0x12fc12d41eb90da 0x8ce228868a8417 0xf4475180571531)) (q (w 0x8e60fa886c80af 0x156212dc56306c1 0xaae3a3829b9192 0x1260598049015d) (w 0x13fc27e824d05d9 0x23844b88561064e 0x93629782d705be 0x37608180dd0255))) (q (q (w 0x2cc0ea808f0919 0x3a8a18dc28f03fe 0x2c5c5854361811e 0x19c6d1437183b2) (w 0x19e32c80ff0002 0xc3a07fc1b90401 0x32245908d8901b2 0xe0e085817f06f3)) (q (w 0xb021c3c4bb1395 0x2d3467042c183ae 0x30e09b80c2871b 0xc9c76e830905d9) (w 0x1cb43ac84fd09fe 0x4de2e985610e1a 0x25c447084730e71 0x126c0e38c34876b))))) (q (q (q (w 0x25c44708b571d6e 0x330c3ba43b78ac2 0x7942e843c3860e 0x37741ef8bca879b) (w 0xf7e0198c9d1662 0x10960d38d0f1c4d 0x16e40e3870b10a1 0x1ec3998103057e)) (q (w 0x21cc1b3805b00ea 0x7940c444738066 0x2d845dc81c710f2 0x1b0c36489710e0a) (w 0x31466d8869033e 0x10541a780f3025a 0xcc439819301aa 0x4042db887108e6))) (w 0x203 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,41210611507923791011520323159985659945),(5,119860593524869),(6,1581108),(8,119860593524871),(10,119860593524883),(11,7121222419309793476741),(13,1333091880732368901),(14,56497869158019043824780075127055523860),(15,1207024627612819469),(18,11363505130768278126597),(22,552185640495951973558009462929),(23,136352395108437),(24,15385147562958229315620),(25,2040039),(26,138555177050236),(29,14362550358),(30,99143944944950097314693188),(31,10551960982613844508679),(32,1121521665903853652),(33,284382280405248760023126927619183969521406245439946756),(35,1873534831133229063),(36,7674638256168252833927),(37,15089819494550180372486),(38,1157548813722370198),(40,15384998935372755279892),(42,16711688345),(43,574474001590633503573375467560),(44,20605326109425830416182819005244112918),(46,130880867070920388507861017),(51,983027765271100899545273770025),(56,123155503390753),(57,79723788034088),(58,84121834545192),(60,79723788017704),(61,84121834528808),(62,84122371432488),(64,9335137994716076277824),(65,684622468900487209),(70,56494340006366492162824743079242678276),(73,7708216907519667890909367100678188),(74,67707667772822829113090073),(75,1044931881714384936),(77,16711950460),(81,67076719607873),(83,136902083248192),(86,62871743399174749788635270),(93,31058091872988832152401219494363735365369504915460),(94,4612194981816908103740),(96,68916594002295811442384937),(97,102814404739219),(106,463926292795531286),(107,13577312601639481778217),(109,563000536795193397),(110,972894628239057043),(111,10000425012),(114,4362502177),(116,487335527000796358573901588477979444715540),(117,68917036543978810460512297),(118,10000310324),(120,7822104116319625445429),(127,8560320671284064198696),(128,75263897385217326599299112),(130,136903627317395),(131,9334975827191507599500),(136,37783433323410446352719904),(138,4612194981816908349525),(139,136903559970902),(145,1121512865716142144),(146,9187446902900583858229),(147,500955129575731389638615141310786748121154),(155,8437791914285055619702168691769384),(156,120406590783635),(157,16979255381),(158,4169428084752466444353),(163,1744948),(173,235851754364960),(186,1531279404482338836),(189,13577312601638340780073),(197,154485746171929),(198,136905304703076),(199,15385147566805177770004),(200,684626314707345432),(201,8322211925),(202,131407076270254),(203,9445818460808271995045),(204,3800484193329771479060),(205,129667624807785148856156185),(206,4237604392511168465614293986215336967884095532),(209,131955825295492),(212,15237519568273341603862),(215,10773348923201055662084),(216,1860047125753815062),(217,95118829854760),(218,125905692565544),(219,90718635196456),(220,125905155432488),(221,479138177808791629520348145696749822427168),(222,11363649245956354228265),(223,140750441693329),(224,3468280652822080593940),(225,1026911433608568873),(226,12618689956779578343446),(232,1324083581899038726),(233,1927602769834524742),(234,11745419304),(235,11208286248),(236,15503515688),(237,127558852403350),(239,32040076422542922892279874),(240,519972228317351984283084773371408185507884),(241,4612194981816908365865),(242,136905372803112),(243,521333357602486624365884522174080256286769),(244,29319845686869884097708052),(245,12618689956779578343449),(246,139104327958612),(248,124825391345890243123552265),(249,1032519373351505834279147315225),(250,136354877808727),(251,37783101291024319976538153),(252,8486515704233572622542),(253,18777495598732707710884520403459850289),(254,33854018585804027250180135),(255,792724804889280552),(256,1044931881714614312),(257,210014103380027),(258,1117024664621449257),(259,1044931881580167208),(261,1117016417613045964),(263,1806001728584532012),(265,80273342496821),(267,68725986828341),(268,436896998315573313),(269,15503728815),(270,454910295165706260),(271,4169428084752130506774),(272,309518561313305554164122075180),(273,119996218070688392208777220),(275,1387137825576951828),(277,508960090045620249),(278,484580037223544979833145699940831389499438),(280,8855477605656192761988),(281,9187564039927376830671),(284,136354878636145),(285,13825794191),(286,7637744768020833730696),(287,1121528813937500375),(294,8376944685474137488404924212879400),(296,33854018585804027585839148),(297,1720437186975481921),(298,88866378125544097398915097),(299,562997787881881622),(300,131957436039345),(301,1657386792527913039),(302,8117540287062320873620),(303,1080991469421576390),(304,1441214007527940121),(308,51343966918200530299349478621498015797),(311,123624471449220305413021728),(320,34714633822169376651974337611067888152219939373064),(321,106114751782952),(322,1787965337627672585),(323,1139543209829220512),(324,106114751766568),(325,309519165886922851918857912373),(327,106114751537192),(328,132504104607784),(329,132503030603816),(331,4612194981816908390485),(332,3800466178930859606048),(333,227055258755097),(335,995364242964619324),(336,9297843628468399939605),(338,562997786539687968),(339,1153045214162165905),(341,209463072710681),(343,11363433067675876794373),(346,103365100077108),(347,136903425990740),(352,118210251776040),(353,136904835899432),(354,136903559790678),(356,126035128889805807785902133),(357,623988277804234894565006475317),(358,14020088513050473963612),(359,12544222867120810532889),(368,59489849110446716093548894898014552070),(369,63477898743232356870095252235209056276),(371,16980385985),(372,103915527094324),(373,32039670540121858879045636),(374,32039153918680209994088487),(375,4501514517374651056198),(377,1139543211641413805),(379,117111680180356),(380,13134536697924198768681),(381,1135012671898640437),(383,210022761750653),(385,279808000370424893023302664236),(390,9445602264931850518678),(391,9798992004),(394,13245325257006199382081),(396,981903480318443653),(397,515041393064776327502744322088),(399,1013431976446238865),(402,32040334654437557770166290),(403,1720443784716410942),(404,4612194981814492110873),(405,4612122919274396909628),(406,3726679202636423929881),(412,3726535069304258691113),(413,8892344033167883149352),(415,7221384604042931439805398318759940),(416,1022572326136232493918474911748),(418,10330559522983360274449),(419,4237311749177297981555786200275051154778791982),(426,2292187139941215097370564656316460),(427,12545173134338767101957),(428,11953940565911115702276),(429,14227914836),(430,435607954788752551007933974169184330989574),(432,869299742315782285),(436,1085480223091335304),(439,1860048775423705126),(440,1860113646005968936),(442,31133049971380634846961686),(443,1661854653530554376),(444,972895727750684822),(448,136904298946775),(449,118761685786777),(450,34155733486817281692606484),(451,309519165997567281514701865006),(454,1080991469421248662),(456,15053020595190753755202),(458,33853944789819433645621292),(460,277332120254960645426268094510),(461,277331515718263861816842534956),(462,1661845856363642888),(463,9445746381771072979106),(464,1720571877149515823),(465,4501514517374382506009),(466,8486398587000874860689),(468,812186592452338919386493542404),(470,114860939934234693262360653),(472,37783101327077308130410554),(474,1022603762376632750021077123122),(475,15237983500611168903271),(477,65289926796034817613103129),(478,76170738909512336157253657),(479,1585320401323090000),(481,11806925092661924208681),(482,911161349783844494285801537584),(485,16711360596),(486,1153058409979510824),(487,227056735150159),(488,127558852591656),(489,33249039131141550169653268),(490,128452427041132916653998094),(491,126457864577158),(492,309517049860788540262652026926),(493,106115691118616),(494,2535578531065224425210870703341584),(495,136903694934169),(496,210017862000734),(497,114860054490519156277485576),(504,34155954870289456265691158),(507,37783101245989972903010321),(512,2271892347914856037619194541916176),(513,529896369865665727575628357657),(518,132506789388328),(521,4612194981816908103728),(526,2535563671855190409825249164050436),(528,563012082607030357),(529,128108608659496),(530,31133566480218547810541588),(534,30528956027997584833716241),(536,53331683188784),(537,487303127007551872439725161050508020252712),(538,132506789404712),(539,1085473623269703704),(540,1080992019110461481),(542,62128917061673),(543,14966907031),(544,1265573625080586257),(545,1612345296145489967),(559,8892375584755567099944),(561,18135842811238431282331656),(562,122060220711059),(567,1531276106215890964),(568,1711436583985127484),(570,122608030015634),(579,262472305979671137239970709570),(585,3800484190580992426020),(590,1139547061073059940),(592,2150175607069564678944540112306220),(593,436896997912608790),(611,58488567378209362450399145763029745696),(616,37480869849646856606982210),(622,2398355975301677449233),(624,15385147562959034818613),(627,1121528813467148328),(629,37782842964560689389641781),(630,131956026753228),(632,9187442435581618233369),(633,1945617168343810110),(634,1002834193910409017964586123268),(635,9335137996365947764900),(640,4501514521223411400766),(642,25691887514817985297719318),(643,19647258394216945212899348),(646,72846562344935913623519272),(647,15238055567002373464151),(648,454910295165706265),(650,136896043286552),(654,4501428926437111578646),(659,1873559574641500228),(666,876630),(667,279807395833728110513388732462),(668,34155733495845924578508832),(671,4058720597062304907296),(676,9187455935386055524416),(680,37480722248663321505382449),(681,188022327492615),(682,34156213151735781605679149),(684,188022595969049),(685,548888),(686,3023121),(690,7047219239443092963360),(695,3579091732099496271904),(696,13503521126143398363182),(697,1878056575655247892),(698,7181443097),(700,30528513261094473681895444),(708,911213333594141958286417928200),(711,132506252222626),(713,15975317252734615683097),(714,193521630584849),(717,131951194325124),(720,13577366650331427348521),(725,19647332230744382502076436),(733,529902414494705247877689942041),(738,1876020),(739,11363685274753373151252),(742,102762605791365006471888902),(747,563009331411771440),(757,4612194981816908365884),(758,61146779985817524549330004855967055916),(761,115465919339359775612452942),(765,594280132240850509983488901145),(767,1157564209166024768),(771,1720437186572705854),(775,19647332235236435579535368),(782,1751958533056086060),(783,1787965337157812228),(784,4612100396326377136148),(785,1823994134176776196),(786,1842008532686258180),(787,42540427780243015090040092231427325960),(788,15385147558008749203476),(789,7674638263316085088398),(790,3481897),(791,4612194981816639914016),(792,3547445),(793,3449113),(795,563012082741289052),(797,3547409),(798,33854018585804027250196524),(801,1445673074249859080),(803,3514649),(804,3547417),(805,391859901187923993),(806,3350811),(807,1860048775423967270),(808,3547423),(809,3252517),(812,3252519),(817,29319919505397767626555414),(818,4612194981816639914064),(820,3547433),(821,1769972931565568044),(823,1783483730447679532),(824,307041169819187842248950251586),(826,1842030525603495980),(829,1261037034399776773),(831,227056064061505),(835,37783101282031963524636692),(836,108210667235642776568061984),(843,3547457),(844,3252549),(845,3252551),(846,3318085),(848,218259904036963),(853,3481929),(854,4612100396326712680468),(856,14942340130748496445506),(857,15385071001762416197637),(858,14610298737421724516418),(859,9445854489604888641688),(860,124826092304153396034289690),(861,126035128804232467466305562),(862,129661795582611912733114394),(863,3318109),(864,1878054376632369229),(866,16980574308),(869,4612194981814492069920),(873,28412671639275495575904288),(879,1612350795918622807),(881,127558852329583),(892,127558852731015),(896,10330559516385485201430),(897,3449189),(898,3481957),(903,3449191),(904,3481959),(906,15938549880221713530900),(908,562997787680620609),(911,8302034751048126169233),(913,348491185592990003398932198676129231609876),(916,1015860),(920,3481969),(924,1860053722890649650),(926,14020088513050473570349),(928,118207835963539),(930,15385039458423552778281),(932,1715933587817988144),(933,51177427936563469212387987540404125700),(938,3137845),(939,51177427936563469212387987541813526534),(946,53330676514869),(951,136354073264332),(957,1612350795918647383),(961,15053034108739421585474),(966,1878069770868924493),(974,4612194981814492168240),(980,8264825944947502260245),(981,8855121764102300934165),(982,60479649620016),(984,136349710737540),(985,123709353918617),(986,4259943248836475756883808318666123194986348588),(988,2398355975300804935697),(993,28412155116929533650141204),(994,131951395651636),(996,11363464594522804396052),(998,27039029280733547775747421557626470067417999810585),(1000,4612194981816908029997),(1001,123314344747336099095494722),(1003,13134545706772720951337),(1004,74959009049679519663169556),(1005,945823972746265076228533207084),(1008,4612194980714644938793),(1015,62129319952471),(1019,131955690741894),(1020,228704928890905),(1023,28413151353713248545480726),(1024,274853821697529830814421303340),(1026,549486988999794713),(1028,36876406926329292692013126),(1030,262470492037476332793527484460),(1047,14648255077280829849604),(1051,2039860),(1054,1585329197751697495),(1060,136349240836228),(1068,107599010140683813456879657),(1076,1531279404348096532),(1083,563009331411722265),(1089,7748182557097831983063236356816940),(1094,1387177408666705956),(1099,1720442134777831503),(1101,269902968640626434002379194434),(1103,15385039467769401614361),(1109,29319919473851127208026134),(1110,29319919527894322736472084),(1112,1481734860644581396),(1113,210015110283326),(1114,1540282755446382614),(1115,14021056788619625930829),(1116,562997786539532305),(1117,210013029818430),(1118,3416421),(1121,463924093771915289),(1122,11363577191111498047513),(1124,3383639),(1126,3416445),(1129,37783433354953239219109920),(1131,1720442135448969278),(1134,1540282755446104086),(1135,1531274456680013844),(1136,3383679),(1138,563000536795168828),(1139,3121521),(1140,15384967400829514850329),(1141,227056533880894),(1144,1612349146651205702),(1146,3121473),(1149,3137889),(1150,1724931989905735712),(1152,176479804309566),(1153,3121461),(1154,9445602263833278513314),(1156,3416405),(1158,13209345994085242626116),(1159,4058720597063177322528),(1160,972894628239057032),(1161,3514721),(1165,210015110414430),(1166,3449173),(1167,1720443783642538031),(1169,1228863),(1170,29319845709414273399390228),(1172,210015110414398),(1174,106114416132246),(1176,562997786539589664),(1178,2150170653798176453410861072367660),(1179,1000352269977598010409617891360),(1183,16980574292),(1184,2072660),(1186,262470492037476332793191841836),(1187,2072628),(1188,136349105725449),(1189,96718677764131257546350633),(1190,6973432271944817221673),(1192,210014103674945),(1193,1720437186975481918),(1194,3416373),(1195,2793781),(1200,4058707070319363227680),(1201,3514709),(1202,9297843613625530097688),(1203,20771479621279251839931340023090495532),(1204,14647097636781151133702),(1206,138555176222816),(1207,562997786539630617),(1208,3383655),(1209,2941285),(1210,34156139355750087683940357),(1211,210013029646387),(1214,1819512527466643500),(1215,4612194985664729186352),(1216,4169459608299785142320),(1218,10957789352236864012308),(1221,115464959982556156892053566),(1224,37783433282875301464145940),(1225,208915598639164),(1230,4612194984565821653040),(1231,33249260383959851418828825),(1232,4612100385331395133472),(1233,18135842865286575351300104),(1235,3579082729299831341076),(1237,188023401308247),(1240,70617752574672206583436846660133158978),(1243,3449175),(1244,3137879),(1247,3449161),(1249,4169401060404446363656),(1250,3579091732649788833800),(1251,106115557081250),(1253,309519165997544756919495245870),(1254,3579082725450399875080),(1255,14056914439506230026321),(1257,1711498158918287420),(1258,37783433305410893599178784),(1260,3579082729299831734292),(1261,9445818439365111021713),(1262,53171412006154455839760145351451254816),(1264,193520556703769),(1265,1026926273861558336),(1266,4501442454832206561312),(1270,4612122915425703395350),(1271,4501514520122959978537),(1272,3514711),(1275,1711436585461653596),(1276,1531278304836354068),(1279,13134568224770857803817),(1281,1585329197751697440),(1282,1153054008711332000),(1283,37783433305411993916112928),(1284,37783433354935644885319712),(1285,1261030437799796756),(1286,1360499282686944387093446715847649129130197033),(1287,3514697),(1289,10920927384338228887577),(1292,1477224662940590105),(1294,1117016417277452433),(1300,136903559774294),(1304,436899744141484052),(1305,1333091880732508185),(1306,193520556802080),(1310,4612100396326712680473),(1313,180327491051587),(1314,4169401061503958286368),(1316,1531305793096949828),(1318,37783433354950489835978772),(1319,18610530701354691351287750754771795977),(1320,12101573072442370629639),(1324,34156213174251582665654304),(1325,136903425753172),(1327,1261083214357930004),(1329,1135032458006888515),(1331,188023401275417),(1332,15384967400829044949012),(1334,1585329197751713884),(1335,11363577184513824161817),(1336,2695449),(1338,250089580561107947760893739028),(1340,62128246087688),(1341,2398355975300804952081),(1344,262462633281657466569179332624),(1345,27808430103891370167156756),(1347,1540284404713824326),(1348,29319845718424221567590425),(1351,549501283859177497),(1352,193520556802128),(1353,1612349146651058246),(1354,19647332181193240051105812),(1357,9445854485756329459865),(1358,250079908047615781915729231880),(1360,1261030437799796758),(1366,4058747620860099018790),(1368,1720442135448969310),(1369,193520556802127),(1374,187472101801992),(1375,1607853794636169276),(1379,1013430327178879174),(1382,136353871487108),(1384,6896281736338326593711902633959430),(1387,102767107247278954608328724),(1389,24181099080591836279111688),(1393,33551491928950896100589612),(1395,1860043277261791270),(1397,12987016787981905698841),(1398,15089828501747556081668),(1400,56494725401866776300593043830074408966),(1401,1711436585125765173),(1403,196820165517379),(1404,1153027619291414688),(1406,1607802660835196936),(1407,14429765779),(1408,77380144799408473029337248),(1411,990895282853150747),(1412,14020088513050473963580),(1417,6493974569610130817105),(1422,1860055373164896343),(1423,1000289707808124493122297569312),(1432,14429765785),(1433,1080990368634101844),(1434,1080981565830127687),(1435,4612194984565083340848),(1443,1135032458745126981),(1447,1433750),(1448,4169428069906106163208),(1449,1612349146651205670),(1450,11141300287),(1452,1359935),(1454,27808430103891370167140360),(1459,680112269048823873),(1460,8855121781692070961176),(1462,8855391997672062066729),(1467,210015110225985),(1471,15384967400829514850324),(1472,5679589725277450111145773069705236),(1473,1117012568047149199),(1474,210013231210558),(1479,136349642924065),(1480,3023129),(1483,4612122919274463871008),(1484,436899197338763296),(1485,1261054627055607827),(1488,307041169708493863709275947074),(1489,1333091880732491801),(1491,1720443784716337231),(1493,12101519022650443505689),(1495,25636356155),(1496,25636380731),(1497,1896075923175292966),(1498,3137817),(1502,12987070831176964505632),(1503,209461327659033),(1504,1711436585461653564),(1506,1711436584052031547),(1507,8117540287059971874949),(1511,193520556802073),(1514,14610379814311725465649),(1518,1121528811319738528),(1519,1612345298225864751),(1521,1603340847884836932),(1524,63472786966907651102848931733105393708),(1529,1441220604597854240),(1533,1477234008655077393),(1537,14508622630532926236950536),(1538,14508622630536774728974344),(1539,1261060126694121492),(1540,6003845802397697481859374094794756),(1542,210014103388219),(1544,28412966877251568299933721),(1545,1589788262325731336),(1546,14905446628855839596585),(1550,3579091732649654616072),(1551,19647332181198188725927944),(1552,1117014767875842180),(1554,13208332681418425835527),(1555,4501428928088392564768),(1557,19647332235236435579551764),(1559,2951785314162053398536),(1563,1153027619290603581),(1566,1445738495661514760),(1567,1585335794821341216),(1568,4612122918174616682528),(1569,563003285909766176),(1570,14942340134597927993410),(1574,12102064029672805687304),(1575,29319919473846178935898120),(1578,1477224662806241285),(1580,7637821338010592051336),(1582,4169450606049742061616),(1583,1612349146651205719),(1584,29319919527918515347783700),(1585,1720443784716410974),(1587,4501501003276764282912),(1593,1013430327178879126),(1595,62129319837763),(1598,1121528813937426625),(1599,1585320401456799761),(1600,4612194984565821636688),(1603,995364242964594748),(1607,8486515702584237539465),(1608,31133418946813199999303688),(1609,9445746396616225063105),(1612,1540298698834763798),(1617,2072676),(1618,37783101282034714920910880),(1621,34156213124709237045723168),(1622,30528956027997586645581844),(1623,972865490711117959),(1624,15089945617330784911409),(1625,6493974569610265034833),(1626,9445818460804647592017),(1630,3800484194429753286741),(1633,1441187619047546897),(1636,1657386792661942317),(1638,12544200348022960726041),(1639,1720437186371412047),(1640,56826646987983072070380302455355416580),(1642,563000535318757408),(1644,4501514520123564343376),(1646,1477242804748099601),(1647,1121528813937500376),(1648,1080991469421314214),(1649,127008090284167),(1651,1531279404817883156),(1652,1603340847884836900),(1653,4612122917624860639254),(1654,4612194980714980483113),(1655,233650919079944),(1660,1387141674135879699),(1663,1139543211977195665),(1666,1603343596529541197),(1667,15385147574503101579341),(1670,169882734673982),(1673,37783433305411993446514748),(1679,1261061223655587857),(1681,175926222913561),(1682,122060287959175),(1684,34156213174253781957345348),(1685,8301994206003069091976),(1688,12987016787982039588881),(1690,175926223011865),(1691,30527332525343723378384916),(1692,1121528814003601508),(1696,13577312605486631624745),(1697,901327947572999531092253442116),(1698,4058720597062372016160),(1700,8892253978219376681096),(1706,2072663),(1709,34156213124710336557350944),(1711,4612172460519766794272),(1714,1787965337627713540),(1716,1139528367697231896),(1717,14020088513049064284205),(1718,193520556818449),(1719,77380587377115861690359832),(1721,1153027619291414673),(1724,34155733495824480947347476),(1725,61147003104704680988997221355635703874),(1728,36876406926330942429200416),(1730,869299194305052817),(1733,122113314206249757130006560),(1737,1720443784515035223),(1739,3579091727149680435208),(1744,119311306506264),(1747,32039855016569794759639046),(1749,1121515609998917656),(1752,8117526762517664243845),(1754,307041169708493863709477290050),(1758,136899399221272),(1761,67405252188283597323616392),(1762,14130669886753909030948),(1764,9445818456959444811921),(1771,210015110283311),(1772,262470492037476332790507159556),(1775,139103657705574),(1777,67798376576657329583401236832008650818),(1779,53171412006145085557749886066492489732),(1780,13503521126143398363185),(1781,141304224686144),(1782,61147003104704680988952183158996320300),(1783,188022327492633),(1784,68010194893611054184792209),(1785,479138177930515798609600180125229056884768),(1786,1153058409375604951),(1790,1387141674538803220),(1791,1333101226581327889),(1792,549490835948273696),(1794,5699991000398908616757949638287385),(1796,972895727750684808),(1798,3800484193329906098217),(1799,1612345298024652847),(1800,1531274456545263621),(1802,13577312588992682000429),(1806,15089914069593136472110),(1807,2150190453584401461496005454520324),(1808,4612122914324849532953),(1809,262472608284849956897687650308),(1810,29318849481633907656146969),(1811,13134545706773861802025),(1813,1711436585126027349),(1817,1567320846489067599),(1824,1918569482702643314692),(1825,89471357796387604540751878),(1826,62129319977047),(1827,1441187618040913952),(1829,202326246514768),(1830,1153027620231053345),(1832,1657386792527601711),(1834,210014103650351),(1836,869299194305052825),(1838,12953419926),(1839,15089733919008555704326),(1841,11363487112520941248532),(1843,7584145495),(1846,14610330271413866733609),(1847,119688268305299409180672066),(1855,14905446628856040955950),(1860,1603338098971279396),(1862,8412399899736201928725),(1873,106115691282594),(1876,16710983780),(1877,15089819494548301324294),(1878,1720442135448633391),(1879,1013431976379195590),(1880,3948067158065498464297),(1881,8195039380925048224413741102932021),(1884,262470492037476332790977060868),(1886,105562780213273),(1888,16980574422),(1893,2072790),(1898,680112269048848449),(1901,1603340847884836949),(1902,14094969864054763257903),(1905,1657386792527716400),(1916,563006584109310017),(1917,1387163115082653716),(1918,2535563671855448907461402672087084),(1919,2251602508857063349096448023543861)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695665 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9c02a87191031 0x10540c9803310e6 0x406080845b10a2 0x10720c4c4eb0325) (w 0x25c4507841d921a 0x11ce2db887088b7 0x4060808837037a 0xb6c0dececb10f9)) (q (w 0x20dc08080551032 0x1c640de4101885e 0xcc43983670b62 0x6f621780551032) (w 0x19f4019867f10e5 0x15440c81bd0202 0x10d404b410190f6 0x22c00b409783b2))) (q (q (w 0x22e16b8dfc802f 0x7ea0dec69906b1 0xa746158507090a 0x34435684b70962) (w 0xb6c07d8c110a0a 0x18c0d289a283f7 0x246c707893480c7 0x139457185f511e2)) (q (w 0x6ac27743598ba6 0xb7c2a58abf0a96 0x7fe0cf81fe891b 0xef642f83bd0f45) (w 0x54008800b061d 0x84a008cb010017 0x24da00ac07500f6 0x43c15f40758c46)))) (q (q (q (w 0x404430407b83ae 0x43e65883908203 0x1c6a109c2291c29 0x13fa24cc1af0ca6) (w 0x27427644ab93f2 0x27602480b10122 0x274205840509d9 0x24e24c8092813b)) (q (w 0xd5e73f83570c45 0x101623e85e30bd9 0x38ac771819d0b19 0x102e02d8206833b) (w 0x361224cc16d0f45 0xa0c1cf44b1851e 0x1042141c187066e 0x2cc11e82410772))) (q (q (w 0x13844134337811e 0x4043ca439f9036 0xee60ec8b308203 0xb22208c4090015) (w 0x98c58942c9869e 0x294225bc5870b0a 0xc0c6f644cb86d6 0x1841b283888607)) (q (w 0x6c708406187da 0x252c07283208037 0x13b616b8bc486cb 0x166a277c06b149d) (w 0xc3a039c07300f2 0x260098009001e 0x4d2007caff0461 0x4e0b281630172))))) (q (q (q (q (w 0x2e630282f513b5 0x1e2c1ed84b10321 0x5965aa8976826b 0x6463b185110eed) (w 0xfcc264826f0721 0x39544a2426f893e 0x2e9c4a244c995c6 0x16aa27fc4ad1762)) (q (w 0x18cc0cd4505853a 0x20e2283c6910d2a 0x12a429c450998ee 0x43c4df8a428a2f) (w 0x134c28b82d30dde 0xc1c3b2843102e6 0x11fc23c83f9095a 0x110a087c42f0a6a))) (q (q (w 0x1924387812106fe 0xfac3b0875b128a 0x2b8c6a289610bf2 0x5e428287c305b2) (w 0x2514344818c86ff 0x1d6c1f586970e1e 0x2b8c4a88d450ec2 0x1d940b982d905a6)) (q (w 0xcc44784ad060e 0x11e408788431142 0x43e217853508fe 0xd566a2851706a9) (w 0x13da221c4a90add 0x221c1a4819f081a 0x34444f8b7f0566 0xd2618e868f12aa)))) (q (q (q (w 0x1ac37b827f0b25 0xfac33c8c4f09a6 0x39fc4a2866b188a 0xc1c282834905b2) (w 0x34442388990afa 0x1d7c324819a84ff 0xc846f485f90ec2 0x15f4256837f0a0e)) (q (w 0x1c9c13f830501a2 0x16d444c88470d62 0x110c23c847f021e 0x43c2da827f060a) (w 0x2242087c47908fe 0xfac6a28ae30772 0xb6473f8945188a 0x141442388990eca))) (q (q (w 0x92432880128337 0x15b426489610ec2 0x4e32684ad0412 0x224442388990fa6) (w 0xc1c0cd85050772 0x92623c847f0b6a 0x15b412484a90a7d 0xee444883070336)) (q (w 0x66e23c847f0b6a 0x92644c8e1d0ec9 0x12a41f5856b1a89 0x1d7425684c884ff) (w 0x8242b685030e22 0x9240e7836b041a 0x9fc3e9819b0096 0x226418383b91122)))))) (q (q (q (q (q (w 0x11e423f85b5108e 0x5cc2da810f0f42 0x238445d88688097 0x92c31e410f9212) (w 0x12e02589408337 0x5840e7c0f50c45 0x22920b0c937007e 0x8360258209842e)) (q (w 0x9fc3e980131289 0x1d9418382d905a6 0x217c0b9847f08f2 0x224c44e884b0b72) (w 0x12c10682170066 0x1afc60a84308027 0x12e5d0848b07d6 0x8361d783f31839))) (q (q (w 0xc1c3d681fd1c49 0x194401f8e4283fb 0x69c32b87610cd2 0x66c443866b12a2) (w 0x10f40fe85c304ca 0x834025838f08da 0x1d9418382d905a6 0x211c44c8217095a)) (q (w 0x4c037841f02f2 0x36d41d78c1c807f 0x19241ae404b8096 0x3e407a819b8d2e) (w 0x11b45c2851d0ec2 0xb4c13f804b0bb2 0x1bc0bc8765060e 0x211c44c8013095a)))) (q (q (q (w 0xfe01f841f042e 0xfc42e85111945 0xfe0098217114a 0x9943b0805d0cdd) (w 0xb4c57187ad12a2 0x12e0bc876505b2 0x17642e85bf1149 0x10bc00141fd842e)) (q (w 0x7f46518003898a 0x2294009803f0f42 0x11541bc403f842e 0x8362da889283fb) (w 0x92601f8033042e 0x12a1a4c10b03f9 0x296a025c47f08f2 0xd7610b803f0b72))) (q (q (w 0x1e8c44e884b0095 0xce477f404b8b6a 0x1e0413a87650f5a 0x44c2ad834902fa) (w 0x12c2da85b71112 0x9241ae847f08f2 0x4e0098217007e 0x7bc31686931a45)) (q (w 0xa9c3b8827500d2 0x214c0d383810016 0x16dc22882330c12 0xfe2dc88510f22) (w 0x182454d83810821 0x12e2dc88510466 0x16e4124c23f10a1 0xfe025803f03ca))))) (q (q (q (q (w 0xd6c3c8832910b5 0xf2c4b6803f0b72 0xfe00984770b6a 0xf0a025c4410689) (w 0xd241db817d0d1a 0x24a0bec4550216 0x94312409386a2 0x3d43c1895516fe)) (q (w 0x30ac25d868f01f2 0x21dc18381c11a6a 0x20c44b682db00e2 0x272a012c7950f52) (w 0x15844ce897f07da 0xfc2da80248673 0x11541ef40258026 0x3802012c02506bb))) (q (q (w 0x59c24d82db0ba6 0x2c20484d909c6 0xdfe11986090702 0x10921c7c45108ee) (w 0xb6c676888f0f56 0x1e7c18381f68787 0xf7e037864283ef 0x7dc068816b1a6a)) (q (w 0x23840f0440d85b6 0x1414208c68d0a8a 0x5ac1838d2310ee 0x1e6444780d104ee) (w 0xcc274840d1072 0xf0c2fd440d8ba6 0x223a0fbc2db03ee 0x10340fb887f19da)))) (q (q (q (w 0x121423e838f0066 0xfc00985b512da 0x6041a441f7804a 0x7de01281f70693) (w 0x1f6a1bfc45106fd 0x1a3c47089550b8e 0x21dc69a85050d1a 0x1eac3cf816b060e)) (q (w 0x2f21c7c2db1086 0x16dc1948797060e 0x104205ec2db071e 0x21dc69a85050a7a) (w 0x223c068816b060e 0x174c05e88390f32 0x2f61bf82db0066 0x4c408480e30249))) (q (q (w 0x6040828015025e 0x11440fb80bd01c7 0x25b423e8485004a 0x4c23b803f0b6a) (w 0x309c1d981de804b 0x22645c7830710ee 0x174c16d87a1108e 0x2f6012893e807f)) (q (w 0x2f44528013007d 0x1444362403f804a 0x2e3c52f40bd8f42 0x614149820b1a92) (w 0x3441a2877f19fe 0x221c1a78e050f42 0x1e8430180bd0b7a 0x2e3c1ef8d22817b))))))) (q (q (q (q (q (q (w 0x228413b87a101a2 0x4c43d803f017a 0xc82084c02508ee 0x19245c0412587be) (w 0x254c4b0876104c6 0x1dbc26d80910936 0x6146f881f9143a 0x13e42b0804b0efe)) (q (w 0x10fc0ed41df81a2 0x7642118ce104be 0x1a5c328816083b7 0x21a42bc86cd035a) (w 0x11b40ed8887069e 0x2c7c35f8489082e 0x12fc10587c3074e 0x2264009887b0936))) (q (q (w 0x22842ee80d1108e 0x29d20b0c025060e 0x2b1c639835f01e6 0xc7c26d800b07d2) (w 0x29c466e41db830a 0x37c40ed41f7868a 0xd3c0fb877f030a 0x22440b085bd110e)) (q (w 0x2e3c08480d103be 0xfc05e88a1060e 0x11dc009887b0f42 0x7cc24e41db804a) (w 0x94c16887590be2 0x126c10584d70382 0x235a0e0c89101a2 0x22418741df8b52)))) (q (q (q (w 0x2760c2823d013a 0x258434987310789 0x2720f9c3071a46 0x1924279409d80e6) (w 0x1194142835f0242 0x24400541f7816a 0x61450e809d0166 0x9541b741f980e6)) (q (w 0x161439b872b0c92 0x119c26886710766 0x195c71981f703f2 0x83c335866f0dca) (w 0x7cc131827304d6 0x7045c783070a0a 0x22442b0804b0efe 0x1e8406888471132))) (q (q (w 0xfc05e88a10bba 0x21ec0ed810908ee 0x132025c0250026 0x2741318a9501e6) (w 0x137c3b7837308ca 0x3c2026c185143a 0x1cc08380ad000a 0x13457f80910726)) (q (w 0x7645c787a1143a 0x359408d4005830a 0x1abc35386b30c92 0x1a7c719803d0a6e) (w 0x83c335866f0dca 0x136268827304d6 0x25544848357113d 0x1a3c2b480f901ea))))) (q (q (q (q (w 0x13469181f3152a 0x119c2de8887069e 0x17744238899085e 0x344183850509f2) (w 0x2f40258b8f1142 0x11dc009887b0f42 0xd12026c025007e 0x143bf827b0316)) (q (w 0x2e3c1838161009a 0x2f445081090096 0x107c009887b08ee 0x943d0803f01a2) (w 0x8bc44f839a800b 0x12ec34789550566 0x15f43ec88771a6a 0xb6c3d080d1108e))) (q (q (w 0x229401f848508fa 0x24a2025c025000a 0x141434683b111c2 0x2e3c18388771a6a) (w 0xb6c23e804b1142 0x3444238005114a 0x1601287a1007e 0x114c0c0810b06f1)) (q (w 0x14009887b007f 0xfec1dd4005804a 0x6fc0f281670ee2 0x243058c7d17ba) (w 0x16e440a88510f22 0x12044134013800a 0x182c1e640259032 0xef424080ea8097)))) (q (q (q (w 0x942db804b009b 0x142da8013083e 0x27601288148027 0x18c445e88cd0085) (w 0x1bb406680c70cd2 0x31fc62788ab0dee 0x59c3b8804387f6 0x16dc4298bdd037e)) (q (w 0x217c42b882900de 0x182c24d842f1b56 0xef2075c009089a 0x113407584810b6e) (w 0x2144288847281d7 0x16d404e80eb0f2a 0x3ae0028013089a 0x9c0038475029d))) (q (q (w 0x75c103807f0052 0xafc10a82f1032e 0x2414881bf1cba 0x27430580eb03ca) (w 0x4c226843b0b6a 0x9e019800508ee 0xdac05b80231bb1 0x22ac60e8c4f06c6)) (q (w 0x1dc41fd84ad138a 0x11ec50281bf02ce 0x20a4428806f0906 0x36ac42f835b10ae) (w 0x8e004809d0c16 0x8e01185b70099 0x25c44708bb106b1 0x6fc3b88c7f0dd6)))))) (q (q (q (q (q (w 0x11ec272848d095a 0x214442985d30906 0x217c1ad88571052 0x16dc305842f1b56) (w 0xa60048005013a 0x6b46b2871b1a85 0x22f42b981190852 0x1abc35386491212)) (q (w 0x6fc3c0806b17f6 0x212c4448b470932 0x11fc24082a10f46 0x136004860b0afa) (w 0x19043538c4d0231 0x16940ea819480ff 0x67c29d82010b3a 0x22f42b980b79db6))) (q (q (w 0x59c3ba806b00fe 0x7941488a05037e 0xd3c01988730c16 0x1ea400485b710e2) (w 0x16dc014804d0f2a 0x4c2da809d0046 0x1421780270b72 0x12b40b68d788027)) (q (w 0x1bb4484808c8047 0x134c1b1836b00ca 0x9e1fc8a45183a 0x1542014c0d10045) (w 0x351452c8d5b0bb6 0x12b42b0816d0746 0x1fe2b08500809b 0x3ae1a7806b1839)))) (q (q (q (w 0x3c600285b90139 0x216a083c28b0f2d 0x2152084c8a30902 0x1320a7c8930902) (w 0x25943c8404d87f2 0x136274804c82c3 0x9e4448b47004d 0x150432782ed03a5)) (q (w 0x1bac48985db0616 0x62e6c08d4514b2 0x11fc0268499004d 0x584019814f10be) (w 0x2a3a013c42f0a6a 0x53c013804d8ba6 0x12b40b081090066 0x96c4f78346804f))) (q (q (w 0x1cc439e80e90bc6 0x1d7431888cd0e1e 0x318c3b087590eb6 0x21cc2e9883110ea) (w 0xb7c3e441618066 0x65e25d8944832b 0x25c439b840501d1 0x72c519865f0cd2)) (q (w 0x22c0ca819704ce 0x4820cbc48508fa 0x1a14323870102ae 0x21d40378197832e) (w 0x58401988731062 0xe220b0c47d090a 0xd8c1ea827d0142 0x18744a2867707da))))) (q (q (q (q (w 0x26fc3ae85610672 0x542050cc630eb6 0x23c039814d017e 0x12c475181b5066e) (w 0x1ce0048183051e 0xb5c2028bdf05d9 0x21c42f582ef16a6 0x1c3c398873d0b6e)) (q (w 0x1d643ad875d119a 0x1584418887518c6 0x174c43c803310e6 0x1cf41138748817f) (w 0x744255414d8a8a 0x41a889090e1e 0x17d40d787590eb6 0xa7416b83090562))) (q (q (w 0x39bc4a286530cb2 0x67e242847d0ba6 0x25140cf83091a19 0x67e242847d0ba6) (w 0x564131840b0231 0x6e449485871aca 0x192447087310032 0x1d4c3a3874f0346)) (q (w 0x8942a2873d1d46 0x162a0e0c0090ba6 0x1dd439883fd04da 0x271c2fa80730eba) (w 0x7040cf82430616 0x13a416184bb1cde 0x1584418887508ee 0x174c43c803310e6)))) (q (q (q (w 0xb2409b40738012 0x174c246853d10ea 0x21c4019887309ca 0x21e40b080bf00e6) (w 0x53404580a080e7 0x158463187610c62 0x1ea403940a18ba6 0x9c3ca885112da)) (q (w 0x4c2da80f10b72 0x1f5c0378afc8027 0x1ce2db8438804f 0x71c0ec864f1121) (w 0x21a4667808c817f 0x19402f890911c2 0x134c62786ed0dd6 0x217444c80d107f2))) (q (q (w 0x12b40b688871142 0x23643d885d08fe 0xa3c2b980bf03fd 0x1dfc37686eb00b6) (w 0xd3c07584d3183a 0x3ae44388a107f2 0x3c62b0818b09a5 0x232075c0d101d5)) (q (w 0x4c2df87a10b7a 0x4c256887a811b 0xbd41488904829b 0x1c8a0b0c00905e6) (w 0x221c0b08ea30172 0x2346f582f30102 0xbd43d080d108ee 0x209443d85bf10ba)))))))) (q (q (q (q (q (q (q (w 0x20600480050026 0x14f45798b5906a9 0x76439e85c3110e 0x36043768891119a) (w 0x1dfc0b683ff0b2a 0x1441284ad037e 0x11ec24188471132 0x22842e9848110ba)) (q (w 0x1ad2046c8a50012 0x22ac52c8d650ace 0x221c29e83f912ea 0x22640a6816d0b86) (w 0x217423d8483108e 0x23445088a50902 0x21ec3d080810c22 0x23f444b408d8026))) (q (q (w 0x25246cb40b987d6 0x165c22f414d8efe 0x1e44e380b303aa 0x60c0df8db10112) (w 0xd620b0c0090522 0x174c2728baf091a 0x8020c5c8e112e2 0x10d40ec80970056)) (q (w 0x31fc375818b1122 0x211c44c81610efe 0x75c15f402b8522 0xac0c5cacd061e) (w 0x3712015c87b110e 0xf241c88625035a 0x1944489816313c2 0x14743b0875f01f2)))) (q (q (q (w 0x4cc17e88911166 0x1d0415e81c703b2 0x2d4070810d15fe 0x5b42e188870056) (w 0x174c42e88471132 0x11dc25688a510f6 0x11ec2418005104a 0xae43d88a50902)) (q (w 0x10e03481770085 0x27140c182951965 0x1bc029804f029a 0xbc4496404f86be) (w 0x223414040538012 0x255445e88cd0c5a 0x3cc55086410c8a 0x1dfc0c18db100a6))) (q (q (w 0x209423b806f0086 0x15f44238899000a 0x217444381a702da 0x2c2029c8a50902) (w 0x38409c83691706 0x20c0c1829507d2 0x1bc0a689c5061e 0x2b34224835f009e)) (q (w 0x1441285c300a6 0xac256848110ba 0x21ec3d0816d011a 0x13e0098081114a) (w 0x238404581950991 0x484320863f12aa 0x174c05c83911cbe 0x522029c06f02da))))) (q (q (q (q (w 0x36c404482e508ea 0x1a607780070306 0x226403480430efd 0x2ed40b24069908e) (w 0x199a058ca9d0242 0x397c604839102b6 0x77405880cd018e 0x226401b80531122)) (q (w 0x1bc0d3816d108e 0x13041f28dc2806f 0xc3c04180e10272 0x1dfc0c18295006e) (w 0x2b3442388990086 0x221c034887b0f42 0x209423b804f0b86 0x217423d8483000a))) (q (q (w 0x23401584ad0902 0x21ec3d08081114a 0x86c4e340138026 0x349407783d704ba) (w 0x112c26d8c211d5e 0x11dc015c009030e 0x3a01bc005104a 0xd7c177889103b2)) (q (w 0xc644438acd088e 0x126c25f84bd0b86 0x22842e9844b006e 0x1441282e7114a) (w 0x16145c88c06801f 0xaca01bc56100fe 0x6bc1858ead0eaa 0xdc2f18545033e)))) (q (q (q (w 0x194c2b080d10ba6 0x2ab201bc4bb1cde 0xc2c12286311df6 0x2844bf85e30ec2) (w 0x158401b8cd918c6 0x121423e80d10ba6 0x8041b98258806f 0x108c0ec83d10a16)) (q (w 0x640dc80371122 0x226442388a109d2 0x178c2c24043800a 0x283c5bf8735009f) (w 0xd44032838b0d4e 0xde0688561006e 0x224421181d90719 0x13a40218acd006e))) (q (q (w 0x1444c88471142 0x6e403c831a806f 0xd8402440438012 0x14e004828f0582) (w 0x2bfc75181d90749 0x14c18781a308ca 0xff43bf828f0086 0x228442e803707d2)) (q (w 0x61c0048005104a 0x209417388a5001e 0x96407f4069800a 0x2bfc2858373061e) (w 0x1fe0ec83d10df2 0x1a600980690f41 0x12dc1f485610079 0x20604480790166)))))) (q (q (q (q (q (w 0x14f427287d1026d 0x2bfc029830e8107 0x224401e81d907d2 0x1a6c14780810106) (w 0x149c66e8e6f0efe 0xd3c16486a70e5a 0x2174443853d085e 0x209444c88471142)) (q (w 0x61c034803d800a 0xb9c45287a1001e 0x1a60098005104a 0x135c57f81d9191d) (w 0x24402980ad159a 0xa3c02181bf03f2 0x22841f483fd0efe 0x82c25e84bf030e))) (q (q (w 0x3c42e80370012 0x1441282e7114a 0x61c0078069007a 0x209417388a50f42) (w 0x3152007c013000a 0x108c03f403786a2 0x5a41ce858a807b 0x10e037827907fa)) (q (w 0x178c12d89ef1df9 0x1cc40ca808b01d2 0x1d6c3ae86310e1e 0x14e2e98ab10ec2) (w 0x21740688069832e 0x211c44c806f0b86 0x209417388a50f42 0x3c4508013000a)))) (q (q (q (w 0x22c4a2407f9122 0x300c32081a112aa 0x20603780d10e02 0x2bcc041c56912cd) (w 0x19041388581119a 0x39bc6b287010102 0x121423e85690ace 0x390c5348660811b)) (q (w 0x40d283510cb2 0x3442b3808d1cde 0x1843a5400180de 0xdc2c289450bc6) (w 0x255435587310116 0x11f406886410c8a 0x1861388267090a 0x18c4398804f0ead))) (q (q (w 0x5542fc87610eba 0x1c0450580f902ae 0x2264133827100c2 0x2602027c0d1108e) (w 0x1c04505815702aa 0x13c2c587370c92 0x240c045404f81a2 0x9c42c18945068e)) (q (w 0x1892030c5d304ce 0x7240d285e319f2 0x28cc0f785871dfa 0x18b439881950116) (w 0x344320864512aa 0x121423e839100de 0x6944c28e42811b 0x35940ab809182aa))))) (q (q (q (q (w 0x2343808a0b01f2 0xfb4737865900c2 0x22640378001009e 0x13e4450800f108e) (w 0x121423e87a101a2 0x209417388a510ba 0x1fc2e18013000a 0x3e40488d6480ff)) (q (w 0x196404687011416 0x13c1f68e6f00c2 0x226403780530002 0x217423e80d1108e) (w 0x9740778c208003 0x11dc288885d0896 0x22843f082d1030e 0x1441282e7114a))) (q (q (w 0x338c3fb825c809f 0x61c23b80010896 0x209417388a51142 0x78c1d38891000a) (w 0xb44027849b0416 0x1e8403f88870fc2 0x1441282e7114a 0x600788a10026)) (q (w 0x4c007c0090b1d 0x60008005104a 0x2457c82891d45 0x18340c38283009f) (w 0x14e00480130002 0x1fe009809b0001 0x1c345ef89cf068d 0xb2462e85271a52)))) (q (q (q (w 0x206c4f184e50a7a 0x1584408881f0b6e 0x174c019881d1046 0x16e440a848508fa) (w 0x4002805300fe 0xcc03985d080a7 0x422880738c1a 0x1a203fc01300a6)) (q (w 0x2074408881f00de 0x16e440a80d10066 0x1fc411809b0f16 0x4c000800500a6) (w 0x2c2048c9280a7 0x114423b82330702 0x4c00080530c12 0x1fe2dc80c080d3))) (q (q (w 0x16dc3048069079a 0x4c000845100a6 0x1740178001800a 0xe0a009c005104a) (w 0x4c240885d1b42 0x4089842f10f6 0xe0a009c005104a 0x14412801308a6)) (q (w 0x12b407840138002 0x16e42da809c80a7 0x14000801300aa 0x600080130692) (w 0x16a44708ab11121 0x3ac63086eb007a 0x228400084ad179e 0x16fc42e816d01a2))))))) (q (q (q (q (q (q (w 0x18ba002c87b0f42 0x22440b688a10002 0x106420b83248027 0x221c29e88d280bb) (w 0x228401e85d3095a 0x2294009816d0002 0x1643d87a1000a 0x9043a081b30315)) (q (w 0x155c0a08143027e 0xa1c1988ea305e6 0xa4418982f51bd6 0x2a002c009000a) (w 0x19ba009c497091e 0xaf2034c2d705be 0x192408c80f30aca 0x5b425684d30dee))) (q (q (w 0x2463bf894907f6 0x27625685650961 0x5b462182d10122 0x26405240918002) (w 0x359431a8069003e 0x22644a483fb1a3e 0x3343bf816d108e 0x192431d809d0122)) (q (w 0x2f3c46982d10dee 0x12b40b680011886 0x1e8400288a50ba6 0x73c6c5400590f6) (w 0x1a5c0bc88471132 0x21ec4508aeb0dee 0xe40328001104a 0x19240bc81e90242)))) (q (q (q (w 0x22841fc8aeb0dee 0x7e000887b104a 0x17c08f80451385 0x7c06680c71bce) (w 0x1bdc34b864902f2 0x21ec41288a115d6 0x140008899108e 0x3d4277401f8f42)) (q (w 0xc8408d81210496 0x243c37b86970c92 0xc1c2568bcf05b2 0x211c00081790eca) (w 0x88c33740398afa 0x1924691824b09de 0xb4c48786f70d2e 0xc1c2568bcf05b2))) (q (q (w 0x33406381790eca 0x211c44c80010072 0x7c2be887b104a 0x39b2002c7a1000a) (w 0x32945d183e3037a 0xaa433488cd137e 0x1bdc37686ef05ae 0x280c4e689d5019a)) (q (w 0xfe40378899070a 0x16fc45285d302da 0x107c45080050002 0x1200fc7a110f6) (w 0x21ec3d0885d0052 0x1f3200fc01f1142 0x65404585e5187e 0x2554466862d0dee))))) (q (q (q (q (w 0x12a432086450c92 0x1bc4568121093e 0x451840398ba6 0x116002887b0f42) (w 0x1bdc26a83eb04dd 0x48432386490d2a 0x375c0344091915a 0x19244708aa11aca)) (q (w 0x2f3c62186f70dd6 0x2660b680cd095a 0x226400085bf114a 0x304c5e7409d908e) (w 0x27443d40a182da 0x1bdc07c819a813b 0x2860bc8bcf0142 0x143d0809d0089))) (q (q (w 0xe6c2f288a4808b 0xfac53781a10b7a 0x11bc26a85b10b52 0x242446686f7084e) (w 0x1904324834b12aa 0x211c50588ad16ba 0x221c03780d10afa 0xd2c1cd409d8a22)) (q (w 0x109c21585e5082e 0x272056c909119a 0x7c002800102da 0x1e84022885d10f6) (w 0x2bfc1188890800b 0x12f405f8c630632 0x2294015849b097e 0x124422588a105ce)))) (q (q (q (w 0x221c4fb874711c2 0xb9c45280010b86 0xda00fc0051142 0x932015c3511162) (w 0x233421385e50b5a 0x174c320863f1212 0x13f201bc6490e2a 0x5642d6811906fa)) (q (w 0x2ac4213842b02be 0x25c4470891d0bea 0x1162b087470e9a 0x9b42c5855d0151) (w 0x359431a8069010e 0x5a41fe81190056 0x211c44c877f1292 0x6d4120408781a2))) (q (q (w 0x12c4751809d811e 0x14ec2a18087051e 0x1cf42f485e505a2 0x22442b08037008a) (w 0x174c2108887007a 0x1417388a50002 0x7c42e80d11142 0x7e00487a1104a)) (q (w 0x42e18687110d 0x228400282e7114a 0x9744a68886807b 0x3140c384910b86) (w 0x228417388a5007a 0xe1a01ec0050896 0xec40f0891b0616 0x109c45b85e5082e)))))) (q (q (q (q (q (w 0x18fc48488cd11c2 0xb7c16b85110c82 0x22842e980d10c42 0x109a043c001108e) (w 0x1d6c484870f05c2 0xec2054cc630eb2 0x17e445d85e50d72 0x1b0c4b188e10ea2)) (q (w 0x39b44c040b18ba6 0xd442b383ed0c3e 0x3e4058842b0b9a 0x55c0aa815301ea) (w 0x22640438a0b0e02 0x188416b88a1108e 0x217400087a101a2 0x1417388a5007a))) (q (q (w 0xba200fc825003e 0x2457c403d8012 0x2c60048286810f 0x35ca059c0091d45) (w 0x240df40b58012 0x2fe0048bdc8173 0x15a060c0090619 0x2414140578012)) (q (w 0x2094007801e8013 0x255c27a401f800a 0xc8c139826b0e96 0x386028868f1b16) (w 0x242447081df084d 0x29a2075c6410c7e 0x1a3c25984bb1b4e 0x19546c58b1f035e)))) (q (q (q (w 0x2e6c02f80650c46 0x3be16c80d10242 0x3e407a806500e9 0xc1c5418b5d0d2e) (w 0xd3c2158b8f0d9a 0x42df885d01a2 0x1e8400f88471132 0x1d62de88871142)) (q (w 0x4078cbbf1325 0x229400f82db0f42 0x16fc05e885c81eb 0x7c002849500ea) (w 0xb6c078400581ea 0x1d64918976803f 0x1bb41f98df317c5 0x242449282990e0a))) (q (q (w 0x339c1a781ab0d92 0xbc42e40bd8332 0x4ac06c801481e3 0x23ec55940d9825e) (w 0x113c07840f5912e 0x141c18005104a 0x1b044a240ff904a 0x9fc2d486ed0ada)) (q (w 0x133c48782d905a6 0x1d9418380a31732 0x2174051c173095a 0x46e2df8208821b) (w 0x22644238001021a 0xfc43d80ff1122 0xee4002410d800a 0x22dc4a2410d821a))))) (q (q (q (q (w 0x4ae48488cd09da 0x21ec08680030009 0x4360bf80b08007 0x46e07f811b10f5) (w 0xc10b8ca31149 0x3fc43d811b10ba 0x252a001c005007e 0xb6c183899311ea)) (q (w 0x5b41fc8052800b 0x1e4442a885b10a6 0x158425683d281ff 0x21fc442811b82da) (w 0x127c4d8412f8f2e 0xd3c1a586f10952 0x215c07f413787a6 0x4be746812e81ff))) (q (q (w 0xd3c068816d1249 0x4d4029413987f2 0x14d41fc81390f32 0x5b41e94053885e) (w 0x1ac3134135895a 0xd3c05c816d0efa 0x4bc029879f0f56 0xbd430085b701fe)) (q (w 0x2072029c44d0066 0x208c06880330236 0x1134029878b102a 0x337405c877480a7) (w 0xd3c21586c90d56 0x17fc06885b710e2 0x1e5440c885110f2 0x14e228844d00a6)))) (q (q (q (w 0x109c00e89dd199d 0x740938798803b 0x109c29a85ad082e 0x24244b888e10e62) (w 0x1bac37886970c92 0x13541a586f70dda 0x761fc8509124a 0x215442d83f90279)) (q (w 0xc22680330002 0x5e4656801c81ff 0x1e6200ec3f901a2 0x142400e879b0146) (w 0x1774019842f07f2 0x210c44a80a2803b 0x407f801d111e 0x38200ec0030066))) (q (q (w 0x3ac09080ef00be 0x21cc43a8831060e 0x113442880d10066 0x11443ca807108a2) (w 0x1940388b5c81c3 0x1e5406880e106a2 0x196228844d10a2 0x2d4c2aa868905d9)) (q (w 0x23140b5856111e2 0x1b0c34b863112e2 0x1941a7842b0d9a 0x2144439887901a2) (w 0x400e879510ea 0xc228844d0066 0x76001800100a6 0x215442d804d10bd))))))))) (q (q (q (q (q (q (q (q (w 0x4ac6bd404d8f22 0x1cc41d08e4b1992 0xd3c1a5897111c2 0x1bac37884a9093e) (w 0xf4c4928cab0dda 0x14e2b083f91406 0x179420b83b10269 0xb5c48488cd084e)) (q (w 0xfe450189d50dda 0x224c0b685d301a2 0x27405940658066 0x192038c28f0962) (w 0x1e8a04ec0d10236 0x142404e87990cca 0xcc226804d07f2 0xd3c16f80ac813b))) (q (q (w 0x2ef449289d50dda 0xb5c16f8800815b 0x12b4621813518c2 0x3d40b680ad07e6) (w 0x210c3d588a30ba6 0x13404e879f111e 0xc22680330002 0xc2c193409d803a)) (q (w 0x12cc36189cb11c2 0x2b6a070c0a915e2 0x17e1b580f900be 0x17c05484bb01c1) (w 0x174c02284ed0bd2 0x34443a8831006e 0x1142f4405f9902 0xde06880370ba6)))) (q (q (q (w 0x17c0b480710ee9 0x4544388c810a76 0xdc1688a3d1032 0x109c1bd8a92808b) (w 0x1d6c484870f0856 0x12c417e83270eb2 0xb4402283fd0eea 0x158451e8819006e)) (q (w 0x21cc43c887d01a2 0x404e879510a2 0xc228844d0066 0x2ec4736401d803a) (w 0x1bac1b588e10c3e 0x1bc5018cab1386 0x5b406680c707f2 0x215c41488550046))) (q (q (w 0x8e42d80331666 0x5ec13381cb06ed 0x8e0118790806f 0x2492014c44d0052) (w 0x1161fc84d5026e 0x1143c586011add 0xcc3cc85610bba 0x132c1a582ea80bf)) (q (w 0x10ac21383170c0e 0x14447089bf0036 0x1cac39786691212 0x9dc06b87370e5a) (w 0x1774022879b00be 0x8c01987990ac2 0x6e01983f90a12 0x25a417e8c0d1cd9))))) (q (q (q (q (w 0x26fc0c184cb066a 0x1bbc1318b6911c2 0xfe426a8cab0dd6 0xbd46b785610f36) (w 0xfe4284878b0c02 0xa400d80330f32 0x28a00dc44d0046 0x1134011801b0f36)) (q (w 0xa43cc83f90a12 0x18dc3cc401b8066 0xcc014801b0f46 0x10641b58e228037) (w 0x1bdc2138a19099a 0x191432489090d56 0x2d74090834b0c82 0x3092014c02b00de))) (q (q (w 0x25c421385cd0b5a 0x190431f83eb1212 0x2d74090802906f6 0x1eac014c16d00de) (w 0x1e7c4478843112a 0xcc22680230036 0x84c20b83028037 0x238439884270406)) (q (w 0x18fc322890900a2 0x2d74090834b0c82 0x10aa011c56101a2 0x5a43ba4045957a) (w 0x8c40c85ff0172 0x144403785dd006e 0x1134428803310e6 0x2ea011c4511062)))) (q (q (q (w 0x1c045198e63118a 0x192433486311212 0x9dc6a087370e5a 0x21d4418802b0046) (w 0x1584226885101a2 0x8e019845110e6 0x24244b88a93084d 0x4841bd86410c7e)) (q (w 0x17fc05c405196ba 0x8c1fe87751032 0x6c22888790f2a 0x344011805102d6) (w 0x1134428879500de 0x6c43988790ac2 0x2862011c03308a2 0x2424355842700ba))) (q (q (w 0x1bc02286410c8a 0xdec0e6899e808b 0x1761f6842b0b9a 0x1140348d650e01) (w 0x21cc037802b006e 0x34431088751062 0x17420b8060806f 0xfd42b080d1084e)) (q (w 0x55c631405d87da 0x1b0c32488e10e02 0xdc028805d0d9a 0x1bc2b0802310fa) (w 0x2144439887901a2 0x6c3ca883110ea 0x740198451089a 0x11200dc0030002)))))) (q (q (q (q (q (w 0x3cc380401d80a2 0x16d42dc804c8047 0x19444740458066 0x1142da80331072) (w 0x14a026c0010006 0xfe4531816d01a2 0x221427087f880a3 0x11402680511146)) (q (w 0xc2db85b50002 0x1e7c08387a2808b 0x1142ad879b0f32 0xc01985b50b6e) (w 0x1362da8002808b 0x339a028c5b90005 0x3202029c8510f52 0x158429e89f7139e))) (q (q (w 0x18640d881d00bf 0x25b4428842108e5 0x21fc210885480cb 0x61c027800880d3) (w 0x2152038c60d0013 0x1a204ec81d147a 0x1c42db80610652 0x1864b6803300ca)) (q (w 0x1e6402f85b70f2d 0x25b4019800100c2 0x1440018045009a 0x1c451e882280c3) (w 0x1843cf887910b6 0x114026896d0002 0x3a2030c0510006 0x1d4c0d08af70c62)))) (q (q (q (w 0x18a42f489910e1a 0x8c1db40658ba6 0x17436686c30c92 0x21442da896d006e) (w 0x20c443a887310f2 0x7409040238066 0x1440a401d80de 0x192407c8700806f)) (q (w 0x109c52686cd01c2 0x17616b80d10ba6 0xed4079863f0e01 0x1742d885ad088a) (w 0x3af418f800b0782 0x204403285d30702 0x14d4068801d147a 0x2eca005c561085e))) (q (q (w 0x2a43ad836b039a 0x344005849b18c6 0x10bc2b08535006e 0x2e0398033013a) (w 0x2c42d85110319 0x4011804d12da 0xc03080450036 0x1cc3ca400b80a2)) (q (w 0x134002896c803b 0x2c3cf801d0f16 0x184022801b0002 0xb8c43f40058006) (w 0xd3c484897111c2 0x135449286ed0dd6 0x38240968167018a 0x1154019810b056e))))) (q (q (q (q (w 0xfe408280150b6e 0xc00280010017 0x216c05188228037 0x16fc00d888f112a) (w 0x44c2ad80330002 0x6e001800500aa 0x2c45182171045 0x154000801b0b72)) (q (w 0x2922005c003000a 0x42c1db812d0d86 0x21f42df8851069e 0x21cc43c887100be) (w 0x115401980010016 0x1408280150b6e 0x1154071400b8006 0x2e00280030016))) (q (q (w 0x42c1db86eb1521 0x1540198455103a 0x206200dc43d07f2 0x15400d887302fa) (w 0x1400583490066 0x28a005c0010006 0x223c089801b8ab6 0x15441188950066)) (q (w 0x7f200ec8790796 0xd416d8cd502ce 0x208c00e810b0b6a 0x1402a80010016) (w 0xfcc1ca40058006 0x357c16b82df0ada 0x310c2568135015a 0x174c06880f502da)))) (q (q (q (w 0x76019820c8017 0x1bb476d8cb50999 0x12b436489090e0a 0x217c0688ce70932) (w 0x16d46de85b91112 0x8e0f282910c16 0x7401185b5104d 0x16e41968854803b)) (q (w 0x8e019851510fe 0x1e5c41a800b10a5 0x310c61b8b968017 0x133a01ac16d095a) (w 0x12b41ed86ed1c9a 0x2c01a8dab09c2 0xa44025860b0b72 0x1fe2005c57d085e))) (q (q (w 0x1e2c2dc8815073e 0x742ee80230016 0x400180050b6e 0x1c1405b8e888017) (w 0x2144029834f0d92 0x16e4228887110e6 0xcc148804b0c16 0x337c40c401d83ca)) (q (w 0x16dc005801d0a92 0x140f28001085e 0x144442a400b8006 0xcc28a801d90fe) (w 0x214c74680288047 0x284a014c797106a 0x8a43228e1f0c5a 0x30140908d3706a6))))))) (q (q (q (q (q (q (w 0x1bc0d3802708c6 0x35941a68bd4804f 0x2a845d182f919d2 0x1bb43248669117a) (w 0x12b41fd84cd0dee 0x9c06680b90ee2 0x15f41de80b102ce 0x144441484e5034e)) (q (w 0x59c04c8038804f 0x14444148027017e 0x15f430585350052 0x64414a80b4804f) (w 0xa40138791085a 0x16e429a85b70046 0x182c0058001085e 0x21c2011c003000a))) (q (q (w 0x16e40078027812a 0x31f2014c4370a3e 0x16e42db802708a2 0x9c6fa8794804f) (w 0xc30580230052 0x1fa011c00b000a 0x2c00180230b6e 0x2154710820c8017)) (q (w 0x28c3c840238066 0x31c05040278b72 0x7e00f896c8053 0xd603781790121) (w 0xc0418283f30941 0x3d44ea8a07091a 0x139416d85d31342 0xde414885310be)))) (q (q (q (w 0x344444884b0179 0x14d401180371c42 0x16e42da81790afa 0x922011c5b7085e) (w 0x16d44b68a3d03ca 0x9a011c0230b72 0xcc3cc879b0ab6 0x9c11f8794804f)) (q (w 0xd2011c1e50046 0x20d2013c06f0052 0x15d401388290a22 0x14400080230b6e) (w 0x9e00280030016 0xc01385b5003d 0x6a00fc00b0002 0x6e3c887990f36))) (q (q (w 0x182415381850021 0x6c3ca84510702 0x1c243348dff0ec6 0x69c02887911c4e) (w 0x8c00f87990f2e 0xc01980010b6e 0xc1ae800b000a 0x1dfc3758d308003)) (q (w 0x355430880b906e2 0x131472284a51122 0x1e84000886d1142 0x20940c3887a8007) (w 0x8442bb8056800b 0x108c0ec8ce10a16 0x443681f50017 0x3b7411640119142))))) (q (q (q (q (w 0x1cac3ae8b0915e6 0x12d438887470dfe 0x1dec2728b1d08d2 0x6e29e85d30fde) (w 0xcfc4f8875f07c1 0xdc431f86ff0cf6 0x21b444c80fb0972 0xb9c45287a10002)) (q (w 0x22440ec88871142 0x229400888870036 0x211c001887b05ce 0x209443688a11132) (w 0x476040038002 0x6e00082388023 0x4450822b10d9 0x12e4033401f8f42))) (q (q (w 0x162439e8af30cde 0x19a446688c90e6a 0x1abc35386a5141e 0xecc1d783ab0716) (w 0x174c000886d1132 0x1a741d486228047 0x2ebc6eb80c712fa 0x1d7c08e867b0e7a)) (q (w 0x27c432488cd0d56 0x37bc36c86d10daa 0x121c257846b01f6 0x29e42e9841f0046) (w 0x21b427484f900de 0x228442388990002 0x2042b4808c804f 0xa623e84850e02)))) (q (q (q (w 0x2bb46d383f700c5 0x9e401480fd01ee 0x29e423e839101a2 0x232014c48500de) (w 0x6540418efd04ce 0x34432089550116 0xd407d8700806b 0x6c00f802710ba)) (q (w 0x229453c8899108e 0x4450886d0022 0x6e3d0800300de 0x7e3bd897310b1) (w 0x129423d84831419 0x71c37140278ba6 0x1cc43af8a131bc6 0x1b6436a89f10cd2))) (q (q (w 0x11ac4f786751bde 0x9c0118487095e 0xb5c16f801f1122 0x814288853d0fc2) (w 0x174c53c801b110e 0xc0378011114a 0x22843d08899108e 0x21b2001c00110da)) (q (w 0x37ba008c0010972 0x6e631875b136e 0x7e1b684b51011 0x174c1b684b505dd) (w 0x105425c801a8047 0xd66aa88a48037 0xe6000803790da 0x1e84000896f10d9)))))) (q (q (q (q (q (w 0xe00180458072 0x4466880fb0cf5 0x211c46487530c92 0x17a43a383cf1132) (w 0x21b43d085d30006 0x13601c88a10002 0x37ba028c5c3110d 0x1e8402680511a0a)) (q (w 0x1d3438187471192 0xc01c85d30bd2 0x136000886d1142 0x13442e80d111bd) (w 0x21b42f4874d123a 0x174c00187a10002 0x2c412404d8072 0x26dc03340518002))) (q (q (w 0x375c3b0875b0cd2 0x1bc53c89450d6a 0x2264423801100a2 0x444888a110da) (w 0x1e8416f82d7110e 0x1ed2008c04d0072 0x1d3c47083cf0e62 0x4429e82cd0e8e)) (q (w 0xc4368899108e 0xb5c00085d31142 0x4601c804d05be 0x3b7466e89ff1501) (w 0x170c443834d166e 0x23844df87030e62 0x17943a3874d0e9e 0x2264008854307ea)))) (q (q (q (w 0x1e842e988a10006 0xe402682df05ae 0x2c1518ba28023 0x1ad412386a10e72) (w 0x23841e78929128a 0x1b0c2a183b10cd2 0x237c52688870d9a 0x217406884150842)) (q (w 0x13416b82df0022 0x21b43d08899108e 0x174c45080030002 0x4644888250072) (w 0x13600082ab10d9 0x1b440628b070d75 0x124407d8559023a 0x2172028c06f0836))) (q (q (w 0x21ec0028051199a 0x18fc36186eb107a 0x221c168800b0536 0x1e8402689f70bd2) (w 0xe42e988a10006 0x106c2578891104a 0x16000886d0022 0x140008e6710d9)) (q (w 0xc01c80db1142 0x2e8a001c00110da 0x1924334811d0552 0x1c0c19f400580de) (w 0x2e3a3874d1192 0x14ec2a5850d110d 0x8841f482df0bce 0x198c2e98bb10abe))))) (q (q (q (q (w 0x25044528a351236 0x209400188470522 0x129c3d0816d01f6 0x230c000886d06ce) (w 0x2334375875f059e 0x1b4446489f11212 0x129c3d0889103d6 0x17ca008c00110da)) (q (w 0x334393882f1372 0xeb408c86b10d6a 0x33ac3a3863f0dd6 0x16c2e9850f0946) (w 0xa4421a81d9012e 0xc2be8899108e 0x1e840b680fb104a 0x355445284f9094e))) (q (q (w 0x136000886d0022 0x232446e82af0681 0x2a84320863f12aa 0x211c00884f9009a) (w 0x5b407d80030afa 0x443684a70f42 0x44007887a8023 0x220a001c003104a)) (q (w 0x18c43af81950116 0x121423e86d913e2 0x174c25c87ff1bde 0x46068841501f6) (w 0x174c4c9889b0bcd 0xe0228002809b 0x227c159822f0125 0x2554466818f16fe)))) (q (q (q (w 0x1ec4094404585b6 0x221c0058bc080a3 0x2e44c80190b86 0x30200cc8fb1ad9) (w 0x2c0bf87b1009e 0x174c3088d1310ba 0x21b42ee8003094a 0x22841fc84c50002)) (q (w 0x17a2005c8250072 0x1bac46688c91932 0x1ec2029ca6d0dda 0x1bac6b6877f02c2) (w 0x25c44840579192 0x129c1488057038a 0x21b40bf80e70252 0x39640a28c5880af))) (q (q (w 0x23940b882fd0efe 0x15c23b80131882 0xe6202bc86d0522 0xd9c47081b11bae) (w 0x128c33186eb0906 0x5c46b6832b13aa 0x1762e984a707f6 0x1dfc03e805701e1)) (q (w 0x4436884700ba 0x2094005857d0006 0x239c2d0400b8072 0x238427f40578e7a) (w 0x25fc2ca85690dd6 0x21c05c82630efe 0xcac02b848302fe 0x184425285d300a6)))))))) (q (q (q (w 0x17740018899108e 0xfe4262800110da 0x2c01c88251142 0x2cc11d82ba8017) (w 0x22400b80ab18b2 0x39c14a81290f62 0x17442e877f02fe 0x15f4001884713da)) (q (w 0x542029c00110da 0x23c17e8057990e 0x1ec472e82bd05e2 0x1dfc0bf80e700ee) (w 0x211c4f6805d10ba 0x15f4000886d0006 0x209401c800b00a6 0x14e0ec82be8017))) (q (q (w 0x21c17e823700ad 0x5fc07380c105e2 0x174c689885d1cba 0x13140018611094a) (w 0x22841fc800110da 0x3cc41280390bba 0x643bf40578016 0x54417e808f1166)) (q (w 0x397414682f1065e 0x120442e817f01ce 0x209401a84a508ee 0xc00580f300ae) (w 0xcc00110da 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761333),(1,16644243509),(2,130868470714777772008611862),(4,140752589430824),(5,9150021944912191594518),(6,1581108),(7,16175079617),(8,309516142871316456507259035673),(9,14832804046),(10,689131016530862120),(11,869289846107152517),(12,9150021960855378690101),(13,4612194981815968768025),(14,69521647297957988753809433),(15,4501514517373711433807),(17,4612194981816908308559),(18,9298167925025503092800),(19,1393950400484740329234297555384014818691612713),(20,170159960956075394800049036037580828909585),(21,3394583759513026985989),(22,552185640495951973558009462929),(23,136352395108437),(24,15385147562958229315620),(25,2040039),(26,16644014167),(27,16644751484),(28,16644014133),(29,14362550358),(30,12685000756),(31,15101255833),(32,1121521665903853652),(33,4169459579159035674641),(34,69288544883580418978735188761947349012),(35,1873534831133229063),(36,7674638256168252833927),(37,1121528812863496232),(38,7707625166437532506188656820109372),(39,1153027620298031144),(40,9150305720622889631876),(41,15503376424),(42,16711688345),(43,9150665977801115926581),(44,20605326109425830416182819005244112918),(52,69521647297970637164560476),(56,136904298733608),(58,210016788004915),(60,79723788017704),(61,14429511720),(62,84122371432488),(67,140750441808032),(77,16711950460),(83,136902083248192),(89,12953575596),(92,17181450385),(97,102814404739219),(106,463926292795531286),(108,7969714099905611866152),(110,972894628239057043),(111,10000425012),(114,4362502177),(118,10000310324),(128,123159664394264),(132,9298239993615932465245),(134,139104395731097),(135,126045754160345220668440596),(136,37783433323410446352719904),(139,136903559970902),(145,1121512865716142144),(146,19647332181198188323217428),(157,16979255381),(163,1744948),(167,9298194957618987671645),(186,1531279404482338836),(196,3911101603527680073781),(199,15385147566805177770004),(201,8322211925),(206,34714767686530264434085719270672340702952971157548),(212,15237519568273341603862),(219,90718635196456),(221,479138177808791629520348145696749822427168),(225,1026911433608568873),(234,11745419304),(236,15503515688),(242,136905372803112),(243,521333357602486624365884522174080256286769),(246,139104327958612),(248,124825391345890243123552265),(253,20771479608894108754200893663155060761),(267,68725986828341),(268,436896998315573313),(270,454910295165706260),(271,4169428084752130506774),(296,33854018585804027585839148),(299,562997787881881622),(304,1441214007527940121),(308,51343966918200530299349478621498015797),(328,132504104607784),(329,132503030603816),(331,4612194981816908390485),(333,227055258755097),(335,995364242964619324),(338,562997786539687968),(346,103365100077108),(347,136903425990740),(354,136903559790678),(356,15385147569556373020725),(357,623988277804234894565006475317),(379,117111680180356),(381,1135012671898640437),(383,210022761750653),(391,9798992004),(394,13245325257006199382081),(404,4612194981814492110873),(413,8892344033167883149352),(418,10330559522983360274449),(434,96718677764131257546309673),(440,1860113646005968936),(442,31133049971380634846961686),(456,15053020595190753755202),(458,33853944789819433645621292),(460,277332120254960645426268094510),(461,277331515718263861816842534956),(470,114860939934234693262360653),(479,1585320401323090000),(492,309517049860788540262652026926),(493,106115691118616),(494,2535578531065224425210870703341584),(504,34155954870289456265691158),(512,2271892347914856037619194541916176),(513,529896369865665727575628357657),(521,4612194981816908103728),(526,32704756627650309637746895390682985588058350469124),(537,487303127007551872439725161050508020252712),(557,39191117924977128888759262103888079043145555296260),(568,1711436583985127484),(569,136904230862944),(585,3800484190580992426020),(593,436896997912608790),(611,58488567378209362450399145763029745696),(622,2398355975301677449233),(627,1121528813467148328),(629,37782842964560689389641781),(630,1711436584052023349),(632,9187442435581618233369),(650,136896043286552),(654,4501428926437111578646),(666,876630),(681,188022327492615),(685,548888),(696,13503521126143398363182),(733,529902414494705247877689942041),(738,1876020),(747,563009331411771440),(757,4612194981816908365884),(775,19647332235236435579535368),(784,4612100396326377136148),(785,1823994134176776196),(789,7674638263316085088398),(797,3547409),(805,391859901187923993),(817,29319919505397767626555414),(821,1769972931565568044),(823,1783483730447679532),(856,14942340130748496445506),(859,9445854489604888641688),(862,129661795582611912733114394),(869,4612194981814492069920),(873,28412671639275495575904288),(879,1612350795918622807),(904,3481959),(908,562997787680620609),(911,8302034751048126169233),(916,1015860),(920,3481969),(924,1860053722890649650),(930,15385039458423552778281),(946,53330676514869),(966,1878069770868924493),(974,4612194981814492168240),(985,123709353918617),(988,2398355975300804935697),(994,131951395651636),(1015,62129319952471),(1026,549486988999794713),(1030,262470492037476332793527484460),(1051,2039860),(1060,136349240836228),(1113,210015110283326),(1114,1540282755446382614),(1115,14021056788619625930829),(1116,562997786539532305),(1124,3383639),(1126,3416445),(1135,1531274456680013844),(1136,3383679),(1140,15384967400829514850329),(1141,227056533880894),(1152,176479804309566),(1156,3416405),(1160,972894628239057032),(1161,3514721),(1165,210015110414430),(1167,1720443783642538031),(1176,562997786539589664),(1187,2072628),(1188,136349105725449),(1200,4058707070319363227680),(1206,138555176222816),(1207,562997786539630617),(1221,115464959982556156892053566),(1230,4612194984565821653040),(1232,4612100385331395133472),(1235,3579082729299831341076),(1237,188023401308247),(1243,3449175),(1247,3449161),(1257,1711498158918287420),(1260,3579082729299831734292),(1265,1026926273861558336),(1266,4501442454832206561312),(1272,3514711),(1284,37783433354935644885319712),(1285,1261030437799796756),(1300,136903559774294),(1310,4612100396326712680473),(1318,37783433354950489835978772),(1331,188023401275417),(1340,62128246087688),(1341,2398355975300804952081),(1347,1540284404713824326),(1348,29319845718424221567590425),(1368,1720442135448969310),(1369,193520556802127),(1382,136353871487108),(1384,6896281736338326593711902633959430),(1387,102767107247278954608328724),(1395,1860043277261791270),(1398,15089828501747556081668),(1407,14429765779),(1422,1860055373164896343),(1434,1080981565830127687),(1447,1433750),(1448,4169428069906106163208),(1449,1612349146651205670),(1454,27808430103891370167140360),(1459,680112269048823873),(1462,8855391997672062066729),(1467,210015110225985),(1479,136349642924065),(1483,4612122919274463871008),(1493,12101519022650443505689),(1496,25636380731),(1507,8117540287059971874949),(1524,63472786966907651102848931733105393708),(1529,1441220604597854240),(1540,6003845802397697481859374094794756),(1546,14905446628855839596585),(1551,19647332181198188725927944),(1559,2951785314162053398536),(1566,1445738495661514760),(1580,7637821338010592051336),(1583,1612349146651205719),(1587,4501501003276764282912),(1608,31133418946813199999303688),(1623,972865490711117959),(1630,3800484194429753286741),(1633,1441187619047546897),(1655,233650919079944),(1667,15385147574503101579341),(1685,8301994206003069091976),(1692,1121528814003601508),(1714,1787965337627713540),(1716,1139528367697231896),(1717,14020088513049064284205),(1718,193520556818449),(1737,1720443784515035223),(1739,3579091727149680435208),(1764,9445818456959444811921),(1771,210015110283311),(1775,139103657705574),(1798,3800484193329906098217),(1811,13134545706773861802025),(1824,1918569482702643314692),(1826,62129319977047),(1827,1441187618040913952),(1832,1657386792527601711),(1836,869299194305052825),(1838,12953419926),(1843,7584145495),(1847,119688268305299409180672066),(1876,16710983780),(1877,15089819494548301324294),(1880,3948067158065498464297),(1881,8195039380925048224413741102932021),(1884,262470492037476332790977060868),(1888,16980574422),(1898,680112269048848449),(1916,563006584109310017),(1918,2535563671855448907461402672087084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695665 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1c8411282c70cd5 0x15c472e841b0d7a 0xae40e38ae70732 0xefc55982fd07e6) (w 0x244c459891b1bae 0x17a43a3875111c2 0x129401a85d30032 0x21b40798899108e)) (q (w 0x2c02b857d0002 0x178c013400b904a 0x184402783328033 0x1bac26981671d82) (w 0xfe4722889106e2 0x129426282d11142 0x5c028402790da 0x35b4073877f00fa))) (q (q (w 0x1d7c017891310ba 0x396417e80b31166 0x9c148803502fe 0x2c16888250006) (w 0x5e000886d094a 0xbf453c801913c9 0x1dfc199806d02e2 0xb7c30880b902fe)) (q (w 0xe42ee85d305ae 0xc44c88471142 0x131400582d1104a 0x5c000886d094a) (w 0x209408688a48033 0x23c059832e804f 0x203428e4039852a 0x22ca027c4a50946)))) (q (q (q (w 0x18ec47080a502ba 0x35b437b86eb009e 0x1dfc03683fb02e2 0x54409980850072) (w 0x120c42e80e70296 0x211c23b848108f6 0x5fc2e984a51132 0x128c128851c809f)) (q (w 0x5740524051894a 0x1bdc0288b970c76 0x5c46b68c9118ce 0xe43bf806d07f6) (w 0x52c0a88133010a 0x1294017885d01ce 0x13c0bf85d30afa 0x6401382d705be))) (q (q (w 0x209400582d1002e 0x146000886d0006 0x32446338251172d 0x129403683fb02e2) (w 0x26ac44840578ba6 0x70c27485130736 0x179429d82410b3e 0x23344db8913075a)) (q (w 0x22cc3ac875b0ebe 0xbf4059807707ce 0x101c1978c59015e 0x15c3bf82950072) (w 0xbc42e80130782 0xb7c0bf804f00a2 0x15f401385d305ae 0x211c25280170032))))) (q (q (q (q (w 0x2c16888250006 0xd92005c00110da 0x4e2e982771202 0xda00bc7650015) (w 0x4005801705b6 0x244408180148017 0x5622c818101b2 0xc005887b10ba)) (q (w 0x5c0178002802f 0x2c00a887a802f 0x1c6441240158006 0x21740c98415002e) (w 0x14c4488367002a 0x20945b3800110da 0x21740c98415002e 0x56000886d002a))) (q (q (w 0x34ac6578bc71091 0x12440c0845901ba 0x4c01a401781ce 0x21b400a83070972) (w 0xc00b88250002 0x2174450800b10f6 0x22dc23886b08027 0x1d3c364875d1d66)) (q (w 0x209200bc2db0d26 0x2264423802f09d6 0x443681930006 0x27a009c0130033) (w 0x8d4047862b0092 0x9e0a882cb05f6 0x21b42df88b91149 0x3c41280150002)))) (q (q (q (w 0x56005887b0026 0x5400cc01910b9 0x6041c9802c802b 0xb63d984590e3e) (w 0x9c1cb808905ed 0x1ecc073802d0986 0x3b0400784590e3e 0x103c00080030302)) (q (w 0x64009800b10f6 0x21b414f80150efe 0x476088a505b6 0x21ec009800f104a) (w 0x15440f40038016 0x15440d400b8f36 0x48c3c840138f2e 0x662dc8002802b))) (q (q (w 0x1e7a013c03b0f25 0x87a016c82300aa 0x214400a80fb02da 0xcc00c885f1bbe) (w 0x400181170326 0xde722896c805f 0x64c01781ed1145 0xbe0008003022e)) (q (w 0xe601985bf1125 0xe401b85b50005 0xde0008003022e 0x1bac20d81bb099d) (w 0xfc425281a900b2 0xcc6ef882910ae 0xc08b819310be 0x10201cc1790002)))))) (q (q (q (q (q (w 0x3ec01c40498b6e 0x64c01b8851005e 0xbe0008003022e 0x64c42f82b71ad1) (w 0xbc0018001022e 0x16d4451402f806e 0xc04d8003005e 0x2c743a3804c805f)) (q (w 0x28a201bc4af096a 0x2184432884f052e 0x401780030066 0x16dc43f40398032) (w 0x3914239404d8066 0x13601c8003009a 0x1774439814f00d1 0x2144164870c809f))) (q (q (w 0x13c2b08e4518be 0xcc01c804d09d2 0xe600c802f0006 0x7ea026c5bb10c1) (w 0xd9c544404f82d6 0xc019888f005a 0x42442d800110d6 0x6401785dd10f2)) (q (w 0x2cd410c40518072 0x21ac42d8033111e 0x21e402880030002 0xa01cc0390032) (w 0x2d42028c03900e2 0x1bc05c877116da 0x1834019885506ce 0x213c00a881500a2)))) (q (q (q (w 0xe400c80030002 0x40388816802b 0x2072028c0390006 0x6c029c03300e2) (w 0x5402880030072 0x3540094055805e 0x60406c85b701e6 0x14c038878b08ba)) (q (w 0xc01c801500a2 0x1584021405180aa 0x205c30680b90ee6 0x14401c800110ca) (w 0x5406880030066 0x2bb414d83908087 0x1b3436180050a86 0x237c3108a4d0056))) (q (q (w 0x174c53c83fd0052 0x21c05c82630ef2 0x207403781870c1a 0x34401988391116) (w 0x3ec1ba4005882a 0x10c00d80048053 0x5401c802f0006 0x399c28a400580a2)) (q (w 0xc0008005004e 0x2194194802e800b 0x1e4c00280030066 0x1fba00ac0010076) (w 0x215442b8829006e 0x131400c80030066 0xbc00282db0072 0x222c027401b802a))))) (q (q (q (q (w 0x1b7a015c0331072 0xab400b85af0e22 0x158406882db04d2 0x5e20a85d3003e) (w 0x23a400fc70d0dbd 0x7a01bc33d0686 0x5c2978533031e 0xac06882db006e)) (q (w 0xbc00280030036 0x3b5406c4017802a 0xcc3cc845d0302 0x5400b801b1df2) (w 0xc0178039000a 0x222c2758854802b 0xc01980050032 0x5c013802f0ab6))) (q (q (w 0xbc16d879d0002 0x1600a800504ee 0x223c421801100e1 0x216c4b788230066) (w 0x14000886b0032 0x46001802f0072 0xb444a884309d5 0x21ac00c885b0022)) (q (w 0xc01780050002 0x400c884e800b 0x12c03884608023 0x107c0008113102e) (w 0x5600180050022 0xa4c6e482ff0b45 0x1d641a28773081e 0x28f402284770c82)))) (q (q (q (w 0x794068857d0ba6 0x107c00a804d0c12 0x140018001022e 0x13c400140158022) (w 0x54008841f0002 0x44c00086b68023 0x56001800503ca 0x542fe860b104d)) (q (w 0xc04d8003000a 0x1ac0bb8d96802f 0xcc40e8367094a 0x167c16f89d28037) (w 0x247c5d8855f098e 0x2334375875f1b26 0x23244f883e907e6 0x5b453386630da2))) (q (q (w 0x6c3b6829301f6 0x204400281e506ce 0xc019881d103e 0x206400884a50ba6) (w 0x1400180150c16 0x115c0244015802e 0x1400180010096 0x560018015014e)) (q (w 0x44c025800908c1 0xc0028001083e 0xd9c0f88cee8013 0x2b5c27286c30d92) (w 0x20742db881b13c6 0xc01980091022 0x4400a80d1082a 0x238403a87388013))))))) (q (q (q (q (q (q (w 0x100c36180f309f6 0x109c4d389d9094a 0x9440c881d0ba6 0x34400486090c16) (w 0x5409d8193082a 0x1400180330002 0x16e402040098022 0x5600180010b6e)) (q (w 0x54008864b0011 0xcc2db801c8013 0x12200bc0090006 0x2400180170052) (w 0x2600c80010022 0x35ac2f2891f0729 0x2334683875f09da 0x2a1c2e986d113e2))) (q (q (w 0x120420a80050afa 0x400480270326 0x129465e4011802a 0xc28a83670022) (w 0x2401381930902 0x64a008c0150002 0x40138015042e 0xa008c0090022)) (q (w 0xf6c15e40178b6e 0x5c3cb80d501e6 0x1e6400a80270f16 0x4008810109ce) (w 0x240018033000a 0x1e6c2ad81888033 0x14008810109ce 0x9c00a80190006)))) (q (q (q (w 0x116a00cc0010012 0x124c37f8707039a 0x389c27280cb01a6 0x383410e834f034e) (w 0x2c28a80170026 0x9c00a81930006 0x2e00080090032 0x64c005855b09d5)) (q (w 0x9c3cd8013802a 0x302200bc0090002 0x604330813100b6 0x32c0698745008e) (w 0x8741a781a7018a 0x18242ad85d11a72 0x2c16d8019000a 0x117401380150326))) (q (q (w 0x440808003002e 0x9a002c0010012 0x3aa400080090026 0x1c3420e40038006) (w 0x34c3a280470d4e 0x13947068eb10196 0xc10e834f034e 0x2c16d800506ce)) (q (w 0x9c00a81930032 0xc42000c0010012 0x2bfc06182bd03aa 0x1600089468007) (w 0x51a004c001106d 0x42e2400b8002 0xcc36588648023 0x24c2009c00101ca))))) (q (q (q (q (w 0x5613b800101ca 0xf200bc0010569 0x472040198002 0x7600087288037) (w 0x1f1200fc00101bd 0x407640258002 0x36000800c8053 0x392015c001036d)) (q (w 0x5bc26e40018002 0xa6014830e805b 0x21b2017c0790675 0x244504033858a) (w 0xe6005885c806f 0xc1c2568481172d 0x21ec0008005114a 0x5a002c039104a))) (q (q (w 0x96012830f0056 0x1200fc01f0051 0x183a002c009001a 0x3bf41c882d51d56) (w 0x221a014c48508fa 0x1201cc0110012 0x243d0403b807e 0x2b42013c0270076)) (q (w 0xc3a01dc9090f1a 0x1ec00f8acd0006 0xc7461e8b4e8007 0x5c4a482d10032) (w 0x7c001802b005e 0x3c03d8825060e 0xfbc5d54017800a 0x3e44df803b0033)))) (q (q (q (w 0x330c53d868f0d22 0x645f4401f869e 0x1a4412788e1137e 0xb466189610d1a) (w 0x66183803904ea 0x282c320810f0c7d 0x33c25d8eb88057 0x9c53d87b90032)) (q (w 0x9941ec4019860e 0x211c30781250056 0x2eaa015c30700de 0x23844df85f9078e) (w 0x19bc5f9868d0d22 0x1bc07c8d650052 0xa618385d30222 0x18fc1ee83c711d5))) (q (q (w 0xe41a7811f185e 0x39bc13286d2805b 0xe40168d650052 0x30ba014c30700de) (w 0xa425d83dd1d72 0x121400c802b019e 0x9c037884708fa 0xe42e98111069e)) (q (w 0x307c12789608033 0x3594311866f182a 0x262a014c30701f2 0x190431f890911c2) (w 0x33c1838029023e 0x391a014cb5d0192 0x359401d866f0d1e 0xb542e9811101f2)))))) (q (q (q (q (w 0x1002015c3071342 0x47c61786410f1a 0xa425d84b30056 0x2d7400f82d5019e) (w 0x44418380191342 0x211c2e98005098a 0xe41a7802700de 0x3c4128b8f002e)) (q (w 0x44c002800b10ba 0x2429a801d004e 0x5c004886c802f 0x840184017806e) (w 0x22d415285530036 0x24244db800102ea 0x12e45bb87590eb6 0x64c00688250072))) (q (q (w 0x2c42e8017082a 0x2c402885c8033 0x5c00c80350ba6 0x5c0078824802f) (w 0x2092002c009000a 0x14450400f801a 0x1c01240058012 0xc1c50482d10006)) (q (w 0x4189857d00f6 0x14443853d0ba6 0x39440ce40038022 0x2424466873110ba) (w 0x98434786930016 0x174c0008111108e 0x14f400182770bae 0x740088005110e)))) (q (q (q (w 0xe00480270a6a 0x104c16a82dd0865 0x71c15d82fd1412 0x1584272831516a6) (w 0x742e9853d0066 0xc4338863000a 0x21b2000c0110002 0x413b801d0026)) (q (w 0x2092000c0050006 0x600680010012 0x79c0074003806a 0x12e42f58ab1133a) (w 0x14f42e988471132 0x221c00180010046 0x2c42e8011000a 0xc12b8000800f))) (q (w 0xafc079800b10ba 0x22440ec82bb05fa 0x540024007800e 0x3c00380030002) (w 0x12 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h36 h44 h52 h58 h59 h60 h63 h64 h78 h91 h92 h100 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695665 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4041,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1037 u92 92),Z2035,Z3303⟩,⟨⟨(R Z190 u100 100),Z4142,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1206,Z2341,Z3566⟩,⟨(R u15 Z530 15),(R u63 Z1557 63),(R (R Z2618 u52 52) u59 59),Z3776⟩,⟨(R u78 Z816 78),(R u36 Z1831 36),Z2863,Z3916⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4074,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1073 85),Z2124,Z3322⟩,⟨⟨Z359,(R Z4162 u60 60),Z359,Z359⟩,Z1288,(R u15 Z2386 15),Z3645⟩,⟨(R (R Z591 u28 28) u44 44),(R (R Z1631 u28 28) u64 64),Z2686,Z3820⟩,⟨Z894,(R u101 Z1898 101),Z2909,(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4094,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1128,(R (R Z2217 u105 105) u123 123),Z3433⟩,⟨(R u65 Z443 65),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z2432 u79 79) u127 127),Z3689⟩,⟨(R u78 Z710 78),(R u37 (R u1 Z1677 1) 37),Z2766,Z3861⟩,⟨Z932,Z1958,(R u122 (R u121 Z2979 121) 122),Z4001⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4124,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1170 85),(R Z2271 u100 100),Z3509⟩,⟨(R u78 Z492 78),(R Z1521 u14 14),Z2486,Z3739⟩,⟨(R u15 Z747 15),(R u36 Z1770 36),(R u63 Z2811 63),Z3886⟩,⟨Z989,(R u101 Z1996 101),Z3168,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4045,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1044 21),Z2051,Z3307⟩,⟨⟨(R u78 Z284 78),Z4146,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1219,(R Z2353 u14 14),Z3598⟩,⟨Z547,(R u63 (R u15 Z1569 15) 63),(R (R Z2641 u113 113) u123 123),Z3783⟩,⟨Z820,(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z2882 u52 52),Z3923⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4081,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1078 21),(R (R Z2141 u44 44) u58 58),Z3331⟩,⟨Z379,Z1305,(R u63 Z2390 63),Z3654⟩,⟨(R Z612 u92 92),Z1641,(R Z2696 u100 100),Z3825⟩,⟨Z899,(R u37 Z1906 37),(R u57 Z2924 57),Z3983⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4098 u60 60),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1132 21),(R (R Z2222 u105 105) u123 123),Z3439⟩,⟨Z463,(R u85 Z1475 85),Z2444,Z3712⟩,⟨(R u78 Z719 78),Z1712,Z2770,Z3874⟩,⟨Z942,(R u37 Z1962 37),(R u122 Z3089 122),Z4006⟩⟩,⟨⟨⟨Z158,Z4128,Z158,Z158⟩,Z1190,(R u37 Z2278 37),Z3515⟩,⟨Z499,(R u78 Z1532 78),Z2541,Z3756⟩,⟨(R u15 Z782 15),(R u36 Z1774 36),(R u63 Z2815 63),Z3900⟩,⟨(R (R Z1011 u28 28) u52 52),Z2011,(R (R Z3181 u58 58) u64 64),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4065,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1060 85),(R Z2058 u100 100),(R Z3311 u127 127)⟩,⟨⟨(R u78 Z288 78),(R Z4151 u60 60),(R u78 Z288 78),(R u78 Z288 78)⟩,Z1226,(R u78 Z2368 78),Z3616⟩,⟨(R Z560 u79 79),(R (R Z1603 u79 79) u127 127),(R (R Z2646 u113 113) u123 123),Z3789⟩,⟨Z830,(R u37 (R Z1888 u5 5) 37),Z2893,Z3929⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4085,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1085 21),Z2188,Z3339⟩,⟨Z404,(R Z1313 u58 58),(R u15 Z2395 15),Z3661⟩,⟨(R Z617 u92 92),(R Z1654 u92 92),(R u37 (R u21 Z2716 21) 37),Z3829⟩,⟨Z920,(R u37 Z1911 37),(R u57 Z2928 57),Z3990⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4115,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1144 21),Z2255,Z3467⟩,⟨Z475,Z1500,(R Z2459 u64 64),Z3718⟩,⟨(R u78 Z723 78),(R u36 Z1727 36),Z2778,Z3878⟩,⟨(R Z957 u27 27),(R u37 Z1972 37),(R (R Z3103 u92 92) u123 123),Z4010⟩⟩,⟨⟨⟨Z172,Z4133,Z172,Z172⟩,Z1195,Z2299,Z3522⟩,⟨Z509,(R u78 Z1540 78),(R (R Z2565 u52 52) u58 58),Z3761⟩,⟨(R u15 Z786 15),Z1791,Z2829,Z3907⟩,⟨Z1016,Z2019,(R Z3208 u125 125),Z4030⟩⟩⟩,⟨⟨⟨⟨Z35,Z4070,Z35,Z35⟩,(R u85 Z1065 85),(R u57 Z2074 57),Z3317⟩,⟨⟨(R u15 Z308 15),(R Z4156 u60 60),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1230,(R u78 Z2375 78),Z3620⟩,⟨(R Z587 u44 44),(R Z1627 u28 28),Z2678,Z3811⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1892 101),Z2903,Z3933⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4089,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1106 85),(R (R Z2195 u44 44) u59 59),Z3397⟩,⟨(R u1 Z417 1),(R (R u91 (R Z1388 u89 89) 91) u92 92),(R u63 (R u15 Z2401 15) 63),Z3668⟩,⟨(R u78 Z651 78),(R Z1658 u92 92),(R u101 (R u85 Z2742 85) 101),Z3833⟩,⟨Z925,(R u101 Z1934 101),(R u122 (R u121 Z2975 121) 122),Z3997⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4119,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1159 85),Z2262,Z3501⟩,⟨(R u78 Z486 78),Z1511,Z2482,Z3724⟩,⟨(R u15 Z734 15),Z1737,Z2796,Z3882⟩,⟨(R u91 Z971 91),(R u101 Z1986 101),(R u63 (R u57 Z3117 57) 63),Z4014⟩⟩,⟨⟨⟨Z179,Z4137,Z179,Z179⟩,Z1201,Z2330,Z3546⟩,⟨(R u15 Z517 15),(R u78 Z1546 78),Z2594,Z3769⟩,⟨Z796,(R Z1814 u100 100),(R Z2856 u127 127),Z3911⟩,⟨Z1025,(R u36 Z2028 36),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4042,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1039 u92 92),Z2045,Z3304⟩,⟨⟨(R Z191 u100 100),Z4143,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1213,Z2343,Z3568⟩,⟨(R u91 Z541 91),(R u15 Z1561 15),(R (R Z2619 u52 52) u59 59),Z3778⟩,⟨(R u78 Z817 78),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2875,Z3920⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4075,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2135,Z3325⟩,⟨⟨Z360,Z4163,Z360,Z360⟩,Z1293,Z2387,Z3651⟩,⟨Z598,(R (R Z1632 u28 28) u64 64),Z2688,Z3821⟩,⟨Z896,(R u101 Z1901 101),Z2910,Z3938⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4095,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1129,(R Z2218 u105 105),Z3434⟩,⟨(R (R Z455 u89 89) u105 105),Z1447,(R (R Z2434 u79 79) u127 127),Z3707⟩,⟨(R u78 Z712 78),(R u37 (R u1 Z1678 1) 37),Z2767,Z3866⟩,⟨Z933,(R u37 Z1959 37),(R u122 (R u121 Z2980 121) 122),Z4002⟩⟩,⟨⟨⟨Z155,Z4125,Z155,Z155⟩,Z1182,(R Z2273 u100 100),Z3510⟩,⟨(R u78 Z496 78),Z1527,Z2487,Z3742⟩,⟨(R u15 Z748 15),(R u36 Z1771 36),Z2812,Z3895⟩,⟨Z990,(R u101 Z1997 101),Z3178,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4046,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1046 21),Z2052,Z3308⟩,⟨⟨Z285,Z4148,Z285,Z285⟩,Z1222,(R Z2354 u14 14),Z3613⟩,⟨(R u91 Z548 91),(R u63 (R u15 Z1573 15) 63),(R (R Z2642 u113 113) u123 123),Z3784⟩,⟨Z821,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R Z2884 u52 52) u64 64),Z3925⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4082,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1080 21),(R (R Z2143 u44 44) u58 58),Z3333⟩,⟨Z400,(R (R Z1310 u28 28) u58 58),(R u15 Z2391 15),Z3656⟩,⟨(R Z614 u92 92),Z1642,(R Z2699 u100 100),Z3826⟩,⟨Z901,(R u37 Z1907 37),(R u57 Z2925 57),Z3984⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4099,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1133 21),Z2250,Z3445⟩,⟨Z469,(R u85 Z1481 85),(R (R Z2456 u44 44) u64 64),Z3713⟩,⟨(R u78 Z720 78),(R u36 Z1723 36),Z2771,Z3875⟩,⟨Z943,(R u37 Z1969 37),(R u122 Z3090 122),Z4007⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4129,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1191,(R u37 Z2281 37),Z3517⟩,⟨Z500,(R u78 Z1536 78),Z2560,Z3758⟩,⟨(R u15 Z783 15),(R u36 Z1775 36),(R u63 Z2823 63),Z3901⟩,⟨(R (R Z1013 u28 28) u52 52),(R u36 Z2016 36),(R Z3182 u64 64),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4066,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1061 85),(R Z2059 u100 100),(R Z3312 u127 127)⟩,⟨⟨Z289,Z4152,Z289,Z289⟩,Z1227,(R u78 Z2370 78),Z3617⟩,⟨Z565,Z1606,Z2674,Z3791⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1889 101),Z2894,Z3930⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4086,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1103 85),(R (R Z2191 u44 44) u59 59),Z3341⟩,⟨Z405,(R (R Z1314 u28 28) u58 58),(R u63 (R u15 Z2398 15) 63),Z3663⟩,⟨Z618,(R Z1655 u92 92),(R u37 (R u21 Z2719 21) 37),Z3830⟩,⟨Z921,(R u37 Z1913 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3991⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4116,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1145 21),Z2256,Z3491⟩,⟨Z479,Z1501,(R (R Z2460 u44 44) u64 64),Z3719⟩,⟨(R u15 Z725 15),(R u36 Z1728 36),Z2790,Z3879⟩,⟨(R Z962 u27 27),(R u37 Z1974 37),(R u63 (R u57 Z3106 57) 63),(R Z4011 u60 60)⟩⟩,⟨⟨⟨Z173,Z4134,Z173,Z173⟩,Z1197,(R u101 Z2311 101),Z3524⟩,⟨Z512,Z1541,(R Z2566 u58 58),Z3762⟩,⟨(R u15 Z787 15),Z1808,Z2838,Z3908⟩,⟨Z1018,(R u36 Z2022 36),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R Z4031 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4071,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1066 85),(R u57 Z2076 57),Z3318⟩,⟨⟨(R u15 Z309 15),(R Z4157 u60 60),(R u15 Z309 15),(R u15 Z309 15)⟩,Z1231,Z2382,Z3635⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z1628 u28 28) u64 64),Z2680,Z3813⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1894 101),Z2906,Z3934⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4090,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1108 85),Z2203,Z3399⟩,⟨(R u1 Z421 1),(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),(R u63 (R u15 Z2402 15) 63),Z3670⟩,⟨(R u78 Z654 78),Z1659,Z2753,Z3835⟩,⟨Z926,(R u101 Z1935 101),(R u122 (R u121 Z2976 121) 122),Z3998⟩⟩,⟨⟨⟨Z141,Z4120,Z141,Z141⟩,(R u85 Z1166 85),Z2265,Z3505⟩,⟨Z488,Z1513,Z2483,Z3733⟩,⟨(R u15 Z736 15),Z1756,Z2802,Z3883⟩,⟨(R u91 Z980 91),(R u101 Z1987 101),(R u63 (R u57 Z3118 57) 63),Z4017⟩⟩,⟨⟨⟨Z181,(R Z4138 u60 60),Z181,Z181⟩,Z1202,Z2332,Z3547⟩,⟨(R u15 Z519 15),Z1548,Z2606,Z3773⟩,⟨Z797,(R u36 Z1819 36),(R Z2858 u127 127),Z3913⟩,⟨Z1027,(R u36 Z2029 36),(R u63 (R Z3237 u59 59) 63),Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4043,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1040 u92 92),Z2046,Z3305⟩,⟨⟨Z247,Z4144,Z247,Z247⟩,Z1216,Z2346,Z3569⟩,⟨Z542,(R u63 Z1562 63),Z2630,Z3780⟩,⟨(R u78 Z818 78),(R (R u36 Z1841 36) u52 52),(R (R Z2880 u52 52) u64 64),Z3921⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4076 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1076,(R (R Z2138 u44 44) u58 58),Z3327⟩,⟨⟨Z375,(R Z4165 u60 60),Z375,Z375⟩,Z1294,(R u63 Z2388 63),Z3652⟩,⟨Z600,Z1634,Z2691,Z3823⟩,⟨Z897,(R u101 (R Z1904 u69 69) 101),Z2911,Z3981⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4096,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1130 21),(R (R Z2219 u105 105) u123 123),Z3436⟩,⟨Z459,(R u21 Z1449 21),Z2435,Z3708⟩,⟨(R u78 Z717 78),(R u101 (R u65 Z1692 65) 101),Z2768,Z3868⟩,⟨Z934,(R u37 Z1960 37),(R u122 (R u121 Z2981 121) 122),Z4003⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4126,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1187,(R Z2275 u100 100),Z3512⟩,⟨(R u78 Z497 78),(R u78 Z1529 78),(R u57 Z2490 57),Z3746⟩,⟨(R u15 Z749 15),(R u36 Z1772 36),Z2813,Z3898⟩,⟨Z992,(R u101 Z1999 101),(R (R Z3179 u58 58) u64 64),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4047 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1050 21),Z2053,Z3309⟩,⟨⟨Z286,Z4149,Z286,Z286⟩,Z1223,(R u78 Z2359 78),Z3614⟩,⟨(R u91 Z554 91),(R u91 Z1580 91),(R (R Z2644 u113 113) u123 123),Z3786⟩,⟨Z822,(R u37 Z1873 37),(R (R Z2885 u52 52) u64 64),Z3926⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4083,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1081 21),(R Z2165 u105 105),Z3335⟩,⟨Z401,(R (R Z1311 u28 28) u58 58),(R u63 (R u15 Z2392 15) 63),Z3658⟩,⟨(R Z615 u92 92),Z1647,Z2700,Z3827⟩,⟨Z903,(R u37 Z1908 37),(R u57 Z2926 57),Z3987⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4100,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1140 21),Z2252,Z3449⟩,⟨Z473,(R u85 Z1487 85),(R Z2457 u44 44),Z3715⟩,⟨(R u78 Z721 78),(R u36 Z1724 36),Z2776,Z3876⟩,⟨Z946,(R u37 Z1970 37),(R u122 Z3092 122),Z4008⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4130 u60 60),(R u36 Z160 36),(R u36 Z160 36)⟩,Z1192,(R u37 Z2285 37),Z3519⟩,⟨(R u78 Z502 78),Z1537,(R (R Z2562 u52 52) u58 58),Z3759⟩,⟨(R u15 Z784 15),Z1782,(R u63 Z2824 63),Z3903⟩,⟨(R (R Z1014 u28 28) u52 52),(R u36 Z2017 36),(R Z3183 u58 58),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4068,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1062 85),(R u57 Z2067 57),(R Z3314 u127 127)⟩,⟨⟨(R u78 Z291 78),Z4154,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1228,(R u78 Z2371 78),Z3618⟩,⟨Z566,Z1608,Z2675,Z3792⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1890 101),Z2897,Z3931⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4087,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1104 85),(R (R Z2193 u44 44) u59 59),Z3375⟩,⟨Z406,(R (R Z1335 u89 89) u92 92),(R u63 Z2399 63),Z3665⟩,⟨(R (R Z643 u5 5) u14 14),Z1656,(R u37 (R u21 Z2720 21) 37),Z3831⟩,⟨Z922,(R u37 Z1915 37),(R u122 (R u121 Z2973 121) 122),Z3995⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4117,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1156 85),Z2259,Z3495⟩,⟨(R Z480 u14 14),Z1504,(R (R Z2461 u44 44) u64 64),Z3721⟩,⟨(R u15 Z730 15),Z1729,Z2793,Z3880⟩,⟨(R u91 Z967 91),Z1983,(R u57 Z3111 57),(R Z4012 u60 60)⟩⟩,⟨⟨⟨Z175,Z4135,Z175,Z175⟩,Z1199,(R u101 Z2317 101),Z3525⟩,⟨(R u15 Z513 15),(R u78 Z1542 78),(R (R Z2567 u52 52) u58 58),Z3763⟩,⟨Z794,Z1811,Z2839,Z3909⟩,⟨Z1021,(R u36 Z2023 36),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4072,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1068 85),(R u57 Z2080 57),Z3319⟩,⟨⟨Z333,Z4158,Z333,Z333⟩,(R u57 Z1242 57),Z2383,Z3639⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z1629 u28 28) u64 64),Z2682,Z3816⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1895 101),Z2907,Z3935⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4092,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1109 85),Z2205,Z3412⟩,⟨(R u65 Z434 65),(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),Z2409,Z3680⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 (R u1 Z1666 1) 37),Z2764,Z3840⟩,⟨Z929,(R u101 Z1938 101),(R u122 (R u121 Z2977 121) 122),Z3999⟩⟩,⟨⟨⟨Z149,(R Z4121 u60 60),Z149,Z149⟩,(R u85 Z1167 85),Z2268,Z3506⟩,⟨Z489,Z1515,Z2484,Z3735⟩,⟨(R u15 Z741 15),(R Z1761 u100 100),Z2804,Z3884⟩,⟨(R u91 Z982 91),(R u101 Z1988 101),Z3158,Z4019⟩⟩,⟨⟨⟨Z184,Z4139,Z184,Z184⟩,Z1203,Z2335,Z3563⟩,⟨Z521,Z1553,(R (R Z2615 u52 52) u59 59),Z3774⟩,⟨(R u78 Z814 78),(R u36 Z1822 36),Z2859,Z3914⟩,⟨Z1034,(R u36 Z2030 36),Z3301,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4044,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1041 u92 92),Z2047,Z3306⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R Z4145 u60 60),(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1217,(R Z2351 u14 14),Z3570⟩,⟨(R u91 Z546 91),(R u63 (R u15 Z1563 15) 63),Z2639,Z3782⟩,⟨(R u78 Z819 78),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R Z2881 u52 52) u64 64),Z3922⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4077,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1077 21),(R (R Z2140 u44 44) u58 58),Z3328⟩,⟨Z378,Z1296,(R u15 Z2389 15),Z3653⟩,⟨Z606,Z1640,(R Z2694 u100 100),Z3824⟩,⟨Z898,Z1905,(R u57 Z2923 57),Z3982⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4097 u60 60),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1131 21),(R (R Z2220 u105 105) u123 123),Z3437⟩,⟨Z462,(R u21 Z1461 21),Z2439,Z3710⟩,⟨(R u78 Z718 78),(R u101 (R u65 Z1698 65) 101),Z2769,Z3873⟩,⟨Z936,(R u37 Z1961 37),(R u122 (R u121 Z2982 121) 122),Z4004⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4127,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1189,Z2276,Z3514⟩,⟨(R u78 Z498 78),Z1530,Z2511,Z3747⟩,⟨Z777,(R u36 Z1773 36),(R u63 Z2814 63),Z3899⟩,⟨(R Z1010 u28 28),(R u101 Z2000 101),(R (R Z3180 u58 58) u64 64),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4048,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2057,Z3310⟩,⟨⟨(R u78 Z287 78),Z4150,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1225,(R u78 Z2362 78),Z3615⟩,⟨(R u91 Z558 91),(R u91 Z1584 91),(R Z2645 u123 123),Z3787⟩,⟨Z823,(R u37 Z1879 37),Z2886,Z3927⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4084,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1083 21),Z2170,Z3337⟩,⟨Z403,(R (R Z1312 u28 28) u58 58),(R u63 Z2394 63),Z3660⟩,⟨(R Z616 u92 92),(R Z1653 u92 92),(R u37 (R u21 Z2710 21) 37),Z3828⟩,⟨Z906,(R u37 Z1910 37),(R u57 Z2927 57),Z3988⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4114,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1142 21),Z2253,Z3460⟩,⟨Z474,(R (R Z1496 u89 89) u125 125),(R (R Z2458 u44 44) u64 64),Z3716⟩,⟨(R u78 Z722 78),(R u36 Z1726 36),Z2777,Z3877⟩,⟨Z955,(R u37 Z1971 37),Z3095,Z4009⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4131,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1193,(R u37 Z2287 37),Z3521⟩,⟨(R u78 Z503 78),(R u78 Z1538 78),(R (R Z2563 u52 52) u58 58),Z3760⟩,⟨(R u15 Z785 15),Z1785,(R u63 Z2826 63),Z3905⟩,⟨(R (R Z1015 u28 28) u52 52),(R u36 Z2018 36),(R (R Z3184 u58 58) u64 64),Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4069,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1064 85),(R u57 Z2070 57),(R Z3315 u127 127)⟩,⟨⟨(R u15 Z305 15),Z4155,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1229,(R u78 Z2373 78),Z3619⟩,⟨Z567,Z1609,Z2677,Z3810⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1891 101),Z2902,Z3932⟩⟩,⟨⟨⟨Z88,Z4088,Z88,Z88⟩,(R u85 Z1105 85),(R (R Z2194 u44 44) u59 59),Z3395⟩,⟨(R u1 Z408 1),(R u91 Z1384 91),(R u15 Z2400 15),Z3666⟩,⟨(R u78 Z650 78),(R Z1657 u92 92),(R u101 (R u85 Z2736 85) 101),Z3832⟩,⟨Z923,(R u101 Z1933 101),(R u122 (R u121 Z2974 121) 122),Z3996⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4118,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1158 85),Z2261,Z3500⟩,⟨(R Z481 u14 14),Z1507,Z2467,Z3722⟩,⟨(R u15 Z731 15),Z1732,Z2794,Z3881⟩,⟨(R u91 Z970 91),(R u101 Z1985 101),(R u57 Z3112 57),Z4013⟩⟩,⟨⟨⟨Z178,Z4136,Z178,Z178⟩,Z1200,Z2329,Z3545⟩,⟨Z516,(R u78 Z1543 78),(R Z2590 u113 113),Z3764⟩,⟨Z795,(R Z1813 u100 100),Z2851,Z3910⟩,⟨Z1022,Z2025,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4073,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1069 85),Z2117,Z3321⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4159,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u57 Z1245 57),(R u63 Z2385 63),Z3644⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1630 u64 64),Z2684,Z3817⟩,⟨Z883,(R u101 Z1896 101),Z2908,Z3936⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4093,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1112 85),Z2214,Z3432⟩,⟨(R u65 Z437 65),(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),Z2413,Z3684⟩,⟨(R u78 Z701 78),(R u37 (R u1 Z1672 1) 37),Z2765,Z3854⟩,⟨Z930,(R u101 Z1941 101),(R u122 (R u121 Z2978 121) 122),Z4000⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4122,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1168 85),(R Z2270 u100 100),Z3508⟩,⟨(R u78 Z491 78),Z1518,Z2485,Z3737⟩,⟨(R u15 Z743 15),Z1765,Z2806,Z3885⟩,⟨Z985,(R u101 Z1995 101),Z3166,Z4020⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4141,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1205,Z2340,Z3564⟩,⟨(R u15 Z525 15),(R u15 Z1556 15),(R (R Z2616 u52 52) u59 59),Z3775⟩,⟨(R u78 Z815 78),(R u36 Z1825 36),Z2862,(R Z3915 u60 60)⟩,⟨(R Z1036 u92 92),Z2031,Z3302,Z4040⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
