import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s2634834 : Store4 := (node (node (node (node (node (lf 57349) (lf 11879702697) (lf 14967038159) (lf 3539325)) (node (lf 1543675923) (lf 12685107355) (lf 17114718439) (lf 138552827412566)) (node (lf 1270064574820999186) (lf 117661570228358) (lf 1139548160517701820) (lf 1270064574820999186)) (node (lf 56628540137479) (lf 122610110881991) (lf 3211569) (lf 56628540137479))) (node (node (lf 13221601413) (lf 12282388627) (lf 9445746397716005191840) (lf 138548129792016)) (node (lf 99516339626131) (lf 68723570810925) (lf 17248919761) (lf 99516339626131)) (node (lf 14966595739) (lf 14832738501) (lf 141304359002361) (lf 14966595739)) (node (lf 26940786663433) (lf 6376087579) (lf 3440961) (lf 26940786663433))) (node (node (lf 13356032135) (lf 1499191) (lf 130857387704518) (lf 138548935098396)) (node (lf 10268893331) (lf 4228309039) (lf 1859763) (lf 10268893331)) (node (lf 2214830097) (lf 16040714439) (lf 3293443) (lf 2214830097)) (node (lf 3288703013) (lf 68725718491165) (lf 3490135) (lf 3288703013))) (node (node (lf 92919001391241) (lf 101717107974313) (lf 1639370194458083372) (lf 1490998)) (node (lf 1253401) (lf 175925887369248) (lf 16980599003) (lf 1253401)) (node (lf 55528894275589) (lf 14027432081) (lf 3490073) (lf 55528894275589)) (node (lf 4228259887) (lf 69825498701911) (lf 3285391) (lf 4228259887)))) (node (node (node (lf 1204357) (lf 11879686289) (lf 1843297) (lf 3441023)) (node (lf 14161207443) (lf 16845889723) (lf 17114718383) (lf 136354475212896)) (node (lf 12550627475) (lf 1695949) (lf 1720444884832075838) (lf 12550627475)) (node (lf 127005338443943) (lf 999917878962176150) (lf 3506485) (lf 127005338443943))) (node (node (lf 1543577607) (lf 29140480991253) (lf 15504023779) (lf 100065759117336)) (node (lf 99516339626117) (lf 139100906021021) (lf 130857723101360) (lf 99516339626117)) (node (lf 10403111055) (lf 15906480269) (lf 141304358969569) (lf 10403111055)) (node (lf 828759099802173604) (lf 16846151899) (lf 3227973) (lf 828759099802173604))) (node (node (lf 1677795335) (lf 1396149973036613654) (lf 843877) (lf 117659019165736)) (node (lf 12282175639) (lf 140200551866551) (lf 3080313) (lf 12282175639)) (node (lf 6509830161) (lf 16040714383) (lf 3449251) (lf 6509830161)) (node (lf 7315234853) (lf 123709890977949) (lf 3342685) (lf 7315234853))) (node (node (lf 112710479126669) (lf 136901614297257) (lf 16980484301) (lf 138550679928886)) (node (lf 1261025489527685128) (lf 1630279) (lf 16846119099) (lf 1261025489527685128)) (node (lf 125905692598437) (lf 6107619411) (lf 3227941) (lf 125905692598437)) (node (lf 7449600047) (lf 123710025195735) (lf 3375481) (lf 7449600047)))) (node (node (node (lf 1409359877) (lf 3959857203) (lf 1585320401457348640) (lf 85771570872336)) (node (lf 29138736029715) (lf 1548349) (lf 131407143362735) (lf 138553766936676)) (node (lf 33537319477269) (lf 1679437) (lf 141304358985919) (lf 33537319477269)) (node (lf 127005875364007) (lf 136904298930391) (lf 3424567) (lf 127005875364007))) (node (node (lf 4765048839) (lf 1387141674136010772) (lf 129757741859012) (lf 126454038577176)) (node (lf 47830433718291) (lf 139100905906333) (lf 1007699) (lf 47830433718291)) (node (lf 999887088542466190) (lf 7449747535) (lf 17249050849) (lf 999887088542466190)) (node (lf 828759099802157192) (lf 9224371956933029675162) (lf 3195211) (lf 828759099802157192))) (node (node (lf 1677860873) (lf 105015777091735) (lf 843817) (lf 139649252048936)) (node (lf 118209782161559) (lf 17114325175) (lf 16711876792) (lf 118209782161559)) (node (lf 10805780625) (lf 53331750412305) (lf 3178773) (lf 10805780625)) (node (lf 15906250925) (lf 139103322218653) (lf 3440993) (lf 15906250925))) (node (node (lf 13892706439) (lf 136901614280857) (lf 139104127590573) (lf 1867876)) (node (lf 119309428007063) (lf 6912794631) (lf 1711436586065690684) (lf 119309428007063)) (node (lf 99517413499013) (lf 14698569875) (lf 3309863) (lf 99517413499013)) (node (lf 11745419407) (lf 140202833862871) (lf 3506553) (lf 11745419407)))) (node (node (node (lf 10000343173) (lf 12282405043) (lf 123709890961617) (lf 123154966773776)) (node (lf 29139004465157) (lf 4094074909) (lf 16040960177) (lf 139653412798566)) (node (lf 8117414157133615939732) (lf 7315628109) (lf 1153061709118554302) (lf 8117414157133615939732)) (node (lf 1035927981531652230) (lf 136354476007638) (lf 3359035) (lf 1035927981531652230))) (node (node (lf 11208351879) (lf 846777897163571348) (lf 1892455) (lf 98966515908636)) (node (lf 47832446984211) (lf 1135011022027194524) (lf 2056419) (lf 47832446984211)) (node (lf 999903581216882830) (lf 7449731087) (lf 3195139) (lf 999903581216882830)) (node (lf 1532077) (lf 68725718605853) (lf 3342667) (lf 1532077))) (node (node (lf 92919001325703) (lf 855785096552530070) (lf 991273) (lf 123157382692916)) (node (lf 12282159239) (lf 1441185969645944864) (lf 8389615675) (lf 12282159239)) (node (lf 123705863938193) (lf 123709085573265) (lf 3375385) (lf 123705863938193)) (node (lf 15906349229) (lf 1826911) (lf 3457383) (lf 15906349229))) (node (node (lf 7674638247921714299016) (lf 1116994424494424216) (lf 69826438291535) (lf 2080894)) (node (lf 7969714099905612644488) (lf 118211393151111) (lf 139104127525053) (lf 7969714099905612644488)) (node (lf 1026915284316102788) (lf 1540282755446358038) (lf 3244331) (lf 1026915284316102788)) (node (lf 3288719401) (lf 140202699612375) (lf 3375485) (lf 3288719401))))) (node (node (node (node (lf 155655) (lf 11879702673) (lf 17114587351) (lf 3359103)) (node (lf 10134659219) (lf 16845873339) (lf 16040911055) (lf 139652339056726)) (node (lf 10537361555) (lf 126457663250566) (lf 1153060608667254972) (lf 10537361555)) (node (lf 10847144907794660253702) (lf 119311441649815) (lf 3375413) (lf 10847144907794660253702))) (node (node (lf 11074183301) (lf 12550824083) (lf 9445746397716005126304) (lf 85772107743256)) (node (lf 86321931657349) (lf 68723570810909) (lf 17248919729) (lf 86321931657349)) (node (lf 10805764239) (lf 15906480325) (lf 17249067261) (lf 10805764239)) (node (lf 10920688686960707141640) (lf 14832853203) (lf 3506497) (lf 10920688686960707141640))) (node (node (lf 7305658333200028598407) (lf 1396149973036711974) (lf 130857387704486) (lf 139648446742556)) (node (lf 100615582834835) (lf 8523341879) (lf 1728691) (lf 100615582834835)) (node (lf 6509830173) (lf 13893165199) (lf 3326211) (lf 6509830173)) (node (lf 4094042157) (lf 12839366271999406604316) (lf 3178845) (lf 4094042157))) (node (node (lf 756688309476966532) (lf 101717107974297) (lf 16980484325) (lf 123157516910646)) (node (lf 18143619768341) (lf 1459221259950268420) (lf 16980598971) (lf 18143619768341)) (node (lf 10773348923201055662084) (lf 15101206673) (lf 3522841) (lf 10773348923201055662084)) (node (lf 7449485359) (lf 69825498701903) (lf 3342703) (lf 7449485359)))) (node (node (node (lf 1204359) (lf 11879653521) (lf 53332690051153) (lf 3506559)) (node (lf 14161240211) (lf 12550824091) (lf 16040714415) (lf 138553498501216)) (node (lf 14698111123) (lf 1794253) (lf 1720444884831944766) (lf 14698111123)) (node (lf 100616656707719) (lf 972895731106496662) (lf 3522869) (lf 100616656707719))) (node (node (lf 2617319431) (lf 1387141674136125476) (lf 15436906723) (lf 1245208)) (node (lf 702645114753925252) (lf 103915996946589) (lf 1153052362329948336) (lf 702645114753925252)) (node (lf 12819062927) (lf 1695823) (lf 17249067233) (lf 12819062927)) (node (lf 792726454291169416) (lf 14967070875) (lf 3424585) (lf 792726454291169416))) (node (node (lf 22541666164741) (lf 11437260579116744491030) (lf 6913040425) (lf 123156577386536)) (node (lf 14429659287) (lf 17114325179) (lf 141303956054201) (lf 14429659287)) (node (lf 10805813401) (lf 8781650092566125265038) (lf 3514795) (lf 10805813401)) (node (lf 7315365933) (lf 139103053766813) (lf 3318163) (lf 7315365933))) (node (node (lf 9731956871) (lf 136901614297241) (lf 16980484269) (lf 139650191573046)) (node (lf 1261025489527668744) (lf 5839118407) (lf 1144052860663316666) (lf 1261025489527668744)) (node (lf 99517145063557) (lf 5839151123) (lf 3309861) (lf 99517145063557)) (node (lf 11879702695) (lf 140202833862875) (lf 3408249) (lf 11879702695)))) (node (node (node (lf 2483101701) (lf 3557187603) (lf 1585320401457250336) (lf 92368640737296)) (node (lf 29139004465171) (lf 4094124085) (lf 1144045712428351662) (lf 139653278580836)) (node (lf 103914386186381) (lf 6241787981) (lf 140204578824415) (lf 103914386186381)) (node (lf 127005875298439) (lf 123709622509721) (lf 3473719) (lf 127005875298439))) (node (node (lf 10134560903) (lf 103916265447589) (lf 129757741858980) (lf 136349643374616)) (node (lf 30238247673863) (lf 1135011022429913260) (lf 1007667) (lf 30238247673863)) (node (lf 999903581619568790) (lf 7449731143) (lf 17249018081) (lf 999903581619568790)) (node (lf 385069) (lf 1810525) (lf 3244363) (lf 385069))) (node (node (lf 2751668233) (lf 101717107859607) (lf 991333) (lf 100067638165556)) (node (lf 12282159251) (lf 17114325167) (lf 2056315) (lf 12282159251)) (node (lf 15100813465) (lf 6510223437) (lf 3293461) (lf 15100813465)) (node (lf 12684992677) (lf 139103053652125) (lf 3490145) (lf 12684992677))) (node (node (lf 927837190414786694) (lf 136901614182553) (lf 139104127393965) (lf 1884262)) (node (lf 119307817394325) (lf 56630687948871) (lf 1711436586065559612) (lf 119307817394325)) (node (lf 125906229502117) (lf 119861130453138) (lf 3424553) (lf 125906229502117)) (node (lf 16040452263) (lf 15101321431) (lf 3539321) (lf 16040452263)))) (node (node (node (lf 11074084997) (lf 12550840499) (lf 123709890961569) (lf 125353990062096)) (node (lf 10182728842672787832836) (lf 8389107765) (lf 17248936145) (lf 138555109113976)) (node (lf 8117414157133615939724) (lf 14027432133) (lf 1153061709118423230) (lf 8117414157133615939724)) (node (lf 1384489) (lf 123159866687640) (lf 3391803) (lf 1384489))) (node (node (lf 13355835527) (lf 828761849185206420) (lf 13208364209366475784230) (lf 100066027552796)) (node (lf 47832446984199) (lf 1564735) (lf 2056403) (lf 47832446984199)) (node (lf 1318945) (lf 100949364644900102929432590) (lf 3219847) (lf 1318945)) (node (lf 1532079) (lf 68725987057741) (lf 3359055) (lf 1532079))) (node (node (lf 84122371432581) (lf 828762948696850582) (lf 1941613) (lf 136351522422836)) (node (lf 14429642887) (lf 175926021685296) (lf 8523833435) (lf 14429642887)) (node (lf 1351717) (lf 14027448465) (lf 3408153) (lf 1351717)) (node (lf 8707709976289488437388) (lf 53332690034775) (lf 3178861) (lf 8707709976289488437388))) (node (node (lf 7674638256168252850316) (lf 4228358203) (lf 69826438291503) (lf 123159664394326)) (node (lf 7969822190145161576596) (lf 127007486173319) (lf 1153060609606910172) (lf 7969822190145161576596)) (node (lf 1368103) (lf 1540278906820018198) (lf 3309867) (lf 1368103)) (node (lf 3288703017) (lf 14967070935) (lf 3391869) (lf 3288703017))))) (node (node (node (node (lf 141838207991812) (lf 97318390276241) (lf 17114587343) (lf 3383707)) (node (lf 10403094675) (lf 12819325107) (lf 16040911023) (lf 125359358771296)) (node (lf 12550643867) (lf 1477224662940811272) (lf 2089087) (lf 12550643867)) (node (lf 100617059377319) (lf 122609976533143) (lf 3391797) (lf 100617059377319))) (node (node (lf 13221666949) (lf 837769598330101906) (lf 9445746397715736690848) (lf 92369177608216)) (node (lf 99516339658901) (lf 103916399665309) (lf 140753462198480) (lf 99516339658901)) (node (lf 14966595727) (lf 13758931085) (lf 141304359002337) (lf 14966595727)) (node (lf 101716168335525) (lf 16846135515) (lf 3522881) (lf 101716168335525))) (node (node (lf 1122313) (lf 1396149973036711958) (lf 127008761233574) (lf 98967321215016)) (node (lf 118207768879251) (lf 8523341871) (lf 137454121795762) (lf 118207768879251)) (node (lf 2214797329) (lf 16040845519) (lf 3350935) (lf 2214797329)) (node (lf 7315267629) (lf 12839492372788972978204) (lf 3277149) (lf 7315267629))) (node (node (lf 86321394720901) (lf 136901614297269) (lf 15906676941) (lf 125356540198966)) (node (lf 1261025489527685140) (lf 125907840311429) (lf 17114816731) (lf 1261025489527685140)) (node (lf 99517413531813) (lf 1008921229322190992) (lf 3195163) (lf 99517413531813)) (node (lf 4228243495) (lf 69825364451415) (lf 3482023) (lf 4228243495)))) (node (node (node (lf 9798992004) (lf 1466419) (lf 53332690051105) (lf 3539327)) (node (lf 7748434236364146507923) (lf 16845856923) (lf 140203773452495) (lf 139653010145376)) (node (lf 981886983818403986) (lf 1794255) (lf 1720444884026638398) (lf 981886983818403986)) (node (lf 127005875314855) (lf 999917878962077846) (lf 3359031) (lf 127005875314855))) (node (node (lf 4764803079) (lf 1387141674136125460) (lf 1876069) (lf 123155503644696)) (node (lf 1237015) (lf 139100905971885) (lf 140753461969072) (lf 1237015)) (node (lf 14966546575) (lf 5436465223) (lf 17249050873) (lf 14966546575)) (node (lf 828755251310133384) (lf 14698569883) (lf 3457353) (lf 828755251310133384))) (node (node (lf 1677795333) (lf 101717107957927) (lf 991335) (lf 126455112319016)) (node (lf 100615582834823) (lf 12819292335) (lf 17181909208) (lf 100615582834823)) (node (lf 10805813393) (lf 1712209) (lf 3547567) (lf 10805813393)) (node (lf 11879686309) (lf 139103322218701) (lf 3375457) (lf 11879686309))) (node (node (lf 11745239183) (lf 101716973658265) (lf 15906480301) (lf 1753174)) (node (lf 101715631349911) (lf 6912925767) (lf 2072701) (lf 101715631349911)) (node (lf 125906229469349) (lf 14698602707) (lf 3211559) (lf 125906229469349)) (node (lf 12819243183) (lf 15101321435) (lf 3424633) (lf 12819243183)))) (node (node (node (lf 2483200005) (lf 3959873587) (lf 1585320401323032608) (lf 98965710602256)) (node (lf 29139004497941) (lf 8389107771) (lf 17248936173) (lf 136354877866086)) (node (lf 6936696433977169445004) (lf 7315529805) (lf 140204578824383) (lf 6936696433977169445004)) (node (lf 819750800968704134) (lf 136903762043033) (lf 3506487) (lf 819750800968704134))) (node (node (lf 11208302727) (lf 101716973625493) (lf 125909249589412) (lf 138548666662936)) (node (lf 47830433718279) (lf 1135011022429913244) (lf 811091) (lf 47830433718279)) (node (lf 999903581619568782) (lf 5302181903) (lf 3162371) (lf 999903581619568782)) (node (lf 163831125229612) (lf 68725987057755) (lf 3260747) (lf 163831125229612))) (node (node (lf 84122371432583) (lf 105015642841255) (lf 8120999977) (lf 1474612)) (node (lf 14429642899) (lf 1144019321196298414) (lf 8523849851) (lf 14429642899)) (node (lf 15100813457) (lf 6510223377) (lf 3211543) (lf 15100813457)) (node (lf 11611185293) (lf 1008927827197264028) (lf 3514795) (lf 11611185293))) (node (node (lf 6493974569610265067656) (lf 833265998702641304) (lf 1135037413527748780) (lf 2031736)) (node (lf 119309428072601) (lf 56630687883271) (lf 1711436585126035516) (lf 119309428072601)) (node (lf 125906229436549) (lf 1761367) (lf 3162411) (lf 125906229436549)) (node (lf 16040583343) (lf 15101321423) (lf 3187075) (lf 16040583343)))) (node (node (node (lf 13221568645) (lf 12148170899) (lf 123709622460577) (lf 126453501706256)) (node (lf 86321931657363) (lf 8389107757) (lf 17248936113) (lf 139654620758136)) (node (lf 8117414155484147122316) (lf 14832771277) (lf 1153061708313116862) (lf 8117414155484147122316)) (node (lf 26940786663461) (lf 136354006220952) (lf 3375425) (lf 26940786663461))) (node (node (lf 11208417415) (lf 846776247694688404) (lf 127008828350631) (lf 1277980)) (node (lf 10256632912558071889926) (lf 4228341815) (lf 2056371) (lf 10256632912558071889926)) (node (lf 2214830105) (lf 14027448519) (lf 3227907) (lf 2214830105)) (node (lf 12483674284) (lf 53332555702301) (lf 3359063) (lf 12483674284))) (node (node (lf 92918464454789) (lf 855785096552431766) (lf 68726792429645) (lf 138550545711156)) (node (lf 14429905047) (lf 175926021685280) (lf 8523833403) (lf 14429905047)) (node (lf 55528894308389) (lf 15101206733) (lf 3424537) (lf 55528894308389)) (node (lf 1433647) (lf 69825498701915) (lf 3309933) (lf 1433647))) (node (node (lf 7674638256168252850312) (lf 94905178124558541550665754) (lf 69826438094895) (lf 125358687682646)) (node (lf 7969822186296669536392) (lf 127008023044231) (lf 1153060609606910140) (lf 7969822186296669536392)) (node (lf 56628540153895) (lf 1540282755446259734) (lf 3326251) (lf 56628540153895)) (node (lf 3288670225) (lf 17114587355) (lf 3416479) (lf 3288670225))))) (node (node (node (node (lf 1106053) (lf 11879686313) (lf 9371954918371161194702) (lf 3408255)) (node (lf 14161191059) (lf 12819325083) (lf 17114718415) (lf 126458870415456)) (node (lf 14698127515) (lf 181425459019852) (lf 1720444884832075870) (lf 14698127515)) (node (lf 96218610196615) (lf 999917878962176198) (lf 3424565) (lf 96218610196615))) (node (node (lf 13221798021) (lf 1482805) (lf 9445746396616225063072) (lf 98966247473176)) (node (lf 99516071190661) (lf 139100906021045) (lf 140753462198448) (lf 99516071190661)) (node (lf 14966841505) (lf 15906611405) (lf 17249067257) (lf 14966841505)) (node (lf 101716705222823) (lf 14967070931) (lf 3547567) (lf 101716705222823))) (node (node (lf 22541666164743) (lf 1396146124410372118) (lf 130857387475110) (lf 1376296)) (node (lf 10268893319) (lf 12819325111) (lf 2039929) (lf 10268893319)) (node (lf 6509830169) (lf 14966972559) (lf 3416479) (lf 6509830169)) (node (lf 4094009381) (lf 139103322218715) (lf 3293533) (lf 4094009381))) (node (node (lf 95118293082253) (lf 101717107875993) (lf 15906676909) (lf 126456051843126)) (node (lf 1261021641035644936) (lf 13691822212) (lf 17114816699) (lf 1261021641035644936)) (node (lf 95119098552453) (lf 1728595) (lf 3244315) (lf 95119098552453)) (node (lf 7449468967) (lf 69825364418639) (lf 3252619) (lf 7449468967)))) (node (node (node (lf 1089541) (lf 3691421747) (lf 1585320401457348688) (lf 83572547584016)) (node (lf 1220629) (lf 9224227824150620029082) (lf 140203773452463) (lf 126459138850916)) (node (lf 1286173) (lf 14631420108) (lf 141304358985967) (lf 1286173)) (node (lf 127004935774343) (lf 999917328870719638) (lf 3408183) (lf 127004935774343))) (node (node (lf 2617434119) (lf 1387137825643986964) (lf 7315693605) (lf 125354526933016)) (node (lf 30238247673875) (lf 139100905971869) (lf 140753327751344) (lf 30238247673875)) (node (lf 855771900466610318) (lf 6376005711) (lf 141304224751841) (lf 855771900466610318)) (node (lf 828759099802173576) (lf 16846119067) (lf 3162443) (lf 828759099802173576))) (node (node (lf 22541666230281) (lf 105015777091751) (lf 8121016361) (lf 138549740404776)) (node (lf 118207768879239) (lf 140200551833775) (lf 17181909176) (lf 118207768879239)) (node (lf 15100813469) (lf 6510223439) (lf 3383707) (lf 15100813469)) (node (lf 12685025453) (lf 123709890863261) (lf 3408225) (lf 12685025453))) (node (node (lf 13892722831) (lf 136901614280873) (lf 139104127590605) (lf 1835104)) (node (lf 119307817394327) (lf 5839052807) (lf 1711436586065690716) (lf 119307817394327)) (node (lf 125905424130181) (lf 14430134419) (lf 3227943) (lf 125905424130181)) (node (lf 12819226791) (lf 123710025162959) (lf 3449251) (lf 12819226791)))) (node (node (node (lf 9463472261) (lf 3691405331) (lf 123710025212121) (lf 1179664)) (node (lf 29138736029701) (lf 4094074925) (lf 16040960209) (lf 138553901154406)) (node (lf 8117288054694580748428) (lf 6241755205) (lf 1153061709118554334) (lf 8117288054694580748428)) (node (lf 1035923583082487942) (lf 136904298930329) (lf 3522871) (lf 1035923583082487942))) (node (node (lf 13355786375) (lf 846777897163571364) (lf 129757741613220) (lf 92369446043676)) (node (lf 47832447000599) (lf 1135011022429847708) (lf 679987) (lf 47832447000599)) (node (lf 999903581619536014) (lf 7449862223) (lf 3187075) (lf 999903581619536014)) (node (lf 1433773) (lf 53332555816989) (lf 3293515) (lf 1433773))) (node (node (lf 92918464454791) (lf 855785096552530086) (lf 827433) (lf 117659824472116)) (node (lf 118209782145171) (lf 4228358177) (lf 8389615707) (lf 118209782145171)) (node (lf 88521223381137) (lf 15101206735) (lf 3326231) (lf 88521223381137)) (node (lf 15906218149) (lf 1135028616763637916) (lf 3539297) (lf 15906218149))) (node (node (lf 7674566190327676371080) (lf 1116994424628740248) (lf 1957999) (lf 2064508)) (node (lf 6789122479188201341064) (lf 127008023109831) (lf 141304224522429) (lf 6789122479188201341064)) (node (lf 810742502202318980) (lf 1540282755446358086) (lf 3195179) (lf 810742502202318980)) (node (lf 1450033) (lf 17114603743) (lf 3219847) (lf 1450033)))) (node (node (node (lf 11074117765) (lf 12550856883) (lf 9445746397716005191888) (lf 136349106503696)) (node (lf 99516071190675) (lf 8389107741) (lf 16040730801) (lf 139654889193596)) (node (lf 8117414157133615890572) (lf 15906513101) (lf 1148555359906676926) (lf 8117414157133615890572)) (node (lf 22542605918217) (lf 6376104027) (lf 3408193) (lf 22542605918217))) (node (node (lf 13355901063) (lf 846777897163456660) (lf 131407143297191) (lf 117658213859356)) (node (lf 10256777044238822162438) (lf 8523341883) (lf 1859795) (lf 10256777044238822162438)) (node (lf 53328528777241) (lf 14966972615) (lf 3252619) (lf 53328528777241)) (node (lf 1417261) (lf 68725987057693) (lf 3424599) (lf 1417261))) (node (node (lf 92919001325701) (lf 855784546461073558) (lf 68726792233005) (lf 139650057355316)) (node (lf 118209782145159) (lf 175926021586976) (lf 17114833147) (lf 118209782145159)) (node (lf 55528894341157) (lf 123709085556881) (lf 3473689) (lf 55528894341157)) (node (lf 3288719399) (lf 53332690001999) (lf 3211631) (lf 3288719399))) (node (node (lf 7674638256168252833928) (lf 12819341499) (lf 1648378493358686254) (lf 126458199326806)) (node (lf 7969822190145161576584) (lf 126458200178887) (lf 1153060609606779068) (lf 7969822190145161576584)) (node (lf 56628540203047) (lf 119311441748167) (lf 3178801) (lf 56628540203047)) (node (lf 11215841098488869093392) (lf 140202699579599) (lf 3441021) (lf 11215841098488869093392))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdda350c2ed06ed 0x32351c2f307be 0x8fa352c05500b6 0x1a9e05481710556) (w 0x8fa354c21904b1 0x142a355c0a902d6 0x12c428546ad89aa 0x153c2de837c8d5f)) (q (w 0x1ace07486b18ab2 0x163235ac6050b79 0x1ae62ac86b78c0a 0x173c35dc5fd0bf5) (w 0xc94190811c8d7b 0x11c02580048d7f 0x12e2608442808f 0x165428584b30489))) (q (q (w 0x17042a4854b0c12 0xfb418746c18b7e 0x12dc1bc46c387ea 0x1b1e10782448d8b) (w 0x32364c4df09f5 0x180a365c09f014e 0x1b3e2fc86cd8c0a 0x1b4608180a10229)) (q (w 0x12dc14c80950459 0x1b2629086c88da7 0x1b5633b84630ce1 0x17a236bc26f09a1) (w 0x1b6626486030c0a 0x16c236dc5fd0b3d 0x18142e645b18bee 0x104c36fc6030dbb)))) (q (q (q (w 0x1b8e16981bc8dc3 0x161a372c5210999 0x1adc2c145878bde 0x1ba616882588dcf) (w 0xddc36ec6dd0b79 0x1bb62ea85d28dd7 0x1b6c2c246ef8b46 0xddc25885068de3)) (q (w 0x173e2fe85ce8de7 0x142a37ac4df09f9 0x18142ce46f78586 0x15962fb85648df3) (w 0x167205ec5550179 0x52c09845558d6e 0x1bf6107822e8df7 0x17c237fc4630a05))) (q (q (w 0x1c062e984c90a96 0xc1c2bd85cb0b6d 0x87411c4703836a 0xcd419c86f28e0b) (w 0xecc14884fe866b 0x6d42a2857c8673 0x16142fe85ea8afb 0x1bf637e86f38992)) (q (w 0x972383c6af06ed 0x62c02147098316 0x1c2e15784fe8087 0x18f4386c0a50ca9) (w 0x155e2a285568e1f 0x1612388c1cd0379 0x11a428147138bfa 0x17542c4471587a6))))) (q (q (q (q (w 0x1c5e16481bc8b13 0x133a37cc6f90c05 0x17bc2f6471984de 0xfcc1c6471b8b42) (w 0x1c7e26d850a8e3b 0xc3a390c3cd083d 0x15ec0da47238796 0x1c9635783788af7)) (q (w 0x91a393c55505b9 0x17fa394c54f0b1a 0x13cc11685878b0e 0x1cae04a83bf0546) (w 0x13ca2ffc5ef0bfd 0xefc27945878b0e 0x11d623a84a88e5b 0x1a92397c4330ce1))) (q (q (w 0x1adc2fc46a58206 0x135416184f30486 0x1cce13886548e63 0x99431447358c56) (w 0x9c432946278c4e 0x1982313c62704d6 0x90a314c62b04d6 0x27400646538586)) (q (w 0x1c9c12147378146 0x1b6c2fd47398586 0x19e239dc2dd0db7 0xeac203473d8a4e) (w 0xeae09b812f067e 0x8aa39fc4e90989 0x161e15183bf0b0e 0x1d0614c81430e71)))) (q (q (q (w 0x4e23a1c52d0999 0x16c42ef4745849e 0xb142d8c47f060e 0x18242e087068e8f) (w 0x16442ca85490a96 0x152e16183e10486 0x16fa383c5270999 0xddc30485bf8bde)) (q (w 0x152c25984b70dee 0x17bc2d5454b87c2 0x1d2626f85168b57 0x164630485ef0b21) (w 0x14f23a5c50b0486 0x1d3600285790bce 0x6f23a7c4eb0989 0x13aa3a8c2a7055a))) (q (q (w 0x13140468753851a 0x1af42794755843a 0x8aa3acc4150eaf 0x86411d475b841e) (w 0x1d7e1f083768ebb 0xec608383cb0761 0x90a3b0c46f0865 0xac40de4763841e)) (q (w 0xf4c39142a98552 0x150e2a2854287a7 0x6f22a2c21d0119 0x8ec11c82c703a6) (w 0x32391c2190d52 0x87c26247658142 0x17062ea85c08ecf 0x28438247698b2a)))))) (q (q (q (q (q (w 0x1aae355800d0e0b 0x6f23b5c3ad0989 0xb0c3b1476d843e 0x1dc6161874a8edf) (w 0x6f23b9c4e10989 0x1384271830f08e6 0xf4c154850309fe 0x10542e785848eeb)) (q (w 0x1af635e84148b9f 0x1044377c6ef05b9 0x1bae37584108eef 0xe6a3bcc29b0459) (w 0x10243bdc4cd0702 0x1dfe39d84f28efb 0x8b43c0c6f105b9 0xcf4236830e8f07))) (q (q (w 0xe6a3c2c4ad094e 0x69c3c2478786ea 0x7bc2678195037a 0x145c28e84e509ce) (w 0x1df621f80410efa 0x14723abc7570821 0x1dee204824f0ef6 0x74625681d10949)) (q (w 0x10fc3be877b099d 0x1df61c085168ef7 0x1e2628e83810999 0x6523c5c33f0601) (w 0x14723c6c1eb034e 0x139c0de478f8f16 0x1b6e36d84f08f23 0x51c3c9c29b05c2)))) (q (q (q (w 0x116c0ca82650cae 0x12b425281f7034e 0x51c14d87388f2b 0x13543ca4797841e) (w 0x1e540f584ac8f2b 0x1043418301067a 0x1da41234683887e 0x1e5605b820f06fa)) (q (w 0xcf4256479987c2 0x7ac3cec3010f37 0x6f23cfc041032a 0xb823d0c10503a2) (w 0xa6c3d1c4ad03ee 0x10441df87a10c72 0x13123d0c59d0b9a 0x16f41bb83670ea6))) (q (q (w 0xcfc09c87a10a9e 0xba4180830d067a 0x51c180834309da 0x93c129824d04ca) (w 0x1041f0879f0322 0xd9e21f8683087a 0x3ac27a86bb0ab5 0x197c04a83bf053e)) (q (w 0x65408282650c86 0x12940f581bd08b6 0x190e0a384ad03a2 0x7ac0ca82530e89) (w 0xcfc02984ad0c86 0x19441808343067a 0xd9e21f804106ce 0x1041b381a70f39))))) (q (q (q (q (w 0x1e5c32a4367887e 0x5ec0c6826f0cc2 0xa7c10687388c87 0x5341d7863d098a) (w 0xc3c1b281370272 0x7ac25684a7063e 0x65433081f103de 0x4ca341c17b0812)) (q (w 0xc3c1b283af029a 0x102425684a7063e 0x56c0ae872e8e8b 0x151c2c287538456) (w 0x1e4c170845b0b3e 0x23c08e479f8536 0x156c03381d901d6 0xebc1d28547037a))) (q (q (w 0x13c418785fb09d2 0x129c30b845b063e 0x1e7c0fb81fd095a 0xa6c0a3872b0c7a) (w 0x158e2a68562874b 0x13c404a860101d6 0x129c3a2845b0c7a 0x1cae14d814709aa)) (q (w 0x15cc07582290345 0xb842d085490aba 0xa6c1d2872b03ee 0x93413284c50caa) (w 0x51c3418191049e 0x10f421f804102f6 0x190c323805309aa 0xdfc1c083830cf2)))) (q (q (q (w 0x18ac266836705ee 0x12114c4cf0ef6 0x4ca1b3c53f0a7a 0xc6c17343a5820a) (w 0x10cc2548643804e 0x1cae1b6873e8d07 0x119c23281bd061e 0x1a0e34184308e8b)) (q (w 0x12a23bdc57d0bc5 0x13bc3d0c34d08b6 0x13be2e685f9082a 0x142ef85f70a71) (w 0x2cc1f187a588fe 0x1e9e12486f70a12 0x6443d4c76d04b1 0x1eac12a87448f57))) (q (q (w 0x8da3d6c4670322 0xa2426247af8432 0x6f43d5821f0f63 0x15342cb47b38322) (w 0x1ede10e800c8f6b 0x162a3dcc1890379 0x1d340da458b8a9a 0x1eee0b987ae8e9b)) (q (w 0x197a3dec2650eb9 0x15e40da47bf8a4e 0x16ce2d983068f83 0x1f0e15582a50379) (w 0x8fc11c816b0f6d 0x149c296869e8f6f 0x137c3be84cc8f8b 0x65427187668efb))))))) (q (q (q (q (q (q (w 0x7440f581a7037a 0x118c21947c7895a 0x16142fe855a8f93 0x1f360e982388f97) (w 0xf6427f84cb0711 0x12f420a84130766 0x17942d647cf8986 0x194c25986f68b5b)) (q (w 0x1eba3e8c58d0c06 0x168416f47d384ca 0x1f5e082828e8fab 0x1f6602980510c25) (w 0x10ca3edc2650d51 0x15342eb47dd88e2 0x194c14885970f9e 0x1384262820d0e72))) (q (q (w 0x73c281454d861e 0x1043e3831d0f0a 0x138c18781bd08e6 0x14b4267447389c2) (w 0x1f1e259850a8b2f 0x1ae407447cf8ca6 0x2143aa46b98492 0x3c006836f0216)) (q (w 0x7c40f787a70272 0x85c259850503ba 0x5ec12480ad0ca6 0x14d4002400f8586) (w 0x9bc35540858a6e 0x8e401187648217 0x86413287c30fa6 0x14de1cd84d08a6b)))) (q (q (q (w 0x1f6a329c0ad06f9 0x14d2355c0ad0576 0x41c18745358322 0x17be2f7855c8eab) (w 0x137c28c47658b42 0x11a41a6854c8f4f 0x19e433084ad094e 0x1e6c180838306fe)) (q (w 0x10f421f804102f6 0x18ac0a384cd099e 0x7bc0f581910f4e 0xafc3bd454d887e) (w 0x141c28581e908fe 0x1ce414c863c83d3 0x19e43ba8147041e 0xbdc3be86610caa))) (q (q (w 0x63413781a70f3a 0x18ac21f804102f6 0x13123bac54d099e 0xe6c17b837f08e6) (w 0x93421e843f0812 0x15343ba8041032a 0x91a239c4cf099a 0x1aac357454d841e)) (q (w 0x16f4301875f06fa 0x1aae2e6860507c2 0x11d2239c52d08e5 0xdea3bac00d02ea) (w 0x8743ba477b896e 0x10423bac239047e 0x152c1f086610d56 0xefc0a385270cf2))))) (q (q (q (q (w 0x1f6c15d877e8d57 0x135413284d10706 0x1dfa3bec6770cf2 0x1df4330879b8586) (w 0x19b4293867909aa 0x8a40bd82e90d56 0xa7c1df862b028e 0x1e6a355c4730cee)) (q (w 0x1f0c085477d89aa 0xf8c23f410b8312 0x153c30187d10a12 0x15dc29d85df09de) (w 0x1df414e8295036a 0x149c33c84d50586 0x8a421f817b0872 0x18ac0a384730cee))) (q (q (w 0x1f441ec800e89df 0x3e0bd858d0c06 0x47c08c80690ea9 0xa440fe8617029a) (w 0x3ac16e82df011e 0x3c2a785590b3a 0xb0c33682f700a6 0xba429386790a96)) (q (w 0x8a421e817b0872 0x18ac0a384730cee 0x7740f584ef0766 0x19840858647032a) (w 0x104355863d0a6a 0x42e0ad872e801f 0x13c2277c7990e79 0x25c07545358536)))) (q (q (q (w 0x14023855d0a77 0x14fc2e8853d0a92 0x6d419885790826 0xb143cf81fb03d2) (w 0x10e43568507057e 0x149c33c84d5028e 0x13c40fb87a0808f 0x17342fc82e10826)) (q (w 0x2d402341fb8b3a 0xddc1be84b706d6 0x7ec2a785bd0c06 0x51c14d84d507c2) (w 0x63432385270cf2 0x5ec17484ef0cc2 0x1954315843d087e 0x11cc33b8229001e))) (q (q (w 0x7ee22b8670808f 0x9343a244ef8d06 0x2b422b86710f5a 0x17ec2a3855b01d2) (w 0xa6c029845b09e2 0x644293867909aa 0x115c08581a28a7b 0xb842d085490ae6)) (q (w 0x198429e84ef03ee 0x19e40a3829b0f2e 0x10fc0bd80530a4e 0x3c32a862b087a) (w 0xbdc23986770452 0x19e2023c0470cda 0x1d8a085c5270f2e 0x42c33041a38e4e)))))) (q (q (q (q (q (w 0x8a40238647031a 0x18ac0bd86770caa 0x13ca007c00f08e6 0x16142fd822d0966) (w 0xa6c0d140478a8e 0x15842c4822c8217 0xdf436e84128347 0x11ce104807a8453)) (q (w 0x9640dc851109d5 0x13be25e84bb0f66 0x175414e860b03d1 0x135420885d30eae) (w 0xb2c28f41e987c2 0x14f62a587be8a23 0x9c429fc52d0cb9 0x152c3e24547801e))) (q (q (w 0x1526174817b0cd2 0x1aa426280c306e5 0x74c0de827f0506 0x8640c887bd0472) (w 0x1b2c29686810a92 0xe54180830d0a7e 0x10f4020854709a2 0x152c32f453f801e)) (q (w 0x197432b833f0e92 0xe5431382710602 0x5ec29f84cd099e 0x38421f804105d2) (w 0xe54268453f801e 0xdcc262454784d6 0x153e29686768a93 0x3c135855d899e)))) (q (q (q (w 0x15e610787708ae7 0x161600783950e85 0x162600782730b2d 0x6540f5852d0959) (w 0xcf42b9843f0b12 0x161602085850602 0x32c09786a501f1 0x16260a4812f8c42)) (q (w 0x162416f81fd025d 0x1a0416180410e6e 0x18142ce82e90a96 0x4be0bd876f0b1a) (w 0x18822c4c20f0e81 0x4ec0ab82df03fa 0x7bc2c48641025e 0x9cc0ca864f03e2))) (q (q (w 0xe5430284d10b3a 0xb0c3b786810b1a 0x104174817b0a96 0x22c262412f8cd2) (w 0x4bc3e24157821a 0x15cc2c2853f001e 0x7bc19f8136825f 0x3c40ca830103e2)) (q (w 0x1334139839501ea 0x3c020812f099e 0x1e0411540f18ae6 0x40c12a854881eb) (w 0x4be0a586fb0756 0xefc15181430ead 0xd0c277812f0c7a 0xe54180830d067e))))) (q (q (q (q (w 0x10f4020826b09a2 0x3c4276800f0812 0x55e2758156825f 0x55e0ab83af0ed5) (w 0x4bc0bd85790cc1 0x1ce2097c0f109aa 0x7bc14d81370276 0x18a40ca820f03e2)) (q (w 0xe54268826b04e6 0x4bc1ec83e10cda 0x3c070804102f6 0x8943a7412f81e2) (w 0x41c27585488757 0x30409a822502ae 0x6ec0f881ef0196 0x9ac13980ed032a))) (q (q (w 0x1312076c22709da 0x1ec20abc28d0516 0xeac0ab8135050a 0xd0c06480c106e6) (w 0xe540778301061a 0x10f402080ed09a2 0x89c07884ed001e 0xe143c540ed825e)) (q (w 0x4bc076804101df 0xa0415940ed8cf2 0xa062738510825f 0x3b20f8c1f100e5) (w 0x1da41bd40ed8a4e 0x12c41bb424b8496 0xa2e13884d0850b 0x3c146c3950caa)))) (q (q (q (w 0x14f432b42b381da 0xba40bd862704e2 0xacc076800f01c2 0x3b60768654870b) (w 0x644330854b0e79 0x7a439e43ab82f6 0x1f0c31e83bf0286 0x3c417484390756)) (q (w 0x19b402083010656 0x1dd20f4c0ed0566 0x340ca817103d6 0x8fc11c821d0432) (w 0xc2419e81e90f6e 0xe1407686cb0602 0x3c21f80410566 0xae2076c0f109da))) (q (q (w 0x133a078c2b50372 0x3c020819504e6 0x32412c417181da 0xace22b864683d3) (w 0x9ac26742b58ce2 0x1bda15cc0ed001e 0xe161f0832b89aa 0x1e721d5c7890f1d)) (q (w 0x7ac02084cd072a 0x3c07682b902e2 0xe5c266400f887e 0x9cc0ca40ed8d1a) (w 0xeac0f784cf04d6 0xeaa076c04101da 0x5c6020819503de 0xae627287850f21)))))))) (q (q (q (q (q (q (q (w 0x145a1d7c6e70459 0x5c40c482b907ee 0x10f6020843f0f1a 0x198c33d87950cb1) (w 0x145c1ec843d0c5a 0x1e34174817b0572 0x5c40c487190082 0x145a21ec43f001e)) (q (w 0x62421e84030572 0x10fc020878d02e2 0x5c412783aa82e3 0x19e4267843f0082) (w 0x3b621f800f01da 0x4dc09983430ea9 0xc8c21941718d86 0xeae1cb828a8573))) (q (q (w 0x3b400785330d19 0x7a2076c0ed0a4e 0xc7c25341e984d6 0xbdc1cd443d895a) (w 0x139e29984ce887f 0xe1a277c4290889 0x146a288c36d07d2 0x10412d453d87ee)) (q (w 0x11ec381453f807e 0x10a4221447b88f2 0x15ce01a80fe8a93 0x10922bcc5e50bb1) (w 0x3ea212c35707de 0x95a2c2c0ff0032 0x17fc2f645898322 0x8fa2dec4f30b1b)))) (q (q (q (w 0x13f200cc0190036 0x7b438845d188c6 0x176601b84448ba7 0x8da2efc4b90a31) (w 0x130411d45e58982 0x150e2a180048bdb 0x96a2fdc03504b5 0x1b409b45ff8326)) (q (w 0xb3e16787168c07 0x8ea313c1bb056d 0x7bc12d462982ea 0x14320f7c2190d52) (w 0x1f3411d46418df2 0x195e14184c48c9f 0x1c8a2d2c5a70b49 0x135427945a783de))) (q (q (w 0xd401c80748cbb 0x2c00380aa8d03 0x1a0e21484408157 0x1a96264871b05bd) (w 0x147428d84890f21 0x120414086e30d57 0x6f4165851a8dcf 0xe40f846fb8f22)) (q (w 0x5c60a7817083e3 0x1219ac3e70669 0x14e400245418a82 0x14e62ba81b4800b) (w 0x9f20dac5770369 0x166c13e45758b32 0x15de2d7830684fb 0xc1a2ccc5b5060d))))) (q (q (q (q (w 0x16e4183459b8b6e 0xcee2dd833a860f 0xcea2bac6050ae9 0x17f413e433b8c0a) (w 0x15862ea856084fb 0x15da29cc5f50a71 0x17dc00245778bea 0x6d62fb81b4800b)) (q (w 0x15ba2b4c5e70ad1 0x179c2d4456f8bce 0x16662f085988b53 0x171a2a9c5cb0aa5) (w 0x172c2a045af8b96 0x166e2e5859a8a83 0x1d322dac7ab04b9 0x11122dbc2130422))) (q (q (w 0x1ed412245b9831a 0x119c15b45bb8c1a 0x8fc11d84330436 0xb7215bc16d0bda) (w 0xbbc1b345c78e36 0x172e1bc837d06d6 0x175610c816b0475 0x19922f0c4530d25)) (q (w 0x114c33845e788a6 0x17de1ab841e8beb 0x13222fec4530d21 0x100c3a446058e36) (w 0x1a4626f851a8ccb 0x1c7a349c0af06cd 0x684124471187ba 0x1c5e10d87d68343)))) (q (q (q (w 0x13841fd836d0761 0xdbc06a808c8763 0x284081821d0e37 0x1c8e36f84108e3f) (w 0x104210bc2170489 0x12dc122472787ba 0x1d0627184fe8e5f 0x5e21dbc3b70e4d)) (q (w 0xc9c27f4179839a 0x1c9e2598242864f 0x1d16035806700e9 0x3a2349c0b30d25) (w 0x1b342ac41a18342 0x1d5626c84f28e9f 0x1da60f081e30a11 0x1c9e0f081df0e4e))) (q (q (w 0x1a423b5c5230e91 0x155c183477185a2 0x70e0e184f48aaf 0x17ca3aac2950ea9) (w 0x120425647758ac6 0x1e061a785b28efb 0x137615f84dd0a15 0xf8c20983310a0d)) (q (w 0x1e2e15f82dc8f13 0x70a3c7c0270019 0x67c12341c3838a 0x1e562408446833f) (w 0x1bd23cbc0dd04bd 0xd6c03d479988d6 0xbdc1a5479b80de 0x1004037835b0906)))))) (q (q (q (q (q (w 0x166c2ee84608697 0x11fe2f1847e86b7 0x110a2f1c2950f15 0x147a3c5c4850322) (w 0x169416e479d8972 0x17bc2d082dc8f3f 0x1d963b280ea8f43 0xb7a3d5c6cd0a19)) (q (w 0x138c28046418c82 0x1ec623b85068f5b 0x48e03f812300f1 0x1ab239dc73b0cb9) (w 0x121422347238e46 0x1d4423584fc8f67 0x13543ab47b7837a 0x145c25c84428f7b))) (q (q (w 0x11023dfc5270902 0x3c3e6c5170972 0x1efe29387bf0902 0x1dfa3e8c2d30d55) (w 0xb723bfc3bf053e 0xf742cd46db8db6 0xf742d947df87c6 0xbdc22347e187c6)) (q (w 0x100c33c47e38906 0x1f3e36687ce8fcb 0xabe29682af0e29 0x10423f3c5210de9) (w 0x12fc22247e9877e 0x80c03d47eb871e 0x167435b82448fdb 0x11040f981948fdf)))) (q (q (q (w 0x17bc3ea4195888a 0x1f5619387e683e7 0x141a3f3c36f0019 0x1b403d47f189aa) (w 0xb4c28c47f38406 0xb342c447f58912 0x1fde02281aa8b13 0x90e160817f0485)) (q (w 0x15043498181048d 0x1ea3fcc57b0f82 0x110a00bc07d002e 0x141422080ed81da) (w 0x3be01f80ee8ff7 0x13ea3fec3550825 0xd42ec47ff88c6 0x104436e83788bb3))) (q (q (w 0xe2419f83028dbb 0x1932400c36f0716 0x12c436e464d889a 0x1af635e84f49007) (w 0x201623381730865 0x3e220800f0885 0x10ca403c2cd03d1 0x149c26748098852)) (q (w 0x203621484309017 0x203e03681eb00e9 0x3a408c19309dd 0x2d42a148138852) (w 0xc1c2e580b18162 0xcd419d48158b66 0xcee15587ba866b 0x1b723ddc0a90c51))))) (q (q (q (q (w 0x205e1da83db06d2 0x70e14e81c305c1 0x17a214ec0b706f5 0x206612284c90d6e) (w 0x10a4262481b841e 0x207e107822c903b 0x392410c09501c9 0xb0c3604823828e)) (q (w 0x122428e482587c2 0x20a62f484c8904f 0x8fa415c3630845 0x145a416c26d02da) (w 0x75c0bb482f8902 0x121c202851c83af 0x1fd626f87f49063 0xe2e1c4833f0715))) (q (q (w 0x3da419c2710471 0x1a4241ac15100c2 0x1fbc16e48378a42 0xb7a41dc29b1073) (w 0x14a4266483d83fa 0x20fe1cb84d08a53 0xe22420c2c30a11 0xe321c3c387007e)) (q (w 0x14cc26642f985f2 0x912422c3911087 0x1fea423c20f0586 0x212624085190972) (w 0x8cc219484b8576 0x213e02880e8909b 0x20620bec17d0a95 0x4f416e454b8966)))) (q (q (q (w 0xbf40c784ee9033 0x135436c86f690a3 0x1bde2f884c88db3 0xb82429c17505cd) (w 0x21560a086058c0a 0xbe2255c1ed0955 0x10a421a42f9819e 0x216609e80e490af)) (q (w 0x133242dc0b7108d 0x1b84286485d8a5e 0xd84034807e90bf 0x1fd629187f490c3) (w 0x171e26482910b8d 0x1342431c14305b9 0xdb41c4486584d6 0x10d40eb843090cf))) (q (q (w 0x21a60c681ac83af 0xc0a435c2d104bd 0x9ac41f486d8082 0x21c60c6825a90df) (w 0x3f600e802501f9 0x10ca439c20d0459 0x7540bb4875892a 0x21e6233843290ef)) (q (w 0xa6c16e487b8852 0x1f0c165871690fb 0x1f9a38bc1bd0f22 0x1f9e1c6838905fa) (w 0x1ce4398840d0e95 0x129a3a5c2c309aa 0x140c15484850402 0x62410081ae90ff))))))) (q (q (q (q (q (q (w 0x220e01381769103 0x12e4219843103a6 0x14b423186ff09f6 0x6f415487ac910b) (w 0x221e143810c8f5b 0x1adc05b86c50489 0x9fc0de48898d6a 0x222e27f84fb03b2)) (q (w 0x4c22dbc5b70459 0xa8c3964131910e 0xd1c1c7472d89aa 0x13d2039c07305ee) (w 0x1c4c150822b0392 0xc41bd43478d76 0x17a43da86b5048e 0x1c92443c0bb0be6))) (q (q (w 0x1d5a446c2c307c2 0x392447c3bf053e 0x1dd407547a18f42 0x158437b47758992) (w 0x1522448c0e50def 0x118c40445498322 0x1f760b987dc9127 0x142244ac4810f4d)) (q (w 0xb9a44bc2c30b22 0x12ec1c748998646 0xf84283489b8a3e 0x1194173489d89aa) (w 0x22861aa8414913f 0xe3a3d9c1890f65 0xd0418048a3815a 0x6c2453c443114b)))) (q (q (q (w 0x1fea454c05f02ce 0x9a426848ab8902 0x22be21488aa915b 0x22b2458c269099d) (w 0x1bcc11548b38736 0x22d601382e68de7 0x22de234835d095d 0x175244ac5231129)) (q (w 0x2c40045d584c2 0x1f5626f87d49003 0x1f523bfc1430efd 0xc9408d47d58a42) (w 0x116432648b98642 0x22ee0b0822e8c9b 0x20aa45ec5250e91 0xf2c385482b8a56))) (q (q (w 0xc8c281470b89c2 0x230619088b4917f 0xe7421048c38866 0x231605b80e68843) (w 0xab623582ad0a05 0xe3a463c2ed06f5 0x52c08648c986da 0x1312086c1370272)) (q (w 0xefc31041398a1e 0x123c28f450f8c22 0x83c14d874a8c43 0x232e29087488e97) (w 0x23361ae83cf0845 0xb6a2dec5bd0991 0x1fbe161820f0fde 0x233e01e80410719))))) (q (q (q (q (w 0x136e26d83e50a0d 0xc3a2a5c54b0a11 0x10421acc35f06b2 0x1c0a189c4130626) (w 0x62c0d7435f869e 0xe5431548d180b2 0x14b445848d38cda 0x15042b8818291ab)) (q (w 0x16662cc85c48ae3 0x1d7c19982ef0f49 0x12c12d43338d42 0x124e24984a88b8b) (w 0x15aa254c79f0c19 0x14323cfc1630a82 0x150c18347a587c2 0x1fa60a187e891af))) (q (q (w 0x23661b780d70711 0x47608e8121023d 0x8ba090c321117d 0x6c0d448bf82ba) (w 0x12f427d48db835e 0x237e04a863c91bb 0xf0a470c7b9088d 0xe322bbc5770b86)) (q (w 0x1e7a1c6c7e70606 0x170e115822d002a 0xdde1f382eb06ed 0x1eba05ec0050179) (w 0xf6c2d9479f84c2 0x6143b647af87be 0x1db6134825d04b2 0x29e05382630c51)))) (q (q (q (w 0x238e10780b70489 0x96a472c0370601 0xba422348e781a2 0x97c174865291d3) (w 0x23ae01282e68ca7 0x23b612384b70539 0x220e21988830861 0xde2477c0a301ed)) (q (w 0x33418048f18172 0xfc01d810c91e7 0xe408648f58016 0x15ca01cc00b007a) (w 0x1ed43e7410d807a 0xa722b9c5f30bd2 0x17cc3da80b70e5e 0xc023e7c5e90d6a))) (q (q (w 0x86412b48f78722 0x23ee29988b091f3 0x23f614982970af9 0x1ad436686af0d41) (w 0x1bc637882da8d43 0x97a47fc27309a1 0xb7a480c2bb015a 0x30441a4903828e)) (q (w 0x135427840c1813a 0x24160ad8230906b 0xcac36086c50b75 0x8aa2ddc2c3016e) (w 0xa44116415d82ba 0xf8c23c85068d83 0x176e29c85da920f 0x21f2484c03f0601)))))) (q (q (q (q (q (w 0xac476490b828e 0xb72015c0b7005a 0xafc2bd402d8576 0x5ec124490d858a) (w 0x23be02f88ee921f 0x10521afc3b506bd 0x244e1dd891186a6 0x1d8a48ac2bd0f81)) (q (w 0xb9a48bc2db033a 0x52441e4919803a 0x1a9408882da907b 0x236050808c8223) (w 0x8c2352c2d11129 0x1e9a48dc29702be 0x11123d3c48f05a6 0x20405e491d8326))) (q (q (w 0x7e00f8876817b 0x21de21484810885 0x85a45ec48f1179 0xb042bd42178172) (w 0x247e0b488788af7 0xb4437484bd0a35 0xb4c41346e98192 0x1c40988136904f)) (q (w 0x12cc1154071818e 0xb4e16986208263 0x215a259c2970e05 0x334384462182da) (w 0x80410381bc819b 0x1e7e0b6879e8e13 0x248616682c70379 0x248e05080a90019)))) (q (q (q (w 0x101418746238c46 0x57c115492587fa 0x8644384927852e 0x24ae0f281829253) (w 0x24b606980d90019 0x108a497c1c90455 0x6f2498c53106ae 0xb6a1d2c921074a)) (q (w 0x229c22247698ed2 0x24ce10088da914f 0x6f410388e5035d 0x12c2dc81f50682) (w 0x96c10f84c104ba 0x24de0df8702926b 0x228249cc4850885 0xfd449848a18292))) (q (q (w 0x15e02b87449263 0xb9a3a2c5310ffd 0x123c3fd493b8642 0x24f644c84328ff7) (w 0x1f0c11f493f886a 0x9444c40a5814a 0x6f244cc4350866 0x8e411f821b02ca)) (q (w 0x81402b423f8f86 0xf241e7830e80af 0x7ce0f980e8840b 0x1bea29ec4df0a79) (w 0x1f4437d47fb8ff6 0x1f4610d81bc8df7 0x1ee60de87b91271 0xf361e383cd061d))))) (q (q (q (q (w 0x1da249ac18d1269 0x11dc2234769858a 0x250e081800c9283 0x229a4a2c6c50459) (w 0x24843b648a7831a 0x252629f800c928f 0x11824a5c1eb0331 0xd7417345db8bb6)) (q (w 0x253e1a088e4929b 0xb724a8c2cd04bd 0x36445347658eca 0x254e16881e8914f) (w 0xbd617a82f311ad 0x1d3246bc2e91281 0x15ea3a6c2bd0582 0x24e40de457b857a))) (q (q (w 0x248412f84c1043e 0x255613489349283 0x8b24abc7b5108d 0x1ec400743398672) (w 0x256600382e68f63 0x256e0de8491061d 0xcfe19f833d0845 0x137c28c83450d21)) (q (w 0x257e452819492bb 0x2586174817b09dd 0x6f24b1c58b0461 0xf422249658fae) (w 0x192c22a868492cf 0x115622a862e92d3 0x259612f819112c9 0x13fa4b5c7cb0461)))) (q (q (q (w 0x24844b243cb8796 0x25b623581bc92cb 0x12e4271878b0a06 0x364180496f89fe) (w 0x64449884471282 0x12924b8c2a9029e 0x1be43e349738916 0x25d60e684ae8f8f)) (q (w 0x230e21488c31019 0x25d644189750865 0x73644181cd0865 0x11ea46bc17b11ad) (w 0x11ee2858507057e 0x5f2371c2cb0dc5 0x1e2c0de417d85da 0x25e625c84e312ef))) (q (q (w 0xaa4158848512e1 0x10cc09088b48563 0x14b42e884b90862 0x114434a497188c6) (w 0x12e426987b092f7 0x16d649085b48f63 0x3fa1a8c3510825 0x257a4bec26b0192)) (q (w 0x6444a8497f800e 0x1f1e3e3878292a3 0x22e04583ad06e5 0xeb610f8767051e) (w 0x29a464c3f91191 0x99c06640a78432 0x24a61308928819b 0x234245bc531116d))))))))) (q (q (q (q (q (q (q (q (w 0x2c03848d184ce 0x15e0a6805680e3 0x2042038c30d00e1 0x22f444549818a7e) (w 0x14c46246918d22 0x1ede16587b6917b 0x17424c1c4510ccd 0x133a4c2c463109a)) (q (w 0x138c4b649878a5e 0x140e15484ff0a06 0x3aa4b6c2e7086d 0x97a4c4c14500a2) (w 0x180c1d244bd897a 0x1edc44a43a59242 0x180e29184df0f4e 0x1562193c3270de9))) (q (q (w 0x41c09946f58e52 0x1ede3e382dc8e53 0x13e027814503e5 0x3e20f9c4510d31) (w 0x40c08a40f980b6 0x192c22786868f8f 0x115622a86249317 0x1d7c2b988d70a19)) (q (w 0x17a436686b507c2 0x116432545738586 0x1a3e226868e91af 0x11dc12f82bb0a19) (w 0x2b422284470982 0x1b343af837905d2 0x24d24c6c3e10d6a 0x114c342498f84ce)))) (q (q (q (w 0x1d443a081bc8d0b 0x1a3e229868e8e83 0x121444088e511c1 0x12e427f41bb8376) (w 0x13f4235896491c3 0x141c3c4874689fb 0xac44b747478d5e 0xac6337863d07a2)) (q (w 0x392472c2750b2d 0x5842db46b18d62 0xde20b0c91b0462 0x230c442491b816a) (w 0x230e33a82b508c6 0x19e24b2c4850959 0x116446146a58d4a 0x162415448c38c8e))) (q (q (w 0x4a41ac80768b13 0x1bc09b4107820e 0x22cc33a412987ea 0x7b40de435986ea) (w 0x19841ac88c283db 0x19d429788b086b3 0xd6646183590cc2 0x8b43c482c50965)) (q (w 0x12dc25883690d5e 0xf844c684dd0626 0x17a436685f30b16 0x12ce26485f10dda) (w 0xf6410683390821 0x19e426f877110d6 0x1bb407280ad0966 0x17cc2f885630b16))))) (q (q (q (q (w 0x195433781470992 0x216448082dc8673 0x7dc3fb44dd827a 0xce23b8c2e101d6) (w 0x51c2594339831a 0x12ce0c6866f0d4a 0x13723b8c9050ee1 0x1d1a26ec29910e6)) (q (w 0x1b344c684b106d2 0x1c0418984c90bd2 0x196432f814707c2 0x63421c85230966) (w 0xce646183590672 0x11dc223804b0ca5 0x12c435785070576 0x1b3435a83e1131a))) (q (q (w 0x24c4270830e8967 0xf440a7871509fe 0xf4431e46538c7a 0xa44298865287a3) (w 0x16942b184dd0ee2 0x63426485f30b16 0xc3c1f684208e03 0x108625c888a87db)) (q (w 0x1084221894f0b71 0xaec16d81f70356 0x10860c6825f12a2 0x6ac211849f088d) (w 0xdec02283d905d2 0xdee25b80e70d8a 0x56c1bd80ad0841 0xa441168231041a)))) (q (q (q (w 0x13741e883750ca6 0x59c434437b831a 0x34c00682511242 0x14c41bd416781b2) (w 0x17a435a87010276 0x17cc2c585a50ac6 0x2592128c6550992 0x14c4281820b06c6)) (q (w 0x230c128835886f7 0x11a41f642518672 0x53c1e6853110fe 0xd661f087b68673) (w 0x41e032814f020d 0x137c29283f70d21 0x18ac12886608843 0x13244ab85f284a3))) (q (q (w 0x23a43e7449f816e 0x1b342a584c908ee 0xdec30a44dd816e 0x149642c89890c72) (w 0x2dc35b890f09b9 0x19641e8852489bb 0x13742ac882310b2 0x149605b849f0586)) (q (w 0x91407282d7103d 0x17cc3da85630b16 0xb5e05b820f0992 0x216432c83d10841) (w 0x197c37b80b71046 0x20a216bc52505ae 0xb5c128452589ba 0x60c0da856c85af)))))) (q (q (q (q (q (w 0x79401581c704f6 0x238c12388c5103e 0x1ed42b1858b0d6a 0x1bf426485f30bd2) (w 0x67c0e3c0b7041e 0x67e05b820f0dfa 0x23140cf88bd0c89 0x13242f987b50ac6)) (q (w 0x67e128843905ae 0x21641e8837b0c79 0x2dc07380510c2e 0x1adc423405184a2) (w 0x2dc02880e78ab2 0x51c337405184a2 0xb5e05b80e504f7 0x94405b805101ce))) (q (q (w 0xf44210867880a3 0x14bc29e40e790b2 0x238c15d86750cf2 0x2dc07385590d6e) (w 0xaec44a869c81cf 0xb5c2ac86b711c6 0x9440cf805101ce 0xc3c36087d48843)) (q (w 0x148441b895d07fa 0xc5c182452f8d1a 0xd4c0c1841505de 0xf7c3e087030ade) (w 0x704170431787b6 0x172a29ec2970462 0x60c000802b062e 0x14f405b87c10ade)))) (q (q (q (w 0x2dc1238439028e 0x238c16082bd041e 0x238c15d820f0a5e 0x16b42d185d70842) (w 0x158c38986b70d6a 0x156c2ac855f0ac2 0x144073819b05ae 0x632a8251033e)) (q (w 0x238c42382bb0a5d 0x156c2ac87130d6e 0x192c45e820f016e 0x13b43e284ce8057) (w 0x208c2ac86b7108e 0x19d44c3802b016e 0x4128824104ea 0x904472402b833e))) (q (q (w 0x4015819f0cb6 0x1abc2b9400184a2 0x6000862a8057 0xf842f486cd0055) (w 0x91c018837c8057 0x64428140318176 0xdd4498833880a3 0x23742c440e7829e)) (q (w 0x24c41f684690e2a 0xf440a780e704f2 0xdd4330866f0c7a 0x12ca073c001012a) (w 0x1bb420883b300a2 0x13240a385e90be2 0xf8433086750c7a 0x146000809501ce))))) (q (q (q (q (w 0x1aca073c03f04b9 0x19ba0cfc04905de 0xcca028c0510a62 0xda426d8711058a) (w 0x104c189834f102a 0x17c435a86cd0dda 0x19d426481470bd2 0x24404b805107c2)) (q (w 0x67a028c6550002 0x2dc446419f816a 0x9e624f867484a3 0x9e432d82c30a49) (w 0xdd4158405180a2 0x94c15484fc84f3 0x12cc3d88191049a 0x14429685970d9a))) (q (q (w 0xa443d142b187c2 0xecc281896f090a 0x17342098411069a 0xf840a382b10b3a) (w 0x198431e852d04f2 0x9e6000809500a2 0x211c41285910e49 0x213a158c3e10586)) (q (w 0x165430b8561028a 0x90413a884706f6 0xb5e31e866f07a2 0xb5a177c3cb061d) (w 0x25402885970562 0x195413c80b70002 0x7960f2857080a3 0xf6444486a50cc1)))) (q (q (q (w 0x225441785e90576 0x19e426484df0a46 0x232a13cc0510cea 0xbba16bc48d080a) (w 0x1e9c16b82a90faa 0x19e431e852109be 0x9e4000809500a2 0xde2028c6550003)) (q (w 0x60a13cc3e506d2 0x4441158727033a 0x15442b6809b0532 0x162c2d28085000a) (w 0xb0c10785e90d9a 0x13242f987b50ede 0x2142a8809a8223 0x60e1b588f0810b))) (q (q (w 0xc4c20983b70f01 0x2f41b58378833b 0x14431540bd810a 0x1de035807680a3) (w 0x44216bc57d08fd 0x162c40f822b002a 0x44610784c90be6 0xa641e886ff0be9)) (q (w 0x191a177c5310522 0x3244c7831788b2 0xcce33a805106ea 0x85c05d82ef0221) (w 0xccc33082c3108e 0x10e426485f30f6a 0x19bc32a805101c2 0x572088c6750cf2))))))) (q (q (q (q (q (q (w 0xe5c42e415d8de2 0x446028866f0222 0xbbe07287cb103d 0x156438986b51289) (w 0x22fa199c0e50ab6 0x12dc3af43398b06 0xde625c85d086d7 0xa6404a896b01d5)) (q (w 0xede1f5882e86f7 0x238a1e5c0b705dd 0x12e442643af875e 0x1ffc2cb86ff110a) (w 0xab43a043ed88c6 0x108610581ae855b 0x105223fc3d906f9 0x6f21dec353077a))) (q (q (w 0x60c04242038406 0x127e2cc83c48307 0x169a26dc34f0825 0xd4c18344fd84c6) (w 0x14be00a80848a4b 0x20822a5c2bd0369 0x2442a1455f816e 0xc6c218456f812e)) (q (w 0x113434c431f863e 0x15ce22686308ae3 0x140226ec2c309b9 0x98447c457d8646) (w 0x2040424589831a 0x7fc29c857e810b 0x50c0a486108aff 0x14a61c885288b23)))) (q (q (q (w 0x1a0a2ccc6f90a11 0xc0c1c745ad8906 0x174623b86408b97 0xf844aa86a10ce5) (w 0x38433a88d3072a 0x19e426a85348baf 0x14fc18046118a4e 0x111412d84830706)) (q (w 0x1d0c33a46158886 0x13843a285f48c73 0x114c33e43c7878e 0xf1e1e386388c8b) (w 0xb5231cc02901d5 0x75444142d583ea 0xbdc22046538866 0x35c006448d891a))) (q (q (w 0x4407240df81be 0x1d543e0401181d2 0x60c05e46598386 0x233c093810c817b) (w 0x34412d87db0d96 0x3442d3826b0432 0x9ac070866d11a6 0x49e10c8952821b)) (q (w 0xecc33b854f0559 0x50c2e684110fd2 0x169c15d870f0d42 0x19cc06481e9100e) (w 0x19e41f08219044e 0x49c08683ab0cde 0x64c365410d84d6 0x864064825b0b4e))))) (q (q (q (q (w 0xd62086c26b021a 0x254c33c82990286 0x3841cb88d30cde 0x96415d810d0caa) (w 0x18f413584d104d6 0x9ac12d81930e6e 0x1b3c44e4127811e 0x3c23b854f0e5a)) (q (w 0x43432a826b099e 0xe5c469866f0982 0x60e09380e110ca 0x19bc25983390c8d) (w 0xe541cb88d312aa 0x43432a80e109a2 0x64c093820d011e 0x9ac0c1863d0e6e))) (q (q (w 0x12cc2c1822e83d3 0xe5c469815b0cde 0x7a433884d11132 0x60c31e87370326) (w 0x43432a826b01c2 0x49c260820d011e 0x19e4135880a824f 0x49e06481270307)) (q (w 0x15402d87c70019 0x3dc30b85b500ce 0x18f202dc13b0292 0x202433840f78efe) (w 0x16c22d845703a6 0x169435d82dd0c22 0x1ab431e860d0c0e 0x49c12c82bb0efe)))) (q (q (q (w 0x38446983e109aa 0x21941ca89350c8e 0x165c33b829b0b6a 0x43432a883f0cde) (w 0x16e13584cf0306 0x2274306858b0ea5 0x13040078477092a 0xa6c267805b041a)) (q (w 0x19542cb86770306 0x234c41f866f021a 0x9ac49a864701c2 0x16e0648865072a) (w 0xf641f086e90cf1 0x43613583e10e7a 0x16c093c4510ce5 0x81c454800c80b7))) (q (q (w 0x33412c876d0442 0x32066c0c904d6 0x1c24468818391b6 0x7a6110821f04aa) (w 0x175c117c80b0cf1 0x9ac26384130b9a 0x219406682bb0192 0x7540a8807e84ab)) (q (w 0xd5430b80610362 0x43412a41d5869a 0x9ac02d864703aa 0x18f40608616821b) (w 0x32060c1430292 0x50c060863d11de 0x81c08640c18276 0x96c0c589470182)))))) (q (q (q (q (q (w 0x9ac06480cd03d2 0x21bc337805b0c8e 0x16c469886480b7 0x1124338405b81c2) (w 0xe6c45682b28183 0x19c402d83750812 0x236c1038920819b 0x33447d866e821b)) (q (w 0x124a066c1fb0c8e 0xeba0eac3090636 0x1b4c46341e9841e 0x156c2ac87130d6a) (w 0x1bca12ac09510b2 0x7ec324426b8536 0xce618c8576855b 0xd261a183491135))) (q (q (w 0x4da1aac3031191 0x121c2e543498692 0xd6628d851d0976 0xebe12285551205) (w 0x246a249c0dd10d5 0xf0c2a0836907ca 0x16bc04b80950122 0xcfe19f83008787)) (q (w 0x12ce1c980cb0e39 0x20ea28ec403071d 0x54c0384555841e 0xfa41c3407187ea) (w 0x12e4190857c870f 0x16048800487d3 0x20321fac3950515 0xbdc2d64577892a)))) (q (q (q (w 0xdee09e837a8afb 0x3d22d7c4650861 0xd3c11445b58536 0x1bd407445cb87be) (w 0x10ea074c0490302 0xebc25a857903c6 0x90c160824b0b26 0x6520c0c0b702fe)) (q (w 0x49403f424392ce 0x714302407980f2 0x83c135407f8396 0x45c097811e824b) (w 0xd5c299841e825f 0x10a407686828397 0x4f404a878281db 0xfcc1c6424b841e))) (q (q (w 0xe36295877c84d7 0x6521d7c3e10f79 0xe5413a443b8602 0x15e61ca88fe896b) (w 0x322c9c0dd10e1 0x36e3f380db01aa 0x3a2e6c35d061d 0x22c0ab45d78bbe)) (q (w 0x110c020833e8117 0x1e322efc4290d06 0x184622084430082 0x126026804906cd) (w 0x219a324c4d50b79 0x1c0a32dc3950196 0x125427f465f8d46 0xffc3b544ff8a02))))) (q (q (q (q (w 0x15403b43ff890e 0x88406b825a80ab 0x426084871a8cfb 0x1d220cec7e10339) (w 0x137c28d888b03ea 0x1a46161883c8d07 0x86010832505cd 0x7b2002c0970009)) (q (w 0x223a0f6c27f039e 0xcf423a46a38286 0x8043d981bb0612 0x18413984208377) (w 0xdc61b8873e867b 0x86411c82530a89 0x15240fa825e84a7 0x229422241f58322))) (q (q (w 0x10861b7800b0852 0x86413f824f0471 0x1aa4119893e88eb 0x12ec0048429075a) (w 0x110a044c08906de 0x21c04484750842 0x35c18040878852 0x1114221825f0682)) (q (w 0x21c26282890016 0x2262044c4290432 0x20c35480d7846a 0xa0c144808904a6) (w 0x10a404384c502ae 0xa7c31e40878432 0x76444c823c8113 0x6f4129c1730866)))) (q (q (q (w 0x21c10c84290322 0x6f411a88788843 0x86404181f504b6 0x20e2148421010e) (w 0x5cc21981d90479 0x6f406981f483b3 0x10a4043808303b2 0x226431440838432)) (q (w 0xdcc32b408782ea 0x119c186823d037a 0x5d421983011132 0xf42ff41d9800e) (w 0x21c4a4800d088a 0x108604182190852 0x25e427f893b0861 0xfc0fa875108c6))) (q (q (w 0x8640c984450886 0x20c00684290fba 0x1b3444e88d688eb 0x19d413084c90bd2) (w 0x116434e44ff8cda 0x108413084ff0ca2 0x124418084448843 0x8f43a881910a92)) (q (w 0x11d400381751132 0x108433b82190852 0x64c0ec800c8843 0x10a422184410a92) (w 0x12040ecc0830432 0x864214825288eb 0x125424b841e84a7 0xe8c18582e70862)))))))) (q (q (q (q (q (q (q (w 0xa242628373074e 0x98c12f839d0842 0x111429f803f04ca 0x20c10c84290326) (w 0x20c00681d908ee 0x13fe1298475037a 0xc3c1d383a3083d 0x120c24a8497098a)) (q (w 0x8f4210839d0506 0x10cc44c826505ca 0x29c0ba8087086a 0x10a40de847509fe) (w 0x94c0ec84770432 0x7d44848444810f 0x10a404381910922 0x2472043c1d90432))) (q (q (w 0x120c18740a785fa 0x320ecc00d05ca 0x1cac0ec843502ea 0x11040c88253037a) (w 0x29c0418219088a 0x25da0c8c429010e 0x10d4172830f0e56 0x864129800d02ea)) (q (w 0xbdc21480a70106 0x1dca041c0870322 0xc94406408786da 0xe7c2d841918652) (w 0x142c28481e3066e 0x1b342f985a505b6 0x135429a83190bd2 0x17ac35d829b0cba)))) (q (q (q (w 0x7d610f85d283b3 0x13d40f083150e05 0x70c3aa82e105ba 0xc2418584068387) (w 0x2034460889284a7 0x6243e1430988c6 0x226441682b70886 0xade136842902da)) (q (w 0x104a0acc1591055 0xc4e189841106be 0x91e122892b048d 0x25f218ac2f70965) (w 0x4d2192c153072e 0xfec32d4105820a 0x42611181088653 0x1e62094c1550251))) (q (q (w 0xdb41c341558a46 0xd26202834886bf 0x7521c3c14d0749 0xbac2e541d58646) (w 0x13e0fe804e85d7 0x1a5a059c0b301d1 0x13941db40e9889a 0x7ac22143238a56)) (q (w 0x24f21cec4b90f22 0xe96214862102da 0x10cc00e84990361 0x18840b683a5056e) (w 0x189a15bc26d0852 0xe7c27943a7836e 0xbec2d643b789ae 0xbee21485af061e))))) (q (q (q (q (w 0x4f416184a91081 0x3fc01b826a87f7 0x12cc1c981530b0a 0xd8c3f6426b8196) (w 0xcc419787f0880f 0x108648f81bc8663 0x108223ac29b0c09 0x3fa210c4c1043e)) (q (w 0x11dc42040ff8196 0x169448b44918886 0x63430a44a98f6a 0x149c24085d68967) (w 0x13941fe851a89e7 0x142e10c825a89ff 0x20e229fc3e10b75 0x91214ac295042a))) (q (q (w 0x91635b86b50ef6 0x218a101c2090405 0x229c4aa45458586 0xf6c1b486ea8a93) (w 0xf6e033847286d3 0x3e20edc02103b5 0x5243fe40a38146 0x70e0e1841481f3)) (q (w 0x1b62239c2c10a71 0x13542c3453987c2 0x161e21488048b0b 0x53409a81130fe5) (w 0x14c4390411380da 0x85c1608914826b 0x15ac2b485530136 0x2f20b1c01502c6)))) (q (q (q (w 0x52416e40bd8062 0x154e0a38604842f 0x1d6a2b4c26f09cd 0x732254c58b0952) (w 0x120407641cd8932 0x126634987e081db 0xd422b5c7b50e5d 0x9721a8c3070f5e)) (q (w 0x8c22e5c0350066 0x72615088350392 0xfb2118c3bf0c79 0x184425643ed8612) (w 0x1846013894c8baf 0x8aa30ac41d0bad 0x18242c585bf06d6 0x12ca115c89d0c1a))) (q (q (w 0x10a43c582690842 0x64c073881086d7 0x8842da878f0576 0x56c0418655041a) (w 0xaec2cc890a81cf 0x260400680d304b2 0x9c33c84d501ce 0x125426584310866)) (q (w 0x10a400788ab08ee 0x39e0418655028e 0x7342198643095d 0x10a4007808306d6) (w 0xdc61b8830e8327 0x6f4187872b0735 0x10240c9846708ca 0x10a400784830f16)))))) (q (q (q (q (q (w 0x19b20c9c0e701c2 0x14d42fc86cd113a 0xc3c0de84d50e56 0x16bc22d84670cf2) (w 0x22ac23b8193101a 0x10a400784830f16 0x18fa0c9c0830caa 0x8ac2c28075029a)) (q (w 0xd9405385d90076 0x1e3c0ad86790636 0x10c421984af0ca6 0x6f4277846705d2) (w 0x834110821f049a 0x102407384cf0326 0x120c3c588ab08ee 0x3c1b581cd0536))) (q (q (w 0xee04186550852 0x19dc01d805b0c55 0x104c196835a8077 0xeec35d86ed09e2) (w 0xebc303860b076a 0x135444e83e10456 0xe241d484ea80eb 0x1e3c110836f103a)) (q (w 0x1d433680a701be 0x6fc31581470cf2 0x220c0ad80270372 0x133424a84310866) (w 0xa6c01d88ad10ca 0x195421688ab0cee 0x10a400784770106 0x8b404885c2804f)))) (q (q (q (w 0x14b446a83ec8077 0x9e330802700eb 0x1ca206fc36b1159 0xb9418740e787fa) (w 0xc3c1a185ac8327 0xeb20e6c3c9020a 0x3c41eb820d89d2 0x10a420d8417039a)) (q (w 0x53c09741cd8106 0x191c029837a8457 0x734115863d0c56 0x19bc1cb83911242) (w 0x56c00f8023037a 0x215c0eb85af08ce 0x1e2c0418655101a 0x25d200fc0750852))) (q (q (w 0x177a011c4330c22 0xe4420c841d092e 0x93c10640538a66 0x3c41a28445061e) (w 0x4bc21185df067e 0x4be00380830852 0x1e4a078c14f01e1 0x64c24184ad03ee)) (q (w 0x20c32a84d309d2 0xc3447b84ee839b 0x20741478373049e 0x4bc09d80f1039a) (w 0x116c01084e700ea 0x1c004821f11d6 0x22c029846505ce 0x14cc0118467037a))))) (q (q (q (q (w 0x10a41c8878b0106 0x13a41d1881c80a7 0x1d9c141811481e3 0x106c078837307ae) (w 0x87c004808b00a6 0x11940de88eb05ce 0x14cc010802308ce 0x10a43c580830722)) (q (w 0x19dc00f866f00ea 0x210c337400980ea 0x9c3308009003f 0x1522004c66101be) (w 0x97426085b90706 0x22b40c6826904ae 0x73c0e981a88047 0x14e26a86da804f))) (q (q (w 0x1a8a03ac22704e9 0x43449640df9006 0x19b2011c9550046 0xe5c42140cd819a) (w 0x211400480cc81e3 0x18ea066c6610cde 0x69c21e410d8d46 0x22c4330412f888e)) (q (w 0xad20d3c009056a 0x115c31240098012 0x29c24e8182839b 0x19f40d380cd001e) (w 0x164c260866104d2 0x6341348022819b 0x9a40c680cd0cc2 0x18f2004c0090cc2)))) (q (q (q (w 0x1be435640239246 0x1afc42940cd9216 0x1f0c21884330116 0x20142428495037a) (w 0x83c3bc41838852 0x73e17381d6834f 0x24e20e9c52d07d9 0x83647081d78312)) (q (w 0x83c2af80950345 0x8ae15e82948347 0xb2c18787090879 0x1efc27983fd080a) (w 0x15d2126c5270902 0x1242127c10109b2 0x1cc42fc817b0d9a 0x18aa147c4d50cba))) (q (q (w 0x15e4336429584e6 0x85c30b42cb8c56 0x5ec306833d0b4a 0x14cc337874b070a) (w 0x2416582c30536 0x8bc14a84cf0c56 0x12140dd4217852a 0x1c3c31e823f036e)) (q (w 0x19e426a83e10d46 0xdd42768295049a 0xeac33786d711a6 0xadc10b86550c56) (w 0x85c32a84ed0c56 0xa3a0ddc2950aba 0x10642ef42178766 0x10a400482410bae))))))) (q (q (q (q (q (q (w 0x732126c4cd099e 0xb0c33c41cd8376 0x13ba147c84b0012 0x118201cc8f50072) (w 0x17740d981f902ba 0xc6419b859b0b62 0x13c41958509073e 0x12a4300860d0cba)) (q (w 0x57614d820f09aa 0xb5c2d883a10ae9 0x3c433741b3866e 0x54402a41f98c56) (w 0x546161815c80ab 0x73a14ac2e710ad 0x73e21481bb02e6 0x9c426782e70aed))) (q (q (w 0x6ec14a81cf02ee 0x4e20e7c1f91026 0x20ca14ac48f0fa2 0xa24141813301e6) (w 0x6f410d808b103a 0xdcc14a8253090a 0x5dc138828b099e 0x204c21484090376)) (q (w 0xe2079c30b03f2 0x207427585150a26 0x6e40b9822506e6 0x204c004824101e6) (w 0xc2c063800b03f2 0xe415c88568073 0x24120895f039e 0x10a431584ed0376)))) (q (q (q (w 0x204c4bf81f91026 0x6ec00482410852 0x19e201cc67103f2 0x2421c88ab02a2) (w 0x3ce2798678818f 0x5de00482bb0586 0x6ec15941cf83f2 0x57432340398072)) (q (w 0xe41fa81cc84a7 0x45c2608216839b 0x34096809d0e36 0x1a43f3805500f6) (w 0x32c18780a306c2 0x18dc3f183950652 0x5740bd86250c26 0x83c01c84390e96))) (q (q (w 0xb740a4813b10c6 0xa6c0fc82db03ee 0x6ec0e781cd0caa 0x12d4405407b8012) (w 0x6ec00482410e0e 0x79c0d9409d8072 0x1ab428489270622 0xca43668713061e)) (q (w 0x18942ce859f0fc6 0x1d2c0ae807b02f6 0xa6c04e867909aa 0x10e40e68655041e) (w 0xe40fc80090376 0x94c32a407b839e 0x240dd843907ea 0x27631581cf0072))))) (q (q (q (q (w 0x3b438383950c5d 0xe403d809d0cf2 0x1ee45786708073 0x10a401c89850c69) (w 0x2412084cf04ea 0x138c4ad409d8376 0x7e4409809d09c2 0x90426782750fba)) (q (w 0xe431a81bb0012 0x8cc090409d8852 0x2742378761101a 0x2412084cf04ea) (w 0x10a401c86350376 0xe431786350a5a 0x120c4098670813b 0x1d0c33b40a383f2))) (q (q (w 0x45e04e8039072a 0x169402a86910c2d 0x1e94406860d0636 0x19dc336864708de) (w 0x1ec33c82c30072 0x7e44098477013a 0x28c0dd84290876 0xc3c0c880090482)) (q (w 0x15633880a3022e 0x19dc17384631019 0x6ec120843b000e 0xc2c18680090072) (w 0xe6338842900aa 0x125421988b51019 0x204c01c8395099a 0x15418586710852)))) (q (q (q (w 0x1a0a01cc1f9013a 0x115c01c40558a42 0xfea01cc1bb0c8e 0x1ee26a863f053e) (w 0x215a04ec2fd088d 0xad2051c1750326 0x36a08bc6550dae 0x204c24a880902ea)) (q (w 0x1862090c3d9099a 0x740568123009e 0x219c25084a30042 0x5d4051843310ae) (w 0xf642be842901b6 0x210c09082c30c96 0x19e400486d70072 0x1e2027c4cd0a4e))) (q (q (w 0x474006850f0bb2 0x2b40d040798212 0x1bb420880790fce 0x182c0fe87b50ac6) (w 0x51c28686410c1a 0xb9c19080210586 0x8d411981bd0c8e 0x1254406880902ea)) (q (w 0x11dc24e84850936 0x1d0c027801f1026 0x19e436b803909a2 0x10a400484cd0a4e) (w 0x8d40c1401f8b0e 0x11dc24a807b1012 0xe4268853f1026 0x133429386790012)))))) (q (q (q (q (q (w 0x195408b801f0cee 0x7e421866f0e86 0x16fc12489610539 0x210430686090f6a) (w 0x2401c80b70586 0x842b5860c8043 0xe405b82c31082 0x81408c40218012)) (q (w 0x8403d404f829e 0x12140de808b009e 0x161c00484770906 0x35c455867909aa) (w 0xe4070839b09ce 0x8632a8429003e 0x2412086150499 0x215a027c5330852))) (q (q (w 0x1c1198433113e 0x19dc027895f0042 0x139c299826f07da 0x10a432a80090482) (w 0x7c01c80e10736 0x7c1c8866e800f 0x228c35c4007800e 0x111c220817b097e)) (q (w 0x7ec2b486468043 0x1e32a80070cde 0x141a027c0e10f0d 0x5343ec80eb0e9e) (w 0x1afc1ec813b011e 0x55c1c784d31172 0xbec3e18477098a 0x86c395857d061e)))) (q (q (q (w 0x121432a8587037a 0xe6c17e82431026 0x102400f803901c2 0x10a40048241000e) (w 0x1e425d87d680f3 0x161c0de821b0f86 0x1c40984850caa 0x340ab808c80f3)) (q (w 0x1e40ca837f0706 0x6f410d872b0146 0x161c21480090482 0x3841cd857d0caa) (w 0x1214204801f0072 0x3cc15a80071026 0x1c7c0064079800e 0x220449980370736))) (q (q (w 0x7c07081890f66 0xe432a826f0812 0x27201bc00700f2 0x1eaa03dc00d031e) (w 0x3ac3f5855907b2 0xbf40d780450066 0x1274019c00d031e 0x2841cd807b08ee)) (q (w 0xdc11f808f0152 0x1c64204801f01c2 0xe40a3865504de 0x13cc33c80090586) (w 0xe6a01bc00700f2 0x38405480a100f6 0x102400f86550072 0x1c7c03d4045800e))))) (q (q (q (w 0x1142f6816b0736 0x7c01c80e1001e 0x195413780070812 0x284019839a801f) (w 0x127411f808f0152 0x19e40078477090a 0x102400f80e10a4e 0x1c6413780370576)) (q (w 0xe400381470caa 0x13c20182ac801f 0xe40078409003e 0x1c3df850501da) (w 0xe40a380068067 0x13e35f85ae808b 0x3aa03cc36d0735 0x22e4047814d0fb2))) (q (q (w 0x1e418785af009e 0x7c0708429103a 0x11401c80070812 0x9fc32a821b001e) (w 0xad401b82870512 0xb54420860d0ac6 0x2412084770906 0x19e426a8037001e)) (w 0x338066 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,76473081297118850762317849),(2,1769943792292634630),(3,136904700592180),(4,16711999542),(7,1121523312150945844),(8,1261025489527685125),(11,7674638256168252850309),(12,846777897163235461),(15,136904701575220),(16,39549218660930055265459226836335796232),(17,99515802632220),(19,851281496253997222),(21,113949781466451338357882935),(22,175934678728736),(24,103374594981762691779411975),(25,9187555036022428377140),(27,1121523313560231988),(28,16711999512),(29,6247229764068414440926157362896902),(33,59848580340445931772117127),(34,136904700231713),(35,15385147558008749203476),(36,218254735982601),(37,130857387319462),(40,1139537711398584407),(41,4686036004053436563488),(42,1148557009912316124),(43,779215654804922503),(45,16711606425),(56,1013423726082072711),(57,571993285661066193087746924678),(58,833265997897203765),(59,7674566190327542120583),(63,66527768715296),(65,127008962437301),(66,1033125767164584837124),(67,1139534965237276850),(68,10470006845),(82,6789217066326187810969),(83,1040455773166428295),(85,85772108734599),(88,1842020078028251140),(89,3800277004653611393031),(94,56830784599541309136064328824661385220),(96,1867879),(99,9187519004474482270249),(102,38388006895683748747452441),(111,309514329740872988336284999702),(115,9408825870374608806038),(116,138553901154425),(118,1148554809681158270),(119,14966907031),(120,16711950489),(122,2287666510258040504352),(123,702630269534609470),(124,193520556818449),(126,7969880750134456926341),(127,7969961814928219381896),(130,8191210155471317213326),(131,68007870329103000978653317),(133,4611965271844411719712),(134,55011880739633654970171446),(136,9372085527155850346583),(137,67103057689934427164221585),(146,563016477566214180),(147,1884201),(148,1013423728363749521),(151,77380034145959580081266857),(152,1387176309222187044),(154,9335065933273479381197),(156,9482775003198496850098),(168,4686036000754431860777),(170,140204712624301),(172,9408852909568585605265),(176,93091014622874453569339398),(177,51509613293044046431234430108971499541),(179,8523256050199297187976),(184,8301953676907440742550),(187,136904700600383),(188,1026918033095172228),(190,4685936918815998140457),(192,255044967753962742426009722905),(206,119696643221686663910785053),(207,423386195876323335),(209,26296350433634148407287833),(211,1387177408398270484),(218,216057927548972),(225,63145470000283397004509128841547448352),(227,299612320325443395514253123604),(228,114859316629765052390809620),(229,9187491980684071469263),(232,140753461969069),(233,1139547610426417320),(234,9371981930071911170222),(235,127008761045161),(236,13909417057456000319541),(237,8707750515283405938852),(242,30829932870091758138081284),(244,26296424243129542303227924),(246,12819341489),(247,828762948898250902),(248,113260906021007),(249,139653412798505),(250,860288146155643045),(253,1867817),(257,12483698833),(258,123709890871453),(262,77380587548290037033853097),(276,29319919505397767626555414),(277,562982392705581078),(279,16711614590),(280,85770296369245),(290,15237402456538739040278),(291,767611684168060962188527058950),(293,2287666511357753401369),(295,68627115231416724649671504049622712338),(296,115465033918153988346667033),(298,3800421121490753363990),(309,1013428127484280985),(316,1540300897656692758),(317,15032655897),(318,126035017979635242799349786),(320,140203706269883),(322,1540298698834763846),(326,136903627317300),(327,140754200354879),(340,139100905914525),(343,1139547608681193629),(344,4685909891718528278550),(346,1867944),(359,140200551833772),(361,1148555359436914863),(373,436896997912608790),(375,18135916674775919785852948),(378,31133160660864922755940356),(380,8191327264457945718919),(387,224306412503116),(388,139103724937437),(393,871547570167862391244243435552),(394,1040455223410811033),(395,1376377),(399,125909249695949),(401,140203236532443),(402,1121520014555553928),(403,9445881522749269713084),(408,1720444885033164879),(409,232759023736076107084845989908),(410,68629144009654251201440942259461283910),(412,4021822604766240948252),(413,8449437548707872874653),(419,15385147558008279416877),(420,9408807865323961450646),(421,127008023109777),(424,8276203673190046753957665977925649),(426,77077507489113046001041542),(428,633902377621617324592161013894),(429,4021840617514677665836),(431,1013430327178879111),(435,218254266122244),(436,3579082731498989207584),(440,8338856175002692501651),(443,1540300897388216399),(444,1153060608197550268),(451,8191178622027387027601),(453,972895731106570390),(454,1148544913673683120),(462,9408970011955728621740),(466,1040457420152053892),(467,138551150108828),(471,38388006895682650913603616),(472,139102919516317),(475,1711436584253612092),(478,1585320400316006429),(481,67299104185161602566683815973759426581),(483,139103322202328),(485,26296350433634148407255060),(486,139103322218702),(488,139103322218524),(489,139103053660317),(493,7674624745370176069774),(500,1139535514053419196),(511,140204712845519),(515,8301823051074750234764),(530,9445746394417134690464),(542,140753461944496),(543,8523404687681248616600),(554,1026913084218744856),(569,1751934893556162604),(570,563016477431955488),(573,945824577910272770929064509484),(575,1540353673946251286),(582,1148544913740849359),(585,1148536114761842854),(588,314466089934835922396606816260),(591,4575211414528572620828),(597,9445804952206936891567),(606,1130507972356915350),(621,1585320401457242144),(622,124830113842996195069714457),(631,127008962560166),(638,824258247879999636),(639,140754602909886),(641,1153060607593136285),(645,828762948898177174),(648,1013430327178879174),(654,1148536116573946006),(658,1837521980321570894),(660,140204444491991),(663,1365185175439622160390),(666,1711436586065690677),(667,1121519466880368792),(668,4686036011202611175479),(669,10330415389651463372805),(670,11807303344999421444116),(672,222652312633348),(673,224851335888900),(674,11806488217657130016797),(675,136903627563161),(677,1769949291864244268),(678,1396146124611698710),(679,17249017980),(681,544988885252702233),(682,4611965271844411670550),(683,153387912511564),(686,16711614588),(688,3514649),(689,3547417),(690,3219739),(695,1842001386330562566),(696,139653412798585),(697,126454038732824),(701,222105577119788),(702,127008962699471),(703,2140043014223769698320),(707,127008962420909),(708,1040435979809628329),(709,3547445),(710,3121529),(712,85771571437601),(715,16980582584),(722,3547457),(723,828762948898046100),(724,3252549),(725,3449161),(728,4095636601008770613294),(729,217709342736460),(730,4611965270744698748960),(731,762589200042650530362150666244),(733,4686035996358532849689),(734,563017031751532604),(736,3514711),(737,6247229764068414440926157362839558),(738,8781690611767021191318),(739,103911969505312),(741,855785096552194183),(742,123709689569486),(743,1391665617346101280),(744,8818115676067049373728),(745,105015844151461),(746,824258248953725061),(749,4021840609816753848364),(752,139653278580857),(753,1441221708136013856),(754,1022420481855627428),(755,125356540370998),(758,1022418282630906004),(759,3449113),(762,1867897),(763,9445746397716005191887),(765,6789226075723526119559),(766,138553766936697),(767,8523224525002509566087),(769,140204712976565),(770,66524480405536),(785,6678405983748827086872),(788,8449437547608159715461),(796,10330320810210863775751),(800,4685968442362444513312),(802,125358687854678),(804,572025880273715260),(806,15436415097),(807,828761849185280148),(812,119697677108564913964826656),(814,1711437685778513980),(815,56826586148181901351099326660969087020),(818,1153061709319880919),(830,968375087236694163),(832,6494006103054195196039),(834,125359358943328),(839,15436906617),(841,1787959290313760772),(848,15237582618667923464254),(849,563017030140936221),(851,828761848849604741),(852,855785096552554646),(853,1153061707239112876),(856,28412966809682178847457300),(858,3383639),(859,3383607),(861,3416445),(862,37782916796576829731733536),(865,15101321420),(867,1396149973036736534),(868,1148557009912430812),(869,99516071190662),(870,3383679),(872,6936791011218812985484),(874,15905816676),(877,4612235516959716245536),(878,29319919527919614859411478),(879,3137889),(880,1724931989905735712),(881,17114325164),(882,140204713124056),(883,1153061707843354796),(885,29319919527919614859722784),(886,3514721),(887,194067963543584),(893,140754602934444),(895,1153060608197492924),(897,3320765255823988736044),(898,846777897163399315),(899,17114800344),(901,1153060607526084765),(902,86321931657268),(903,84122639171612),(904,1720444883154198590),(905,3416373),(907,1148517422460141725),(908,140754199945385),(911,118209647976595),(913,38388006895683750760792096),(917,1017933926738911410),(918,14020097521897922011165),(921,136901614051380),(922,136901613223960),(924,4685743240939793858592),(925,4686035995257343541280),(929,16980582616),(932,1153061709319880926),(934,2324537475457372700676),(936,139100905971886),(939,37783433305411993916112928),(940,37783433305410893599178784),(941,1387141674270367780),(942,828762948898160788),(945,1396149973036736550),(946,2287666498711490560008),(948,14094753694022032130095),(951,1396185707164639270),(954,544953148775759880),(955,3579091739246321958944),(959,563017030140674077),(961,2287666510258040471572),(962,9445804942310728138925),(964,115465402853049207104331808),(970,140203236311206),(971,968378385771675814),(973,932341890627543180),(974,1148548762098712766),(975,1031427681043259561),(976,2287666498711490576404),(980,7010591510958058078358),(982,9335115471767049961629),(983,1783478785128718412),(986,3547447),(988,1040455771220181161),(989,8449437547608159789189),(991,1148554809681100897),(992,217707194990636),(993,103915996954781),(994,141303955308668),(996,139103590695076),(997,2531609),(998,9445881514501657575622),(999,13909236883231651323929),(1001,1121499673590669476),(1004,92368640614409),(1005,1121500773102297238),(1007,1824027674583752780),(1008,1783495277937418316),(1009,127008023109798),(1010,14967038078),(1013,8523395679381877997718),(1015,4685743240939995267094),(1017,936844940499099788),(1018,17114833071),(1020,51509674068472335329081600336944316420),(1021,77380661416337175029203116),(1023,1153060609606852828),(1024,1035946675980648595),(1028,129757876101284),(1029,17114800312),(1031,6457112614906776092808),(1033,1121527164602982497),(1034,846779399948766841137961050116),(1035,4612122917624860639254),(1036,1441185969645789209),(1037,544969643463712790),(1039,1387141674270367764),(1043,140754602934447),(1047,1153061709118496990),(1048,140754602811582),(1052,2287666511357552099350),(1056,1720444884832075831),(1058,16711950551),(1059,1396185707164639254),(1060,1153061709051388094),(1064,1040457422433755271),(1066,544968543482126353),(1069,11437553330685045284889),(1071,38387453493361538668937248),(1072,7563957791726800871560),(1078,126457663250599),(1082,1157556511243518116),(1083,140203236565158),(1085,127008962355364),(1086,1441220604396478496),(1087,77380587570814084632092829),(1091,13909236889828251287559),(1096,544953148775776276),(1097,139103724937380),(1098,140204712976574),(1099,1400689311288770615),(1100,125909249327253),(1104,193520556802065),(1109,140204444541154),(1114,13691822245),(1115,139103322087600),(1117,11363649242107861958661),(1126,9445746397714998100125),(1129,136903760986136),(1132,999917878961954963),(1135,85765463941141),(1137,11437373172956055117849),(1139,7932928714643804045465),(1141,13691822229),(1142,846844681832268992830538719254),(1145,7896134314484615553175),(1150,224854221955118),(1155,14093884496543895789647),(1157,11806479210458009477145),(1158,222109872152620),(1160,1585320401323008032),(1161,1585335794821341216),(1164,13691822217),(1167,125909249401001),(1168,12819292332),(1170,17114587340),(1172,1040432131384615062),(1174,12282159236),(1175,11363685274753373192237),(1179,6382978816356022435886),(1180,127008761045158),(1184,1040432130780610710),(1185,86322065752196),(1189,1035927981732978822),(1196,13691822215),(1201,1950091627557322772),(1204,1026943871618064480),(1206,1062975419832369284),(1208,139104932896956),(1209,1153051260939264175),(1213,136354877866025),(1217,126456051449897),(1221,1035951070872805472)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2634834,get4 s2634834 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2634834 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x3c01988130569 0x82019c677000e 0x120c1a584010fb2 0x1c2c1cd830f087e) (w 0x384019852d055e 0x1c204801f0caa 0x11400480390576 0xb72007c037001e)) (q (w 0x210430685a50112 0x19dc161814709aa 0x7c0768678803f 0x11dc01c800f0012) (w 0x7ec0e980071026 0x13543bf401f8c8e 0x19e42a7863d0586 0x1c00780091016))) (q (q (w 0x7c32a871904de 0x3e14c824a800f 0x38411380010cd9 0x9d2000c0070072) (w 0x165c2968503041a 0xe407080090482 0x185a00fc007044e 0xecc1e988a10696)) (q (w 0x3c148863d003e 0x19bc0a3820f0e72 0x165437682c30722 0x2400080390ede) (w 0xec4187401f800e 0xf4c43f802188d2 0x9d4161800f0c7a 0xe407080090482)))) (q (q (q (w 0x14b42cb8007044e 0x400f817b0fc6 0x14ec3e588ba801f 0x1f943df401f809a) (w 0x19bc00780338cf2 0x7a000c0010722 0x43a1400f812e 0x1ee411183708003)) (q (w 0xde09c8678803f 0x11626a8897108d 0x19da027c16f10e9 0x88c01b40018002) (w 0x5a407a81bd0586 0xdbc24a843302b6 0x24003820f001a 0xde21481d710a2))) (q (q (w 0x1e621484cd009e 0x22ac14780530cf1 0x5bc219845b009e 0x10a4003829b028e) (w 0x7a027c0391026 0x10a42be891f08ca 0x19e200fc851001a 0x13bc16183810ff6)) (q (w 0x56c0b481a501ea 0xdc267801f0866 0x241078079009e 0x1c14d8039028e) (w 0x7e40984290002 0x10a400f80c70c8d 0xca00fc001000e 0x16d421786db09aa))))) (q (q (q (q (w 0xe40a38009041e 0x19c40bb80070536 0x19ba00fc001003e 0x7e336801f108a) (w 0xce150892f09e1 0x16c429a83190cb9 0xf941f381e30d76 0x216c2dd80450b1e)) (q (w 0x135405b829b0fde 0xe400480070872 0x600f80010cf2 0x1204405812f1249) (w 0x16542e0837d05d2 0x1c42482bb11c6 0x22ac25c882f07b2 0x7c00480b70a4e))) (q (q (w 0x202c13a80010072 0x1c11380e10482 0x601c80010012 0x1552003c26f0ca9) (w 0xb0c3c140098586 0xaf4239401f841e 0xe61018016806f 0x16ca027c7b50ec5)) (q (w 0x221c1b385c308ba 0x12c426b80930132 0xd1c2de881f09ea 0x17cc2c5820f0546) (w 0xa12029c5eb0d76 0xa8c02985bd065a 0x18a03cc5e90d6a 0x72a00bc07d002e)))) (q (q (q (w 0xd7409a406387de 0x1224255851880f7 0x22e20186fa80fb 0x136a046c3b506d1) (w 0x78432f409387be 0x242c17084b70422 0x168c116853d076a 0x158438980470d6a)) (q (w 0x51c14d855b0ab2 0x2763ed86548133 0x156c04c83bb008d 0x28e10e8654808f) (w 0x2660a3809901d5 0x31e26b83b50ead 0x14f206bc5271061 0x4c206dc13d012a))) (q (q (w 0x1fc17085350382 0x1134339407f852e 0x3ce155865481db 0x89207ac1650ca9) (w 0x8dc32a4109844e 0x47611d8654822f 0x1952090c6a70ca9 0x8e432a41238d52)) (q (w 0x4be1328654825b 0x1952098c23d0ca9 0x2a432a41358da2 0x28605086548153) (w 0x195204fc09f0ca9 0x98432a413984da 0x55e1318654829b 0x19520aec2190ca9)))))) (q (q (q (q (q (w 0xa9432a41658436 0x5d6153865482d7 0x19520b6c16d0ca9 0x89c13b417382e6) (w 0x60e3e9865482ef 0x19520c7c5a70ca9 0x6432a41918f86 0x64e32786548033)) (q (w 0x19520cac7510ca9 0x18a432a41a183de 0x6ce2f28654834b 0x19520ddc5ed0ca9) (w 0xcec32a41cb8e3e 0x73e3dd8654839b 0x19520e9c6cb0ca9 0x188c32a41d78eba))) (q (q (w 0x7be494865483cf 0x19520fcc7170ca9 0x1e7c32a41fb8e0a 0x296052865483fb) (w 0x442101c6030ca9 0x162432a4111844e 0x1461138050841b 0x1952108c3a50ca9)) (q (w 0x142c32a40838106 0x8662ea8654842f 0x195210dc4fd0ca9 0x161c32a40238046) (w 0x88e0008672843b 0xc6c21b42258cea 0xc3a113c465095e 0x14c2644233887a)))) (q (q (q (w 0x1e42074053877e 0x17c4376805307be 0x4c2029c3bf0992 0x10d203cc16502d6) (w 0xf240ac42358376 0x12c4351415987d6 0x18f40448818846f 0x8ee0a788cc8473)) (q (w 0x17a422684dd0ce5 0x6211ec66d0992 0x24840b3800d004e 0x7bc10680d301b2) (w 0x145a013c18d029a 0x13220b3c4e507f2 0xb0c2fa821103b2 0x8743dc41ef8ce6))) (q (q (w 0x7bc0b680a900f2 0x10a42f985a50472 0xb0c26481d90ce6 0x7be22683170bea) (w 0x1c0a00bc363002d 0x5cc21b420d8f12 0x25cc0ca417388ce 0xa8c0d1421189ee)) (q (w 0x178c106413f827e 0x18141dd83b5038a 0x197429a81470ed2 0x17cc2d284d50536) (w 0x17c437685e90d9a 0x2a408f41a38992 0x7043ad411f80ca 0x14441af83028383))))) (q (q (q (q (w 0x836000830d0722 0xbe3b1802f0d8d 0x1fd404582a902a9 0x8e6228822482ab) (w 0x1ac211fc4490449 0x8fc3384243816e 0x15b4160854a847f 0xc04082470d8e)) (q (w 0x17d411f4003841e 0x20c01384548103 0x11e41f38334804f 0x8fe36686b50662) (w 0x191a013c0270ae5 0xb0c0ec41fd83fa 0x19da125c4c9048f 0x1a4c0ce424d8462))) (q (q (w 0x3ac07283bd009a 0x1b92075c5610dda 0x16940e1419d8736 0x1bb42f586bb0be6) (w 0x6c432341c38be2 0x94e260812c8363 0x4720b6c16d0c8d 0x191a051c09f0146)) (q (w 0x314400405980b2 0x191a062c3950002 0xba43ca41ad835a 0x5ec476426182f6) (w 0x2dc220844305d2 0x1f3c130824884c7 0x2dc131879d0576 0x1ad42f987b50902)))) (q (q (q (w 0x1ac4a142498bd2 0x16da099c1370266 0x162c16e80db03c2 0x18142f980290b4a) (w 0xa6426487751122 0x540424029812a 0x17ea017c81b005e 0x2160ab80c902ba)) (q (w 0x1ac021864d0ce9 0xc9431e81410c2e 0x17fc13582ff010a 0x3240ab815d00e2) (w 0x10c0e9821a8087 0x1c3410d40438192 0x10e33780430192 0x10c0c781430e1d))) (q (q (w 0x1da021c1570192 0x4d400680d90bf6 0x57409080f300ce 0x64083811480e3) (w 0x1fcc0c8401980ca 0x8c00680650032 0x248409180d901a6 0x1da038c10f00e2)) (q (w 0xd8c0384085806a 0x9c0a2813b0c2e 0x51c30c40718086 0x52431640db8c1e) (w 0x9ec0134107828a 0x1a02013c04300e2 0x19c00681830ba6 0xb1c05480a10322))))))) (q (q (q (q (q (q (w 0x63c12d81a11242 0x1c60ae8689013a 0x15c34081790305 0x79c0c881cd00ce) (w 0x96c0d089210152 0x51c319809d031e 0x43c09d815d00e2 0x10c08380db004e)) (q (w 0x6c407825680af 0x47403289210322 0x24b40548193025a 0x57408380db00ae) (w 0x5a00dc0430276 0x1b406c818503d6 0x5e0ae82cd04ae 0x64449680a90031))) (q (q (w 0x6c021813b002e 0x18bc2258646802f 0x79c00681a50432 0x431880d901a6) (w 0x43c021815d0c66 0x112430d4019804e 0x187405481a500af 0x3640698001001a)) (q (w 0x5c00c81450c3e 0x15a00bc02702ba 0x27430e8921039a 0x9c0a2861f0002) (w 0x112c3174019802e 0x62c4908647039a 0x63c318825b03ce 0x643198001013a)))) (q (q (q (w 0x9c087804302ba 0x1a403b4019802e 0x24841c385cb0d86 0x9e1b1806b07b6) (w 0x64409081fb0019 0x9c09182cd1242 0x4ec00d80170032 0x6609e863c802f)) (q (w 0x6400dc0430c55 0xc5a00bc0170033 0x47a013c017029a 0x10e099838701e6) (w 0x64408f80850019 0x10c36180690fe6 0x57412f8129040a 0x81408d404386c6))) (q (q (w 0x8241ed879b0256 0xb34490819100ce 0x24b4021405786c6 0x1b0a021c057023e) (w 0x44c036840700d2 0xe2032c3630322 0x4a4037892d020a 0xd8c1e782050d86)) (q (w 0x40c05081188073 0x15c03280390086 0x4bc09d80270c3e 0x6c0a28019002e) (w 0x25a4041898a8033 0x6c0a380190d12 0x5e00b812f029a 0x31a00cc4df064d))))) (q (q (q (q (w 0x32c28e401b876e 0xe626a8768804f 0x8fa021c4f90421 0x7141ad405785e6) (w 0x19e139864680cb 0x191a034c2070c8d 0x9a4323406b81ea 0x1be105864680db)) (q (w 0x191a038c2010c8d 0x17c323406180c2 0x17602e864680bf 0x191a03bc2670c8d) (w 0x6143234085829a 0x31e0c386468143 0x191a06dc1890c8d 0x5a432340f3831a))) (q (q (w 0x40e0b7864681eb 0x191a082c18b0c8d 0x1c32341078272 0x44e0d48646800f) (w 0x191a08ac1af0c8d 0x66c0cb41198356 0x1d60cd80748237 0x10d2023c29b008d)) (q (w 0x19c268411f82da 0x68a091c3950243 0x1af2094c4c90b1a 0x4ae1a983bb08be) (w 0x19640ff83bb06a1 0x141b385430b02 0x6c0b080970122 0x242c0f081470536)))) (q (q (q (w 0x6e03684ce800b 0x17ac35d83b70385 0x17c43768415065e 0x1a407a8118825b) (w 0x17c33e800c8233 0x1dc473413380ee 0x17cc0098962826b 0xa6426480290eea)) (q (w 0x6f2009c13d012a 0x18a014c06900e2 0xfcc33640638722 0x53602886728273) (w 0x4d408a821f0051 0x3cc099413580ee 0x6c44a581ac8267 0x96c0fa811482af))) (q (q (w 0x2840de416184ba 0x5be0b681d682d3 0x110a08ac0f30229 0x3cc277417981e6) (w 0x5860b081ac8307 0x61612b81ed0225 0x13ec0ca831d00f9 0x6626f84690032)) (q (w 0xd40de806b0361 0x1ac0894035818e 0x31e06d893880fb 0x10c43e488b71169) (w 0x1ffc14184b90052 0x17da0c3c4630dfe 0xde43e4418987de 0x12ba021c16d0086)))))) (q (q (q (q (q (w 0x10da0c5c46700d2 0x7441ce418d82da 0x44a0c9c481071a 0x3d443d4035806a) (w 0x5ee0bd854c832f 0x66e23880f50865 0x1640d2c05f0019 0x2920d5c2210353)) (q (w 0x1840d8406b80d6 0x39c18741af80de 0x125428f40e78692 0x5cc25c808b0dc6) (w 0x47e201811f031a 0x1c401a81a50361 0x28c38680a500f2 0x104203cc16d020e))) (q (q (w 0x1bb41188089025a 0x85413e40a58be2 0x15940da810109b2 0x7e2080c1ff0b02) (w 0x25b2035c10700d6 0x50c052412d88ce 0x10341a340a58c7a 0x17cc2c585a500fe)) (q (w 0x58c05e85eb0d76 0x83c2f486b50f6a 0x162c0d38125002a 0x6c205ec4c90be6) (w 0x29433b416380e2 0x6b4020815682e7 0xbdc25f80268083 0x4cc0b04027891a)))) (q (q (q (w 0x29c07980d100ee 0x148c33240a78852 0x3cc02584928267 0x6a40148114834b) (w 0x171412b80c30592 0x1204079804b00ee 0x64c24685cc8097 0x14ac1f8882f0972)) (q (w 0x59c18740c38646 0x661ff85230032 0x22640de81650239 0x10a410e816d018e) (w 0x59e0b28116822b 0x10a410e80c703f1 0x31c25c82d28327 0x36c0c88252836b))) (q (q (w 0x36e24087950882 0x26c01780370aa1 0x5426485f30f6a 0xe05e815f0006) (w 0xde07684810349 0x110c0f8806110c1 0x1e7407381370052 0x1f940a580270502)) (q (w 0x384065802f0576 0x69c09287b50a0a 0x5cc087858b0cee 0x132424085f30266) (w 0x3b433780370cc2 0x44c349817a804f 0xb0415e81f70f82 0x51c485855300fe))))) (q (q (q (q (w 0x54013862b02ee 0xa6c09281a702b6 0x162c35d81330cee 0x17cc2f585a50f6a) (w 0x131c01b86610992 0x9e07684810cde 0x143ce80b508fd 0x1bb416e807f0576)) (q (w 0x16942c586bb0d6a 0x17a42f884750536 0x51c33b85f30bd6 0x144264867105d2) (w 0x21dc3ca84430c56 0x120433780f30096 0x16013866d01da 0x10141fe80690465))) (q (q (w 0x148c44a87490dc6 0xc0d3402f8902 0xbc33b8053024a 0x19b433780ed0872) (w 0x17cc2c587b5004e 0x38400286610992 0x153401881e48007 0x238c1ec80970122)) (q (w 0x18ac12481c7016e 0x17a43da86b50006 0x198410784c90be6 0x10e4013866d000a) (w 0xa43c2400381da 0xfdc14086e70f9a 0x1629583230902 0x1aa001c0ed0006)))) (q (q (q (w 0x64c2fa4027836a 0x30c33784c9014a 0xc24080190cee 0xa403e401981da) (w 0x3cc12b82c9059e 0x80a017c15d010a 0x3ea018c0ed0006 0x9c0a580db01de)) (q (w 0x2052013c1070e1a 0x24c489881707b2 0x51c05b80110492 0x1ad437680270c56) (w 0x17cc2f485f10ac6 0xc433b84c9014a 0x6433684c70732 0x3b4001802f0cc2))) (q (q (w 0x116407680050cde 0x460b2872a8007 0xe3a00cc06509e1 0x6a2013c86d007a) (w 0xbe07981350cfa 0x2502018c19b0f59 0x68c33b80dd0336 0x17ac35d80f30852)) (q (w 0x19e4053862b0992 0xc2401840378006 0x91c21486770daa 0x10a406380030cf2) (w 0x1d6a018c4c90ce6 0x19dc449815b0532 0x1aec018863d0e5a 0x13242f985eb0b16)))))))) (q (q (q (q (q (q (q (w 0x114c33980370cc2 0xc33c85f5089a 0x6fc10f81688063 0x15201bc25904ba) (w 0x52c07f403d8806 0x19c06281a90097 0x19c030804a80a3 0xffc01086c88097)) (q (w 0x18340ef804e8043 0xf8c23e850d0c82 0x11e442f404f8586 0x18e2029c3e3069e) (w 0x84c2d080bf0bde 0x155c3c182dd0f42 0x23f4377405380a6 0xd3c02785c90826))) (q (q (w 0xb0c24f83c507c6 0xa5c149857e809f 0x1bb416e82df01f2 0x1c44306860b0b4a) (w 0x112436a405587ba 0xec4187848b094e 0xb0c02a804f0622 0x841128679028e)) (q (w 0x234c0ee80710cc2 0x165c266850300da 0x13b41d983750a5a 0x12a010c675021e) (w 0x51c30b862b11a6 0x168a025c3750292 0x19e40a1854501d6 0x18ac14c88df007a)))) (q (q (q (w 0x1b403386610c7a 0x19d401083b30b2e 0x33404b84988043 0xa6c161801f0012) (w 0x1b4405401f828e 0x1fe42b3824e809f 0x540bf86b70d26 0x42c3c1859d015e)) (q (w 0x83c43e85550b6a 0xc7c33840158536 0x12e423684af0892 0x35c27f851b061e) (w 0x6fc03480150576 0x13c33087e50116 0x149c126804b076a 0x48202ac3bf0cf2))) (q (q (w 0x89402a862b11a6 0x15633a802106ea 0x6fc23d86df0625 0x97410f80a1037a) (w 0xaec15f82c504b2 0x2432030c4d5019a 0xb8a01bc2bb006e 0x16ac17883050892)) (q (w 0x2442d0804906ce 0xdc029890b012e 0x102c3ef87e10b52 0x198403680dd00c2) (w 0xeec14d8375003e 0x234c028401f876a 0x894025801f0c56 0x841ba8055049a))))) (q (q (q (q (w 0x76c21b401f8cea 0x12e034846701ea 0x19da028c9210f51 0x12f200fc021003e) (w 0x146c1ac84bb004e 0x416880dd01ae 0x8e400f40218a4e 0x1d42018020803f)) (q (w 0x4e420f40219016 0x14cc106830f06ba 0x19bc1c8837500c6 0x7e33a801f0766) (w 0x1ec1e38189061d 0xe4c1f980278a62 0x144050825c80a7 0xd3c370890680ab))) (q (q (w 0x1f84376891080c3 0xb743bb86930b46 0x18e16181471072 0x1092032c531030d) (w 0x14c402983cd02a6 0x3f4081843480a7 0xe2c46c800d097e 0xe4c06883ef05f2)) (q (w 0x1dc017406b80ee 0x16e02d8660805f 0x6c421b81d51231 0x6dc034846701ea) (w 0x18c026876480eb 0x83c0a386790586 0x25c031867880f7 0x19da031c20f00f6)))) (q (q (q (w 0x18c14889710536 0x165c036866080c7 0x37402a407b80c6 0x19a403680751242) (w 0x1f7c01b40558002 0x1d643ab80dd06a6 0x1cec33084d500da 0x1ec02a829b0cf2)) (q (w 0x2114337814700c6 0x409340378c56 0x3043394037806e 0x18e224822280ab) (w 0x7c01b800100a9 0x173c01d40378cea 0x12c0c58291069a 0x83c2168147037e))) (q (q (w 0x83c33980b30116 0x4405806d0cc2 0xd5201dc1470a4e 0x21c084800b01aa) (w 0x11ac257831d07aa 0x22c0aa81b900d2 0x165c01e806d07fe 0x421584090a4e)) (q (w 0x1e0c057874c8017 0xf614d820f05de 0x542cf86bb076d 0x15042bd890b0eee) (w 0xa6c01e80950122 0x2cc3388677001e 0x22a007c147041e 0x13c330800f037e)))))) (q (q (q (q (q (w 0x401d800b0ce6 0x7c01b80210a4e 0x14a4337400b8cea 0x18ac33a80370016) (w 0x11440a886968017 0x43a181f31306 0x1c1c2a38123072a 0x2e33a800b072a)) (q (w 0xbac183856f0665 0x11c072400f833e 0x1242b78098802b 0x2341ef87af060e) (w 0x5e200fc2ed028e 0x11c29d40218852 0x3c058856f009a 0x1840cf83bb060e))) (q (q (w 0x51c26a83e1075e 0x51c00a400f8536 0x2440198100802b 0x7a40f187130d76) (w 0xb0c3f780450b1e 0xa6c10780b710b6 0xce4278403789aa 0x250201dc4d50cba)) (q (w 0x6ac0b0403d81e6 0x11603b80f304b6 0x50c1df82370dd5 0x6644ac8436808f) (w 0x12608c80f508ce 0x1a5a025c2270259 0x1492026c631027e 0x2cc17582290ade)))) (q (q (q (w 0x13e10780b70486 0xd9c00f812b0f81 0x60411580970122 0x83c05b83cb0166) (w 0xda00fc1470536 0x16ec00483e5028a 0x16c3154037816e 0x186005866c80ab)) (q (w 0x170430682510cdd 0x18442d85950f6a 0x19dc0ce867880f7 0x19d403d80e10016) (w 0x51c40b804e80fb 0x1a6434682ed003e 0x11242e1401f816e 0x2dc2bd82450b06))) (q (q (w 0x21e10780b305da 0xf641ef89370d55 0xc3c18882f5009e 0xaec16080d709fe) (w 0x8ac40b80970122 0x19e40a380150aaa 0x2dc03e86730cde 0x19d4000806100f6)) (q (w 0x9541e840158cc2 0x40408673030e 0x13e03080b70cea 0x16742c181c105b1) (w 0xfdc355407b848a 0x21c0df807b0576 0xbbc04b80910a82 0xa6c05b820f0166))))) (q (q (q (q (w 0x121c187407b85da 0xd8c0378159095a 0x51430b83f70476 0xdc31e867900f6) (w 0x13c33b867304aa 0x2dc00a86750002 0x19d400d866100c2 0x199c0268036802b)) (q (w 0x19dc00080e10d0e 0x18400a852d0a66 0x2dc004401b8cea 0xbb4046800e8013) (w 0x14cc33b80090cc6 0x19d403080150a5a 0xdc33140098036 0x19dc0048147027a))) (q (q (w 0x18400a85330a5a 0x7c33540098cea 0x149c00080090f8a 0x18433a80150a66) (w 0x38400585368013 0x2403680150a66 0x1d6a004c2390cea 0x160c107822d0a5e)) (q (w 0xac435080b90176 0xf84023829b0586 0x2c004866d05da 0x18ac02a80670aba) (w 0x19d400482250cf2 0x19cc0be8054801f 0x3c33a80158002 0x7cc00580090cda)))) (q (q (q (w 0x633a8001001e 0x431580671015 0x611c86750012 0x24005c0f10c55) (w 0x6000866f0cea 0x4c000400988b2 0x19bc018866c801f 0xc34c40138002)) (q (w 0x14c418481868037 0x19dc00085f5003f 0x19e2018c6730026 0x13600080378006) (w 0x120c180803f0079 0x216c33480210306 0x13242f987b5032e 0x17f400083750ce6))) (q (q (w 0xfe0008031029a 0x10a401082630cd1 0x1ad434f84810bfa 0x13242f987b50bd2) (w 0x53401f80010ce6 0xc600084590062 0xc401fc24b0001 0x13c0948662809f)) (q (w 0x202ac0310002 0x114c2ed40618252 0x37401e81bf00cf 0xafc29a86490632) (w 0x19ec14d81d9058a 0x135402a80610d0e 0x13242f586bb0062 0x198201ec0090002))))))) (q (q (q (q (q (q (w 0x174430404f809e 0xbf40b88073001a 0x6dc03484c30442 0x25043cb87eb026e) (w 0x18f407980dd029e 0x3c15d86730272 0x15600084c903b2 0xe42c581c900cd)) (q (w 0x17a436685f30b4a 0x1aec26a85350632 0xa6c32484c90bd6 0x15433640398002) (w 0x116401e8031009e 0x68c337403d8002 0x426485eb0d76 0x9e41bb803a809f))) (q (q (w 0x1fc01980e3096e 0xafc01c83c3121a 0x162c2d281d9001e 0xc642f486b50be6) (w 0x135429a829b0c92 0x426485eb0d76 0xc401e804f0812 0x18ac000844d009a)) (q (w 0x19c40c18660801f 0x401786448063 0xbe000868f001e 0xd04019c8f30089) (w 0x3c0108183014e 0x19fc035826a8073 0x1dc01780390d0e 0x92c2f3402f801e)))) (q (q (q (w 0xe600080030bc2 0x12940fb813b0ba1 0x11a445b83d9084e 0xf34187802706ba) (w 0x14c41e382c3062a 0x3c1c980390bfa 0xc2f0802f0bce 0x434280010c8a)) (q (w 0x19e2013c0010d1e 0x40018661007e 0x7c33b4039805e 0xa441848500803f) (w 0x56c2c584e30eb6 0x66c44985f3037a 0x1a2c26480c708c6 0x10a401c801f0cc6))) (q (q (w 0x7e013802f0002 0xe4c01f80530d2d 0x1a1c00d867f0cce 0xbc0078001003e) (w 0x198406480448037 0x44433b401f801e 0x7c282801b007e 0x400285e0804f)) (q (w 0x3a002c66f004e 0xc401083410066 0x19da007c42d0cc2 0xb0c264811103b2) (w 0x1400780030cf2 0x19cc00d83750002 0xb0c0158012800b 0x102426480030cf2))))) (q (q (q (q (w 0x7c0008439000a 0x6004800101da 0x16000808312f5 0x1342004c0010021) (w 0x133a007c001000e 0x172a008c001000e 0x21408981ad03da 0x18aa009c001020a)) (q (w 0x18aa00dc001020e 0x1c401a800d013e 0x6ec0ca8175004a 0x118c3e4818d0366) (w 0x1d5a00fc00102da 0x226425f838f07b2 0x59408b811d0522 0x10403780290b22))) (q (q (w 0x8c402c80cf0362 0x135403c816d022a 0x17c0ab40218002 0x8433c4025801a) (w 0x5b40518115004a 0x7c33b862b0002 0x19d200fc66d0036 0x19d200fc01f0006)) (q (w 0x65200fc01f08b2 0x940d9805902c6 0x5b405188930f92 0x135408640218002) (w 0x19dc33c83e10a72 0xc00d80790042 0x18ac22c8001003e 0x51c2e3401b8cea)))) (q (q (q (w 0x7e00186790586 0x7c09883e911d5 0x1b543e4818d0982 0x10b433c81ef0cee) (w 0x1984000816d0006 0x6e33a84590036 0x433b87350b2d 0x11c31e401f8036)) (q (w 0x5417683e100f2 0x19b426382250cf2 0x4399880b051a 0x56315801b003e) (w 0x19dc2cb8451000d 0x7e00084c7044a 0x9e000816b02cd 0x34054801d0469))) (q (q (w 0x9c01480350362 0x9e000816d0396 0x3da00fc01f0035 0x1354161839b004e) (w 0x1c4058679001e 0x114400080e10812 0x5400f84c7044a 0x1e2003c6610036)) (q (w 0x3e000862b089e 0x7dc03788550c2d 0x19dc02c80890362 0x41c01080a3004a) (w 0x18f4315843902da 0x3e2278001001e 0x1b6c0a081af0c2d 0x18f4044845b09aa)))))) (q (q (q (q (q (w 0x8403c84330cee 0xdc315816d020e 0x1c337800b0cea 0x19cc21484590002) (w 0x19d401b800f0586 0x2e003866f0016 0x272007c00102b9 0x40c740158002)) (q (w 0x7e00081948037 0x732010c0010341 0x40e740258002 0xa60008082804f) (w 0x8a015c001042d 0x410e40238002 0xc600081d2805f 0x5b2019c001025d))) (q (q (w 0x400b40358002 0xe60008084802f 0x5ba01dc00103f9 0x408f403d8002) (w 0x60008042807f 0x19ba008c5330021 0xd5c0004007800e 0x62988065079a)) (q (w 0x434d843901d1 0xc3a020c007108a 0x20240de84650012 0x10a4017857d018e) (w 0xd402086970013 0x19d2000c0070002 0x1c422800b03de 0x10e42b8402f8002)))) (q (q (q (w 0x7402440418006 0x209c034804b044e 0xfc401a808b007e 0xbc020869d0a56) (w 0x7600388450872 0x2601a80090d29 0x2400181ef0cf1 0x21140058001003a)) (q (w 0x211433a8459000e 0x8f433c4001800e 0x6000800b0006 0x1c00080110ce9) (w 0x633080010472 0xd431580130061 0x401c803d0076 0x7c05081848007))) (q (q (w 0xe401a800f0cee 0x962003c0010076 0x17cc05685a5005a 0xa4400784c91122) (w 0xe401e808f0076 0x142004c001002e 0x19d4405807501ba 0x43c1d380290012)) (q (w 0xf401a80130046 0x13b4000803b0072 0x1aec02b80188013 0xf041dc85eb0bd2) (w 0x135432484c90c0a 0x19b400b842d006e 0x2e00080290ce6 0xaec36e80ad0029))))) (q (q (q (w 0x8c41f08723046e 0x44405866f0cf2 0x24336800b0cea 0xd40098023021e) (w 0xec1488039007a 0xc0038001002e 0x2003c4590007 0x160038003000a)) (q (w 0x405580251241 0xac010811b0a8e 0xa406e80150036 0x400280330006) (w 0x46c01280aa800f 0x8ba004c0211242 0x6a005c0010066 0x3c00a825b0012))) (q (q (w 0x401980030052 0x1e003866c8007 0x9c31e823101bd 0x34c337800d07c2) (w 0x153c29980ad01b2 0x16c00584cf0006 0x1c00b800f0482 0x600080050066)) (w 0x19c2001c6750bea 0x180630002 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h36 h42 h44 h52 h58 h59 h64 h79 h100 h106 h120 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have good : Claims4 f s2634834 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u120 Z1215 120),(R u79 Z2426 79),Z3879⟩,⟨(R u1 Z408 1),(R u85 Z1481 85),(R u120 Z2837 120),Z4131⟩,⟨(R (R Z640 u5 5) u15 15),(R (R Z1813 u97 97) u100 100),(R Z3209 u122 122),(R (R Z640 u5 5) u15 15)⟩,⟨Z956,Z2201,Z3546,Z956⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1277 121),Z2484,Z3916⟩,⟨Z491,Z1518,(R u120 Z2899 120),Z491⟩,⟨(R u79 Z754 79),(R u101 Z1936 101),Z3291,(R u79 Z754 79)⟩,⟨Z995,(R u37 Z2291 37),Z3616,Z995⟩⟩,⟨⟨(R u65 Z130 65),Z1341,(R (R Z2641 u116 116) u123 123),Z3959⟩,⟨(R u79 Z539 79),(R u32 Z1558 32),(R u121 Z2943 121),(R u79 Z539 79)⟩,⟨(R u32 Z791 32),(R u101 Z1996 101),Z3325,(R u32 Z791 32)⟩,⟨(R u21 Z1077 21),Z2349,Z3722,(R u21 Z1077 21)⟩⟩,⟨⟨Z184,Z1422,(R (R Z2776 u53 53) u56 56),(R (R Z4054 u42 42) u106 106)⟩,⟨Z565,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u121 Z3137 121),Z565⟩,⟨Z903,(R u120 Z2053 120),Z3437,Z903⟩,⟨(R u21 Z1131 21),Z2388,Z3823,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u120 Z1224 120),Z2435,Z3883⟩,⟨(R u65 Z447 65),(R u85 Z1488 85),(R u120 Z2841 120),Z4138⟩,⟨(R u79 Z656 79),(R u101 Z1889 101),(R (R Z3233 u59 59) u64 64),(R u79 Z656 79)⟩,⟨Z969,(R Z2219 u123 123),Z3569,Z969⟩⟩,⟨⟨(R u1 Z90 1),Z1296,(R u121 Z2516 121),Z3924⟩,⟨Z502,Z1536,(R u120 (R Z2908 u116 116) 120),Z502⟩,⟨(R u79 Z761 79),(R u101 Z1941 101),Z3296,(R u79 Z761 79)⟩,⟨(R Z1037 u116 116),(R u101 Z2316 101),Z3635,(R Z1037 u116 116)⟩⟩,⟨⟨(R u36 Z150 36),(R (R Z1366 u28 28) u59 59),(R u52 (R u36 Z2650 36) 52),Z4024⟩,⟨(R u79 Z544 79),Z1592,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u79 Z544 79)⟩,⟨(R u32 Z797 32),(R u101 Z2000 101),Z3333,(R u32 Z797 32)⟩,⟨(R u21 Z1083 21),Z2359,Z3749,(R u21 Z1083 21)⟩⟩,⟨⟨Z288,Z1429,(R u120 Z2793 120),Z4063⟩,⟨(R (R Z590 u28 28) u44 44),Z1765,(R u121 Z3150 121),(R (R Z590 u28 28) u44 44)⟩,⟨Z922,(R u57 Z2076 57),Z3491,Z922⟩,⟨(R u21 Z1144 21),Z2409,Z3858,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1242 57),(R (R Z2458 u44 44) u64 64),Z3896⟩,⟨Z462,Z1500,Z2851,Z4146⟩,⟨Z683,Z1905,Z3241,Z683⟩,⟨Z980,Z2255,Z3575,Z980⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1314 u28 28) u58 58),(R (R Z2588 u116 116) u122 122),Z3933⟩,⟨Z516,Z1546,(R u57 Z2924 57),Z516⟩,⟨(R u79 Z772 79),(R u37 Z1961 37),(R u120 Z3304 120),(R u79 Z772 79)⟩,⟨(R Z1041 u116 116),Z2325,Z3663,(R Z1041 u116 116)⟩⟩,⟨⟨(R u36 Z159 36),Z1373,(R u52 (R u36 Z2657 36) 52),Z4033⟩,⟨Z548,(R u79 Z1598 79),(R (R (R Z3102 u116 116) u122 122) u123 123),Z548⟩,⟨(R u79 Z808 79),Z2020,Z3412,(R u79 Z808 79)⟩,⟨(R u85 Z1106 85),Z2371,Z3760,(R u85 Z1106 85)⟩⟩,⟨⟨(R u79 Z344 79),Z1436,Z2797,(R (R Z4116 u42 42) u106 106)⟩,⟨Z601,(R u36 Z1775 36),(R (R Z3180 u58 58) u64 64),Z601⟩,⟨Z926,(R u121 Z2109 121),Z3505,Z926⟩,⟨(R u85 Z1167 85),Z2414,Z3863,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1265 121),Z2472,Z3909⟩,⟨Z476,(R u32 Z1512 32),(R u120 Z2889 120),Z4153⟩,⟨Z720,(R u37 Z1913 37),(R Z3259 u123 123),Z720⟩,⟨(R Z988 u81 81),(R (R Z2270 u100 100) u106 106),Z3589,(R Z988 u81 81)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1337 u122 122),Z2594,Z3944⟩,⟨Z528,(R Z1552 u96 96),(R u121 Z2939 121),Z528⟩,⟨(R u79 Z776 79),(R u37 Z1974 37),Z3319,(R u79 Z776 79)⟩,⟨(R u85 Z1062 85),Z2339,Z3670,(R u85 Z1062 85)⟩⟩,⟨⟨Z175,(R Z1390 u123 123),(R u52 (R u36 Z2667 36) 52),Z4041⟩,⟨(R u79 Z555 79),(R u32 (R Z1627 u28 28) 32),(R u57 Z3112 57),(R u79 Z555 79)⟩,⟨Z818,Z2046,Z3432,Z818⟩,⟨(R u85 Z1111 85),Z2382,Z3789,(R u85 Z1111 85)⟩⟩,⟨⟨Z402,(R Z1446 u96 96),Z2823,(R (R Z4123 u42 42) u106 106)⟩,⟨Z613,Z1809,Z3204,Z613⟩,⟨(R Z932 u81 81),(R (R Z2193 u44 44) u59 59),Z3521,(R Z932 u81 81)⟩,⟨(R u32 Z1187 32),Z2420,Z3873,(R u32 Z1187 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z1218 120),(R u79 Z2427 79),Z3880⟩,⟨(R u65 Z434 65),(R u85 Z1482 85),(R u120 Z2838 120),Z4132⟩,⟨(R u79 Z645 79),(R (R Z1814 u97 97) u100 100),(R Z3210 u122 122),(R u79 Z645 79)⟩,⟨(R Z959 u17 17),Z2205,Z3563,(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1280 121),Z2485,Z3918⟩,⟨Z496,Z1519,(R u120 Z2900 120),Z496⟩,⟨(R u79 Z755 79),(R u101 Z1937 101),(R u120 Z3292 120),(R u79 Z755 79)⟩,⟨(R Z1010 u28 28),(R u101 Z2307 101),Z3618,(R Z1010 u28 28)⟩⟩,⟨⟨Z139,(R (R Z1363 u28 28) u59 59),(R (R Z2642 u116 116) u123 123),Z3960⟩,⟨Z541,(R u32 Z1560 32),(R u121 Z2944 121),Z541⟩,⟨(R u32 Z793 32),(R u101 Z1997 101),Z3327,(R u32 Z793 32)⟩,⟨(R u21 Z1078 21),(R Z2351 u42 42),Z3742,(R u21 Z1078 21)⟩⟩,⟨⟨(R Z191 u100 100),Z1423,(R u120 Z2790 120),Z4056⟩,⟨Z566,(R (R Z1737 u33 33) u42 42),(R u121 Z3138 121),Z566⟩,⟨(R Z906 u17 17),(R u120 Z2057 120),Z3439,(R Z906 u17 17)⟩,⟨(R u21 Z1133 21),Z2390,Z3825,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u120 Z1227 120),Z2437,Z3885⟩,⟨(R u65 Z450 65),(R u85 Z1490 85),(R u120 Z2842 120),Z4139⟩,⟨(R u79 Z657 79),(R u101 Z1891 101),(R (R Z3234 u59 59) u64 64),(R u79 Z657 79)⟩,⟨Z970,(R Z2220 u123 123),Z3570,Z970⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1310 u28 28) u58 58),(R (R (R Z2537 u81 81) u97 97) u117 117),(R (R Z3929 u42 42) u106 106)⟩,⟨(R Z507 u106 106),Z1543,(R u120 Z2909 120),(R Z507 u106 106)⟩,⟨(R u79 Z764 79),Z1958,(R u120 Z3298 120),(R u79 Z764 79)⟩,⟨(R Z1038 u116 116),(R u101 Z2317 101),Z3654,(R Z1038 u116 116)⟩⟩,⟨⟨Z155,(R Z1367 u59 59),(R u52 Z2651 52),Z4025⟩,⟨(R u79 Z545 79),(R u79 Z1595 79),Z3097,(R u79 Z545 79)⟩,⟨(R u79 Z804 79),Z2009,Z3337,(R u79 Z804 79)⟩,⟨(R u21 Z1085 21),Z2365,Z3756,(R u21 Z1085 21)⟩⟩,⟨⟨(R u79 Z331 79),Z1430,(R u120 Z2794 120),Z4064⟩,⟨(R (R Z591 u28 28) u44 44),(R u36 Z1770 36),(R Z3155 u117 117),(R (R Z591 u28 28) u44 44)⟩,⟨Z923,(R u57 Z2080 57),Z3495,Z923⟩,⟨(R u85 Z1156 85),Z2411,Z3859,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1245 57),(R (R Z2460 u44 44) u64 64),Z3900⟩,⟨Z465,(R u32 Z1501 32),(R Z2858 u117 117),Z4147⟩,⟨Z705,(R u37 Z1907 37),Z3251,Z705⟩,⟨Z982,Z2256,Z3577,Z982⟩⟩,⟨⟨(R u65 Z116 65),Z1325,(R (R Z2589 u116 116) u122 122),Z3937⟩,⟨Z520,(R Z1548 u96 96),(R u57 Z2925 57),Z520⟩,⟨(R u79 Z773 79),(R u37 Z1970 37),(R u120 Z3307 120),(R u79 Z773 79)⟩,⟨(R u21 Z1044 21),Z2329,Z3665,(R u21 Z1044 21)⟩⟩,⟨⟨(R u36 Z161 36),Z1375,(R u52 (R u36 Z2661 36) 52),Z4034⟩,⟨(R u79 Z550 79),(R u79 Z1599 79),Z3105,(R u79 Z550 79)⟩,⟨(R u79 Z810 79),(R u36 Z2022 36),Z3418,(R u79 Z810 79)⟩,⟨(R u85 Z1107 85),Z2375,Z3762,(R u85 Z1107 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1440,Z2799,(R (R Z4117 u42 42) u106 106)⟩,⟨Z604,Z1782,(R (R Z3181 u58 58) u64 64),Z604⟩,⟨Z927,(R (R Z2112 u97 97) u106 106),Z3510,Z927⟩,⟨(R u85 Z1168 85),(R u79 Z2415 79),Z3864,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1268 121),Z2474,Z3910⟩,⟨(R Z481 u42 42),(R u32 Z1513 32),(R u120 Z2893 120),Z4165⟩,⟨Z721,(R u101 Z1932 101),(R Z3260 u123 123),Z721⟩,⟨Z989,(R (R Z2271 u100 100) u106 106),Z3591,Z989⟩⟩,⟨⟨(R u65 Z127 65),(R Z1338 u122 122),(R Z2620 u59 59),Z3945⟩,⟨Z532,Z1553,(R u121 Z2940 121),Z532⟩,⟨Z777,Z1983,Z3320,Z777⟩,⟨(R u85 Z1066 85),Z2343,Z3680,(R u85 Z1066 85)⟩⟩,⟨⟨Z178,(R Z1391 u123 123),Z2753,Z4047⟩,⟨(R u79 Z556 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u57 Z3117 57),(R u79 Z556 79)⟩,⟨Z883,(R u120 Z2047 120),Z3433,Z883⟩,⟨Z1128,Z2383,Z3810,Z1128⟩⟩,⟨⟨Z403,(R u21 Z1449 21),Z2824,Z4124⟩,⟨Z614,Z1810,(R Z3205 u122 122),Z614⟩,⟨Z936,(R (R Z2194 u44 44) u59 59),Z3524,Z936⟩,⟨(R u32 Z1193 32),(R u79 Z2421 79),Z3874,(R u32 Z1193 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1220,(R u79 Z2428 79),Z3881⟩,⟨(R u65 Z437 65),(R u85 Z1484 85),(R u120 Z2839 120),Z4133⟩,⟨(R u79 Z647 79),(R (R u36 Z1840 36) u44 44),Z3211,(R u79 Z647 79)⟩,⟨Z967,Z2214,Z3564,Z967⟩⟩,⟨⟨(R u65 Z70 65),(R Z1282 u81 81),Z2486,Z3922⟩,⟨Z497,Z1532,(R u120 (R Z2906 u116 116) 120),Z497⟩,⟨(R u79 Z759 79),(R u101 Z1938 101),Z3293,(R u79 Z759 79)⟩,⟨Z1017,(R u101 Z2310 101),Z3619,Z1017⟩⟩,⟨⟨Z141,(R (R Z1364 u28 28) u59 59),(R (R Z2644 u116 116) u123 123),Z4017⟩,⟨Z542,(R u32 Z1562 32),(R (R (R u121 Z2945 121) u122 122) u123 123),Z542⟩,⟨(R u32 Z794 32),(R u101 Z1998 101),Z3328,(R u32 Z794 32)⟩,⟨(R u21 Z1080 21),(R Z2354 u42 42),Z3746,(R u21 Z1080 21)⟩⟩,⟨⟨Z284,Z1424,(R u120 Z2791 120),Z4057⟩,⟨(R (R Z588 u28 28) u44 44),Z1757,(R u121 Z3143 121),(R (R Z588 u28 28) u44 44)⟩,⟨Z920,(R Z2059 u100 100),Z3443,Z920⟩,⟨(R u21 Z1140 21),Z2394,Z3830,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1235,Z2439,Z3886⟩,⟨Z455,(R u85 Z1493 85),Z2849,Z4140⟩,⟨(R Z669 u69 69),(R u101 Z1895 101),(R (R Z3236 u59 59) u64 64),(R Z669 u69 69)⟩,⟨Z971,(R Z2221 u123 123),Z3572,Z971⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1311 u28 28) u58 58),Z2541,Z3931⟩,⟨Z512,Z1544,(R u120 (R Z2910 u116 116) 120),Z512⟩,⟨(R u79 Z765 79),(R u37 Z1959 37),(R u120 Z3301 120),(R u79 Z765 79)⟩,⟨(R Z1039 u116 116),(R u101 Z2320 101),Z3656,(R Z1039 u116 116)⟩⟩,⟨⟨(R u36 Z156 36),Z1369,(R u52 (R u36 Z2655 36) 52),Z4027⟩,⟨Z546,(R u79 Z1596 79),(R (R (R Z3099 u116 116) u122 122) u123 123),Z546⟩,⟨(R u79 Z805 79),Z2011,Z3339,(R u79 Z805 79)⟩,⟨(R u85 Z1103 85),Z2369,Z3758,(R u85 Z1103 85)⟩⟩,⟨⟨(R u79 Z334 79),Z1434,(R u120 Z2795 120),(R (R Z4114 u42 42) u106 106)⟩,⟨Z597,(R u36 Z1773 36),Z3158,Z597⟩,⟨Z924,(R u121 Z2102 121),Z3500,Z924⟩,⟨(R u85 Z1157 85),(R u79 Z2412 79),Z3860,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1248 57),(R (R Z2461 u44 44) u64 64),Z3901⟩,⟨Z471,(R u32 Z1504 32),(R u120 Z2887 120),Z4151⟩,⟨Z718,(R u37 Z1908 37),Z3252,Z718⟩,⟨(R Z983 u81 81),Z2259,Z3578,(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z117 65),Z1328,(R (R Z2591 u116 116) u122 122),Z3938⟩,⟨Z521,(R Z1549 u96 96),(R u57 Z2926 57),Z521⟩,⟨(R u79 Z774 79),(R u37 Z1971 37),Z3317,(R u79 Z774 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2332,Z3666,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z172,Z1378,(R u52 Z2662 52),(R (R Z4039 u42 42) u106 106)⟩,⟨(R u79 Z551 79),(R Z1601 u96 96),(R u57 Z3106 57),(R u79 Z551 79)⟩,⟨(R u79 Z812 79),(R u36 Z2029 36),Z3424,(R u79 Z812 79)⟩,⟨(R u85 Z1108 85),(R Z2377 u106 106),Z3763,(R u85 Z1108 85)⟩⟩,⟨⟨Z400,(R Z1441 u96 96),(R Z2804 u117 117),(R (R Z4121 u42 42) u106 106)⟩,⟨Z610,Z1785,(R (R Z3184 u58 58) u64 64),Z610⟩,⟨Z929,Z2170,Z3517,Z929⟩,⟨(R u85 Z1170 85),(R u79 Z2417 79),Z3866,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z1271 121),Z2479,Z3911⟩,⟨Z486,(R u32 Z1515 32),(R u120 Z2894 120),Z4166⟩,⟨Z722,(R u101 Z1933 101),(R Z3262 u123 123),Z722⟩,⟨Z990,(R (R Z2273 u100 100) u106 106),Z3614,Z990⟩⟩,⟨⟨(R u65 Z128 65),(R Z1339 u122 122),Z2636,(R (R Z3950 u42 42) u106 106)⟩,⟨(R Z533 u15 15),(R u32 Z1554 32),(R u121 Z2941 121),(R Z533 u15 15)⟩,⟨(R u32 Z789 32),(R u101 Z1985 101),Z3321,(R u32 Z789 32)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2344,Z3716,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z179,(R Z1392 u123 123),Z2770,Z4048⟩,⟨(R u79 Z557 79),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u57 Z3118 57),(R u79 Z557 79)⟩,⟨Z898,(R u120 Z2051 120),Z3434,Z898⟩,⟨Z1129,Z2385,Z3816,Z1129⟩⟩,⟨⟨Z404,Z1470,Z2826,Z4125⟩,⟨Z615,Z1811,(R Z3206 u122 122),Z615⟩,⟨Z945,(R (R Z2195 u44 44) u59 59),Z3525,Z945⟩,⟨(R u32 Z1199 32),(R u79 Z2424 79),Z3875,(R u32 Z1199 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z1221 120),Z2429,Z3882⟩,⟨(R u65 Z441 65),(R u85 Z1487 85),(R u120 Z2840 120),Z4134⟩,⟨(R u79 Z648 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3232 u59 59) u64 64),(R u79 Z648 79)⟩,⟨Z968,(R Z2217 u123 123),Z3566,Z968⟩⟩,⟨⟨(R u65 Z71 65),Z1288,Z2487,Z3923⟩,⟨Z499,Z1533,(R u120 (R Z2907 u116 116) 120),Z499⟩,⟨(R u79 Z760 79),(R u101 Z1939 101),(R u120 Z3295 120),(R u79 Z760 79)⟩,⟨Z1020,(R u101 Z2313 101),Z3620,Z1020⟩⟩,⟨⟨Z149,(R (R Z1365 u28 28) u59 59),(R (R Z2645 u116 116) u123 123),(R (R Z4023 u42 42) u106 106)⟩,⟨(R u79 Z543 79),(R u79 Z1591 79),Z3052,(R u79 Z543 79)⟩,⟨(R u32 Z796 32),(R u101 Z1999 101),Z3331,(R u32 Z796 32)⟩,⟨(R u21 Z1081 21),Z2358,Z3747,(R u21 Z1081 21)⟩⟩,⟨⟨Z287,Z1428,(R u120 Z2792 120),Z4058⟩,⟨(R (R Z589 u28 28) u44 44),(R (R (R Z1760 u97 97) u100 100) u106 106),(R u121 Z3144 121),(R (R Z589 u28 28) u44 44)⟩,⟨Z921,Z2064,Z3445,Z921⟩,⟨(R u21 Z1142 21),Z2399,Z3854,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1239 57),(R (R Z2456 u44 44) u64 64),Z3895⟩,⟨Z459,Z1496,Z2850,Z4141⟩,⟨Z671,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3239,Z671⟩,⟨Z972,(R Z2222 u123 123),Z3574,Z972⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1312 u28 28) u58 58),(R u52 Z2554 52),Z3932⟩,⟨Z515,Z1545,(R u120 (R Z2911 u116 116) 120),Z515⟩,⟨(R u79 Z771 79),(R u37 Z1960 37),Z3302,(R u79 Z771 79)⟩,⟨(R Z1040 u116 116),(R u101 Z2322 101),Z3661,(R Z1040 u116 116)⟩⟩,⟨⟨Z158,Z1372,(R u52 Z2656 52),Z4032⟩,⟨Z547,Z1597,(R (R (R Z3100 u116 116) u122 122) u123 123),Z547⟩,⟨(R u79 Z807 79),(R u36 Z2016 36),Z3341,(R u79 Z807 79)⟩,⟨(R u85 Z1104 85),Z2370,Z3759,(R u85 Z1104 85)⟩⟩,⟨⟨(R u79 Z335 79),Z1435,Z2796,(R (R Z4115 u42 42) u106 106)⟩,⟨Z598,(R u36 Z1774 36),(R (R Z3179 u58 58) u64 64),Z598⟩,⟨Z925,(R u121 Z2106 121),Z3501,Z925⟩,⟨(R u85 Z1166 85),Z2413,Z3861,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u57 Z1251 57),Z2462,(R (R Z3907 u42 42) u106 106)⟩,⟨Z473,(R u32 Z1511 32),(R u120 Z2888 120),Z4152⟩,⟨Z719,(R u37 Z1910 37),(R Z3258 u123 123),Z719⟩,⟨(R Z985 u81 81),Z2268,Z3579,(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1336 u122 122),(R (R Z2593 u116 116) u122 122),Z3943⟩,⟨Z522,(R Z1550 u96 96),(R u57 Z2928 57),Z522⟩,⟨(R u79 Z775 79),(R u37 Z1972 37),Z3318,(R u79 Z775 79)⟩,⟨(R u85 Z1060 85),Z2333,Z3668,(R u85 Z1060 85)⟩⟩,⟨⟨Z173,(R Z1389 u123 123),(R u52 (R u36 Z2663 36) 52),Z4040⟩,⟨Z554,(R u32 Z1609 32),(R u57 Z3111 57),Z554⟩,⟨Z814,(R u120 Z2045 120),Z3430,Z814⟩,⟨(R u85 Z1109 85),(R Z2380 u106 106),Z3764,(R u85 Z1109 85)⟩⟩,⟨⟨Z401,(R Z1443 u96 96),Z2806,(R (R Z4122 u42 42) u106 106)⟩,⟨Z612,Z1808,Z3200,Z612⟩,⟨(R Z930 u81 81),(R (R Z2191 u44 44) u59 59),Z3519,(R Z930 u81 81)⟩,⟨Z1182,(R u79 Z2418 79),Z3868,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u121 Z1274 121),Z2482,Z3915⟩,⟨Z488,(R u32 Z1516 32),(R u120 Z2895 120),Z4167⟩,⟨Z723,(R u101 Z1934 101),(R Z3263 u123 123),Z723⟩,⟨Z992,(R u37 Z2278 37),Z3615,Z992⟩⟩,⟨⟨(R u65 Z129 65),(R Z1340 u122 122),Z2639,Z3951⟩,⟨(R Z538 u15 15),(R u32 Z1557 32),(R u121 Z2942 121),(R Z538 u15 15)⟩,⟨Z790,(R u101 Z1995 101),Z3322,Z790⟩,⟨Z1076,Z2345,Z3719,Z1076⟩⟩,⟨⟨Z181,(R Z1393 u123 123),Z2773,Z4049⟩,⟨Z558,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u121 Z3132 121),Z558⟩,⟨Z901,Z2052,Z3436,Z901⟩,⟨(R u21 Z1130 21),Z2387,Z3820,(R u21 Z1130 21)⟩⟩,⟨⟨Z405,(R u85 Z1475 85),(R (R Z2829 u53 53) u56 56),Z4126⟩,⟨Z616,(R (R Z1812 u97 97) u100 100),(R Z3207 u122 122),Z616⟩,⟨Z954,Z2198,Z3545,Z954⟩,⟨(R Z1205 u56 56),Z2425,Z3876,(R Z1205 u56 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
