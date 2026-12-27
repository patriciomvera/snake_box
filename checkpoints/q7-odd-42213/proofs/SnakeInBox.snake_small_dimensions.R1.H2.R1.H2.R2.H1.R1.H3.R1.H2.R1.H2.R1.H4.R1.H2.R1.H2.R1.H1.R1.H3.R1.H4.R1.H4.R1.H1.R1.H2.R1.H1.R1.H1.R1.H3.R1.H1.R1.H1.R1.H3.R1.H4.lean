import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 106114751733905) (lf 1135030266232520908) (lf 3309873)) (node (lf 10403111059) (lf 106115557187765) (lf 9076870068535266394310) (lf 138548129792016)) (node (lf 15100813457) (lf 118211393151111) (lf 1144045712428351662) (lf 126458199326806)) (node (lf 483373) (lf 132506252353743) (lf 8523726942) (lf 483373))) (node (node (lf 1543577607) (lf 1098981675520925874) (lf 15101321431) (lf 3260741)) (node (lf 10268893331) (lf 8523309111) (lf 1080992019110461608) (lf 1490998)) (node (lf 95119098552453) (lf 745549) (lf 9445818464107210014896) (lf 139654889193596)) (node (lf 11879686285) (lf 6241820741) (lf 141303419248833) (lf 11879686285))) (node (node (lf 22541666164741) (lf 106115288719541) (lf 53332622934096) (lf 3342673)) (node (lf 1253401) (lf 141300197695665) (lf 139104396091565) (lf 139649252048936)) (node (lf 56628540137479) (lf 15906513101) (lf 16980549861) (lf 56628540137479)) (node (lf 16040468655) (lf 15101272279) (lf 3227913) (lf 16040468655))) (node (node (lf 112161729912964) (lf 12685107355) (lf 7248584740) (lf 3211631)) (node (lf 10805797015) (lf 14295801989) (lf 13503521126143398363182) (lf 117660629778496)) (node (lf 26940786647049) (lf 16040714439) (lf 17114816699) (lf 26940786647049)) (node (lf 62125695639569) (lf 68725987057755) (lf 3195173) (lf 62125695639569)))) (node (node (node (lf 73733) (lf 8855301943827497320616) (lf 69825498701915) (lf 3277117)) (node (lf 5704687641) (lf 139101174472885) (lf 9076870068535266164902) (lf 98966247473176)) (node (lf 123708011454609) (lf 14564253893) (lf 62129856716849) (lf 125359358771296)) (node (lf 1532077) (lf 14027432081) (lf 1153061709118554334) (lf 1532077))) (node (node (lf 2617434119) (lf 1499191) (lf 140202699612375) (lf 3293511)) (node (lf 12282175639) (lf 1432213955031810102) (lf 62129722662957) (lf 1835104)) (node (lf 125905424130181) (lf 1794255) (lf 9445818463007429755056) (lf 125905424130181)) (node (lf 15906218149) (lf 134154915848388) (lf 1157564758318907584) (lf 15906218149))) (node (node (lf 92919001325703) (lf 106115288719513) (lf 53332488618016) (lf 3277149)) (node (lf 17593863946248) (lf 1153027620096901280) (lf 1080994217999302828) (lf 131953475846196)) (node (lf 127005338443943) (lf 1695823) (lf 16443547829) (lf 127005338443943)) (node (lf 1071953480082833550) (lf 123709622493337) (lf 3162383) (lf 1071953480082833550))) (node (node (lf 11745239183) (lf 1126003273486450842) (lf 9003074085041039229092) (lf 3342703)) (node (lf 122056529363094) (lf 56630687948871) (lf 132507192058063) (lf 131954281152576)) (node (lf 26391030824968) (lf 8781650092566125265038) (lf 8389492796) (lf 26391030824968)) (node (lf 91882494649641645491191824) (lf 68725987057741) (lf 3227943) (lf 91882494649641645491191824)))) (node (node (node (lf 303109) (lf 12550856883) (lf 69825364451415) (lf 3244351)) (node (lf 151738242203652) (lf 1135012671898730676) (lf 128108608659625) (lf 117657945423896)) (node (lf 29139809902597) (lf 14564237449) (lf 62129789599792) (lf 139653010145376)) (node (lf 3288703013) (lf 16174948497) (lf 141304359002337) (lf 3288703013))) (node (node (lf 11208302727) (lf 101717107859607) (lf 14967038159) (lf 3244363)) (node (lf 118209782161559) (lf 1581121) (lf 68726792429613) (lf 2064508)) (node (lf 1026915284316102788) (lf 6241787981) (lf 2007219) (lf 1026915284316102788)) (node (lf 1433647) (lf 51682885550102) (lf 3195139) (lf 1433647))) (node (node (lf 92919001325701) (lf 101716973658265) (lf 9445746397716005191840) (lf 3277151)) (node (lf 972878685320454294) (lf 1613893) (lf 69826572574823) (lf 117659958689846)) (node (lf 127005875364007) (lf 6375989319) (lf 17114783927) (lf 127005875364007)) (node (lf 62126769446959) (lf 761947) (lf 3195157) (lf 62126769446959))) (node (node (lf 44532435656713) (lf 68723570860085) (lf 9003074085041038983332) (lf 1179664)) (node (lf 35736342700049) (lf 1468229559387742214) (lf 132507191861423) (lf 123159530176596)) (node (lf 101716705222821) (lf 62128917192781) (lf 9445872513900345131228) (lf 101716705222821)) (node (lf 106114751783057) (lf 123709890978005) (lf 3244331) (lf 106114751783057)))) (node (node (node (lf 11074084997) (lf 4094074917) (lf 140202833862875) (lf 3350935)) (node (lf 47832447000599) (lf 8523358267) (lf 16175145189) (lf 138548666662936)) (node (lf 10773132750418941878276) (lf 1044953874094915720) (lf 132507192107185) (lf 138553901154406)) (node (lf 7315234853) (lf 745559) (lf 141304358772929) (lf 7315234853))) (node (node (lf 13355901063) (lf 1107986675685277846) (lf 53332690051153) (lf 3211601)) (node (lf 12282159239) (lf 35738221944865) (lf 139104396091621) (lf 105564391079976)) (node (lf 30239321546759) (lf 7315628109) (lf 2056419) (lf 30239321546759)) (node (lf 385063) (lf 1108004270018969750) (lf 3293443) (lf 385063))) (node (node (lf 10268844169) (lf 833265998702641304) (lf 15504023779) (lf 3244397)) (node (lf 12550627475) (lf 14295867589) (lf 69826572574767) (lf 131953610063926)) (node (lf 1035927981531652230) (lf 4058707078566841466894) (lf 17114833147) (lf 1035927981531652230)) (node (lf 35737416605713) (lf 14832853147) (lf 3211543) (lf 35737416605713))) (node (node (lf 7674638247921714299016) (lf 68723570810925) (lf 7382818854) (lf 105562780467216)) (node (lf 10805780625) (lf 15503909063) (lf 140203773255855) (lf 138552693194836)) (node (lf 8560118005452542083208) (lf 12396716465226540220432) (lf 9335178535360133824700) (lf 8560118005452542083208)) (node (lf 132503030833321) (lf 139103322218709) (lf 3178801) (lf 132503030833321))))) (node (node (node (node (lf 17314136068) (lf 132504104607913) (lf 1135028616763703500) (lf 3326257)) (node (lf 97866870866067) (lf 139101174472891) (lf 9076870068535266394278) (lf 139647641436176)) (node (lf 15101075617) (lf 127008023044231) (lf 1974385) (lf 131955757547606)) (node (lf 483375) (lf 132505178595473) (lf 9445881521099734106334) (lf 483375))) (node (node (lf 2617319431) (lf 1098979476296319140) (lf 140202833862863) (lf 3342661)) (node (lf 100615582834835) (lf 8523276335) (lf 1941613) (lf 1572928)) (node (lf 125905692598437) (lf 745551) (lf 8892402629997261095088) (lf 125905692598437)) (node (lf 15906250925) (lf 1098999269854716100) (lf 1157564759124345056) (lf 15906250925))) (node (node (lf 22541666230281) (lf 101717107974313) (lf 53332622934048) (lf 3162451)) (node (lf 2214797335) (lf 141300197695649) (lf 132507057627309) (lf 100067638165556)) (node (lf 10847144907794660253702) (lf 14832738501) (lf 16980549845) (lf 10847144907794660253702)) (node (lf 11745419407) (lf 123709622509721) (lf 3326217) (lf 11745419407))) (node (node (lf 1215997189231337478) (lf 16845873339) (lf 6778552356) (lf 3244399)) (node (lf 10805764239) (lf 15369543813) (lf 13503584177088541343790) (lf 123158187999296)) (node (lf 26391030841380) (lf 13893165199) (lf 16846119099) (lf 26391030841380)) (node (lf 62126769446929) (lf 68725718605909) (lf 3227941) (lf 62126769446929)))) (node (node (node (lf 2483101701) (lf 12282405043) (lf 53332690001999) (lf 3309885)) (node (lf 5704687621) (lf 139101174472877) (lf 9076870067985174806694) (lf 100065759117336)) (node (lf 1351717) (lf 15638077639) (lf 62129722499121) (lf 126458870415456)) (node (lf 1532079) (lf 132506252353741) (lf 1153061708850118878) (lf 1532079))) (node (node (lf 4764917767) (lf 3691307031) (lf 14967070935) (lf 3342663)) (node (lf 14429659287) (lf 1432213955031810094) (lf 68727060930637) (lf 1867876)) (node (lf 125906229502117) (lf 14631420108) (lf 2023669) (lf 125906229502117)) (node (lf 12684992653) (lf 134155184283844) (lf 1157563658807279808) (lf 12684992653))) (node (node (lf 10268778631) (lf 101717107875993) (lf 141302345474257) (lf 3293533)) (node (lf 101715631349911) (lf 1153027620096835744) (lf 1135039063399170220) (lf 138550545711156)) (node (lf 100616656707719) (lf 5436465223) (lf 16443416757) (lf 100616656707719)) (node (lf 1450033) (lf 14564368537) (lf 3211535) (lf 1450033))) (node (node (lf 13892722831) (lf 1548349) (lf 8707908163813707907236) (lf 3252619)) (node (lf 122056529363086) (lf 56630687883271) (lf 132507192058031) (lf 138551351017536)) (node (lf 97318121824421) (lf 1712209) (lf 8389361724) (lf 97318121824421)) (node (lf 106114751783081) (lf 68725718556749) (lf 3309863) (lf 106114751783081)))) (node (node (node (lf 565253) (lf 12282388627) (lf 69825364418639) (lf 3277119)) (node (lf 1237015) (lf 1135012671898730668) (lf 16175145191) (lf 125354526933016)) (node (lf 55528894308389) (lf 1044953874766020804) (lf 62129655382064) (lf 126459138850916)) (node (lf 4094042157) (lf 132506252353681) (lf 141304359002305) (lf 4094042157))) (node (node (lf 13355786375) (lf 100617327796375) (lf 17114587351) (lf 3260747)) (node (lf 12282159251) (lf 4362575921) (lf 13429734148748914294828) (lf 2080894)) (node (lf 1368103) (lf 7315529805) (lf 2056439) (lf 1368103)) (node (lf 3288719399) (lf 1108007568621101254) (lf 3227907) (lf 3288719399))) (node (node (lf 10268778629) (lf 106115288604825) (lf 9445746397716005126304) (lf 3318163)) (node (lf 972878684850667656) (lf 55531042086981) (lf 62129856897103) (lf 123157516910646)) (node (lf 127005875298439) (lf 7449731143) (lf 16577781975) (lf 127005875298439)) (node (lf 35737416605737) (lf 778331) (lf 3227925) (lf 35737416605737))) (node (node (lf 1771031555610981269512) (lf 35738221977645) (lf 1892455) (lf 92368640737296)) (node (lf 53328528744465) (lf 14430101703) (lf 140203773452495) (lf 125358553464916)) (node (lf 97318121808009) (lf 53331750395921) (lf 9445872513900345131196) (lf 97318121808009)) (node (lf 132504104607919) (lf 139103322218715) (lf 3260715) (lf 132504104607919)))) (node (node (node (lf 13221568645) (lf 4026966052) (lf 15101321435) (lf 3178821)) (node (lf 47832446984199) (lf 4362526767) (lf 132506789388457) (lf 139648178307096)) (node (lf 10773348923201055662084) (lf 1044953874766020744) (lf 141303419363537) (lf 139653412798566)) (node (lf 7315365933) (lf 185823505596500) (lf 141304224686305) (lf 7315365933))) (node (node (lf 1122313) (lf 9076626847213796245654) (lf 53332690051105) (lf 3244369)) (node (lf 14429642887) (lf 35738154827808) (lf 132507057823949) (lf 117659019165736)) (node (lf 56628540153895) (lf 6241755149) (lf 2056371) (lf 56628540153895)) (node (lf 7449468967) (lf 1108007568553853078) (lf 3326211) (lf 7449468967))) (node (node (lf 11342585993) (lf 864792845495894168) (lf 15436906723) (lf 3309933)) (node (lf 14698111123) (lf 15369609413) (lf 69826438291535) (lf 138550679928886)) (node (lf 1384489) (lf 14027448519) (lf 16980599003) (lf 1384489)) (node (lf 62126769446957) (lf 1126021967399051418) (lf 3277079) (lf 62126769446957))) (node (node (lf 7674638256168252850316) (lf 11658630518499585720364) (lf 6912786470) (lf 117657408552976)) (node (lf 12953329817) (lf 14430036103) (lf 1144046262788341966) (lf 139652204838996)) (node (lf 8560118009301034123400) (lf 15101206735) (lf 9445872510601273245884) (lf 8560118009301034123400)) (node (lf 106114751766673) (lf 139103322218701) (lf 3211569) (lf 106114751766673))))) (node (node (node (node (lf 1106053) (lf 132503030800529) (lf 1826911) (lf 3178813)) (node (lf 3556974597) (lf 139100906021045) (lf 8781695141208057757862) (lf 1245208)) (node (lf 106113677861009) (lf 1035945575865442438) (lf 62129856946257) (lf 138552827412566)) (node (lf 163831125229612) (lf 15101206733) (lf 1153061709118619886) (lf 163831125229612))) (node (node (lf 4764803079) (lf 1098981675319574692) (lf 15101321423) (lf 3211591)) (node (lf 118207768879251) (lf 1432179869768663086) (lf 68727060930661) (lf 1736788)) (node (lf 99517145063557) (lf 181425459019852) (lf 9445818464107209818288) (lf 99517145063557)) (node (lf 12684992677) (lf 120960776315076) (lf 1157564759124345024) (lf 12684992677))) (node (node (lf 9739988966106397196292) (lf 101717107974297) (lf 436900847076114464) (lf 3277139)) (node (lf 1677910025) (lf 869298094524989600) (lf 139104127590605) (lf 105565196386356)) (node (lf 10847144912193109417990) (lf 15906480325) (lf 16980549813) (lf 10847144912193109417990)) (node (lf 16040452263) (lf 14564384921) (lf 3178765) (lf 16040452263))) (node (node (lf 1216014783430647814) (lf 12550824091) (lf 59380406452260) (lf 3285391)) (node (lf 14966595735) (lf 125908377182341) (lf 13503584176538181550126) (lf 125357211287616)) (node (lf 22542538801160) (lf 16040845519) (lf 2072701) (lf 22542538801160)) (node (lf 91880723694654925561987088) (lf 53332555767885) (lf 3309861) (lf 91880723694654925561987088)))) (node (node (node (lf 4630585349) (lf 12550840499) (lf 69825498701911) (lf 3326269)) (node (lf 151736094490628) (lf 139100905971885) (lf 132506789404901) (lf 105563317338136)) (node (lf 29140078370853) (lf 14564253833) (lf 62129789829200) (lf 131956428636256)) (node (lf 12483674284) (lf 16175079633) (lf 1148555360443678942) (lf 12483674284))) (node (node (lf 4765048839) (lf 3691298838) (lf 17114587355) (lf 3162443)) (node (lf 100615582834823) (lf 1432213955031777326) (lf 68727060930605) (lf 1884262)) (node (lf 125906229436549) (lf 1679437) (lf 2056437) (lf 125906229436549)) (node (lf 15906349229) (lf 1761367) (lf 3162371) (lf 15906349229))) (node (node (lf 11342520455) (lf 106115288703145) (lf 9445746397716005191888) (lf 3162463)) (node (lf 828750302635278472) (lf 1153027619828400288) (lf 1135037413527748780) (lf 105565330604086)) (node (lf 127005875314855) (lf 6376005711) (lf 17114783975) (lf 127005875314855)) (node (lf 35737416622121) (lf 15101272217) (lf 3293455) (lf 35737416622121))) (node (node (lf 13892968591) (lf 35738222026805) (lf 9003056068993060733092) (lf 3187075)) (node (lf 122056529330318) (lf 1468220762757849094) (lf 140203907735759) (lf 139650862661696)) (node (lf 101716168335525) (lf 62128917192783) (lf 68726725247036) (lf 101716168335525)) (node (lf 97318524493969) (lf 12839366271999406669900) (lf 3162411) (lf 97318524493969)))) (node (node (node (lf 4630814725) (lf 12550824083) (lf 12913288357382577635406) (lf 3309887)) (node (lf 30238247673863) (lf 1135012671898681516) (lf 132506789404841) (lf 126454038577176)) (node (lf 55528088969221) (lf 972891882010476680) (lf 141303419363565) (lf 131956697071716)) (node (lf 7315267629) (lf 712789) (lf 141304358904033) (lf 7315267629))) (node (node (lf 11208351879) (lf 828762948696850582) (lf 17114587343) (lf 3293515)) (node (lf 14429642899) (lf 4362575905) (lf 13429788193594314162220) (lf 98967321215016)) (node (lf 30239724216359) (lf 6241755205) (lf 2023651) (lf 30239724216359)) (node (lf 401455) (lf 999917878962077846) (lf 3252619) (lf 401455))) (node (node (lf 11342520453) (lf 864792845495992488) (lf 9445746397715736690848) (lf 3178861)) (node (lf 7969822190145161576584) (lf 55531042021381) (lf 62129856897071) (lf 125356540198966)) (node (lf 819750800968704134) (lf 7449862223) (lf 16577781943) (lf 819750800968704134)) (node (lf 26941055115281) (lf 14967087323) (lf 3277077) (lf 26941055115281))) (node (node (lf 2951623176328392572936) (lf 68723839311925) (lf 61029808136231) (lf 98965710602256)) (node (lf 53330676293657) (lf 15503843527) (lf 140203773452463) (lf 126458065109076)) (node (lf 6789194545579406164104) (lf 62128917192721) (lf 9445872513900345000124) (lf 6789194545579406164104)) (node (lf 132503030849681) (lf 139103053766869) (lf 3309867) (lf 132503030849681)))) (node (node (node (lf 11074117765) (lf 846777897163571364) (lf 123710025162959) (lf 3195205)) (node (lf 1252047977019793414) (lf 8523358263) (lf 15638241449) (lf 1376296)) (node (lf 10773348927599370608644) (lf 1044953874766004360) (lf 141303419347121) (lf 138554572243056)) (node (lf 11879686309) (lf 1744981) (lf 141304224686273) (lf 11879686309))) (node (node (lf 13745036271623) (lf 1107986675685179542) (lf 53332689952801) (lf 3260753)) (node (lf 14429905047) (lf 106115557171377) (lf 132507057823917) (lf 131952670539816)) (node (lf 56627600613383) (lf 14027432133) (lf 1859763) (lf 56627600613383)) (node (lf 909359) (lf 14564384981) (lf 3350935) (lf 909359))) (node (node (lf 11342651529) (lf 864792845361676440) (lf 1876069) (lf 3342701)) (node (lf 14698373275) (lf 13758931077) (lf 69826438291503) (lf 139650191573046)) (node (lf 26940786663461) (lf 16040730831) (lf 16980598971) (lf 26940786663461)) (node (lf 35737416572945) (lf 1810525) (lf 3326231) (lf 35737416572945))) (node (node (lf 7674638256168252850312) (lf 11658900736126696767532) (lf 60480052314150) (lf 125353990062096)) (node (lf 15100813465) (lf 15503777927) (lf 1080995317645164718) (lf 123159664394326)) (node (lf 8560118009301034107016) (lf 16174948559) (lf 2089087) (lf 8560118009301034107016)) (node (lf 132504104607917) (lf 139103053717709) (lf 3244337) (lf 132504104607917))))) (node (node (node (node (lf 9798992004) (lf 132504104607889) (lf 53332690034775) (lf 3244349)) (node (lf 5704458245) (lf 106115557138605) (lf 9076843046387410583718) (lf 92369177608216)) (node (lf 123708011454617) (lf 14027382981) (lf 62129856946225) (lf 139652339056726)) (node (lf 1433773) (lf 16174948557) (lf 1153061709118619870) (lf 1433773))) (node (node (lf 1543626759) (lf 1098981675520925860) (lf 17114603743) (lf 3227975)) (node (lf 10268893319) (lf 11732696719620588355630) (lf 62129722662989) (lf 1753174)) (node (lf 125906229469349) (lf 1695949) (lf 9445818464106941382832) (lf 125906229469349)) (node (lf 11611185293) (lf 134155184308437) (lf 1157564759124213952) (lf 11611185293))) (node (node (lf 9740061023700435124228) (lf 106115288719529) (lf 53332622835744) (lf 3178845)) (node (lf 2214797321) (lf 1153027620096901296) (lf 139104127590573) (lf 126455917625396)) (node (lf 100617059377319) (lf 15906611405) (lf 16443547861) (lf 100617059377319)) (node (lf 16040452239) (lf 15101272277) (lf 3260685) (lf 16040452239))) (node (node (lf 9731956871) (lf 16845856923) (lf 9003074085041039229124) (lf 3309935)) (node (lf 87971266216078) (lf 1630279) (lf 140203907735783) (lf 126456722931776)) (node (lf 26391030841352) (lf 16040714383) (lf 8389492828) (lf 26391030841352)) (node (lf 91882494582086001678942224) (lf 68725987057749) (lf 3326245) (lf 91882494582086001678942224)))) (node (node (node (lf 4630618117) (lf 12148170899) (lf 69825498701903) (lf 3211583)) (node (lf 151738241974276) (lf 864795044787683500) (lf 15638257893) (lf 116558433779736)) (node (lf 55528357437477) (lf 14027366537) (lf 62129789829168) (lf 138553498501216)) (node (lf 1417261) (lf 15101206673) (lf 141304359002353) (lf 1417261))) (node (node (lf 10134560903) (lf 101717107957927) (lf 140202699579599) (lf 3195211)) (node (lf 118207768879239) (lf 1432213954629124142) (lf 68726792429645) (lf 1966192)) (node (lf 810742502202318980) (lf 5436448837) (lf 2007267) (lf 810742502202318980)) (node (lf 15906218125) (lf 6376054855) (lf 3187075) (lf 15906218125))) (node (node (lf 9731907717) (lf 106115288703129) (lf 8302034753247350751392) (lf 3211615)) (node (lf 972865490711134344) (lf 9445602263833815416992) (lf 1957999) (lf 116560447045686)) (node (lf 127004935774343) (lf 7449747535) (lf 17114783959) (lf 127004935774343)) (node (lf 62125695688745) (lf 6376104027) (lf 3178773) (lf 62125695688745))) (node (node (lf 927837190414786694) (lf 68723839311931) (lf 9003074083391570215076) (lf 3219847)) (node (lf 1318945) (lf 1468229558850871302) (lf 140203907735727) (lf 117661971955796)) (node (lf 128104984289447) (lf 53331750412305) (lf 141304224768189) (lf 128104984289447)) (node (lf 132503030849705) (lf 12839492372788973043788) (lf 3195179) (lf 132503030849705)))) (node (node (node (lf 9463472261) (lf 1482805) (lf 123710025195735) (lf 3326271)) (node (lf 47830433718279) (lf 4362559543) (lf 15638257833) (lf 131951596797976)) (node (lf 55528894341157) (lf 1044949476048404616) (lf 132507192107217) (lf 131956831289446)) (node (lf 4094009381) (lf 745557) (lf 141304358904001) (lf 4094009381))) (node (node (lf 11208417415) (lf 1107986675685277862) (lf 1843297) (lf 3342667)) (node (lf 118209782145171) (lf 4362477601) (lf 13429788191944442740780) (lf 100066832859176)) (node (lf 56628003282983) (lf 7315497029) (lf 2023603) (lf 56628003282983)) (node (lf 7449485359) (lf 1108007568621101206) (lf 3260675) (lf 7449485359))) (node (node (lf 92919001391241) (lf 864792845495992472) (lf 9445746396616225063072) (lf 3195245)) (node (lf 972878685320454280) (lf 1459212463857246212) (lf 69826572574799) (lf 126456051843126)) (node (lf 1035923583082487942) (lf 7449731087) (lf 16577650871) (lf 1035923583082487942)) (node (lf 62125695672361) (lf 16846135515) (lf 3162391) (lf 62125695672361))) (node (node (lf 7674566190327676371080) (lf 68723839311917) (lf 7382818886) (lf 100065222246416)) (node (lf 53330676293649) (lf 13893165191) (lf 131407143362735) (lf 131955623329876)) (node (lf 8560081976655523119240) (lf 12396644407632502292496) (lf 9445872513899808129212) (lf 8560081976655523119240)) (node (lf 106114751766697) (lf 123709890928845) (lf 3326251) (lf 106114751766697)))) (node (node (node (lf 13221798021) (lf 9002857885867424759972) (lf 140202833862871) (lf 3227973)) (node (lf 1252047979033059334) (lf 8523358255) (lf 16175145129) (lf 1474612)) (node (lf 99517413531813) (lf 647245) (lf 9445818464107210014928) (lf 139654083887216)) (node (lf 12685025453) (lf 761941) (lf 141304224555201) (lf 12685025453))) (node (node (lf 22541666164743) (lf 1107986125593821334) (lf 53332555735073) (lf 3293521)) (node (lf 118209782145159) (lf 141300197728433) (lf 139104396091597) (lf 138549740404776)) (node (lf 56628540203047) (lf 14832771277) (lf 1126035163149254834) (lf 56628540203047)) (node (lf 11879702695) (lf 119311441764505) (lf 3178761) (lf 11879702695))) (node (node (lf 1207006484530044932) (lf 499771) (lf 7248584772) (lf 3162479)) (node (lf 119859250946194) (lf 15369674949) (lf 13503584177088541540398) (lf 116561118134336)) (node (lf 26940786663433) (lf 14966972615) (lf 17114816731) (lf 26940786663433)) (node (lf 62126769446953) (lf 53332555817045) (lf 3178789) (lf 62126769446953))) (node (node (lf 7674638256168252833928) (lf 11658900734477227950124) (lf 131407143297191) (lf 126453501706256)) (node (lf 12953329809) (lf 127008023109831) (lf 1144046262788145326) (lf 125358687682646)) (node (lf 385069) (lf 14027448465) (lf 8523735135) (lf 385069)) (node (lf 132503030833297) (lf 1008927827197329612) (lf 3260721) (lf 132503030833297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8d611a85370479 0x87610e8531044d 0x15da113c20b0471 0x88211ec57b0a5a) (w 0x10bc1d94577849e 0x14bc238457b8a9e 0xa8c0c2446b88d6 0xc2d985b50be2)) (q (w 0x14dc29e848288e3 0x1c962a183a68e47 0x1c9e212841b0655 0x1ca62a185590ae1) (w 0x2ac395c54f076d 0x28405380068e5b 0x107417983b48e5f 0x1cce17083a88e63))) (q (q (w 0x15d239ac0fb01a9 0x18ba39bc5590b26 0x15642ba47398cde 0xa242a287368e77) (w 0x1cfe2a882388e7b 0x1d0635c849d0dc9 0x1b323a1c3cb0dbd 0x1ada3a2c6b90496)) (q (w 0x1d163a2824904a6 0x1a2c34382470d19 0xbe424347478e8a 0x1d2e17c83b88e93) (w 0x15ca3a6c2d90745 0x152c1d3474f8ab2 0x1d4e17d83b48ea3 0x6323aac7350d45)))) (q (q (q (w 0x14dc110411f823e 0x2762ec809c8eaf 0x1a722ecc1f70319 0xb641d2475984a6) (w 0xf7425185788eb7 0x111620284448ebb 0x18d23afc4b90479 0x61419285f50ca6)) (q (w 0x1d8e277818c8ec3 0x8823b2c2830516 0xd5c2c04767841e 0x1da617d800686af) (w 0x17da3b5c0fb0599 0x8d22fbc1850b7a 0xa24163476d8296 0x1dc62ae818c8edf))) (q (q (w 0xc6a396c4330e59 0x177219ec319067a 0x51c11a45dd8b7a 0x1dd6251823c8ee7) (w 0xed23bbc4170ea5 0x12e428f47798842 0x1df62ad83da8ef7 0x6123bfc3fb0899)) (q (w 0x109c22a45f58bea 0xd84280478181fa 0x1e1610182cc8f07 0x1e1e05680a3000d) (w 0x33a3c4c3d70a7d 0xf742b5478b80b2 0x1e3e0f182ba8f1b 0x19823c8c2df08d9))))) (q (q (q (q (w 0x1e4e27083250e72 0x16ca3cac5590b05 0xc2f887978cd6 0x11b40d484ca8f33) (w 0xa340c6479b88ce 0x1e5c318479d850a 0x119a3cbc3250006 0x157429f479f898a)) (q (w 0x16f42dd4215842a 0x16f610780828b77 0xc942e2866d0c59 0x84429f47a180be) (w 0x1e9608981628f47 0x118a3d3c2110319 0x129436c47a98226 0x130c19547ab8daa))) (q (q (w 0x1eb6293852106b6 0x133429381a30a3d 0x15840c644cd8a3e 0x1ec613a82ba8f5f) (w 0x15a23d9c0990761 0x24c06447b5895a 0x1ee61ba84468f6f 0xa3ddc36b0891)) (q (w 0x3222d9c5b50b66 0x17dc33445b58086 0x1efe19b85668f7b 0x5443d3c7a70471) (w 0x1f0e105821e8f83 0x6123ccc7990309 0x18c419245f18be2 0x1f16140818c8c63)))) (q (q (q (w 0x8823e3c1df0f49 0x22434f47c9834a 0x1f3607a86a28f97 0x16b62d785ad0005) (w 0x16322d7c0930761 0x101422147cf885a 0x1f4e04a80c88fa3 0x1612134c21104d1)) (q (w 0x3fc33d47d58ab2 0x1f661ee83a68faf 0x159a172c2e508d9 0x84c29f47db894a) (w 0x1b340a686b88fbb 0x1f860ef86ae8fbf 0x14fa02bc05700f9 0x15a2132c26704ca))) (q (q (w 0x193a133c4ad04f2 0x193e20a83250e72 0x1ba39cc5610b19 0x77415d406f8386) (w 0x1f1614387c48387 0xa5202bc20500ad 0x114a102c2910312 0x113a148c3dd01de)) (q (w 0xb441d242958842 0x149c1a0852088a7 0x14ec0ce821e8a43 0x16023f1c1a30ae6) (w 0x105c1d947e589a2 0x1876337861c8fcf 0x42c10e47e98c72 0x1fb61b084fe8fd7)))))) (q (q (q (q (q (w 0x1fbe26d84dd0ec1 0x11e23f8c3d901bd 0xe1422b47f389a2 0x11523fbc3fb0feb) (w 0x12942b447f98842 0x133c173848a8ff7 0x1ff625284648917 0x7223ffc3dd0749)) (q (w 0x54411b480180d2 0x2016173847a9007 0x118a403c551046d 0x12e42b9480985a2) (w 0xce01984869017 0x2036297853d043d 0x203e297853d0445 0x1f122ddc5bb0005))) (q (q (w 0x62c149481183e6 0x152409682229027 0x200e2aa8802902b 0xc6a40bc555044d) (w 0x1f24111481985fa 0x206e20f872a8f93 0x1faa40ec4d10a1d 0x133c2c647eb84d6)) (q (w 0x20860df8234903f 0xda2411c551044d 0x1ebc2c2482580d6 0x20a616f8130904f) (w 0x20ae38b81e10cfd 0x20b61c684930635 0xe9a417c1030599 0xb6c233483187f2)))) (q (q (q (w 0x7043d748338976 0xa2c141818c906b 0x20dc0e087d4906f 0x208641082cc9073) (w 0x1eba41dc2fd1059 0x20f62c5858709de 0x20fe10580a90e7d 0xb22420c54d1079)) (q (w 0x161a421c2cd1022 0xa2416448458f5e 0x1624299858a908f 0x740d381308b13) (w 0x1be01a806e8b17 0x208a398c3c10e61 0x91441f48238482 0x1db605c876c907f))) (q (q (w 0xb923c8c5470f21 0x152c1d442e58a8e 0x1f8e14687e29093 0xd5a3e0c5550f81) (w 0xafc41c43578826 0x16e62dc8002857f 0xa2d8c5b10005 0x17b40c240038b6e)) (q (w 0x17b62f781848b6f 0xc920c2c5f30309 0x18bc19245ef8c5a 0x18b631983248be7) (w 0xc92317c6350649 0x19141cd43258c6e 0xe6e321839a8c67 0x175a2e4c66d0b91))))) (q (q (q (q (w 0x19b432645d78cda 0x18de336865e8c6b 0x17ba2dbc66d0b6d 0x19b41cd45ef8cda) (w 0x174633785d08737 0x195a2f0c66f0bc1 0x19bc2d846438cde 0x17b633785ec8b63)) (q (w 0x17022f9c66f0be5 0x19ac2e945c18cd6 0x178e33585e28ba7 0x187a2f4c66b0bd1) (w 0x19ac313461f8cd6 0x188633286208c4f 0x17fa2e3c6650b8d 0x199431e45ff8cca))) (q (q (w 0xe33280028c7b 0x18b20c2c6650309 0x194c2e6462d8cca 0x18a632986288b9b) (w 0x192a31fc6530c7d 0x194c2dc46458ca6 0x18be329862e8b73 0x179a30bc6190c2d)) (q (w 0x18642e145e78c32 0x183630c860c8b87 0x1db2301c6190c05 0x15143f14619848e) (w 0x19363e082348c97 0x1192329c24d0edd 0x44c10d46578226 0x199617080068cbf)))) (q (q (q (w 0x1ac2335c5431061 0x64098466d84ea 0xc72337c2230f92 0x1db624c838d05c6) (w 0x5343b7c555090d 0x20c60d685748fc7 0xa4c11048398992 0x212e29d85610f92)) (q (w 0x118c0ca83370ec1 0x1344363484d88c2 0x494111484f8d92 0x212e296884a90a3) (w 0x20d241cc8390ae1 0xb242c38589033e 0x67e2a78433059a 0xeaa15fc2bf0599))) (q (q (w 0xafc164483585a2 0x214e30d82d6857f 0x112242ac3970f2d 0x97c3b0485786e2) (w 0xd1c0d484c890b3 0x15cc2ba821f10b7 0x1dc242ec5330a6e 0x1dc611e85750346)) (q (w 0x217e09b813d0f31 0x143a430c5590b0d 0x58a431c4a3099e 0x1f0c11b810b0266) (w 0x181413f48658416 0x83411048678b6e 0x7ec0f8818c90d3 0x5a401d807e90d7))))))) (q (q (q (q (q (q (w 0x162e0ad810b0b16 0x1344436c13b08f1 0xdb41b8832490df 0x4d4150879890e3) (w 0x59c08781150272 0x21c2439c0c702d2 0x14242c048758b76 0x143243cc43d10ef)) (q (w 0x10242bf862f094e 0x17d443c8441081e 0x10242c048798542 0x27a43dc50910e2) (w 0x144a2edc0030bb6 0xaba3aec4490eba 0x59a43ec5ed0c1e 0x160a43fc0c90456))) (q (q (w 0x143c22184cf080a 0x1d3c2ba84a307ba 0x1182440c54f0ab2 0x111a441c50702ba) (w 0xaea442c5110afe 0x21cc355488783be 0x222e09c87989113 0x5a40b3810f022a)) (q (w 0x90444486a0911b 0x22464358676911f 0x2244449c55710c9 0x21a41628889112b) (w 0x151407780f3111e 0x21c01f8854911f 0xa84151888d112f 0x2266442837106da)))) (q (q (q (w 0x176a44dc88f0d56 0x3240b380870052 0x227e12086a0913b 0x21a444a48a1858a) (w 0x224c35042c18582 0xdd416088a10586 0x223c44d8545110a 0x4e442a42c18d4a)) (q (w 0xdc40638167010e 0x164c35942c386da 0x155c1208864911f 0xb06160888e90cb) (w 0x224e317865b096d 0x32404380950b75 0x10401f85ba912b 0x103c192489b912a))) (q (q (w 0x21c4224844707ca 0x2f411c48a39136 0x22962ab820b0482 0x88244cc8731131) (w 0x1b44453c20b0482 0xb0438386ff1132 0xb062c986a50a8a 0xdc41b6889710fd)) (q (w 0xb2244cc889110a 0x110a44fc0ef113e 0x16ca454c3df0812 0x18c444e8041007e) (w 0x22ae454837106da 0xb0444c889f110a 0x10cc43048858d4a 0x1aca456c54f1133))))) (q (q (q (q (w 0xb0c28984a30e9e 0x153c43048af8a8a 0x1014459c6b31163 0x22d643883df0886) (w 0x112428983dd0ee9 0x22de44d88b48eeb 0xab244fc8af113d 0x185c0c1c2a90306)) (q (w 0x227c3ba88b5116e 0x156435942a98562 0x1f442c442ad8aea 0x15642ba83dd0586) (w 0x128c28784cf0a26 0x1f0a44fc5450e9e 0x6a444f86d10482 0x1d3c2ba83470992))) (q (q (w 0x221415487070ab2 0xb0435285450a06 0x15cc1a384c88553 0x163426785108583) (w 0x59a161c5590586 0x8fc0998885818e 0x1b3444fc20b017a 0x1b842a784330586)) (q (w 0xe5c43842c381ea 0x163245ac89b115f 0x225c44e48b98866 0x1d741b68371116a) (w 0xaa42a285590586 0x155c44f42c38d4a 0x1b8437688890d9a 0x22a4359488981ea)))) (q (q (q (w 0x1dd244bc89b10e2 0x1dd444b86b31156 0x10dc16185a91112 0xaa615486a50a06) (w 0x215a161c4a90a1d 0x21cc359477587ca 0x222605a800690e7 0x21cc35548978176)) (q (w 0x21cc43286a090e7 0x164c45648738a8a 0x1a9c3e68873113f 0x15fc16185f690e7) (w 0x102419282a30542 0x112442b844306da 0x1aac1de83a707ba 0x4c2161c5450d66))) (q (q (w 0xb5c2324857833a 0x1f0c435858a9157 0x19c4350824110d2 0x118408a82d68b17) (w 0xdd42c548b588be 0xaa443982c306d6 0x191c1f7458b8a8a 0xd541e788bb8bde)) (q (w 0x111c28985110672 0x22f61ce85650892 0x162c07f88650ced 0x21cc16188bd06ea) (w 0x2202161c5450552 0x21cc2a282c30b26 0x162e14e86a28587 0x1fcc35648658d66)))))) (q (q (q (q (q (w 0xee411f82f90266 0x155c10580bd077a 0xaa443286b30d42 0x66c43347f38586) (w 0xa6c2c684cf0a1e 0x10cc35182bb052e 0x15642b282170a9e 0x22f605e83b69103)) (q (w 0x10cc35088bf877a 0x11ea440c8810a9e 0x22043f948c18276 0x1a9c15488730586) (w 0xb0e1a385748553 0x1d322bdc2f30af5 0x10a419547f387fa 0x9ac15d86a290e7))) (q (q (w 0xaa615482890f9a 0xc94440c4d70b01 0x17dc1f283df0876 0x1ab2461c2a110f2) (w 0x73c46148c585f2 0x4e411648c383ae 0x230e46186aa918f 0x2182464c5930595)) (q (w 0x23362a788cb8b26 0x1aca467c71b0dce 0x234607787cd1192 0x230438d8433119d) (w 0x1432467c2e705f2 0x72c46848d38946 0x90416248c39186 0x235e120823891ab)))) (q (q (q (w 0x1f3446cc8a50d41 0x1c1a461c8c311b7 0x230c35348c99192 0x1f32461c6a50552) (w 0x2282461c8c30512 0x77c35188a18396 0x3fc452867691bb 0x1aca470c1e111bf)) (q (w 0x23961ee88e38e6e 0x237447081df0d45 0x228e45488a291bb 0x23862a288e50891) (w 0x23843598593116d 0x23740ef86a31146 0x22de46186a50552 0x23760e588d50da1))) (q (q (w 0x72c46e88a31191 0x19ec07f81df0dc2 0x77c0f088b70dc2 0x228e46186a50552) (w 0x228c45bc2890d45 0x21e2451c2a903be 0x72c46881cf03ae 0x230e04a85b290f3)) (q (w 0xcd422f48c9845a 0x2322470c4a711bb 0x22aa472c165022a 0x220c472804102c2) (w 0x23842c0861f0a0e 0x21e421d82a10be2 0x1aac46a86a111a2 0x73c0e580ef0f9a))))) (q (q (q (q (w 0x228c1ce82a903ae 0x220e1de83b690f3 0x22fa43bc877088d 0x21de2ab8877080a) (w 0x155c05e84331105 0x23461de83a69157 0x151422488d587ba 0x21ec15085f691c3)) (q (w 0x75c0e788e110f7 0xef446783b291cb 0x101446a8442919f 0x1c6a467c545119e) (w 0x233c2a7855310da 0x2394467c8e10a12 0x1bb2450c1df1142 0x77c36688771156))) (q (q (w 0x1f663ec844890ef 0x1b9c17c88730765 0x15ec3ec850910da 0x239446ac6ed0a9e) (w 0x22841de87f310ee 0xaa4353854503be 0x21da450c8791146 0x2394470c1e111be)) (q (w 0x23840ef88ce91cb 0x1f5c37048cf91ca 0x78443c88a1119e 0x1f5e45182a903be) (w 0x75c0e7887b0fb1 0x21dc1de87f311aa 0x1f5c14486e10f9a 0xaa40ef85451146)))) (q (q (q (w 0x1d4e05d87528553 0x117a3ebc3e70acd 0x3bc16547d9894a 0x21e61f3844890ef) (w 0x9ea3ebc4a50fad 0x118243dc5b70c0a 0x97c43d48a1894a 0x1ac43eb86aa9147)) (q (w 0x77c45187fa8faf 0x1be437981d7039e 0x228e15482170fae 0xaac467c1850c25) (w 0x1f5a470c25f11ab 0x186c45a47d78552 0xdc42b383e10bde 0x1bcc252851306da))) (q (q (w 0x228c15487d70df2 0x1f5e1de87508c37 0x1ac4252856707ba 0xaa630d82a90d56) (w 0x5a4232804105ad 0x228e21883b48c37 0x1a9a472c54f0b19 0x152c39942a98552)) (q (w 0x135409b84788e67 0x17ec15085ec826f 0x164c3a748e783d2 0x167414482ca91d3) (w 0x23ae07786af0f9a 0xe5c2f748ed8396 0xccc1a684b50caa 0x1ac2477c4490886)))))))) (q (q (q (q (q (q (q (w 0x23b60ca88ef11da 0x96a477c59d1161 0x23c610e82250416 0xfc064802902c9) (w 0xc9444d88d891e7 0x1abc2ce88b31152 0x18e2459c34d080a 0x1a8a47ac3790be6)) (q (w 0x23e647a88f783ba 0x1abc458c58f1161 0x22cc47c88a90d66 0x11242218405069a) (w 0x117c16981cb11d6 0x22ce35882a911da 0x7a425a86430bf5 0x23e60ca833311db))) (q (q (w 0x23ee2f786550969 0x59247ec1950666 0x167416548ff8082 0x240e47586b09203) (w 0xb2a482c19511f5 0x13842c049078b2e 0x7a42db85f89213 0x243600984649217)) (q (w 0x240e0e582a91205 0x239a480c9010db1 0x23d419784650322 0x24460da88f9121f) (w 0x240615881cb1202 0x2294480891111bd 0xeca480c2890562 0x2402488c55305f2)))) (q (q (q (w 0x12d2480c34d0812 0x190c45a84b5832a 0x190e1bc86390c3a 0x6440da85ff03d1) (w 0xccc20a84650ca2 0xd343218321065e 0xcaa328c9010562 0xed41fa890185e6)) (q (w 0x1b3c1de87f3074e 0x16ec31149138a8a 0x1e5a48ac01305ae 0x23ec48a8465022a) (w 0x1aca47dc409012a 0xa242a284a311d2 0x16b42e78090922f 0x245423281151233))) (q (q (w 0x244c04a88fb122e 0xdcc0648093114e 0xa24328804303aa 0x110c1a68405042e) (w 0x2002328c5450892 0x117a400c4eb02a2 0x246e19789178666 0x155c489491d91ea)) (q (w 0x1b7c04988fb1106 0x7740ea83730192 0x1014204891d0086 0x163c3ca4913869a) (w 0x1b742a984e7123b 0x218248fc6d90dae 0x220c37b86fb0b1e 0x190a490c557017a))))) (q (q (q (q (w 0x8b2491c91b069a 0x24320afc0c902be 0x153c441490d822a 0x32436f86ed0126) (w 0x244c491804303ba 0x112445982a90ca2 0x19464818443080a 0x23be36e88ef0db1)) (q (w 0xc92489c5d50121 0x1776479809f0bba 0x248e38d81510f39 0x1b9a492c1c50f39) (w 0x1e5426784e710da 0x1ba4376858f0a9e 0x16e414b85f48f2b 0xdcc47d80c8924f))) (q (q (w 0xd34487804303aa 0x229436d81b50812 0xd3420488fd0562 0x1b6c2ab88be91f7) (w 0x101447d86eb053a 0xa1c41e48bf8df2 0xa1e2cb8241058e 0x23ee441809302bd)) (q (w 0x1ccc05f80b7000d 0x153c36d83bd1106 0x153c47d84050e42 0x194437c88bf0e42) (w 0x240c2248443080a 0xc9205bc2a91166 0x64c25781e90c06 0x10242078567036a)))) (q (q (q (w 0x65447040bf8ad6 0x2fc2b381b50ad6 0x216205fc0f501e6 0x15ac328c193036a) (w 0xd342b384af0812 0x64c2b648b38892 0x117a47dc4b1117f 0x15aa169c4af05a6)) (q (w 0xe5c32748fd84de 0x243e07f89069207 0xde2494c4af0acd 0xf4c32747e98fd2) (w 0x11241a688b31252 0x2fe05b82a9017e 0x15ac0da825f1215 0x22ce21986ec87a7))) (q (q (w 0x110c07a80f307a5 0xaa405b88fb017e 0x2fe48f86da816f 0x11e21e9c02b08f5) (w 0x57a0dbc1b70366 0x7a42fd85b1012a 0x1e563ca86ea91f7 0x242e12087c50439)) (q (w 0x247e1a8835508ed 0x1ac2495c1150b75 0xa24453492d8512 0xf4a498c545125f) (w 0x22b437643d38052 0x24b416548ad8dd6 0x7a40c082aa9267 0x17f60da86110bfa)))))) (q (q (q (q (q (w 0x12d249ac32f05ad 0x24d423289378666 0x16cc2dd86590c46 0x24ee21987209273) (w 0x19742d6892b11fd 0x1e7411248ff8caa 0x82c48586eb0a8a 0x151414487c29217)) (q (w 0x208c39047c38482 0xc841bc47c38f86 0x13bc3ea43218646 0x1f0c37586e90dda) (w 0x10bc19547c39216 0x1d3c47783d5068e 0x1b742a282890e6e 0x1b62477c6db0d9a))) (q (q (w 0x24f636d86cd0b3a 0x17442f983e50121 0x242c0d881e90bf6 0x85c0858191022a) (w 0xcd419c84648ba3 0x7a40c082a49217 0xc943098603036a 0xf3c2e8890b0c5a)) (q (w 0xcec3d045d1881e 0x4542ed802700ea 0x180c48585dc8c07 0x174402181d50192) (w 0x10ec21c83cf081e 0xe7c1e8839a83ab 0x17460ca88ec873f 0x17762ab80bd047d)))) (q (q (q (w 0xe7e0f4839f0bf1 0x23e423081b50322 0x23da301c447036a 0x24c2ab82270482) (w 0x180c3d0c0430192 0x2dc49e81d511b6 0x2542d848ed8552 0x7a406485fb11ef)) (q (w 0x24f60c88161022a 0x24fe485890508c1 0x19403a833b00bd 0x16c42d685cb0b8a) (w 0x45449e80c9012a 0x103c49f819102c2 0xcee21d8439079e 0x17ec47b815d0459))) (q (q (w 0x17160c8811503d2 0xfbc324862105ad 0x242c2e884608b97 0x17160da80f30b8a) (w 0x6d447c893d08c1 0x18861d0845e8ba3 0x188c49b88b5916a 0xcc40ae892b11fe)) (q (w 0x23e6115816491ef 0x32447bc09511ee 0x171422385d10086 0xaa447681b50676) (w 0x171446d45d1816e 0xb2a2e2c0b70552 0x1b6c366828911be 0xcea46fc1cb03aa))))) (q (q (q (q (w 0x42c479433b836a 0x14ec48682250bb6 0x32411e85750946 0x1b3402185450512) (w 0xcec0ea88df0db6 0x14ec2ba41d587ba 0x1514144833b844a 0x1e8436d86cd11bf)) (q (w 0x11941d089388f43 0x175c04f48ed921a 0x23cc47689370caa 0x3241ee87a10216) (w 0x10c06488f70086 0xaa40ea84470c06 0x27e2e285d1016e 0x1d840c283e51225))) (q (q (w 0x73410b81150532 0x61620783cf03a6 0x242c0eac2990ec1 0xf3c20781850ba3) (w 0x27c0e981cd016e 0x12d42fb865c830b 0x17dc31188b48baf 0x74c0e682990bae)) (q (w 0x175e07a84470662 0x175a301c34f0b01 0x27c05b82a9030a 0x6163eb86f8813f) (w 0x175e2c785930dd1 0x175c376859d0e3d 0x1bac2cb87208baf 0x22b22ebc5d70e3a)))) (q (q (q (w 0x1e862eb88ef114a 0x175c47785570f85 0x151419d47b78f6e 0x1f0e27385888677) (w 0x1c7439087191276 0x1e564598794915b 0x22b42c484cf10d9 0x1e5446f87211276)) (q (w 0xf7408581610f6e 0xe842e547958bae 0x1ede47c815e8b97 0x12d423283a11231) (w 0x23ea32cc5b30cb2 0x184c0da82ab0302 0x1edc02080430006 0x17143ca87a111e6))) (q (q (w 0x171615480b7013e 0x184e359858f0d5d 0x139c24983910a45 0x1c7439086810e32) (w 0x184e0e584a30c26 0x124c3cac2f90901 0x24840c247a189ce 0xf7405f86130c42)) (q (w 0x1b742c786d8830b 0x248c49288b88c27 0x184c2ab820b047e 0xac42a288f10ade) (w 0x1b7421980be8adf 0x248c49287d4817f 0x22b4105833b047e 0x176c1e980bf0aae))))))) (q (q (q (q (q (q (w 0x24ec0c240bf8126 0x24c2ed83d30ade 0xaa40ad80c1017e 0x77404f80b707ba) (w 0x58406481150216 0x118204fc5c501ea 0x23cc2dd865d096a 0x118a05fc0f51216)) (q (w 0x27c05f81858026 0x27e2e280b70552 0x2fe2a7858f1131 0x249a2b7c2970be1) (w 0x58408a80c9012a 0x19622edc1d3039a 0x190c22346139216 0x19141f78323079e))) (q (q (w 0x4c23284b50cb6 0x23cc4858613010e 0xaa410b809f0bb6 0x17140ee80f5016e) (w 0x6d4079839e8027 0xdbc484409f8322 0x17c0f480750872 0x175431b85c70bfe)) (q (w 0x24401383d30b9e 0x45404f80c91232 0xfa41f3819102c2 0x61448c4027836a) (w 0x111a03ac8f300bf 0x15a204fc40f0c06 0x236a0b0c4b10326 0x1d40da80f311ce)))) (q (q (q (w 0x5841f38217004e 0x2442f785ce804f 0x3d404f85d1022a 0xfa41f38217004e) (w 0x9e0b081b507c2 0x235a03ac2f106b1 0xe6c2e741858416 0xf9c1f082170122)) (q (w 0x220c3524091822a 0xe6e00f800685e3 0x23cc1f3821700bd 0x1f5c367405f81ea) (w 0x246402088f8873f 0x24402f415f82be 0x1a8a02fc0b70026 0x23cc0af44b591b2))) (q (q (w 0x1d20afc3e7042e 0x4e409d806309be 0x8b42f985c90c6e 0x7a431385fb0bf2) (w 0x58406181b50bfa 0x57c079843f0876 0x9c048805f096a 0x2dc00983e907c2)) (q (w 0x1f4a009c6ab0552 0x440b24027807e 0x18e0ca88be80bf 0x17b4307809f055d) (w 0x139c2d540758ec2 0xbc2048c5870b1a 0x2f4359854f0866 0x97c1cf8075053e))))) (q (q (q (q (w 0xfa41f082bb04ee 0x66c230407587ba 0x219a0afc10f016f 0xaec0af82bb04be) (w 0x454020816882c3 0xf3c190844685e3 0xcc420a84468643 0x191419083ef063e)) (q (w 0x182430586350c7a 0x1d2a1cfc27f0c0a 0x10c1cf4415877a 0x5fc14f81b902ce) (w 0x58415d825f042e 0x1e6203ac21700ea 0x137e13b816185e2 0x187431c83210b95))) (q (q (w 0x66c232890b0c36 0x137c1cf82f1021e 0x21fc14d829d0086 0x97c10b8075004e) (w 0x57c43340758576 0x57e10b83e704be 0x2274302803f0b59 0x85c0af817f04fe)) (q (w 0xf9c17882bb04be 0x57e154801300ea 0x43c0cd83a108c9 0x9c001860904fe) (w 0xbc403a83e702be 0xaa410b82bb04be 0xa448c40038026 0x12d203ac1670192)))) (q (q (q (w 0x2344352415f8006 0x152c352432187ba 0x27c31843218642 0x24b435887370d66) (w 0xe7e04380270b66 0x1a8c1cf85450d61 0xf9c1f283df02be 0xe1ee80030642)) (q (w 0x19c42ce82071265 0x3bc07986b10d5e 0xc19083e70f9a 0x10141da40038552) (w 0xc86085846482bf 0xe7e1bc85b30c75 0x57a25ac03f0086 0x21520afc09305ce))) (q (q (w 0x12d406481670052 0x110c48d834d010e 0xc00982a90892 0x19603280728053) (w 0x2232039c1ff0a49 0x59c09a856b04be 0x1fa225ac0c711b6 0x1d226fc935065e)) (q (w 0xd341cf4075842e 0x10c26f803f122e 0x1d21cfc2f1069a 0x1124221839f05e2) (w 0x1d600180130552 0xe7e1d483430801 0x1ca014c02900e9 0x1f340144073899e)))))) (q (q (q (q (q (w 0x19c410388ea80eb 0x3cc25a86b10d5e 0xaa4001802900ea 0x163c39d40038026) (w 0x1aaa014c5450027 0xccc2b340038006 0x18bc32d84b280eb 0x12d61f384428553)) (q (w 0x120a26fc3330ec1 0x17d22e2c49309ce 0x120a2e3c1cd03a6 0x1a9a2e4c4eb02a2) (w 0x7f441e40038006 0xa1e2cb8551050e 0x16322e5c241058d 0x165c41e45d18a72))) (q (q (w 0x7f40f988268bab 0x3fc16545db8b2e 0x17f62ce85f3840e 0x4ec436835308f5) (w 0x124c27385208bff 0x18262cb84e70bb6 0x1e2305c3bd1221 0xed203fc07f01c6)) (q (w 0x184e04980e385ce 0x15ca194c3290801 0x43c23244018aba 0x160c29c8480821f) (w 0x103c204862e8c37 0x103c20486308c3b 0x10ac218832a8c43 0x18de05e873e8c6b)))) (q (q (q (w 0x112231cc4a50a25 0x7cc0c6437386e6 0xb9c1dd41fd83fa 0x9dc15d463b8126) (w 0x190e17c83b48c7b 0x6e18d801b0625 0x133231bc20b0c6d 0xff439444cd89da)) (q (w 0x13bc2c244bf897e 0x1cee48f84468cb3 0x8b23dbc02d05d9 0x16e446187d38282) (w 0x11da3ebc5f50be2 0x1cec1a5c34f0696 0x1f400b807a8e77 0x7660ec82ba8fd3))) (q (q (w 0xeca413c147046d 0x153c3d0487f8852 0x223613a85688f43 0x19562db86550965) (w 0x1ec03e801700c1 0x10941bd8454802f 0x227620d80e89133 0x1f52456c04b000d)) (q (w 0x154415f48b38aa2 0xa0c0fe82cc857f 0x139c2ed48b58592 0x9ac3c645db8a9a) (w 0xce01880328f1b 0x34a45cc4bb0a51 0xeda45fc23b0062 0x146447448d78162))))) (q (q (q (q (w 0x1f542778837058e 0xafe2c982be8a33 0x22d246cc5930fa9 0xdd422448b58b3a) (w 0x239e050800691b7 0x1f4209fc13f08f1 0xbc06b47d181de 0xb84414402f81a2)) (q (w 0x23ae3e481309053 0x882476c0ef0885 0x2e400348ef8a96 0x20a41d248f38166) (w 0x23e601b815691ef 0x16ea47dc1cb0a1d 0xd5c1ac48ff812e 0xd663dd831686af))) (q (q (w 0x24261e382df0745 0x23de11183c711ed 0x110a489c1bf02ad 0xaea48bc3e1080e) (w 0x14fa48fc27700c6 0x83c1cd492188b2 0x248e1d5821d0442 0x3b2495c4ef0b11)) (q (w 0x1d42496c589038e 0xf0422649338792 0x4b41124937871a 0x13cc17a84809273) (w 0x139c2c1493d8a9a 0xefc396493f8a9a 0x250e1c0832a9283 0x108e27684230b11)))) (q (q (q (w 0xee23c0c5950f01 0x3ec06b49458aa6 0x1d2e2a9874a928f 0x16224a4c2df0751) (w 0x2536276894b886a 0x15042ac828b0ae5 0x178c08d494f898e 0x254e22c879092a3)) (q (w 0x110a4aac2df08d5 0x3e43c5495781ea 0xe7e1cf83a68f17 0xeda4acc10108a9) (w 0xed201cc3b30072 0x322180c0bb0602 0x151c4a4495b8132 0xef42a187f29293))) (q (q (w 0x23b61ee88ec8fe7 0xc524aec4210ea5 0x14a24afc38505b6 0xb7c1d249618406) (w 0x1cc43bb832a92c7 0x100625c84008eef 0x1dda3b6c0530ed9 0x12c05782fb12be)) (q (w 0x257e212844e8eef 0x202a3bec4170ef9 0x41c22a480b8a82 0x1ed613b87b492cb) (w 0x14424acc42712b1 0x9d410d496783be 0x25ae02e866e92d3 0x181a4b6c37d0a4d))))))))) (q (q (q (q (q (q (q (q (w 0xbd418d496f8ba6 0x258e1e5896292e3 0xc724b9c42b076d 0x2b445f4975871a) (w 0x25de12488b4917f 0x156425c858f0ae1 0x15442c649798a82 0x25f62a5822292f7)) (q (w 0x25fe10585490445 0x34a4c0c05d01a9 0x17a40a2496b92d6 0x69e0d3812e9307) (w 0x8824c2c551047d 0x49c4bf49878486 0x13c18a49898486 0xc9c1c084cc809f))) (q (q (w 0xa6c49343158b2a 0x13360e084fe8703 0x87e093820d043d 0x8da2ecc1eb0bb1) (w 0x153424049278aaa 0x10562a984148903 0x12223d1c5550f45 0x1d824c5c4e70a9a)) (q (w 0x20924c6c2a10546 0x40c0cf482586fe 0xf9c2b5419f8b32 0x68c0d7807a931f) (w 0x1df61f9877c835f 0x26461bd83850655 0x21fa4c9c0a90469 0x9e42b5487f8a9e)))) (q (q (q (w 0x1741e580d6932b 0x266602c80cc932f 0x46a3a6c3f70e99 0x16e42f1809b118e) (w 0x13f24cdc5f50be2 0x21420e3c1c706ce 0xef439948518a96 0x1cce1e58732933b)) (q (w 0x1f524cfc3bd1291 0x15e24d0c4e70a9a 0xaec1ee84a304d6 0xdd407b84490a26) (w 0x11643ca49a383c6 0x18ce31686328f2b 0x269626784050b11 0x16024d3c1070599))) (q (q (w 0x12cc2b449a9881a 0x1524140821e9357 0x30c1d8421f849a 0x26b616f83aa8503) (w 0x13b44b649af8a8e 0x26c605480cc92db 0xb1a4d9c05d0199 0x36404149b584d6)) (q (w 0x36620684428107 0x255a4dbc33107dd 0xf1c22b4957881a 0x122c2c049b9871a) (w 0x8dc049853d0762 0x1034245c555046a 0x26f60d184c89377 0x1d2a4dfc0f50575))))) (q (q (q (q (w 0xf044ae49c1814a 0x253e2c9894e92bb 0x25224d0c58f1341 0xf144e049c38796) (w 0x243e103890e9383 0x1002484c5471211 0xf343b644018a82 0x1c961fa87248edb)) (q (w 0x212a4e2c3c70cd5 0xf143bb484b8ab2 0x194e2c986528eef 0x21724e3c2411085) (w 0x1534304485d8a56 0x1d5e29587568c13 0x248a421c5971085 0xc9c19449238a96))) (q (q (w 0x27260ed863c8653 0x1462048c54d0121 0x1f2447b45198b2e 0x121429a848891ef) (w 0x12261988928890b 0x1462494c3eb00e9 0x152c47b45198a8a 0xf7c1f2832491ef)) (q (w 0x273605e86cc9397 0x6d412f83d30f31 0x4ec11681630436 0x58c0c9821a939f) (w 0x594004813b139e 0x8b24e7c1130276 0xd1411e49d18276 0x27562a8886093a7)))) (q (q (q (w 0x275e1f983fb0655 0x27661c683c70899 0xe9a4edc2e90f2d 0x277e1d589dd8612) (w 0x2324f0c1bb09c9 0x4724f1c5ad0b9e 0x26411649e58322 0x152c475897c93cf)) (q (w 0x27a608380d691d7 0x10b419549eb8792 0x3324f7c43513db 0x3ec01749f1814e) (w 0x152c110820f000e 0x27ce1e58733049e 0x6ce0d981bb0a21 0x143428881951125))) (q (q (w 0x261e105898693eb 0x7624fbc2770ad5 0x2d432149f981e2 0x12a43b049fb8842) (w 0x27f62318461066e 0x1f9e2a982f90fcd 0x1602027c2e1009d 0x18ac17749ff8822)) (q (w 0x104420987608c57 0x280e2c889d49403 0x110a502c52f0755 0x50a503c4470662) (w 0x1922504c5b90bd6 0x1c02316c9b70c5a 0x1e52324c6ff12a6 0x6742914795891e)))))) (q (q (q (q (q (w 0x16b42df49538352 0x274a505c0470b7f 0x1d9446c43438686 0x274e04486a48ecb) (w 0xfb2506c245044d 0xb2a507c5ef0c8e 0x1432508c1ad0346 0x284e26b8581069a)) (q (w 0x285620584070c61 0x285e17083cb0749 0xeaa50cc24310a1 0x12342414a1b8a96) (w 0x18c431382ee943b 0x8ee058823a943f 0x236a510c13b02cd 0x3cc2244a2381e6))) (q (q (w 0x38e071847c944b 0x279a256c4ad0ec1 0x23e411c4a278276 0xdc07648f9846e) (w 0x16ec3154a29806a 0x8fc17385ae8c57 0x23662a688d88b5f 0x23ae105824511d5)) (q (w 0x462404c8090755 0x65c05b4a2b8022 0x28b60de8760816f 0x272310c5b30c41) (w 0x16fc022409d8b62 0x16fe175847a808b 0x464517c5e30be1 0x28ce1f185669463)))) (q (q (q (w 0x11aa51ac7bd09c5 0x11820b5c16f02d6 0x1fba0b7c4a50226 0x129c3b047ef87c2) (w 0x2ac0684a378952 0x1f5a51dc0fd1473 0x10343d94a3d810a 0x103c26d85808f67)) (q (w 0x290609e85be947f 0xa52468c54311a1 0xe3c22742958782 0xf3e1e785669487) (w 0x110c22383e110e1 0x291e1388568948b 0x89a524c333096d 0x8c1164a4b8486))) (q (q (w 0x1432527c099149b 0xcc625585670662 0x294643884ab0a19 0x294e14f82990be9) (w 0x9f62db860504f9 0x1d8252ac3e10ec1 0xfa41b94a57880e 0x2966203832486e7)) (q (w 0x16fa52dc09b0b65 0x6f423c45bf8282 0xb40b34a5d8372 0x280e2138a0294bf) (w 0x1aca530c59110c1 0x1602531c6a1130a 0x19c1824a6586a6 0x299e18b807d06c6))))) (q (q (q (q (w 0x1622534c1b902c5 0x26843594a6b8b2a 0x29be258856894db 0x1acc35088230d45) (w 0x24c649886a094e3 0x2612539c60f0555 0x29d636686ed0416 0x171a538c2b114e1)) (q (w 0x24c43584a778532 0x29e609680069263 0x27960b289e502cd 0x29ba53dc19304f9) (w 0xf340684a7d84ee 0x13d43ea4a7f81fa 0x126429447d58a9a 0x4740b14a818972))) (q (q (w 0x2a1613785689507 0x1a7a543c2490469 0x260c2f84a7194e2 0x1a8441f86b29307) (w 0x2a2e1a98a1e9513 0xc82546c153090d 0xc8611e833b0946 0x5a202fc00900bd)) (q (w 0x262a19dc0090022 0x434238498b8926 0x2a3e1a9862a88e3 0x11aa548c24901a1) (w 0x86a549c4b90932 0x11d42864a9584e2 0x29c653886a2952f 0x87254cc29b0be1)))) (q (q (q (w 0xd40ab4a9b849e 0x69429a883c953b 0x150424c8a9308ce 0x163c2ac880b0972) (w 0x7600e81a6834b 0x1ab20d3c5511195 0x139c50e4a9f8a9a 0x161a50ec54d08b2)) (q (w 0x8642b64aa18aa2 0x2a9609d847c9547 0x1bb253fc0a914fd 0x119a553c68d107e) (w 0x340b2448d891a 0x144a554c5bb002a 0x133c2c44aab83be 0x1232557caa5155b))) (q (q (w 0x18a4177448d88b2 0x904127868a9563 0xbc47380d09567 0x2a9e55386cc956b) (w 0x15b255bc29b0be9 0x2a454847eb8fd6 0x2a407e80d09573 0x82c33789b09577)) (q (w 0x3fc338466f848a 0x82c49349b18d46 0x1f2c3424abd8486 0x2afe08186a88f97) (w 0x126c09184bd08d5 0x2b0e2a8883c9583 0x1762562c0890d09 0xa241108653041a))))))) (q (q (q (q (q (q (w 0xa0c2ec46538a8a 0x164c07d876b0592 0x1964422476b84a6 0x2b26495879c958f) (w 0x15b2565c0890d15 0x9d42b64acd8962 0x2b4614d85b6959f 0x2b4e13682730be9)) (q (w 0x19c256ac0b3000d 0x71c0764ad781e2 0x24b4422854d0b12 0x2b6607e86a8925b) (w 0xdd456dc0f90ce1 0xa256ec0ef0892 0x322014c58f1592 0x1dac3514ac9807a))) (q (q (w 0x2b8623c86ac95bf 0x50a571ca030d61 0x1dcc3ce4ae58372 0x27c602489f095cf) (w 0x2ac60a18ab10bd5 0x294a574c0870b75 0x13642874aeb84ce 0x2bbe045879895db)) (q (w 0xcaa45ac8b50d5d 0x183c1524af1884a 0x7f41654af38bda 0x2bde04b85b895eb) (w 0x6f457cc19b10f5 0x2bf6275848295f7 0x149244ec0db1139 0x16cc50a4aff89e2)))) (q (q (q (w 0x2c0e0da8aec9603 0x88410e820d023d 0x83626a813e823f 0x143a256c4ab0959) (w 0x1632582c513069e 0xb6c2354b0789f2 0x7445764b098976 0xc741ad830495db)) (q (w 0x133c242435b8632 0x3b40e3858c9617 0x14ac29a846c961b 0x2c4607b8378961f) (w 0x562589c02308f5 0x5f40bc8159837e 0xfac1f18760837f 0xfae13582c487c7))) (q (q (w 0x8b458ac1b911c1 0x2c66078878e962f 0x14a258dc38b08ad 0xb9c18b4b1d870e) (w 0x2afc1644b1f8076 0x2c8e07782c89643 0x2c2a4edc2eb13b5 0xa5c55b4b0b85ce)) (q (w 0x84457e818c956f 0x2bf62aa823f0a7a 0x11da533c05b14cd 0x4442384b2585d6) (w 0x2c9e0e5816888e3 0x1ab441b84f50b09 0xd944304b298ab2 0x16d22c2c5590b0a))))) (q (q (q (q (w 0xb043b84b2b81e6 0x21ac0f881fb0aba 0xa0c43541fb8596 0xb0607f82c9059a) (w 0x332166c1c50469 0x4b423640cd8096 0x13d446c4b2d85c6 0x2cbe2ce86ae91b3)) (q (w 0x208607d80a91041 0x20da598c2f50909 0xe3454048d991b2 0x91c0a689ba9503) (w 0x2cce20081fc9377 0x6323cfc2db0f3d 0x15742e4823d0982 0x2c2a260c5750a72))) (q (q (w 0xdbc22345c98266 0x2cd605480d49617 0x19f259bc5b915a5 0x27bc4ea4b398f16) (w 0x11c6238821a9677 0x1c9a59ec03f0191 0x20e2393c4510fee 0x8fa1a0c5710682)) (q (w 0x43410d47f782a2 0x2cfe02980ce9073 0x1f9a3fbc5550fed 0x82c50c47e78782) (w 0x1e562a987949433 0x194a584c4991611 0x15245964653849a 0x2a062cd8a80965b)))) (q (q (q (w 0x2ca23c2c5970f09 0x152c4ef4b298b26 0x1e16123878493bf 0x226251dc3c31475) (w 0xbdc18b4b4181fa 0x15cc4de82ce85ef 0x14cc29d823e859f 0x26f627685888a67)) (q (w 0x2d0e26b84d10c55 0x287a5a2c19b0a1d 0xb0c3a74b478272 0x13963de84e48587) (w 0x2c1a3dec0f50d09 0x1e7408f4b07886a 0xdee1bd895e9693 0x8e24afc58f0d65))) (q (q (w 0x14a25a5c5350a7a 0x1eee15d81cb0f76 0x18ba5a4c5451691 0x5125a6c36d07a2) (w 0xff419541458046 0xb043384b4f87ea 0x2d4646c87368583 0x81c41b84eb0a4d)) (q (w 0x7c43b844eb8bfa 0x124c26041f18596 0x20c439444c18aaa 0x13aa2fec5430ab2) (w 0xe6443a44eb8926 0x1aba3b8c40d088e 0x20da275c67109d6 0x1abc10382cb1002)))))) (q (q (q (q (q (w 0x15743d142078ce2 0xb2c0fd886b08b2 0xaf400b48018a86 0xff41bf88010516) (w 0xfd4338832b00d6 0x140c35282c107fa 0x1602145c395040e 0xaf620683b11686)) (q (w 0x16041cc83531459 0x103414c8a070762 0x141628285808583 0x16e2400c3950d49) (w 0x1ac07648318222 0x123c3c8486b884a 0x255c359487588b2 0x294a516c3dd0d52))) (q (q (w 0x1c8c2d74b4383b6 0x10342c084cf090a 0xfe435244858aaa 0x1c8e5a182ba8b5f) (w 0x15342c8842710c1 0x1c8c0bf8ad28b23 0xe3c18e4b4394a6 0x2d561e382df16a7)) (q (w 0x1ecc11685c90b01 0x8b41518a088b93 0x2642e44b578132 0xb41d845c9881a) (w 0x2d6e04d822d16b3 0x1f8e3f183090755 0x1a945aec9c50d51 0x2d345a14b5f872a)))) (q (q (q (w 0x1abc4ab8447140e 0x2d0e20686a30f9a 0x1a845a6c14d0909 0x2d7c5a18b61892a) (w 0x171c57b82c096c7 0x130413582bb03a6 0x1a8c3e68a2d0532 0x10dc2be86a10d3a)) (q (w 0x2145b18b430a86 0xb061ca86a516be 0xb042be89c50b51 0x166c3544a2d9002) (w 0x18aa516c2c1145a 0xec42c08353004a 0x18ae2068085018a 0x15f421b8b610b51))) (q (q (w 0x16e40c78a5295ef 0x32404980970c9a 0x11cc31586a30f9a 0x2bdc12e86a1010a) (w 0x1a82160c2c1145a 0x44c355464d9376 0xaf401689af02ca 0x1dc2516c40d0762)) (q (w 0x1dc604280970186 0x2cac51680ef0515 0x1abc31587710192 0x1a8404284730d3a) (w 0xa2e1608b5d0c9a 0x13042428151106d 0x81a0a8c5430926 0xf7422180ef01e6))))) (q (q (q (q (w 0x140c20686a102a2 0x1a941608b5d0516 0x167c3544151872a 0x1102103c2c102a2) (w 0xb41ee81670a12 0xaf41d88581145a 0x26ec34e87710c56 0x21423986a10d5e)) (q (w 0x81c352859d081a 0x1a7c1608151072a 0x81e04b8b3c82a3 0x16041a9839911e9) (w 0xa2e20683b11656 0x54215ec1391231 0xf1c35242c18b16 0x1aa42cf85af08a2))) (q (q (w 0x1ecc1d880ef080a 0x2824011802d0192 0x264116839502b6 0x4344cd44c18546) (w 0x9ac10d869d0226 0x10dc2cf8b208b5f 0x2d6c547464d8d52 0x193420687b30b02)) (q (w 0xa8426082590b5e 0x11cc04282290546 0x2d5a0a8c1510582 0xb0604c822d16b2) (w 0xaea0a8c1510d3d 0x164435444c194ee 0xe9a2c8c1510d66 0x125c4c2853d0fc6)))) (q (q (q (w 0x54435945af829a 0x1c17083aa8c9b 0x16be2d780b30172 0x58c01f81b9166d) (w 0x77c15d821902d2 0x1a8c35780850d3a 0x293c50447718f9a 0x264064822d0536)) (q (w 0x1dc40ad85af0d42 0x11cc5a886a30f9a 0x16322d7c543010a 0xff419584f3086a) (w 0x15342ac85af07ea 0x282a2c8c64d0b22 0x164435245af949e 0x5445364591872a))) (q (q (w 0xa3a2c8c69f0b22 0x1644342464d84c2 0x16b42e7808e8b23 0x1dc4008821a8ee3) (w 0x2616196832a8fc7 0x27c2463c09b118d 0x3ec4bb499b84a6 0x15d42ae8af492ef)) (q (w 0x27c608588749377 0x892516c5510b09 0x4c629b87330262 0x29b62a183f50745) (w 0x20dc19583f50e6d 0x29de2a184ef09da 0x29dc547c9ef0b11 0xfd41954a77897e)))))))) (q (q (q (q (q (q (q (w 0x15d406e828e95eb 0xcac1fa83db0bfa 0x12fc4f78543129a 0x85c57bca770ab2) (w 0x138c55486689643 0x2cf641a8656966f 0x2d0e101824d058d 0x188c2c489350889)) (q (w 0x16fc4368aa9099e 0x4ec230811508be 0x284412680ef0d7a 0xe5422e84c910ba) (w 0x128c39e83dd0512 0x1a12222c54d0e2e 0x24c04c892d01f6 0x87c35e813b045a))) (q (q (w 0x111438a894f031a 0x16242a684f90e2e 0x2cec21a85850db2 0x23a41fa83fd0656) (w 0x29dc36482890e7a 0x1116359821f8a86 0x19f242ec94d0655 0x7f457f494f86ea)) (q (w 0x2cea141c283106e 0x13b44594a77897e 0x106620c893e9167 0xa242a188350641) (w 0x193632683da8643 0x252a331c5e90cc5 0x2c8c0644835899e 0x252e114809904b2)))) (q (q (q (w 0x11da554c3990f2d 0xe142264aad955a 0x10141d84385878e 0x1ab2556c099155a) (w 0xfd442e4aff9342 0x1b1c014c9ef0052 0x29ec19d485d897e 0x231c151825f0ee2)) (q (w 0x1bb4281844494f7 0xc844768846888b 0x7d400b4321849e 0x3e433748ed830e) (w 0x2c8659086b28cdf 0x150c2ba826b0cbd 0xf744044b238ab2 0x202608985430886))) (q (q (w 0x2c84222821f0d89 0x12fc0144b218a06 0x2c8410b84450053 0x18ac4a586e6888b) (w 0x9ac53d80c102a2 0xe542b289cf0cbe 0xf2c1d34151842e 0x252e4bb86a08c57)) (q (w 0x19c24bbc5430755 0x2d3c07982830be6 0xf74220836b0d0a 0x118416884a312ee) (w 0x2024089894b0f52 0x5460a886a3081a 0x18aa145c0990515 0x1ea634285f38a86))))) (q (q (q (q (w 0x111c22183dd0516 0xa2e2068503140e 0x1b1a190c3210d3d 0x1a263448591144e) (w 0x289c07984eb0d59 0xf74220836b0d0a 0xc8434482891376 0x140c2a1828b01de)) (q (w 0x1a740a886a3081a 0xc8649786a08517 0x1a740a885430d3e 0x285c47541518516) (w 0x11140a886a28517 0x1a720a8c6a90d56 0x13ae3598aff139e 0x1a263608a770d6d))) (q (q (w 0x1a8235bcb230d65 0x10d4363c6b313aa 0x1adc475cb4f0d66 0x1ad2275c4eb0d12) (w 0x117a014c6c10052 0x4ec43685ff166e 0xa6c4d0885d1482 0x1acc39484a30a06)) (q (w 0x25345a740298052 0xa601485ff8d66 0x1b0c45989ed13a9 0x1ade2678a8e8d6b) (w 0x2174230815d08f2 0x1ca425182bb1342 0x15642a1857504d6 0x2a2434246c3897e)))) (q (q (q (w 0x12fc35a86c301ea 0xa434486b311d6 0x197a014c15109d6 0xcec3b844eb8572) (w 0x1a263d281690046 0x44c40480f509d6 0x13ae20683950d3a 0x27c35ac3990c59)) (q (w 0x111c2218a070d87 0x202620683950aca 0x1a7c350828b0d09 0x1a8433786848517) (w 0x3d407b86710d3e 0xa414e84eb1012 0xa635581510a86 0x1aa20a8c2e11435))) (q (q (w 0x150c4d640298052 0x231c150847089d7 0xa0e1418b4e88e3 0x16042678b330a49) (w 0xa0e20684b90506 0x6ae03d81ab002d 0x1602073c26101cd 0x1ce200818d00e6)) (q (w 0x11041b582830d45 0x111420684eb07ba 0x17fc27542618052 0xa3c05480e68507) (w 0x6ac23881ff0d42 0x23b4039821704d6 0x2d3c342867100d6 0xdac07780f70d3a)))))) (q (q (q (q (q (w 0x10344ab84410886 0xf7415884b90506 0x6aa039c4eb07fa 0x1e74036838303ea) (w 0x3dc34f8b4f0ce2 0xff41ee80d901de 0x4ac476818c81cf 0x19c4112838300d6)) (q (w 0x3bc07b869f169e 0x202c200853b01b2 0xff4039828301ce 0x150c13084eb07ba) (w 0x1aaa014c6a90052 0x1a7434f826b0cbe 0x5a40a2816280e7 0x39e124882081b3))) (q (q (w 0x1622039c8b700e5 0x51621a883709f2 0x7c20d5c4f9151d 0x150c59e4105820a) (w 0x7fe2a188e283eb 0x1d3c130ca110991 0x110c35980ef0a86 0xe0e07d82ca8507)) (q (w 0x11161c18259058d 0x1d3c0d384c90346 0x3fc0fd44eb880a 0x13ac38f83750d06) (w 0x9640d1838289d7 0x1d3c0d382cf0992 0x112435980ef0ab2 0x150c141840509d6)))) (q (q (q (w 0x69e0ff83fd07ba 0x1a1407981fb0ce1 0x110c0778847049e 0xa0e1ee854304b3) (w 0x6a446585370449 0xff42a1874f0992 0x7fc0d38283080a 0x256c34641a78d66)) (q (w 0x1ec03c80f90076 0xdac1ba867900d6 0x69c35140798892 0x19f4082859080f7) (w 0x1c543f287b90e26 0x41433a40f9881a 0x1b2442787b90b22 0x8f425180f903ea))) (q (q (w 0x3e62a1840d0b02 0x284426483430755 0x150c11e80f901de 0x41607f81f081f3) (w 0x237c1d581a91051 0x8f407c81a78a86 0xa4039807b0d3a 0x1c453d889081f3)) (q (w 0x72c32f811302d2 0xdd40fd867480e3 0x7ec4a741f18d92 0x15740f880710e2a) (w 0xb2412482610ae6 0x3bc1ca85650596 0x134435740718182 0x160403885910d5a))))) (q (q (q (q (w 0x1c620684430882 0x7c634280f30ce1 0xf741fe825900e1 0x103434e854301f2) (w 0x1a8c014807300f6 0xaec3f0869c80e3 0x1ce014807104d6 0x1c403980f50f51)) (q (w 0x1ee43686ac80e7 0x16142c4854d099e 0x1a7435984350d8e 0x18ba039c073169e) (w 0xaec391850913fe 0x111c503809f0d5e 0x19bc33840f9881a 0x7d62a186a10d0a))) (q (q (w 0x7d4355865f0d3d 0x3d407b869d053a 0x1c4135807301f2 0xf7415640738052) (w 0xab207cc5430886 0x6f428741f58a86 0x16220fdc8930ec2 0x1014359874f10c6)) (q (w 0x150c35781df01f2 0xdac0d740f98d3a 0x2d3c55584c900d6 0x15d425183470ce2) (w 0x1abc35985590e9e 0x150c07c80ef01ee 0x6be40480f98d3a 0x2a40ffc29d0d41)))) (q (q (q (w 0x1a141e58059019e 0x3bc07a80f70ce2 0x1c403980f9035e 0xa435740718052) (w 0x231c513877080e7 0x1a8c54f8b2881f3 0x4ec02f80f8835f 0x96645b869e81f3)) (q (w 0x3e61ca80f9035d 0x1a845508a2d13d9 0x1ca426280f90ab2 0x5145a740f98d66) (w 0x6be03580ea828b 0x3e435981450d45 0xb2a07cc69d00e2 0x162407f84cf11f6))) (q (q (w 0x110c1ba84050ce6 0x20d428741458892 0x51443b82618396 0x1cdc25183dd169e) (w 0x1af435c86c10e9e 0x72c22241458a86 0xa0e2c484cf0a1e 0x1a8c2218405042e)) (q (w 0x110c2028aa10d5e 0x24c4e842ad8ab2 0x153421a892d0e2e 0xcac51685850db2) (w 0x98416542cf81de 0x15d43a784a3169e 0x98607785430ab2 0x51415682cf0d46))))))) (q (q (q (q (q (q (w 0x131426384a30052 0xfd41ee80710e9e 0x3e42a185590aea 0xa410f86e8855b) (w 0x289c33b421f855a 0x72c16580ff1056 0x133c2bb850f0d0a 0x21842c485370a9a)) (q (w 0x10141ba8aa10506 0x1d3c25184430892 0x150c2ac857507ba 0xa407c8145043e) (w 0x4b439988f0828b 0x6ac104807900c2 0x1b141958a2d0d9a 0x1d3c26284c7028a))) (q (q (w 0x15642ba83f507ba 0x3e410f82ad0a86 0x87a03cc02900e2 0x51603c80f904c2) (w 0x24b429b89390e5d 0x1f3434289ef10c2 0x1e407781450d8a 0x1d3c26384c5055a)) (q (w 0x3e403880290a86 0x16418e40798d66 0x1f9435640f98796 0x39c0d5c591028b) (w 0x9ac23882890d42 0x9643578837081a 0x1a8c01480790d3a 0x87e1e5884881cf)))) (q (q (q (w 0x98616f83cb0745 0x982141ca7b08e1 0x41433f42618a86 0x69c2c841058a86) (w 0x8f43f28261020a 0x1cc22187b907ba 0x39c03c840d00e2 0x98620681aa820b)) (q (w 0x270c13081a70479 0x1e407380290d5e 0xec59340e780e2 0x42c0958317002e) (w 0x1ac43a848f05ea 0x1f94356832b05be 0x11041b580ef081a 0xf741fa83fd03e2))) (q (q (w 0x270c34e826101ce 0x103403880290d5e 0x1a3203cc10500f2 0x1e435140e78f9a) (w 0x2d6c418821a80f3 0x221c34e4105956e 0x69e039826b00f2 0x143a082c8390209)) (q (w 0x1ca425184c50d6e 0x41447581df0d66 0x162435941058d3e 0x101421e8967099e) (w 0x112082c26b020a 0x16fc0b181f18016 0x1f54356813b1442 0x1acc342818d1512))))) (q (q (q (q (w 0x3dc082828d050a 0x1442082c1df01ea 0x986268881d1492 0x197413089f10d59) (w 0x159410d810d0bee 0x41414f829908ba 0x69c34e81df00e2 0x1a7c03c826b00e6)) (q (w 0x2a43fb814484c3 0x984350879d0416 0x1c4082829d081a 0x1e403981a70d3a) (w 0x1e40d380f50d0a 0x8240e08588820b 0x143c4d28442834f 0x1d3c2ba84a307ba))) (q (q (w 0x21f2130c6b30ab2 0x150c130428d837a 0xdac00b426183be 0x128c26381a71556) (w 0x1acc035874f086a 0x150c1fe8b4f0ce2 0x3bc07b81f50562 0x1c4014869d04c2)) (q (w 0x5e039810500f2 0x111c014c36d0d69 0xe542b28443140e 0x1a120d3c40d020b) (w 0x69c07a81f59386 0x1c403c8073002e 0x76c55b40178d52 0x167435140718576)))) (q (q (q (w 0x1e621b801700e7 0x141432b83cb08a5 0x69e221844707ba 0x19c41e5805901ad) (w 0x17cc1ee844106ea 0x1a8412481a701de 0x3041ca85650506 0x1a7a0d3c5930d66)) (q (w 0x1abc0d3825913e6 0x1a7421b80170d46 0x223c35141a780f2 0x69c130c40d03b7) (w 0x69e21b80170d56 0x27f2141cb5b0b75 0xc9414181150542 0xa0e2c084d909ae))) (q (q (w 0x23fc064803f0f2d 0x134c1748476855b 0x10dc44780168597 0x110407988f4859f) (w 0x1aba1a1c8bb0886 0xa0c190407980f2 0x150c16780790356 0x11020d3c69d034e)) (q (w 0x69c1b884a711ba 0x1aac35180790732 0x69e21b801704c2 0x1a820d5c1130d11) (w 0xa0e34f86710cde 0x110c22080f711e9 0x69c1ca85651176 0x2372190c3990a06)))))) (q (q (q (q (q (w 0x246c22043838672 0xa2a190c3210706 0x19142e3829d0356 0x159422083dd07de) (w 0xc7c060869d072a 0x163c35982990646 0x69c1908437002e 0x163c19086b30c06)) (q (w 0x17ca0d5c437002e 0xc7e220828b87ba 0xc861ca85650d69 0x2a4030873304a9) (w 0x1dc3c580d70342 0x1641e5806b00fa 0x17cc1fe8671169e 0xdac357837515b6))) (q (q (w 0x69c0d582b1063e 0xc7e1b886ae8357 0x197a191c40d12bd 0x6ce3e381b315a6) (w 0x6cc141862f156d 0x3dc3578aab0952 0x159445d862f0892 0x101c2058543072a)) (q (w 0x10dc00b81ab0646 0x2aaa0d9c69d034e 0x6cc3578283894e 0x69c34e81ab0646) (w 0x2b4a0d9c437002e 0x143a1d1c7c70372 0x12a434f8131103e 0x97c1d1827f031e)))) (q (q (q (w 0x1abc0ef888704d6 0x15942f7862f0c0a 0x101c20584050a86 0x1a7419185a90ab2) (w 0x10dc00b81a70562 0xc7c0d581b3087a 0x5c0d583230366 0xab41924131886e)) (q (w 0x15941a186848357 0xe642818131072a 0x163c04f86b28367 0x1ef40d98437002e) (w 0x281a0d9c131034e 0x4c40d381b30f7a 0xbc4482890c8367 0x103435941ab8356))) (q (q (w 0x5c2c781b3055b 0xc8422341b3886e 0x69c09887bd0886 0xdb43de8446863f) (w 0xdc414143218d5e 0x281c07a86970507 0x1a740d38321063e 0x6aa18fc1b30262)) (q (w 0x43a0d5c69701ea 0xe8c49a827f0952 0x17bc317861f0c0a 0x97c203840b142a) (w 0x221c224868505e2 0x4c40d588bb03be 0x1a740d381b30816 0x15941ca831f080e))))) (q (q (q (q (w 0x43e0d381310f7a 0x6cc08782830d5d 0x43e35581a70d3a 0x4c62c081bd09c1) (w 0x110c22386c303b5 0x10dc00b83950aca 0x69e21b801704c2 0x5c0d38261140d)) (q (w 0x2cbc00b41a7886e 0x123c0a241ab886e 0x2d3c02c837f063a 0xf2c16f89630ce2) (w 0x11041ee8962828b 0x1acc03c814506ea 0x43c21b80170b26 0x5c2c986b3081a))) (q (q (w 0x1f9203cc6a3086e 0x17244984145881a 0x1f94356848f0b22 0x6ac16785650d0a) (w 0x164c1568079021e 0x1e40738437002e 0xf2c1d44079834e 0x39e087854305be)) (q (w 0xb7c24c8a0508cd 0x110c1ee85430972 0x281c014810f0d5e 0xe542b28443088e) (w 0x69e19186ae8053 0x58c287813b13c1 0x66c30b8667055e 0x21c4317817f032e)))) (q (q (q (w 0x1d741b8825f03f6 0x221c2d4826b0ab2 0x1a740d3850303be 0xa4206840b080e) (w 0x10dc00b85430aca 0x1e4158810f08ba 0x3d40738684802f 0x27fa00bc079002e)) (q (w 0x9ac3f1402989a2 0xf2c3a840798aea 0x43e1288b4881cf 0x15642a1839500f1) (w 0xdf4035805680f3 0x5c03c8b4f0ce2 0x265a02bc0ef0182 0x34a035c69f04a2))) (q (q (w 0x1d0c366805d0152 0x2a41e5898080f3 0x1b220d3c6a10496 0xa2c221410f821e) (w 0x39e07386c88357 0x285c0d9c78701a5 0xea4170872e83b7 0x150c1e5805d019e)) (q (w 0x6ae0d580ef002e 0xc720fdc59d12c1 0xb7c1e5805d093a 0x29b41bf832a84c3) (w 0xb7c1e582610712 0x193419542618ce2 0x12fc00985fd129a 0xac42a185590b1e)))))))))) (q (q (q (q (w 0x9ac3dd4013842e 0x25e42c7880b07ba 0x1622141c4b90ab2 0x126c141428b8b26) (w 0x163c49f86ac8507 0x2b7c00b42af8ab2 0xc7e1bf8970859f 0x159435583831175)) (q (w 0x6ac203840b072a 0x268c13043218892 0x150c19082830d5e 0xa0e1678559002e) (w 0x163c00989bd169d 0x4e16781ab080a 0xa6c3178ad300e1 0xa0c00986af06e2))) (q (q (w 0xb3c0d584070816 0x16fc07b80568027 0x1014009858f055e 0x144a02bc2cf0356) (w 0xadc14d8297146e 0x15c13086af0d56 0x5c009843d01ee 0xb3c0d584070816)) (q (w 0xc6c17384768027 0x1ca42c484cf0a2e 0xcaa02bc3cb0b1e 0x15c1fa858f137a) (w 0x12fc42e805d093e 0x15e2ac858f127e 0x2c1c003853710a1 0x34c19580a1014e)))) (q (q (q (w 0x43c12883f507fa 0x39e2ac86c901ce 0x1aa087c2510d3d 0x17407389a315b6) (w 0x5c2a180570796 0xb3c2ac81ab080a 0x6ac20686b30026 0x1d143b580788027)) (q (w 0x17f40c6405782b6 0xcac1fa83db01ba 0x163c25f892b137a 0x2b6c0d3406b8ab2) (w 0x150c03586af1346 0x101400980570ab2 0x1acc1ca80170356 0x1aba009c1ab081a))) (q (w 0x15f42b285d715ee 0x117c3a04057842e 0x8b401d813302f6 0x1a3412b80990192) (w 0x14340e584cf0516 0x22ec19c83350a26 0x56c1ca85650892 0x798452)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8412530502476195242009),(9,1139527813981544535),(11,1139527814988177495),(13,1044953874766020741),(14,98967322140813),(19,247720521641435143),(20,572019281995980887),(23,972878685320454279),(25,9076843046387410083975),(28,1108007568621101191),(34,108095187753943044),(39,7969952820925654245509),(43,9408979005403101134901),(47,2751774725),(49,68725651152941),(50,5476443726140886613743508215889926),(53,1148557009375445205),(55,113260906021007),(56,14905478154053365456928),(57,141304224686144),(58,68725651415117),(60,1563334789039642446456209808997458859438877071994557751328),(61,126451219619881),(63,7674638251220450508936),(65,102816283803795),(72,77078319285472674971369664),(78,387322763636948996),(79,69825498570784),(91,6778495021),(95,140204713058519),(102,828750302635278471),(108,88859811120687052333850660),(113,67103352950408152362049574),(124,8560248631284225745041),(130,9334561461387548876832),(135,101716168220724),(143,9002857885867424727209),(152,13503588680687564865614),(155,62129319567401),(159,60480052191279),(162,572019281996030039),(168,120960574726277),(172,1035927981732978822),(175,972895723387936791),(176,250081419131125848503639810054),(181,8707894634869595381927),(183,563012082606710825),(193,174830805057590),(194,1107991623487627414),(207,1148541614467588280),(210,9408979020804116955332),(215,999912927468404881),(217,7969822202789545181316),(219,6912614447),(223,574473698252265855907775185030),(225,292766963879641105),(227,131957436235919),(234,38386715538020300755419180),(236,292766964148076561),(237,66498890031612335116984456),(248,166646381426057222),(250,15369674776),(253,76473450484245892672528553),(254,132504104681649),(255,12214853697),(258,138551351550132),(259,391835709717291015),(262,62129319632943),(266,9335160520960952983699),(270,103366442524836),(271,117111143178393),(275,1107986675685302422),(282,101167352037526),(285,74356870835014338048475289),(286,1153060608667254972),(300,139100905013300),(306,1108019663919866011),(307,68727060471853),(308,1126003273486491802),(318,4575080794195117850668),(320,423386198426525721),(323,9408924967160811806901),(325,1148557009174118593),(326,567514579836780588),(328,9445746397715198877729),(330,1013430876867526816),(340,33853944789827131569438764),(342,139644487065687),(350,3099300730952764153860),(351,9408978994412817670304),(352,314467601055266492132563820548),(353,77380661434362020106969276),(357,62129319895119),(358,1076461478293659798),(361,68726255427661),(370,8560320698775009263749),(376,454889953395154949),(379,8560226112736332939399),(384,999917878962151559),(394,77078319244940828349309135),(399,8560329700476303057032),(402,224306412503116),(404,138553499295951),(408,68727060938829),(413,3221561349),(414,1044953874564694152),(416,633901773896676373164203933905),(421,6912876623),(427,38387453479846891496267846),(428,70125003331081981381017632),(429,70126184012817578937352326),(441,563003284902903825),(445,1013430876934627488),(448,292764215301685252),(450,9445746397716005167309),(461,108312969494662),(463,9298258014618626228437),(487,68726725271643),(489,6912401415),(497,37782363340203724858834988),(501,869295894964731965),(512,9445872508951535780027),(522,127008023158934),(524,77380661420846272550281435),(529,1153061708514468047),(565,1062977070777794724),(576,9408911461862038323398),(578,70126220757660545743331415),(580,68726255394893),(581,69822255308813959751778391),(582,9003096605238333579460),(598,37783101318059662709833774),(602,563003286044188704),(607,9445881522748665798861),(608,14905541204448148529184),(614,1144046262788145329),(623,32946549363266367393218604),(626,38085258954455229361668140),(652,77078356160951919358443701),(656,9445818464106941358256),(665,138000991568022),(695,1783461190257983532),(701,140202229817551),(706,1153061709319946447),(708,140754603065566),(709,12885942327),(712,1139537711398584407),(726,26105397252),(727,26296165898624022664519684),(728,26373832708),(729,26642268164),(730,184665178586136593),(731,213858904293420),(732,27179139076),(733,27447574532),(734,99516138307731),(735,56630687752199),(736,3252489),(737,3350793),(738,9408947495606859612326),(739,1819489987478298665),(740,70126220505421030774726681),(741,9445602263833748349104),(742,3318031),(744,1148553160883462366),(745,3252501),(746,9408947495606255362220),(748,106115355779241),(749,1148550411634352305),(750,118209782366374),(752,3219749),(753,3252517),(755,3350821),(756,3252519),(758,216057927548972),(759,213861052039244),(760,217707194990636),(762,222105241501740),(763,224854020571180),(772,1148550411634450625),(773,127008492937429),(774,3350845),(777,999917878961037335),(780,106115154387079),(781,633902378211985201893505482950),(782,1824027674583752780),(783,3252549),(784,4685909896117983690756),(787,3252551),(788,3318087),(789,134155184283801),(790,37480131907821365780660300),(791,222657145061452),(792,217709342736460),(793,405371251101122636),(794,14967038156),(795,1148536114828992693),(796,563012082606932016),(797,1108007568552812567),(798,562985690770808864),(799,3318097),(801,1040453574210543766),(802,3318109),(804,70125593703468927250366550),(805,9445872477612233072813),(807,4649007398023202455628),(808,405366852517601329),(809,1148557006153883817),(810,33853944789819433645621292),(812,9445881521099734130863),(815,55529364168745),(817,3006759),(818,117111210000518),(821,139103322177749),(822,138542827675701),(914,139102919524565),(915,9445872500154839007392),(916,9445881522748330311893),(917,1148539965267435670),(918,140202229817497),(919,10268893316),(920,123709488226454),(922,7969862735735947444360),(924,1148553160883421371),(925,56631359037472),(926,1148557007965921461),(927,1148519072331612310),(929,977386682524008512),(931,833201119059836952),(932,9076843046387410722982),(933,127008090284182),(934,1099002018633785549),(937,122060287959175),(938,7969822186296669438016),(939,135802304004277),(940,106115288473640),(941,120960776315085),(943,9445872508951536042172),(944,3320765255823988736044),(945,1148550412171165868),(946,9408979023553701093565),(947,1098981675520925843),(948,118210855846020),(950,1085493419378417797),(951,8560329705973257527462),(952,46181099028484),(953,828762948495548566),(954,508960089911697440),(955,1031448024155627655),(956,1013428677844189334),(957,77380587593335931865440464),(958,1139534415481462938),(959,77380587521269540660576461),(960,9408924968811622957209),(961,1144045712428294318),(962,9408924951217222000800),(963,100615582834820),(964,9076897086833824587954),(965,118757524684945),(966,14832607357),(967,508942496047562769),(968,1044961022799683748),(969,33854018585810625662386222),(970,130857387729111),(971,405366852517150724),(972,261234070107766788),(973,623995533130310267332200071364),(974,139100905971886),(975,9335151507164830122189),(976,1148550411634622679),(977,9224471042172615352503),(978,454892702644117542),(979,9076626847213527859350),(981,8855464076159572877366),(982,633898146676441616215547707565),(983,140204578291884),(984,562985691106377760),(985,4685909891719534927897),(986,68727060570157),(987,1468220762757849127),(990,83569393803297),(991,68725651382341),(992,8523224525002107052182),(993,1153061708514517214),(994,106115557138606),(996,1098979476296319149),(997,12080840789),(998,105559626096665),(999,1148555360443678939),(1000,122606351818844),(1001,56628539998215),(1003,31131979925112522782482436),(1004,68727060865092),(1005,68727060865116),(1006,9224480056518695641235),(1007,8523260544995784310824),(1009,378335357604921350),(1010,69826572509278),(1011,127008694296791),(1012,7674638256168252850309),(1013,6789217039384394301477),(1014,1144046262788087982),(1015,2576175538225075449395465706487852),(1016,121508518387858),(1017,139102651064525),(1018,9445746396616225038496),(1019,1040432131183337622),(1020,9445746394417134698656),(1021,68727060865084),(1022,563012082606833700),(1023,118761551593565),(1024,1736791),(1025,1040432681274720431),(1026,13355507750),(1027,1148519072331612326),(1029,9445872513900143747260),(1030,1022420481855627428),(1031,124806919266468),(1032,1085473625753428145),(1033,1135012671898640556),(1034,1031425481885761669),(1035,1040432681274744982),(1036,8560329700476370092167),(1037,1148541614534877334),(1038,572019282331623472),(1041,1148524020133961878),(1042,1071978770998018193),(1043,9076626847213796319401),(1046,8892371098751481725064),(1047,1153045212618490032),(1049,9003096603039176081613),(1051,139101174472878),(1052,32988905971753),(1053,8892371098751481217159),(1054,9445881518900375175340),(1055,140200014946457),(1056,9445881516150925017260),(1057,9408924951217289207968),(1058,9445881518899099713708),(1060,118761551593653),(1061,1148555906575171765),(1062,30528697710515314441437220),(1064,7859141737249454235781),(1065,1747442840008957956),(1066,382848854380298244),(1067,1026918033095172228),(1068,3320765255824190062636),(1069,1080994217999442085),(1071,3800290512154562715652),(1074,17047224375),(1075,4575067281746565644332),(1076,1098981675722277045),(1077,1013423726350483601),(1079,572019281995685929),(1080,1837530776884428881),(1081,1148540514956067020),(1082,127008962683044),(1083,1153027620096835617),(1084,563003285440167968),(1085,2361457992901419450412),(1086,567485442510143532),(1087,1148538315999994054),(1088,69826572435535),(1089,1108007568553975958),(1090,216195324652560409),(1091,508942496047636512),(1092,118207634522244),(1093,17531453733450005950554116),(1094,68726725025845),(1097,37480722248671019093557292),(1098,15089819488501457166344),(1099,14429642884),(1100,1153045214162182304),(1101,15089819488502061203481),(1102,1013430323420250259),(1103,140204712845505),(1104,68727060865060),(1105,972895730905170070),(1106,118210453495989),(1107,1098984424568447157),(1108,572010485097603104),(1109,140202162692279),(1110,84122438541444),(1111,1837530776884387921),(1112,1148557009375445207),(1114,1139516820946157680),(1115,139100905971776),(1116,77380144830940816776732848),(1117,4575211414528975290444),(1118,1108007568621101239),(1119,74356907728502485467472007),(1120,56629546901545),(1121,1787959290313760772),(1122,14430036070),(1123,47832447131655),(1124,1787959291186192388),(1126,1148557008100319425),(1127,175375997321260),(1128,139102986625237),(1129,130299712094288),(1130,567488741313462316),(1131,9076798002144061350041),(1132,1148557008704118973),(1133,508960090381090833),(1136,567488741514788908),(1138,1148555359906676951),(1139,84122774061188),(1140,9408979022453853921468),(1143,959370087072440498),(1145,12282159236),(1146,4132476041012858945552),(1147,68010194880083211127767208),(1148,74357424237336549335089320),(1150,68725651284027),(1151,1842020078028251140),(1152,119861197504711),(1153,4649007395824112091212),(1155,9408924951217557602464),(1156,125909182677205),(1157,55531578957860),(1159,1148550409084174481),(1160,127008492945623),(1161,1035925232349929606),(1162,46184589205510),(1163,563003285842878496),(1164,46182978076676),(1166,9408979023553701462238),(1167,563000535318634528),(1168,9224480056519031562418),(1169,8117526762519275151494),(1170,1139542110049312935),(1171,1040432681274720422),(1172,68725181653069),(1173,1153061708514443439),(1177,1013430876733087897),(1179,9445818456959444811991),(1181,1135029716073300092),(1182,1148545463832297679),(1183,9445881521099398504670),(1184,140202162692249),(1185,1085491219885859020),(1186,1040450275608412310),(1187,972883634733392008),(1188,15369699541),(1190,140754603090127),(1192,14647165178680061501444),(1193,8892402627796626940069),(1194,1062977070777933988),(1195,4685909894469454929945),(1196,9445881507353825247377),(1198,15101255815),(1202,77379554490087314971697305),(1204,68723839246372),(1205,604183655912805809705442287766),(1206,9445881516150992003248),(1207,2597141),(1209,1108005919353659542),(1210,8892375602351109079176),(1212,1148557009375502556),(1213,1148555359906676919),(1214,959367887847833764),(1215,1031425482020004004),(1217,30829748465705265861550086),(1218,14631419981),(1219,1098981675453817001),(1220,125906363785385),(1221,1148550411634393254),(1222,4685878361574743662636),(1223,68725986992188),(1224,15101280465),(1225,101167352037529),(1226,68725651185709),(1228,828750302635278481),(1229,869287647553724551),(1230,118211795656837),(1231,15369691349),(1232,140204713058535),(1233,76473782561602588071436305),(1235,9445746381770670342297),(1236,69826371133527),(1237,110016861775407821233815596),(1239,15369732309),(1240,10805051408),(1241,828755250907390102),(1242,1153027619828400189),(1243,12839492372788973043793),(1244,9445818456959310536864),(1247,436884902009765913),(1248,127008022667411),(1249,15369674905),(1250,16980386005),(1251,9445818439364641202336),(1252,563012080190726176),(1253,1837521980522930254),(1254,968379483134885942),(1255,463926290647785513),(1256,56628540153878),(1257,14227513369),(1259,139103322218702),(1260,9445818456959444811989),(1261,3800434650984487641092),(1262,1098999269653274821),(1263,120960574873781),(1265,28588912984068),(1266,88255274414892394825711620),(1267,47832447107097),(1268,8302007716804031619208),(1269,8301994206005149507720),(1270,140202699505868),(1271,17114587340),(1274,307043285955912527111399260236),(1275,68725651284013),(1276,292766964148019217),(1277,1040455223477985427),(1279,69826371084375),(1280,38386900045993434027507756),(1281,140204712927415),(1282,124809335447748),(1283,53332622811168),(1284,3763342978612457422852),(1285,180152781791870980),(1286,1107986125795041430),(1287,3542193746401240399948),(1289,69826572550223),(1290,1783478785128718412),(1291,120960574496901),(1292,959367338091946117),(1294,1148550411634647206),(1295,3763541157889266212870),(1296,463901001410486280),(1297,508960090381033489),(1298,436899746758729745),(1299,463918594066292761),(1300,122056999174279),(1301,1315079681447624741),(1303,161082346160172),(1304,17531343052985563626119172),(1305,68726725238869),(1306,38085295888475773427105836),(1308,972895729361354905),(1309,123709488038041),(1310,31131979925116371207553049),(1311,69825901371471),(1312,56630687637511),(1313,8302034753247350358161),(1314,15053106176229332729888),(1315,68726724976693),(1317,1107986125795172502),(1318,30238046232583),(1319,391843405828792327),(1320,123315045795677840750624845),(1321,222109872169004),(1322,309514329703916443748513726508),(1323,240189082819664412155060797484),(1324,15052980065543490486348),(1325,1787976884513071108),(1326,843823),(1327,319781964573900807),(1328,1148557009711014110),(1329,801732003204415542),(1330,69825297244231),(1331,4706088545150464891001835246321809),(1332,26391433519140),(1333,1148550412104376542),(1335,68726255222829),(1336,675609217633534004),(1337,1765480327457226798),(1338,58035117810536893215408182),(1340,1031423831544316038),(1342,68726255263789),(1343,123707407655065),(1344,1139543212245655728),(1345,722987208006830026910370938884),(1346,68726725025851),(1347,869295344537772182),(1349,4095636601008636354566),(1350,74357498236005667501957255),(1352,7969862735186661417110),(1353,1139543212245418148),(1354,68723436593188),(1355,4169450606048332800039),(1356,1783461190459383852),(1357,869298094323564697),(1358,1035923583082487951),(1360,1153061709118423223),(1361,563009333223661605),(1362,495452588557656105),(1363,7084364945110549839896),(1364,391856053635039236),(1366,77380660758732454125559833),(1367,77380661294669605875671081),(1368,30830486412029407640477702),(1369,869296445055221784),(1370,972878685320454276),(1371,222105711337516),(1372,972883634666340505),(1373,1013428675763691673),(1374,1040432131384615078),(1375,12953329760),(1376,1085493417432424617),(1377,9445881516150320717996),(1378,10201243701),(1379,77380661420849022000414892),(1380,144128933447737351),(1381,819738700769837109),(1382,563005484933021741),(1383,563009333223759925),(1384,1751935993067790380),(1385,1819489987679658030),(1386,100615448477828),(1387,79169199546393),(1388,10805780576),(1389,10805780496),(1390,725163660230271068),(1392,15435939878),(1393,140202833535100),(1394,1324114368224616454),(1395,76471531788648106408878230),(1396,224855832338438),(1397,14905541237437054328885),(1398,572019282331312175),(1399,3136207730449156767750),(1400,123710025187532),(1401,288262265613172780),(1402,1139532216055480524),(1404,4021678471983831351342),(1405,4095668111911370047540),(1406,72846340961463739788607638),(1408,3579096240098109341700),(1409,69826572550191),(1410,62129655373872),(1412,132506520756388),(1413,436900846203306001),(1414,631424986976148929156377477270),(1415,1112516666678870180),(1416,831929559901757939104627564577),(1417,56629546524679),(1418,567488741514772519),(1419,4648867770489754714134),(1420,508942496047505425),(1421,77380144799410672119685280),(1422,9445818463007429730480),(1423,1044949475913162761),(1426,60480052453383),(1429,436871705521209361),(1430,1044961022799421573),(1432,1071984270166843558),(1433,77380587593330981445533873),(1434,7969822202790015082632),(1436,8412688159253774237712),(1439,972865490711134341),(1440,1153045214162182297),(1441,9445818439364976746665),(1442,508967235126427693),(1443,252566971723193293342576549927),(1445,124806919282838),(1446,70126220757662195010773079),(1447,139103053717710),(1448,9408979022453518598337),(1449,8560302678877800636552),(1450,8560320698225253294216),(1453,51682885427207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26406480850b5d 0x101c03c83750d0a 0x56c08284050816 0x4c02b8217002e) (w 0x1ab42518a9680f3 0x22ea073c5930e52 0x11d4174850d0672 0x11041ee80e70dce)) (q (w 0x276a082c3950aca 0xdb41b88a1f010a 0x2d6c1d88399020a 0x8b402b82170b22) (w 0x41600986850132 0x1f4073837f169d 0x71c556820100b6 0x164c14586ad0ce2))) (q (q (w 0x2142dd40e78a06 0x10f407386a2834f 0x2641168105080a 0x1e4077868501e6) (w 0x5c10b859100ae 0x194c34f40578026 0x15e00b80570d46 0x26da03cc0130d09)) (q (w 0x39e22384430732 0x138c082c3af08ed 0x39c2058a0b1346 0x16c42d686610c8e) (w 0x21414d8a4f1412 0x1e404c80c9045a 0x56c2a183950aca 0x15c2ac857d002e)))) (q (q (q (w 0x39e00980570f7a 0x32452780091231 0xe5403c80990357 0x4c02b87bd01ce) (w 0x4c4331814280af 0x1acc2c0835308ea 0xec4016801702b6 0x18a42f540e78132)) (q (w 0x22043f28ab08263 0x6e401680e70d66 0x5c0ad822d0762 0xab403c809900ae) (w 0x209c3ce405780ae 0x39e2a8820b0486 0x50e3518247057d 0x163c25f89ef00d5))) (q (q (w 0xe6439d862c80d7 0x98602b86a084a3 0xec400480251231 0x159412842838192) (w 0x110c2238a07072a 0x94600985910d5a 0x1564202897b0d41 0x15c1288105099e)) (q (w 0x16443568251055a 0x39c11041058026 0x2b9a073c2430416 0x150c128c9870486) (w 0xe54141809304c2 0x41410b8079002e 0x150c07382608507 0x942073c017020a))))) (q (q (q (q (w 0x39c36e8a1911e6 0x5c2a18283081a 0x5a02bc10500ae 0x15c07a80ef0286) (w 0x22d2073c26100f2 0x5c351824701de 0x98403c805701ea 0x4143f286b2820b)) (q (w 0x3bc0a140e781ce 0x1ab2082c40d0d66 0x5c2c8810501ce 0x1e402b80f50026) (w 0x22dc4c3401384c2 0x15c07a82610026 0x4e00b854300f2 0x14d45a5816d047d))) (q (q (w 0x4c35440178a7a 0x2e411f4013938a 0x1e608189b880af 0x167c1e381030e4d) (w 0x4cc40240e787f2 0x50e14e86b2820b 0xcaa0b6c1911039 0xec2128c37d070e)) (q (w 0xec2130c09705d6 0xa0e04c84770afe 0x2af202bc15300ad 0x3dc3384153829a) (w 0xabe1b084fc8517 0x14cc1dd81c508fe 0xafe2a885870b12 0x70a167c05301a5)))) (q (q (q (w 0x6c00341c381ee 0xe1c28089528643 0x222a191c187064e 0xfc42274343826a) (w 0x1294287437d8836 0x2141a188c886ff 0xb24408882e8707 0xe5400986a48713)) (q (w 0xeae3c787028747 0xc2c1db8a79161d 0xc1e4ae83b5060e 0xc1c37083ab0cf5) (w 0x3bc1d1838d0682 0x36c135844d0202 0x40c06e828f01c2 0x15d42b881ad08a2))) (q (q (w 0x1a9a06ec55b07e6 0x3761d180dd0efa 0xf6c07083b70d4d 0x156c1d180dd0a56) (w 0x1dca06ec3f308a2 0xe5435340e1848e 0xf0417983b2851f 0x217c0b34307883a)) (q (w 0x37620b80dc8617 0x12021a0c52b0765 0x32217fc4f305fe 0x5044f343ab8012) (w 0x247c47e85f0875f 0x153c20f8a6087df 0x15e42ac85a887f3 0x14c473423d847a)))))) (q (q (q (q (q (w 0xbe06b80d1005e 0xc921fec2791071 0x9423d443d87c2 0x8e1e980c90046) (w 0x9636883950d9d 0x882222c3950dc1 0x4c378444d84d6 0x1f1408f444f872a)) (q (w 0x10bc439411f849a 0x11c619c8a0e88a7 0x202a23fc1df06fd 0xeea240c5590b1e) (w 0xd8e076854f06c6 0x11da253c3f70fe9 0x159a254c4790f6e 0x40c3fc44c587c2))) (q (q (w 0x134e1f884508993 0xfb2270c64507d9 0x13ae32280890732 0x1de227cc38f0529) (w 0x16e227ec3c30156 0x107401c4505810e 0x143620b80388a13 0x9044118037100d)) (q (w 0xfa422440378416 0x15760ef81628a2f 0x28d22b8c61f05ad 0x15d623d84770376) (w 0xaea2bbc3f71635 0x1dba2bcc19b032a 0x296422145a988b2 0x21413883428b5f)))) (q (q (q (w 0x175e116821b07fa 0x17ec04b8ac903cd 0x6d42fa85ed0b72 0xd341bc40978576) (w 0xeda0f3c4490886 0x4545544379882e 0x24a422445eb88c6 0x130c58e45f387ce)) (q (w 0x10ac48083b88bf7 0x17f605e87f31106 0x21ea2ffc8970c85 0x22e2301c2a10546) (w 0x20dc5994605870e 0xb6419541f383e6 0x187e25d848c8c2f 0xe92314c1cb0a45))) (q (q (w 0x155c46b430f861e 0x1752322c3c50c5b 0x165c49f464d8aa2 0x180e14e86028ca7) (w 0x1f4a32bc4bd0919 0x16740f943d387a6 0x164c2a7858483e7 0x198e055878a8b0b)) (q (w 0x121a333c2330775 0xbe422c848f038a 0x71627d84ff0aa6 0x2472243c0531159) (w 0x13ee276842f0a9e 0x97c2b38afb0b01 0x21c42a44ff8ad6 0xc0e18189448cdf))))) (q (q (q (q (w 0x26aa339c0f509fd 0x28c233ac18104be 0x65c2324677816e 0x19ce339844288cb) (w 0x97c3b082770549 0x18bc30a8581037a 0x19fe2af85868cf7 0x12fa344c5970f85)) (q (w 0x1d8c4bd44bf8b1e 0x29742d983ee8d6b 0x94c07d89b28d6f 0x6dc011879884a7) (w 0x1ae604285b0836f 0x171235ec0ab0e69 0xb5a297c52f0a56 0xbf4546400d801a))) (q (q (w 0x6b411242fd8aaa 0x16f20d6c12b08d2 0x8c610582210462 0xd843f688330655) (w 0x1ebc2b1876f0906 0x155422c820b0a7e 0x8c40c4818b0a92 0x155429f826504c6)) (q (w 0x8c62a4820b08b2 0x1fda0d6c5490359 0x8c40d6818d0166 0xbf20d6c20b08b2) (w 0x6b60d6800708b2 0x1c1c118c3950df5 0x116459681ac84c7 0x15e2aa8056835b)))) (q (q (q (w 0x1a92132c4910d39 0x123c0d642fd851e 0x86c33686a2835b 0x8d4105825c8923) (w 0xf2c167423f847e 0x151c16f8656859f 0x16f607e837c8ac7 0xb642e2c3870639)) (q (w 0x15b40da84de8caf 0x137e48f88fd0576 0x1b0e2b5825f15f1 0x4c6177813115c9) (w 0x1602177c5471241 0x165c4a646c5837a 0x1b262a587668d8f 0x1e7a389c3cd1681))) (q (q (w 0x40443547158a82 0x1c8e07d899a8e2f 0x1d321c2c3f70709 0x40427c4727878e) (w 0x181624c860489f3 0x4c21b1c43506c5 0x16841c44131805a 0x1a6404486ca8713)) (q (w 0x187e16d861e8d97 0x10662ca855f0831 0x1ca634d896d0655 0x86a399c27713f1) (w 0x1cd613c85690332 0x191c25683ed0acd 0x61c40943ed8bde 0x1cde4c884c88c8f))))))) (q (q (q (q (q (q (w 0x8da3a0c19108c1 0x111436f47458482 0x1d360da8162888b 0xb8e24782e308d9) (w 0x154c22c848f0e91 0xe5400986f48e93 0x1d3e2ab86d68deb 0x299237ac6f50e01)) (q (w 0xd342c0435186a2 0x4c358434f869e 0x11f23aec6a50ea3 0x134a3b1c1b9037a) (w 0xfc448444d38836 0x1dae07986808ecf 0x10343b7c4750b01 0xf1432142838506))) (q (q (w 0x198a3b9c0ab0c87 0x10b42c34663878a 0x4442dd442d8abe 0x1df624983048ef3) (w 0x6a3c7c0211499 0xfc4499401b9322 0xf0c052881a8f33 0x18f60e9863c8f3f)) (q (w 0x101c19288710a2d 0x1e0228bca450816 0xf042644781871a 0x15a2264c5a1071a) (w 0x1b123d4c4b1016e 0x16544ec47b7881a 0x1eee2f788528f73 0x24523e1c0f510f1)))) (q (q (q (w 0x14142fa47c7840e 0xc942598a328fa7 0x15e42b447d58cba 0x1b0e36185668fc3) (w 0x1e8a03cc5a100f1 0xafa3d1c18d0f5e 0x15642d542bf817a 0x137e26f84488f5f)) (q (w 0x1d61f480750881 0x15842b585d91369 0x18ec23d45619542 0x17dc45745d9845a) (w 0x18ee14d84491392 0x1102141c2830459 0x1fd61b687ed8816 0xa242a2886903f9))) (q (q (w 0x1dee2cd877a83fb 0x1a7a3a6c1350e99 0xa2434f47f78f8a 0x1efe19a87be8ff3) (w 0xcaa404c3f11285 0x2462284c50d0a12 0x139c535450d80be 0x1dfe2cd877e9023)) (q (w 0x46c2f1829b0add 0x1dc2409c0110adf 0x212c34f481d96b6 0x82c122897c903f) (w 0x209e214867e9043 0x2632414c95d000d 0x15aa415c73500ea 0x44c2eb482f84e2))))) (q (q (q (q (w 0x1d2e055874a8baf 0xf343adc3f70eb5 0x20ce05a87309063 0x494129872311cd) (w 0x3ec51c42539536 0x20d612783c50e47 0x23a439e885b0439 0xef42fe48378512)) (q (w 0x20e6120869e8bfb 0x1e2423c4c905f9 0x1a7a423c84707ee 0x168444c484b938e) (w 0xbf41958103078e 0x213c1f88078909f 0xcaa03cc6af05fa 0x132403c437986f2))) (q (q (w 0xf1c3ad40798d5e 0x213e143869e8eb7 0x1e6357884700f1 0x1582423c8a50d3d) (w 0x91c2cb87850fa2 0x103445286a68ac3 0x13fe15884fe8f0b 0x1e1634f87850ce5)) (q (w 0x180407981e905e1 0x17ac31787c70f76 0x12c43568261147e 0x9ac3e285691006) (w 0x1a942a587b7114e 0xac4353869d0d56 0xf9c1f4820b0482 0x1a7c452878507c2)))) (q (q (q (w 0x47c05980e083d3 0x1a942a58851000e 0x38610582410c32 0x185432d86750549) (w 0x1ab43db8a3f0c5e 0x7a422e81ad0d4e 0xf841f482290562 0x1e141f380e1114a)) (q (w 0x103435340e18d3e 0x1a7c45280e1023f 0xf9c35240e18d62 0xa961f5856a83d3) (w 0x13fc1ee862b03d1 0x1a7c34281850a56 0x2a434f88a5023e 0x38607086b10d0a))) (q (q (w 0x1aa208fc3dd135d 0x244a070c07901c2 0x6161638b430bb6 0x210c14380e51045) (w 0x1abc07086b30482 0x7f42e540e18d3e 0x904070859d0512 0x1bf2070c6af0d3e)) (q (w 0x155c2fe41fd889e 0x85c3e5868e8483 0xa261d186a6850f 0x1fba19bc3371229) (w 0xdec19543eb87d2 0x12c6042879686f7 0x130614f8ad30981 0x17da181c0bb0605)))))) (q (q (q (q (q (w 0x16ec28b44ff84ee 0xe001869e8b77 0x24a43b045cb8112 0xa7414d84e48bb7) (w 0x17f605588a28bd7 0x2282019c0331031 0x18061f384a50fd6 0x182075c06901d5)) (q (w 0x18603e80770342 0x17c203bc87f0655 0x142c0b3407d8706 0x1f61fe807c8343) (w 0xe0e0778a4315ad 0x2b42285c13b0ab9 0xb841ad455d852e 0x18662a7867e86b7))) (q (q (w 0x1a7a33ac9951629 0x14b41d442218442 0xbcc1e285fc8d1f 0x17f644483b485e7) (w 0xfb23c2c98d0cf5 0xa8419884130546 0x294a3cbc9ff0b02 0xe2c3bf47c58fc2)) (q (w 0x1f1e219883c8eff 0x110a107c20f0d3d 0x93c34f47cb87c2 0x15e62bc888c849f) (w 0x1a7a20ac0af0829 0x89c34f42238446 0x896112869e844f 0x1a7a10ec21d0d3d)))) (q (q (q (w 0x152c34f45458a8a 0x15262a4869e8a97 0x1a7a126c24d0d3d 0x90c34f4125824a) (w 0x916122869e8487 0x1a7a105c20b0d3d 0x49c34f4285850a 0x4ae095869e824f)) (q (w 0x972096c12d0d3d 0x85c12b425d842e 0x95610b825484af 0x812097c217025d) (w 0x20fc34f4205842e 0x192e325869e8fc3 0x1a7a3e4c7c90d3d 0x205434f479d8f3a))) (q (q (w 0x1fbe406869e8fd7 0x1a7a406c80f0d3d 0x249434f473d8e7a 0x146628c869e901f) (w 0x1a7a31bc6370d3d 0x23dc34f48159246 0x208e4b5869e9033 0x1a7a41fc99d0d3d)) (q (w 0x25fc34f48439312 0x214e4ef869e90a3 0x1a7a42dca190d3d 0x292c34f485d941a) (w 0x218e53a869e90c3 0x1a7a434cab30d3d 0x205c34f486b954e 0x1d5e3ab869e902f))))) (q (q (q (q (w 0x1a7a436cb2d0d3d 0x87c34f415382a6 0x1136226869e843f 0x16421c4c3890d3d) (w 0x2a6c34f4591842e 0x222e477869e9113 0x1a7a424c8490d3d 0x85c00e46c98d92)) (q (w 0xde01b869e803b 0x1a7a10bc2170d95 0x1e6434f41ad835a 0x1d163a2869e8d97) (w 0x1a7a3ccc8210d3d 0x20d434f425384a6 0x5460a8869e9043 0x1a7a0c2c1850d3d))) (q (q (w 0x180434f4835906e 0x1a7e0f081688c03 0x1942171c45905c5 0x15a4509850f079e) (w 0x16221e7c3310b02 0x19462a6858d0f5e 0x26423d7c26b0ff5 0x186620f84550c32)) (q (w 0x13fa406c80d08d9 0xef42bd44ff84de 0x20de25283ce8af7 0x14ac28486650749) (w 0xe961e0875b074e 0x105c1db808107b5 0x14b418383a50656 0xf043ad83a70a56)))) (q (q (q (w 0xfc4419832a8103 0x20a2183c08107ee 0x10741a083a905c2 0xfc41e0832b1202) (w 0x206183808107ee 0x1d02183c9a90f2d 0x10a42c14341832a 0x8921d2c54f0abe)) (q (w 0x1fe42ce880b0a76 0x6b400143db8a92 0x10760e28794882f 0xb6c25d849908cd) (w 0x160e306865c8a13 0x1d82259c3390965 0x49c235460d813e 0x6f42884741893a))) (q (q (w 0x83c1104797839e 0x291c08984b29017 0x118a259c181152a 0xcde0448461066e) (w 0x1ab21c4c1030711 0x4c35348298276 0x1a1451286709067 0x22464cf86a6911f)) (q (w 0xc9e193861f0609 0xe4408f89c3111d 0x47c2b5461f86d6 0xab4353411f84ea) (w 0x1dae3b58698855b 0x25241e3861f0d51 0x25241e386a88c3f 0xbde02682f6911f)))))))) (q (q (q (q (q (q (q (w 0x17544bd8257037d 0x13b417b831706be 0x80c2cb8604837f 0x10b428a87ce85ef) (w 0x1ce4036818c8c0b 0x1b6276843506d2 0x1e4a1b4c20f0a7d 0x1ecc2c0835108ea)) (q (w 0xa8c1f483e113ce 0x270c342840d0ace 0x223c44884a30a06 0x160423a87188a7f) (w 0x1a642e489e70f66 0x12e4448840d0a7e 0x11d644784991386 0x279c3d9876f0581))) (q (q (w 0x1726042853f881a 0x56c35380130d32 0x1c0415187d68edf 0x1e1229fc0850a7e) (w 0x10341cc8a3f00ea 0x2a5429f86910d2a 0x1d0410d876f0e6a 0x25241de89c302b6)) (q (w 0x42c2a3848d111e 0x126416f847508d6 0x59458f847a8a7f 0x1aec380847b8276) (w 0x160409c8a8a8e83 0x8b403a87b30732 0x2642068a270e32 0x1d0434280130d3a)))) (q (q (q (w 0x1234235810b0a7e 0x270c16f854708ea 0x187c4a483bd0932 0x11ec3564475911e) (w 0x1a7430f849905be 0x1a3454285ec88f7 0x149c27185970cc2 0x59c0e581b50322)) (q (w 0xba426783170076 0x4ec460847905ce 0x1a1c34d86950d32 0x14542c645278a06) (w 0x20a436089ef158e 0x128c25e852713ce 0x2c243c8846b0a72 0xb7c23d810b161e))) (q (q (w 0x11d430f84991386 0xf742b3447b8026 0x1ac425189af0a2b 0xb7c2a3847b091a) (w 0xd9457a447b8026 0x6942c789790a3e 0x126416f84b9097e 0xd9629a85d0834b)) (q (w 0x49a23dc47b1121 0xd9225fc10b12d2 0xcaa21ac4ed086a 0x2c2423584350c0a) (w 0xb7c29c85350932 0x86c25f8674886b 0x1d7425fc1270216 0xf743428099045a))))) (q (q (q (q (w 0x270c1ce8435140a 0x224423d82df08ea 0x10d423a86b2886b 0x9cc35c8a72886b) (w 0x12fc38c87d70282 0x4cc50e89af07ba 0x8b410d81b904be 0x1acc0858013010a)) (q (w 0x12643c8812708ea 0x224404c843508f6 0x9a20a0c9c30d0a 0xf6432686b5040a) (w 0x1a62102c55f07aa 0xef43488013023e 0x1ca2134c9c31292 0x15f4102859705ee))) (q (q (w 0xb7c56084991386 0x3bc15243d58406 0xf5434d840d0886 0x9a434687470406) (w 0x1a4434580130d32 0x223c4a483bd1386 0x9a60ad83dd0282 0x148c26789a90d4d)) (q (w 0xa9610185670946 0x110c0778a670ed5 0x1c1436d840d169a 0x270c3598203054a) (w 0x187c4a483bd0932 0xa9616f8141111e 0xcaa1eac5610d41 0x25b41ea86db040a)))) (q (q (q (w 0x1264152859705ee 0x2b041ee8141111e 0x7ea152c20305be 0x187c24c82a50972) (w 0x25241de883283f7 0x7bc3c18316854b 0x169c294851f02e6 0x1b6c08f86cc82e7)) (q (w 0x5ac0b88236823f 0x23d401e8b0082d7 0x3241d58443069a 0x1a9c3e683990892) (w 0x24c276832b065a 0x8140b580170a46 0x14d429e8173023e 0x151c233848d08d6))) (q (q (w 0xf1c1de84990a06 0x2b041ee81410c3e 0x223c152826905be 0x124200bc94903f6) (w 0x47e15281fb0216 0x5ae38289570dd5 0xcac0df830d00d9 0x110a036c539040a)) (q (w 0xef403687cd055a 0x2b3c366406d87ba 0x21d43c8806d0db6 0x128c25d811f161e) (w 0x9a40fd82a5002e 0x12644e182df1582 0x504447861f1292 0x1454358401787ba)))))) (q (q (q (q (q (w 0xb7c549846b0946 0xf1c194406d8932 0x8cc3e0411f9292 0x12142aa82ef045e) (w 0xcac18283d70d4e 0xc9c44786b3023e 0x126416f8019062e 0x144a483bd0c3e)) (q (w 0x151c00b806d025e 0x1afc5958680823f 0x1474049807f0ace 0x14ec23382390946) (w 0x2b0c2c6836504ba 0xcac1b0835f0c9a 0xc9c08f8551040a 0x4bc0028019062e))) (q (q (w 0xef424c82df0a8e 0x270c1ee888f0c3e 0x5c036801d1292 0x97447c401983ea) (w 0xca4280401d8b2e 0x14d429e801d00ff 0x6744a984670a52 0x640c38563097a)) (q (w 0xf1c24c82df0a8e 0x1b44a489c30c3e 0x25241de8833002e 0x6603a867a802f) (w 0x5e0a080170d41 0x4c20686730db5 0x270c368868b0dba 0xf740a0888f077a)))) (q (q (q (w 0x1fa00ec0171292 0x128c294851f0382 0x1a62036c3dd0ace 0x1acc1ee806d02d6) (w 0x133c314406d8b4e 0x8fc099847902c6 0x4b435d853511e6 0x4c37a84670216)) (q (w 0x210c03684b91526 0x151c00e81ad01c2 0xf1c1de85031386 0x5c4a4888f0c3e) (w 0xaa200ec2df0932 0x247c1a68333080e 0xf743de84490886 0x1ac428185150d46))) (q (q (w 0x270c1de845d0d4e 0x223c00b850301c2 0x252430f801d034a 0x5e4d781410d42) (w 0x16cc22383731429 0x1b610381a6803b 0x108a03fc3ab0b75 0xe643c9411f8b2a)) (q (w 0x50627f81d8825b 0xf840ca82990c19 0x3d414f82bb07d2 0x5ae13a856b111a) (w 0x24420b8c4090f95 0x1f520b9c41f0782 0xf0c3164187869a 0x6762ab88bc832b))))) (q (q (q (q (w 0x12a20d2c275131d 0x66c23241bf89c6 0x7ee17384fc83b3 0x167c1e080dd0e6d) (w 0x11f206ec0e705fa 0x274c14340e78c26 0x82c1228822840b 0x2142dc84c0845f)) (q (w 0x1c7407a87b08467 0x8e637486970e1a 0xcc414c829f1401 0x8fe3da84d10fca) (w 0xd3c26d841306ad 0x25604a85ac84d3 0x1e02143c1e90d61 0xa7c27f42a9879a))) (q (q (w 0x5c431783250f8a 0x1c8a156c0f706e6 0x146441a42ef877e 0x5f434e42f78a8a) (w 0x1cf41a388e882fb 0x1a72182c5450ff2 0x27040034127824e 0xc5e42386a0861b)) (q (w 0x1a9a193c3c50d79 0x2c442e43339042 0x1c05380cc869f 0xb12066c24f01f6) (w 0x334405854910ae 0x94c127888901f6 0x93e4008332819b 0x7c199821f1001)))) (q (q (q (w 0x18aa00fc889019a 0x152c135856b07ba 0x7c12787f90d62 0x126024869c803f) (w 0x1a72066c9c30da9 0x14e4329417982f2 0x1a2210fc42f05fe 0x4cc116424f8866)) (q (w 0x139c1b280990906 0x1c9448042538a9a 0x1f8434242ff8fe6 0x21840348a9c8667) (w 0x2b5c531842701da 0x15f4077820b0452 0x3d435483330aa2 0x216c10443578666))) (q (q (w 0x112c0e382fd0fd2 0x63442287390b2a 0x6ba0e3c4270aa2 0xfdc1f8832b01be) (w 0x3aa06fc18905fa 0x71a075c18b0fe2 0x1c21380eb01be 0xbf41e3838281d7)) (q (w 0x2f405c80b301d6 0xd5c3548ad7084e 0x3bc158833301ea 0x63406f815081d7) (w 0x133c27287390362 0x1ed4542847f160a 0xbf435784a503be 0x3bc56b86ab0d62))))))) (q (q (q (q (q (q (w 0x6b423985510afa 0x20441058057000e 0x54c34e8a03084e 0xa3423f405781d6) (w 0x15e02b868481bf 0x54605480bd0166 0x1f840a9c7bd0d51 0x1d6c195415182a2)) (q (w 0x3a402b82fd01b6 0x2b5c38b842701de 0x5cc0a881530d0a 0x15e3f080eb02a6) (w 0x3ae354824514fd 0x3bc05489990515 0xcaa075c0eb048a 0x109420d82fd0e4e))) (q (q (w 0x14ac2ab803501da 0x3bc05c8227046a 0x205201ac0eb02a6 0x155c0ab82fd0c8e) (w 0xbf205cc227046a 0xf7405c80bd1032 0xac4105815b0ad6 0x216c00340b98aca)) (q (w 0x2ce05e80b305fa 0x1d5c00380830525 0x155c17e885b0f92 0x82c05982270a56) (w 0x55c32387568107 0x2e2059c227046a 0xbf42a5822104d6 0x1a7410580b3017a)))) (q (q (q (w 0x2ce15885650106 0x88c08582b702c5 0x2f409982fd0a96 0x1a740598817124e) (w 0xac410585650106 0xd601a80eb02a6 0xa242ab80bd044d 0x13e201ac0350d62)) (q (w 0x2b5c2b5808387ba 0x2ce0758153056a 0x109417a84e91049 0xf1c1be875b0656) (w 0x2b5c07786af0726 0x2cc356815305fa 0xad43fd40b981d6 0x1ab40d686ab0172))) (q (q (w 0x12bc3df845e8173 0xadc14c816082a3 0x5865208a7d053e 0x2e40b0888f0d55) (w 0x1a7405986a705fa 0x15c35987bd0486 0x13e201ac0eb006a 0x13e4144405787f6)) (q (w 0xfcc398832a8167 0xa2405e80570166 0x54c56b80350d62 0xd6075868501d6) (w 0x15e1c684990ef5 0x92059c5590585 0x75205cc6d10026 0x892075c09f02e2))))) (q (q (q (q (w 0x1a720b0c56b04d6 0x7c3424171893e 0x62e21883008313 0x199a0d7c5510859) (w 0xe543ae41b18a6e 0x7562a78826838f 0x2442104c3c7094d 0xf0430c428d885e)) (q (w 0xade10587448527 0x1f1a161c3c51471 0x152440643018a9e 0xd5e13a844c8667) (w 0x8ba09fc4dd027d 0xba4134422f9386 0x7de0fb869c84d3 0x1a720fcc1f90d39))) (q (q (w 0x7ac34e41218242 0x806100869c83d7 0x1a72101c2030d39 0x127434e42e98936) (w 0xe0e24a869c86bf 0x1a721c9c4970d39 0x93434e4247848e 0x7be0f7869c849b)) (q (w 0x1a720f6c1ed0d39 0x17434e405b80b6 0x146028869c80bb 0x1a72026c04d0d39) (w 0x92c34e4125824a 0x90e121869c8497 0x1a720a3c1470d39 0x53c34e41498292)))) (q (q (q (w 0x5360a6869c829f 0x1a72091c1230d39 0x15434e41298252 0x52e0a5869c80ab) (w 0x1a72087c10f0d39 0x5ec34e417582ea 0x5de0bb869c82f7 0x55a0aac15b02a9)) (q (w 0x56c097415782b6 0x96e0ad825a825f 0x9721dfc15b0941 0x56c12a425d82b6) (w 0x9561ca830682b7 0x11b2183c10b0449 0xc621eac549024e 0x1b7a1ebc3c500ba))) (q (q (w 0x1a1ecc6e51386 0x222a1f9c6cd0296 0x8d21fbc20b048a 0x11ba1fdc14d048e) (w 0x81c11944098a8e 0x171c25983ee8467 0x21432e85b90b66 0x1ada20dc06d040e)) (q (w 0xd4c09644238046 0x1edc4d487b300ea 0xaf40b34353881a 0x1740bd42bd8676) (w 0x10be1238926884b 0x8ee2ab824b0475 0x30412e820b0bb9 0x13d432844358db6)))))) (q (q (q (q (q (w 0xeec18483b6889b 0xb1e12682c68613 0x7be0fc81ef0319 0x344067815b00b9) (w 0x141e5835a8777 0x1740b8831a800b 0x534123880686b7 0x119621086ee88bf)) (q (w 0x27aa033c06702ad 0x28c548446b80a2 0x1026502840888df 0x11d61d685910de9) (w 0x1a23dc14d0915 0x46a23ecb350092 0x4840ba44858022 0xd74019832082eb))) (q (q (w 0x1e542478459038a 0x197a019c2f90aa6 0x267c37841c584ea 0x55c11b43218112) (w 0x82c1fb88bf0c8e 0x55e00f8551048a 0x1e62048c0e50121 0x52c54340e5824a)) (q (w 0x4a417240ad815a 0x882172c26508b2 0xe9e2a583a70f1a 0x8d4202813301c5) (w 0x4ba071c4d10fca 0x844217412f8646 0x5ec0fb81eb031a 0x7ba0f5c393029a)))) (q (q (q (w 0x92c11d817b0422 0xb6c24c85c48423 0xc8e092821c8477 0x5e2217c44f0e1d) (w 0x21420acc17d02b2 0x6ec3d24179824e 0x5d20ddc1cf06fe 0x1e8c00381f700a2)) (q (w 0x534298853d0426 0x2b63ac845f015a 0x12941338a4711a9 0x2a543bc832482eb) (w 0x120a0fbc4ad0956 0x53427a853d0726 0x2b62a680ad08be 0x113e0a682650b51))) (q (q (w 0x9141058357110d 0x10341304357806a 0x122e44f81fc84c3 0xb1a246c54f0ec9) (w 0x61411b44918406 0x61641c820b006e 0xade3fb8147056d 0x156405986590f39)) (q (w 0x123435144958a8a 0x10a432244818902 0xc9e02e8326891b 0x93410e44978eb2) (w 0x15143fc85728937 0x127e0ee8a20893b 0x14a2250c0dd0dbd 0x129e17484bd03f2))))) (q (q (q (q (w 0x12a63b68777000d 0x12341db80cb02b1 0x25d41cd82dd0806 0xd6c02e82fb0ed2) (w 0xf042a7841f02e2 0xfca065c79f071a 0x1d644d342dd8426 0xd6e1e4896485f7)) (q (w 0xd6c2bb880908a1 0x19a1adc3c9020e 0x11ac23e406780d2 0xf24083846f0492) (w 0xe6e2698af08493 0x41c1e4835b0aee 0x11441f88990820f 0x109c1adc3c708aa))) (q (q (w 0x131c0918468876f 0x14400341238a82 0x6a40be40498092 0x10cc58640518346) (w 0x10cc15f41a38aa2 0xafe12186368353 0x1a2a1f9c2b5131d 0xa9a201c0f5006a)) (q (w 0xafc35042a7919e 0x11be2828ab688a3 0x1ac223ec41f0329 0x1204355448d817e) (w 0xf1439644818d62 0x1a8225ecac50977 0x264414a447d88fa 0x12fe27d89d6852b)))) (q (q (q (w 0xf041c680cb08a9 0x107c2ca8937097e 0x11562d581a88197 0x6fa25ec4bd0d49) (w 0x12f414741bf8cd2 0x15e421d8994897b 0x12f625e86a4897f 0x4440984bf1039)) (q (w 0x49400344bf92d2 0x43c05780a502b2 0x2be25e8450814b 0x8c23182d510a9) (w 0x1c05d830885ab 0x14f410783d510da 0x151411240bb86be 0x5da184c0bb024e))) (q (q (w 0x1e740f688e5101e 0xd7c093805b0612 0x153c21986ab0ce2 0x5de2a285591346) (w 0x179403880b71455 0x1a1401182d50a0a 0x5dc0a987750e76 0x1ac405784bd0976)) (q (w 0xb0a0bbc6ad0d52 0xb0e1f3810f15ba 0xb561f388fd0c75 0x19da161c2c302a6) (w 0xc263ec8015041a 0x12f40bb82c30d51 0x2fc3574177815e 0xd3448142c38d62))))))))) (q (q (q (q (q (q (q (q (w 0x118e2f984430892 0x1caa263c4bb0d2d 0x134e02e83c5014a 0xfbc2fb8627037d) (w 0xd34269869514ba 0x110c224891f080a 0x15f41f388fd072a 0x6fe11484c702e2)) (q (w 0xf1408780a501a9 0x6fc077868500ba 0x29611484c702e2 0x3d404384230d59) (w 0x29616183e7014a 0xaec14b83410fa5 0x9dc13787d281ab 0x35652e802301aa))) (q (q (w 0x12f40bb80a50d51 0x234c11e40a5815e 0xf741ef864f06aa 0xa3c05286a2815f) (w 0x1a140878a3a814b 0x144a0bbc4bd014a 0x6fe5198b050bb6 0x1524234853d0449)) (q (w 0x9bc0df82258946 0x2c640f1873304d6 0x13e41ee8160837f 0x19c414d81be82c3) (w 0x49c2a480bb02c2 0x20c33840bb86be 0x2a141848b190ada 0x1ab435584a508c2)))) (q (q (q (w 0x5dc22886b10176 0x2941fc841f0a9e 0x1a12041c6a3097a 0x1aaa05dc4c70196) (w 0x1ab406a8301094e 0xafc35086b10d46 0xe342ca829301de 0x20c1fc80bb0d5e)) (q (w 0x132a041c0a5097a 0x11a416d831100a2 0x1524093835f07aa 0x1a9404182fc80a3) (w 0xe5435384970107 0x754059832a814b 0x2ee2c985850a82 0x1bf2052c0a51589))) (q (q (w 0x1fe405d40cb872a 0x80402d817c8177 0x1a14511867081ab 0x9ac1124161850e) (w 0x3540b086a882ef 0x1abc1af81270176 0x20c052824d003e 0x1cf40ea83fe81ab)) (q (w 0x1aaa0b0c593060a 0x1abc358817d8c02 0x1aa404180a5049a 0x20c05280d502c2) (w 0x20c052824d033e 0x1a9206ac6a5051e 0xf344f440a5814a 0x12420b0c05d0eb2))))) (q (q (q (q (w 0x14844f6419f8b2e 0x25b43fb84ef1256 0x80c0cf81bf8b2e 0x20c06a80a502e2) (w 0x111c05784488107 0x4a417140a58eea 0x48c0c68215000e 0x53c22c83930a82)) (q (w 0xcaa057c7490292 0xf1443f828d067a 0x35617c839300ba 0xa3c04180890d0a) (w 0x2cc21483fe8247 0x23642a088cd16a2 0x122059c6b10b26 0x4a606880d70142))) (q (q (w 0x165c1d2821f0655 0x1534057414f89ce 0x11a42518566815f 0x67e22c81270a92) (w 0x8da0f1c14d124d 0x1a841058243029a 0x85609180830a9a 0x1a10fc0d50105)) (q (w 0xd62026c04d00aa 0xb4433883a100b6 0x1c40ec8858844b 0x1e74052836d0c5e) (w 0x8941cb8433089a 0x15f43de829b0eea 0x1aac17c8393075a 0x2bc2a285591346)))) (q (q (q (w 0x48c10a821f0106 0x1ac435486a30d5e 0x296132819e80e3 0x17bc2db81d11609) (w 0x15b405b81190bbe 0x1f6425280151466 0x23f434982d31142 0xe5c3b040af87ce)) (q (w 0x17cc48f836d016f 0x2bc07a87c30536 0x35435783e711fa 0xf9c0918083014a) (w 0x9ec2f18606815f 0x2943ed86e481ab 0x20c1f380af0dd2 0x1aa403882150246))) (q (q (w 0x2962a6861a80e3 0x139c3d0843306c9 0x1c6147808300e2 0x2be03880b30105) (w 0x153405782f70d61 0x1c40418123049a 0x24f41a28076815f 0x1524234846d00a2)) (q (w 0xbe41c98459024e 0x1abc057856502fa 0x20c0918071049a 0xe0c290814e80a3) (w 0x1de101859709ce 0x1c403b80510d51 0x20a028c28f0106 0x1a9417e805102e6)))))) (q (q (q (q (q (w 0x23c2ae85ce80a3 0x129424240718022 0x179c2fb8a85152a 0x26fc28b857903a2) (w 0x1c203bc27501ea 0x174c0474071822e 0x23e13a87fa8107 0x1eb2057c9690ade)) (q (w 0x1ce442080a503de 0xe0c273854d084e 0x722052c5950832 0x13d40a4806903da) (w 0x17c43c785b280d3 0xa6c14b80c90756 0x2ce04c80f10e66 0x6c2078c2cd12f5))) (q (q (w 0x8d439f88e5055e 0xf14219819c8247 0x3c409141498d42 0x97435080bd0866) (w 0x156415880510292 0x1ac2078c3950d4e 0x32a091c0f1034a 0x16ac09186d30352)) (q (w 0x2bba065c2b101e2 0x288414b810d0042 0x77c14d89d10a16 0x1abc02880cb0d5a) (w 0x32c44f86a28197 0x1b32078c3950d4e 0x19c037412388aa 0x68c1b180ed0a66)))) (q (q (q (w 0x236c4d84067817a 0x1ac41f3806701de 0x12ec565843300a2 0xe5435380f10196) (w 0x238410c874c80df 0x3b61f383fd0ad6 0x24c1e284330e55 0x3b410b414993a2)) (q (w 0x3c406581490afa 0x3b6356806f00a2 0x263c015876311c1 0xff41ca808b013a) (w 0x1ac4380808913a2 0x15f41ca806f01da 0x1abc07880cb00a2 0x32e24586e280df))) (q (q (w 0x11f4037c06f0d51 0xf0439540ed958a 0x107c07689d10126 0x1caa037c05100de) (w 0x1ab2076c9d10126 0x58a037c2fd00de 0x3c658a88e1039e 0x10cc055864300dd)) (q (w 0x526138898e80df 0x1c52037c06f1589 0x1a9a0a7c459091e 0x9fa037c39500de) (w 0x143c0cd84b70b06 0x1dd412f88e5099e 0x1a120bec1df110e 0x54c0be845d0006))))) (q (q (q (q (w 0x1bc02884bb075a 0x54e21986a90ab2 0xdb40cd83971125 0x16220bec5110a1e) (w 0x1dd40be84cf1276 0xc07a89bf08ba 0x54c38786990b56 0x1bc2be82b103be)) (q (w 0x54e25d8051075a 0xeb400180bb0d45 0x1bc02884bb0d0a 0x1ac40a980cb02a6) (w 0x13d451481548177 0x58a065c7950e92 0xb5443e81b9060e 0x10142c3852d0a76))) (q (q (w 0x2724443844304d6 0x23f40ef854f0afa 0xac42d583f307ce 0x14403780bb0aca) (w 0x3042be886a82a7 0xac4e8417d803e 0x4ec557805f13c6 0x7c37385ab02fa)) (q (w 0x1594028806f0182 0x48a0bec1530176 0xdc40438855004e 0x1594346844906da) (w 0x21a431b419f87ce 0xfc0d041a38d16 0x193c42a8a33027a 0xeb42be81a3010e)))) (q (q (q (w 0x110c224837106da 0x20e431b413d87ce 0x176209ec13d0dae 0x9c33741a18276) (w 0xd341b881a10d2a 0x67c09e84430892 0x274209ec3e70a9e 0x1a34091819f8186)) (q (w 0x48e09e85650dce 0x48c0d1c06f062d 0x1bc05d815302fa 0x68434a412380a2) (w 0x67c35641a18a9e 0x5f409e81230342 0x54c05d806f00a2 0xdc448141238866))) (q (q (w 0x15f42218449069a 0x2ee05d83e7075a 0x1b3209ec7730245 0x100c0d1868d082e) (w 0x48c05d813d075a 0x1a120a9c05100de 0x3bc065413d827a 0x2ec09181530452)) (q (w 0x1441d6813d0006 0x11ba037c43300de 0x2ee013888704ee 0x3b2037c06f0d51) (w 0x2ac40d40cb883e 0x142091c06f0786 0x1a84037841f00ce 0x1ab2033c06f02e6))))))) (q (q (q (q (q (q (w 0x1bc03383c10196 0x19e037817300a2 0x1a82091c1230d09 0x1bc1e0841f033a) (w 0x1b9c05d8718827b 0x32c03380ef07f2 0x14403781230782 0x40c0378173027a)) (q (w 0xa3c357806f00ce 0x177c4f240678d4a 0x1be02f8095018a 0x112036c06d0a2d) (w 0x7c451040458222 0x2560ef85bf0a16 0x2c07b83750039 0x16fc2858a21012a))) (q (q (w 0x11fc541400b83be 0x13fc19d81bd0372 0x26fc28b82770bce 0xd0a00ec1df01ea) (w 0x16e204ac7b5052e 0x2adc04a81670f1e 0x2560ef833b0f6a 0xe54033848d0d4d)) (q (w 0x31635481a50177 0x1a2a065c2771599 0x179c54141238976 0xd3443e87d50372) (w 0x12d422e82770be6 0x26fc07a808710f2 0x4f61f388fd0b96 0x4f4091803508c5)))) (q (q (q (w 0x14403385030afa 0x2ec06283ad07ce 0x4f43f086908247 0x19c281857d072a) (w 0x2ec0918051004a 0x58a062c6a9018a 0x15ac13c885f0432 0x48e1f3808b0292)) (q (w 0x165c42787d11095 0x93c351413d80ce 0x31403381230d5a 0x472091c0bb00a2) (w 0x59c2b581970082 0x218c22e813302c6 0x4f443589cd0006 0xeb4028857d0d42))) (q (q (w 0x60c30785e10246 0x2ec1f380c50afa 0xe02020c6a9051e 0x4ec0108163021a) (w 0x3160458a2113a2 0x1ac205fc0bf0e31 0x14406280bf1342 0x21ca05fc04100ce)) (q (w 0x163c45884fb092a 0x2fc062c6b10a9e 0x61c22440bf80ce 0x263c15a85f30886) (w 0xf9c14d82970bee 0x10405f83e713ee 0x2da091c0670a06 0xad42218449069a))))) (q (q (q (q (w 0xf9c14d8297131e 0xf9c09180cb05a6 0x2de1478041017e 0x19c1ca84810d4d) (w 0x1e9412f8342817f 0x22c05b80bf0cbe 0xaaa05fc0510082 0x58c09c85b90c2a)) (q (w 0x2fc0c0817f021a 0x15f402080510116 0xe5435380c5016e 0x22404e40bf80ce) (w 0x8b40b3808b0042 0x22c0a483fd0686 0x58c06a811c8043 0x22e4c7825f162a))) (q (q (w 0x97c13d896f0119 0x22c22e8003131e 0x159a010c33b0042 0xf9c4c7808b8336) (w 0x1442be83ad0042 0xa3c05f80b70082 0x10d411b40218d52 0x1c6434c84790266)) (q (w 0x14ec26784e7032a 0x107c2c386db0b12 0x1442ca854f07f2 0x106158802100ce) (w 0xe540208ae30da1 0xa442b540418042 0xf7449b408d8576 0x21f40dc8ae0813b)))) (q (q (q (w 0xcac1c5808d04de 0x16242af84cf09ce 0x15f42a7841f0b0e 0x19c010811f0b2a) (w 0x1baa020c28f0082 0x236033850300f2 0x14b403c85090dc9 0x161c2af832b0a72)) (q (w 0x16542a7841f023e 0xe5403385030d4e 0x1b9a05bc0210082 0x1e9423c86d7030a) (w 0x9ac12f82a70372 0x15f405b809d0ad6 0x139c04684cf00a2 0x16542a7841f0b12))) (q (q (w 0xe5403386a707f2 0x1ea020c0210082 0x107c2c484cf09ce 0x1a9c02880670b2a) (w 0x10601083950082 0x16542a7841f1079 0x84020818f05fa 0x22c2b5402180ce)) (q (w 0x1ee03c86a28083 0x12a2045c0670a06 0x17cc0f3408d8f3e 0x17d431f898f0572) (w 0x7340ee83e711fa 0x19c281802103a6 0x23844c7409d80a2 0x2741f38063036a)))))) (q (q (q (q (q (w 0x2ec35480210afa 0xf044ac867080c7 0x7740338595071a 0xa3c031802100a2) (w 0x8635280630116 0x14614d829700f9 0x26fc031c1cd0835 0x102c585406781ea)) (q (w 0xdcc55b83990c5e 0x28f2045c0f70c7a 0x27614d827304da 0x1fcc22982ff0765) (w 0x161a05bc3bd0a9e 0x84219854f0d1e 0xb641de88488177 0xef405d40bf8656))) (q (q (w 0x16ac0ea832b05b2 0x2ee010857b016e 0x1d8c0ba899f0d55 0x2dc2be86b1118a) (w 0x20405d86af0562 0xef41d982e70042 0xda205bc0210a9e 0x267c3b4855f08b6)) (q (w 0x2dc2a5883f017e 0x153c1de857b0766 0x182c01040b78042 0xb1205bc0b70177) (w 0x80407f80690fee 0x146c2c64069849a 0x944090855f0602 0xb8402a831d02b2)))) (q (q (q (w 0x250405a82570ed2 0xef444180390766 0x8405b854f02e2 0xecc33f89008073) (w 0x17540b883bd0bf6 0x153c01c82030b2e 0xe605d8021016e 0x214c1078789073d)) (q (w 0x20fc1d9845b0ed2 0x22c42a783bd002e 0xe401080b70a96 0x22ac01040398176) (w 0x840408039016f 0x9d407a88868073 0x1a8407686ac817f 0x2ec01c8021077a))) (q (q (w 0x195a01cc433016e 0x1a8a05bc17100ba 0xcfc18740bb84ea 0xef417c83190626) (w 0xe435940c585b2 0x35612f827c8197 0x3b61fe865f0ca9 0x3fe13882790be1)) (q (w 0x25cc195410d9186 0x48e225831c8243 0x4e61e0873106f1 0x140426181f90a45) (w 0x92c10881470f4e 0xbcc055817100ba 0x14c097413d8aae 0x4be24c823b1612))))) (q (q (q (q (w 0x1aca0a4c05b16a5 0x2bca071c0ab01c6 0x1eea0a9c4110d8a 0x26458b4173802a) (w 0x91c02681ea82fb 0x120a0bfc45f0426 0x60622c814d04ca 0x15a20c1c0f31591)) (q (w 0x28120c2c56b08e2 0x262c297848313ba 0x5c42a884e7029a 0x92c0a68234830f) (w 0xca43be80f88337 0xf2c50b82e1009e 0x16641db404f8722 0x6762798b3081f3))) (q (q (w 0x67e1e4824b1575 0x159a051c0a30091 0x1b421d882f095a 0xfa452a41a1880e) (w 0x6961be832a8347 0x11820d4c3e913b5 0x2c4422041b19546 0xf84509862e8393)) (q (w 0x1f6c25285f507d2 0x6640b641cd84e2 0x5b610d80110fae 0x16020c9c1931689) (w 0x6020ccc4d7081e 0xa8403e41818aaa 0x74601c86a680fb 0x1ac20eac6f50e31)))) (q (q (q (w 0x1ffc41741dd9066 0x20bc4ca88d483cf 0x7be01c81dc83db 0x1b820f8c5530e9d) (w 0x128437c41f981ba 0x7e60fc87048423 0x1ac2109c2e511e5 0x4c390421588ea)) (q (w 0x19c458c86a2842f 0x13ac32d421f8176 0x89652384b30672 0x1b7211dc0cb0d4d) (w 0x1c1211ec6d10072 0x29ba127c7210072 0x6e40b3425184f2 0x5ac3694257836a))) (q (q (w 0x2bf4109870884bb 0xe0c0a6818f14fa 0x13ac38586f114a6 0x9d42b5833902d6) (w 0x22414e825d111a 0x1bb401c86e0831f 0x1bf401c87108427 0x1cd41518a3c84bb)) (q (w 0xf84319426d8542 0x2e436d4273905e 0x6d40dc87a48173 0x9f6438851284f7) (w 0x1c420fcc1f90df9 0x93c0fc803901ba 0xf0421083b2849f 0x18d213fc2f90aa6)))))))) (q (q (q (q (q (q (q (w 0x1ac44e9860b0fe6 0x1b3a146c6ad0d4e 0x314195428f889e 0x31630584310856) (w 0xa32147c28f0de5 0xe4c0624215842a 0xa3612086a0818b 0x352119c0f50465)) (q (w 0x1344150816d0326 0x35601c86b30546 0xcdc08b82a11479 0x1acc35582a307a6) (w 0xe406a86af002e 0x1a9c1028215051a 0xe40a140d58746 0xa2410280d5051a))) (q (q (w 0x64414b8a3c81ab 0x3d404e82bb0436 0x84131409d8536 0x5b606581dd022f) (w 0x7e41ca80130421 0x93c109419183fa 0x7e619087088327 0x1bea0fec0810d49)) (q (w 0x84601c87110102 0x1ac210ac0210d65 0x8241cd40d581aa 0x1a9a104c3c706b6) (w 0x93e10286ad018a 0x18c43fd89511529 0x6641cc878515e6 0x1034042807504ce)))) (q (q (q (w 0xa0404f41998f6e 0x4b4140c40d06a2 0x1edc4d480750332 0x35412785c9081a) (w 0x8ec0ccc0d502d6 0x32421d81ec849f 0x6e45048a4f16b6 0xa2604c8085045a)) (q (w 0x1acc350817f0d45 0x66412786ad0512 0x8437d417f81aa 0xa5c03b80968513) (w 0x3d42bc8275010a 0x1dc0c386ae812f 0xf7435686b30d42 0x15e40da887d105e))) (q (q (w 0x9d44df809701ea 0x93c1ca828902fe 0x8ea03bc0d50332 0xd7c4aa409784da) (w 0x8d408283b882ff 0x2f41de8557048e 0x25c35386a10d46 0x25e10280d500ee)) (q (w 0x20bc1f4873b04e5 0x2740da816b10fa 0x3d404489bf0af2 0x1dc06a809704ea) (w 0x3fc1f0856a812f 0x2140d385b3064a 0x28fc3db840d00ea 0xfa421e410584c2))))) (q (q (q (q (w 0xe64256827c830f 0x17dc2db85f903ca 0x3241758b128333 0x21428b88ff034e) (w 0x10ec0d483b083cb 0x29444ed41a98732 0x2145928477034e 0x9e42b642358732)) (q (w 0x8d426a8199095a 0x30c1cc81a9105e 0x35404281e501e6 0x66603b80970596) (w 0x796205834b088d 0x1fb2127c0170d55 0x23fc0c142618696 0x16ba136c085034e))) (q (q (w 0x9b61b9826d030e 0x69c47f8b130191 0xfa41f0818713b6 0x93a0d3c1e5010a) (w 0x112420388f50912 0x79413681a70886 0x1abc1ca81050512 0x6c425789da83cb)) (q (w 0x214357824f0aea 0x6a44ca8261105e 0x2140f280c30732 0x6641ca81050512) (w 0x66603b809701aa 0x21f441780f5034d 0x26fc2bc809d036a 0x4140cc827501ea)))) (q (q (q (w 0x1de06a8077012e 0x166404bc1030411 0xa2437e8707013b 0x6c2ff41998422) (w 0xce4fd80328037 0x1bc20d3c4c90dbd 0x31638586fd018a 0xbe41e084650035)) (q (w 0xe4c35380810fce 0x22403b80c50d5a 0x1aa404081a68037 0x1a9c04081f8818b) (w 0x13441e784a5040a 0x6e00d80d500ee 0x1a9a0ccc1990425 0x66400d86af018a))) (q (q (w 0x23ca00dc0770112 0x91c1fd81eb00aa 0xb042bf825480ab 0x1ab402a86a0818b) (w 0x21406280558d46 0x1792062c0d50036 0x15a408d84ab09c2 0xf44133817d0436)) (q (w 0x8b40dc817503da 0x22406280550132 0x35403b801b010a 0x31603d86a880ab) (w 0x12c202ac07700aa 0xa42688331164a 0x1aca014c0c504d2 0x1aa43518abf01f2)))))) (q (q (q (q (q (w 0x15401483950512 0x6e03b80d50036 0x15a457584ab09d5 0x692014c2750ad6) (w 0x5340ce838f0202 0x1acc356821f0726 0x1a84158875b078e 0xa435483950512)) (q (w 0x16c1af8b548053 0x1aa43fd821f0d56 0xa41ca823f0512 0x2ba014c2750562) (w 0xa6014808504ce 0x1aac2758a7d14a5 0x15a419c83dd1212 0x1a9402ac2750ad6))) (q (q (w 0x63c38640af872a 0x1aba057c029015e 0x1aa435986ad014a 0x1dc00d8029015e) (w 0xe640c240a581aa 0x2be1ca827504d2 0x109c19583f10f71 0x5c400b86b3062a)) (q (w 0x1594062c75b0d5e 0x2bc35483950512 0x6c03b8029014a 0x204353401b81aa) (w 0x224052c6a50053 0x1dc354801b015f 0x1de0b586a88037 0x94408dca9515e5)))) (q (q (q (w 0x616089816b84f6 0x1aac089827b0235 0x46c12886aa8237 0x63e03b86af002e) (w 0x99c3fd81bb0399 0x42c25184088333 0x20bc54a8a4707ba 0x16041988620833b)) (q (w 0x2bcc12b84d9007e 0x66437f82df033a 0x46a0ccc2670dfa 0x63c1338199133e) (w 0x197a03bc077010a 0x1aac04285d7021a 0x1f2086c0170546 0x274c03b807d8546))) (q (q (w 0x1de05780d50036 0x2be08981c502d5 0x1abc00b80790dc9 0x1e621b80af00aa) (w 0x29a202ac43700a9 0x159c2568219039e 0xf740a983490ad6 0x1d9c484819d0656)) (q (w 0x1d6c02a86ab05be 0x1f403c826702de 0x1e6209888080ab 0x3b202ac0551001) (w 0x223414f82250672 0x1da057c2750ad6 0x15606a801b00aa 0x1bc400b81850e11))))) (q (q (q (q (w 0x2be044870d015e 0x41414080750259 0x3b63db89a9081a 0x1c34378810d015d) (w 0x297a044c08901da 0xe641d881f70a0e 0x2bcc06180c7148e 0x26a4206823300fa)) (q (w 0x99c354806d0f6e 0x1dc02a808900f2 0xcaa02ac01b01aa 0x109c0d78385023e) (w 0x15411d40778b2a 0x21419a857080fb 0x12943fe80ff0362 0x2263fd81130376))) (q (q (w 0x1aba03dc1c500f5 0x1ec35580af802e 0x15403e83950512 0x221203dc0d50036) (w 0x144443887d0372 0x79c1fe827503be 0x6c0b786ab05be 0xa241e380d500f6)) (q (w 0x1ee02a807d072a 0xa24359809d0d45 0x15403e807b072a 0x19c408480f880f7) (w 0x1c22076c6a30d66 0x18a033c27500ce 0x5c386823901ea 0x159415881c500ce)))) (q (q (q (w 0x1ec03e801b01aa 0x5a40db86ac80c7 0x10c0798609010a 0x243c21686710656) (w 0x1a8c35486c70b2e 0x5f435085510226 0x1acc32f826b04f2 0x6c06a8113152a)) (q (w 0x1abc03d807d00aa 0x1abc00b86ab00c6 0x19e010823080c7 0x18e02a807d00c6) (w 0x6740b381b910f9 0x2fc38482df018e 0x9d40ef8051110e 0x19c1ce808907fa))) (q (q (w 0x18c03e805500f6 0x15b2028c0d50036 0x30c11a81a90a0e 0x2fe036821b0222) (w 0x2fc063819d0615 0x42c08888750d5a 0x1aac16f806d0436 0xe7404486a907fa)) (q (w 0x1f403d806300ce 0x19e06a801b00aa 0xb41d8840b0341 0x5940e7885f1306) (w 0x86406180c702d2 0x9c41fe806d010a 0xff4354806702fa 0x18c03e805500f6))))))) (q (q (q (q (q (w 0x1a1402880d50036 0x10c40c585fc8037 0xfd45a782e11202 0x150c1de88d10752) (w 0x2f42ab8138805b 0x25d441d866480a3 0x1561e38171009a 0x2a92019c3c10065)) (q (w 0x18e3f289d102be 0x1e1a016c7f30059 0x33a033c19b0eda 0x2ac07e89fb0092) (w 0x66a024c01b0786 0x1684083406d8152 0x1ab402486a680f7 0x125c00d40498d52))) (q (q (w 0x2161e485bc80fb 0x20b405b82f50656 0x6c1e4805d071a 0x67c36d40898d52) (w 0x2240cf86d8817f 0x92044c01b0d52 0x6c1d6808900da 0x2841dd40898092)) (q (w 0x6c07e83c900aa 0x8a4354801b02c2 0xbea02ac6af0112 0xa7422282030b42) (w 0xeb404480550dee 0x12400d86a9072a 0x15a40cf87aa80ab 0x140c00d86a904ea)))) (q (q (q (w 0x1243548013017e 0x2ad2044c29d0036 0x3f4351875908d6 0x22400d86a90792) (w 0x1241d682fd00aa 0x285c170812280ab 0x1cbc06740898792 0xf2407e82090112)) (q (w 0x12435483950512 0x1541c9801b00ba 0x2e404786d480ab 0x270c02a4089875a) (w 0x34400d408f8036 0x19e033801a8143 0xd8403384cd0849 0xa3c125814d0302))) (q (q (w 0x99422e801b004a 0xa7437d40678042 0x15404780670042 0x1241d686a9072a) (w 0x1540b0844480ab 0x6c35483ad011e 0x1b42024c6ad0092 0xc3202ac01b00da)) (q (w 0xbe420a83d705c2 0x15600d80550726 0x3bc0e5866d0575 0x92c0a68b3502f6) (w 0xf2c02a80130d42 0x1561c9801b00ba 0x1c400d80c1097d 0x19e00d80c112d2))))) (q (q (q (q (w 0x3043f1406d8092 0xa7402a40718036 0x4c03686b0811f 0x1541ce84730476) (w 0x26c0384055811e 0x6c060881c80e3 0x20ba047c21b0022 0x23c50a82ab07d2)) (q (w 0x1844038822d0372 0x30410d80110106 0x1a8a008c0490036 0x24c3aa407180aa) (w 0x1a8c3ac801b162e 0xf2c1ce801104f2 0x4c358801b00ba 0x4602a84730476))) (q (q (w 0x1d1c3ef89930d99 0x6c06080550022 0x1a8405686b28107 0x4600d80110106) (w 0xb1416482030b45 0x10dc04780fb04d6 0x6c3ac840d0afa 0x1a8c0098049073a)) (q (w 0x20e23980550022 0x44206847b0d41 0x20c3a384730092 0x4600d80c100aa) (w 0x1d6400882ef0d4d 0x251a008c01b00e2 0x15602e80498796 0x84222829d04c5)))) (q (q (q (w 0x1d2a041c01100e3 0x20c04dc01b078a 0x4600882fc8107 0x6c0418759064e) (w 0x2ac17981208107 0xbe419e80ad878a 0x7c41e2805d0726 0x6c23980830022)) (q (w 0x1b603686e68023 0x19e1ce80670d45 0x1b6008806d0e31 0xaa405d87fb0dd1) (w 0x6c1ce83d90dda 0x3143fd86aa8107 0x20c13a801b1386 0x1ac403386a90026))) (q (w 0x1d6402440678026 0x6c02e80670093 0x28c05040678d4e 0x1aa2041c01b166a) (w 0xb3c16e40a1833e 0x1d1c05489930e7e 0x19c37686cd0182 0xa38036))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8412152194057900466201),(2,70126184003809827041116293),(5,2535581006038756214211439914983448),(6,1459212463857246217),(8,15502581800),(9,16980287575),(11,16175112405),(12,314474552489441285133971202102),(13,1245237),(14,309519165554809381203818651673),(15,12953264180),(16,2089172),(17,56626996518919),(18,117661972742198),(19,247720521641435143),(20,15101239382),(22,16980304085),(23,118759605141657),(25,9372026980363983921367),(26,100609676443681),(27,1148524020133584948),(28,2089175),(32,8389361709),(34,16019779909554262174146566),(36,959372833770766376),(38,9799016488),(39,5111763974926898564360833174913157),(40,123709488201911),(42,959372835851280424),(43,1139543212849668321),(45,9731907624),(46,10268778536),(47,2751774725),(48,62871669612198455084646532),(49,534855081420070527034733289513),(50,5476443726140886613743508215889926),(51,7896165799541241978920),(52,9408879915218397200424),(53,140204713058517),(54,623979812002700811137054056488),(55,30225174866423560580309015),(56,117661972824119),(57,141304224686144),(58,68725987065933),(59,1148550411231862967),(60,69826572378191),(61,1085491219550183577),(62,118210452430888),(63,309519165554809363060064698374),(64,15101255893),(65,7969822202790014263336),(66,1013430326977495193),(68,68915486841831284246233141),(69,37782510923156366763040785),(70,9408924971011250249881),(71,3468379745208492286005),(72,631425591586592153363446767767),(74,563012080190808105),(75,140752589594817),(77,15503908917),(78,140202833780929),(79,69825498570784),(80,959367336212299816),(81,64685390527118463098855464),(82,15100198996),(86,135254360293529),(87,15369674864),(89,4612077867332788232209),(91,8892303538159262834728),(92,117659959001142),(98,9298172440172217368616),(101,1761406),(102,959366786456518710),(108,88859811120687052333850660),(110,16980385985),(111,2555893129225812757668107198496809),(112,106115153920052),(113,628938829884161084266315128935),(114,7859137218253643218984),(115,67103352950386161659199511),(117,314474552489360206594635563040),(118,1013427022602960912),(120,38085332570285391571394596),(127,1783494176009527342),(135,101715093651496),(139,14363033726),(146,90718635196456),(147,125905154768936),(148,972878685320454184),(149,125905692565556),(151,5152328795948144050492269446733865),(152,459410047710330919),(155,62129319567401),(158,5152328795947627505629410574409768),(159,69825901027375),(160,123617277034373528068292625),(161,17046183991),(162,572019281996030039),(163,100617059360808),(164,8560302678877800636456),(165,100616522227752),(167,139103724937421),(168,8389435469),(170,819750800901324841),(171,5172638440232180370413454520385577),(172,574473698252265853157117050920),(173,864792845494951977),(182,1032316),(183,563012082606710825),(184,16175145000),(185,3320792278522472734757),(186,38085775512841533916618798),(187,8560320664683168636980),(188,1031425482018947112),(191,1062975420436348968),(193,436862909226819591),(195,1837537373954220110),(196,12952436760),(200,1139528361791193152),(201,567521729212760128),(202,1013431976378949785),(209,37782510950185111554211884),(213,26297235877349136709918742),(214,127008962437172),(217,7969822202789545181316),(223,77077913376017366998450228),(225,436884902009708561),(226,563005483121025065),(227,1015895),(228,6815166954715680715542520490631201),(232,2089046),(234,126458199507046),(236,55529901105197),(237,66498890031612335116984456),(238,14363041916),(241,1040432681274720296),(244,116556621946973),(247,17114505340),(249,1139543212245393585),(250,15369674776),(253,123709487784007),(254,15101255764),(255,12214853697),(256,106114751537192),(257,132504104607784),(259,391835709717291015),(261,12282388532),(262,62129319632943),(263,12013690932),(264,118205956489300),(265,105561572687936),(266,1736830),(267,1144031411797196887),(270,103366442385460),(272,1098981675520901172),(273,1098979476094877748),(275,1107986675685048372),(279,73752444949299558396117044),(285,1032278),(286,100064014549046),(287,4686036006804967317569),(288,139102651064503),(289,101717106917416),(290,101717107744820),(292,8301994206005082398760),(293,101717107744808),(294,106115287646248),(296,68726255165485),(297,631422266376505425373113540633),(298,4686036006805437079607),(300,139100905013300),(301,864792845495762985),(302,123153758814294),(308,69825901289551),(319,15503990999),(321,38387195238940656766492694),(322,139100906020916),(323,138552692973661),(324,14228111444),(325,79171347292193),(330,1013430877068910752),(338,16980418773),(340,140203907621017),(342,4686035998007196393489),(347,9076667382909312073768),(350,3099300730953233932296),(355,9445602263833277530152),(357,62129319895119),(372,132506789388328),(376,454889953395154949),(377,14430101657),(382,1753300),(385,127008090284167),(399,8560329700476303057032),(401,846777893941313576),(402,224306412503116),(409,8560320682280388689972),(413,3221561349),(423,1108003718115303476),(424,8523472967),(425,314474553042879639991171342361),(427,604170053172779642070829006889),(431,15638241320),(441,563003284902903825),(445,8302025744948584349856),(446,8302021240249244057760),(447,563012083211083824),(452,1085491218207932468),(457,15638257704),(467,7969952807730172370996),(469,17593863946245),(471,463918594066161671),(475,1153061707440627872),(479,1080992019110461481),(487,572025879736991852),(493,9335137994714264141876),(497,37782363340203724858834988),(501,314474553005990655443782287404),(502,2535581003922877761965156278419502),(503,14610384306913283522592),(507,959370087005102132),(510,68723033874473),(512,9445872508951535780027),(526,9372026980363983839438),(535,123153624596567),(546,117661972824128),(575,4612194985665198825513),(579,10268852361),(589,869298093181796392),(590,9445872513899807907892),(591,3800322043399268081672),(608,14905541204447678767136),(610,68726725288027),(612,132506252402881),(623,309514329667076999896604573728),(626,38085258954455229361668140),(639,1842040971433844782),(642,222656809082886),(646,378330958753218566),(674,16980549684),(676,16443547700),(677,16443416628),(709,12885942327),(728,26373832708),(729,26642268164),(730,184665178586136593),(731,213858904293420),(732,27179139076),(736,3252489),(737,3350793),(739,1819489987478298665),(742,3318031),(750,118209782366374),(753,3252517),(756,3252519),(757,33551454981413505302192172),(760,217707194990636),(762,222105241501740),(769,571990691472113708),(779,119861063303365),(782,1824027674583752780),(789,134155184283801),(791,222657145061452),(796,563012082606932016),(798,562985690569449504),(799,3318097),(804,70125593703468927250366550),(805,9445872477611964604468),(815,55529364168745),(817,14429659281),(821,139103322177749),(822,138542827675701),(825,38388006895683750760710169),(847,508929300297293832),(865,563000535251583022),(868,959370087072161844),(869,1013430326977044532),(905,140752589545625),(919,10268893316),(922,8389042221),(925,56631359037472),(929,977386682524008512),(932,127008962699430),(934,30239724216356),(936,14295203927),(937,122060287959175),(940,106115288473640),(943,9445872508951536042172),(944,3320765255823988736044),(952,46181099028484),(959,9335137992517187469517),(962,314474552378742799696000426028),(963,100615582834820),(965,118757524684945),(970,130857387729111),(971,62127776063529),(973,623995533130310267332200071364),(974,139100905914420),(980,8389435437),(983,103912238358629),(985,4685909891719534927897),(986,68727060570157),(987,69825498636335),(989,3320792278522472734724),(991,8389238853),(1004,68727060865092),(1005,68727060865116),(1006,9224480056518695641235),(1008,140200014716980),(1009,378335357604921350),(1010,69826572509278),(1013,1031425481684066356),(1015,1022420481855488052),(1018,508960090381541455),(1020,139101174472756),(1021,68727060865084),(1022,563012082606833700),(1024,1736791),(1025,1040432681274720431),(1026,13355507750),(1039,1148555906575171636),(1041,604183655912805808054497099828),(1045,314474552489441285133971152949),(1048,123709353992345),(1049,16980295893),(1051,572025879736991845),(1052,106115288719412),(1055,118211795263540),(1059,118210453495860),(1062,30528697710515314441437220),(1074,17047224375),(1075,4575067281746565644332),(1078,1044961022799028276),(1079,572019281995685929),(1080,1837530776884428881),(1083,1153027620096835617),(1085,2361457992901419450412),(1086,567485442510143532),(1091,508942496047636512),(1093,959370087072415796),(1095,15369674848),(1096,15369674838),(1098,15089819488501457166344),(1101,15089819488502061203481),(1102,1013430323420250259),(1108,572010485097603104),(1122,14430036070),(1123,47832447131655),(1146,4132476041012858945552),(1150,68725651284027),(1155,9408924951217557602464),(1157,55531578957860),(1163,563003285842878496),(1164,46182978076676),(1167,563000535318634528),(1188,15369699541),(1195,4685909894469454929945),(1198,15101255815),(1204,68723839246372),(1217,30829748465705265861550086),(1218,14631419981),(1221,1148550411634393254),(1223,68725986992188),(1224,15101280465),(1231,15369691349),(1236,69826371133527),(1239,15369732309),(1240,10805051408),(1248,127008022667411),(1249,15369674905),(1250,16980386005),(1253,1837521980522930254),(1255,463926290647785513),(1256,56628540153878),(1266,88255274414892394825711620),(1267,47832447107097),(1274,307043285955912527111399260236),(1289,69826572550223),(1296,463901001410486280),(1297,508960090381033489),(1299,463918594066292761),(1303,161082346160172),(1311,69825901371471),(1321,222109872169004),(1323,240189082819664412155060797484),(1325,1787976884513071108),(1326,843823),(1329,801732003204415542),(1336,675609217633534004),(1342,68726255263789),(1344,1139543212245655728),(1346,68726725025851),(1356,1783461190459383852),(1362,495452588557656105),(1372,972883634666340505),(1375,12953329760),(1386,100615448477828),(1388,10805780576),(1389,10805780496),(1396,224855832338438),(1398,572019282331312175),(1409,69826572550191),(1410,62129655373872),(1413,436900846203306001),(1419,4648867770489754714134),(1436,8412688159253774237712),(1439,972865490711134341),(1443,252566971723193293342576549927)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x76a033c0670d41 0x6c1e584df07ba 0xdbc56d40a984ea 0x245c054840b088e) (w 0xf2c04180ef00ba 0x284041c01b0496 0x1d4400d80670146 0x19c3ac805480cf)) (q (w 0x1e1202ac23b0036 0x1cd40478a3f0732 0x15aa033c40d00da 0x9d414c825107d6) (w 0x19c36b86cd019a 0x6c20689a900ea 0x19e009839d0022 0xdea036c58b00a9))) (q (q (w 0xe341ee80fd010a 0x9d436c856b016e 0x1aa403686cd0112 0x270c1e5805500ce) (w 0x6c02e80490036 0x20c35140498ea2 0x19e00d80490142 0x1abc0b880050365)) (q (w 0xf2c02e86ad0fca 0x19c12486a9081a 0x12412580550022 0xbf435387510036) (w 0x1a842c580cb0093 0x19e4e186aa80ab 0x15602a807d0091 0x2b435783870279)))) (q (q (q (w 0xe400886ad01c6 0x6c1e285570496 0x1a82008c04900aa 0x56c06940498b16) (w 0x6c055801b0022 0x84c24f868280ab 0x2704024871b047a 0x164029804b000e)) (q (w 0xeb400d80550076 0x6c1e280110072 0x19f40e286808097 0x904331866d0386) (w 0x12c00d80111386 0xdbc33840538d46 0x1a9445484470c5e 0x1e2c14584c10c3a))) (q (q (w 0x2b419680110162 0x14c025801b0aae 0x14e06586a90d46 0x14e02983c50035) (w 0x12c00d84210329 0x18c008404b80a6 0x273c355405389a2 0x3a202ac6ad0022)) (q (w 0x2cfc3a9800701b6 0x44097832b0856 0x3ec05583c50072 0x15400d82f30096) (w 0x14c35640558d42 0x1a84357801b078a 0x2ae404d80cb00aa 0x12c00d83c501f6))))) (q (q (q (q (w 0x1a9a029c1dd0097 0x4443b840558096 0x231c00d80c112d2 0x162c11d86a30022) (w 0x1663508053073a 0xe641d883511055 0x17c42d9805f0456 0xff4151840d0542)) (q (w 0x6a031c011118e 0x1aca036c6ab1386 0x296c19d81cb120e 0x1d3413580ff162e) (w 0x3ec03681130cbe 0x18c00883fd0036 0x1f635782b100aa 0x1a7c1e589c31671))) (q (q (w 0x296c04981110012 0x1f41fe80ff162e 0x15400d80630022 0x6c06087e30562) (w 0xe7402a8011118e 0x59c1ba80448013 0x73c3cb81350e9a 0x44463801b0182)) (q (w 0x1140ba8008808b 0x15403182b100fa 0x6c03d86ae8013 0x19a004c0090d52) (w 0x2400d801102de 0x26350805300b2 0x26004804b05f9 0x14c03681c50021)))) (q (q (q (w 0x3ec1e58ab88023 0x44351801b0012 0x2602a83950d4a 0xd3a008cadb005d) (w 0xf1c4a4401b8aae 0x241218178808b 0x14e15286b08097 0x100202ac13710f9)) (q (w 0xe2202cc009050a 0x240c440638012 0x2400f86a280cf 0x5c4cf870280db) (w 0x5fc25183ce80f7 0x24093805309a2 0x267c1af864880fb 0x1ec093845d00fa))) (q (q (w 0xd4a03dc23b0012 0x279a03ec0990506 0x1e40a287b30262 0x26407a81aa80f3) (w 0xe7435180838012 0xb7c1af8332810b 0x2140048127049a 0x11435481f500f6)) (q (w 0x267c4378700808b 0x26ba03dc23b015e 0x123c3cd8467068e 0x1ec042c45905be) (w 0x2bc28185650a92 0x1ee004804500a6 0x10344f38075168d 0x21435640898f66)))))) (q (q (q (q (q (w 0x1142b28549144e 0x140c02981f500f6 0x1432022c009015e 0x2400d407b8012) (w 0x1a82042c6850037 0x8fc02a408f808a 0x2bc44386ad04de 0x12c0d680350c7a)) (q (w 0x2b52029c00900a6 0x1acc53887eb006e 0x1ab435181451072 0x5c357820b035a) (w 0x11444780530012 0x159a00bc08f1122 0x43c342404582ee 0x840a140538012))) (q (q (w 0x5c3524055802e 0x26e02a86a0811f 0x1b2022c045131d 0x27d2050c6850136) (w 0x13443f2840f0872 0x189402f85b08147 0x2a94207802b05da 0x134409d87e513a2)) (q (w 0x17e00b88008057 0x1a8a054c017050d 0xf9c055c6b107b6 0x24093809b011e) (w 0x2ac0048044815b 0x23c09382e9015a 0x1d7a022c0090136 0xf74054825900e6)))) (q (q (q (w 0x180a039c0090136 0x1ac44c780a98082 0x2ae0048073011e 0xc92056c09b0d45) (w 0x149457484f1130a 0x1124013809f06d6 0x1fe443b40af9152 0x156c05780090b3a)) (q (w 0x4ac02c849d031a 0x2b41ed81f30b3a 0x11403980ab0972 0x1acc00480a1011e) (w 0x11635080170042 0x1ac40f480a90ad5 0x843598009002e 0x126c3514073802e))) (q (q (w 0x2a6004812704b2 0x1074267834913e9 0x21c2055c45d0f2a 0x1ab4055843f1136) (w 0xf9435786a70146 0x5c010845d07be 0x552051c3950aca 0x13dc43680610062)) (q (w 0x53c247836706ba 0x11643ca841d0e92 0x5c010802b0d5a 0x26c400483950d4e) (w 0x28c3578a230ce2 0x11404780730152 0x8435980a10136 0x872015c6a1002e))))) (q (q (q (q (w 0x2411140318012 0x1860048838808b 0x462039c009041d 0x242a2409b8012) (w 0x28e004854a8143 0x82a054c0090a91 0x2408e40ab8012 0x2be00487f8815b)) (q (w 0x1f82058c009044d 0x2432540b78012 0x2fe004879c8177 0x207a061c0090fdd) (w 0x2443340c78012 0x33600489188197 0x882001c0090005 0x2441140cf8012))) (q (q (w 0x356004883e81a3 0x21ea06dc00913c9 0x2444540e38012 0x3e6004860281d3) (w 0xda07dc0090d91 0x2433940378012 0x41600486c281ff 0x1b2a070c00901c1)) (q (w 0x2442341078012 0x43600482448213 0x7a088c009024d 0x24087401f8012) (w 0x44e004824c821f 0xd208cc0090249 0x2412140358012 0x476004822e8237)))) (q (q (q (w 0xc8a08fc00907ed 0x2416341218012 0x49600483568247 0xe9a093c009037d) (w 0x240ab412b8012 0x4be00482bc825b 0x392098c009056d 0x2403740e58012)) (q (w 0x76004801c80df 0x1aa2004c00900d1 0x7c43240698056 0x7c038408d811a) (w 0x1a14034808d002e 0x8414e871e80e3 0x1a5c00f86e9002e 0x5c17e407180e2))) (q (q (w 0x2ec0e0818c811b 0x166c02c80571502 0x1a8c089806280af 0x15a02cc06900aa) (w 0x30426486eb04b6 0xf7455f845680af 0xf041c685a1020a 0x84a05dc2a30d46)) (q (w 0xac02b80bb0992 0x1641d6805500d2 0x374358402b80e2 0x1abc015808c80ab) (w 0x1bc4e8402b8d42 0x30c23440578276 0x159c2b584a304d6 0x15435140598152))))))) (q (q (q (q (q (q (w 0x2272037c069053a 0x56414a804d016a 0x1641ee895d0206 0xa7403486a30226) (w 0x136088835f00de 0x140c034857d0065 0x2a92026c04d0056 0x7c37384d103f6)) (q (w 0x1084073822c803f 0x1a5409d84d10782 0x16402b86ac80b3 0x13414e801f08ba) (w 0x15f4019802b00d2 0x234015850300d2 0x45c1d6823b003f 0x7e350801f002e))) (q (q (w 0x6c00f402b8096 0xfc28240338d0a 0x171c2f885e301b6 0x23c015845d03a6) (w 0x65c51780ac807f 0x4cc01f82bb02c6 0x2ac22e82990bba 0xd40478087053e)) (q (w 0xae019802b003e 0x852019c2990195 0xca00bc02b002e 0x17740998163032e) (w 0x17c00b86a68057 0x42435340178d46 0x5e02f8017003e 0x214001811b0161)))) (q (q (q (w 0x7e00b80bd0aae 0xce05181190089 0x1aa4353801f0091 0xfe00b86aa803f) (w 0x3e2022c40f1615 0x43434240418082 0x80c2ce81228093 0x484003404b815e)) (q (w 0x155c09880e8809b 0x1ac202bc1130156 0x68a016c6a5005a 0x4fc51f80ff0f52) (w 0xc0c20286ad0542 0x16600b86ab0ea6 0x16400380730255 0x13202cc0d5077a))) (q (q (w 0x164350404d81f6 0xb435280570226 0xb6354801f00ce 0x7c02bc00300cd) (w 0xb6354802d002e 0x7a02cc2010589 0x1044c7405f80ce 0x2ba2020c6b107ce)) (q (w 0x1144e58895007a 0x16201ec0f31446 0xac401e86711362 0x2bc02586af0226) (w 0xb402f801f0082 0xb408486a0805b 0x15a016c6a9003e 0xb400f86a9002e))))) (q (q (q (q (w 0xb60e3801f8d4e 0xfac31f81c90885 0x136c3d4807514a6 0x1aac20685810532) (w 0x2ac0f1403d802e 0x1a1408786a10d5a 0x1e1c08e403d807a 0x11143a180a301ca)) (q (w 0x1a3436683ad072a 0x162c00f802d007a 0xab41f088f4807b 0x1d404f8957088e) (w 0x1a8c00f840d01ea 0x7a01ec02d007a 0x18f407540418ea2 0x11620680750f6e))) (q (q (w 0xa7402280350d41 0xb401e86a3003e 0x7c03e8066807b 0x1a82022c03d0082) (w 0x11601e804501c2 0x1f41d680e10049 0x7c022802d00ce 0x131400c4025807a)) (q (w 0x12942068a130ff6 0x7c2c58019807e 0x1b52016c02d004a 0x5c3728693024a) (w 0xb403c8066807b 0x222022c01f004a 0x3fc12a83e109ae 0x19c0228a27081a)))) (q (q (q (w 0x7c012802d0082 0x104012801f0032 0x66354801f1002 0x45417883991099) (w 0xeac2d9401f8b72 0x4a2012c099004e 0x9e1e4810f01fa 0x1a9c14e801b0d41)) (q (w 0x6e342806d0d0a 0xf043bf80510d41 0xb600c86b10842 0x284055811b019d) (w 0x17740a380be8083 0xb2020c0ab0082 0x7f400c402d853a 0x23140118504808b))) (q (q (w 0x17d421080bd076a 0x1a8401a8299053e 0x29f400c83c1008a 0xb414e803f0036) (w 0x6c26486a28037 0x78a00dc6a70032 0x1aba011c0ab0236 0x46c0ff401b8036)) (q (w 0x6a016c1130d46 0xe643b04045838e 0x29f40a8829f04d2 0x1ab401f801b0532) (w 0x12e02281ff0046 0x14621b81910d61 0x12c00c80630d45 0x1240ff402d805a)))))) (q (q (q (q (q (w 0xf2407e802e8097 0xbf400c804b0d0a 0x7a017c01b075a 0x17d400d803f04d2) (w 0x81c4c1807a803f 0xa7c14c801f0097 0x29f41ca8035040e 0x1a8414e801b007e)) (q (w 0xb4022802f053a 0xb60368684803f 0x6435185a1012d 0x6c1ca801f0d4a) (w 0x104358401b8d5e 0xa7c0158886803f 0x2ac00d801f03be 0x29200fc1ff006a))) (q (q (w 0x1f6c5098aed07c6 0xa643da803f094a 0x1a9c00f801b0032 0x177c04d401f8d46) (w 0x15400f402b8b6e 0x20dc01f401f8032 0x7e00f801b09a2 0x7c356827f0031)) (q (w 0xbe0e3801f8d4e 0x34000800f00c9 0xacc289837705ae 0x17d431186410b9a) (w 0x10dc3fe890b09fe 0x9dc1378019072a 0x7c01784a51606 0x42c01840018036)))) (q (q (q (w 0x15a4509826b0002 0x46c01f84a50ace 0x7fc01a802f0036 0x42c02480308003) (w 0x17c402585e901b2 0x9ac137829f047e 0x40ef87b50576 0x6c0ff8229006a)) (q (w 0x6017801f072a 0xfb407187bf03b1 0x284c00c8395086e 0x7c01784a51606) (w 0x41cc825f0036 0xbc00d84a50ad2 0x132000c03f003e 0xe434d400d8262))) (q (q (w 0x8ea007c0010d22 0x40b640198002 0x7e19787ba8037 0xf840c381410ec1) (w 0x110c48f8a56805f 0x297439d8373005e 0x44017c0f7052e 0x46342810f0796)) (q (w 0x4435480270d09 0x641ca82890036 0xfba008c6a10002 0x11c2e185c1030e) (w 0x297406483ab005e 0xebc04c80f50e76 0x2a143da802a804f 0x4062402b894a))))) (q (q (q (q (w 0x83400a802a805f 0xbc25287d908c2 0x1a842b280270d52 0x6c1ca82890022) (w 0x460008019007e 0x1e00380c70fb9 0x1a00dc0010d65 0x8da003c5510146)) (q (w 0x1544003c0070296 0x116c15880330036 0x4408d80ab08e6 0x460008215002e) (w 0x46c0558033000d 0x10dc04840078aa2 0x2b6401080130562 0xf2c06380d701a6))) (q (q (w 0x14c356868500ba 0x6401080110562 0xb9c4c540278036 0x10144f383b10266) (w 0x185a015c09904a6 0xc7c080814906fa 0x2cc338805b071e 0x20c35483c703ba)) (q (w 0xe7401c86ad0726 0x6400886a10042 0x82013c0270036 0x422d871b000e) (w 0x4415881e3002e 0x46013811b0156 0x1f64165817308c1 0x443514027894a)))) (q (q (q (w 0x5c409381228023 0x6c00882030b2e 0x544013402f8d5e 0x1fa013c4a5098a) (w 0x2433880f30306 0x1a8404c80270d5a 0x4c3588067007e 0xa2400d80110032)) (q (w 0x2743548001005e 0x400d82890022 0x1c01b800c8013 0x46c2a8802308b6) (w 0x5c00d82890012 0xe7401040078002 0x1c0a003c01b000e 0x1ac401c801300d6))) (q (q (w 0x414440098036 0x1cbc053804e801b 0x159404586710f16 0x1a8c00383cb075a) (w 0x6400686a90d5e 0x19c00680090d0a 0x2dc00d40098d42 0x1aba004c6850012)) (q (w 0x1a1400d80090552 0x461d580cc8013 0x124c00cc9d10d59 0x5c00380030132) (w 0x8c01580188047 0x5c00380030132 0x1aa435080090036 0x4cc03d40198d5e)))))))) (q (q (q (q (q (w 0x2ac114809314c6 0x2400180f5040e 0x4400b8001000e 0x2400180f5040e) (w 0x1a8c00380170032 0x46354801901c2 0x1a8414b80251531 0x4c358863d000e)) (q (w 0x16541db80ef0052 0x4400d8009000e 0x2642da40198d5e 0x25c08086cd0cf2) (w 0x1c2ca83b701de 0x2400c86af0d4e 0x1dc00880810036 0xa24357801b0022))) (q (q (w 0x9dc2f540098002 0x1fd435587fb08fe 0x28c31583dd11fa 0x2c3428017000e) (w 0x1c35480130d62 0x6c00486a103a2 0x20cc00e86b08017 0x1c00b80390006)) (q (w 0x97404a842e8023 0x4600080070022 0x1b4c05c801d0479 0x400380390022) (w 0x34400287868023 0x3c243810d0796 0x28c2ac80130fba 0x6c01c85510156)))) (q (q (q (w 0x2428183bf08b6 0x7a002c007002e 0x118431c84c5002a 0x3c16584a50fb2) (w 0xaec135811f0d26 0x77c23980050d62 0x1c00b80350012 0x47c40180be800b)) (q (w 0x754009800f021a 0x3e01c80ab0d62 0x5658281bd09c9 0x18f4252826f0a1e) (w 0x14007803d110e 0x240ef82b10d52 0x6c01a82290146 0x1600380010016))) (q (q (w 0xa22005c12d000d 0x1c4a002c001000a 0x20c4009832b0b4a 0x140c34d8707020e) (w 0x10dc10882b10012 0xc6a007c001000a 0x4ec510803b100a 0x140c23983bf03be)) (q (w 0x1c0838991078e 0x4e34286a1002e 0x2714009800b0d09 0x24239800f078e) (w 0x9bc2f5400b800a 0x1fec23f86a104ee 0x20c41958349007e 0x1ac43428007020e))))) (q (q (q (q (w 0x11fa007c3c70cd6 0x47c34984a5002a 0xaec3da826b04de 0x19ac358800f006a) (w 0x1400481df078e 0x5c00380010016 0x7410b4005801a 0x5c00380010006)) (q (w 0x400280090e22 0x5c001825c8017 0x2a001c001000e 0x37c384400d83de) (w 0x97c114801d0f6a 0x1c0018035110e 0x4400680170002 0x1600580050012))) (q (q (w 0x16002808103b9 0x1c00480950d41 0xdfc355400b800a 0xaec12f887d037a) (w 0x1c00b81df0c7a 0x8a400480050002 0x4144800b006a 0xa22005c02d000b)) (q (w 0x400580030ea2 0x3e00286a2801b 0x2c1419d83710f75 0x1c00484a50c72) (w 0x57407887fa8023 0x1f6400881d7045a 0x2404c8399000a 0x460058001000e)))) (q (q (q (w 0x2402181e1025d 0x443544007800e 0x3401f800b0006 0x1ebc07440038d42) (w 0x3c008c0ab00c2 0xa24007c009007e 0xe001800d0002 0x14350800701d9)) (q (w 0x400580030512 0x24008803e800f 0x2e00780508013 0x1410980090325) (w 0xc00384370512 0xeb400540098002 0x240028003000e 0x61ce80010512))) (w 0x80210035 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h28 h31 h36 h41 h44 h52 h58 h59 h60 h64 h78 h79 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u41 (R u10 (R u1 Z415 1) 10) 41)
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u100 := (R (R (R Z3949 u14 14) u36 36) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1225,(R Z2379 u78 78),Z3550⟩,⟨(R u65 Z443 65),Z1527,Z2641,Z3916⟩,⟨(R u79 Z812 79),Z1809,(R Z2858 u117 117),Z4126⟩,⟨(R u21 Z1046 21),Z2045,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1337 u74 74),(R u79 Z2415 79),Z3637⟩,⟨(R u79 Z539 79),(R u31 Z1566 31),(R Z2695 u124 124),(R (R Z3945 u14 14) u78 78)⟩,⟨Z921,(R u37 Z1875 37),Z2907,Z4167⟩,⟨(R u85 Z1105 85),(R u10 Z2135 10),Z3310,(R u85 Z1105 85)⟩⟩,⟨⟨Z155,Z1421,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3696⟩,⟨Z565,Z1650,Z2794,Z4033⟩,⟨Z956,(R u101 Z1934 101),(R u121 Z2977 121),Z956⟩,⟨(R u85 Z1159 85),(R u100 Z2254 100),Z3353,(R u85 Z1159 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u85 Z1481 85),(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178),Z3820⟩,⟨(R u79 Z751 79),(R u100 Z1753 100),(R Z2829 u53 53),Z4069⟩,⟨Z1001,(R u101 Z1996 101),(R u121 Z3144 121),Z1001⟩,⟨Z1201,Z2332,Z3489,Z1201⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z1230,Z2385,Z3602⟩,⟨(R u10 Z475 10),Z1539,Z2645,Z3923⟩,⟨Z823,(R u100 Z1846 100),Z2869,Z4133⟩,⟨(R u85 Z1062 85),(R u100 Z2050 100),(R Z3261 u95 95),(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1341,Z2420,Z3649⟩,⟨(R u79 Z544 79),(R u31 (R Z1576 u15 15) 31),Z2766,(R (R Z3952 u14 14) u78 78)⟩,⟨Z925,(R u101 Z1895 101),Z2911,Z925⟩,⟨(R u85 Z1109 85),(R (R Z2167 u74 74) u105 105),(R Z3315 u124 124),(R u85 Z1109 85)⟩⟩,⟨⟨Z175,Z1426,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3746⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1655 u95 95),(R Z2802 u117 117),Z4046⟩,⟨Z969,Z1958,(R u121 Z2981 121),Z969⟩,⟨(R Z1180 u95 95),Z2262,Z3382,(R Z1180 u95 95)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1496 u95 95),Z2589,Z3825⟩,⟨(R (R u79 Z773 79) u95 95),Z1782,Z2838,Z4075⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2009,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1206,Z2343,Z3501,Z1206⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R u121 Z1274 121),Z2394,Z3609⟩,⟨(R (R u10 (R Z484 u9 9) 10) u14 14),(R Z1549 u78 78),Z2677,Z3930⟩,⟨Z897,(R u100 Z1859 100),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4140⟩,⟨(R u21 Z1077 21),(R u100 Z2056 100),Z3293,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1375,(R u79 Z2426 79),Z3665⟩,⟨Z548,Z1606,Z2771,(R (R Z3959 u14 14) u78 78)⟩,⟨(R Z932 u81 81),(R u37 Z1907 37),(R u121 Z2934 121),(R Z932 u81 81)⟩,⟨Z1129,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3319,Z1129⟩⟩,⟨⟨Z181,Z1434,Z2484,Z3754⟩,⟨(R Z614 u74 74),Z1712,Z2811,Z4055⟩,⟨Z980,(R u37 Z1969 37),(R u121 Z3038 121),Z980⟩,⟨Z1191,(R u41 (R u37 Z2281 37) 41),Z3413,Z1191⟩⟩,⟨⟨Z371,Z1507,Z2593,(R (R Z3896 u14 14) u78 78)⟩,⟨Z794,(R (R Z1789 u33 33) u36 36),Z2842,Z4115⟩,⟨Z1026,Z2025,Z3205,Z1026⟩,⟨Z1216,Z2356,Z3521,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u10 Z1305 10),Z2411,Z3613⟩,⟨Z522,(R u31 Z1557 31),(R u100 Z2685 100),Z3938⟩,⟨(R Z904 u17 17),(R u100 Z1868 100),Z2889,Z4152⟩,⟨(R u21 Z1083 21),(R u57 (R u41 Z2076 41) 57),Z3300,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1390 u95 95),Z2437,Z3690⟩,⟨(R u79 Z555 79),Z1620,Z2790,Z4019⟩,⟨Z944,(R u37 Z1913 37),(R u121 Z2939 121),Z944⟩,⟨(R u31 (R u21 Z1140 21) 31),(R Z2220 u105 105),Z3325,(R u31 (R u21 Z1140 21) 31)⟩⟩,⟨⟨(R u100 Z185 100),(R Z1444 u124 124),(R u121 Z2516 121),Z3813⟩,⟨(R u79 Z656 79),(R u100 Z1749 100),Z2815,Z4061⟩,⟨(R Z988 u81 81),(R Z1983 u167 167),(R u121 Z3132 121),(R Z988 u81 81)⟩,⟨Z1196,(R u101 Z2311 101),Z3424,Z1196⟩⟩,⟨⟨Z402,Z1518,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3903⟩,⟨(R u79 Z808 79),(R u100 Z1799 100),Z2852,Z4122⟩,⟨Z1039,(R Z2034 u36 36),Z3209,Z1039⟩,⟨Z1221,Z2367,Z3545,Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z1226,(R Z2380 u78 78),Z3551⟩,⟨(R (R Z455 u74 74) u105 105),Z1530,Z2642,Z3917⟩,⟨(R u79 Z813 79),Z1811,Z2859,Z4129⟩,⟨(R u21 Z1050 21),Z2047,Z3258,(R u21 Z1050 21)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1338 u74 74),Z2416,Z3641⟩,⟨Z541,(R u31 Z1571 31),Z2753,(R (R Z3946 u14 14) u78 78)⟩,⟨Z922,(R u37 Z1879 37),Z2908,Z922⟩,⟨(R u85 Z1106 85),(R Z2164 u105 105),(R Z3311 u124 124),(R u85 Z1106 85)⟩⟩,⟨⟨Z158,Z1422,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3697⟩,⟨(R u10 Z566 10),Z1651,Z2795,Z4034⟩,⟨(R Z959 u17 17),(R u101 Z1936 101),(R u121 Z2978 121),(R Z959 u17 17)⟩,⟨(R u85 Z1167 85),Z2256,Z3359,(R u85 Z1167 85)⟩⟩,⟨⟨(R (R Z321 u5 5) u15 15),(R u85 Z1482 85),(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178),Z3821⟩,⟨(R u79 Z755 79),(R u100 Z1754 100),(R Z2830 u53 53),Z4070⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1997 101),(R u121 Z3150 121),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1202,Z2335,Z3491,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1265 121),Z2387,Z3603⟩,⟨(R u10 Z479 10),Z1541,Z2646,Z3924⟩,⟨Z883,(R u100 Z1850 100),Z2875,Z4134⟩,⟨(R u85 Z1066 85),Z2051,(R Z3262 u95 95),(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u31 Z1358 31),(R u79 Z2421 79),Z3651⟩,⟨(R u79 Z545 79),(R u31 (R Z1577 u15 15) 31),Z2767,(R (R Z3953 u14 14) u78 78)⟩,⟨Z927,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2930 121),Z927⟩,⟨(R u85 Z1110 85),(R (R Z2168 u74 74) u105 105),(R Z3316 u124 124),(R u85 Z1110 85)⟩⟩,⟨⟨(R u100 Z176 100),Z1428,Z2475,Z3747⟩,⟨Z597,(R Z1656 u95 95),(R Z2803 u117 117),Z4048⟩,⟨Z970,(R u37 Z1959 37),(R u121 Z2982 121),Z970⟩,⟨Z1182,(R u100 Z2264 100),Z3384,Z1182⟩⟩,⟨⟨(R u79 Z335 79),Z1500,Z2590,Z3854⟩,⟨(R (R u79 Z774 79) u95 95),Z1785,Z2839,Z4077⟩,⟨Z1016,Z2011,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z1016⟩,⟨Z1213,Z2346,Z3505,Z1213⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R u121 Z1277 121),Z2399,Z3610⟩,⟨Z512,(R Z1550 u78 78),(R u100 Z2679 100),Z3932⟩,⟨Z898,(R u100 Z1865 100),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4141⟩,⟨(R u21 Z1078 21),Z2057,Z3294,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1381,(R u79 Z2427 79),Z3666⟩,⟨(R u79 Z550 79),(R u31 Z1608 31),(R Z2776 u53 53),(R (R Z3960 u14 14) u78 78)⟩,⟨Z936,(R u37 Z1908 37),(R u121 Z2935 121),Z936⟩,⟨(R u21 Z1130 21),(R Z2217 u105 105),Z3321,(R u21 Z1130 21)⟩⟩,⟨⟨(R u100 Z182 100),Z1437,Z2485,Z3756⟩,⟨(R Z615 u74 74),Z1729,Z2812,Z4056⟩,⟨Z982,(R u37 Z1970 37),(R u121 Z3039 121),Z982⟩,⟨Z1193,(R u41 (R u37 Z2287 37) 41),Z3415,Z1193⟩⟩,⟨⟨(R Z374 u136 136),Z1511,Z2594,Z3900⟩,⟨Z795,(R u100 Z1796 100),Z2849,Z4116⟩,⟨Z1027,Z2026,Z3206,Z1027⟩,⟨Z1217,Z2358,Z3522,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R u79 Z2412 79),Z3632⟩,⟨Z532,(R u31 Z1558 31),Z2686,Z3939⟩,⟨(R Z906 u17 17),(R u100 Z1869 100),Z2893,Z4153⟩,⟨(R u21 Z1085 21),(R u41 (R (R Z2086 u9 9) u33 33) 41),Z3304,(R u21 Z1085 21)⟩⟩,⟨⟨Z141,Z1391,Z2439,Z3691⟩,⟨(R u79 Z556 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2791,Z4024⟩,⟨Z945,(R u37 Z1914 37),(R u121 Z2941 121),Z945⟩,⟨(R u21 Z1142 21),(R Z2222 u105 105),Z3327,(R u21 Z1142 21)⟩⟩,⟨⟨(R u100 Z186 100),(R Z1445 u124 124),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3816⟩,⟨(R u79 Z657 79),(R u100 Z1750 100),Z2823,Z4063⟩,⟨Z989,(R u101 Z1985 101),(R u121 Z3137 121),Z989⟩,⟨Z1197,(R Z2325 u105 105),Z3427,Z1197⟩⟩,⟨⟨Z403,(R Z1521 u14 14),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3908⟩,⟨(R u79 Z809 79),(R u100 Z1800 100),(R Z2853 u117 117),Z4123⟩,⟨Z1040,(R u100 Z2042 100),Z3210,Z1040⟩,⟨Z1222,Z2369,Z3546,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1227,Z2382,Z3598⟩,⟨(R u10 Z473 10),Z1533,Z2643,(R (R Z3918 u14 14) u78 78)⟩,⟨Z820,(R Z1817 u97 97),Z2862,Z4131⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u100 Z2048 100),(R Z3259 u95 95),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1339 u74 74),(R u79 Z2417 79),Z3644⟩,⟨Z542,(R u31 (R Z1574 u15 15) 31),Z2764,(R (R Z3950 u14 14) u78 78)⟩,⟨Z923,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2909,Z923⟩,⟨(R u85 Z1107 85),(R (R Z2165 u74 74) u105 105),(R Z3312 u124 124),(R u85 Z1107 85)⟩⟩,⟨⟨(R Z163 u36 36),Z1423,(R (R Z2459 u64 64) u176 176),Z3703⟩,⟨(R u10 Z567 10),(R Z1653 u95 95),Z2796,Z4035⟩,⟨(R Z962 u17 17),(R u101 Z1937 101),(R u121 Z2979 121),(R Z962 u17 17)⟩,⟨(R u85 Z1168 85),(R u100 Z2258 100),Z3372,(R u85 Z1168 85)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u85 Z1490 85),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3823⟩,⟨(R u79 Z757 79),Z1758,(R Z2832 u53 53),Z4071⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1998 101),Z3158,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1203,Z2340,Z3495,Z1203⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1268 121),Z2388,Z3604⟩,⟨(R (R u10 (R Z480 u9 9) 10) u14 14),Z1544,Z2674,Z3925⟩,⟨Z894,(R u100 Z1853 100),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4137⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u100 Z2054 100),(R Z3263 u95 95),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),(R u79 Z2424 79),Z3661⟩,⟨Z546,(R u31 (R Z1578 u15 15) 31),Z2768,(R (R Z3954 u14 14) u78 78)⟩,⟨Z929,Z1905,(R u121 Z2931 121),Z929⟩,⟨(R u85 Z1111 85),Z2170,Z3317,(R u85 Z1111 85)⟩⟩,⟨⟨(R u100 Z177 100),Z1431,Z2482,Z3750⟩,⟨(R Z612 u74 74),(R Z1657 u95 95),(R Z2804 u117 117),Z4050⟩,⟨Z971,(R u37 Z1960 37),(R u121 Z3036 121),Z971⟩,⟨Z1187,(R u100 Z2267 100),Z3388,Z1187⟩⟩,⟨⟨(R u79 Z346 79),Z1501,Z2591,Z3866⟩,⟨(R (R u79 Z775 79) u95 95),(R (R Z1787 u33 33) u36 36),Z2840,Z4078⟩,⟨Z1017,Z2019,(R (R (R Z3184 u58 58) u64 64) u190 190),Z1017⟩,⟨Z1214,(R Z2351 u14 14),Z3517,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z1280 121),(R Z2408 u15 15),Z3611⟩,⟨Z520,(R Z1552 u78 78),Z2680,Z3933⟩,⟨Z899,(R u100 Z1866 100),Z2887,Z4144⟩,⟨(R u21 Z1080 21),(R u57 (R u41 Z2067 41) 57),Z3298,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1388 u95 95),(R u79 Z2428 79),Z3668⟩,⟨(R u79 Z551 79),(R u31 Z1609 31),(R Z2777 u53 53),Z4017⟩,⟨Z941,(R u37 Z1910 37),(R u121 Z2936 121),Z941⟩,⟨(R u31 (R u21 Z1131 21) 31),(R Z2218 u105 105),Z3322,(R u31 (R u21 Z1131 21) 31)⟩⟩,⟨⟨(R u100 Z183 100),(R Z1442 u124 124),Z2486,Z3810⟩,⟨Z616,Z1732,Z2813,Z4057⟩,⟨(R Z983 u81 81),(R u37 Z1972 37),(R u121 Z3040 121),(R Z983 u81 81)⟩,⟨Z1194,(R u101 Z2304 101),Z3417,Z1194⟩⟩,⟨⟨(R Z375 u136 136),Z1513,Z2613,Z3901⟩,⟨Z796,(R u100 Z1797 100),Z2850,Z4117⟩,⟨Z1036,Z2031,Z3207,Z1036⟩,⟨Z1218,Z2361,Z3524,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1335 u74 74),Z2413,Z3633⟩,⟨(R (R Z534 u9 9) u15 15),(R u31 Z1560 31),(R u100 Z2689 100),(R (R Z3943 u14 14) u78 78)⟩,⟨(R Z908 u17 17),(R u100 Z1870 100),Z2900,Z4163⟩,⟨(R u85 Z1103 85),Z2117,Z3305,(R u85 Z1103 85)⟩⟩,⟨⟨Z146,(R Z1392 u95 95),Z2444,Z3692⟩,⟨(R u79 Z557 79),Z1643,Z2792,Z4030⟩,⟨Z946,(R u101 Z1932 101),(R u121 Z2943 121),Z946⟩,⟨(R u31 (R u21 Z1144 21) 31),(R u100 Z2251 100),Z3328,(R u31 (R u21 Z1144 21) 31)⟩⟩,⟨⟨(R u100 Z187 100),(R Z1446 u124 124),Z2541,Z3817⟩,⟨(R u79 Z660 79),(R u100 Z1751 100),Z2824,Z4064⟩,⟨Z990,(R u101 Z1987 101),(R u121 Z3138 121),Z990⟩,⟨Z1199,Z2329,Z3430,Z1199⟩⟩,⟨⟨Z404,(R Z1524 u14 14),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3910⟩,⟨(R u79 Z810 79),(R u100 Z1801 100),(R Z2855 u117 117),Z4124⟩,⟨Z1041,(R u100 Z2043 100),Z3211,Z1041⟩,⟨Z1223,Z2372,Z3547,Z1223⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1228,Z2383,Z3601⟩,⟨(R u10 Z474 10),Z1537,Z2644,Z3922⟩,⟨Z822,(R u100 Z1845 100),Z2863,Z4132⟩,⟨(R u85 Z1060 85),(R u100 Z2049 100),(R Z3260 u95 95),(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z99 1),(R Z1340 u74 74),(R u79 Z2418 79),Z3645⟩,⟨(R u79 Z543 79),(R u31 Z1575 31),Z2765,(R (R Z3951 u14 14) u78 78)⟩,⟨Z924,(R u101 Z1889 101),Z2910,Z924⟩,⟨(R u85 Z1108 85),(R (R Z2166 u74 74) u105 105),(R Z3313 u124 124),(R u85 Z1108 85)⟩⟩,⟨⟨(R Z164 u36 36),Z1425,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3742⟩,⟨(R u10 Z576 10),(R Z1654 u95 95),Z2797,Z4043⟩,⟨Z967,(R u101 Z1939 101),(R u121 Z2980 121),Z967⟩,⟨(R u85 Z1171 85),(R u100 Z2260 100),Z3376,(R u85 Z1171 85)⟩⟩,⟨⟨(R u79 Z331 79),(R u85 Z1493 85),Z2588,Z3824⟩,⟨(R (R u79 Z771 79) u95 95),Z1765,Z2837,Z4072⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z2000 101),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1205,Z2341,Z3496,Z1205⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u121 Z1271 121),Z2390,Z3608⟩,⟨(R (R u10 (R Z481 u9 9) 10) u14 14),(R Z1547 u78 78),(R u100 Z2676 100),Z3929⟩,⟨Z896,(R u100 Z1857 100),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4139⟩,⟨Z1076,(R u100 Z2055 100),Z3292,Z1076⟩⟩,⟨⟨(R u65 Z116 65),Z1369,Z2425,Z3663⟩,⟨Z547,(R u31 (R Z1579 u15 15) 31),Z2770,(R (R Z3957 u14 14) u78 78)⟩,⟨(R Z930 u81 81),(R u37 Z1906 37),(R u121 Z2932 121),(R Z930 u81 81)⟩,⟨(R u85 Z1112 85),(R u41 Z2181 41),Z3318,(R u85 Z1112 85)⟩⟩,⟨⟨(R u100 Z180 100),Z1432,Z2483,Z3752⟩,⟨(R Z613 u74 74),Z1658,Z2806,Z4054⟩,⟨Z972,(R u37 Z1961 37),(R u121 Z3037 121),Z972⟩,⟨Z1189,(R u37 Z2278 37),Z3412,Z1189⟩⟩,⟨⟨(R Z349 u69 69),Z1504,Z2592,Z3868⟩,⟨Z777,(R (R Z1788 u33 33) u36 36),Z2841,Z4114⟩,⟨Z1022,Z2020,Z3188,Z1022⟩,⟨Z1215,(R Z2354 u14 14),Z3519,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1288,Z2409,Z3612⟩,⟨Z521,(R u31 Z1554 31),(R u100 Z2683 100),Z3936⟩,⟨Z901,(R u100 Z1867 100),Z2888,Z4150⟩,⟨(R u21 Z1081 21),(R u57 (R u41 Z2070 41) 57),Z3299,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1389 u95 95),Z2435,Z3670⟩,⟨Z554,(R u31 Z1614 31),(R Z2778 u53 53),Z4018⟩,⟨Z943,(R u37 Z1911 37),(R u121 Z2938 121),Z943⟩,⟨(R u21 Z1133 21),(R Z2219 u105 105),Z3323,(R u21 Z1133 21)⟩⟩,⟨⟨Z184,(R Z1443 u124 124),Z2487,Z3811⟩,⟨(R Z617 u74 74),(R (R Z1734 u33 33) u36 36),Z2814,Z4058⟩,⟨(R Z985 u81 81),(R u37 Z1974 37),(R u121 Z3041 121),(R Z985 u81 81)⟩,⟨Z1195,(R u101 Z2310 101),Z3422,Z1195⟩⟩,⟨⟨Z401,Z1515,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3902⟩,⟨Z797,(R u100 Z1798 100),Z2851,Z4120⟩,⟨Z1038,(R Z2033 u36 36),Z3208,Z1038⟩,⟨Z1219,Z2366,Z3525,Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1336,Z2414,Z3635⟩,⟨(R (R Z538 u9 9) u15 15),(R u31 Z1562 31),(R u100 Z2692 100),(R (R Z3944 u14 14) u78 78)⟩,⟨Z920,(R u37 Z1873 37),Z2906,Z4164⟩,⟨(R u85 Z1104 85),(R u41 (R u10 Z2124 10) 41),Z3306,(R u85 Z1104 85)⟩⟩,⟨⟨Z149,(R Z1393 u95 95),Z2450,Z3694⟩,⟨Z558,Z1647,Z2793,Z4032⟩,⟨Z954,(R u101 Z1933 101),(R u121 (R Z2945 u105 105) 121),Z954⟩,⟨(R u85 Z1156 85),Z2253,Z3351,(R u85 Z1156 85)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u31 (R u21 Z1449 21) 31),(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178),Z3818⟩,⟨(R (R Z669 u69 69) u78 78),(R u100 Z1752 100),(R Z2828 u53 53),Z4068⟩,⟨Z995,(R u101 Z1995 101),(R u121 Z3143 121),Z995⟩,⟨Z1200,Z2330,Z3488,Z1200⟩⟩,⟨⟨Z405,(R Z1525 u14 14),Z2639,Z3911⟩,⟨(R u79 Z811 79),Z1808,(R Z2856 u117 117),Z4125⟩,⟨(R u21 Z1044 21),(R u100 Z2044 100),(R u31 Z3231 31),(R u21 Z1044 21)⟩,⟨Z1224,(R Z2377 u78 78),Z3548,Z1224⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
