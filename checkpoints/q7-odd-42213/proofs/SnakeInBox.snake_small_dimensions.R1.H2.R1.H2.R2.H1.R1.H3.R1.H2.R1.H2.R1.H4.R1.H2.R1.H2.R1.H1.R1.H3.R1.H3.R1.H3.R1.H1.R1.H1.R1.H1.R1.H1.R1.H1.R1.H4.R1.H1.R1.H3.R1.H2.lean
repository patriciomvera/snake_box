import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2720617 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506533) (lf 155653) (lf 155653)) (lf 123708011454609) (lf 15369609413) (lf 9076870067985174806694)) (node (node (lf 92919001325701) (lf 105563585773596) (lf 92919001325701) (lf 92919001325701)) (lf 1925293) (lf 15906480325) (lf 679987)) (node (node (lf 29139004465157) (lf 13087719478) (lf 29139004465157) (lf 29139004465157)) (lf 132503030833297) (lf 1531270608053633044) (lf 1153058959534047422)) (node (node (lf 84122774184073) (lf 2031723) (lf 84122774184073) (lf 84122774184073)) (lf 4362575901) (lf 995415378645057692) (lf 3309867))) (node (node (node (lf 2483101701) (lf 3359091) (lf 2483101701) (lf 2483101701)) (lf 55528894275589) (lf 15503843527) (lf 7315693613)) (node (node (lf 112710479126669) (lf 12214255651) (lf 112710479126669) (lf 112710479126669)) (lf 7315234829) (lf 16040714439) (lf 1728691)) (node (node (lf 117108257235077) (lf 126456722931776) (lf 117108257235077) (lf 117108257235077)) (lf 12550856883) (lf 1540282755446259734) (lf 3227907)) (node (lf 119859250954395) (lf 4362592315) (lf 14967038159) (lf 3350935))) (node (node (node (lf 13221798021) (lf 85771570872336) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 13289160840) (lf 132507191861423)) (node (node (lf 82209907356971112272592904) (lf 16107044899) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 7449600047) (lf 16174948559) (lf 16577781975)) (node (node (lf 3691192343) (lf 16107044931) (lf 3691192343) (lf 3691192343)) (lf 1098981675319574676) (lf 104576584825608357357961242) (lf 3293453)) (node (lf 10551960982613844508694) (lf 11806208975238779502624) (lf 9445746397716005126304) (lf 3293515))) (node (node (node (lf 11208351879) (lf 100065759117336) (lf 11208351879) (lf 11208351879)) (lf 8486322024707295297670) (lf 1679437) (lf 141303419363537)) (node (node (lf 10403111059) (lf 16107503728) (lf 10403111059) (lf 10403111059)) (lf 62125695688721) (lf 6107603027) (lf 7315628093)) (node (node (lf 118209782161559) (lf 15772336214) (lf 118209782161559) (lf 118209782161559)) (lf 1107989974220062870) (lf 53332555767837) (lf 3490077)) (node (lf 35736342732817) (lf 1153027620231053472) (lf 1062975421309026468) (lf 3539287)))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 1204357) (lf 1204357)) (lf 1008911880453030032) (lf 15369543813) (lf 1007723)) (node (node (lf 10268844169) (lf 117658213859356) (lf 10268844169) (lf 10268844169)) (lf 1532067) (lf 1695823) (lf 2007267)) (node (node (lf 83418980732527781374738436) (lf 125356540198966) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8855234388183685070992) (lf 134705007206597) (lf 17249018081)) (node (lf 720660063086346376) (lf 106115557187765) (lf 6510338139) (lf 3211569))) (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (lf 95119098552453) (lf 15503777927) (lf 132507057823917)) (node (node (lf 1140973575) (lf 1597603) (lf 1140973575) (lf 1140973575)) (lf 11879686285) (lf 16040714383) (lf 16712114357)) (node (node (lf 117110136348821) (lf 16644571200) (lf 117110136348821) (lf 117110136348821)) (lf 33538661720085) (lf 135804653068487) (lf 3326211)) (node (lf 51131384569877) (lf 4228341815) (lf 1585320401457348640) (lf 3473729))) (node (node (node (lf 1543577607) (lf 105562780467216) (lf 1543577607) (lf 1543577607)) (lf 10847144907794593103878) (lf 745549) (lf 8855513644349823500462)) (node (node (lf 7674566190327676371080) (lf 12080971828) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702671) (lf 15101206733) (lf 140754200477940)) (node (node (lf 47832447000599) (lf 117661971955796) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 14832853147) (lf 3490067)) (node (lf 2214830097) (lf 1441187619047604256) (lf 6913040483) (lf 3178833))) (node (node (node (lf 7305658333200028598407) (lf 117657945423896) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318121808009) (lf 5436448781) (lf 132507057660081)) (node (node (lf 7748434236364146507923) (lf 12080144436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446929) (lf 14430150867) (lf 1711434935858593852)) (node (node (lf 963853893275631750) (lf 126458870415456) (lf 963853893275631750) (lf 963853893275631750)) (lf 16845873339) (lf 6241820701) (lf 3522847)) (node (lf 53328528744465) (lf 680003) (lf 1892455) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (lf 1351843) (lf 125908377182341) (lf 2056427)) (node (node (lf 1155085) (lf 10469859356) (lf 1155085) (lf 1155085)) (lf 3288703013) (lf 6375989319) (lf 2023651)) (node (node (lf 117108257235091) (lf 131953610063926) (lf 117108257235091) (lf 117108257235091)) (lf 3959857203) (lf 1098999269653364884) (lf 17248821441)) (node (lf 87971199090824) (lf 106115557138589) (lf 6376087639) (lf 3424565))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (lf 125905424130181) (lf 8486466157489704943750) (lf 1957999)) (node (node (lf 113259362508934) (lf 14362632278) (lf 113259362508934) (lf 113259362508934)) (lf 15906218149) (lf 62127843434513) (lf 1117027413064843444)) (node (node (lf 7822230220957885309074) (lf 14362894422) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1387137825643986964) (lf 1108007568553951382) (lf 3514795)) (node (lf 121508719763613) (lf 106115691372719) (lf 123710025212065) (lf 3178821))) (node (node (node (lf 2617434119) (lf 123154966773776) (lf 2617434119) (lf 2617434119)) (lf 100616656707719) (lf 1794253) (lf 62129722499121)) (node (node (lf 1543675923) (lf 1597608) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 123709085556881) (lf 17181909236)) (node (node (lf 3691175943) (lf 14227955796) (lf 3691175943) (lf 3691175943)) (lf 1396149973036613654) (lf 1810525) (lf 3375385)) (node (lf 4362346521) (lf 141300197744801) (lf 55531981545509) (lf 3424597))) (node (node (node (lf 1188959098322862084) (lf 10201423896) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 96768366002312) (lf 7315628109) (lf 1085498367919390896)) (node (node (lf 29139004465171) (lf 123157382692916) (lf 29139004465171) (lf 29139004465171)) (lf 132503030849705) (lf 14430134419) (lf 17248936159)) (node (node (lf 1253401) (lf 16644833376) (lf 1253401) (lf 1253401)) (lf 35738222026805) (lf 121510733455517) (lf 3309861)) (node (lf 106113677893785) (lf 1859779) (lf 13208364209916567371814) (lf 3473761)))) (node (node (node (node (lf 873787397950718084) (lf 3441009) (lf 873787397950718084) (lf 873787397950718084)) (lf 1351717) (lf 47834057990151) (lf 62129722662957)) (node (node (lf 9887797121270329483268) (lf 1376291) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4094009381) (lf 14027448519) (lf 2056403)) (node (node (lf 86321931657349) (lf 116561118134336) (lf 86321931657349) (lf 86321931657349)) (lf 92484965266054652776169490) (lf 1761367) (lf 1157561459784024256)) (node (lf 6107144219) (lf 864795044787617948) (lf 123710025162959) (lf 3359031))) (node (node (node (lf 11074117765) (lf 3506557) (lf 11074117765) (lf 11074117765)) (lf 6641602578041397330052) (lf 14027366537) (lf 132507192058063)) (node (node (lf 44531361882121) (lf 15302156388) (lf 44531361882121) (lf 44531361882121)) (lf 3288719399) (lf 62128917192721) (lf 16712130743)) (node (node (lf 1677910035) (lf 15302418532) (lf 1677910035) (lf 1677910035)) (lf 103915996995733) (lf 1794139) (lf 3178761)) (node (lf 4228128795) (lf 12819292335) (lf 141302345474209) (lf 3227975))) (node (node (node (lf 10134560903) (lf 10200834072) (lf 10134560903) (lf 10134560903)) (lf 127005875298439) (lf 1925327) (lf 13577312605488510795824)) (node (node (lf 10134659219) (lf 15302197348) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715618958) (lf 16174948497) (lf 2056411)) (node (node (lf 100615582834835) (lf 123159664394326) (lf 100615582834835) (lf 100615582834835)) (lf 855784546461073558) (lf 6241869909) (lf 3490073)) (node (lf 6510092321) (lf 869299194305052832) (lf 13134550210374361710628) (lf 3359063))) (node (node (node (lf 11342520455) (lf 10940022812) (lf 11342520455) (lf 11342520455)) (lf 10994736881380318609442) (lf 14832771277) (lf 1007699)) (node (node (lf 46731190542357) (lf 15772057652) (lf 46731190542357) (lf 46731190542357)) (lf 97318390276241) (lf 46734814781461) (lf 16040845503)) (node (node (lf 1261021641035644936) (lf 15772467302) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 35738221977645) (lf 121510330736797) (lf 3309863)) (node (lf 123708011454621) (lf 55531042021381) (lf 1108016365720846534) (lf 3375461))))) (node (node (node (node (node (lf 155655) (lf 3539301) (lf 155655) (lf 155655)) (lf 864779649611399312) (lf 13758931077) (lf 62129454243941)) (node (node (lf 10268778629) (lf 10469531676) (lf 10268778629) (lf 10268778629)) (lf 1433763) (lf 13758931085) (lf 1666398938913718322)) (node (node (lf 46731190509573) (lf 116560447045686) (lf 46731190509573) (lf 46731190509573)) (lf 106114751733905) (lf 12544200348022960848916) (lf 1153056760510791870)) (node (node (lf 88520954929289) (lf 2031851) (lf 88520954929289) (lf 88520954929289)) (lf 4094074925) (lf 1008927826794610844) (lf 3326251))) (node (node (node (lf 4630585349) (lf 3391859) (lf 4630585349) (lf 4630585349)) (lf 10773132750418740527108) (lf 13893165191) (lf 7315497005)) (node (node (lf 112711552868493) (lf 12215148598) (lf 112711552868493) (lf 112711552868493)) (lf 90673421238059478307602444) (lf 13893165199) (lf 9224480056518695862450)) (node (node (lf 117110136316053) (lf 12885778496) (lf 117110136316053) (lf 117110136316053)) (lf 12282388627) (lf 12617996332616565440534) (lf 3252619)) (node (lf 119859250946194) (lf 35738356211759) (lf 1008928926708973774) (lf 3375425))) (node (node (node (lf 7231862348606289805445) (lf 10939924496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540203047) (lf 13960265864) (lf 16040911055)) (node (node (lf 97317584773257) (lf 16107462768) (lf 97317584773257) (lf 97317584773257)) (lf 91277957943850287122137102) (lf 14027448465) (lf 16577781943)) (node (node (lf 5838675991) (lf 16107724912) (lf 5838675991) (lf 5838675991)) (lf 1098977826827436180) (lf 14967087323) (lf 3326221)) (node (lf 10551960982613844475918) (lf 1441187619047702576) (lf 1153045214564843680) (lf 3342667))) (node (node (node (lf 11208417415) (lf 105563317338136) (lf 11208417415) (lf 11208417415)) (lf 97318121824421) (lf 5436448837) (lf 132507191877809)) (node (node (lf 12013723795) (lf 2031784) (lf 12013723795) (lf 12013723795)) (lf 35737416605713) (lf 5704933395) (lf 208915397443676)) (node (node (lf 118209782145171) (lf 131955757547606) (lf 118209782145171) (lf 118209782145171)) (lf 9076653868811560468630) (lf 6510321741) (lf 3522845)) (node (lf 53328528777233) (lf 1153027620096835744) (lf 1099004218327990436) (lf 3359067)))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 1335429) (lf 1335429)) (lf 303139) (lf 125908377247941) (lf 1941739)) (node (node (lf 11342585993) (lf 123155772080156) (lf 11342585993) (lf 11342585993)) (lf 1925307) (lf 5436465223) (lf 2007251)) (node (node (lf 83418980840616371454885892) (lf 126456051843126) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 8855301943827497320592) (lf 121510330671253) (lf 17249018049)) (node (lf 87971199107220) (lf 106115557187741) (lf 53332690001999) (lf 3277107))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (lf 125905692598437) (lf 127008023109831) (lf 132507057627309)) (node (node (lf 3154255887) (lf 14227767331) (lf 3154255887) (lf 3154255887)) (lf 15906250925) (lf 1712209) (lf 16443547861)) (node (node (lf 117110136283269) (lf 14227767363) (lf 117110136283269) (lf 117110136283269)) (lf 11363464594523139899412) (lf 122609976533143) (lf 3350935)) (node (lf 85835946946058649289785356) (lf 4228309039) (lf 12986944728738600452128) (lf 3506497))) (node (node (node (lf 2617319431) (lf 13087408144) (lf 2617319431) (lf 2617319431)) (lf 100617059377319) (lf 12175328519692063703106) (lf 1974385)) (node (node (lf 7674638247921714299016) (lf 12215189558) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040468655) (lf 16174948557) (lf 140754200477940)) (node (node (lf 3691175955) (lf 123159530176596) (lf 3691175955) (lf 3691175955)) (lf 1396149973036711974) (lf 16846151899) (lf 3522835)) (node (lf 4362346525) (lf 1441187618913386528) (lf 15504023779) (lf 3342673))) (node (node (node (lf 1122313) (lf 123155503644696) (lf 1122313) (lf 1122313)) (lf 792726454291169416) (lf 6241755205) (lf 141303419117745)) (node (node (lf 1220629) (lf 13087703092) (lf 1220629) (lf 1220629)) (lf 11216124826914795126800) (lf 14698586323) (lf 208914457788476)) (node (node (lf 963870386017198226) (lf 15033262176) (lf 963870386017198226) (lf 963870386017198226)) (lf 16845889723) (lf 6241755165) (lf 3178789)) (node (lf 53330676293657) (lf 1614019) (lf 57731273252903) (lf 3375457)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (lf 1368227) (lf 8412670172895966150788) (lf 1941613)) (node (node (lf 15944059559941) (lf 15771861020) (lf 15944059559941) (lf 15944059559941)) (lf 4094042157) (lf 7449731143) (lf 2023635)) (node (node (lf 99516339626131) (lf 16644489270) (lf 99516339626131) (lf 99516339626131)) (lf 3557187603) (lf 1098995421161226388) (lf 141303956250849)) (node (lf 1269787) (lf 106115557073053) (lf 6376054863) (lf 3473717))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (lf 125906229502117) (lf 14027382981) (lf 62129856897103)) (node (node (lf 113261375783055) (lf 15033172003) (lf 113261375783055) (lf 113261375783055)) (lf 15906349229) (lf 62128917192781) (lf 2040055)) (node (node (lf 7822230220957683957892) (lf 15033172035) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363464594523139899412) (lf 1108003719927611542) (lf 3522821)) (node (lf 8117288054694580748428) (lf 12953575607) (lf 141302345490593) (lf 3227973))) (node (node (node (lf 4764917767) (lf 126453501706256) (lf 4764917767) (lf 4764917767)) (lf 127005875314855) (lf 1925325) (lf 62129454063665)) (node (node (lf 1812111379) (lf 14228455508) (lf 1812111379) (lf 1812111379)) (lf 12819226767) (lf 132505178579089) (lf 2056315)) (node (node (lf 5838659591) (lf 15772319828) (lf 5838659591) (lf 5838659591)) (lf 11437260579116744491030) (lf 53332555817045) (lf 3408153)) (node (lf 6509830169) (lf 106115557105825) (lf 59930162274341) (lf 3473749))) (node (node (node (lf 9731907719) (lf 15771828248) (lf 9731907719) (lf 9731907719)) (lf 96768365985928) (lf 7315496973) (lf 1153054011731607728)) (node (node (lf 46731190509587) (lf 125356405981236) (lf 46731190509587) (lf 46731190509587)) (lf 106114751783057) (lf 14698569875) (lf 17248936127)) (node (node (lf 10330320810210796666888) (lf 15772450916) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4362575931) (lf 123709890928845) (lf 3326245)) (node (lf 123705863938201) (lf 1613893) (lf 13208337187768711561254) (lf 3490145)))) (node (node (node (node (lf 1089541) (lf 3457393) (lf 1089541) (lf 1089541)) (lf 29140078338053) (lf 56630687883271) (lf 7584194637)) (node (node (lf 9887797121271134789636) (lf 1376419) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3020201997) (lf 14966989007) (lf 2056371)) (node (node (lf 99516339658901) (lf 117660629778496) (lf 99516339658901) (lf 99516339658901)) (lf 12282405043) (lf 1540282755446358086) (lf 3162371)) (node (lf 102814874558611) (lf 851282596235411612) (lf 15101321431) (lf 3408183))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (lf 8412490009117514285188) (lf 13960265924) (lf 132507192058031)) (node (node (lf 44533509398541) (lf 15436374118) (lf 44533509398541) (lf 44533509398541)) (lf 4228259887) (lf 12396716473473078771788) (lf 2023655)) (node (node (lf 30238247673875) (lf 15436636262) (lf 30238247673875) (lf 30238247673875)) (lf 134702859460773) (lf 6376104027) (lf 3211529)) (node (lf 6375858209) (lf 1581121) (lf 1153045214564942032) (lf 3342663))) (node (node (node (lf 11208302727) (lf 10939990040) (lf 11208302727) (lf 11208302727)) (lf 6715398561535624495238) (lf 1794243) (lf 13577312604388730732592)) (node (node (lf 10403094675) (lf 15436415078) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 8855446076609906966672) (lf 2056379)) (node (node (lf 118207768879251) (lf 125358687682646) (lf 118207768879251) (lf 118207768879251)) (lf 1107989974220161190) (lf 6241869853) (lf 3522841)) (node (lf 18143888220177) (lf 1153027620231151792) (lf 13134568226422339960868) (lf 3408215))) (node (node (node (lf 84122371432581) (lf 11275567132) (lf 84122371432581) (lf 84122371432581)) (lf 1433773) (lf 15906513101) (lf 1007667)) (node (node (lf 29138736029701) (lf 131953475846196) (lf 29138736029701) (lf 29138736029701)) (lf 132503030833321) (lf 51132995510293) (lf 1153058960071049438)) (node (node (lf 1261025489527685128) (lf 131956831289446) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 35738221977629) (lf 1008927827197329612) (lf 3162411)) (node (lf 106113677861009) (lf 11953868503918561476612) (lf 1108016365720846502) (lf 3391845))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1008894837687255184) (lf 15369674949) (lf 893035)) (node (node (lf 11342520453) (lf 13087506460) (lf 11342520453) (lf 11342520453)) (lf 1532079) (lf 15906611405) (lf 2023669)) (node (node (lf 46732801187861) (lf 117659958689846) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607913) (lf 1531274456545656852) (lf 1126035162746568894)) (node (node (lf 88520954912905) (lf 16644964464) (lf 88520954912905) (lf 88520954912905)) (lf 4094074909) (lf 1826911) (lf 3522861))) (node (node (node (lf 2483134469) (lf 3424627) (lf 2483134469) (lf 2483134469)) (lf 10773348923200854310916) (lf 15503909063) (lf 110016382146554406048989228)) (node (node (lf 918828892453732493) (lf 12885426211) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879686309) (lf 16040845519) (lf 16712114405)) (node (node (lf 99516339626117) (lf 15772155968) (lf 99516339626117) (lf 99516339626117)) (lf 12550824083) (lf 122609976631447) (lf 3260675)) (node (lf 1286173) (lf 4362592311) (lf 1843297) (lf 3408193))) (node (node (node (lf 1105927) (lf 11275468816) (lf 1105927) (lf 1105927)) (lf 56628540137479) (lf 13960249480) (lf 16040911023)) (node (node (lf 114910844690577) (lf 2031651) (lf 114910844690577) (lf 114910844690577)) (lf 11879702695) (lf 132506252353743) (lf 16577650871)) (node (node (lf 30238247673863) (lf 2031683) (lf 30238247673863) (lf 30238247673863)) (lf 9002857884217955877012) (lf 14832853203) (lf 3457297)) (node (lf 1318945) (lf 1441187619047702560) (lf 1153045214430625952) (lf 3440973))) (node (node (node (lf 13355901063) (lf 13087473688) (lf 13355901063) (lf 13355901063)) (lf 92919941079177) (lf 6241787981) (lf 141303419347153)) (node (node (lf 14161207443) (lf 100067638165556) (lf 14161207443) (lf 14161207443)) (lf 62126769446957) (lf 6107619411) (lf 208915397443644)) (node (node (lf 118209782145159) (lf 16644751446) (lf 118209782145159) (lf 118209782145159)) (lf 4228341787) (lf 6510321693) (lf 3408159)) (node (lf 53330676293661) (lf 565315) (lf 9003074083391570215076) (lf 3391835)))) (node (node (node (node (lf 1597573) (lf 3506535) (lf 1597573) (lf 1597573)) (lf 319523) (lf 117111747289221) (lf 1958123)) (node (node (lf 11342651529) (lf 125354795368476) (lf 11342651529) (lf 11342651529)) (lf 1053944579064430754) (lf 6376005711) (lf 2007219)) (node (node (lf 86321931657363) (lf 12214689846) (lf 86321931657363) (lf 86321931657363)) (lf 1466419) (lf 1098999269653364932) (lf 17248952545)) (node (lf 84122707067016) (lf 103916399665309) (lf 6510338135) (lf 3375413))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (lf 99517145063557) (lf 118211393151111) (lf 1080994218401956012)) (node (node (lf 5301739535) (lf 14228414548) (lf 5301739535) (lf 5301739535)) (lf 12684992677) (lf 62128917192783) (lf 16443547829)) (node (node (lf 6641530511650192507012) (lf 14228676692) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1387141674136125476) (lf 1108007568553951430) (lf 3416479)) (node (lf 85837127663781805736280084) (lf 106115691405495) (lf 1585320401457250336) (lf 3522881))) (node (node (node (lf 4764803079) (lf 116557896908816) (lf 4764803079) (lf 4764803079)) (lf 96218610196615) (lf 1695949) (lf 62129856716849)) (node (node (lf 7674638256168252850312) (lf 12886278208) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819226791) (lf 14027432081) (lf 16712122612)) (node (node (lf 5838659603) (lf 125358553464916) (lf 5838659603) (lf 5838659603)) (lf 1396149973036711958) (lf 14967070875) (lf 3178773)) (node (lf 6509830173) (lf 106115691421857) (lf 8634112179769926238370) (lf 3375445))) (node (node (node (lf 13745036271623) (lf 125354526933016) (lf 13745036271623) (lf 13745036271623)) (lf 96768366002340) (lf 7315497029) (lf 1153054011731837136)) (node (node (lf 29138736029715) (lf 116560312827956) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783081) (lf 14295916691) (lf 17249034463)) (node (node (lf 963870386017198214) (lf 15772418144) (lf 963870386017198214) (lf 963870386017198214)) (lf 9224227824150620029082) (lf 123709890978005) (lf 3195173)) (node (lf 53330676293649) (lf 1630403) (lf 56631493189671) (lf 3408225)))) (node (node (node (node (lf 1335443) (lf 3375473) (lf 1335443) (lf 1335443)) (lf 1466531) (lf 1630279) (lf 7584194661)) (node (node (lf 24740957921293) (lf 131951865233436) (lf 24740957921293) (lf 24740957921293)) (lf 3288702989) (lf 7449862223) (lf 2023603)) (node (node (lf 117108525670547) (lf 12885450816) (lf 117108525670547) (lf 117108525670547)) (lf 3959873587) (lf 9003002017000365523092) (lf 141303956119745)) (node (lf 1946378259) (lf 103915996946589) (lf 123710025195735) (lf 3506485))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (lf 125905692565637) (lf 13356277897) (lf 62129856897071)) (node (node (lf 113261375774854) (lf 15033720928) (lf 113261375774854) (lf 113261375774854)) (lf 15906218125) (lf 53331750395921) (lf 16712130791)) (node (node (lf 7822230220957885309060) (lf 15033983072) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1387141674136010772) (lf 1108007568553853078) (lf 3547567)) (node (lf 8117414157133615939732) (lf 12953575599) (lf 141302345474257) (lf 3293509))) (node (node (node (lf 4765048839) (lf 16644177936) (lf 4765048839) (lf 4765048839)) (lf 127004935774343) (lf 1695939) (lf 13577312605488510992464)) (node (node (lf 1812127763) (lf 14362673238) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 16175079633) (lf 1007707)) (node (node (lf 5838921751) (lf 131955623329876) (lf 5838921751) (lf 5838921751)) (lf 100617327796375) (lf 6510321755) (lf 3424537)) (node (lf 4362346513) (lf 141300197728433) (lf 13134568226422340206660) (lf 3490133))) (node (node (node (lf 92919001325703) (lf 131951596797976) (lf 92919001325703) (lf 92919001325703)) (lf 876591) (lf 100344827939109294114897932) (lf 1153054011597390000)) (node (node (lf 46732801122323) (lf 126455917625396) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607919) (lf 8043744303020015894674) (lf 17248805055)) (node (node (lf 10330320810210796666888) (lf 16644866148) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4094124085) (lf 123709890928797) (lf 3211559)) (node (lf 106113677893777) (lf 55531042086981) (lf 13208364209366475784230) (lf 3514795)))) (node (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (lf 55528894341157) (lf 12027736546106338197510) (lf 7584194605)) (node (node (lf 86321394720901) (lf 12080021539) (lf 86321394720901) (lf 86321394720901)) (lf 7315234853) (lf 16040730831) (lf 1859795)) (node (node (lf 117108525703317) (lf 123158187999296) (lf 117108525703317) (lf 117108525703317)) (lf 12550840499) (lf 1540282755446358038) (lf 3187075)) (node (lf 120407060603027) (lf 1564735) (lf 15101321423) (lf 3506487))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (lf 8412526037914533249156) (lf 114362498449544) (lf 16175194319)) (node (node (lf 44532435656713) (lf 1335403) (lf 44532435656713) (lf 44532435656713)) (lf 7449485359) (lf 12396716465226540220432) (lf 2023639)) (node (node (lf 47830433718291) (lf 1597547) (lf 47830433718291) (lf 47830433718291)) (lf 846776247694688404) (lf 6376087635) (lf 3227913)) (node (lf 4228079639) (lf 35738356260897) (lf 1013431976714698912) (lf 3162443))) (node (node (node (lf 13355786375) (lf 11275534360) (lf 13355786375) (lf 13355786375)) (lf 8486285992611741450374) (lf 1925339) (lf 141303419363565)) (node (node (lf 12013707411) (lf 1376363) (lf 12013707411) (lf 12013707411)) (lf 35737416622097) (lf 1728595) (lf 16846119099)) (node (node (lf 100615582834823) (lf 126458199326806) (lf 100615582834823) (lf 100615582834823)) (lf 1107989974220161174) (lf 53332555767885) (lf 3391773)) (node (lf 35736342732825) (lf 1153027620231151776) (lf 1099008066820260036) (lf 3473751))) (node (node (node (lf 92918464454789) (lf 98966515908636) (lf 92918464454789) (lf 92918464454789)) (lf 1417379) (lf 14027432077) (lf 811091)) (node (node (lf 46730922074117) (lf 16644472884) (lf 46730922074117) (lf 46730922074117)) (lf 106114751766673) (lf 1531274456545771588) (lf 1153058960071049406)) (node (node (lf 1261025489527668744) (lf 16644882534) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 4362575925) (lf 1008927827197329564) (lf 3195179)) (node (lf 123705863905425) (lf 11953940561512599404548) (lf 1108012517094375590) (lf 3424613))))) (node (node (node (node (node (lf 1106053) (lf 3408231) (lf 1106053) (lf 1106053)) (lf 1008911880453062800) (lf 14295801989) (lf 909419)) (node (node (lf 92919001391241) (lf 116558702215196) (lf 92919001391241) (lf 92919001391241)) (lf 1925295) (lf 15906480269) (lf 2056437)) (node (node (lf 46732801122309) (lf 123157516910646) (lf 46732801122309) (lf 46732801122309)) (lf 132503030800529) (lf 121510330785989) (lf 17249018097)) (node (lf 720660063086346376) (lf 4094009373) (lf 53332690034775) (lf 3457327))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (lf 99517413531813) (lf 14430036103) (lf 132507057823949)) (node (node (lf 918828892453707908) (lf 12886237248) (lf 918828892453707908) (lf 918828892453707908)) (lf 12685025453) (lf 14966972559) (lf 16712114389)) (node (node (lf 117108525670533) (lf 131954281152576) (lf 117108525670533) (lf 117108525670533)) (lf 1482805) (lf 118211661586583) (lf 3293443)) (node (lf 51129505521685) (lf 4362592303) (lf 1585320401457348688) (lf 3440961))) (node (node (node (lf 1006706695) (lf 98965710602256) (lf 1006706695) (lf 1006706695)) (lf 10846928735012479320070) (lf 647245) (lf 16040714415)) (node (node (lf 6493974569610265067656) (lf 2031779) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819243183) (lf 123709085573265) (lf 140754200477940)) (node (node (lf 47830433718279) (lf 2031811) (lf 47830433718279) (lf 47830433718279)) (lf 1098981675319459988) (lf 16846135515) (lf 3358995)) (node (lf 2214830105) (lf 11806208975238779502624) (lf 1859683) (lf 3359055))) (node (node (node (lf 13356032135) (lf 116558433779736) (lf 13356032135) (lf 13356032135)) (lf 97318121824393) (lf 7315529805) (lf 141303419347121)) (node (node (lf 12013756563) (lf 105565196386356) (lf 12013756563) (lf 12013756563)) (lf 62125695672337) (lf 5839151123) (lf 208915397312572)) (node (node (lf 819738705199775878) (lf 125359358771296) (lf 819738705199775878) (lf 819738705199775878)) (lf 12819341499) (lf 6241820749) (lf 3490079)) (node (lf 35736342700049) (lf 581699) (lf 1099008066820014244) (lf 3490139)))) (node (node (node (node (lf 1204359) (lf 3539303) (lf 1204359) (lf 1204359)) (lf 417827) (lf 125907840311429) (lf 1925347)) (node (node (lf 6198790635083801870468) (lf 126454307012636) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1417261) (lf 7449747535) (lf 2056439)) (node (node (lf 99516071190675) (lf 15772074038) (lf 99516071190675) (lf 99516071190675)) (lf 3691421747) (lf 990909030104334484) (lf 17248952513)) (node (lf 87971199107208) (lf 106115557138605) (lf 6510338127) (lf 3391797))) (node (node (node (lf 78582687194285503361908741) (lf 3375485) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125906229469349) (lf 127008023044231) (lf 1067481769849749676)) (node (node (lf 113811198713999) (lf 14362001443) (lf 113811198713999) (lf 113811198713999)) (lf 11611185293) (lf 53331750412305) (lf 16443416757)) (node (node (lf 7822122132367603810436) (lf 14362001475) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1387141674136125460) (lf 999917328870719638) (lf 3449251)) (node (lf 85837127663781805736230924) (lf 12953575611) (lf 1585320401323032608) (lf 3547567))) (node (node (node (lf 4764852231) (lf 117657408552976) (lf 4764852231) (lf 4764852231)) (lf 127005338443943) (lf 1679555) (lf 62129722695729)) (node (node (lf 7674638256168252833928) (lf 1376323) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11745419407) (lf 132506252353741) (lf 17181909238)) (node (node (lf 47832446984211) (lf 126458065109076) (lf 47832446984211) (lf 47832446984211)) (lf 1396146124410372118) (lf 9224371956933029675162) (lf 3277077)) (node (lf 2214797329) (lf 141300197744817) (lf 1876069) (lf 3391829))) (node (node (node (lf 13745036271621) (lf 126454038577176) (lf 13745036271621) (lf 13745036271621)) (lf 92919873962120) (lf 5167947789) (lf 1153054011731837104)) (node (node (lf 46730922074131) (lf 117659824472116) (lf 46730922074131) (lf 46730922074131)) (lf 97318524493969) (lf 14698602707) (lf 17249034431)) (node (node (lf 963870385950048390) (lf 131956428636256) (lf 963870385950048390) (lf 963870385950048390)) (lf 1548349) (lf 123709890977949) (lf 3227941)) (node (lf 88521223381137) (lf 1728707) (lf 13208364209916567371846) (lf 3440993)))) (node (node (node (node (lf 1597587) (lf 3408241) (lf 1597587) (lf 1597587)) (lf 1859747) (lf 56630687948871) (lf 62129722662989)) (node (node (lf 42333143965709) (lf 16644276252) (lf 42333143965709) (lf 42333143965709)) (lf 7315267629) (lf 100949364644900102929432590) (lf 2056419)) (node (node (lf 117110136283283) (lf 13087801408) (lf 117110136283283) (lf 117110136283283)) (lf 3691405331) (lf 1098999269653250196) (lf 141303419248833)) (node (lf 3959660571) (lf 864795044787683500) (lf 15101321435) (lf 3522869))) (node (node (node (lf 10000375941) (lf 3473789) (lf 10000375941) (lf 10000375941)) (lf 125906229436549) (lf 14027382921) (lf 16175194343)) (node (node (lf 1187857) (lf 15301640227) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 62127843418129) (lf 16712130775)) (node (node (lf 1237015) (lf 15301640259) (lf 1237015) (lf 1237015)) (lf 103915996995749) (lf 9076798001593970114710) (lf 3383707)) (node (lf 8117414155484147122316) (lf 12819325111) (lf 123709890896033) (lf 3342661))) (node (node (node (lf 9597689991) (lf 85772107743256) (lf 9597689991) (lf 9597689991)) (lf 127005875364007) (lf 1794255) (lf 13577312605488510992432)) (node (node (lf 82814444134824463330082835) (lf 15033761888) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040452239) (lf 15101206673) (lf 1007675)) (node (node (lf 47832446984199) (lf 16644735060) (lf 47832446984199) (lf 47832446984199)) (lf 105015642742935) (lf 53332555816989) (lf 3473689)) (node (lf 6509830161) (lf 141300197728417) (lf 13134568226422340206628) (lf 3539285))) (node (node (node (lf 10268778631) (lf 16644243480) (lf 10268778631) (lf 10268778631)) (lf 876603) (lf 14027432133) (lf 1007715)) (node (node (lf 29139004497941) (lf 12080472116) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766697) (lf 1744981) (lf 16846282975)) (node (node (lf 1261025489527685140) (lf 15435915366) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 4094124061) (lf 123709890863261) (lf 3227943)) (node (lf 123705863938193) (lf 55530505150469) (lf 127008828350631) (lf 3539297)))) (node (node (node (node (lf 1409359877) (lf 3539313) (lf 1409359877) (lf 1409359877)) (lf 55528357404677) (lf 14430101703) (lf 7315693645)) (node (node (lf 95118293082253) (lf 12080930868) (lf 95118293082253) (lf 95118293082253)) (lf 7315365933) (lf 14966972615) (lf 1859763)) (node (node (lf 99516071190661) (lf 125357211287616) (lf 99516071190661) (lf 99516071190661)) (lf 12148170899) (lf 1540278906820018198) (lf 3195139)) (node (lf 102265051635858) (lf 35738356244535) (lf 14967070935) (lf 3522871))) (node (node (node (lf 13221666949) (lf 83572547584016) (lf 13221666949) (lf 13221666949)) (lf 8412526040113556504708) (lf 114362498449544) (lf 16175194287)) (node (node (lf 44533509398537) (lf 1925283) (lf 44533509398537) (lf 44533509398537)) (lf 4228243495) (lf 15101206735) (lf 2023607)) (node (node (lf 1677910023) (lf 1925315) (lf 1677910023) (lf 1677910023)) (lf 1098981675319574692) (lf 6376087579) (lf 3178765)) (node (lf 6375858203) (lf 35738221944865) (lf 1153045214564941984) (lf 3244363))) (node (node (node (lf 10134610055) (lf 98966247473176) (lf 10134610055) (lf 10134610055)) (lf 8486322021408760414342) (lf 1053962173398220994) (lf 132507192107217)) (node (node (lf 14161191059) (lf 1925288) (lf 14161191059) (lf 14161191059)) (lf 62126769446959) (lf 5839167571) (lf 8255152189)) (node (node (lf 118207768879239) (lf 14362173526) (lf 118207768879239) (lf 118207768879239)) (lf 1107986125593821334) (lf 6510321749) (lf 3440925)) (node (lf 53328528777241) (lf 9445602264933595480224) (lf 1099008066820260004) (lf 3490135))) (node (node (node (lf 9731907717) (lf 100066027552796) (lf 9731907717) (lf 9731907717)) (lf 1532077) (lf 14832738501) (lf 811059)) (node (node (lf 46732801155093) (lf 105565330604086) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607917) (lf 1531274456545771540) (lf 1153058960070918334)) (node (node (lf 88520954929301) (lf 16108052592) (lf 88520954929301) (lf 88520954929301)) (lf 4362575917) (lf 1008927827197264028) (lf 3244331)) (node (lf 123708011454617) (lf 14295867589) (lf 1108016365720617126) (lf 3457381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x261e0e583a50789 0x262620b858b0a35 0xd661ac869506c1 0xd863aa88290fdd) (w 0x3fc2af81770b52 0xcf434683468fdf 0xd1e18d835c867b 0x262e092822d0679)) (q (w 0x13f24c6c4df0a39 0xa324c7c6e30cf2 0x624c8c3af076a 0x1fea4c9c0770106) (w 0x265e40b89959066 0x1d4439b87d90a41 0x16344cdc17b1333 0x267e2c68520933b))) (q (q (w 0xc3c4d0c0ff065d 0x1af42d0852c9347 0x269e41e87d8934b 0x1d444d4c83d0f31) (w 0xc3c0bb834d1357 0x20c24d7c0ff135b 0x26ce3f689b19066 0x158c4dac5a90dc6)) (q (w 0x1a242f349b78c3e 0x1a7c2fd45e18bc2 0x5da4dcc6950bcf 0x1a6437d49bb8292) (w 0x269c3a849bd8d26 0x14724e0c51d137f 0x1a2c28749c38d02 0xc3c1a6450f8a2e)))) (q (q (q (w 0x13fa4e2c1550a2f 0x1af429849c789be 0x14bc34985349393 0x14d62cc841f0a5f) (w 0x144a4e5c6850681 0x273e09589cd880e 0x195437189b1102d 0x274e07b832e93a3)) (q (w 0x17ba4cfc143133d 0x20cc3ae49d58b92 0x275e09185108ebb 0x27663ec883d0f99) (w 0x6bc3c888290ebd 0x2084341432b8656 0x20cc3d248218e6e 0x1b4434286ce93b7))) (q (q (w 0x1b4626a85ba8d9f 0x1b1a4eec83d0fd5 0x1c442df49df8d4e 0x278e38486ce93c3) (w 0x16aa4f2c8290f21 0x1fcc2d649e78fda 0xf044f4c7ab0e62 0x202c40e87dc8783)) (q (w 0x27b64d4878c93d7 0x1fb44f7c8330f9d 0x1cb43c7833093e3 0x27764ee87d893e7) (w 0x1f3c39687ed0b5d 0x1cdc3ec851a93eb 0x27e64ee851a93ef 0x109436082530bf9))))) (q (q (q (q (w 0x27f621285fc93f7 0x1eac3f9c7f50fe5 0x28064ed878e93ff 0x1b9a501c4250a65) (w 0x20a43e84a059072 0x6bc281875f140f 0x282e1ff850c9413 0x275a4f4c9e90795)) (q (w 0x25cc14649d78d5e 0x28361088227045e 0x166c507c4270a5d 0x284e4d487a29423) (w 0xa3250ac3c90696 0xffc2874a1785ee 0x286e18783309433 0x232250ec39d0791))) (q (q (w 0x1b3250fc8d30246 0x48c4ab4a218d72 0x1cc43b04a2391fa 0x265e4cb865a8ec3) (w 0x112c3c087e90f81 0x1adc3654a2584f2 0x28a6128835e944f 0xd02515c6b90d95)) (q (w 0x28be08b8a2d863e 0x62518c30507b5 0x89c19e4a33884e 0x9e43958782946b) (w 0x28de34585328f07 0x28e635b84270d9a 0xd7251dc4e90a21 0x28fe1d98a3d8d7e)))) (q (q (q (w 0xd72520c25106b1 0xc6c1a04a438646 0x110423b8442948b 0x2926152828c948f) (w 0x62525c8330f1d 0x1e524a3c8c7128e 0x293e3ea8a4d8fea 0x29463ff881d0fa5)) (q (w 0xffc2bc81150a1d 0x2956125835894a7 0x21b252bc3b70519 0x28041e54a598c2a) (w 0x29764fa850494b7 0x28ca52fc7f50fa9 0x7c448e4a3387da 0x84c1374a6183e6))) (q (q (w 0x16545074a638422 0x201641e880494cb 0x299e34986a106bd 0x1402534c6bf06bd) (w 0x1e0413c4a6b8d02 0x1b2e35986ca8f03 0x19ca536c25504e1 0x12043364a6f8e2e)) (q (w 0x29ce152830a94e3 0x127c2a1847f08bd 0x29ca53ac5c30b8a 0xd64138826f0772) (w 0x13cc0ce854e94e7 0xbdc1138272833b 0x29e618283e094ef 0xa3403182ed04e1)))))) (q (q (q (q (q (w 0x298c071831d02de 0x46c0c84a7b94ee 0x15940d74a7d83e2 0x228c362835e94ff) (w 0x62540c213042a 0x9c2541c15d02b2 0x284c1e24a85860a 0x1cdc3cc834e950f)) (q (w 0x2a2e4f288349513 0x1b9a546c8291069 0x18543754a8f9516 0x2a4e2a386a29523) (w 0xcba54ac5791431 0x2240c44a979402 0x2a6e38389629533 0x2a6a54ec09d018d))) (q (q (w 0x16aa54dc6eb0c2a 0x1ac2224a9f83c6 0x2a8e044818e9543 0xf12552c70710e9) (w 0x43400c4aa78f46 0x1c2c48c4aa98232 0x2ab64ed88309557 0x3ac0c64aaf878a)) (q (w 0x4640c84ab1826e 0x56454189931567 0x62c08689929507 0x234a4c9ca83031e) (w 0x10142f14a8384a6 0x1b7636e86a2956b 0xcba55bc6a70d99 0x1ad43664ab98d02)))) (q (q (q (w 0x146a55ec6a71577 0x209c3904abf8b1a 0x2b0e002877f1583 0x18b252cc5dd14b1) (w 0x2b162ee85e30562 0x18b415582b104e5 0x1456087be958f 0x20c43734ac18896)) (q (w 0x26cc3734ac98e5a 0xcb2566c5af1597 0x209c3df4acf861e 0x2b4e33b85d695a3) (w 0x2a9256ac31b0685 0xd2a552c6eb0c2a 0xb3c05a4ad7861e 0x1ca6395872895b3))) (q (q (w 0x1752395c6d90d45 0x1f3c3fd84fd0cfa 0x44c00c47fb8e5a 0x215c18d8341024a) (w 0xdbc1be838110be 0x2b7619086a295b7 0x20bc39b87d9157d 0x157c431837d154a)) (q (w 0x1aa442f86a510da 0x2962552c70b09be 0x1fd43ef4a598c26 0x146c56fc79d157f) (w 0x2b6c1de88610696 0x296437186eb0cf6 0x20bc27e85a907e6 0x10541f687cd0fd6))))) (q (q (q (q (w 0x137c4fb855f09be 0x10543858863154a 0x19c12082130b1a 0x109443488750bee) (w 0x28b21decabd10ce 0xc8414649f78226 0xef638383bc945b 0x29662b0810509fd)) (q (w 0x1b22552c6b50d8d 0x26cc2d74adb8d52 0xef61de86ce95c3 0x2b8e2d489ff0789) (w 0x16a24fcc9f90b51 0x1a943634ae593e2 0x242430a891095cf 0x2bae26f851a95d3))) (q (q (w 0xf12557caaf0dcd 0x2bb61978a019402 0x19bc24c862b08bd 0x16a2577c3ed0ce6) (w 0xaac3364acb9596 0x27742d44af18ce6 0x2a0e541890295e7 0x2bd63368af10c5d)) (q (w 0x1b9257bc6db0519 0xdf41e58af9955a 0x2bf656f834e95f7 0x2bfe0a4830f0a42) (w 0x2672580c61d0dc9 0x3ac0db499d8286 0x1d6e39a875a9607 0x20d2582c0f910f9)))) (q (q (q (w 0x19e427f4b07940e 0x20d43ea8b098dce 0x1e443ca872f0e62 0x1c8c39080048f23) (w 0x1cbc3e884fe8e43 0x1b9c19788350d02 0x1a942ee47238f22 0xb3416283da8e5f)) (q (w 0x19cc23d862e9617 0x13bc36e4b0d8cde 0x3fc1be8722961f 0x2c4e23686e29623) (w 0x1b3258ac6a90d99 0x3ac2824b178d4a 0x2c6e18d833e9633 0xa323cfc7350f3d))) (q (q (w 0x1ad458a4b1d849e 0x286e07f8a1a963f 0x9e239ac7350f2d 0x184c37147979586) (w 0x2c861198b1a9587 0x19ec591c791065d 0x2c441be80ff164b 0x2c9e46688c91623)) (q (w 0x1dfc13c4b298e16 0x2cae58384fe8eff 0x19e43714b2d8dc6 0x2cbe3e6882f09fe) (w 0x112a598c6770ba9 0xe2414647bf8f7e 0xe541c6828c9667 0x2cde4928881166b))))))) (q (q (q (q (q (q (w 0x1b9a59ccaad0dd5 0x20c427e8b3b8cf2 0x206a59ec72d0f9e 0x2cfe3f8881b903a) (w 0x1c125a0c5af0cb6 0x5040bb4b438b0a 0x1e3c4198752968b 0x2d261568340968f)) (q (w 0x2c125a5c0ff0661 0x5041a84b0581fe 0x7ac0ef8880969b 0x2d464d5817a969f) (w 0x125a9c9ef0ea5 0x1a8a38dc71d0e36 0x269c3c6471d81ca 0x26ec4df851e96ab))) (q (q (w 0x2d5e26f89bf8292 0x147a5acc1df0b51 0x5241878afd95fa 0x2d761d986fc96b7) (w 0x94c354855f1651 0x2c44385891a9653 0x2d7e354855f11de 0x2c445ad870b11fd)) (q (w 0x23ea5b0c4df0abe 0x19ec37186150e0e 0x1cc4417879d069e 0x147c3ec87df0e6e) (w 0x2d8447288f30292 0x1a945948b5f09be 0x157c12084150d52 0x2bde3088af68fbf)))) (q (q (q (w 0x2ca626f855f13f1 0x13fc5afcb5302ed 0x2d8e5a984fe96c3 0x2aea5b2c141069d) (w 0xef421286cf0fbe 0x1cbc1f984fc8fbf 0x1b9c4ad86130cf2 0x20c43e78a9b0dd6)) (q (w 0x26760e9899c9537 0x1e9c3aac8290ea9 0xf245b4c17716cf 0x2db6075817696d7) (w 0x2d825b7c3a506a1 0x276c3e74b7189be 0x1cb43c7832e8f9f 0x147c340834e93b7))) (q (q (w 0x2dd620885e296e7 0x2dca5bbc6810a3d 0x5ea3ccc7990fb2 0x20e25b9c3cb16ce) (w 0x20c437147318e62 0x1a942ef4b798e5a 0x184c30a8219129a 0x20bc4aa86e5065a)) (q (w 0x1cdc383837d0f1a 0x52433c87991556 0x1caa39bc30f16b6 0x1a341ae472b89e6) (w 0x2d6e07d817c8f33 0x90420a87371505 0x2c7c47683bd0bee 0x2b5a1dec7df0d9e))))) (q (q (q (q (w 0x10944a44737950e 0xef655e87df077a 0x1f7e197867b0dcd 0x1cb6396878f1062) (w 0xcba39bc37d0e6d 0x5dc3c7c759149a 0x14844ee85ac9063 0x2dee208850e949b)) (q (w 0x2df627683230d45 0x2dfe41c87950fbd 0x3225c0c9ff0b5d 0x4dc0c34b8380f6) (w 0x2e1e1d28ad6970b 0x29625c4c15515f9 0x27d626f856113ea 0xc3c20a82411711))) (q (q (w 0xe140828b229713 0x2e2626f8b889647 0xcca500ca010659 0x7345654b8b8f22) (w 0x18543714b8d870a 0x2e462748530971f 0x2e4e30e83830dc9 0x2e562c681d913f1)) (q (w 0x2aa40c880871199 0x75c0e688491102 0x16345ca8b29038a 0xfb420a821309be) (w 0x157c38583bd00ce 0x1bac32883ca9093 0x24140f789929553 0x14140828b871112)))) (q (q (q (w 0x2aa441a88290fa2 0x213c044844507e6 0x1fb42d784ab0972 0x2a6c41987a50f36) (w 0x258c48d837d03b2 0xfb410982411092 0x1c2c38383bd0bee 0xb3c06343bd8abe)) (q (w 0xb3e0468190818f 0x147a2fbc2e9078d 0x2b7c28f47d18fb6 0x20f43ec8aea9093) (w 0x1ad455b89188fb3 0x2a6e1de870b1327 0x9041d281d90e6d 0x2adc5414a9b9536))) (q (q (w 0xef61de8a9b0d6a 0xef2541c1d90b51 0x20e45c743bd884a 0x7642c68b289537) (w 0x1ad455b88ed082a 0x2aa61de842511de 0xef4554870b11cd 0x2aa61c78b32877b)) (q (w 0xef2594c2ad0731 0x2e321dec6b5162a 0xef43674b338aca 0x2e364f6832e877b) (w 0x2e561e48a1306a1 0xf2a5cbc37d0795 0x7741e54b9996d2 0x15a45914b9b8702)))))) (q (q (q (q (q (w 0x2e760e283c49647 0x241c2128b8912b1 0x1a9c4a588d704a6 0x1c2455d86a911e2) (w 0x175a5c4c3bd0d9e 0x11ec3374b9f8cfe 0x2d445a64ba18ce6 0x19f42f74b4d8282)) (q (w 0xf741798aa896a3 0x15a44e34ba387c2 0xbf44c84ba581f2 0x13fa5d3c3dd07c6) (w 0x6645124ba98ad2 0x1c4c3644bab832e 0x240038168975b 0x1aa41ad88e4975f))) (q (q (w 0xa9c1844bb18d1a 0x2ece1f083dd0596 0x14b2546ca8d0ff9 0x14ca5dac4ef0b2a) (w 0x1b140b18bb789e2 0x2eee0b189469773 0x2ef61f182a50679 0x1b141d9859b0dfd)) (q (w 0x26344ec84fe977f 0xe2c1c9828c93b3 0x2d8e5b181749783 0xd7a595cb2b0dcd) (w 0xcf25e1c06500ce 0x16042dd4bc58432 0x36401e8946978f 0x2f2618d83411636)))) (q (q (q (w 0x20625e5c67d0be5 0x202640486571052 0xd74166c2cd04b9 0x17c240cc6a114ce) (w 0x20242f84bcd8482 0x2f3e02d818e9013 0xd7c1ae8bc30599 0xd0a166c1610a66)) (q (w 0x2f4608f81910066 0x2f025e9c2f507c1 0x2f561f083e30762 0x1ba25ebc4c90b89) (w 0x2f6e2818bd9960e 0x17523fec8290ff9 0x6640d64a5194a2 0x202e40e880a97bb))) (q (q (w 0x2a025efc1bf0359 0x2aca166c2cd02c2 0x2ac3cb4be18106 0x70c0cb81950152) (w 0x1b92054c1c90382 0x20743ff4be38c2a 0x63c018818a8fff 0x2f9e35a8b1697cb)) (q (w 0x2ca25f4c7130d9d 0x2ca61a1834106ce 0x147a5f5c2c507c1 0xeb41464bcb9796) (w 0x1afc1d9835a97db 0xc4019833c97df 0x2efe3888bbe97e3 0x225a524c2c71491))))) (q (q (q (q (w 0x2fce075811b1752 0x144a5fac05d0bf9 0xd42f14bf78246 0x180434b86fc97f3) (w 0x1a7c19f46018d76 0x2ff62ef8bfb8d12 0x2ffe344869f0685 0x300635784e917ed)) (q (w 0x19ca601c2cb0df9 0x1ca40024c0589aa 0x6bc04a8baa8e53 0x17ea603c1c9035a) (w 0x16542974c098d76 0x30362cd852e9817 0x2fae1d88beb06b5 0x2d76343868516b9))) (q (q (w 0x1b9a52bc3b914ad 0xa141cc4c0f8ad2 0x18542b486ea9823 0xd0a609c97512ae) (w 0x304a60ac6ad046e 0xd6a609c6ad0d5e 0x17242f84c1785a2 0x306e36183469833)) (q (w 0xd0a60ec4290885 0x166c4e44b499692 0x24003816e983f 0x2f161b78bc49843) (w 0xf1a611c6310e09 0x16e40c847cf8f9e 0x1eb63d787ac984b 0x309e35f8a57068d)))) (q (q (q (w 0x30a61d986bf068d 0x110a615caf70df9 0x3c0b54c2d89aa 0x1c097416b82da) (w 0x18c1ad416d801e 0x30c62c285be985f 0xe6a619c1051751 0x1bf261ac27b050a)) (q (w 0x172c2fc4c378d36 0x276626f89d89873 0xf1a61dc0350a25 0x1baa61ec6151672) (w 0x1da2398c7d50e62 0x10a461647698f5e 0x1bfc31f8af68fab 0xe7437f4c3f8e06))) (q (q (w 0x19ec369834d1883 0x112c56887b29887 0x185430d87b387fa 0x31163d683c895a3) (w 0x311e1c782ff07c5 0x1c06380868f0e05 0x1c0e18d831f02dd 0x97a030c06115b1)) (q (w 0xfb4218425f8426 0x192630686488863 0x13d22e6c3f10b99 0xfac20944f587de) (w 0x96e109825a8827 0x972130c21304c1 0x182c316425d8426 0x18be305862e8c5b)))))))) (q (q (q (q (q (q (q (w 0x8e211dc2110475 0x84411e42398422 0x8fe108823e847b 0xd1a56cc6a91635) (w 0x1aa456a4c498d72 0x312e35c8ada95ab 0x2922626c6b7156d 0x18143124a498422)) (q (w 0x272e34a89ca8c4b 0x922123c20d048d 0x83c18c4249841a 0xff61f283fc8633) (w 0x88a20ec3e70839 0xf941fd42238416 0x896105822487f7 0x2cda536c07914d9))) (q (q (w 0x1aac55a4b37914e 0x2dd63558b74956b 0x2fda3ccc6b90f31 0x5545b74bf78d5e) (w 0x2ec63428bb0989f 0x2bba53ac3eb14e9 0x182c5634aef8502 0x20663498818958f)) (q (w 0x2b42609c6a91825 0xd241664ad18c0a 0x1c9e3938004859b 0x1238fc71f0009) (w 0x1ccc01740058e4a 0x1c963a380d6805f 0x35a399c74901ad 0x1dec13c40d78e96)))) (q (q (q (w 0x9e63be82788e8f 0xb0a151c7850545 0x1e2c18c42c38f0e 0x1d263de844a8633) (w 0x112a3a5c7c10895 0x1f1423a444b8f86 0x125e3e3849688eb 0x15023bdc7e30a81)) (q (w 0x1f9c2a0477d8fca 0x1e1641186828a83 0x1c92341c8250d05 0x20f424b4725907a) (w 0x1dee41e877a892f 0x1e123bec8330ef9 0x20743a247859066 0xb0e40e82c28e8b))) (q (q (w 0x1d62341c8290d05 0x1fd43b347598fea 0x1cce3fa87328ecf 0x1d8a2a0c7f50a81) (w 0x1ebc01747638f5e 0x35e3d780d6805f 0x1d1a151c7af0545 0x20ac3a447479056)) (q (w 0x1db6416876c8e93 0x9e238fc82d0e3d 0x209c39e4279905a 0x1dbe413876e8e7b) (w 0x1ee23bbc8270eed 0x204c0024787904e 0x1d063f48740800b 0x1c9a3c5c7e90f69))))) (q (q (q (q (w 0x1fa43a547278fd2 0x1dce3d087728e97 0x623a1c7a10e85 0x115400c47a1927e) (w 0xfbe1f7801888ab 0x621f5c3eb0031 0xfb400c47af927a 0xfc61f8801887db)) (q (w 0x62227c44f0031 0x234400c445b88b6 0x1ee649c80188f6b 0x623dec92d0031) (w 0x250c00c47c1922e 0x1f1649880188f87 0x623e3c9010031 0x219400c47e39276))) (q (q (w 0x1f9e49a80188fcb 0x623f4c8eb0031 0x221400c47f59096 0x5e00b845e8033) (w 0x117a409c8a908bd 0x4c22f400d801a 0x117e45f88128027 0x17323d0c8bf0f41)) (q (w 0x22f43d745cd842e 0xfc610b83f08f5f 0x1ee23dac89b0f69 0x22b43de47b99172) (w 0x1f0645387c08f7b 0x1f123e1c8c30f85 0x228c3e347c59162 0x1f8e45d87e28f8f)))) (q (q (q (w 0x1f9a3f2c85b0fc9 0x227c3f447e7916a 0x1fd642187f48fd3 0x2b4200cc8790031) (w 0x1b14166481387ca 0x207618d8a7a859b 0x208e0ae81590f81 0x209637586130bc9)) (q (w 0x143c28985510d3a 0xc443cb48278d56 0x101422248298626 0x251a416c4d51057) (w 0x260c0068013002e 0x5740ac83ea9067 0xf2c39687a4907b 0x210e082837b0ad2))) (q (q (w 0x212e0ae8159128d 0x21961d281550699 0x21e612986c30bf9 0xe62442cb2906b5) (w 0xd0c2ef831d0c52 0x8bc3568bff067a 0x189c267866c9147 0x165c2ce80129153)) (q (w 0x9bc152823e9173 0x22f612a8a6d1177 0x1b6c5a483990681 0x295c51e48bf8d36) (w 0x44409087b491a3 0x164c2c8874a91d7 0x245e18788649203 0xc6c496c22d0685)))))) (q (q (q (q (q (w 0x22fe34388be9263 0x24d61be838110f9 0x1c9618981950e49 0x9bc1ad83b71491) (w 0x1afc31b89b904e2 0x2e344e2493984a6 0x24f61d2893b861e 0x24fe0ae81590fd1)) (q (w 0xf824a1c7ff0bad 0x296c1964a6d876a 0xbcc17e8bec94b7 0xfea53dc3e307ba) (w 0x19dc3714ad18f62 0x2fb64ca89b10bae 0x314627184e11581 0x5f4629cb530a09))) (q (q (w 0xcf410c85d898ab 0x141427e80eb0cfa 0xcba62bc9ef132a 0x29ae52589ef14d6) (w 0xa32391cb250e45 0x1c82592c2fd05e6 0x12cc2254c598276 0x1a642994c5b895a)) (q (w 0x317e2c485a898bb 0x21523cbc3150f2d 0x31864638983164a 0x4ec631c3170699) (w 0x317e2a98c5e98cb 0x319e077813902ed 0xd32634c59f1065 0x27bc4d484ff0d02)))) (q (q (q (w 0x5040bb87530ea2 0x1d3e002874e98d7 0x10f2636c483014d 0x4a42884c6f8846) (w 0x31ce20f89a498e3 0x1f0263ac12b0a21 0x31de0068013002e 0x31e604e807f019d)) (q (w 0x316263dc4b30b5d 0x157c2d74c59828a 0x181430486e498fb 0x18542af8bec98ff) (w 0x320e30486e29903 0xddc642c6d70dcd 0x322635e8704990f 0x2eea4e7c6af139d))) (q (q (w 0xf9427e4bbb82ca 0x1d243e44c8b87d2 0x10942964c8d897a 0x18146414c8f8d82) (w 0xa4e14986ea9907 0x1fee30f83f50ff5 0x42a648c3731909 0x14c2f9410b8e9e)) (q (w 0xaf415c8c188e9f 0x125624a85ee8573 0x19ca3a7c0510e9d 0x17242ea4c938c6e) (w 0x325e21285f8992b 0x13a46384c998c6e 0x2cc43724c718d5e 0x327602083ea9937))))) (q (q (q (q (w 0x327e1b983a10789 0x1c62149c2970525 0x328637f87050c6e 0x5da651c4e91405) (w 0x1b141a34ca589f6 0x120e2418412994f 0x32a627481290a29 0x31da64ec2111939)) (q (w 0xe9c1e44c77924a 0x144c23f857e9957 0x32c22680b4995b 0x32c600b83ec995f) (w 0x17ea659c36102f5 0x95c2fd4cb58c6e 0x4c3e24cb78c76 0x1f164b08017001a))) (q (q (w 0x25863628bbb0a61 0x1b1421381650a65 0x132c1ff843c9973 0x14cc2cf80591066) (w 0x13a435e8c730a5a 0x1e9c1e24cbb884e 0x2d9c0be4cbd8eaa 0x1c3c4c88c3e96cf)) (q (w 0xbd44c88c2a997f 0x1752615c70f05fe 0x18dc5d04cc1951a 0x330e38786371856) (w 0x17ca647c4e9191d 0x10942214cc5900e 0x13042658832998f 0x14b403281669993)))) (q (q (q (w 0x1a5c2fc4ccb8a62 0x1e7c4074ccd8df6 0x15941c08aae999f 0x2be657c83c4955f) (w 0x2d324d5c9ab06a1 0x27fc2d44b4d874a 0x33463ac817293ff 0x16a2669c6150cb5)) (q (w 0x12d42d74cd58abe 0x33662b285a899af 0x336e17f82f50519 0x337610a8211067d) (w 0x2cf266fc69b0685 0xcf262bcc5706de 0x109c6584ce18722 0x4c3e14cb1883e))) (q (q (w 0x16ba671c97f002e 0x26a41a64ce598b6 0xfb2674c7a319cf 0x2cfc2d54ceb822e) (w 0x13a44e74ced8cb6 0x1334201844499df 0x33ce36a86e299e3 0xdfc30e8b390795)) (q (w 0x33de039844299eb 0x33e652384130881 0x96a67dc7f70b5d 0x96e2fe85f905a2) (w 0x110a678c07f19e1 0x136a67ec07309b2 0x110a67fc443148e 0x183c2e64d018936))))))) (q (q (q (q (q (q (w 0x110c01a843a8b9b 0x3416209843a9a07 0x14b41f886ed0d45 0x45c2894d079772) (w 0x149c54088189a13 0x27c427f45278692 0x1922540c5a91033 0x16421e4d0b85aa)) (q (w 0x343e3188c189a1b 0x344621381650a5d 0x10f2689c4f107dd 0x18f457a4d158826) (w 0x4a459a83409a2f 0x346e38386c69a33 0xb746554d1d8d66 0x347e07c8ba89957))) (q (q (w 0xd3215cc2b90791 0x2042690c141074a 0x189631283fd0f16 0x27bc30f83f5131d) (w 0x19ec673478b9362 0xe944c38aaf0f46 0xe940e148118282 0x90c1a541c38282)) (q (w 0x9141a7434b8746 0x1dfc3938c5919cf 0xb6c1384c598f02 0x349603582411a47) (w 0xd6a693c58f0b59 0x184c3754d298496 0x34b62cf852c9a57 0x3262697c6370bf1)))) (q (q (q (w 0x5045b74c998d7a 0x17e45c485fa96df 0xdf43724d318d66 0x160c228857c9a67) (w 0x160e25a85aa8afb 0x1b2a69ac4bf0b85 0x127c2184d378e12 0x34ee35385129a73)) (q (w 0x64269ecc210265 0x2ef269fc083023e 0x2ef63888991071e 0x2f6a6a0c6151935) (w 0x140a5edc6770cfa 0x175433c880114be 0x62a5edcbdb0dd2 0x18dc6154d4382c2))) (q (q (w 0x16c5fa4c2b8d76 0x3516313867497eb 0x21ea6a3c6a51a6d 0x1cd41994d49820a) (w 0x1c2c3654d4b8432 0x1fac4d3851c8d97 0x353e4d985aa9a9b 0x35461af805b0319)) (q (w 0x1baa6a0c37d1a81 0x33061be86151982 0x14c26a6cd4d0b51 0x19e45654d5382c2) (w 0x27bc61983851aab 0x355e2af85a90fda 0x26326acc07b0321 0x1d0c62d4d5b934e))))) (q (q (q (q (w 0x58453385329abb 0x358638386ce9abf 0x2626b1c4b90cb5 0x1dc1f74d658e86) (w 0x35a62c68d4c9acf 0x35ae17484b91681 0x35b6623899107b9 0x26326b7c15f031d)) (q (w 0xdbc6954d718b1a 0x62c02c81909a57 0x35d633c8d4c9ae7 0x12ac21f4d779596) (w 0x1c6c3d883fc9af3 0x2b8657086ea9af7 0x1bfa6becb490475 0x1abc1a04d7f8b0a))) (q (q (w 0x18a411985de9b03 0x361608289d89b07 0x361e08681190f69 0x36262fc83bd0bf5) (w 0x1cba6c5c5cb0bbd 0xb5460b4d8d8b96 0x363e2748532982f 0x1ed26c8c1130f69)) (q (w 0x31226c9c12b022e 0x30be18d86b9185e 0x17ca6cac06304b9 0x13a428649eb93d6) (w 0x1bfc60b8af69b2f 0x1bfa6ccca570e02 0x10142864d9b8e16 0x356e6ad87509b3b)))) (q (q (q (w 0x26326cfc4d50ce9 0xe545904da18b0a 0x368e0928c149643 0x36962e486030bad) (w 0x35326c8c1251b21 0x15542c38da789ca 0x36ae4d986ea9b53 0xdfc149c2930795)) (q (w 0x319412187969b5b 0x170a3cbc351069a 0x14f427f4daf89aa 0x52428f453d8a76) (w 0x36ce2e586a29b63 0x14426dac30f065d 0x1a9c6dbc50d007e 0x314e62981769b73))) (q (q (w 0x2aca6ddc70b0d9d 0x77c2d74dbd8102 0x322e2af8c8a9b7f 0xcf41a0831f1939) (w 0x370e07b81769b83 0xf226e2c1eb02ed 0x15842824dc7874a 0x293c1974dc981f2)) (q (w 0x37360e68d4c9b97 0x37460aa8dcf8b1a 0x374e09384070a1d 0x190c6eac4210bf1) (w 0x8bc19e4dd78d76 0x1aec31b86fa9bb3 0x325e3608c969bb7 0x18f46eec59d0e01)))))) (q (q (q (q (q (w 0x378620285129bbf 0x14ca6f1c105065d 0xac411c4de58d82 0x209e20288269bcf) (w 0x280a6f4c08d0319 0x340c6824a038d82 0x37ae3b782249a0b 0x37b635584e91bc1)) (q (w 0x2ad26f7c79f1a41 0x10142f04df18b96 0x131e26385c29be7 0x14ca6fac7351005) (w 0x62a6fbc531093e 0x1adc2984df983fe 0x144423f85129bf7 0x32b665685109bfb))) (q (q (w 0xdf4674cce90789 0x38062128a469bff 0x346a701c6a90681 0x1c543674d1b8d4a) (w 0x38161ce83e08e2b 0x1702703c6b70d99 0x15cc2874e0983f2 0x38363548d369c17)) (q (w 0x383e29680650a61 0x8ea708c54d0345 0x10b42974e1384fe 0x1adc2748e0e885b) (w 0x1d9e3b3879c9c2b 0x50469083a50382 0x126c27780129c2f 0x110c52385330a5e)))) (q (q (q (w 0x386602d80630d6e 0x14ca5d6c6b71759 0x1a1c3634e1b80c6 0x157c30a87308d8f) (w 0x24ac49b837d1916 0x1aa435386a511d2 0x1bec68586fe8e63 0x245439886cc926f)) (q (w 0x2456075832e8e63 0x1112645c6ab1bc1 0x10a42204d0b8982 0x1a3c34c8e0e9bc3) (w 0x1e1618787849c3b 0x16f270fc1dd0789 0x100421e4e218992 0xe446ec4e238992))) (q (q (w 0xe940e883c49c4b 0xc7c27880e89c4f 0x4a714c15b021e 0x1442532c53514ca) (w 0x57c2164e2b89da 0x109c7118a64885b 0x18b2532c07702be 0x13242224e23856a)) (q (w 0x38be2768c8a9c5b 0x38c636084250bfd 0x2512580c37f1601 0xacc3164e3393c6) (w 0x38de1be832c9c6b 0x38cc4998dbb0e61 0x13c450147318d66 0x96c70c85fc9c67))))) (q (q (q (q (w 0x2c5270cc4250d6e 0x35844a04e398d6e 0x1a9c68e47318e62 0x1a9c08e8a3a9283) (w 0x38f626086729c77 0x110a71fc4050875 0x7941e24e418842 0x39162c685a89c87)) (q (w 0xf12398c7311289 0x48c51d4e4783b2 0x392e2028d969c93 0x1772726c4ef0a61) (w 0x1a2c34e85e31bce 0x394626a84449c9f 0x9ba729c37d0789 0x4447174e5584a6))) (q (q (w 0x396603b818e9caf 0x354272dc6b9162d 0x1ae455b4d5182ba 0x397e1d983589cbb) (w 0x398626a808d0889 0xd0a731c25306bd 0x632732c1230d5e 0x357a01ac035007e)) (q (w 0x399e362805b00ba 0x39a618d86ad0685 0x1ab4117810f0685 0x39b6046818e9cd7) (w 0xdb2734c22f1cd1 0x131468b419b8336 0xd3a68bc70d089a 0x10bc6894e6f9386)))) (q (q (q (w 0x344e360852f0a62 0x39c6117831d067d 0xd6a50bc2ed142d 0x1742184e738d86) (w 0x39d621d84450942 0x39de01f850b0825 0x158452c81cd15c9 0x39e635d85f895cb)) (q (w 0x11c6238853b0895 0x2b72651c6c11945 0x1aec2ff4add8d86 0x289a73dc6370bff) (w 0x41c3944a278d52 0x157c59e4e7d81ea 0x12fc26480129cff 0x5244e1834c9d03))) (q (q (w 0x338a741c9a71352 0x370a671c97f001a 0x20a41974dc3838e 0x392e3558e4a9053) (w 0x34b635e84ef1a59 0x1baa505c5731415 0x12a4324429d853a 0xa741964e8585ae)) (q (w 0xa764d88a4b0706 0x10725f5c69b17d5 0x83c71b4e878916 0x157c6a64e378416) (w 0x3a262c681d909be 0x3a2e2b283811595 0x3052746c25306b5 0x32f40bb4e8f823e))))))))) (q (q (q (q (q (q (q (q (w 0x3a4635c8b14997b 0x24b2749c3b11a51 0x28a2496c6af0256 0x5741af4a2982ca) (w 0x2341394e9584a2 0x29561d88a549d2f 0x326274cc1cb0789 0x399c0c74e9b8b96)) (q (w 0x3a7635083429ccf 0x2ff274fc149069d 0x1a6429b4bfd845e 0x83474f4ea18e0a) (w 0x1c2c56d420d841e 0x3a8e3598b149d3f 0x2c324e3c55f138d 0x39c2752c70f0c6e))) (q (q (w 0x5f2738c6ad0712 0x26445e94ea783b6 0x2f4e6b68c471552 0x29e2623cea31189) (w 0x1a242fd4a798766 0x3aa63598ab69adb 0x3912755c8ab118a 0x18f471e4e4583a6)) (q (w 0x95421485fc9c7b 0x3abe35986cc9d5b 0x2292758c6a70d95 0x8a41394e379c6e) (w 0x3ad631b8d309d67 0x355a75bc6a50d95 0x83c5c54eb98b1a 0x2e2e623889d0416)))) (q (q (q (w 0x231275dcdbb1189 0x4dc6b44ebd8d9e 0xb3c04681c5031a 0x157c5c580eb1132) (w 0xdf426f87091166 0x3aec4528c47113a 0x226675e8eab118a 0x82c50d89ed0419)) (q (w 0x21647558c47113a 0x2c44452420d9132 0x1b24459870b0abe 0x1ae4623889d1a6e) (w 0x1bfc09b8da093db 0x269c1d9870b147a 0x8344508eab0d72 0xdf4452868d0d0e))) (q (q (w 0xccc4f68c47113a 0x13fc3eb87cd0e6a 0x83c4f188b30abe 0x227407f84df0416) (w 0x3aac44c8859188e 0x82e462820d1142 0x622106c55d18f5 0x126c2e2420f811a)) (q (w 0x1b243448d308abb 0x34ea42cc7070c6e 0x3134457489981d6 0x157c39148a18416) (w 0x82c70388ae93db 0x157c4f188b28417 0x22dc30a837d0dd6 0x3584460820b0d4a))))) (q (q (q (q (w 0x311c44e88a11156 0x2292105c7351076 0x1102105c20b1b76 0x36ec71b48a187e6) (w 0x82e623889d0416 0x231244ec0810321 0x56c719420b8416 0x7dc26b8c78914b)) (q (w 0x22be2438e229157 0x28ea459c47f1ced 0x13a46fd48b78d4e 0x23163578e489183) (w 0x216251dc6b31d3d 0x1abc65448598d76 0x311e35a8d889717 0x3672590c6ad1641))) (q (q (w 0x1acc6cd4c7b8d56 0x31d63578c749953 0x11c2514c6c51451 0x3c439244718c0a) (w 0x1e2e2b3878a8e4b 0x70a6afc6c51abd 0x75465541c383a2 0x345e22c8d169957)) (q (w 0x22f25fec6ad17f9 0x79455748bd800e 0x330e35d8cc2955f 0x2f4a68cc6af1a31) (w 0x74470b4bd38e1e 0x33d61728cf49ad3 0x32826c4c6bf1b31 0x1afc6834ca18d76)))) (q (q (q (w 0x4c400481349a0f 0x4d63598d1a8263 0x22f268dc31f1cd5 0x114c66148bd80f2) (w 0x1fee2b387fa9987 0x3666220803f19f1 0x366e471808b10a9 0x37ee4718079128d)) (q (w 0x1bea5dbc0d9176d 0x1a1c34286430b3a 0x388e11083309c2f 0x27626bdc20b1af5) (w 0x269c7374e338292 0x37d42ec4e379352 0x356c0bb45d98662 0x1b9c5838ba89ab7))) (q (q (w 0x91a583c67b0d02 0x4f428e42478096 0x1d4128826e9beb 0x3c00381329c93) (w 0x4f420b8ac09cd7 0x2b06105898d0a36 0x1444675c12b19d5 0x1af427785369cdf)) (q (w 0x53c18b834e9cef 0x356608f8d589d3f 0x3aae0ad810f0315 0x48c3578d7d1cc9) (w 0x3aee0ff81909afb 0x3af649686a1139d 0x116c1f5857f0a29 0x19142ff4ebf889e)))))) (q (q (q (q (q (w 0x3b0e2b288969d83 0x9aa762c9dd0a41 0x2b4c5f14ec7849a 0x3b2634a86cc95a7) (w 0x3b2e1e982690321 0x48c765808d04e1 0x3b362188cfe9d97 0x1d450b8ec70519)) (q (w 0xc7c6568ebf08ba 0xe241c882150d42 0x1abc19e8343071e 0x3afa763cebd0246) (w 0x2c347664ebf87de 0x115c14682d1049e 0x13b40ad8cad08ba 0x1abc1c483d71d7e))) (q (q (w 0x89c11782111d7a 0x6440fd8a7d04c6 0x3b1c132818d00c6 0x30043814ebf8246) (w 0x18c75f83411b82 0x48c3578265031a 0x117440e4ebf9d8e 0x57c6b981f1195a)) (q (w 0x144c1f58075031a 0x3af41a0831f0d42 0x1abc0918ec70422 0x20767638ebf1d96) (w 0x3af60e681d71081 0x26322aec55d0b7d 0x27762af85a713ba 0x3afe26785770b81)))) (q (q (q (w 0x14ba763c25317dd 0x14ba765c06300ce 0x2ed2766c05900ba 0x14725dac6c1084a) (w 0x1072767c1430b22 0xc444d04ed18f76 0x1a2434e85149343 0x3b560e8817a9da7)) (q (w 0x11942d44ed78286 0x82c05444658b5a 0x2eae1058baa8153 0x1c6a603c20b180d) (w 0x82c002471b8416 0x1c7e105871e800b 0x1ca2628c20b18a1 0x82c39047298416))) (q (q (w 0x1c9e10587268e43 0x1e0a3c0c20b0f01 0x82c3bf47838416 0x1d1e10587468eff) (w 0x289213cc20b04f1 0x82c0854a258416 0x31661058c588217 0x20a23cbc20b0f2d)) (q (w 0x82c73e48298416 0x39f62a185a28417 0x9c276cc041047d 0x242a76dc07504a2) (w 0x3b7651086cd0d6a 0x3b7e0868119128d 0x1de639387790491 0x2892770c7270f01))))) (q (q (q (q (w 0x1472171cc8d05c6 0x26e41af4ee382a6 0xe40d181b69dcb 0x19c2773c009007a) (w 0x1ce2774c2b1054a 0x63a39cc0710e36 0x2a02775c1ef010e 0x356a2a9c5870aa6)) (q (w 0x4c3f34eed8292 0x3bbe4b68017001a 0x3362778c7290895 0x58c2984cd983ca) (w 0x10f2779c4f10d8a 0x36dc0188ef588f2 0x9b277bc3ff1bfa 0x2c7277cc2710066))) (q (q (w 0x3b340c44b1d8426 0x8d42f04efb82be 0x356e0a18d5a846b 0x10bc2fe4efd83a2) (w 0x1efa77fc6c104aa 0x28b2780c58b0b0e 0x28b61ac88d10496 0x292c2b481050fbd)) (q (w 0x295c38247df9362 0x3c1615a80a49e07 0xe941a68a13130d 0x378e1bd8de29e0f) (w 0x2a0a731c6c31cc5 0x4842874f098abe 0x5241a64f0b880e 0xf3c3674f0d861e)))) (q (q (q (w 0x3c3e3cf89c4879f 0x1072788c11b10e5 0x260a20ec7bf0f0e 0x5841af43cf879e) (w 0x63c06c81908f0f 0x3c5636789829e27 0x289278bc6b7162d 0x1acc37e4f198c3a)) (q (w 0x36541ae4f1b8e16 0x273c6be4d9586b6 0x20c0908eba9afb 0xf3c78d89829e3b) (w 0x6421e7c6110c1a 0x1aec37e4f1b8242 0x3b463948ed09e3f 0x3c861a786811b61))) (q (q (w 0x1472791c119030d 0x18c5e74f25829e 0x56c088818c979f 0x3ca60b0818e9e4f) (w 0xfe01f80db07d9 0xa1c4b98a0d0bbd 0x36e307860b0516 0xf0a305cf111125)) (q (w 0x34c44c14a0d86fa 0x14c2788c60f0c1a 0xc6c1ad4f2b94ce 0x25cc35680da9e5b) (w 0xa6414f85d681b7 0x16147848952853f 0xf0c3d587f313be 0x1bec47c839d06fa))))))) (q (q (q (q (q (q (w 0x18343088adb0dfa 0xf3c49286b305b6 0x2c4458a88f892e7 0x157c1e789250d66) (w 0x3cbe4c18ea912a6 0x1aa43528ed90889 0x3b6614084ab0d9a 0x23e406d86031901)) (q (w 0x1fb43d683cb06fa 0x25e416d85af0fee 0x157c1e789251e22 0x9bc10c8ed903b2) (w 0x254c7978873010e 0x1c1c4bf830b1d52 0x2494143828112e6 0x36e4c186b3079e))) (q (q (w 0x260c06d89e312d9 0xdc41bc878281b7 0xd0c08d839892e7 0x25e61458281067e) (w 0x2c424bfc68d06b5 0xdfc5124ed98abe 0x11640b085a29e5f 0x55c5e54f3188ba)) (q (w 0x36c46f4bcb8836 0x3cce0f583c881b7 0x1c12305c1e50c15 0x1dbc3bf4f319e62) (w 0x15643714f358446 0x50c4c64f378daa 0x1a1434a833e9e73 0x16c133825c9e77)))) (q (q (q (w 0x99e0338e1a84bb 0x169a70dc6351449 0x4941cc4f3d9e02 0x2b5435180df0f42) (w 0x98435c831b15b2 0xa2c14386110502 0x98c78883cf0c1e 0x183e06d89830d52)) (q (w 0x25e443981411731 0x98c1e7892505b6 0x94448789830d52 0xdbc07580db0c1e) (w 0x7ac30543398672 0xf3c49283390c17 0x1e8670689828673 0x243c12082db1429))) (q (q (w 0x2494305860f04a2 0x1aa419f830d079e 0x98c3d0896d0672 0x24941d2898301b6) (w 0x183c128890f079e 0x3b241a1433981b6 0x98c4c186a90672 0xb6c5cb426381b6)) (q (w 0x2e1a19cc3cf124a 0x904305c7a31352 0x249413188f901b6 0x7145e7460f879e) (w 0xd24130860f0672 0x23e406d8f11050e 0x1bd4298433984c6 0x183e510868b0f32))))) (q (q (q (q (w 0xce448786b902c2 0x36640c647a19306 0x1ae455b828704ba 0x3c4412887a10862) (w 0x243c06d8e5b08b2 0x3cc212ec9830672 0x184412e835713c6 0x243c35c80db0c1a)) (q (w 0x260c36789830672 0x976757898281b7 0x3b64143c70912d9 0x974353833992a6) (w 0x23e406d88731e2a 0x260c1e7892504c6 0x2a1c78640db91be 0x98e1728a2484bb))) (q (q (w 0x237c74b8ee7047d 0x36c22e86cd0d4a 0x224c140828b072e 0x24941be8723020a) (w 0x2adc4a988f91b76 0x1694229845d0af6 0x1acc55b89530abe 0x1bd44e440db9d46)) (q (w 0xa06345868d147a 0x36e36780db050d 0x1aa4353833911f1 0x36ec49286cf1d5e) (w 0x62a06dc0db10e6 0x27fc1e54287823a 0x186430b8a248517 0xe5e1ce8f0c8673)))) (q (q (q (w 0x3b821e7c0ed18b1 0x16f2068c02901a2 0x155462d445389ae 0x1ca222cc5a90b5a) (w 0x1b9222ec13d028e 0xf0a306c6d706ea 0x394a308c37f05ca 0x3fc719461783d6)) (q (w 0x15945ac46198abe 0x1340258f208f43 0x15439448738292 0x237e0a181769127) (w 0x23e612482790ee9 0xd3a487c12716f5 0x1782492c34d057e 0xe744e24435886a))) (q (q (w 0x25b633b85f092a7 0x3324bcc0811e45 0x270c43249ff8112 0x335a50ac58d02aa) (w 0x269c50a4a878ac6 0x2d660aa8e3695b3 0x17c25bdc2451795 0x632160c2bf0582)) (q (w 0x7c41434b878242 0x2e5e0838720850f 0x303a06dc0db1305 0x55c39449838702) (w 0x1ca420d851e9797 0xc644104c0f88ba 0x125213bc60904ee 0x9dc3df8ac1082e)))))) (q (q (q (q (q (w 0x269c26f80050e42 0x15dc63b4005900a 0x1b5c37242778ade 0x124401187b28633) (w 0x263429e851f02f2 0x137c27f850108d6 0xde410e8334892b 0x335e38685be9583)) (q (w 0xc62719c4d50875 0xecc1ae4ec986e6 0xec4109828c9dcf 0x36c1ae835f075a) (w 0x3c5618d8a689e23 0x122e24584930ca9 0x295a1b1c6bf06c5 0x3c8606d83b3114e))) (q (q (w 0x3c8e2b385590f7d 0x3cc61d083a70efd 0x13fc280846b1af5 0x3d0633d86e29e7f) (w 0x1bfa7a1c6371e3d 0x1cca7a2c6bf0766 0x318a399c195029a 0x2ef41ee414f829e)) (q (w 0xf125dec0db03fe 0x17720d3c1a9034e 0x36c4c841a98b96 0xa3606d828c9323) (w 0x2c3253ac0db14e9 0x36c59a4b0d81b6 0x2b1606d8ac4966b 0x2f02554c0db1551)))) (q (q (q (w 0x36c57a4bc181b6 0x2f5606d8bd495eb 0x295a524c0db1491 0x36c6134a5781b6) (w 0x2e8e06d8ba2984f 0x24e2468c0db11a1 0x36c006493981b6 0x29ee06d8a7a801b)) (q (w 0x2c925d3c0db174d 0x36c0094b2581b6 0x5e06d80168027 0x32fa45cc0db1171) (w 0x36c68c4c6381b6 0x336e06d8cda997f 0x30aa5e9c0db17a5 0x36c6584c2b81b6))) (q (q (w 0x346606d8d889963 0x3862532c0db14c9 0x36c50b4d8981b6 0x386606d8e80942f) (w 0x3c0a740c0db1d49 0x36c58e4ea581b6 0x36e06d8a2c963b 0xcf2516c3151041)) (q (w 0x1b5c5164f039552 0x3d1e00687e8945b 0x1baa7a4c3a30f01 0xea45124bc5978a) (w 0x5c00987e29e97 0x8b47814f4d801a 0x29dc240862e9e07 0xc1426a8675087e))))) (q (q (q (q (w 0x2f363188bcc94ef 0xf8c7a7c38f1321 0x26441ee4f5187c2 0x3d4417682f71552) (w 0x3d4e31f8c049ea3 0x3d1a7aac06b16c5 0x26427a3c0170026 0x3d5e1ee83e305ee)) (q (w 0xcf45ff836f1049 0x5c3da48258d5a 0x285c1f04f59801a 0xeb450b4f5b9322) (w 0x1baa7aec3e307ba 0x19ec1964f5f86fa 0x53c449851e9ec3 0x112c1d28155189e))) (q (q (w 0x1e02449c5930b22 0x21ea7b1c37106f2 0x2342204f658702 0x3da60f982ce9ecf) (w 0x3dae43580ff11e1 0x30b27b6cf610dcd 0x8441a14f6f811a 0x41442f4f71842a)) (q (w 0x3d42582cb0510ae 0x3da27b9c71103f2 0x18542ed4f698236 0x3dd63888f508bb7) (w 0x34a27bbc3f911b1 0xc6c1ca8b3714ae 0x9ba1cac8a70d7e 0x2cd451a4b37844e)))) (q (q (q (w 0x29a251ac3b914ae 0xe4c7ad4d2984a2 0xe2e3888f570716 0x5ea7adc58d11e1) (w 0x1340384f7980da 0x147c0bc81cf07f2 0x1cf40a18177092a 0x1cf626f85011e46)) (q (w 0x1f9a520c15d1481 0xa327bdc10d0232 0x370a7bec2f105f6 0xe9c5124dc38286) (w 0x3e060fc838a9eff 0x3e0e0ff81f31101 0x3e16356822f1635 0xcf44e582271e21))) (q (q (w 0x3e2609b89d89f0f 0x10c424f84a10df5 0x36e52b80da9f17 0x3400b80130031) (w 0x239c44f8f809f1b 0x11ec21f4f8f91e2 0x1df636a877c9f23 0x3cfa50ec2db1439)) (q (w 0x8741964f3f805a 0xbdc1f04f9386f2 0x3d627cac7110766 0xeb41464f598026) (w 0x3e5e18d8e62875b 0x3e66187837d065d 0xa327cdc2bf0491 0x39d46024f9d8496)))))))) (q (q (q (q (q (q (q (w 0x285c1394e75860a 0xeb2738c22f1ce2 0x55447f43ad8762 0x3bc07e87288763) (w 0x3e862458ed09f3f 0x8927d1c1f3041d 0xbb45e042998532 0x7c47d2cf5d17aa)) (q (w 0x15a41c28bd89f4f 0xc6c4424bd99866 0x227c56a88c6910b 0x3e443b4fa98422) (w 0x3841b64fab912e 0x1a1c1138947051a 0x2cd4522833d1316 0xd1c1ad824b04a2))) (q (q (w 0x3eb618d86bf146a 0x2f0c2fe4faf9d22 0x3ece4f188fc9f63 0x19227dacfa91f5e) (w 0x1a8c38284f508ae 0x3ede457804289eb 0x3ebc7ad4fb98bc2 0x295a7ddcfa91f6a)) (q (w 0x1afc1ad826b054e 0x201c4d88c129f7b 0x1c3431885f1130a 0x25f437f87050b92) (w 0x3ef4120825306ae 0x2041168343067a 0x39a44ba831b1096 0x22fc1c08de90d7e)))) (q (q (q (w 0x3ac1dd88971f56 0x16344b84c139c1a 0x173438e84f49f7f 0x22143838c1704a6) (w 0x309c52b8d191d4a 0x1ae43548b49117e 0xc6c7348c131f7e 0xeec075851909ee)) (q (w 0x3ecc7ad44f58b0a 0x3ac7d48fbb09ea 0x1c760c5887689eb 0x10c426484030879) (w 0x8b419e8fbd04a6 0x1464425815d0102 0x165c4198de90636 0x3ac7068fab0b3a))) (q (q (w 0x3d6e4258c26910b 0x112a442c8851825 0x24e4394897d1312 0x185436a89851dc6) (w 0x25141c086eb0dce 0x1fac4d387ed1362 0xfd404681e50b52 0x16a43f689ef09fa)) (q (w 0x40c079856103ca 0x25d444b8fab12e2 0x3ce0758e6909be 0x173435180e507dd) (w 0x295c617835b04a6 0x2d2411688bf184e 0x3cc35c86a915aa 0xc6c7348faf110a))))) (q (q (q (q (w 0x3ed2079c3bb01d6 0x7646a6488581d6 0x157c26f81371827 0x23c40758ee39bd2) (w 0x269c79c4faf910a 0x7ac79cccd50fd6 0x22144788faf10be 0x3ac7d484f501e6)) (q (w 0x3ecc77188f0910b 0x13d40798885160a 0x3732079c0eb1f52 0x227449f44f5826e) (w 0x3c0a442cdf903fe 0x30a45f7884b0496 0x3ac7d689291f56 0xe441ca4dcd8636))) (q (q (w 0x208c4314395834a 0x208e4408c2701f2 0x208c6fcce931551 0xd045a4822d072a) (w 0x373435c86a915aa 0x3ce21cac0eb0636 0x7140f8885f0b1a 0x239c3858f8f1f4a)) (q (w 0x13d627a8ee69047 0x13d46e6c68d0d95 0x221447885610b1a 0x1ae4411887d160a) (w 0x3cc1ca88fd11ce 0x3ce26f80eb1f52 0xd6c02c8b3714ad 0x4944a3825106be)))) (q (q (q (w 0x231c18d8fad0226 0x161461143958d7e 0x20144ec8c1909eb 0x94c1ab87cd12fa) (w 0x3ef42b48ba90482 0x4dc4258081045a 0x1afc463831b09be 0x11cc20b8baa9047)) (q (w 0x30642f986eb057a 0x20e41e381ad035e 0x297c3d68763100a 0x15a45d487d70f9a) (w 0x25f4120839d0b92 0x3e5c5348a3d051e 0x137c1b7882301b6 0x72c46389450636))) (q (q (w 0x3d6a411ce6912ea 0x22164638227045a 0xeec45f88230679 0x251a411c885112e) (w 0x47c087884b1a52 0x12411c31b1046 0x654239801d0836 0x6b40d7851f0dd6)) (q (w 0x16443b189a71072 0x27643eb87cd14be 0x137c2b48ba916c6 0xd244be85c9000b) (w 0x4dc7348975128a 0x3ef42b48f54910b 0x94c7398a57044e 0xc6c26f8137110a)))))) (q (q (q (q (q (w 0x12582c36f118e 0x3e5c4be85c90286 0x25141a4836f160a 0x2212582ce6912ea) (w 0xe046138a571d1a 0xc6c582833d044e 0x225c0ee86bf118e 0x3645d7812e910b)) (q (w 0x2812582c51909ee 0x2ea40028a5f0cee 0x251426f836f0ad2 0xe040024a058286) (w 0x28147c289750b92 0x2c147cb897d0286 0x208c43b81dd110a 0xd244a28395112e))) (q (q (w 0x2eba002ce9101e6 0x5740974395823e 0x3eb2097c0d9000e 0x9445f74823918e) (w 0xc6c4118113128e 0x3e1a411c3911316 0x208c49448858636 0x2fba411c0051d22)) (q (w 0x231c18d8aa90496 0xdb40708884940b 0x92c128828d128e 0x89c11683ad06b6) (w 0x291419e89cb0d0e 0x2216463831b140a 0x3640978395128d 0x24a4442851909ee)))) (q (q (q (w 0xe5674889291852 0xe52442c31b1bf1 0x2762002c0051046 0x278c47843958abe) (w 0x3c22411c9d90abe 0x23c42c6855f1032 0x391240cc4df13c6 0x281627f89ef0fda)) (q (w 0x3cc40c4b058abe 0x208a40cc00511fa 0x32a451e8585026e 0x28ac1d986870d1a) (w 0x23f440c88e70e16 0x9c2002c0f3000a 0x3ce16d82e91b36 0x20ca40cc63b0bf5))) (q (q (w 0x44c6fd48238ade 0x2cde4c5833d04de 0x1c3431f82f11619 0x3afc68b8822975f) (w 0x26ea60cc70d19ae 0x137c2808b5396a6 0x269c4498e829847 0x3a0c3fd8892984f)) (q (w 0x1e9407e89a9134e 0x137c7138cbd0f46 0x1fee0e883a50292 0x90c05582c30f51) (w 0x289416d86311956 0x184c30f8d9f0cda 0x2282055c4d5074a 0x9846118dfb00ce))))) (q (q (q (q (w 0xcf459b80eb0226 0xb0e4c588771226 0x1dfc122806f0e41 0x32ac627814f1dae) (w 0x200c3d6879f0eb6 0x2ac16182190bae 0xe94398897d0b92 0x3da443b81d11226)) (q (w 0x376c5788af68157 0x7dc42a80ab0c6e 0x16142c985911832 0x231c7b989290b9e) (w 0x313a055c4d50e1a 0x1e7c1e48ed71a4a 0x3a0c3f087a30ea2 0x7441d28149131a))) (q (q (w 0x2ac13d8bae8587 0x24a42e789130586 0x3da443b88c71ee6 0x26a43cb841c8157) (w 0x159c1fc8751008a 0x308c4dd8b57128e 0x524075811318d6 0x200a161c5910b26)) (q (w 0x9042eb80f3188a 0xe946908c4f0cfe 0x32942ed40f383a2 0x1e744ca8bed0eb2) (w 0x7440a480f30f36 0xb0c77e40f38c2a 0x3cc10c833d01d6 0xdfc4c580ab130a)))) (q (q (q (w 0x7443fd836f06e6 0x24a47b48877074a 0x231c48987311ee6 0x5546b840ab800a) (w 0xb0e4f58db081e7 0x25c22edc58d1825 0x1f6a336c1371d12 0x263410c89851902)) (q (w 0x7c42c6833d17a6 0x24a41c8816b0236 0x146446381370cda 0x5542ed466d92e2) (w 0x7140e9871c8f2f 0x16344ec8d4d01d6 0x25c42af866d02aa 0x1448984df0156))) (q (q (w 0x7745af8ba88157 0x2ea40ee8b528cdb 0x225c26f8fab10ee 0x105462b87d08e3b) (w 0x137c7308c2d07e6 0x2fcc16747a9811a 0x20d442a8a0703fa 0x185461e86eb05d2)) (q (w 0xe940e587a9130a 0x137c1c0871d02aa 0x1dc238ec8970ad2 0x175411183f51202) (w 0x1bac33b829f0bae 0x29dc4c28615171e 0x1ffc41c851f082a 0x1f4c52f806b134e))))))) (q (q (q (q (q (q (w 0x27645b1806f0f9a 0x3eac43b88551752 0x7140ff820102aa 0x1c7449487111eea) (w 0x231c489873109be 0x225c2b485cf000a 0x37444b8429f8156 0x2ac44b8569053e)) (q (w 0x2ae002891309be 0x137c14fc1d31a99 0x225a38ec58d10ee 0x309a3d4c5691ed2) (w 0x32f43d180fd1352 0xdbc1d281d11c4e 0x244c43b873109be 0x1d6455f84948fa3))) (q (q (w 0x1fee3cd879d13de 0xcfc075830d1a42 0x1ea443b87d1067a 0x1ab448987310ace) (w 0x1ea64b88975045e 0x1d413780671edd 0x3da4451811f128e 0x177a3e8cd1b045e)) (q (w 0x2ffc18e83990566 0x224e11786ad0686 0xb9416f84731755 0xf1c0d781ad0dd6) (w 0x164c3d687631072 0x2fcc4ec87d714be 0xe940e5889301d6 0x137c1b78f69112e)))) (q (q (q (w 0x1f444c289130e62 0x2ff2239c9750776 0xe0441c86eb0c26 0x46c5f9889714be) (w 0x25d426f84731bb2 0x2cf41f9882488e7 0x32f43d280eb1362 0xdbc1d281d11c4e)) (q (w 0x1f464898877045e 0xcf407581d116c1 0x1ea423988770fa2 0x25c44ba822f09be) (w 0x3a22239c91302aa 0x244c23987a982aa 0x3dd2239c0ab000a 0x38923e8c8c703fe))) (q (q (w 0x373c44b48258236 0x1f444b8855f104a 0x231c7b947d189be 0x2d8c0358e70904b) (w 0x3eac2b48f75038a 0x231c26f8825112e 0x1c72412c87712ea 0x1f4441289710abe)) (q (w 0x11cc49480ab12ea 0x2ae002891302aa 0x3532239c2e91879 0xf6238ec137038a) (w 0x2cc45c747d183ea 0x112c5bd8728904b 0x4dc2ed48939312 0x46c59a833c9143))))) (q (q (q (q (w 0x126420984449147 0x2aa4f5ccf9089a 0x1eb440f40ab9d46 0x2cc62b08dd094ef) (w 0xa3259bc0551da1 0xd0419e831d044e 0x269c402889296a7 0x2ebe439817a96bf)) (q (w 0x162c25684171499 0x2ff62af8b6097e7 0x38d2609c70b1241 0x178c60cc5df0802) (w 0x1b345f486911e76 0x17c2611c22f0d52 0x3c622f8c6350486 0x15dc00b46358c36))) (q (q (w 0x294427e4c278ade 0x19c45d827094a3 0x110424c8431000e 0x172452883f3088a) (w 0x23cc26f851911ea 0x297c33b8a9a9177 0x2a6e30a84fd14a2 0x9bc40b82191901)) (q (w 0x11042558b890caa 0x18c454d83f3088a 0x23cc30a88bb188e 0x1c1c47d855f09be) (w 0x1a2435288fd0d9e 0x278c47886b30d9a 0x22ee05588fd011a 0xa7a622c0ab1f65)))) (q (q (q (w 0x137c42f829f8b1a 0x52462288f10abe 0x2ac47288bb10be 0x21cc0bc4005800a) (w 0x19dc41c86e28157 0xfd427e8a5114be 0x1d6c76b48738c3e 0x5e401185009177)) (q (w 0x31160fc8fa494a3 0x3dbc0ff84d514e9 0x15dc4114c579cc2 0x189c20085e09047) (w 0x165c2ce8832994b 0x346e2b4888a9953 0x2c32692c1db16c1 0xe4e5e083930c7e))) (q (q (w 0x212c075893d1225 0x7cc6de818f0322 0x1cf45884b0d811a 0x122c586887701fe) (w 0x269c503881b0a3e 0x20d441b88970eb6 0x2f8c5ec883b105e 0x25141be861509be)) (q (w 0x20e47af4d29800a 0x35c6619856914be 0x297c28f848b0e79 0x1e544d3881b0eb2) (w 0x1cf6197878d0f26 0x19ec43b80ff1622 0xdf44a28d29161a 0x1430a8d71112e)))))) (q (q (q (q (q (w 0xdf45864d2989be 0x37640a188769bb3 0x137c6b888971a52 0x34a64c28615000a) (w 0x15407a81071f41 0xd3c197851f0b92 0x1cd44d388211036 0x20ec41788370f3e)) (q (w 0xc3c30a84df17c6 0xe8c2458f4a9bf3 0x38961a68f930a3e 0x1e7c39a89a7102e) (w 0x159c40187f9132a 0x185426f8cc10baa 0x37e436a8677061e 0x206c7124ea386fa))) (q (q (w 0x20dc3cf8735134e 0xc3c26f883b105e 0x3d7c27d893c9c4b 0x1b5475183f51c4a) (w 0x37e630a837d1bf2 0x1d6c712c1d102ed 0x19ec39e4ea39076 0xdf426f8ea31a66)) (q (w 0x1cf60028b1101fe 0x3a8e4ba870d1a51 0x110422284990861 0x3a8e3848ea29d7f) (w 0x3b5e0a487fb1e19 0x8641f98e491d7d 0x17240468da50baa 0x1dbc79883c68bab)))) (q (q (q (w 0x94139822505b6 0x1d8c19981af0432 0x2c1c3c8861d0f5a 0x15a46b881cb0fae) (w 0x2c3444b81051866 0xdf42e784df011a 0x39263868985000a 0x3b8e11884090bc1)) (q (w 0x32f42c983a11efd 0x1874781c1d11dfa 0x3fc1be89450e7a 0x1458885590ace) (w 0x50c7814f19826e 0x3c6406d828f128a 0x3fc58885670ab2 0x1c344c28e4910ee))) (q (q (w 0x141be88c71d46 0x3c0e4e1832e9c93 0x8c42048fb71dc5 0x24043b882249dc7) (w 0x1e8c196898d0c22 0x1e744d48a4b157e 0x41c43283a50f36 0xc3c1be89450b9e)) (q (w 0x159c49e8985026e 0x2c3443b490186fa 0xdf438689011622 0x244c1878b23112e) (w 0x24067518e49000a 0x7cc10780eb1279 0xc3c591889706fa 0x1d6452f8494841f))))) (q (q (q (q (w 0x268c3c68795134e 0x2514107887701fe 0x244c480815506fa 0x3a8c2e780051c92) (w 0x395475f420f8e12 0x212c0ae82310812 0x3e8c44b4495811a 0x178a480c0eb020a)) (q (w 0x3d7a724c6850d22 0x26c473f832d0ba6 0xc3c2af837d1496 0x157c26f88a09cab) (w 0x3ba42798cc89d47 0xd7437786f30d46 0x173411489470646 0x23449c8edb04e6))) (q (q (w 0x231c35f80db05f6 0x1f2c0f684bc8ddf 0x161c10585a90b4e 0x137c4498b7b1312) (w 0x2cda25ec10701ea 0x147c4c6834f0922 0x3a1c2d347cb89be 0x1c843dd8f0115d6)) (q (w 0x12f43e581570416 0x1fb440380f5020e 0x3954391879b0fb6 0x3a8c3778913061e) (w 0x13dc358897510e6 0xdf44a2832709be 0x157c1dd87190c96 0x25c40028ed910ee)))) (q (q (q (w 0x8ac74b44bd841e 0x1bbe46380db05f6 0x1bbc3ddc7971225 0x157c43b84bd1d46) (w 0x137c38c89711db2 0x12f610783bb000a 0x263432b839d09e9 0x1eb44d38817078e)) (q (w 0x13d640187f9132a 0x39ca2eac5d512d1 0x17541298d310de6 0x7bc42882e909ea) (w 0x1a1c344868d038a 0xdf428c86cd059e 0x18546b8888b0d66 0x222c08c84df000a))) (q (q (w 0x1f9c4b786151ae2 0x3a2400284df12ce 0x1c1c09b815d02b2 0x259c6fc896e89eb) (w 0xc3c3e545d5920e 0x13d475185d4966f 0x12f410781370e0e 0x26e227ac731000a)) (q (w 0x94c73183590de6 0x3dec5e18d989bf3 0x234366818d0d1a 0x25bc30a8d711116) (w 0x1426f84f712ce 0x36626b8c7070d66 0x7640c689f9082a 0x2a0a731c08d0b1a)))))))))) (q (q (q (q (q (q (w 0x20e43f98a838b1a 0x398a74bcf5f1d0f 0x35c42af84df09ee 0x241c0aa85d49ae3) (w 0x35aa2eac731000a 0x26c47af4d6b83da 0x5545418ae90fda 0x17542af80051d12)) (q (w 0x83c27a87071ae2 0x50c39e44f5897a 0x24cc383896f0c2a 0x259c435820f097a) (w 0x3692107c4f5041e 0x37e4139886f0432 0x20fc3fe808b05f2 0x18547af8d6b106a))) (q (q (w 0x3a8c38380db10ea 0x1476c885b0abe 0x1c8462d8f3c8bab 0x224c59b81570416) (w 0xcb42e888210daa 0x3d7c41d882f0e6a 0x1c1c43a86151536 0x1fb440380f5020e)) (q (w 0x3954391879b0fb6 0xdf42ea8861061e 0x21cc0028ed90e62 0x3b6443684df0abe) (w 0x12f400284f5041e 0x13d65e183ec841f 0x27ac24c80350889 0x293c6f145d18862)))) (q (q (q (w 0x3fc2c68efc8bab 0x20fe3528eae8e7b 0x982107c20f097a 0x9cc13784bd858a) (w 0x378c5458f5e9127 0x1c444944a4f8ad2 0x26e47394ae992e2 0x1c24385891c966f)) (q (w 0x2892574c20f15d2 0x31e25e1c5670ab2 0x75c25588550606 0x35344ee8897038a) (w 0x137c425858d1b9e 0x21da6b8c1370abe 0x157c26f8d71053e 0x18c44e84d71826e))) (q (q (w 0x25f421f8e790956 0x147c2e385c9082a 0x2e3c41789a71042 0x269c3e545c78c2a) (w 0xc3c41d882f0f3e 0x1f6c3e5482181ea 0x1bac1948c810f36 0x1854187855f1042)) (q (w 0xca42eb47cb81ea 0x2d7c41787f90dd6 0x21cc30a80f50f96 0x28923e5c4df0abe) (w 0x1ffc2eb821d124a 0x2cbc3e9858b1352 0x1b5c3e584ff13b2 0xfcc2e386770daa))))) (q (q (q (q (w 0x137c30a8a9b10e6 0x14187855f128a 0x10fc25188328b8f 0xfcc3d980a10a72) (w 0xc0c06684fd019e 0x41c42a89ef0b8e 0x12ac25984ad0fb6 0x276444b81c503ae)) (q (w 0x37446a689dd131a 0x137c43b808d0b1a 0x244c4c2855f128a 0x24a409b870f1ae2) (w 0xa7c0028ae9041e 0x2ba409b855f09be 0x714075818a8b8f 0x137c2c68d4d13b2))) (q (q (w 0x21dc2e38ae90abe 0x25e419189468f97 0xecc7738a4103e2 0x2b9448988970d7e) (w 0x21dc3e5858d02aa 0x24a4574800509be 0x28122e3c5c7041e 0x157c3e5c4df01fe)) (q (w 0x171e0028ae90b8e 0x353407581c5059d 0x16342af84df13b2 0x21ce43181371043) (w 0x464086825107d9 0x6347758a731b32 0x2b94440808d1cb6 0x229c26f84f70b1a)))) (q (q (q (w 0x21cc41083b10e0e 0x171c574800510c6 0x1f2c002420f841e 0x1c2c1078ae90abe) (w 0x12e42d7420f8b8e 0x345c21841e983d2 0x25d469489391ede 0x5744b88519092a)) (q (w 0x24a443b884b0102 0x125671e84308763 0x23417d8f6f1272 0xccc6f58f308b8f) (w 0x34a41748b07078e 0x6bc04985c7130a 0x1f5c3d687350ec6 0x7f4619856910aa))) (q (q (w 0x240444b8e6b038a 0xa3c5868e6d1bd2 0x146427b83b101b6 0x231c107832709be) (w 0x21dc4b8800506fa 0x175461943b19252 0x29d473045c7861e 0x225a2eac4d51ede)) (q (w 0xec448985c71bb2 0x25c426f80051252 0x1cac66443b190ee 0xac44a386750646) (w 0x17341398edb0452 0x1bbc49c82fb0d62 0x231c27b86bf01b6 0xc9c26f87bb011a)))))) (q (q (q (w 0x3a8c2af8005041e 0x18543db83fc8d63 0x3d7c083820b0c36 0x27bc4d88e7f09fe) (w 0x3c242ed87ed02a6 0x157c1be84df0b1a 0xec435889850417 0x14494894510ee)) (q (w 0x26c25d80c08763 0x2b0442a804f009a 0x7dc390873f0f92 0x335c79187490f66) (w 0xc4c2c285930a3e 0xcd4197802d1386 0x292c53589a70e8a 0x1d5c2a885670ab2))) (w 0x5dc5b087530ea2 0x137c336889703a2 0x25c407f837d128a 0x13e00281430c96))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,6235476935654773530676),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(23,130868728892618215167950853),(26,108312164221061),(31,7342691439533838475398),(39,41210956348502645762623671475559211033),(48,13825794191),(84,47522051017481406482645613344060481540),(85,6937351691901245574964989965533191),(99,53199193175658590463164552),(104,2150098843603384418180325745795078),(107,130869245464505973024653331),(109,824253301151514774),(121,1540284404713824311),(133,207993875794555023565875363844),(151,7822243731756700311687),(152,954862087519273109),(154,16712081637),(167,1396163717401862163),(181,117659959230615),(182,954848893111279751),(205,75564874335441879278264467),(206,9224371956933029240979),(211,11806335077677747380245),(212,1099008066954502340),(225,10551960984264655446030),(244,12987016787981905371153),(261,34155733464323475093594165),(262,12987016787981436035104),(263,9482387620504831451221),(273,1315079681447600132),(274,1315106069726666756),(282,1062975419295572101),(284,810742502202318980),(285,1026915284316102788),(286,1026919682362613892),(287,1026919682631049348),(291,1324087980348203017),(292,1324114368627269638),(301,74357461319984127709347974),(302,215421214167891416914290016281),(303,1035927981128999046),(304,1035927981531652230),(305,18777495598732707710884520403124232238),(307,1108003719927357575),(315,8302030241949530955840),(316,1769972931565568044),(320,1157559808838525078),(323,959372834039341206),(325,29319919527907518755242016),(326,102266259734690),(329,114859759193963849583009824),(332,1315106070867517444),(334,1878051625705553965),(335,3579082729299630039062),(337,130870204740245898366582796),(348,7261894951168312449307894763348000),(352,13208337187768711503919),(353,2109625644049759195788039638269977),(358,69521167673649411661299865),(359,92919471218836),(369,152464114477142015958780054190553332850734),(396,208914457526331),(405,1866130252360779871084523250941964),(412,2292182188181463838263381710028846),(414,103366241058964),(419,1107989974220185750),(421,11437445232199360462895),(428,104465886920854),(432,2892057),(433,855784546461073558),(453,8301904120816986226845),(457,633898146307331078411427004573),(458,3579091736499086082068),(459,11437841561061196996633),(470,869299743725289634),(472,614076294160367054205125042200),(478,1121523314164293729),(480,240188780329896536974230421536),(487,28317776302989068642130713966038496449290116964356),(501,887298196832829572),(502,896305396087570564),(503,950348591616016516),(504,124804368744580),(509,1459212463857246212),(510,1459221259950268420),(521,1026937276964839556),(526,262474119257666047147430658054),(534,999917328669024391),(536,1035945575865442438),(538,1062975419496824969),(549,15053020595190753755202),(551,923326993851793540),(553,1013431976714305681),(554,932334193106534532),(556,1010265461698437987236542169120),(557,986377388634980484),(558,15089828501747556081668),(559,119860593524899),(562,1585320401457225760),(568,15053034108739421585474),(569,279804977649934889141087240209),(570,126941195970631135958433804),(577,1026937276494618756),(581,13577312604388730724423),(586,77380144821925370580566150),(587,124825649582289029129879566),(606,1035927981732978822),(611,9445746397715132317841),(634,74356280534697629862477956),(647,120960574849172),(651,1396149973036736534),(659,69521167678161807717236870),(663,122060220711062),(666,123709488226454),(670,1531276106215890964),(672,129661795582611912733114394),(681,29319808824936074953621524),(686,1153045214430617760),(702,123160135106716),(705,106389051217826614702506001),(739,3136315823437887479837),(742,15436906723),(744,4665518774183151996083584046792838),(746,9445818456955887550617),(748,257522057164172478927826354196),(749,3579082729299630366742),(752,129757741613220),(755,1108016365720461478),(760,108203030288100962167349295),(763,96718234826099057001496593),(767,130857387475110),(768,9445804949457486725286),(773,1445691218205253670),(774,208914457518133),(775,9482747985448284905622),(776,1441214007528112173),(779,11806353092076257058841),(780,29319919505400515399163929),(786,33853944789819434383802372),(790,131957301805228),(791,130307430383788),(794,279807396018195551250484248622),(804,1080995317645164718),(833,1896082519909613618),(867,140754334720246),(869,16712106177),(871,2097401),(872,1153054010859307228),(878,74357940935341590908985522),(896,140753462083774),(897,963869838073323654),(906,16711950529),(909,1751936540138848260),(910,48664835593099931642683474),(911,1769950938648330244),(912,1787965337157812228),(913,414377898989232148),(914,15237379929192538488851),(915,1823994134176776196),(916,1842008532686258180),(918,1878051626175340564),(919,1121526064957112516),(920,67),(921,129660504256460463630614547),(922,3547445),(923,2398355982999265525792),(924,2435051291319650533380),(926,3579060210200840937497),(928,3318029),(929,3350797),(931,1751958533056086060),(932,14352044320389790793794),(933,14942340130748496445506),(935,13208337187768711176199),(938,3449113),(940,3514649),(941,3547417),(942,3416349),(944,3514653),(945,3547421),(947,2547999),(948,3547423),(950,3219749),(951,3252517),(953,3350821),(955,3252519),(956,30830043577577798159613956),(957,124826092304153396034289690),(958,15385007946422381330458),(959,1783483730447679532),(960,1819512527466643500),(961,1842030525603495980),(962,15385134050509878386741),(963,9076766458802244731033),(965,229254953082957),(967,1265544484197122068),(968,1391662868097105940),(971,3579082729299630366775),(972,1121531010141839510),(975,3547447),(976,1585320401456832537),(980,436896998315532343),(982,3547457),(983,80273342496875),(985,262473514794756239832709087236),(986,92368775725188),(988,1026900988382969956),(990,954843394345042004),(991,14610298737421724516418),(992,864771401797632064),(993,1080944183911415920),(994,981902380337037398),(995,819735405523927094),(999,12580972226334580670496),(1000,7121298999746992775313),(1002,1085494518889906311),(1004,1860038328989687878),(1007,1878047777884643357),(1009,1035908187637710950),(1010,684627416702812184),(1011,1008886589873487968),(1012,810728206269186100),(1015,29319919496375722414645270),(1017,3514721),(1018,657604719426961424),(1021,6308091860250353609142682482032660),(1022,3449189),(1023,3481957),(1026,3383655),(1028,279807698323500495343442067494),(1029,3481959),(1032,29318849472630556088049689),(1033,4169455102501000355844),(1036,9076883578784056729766),(1037,3481969),(1038,8265100717857529208985),(1041,1117016417478754461),(1042,940942028424285317519381332036),(1043,14020556937442922496060),(1044,51177427936563469212387987540404125700),(1045,125908377272456),(1046,1085493419378909320),(1048,18135842874288826065534996),(1049,136354073264332),(1054,7268841412844082880644),(1055,2040037),(1057,3136239255646682480669),(1060,1400667318371532822),(1061,1116993323170717828),(1068,16712081639),(1074,1396163717603188786),(1084,1040455772025577641),(1090,74356059200793093166407842),(1097,8486322021958314688646),(1100,1121513419298078741),(1102,761196308224704645),(1104,5571353610007513546817),(1105,6678505071188846551193),(1106,127008022667411),(1108,9445818464106740195533),(1109,1013406683718885509),(1111,16108069005),(1113,125359158239381),(1115,1121517267924459668),(1116,123710025072775),(1117,1950106471769513992),(1118,1040456870329131143),(1119,1130509071734243476),(1120,1121518367436087446),(1122,990910129817165977),(1128,824256599887724694),(1135,1261055726567235604),(1141,959359089875525766),(1148,32040297616812779986280454),(1159,1031445275242373253),(1162,1387190602873348146),(1163,1396163717603188789),(1174,959366238378991749),(1176,9002835366219214913669),(1178,98966516015165),(1179,77380476935390587122335950),(1181,3210012724991399206932),(1182,3210026235790281318420),(1183,6752319063033396625460),(1184,16712081621),(1185,15680218908594258329636),(1187,136349240836228),(1193,1396220893684228149),(1200,9150584977888808198276),(1206,13208422760010325221414),(1209,15089914069593136472110),(1215,1108020211259728038),(1217,1711434934314868765),(1219,1441187618913443869),(1220,12618036870511105556559),(1221,846776247090651269),(1222,1540282755446382614),(1223,14021056779272367808580),(1224,106115691282594),(1225,1121523313693851712),(1226,3416421),(1227,13171484234767120597040),(1228,1265563178176659478),(1229,28412966809682178847457288),(1230,436896997308571656),(1231,1540284404713701401),(1232,11363577188362718978073),(1233,11363577188362450542617),(1234,118211594543302),(1235,3383639),(1236,3383607),(1237,1265545583842869270),(1238,18740379584583234373206036),(1239,25691961310803128658108438),(1240,3416445),(1241,3121505),(1242,4501491996077509541920),(1243,4501460470880117825568),(1244,130857387319462),(1245,10330568524683647590420),(1246,140753462083795),(1247,26297162157928485549711380),(1248,1265563178176757782),(1249,1540282755446104086),(1250,1396163717401862197),(1251,1531277205459083284),(1252,122060220809366),(1253,135802303979668),(1254,1098995421160833157),(1255,117112082702469),(1257,11363464594523139842073),(1258,13208364209916567396422),(1259,990909030104211609),(1260,3468402264857574031380),(1261,1878034033519509524),(1262,3579091736499086557206),(1263,140754200477909),(1264,1013431976714576032),(1265,2040033),(1266,3449141),(1267,15348127970173423058976),(1268,29319919473864323226796064),(1269,1026937277165666436),(1270,436895897126084628),(1271,3416405),(1272,2892117),(1273,1878030185027371028),(1274,29319661241973535297241117),(1275,1098981675319402643),(1276,29319919527919614859722784),(1277,1040455773166428329),(1278,1108012517094514854),(1279,7674638256168789745806),(1280,19647332235247982129479712),(1281,127008023134358),(1283,3449173),(1284,1866192158128120523177374324523020),(1285,1099002018432434381),(1286,1441187619047645232),(1287,122060220317831),(1288,123709487759495),(1289,2629943),(1290,12618969115633971109943),(1291,869296994543542434),(1292,120960574922900),(1293,11363577185613537116185),(1294,1441256895997812768),(1295,756688860037677108),(1296,16712106167),(1297,1116976830227316788),(1298,262470492037476332793191841836),(1299,140754200223925),(1300,968374537145360519),(1301,140754200461495),(1302,1860040527677186103),(1303,1098995419684708499),(1304,9445818439365111021737),(1305,968383332164452484),(1306,57732960210173972947640468),(1307,1108020212937572502),(1308,136903627292807),(1309,16711688373),(1310,104465887019158),(1311,106115154460822),(1313,1107989974219931795),(1314,1098981675453816980),(1315,13758939272),(1316,105015844151461),(1317,3416373),(1318,29319919505397767626555414),(1319,3984879561627274723357),(1320,841883854657747412419073966085),(1321,117111746961555),(1322,869295345141883030),(1323,105015642783906),(1324,12544222866021097578525),(1325,19647258416744840498020384),(1326,29319845709414273399390228),(1327,3514709),(1328,725165861937872960),(1329,11342733448),(1330,1031448024155627655),(1331,116010759012502),(1332,100617260679318),(1333,15384967400829514850324),(1334,1153027619291521184),(1335,8892402623948336406704),(1336,9445818464105330745541),(1338,9445746390018014355616),(1339,3023169),(1340,9445818439364641104032),(1341,77378373745326065200660625),(1342,869294244422164616),(1343,85837312131222542831747084),(1344,29319919527918515347783700),(1345,1585320401323089985),(1346,1085473624411127944),(1347,1585320400316006417),(1348,1860016886029533206),(1349,3121461),(1350,3121509),(1351,169882734526524),(1352,1711429987586506812),(1353,74357940935342691024781490),(1354,117111746961556),(1355,1445688469291941908),(1356,720660063086346385),(1358,53198639728292136364343429),(1359,106389051217826614903808017),(1360,13960249353),(1361,87971199107217),(1362,140754200461543),(1363,1855518784765788192),(1364,869298644079460514),(1365,1157562007659642944),(1366,3121473),(1367,549492485215731741),(1368,84121766518805),(1369,720662262310830213),(1370,125909249728676),(1371,16712122581),(1372,1387154318989631508),(1373,16712106215),(1374,16711999701),(1375,3514711),(1376,11363649248705133256724),(1377,208923115077724),(1378,9003092097790079762628),(1379,1080994216388403336),(1380,229256362426428),(1381,4501442454832206544928),(1382,4501442453731889610784),(1383,1387141674270367780),(1384,1747442840008957956),(1385,940942028424285317519381069860),(1386,1121496924677243028),(1387,1396149973036736550),(1388,15238406774100727439415),(1389,140754200477877),(1390,75566866777478066511241399),(1391,2810167),(1392,3984933619668022165536),(1393,29319919527907518889558048),(1394,3579091735399373381661),(1395,140754200477925),(1397,1540282755446382662),(1398,19647332235247982129446932),(1399,77380144857956366622785709),(1400,1153054011731607725),(1401,1544788004811014176),(1402,9445818464106672947404),(1403,138000387637410),(1404,4501491978483175751712),(1405,4501491978482571673632),(1406,26297162157928486757777430),(1407,28412966809694825110355993),(1408,1711434936193916973),(1409,8117414155484147056661),(1410,3579060210201981558804),(1411,3394583748519655612436),(1412,14021056770475804819476),(1413,1153027620096827559),(1415,74357940935341591244529842),(1416,414377899324776473),(1417,1711434934784729157),(1418,16712122549),(1419,16712122597),(1420,1531305793096949828),(1421,1098981675453816996),(1422,1040433780048076967),(1423,16711999669),(1424,1031424932129906845),(1425,46732801359901),(1426,869296994543485073),(1427,7084360464602545954841),(1428,73751559406503730701631636),(1429,4501419931885596278804),(1430,4501491993328126410772),(1431,1855542426279256084),(1432,3579060210201981804573),(1433,549492487161815069),(1434,851279847053607069),(1435,1071983717659369638),(1436,176478864769084),(1437,208913383972924),(1438,1878051627853185084),(1439,3023201),(1440,279807093712985204193264795680),(1441,1126035162746306655),(1442,1261038134381191188),(1443,2531609),(1444,1098977826827509908),(1445,11363577184513824161817),(1446,2398324448454615703560),(1447,864776896871931929),(1448,13208364209916567248966),(1449,73751411787511295856885908),(1450,2810165),(1451,26297272838392927807021076),(1452,1860038328989442086),(1453,10330415389651463372805),(1454,1153056210754740407),(1456,27808430166941764950343700),(1457,227806659927586938473215590408),(1458,1396146124410372121),(1459,1445673074249859080),(1460,1445673074249875476),(1461,19647332181193240051105812),(1462,1261089811427696662),(1463,1396151622304055321),(1464,27808503967428858670661652),(1465,19647258394216945212899336),(1466,1031448573777313925),(1467,1540278906014556182),(1468,229256362557532),(1469,108211478896886720403791879),(1470,75566940623001156706558099),(1471,1927591222076416020),(1472,1445708812874547232),(1473,62870046267194771252543621),(1474,720660062952030231),(1475,959350843336884357),(1476,136904701436071),(1477,8117535783463230546077),(1478,1400652473018236948),(1479,1711434936194211932),(1480,1108007568553975958),(1481,1711434936193818669),(1482,19647332212727234408218646),(1483,119989023840511190087385094),(1484,19647258394216945212899348),(1485,1441187618107924505),(1486,1441240395807178812),(1487,13134568226422339821604),(1488,1153054011731583152),(1489,77378373754332164943773841),(1490,1531271707766267929),(1491,9445602263832338890897),(1492,1531270608053313556),(1493,262466865186185465618499870747),(1494,1121530463808921815),(1495,6937351691901245574968838457573383),(1496,9187582035080807628852),(1497,633897844481704544924962390160),(1498,127008694296791),(1499,1108003719121903763),(1500,118210789040275),(1501,1117010917370028164),(1502,633893309312758012337936605332),(1503,1126023616330735799),(1504,869298643609600157),(1505,262471398990104467996261335084),(1506,14020340728922922254373),(1507,633893310382804293647429370012),(1508,74962403673992326500507782),(1509,123615875086332472095555588),(1510,13208945208903181590626),(1511,91819959591047),(1512,9002826357370088792197),(1513,1085473625216401568),(1514,77378373722804218773110941),(1515,1153045214430601376),(1516,4501491989479634149405),(1517,7707583075871918369900481097465876),(1518,85837127803408787548905492),(1519,703178657696796512912180224020),(1520,87971467567237),(1521,1711434936194211900),(1522,87971199107205),(1523,16711999717),(1524,16712081633),(1525,77380513828852892863684768),(1526,15385071003414905454628),(1527,106115154460838),(1528,103366240837765),(1529,34155954870289456265691158),(1530,1108012517093875847),(1531,959382182505652377),(1532,9003042556540749947013),(1533,124807187701924),(1534,29319587441460051418726420),(1535,124806717800596),(1536,968391031027835033),(1537,9445859000898815402159),(1538,1153054011731746992),(1539,386578382959305069783817540949021120692241),(1540,130857387704486),(1541,1013430327111630998),(1542,123709488152726),(1543,8296352310013454361379438493581316),(1544,864795044049420444),(1545,1157562008867749952),(1546,1031423832416747653),(1547,1108016912255041711),(1548,73753330465096332945629348),(1549,1040435979809628310),(1550,127007552766087),(1551,123709488251030),(1552,117659959222405),(1553,1121522216397611177),(1554,9482639885309171630216),(1555,1013431426018943123),(1556,106115154485398),(1557,1085494516742758562),(1558,132506252263560),(1559,1121500773102297223),(1560,1153045214430232671),(1561,1531270608053510173),(1562,103915929854108),(1563,1153056760510529715),(1564,1108016365720871110),(1565,9002970490149545255045),(1566,279804977649934889141087371296),(1567,77380329338910101019656354),(1568,1153058960070918207),(1569,93701196861107062708822038),(1570,77379554359464781218594973),(1571,1121527164602957921),(1572,1121500773102297238),(1573,140754199961781),(1574,16711868629),(1575,1396163717603188774),(1576,262468981064678267941168398340),(1577,27808430103891370167156756),(1578,27808430103891370167140360),(1579,9445818456957498237081),(1580,3456759802610970293228846808983953707041439748),(1581,123314603042287727034376258),(1582,1130538760830238870),(1583,1585320401255964704),(1584,1116998822943662096),(1585,9076883573834039787682),(1586,1396149973036507155),(1587,1261054627055607827),(1588,1117015317564473548),(1589,27808430076882417256439828),(1590,887303695062114436),(1591,936862535100989575),(1592,990910129817165981),(1593,14430126287),(1594,990909030104211589),(1595,981897982156210240),(1596,7674638256169058181253),(1597,125908847075538),(1598,1585320400853270560),(1599,25502244924),(1600,126034686127415642915774500),(1601,25502244956),(1602,208913383784507),(1603,208913383776285),(1604,1126030763626258622),(1605,125908377288852),(1606,277330608654923736974124138512),(1607,127008492937429),(1608,208913383825467),(1609,1153054011261845680),(1610,13134568226422474448964),(1611,130857387704535),(1612,132506655146199),(1613,114861087431616193937047612),(1614,108312969494662),(1615,175926223003680),(1616,75567014351429557481373886),(1617,127008023158934),(1618,132506520756388),(1619,968378385771700374),(1620,136354543165644),(1621,175926222905361),(1622,73752740119739232385466516),(1623,515045020285011064108153372806),(1624,8043748802220791185540),(1625,1589788262325731336),(1626,1108018014988288166),(1627,9076883578784056795311),(1628,118211594346631),(1629,1117025213169180807),(1630,19647332235236435579551764),(1631,7859128224801036189853),(1632,279805884676489628720654983221),(1633,1085494517548196002),(1634,15348159500319019548710),(1635,127008023117960),(1636,136355616866513),(1637,74357129229057802105979026),(1638,9445840982105011241158),(1639,2941239),(1640,15827450544176243048456),(1641,13577312602189506150448),(1642,1585320401457291296),(1644,1585320401457127453),(1645,1085473625552068770),(1646,134153036538019),(1647,1130537659036631188),(1648,869294244891959444),(1649,1080983771162443888),(1650,8276094662233603991440655548694560),(1651,11437445226701466550279),(1652,19647332235249081641074710),(1653,7859209291242790887558),(1654,2292179711696774801765023678332960),(1655,118211795656837),(1656,13758505093),(1657,208914457788507),(1658,508957339790188576),(1659,114362498031751),(1660,1026937276561686660),(1661,1945608371512672288),(1662,132504439890055),(1663,8855446074960102162568),(1664,122609439654024),(1665,13960265861),(1666,1026937277233332422),(1667,5213183447865161893139213985038468),(1668,9002970490152766840979),(1669,132505044287624),(1670,936857587298787463),(1671,13208945174268498190374),(1672,122060220588167),(1673,8523395679379461947524),(1674,68916594074382001775902852),(1675,132506453811407),(1676,9445732865473827405986),(1677,1008892084881170517),(1678,16712106225),(1679,1531270608053313561),(1680,1396151622304153625),(1681,92919873732657),(1682,227806659927573427674333478929),(1683,1585320400517718048),(1685,208923115626588),(1686,14698602694),(1687,1108018014988288198),(1688,136905171460322),(1689,1711434935858372661),(1690,1153045214564835488),(1691,16712106209),(1692,1035950524204638342),(1693,1121513419298078868),(1694,529902416598007909538329698450),(1695,99516540985477),(1696,940942028424267301469389594677),(1697,968374535937269908),(1698,9445818459157528420528),(1699,16711983329),(1700,756690505009897493),(1701,15975623494759893843988),(1702,29319919527919614859411478),(1703,14056855885013754445856),(1704,9076622340863711936647),(1705,9076798001593969991833),(1706,3579091739247731245088),(1707,3579091735397427052573),(1708,815239503753126021),(1709,3468379745756368805908),(1710,81304430810679363213336642),(1711,968382783818088601),(1712,2040049),(1713,111225344855152483302244369),(1714,15089778950056423038980),(1715,7785255666367503343748),(1716,3468280650073100206105),(1717,34156139369260889183625233),(1718,1108020214481346726),(1719,968361891083649159),(1721,87971199090823),(1722,37178048044889095121666070),(1723,29319919527919613383016470),(1724,108864805601361),(1725,30225949706249592599789572),(1726,68916630976864702724112537),(1727,1153058960070656095),(1728,959370086871089300),(1729,9003096601389706944685),(1730,28413151353713248545513494),(1731,756691059329900678),(1732,9187519004480523124904),(1733,1099008066954502308),(1734,1121526065091354820),(1735,1108003720128938134),(1736,815243902068105350),(1737,959366237707739270),(1738,74357424264358147099312296),(1739,1098999269787607236),(1740,1026937276561793160),(1741,16644120592),(1742,1099004217925476562),(1743,1153054011597529264),(1744,1540353673946374166),(1745,1031423832416821381),(1746,13134590746619634556964),(1747,29319919527921814218211350),(1748,436899197472735254),(1749,194071050813500),(1750,14020966698481915109408),(1751,1153054010859307168),(1752,12617964804669589348377),(1753,75566940623003906559590578),(1754,1387141674270367764),(1755,1098999269653364869),(1756,1121517267790217349),(1757,2040001),(1758,761196308493181061),(1759,12986944727638283100185),(1760,9002898420463094104198),(1761,1261055727976554521),(1762,10330613566177009647636),(1763,1441187618577842208),(1764,12544222866020157857817),(1765,1535760461839351828),(1766,16711688371),(1767,3579082729299630071830),(1768,3579082729299630284829),(1769,120960574529669),(1770,1108016365720846543),(1771,15503999183),(1773,1153058959735447774),(1774,1153052361591742654),(1775,1153054010859184318),(1776,127006747459719),(1777,11363577191111095369757),(1778,1040449725517054102),(1779,1067452079008948356),(1780,92919001432212),(1781,1787984030600568836),(1782,125908511531156),(1783,1950094376470724633),(1784,127008962683044),(1785,129757741752484),(1786,12617996332616565071891),(1787,1108003719927685270),(1789,136349240860804),(1790,1098995421161300116),(1791,19647332212729983992594454),(1792,127008023093384),(1793,1121499673456427156),(1794,1153027619291398207),(1795,16712106199),(1796,77379554490089513994952861),(1797,1013427027905642644),(1798,16711950517),(1799,1108007568553951367),(1800,122608030015634),(1801,1026923530653311108),(1802,1121518367436087431),(1803,1153056210285240527),(1804,123709689569415),(1805,18777597050402363529304283675741339692),(1806,138003609215111),(1807,11806208975238779346969),(1808,1013431976714674336),(1809,11363649242107861958661),(1810,1261043631469543444),(1811,1441187618913443865),(1812,968373436022988947),(1813,1098999269652856979),(1814,123708817047688),(1815,125908376780947),(1816,130857387614374),(1817,132506252263620),(1818,131957301805245),(1819,15237433991081509568534),(1820,16711868597),(1821,9187469458837173674137),(1822,140753663287472),(1823,125908377272518),(1824,127007553347720),(1825,11806353092076257116189),(1826,1585320401323089945),(1827,1441205211435089980),(1828,135805055565988),(1829,125908847091925),(1830,1108007568822427798),(1831,8449559153044570308740),(1832,132506252247176),(1833,1441187619047645216),(1835,125908376821907),(1836,87971199107207),(1837,16711983287),(1838,16711852215),(1839,106115154362518),(1842,959366238378950809),(1843,7932924198398115102855),(1844,1031424932129874068),(1845,954862087519248519),(1846,92919471218838),(1847,604181237950603219490953248902),(1848,8449478080004202184840),(1849,1040435979809603750),(1850,5192893615155299808382027172421801),(1851,999919528229519510),(1852,130857387704518),(1853,132506654916774),(1854,1008928926910300366),(1855,1878054376632254524),(1856,8892371100399205482668),(1857,15237433991081979469849),(1858,131957436235919),(1859,1715924790516834369),(1861,4501442454830394376221),(1862,9076838520244908998825),(1863,1031423832416788613),(1864,16711606453),(1865,9076667379610442653865),(1866,9076622340864785719431),(1867,3984933619668491968565),(1868,1441187619047702557),(1869,132506655170775),(1870,1098994319703179412),(1871,1396163716931960851),(1872,74357719556396108056346774),(1874,75566940595977357905723554),(1875,10330307299411780313096),(1876,2040021),(1877,968373436425642131),(1878,1108012517094137991),(1880,16711852225),(1881,792728653515522181),(1882,136905372786914),(1883,16711983297),(1884,3579060210200035459101),(1885,1013416029299310728),(1886,85771571437601),(1887,1035945575193837702),(1888,127006881996966),(1889,136349911621725),(1890,1589822351347335190),(1891,1040437629077045417),(1892,208914457567291),(1893,122060220457095),(1894,122060220211335),(1895,1540281106178916377),(1896,30830486412040401280090116),(1897,1022438075987951764),(1898,1261043631469543432),(1899,17614299400537759427590288122937810964),(1900,436895897461628953),(1902,136905573056566),(1903,1116979029519540358),(1904,262463237744553761983627837444),(1905,8855468572613918392453),(1906,9076870067982288863382),(1908,1085498366040055973),(1910,28412966877248818111520788),(1911,1008926177124515936),(1912,262470492037476332790507159556),(1913,122060220588179),(1914,995408230879887496),(1915,9002970490153370960005),(1916,96768366002309),(1917,8191322730618124664967),(1919,1040455773166313607),(1920,119687567288493311217205314),(1921,846844077627690166491336065044),(1922,1067465272343003277),(1923,2398346975799809384470),(1924,1585320401457291329),(1925,120960574496901),(1926,11437373172956055117849),(1927,1950106471568433205),(1928,9076667379610442629270),(1929,87971199082632),(1930,100617462005910),(1931,16711983319),(1933,959354691828908165),(1934,1013427027099984005),(1935,1153058959534121150),(1936,105015642783808),(1937,14610298739071461736514),(1938,12617996332616565317651),(1939,968391028141875336),(1940,968374535937269896),(1941,9076798001592157913238),(1942,1107989974220185766),(1943,2150158270771006118245676865765422),(1944,1783483730917580844),(1945,11806353092076257017881),(1946,32038674276312695781498884),(1947,208914457780309),(1949,135802303979684),(1951,56494218272293881969218881507607855110),(1952,208914457788467),(1953,1153058959735447742),(1954,1153058958460068023),(1955,981897982156111924),(1956,122105418783589787358388268),(1958,1035947774888738918),(1959,869299744128016546),(1960,9445602259984517972128),(1961,1153054010858930351),(1963,9445602263832808669344),(1964,119860593524904),(1966,77378373745326065670439072),(1967,1711427238203236405),(1968,1387176309222187044),(1969,14905446628856040955950),(1970,92369446248509),(1971,108864805871769),(1973,8264952076524132671509),(1974,14020912655286051184676),(1976,134152566628500),(1979,1026913079722024965),(1980,10330320810210796642311),(1981,8264848494286016135264),(1982,1085469776657326242),(1984,1013416030373167261),(1985,1013398437112578076),(1986,1031427681043259561),(1988,5571340099208631459860),(1989,77380476935385088490266758),(1990,981897982155915292),(1992,1067465824917815432),(1993,11363649248705133297709),(1994,8301904128514305892512),(1996,1387144423049437204),(1997,1324114369768120326),(1998,6863013048721104756898),(1999,15089819494548301324294),(2003,77378373722800370482389145),(2004,100616253898804),(2005,1116978479696093205),(2008,74357461319975881103687815),(2009,15100969012),(2012,72543998668459206308331653)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720617,get4 s2720617 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720617 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x289419785931385 0xe9c1728a4b134e 0x2e643a987510742 0x50c0e88177197a) (w 0x261458885670ab2 0x3fc1be8945009e 0x3b6400289290762 0x13e00289290762)) (q (w 0x25c204dcfa7112d 0x3e22060c87718ae 0xab444b80db020a 0xecc53c83db03e2) (w 0x36e1828877118e 0x225c1a981f11c09 0x27643f081050f3e 0x244c1878155131a))) (q (q (w 0x3042af858d01b6 0x23454282730482 0x1922060c877060a 0x3d1437e8ec70b3a) (w 0x3e541cd8af70642 0x3d7461a86bf0766 0x36e4638327188a 0xe6e27f89f10b4d)) (q (w 0x36c789838b1a79 0x25c40ff8e6d059e 0x231c193851909ee 0x26a06dc877011a) (w 0x231c26f858d15ca 0xb4c1f0409b90ee 0x3d5c18180cd1782 0x12ac25c81c510aa)))) (q (q (q (w 0x37444ee8d4d112e 0x26c489858d02aa 0x261404680db0abe 0x1426f88770182) (w 0x26e02788c7041e 0x225c2b481c716c1 0x36e26586748183 0x3c3a169cb0512e1)) (q (w 0x27645b087d70376 0xe2e07f84df09fe 0x137c06088c71f01 0x26c027814301fe) (w 0x26c07f82d3000a 0x24f2027c00509be 0x5245b0409b86fa 0x13c10786ce8183))) (q (q (w 0x7441d289ae809f 0xb4e3f68a82841f 0xec60f88bc107c5 0x12ee108821304d9) (w 0x3bc230cc58d0c31 0xf22336c41b082e 0x16ba358c1ed05d2 0xbbc14643bf877e)) (q (w 0x1db439d46ef85f2 0x1cee0aa89128e57 0x1cfe122841b15f9 0x358a32bc2df0cad) (w 0xe7c7a4474585d2 0x29ac79f83348edb 0x9ca3dbca4b13de 0x50c71247bb8116))))) (q (q (q (q (w 0x195459f85ac8f93 0x1cfe0ab873e8f97 0xd62410c0d906bd 0xb44324487385a2) (w 0x249631c85fe9203 0x24e620482370bc5 0x17ea49ec08d14c5 0x24f442d49798c8a)) (q (w 0x26be165864890b7 0x301a49ec93d1135 0x17fa4e8c1af012e 0xa644d149dd8842) (w 0x108449242999436 0xa3458e8978924b 0x1b0c77249798d76 0x281631c8dd493e3))) (q (q (w 0x1a250dc1dd1115 0x24fc0c74a4180ee 0x3d8a49fc1ef17c2 0x3a0c3a84a6385be) (w 0x29ce3198e1a94d7 0x31b24f4c1ed13d1 0x121c782403b8076 0x2a6e2cf8e7694f3)) (q (w 0x3a3a496c31b1259 0x1a945524ae58636 0x24e6356893895d3 0x3142582c6c3196d) (w 0x13947674b0d87d2 0x2cfe1f28d7a963b 0x3caa5afc6bf1d49 0xf9c7684c078d8a)))) (q (q (q (w 0x1cce2738732988b 0x2d4a628c0851dc5 0x1abc7374b5399ba 0x2c1e2b48b0698db) (w 0x10723d9c3e50f65 0x1c445de441d87ce 0x18d63028634977b 0x19b219cc6050671)) (q (w 0x504107466d87ce 0x181e3038a72841f 0xe4a2a9c4e50aa5 0xe143ef43938e1e) (w 0xa7e0a1829e8fbf 0x13a539c1ef0321 0x1904339404f8c06 0x74443b46418982))) (q (q (w 0x132425f800c996f 0x337666785f299af 0x1d42694c1dd02ed 0x22cc21e4a899512) (w 0x7ac42b48b38322 0x19fc57e485783ca 0x1ac2161c1490586 0x19fe0f684b91702)) (q (w 0x2eba5c0ce830f45 0x1e9c4d489a70eaa 0xb7c3c14baf8f46 0x2bbc4bc4d3d85ca) (w 0x18dc60449799efa 0x5da604c213042e 0x2706273813d1382 0x20a24ccc99902ed)))))) (q (q (q (q (q (w 0x2b0656083350442 0x16b41b0c36102ed 0x35c60e9858d0286 0x143a6bdc7410f01) (w 0x10445ba8dd5807a 0x37e63948c5a9bb3 0x298e1e28a630791 0x24a2163c2c70519)) (q (w 0xfb443c4e058f92 0x3d8c560487987e2 0x389626b84449c37 0x251a72ac1150fd1) (w 0xa441e54e61822a 0x9721bcc379066a 0x2892731c3a503a2 0xfa428d4e6f88c2))) (q (q (w 0x67400b43e787ce 0xd8c37985fa87d3 0x113422885a286c7 0x1c6c3a681088b47) (w 0x139c79241098e62 0x39de17488448e9b 0x3a2608881210fcd 0x3a3e23b849d0025)) (q (w 0x35f634986951af9 0x36d2751c4eb0a19 0x226a752c177168e 0x3dc418485b90b6) (w 0x3abe187814903be 0x1d4452589a71e05 0x2b62763c1770ea6 0x34c6b44ad99352)))) (q (q (q (w 0x1e3c6e240d3862e 0x1e3e187837b01ee 0x2bf41a7867d19b9 0x376a161c2c30d02) (w 0x5247524cdd8b2e 0x3b3e1da8ddc9ad3 0x3b1a1cbc79f072d 0x5241614ed18286)) (q (w 0x191e3238ece8587 0x4b2767c4bf0b75 0x13242dd4edb81b2 0x2e365c68f0c9dc7) (w 0x1f22772c45f07dd 0x2a0a535c3a514d6 0x26ea773cad90fd6 0xb943b649bb83be))) (q (q (w 0x2f2a775c3cb078a 0x27521f3c3e70e9a 0x10723a6c633082e 0x14e28d851d00a6) (w 0x1ca25e5c4c31c81 0x10fa778c0fb01da 0x17ac2904efd880a 0xfba2f5c9a71c6e)) (q (w 0x17421d4e37801a 0x12dc32a4f03888a 0x3a661bd8e989e0b 0x324e0c0ed1381) (w 0x1482787c4c10996 0x37d278cc1470836 0x7dc22944e789ce 0x1a743498eac88a7))))) (q (q (q (q (w 0x94c3618f2c9beb 0x3cae03a87e69e4b 0x88413c83710659 0x3e4c12487790eea) (w 0x2b5c0a7834d02ae 0x926187879f0e6a 0x9aa796c4a10c91 0x8b445182ef018e)) (q (w 0x21c0f7800b013a 0xbbe2cd852c818f 0x2c142fc8aef0519 0x3c7c34b86d90db6) (w 0xecc38786371856 0x2efc34c82ee95df 0x28dc5104b058d8a 0x1bc42964a378d8a))) (q (q (w 0x1b3c344868b192e 0x243436284251c0e 0x34cc4914f3992be 0x25dc79c89809e7b) (w 0x3ce62cd8c8e92ef 0x584362860f0d9d 0x2e1e0418b868c1f 0x248a60ac12b1829)) (q (w 0x254476c8f3f9b76 0x19227a4c90d1cba 0x14b41dc84a117d2 0x1a1c34586ff0df6) (w 0x1b142cd87091a6e 0x3d2474888f69e97 0x24344c08f4b12d6 0x25de4bb85e912be)))) (q (q (q (w 0x21c27a4c4e90a59 0x183c4c0497792ee 0x183e4af890d12ee 0x30e24bbcf3d11ed) (w 0x1c5c70446398c72 0x3826345852c9873 0x13fa79ecd0307d5 0x3fc0bb4f4b9572)) (q (w 0x15941c28aca9eab 0x316c2d54f5783be 0x163c2d54f5b8f06 0x18544d886ea9ebb) (w 0x4146e58c329ec7 0x1a143488ac49867 0x3da653b86589b97 0xc4e34083130f6d))) (q (q (w 0x25fa3dbcd7b0131 0x165c7a2497f8d0a 0x3dbe20f852c9af7 0x3dba7b9c5991d9d) (w 0x166469a4f6f8b32 0xfac6588e329a6b 0x4c00b800d19c6 0x131e2cc84c69c67)) (q (w 0x38227baca4b1b69 0x1af41774e098d0a 0x3dfe0b38a0285df 0x59a62ec68f18b9) (w 0x8c2824f87800e 0x1fdc3ad80fd02fa 0x3aba7c4c7ed13de 0x10ac73c4eaf870a))))))) (q (q (q (q (q (q (w 0x58c1f54f8f8c86 0x7c0bb4f9582ca 0x106c1614f9782f6 0x1d9c62742c3848a) (w 0x11e023804b0386 0x33a0e1cc910efd 0x2dd2180c4d90602 0x2c323b3c23717fe)) (q (w 0x141427f80490046 0x17ca586c17702fa 0xb7c6464fa1809a 0x58c07442dd85ba) (w 0x62074c4f10646 0x157c2b287bd1716 0x1c4c6254b8b8aa2 0x1bcc74688d28e27))) (q (q (w 0x1b3c344868d1a62 0x234a746c6b90d9a 0x17446cc4dbd9b7a 0x1a344e4835f04a2) (w 0x28843cc86f50d16 0x3a3435c86cf1cb6 0x252a2e8c08d031a 0x1b5431a4fa393c6)) (q (w 0x159464386e71f4b 0x3e9636b8fa49f4f 0x1b3a2e8c5d111a5 0x19e46994fad9556) (w 0x26c44d386350a3a 0x1fb43f583a70742 0xba425c85ad0782 0x7646d4837d0b1a)))) (q (q (q (w 0x15946ba8b328783 0xf0442681ef110e 0x7642c681371256 0x21366de88868783) (w 0x2cce2c686791666 0x2ccc2ed85651099 0x76409b8bf30782 0x3a344a78e9111da)) (q (w 0x5844a48d6112aa 0x17440ac815d0f7a 0x181c32a43c19f5a 0xf061e08fa28ba3) (w 0x21360fc8bc107b9 0x2e320b4c0d902d1 0x2047954b33861e 0x2dc62b48b70971b))) (q (q (w 0x17f25a9caa916a5 0x1b042128213042e 0x167c7a348b19162 0x99c79e4dbd8b42) (w 0x109436088a50876 0x178c6f3872e9d1b 0x15bc22f4de78d4a 0x3cae1d287c69d23)) (q (w 0x1baa748c5771d21 0x399279ec50f0aa2 0x3cf210ac211042a 0x2ad2732c3f30ba6) (w 0x227a10bc2170422 0x15dc7104215842a 0x128c2548ea09c43 0x3d45cb4ea18d7a))))) (q (q (q (q (w 0x3cf627184fe972f 0x170a5ebc57317ad 0x33ca7d1c7110b36 0x544a34cf38aaa) (w 0xc2a7d7c0110016 0x226c13784bb0116 0x84c108827d0c96 0x19dc4a1427d8506)) (q (w 0x26545cf8e228507 0x3eba185c2211496 0x12ee7d786cf0e16 0x2d546d8427d84fa) (w 0x250e2ba850e8cef 0x1baa5aac59b1721 0x79c1e544fb89f6 0x15b422f4b9f85d2))) (q (q (w 0x15b463d4e238ae6 0x251c35b852c9f5f 0x166c13e83ef07da 0x3ed40ec8eee9f6b) (w 0x9f4227845508b6 0x3eee2ac86e69f6f 0x1f1a6ffc30f1bfd 0xf143d189a90a2e)) (q (w 0x341a7dec13706fa 0x341e3548c4b0636 0x46c0f781930369 0x1da47c6857b0382) (w 0x1fdc1b783811802 0x4dc2d48ae302ce 0x1af429685330b0a 0x1fd46838eef1716)))) (q (q (q (w 0xfb41f58b8b0cfe 0x3ed47778fb707de 0x113c22d84551066 0x3ef4299419384fa) (w 0x22643de41b58d7a 0x16a43f2855f197a 0x6d42c2813702c2 0x1eac3f9852d0a66)) (q (w 0x64c3f4837d078a 0x3edc1f783ed07d6 0x20cc7da8eef0d7a 0x9f4227845b08aa) (w 0x33920dac3a50327 0x341c4a3489998be 0xfbc1f681b50f8e 0x185411241b584fa))) (q (q (w 0x26c47cb832d1ebe 0x19ec3b7875b0e6a 0x2b2c79887f70fda 0x8961be8cf50b52) (w 0x14343b7c6a7128d 0x1ebc11285510f8f 0x1ef413e83ef07d6 0x4dc0b087e51db2)) (q (w 0xfb429685330b0a 0x3bbc35e8fb707de 0x116c22784551f6a 0x6d43f4819304fa) (w 0x1c9a0c9c1931e56 0xf8a0dac0ef01fa 0x1432112c3dd1492 0x74c7aa4b8b8d5e)))))) (q (q (q (q (q (w 0x341e33c8b8e99cb 0x11540c98dbb18ed 0x251c13e844f08b6 0x2cb414187d298ef) (w 0x8747b0428389fe 0x1f1a3e9cb930706 0x1f1e13e83ef07d6 0x10ec220808b09b5)) (q (w 0xfb41f5864b165b 0x1ed413e844f08aa 0x15d47b3812c9ddf 0xfb41f585131dde) (w 0x1f1c3da832707de 0x2d9a3b7c27d0ede 0x3fc1be8b9f03ce 0x1c543f287f50f82))) (q (q (w 0x2cb4035808d0116 0x1dbc3de88330882 0xfb41f5864b0f6a 0x9f4227845508b6) (w 0x1ee402787bc8edf 0x16d43f18c231716 0x1b3c55d843b165a 0xfb41f587af0c96)) (q (w 0x116c63b87c507de 0x1aa413e844f08aa 0x1ed44a3876f0fd2 0x16d61ce8d7e809f) (w 0x1dbe34686851d29 0x383a3d7c5991c1d 0x7fc4f047b98b2a 0x1b6c4bc8e788f8b)))) (q (q (q (w 0x376c31b86970db2 0x19e428f47c78e1a 0x9ec1da83988fc7 0x48428947f586ce) (w 0x30a40318bee92f3 0x48c6c04b2d8636 0x1c7e076871e96cf 0xae62e482c10571)) (q (w 0x4111872b00e1 0x3402740018006 0x386400b800399c6 0x17142cb80718992) (w 0x1cae38485bf0aba 0x19de26f86771345 0x2caa611c0ff1da1 0x1e44199867b0d02))) (q (q (w 0x292c4d88f6c8f23 0x30ce1c28c329657 0x15ac5124c7789be 0x35fe2b185ae99c7) (w 0x8f2215c42b0c71 0x18e62868db7080a 0x393a6c0c0411ba9 0x1a9c31c8dd5880a)) (q (w 0x1fb211ecd81047a 0x2d1c0bd46399656 0x2f025a3c149159e 0x375464542f385e6) (w 0x28061be8a009bab 0x2f8a544ca8902f5 0x20dc1968e958cf6 0x369440187ff0e6a))))) (q (q (q (q (w 0x13a469d4eef8c2a 0x3c44190828c9e57 0x3d9e1c18c589ec3 0x3db62bc85710019) (w 0xcd2684c6af1a11 0x342219ac0f7070a 0x1cc21f4d0989da 0x124420e4f8d8852)) (q (w 0xe1c30e86ea8923 0x51c7bc82ea8c3b 0x1e0413c87270f12 0x9e61e583c50576) (w 0xf2a01dc2af0075 0x3932175c38103c2 0x3a5419947898b2a 0x200c3ff8735106e))) (q (q (w 0x224a7bcc6151b4a 0x25e27dac26f04ce 0x15c42884979880e 0x250e08e89429f6f) (w 0x1abc27681170a21 0x19ec3408bd89f7b 0xf406e83ec97b3 0x3f063868c929f7f)) (q (w 0x15fa06dc62b01b5 0x211a315c44d08ae 0x126c26d4fc38116 0x32c420f800c9f8b) (w 0x126c23c8f469963 0x102c7054fc78a86 0x3f2616b80b49c17 0x33a259ccb3905d5)))) (q (q (q (w 0x24d47e5caf90cf6 0x2ecc37e4fcd8c2a 0x3a8e3538ea29767 0x3f3e0af815b0fd1) (w 0x3912691cd231191 0xa327e8ce830fd6 0x1c09642d585aa 0x107c21289369fa7)) (q (w 0x166c69b8e090d0e 0x2aea7eac6b70e12 0xacc16a4fd78d12 0xb561b386750ce6) (w 0x18547ecc6031929 0x157c26f8a809fb7 0x1bf44d783da9fbb 0x137c2af829e935f))) (q (q (w 0x3f865e083de9fbf 0xec60f88a6d0761 0x23f2536c6a71549 0x19e45404aa59b76) (w 0x1a243664fe3936a 0x3f9e35a8c471fcb 0x29ea7f4c4df053d 0x3512179cbd505e6)) (q (w 0x152c3514a7b8996 0x152e06c80dd0a62 0x10aa5eac0e30d45 0x189c0d4442b8d82) (w 0x35161b085ae8353 0x143a254c4a91f91 0x1b146a944398872 0x3f262048ebe9aa7)))))))) (q (q (q (q (q (q (q (w 0xd3c1a687751f35 0x3e6e3878dda8eeb 0x23c24d2c9bd1349 0x12644d24fb39f66) (w 0x1b3c47e4feb893a 0x3fbe35b8f489fdb 0x154455b8fe911d9 0x26245124fe98d72)) (q (w 0x3ecc7f488e49fe3 0x39742bd4fe991fa 0x3ecc2d2847908ae 0x24fa7f9c8fd11ca) (w 0x2adc2be40898112 0x11e426d8089127f 0x23f435c8fb30b4a 0x3fa442f8ff30e0e))) (q (q (w 0x2267f688fd11ca 0x15c447684df0f2d 0x239c0448f470aa2 0x24fc7d98479154a) (w 0x23f47d985a50d66 0x115c55b857a8113 0x169435984790112 0x15ea044c8fd1f66)) (q (w 0x11e422b84991fde 0x3ac5ef83c4927f 0x15c4795887d126a 0x31f447649358aa2) (w 0x1d8c3f985ab126a 0x154441d88390f5a 0x23f455288e703b2 0x2f7e1fa8606926b)))) (q (q (q (w 0x20144ca85ef192a 0x172430187a30f4a 0xe7469183c89fd3 0x17bc12086310e0a) (w 0x2f7c32a4d238be6 0x20144ca8815192a 0x3fa46918603100e 0x180c2e486eb06fe)) (q (w 0x324478b88f30c2a 0x239c38388fb0d6e 0x2f7e47e88e9154a 0x24d45ef8c4d11d9) (w 0x10cc21b842511ea 0x15140ec852d082a 0x24fc7a385390a8e 0x3fb404488ef0d6e))) (q (q (w 0x2a944738fb30b4a 0x15447e3847911fa 0x13ac6ce80898956 0x31ec47945458d56) (w 0x13ac0448615126b 0x1a9c69b493f91da 0x24d6301893497bf 0x20dc32d83bf0dd5)) (q (w 0x26543ff87f3102e 0xfcc3018c951002 0x23c42a2850d11e6 0x24fc47e86a717be) (w 0x23b427580890956 0xb947648606877f 0x205c41b865b0caa 0x180c64a89950ffe))))) (q (q (q (q (w 0x10141f988f30c2a 0x23a447885630a1a 0x13ac29c80890956 0xba44cb45458d4e) (w 0x23cc4238615192a 0x2242558c7b09ae 0x2242758ea307e6 0x13ac0448545126a)) (q (w 0xefe47683bf11fa 0x23f22a2c4b9153d 0x24d6299865b8d6e 0x14da49fc74f19cd) (w 0x14ba1aac6a106aa 0x1dc21e49979962 0x339e0418d66953f 0x3792631c6bd18c5))) (q (q (w 0x58c1af442f885e 0x3bf26b3c6c50646 0x14526cec0790846 0x1aac20284ed022a) (w 0x13a421389348a2b 0x383c5238dbc926b 0x109c49a80590cb6 0x48461d465b89d2)) (q (w 0x30ee62688fc926b 0xfb26f2c1271ca9 0x3fbc70a88c101b2 0x38560078fd29183) (w 0xfe286803f0a9d 0x67272ac6d9126d 0x1a9c2864ea38db2 0xf2c1d38f2e9e8f)))) (q (q (q (w 0x3cbe0f58c9f1e66 0x13a46dc88c1116d 0x3f1e0fb85bc9f67 0x1cd40828ab914b1) (w 0x2ae63f689ef0fee 0x326e4ca89b11935 0x3e562038f951945 0x2edc29980e10365)) (q (w 0x3ec38f41b389e2 0x1c1434d835a8e3f 0x1b6c7be4fd38d7e 0xb1a7bec6730df6) (w 0x32d2163c367054e 0x3a2a65ac6890d0a 0x4fc3904e8b83ca 0x13cc54941398272))) (q (q (w 0x13ce27986dc9527 0x306a1b3c3671489 0x1ab406f836701ca 0x291406c8c1a86cf) (w 0xd9c351836906d6 0x1ab418d85cb0d86 0x177c1598b1a86cf 0x172c12b828d0466)) (q (w 0x95e1b380150d5a 0x1b0c12b831b1041 0x177c159834486d7 0xa32119c6ad0466) (w 0x17ec1b58233182e 0x1b0c00a836704ae 0xfb2119c31b0b96 0x17e410982591272)))))) (q (q (q (q (q (w 0x8cc2e586c30bf6 0x1b0c12c8fb084af 0x1ed212cc31b0b96 0x24e4119825910f2) (w 0x312c46342338b96 0x9f446185df0cba 0x172c12b82330422 0x1ab46c142338d5a)) (q (w 0x96602787c284af 0x1792159c27d1185 0xd9e3568237081e 0xdae18d8b4911a1) (w 0x103e089812504b1 0x2c1a2f2c1d510a1 0x21ea32ecb23020a 0x258a36ec8d31646))) (q (q (w 0x1f0e4aa889518ee 0x3852410c42904b1 0x13ac289850d0ae2 0x15b42b98f5890f3) (w 0x29261908a489647 0x306e1f683eb0881 0x360e1ff84cb0889 0x1bac15d84671449)) (q (w 0x36b464883cb078a 0x3a9e07b8ea69f63 0x8dc1a0831f009d 0x230a7f6c33d0d5a) (w 0x264213ec27d1812 0x1aac6d944bb8976 0x2d5635e8b549187 0xdfc1e182970dc9)))) (q (q (q (w 0x15b42b98832852f 0x52442483509813 0x1c44323484989be 0x28be3578a2e8c8f) (w 0x37926d9c2111f7d 0x15cc7714de58252 0x315e38b8c569dc7 0x3e8a3b3c12b0ecd)) (q (w 0x1b646bd4fa383fe 0x28de0b08a369af7 0x17e2253c4a71d41 0x13bc3dc4ea18d6a) (w 0x3efe2d08fea8f73 0xb52577c6bf15dd 0x57473342d5858e 0x26962d089a49ccf))) (q (q (w 0x38ca32ec3850cb9 0x84c7464e3388be 0xdae7b8836a8427 0x3f4213ac27505b9) (w 0xe0459c42dd8b1a 0x2dc607c8b709673 0xb8a0e4c1c913a1 0x320c7d8427584ea)) (q (w 0x32416480b485c7 0x13547e042c9819e 0x320e324870493a3 0x6a2302c60512ed) (w 0x1b6466e41a98802 0x2f6461949778e1a 0x1afc52b8c3e97b3 0x29c65388af499bb))))) (q (q (q (q (w 0x17ea615cc2b1f81 0x1aec34b8af7058a 0x304613d8c10858b 0x14ee36a853b0dcd) (w 0x9fc142864916bd 0x274e1c289d29d1b 0x1f9a7b8c4090bc5 0x27f27d8c15b02be)) (q (w 0x38aa4fec6c10b96 0x124428e4e2b822a 0x36c60a48db10923 0x8c42088ed30bc5) (w 0xc0c3dd44118d56 0x334666887948f77 0x2bb2769c9eb0861 0x11fc6824fd1861e))) (q (q (w 0x29d47284feb8876 0x3fce2ba8dd294eb 0x3eba7face211961 0x2147594faf89d6) (w 0x2e160758b849d67 0xc22585cc351615 0xf741538bb317d6 0x356a184c3b307c2)) (q (w 0x1c3c64943dd81fe 0x10047c885dc97d7 0x13ac2b689d69927 0x198e3318c969ab7) (w 0x3a7266fc68719bd 0x57c72c4f918d16 0x56c2788c1e9cb3 0x3fe621184429fef)))) (q (q (q (w 0x35fa7fdca8d1b49 0x162c2c3844b18b6 0x4740c8445988b2 0xad4243862e9aff) (w 0x12e40eb85ae890f 0x3ff638686d08c5f 0x2a8a175c2e905d5 0x1d245684fff83f6)) (q (w 0x33de2148cf695a3 0x23b2800c1eb18f9 0x33a261dc55f1876 0x2eba801c373062a) (w 0x2ddc1a64baf8292 0x143a5bbc9a9134e 0x305c6ca440d881a 0x40162508af49b2b))) (q (q (w 0x1e02352c6a51759 0x94c6b65007836a 0x19ec6f74d6d9442 0x157c66a89b50fee) (w 0x37947e64def83b2 0x1a9c2748dfd0cb6 0xe944f188f103b2 0x196e0a08aa511ce)) (q (w 0x180c1228c811989 0x88c47a84150b92 0x1dac3908e010886 0x3bc3a487bf0116) (w 0x163c2c4884701fa 0x37bc33f8c6b19ea 0x23dc32d88ed0abe 0x3c5c479861511d2))))))) (q (q (q (q (q (q (w 0x278c47881d908c2 0x331655288e7074a 0xa9413d826104e1 0x3ed42138403047e) (w 0x380422184450d16 0x379635b808d0d9a 0xd246f28cc510bd 0x163c5124cc59e2e)) (q (w 0x324467985f106fe 0x26c4402847319da 0x23b440b88150abe 0x17243018f471ac6) (w 0x10940c988f509e2 0x185447488f7084e 0xba44f188f103da 0x33b655288e7074a))) (q (q (w 0x23b443e855f1671 0x8240c9865b0366 0x291c046807910be 0x1adc4f188f119da) (w 0x118478b88f30c2a 0x11f423b80890956 0x3314266884705d2 0x3baa0d9caa511ce)) (q (w 0x18cc303874b06fe 0x20146798ec90bde 0x205c40a87ad1362 0x17243018d63103e) (w 0x380422088f5082a 0x7b417481b3010a 0x33142668477108e 0x23c447488f708c2)))) (q (q (q (w 0x185455288e713c6 0x348a0d9cf1711e6 0x86464087a5100e 0x13bc35b83bf1f6a) (w 0x23d436c86030b92 0x23c455288e703b2 0x10444941ed93c6 0x32c46de81ed088a)) (q (w 0xd2444f8415084a 0x1c0d98f1711e6 0x17a444941ed810a 0xefe6de852c8413) (w 0x3223ec6b70d3a 0x11f462386431a5a 0x1104020820911ea 0x23c4003808503da))) (q (q (w 0x7b60d9834913c6 0x3bfc0c984f1077d 0x2a94473842508fa 0x1e40b342098d6e) (w 0x14b467c8fcf01ca 0x39635b8fef0a5e 0x3fa422286b11f85 0x33d480188ed0826)) (q (w 0x1a8c2a880890d4e 0x4dc07186d90a9e 0x14e42778e4d01c2 0x10542138cb10326) (w 0x23d42e68dbd01ca 0x7b40ec83a50412 0x3c5c47986150366 0x278c47888e9113e))))) (q (q (q (q (w 0xd2435b8aa511ce 0x2246b088fa8113 0x278c61d88f08113 0x291c6de8e0881c7) (w 0x3acc7ce40e5810a 0x36f474686ef04e2 0x180c6b5884719e2 0x107c6b088fb0c2a)) (q (w 0x1a244fd88f501ca 0x227c0428a210d0e 0x278c4788aa511ce 0x2244728e5b11e6) (w 0x1bd43cc40e381c6 0x32e43f481631de6 0x239451086cf0d16 0x22646480e30112))) (q (q (w 0x1a7472780331569 0x94c3798bb081c7 0xd2451086cf1ada 0x1c740c640e58d72) (w 0x10543ec41b3859e 0x6cc0758d99165e 0x8fa0d9c4df0abe 0x9c413782a5007a)) (q (w 0x23920f6cd99077a 0x23d407282098f2e 0x239c6b088fb0c06 0x278c478855f154a) (w 0x224477800509be 0x822072c8f711da 0x239c07288f31cb6 0x278c478855f154a)))) (q (q (q (w 0x22447788ed09be 0x2a0a044c8c91d52 0x2b22072c58d1d8a 0x2a0c4fc87ed0cf2) (w 0x1c446bd42098b1a 0xefe2b28dbe877b 0x11f61468af715b9 0x16ba2f7c2df1e5d)) (q (w 0x196e2b2838105c6 0x50c2738f970cd9 0x1bbe2c681d3133e 0x1c7601588130dd5) (w 0x1c447c082f30611 0x1e660f2865a8613 0x39523ecc05b04c1 0x22447e47e988ae))) (q (q (w 0x117e22f8cb08113 0x2f4c044481f8946 0x217e5548088908f 0x39d243ec4d51855) (w 0x11ac589489f89aa 0x224c033844088d7 0x330410c83f304de 0x2242af837d1dde)) (q (w 0x2adc58a89591292 0x180c46a808d13c6 0x256c1a485e90b92 0x224e4b286b3162e) (w 0x20ec16787ad1739 0x157c04686eb03da 0x1c241be895911aa 0x252435486cf0112)))))) (q (q (q (q (q (w 0x224c4ae8abd1576 0x1acc58b895b0c2a 0x4a449c3a512ca 0x2b423d7c7b90f5e) (w 0x172c12b48c98056 0x1aec36c86fe84af 0x15942af888691cb 0x52c0a8810891cf)) (q (w 0x28045768ce90052 0xa32084c3a5061e 0x1684634436986d2 0x10947ca844091d3) (w 0x23be2b9840c91db 0x2b3245fc8bf0111 0x27bc1c28a590cf2 0x23c62af85af0fda))) (q (q (w 0x1fa2479ca3b0111 0x157c27f48f58b3e 0x23ee07f89ec91ef 0x292c4d48f671345) (w 0x138c1fc87530ea2 0x314c7aa83ab0752 0x74c0a08c6b16c2 0x23f62af80ff061e)) (q (w 0x27ca4f6c6891b11 0x3d545fe87530d02 0x2adc4aa49f381fe 0x167c0ce8a3293f7) (w 0x15d42df4a3b8db2 0x11b43124a5983f2 0x1af42cf8e4c8c4b 0xe142b48a8e9507)))) (q (q (q (w 0x28662b98a18954b 0x396412c4aa98246 0x962564cd3f1d56 0x108c21d4acd9ae6) (w 0x43c0ad8de895bb 0x229427882cc9627 0x39b45f282590646 0x1112166c1611cb2)) (q (w 0x101c26488ef0062 0x5940b18258973b 0x2f4e6dd89849763 0x3d82615c59b19b9) (w 0x1b1465383591616 0x3d242c04b0b875a 0x115c20f85991ee6 0xbfc06d4c3b889a))) (q (q (w 0x100c0418e5085ff 0x31a65f88088988f 0x33162e185430b89 0x33b61f583ed0875) (w 0x33c602d805906b1 0x58c5dc87891961 0x18345124bb98d8a 0x373c0e68d548c1b)) (q (w 0x14de65885369a47 0xf6a6b1c03108a9 0x2ab469942f585ea 0x3da41e54d6b941a) (w 0x36261b889a09adb 0x219a279c4f3002d 0x18e42d443c18782 0x21d476c89548c73))))) (q (q (q (q (w 0x36fe07f89c69b7b 0x2bec3d2867b13b5 0x379633d8d3293b7 0x28f2700c59711c9) (w 0xacc41e82590646 0x17ec37986ce907b 0x94c35a868912fe 0x2da65b48f328de7)) (q (w 0x1482379c6f31441 0x1bc47044af395e6 0x109455d86cf1fce 0x39b637989071cab) (w 0x3b743548e970111 0x2f9c48486150bd2 0x244473689050abe 0x1bcc6dd890711fe))) (q (q (w 0x39b455e89029cdb 0x13a379c9e30de6 0x26d2736cdd31c56 0x381a73ac6d50b0e) (w 0x2c7c04449ed93da 0x37966f2832e9c0f 0x42a184c1f90611 0x5dc4c686791d16)) (q (w 0x1fdc3ad8d4d1f2e 0x16a43f589a709ce 0x1bcc4704eb383d6 0x3b7639484589d8b) (w 0x3cce70486f10d9d 0x35cc0ac807b009d 0x13e0f7818b0322 0x1b3c3858e971199)))) (q (q (q (w 0x185455e88d30abe 0x1bcc5f388d911aa 0x3a5e7038e551d8a 0x18544ca89b115a5) (w 0x278c74b88d695a7 0x15bc00646f38de6 0x135453a4e978aee 0x3b1656d808894eb)) (q (w 0x1bca7a3cb150111 0x27bc16946f39ac2 0x1d640558db085a7 0x159c2ac89a9134e) (w 0x268c588878d0f2a 0xdf426f814901fe 0x292c3d28e268157 0x3d261be8db51b63))) (q (q (w 0x196a6d8cdb11345 0x45c1a2465b8a76 0xd945124f61863e 0x26544d888249ecf) (w 0x1a9c6cb48258c2a 0x2240948ce09b2f 0x22045a78b7099c3 0x22430c8992969f)) (q (w 0x10324c9c6f3163e 0x9e2206c00d1eda 0xf2c148878308b2 0x1fcc3d1832d18fe) (w 0x26a452589b10eb2 0x3b40f5879b0f3a 0x1b9a13cc37d01f6 0x1f8c3c18d3308e2))))))))) (q (q (q (q (q (q (q (q (w 0x162c4d889a718fe 0x266c3a987510522 0x1540bd8b4716e6 0x9e41a787790096) (w 0xdf412e83a3073e 0xc3c0f581490e62 0x1bcc4c980fb01da 0x2b643a8425d8bd2)) (q (w 0x97437981491b8a 0x1eac149425d9326 0xdfc3a987591362 0xa4e1cf900284f3) (w 0x1b3c3838797124d 0x36ec37984df0abe 0x11c442c89fa88e3 0xba44f444718d6a))) (q (q (w 0x17fc74784428ef3 0xb6c32c49938882 0x27ee55e886693d3 0x2dc61be81d90211) (w 0x1db40ab80290e4d 0x3a7c196832f1f26 0x1e7c39a8ad7069e 0x33a21a7c30f0e62)) (q (w 0x31fe0e2876d874a 0x7b40c682cf026e 0x252c1878327011a 0x2adc5f386cf0e12) (w 0x1bcc35a837d13f6 0x2e4c30641ed9c0e 0x2adc0f68fac8c1b 0x21644b741ed8d6a)))) (q (q (q (w 0x55463f49fb93c6 0x2f644458f7b059e 0x22445e830f06fa 0x21ac2e78615163e) (w 0x22f60f684df0de6 0x247445e8be712cd 0x278c4fd8dbb12b2 0x21644498962917b)) (q (w 0x6ca449c6f31236 0x247c30a808d0b1a 0x2f9c37984710f52 0x7b46dd889309ee) (w 0x2e5c78041b3917a 0x36ec3d4886288e3 0x21a445e81ed0de6 0x224e71c81b38366))) (q (q (w 0x3f5245ec55f03d9 0x22f443589fb90b2 0x27ec0d948bd8366 0x2e4e3d68e46963f) (w 0xdf458f886b1076 0x21d25ecc8930112 0x3634436861510b2 0x2e4c3eb84fd07e6)) (q (w 0x3d7c37386130cf2 0xdf458f886b17b2 0x7b44498089117a 0x3e1a0f6c6f3074a) (w 0xdf452d44fd8012 0x86401e8191038a 0x20477c826f05b6 0x14c45c4815b04b2))))) (q (q (q (q (w 0x3ad469886f10a5a 0x1a2c379830f0d6a 0x2aec3448eff0d9e 0x6cc449808903da) (w 0x6ce72a81b283db 0x7b436787091239 0x6ce367870b0366 0x235a0f6c15f04b1)) (q (w 0x22f638a88938366 0x377252dc1b310b9 0xe944664b1f8c86 0x2e2645e81b30de6) (w 0x6cc4498be911c1 0x7b60f68d129727 0x2c8c74b8d4911a5 0x3bec26385bf0f6a))) (q (q (w 0x2354075859b1fee 0x71439a8249065e 0x2be441d8e7705be 0xc3c3988be31ad6) (w 0x92630a88dd06fa 0xcbc16f805101a1 0x184456b834d065a 0x1eb43cf87350786)) (q (w 0x1461be830f0e62 0x234c0f98a4f10f5 0x3d7c2a88a6d0e56 0x92436b80511076) (w 0x17a446e88d90c2a 0x2241878ae90c96 0x1bcc35a870915b6 0x224c0d98b891726)))) (q (q (q (w 0x6cc45e88cd14b6 0x7b40ad8d1280a3 0x7b60d988cc81a3 0xe447558bf11599) (w 0x9260f88a7d0236 0x2352196c34913d9 0x3d3c5d143c38366 0x36ec0f644c7974e)) (q (w 0x18462758fb683db 0x185464d8e6515a5 0x2fd460e48939362 0x296e7018088917b) (w 0x18544d88bc51901 0x5546744a6d8abe 0xc3c1be83a503b2 0x7b41e18e0714fb))) (q (q (w 0x64a028c6f300a2 0x3aac08d8d591ae6 0x1440d9832c8327 0x64c04440518de6) (w 0x1334222419383de 0x3a5c61383ec8367 0xcb666b8d0283db 0x132425f8e191c6d)) (q (w 0x10a45fa84408787 0x2b4e0068ee4959b 0x264e02c80631325 0x31d40958d811d39) (w 0x2b6e7b288cc95af 0x33406482a9014d 0xe0098002814f 0xaa62bb8c270ade)))))) (q (q (q (q (q (w 0x3f1a001c0170005 0x50476a44d189a2 0x2c8e16d8b9495d3 0x369a569c01315a5) (w 0x31aa2abc5870aae 0x150c0014b89874a 0x1e3e0a0878e9727 0x13ca1b8c37115d9)) (q (w 0x2ac48e44f3864a 0x2ae4a5895912d6 0x246c5d1ced91291 0x2ac703805104ba) (w 0x381c02886f30bd2 0x3a843308d0484bb 0x1c2098acc8cc3 0x1b3c33084da959b))) (q (q (w 0x3a84682849d0116 0x2aec3538acd04b6 0x1ad4379834917ce 0x247bf825c84b7) (w 0xd246dd825b19f2 0x1a2c02881710de6 0x2f9c55d86a7159a 0x12c47c425b8d6a)) (q (w 0x1d6c28b8179057e 0xe0c1ba87e10f3e 0x137c33b851f15fa 0x25ac4a5814901fe) (w 0x97215fc30f12b2 0x18647d685178776 0x381c20a8425057e 0x19862f486f300a2)))) (q (q (q (w 0x252476c8dbb1235 0x105421282bf0cc2 0x17a455d86a704b6 0x3f9402886f31c0e) (w 0x395412e425b8d6a 0x9766dd86b5156e 0x28920d9c08b0365 0x12c452589b10fa6)) (q (w 0x2bec6b687a50daa 0x25bc30a82e9173e 0xdf44b5873110b2 0xafe02881e71c0e) (w 0xe8c15f86311a61 0x21440f38ce90526 0x24741ff837d0366 0x381c18785e90156))) (q (q (w 0x2f9c4b3825b08c2 0x14412e89590292 0x2aea055cdbb0de6 0x2ac2128c971e66) (w 0x27b428b40ab9fae 0x2ac3798349156e 0x2ac6dd88cd0d6a 0x3bb42da89ac8157)) (q (w 0x385c13b872b038a 0x192c69b87090d0e 0x22040a480ff0d6a 0x2ac18784df1866) (w 0x381c02886f31232 0x6cc5f489268367 0x1bca0d9c0ab1236 0x381c1be80511cc6))))) (q (q (q (q (w 0x96c6d8894884b7 0x1bcc70381b306fa 0x2ac4fd8abd00a2 0x2d12028c0ab0e2a) (w 0x2ae4e987950eb2 0x37fa0d9c36118f9 0x7ac0a0825b874a 0x1b945458db484bb)) (q (w 0xafe1ce8b3284ef 0x1bec226849d178d 0x261a1b0c7e9126e 0xcba24ec7df0f4a) (w 0x292c4d88c9b09f6 0x181c24589d489f7 0x3b2479b85671786 0x145e30186150dd6))) (q (q (w 0x16d62e486031981 0x13ea330c5751c55 0x13ee30a89b11d2a 0x3fe233bc5511621) (w 0x3f6235ac0031c32 0x1c6ea46f387e6 0x1a4c6738b151d7e 0x395c20280511a76)) (q (w 0x3ac04d8a1e8e2b 0x226c72d88cb0e2a 0x3afa04dc51911a6 0xaac11a4715880e) (w 0x1cae35e87e8846b 0x2221c8c3910111 0x3e469244c7898e 0x165c3f447d389be)))) (q (q (q (w 0x3a9242cc0510d66 0x23e60e380f7070a 0x24da4f6c39d1275 0x1a2c3438c730b36) (w 0x1c9c3b8829893f7 0x1dc63858ba68533 0x90c2f88ccf16c9 0xfe411085d89577)) (q (w 0x11e42138a9e87f3 0x13a4656850d11d6 0x26ec42e45d987fe 0x169a4ddc0eb143e) (w 0x2a5254fc4ad0b16 0x2b240444abd823a 0x28fe1918a3e9593 0x2b3634386990a25))) (q (q (w 0x401a57ec4c91eb1 0x238a5a2c243048a 0x14ec1714ba79b76 0x3bdc5db87b485c7) (w 0x3bd229dc4e91bfa 0xffc29d850d00b2 0x31cc35e8f591b1e 0x3b8229dcd2d09d2)) (q (w 0x140c37582a1004e 0x26c40a5834b14fe 0x3c1c4d4875d13de 0x19e436b87a30f4a) (w 0x1145578e430cf6 0x1aa469b87b511ae 0x233c044810f023e 0x236c1d280eb11ba))))))) (q (q (q (q (q (q (w 0x72c56d88e300a2 0x21ec2b48ba7119a 0x21ec56d81cb1fa2 0x2e9c46683a501d6) (w 0x2ede0af8a108543 0x1e945db8e4711ad 0x24ec19788d51496 0x361c044830f06fa)) (q (w 0xe9407582a10236 0x31aa150cba7119a 0x1ee457e4bb78abe 0x3efc10780891b22) (w 0x166c35e87090b76 0x19b45738f76841f 0x53c26f8b570a02 0x1c2410788db11aa))) (q (q (w 0x26a447180510d66 0x15442ac856713de 0x5dc63587530ea2 0x2edc46b814111ba) (w 0xe94150885d03a2 0x53e0758ba7119a 0x53c43d856918d5 0x3ac150885d03a2)) (q (w 0x53e5d388cd074a 0x53c4698bdf11c5 0xa860948088841f 0x1ee64668adb06fa) (w 0xe9407581411979 0x233410788d703b2 0x2e9c0a788d30f72 0x1e947ba8a1e95fb)))) (q (q (q (w 0x1ee457e83c510ba 0x234c10788d703b2 0x2e9c46683a5029e 0x37dc7ac414f81d6) (w 0xd3409b820f9506 0x235427486bd1bfa 0x1abc1d2814f10ca 0x285446a48658112)) (q (w 0x19ec3738551118a 0x2244d389a910ca 0x157c584486590ba 0x26c44f7886511a6) (w 0x238a432ca4b1b6a 0x292c6da80891c1a 0x235c1d283c50f4a 0xf143d187a510ca))) (q (q (w 0x38e40444865874a 0x2bf671c8b26942b 0x2c9e4698dbb0abe 0x354024801d0e71) (w 0x29fc0d6817702fa 0x17ba06ac75b0ec6 0x14f43ac8a250f56 0x157c0f58cf5161a)) (q (w 0x232c1d28ae28a7b 0x1a2c49b8a2b0b0a 0x23340ec80510d32 0x13c46545ef9b76) (w 0x2b8c14583a51cee 0x13e6dd88cd03b2 0x4dc465830f0ed9 0x13c2c285311aa6))))) (q (q (q (q (w 0x21ec07581d90bde 0x2241be865d0e46 0x1adc6dd88cd144e 0x39fa2f7c55f11c2) (w 0x163c2c489b10e3a 0x21941e28ae30f4a 0x23341d2855f03b2 0xdf40c9471d9b76)) (q (w 0x19fc422871d15b6 0x157c6dd88cd074a 0x19c293419390ba 0x5846a98c070a5e) (w 0x1b746c3804e8a4f 0xc34350826706fa 0xd1c1ae83590112 0x58429385850dea))) (q (q (w 0x233402881931196 0x234c2af86b71b76 0x11342f7804f90ba 0x21746b088d311c2) (w 0x4742ec4193964e 0x13a46fe84510b4a 0x2eaa186c1930d4e 0x7ac67a83cb05be)) (q (w 0x23042c285ab095a 0x1e043a080990036 0x2e7c1e5836505be 0x6b439687a50c2e) (w 0x21ec3b087f314fe 0x15442bc8b7f19ea 0x237446783ff1b2e 0x1ee407584611136)))) (q (q (q (w 0x7ac35384e91bfa 0x14ea228cdbb119a 0x11440448d93084e 0x13a46fe830d10ba) (w 0x358447081930d4e 0x1e9c3aa87c88327 0xc3646a8dbb119a 0x28943fb858b0f41)) (q (w 0x26ec2ab875b04f2 0x30bc4658149073e 0xf141e5839d0576 0x21ec42b8565061a) (w 0x287c0948d9310ba 0x237446780eb0f72 0x13dc46a8dbb119a 0x2a5443d42798112))) (q (q (w 0xdae1b588ca861b 0x2c52228c1370292 0x2243538dfd0d26 0x149e230819304f2) (w 0x4f4780801d0e41 0x5f43d08a7f028e 0x1d4c3f6876102ee 0x159407b872d16fe)) (q (w 0xc4415d8ff0827b 0x155430b83cb0d02 0x269c3d5832f06f2 0x1d443ac8a4b0e5a) (w 0x51e0f5837d0ea6 0x21ec54a80eb11be 0x237446781eb027a 0xdf4230805111b6)))))) (q (q (q (q (q (w 0x3d9a2abcdbb119a 0xaec2c3858b052a 0xf2c66c8a7f035a 0x1e943f68761078a) (w 0xdf42b2872d16fe 0x176455e887a8bb3 0x233423088dd119e 0x155e2ab885d1b76)) (q (w 0x36ec466837d0411 0x1b542c38e8a8bdf 0x3c408085ef0cda 0x14446d88dd0aca) (w 0x3ac1868dbb119a 0x76446a855708c2 0x64c6dd88cd0a4e 0x36ec0ec88cc81e3))) (q (q (w 0x1e5c09b836a861b 0x1aa46dd88cd0bb6 0x157c26f836b8112 0x235407888d30a4f) (w 0x1cfc23845578326 0x2b2c36a866c88e3 0x3d4083858d0412 0x23742ab837d0e46)) (q (w 0x236c2308dbb119a 0x3c4469855f00a2 0x826186819311aa 0x36ec46682d3138d) (w 0x222169c8d50abe 0x3ac16945578236 0x19fe1be87228bdf 0x3c446985ef0411)))) (q (q (q (w 0x196c66c40f18326 0x46c43d8adb03ca 0x20e44c4867f0112 0x297c3d689a70fda) (w 0x271c3eb87cd13de 0x236c46784df0abe 0x3ac6dd88cd00a2 0x16bc23481ae8237)) (q (w 0x1cb45bf87ed0ec2 0x21ec2b281e50bb2 0x234c50f87b9023a 0x233446e88cf0236) (w 0x3d6208dc0eb1b76 0x383c0af8df70b3e 0x64e46984e911d6 0x2a0c7ac85a10859))) (q (q (w 0x47c08787b502be 0x64c2af867f0112 0x233408d88d50d6e 0x46e07580f11b76) (w 0x2a0c7ac85a1132d 0x123429e41939136 0x358464885a911c2 0x118c4f789b10fee)) (q (w 0x5dc0d987530eb6 0x233c0c9813718a6 0x36ec46681eb11ba 0x217407580f10abe) (w 0x6fc7ad41938236 0xf2c0d682e5074e 0x1d844708617193e 0x2dfc68e87a50fda))))) (q (q (q (q (w 0x15fc2a885390e5a 0x2240938db910f6 0x3640b28d930f6a 0x3ac2d288dd119e) (w 0x13a435388cd03d6 0x53c4658dbb0f72 0x64c46980f110ba 0x234c274820f0236)) (q (w 0x64e07886b70326 0x3b1c1ce8c490111 0x53c2c68cbd1196 0x235446681eb0286) (w 0x3ac16988d30f72 0x35441d414f9b76 0x1e943f68799150e 0x159409e872d0892))) (q (q (w 0x11a413c40d583d6 0x159406a81af0b5e 0x23340f588dd119e 0xb4c46987b911aa) (w 0x1d4c3ae8dbb01d6 0x1cb206ac75b0fee 0x51e3a981470ac6 0x4a422380d510f5)) (q (w 0x233c0a3808904f2 0x233402888db11ba 0xb4c46987b911aa 0x53a06acdbb01d6) (w 0x3ac06a8177026e 0x64c6dd88cd03d6 0x2b8206ac11b10ba 0x96a08dc4b30c36)))) (q (q (q (w 0x28dc29788cb026e 0x226c7ac8cb10b42 0x23d2094cdbb119a 0x217450a8129009e) (w 0x3c418686b700a2 0x2bf2027cd6111c2 0x234c2af804f1b76 0x2a0c5ea87b4809f)) (q (w 0x17347ac84270db2 0x37b463984070a76 0x1adc078805109d2 0x3540278f2b0d4e) (w 0x4a637689de809f 0x7ac2d488bb0fed 0x2334035807710ba 0x127c22185851b76))) (q (q (w 0xc7c044414f8936 0x1a8c3018cc10327 0x1acc68e812911c2 0x17243538dbb119a) (w 0x53c3da805111b6 0x340c21d83f30a0e 0x14471f88d90b9a 0x127c2a8804f11aa)) (q (w 0x3c42a18f590936 0x144434986cc81e3 0x374c3da41298d4e 0x1b542aa8aca829f) (w 0x35407881288413 0x18e41488f3081e3 0xdf40ec8ae30516 0x137c2ed8153172e)))))))) (q (q (q (q (q (q (q (w 0x233c107c55f0cfe 0x16146dd88cd11ba 0x234c26f855f06d6 0x13c46a80d501e2) (w 0x26c6be8ab681e3 0x234c0448dbb119a 0x106c75942798a4e 0xa2e2c681d915e6)) (q (w 0x114414585510251 0x149c469827910ba 0x236c46780890d52 0x4a66dd88cd00a2) (w 0xfcc46c86031a81 0x3474287882711c2 0x1f6c4ca89b1047a 0x15442b1866d0a42))) (q (q (w 0xc9c02888db11ba 0x3ec07682090d4e 0x36ec466837d1d8e 0x8f46aa829e847b) (w 0x234c1be81d90286 0x233c46e858d041e 0x1c1211ecdbb119a 0x1a64350839d1b2a)) (q (w 0xfcc3d28513078a 0x180c4658cc11126 0x23644708a7d0b92 0xdf40ec809b1a3a) (w 0x8f442e86b30d4e 0x1634094820f11a6 0x36ec466805111b6 0x53a04dc8cf11ba)))) (q (q (q (w 0x1a8427688cb1aa2 0x1594288887b0212 0x8f442e809b0aa2 0x83c46986a70d66) (w 0x7642c6812906fa 0x36ec46688dd119e 0xb947648a248137 0x1ffc1e582b9106e)) (q (w 0x224c64a87a5100e 0x2b82094c6030c2a 0x26a0a7c61f096a 0x35402788d501e2) (w 0x79433d8aec809f 0x23ba04dc37b155e 0x1c447df40d58242 0x20ec58440f19f46))) (q (q (w 0x36460f420f8fae 0x6f4694423d81be 0x6b43ad87ad078a 0x9e61c081dd0ec6) (w 0x15a41078763035d 0x89e11380888517 0x222148c33f0111 0xd1c04442b98686)) (q (w 0xc361a0808885a7 0x22218fc3890111 0x48c044433f871e 0xd061a280888247) (w 0x22219ec33d0111 0xc9c09643439316 0x4960928088825b 0x222099c3270265))))) (q (q (q (q (w 0x43c04441138226 0x45e08b8088821f 0x22208fc11f0111 0x1aa4044412b8256) (w 0xd1e3578088868b 0x2221b5c6ad0111 0xc6c044422d845a 0xcde19b80888637)) (q (w 0x22218ec31d0111 0x8bc0444389871a 0x8de11b8088845f 0x8fa11cc3270471) (w 0xcec044423f864e 0xe364eb80888677 0x2221c7cb1b0111 0x2b540444447966a))) (q (q (w 0x114662580888893 0x22224fcc290111 0x3004044450797ee 0x14ee5a480888a4f) (w 0x22229ecb290111 0x2f4404445d99792 0x18e65fd80888bdf 0x30d232dcbff0111)) (q (w 0x1c0c04446a9864e 0x1abe65380888d5b 0x22236eca450111 0x32fc04446ed939e) (w 0x1c0e69f80888deb 0x22238ecc710111 0x370404447239642 0x1d7671480888e83)))) (q (q (q (w 0x2223cbcda30111 0xc9c7274799944e 0x1ee667780888f6b 0x222413ce690111) (w 0x272c0444845918a 0x21ee636808890cb 0x22240ec81d0111 0x3564044489b9d56)) (q (w 0x231667580889183 0x4c2465c3271cd5 0x24b40444131864e 0x233e79d8088919b) (w 0x222469cae50111 0x3c5404448d9977a 0x23761938f6a91b7 0x222442c8850111))) (q (q (w 0x3e1404448df9ce2 0x23ae7a8808891c3 0x222477ca350111 0x27dc04448a39146) (w 0x24e649c8088925b 0x2224c5cb670111 0x31c04449bb9e4a 0x1d9e3b38088818f)) (q (w 0x379a4e5cb530111 0x1c4c04449cf864e 0x275e1938eda8e27 0x2224fbcfbd0111) (w 0x34240444a159716 0x289e5178088943f 0x1812515cb2d0111 0xd9c0444605864e)))))) (q (q (q (q (q (w 0x21e6193887886cf 0x3852207c40f0111 0x3fb40444a2f864e 0x28de60a8088946b) (w 0x222119c2330111 0x337c0444a459ab6 0x38e19380e294fb 0x222565cf910111)) (q (w 0x3d8404449319262 0xc9e1938dd495ab 0x22256dcb130111 0x95c0444aa99552) (w 0x926124808884af 0x222536ca6d0111 0x1a045a5408995ae 0x140601180210a02))) (q (q (w 0x2b5e2768df507dd 0x2b964ab8051129d 0x2e9a12dc15504b5 0x172c7b84afd98ae) (w 0x15c42bc80029613 0x68c70887e89627 0x2c5609d87268347 0x21da58dc08b1795)) (q (w 0x1a745624b2193c6 0x10143558b279916 0x2b2c3764b299432 0x24401c81af01ee) (w 0x10f201cc0c9014e 0x2c6c251897d0de6 0x225c4ba89850072 0xe417588548073)))) (q (q (q (w 0x1eb43b187fd11c6 0x3024375883b106a 0x185450c85bd0aa2 0x7741c0898512ea) (w 0xbaa01cc929112e 0x225c1c088930f4a 0x94c1b140a79252 0x38407386891226)) (q (w 0x1b642a785111cc6 0x251c56b89f70b76 0x238c2038c091066 0x32a42228bcb19ee) (w 0x3ce44b286bb1432 0x338a073c9290702 0x1d3464f821d0582 0x3dc7bc8e991982))) (q (q (w 0x14444b0834712ca 0x14e427583f3080e 0x286460488330a1e 0x17240ee89451302) (w 0x1e947138913100e 0xe044be86031126 0x156c09442c19252 0x1ffc41b86eb0ad6)) (q (w 0x7741c086151fb2 0x3e2c34385128253 0x108c20f84a1137a 0xfcc287843d0b72) (w 0x1afc16084890252 0x224c3d28e271226 0x80c073897d0c06 0x260459082b30072))))) (q (q (q (q (w 0x28646548985128a 0x225c1c08b2912ea 0x2dc6cd40399252 0x19ec4e989f6816f) (w 0x26c437586e50aa2 0x251c17587a51496 0x2154471808500f2 0xe044ba8615016e)) (q (w 0x35b205bc929112e 0x1a244be8e790c62 0x29c21985110c06 0x215428784eb05d2) (w 0x12fc26b8c091066 0x77405b80390956 0x286459088970702 0x261459489750c2a))) (q (q (w 0x3ab422d40399252 0x1a246eb883307d2 0x25f435d8ad70a22 0x1e9436989951fb2) (w 0x18545cf8afb11c6 0x79c28783f31ba6 0x25f2053c92905d2 0x18544ca8fd9117a)) (q (w 0x2dc3d28b9e816f 0x1844349869d0786 0xd1c4fb85111cda 0x215428783f3014e) (w 0x2864654857508a6 0x1a8418640a79252 0xdf41a38511016f 0xe42ba80a706de)))) (q (q (q (w 0x25d459082b31252 0x27b201cc9851652 0x259437f838501ee 0xbbc4898685068e) (w 0x13ac6bd84330a22 0x20cc28785bb0db2 0x32a452c88971812 0x722053c7111432)) (q (w 0x36d41d587950ec2 0x39e1c280f71666 0x39e07389cb11c5 0x191c24489451302) (w 0x1b72094c20110aa 0x20dc374836f070a 0x1b4c4be8fd90ffe 0x244c1d98f45163e))) (q (q (w 0x18541f985090252 0x170c7678551112e 0x29c61d8965097e 0x28646548a5912ea) (w 0x128421d41298e22 0xacc0948acd0df6 0x1c4405384bf130a 0x2592094ca191952)) (q (w 0x1afc35e891301ce 0x80442a81290d0a 0x3b3c32385c30aa2 0x225c0538489097e) (w 0x32a401c871114b2 0x2c841598981128a 0x1a8a01ccb291432 0xe2053c6db063a))))))) (q (q (q (q (q (w 0x12fc038403997be 0x28941fa882480e3 0x18544d88f371786 0x384031825881cf) (w 0xc6c169835b0686 0x4a615986bf11de 0x251a160cc170c91 0x4a41a1896501d2)) (q (w 0x18c3018447000a 0xb4c1ad897d0496 0x1afc477831b1376 0x164c289810566) (w 0x79c17489db173d 0x2a2c28b40e986fa 0x3bbc10e867b065e 0x180c27d8817100e))) (q (q (w 0x91c7d0412986fa 0x1dfc3a7877702e6 0x20ec39a89a11582 0xb7c09482771a66) (w 0x172407f86150796 0x1d4c3d28eef043a 0xdf430184fb100e 0xc741c483408253)) (q (w 0x9de5098b6e848f 0x24ea175c5490341 0x1caa197c105070a 0x170c6d78071176a) (w 0x196c2f143438b36 0x1fd41e982d886c7 0x375a142c2850732 0x1094360852d0d3a)))) (q (q (q (w 0xe0c10e8eee8713 0xf0e2b1811a8733 0x1d640a08aa102e5 0x77c18789d30f2a) (w 0x109c6fd843c8867 0x10cc08b87b9128e 0x142c075896508f2 0x20ca219c96511d2)) (q (w 0x398225fc54308f2 0x36ac2a245099ba6 0x13344c288550c2a 0x159454188e91992) (w 0x1c2289c3850b0a 0x25c228bc5951ca2 0x142444b85170a26 0x21ec725850f12ea))) (q (q (w 0x13a4463852b097e 0x144e220841f084e 0x145e64a8a8d17b5 0x379229cc4e918e5) (w 0x3ff22a4ca4b1362 0x45422745bd8b36 0x166c77946479ba6 0x16f45ce82588dbb)) (q (w 0x1bb627486dd1972 0x67c22284d51d19 0x143c2ca854f0062 0x36dc203800d0d0e) (w 0x1b147b7800b1fe6 0x1bce37686dd09d2 0x9644a386a71759 0x1b742748cb90de6))))) (q (q (q (q (w 0x38cc32580028dbb 0x3dbc37686dd176a 0x363a36ec4e90d8a 0x59a376c4271a1a) (w 0x1b7406c82591e16 0x282c34286ed1432 0x2d5426483ff09d2 0x44442d83ec8ddb)) (q (w 0x1bb2379c1711e16 0xfc00b46ed8b7a 0x4b429a852f002a 0x1a143478db713ae) (w 0x14ca01fc6ed09d2 0x1ebc0b3878908be 0x302c009445f9ede 0x117a347c4270a6a))) (q (q (w 0x1b74274845f8d7a 0xfc726472b8dda 0x36429a80170b2a 0x1cac376800f13ee) (w 0x363c0c08440807f 0x13a43d786f307d6 0x216c0888f0b0dda 0x57c347418182e2)) (q (w 0x604342850d07d6 0x5c4785811110b6 0x117a0c0c6ed09d2 0x13a40c0803f022a) (w 0x251a01fc6ed0dba 0x1ebc2878407116e 0x13a401f85110d0a 0x3842a741818dda)))) (q (w 0x60400b85951c9a 0x144434286871ede 0xfe27486ed007e 0x15cc2b68539002d) (w 0x3b346b14181807e 0x249a22fc50b087a 0x14e4001459597a6 0x1a3e01f85730ada)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1918659562391637983241),(1,131956026753228),(2,5030631848239063201683580606128180),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(23,130868728892618215167950853),(26,108312164221061),(28,1080987619922477204),(29,108312969576589),(31,123709823836373),(35,28412966787176825094217735),(39,16711483489),(40,2040039),(41,6936846558568276579038940627583052),(48,13825794191),(56,131956496613585),(68,1098999269652734004),(77,3578961118363849564180),(83,9076897086833086128180),(84,47522051017481406482645613344060481540),(85,16624685599770539865612308),(91,1098994320172810292),(96,227807264501402406704774324244),(99,6235706646177697013812),(104,72544072572557129944342660),(105,3468280650071422443539),(106,1013427027905290373),(107,130869245464505973024653331),(109,1153054009516753069),(113,69218862436280205311025205),(114,3579082729298825060374),(115,567609765519758759037375278585479487143980),(116,34156139193596309963702289),(120,1013428127551463577),(121,1540284404713824311),(132,207993573858369639870999265304),(133,207993875794555023565875363844),(135,84122639949876),(137,86321663205428),(139,117107988783156),(141,4169401060404916355104),(143,84122639835188),(145,117108257234996),(146,86321663090740),(148,18777495630926100387808584994692268057),(149,117107988668468),(150,5756068780064155664437),(151,7822243731756700311687),(152,954848893111279669),(153,7822122130718134927413),(154,16712081637),(156,1787965337627713540),(158,17614238553306228389475875065365241881),(163,382494994779407358908464291239632392364052),(167,30528956027993187256893457),(180,963853893275656326),(181,117659959230615),(182,954848893111279751),(192,123709488275603),(201,12013690932),(205,75564874335441879278264467),(206,9224371956933029240979),(209,77380329334410899170222226),(211,11806335077677747380245),(212,1099010815733571789),(217,29319587432452852163985428),(218,14942245541958624911366),(225,119697676144776449953742892),(228,47189744013587044282383003896950980625),(244,12987016787981905371153),(246,68010231742054406217244806),(260,436900847008841760),(261,34155733464323475093594165),(262,12987016787981436035104),(263,1945605622263676948),(265,8523364151436378431641),(266,117108928356404),(267,15369674915),(273,1315079681447600132),(274,9445602263833949544608),(275,95119098552372),(278,92919806599220),(279,125905424130100),(281,127008962437172),(282,1031432078687051909),(283,125905155432500),(284,774711505958502453),(285,1026915284316102788),(286,123709487751315),(287,1026915284114505781),(291,9002853371271070253108),(292,8855405535413878857780),(299,1085494519158644788),(300,131951194325124),(301,391848905400557600),(302,436884901674262553),(303,1035927981128999046),(304,1035927981531652230),(305,18777495598732707710884520403124232238),(307,1108003719927357575),(314,18611342099260499994968268333807779889),(315,1445691218205130777),(316,15975294734734264049684),(318,1892515),(320,1157559808838525078),(321,267426484283608800526548107284),(322,589316586901952938285009698958),(323,959372834039341206),(325,3136216726102398369804),(326,102266259734690),(328,1098981675118133300),(329,292766415063351318),(331,14020966714974589665325),(332,51177306289149382257757807293560307716),(334,1878051625705553965),(335,436899747228958745),(336,117108525670452),(337,130870204740245898366582796),(340,1080987620459790493),(345,1966243),(348,1098976176620339252),(351,57729417890313586323169300),(352,74357793419941843433873586),(353,3837386685925652897799),(354,9261337508718981775522),(355,105016045478050),(356,62871743399174749788635270),(358,1080982120351137945),(359,92919471218836),(361,1107989974219931700),(362,9445818447611515347106),(366,3579082729298288107545),(369,63144820406093088244263744185708281888),(373,121508518396059),(375,123709488251078),(377,77378373722796522057474193),(378,9445818439365111021743),(383,1153054009516892333),(384,8892109854234201129096),(388,74357793356871106141896861),(389,126034501659974902866935813),(390,1098981675118002228),(393,8458012418422712550114701357514758),(396,208914457526331),(397,12282388532),(398,12550823988),(399,106115557187636),(403,8449568144848514482229),(405,1866130252360779871084523250941964),(406,123709689479301),(407,3210116308882340356125),(410,1387137824704405529),(411,103915862663220),(412,279807395833728110513388732462),(413,134702859329588),(414,103365100077108),(415,106115557072948),(416,9002857882567748780084),(417,140752589611168),(418,16712114228),(419,16443416628),(421,11437445232199360462895),(423,8782545832198088765692615363829798),(426,74357129229051205103542439),(428,104465886920854),(432,5192915902912263698074644973781148),(433,9003042540048075620404),(435,8707894651364148551732),(436,1130507421997170850),(437,16443547700),(440,19647332230744382502076436),(444,96725429056282854917668884),(452,127008492937423),(453,27808503967441504933453846),(454,990909030103982132),(455,1098981675453677620),(456,106115556941876),(457,72846193216377663075401885),(458,3579091736499086082068),(459,15975740603193746694169),(460,508963389520125997),(461,29319919527918515348176916),(470,869299743725289634),(472,9445602257235269099673),(478,123709756547255),(479,1585320400517308441),(480,1121512867729408024),(481,508960089374687264),(487,28317776302989068642130713966038496449290116964356),(494,3468379745757778149401),(499,123625283051928447866822660),(500,75566055071188231870718099),(501,887298196832829572),(502,896305396087570564),(503,950348591616016516),(504,124804368744580),(508,257522057164249040121491521541),(509,1459212463857246212),(510,1459221259950268420),(518,8043739796118229385349),(519,1080950232232017972),(520,8449599694786327117957),(521,1026937276964839556),(526,32040297760945562395926534),(533,1085494519158989007),(534,999917328669024391),(535,1040449725516660871),(536,1035945575865442438),(537,41210591393907884544121750026686013465),(538,1062975419496824969),(540,990909030036832393),(547,851275997957562420),(548,1121496923536261172),(549,15053020595190753755202),(551,923326993851793540),(552,140754199961652),(553,1013431976714281105),(554,932334193106534532),(556,1010265461698437987236072407072),(557,986377388634980484),(558,15089828501747556081668),(559,36890559827932422359630224124053463186),(562,1585320401457225760),(565,208915397189701),(568,9683596967740300872745380916173842785266185945109),(569,279804977649934889141087240209),(570,126941195970631135958433804),(574,604184562976222496841069330594),(577,1026937276494618756),(579,15906668685),(581,13577312604388730724423),(584,56826647007790112698964401252586405894),(586,77380144821925370580566150),(587,124825649582289029129879566),(590,3136239259495443111965),(591,106115154231348),(595,968387732090044559),(596,16040190086),(605,12953575596),(606,1035927981732978822),(607,1117015317967151310),(611,9445602249538553389108),(616,8302034753246612136081),(627,1540282755445891091),(633,74357940935334443680751763),(634,74356280534697629862477956),(637,126034686127415642110263349),(638,100065759912069),(640,841892317138354110433968857093),(643,959382182505422900),(644,9150575969586484781190),(647,120960574849172),(649,74961629032354915192176776),(650,1031445275242373267),(651,2190757759856118276640972260999188),(659,968391031027605556),(663,122060220711062),(666,123709488226454),(667,609133602755144512689226924182),(668,14430150863),(669,1098976177224319028),(670,73751559406502079957729332),(672,129661795582611912733114394),(674,106389641527148872808505361),(676,15385070981971676930068),(677,609140252142318315476731732115),(681,3579078225700204052500),(683,86321931657268),(686,1153045214430617760),(702,123160135106716),(705,106389051217826614702506001),(714,16107044928),(721,123160269340877),(730,34155954888306602816315445),(734,132506252443863),(739,3136315823437887479837),(742,15436906723),(744,500914421643819640010504582637496452988972),(746,9445818456955887550617),(748,74962403673992324487102516),(749,3579082729299630366742),(752,129757741613220),(754,1008885487811174433),(755,1108016365720461478),(757,124825465155388385798840342),(759,9002812836675132104756),(760,108203030288100962167349295),(763,96718234826099057001496593),(767,130857387475110),(768,9445804949457486725286),(770,1711473419705212981),(771,279808000370424893023302664236),(773,1445691218205253670),(774,517249470738941896732370571442872218198062),(775,7181353014),(776,1098998719897116820),(779,11806353092076257058841),(780,3579060210200169848857),(782,1711429986982141981),(786,4132561619850535206916),(789,123160135065756),(790,131957301805228),(791,1585329197751697425),(794,34156176199688194714189870),(796,124807187562548),(800,1153054009650970799),(803,66498779315106999467942022),(804,1080995317645164718),(811,111225344864161882050142255),(813,124805576818740),(814,5704687645),(816,1099002018432000147),(817,8892371099301170520241),(822,262474421489161483201370275844),(827,995342251255570457),(831,414377899324776468),(833,1896082519909613618),(839,131956496589013),(850,1121528813736173783),(852,103915594154037),(854,963868736682508340),(855,968378385771446324),(856,11806425167262682431505),(858,8855450585157201887367),(867,140754334720246),(869,16712106177),(871,2097401),(872,1153054010859307228),(887,6937277362911205783909408464011289),(890,7859114711802325475380),(896,140753462083774),(897,87971198967860),(905,1121528813467394100),(906,8486466161333767291013),(909,1751936540138848260),(910,990910129816969268),(911,14499438108649850052614),(912,1787965337157812228),(913,1031424931592904756),(914,15237379929192538488851),(915,1823994134176776196),(916,1842008532686258180),(918,1878051626175340564),(919,1121526064957112516),(920,67),(921,15827698255900113534995),(922,3547445),(923,2398355982999265525792),(924,2435051291319650533380),(925,136351656370199),(926,3579060210200840937497),(927,3800421137435417001991),(928,9002898420460879396916),(929,3350797),(930,111225344855152483302383633),(931,1751958533056086060),(932,14352044320389790793794),(933,14942340130748496445506),(934,108203030288100962368938063),(938,3449113),(940,3514649),(941,3547417),(942,968358592548855860),(944,3514653),(945,3547421),(947,125908376657972),(948,3547423),(950,2398346975799809409046),(951,1103482525362364551),(952,9187347846800405168273),(953,3350821),(954,118486167762956760960385030),(956,34155733495845923638968337),(957,124826092304153396034289690),(958,15385007946422381330458),(959,1783483730447679532),(960,1819512527466643500),(961,1842030525603495980),(962,15385134050509878386741),(963,9076766458802244731033),(964,1108009218089869462),(965,229254953082957),(967,3578961114515558866969),(968,3394583748519789887508),(971,1031422181739896884),(972,140754200223796),(975,3547447),(976,1585320401456832537),(980,436896998315532343),(982,3547457),(985,32040223973969267557703684),(986,8449559153043764707381),(987,262466260059102798556430442500),(988,118211795263540),(989,106114214822033),(990,954843394345042004),(991,14610298737421724516418),(992,864771401797632064),(993,72543445338190188596600882),(994,1013431976714576025),(995,8892371098751884140706),(996,1261055728781828116),(997,279807698323500492044639010848),(999,12580972226334580670496),(1000,7121298999746992775313),(1001,27808503967427209403219985),(1002,1085494518889906311),(1004,1035927981531652233),(1007,229253879078941),(1009,1540298698364862486),(1010,684627416702812184),(1011,1008886589873487968),(1012,9445840983204455760091),(1015,29319919496375722414645270),(1017,3514721),(1021,6308091860250353609142682482032660),(1022,3449189),(1023,3481957),(1026,3383655),(1028,279807698323500495343442067494),(1029,3481959),(1032,29318849472630556088049689),(1033,4169455102501000355844),(1036,9076883578784056729766),(1037,3481969),(1038,8265100717856723771444),(1039,981902929958592655),(1040,1080990917517787268),(1041,1117016417478754461),(1042,15385093521413042307140),(1043,1031424931324395572),(1044,51177427936563469212387987540404125700),(1045,125908377272456),(1046,1085493419378909320),(1048,18135842874288826065534996),(1049,136354073264332),(1054,72542818049827336828797060),(1055,2040037),(1057,3136239255646682480669),(1058,990910129816936500),(1059,1085473623941316660),(1060,26297272838396777641328665),(1061,1116993323170717828),(1062,77379554359468629844836509),(1067,702645111263600673),(1068,1153058409912475867),(1069,1335320),(1071,869298643609600052),(1074,135802303709236),(1081,1076464776828543126),(1084,73752555629771147411775541),(1085,66498779337645338905329716),(1086,1085494518890373282),(1090,74356059200793092361044020),(1097,126038375674395365970059324),(1100,8276094662233603991440655213150240),(1101,968361891083739188),(1102,761196308224704645),(1103,633898146381262183639578845353),(1104,5571353610007513546817),(1105,6420205617060791918644),(1106,127008022667411),(1108,9445818464106740195533),(1109,1013406683718885509),(1111,16108069005),(1112,15503482966),(1113,68916926115772027462951048),(1115,1121517267924459668),(1116,123710025072775),(1117,1950106471769513992),(1119,1130509070056456244),(1120,720660062750679092),(1121,75566940564456010818404530),(1122,7859209280796557885492),(1124,262470492258846274375257702421),(1125,954848892909838389),(1126,959367337286344756),(1127,135802303840308),(1128,824256599887724694),(1129,1031424930250530868),(1132,68009198643301143620517940),(1133,100616455241780),(1134,8264825944947502260245),(1135,8449478073406662443060),(1136,1031427681043161140),(1138,1153048513099817150),(1139,116558702321757),(1140,136354408882380),(1141,9445602253386978426932),(1142,8523364153083968110728),(1144,3579051200252001648669),(1145,16711688244),(1146,9445840983204455735511),(1147,1531277205324840980),(1148,247727118509875222),(1149,436895897126084633),(1150,2150190464164125849736980071882777),(1152,1080995317645164711),(1159,1031445275242373253),(1162,1387190602873348146),(1163,1396163717603188789),(1170,132506654990502),(1174,1098981673708707892),(1176,9002835359620735737908),(1178,9002970490149880799365),(1179,77380476935390587122335950),(1180,125909249073204),(1182,1335449),(1183,886458763716739102561779728391),(1184,16712081621),(1185,1013427027301343385),(1187,136349240836228),(1193,1396220893684228149),(1206,13208422760010325221414),(1209,15089914069593136472110),(1211,132506655138011),(1212,1098995421160874117),(1215,134702926586022),(1217,1711434934314868765),(1219,1441187618913443869),(1220,12618036870511105556559),(1221,959370086669557812),(1222,1540282755446382614),(1223,14021056779272367808580),(1224,106115691282594),(1225,1040451373978804359),(1226,3416421),(1227,8191336271656999207062),(1228,28412966809682178847457300),(1229,28412966809682178847457288),(1230,436896997308571656),(1231,1540284404713701401),(1233,11363577188362450542617),(1234,1153052360920654022),(1235,3383639),(1236,3383607),(1237,1265545583842869270),(1238,18740379584583234373206036),(1239,5192915902912263698064197666980028),(1240,3416445),(1241,3121505),(1242,4501491996077509541920),(1243,4501460470880117825568),(1244,130857387319462),(1246,140753462083795),(1247,26297162157928485549711380),(1248,3468379728164182761491),(1249,1540282755446104086),(1250,1396163717401862197),(1251,1531277205459083284),(1252,122060220809366),(1254,1098995421160833157),(1255,75264081897717704300724277),(1256,132506655137968),(1257,1387137825643929625),(1258,13208364209916567396422),(1259,5756068781163868618805),(1260,3468402264857574031380),(1262,130857387548838),(1263,140754200477909),(1264,1013431976714576032),(1265,2040033),(1266,3449141),(1267,15348127970173423058976),(1268,13577600837514064396368),(1269,1026937277165666436),(1271,3416405),(1272,1071983717189468310),(1273,29319587310857861718024214),(1274,29319661241973535297241117),(1275,120960574447668),(1276,29319919527919614859722784),(1277,77380329356934397818577111),(1278,127008962699430),(1279,7674638256168789745806),(1280,2398355981899552555040),(1281,127008023134358),(1282,1108018014988288207),(1283,3449173),(1284,1866192158128120523177374324523020),(1286,1441187619047645232),(1287,122060220317831),(1288,123709487759495),(1290,990909030104334388),(1291,869296994543542434),(1292,123709353992340),(1293,8264843959344669401113),(1294,1441256895997812768),(1295,117111142899764),(1296,16712106167),(1297,1116976830227316788),(1298,262470492037476332793191841836),(1299,117110606028852),(1300,968374537145360519),(1301,106115154108468),(1302,1860040527677186103),(1303,702645114753835061),(1304,9445818439365111021737),(1305,968383332164452484),(1306,8449455543861774262324),(1307,1031441424602669108),(1308,136903627292807),(1309,66499000721092221556990084),(1310,104465887019158),(1311,106115154231443),(1312,7305658334849832960135),(1313,1107989974219931795),(1314,1013430326977044532),(1315,13758939272),(1316,860288146155643045),(1317,3416373),(1318,29319919505397767626555414),(1319,3984879561627274723357),(1320,841883854657747412419073966085),(1321,117111746961555),(1322,869295345141883030),(1323,105015642783906),(1324,9445746397715535241373),(1325,1121499673254854708),(1326,29319845709414273399390228),(1327,3514709),(1328,725165861937872960),(1329,1000352269977598010409617891360),(1330,1031448024155627655),(1331,116010759012502),(1332,100617260679318),(1333,3468379734762796032020),(1334,1032486727188765481096786386996),(1335,8892402623948336406704),(1336,9445818464106672947397),(1337,707149264069992584),(1338,9445818456957900816520),(1339,3023169),(1340,130302598054029),(1341,1153054011127603376),(1342,137999716352052),(1343,85837312131222542831747084),(1344,29319919527918515347783700),(1345,14698602646),(1346,1085473624411127944),(1347,1585320400316006417),(1348,16624574865262901811396616),(1349,3121461),(1351,169882734526524),(1352,1711429987586506812),(1353,74357940935342691024519315),(1354,117111746961556),(1355,1445688469291941908),(1356,720660063086346385),(1357,120410953269398),(1358,53198639728292136364343429),(1359,12987016787981905879119),(1360,13960249353),(1361,87971199107217),(1362,1391679360771465245),(1363,1855518784765788192),(1364,1013427027905290292),(1365,1157562007659642944),(1366,3121473),(1367,549492485215731741),(1368,84121766518805),(1369,720662262310830213),(1370,125909249728676),(1371,16712122581),(1372,13023838211936069525533),(1373,279805884750276584673319968793),(1374,117111746961561),(1375,3514711),(1377,208923115077724),(1378,9003092097790079762628),(1379,1080994216388403336),(1380,1080982118807576628),(1381,116009483796532),(1382,138003005079700),(1383,1387141674270367780),(1384,262470492258846274375257702404),(1385,981900731069595794),(1386,9002970478055991173172),(1388,1860039978256965687),(1389,968366838886064180),(1390,114363102429319),(1391,2810167),(1392,3984933619668022165536),(1393,29319919527907518889558048),(1394,14227914836),(1395,140754200477925),(1396,1261043633482833928),(1397,1540282755446382662),(1398,19647332235247982129446932),(1399,1085494516742807714),(1400,1153054011731607725),(1401,29319919527919614054105110),(1402,9445818464106672947404),(1403,138000387637410),(1404,4501491978483175751712),(1405,4501491978482571673632),(1406,132506252222617),(1407,28412966809694825110355993),(1408,1711434936193916973),(1409,8117414155484147056661),(1410,1013428126947483831),(1411,382838957098115092),(1412,1099005318040682629),(1413,633890286998186452819060686998),(1414,56497869158019043824780075127055523860),(1415,74357940935341591244529842),(1416,414377899324776473),(1417,1080985420899664029),(1418,122406174453910658544091140),(1419,16712122597),(1420,1531305793096949828),(1422,188022595969049),(1423,1153048513301045438),(1425,53497365873930339239591958),(1426,869296994543485073),(1427,73753330465089186589868180),(1429,1878051626175340580),(1431,1855542426279256084),(1432,3579060210201981804573),(1433,26296424243129542303227924),(1435,1071983717659369638),(1436,3984911086824330600465),(1437,208913383972924),(1438,1878051627853185084),(1439,3689691126247949647876),(1440,279807093712985204193264795680),(1441,1126035162746306655),(1442,17614360242809067532637432951517421589),(1443,215419702752330945951726510088),(1446,2398324448454615703560),(1447,475416126771611206299850842134),(1448,13208364209916567248966),(1451,26297272838392927807021076),(1452,1860038328989442086),(1453,10330415389651463372805),(1454,1153056210754740407),(1455,9224444015624163000482),(1456,27808430166941764950343700),(1457,227806659927586938473215590408),(1458,1396146124410372121),(1460,240180014953544966570481205268),(1461,19647332181193240051105812),(1462,1261089811427696662),(1463,1396151622304055321),(1464,29319550471423356597141528),(1465,19647258394216945212899336),(1466,1031448573777313925),(1467,15237402456538739040278),(1468,229256362557532),(1469,108211478896886720403791879),(1470,75566940623001156706558099),(1471,1927591222076416020),(1472,11843233081519421972505),(1473,62870046267194771252543621),(1474,720660062145798165),(1475,117108257243269),(1476,27808430090393216138551316),(1478,8264902537481343279200),(1479,1711434936194211932),(1480,1108007568553975958),(1481,1080986520948162764),(1482,19647332212727234408218646),(1483,14647097636781151133702),(1484,19647258394216945212899348),(1485,1441187618107924505),(1487,11806425149670160539665),(1488,1153054011731583152),(1489,64685353205766360914108441),(1490,1531271707766267929),(1491,1581224),(1492,1531270608053313556),(1493,262466865186185465618499870747),(1495,11843201538727830822919),(1496,1080982120351064196),(1497,5192915902912263531422213683282064),(1498,127008694296791),(1500,8302003219251651166355),(1501,1117010917370028164),(1503,1126023616330735799),(1504,869298643609600157),(1505,262471398990104467996261335084),(1510,13208945208903181590626),(1511,91819959591047),(1515,1153045213960839328),(1518,85837127803408787548905492),(1520,87971467567237),(1522,87971199107205),(1524,16712081633),(1525,1085494517749522608),(1526,15385071003414905454628),(1527,106115154460838),(1529,34155954870289456265691158),(1532,9003042556540749947013),(1534,29319587441460051418726420),(1537,9445859000898815402159),(1538,1153054011731746992),(1540,1117016417478811854),(1542,123709488152726),(1543,8296352310013454361379438493581316),(1544,105565801275548),(1545,1157562008867749952),(1548,73753330465096332945629348),(1549,729663413110751364),(1551,123709488251030),(1552,117659959222405),(1553,28412966877251568299933721),(1554,9482639885309171630216),(1557,77380144799407921125752994),(1558,132506252263560),(1560,1153045214430232671),(1561,382851051860410397),(1563,1153056760510529715),(1564,72846082666534654589804701),(1565,9445840974957111795868),(1566,279804977649934889141087371296),(1567,77380329338910101019656354),(1568,1153058960070918207),(1569,93701196861107062708822038),(1570,3763487110841554223108),(1571,1085491219012984965),(1574,16711868629),(1575,1396163717603188774),(1576,1080989815992909957),(1577,27808430103891370167156756),(1578,27808430103891370167140360),(1580,3456759802610970293228846808983953707041439748),(1581,123314603042287727034376258),(1582,138003139313814),(1583,1585320401255964704),(1584,1116998822943662096),(1585,8892330560855733534882),(1586,1396149973036507155),(1587,1261054627055607827),(1588,103363288014900),(1589,27808430076882417256439828),(1591,936862535100989575),(1593,14430126287),(1595,391859900382593053),(1596,7674638256169058181253),(1597,125908847075538),(1598,1585320400853270560),(1601,619044377436069542498303197358),(1602,208913383784507),(1603,208913383776285),(1604,1126030763626258622),(1605,125908377288852),(1606,277330608654923736974124138512),(1607,127008492937429),(1608,208913383825467),(1609,9003042556543501910152),(1610,13134568226422474448964),(1611,130857387704535),(1612,132506655146199),(1613,15385071003414905258044),(1614,108312969494662),(1615,175926223003680),(1616,75567014351429557481373886),(1617,127008023158934),(1618,132506520756388),(1620,136354543165644),(1621,175926222905361),(1622,73752740119739232385466516),(1623,515045020285011064108153372806),(1624,981902929958592674),(1625,1589788262325731336),(1626,134706349531302),(1627,136349642924065),(1629,1117025213169180807),(1630,19647332235236435579551764),(1633,1085494517548196002),(1634,1153045214363517088),(1635,127008023117960),(1636,136355616866513),(1637,74357129229057802105979026),(1638,9445840982105011241158),(1640,11400231966485950660616),(1641,13577312602189506150448),(1642,1585320401457291296),(1645,1085473625552068770),(1646,9445818455307559731362),(1648,959372834509135924),(1650,10330613577174004998166),(1651,950348592085876873),(1652,19647332235249081641074710),(1654,936837792733905028),(1656,104465886683271),(1657,208914457829467),(1658,508957339790188576),(1659,127007552839815),(1660,1026937276561686660),(1661,1945608371512672288),(1662,132504439890055),(1663,8855446074960102162568),(1664,122609439654024),(1667,1711429987586506835),(1669,132505044287624),(1671,13208945174268498190374),(1672,122060220588167),(1674,68916594074382001775902852),(1675,132506453811407),(1676,9445732865473827405986),(1677,1008892084881170517),(1678,16712106225),(1679,1531270608053313561),(1680,1396151622304153625),(1681,29319919527919613382991894),(1683,1585320400517718048),(1684,10330469431197724491796),(1685,208923115626588),(1686,14698602694),(1687,1108018014988288198),(1690,1153045214095073440),(1691,16712106209),(1692,1035950524204638342),(1693,1121513419298078868),(1694,15089945617330784911409),(1697,968374535937269908),(1698,29319845686869884097708052),(1699,16711983329),(1701,15975623494759893843988),(1702,29319919527919614859411478),(1703,14056855885013754445856),(1705,999917328870596761),(1707,3579091735397427052573),(1710,81304430810679363213336642),(1711,968382783818088601),(1712,2040049),(1714,15089778950056423038980),(1715,118209782268051),(1716,26296350433634148407255060),(1718,279807698323392388059114111008),(1719,968361891083649159),(1720,436896997979660308),(1721,87971199090823),(1722,37178048044889095121666070),(1723,29319919527919613383016470),(1724,108864805601361),(1727,959354692097482888),(1729,132505447014536),(1730,28413151353713248545513494),(1732,11363577191111498047513),(1733,1099008066954502308),(1735,1108003720128938134),(1739,1121517267924459716),(1740,1026937276561793160),(1741,16644120592),(1742,8449568166842706763911),(1743,1153054011597529264),(1744,1540353673946374166),(1746,13134590746619634556964),(1748,436899197472735254),(1750,14020966698481915109408),(1753,896314743211597958),(1754,1387141674270367764),(1755,1098999269653364869),(1756,1121517267790217349),(1757,2040001),(1758,72543371280973725853818933),(1759,12544222867120810532889),(1761,1261055727976554521),(1762,10330613566177009647636),(1763,1441187618577842208),(1764,12544222866020157857817),(1765,1112521064725446852),(1766,16711688371),(1767,3579082729299630071830),(1768,3579082729299630284829),(1769,120960574529669),(1771,15503999183),(1772,1031448574247477381),(1773,1153058959735447774),(1775,1153054010859184318),(1776,127006747459719),(1777,11363577191111095369757),(1780,92919001432212),(1781,1787984030600568836),(1782,125908511531156),(1783,32644576221330385949614105),(1784,127008962683044),(1785,129757741752484),(1787,1108003719927685270),(1788,2292174757820739162940198124306436),(1789,136349240860804),(1791,2398355982999265476630),(1792,1153048513301143742),(1794,10331293679543891730452),(1796,134705074331846),(1797,1031448024021835924),(1799,1108007568553951367),(1801,1026923530653311108),(1804,123709689569415),(1805,67132261031769992436841700808414363654),(1806,138003609215111),(1807,11806208975238779346969),(1808,1013431975707672733),(1809,1013431426489106595),(1810,123708212650120),(1813,1098999269652930707),(1814,123708817047688),(1815,125908376780947),(1816,130857387614374),(1818,131957301805245),(1821,9187469458837173674137),(1822,140753663287472),(1824,127007553347720),(1825,11806353092076257116189),(1826,1585320401323089945),(1827,1441205211435089980),(1828,135805055565988),(1829,125908847091925),(1832,132506252247176),(1833,1441187619047645216),(1835,125908376821907),(1836,118208238657671),(1837,16711983287),(1838,16711852215),(1839,106115154362518),(1841,3210026235790281318425),(1843,968374535937269895),(1846,9003002016996808245361),(1847,507587455961990950708201242668),(1849,1040435979809603750),(1850,3984933619668760584224),(1853,132506654916774),(1854,1008928926910300366),(1855,1878054376632254524),(1856,8892371100399205482668),(1857,15237433991081979469849),(1858,131957436235919),(1859,1715924790516834369),(1860,8265100695865148883040),(1862,619042563678369201485962993826),(1864,1013431426018992285),(1865,9076667379610442653865),(1868,1441187619047645213),(1869,132506655170775),(1873,999920078253432979),(1874,18135916674775919785852948),(1875,10330415388002196004872),(1876,2040021),(1879,3579060193707361017881),(1880,16711852225),(1883,16711983297),(1884,3579060210200035459101),(1885,1013416029299310728),(1886,85771571437601),(1887,1035945575193837702),(1888,127006881996966),(1889,136349911621725),(1890,140754200477748),(1891,232759023736076107084845989908),(1893,122060220457095),(1894,122060220211335),(1895,1153045214564942031),(1896,28412966764657727915630612),(1897,569521334739154296395780898948),(1899,17614299400537759427590288122937810964),(1900,436895897461628953),(1902,58488323989294119036182413722093928452),(1903,1116979029519540358),(1904,262463237744553761983627837444),(1905,1153045214564884685),(1907,436899747228819511),(1908,1085498366040055973),(1909,1000352269977598010409483690016),(1910,28412966877248818111520788),(1911,4169428086949341995044),(1912,15089733919008555704326),(1913,122060220588179),(1918,1031441426616467592),(1921,13960249479),(1922,111225344864161882050240529),(1923,2398346975799809384470),(1924,1585320401457291329),(1925,120960574496901),(1926,11437373172956055117849),(1927,132505782591621),(1928,9076667379610442629270),(1929,87971199082632),(1931,16711983319),(1932,12618036868861837647879),(1933,959354691828908165),(1934,1013427027099984005),(1935,1153058959534121150),(1936,105015642783808),(1937,14610298739071461736514),(1939,968391028141875336),(1940,968374535937269896),(1941,1121514519011033236),(1942,1080995317645107374),(1943,53171270007002193323556708665327484953),(1946,32038674276312695781498884),(1947,208914457780309),(1950,1531274456545263635),(1951,16710983744),(1952,208914457788467),(1953,1153058959735447742),(1954,1153058958460068023),(1955,16712122420),(1956,292764215905820692),(1957,102770058275970783923052564),(1958,1035947774888738918),(1961,1153054010858930351),(1962,10330559516384881221654),(1963,4501442454829589045273),(1966,12986944727638283509792),(1967,1711427238203236405),(1969,1878063173799215164),(1974,995412629462950021),(1975,1108009217821393103),(1980,34155954888289009623400468),(1981,8264848494286016135264),(1982,633899657944423622741664800930),(1985,1013398437112578076),(1988,13023815693936053395461),(1990,1040445876286398599),(1991,127008761372879),(1995,1261025489527685125),(1996,1387144423049437204),(1997,1126032413497737409),(1999,15089819494548301324294),(2001,1013428127618572441),(2002,4538408008819061309486),(2003,7707595456783320861208086200041501),(2004,100616253898804),(2005,1116978479696093205),(2006,136903425425472),(2007,125909182669013),(2008,8265109703064537825376),(2009,9187478468785342161058),(2012,72543998668459206308331653),(2013,1711434934717685820),(2016,1085494518890496176),(2018,8855446084306689687696),(2020,8486533715877933662341),(2021,32643395485580735895830550),(2024,19647332235249081842401300),(2025,1071978769857044646),(2026,136905305628887),(2029,1603343596663906372),(2030,3579091736499086163988),(2031,53332153114649),(2032,633883637795466583818462560413),(2033,32644576221334235582300180),(2037,1026942225304125638),(2039,1121518367436087494),(2041,123709353599109),(2042,557140121105158535093331165341),(2043,123709487784083),(2045,14056927950305112137764),(2046,132506252460252),(2047,106113140965521),(2048,12986944723789992697881),(2050,77380144812914873328042183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720617 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6040b380590885 0x107c29a868f09aa 0x59e2748f6f0d8a 0x13a422f89cd08a9) (w 0x10b442d841f1c12 0xfc2cc816702e2 0x59e34784d50302 0x4c711800d19d9)) (q (w 0x60434784d502ce 0xfe01f856d0ae6 0x2094643802d1e69 0x59e30a89b117da) (w 0x60637d83d10e09 0x2921e8c42719f1 0x7ec19f8a7906ce 0xcf4021865b03e2))) (q (q (w 0x8dc38180830812 0x2960fd88468087 0x1af436c859f0df5 0x107e21a852c86cf) (w 0xae2216c1fd1181 0x3d2a21ac6850d2a 0x157222fca4b13de 0x14b622684570b02)) (q (w 0x166c7d184790f89 0x100431385dc8abb 0xc3c1bd8ce88b03 0xf415882388b33) (w 0x1a4c724872f1a76 0x8bc2f0468f8d22 0xbd638782f48d27 0x2f9236ecf0f0889)))) (q (q (q (w 0x278c4b246ed9842 0x182e30589868de7 0x2522381cf4712c9 0x1cbe4b2872b956e) (w 0x213c046891514e5 0x222441d87450e6a 0x13ec52786eb102e 0x1444ae86150c06)) (q (w 0x25642af837d12ca 0x2c5c4ad474f8de6 0x1c0c187874f0eef 0x1c0e4b286b30e5e) (w 0x1c0c397cd6112c5 0x1cba381c9651236 0x3afc2af83f30b6a 0x256c7a3876f1292))) (q (q (w 0x396c3668ab7011a 0x1bcc4ac805112ba 0x1c0c48286b91236 0x1b3c4b2870b12ca) (w 0xc32379c8d512ca 0x155c0c847038326 0x1d3e08e8c8a8e5f 0x395c10b8ce71055)) (q (w 0x1ebe23c857e8edf 0x1f161c285650e59 0x110423d849915a5 0x1a7420286ab0bba) (w 0x395c10b8ce709d6 0x31bc001476f8ede 0x10147d785731c32 0x395c12c807718f6))))) (q (q (q (q (w 0x1fd6355876f12f2 0x1f140e6858d13cd 0x1fa2415c971112e 0x150c58b8fff0e32) (w 0x19426d80031b96 0x1fd403b8de10932 0x1aac4bc8e5704b2 0x1dbc63d8479080a)) (q (w 0x395c12c80770882 0x10143b786ab12f2 0x395c12c8077088a 0x1dbc3558979080a) (w 0x10ec03b83ec8933 0x2344e7484f888a 0xfb44a383f10882 0x10142838e57042e))) (q (q (w 0x22f6355876f12f2 0x19ae367866b04e1 0x141c335868f0d99 0x395c3558979109e) (w 0x1104033876f042e 0x20ac202849900ee 0x1dc22084270de6 0x3ac3a78507117a)) (q (w 0x31ec25585511916 0x1dbc4bc884f09aa 0x85c2028e570d56 0x1afc48944998932) (w 0x25940ef8385168e 0x1b3c43b8971112e 0x2ad435186650432 0x1ac24c86ab0bba)))) (q (q (q (w 0x1bea283c40509aa 0x2d1a335c65f0cca 0x225c48981df070a 0x99458b835f10ee) (w 0x12643358df30432 0x1b344b2466b80d6 0x34744b8468f8d56 0x1354355868f0cd6)) (q (w 0x37429785070d22 0xc4096808f13ae 0x13ac2a185471916 0x11e426a84d90afe) (w 0x126420284410876 0xf4182823881bb 0x141e6528a7b05fe 0x23a335c717113d))) (q (q (w 0x38c1008c8b0062 0x101469c866b0b86 0x1c5c41684d50932 0x170c06186728cd7) (w 0xc40718c8a8187 0xd9a071c405010a 0x11142f0865f0cca 0x1014018803d0dba)) (q (w 0x275c4e4403d9bda 0x13a46f68499007a 0x141e3878506807b 0x6b404d81bd02e5) (w 0x1e543af89290eb2 0x347419a89e50a0e 0x37b4075855103be 0x15fc65282190d56)))))) (q (q (q (q (q (w 0x150c3d7844500d6 0x25c41c28405007e 0x14a43668877112e 0x1264355803f007a) (w 0x6a4218403d81ba 0x184c7af41bd889a 0x9a439a86711076 0x3ba44948239066a)) (q (w 0x38c31584a10cd6 0x101475f8431086e 0x21dc01e80dd0aa2 0x8e610c88970932) (w 0x322c6d986bb1185 0x30242bf84eb0a8e 0x3740de82390842 0x3df20dec03d0d56))) (q (q (w 0x19cc061808f0cce 0x38c31584a10e1a 0x3afc69c8431086e 0x6f47248df10bc2) (w 0x37424c8405042e 0x278c315408f807a 0xf404780510862 0x20b42bf403d81ba)) (q (w 0xc9c34e80790b02 0x1c51788791916 0x126420286ab007a 0x13b46ec812c807b) (w 0xf4286850f0d3a 0xf624c84050d56 0x160403c8d0b0025 0x1a7427587b507de)))) (q (q (q (w 0x85c286890f1c56 0x23e01e84050d56 0x1ed41f784c11b39 0x101410b84ed15a6) (w 0x4c2608adc8187 0x6f6367894681bb 0xfc421d85dd0cca 0x30c645811507da)) (q (w 0x15c406e86ab042e 0x101401e808f0af2 0x30c07186dc8187 0x101401e808f0ae2) (w 0x37449c8454807b 0x322c308869d15a6 0x1aac10b82a1152a 0x23e202803d143e))) (q (q (w 0x10ec50a84d50afd 0x85c1f6844f07de 0x23c202803d143e 0x3742658f028187) (w 0xf43b384050186 0x1a4c33482708187 0x1b3402e806711c6 0x1d9c22d8f030d22)) (q (w 0xf40618a1f042e 0x214206ec6ab080a 0x235a071c1cf1d7a 0x38c0be875b19f6) (w 0x1ac03c84ab10ba 0x23c24c80dd0882 0x154464580eb1f5e 0x3c0c26c84eb142a))))) (q (q (q (q (w 0x85c3b380c308b6 0x23e202803d143e 0x8bc33286cf11c5 0x3c0c0478ab50bba) (w 0x287c3b380c308b6 0x10143558217007a 0x13b42758ad2807b 0x30e03c88de811f)) (q (w 0x209c4668117128d 0x38e74386ea81bb 0x259211cc1170571 0x3c0c4a342698b1a) (w 0x10143558ff30cc2 0xf44b88faf00e2 0xc9c0e38896864f 0x38ba193c49910ee))) (q (q (w 0x74c1934115822a 0x3912193c49910ee 0x37b44b281431966 0x1544193849910ee) (w 0x37ea19ac57512e2 0x45419a8437824e 0x12e46b8411580d6 0x45428a8436866b)) (q (w 0x45620281150a1e 0x225c07b83351b35 0x21dc01e8985022a 0x5245b943358932) (w 0x37ec56a891306de 0x21411780dd05d2 0x1aac4718d9b00f2 0x126443b803d130a)))) (q (q (q (w 0xcd4494806b064e 0x251c08b836281bb 0x2e9c0618085045e 0x1aac10b833501ba) (w 0x37dc5c940c3880a 0x37cc72484851722 0x13a4725803d080a 0x13a421989c881bb)) (q (w 0x359c489433592ca 0x36406e8265066a 0x126443b88e31bf6 0xc47258115112e) (w 0x30e06189651bda 0x2c9a018c0311bf5 0x101435580311c16 0xc60618971007a))) (q (q (w 0x3dc5bf87591d4d 0x126443b806b070a 0x13b4355850d0aa2 0xc450f8115112e) (w 0x244a018cd9b080a 0x3ac26e8a67137e 0x194033850f0a1a 0x259419384050d56)) (q (w 0x105424c88771c96 0x30c462850e8187 0x2b1a061c405042e 0xf4202869308f6) (w 0xc4202843f11c6 0x121456340c38186 0x101406188e30d26 0x1112061c031007a))))))) (q (q (q (q (q (q (w 0x10144b88faf00e2 0x1eba06ec031007a 0x1eea08ac43d1a5a 0x1fa44eb87190462) (w 0x11e43d78b9109b6 0x1af421284450a26 0xf424c84051bda 0x169431580c30062)) (q (w 0x46c09e421781ba 0x259410b81148237 0x261420288e30236 0x126443b8945007a) (w 0x30c01883271302 0x6942a880dd0b4a 0x50c2c68d76822b 0xc9c06e849910ee))) (q (q (w 0x225c589853912ca 0x4562a8803d022a 0x25f408dcb1d0ddd 0x10143558ac50b96) (w 0x269c3fb875b1302 0x14e44b28e450fd6 0xf424c887701ba 0x1b8c33c829e827b)) (q (w 0x26c409e82178c36 0x14e44b28e450fda 0xe1444b8b130af2 0x261424c8877022a) (w 0x154406180dd007a 0x26d433c89f8822b 0x238a09ec4150b1a 0x145412c81270822)))) (q (q (q (w 0x10a409e8565112e 0x2b142ee8c930c26 0xc9c20286ab0b96 0x392c4b2803d0062) (w 0x146a09ec0dd022a 0x105c4d3880516a2 0x3b7214fc58b0c66 0xcd63ac87f31f2e)) (q (w 0x251c0938c5111c5 0x45428a803d008a 0x293400f8df886c7 0x16340a1899d1332) (w 0x85e2b182168823 0xcd655f8f190669 0x106c1b18ec315e5 0x50c09e897d064e))) (q (q (w 0x3742c6849910ee 0xd8e08a8e4b12ca 0x3ec6b884ab1df9 0xd8c2088721082a) (w 0xcd441c82170f7e 0x30c0188981128a 0x50c5f98da90b1a 0x259401e8985064e)) (q (w 0x21dc06e81151c96 0x270409e897d0932 0x126443b80c3064e 0x392c4b280dd0b1a) (w 0x26cc10b4031822a 0x238a061c58d08ca 0x377a027c8d7009e 0x5542cc40dd8e1a))))) (q (q (q (q (w 0x9e41074115874a 0x14142318b0c827b 0x12341be82e2842f 0xb8e58c834084f3) (w 0x3d7c73f85d31655 0xc9e4d8855f06fa 0xd8e658863d1349 0x2f605e80bf0795)) (q (w 0x13e02789e311c5 0x137c07c81dd0181 0x2a946f140bf8ad2 0x297c28186810cf2) (w 0xbb402740c196fe 0x20cc0288f4c81f3 0x1046116833c85db 0x271208ac1cb0229))) (q (q (w 0x7ec4ff44338752 0x11560af8a0e886f 0x13a22dc827009d 0x2384027447b8456) (w 0x13c11585e08933 0x128636a8fba8457 0x13a129c253009d 0x66a265c59b0f8e)) (q (w 0x157c481419b864a 0x17a42af8ae4864b 0x12e40f185ae89b7 0x27bc4d8898e83c7) (w 0xbbe21282ee8a0b 0x13a283c1ff1139 0x3fc4184087810e 0x30608280c08a27)))) (q (q (q (w 0x1d7228ac81d009d 0xfac1c8831f05d6 0x21141a382150e82 0x15fa175c1230a4e) (w 0xa1c0ff8ecd0a86 0x48c0af8d73031a 0xa1e422852708fe 0xbac49a8ebb0a29)) (q (w 0xd1c09184e9050e 0x1e644b842878de6 0x47c0c8833d07ae 0x11fe116804e85d7) (w 0x1c2c3cc42eb85d6 0x9ce139804e8a37 0x241758b8d009d 0xbae208804e8013))) (q (q (w 0x13a004c0090de5 0x2608f80090a0e 0x96438b85d5009d 0x1f9a208c1ff1136) (w 0x1bcc00484111136 0x318c47287e88a0f 0xf5c0d0854d0d7a 0x22d419f831f079a)) (q (w 0x3ec46f4823a879b 0x89c0274527867a 0xc341b585270a53 0x141c53083cd067a) (w 0x43c0c9875d0776 0x2437984110fce 0x1d603a804e8013 0x33e212ac255009d)))))) (q (q (q (q (q (w 0x4403b804f11be 0x1bcc0048427000e 0x8bc0274009850e 0x1a2434f830c845f) (w 0x2de34580b6850f 0x216c0f888470491 0x64c15c424982e2 0x22c460d43cd821e)) (q (w 0x5841d986ae8823 0xf664c883d88a0f 0x2b6c6f4811f04b1 0x150e08787028a4f) (w 0x14ca2a3c8c110a9 0x251c0af88c71466 0x56c0af89468aff 0x166618e836c8b03))) (q (q (w 0x2b22021c11f0085 0x86453e86ff07ae 0x1bac41a87fd1b4a 0x47c02189750c2a) (w 0x25f44c8836f0d7a 0xcfc4638c63130a 0xf5c0c740438a36 0x13c41f686ff1d9a)) (q (w 0x16044e4852f0d32 0xcfc4c886bd0086 0xe4444b8565118e 0x15c16c40438a36) (w 0xf5c378818f179e 0x1054520405787aa 0x1bac7d380ad092e 0x15143f687eb1362)))) (q (q (q (w 0x2b62b287310972 0x2154056863f1309 0xb4416b83e103f6 0x2b615b86310596) (w 0x2b437e8a3318b9 0x1af42c0844f00ae 0x264444b885f06de 0x23a42c288c7067e)) (q (w 0xe440d0875d0a36 0x2b6021859f063e 0xade08f80830319 0x2ecc1ea86f105b1) (w 0x97c53e80b1108e 0x204019807b0306 0x1c19f899110be 0x9ac0274183823e))) (q (q (w 0x29f437e82d104d7 0x1a8c37b82848597 0xcec19b825f0b9a 0x2c4165822d046e) (w 0x6440fd83d707a6 0x47c15b85250306 0x10c2d080ad000e 0xe4442f85070d7a)) (q (w 0x146c463833f1322 0x2b6127804e8087 0x26440c883d70c02 0x217c0218645067e) (w 0x20c08f851b118e 0x29f478f40838a56 0x2f940c683d70066 0xcfc4c8811f0106))))) (q (q (q (q (w 0x231c42f80430c8a 0x1a6478f40338a36 0x1604227842f00ae 0x23a40d0875d0066) (w 0x264418f83910b3e 0x217c0218645067e 0x17ba019c51b118e 0x1c04343869b07ae)) (q (w 0xcc63180d10e0a 0x217c35e80430c8a 0x146c463833f1322 0x8ea004c6f30012) (w 0xdac13f83af1462 0x1c3c3ae85430342 0x10e22a89468067 0x231c03b8a33148d))) (q (q (w 0x146c47480090a86 0xbaa02bc6f3000e 0x15c2278077823e 0x1bcc28d88c711d2) (w 0x150c02180090a86 0x1bcc28d800900ee 0xcf470981a08087 0x109c293810f0eba)) (q (w 0x1a2c1b585330afe 0x1dc2c08a830086 0x2428d82490d7a 0x2a0c01940438de6) (w 0x146c1248581128e 0x251a019c33d05d6 0x146c019811f021e 0x28cc66484428067)))) (q (q (q (w 0x2a0c003800f118e 0x24019818502be 0x146c4638043108e 0x2dc29940578de6) (w 0x57c02b818d00ba 0x1af400480430066 0x14544ab40098de6 0x1a1c34d830c8067)) (q (w 0x127c09b8dce8087 0x157c26f8dd11226 0x192c00288e280af 0xc0c1ec400592ea) (w 0x75c4718855044e 0x1448981551a9a 0x7c42c6855f09be 0xc341b58057112e))) (q (q (w 0xcf410888d912e2 0x10da002ca5b0012 0x62c25586ad00be 0x1fac42a8c610b4e) (w 0x16346a689a703ae 0x244c2af815501e6 0x1464112870b12e2 0x137c19e821111b2)) (q (w 0x1418d831d0012 0x244c598889680af 0xf6a02ec4df12e2 0x20e4c8828d1806) (w 0x15c0f886cb00b9 0x24002868d0636 0x1619e821111b2 0x84446c8dcd0065)))))))) (q (q (q (q (q (q (q (w 0x255a019c005067a 0x140198a5b1316 0x40c3b480a8800b 0x55407989d90fc2) (w 0xa3c1ce83b31226 0x260466d808307b6 0x20ca019c70f0b1a 0x1bf42d1854d094a)) (q (w 0x9fc1d7836d187e 0x7c442a88970066 0x157c42380a50e1e 0x262c4b8898512ae) (w 0x2428c873114b6 0x84446c804310ca 0x20a019c005067a 0x21944c2870f0a52))) (q (q (w 0x1419e82110086 0xcc6e68033063a 0xce3178852800b 0x13a02bc58d1295) (w 0x22041c1ff059e 0x14479839100ba 0x854456405d8106 0x239c0aa8d76814b)) (q (w 0x244a5890300ae 0x71428a839106de 0xcfc4c8808307c2 0x2a6002805d014a) (w 0x2a418f8a17009d 0x176002805d014a 0x1472052c03112e9 0x1c2c4b840a98b26)))) (q (q (q (w 0x348a041c05d0106 0x225c2c681550aca 0xdbc004870b1226 0x20c002805d0722) (w 0x20e442804e80bb 0x212a058c3c112ad 0x295434286b91262 0x3ea442f804f1d26)) (q (w 0x1602e831b000a 0x216c38888eb009d 0x127a02ec1ff02e2 0x36ec002811f1096) (w 0x1f344d380f2816f 0x3ac4b88913138e 0x17405b8dbb000a 0x36ec51140098012))) (q (q (w 0x1712002c009000a 0x159437540099166 0x9bc027405d870a 0x346542804e816f) (w 0x3c9c51986bd1b1d 0x1042081c15f0022 0x3e6a0c1c519114a 0x6862d08f8f0d2e)) (q (w 0x84637e8a1d1741 0x3b7a10ac63b1c61 0x112444b42259cb2 0x251a063c0c7045a) (w 0x74443542278a8e 0x286c435422d83b2 0x72c00c423790ae 0x225a11dc11f021e))))) (q (q (q (q (w 0x1ec42042498396 0x5640e581d50032 0x7140c58d730322 0xd7c35c82488033) (w 0x48c11d812f179e 0x660e2831b0032 0x71400c85570315 0x7140ea82268033)) (q (w 0x1c4c2f7825880f7 0x56403d831b068a 0x660e2801902ba 0x179203dc1d90fcd) (w 0x31c46b412f83b2 0x4bc08f81cb03b2 0x640ae815900f6 0x31e514804e80f7))) (q (q (w 0x4bc44585571531 0x6403d81cb03b2 0xc6c0634019838a 0x31e00c822c80f7) (w 0x31c00c89e3196d 0x31e128804e8033 0x4be44b81dd10ed 0x7762cf85a10005)) (q (w 0x89e1f589e3118d 0x1f9c3598ed91d89 0x36ec453885b044e 0x9643de870707d6) (w 0x25044634227928e 0x89e11383eb04b2 0x304a038c4d500e1 0x1c2442c423b80a2)))) (q (q (q (w 0x93e24d84be8493 0xd52128c6030e99 0x1824302425f8d2a 0xa1635e88f484df) (w 0x2ee2093c1270819 0x3a440f6428f802a 0xade2bb84d083db 0xe22044c3470111)) (q (w 0xed417a42cb8b42 0xb5e0fa82f2859f 0x371a16cc70d1855 0x14465042eb83a2) (w 0x37e06f854a85e7 0x2b42144c2891d19 0xf9446442f587ca 0xcee08383f8866f))) (q (q (w 0x39d219fc37d0a91 0x12e43bc43458aaa 0x30e0e980c286ab 0x2da21b6c0ff1dad) (w 0x3f4280438983d6 0x3061c280c0875f 0x1a1c29d83690085 0xbdc02743698d36)) (q (w 0xbe617c804e85ef 0x13a17dc2fb009d 0xc0c02742298452 0xc16182804e8607) (w 0x13a183c307009d 0x22c02742f185e2 0x236046804e8117 0x13a040c081009d)))))) (q (q (q (q (q (w 0x1e4027407d80fa 0x92e125804e80f3 0x13a126c24d009d 0x21402742318462) (w 0x996132804e810b 0x13a136c26d009d 0xdf40a3404f84e2 0xdac11785e2828f)) (q (w 0xf4e120804e84e3 0x11021ebc2530bf9 0x61413943d9811a 0x251c38381bc830b) (w 0x1aec69741bd84b2 0xfae1f683d887cb 0xfe635f8c3706b5 0x89e113893d07d5))) (q (q (w 0x17e21ebc6c307ad 0x96431b827d07da 0x36ec3e0427d87e2 0xfae11387e51db2) (w 0x9641f58be90fcd 0x92c5e043eb928e 0x9f635d827c87db 0x3ec0bc80210661)) (q (w 0xfc626a8cc682f3 0xeb2206c229016d 0xeb605b8e730452 0x6f2208c6c50f0d) (w 0xe0409e442f818e 0x4f643b88971f56 0x6d60da8f3d0e4d 0x10de44b8fab17b9)))) (q (q (q (w 0x7419586811411 0x2482010c0210046 0xa32011c0511b76 0x265a195c2fb05e2) (w 0x112622b844d118e 0x357a227c55f1ebd 0x63476f8427018e 0x3d7224bc08d02c2)) (q (w 0x18541fe449b895a 0x94c02743fd8c36 0x134654b8eea897f 0x140611884091f71) (w 0x110a283c0070e29 0x94c5f74515811a 0x225c2b4813c8a37 0x149618180ce827b))) (q (q (w 0xd6a293c3a51f95 0x642297c0c70d7e 0x4440c5453b8102 0x63c0ae81bc8a87) (w 0x5642a145479e26 0x152603a81bc8a87 0x150e2a18f1d0a8e 0x2f94733810d0379)) (q (w 0x8a4135454b9a86 0x40e03a81028aff 0x596063816506b1 0xf822d1c1110379) (w 0x3db46e945d38766 0x34b42b88a3a8bab 0x9ca2eec5390baa 0x5640de45e585b6))))) (q (q (q (q (w 0x2340c645ef82ba 0x3f42300c1610bf3 0x28e47bd4605874a 0x3c5c4b34609831a) (w 0x21403c81bc8c67 0x72c5d581ac8c77 0x10a412a85fe8c7b 0x62c04382068bff)) (q (w 0x134c0654087831a 0x1996183827289a7 0x19a60ae80c71cbd 0x19ae2e5823116e9) (w 0xeb2081c0070205 0x3e411f828d0642 0x94c02780b705ee 0x13c190832a875b))) (q (q (w 0x3c6c2a344118822 0x1a0610c826a8ce3 0x62c0c780751ef5 0x9cc25e80b68d0b) (w 0xd7c524804e897b 0x92c146468f86b2 0x234452b832106b2 0x1a5617d82728d27)) (q (w 0x269c3188b431319 0x3f6c30a87f91012 0x1a1c6b0896f0c06 0xd5c16d86b91442) (w 0x9cc25e85c90482 0x1044b38137016e 0x252c1f98409006a 0x146400385071d7e)))) (q (q (q (w 0x1a5e046805112d2 0x31c72e8ed319f1 0x1aae04680511cb6 0x20fc0468ea919f1) (w 0x2dc35584bd00ce 0x3d1a355c08d00a2 0xa9411f86af8d66 0x27ac2188067009e)) (q (w 0x1aac046805119f2 0x146434b883f1d52 0x15fa34bc971054b 0x11f40de82f70102) (w 0x1a3434f86a10646 0x11f628d866904a6 0x146c12986450bcd 0x28fa23ec6bb08fa))) (q (q (w 0x1a3c05b457f82b2 0x1aae06380790bcf 0x1b2e1ad82c704d9 0x2e642b383a704c5) (w 0x164c2c88311197a 0x308c28980ff0cfe 0x1992131c37d0286 0x109c744407d80fa)) (q (w 0x13a47d888b70a66 0xa9615289590d6e 0x1996310821d0bad 0x26c42eb83290dd1) (w 0xca633e8679132a 0x19f61d9830507b5 0x318c02c86291a29 0x28cc009859f1536))))))) (q (q (q (q (q (q (w 0x197e32f800f000e 0x3420b2c3b302c9 0x17fa068c079018e 0x14a413946dd8c6e) (w 0x16e126805b051a 0xfe2377c52904d9 0xb3a1fcc63f0496 0x2b440c46a98d52)) (q (w 0x18a417d86748de3 0x3f0457882c48def 0x157400142c58c6e 0x804263455d850a) (w 0x3c6078855c898f 0x157658f8e010005 0x9b2381c1f91fc1 0x340de405b80b6))) (q (q (w 0x1314006c0170026 0xc145f58ba10027 0x6f200bc63712ee 0x2e00a800b0022) (w 0x1c2008c1ff0a85 0x562e185bf0ada 0x542ce85970019 0x1214006401597ae)) (q (w 0x121669a8cc50b8a 0x1c04212869b0581 0x166c1d98b05177e 0x98413645438d7a) (w 0x318c17f82b10cbe 0x367c005887d0b36 0xc14339863f1c7a 0x2040de45c389aa)))) (q (q (q (w 0x9ca380c0750cbf 0x10ba158c2ab0562 0x1c02114c68f0452 0x1a5c4ac442f8646) (w 0x1a5e69e844a8d1f 0x197c13947139e5e 0x228c12382f100b6 0x8bc1b583cd0aae)) (q (w 0x1a4c11482728cbf 0x19f41fc8bc08e2b 0x1b842e843f98766 0x2aca2e8c5550ac6) (w 0x12ec42646e183e2 0x1c441d882f701f2 0x1d3e2568d268e9b 0x4e439c8cab0efd))) (q (q (w 0x1cc41d78c67027e 0x1d7607f83791b12 0x7cc0468be10a8d 0x1a5629486948a8f) (w 0x7dc221856f1fe9 0x2c26b808b08a6 0xfcc34f82e28ebf 0xb8e1b585e10bbe)) (q (w 0x12843df861b0dd5 0xd8c00647699e46 0x1b4400585770ade 0x1cba1b1c59b0e1a) (w 0x2cec47b457783e6 0x1b462af89ef1362 0x9aa397c08d0aed 0x12f23b7c357058e))))) (q (q (q (q (w 0xa3bcc0b700ce 0xacc36c8af7015e 0x8a417b8184815f 0x58416686010d26) (w 0x1afc159808d0afe 0x180618187d0830b 0x22c30083ed009d 0x22c13943ed8606)) (q (w 0x343c64447878606 0x12623ccc585100a 0x6f23d7c6bf0106 0x15fc33481851f92) (w 0x3e44264185811a 0x10c23dac1f907c2 0x7fc33480090a5a 0xc24388808d01e2))) (q (q (w 0xef403882b30d7e 0x18a420f82728013 0x167c2778c6308f6 0xc1471e8a7b001a) (w 0x9b2078c6bd0e1e 0x3392159c2730fb2 0x58438a441f8282 0x11ee35f808d0afe)) (q (w 0x22c06584870ce9 0x3c405a820509b2 0x14b638783051c7a 0x812314c66518b1) (w 0x18fc3398c0509b2 0x14387884710be 0x1a3c43542058722 0xf64204818289b3)))) (q (q (q (w 0x27f412a8425011a 0x1eee1188b088e2b 0x34b41658a470005 0xfba165c425011a) (w 0x303419684f11326 0xbbe5da842505de 0x84c0c18d2d1e1d 0x18dc71886dd011a)) (q (w 0x60e64c869d084a 0xedc380832b097d 0x26e44f88e7302b2 0xf5a0acc63704a6) (w 0x3532196c51b0d3e 0x12e40eb839b170a 0x320ebc58d09be 0x18dc38783670342))) (q (q (w 0x1e4042827c8343 0xe6e12a827c86cf 0xf5e4fe836b1612 0x13a25fc6bb1999) (w 0x9f2178c2f1015a 0x1bc46eb828d09e6 0x8bc1b581a91612 0x1b7435d85cb04ae)) (q (w 0x9f618d851a8353 0x1c3c31b8ba10341 0x2c0d441a1860a 0x64437681328353) (w 0xcac37741339e26 0x94c73983b714ae 0x21cc5af43b78636 0x97a279c27b0772)))))) (q (q (q (q (q (w 0xd6451e8c891e5a 0x1fc54e425f89e6 0x2c947428a831762 0x1af436c82890e0a) (w 0x3f4a144c1f50766 0xecc0648e8500c2 0x1cc77983ea89e7 0x1334279407380fe)) (q (w 0x7d4144800d0142 0x1a8404f8f1080ff 0x1af425385370192 0x115c22681f50766) (w 0x2bc5af42898986 0x31e406482fd1d0a 0x130c1448bb1013a 0x7d4039807f089a))) (q (q (w 0x1fe34d825e80e7 0x28d204ecb971051 0xc74587425f881e 0x97e1c8825e8513) (w 0x39fc375802b0c49 0xae2af89b10da2 0x3217ec3751909 0x18dc38689771152)) (q (w 0x11367938a3287d7 0x24dc09b8b6d1599 0xc1ff86bd1722 0x174222bc539050a) (w 0x327c38944a79036 0x2e1c226853289e7 0x11362748161011a 0xd72299c22f04d5)))) (q (q (q (w 0x1fe00586bd00fe 0xd76042823104e5 0x17745198a531961 0x14de00585390baa) (w 0x132a2e8c70f0ba5 0x48411344cb8016 0x2ec452181bc844f 0x1d8424d863c8ba7)) (q (w 0x1cb45bf83a70fda 0x18962b2837d0136 0x220231ec08d1b05 0x39ea376c1d9039a) (w 0x191c4eb46ef84a6 0x264c04284790872 0x109465184410876 0x149221cc00b07fe))) (q (q (w 0x8c42f044798142 0xc4618883708a4b 0x27bc3aa83af02f9 0x1e943d381391496) (w 0x1efc34b8a630712 0x3fc0f583110e96 0xc4c10d83328623 0x4fc09c8a4b1c36)) (q (w 0x25cc1e58b990f4a 0x1d2c3df8697144a 0x7ac07f84ad18b6 0x1eb439a83788273) (w 0x86e0a58720827f 0x1812189c9ab1b89 0x2921b8c0f706f6 0x37a1bcc97d0c06))))) (q (q (q (q (w 0x42206fc00d0b9a 0x5043b6410986fa 0x20ca1d7c30f0713 0x31cc2ee8509152a) (w 0x142600584e91976 0x2eec07586051225 0x17744198d8f152a 0x76435e8c730a6e)) (q (w 0x225c6e9800b09d2 0x157c2b2837d12ae 0xdf430246478aa2 0x1d2e1ff81dc8e27) (w 0x15443b6cfb31b2e 0x42419247bd8016 0xa41e740b18162 0x2b3c7cc839f05ca))) (q (q (w 0x1cd430b83cb0696 0xc3c1be87ad0f3e 0x14ac0428a468213 0x1b3436782811762) (w 0x320a0eec1dd0d6e 0x86405b824b06ae 0x31cc5d88eef010a 0x1a1c3458281129a)) (q (w 0x1b340ee8f170d9e 0x1adc02883af1206 0x2c4140c95506fa 0x157c0ec8ae5034a) (w 0x2c632387bd11ce 0xc3c2898b1509a1 0xc3c289814501fe 0x191c6b080b0828b)))) (q (q (q (w 0x215440b87448163 0xe9c1d08138864b 0x252a09cc4ad0622 0x1db2188cc4d17d2) (w 0x1c42dd43a18016 0x92638482490b36 0x154418883a11296 0x35844b743118162)) (q (w 0x8b409486328743 0x25ac188886b0742 0x14405889691266 0x5840468608845b) (w 0x71409b86848743 0x1e943cd83c5069a 0x35844b7860309f6 0xe84483830f074a))) (q (q (w 0x25a41168f1712ce 0xc44058837d00a2 0x9265f48248845b 0x2f8472c8f130379) (w 0xe860f98311811a 0x8b62a882490459 0x37dc72583ff01bd 0x36e435389d7025a)) (q (w 0x1442748d97116e 0x9244a540df8d6e 0x92468d40df81be 0x2c42a880df025b) (w 0x36e415240df845a 0x35ba152c94b09d2 0x4440de85b30e02 0x3ecc45b8db913be))))))))) (q (q (q (q (q (q (q (q (w 0xf3e00586b709d2 0x37c09682490549 0x37e0588551045a 0x25c4096c03f12ad) (w 0x1492116c0df0162 0x3a44ba86130812 0x3bcc42a81bd0252 0xbbc2298d1112fa)) (q (w 0x26141be86051226 0x3fc2cd8cb706c6 0x25c42a88877045a 0x37c4a289810162) (w 0x166c4b840e98016 0x152a094c0df0162 0x4dc6ff422d82c2 0x75430280eb0312))) (q (q (w 0x1c041be845310aa 0x8b448983a51fee 0x154407481f30252 0x3a605880df12e2) (w 0x4a644b85690259 0x37c058897101d2 0x37e0fe8aa28163 0x3a648c855f1239)) (q (w 0x253a096c55f12a9 0xffc00641898abe 0x3ecc6cb859f0b42 0x8b6005855101d2) (w 0xd6434d89010df9 0x129c3ab42a5947a 0x129e752817706ea 0x8b60588dbb0459)))) (q (q (q (w 0xeb46b380851bf5 0x225a268c00b04a6 0x157c4ab85651ba6 0x144e2a8822d12e2) (w 0x1af40b283b30ba5 0x10f425584a68a57 0xde46fd80eb0732 0x294c54a83ff12fa)) (q (w 0x17744ba88330872 0x251401885370a72 0x244c0a081d3130a 0x225c28988770a56) (w 0x25c42af89570aca 0x2c11680b11252 0xdd41d58a24894f 0x112c7788ea5135a))) (q (q (w 0xe0c75245138282 0x50422585131de2 0x159428488968a27 0x15444b8855f12ae) (w 0x4a4116c22d094e 0xc2600583088253 0x1c4409481f90685 0x92411680b11252)) (q (w 0x1602094c551045a 0x56c380422d8102 0x92609481910316 0x255c44b811d03e2) (w 0x4a44b8855f0aca 0x168a253c0b11252 0x225a2a5c1031e3a 0x152c4ab8569044a))))) (q (q (q (q (w 0x4a425381ff0492 0x2472112c0b11252 0x2c41128dbb0aca 0x220471d80e88493) (w 0x36ec05885510492 0xc42074c129044a 0x24642b488811f06 0x3a46dd8551079e)) (q (w 0x2c60588129044a 0x17430a8e4b12e9 0x23ec39a89571076 0x3a6187838513a6) (w 0x21dc44b8971130a 0x89633584d08253 0x8646cd8c6104d5 0x255c47887910972))) (q (q (w 0x2fbc2958321044a 0x4a44898253070a 0x25c40ef89850162 0x4a643b889701ee) (w 0x126c230819905e9 0x1fcc47481ad1fb6 0x20e438287630ffa 0x174324883b106a)) (q (w 0x1a1c4bf86150496 0x392c29c8db712ea 0x13a429583b30036 0x77c4c080b112ae) (w 0x1b141c2897d01ee 0x3a64c280e91226 0x6b404c853f1ab9 0x12cc25c829b004a)))) (q (q (q (w 0xa2c6ab87910ec6 0xe14074820f11e2 0x25144c080b10252 0x3dc4b881df130a) (w 0x1d22074c877112e 0xfec3d8849b0332 0x29fc0d68fdb08de 0x20e43b187fd0fe6)) (q (w 0x174110883b106a 0xc44ba86151ef2 0x25144c080b112fa 0xe1427b80f703be) (w 0x17430a80a48253 0x3dc6da87351076 0x89429540a5870a 0x15f409480a51226))) (q (q (w 0x25c443b889701d2 0x35e46a240e9930a 0xffc52980eb1bf6 0x17742ea8833152a) (w 0x2c40a08c730a6e 0x4a60e9800b09d2 0x138c01689a918b1 0x314c4f987510756)) (q (w 0x50420f8c6b16c2 0xc3c4a289810162 0xe0c1ba80ff12fa 0x74c094895711f6) (w 0x4a643b897101d2 0x323c2ee843911d1 0x12cc51242258016 0x6cc1d584e10b1e)))))) (q (q (q (q (q (w 0x5046358b610fde 0x3fc47d83750706 0x2604058822512ae 0x74c43b8985128a) (w 0x25c407488770252 0x14e42ee81268253 0x2cfa093c00b0a56 0x19e42718b8f08d6)) (q (w 0x26c40ba84ff00da 0x1fdc3f6875b13de 0x215425c81e914ba 0x3fc03f8073026e) (w 0x2c44c281d30766 0x184c29240738016 0x26c45c786e312ea 0x2a0420187ed0cf2))) (q (q (w 0x1cc2c288e919aa 0x255c07f852b0036 0x74c4c280b1024e 0x8c45fc80b680e7) (w 0x146c4bf869f09a2 0x1cc129852b0766 0x21dc07481291226 0x77c055407392e2)) (q (w 0x1fe187889701ee 0x17440b286a90a59 0x25c403f8913060a 0x1fe005807310ee) (w 0x32055ca8f1b69 0x32074c5790ae2 0x142429c85dd0af2 0xb40da41278016)))) (q (q (q (w 0x49c035895718aa 0x864120824504d6 0x26a43c0833116ca 0x1d441d58a4b13de) (w 0x26b41ba83830ea6 0x26040588ea502ee 0x74c1878305128a 0x4a60d0897d0282)) (q (w 0x4a407f812712ad 0x1fc039897110ee 0x2c38783f88253 0x1cc03f81291226) (w 0x1d4c0108b5a80e7 0x3dc1bd845f028a 0x1fc052895680ff 0x7ac4a289810162))) (q (q (w 0x25f203fc98510ee 0x20ec00681090872 0x18547af85390bba 0x2604058803112ea) (w 0x261443b81eb128a 0x2c4b880731252 0x255c07f8b88814b 0x2c403f8897014a)) (q (w 0x1cc494887703d6 0x161422b407f92e2 0x1fcc6cd85a911da 0x20ec41c84b90eb6) (w 0xdf430a8f5f15c2 0x2c4018871912ea 0x25c4494898503d6 0x317c09c40a58016))))) (q (q (q (q (w 0x4a60f5820d0b5e 0x27bc7aa875d02f9 0x1fb43d6875b0e6a 0x255c07f81290fee) (w 0x261403f8913014a 0x7ac4a289810162 0x25c443b80731252 0x2963c7892880ff)) (q (w 0x255a094c7c50ea5 0x9e42d741399db2 0x26c43d587f70b52 0x5163a987590eb6) (w 0x1ac5c88d8311d1 0x4a4694817d026e 0x1b1407b892903d6 0x20a2052c0a51226))) (q (q (w 0x1240108735027e 0x3d540be87d70576 0x123410b8e430796 0x16a42d787a50ea6) (w 0x2944ab8ab908be 0x7ac4a289810162 0x12607b892906f6 0x4e40248127112d)) (q (w 0x25c443b807f1252 0x33446da404980e6 0x32039c38501ee 0x18b203fc5350f12) (w 0x2961ae85e1046a 0x1b4c2a180ab1225 0x225c1b08c3b070a 0x1c44177834303f2)))) (q (q (q (w 0x3fc05886bd0b36 0x21dc024803f12ae 0x21428040ab8016 0x2ae0558928824f) (w 0x111a094c00b0519 0x2c42f41398016 0x5960058bc0827f 0xfba0dac00b14ad)) (q (w 0x2c66142178016 0x8d600586f4844b 0x21ea124c00b1a31 0x2c5af42798016) (w 0xaee0058392851b 0xb5a190c00b15dd 0x2c16a42d78016 0xcc60058ce685ab))) (q (q (w 0x3372163c00b058d 0x2c27a435d8016 0xe4e0058b0a86eb 0x21f216cc00b05b1) (w 0x2c3b843cf8016 0xfe60058a3287df 0x11f21b4c00b06d1 0x2c3a643fb8016)) (q (w 0x10e6005865e883f 0x562223c00b08f5 0x2c3d741598016 0x3c600580f088af) (w 0xfb222fc00b0f69 0x2c10243ed8016 0x11ae0058702840b 0x10421d8c00b0761))))))) (q (q (q (q (q (q (w 0x2c3b744118016 0xeb600583ac88f7 0x16a195c00b0655 0x2c162405b8016) (w 0x11f600584c6858b 0x1b2a041c00b0105 0x2c34944a78016 0xbbe00582ee898f)) (q (w 0x11321dbc00b076d 0xfc2e1400b8016 0x12449480ab0e2e 0x9cc64e8e50889b) (w 0xe4a268c1bd010a 0x1344147816305fe 0x12140fc844d01a2 0x1c5c18284d51b3e))) (q (q (w 0x2ae02489290156 0xdec097838910ed 0x244c18780ab112e 0x9c23787b682c7) (w 0xf140d681af06ca 0xba416f87a50ec2 0x210c06087df16fe 0xdec4c0898519ea)) (q (w 0xb647a48912851f 0xa3c26a870d0dee 0x255c07f8897025e 0x2ac43b8049007e) (w 0xbec26842ff8162 0x109c0b182d91de6 0xbfc2cd85bd1fd6 0x225c097828f09aa)))) (q (q (q (w 0x255c07f80ab0162 0x58e43b8049007e 0x1d7a147c3f30b69 0x1e945cf88550b36) (w 0x2c44c2837d0e5a 0xfc4ab80ff0156 0xd8c0b188770092 0x1602024c04902c6)) (q (w 0x3ffc0678191006e 0x12e442a81fb0606 0x602055c08d0956 0x16ac32a85850c62) (w 0x64434387ed102e 0x4844bc86151126 0xde479381bd12ea 0x23427481030062))) (q (q (w 0x2722081c6bd0156 0x8c42c081bd09e2 0x4860468455097a 0x291c3fb8d4b0ef1) (w 0x4842c288e90b56 0x2c40c28913061e 0x1244c280ab011a 0x126c15e8baa8243)) (q (w 0x1fcc0d68cd30caa 0x20e41fa87631036 0x145c10e883b106e 0x18543018f7900ba) (w 0x255c082812112ea 0x2c405581cd0206 0x12449489451302 0x225c4be8985070a))))) (q (q (q (q (w 0x40e16580488157 0x3d7a055c9710156 0x18544c38121955a 0x2614058803112ea) (w 0x414302416386f6 0xdec0f2816312ae 0x606158822a82c7 0x32a115c5a10891)) (q (w 0x20cc05a80a3099a 0x9ec10382f90456 0x63446584c71506 0xeec04682cd0016) (w 0x58c48981610d8a 0x12444b89710156 0x2ae24e89568017 0x24a40ff87110685))) (q (q (w 0xfc05541638092 0x225c005816306f6 0x307c19884448157 0x3fdc0de84030992) (w 0x1b140b0807f1422 0x2c05589130092 0x1b5c14e8ee08017 0x52c12187a50202)) (q (w 0x261c3028aaf02a2 0x2c41d28f070c16 0xc3c1bd89451302 0x134a03fc89703ca) (w 0x131c10382fb0146 0xf42051c1611e52 0x1aa413080071976 0x23402780f1088e)))) (q (q (q (w 0x24a4024800b060a 0x18405188328157 0x584208822b1506 0x2c046807f1226) (w 0x2ac1dd897d0092 0x3324109406192e2 0xf9473d8d2d0d3a 0x1240058061084a)) (q (w 0x12457e800a80c3 0xfcc060407f80c2 0x2c058808d1ca2 0xfc4ab88970092) (w 0x2e03f892900c2 0x63c0c5810d0e01 0x160438086e080c3 0x2c0f8806102b6))) (q (q (w 0x1c3c1d840618092 0x186030892880ff 0x86a051c63f0251 0xa740e140ab82a2) (w 0x90c3d280ab1362 0x37fc7298aed0052 0xe941be8a010e6e 0x125c489830f03b2)) (q (w 0x1244c089450162 0x25f403089710016 0x2e024800b0742 0x12400581830206) (w 0xa63858ae68017 0x252a024c4891f49 0x15cc00640619622 0x2bb45588ce88157)))))) (q (q (q (q (q (w 0x3c60458e248183 0x4064e98a8b00b9 0x2c4c7f7874b0a19 0x313400541038a6e) (w 0xb425987b28297 0x27cc6a284e10b1e 0x5045fe87ef18a6 0x173c014892303a6)) (q (w 0x247a0a8c0ff0d6e 0x248c48e815111fa 0x52c7d688631242 0x36ec7ea80510162) (w 0x40a0a5c7310016 0x40e35384e90a72 0x37b4795828f10d9 0x215c437871301d6))) (q (q (w 0x546081805104ba 0x222c11b837110d5 0x5467ea810302a2 0x3b640b1c281129d) (w 0x1840a8805103d6 0x1dfa030c1511faa 0x3e6404e84f9145a 0x20bc1a5893f0e6a)) (q (w 0x3d7c3cd88071076 0x16d41cc84fb0676 0x21b430185c90c2a 0x21bc433837d1e2e) (w 0xc3c028806110e2 0x2c40a581510e62 0x103414640618016 0x27542f986310482)))) (q (q (q (w 0x18545978085100a 0x105412c86030b92 0x3444779891f01fe 0x3c5c7d686871c12) (w 0x23fc72e86cd03ba 0x1adc02888631242 0x12cc2d5409d9b76 0x1d840d68625037e)) (q (w 0x26c3e28b7f0fda 0x40c398887f01ee 0xdf428c860f1cba 0x3b640b181eb19ea) (w 0x252a04dc05103d6 0x241c58881039cba 0x179204dcfd50136 0x12ac2eb8cd30432))) (q (q (w 0x20dc22287fd1036 0x2147af83f3106a 0x180c2e486150b6a 0x3444779886d04b2) (w 0x21bc43081dd1e2e 0x18404e80510136 0x2442030c00b0162 0x7ac1be8e5d075e)) (q (w 0x249c43a896f1b7a 0x2c7ea8dbb00c2 0x26e278821680c3 0xfcc10c877907b1) (w 0x18540468fdb1b4a 0xb6c1e985f2813b 0x316c67f8cd3082a 0xe0c188878303de))))) (q (q (q (q (w 0x1743758f371102 0x205c41b85f105fa 0x1fe44ca87ff100a 0x23439888ff013a) (w 0x1724301891d1246 0x354a0a5c5950c2a 0x1adc366868b03ba 0x247c0a58fac82a3)) (q (w 0x3c5c6dd80510046 0x1a2c6398fd5156e 0x52e0a886b70d9a 0x7641d2830f0181) (w 0x391a0b1c9090183 0x1ff404e890b074a 0x3d7c41d88350f5a 0xdf404681630c2a))) (q (q (w 0x1ffc41b8f5e82c7 0x25a44b3809d0c2a 0x304488409d82c6 0x52c1be809d12de) (w 0x23478b8fd502a2 0x2c058806100a2 0x27676c894e80c3 0x2e0308d610015)) (q (w 0x9a2030c02d05e9 0x15454440b18016 0x1dd202ac41d009a 0x1fdc6b8871f0f3e) (w 0x1543a784ad0832 0x1560e98149061e 0x293402584ad0a25 0x74c02a8aff133a)))) (q (q (q (w 0x26044a285550ac6 0x2c4b289130292 0x36a402a8af28183 0x2c406081d30186) (w 0x5244c28981128a 0x15600589651226 0x225c2ae8385057d 0xe452c8ee301d6)) (q (w 0x1c44005896510ee 0x7e44f040c19252 0x137c1878c33112e 0x2c4b280c112ae) (w 0xe5c3eb414b9252 0x154415484ff163e 0x137c61988970296 0x2594060895701fe))) (q (q (w 0x1c4443b830f0016 0x2a8403940c19252 0xffc0e281f9112e 0x2c4b28149002a) (w 0x366c23c414b8e22 0x225c0e281cf10aa 0x3fc26f8c331dda 0x32a4038814b12ae)) (q (w 0x25c406085850b2e 0x21dc489830f00aa 0x2c4b2897d1252 0xc8c1b383ac80ab) (w 0x24a401880c18a36 0x13a0a5c05512fa 0x21541298d9b0606 0x36fc4f787ed03d2)))))))) (q (q (q (q (q (q (w 0x21dc0a5895709b6 0x2c4b2897d130a 0x225a0a8c92900aa 0x49c41041638612) (w 0xcb406081310646 0x52c35d83090a36 0x25f402a815112e2 0x2fcc28940559252)) (q (w 0xb0c060c14903a6 0x4c62aa8563024f 0x26a43ff87330c51 0x1e343c987950752) (w 0x1cc4e98b3300de 0x2aec44b8855070a 0x7140fc820101d6 0x25c438880150072))) (q (q (w 0xde44ba85c90262 0x26144c089450062 0x52418785e91252 0x21dc005896500aa) (w 0x164c0dd851280e7 0x1cd40bc82988263 0x6e43f080d70eb6 0xdb40988eed131a)) (q (w 0x3fc0a48981128a 0x259418784df0e7e 0x30c44b840d78016 0x2c4b289570c32) (w 0x1b7c4d1413190ee 0x1f843ed87350f0a 0x35c2e48131131a 0x25c444b871103f2)))) (q (q (q (w 0x137c63b85670ab2 0x154403989570c32 0x1540a4830f1252 0x1ce43b800b12ca) (w 0x30206bcd751369 0x25140e980c31b52 0x259416181491302 0x3062f483790016)) (q (w 0x3ac6b48385112d 0x5401c81c503f2 0x261406089710e22 0x2c4b280551252) (w 0xe2c4ab40c190ee 0x21dc0a480730182 0x3f6a039c00b12ca 0x1d4c4ca830b05ea))) (q (q (w 0x3065f9861502ee 0xcdc19a88011929 0x2fcc30a80c101da 0x50c0e9858d0183) (w 0x26044a285550ac6 0x25d41bc84f712ca 0x1542f489850062 0x3b1a061c00b10ee)) (q (w 0x225c2c28131870a 0x7e407585bb0286 0x5401c8071038a 0x30c4b88711077a) (w 0x244c2a8892912ca 0x30e005887700e6 0x25c20a5c59d0549 0x255c2af856902c6))))) (q (q (q (q (w 0x244c35f89290186 0x74c06b40c380e6 0xc44ba861502a3 0x50c4c2800b12ca) (w 0x30c058800b12ca 0x1a6c51e416390ee 0x52c38883b31e8a 0xe40fc8a2f02d2)) (q (w 0x58c4b88711002a 0xecc02a85e90016 0x1cc48986bf1252 0x9430a8dea8297) (w 0x17430e87910ed2 0x1d8c1c281df14fe 0x13fc52f88390fae 0x225a0b1c4df01fe))) (q (q (w 0x7a442a816307da 0x26144c089451312 0x1cc48983b300aa 0x1fb43e689a71252) (w 0x21dc07f84ff13de 0x52c4ab84df0186 0x19b20b1c00b12ca 0x106c0108739012e)) (q (w 0x1c9428f8175035e 0xe140a18b1d038e 0x1d6c4c08945112e 0x1f344d387d70ec6) (w 0x259426f80ff09fe 0x58c4b883090016 0x1afc061814b12ae 0x24a402a80731226)))) (q (q (q (w 0x1e94279402190ee 0x18540f583371936 0x293424987ca80ab 0x18540f58055095a) (w 0x1fdc02688ba80ab 0x1360f585ad149a 0x1e8c33c89a700a5 0x13432983cb15f6)) (q (w 0x3b1c1a2844b1de2 0x22ea029c37d03d6 0x1d3c02687f70e72 0x3b402a8053095a) (w 0x26044a28ec701f6 0xc44ba8615068a 0xd540f58ed912ae 0x2614005896506fa))) (q (q (w 0x21dc2b182690286 0x38c010800b12ca 0x255c01889750c2a 0x25944c2837d1db2) (w 0x13643b80210016 0x302029c14702ed 0x25140588d770ac6 0x18541a2837d1302)) (q (w 0x1560f5800b12ca 0xcfc14f8563066d 0x1fb43f58ae11936 0x15422e845918b6) (w 0x185477783450442 0xde4018897506fa 0x26144c0894509ee 0x17a40f5800b12ca)))))) (q (q (q (q (w 0x15439e895680ab 0x21dc0058965009a 0x1d4c702404d8042 0x25d40758615067e) (w 0x26144b280310072 0x2c01083bb10ee 0x98a026c04d12e2 0x840268957196e)) (q (w 0x25944c08945130a 0x52010c8770016 0x269c6d0404d8e2e 0x268c411878d0b7e) (w 0xf7c235836f0c82 0x225c18287170292 0x1344ab830f18ee 0x21dc00589650042))) (q (q (w 0x187c07d830a809b 0x199420b851318b2 0x2dec58e84e70486 0x2d642f58433133e) (w 0x26544d489a7100a 0x74c0a187530ea2 0x1562e4830f0b1a 0x1ce419484b513cd)) (q (w 0x2dec28e85630c3e 0x269c40285eb0236 0x3b47cb817b0b1a 0x74c0a1805502ee) (w 0x158c2c1873880e7 0x5ec2c6811b1e32 0x3060e981431f2e 0x31641c1821d159d)))) (q (q (q (w 0x1e7c2198f0d0756 0x1e343f580c10fc2 0x5dc7cb80ed00e6 0x255c01e897500aa) (w 0x26044a2830f0c32 0x21dc0e981430042 0x156005896512fa 0xccc1b783b307b5)) (q (w 0x2604232866d0442 0x1634387800b12ca 0x19b407d800b12ca 0x270c58e84e708ca) (w 0x292c4d387f7133e 0x26043a987510eb6 0x163443b81d30286 0x24a44b2897d060a))) (w 0x2c01080551226 0x7392ea 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1918659562391637983241),(1,131956026753228),(2,12953264180),(4,594280740504339097218025185433),(5,1761333),(6,14631420108),(8,1013427027100229785),(9,1085491219885859020),(10,140752589594784),(11,1153054011261984961),(12,100609676443681),(16,136355549216821),(17,16710942784),(20,136905708314817),(21,126034649215910897158422572),(23,130868728892618215167950853),(24,16644874453),(25,106393958276941749362106460),(26,108312164221061),(28,1080987619922477204),(29,108312969576589),(30,16175112405),(31,15101255893),(33,138001326964788),(35,28412966787176825094217735),(36,7637506051399643316270),(38,614086268684200923593261375541),(39,11812520072),(40,2040039),(41,144296839352532792371056496437024392396820),(42,9150620972043626537013),(43,1008922871139590228),(45,837766298721116212),(46,1711427238538682397),(48,32039855012066195602448421),(56,15101280465),(57,695797263965728999692967608373),(58,10268778631),(59,103364361756724),(60,1122439),(61,118209782014004),(62,132502158188677),(63,1085473624880816281),(64,10268778629),(65,1107991623890296884),(66,1122437),(67,8265006121922510110868),(68,120960574332980),(69,1187977),(70,1253513),(71,117112150016204),(77,118211661054084),(78,69521056506748923063738393),(81,132507191689388),(82,8855468591858593333381),(83,9076897086833086128180),(84,1540278906820091926),(85,1013431426824708302),(86,15503581351),(87,9261346501074493776015),(88,136345952182325),(91,11141415048),(94,11806281034482084618249),(95,3210116310531607601177),(99,12282290311),(104,132504104657031),(105,3468280650071422443539),(106,1013427027905290373),(107,32644576221334235716517910),(109,1153054009516753069),(110,132506252337342),(111,123705327009937),(114,3579082729298825060374),(115,567609765519758759037375278585479487143980),(116,121510330744989),(120,15101100177),(121,1540284404713824311),(124,12953460911),(128,3984933598225531904025),(129,1121519464799273044),(132,589387837002696343609325828258289911332889),(133,207993875794555023565875363844),(135,84122639949876),(137,86321663205428),(138,391848905400557597),(139,117107988783156),(141,846835615589746799793427546137),(143,84122639835188),(144,1445714860188377141),(145,117108257234996),(146,86321663090740),(147,1260136400722607958985930685422223016914755609),(148,12483674284),(149,117107988668468),(150,1080980466318450781),(151,1116978479695929377),(152,232759023477727112811470045204),(153,529902416597917837545916399669),(154,16712081637),(156,103915527053364),(158,1116978479696093249),(159,106115557081140),(162,84930617910645453140434976),(167,30528956027993187256893457),(168,32644576221334235716460566),(172,132506654793881),(178,106115557081245),(179,69288301455048676640336110339102179357),(180,963853893275656326),(181,117659959230615),(182,954848893111279751),(192,125907236135048),(193,132506655056025),(194,8855473109201914880153),(196,1035944469373657181),(201,12013690932),(205,9224227824150619857043),(206,9224371956933029240979),(208,132506655056065),(209,77380329334410899170222226),(211,11806335077677747380245),(212,132506655170612),(217,29319587432452852163985428),(218,12819292332),(222,9798992004),(228,47189744013587044282383003896950980625),(235,3245564387343935862153476865433617),(241,12987016787981905403921),(244,12987016787981905371153),(246,8302030241950000717958),(258,1085473625753387060),(260,436900847008841760),(261,34155733464323475093594165),(262,12987016787981436035104),(263,1945605622263676948),(264,6491004974035589259860823119503392),(266,1085494518219137190),(273,1315079681447600132),(274,132506654974145),(275,959350843269857414),(276,74355690193844127252234376),(278,1117010915356762249),(279,15369281588),(280,15369281669),(281,127008962437172),(282,959364588843016244),(283,1008892088639037473),(284,9002970472558433034292),(285,141303955112000),(286,123709487751315),(287,1026915284114505781),(291,9002853371271070253108),(292,1153043562679910572),(293,12282355879),(294,11745419399),(295,136354408931537),(296,13208377720165559361615),(297,15503646887),(298,15503515783),(299,1085494519158644788),(301,391848905400557600),(303,72543998654944558195810356),(304,1035927981531652230),(305,2292174754798240078908346274676761),(306,11208532105),(307,1108003719927357575),(309,96768164659336),(310,11812520100),(311,208920095055925),(312,125909249589300),(313,11812503688),(314,18611342099260499994968268333807779889),(315,1445691218205130777),(316,8117526774614909304884),(318,127006546518068),(321,267426484283608800526548107284),(322,1153053461439013079),(323,124807187431476),(324,74357940935341591244529716),(325,3136216726102398369804),(328,1098981675118133300),(329,292766415063351318),(331,14020966714974589665325),(336,117108525670452),(337,130870204740245898366582796),(340,1080987620459790493),(344,15906218120),(345,1035927981665927332),(347,1013431975707648145),(348,1098976176620339252),(349,8892357570358601449629),(352,74357793419941843433873586),(354,9445863501752415559888),(355,12819341489),(356,62871743399174749788635270),(357,131956899242137),(359,132504104698031),(361,1107989974219931700),(362,1153054009718202557),(363,1153027619761135761),(364,1085491219684319404),(366,3579082729298288107545),(369,841870561786871402707760619572),(373,1441187618577842201),(374,119860593524838),(375,15503990999),(376,132506654728328),(377,9224412491528900444350),(378,32039855012066195602448388),(379,12953460909),(381,16174686381),(384,8892109854234201129096),(385,12953460881),(386,16174817457),(387,16174686353),(390,1098981675118002228),(393,240180014953576495066407682068),(396,208914457526331),(397,12282388532),(398,12550823988),(399,106115557187636),(400,132506654875831),(402,1030041071399423755091754885185),(403,15385039474368149200949),(405,16174760113),(407,3210116308882340356125),(410,4783663670329027200572989040990183928629477394),(412,279807395833728110513388732462),(414,103365100077108),(416,9002857882567748780084),(418,486442092177580064),(419,16443416628),(421,11437445232199360462895),(423,8782545832198088765692615363829798),(428,104465886920854),(430,1153054010657661100),(432,5192915902912263698074644973781148),(433,132506252402845),(435,15503343753),(436,138000387440692),(437,16443547700),(442,9076694401208206639236),(444,1117019165720191081),(454,990909030103982132),(455,1098981675453677620),(456,106115556941876),(458,3579091736499086082068),(461,127004801384580),(475,132506654793780),(478,123709756547255),(479,1585320400517308441),(480,1121512867729408024),(481,508960089374687264),(486,1098968479300739124),(487,132506655137985),(491,8523427204576987725876),(492,13289160857),(494,3468379745757778149401),(499,123625283051928447866822660),(500,75566055071188231870718099),(501,1085494519159070926),(503,1121502422705111185),(504,1085494518890553480),(508,118210855846020),(509,127006546518169),(510,1459228408990441476),(519,1080950232232017972),(521,1026937276964839556),(526,32040297760945562395926534),(527,123708011421849),(533,1085494519158989007),(534,1013394038529761332),(535,100617327681673),(536,1035945575865442438),(538,135800693096500),(539,5760818392850275138567514049970208),(540,1085493414815014964),(549,15053020595190753755202),(551,14020011938111033974837),(552,140754199961652),(553,1013431976714281105),(555,125907034890292),(556,1010265461698437987236072407072),(557,125906363514932),(558,15089828501747556081668),(559,1153045212618539165),(568,9683596967740300872745380916173842785266185945109),(569,279804977649934889141087240209),(570,126941195970631135958433804),(573,7047507517102942773384),(574,1153045212618170420),(575,11074052148),(577,1026937276494618756),(579,15906668685),(581,13577312604388730724423),(584,56826647007790112698964401252586405894),(586,77380144821925370580566150),(588,125906699345972),(589,12987016787981905813536),(591,106115154231348),(592,208913316880444),(595,9076649365211933098148),(596,16040190086),(605,12953575596),(606,1035927980860309638),(607,1153052361994518726),(611,12282331286),(613,132506655138007),(620,123159664394264),(627,1540282755445891091),(638,100065759912069),(642,1878060424416108612),(643,1035945576334688389),(647,120960574849172),(649,17614096554156082120623544488285118470),(650,13960265881),(651,2190757759856118276640972260999188),(659,3984789486886082314262),(660,11611185204),(663,104465887019143),(665,1031421082832273460),(666,123709488226454),(668,14430150863),(669,87971199090821),(670,73751559406502079957729332),(672,129661795582611912733114394),(674,106389641527148872808505361),(675,123707340333209),(676,84122438541444),(681,3579078225700204052500),(683,86321931657268),(699,1013396238089912372),(703,106115154256019),(704,1117010915356762244),(714,16107044928),(716,9224227824150619832372),(730,34155954888306602816315445),(739,3136315823437887479837),(742,15436906723),(748,74962403673992324487102516),(749,3579082729299630366742),(752,129757741613220),(755,1107986124788383880),(759,100615582834820),(760,108203030288100962167349295),(763,96718234826099057001496593),(764,10268885140),(767,15973802119),(768,869299194304897169),(771,279808000370424893023302664236),(774,517249470738941896732370571442872218198062),(775,7181353014),(776,1098998719897116820),(780,3579060210200169848857),(782,1711429986982141981),(789,123160135065756),(790,131957301805228),(791,1585329197751697425),(794,34156176199688194714189870),(796,124807187562548),(797,1196169),(798,132505447014553),(811,111225344864161882050142255),(813,124805576818740),(814,5704687645),(816,1099002018432000147),(817,8892371099301170520241),(820,106115154256007),(822,262474421489161483201370275844),(824,959367336682528904),(827,995342251255570457),(830,1153054008711545015),(831,414377899324776468),(832,96768164429861),(833,1896082519909613618),(839,123159664861280),(842,132502762094644),(843,2292174755704676234238833057022001),(850,1121528813736173783),(852,1085473624813699125),(853,135252212367495),(854,963868736682508340),(855,2039860),(856,11806425167262682431505),(858,8855450585157201887367),(867,140754334720246),(871,2097401),(872,1878054376632188948),(878,16175128711),(886,105563586043937),(887,132506654916791),(888,1108018014988288175),(889,14362550358),(891,1153054011127627949),(906,127008962699417),(909,1751936540138848260),(910,990910129816969268),(912,1787965337157812228),(913,1031424931592904756),(915,1823994134176776196),(916,1842008532686258180),(917,1121531561507471444),(918,1878051626175340564),(919,123705595469876),(920,67),(924,2435051291319650533380),(925,136351656370199),(927,3800421137435417001991),(928,9002898420460879396916),(929,3350797),(930,111225344855152483302383633),(931,1751958533056086060),(938,3449113),(940,3514649),(941,3547417),(943,1013431976378736785),(944,3514653),(945,3547421),(947,125908376657972),(953,3350821),(955,1121531561507586134),(956,1035937327917334664),(957,124826092304153396034289690),(958,15385007946422381330458),(959,1783483730447679532),(960,1819512527466643500),(961,1842030525603495980),(963,12953354385),(965,229254953082957),(968,3394583748519789887508),(971,1031422181739896884),(972,8377254201314555610692984987443238),(975,3547447),(976,1585320401456832537),(980,436896998315532343),(982,3547457),(985,32040223973969267557703684),(988,118211795263540),(989,134155922612357),(993,72543445338190188596600882),(994,1878054374484451348),(996,1261055728781828116),(999,12580972226334580670496),(1001,27808503967427209403219985),(1002,1085494518889906311),(1009,1540298698364862486),(1017,3514721),(1018,1080989819751538841),(1021,6308091860250353609142682482032660),(1022,3449189),(1023,3481957),(1026,3383655),(1029,3481959),(1032,29318849472630556088049689),(1033,4169455102501000355844),(1037,3481969),(1039,981902929958592655),(1041,1117016417478754461),(1042,15385093521413042307140),(1049,136354073264332),(1054,72542818049827336828797060),(1055,2040037),(1060,26297272838396777641328665),(1061,1116993323170717828),(1100,8276094662233603991440655213150240),(1101,968361891083739188),(1104,5571353610007513546817),(1109,1013406683718885509),(1111,16108069005),(1116,123710025072775),(1119,1130509070056456244),(1125,954848892909838389),(1127,135802303840308),(1129,1031424930250530868),(1133,100616455241780),(1134,8264825944947502260245),(1139,116558702321757),(1140,136354408882380),(1147,1531277205324840980),(1148,247727118509875222),(1150,2150190464164125849736980071882777),(1163,1396163717603188789),(1170,132506654990502),(1174,1098981673708707892),(1179,77380476935390587122335950),(1180,125909249073204),(1185,1013427027301343385),(1193,1396220893684228149),(1206,13208422760010325221414),(1211,132506655138011),(1215,134702926586022),(1217,1711434934314868765),(1219,1441187618913443869),(1222,1540282755446382614),(1225,1040451373978804359),(1226,3416421),(1229,28412966809682178847457288),(1231,1540284404713701401),(1235,3383639),(1236,3383607),(1238,18740379584583234373206036),(1239,5192915902912263698064197666980028),(1240,3416445),(1243,4501460470880117825568),(1246,140753462083795),(1251,1531277205459083284),(1256,132506655137968),(1257,1387137825643929625),(1258,13208364209916567396422),(1260,3468402264857574031380),(1262,130857387548838),(1265,2040033),(1268,13577600837514064396368),(1271,3416405),(1274,29319661241973535297241117),(1275,120960574447668),(1276,29319919527919614859722784),(1277,77380329356934397818577111),(1281,127008023134358),(1282,1108018014988288207),(1283,3449173),(1286,1441187619047645232),(1288,123709487759495),(1290,990909030104334388),(1292,123709353992340),(1295,117111142899764),(1298,262470492037476332793191841836),(1299,117110606028852),(1301,106115154108468),(1307,1031441424602669108),(1310,104465887019158),(1314,1013430326977044532),(1315,13758939272),(1317,3416373),(1318,29319919505397767626555414),(1320,841883854657747412419073966085),(1321,117111746961555),(1327,3514709),(1330,1031448024155627655),(1332,100617260679318),(1333,3468379734762796032020),(1334,1032486727188765481096786386996),(1335,8892402623948336406704),(1336,9445818464106672947397),(1338,9445818456957900816520),(1339,3023169),(1342,137999716352052),(1343,85837312131222542831747084),(1347,1585320400316006417),(1352,1711429987586506812),(1353,74357940935342691024519315),(1354,117111746961556),(1359,12987016787981905879119),(1363,1855518784765788192),(1364,1013427027905290292),(1365,1157562007659642944),(1371,16712122581),(1374,117111746961561),(1375,3514711),(1377,208923115077724),(1380,1080982118807576628),(1381,116009483796532),(1382,138003005079700),(1388,1860039978256965687),(1391,2810167),(1392,3984933619668022165536),(1393,29319919527907518889558048),(1394,14227914836),(1396,1261043633482833928),(1397,1540282755446382662),(1402,9445818464106672947404),(1404,4501491978483175751712),(1408,1711434936193916973),(1409,8117414155484147056661),(1411,382838957098115092),(1419,16712122597),(1422,188022595969049),(1425,53497365873930339239591958),(1431,1855542426279256084),(1435,1071983717659369638),(1436,3984911086824330600465),(1438,1878051627853185084),(1440,279807093712985204193264795680),(1442,17614360242809067532637432951517421589),(1446,2398324448454615703560),(1447,475416126771611206299850842134),(1451,26297272838392927807021076),(1454,1153056210754740407),(1456,27808430166941764950343700),(1457,227806659927586938473215590408),(1461,19647332181193240051105812),(1463,1396151622304055321),(1464,29319550471423356597141528),(1467,15237402456538739040278),(1468,229256362557532),(1470,75566940623001156706558099),(1471,1927591222076416020),(1472,11843233081519421972505),(1473,62870046267194771252543621),(1476,27808430090393216138551316),(1479,1711434936194211932),(1482,19647332212727234408218646),(1485,1441187618107924505),(1489,64685353205766360914108441),(1490,1531271707766267929),(1492,1531270608053313556),(1493,262466865186185465618499870747),(1495,11843201538727830822919),(1496,1080982120351064196),(1501,1117010917370028164),(1505,262471398990104467996261335084),(1510,13208945208903181590626),(1511,91819959591047),(1522,87971199107205),(1524,16712081633),(1526,15385071003414905454628),(1527,106115154460838),(1529,34155954870289456265691158),(1534,29319587441460051418726420),(1538,1153054011731746992),(1540,1117016417478811854),(1543,8296352310013454361379438493581316),(1544,105565801275548),(1548,73753330465096332945629348),(1551,123709488251030),(1554,9482639885309171630216),(1558,132506252263560),(1564,72846082666534654589804701),(1565,9445840974957111795868),(1566,279804977649934889141087371296),(1568,1153058960070918207),(1569,93701196861107062708822038),(1570,3763487110841554223108),(1571,1085491219012984965),(1575,1396163717603188774),(1580,3456759802610970293228846808983953707041439748),(1581,123314603042287727034376258),(1583,1585320401255964704),(1586,1396149973036507155),(1587,1261054627055607827),(1588,103363288014900),(1589,27808430076882417256439828),(1591,936862535100989575),(1598,1585320400853270560),(1603,208913383776285),(1606,277330608654923736974124138512),(1608,208913383825467),(1611,130857387704535),(1612,132506655146199),(1615,175926223003680),(1618,132506520756388),(1620,136354543165644),(1622,73752740119739232385466516),(1623,515045020285011064108153372806),(1626,134706349531302),(1627,136349642924065),(1629,1117025213169180807),(1630,19647332235236435579551764),(1635,127008023117960),(1637,74357129229057802105979026),(1642,1585320401457291296),(1648,959372834509135924),(1652,19647332235249081641074710),(1656,104465886683271),(1657,208914457829467),(1658,508957339790188576),(1659,127007552839815),(1662,132504439890055),(1664,122609439654024),(1667,1711429987586506835),(1674,68916594074382001775902852),(1675,132506453811407),(1679,1531270608053313561),(1680,1396151622304153625),(1685,208923115626588),(1686,14698602694),(1691,16712106209),(1699,16711983329),(1703,14056855885013754445856),(1707,3579091735397427052573),(1714,15089778950056423038980),(1716,26296350433634148407255060),(1718,279807698323392388059114111008),(1723,29319919527919613383016470),(1727,959354692097482888),(1729,132505447014536),(1730,28413151353713248545513494),(1733,1099008066954502308),(1735,1108003720128938134),(1740,1026937276561793160),(1741,16644120592),(1743,1153054011597529264),(1746,13134590746619634556964),(1748,436899197472735254),(1750,14020966698481915109408),(1757,2040001),(1758,72543371280973725853818933),(1759,12544222867120810532889),(1761,1261055727976554521),(1764,12544222866020157857817),(1767,3579082729299630071830),(1771,15503999183),(1773,1153058959735447774),(1783,32644576221330385949614105),(1789,136349240860804),(1791,2398355982999265476630),(1799,1108007568553951367),(1806,138003609215111),(1807,11806208975238779346969),(1808,1013431975707672733),(1814,123708817047688),(1818,131957301805245),(1822,140753663287472),(1824,127007553347720),(1825,11806353092076257116189),(1826,1585320401323089945),(1828,135805055565988),(1832,132506252247176),(1837,16711983287),(1838,16711852215),(1841,3210026235790281318425),(1846,9003002016996808245361),(1847,507587455961990950708201242668),(1849,1040435979809603750),(1853,132506654916774),(1854,1008928926910300366),(1855,1878054376632254524),(1856,8892371100399205482668),(1857,15237433991081979469849),(1868,1441187619047645213),(1869,132506655170775),(1873,999920078253432979),(1876,2040021),(1879,3579060193707361017881),(1880,16711852225),(1883,16711983297),(1884,3579060210200035459101),(1888,127006881996966),(1889,136349911621725),(1893,122060220457095),(1895,1153045214564942031),(1896,28412966764657727915630612),(1900,436895897461628953),(1903,1116979029519540358),(1907,436899747228819511),(1911,4169428086949341995044),(1912,15089733919008555704326),(1921,13960249479),(1922,111225344864161882050240529),(1923,2398346975799809384470),(1924,1585320401457291329),(1925,120960574496901),(1929,87971199082632),(1931,16711983319),(1932,12618036868861837647879),(1936,105015642783808),(1951,16710983744),(1952,208914457788467),(1953,1153058959735447742),(1954,1153058958460068023),(1955,16712122420),(1961,1153054010858930351),(1963,4501442454829589045273),(1967,1711427238203236405),(1969,1878063173799215164),(1988,13023815693936053395461),(1990,1040445876286398599),(1995,1261025489527685125),(1997,1126032413497737409),(1999,15089819494548301324294),(2005,1116978479696093205),(2006,136903425425472),(2018,8855446084306689687696),(2021,32643395485580735895830550),(2029,1603343596663906372),(2030,3579091736499086163988),(2031,53332153114649),(2033,32644576221334235582300180),(2041,123709353599109),(2045,14056927950305112137764),(2046,132506252460252),(2048,12986944723789992697881),(2050,77380144812914873328042183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720617 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x163443b8f57112d 0xc02060c00b12ca 0x215411f81f5055e 0x5d4035806f04e6) (w 0x26dc336801b01f6 0x139c28e86790182 0x50c4c0899f163a 0xc142c6887703a6)) (q (w 0x2c494896512fa 0x8401e807312ea 0x21dc3d0889680e7 0x30600589650b1a) (w 0x30438782bb0cf9 0xf403989a70fd6 0x1544898929060a 0x3fc1ca40558042))) (q (q (w 0x21dc0a1805512ae 0x15600589650b1a 0xe742a68b031359 0xad436c8f431f36) (w 0xaec419866f01d2 0x89431b8e3d1d02 0x255c44b803d0e1e 0x50c48986191d5e)) (q (w 0x24a4182887703a6 0x2c4b280550042 0x24a401080550642 0x1be44118c3880ab) (w 0xc1402686731c7a 0x7e401084d50e2e 0x225c02a89711252 0x2c4b2814311f2)))) (q (q (q (w 0x120421d404d90ee 0xef471e84311066 0x2c18280d11b3e 0x25c426a89290e2e) (w 0x134489802100aa 0x3dc0e38130809b 0xf3c02640738286 0x1544b880211252)) (q (w 0x14e0f58052809b 0x3dc2b2814502f9 0x11a4646405583d6 0x1e9453f83bf017a) (w 0x2dfc39687610fe6 0x161c2c5856500aa 0x302202ac0f706f6 0x255c01e8ffd1a2e))) (q (q (w 0x5f43a989ef174a 0x3dc010800b12ca 0xac46cf40bd90ee 0x306386835d05f6) (w 0x35a448980bd00d6 0x1341bd800b12ca 0x25c4010887701ee 0x251444b812f00aa)) (q (w 0x192c00589651302 0x161443b804d0042 0x112c2b1814e80ab 0x37ea036c06d1de2) (w 0x21441188331d46 0x1bdc17d8d1701b6 0x1c341ae84d50182 0x21dc4b28d691226))))) (q (q (q (q (w 0x8402a837d0b0a 0x2c44b8804d0016 0x30e2ba8ffc817b 0x255c43b80ff0179) (w 0x15405889710186 0x170205ec0210b0a 0x135402681c50cee 0x25c406189570e1a)) (q (w 0x842c280550162 0x259202ac0bd10ee 0x15443b800b00e6 0x32dc7684073912e) (w 0x15443b800b12ca 0x1b205ec04d06fa 0x1442036ca4d095e 0x94c65a85fb0d3a))) (q (q (w 0x266a068c6bf0c6e 0x35da036c20900da 0x1bbc4be866d0ac6 0x36e1048981082a) (w 0x3444be85c90be9 0x3234247804b1016 0x1ce43ee85510ac6 0x14840728a4d00da)) (q (w 0x26044a280db1336 0x3b407d80eb0c96 0x25d40f580550412 0x2f407f8957007a) (w 0x398c48981430042 0x2594026837d10ee 0x32a4061404d8016 0x255c02689711432)))) (q (q (q (w 0x1cc05e80eb01fe 0x5ba010c8770042 0x4a2026ccf71e26 0x12e46a7405585ee) (w 0x225c42a856500ba 0x840e281f103f6 0x12ac064885480db 0x29fc2d585450122)) (q (w 0x20ec41c87630fe6 0x17c2b281cd00ba 0x3ac08e816f112e 0x644338818f1e26) (w 0x25d430a858d00da 0x2c4b280210062 0x78c3c3885480bf 0x1b443c887ed0432))) (q (q (w 0x17c4ab855f020a 0x204a036c021011a 0x1fac25086eb153e 0x1f6c4d389b1167a) (w 0x244c07989d9020e 0x2c4b2858d0abe 0x25d47b187da80e7 0x1cc1fd8185131a)) (q (w 0x17c4ab855f0b1a 0x2c4b28985011a 0x1fa02fc0211252 0xac43374073860a) (w 0x1c3c18286371d02 0xf64285854e80ff 0x18c033819f031a 0xecc37c8261001e)))))) (q (q (q (q (q (w 0xac4156866f07b6 0x1fc283823f04fe 0x18f4419808f0db2 0x9cc027800b0062) (w 0x1c3c1828e3d011a 0x3e01080730d52 0x15940078d8512ad 0x17c2c68073112e)) (q (w 0x24a4010800b12ca 0x3b7c334873a801f 0x1b444b81f1030e 0x23409b800b12ca) (w 0x1afc114405f8042 0x554489857f098e 0x17c4c2830504e6 0x840058965011a))) (q (q (w 0x3e00781371252 0x21543cf89530c01 0xdbc07981d70fc2 0x157c0058965130a) (w 0x7c40468d7f12ae 0x24a40078385112e 0x75c42a405f8042 0x17c48983b30c02)) (q (w 0x2346bf89570abe 0x2c4b2898506de 0x3c1c2889703e2 0x225a02fc0211252) (w 0x3c02f838500e6 0x179a007c0211252 0x1b0c129835f085e 0x18e088822680bf)))) (q (q (q (w 0x3c005825b12c9 0x19e00781d91226 0x316c2f686d50d05 0x55c1f3834f188a) (w 0x2a7c2d3883b106a 0x1fb4227898d15d6 0xc3c19386150fb6 0x41c07a837d09be)) (q (w 0x1dea036c55f0cfe 0x316c5d586d509ca 0x16ac1d387830966 0x1fcc74c8c9f0936) (w 0x20ec41788390f5a 0x1762b2805d19ea 0x3c2c1e585510241 0x63442a884b05d2))) (q (q (w 0x17444b811d03de 0x2c4b28981128a 0x23433881c50162 0x3c033861506fa) (w 0xc44ba89850042 0x113c3d883fc80bb 0x54c4d88b3d0e36 0x35dc3f680f5020e)) (q (w 0x157c0ec8f091fba 0x2c402e895706fa 0x25940078945130a 0x1aac031405d8016) (w 0x141c4258063831a 0x1afc005808d02b2 0x1ce010805d00ce 0x26c459e846d089d))))) (q (q (q (q (w 0x1fb40a681070cda 0x176c7ee820913f2 0x25f40ec858d1e12 0x19c010898102b2) (w 0xdf42af84df00ba 0x2c4b2807312ae 0x1c4400a400f801e 0x24a401081ff00bb)) (q (w 0x4ca033c00f12e2 0x7fc0058067011a 0x3c4b889290042 0x1ce17b84ba80cf) (w 0x3c4b8841f00cd 0x1df2033c0211252 0x225a03fc5910332 0x19c4898965022a))) (q (q (w 0x11dc65440b18016 0x277205ec5bf0b8a 0x12437340c38c86 0x114c2a882a91ebe) (w 0xb7c06780a11952 0x215450684d705b6 0x26a40ea89b10f46 0x245c1d2825b0f36)) (q (w 0x2c40f9808d06fa 0x2c4b28945130a 0x19c00789710042 0x4544b240499226) (w 0x2c648980670016 0x15d44a1870d0179 0x84058889703e6 0x2c6024800f12e2)))) (q (q (q (w 0x225c0f9870d14e9 0xe940588957065e 0x12426a808d0a2a 0x2c4b2891300ce) (w 0x12600789710042 0x11ca031c08d00c5 0x15442dc8acd1882 0x35478584071952)) (q (w 0x1afc031884b02fe 0x7140fe837b10aa 0x4433889751252 0x225c04689850fea) (w 0x12400789710a8e 0x61400440118042 0x3c4b8802107f6 0x1f3a004c0110092))) (q (q (w 0xd441e8503073a 0x9444be403587e6 0x1d8c40282530392 0xe9c41d882f06b2) (w 0x18542398f5f073a 0xba401a818112ea 0x37c0c688551196 0x26144c08945098e)) (q (w 0xe142b4810509be 0x151c44b808d0396 0x84024800f12e2 0x24494800b12ca) (w 0x29201ac01112ae 0x18e20482311c5a 0x25f43188253166d 0x2eac25882510cb2))))))) (q (q (q (q (q (q (w 0x11cc04a839d074e 0x72c4c0894505d2 0x128c5c140678c2a 0x135c21e81fd0592) (w 0x11bc1f9806710aa 0x6bc0d685030122 0x1d8c4028a071036 0x20ec4178835106e)) (q (w 0x18c4ba86151ebe 0x72c01a884b02ba 0x15a41c280091252 0x444ab84df020a) (w 0x26140468547112e 0x3c4b8800b12ca 0x1252004c0210092 0x1afc26386ab05f6))) (q (q (w 0x124005805f0e1a 0x8400484d50a2a 0x10c2008c00f12e2 0x2dc129835701ba) (w 0x44425815d0082 0x13540468e510a2a 0x8400580490012 0x1dda004c00f12e2)) (q (w 0xc3c08086b30c2a 0x2c3798869120a 0x1b1c7a2400f8012 0x1ae4005891b0e16) (w 0x3b6439540118012 0x1ae400586f310d2 0x3ac44a440218012 0x246c00885851aae)))) (q (q (q (w 0x21a40ef800f0042 0x2400589630de6 0x466dd891e801f 0x3592010ce5d0781) (w 0x12cc62d80250536 0x154c14587910972 0x15941c2810513ea 0x9455b8fac804b)) (q (w 0x165435980359e7e 0x1f22020c7310012 0x1cc42b280f7028a 0x8643bc84408093) (w 0x25342da8eef07e6 0x253c433883f011a 0x15941c28051156e 0x243202fc0090d66))) (q (q (w 0x17c26f80250b8e 0x2adc3e1405f8e62 0x2c02f8911061e 0x10402480090d66) (w 0xb02020c1cd001e 0x1a345ae8f45094a 0x2aac024c6c90d0e 0x397435c80511232)) (q (w 0x1f143a98dc280bf 0xd42ca406781ee 0xd600487310d72 0x9452f883904dd) (w 0x1cc40108105138e 0x3ae44aa40218776 0x19c01a80211cba 0x734020800f0012))))) (q (q (q (q (w 0x18647588886801f 0x39747ef88868043 0x86440802110fe 0x18d460786790dc9) (w 0x1fdc41d83a308b2 0xa4c07d80ed0fc2 0x14c0848dff1b52 0x21fc0a48bf306fa)) (q (w 0x14444788911106 0x397444340258042 0x225401080251db2 0x1b41fa84708043) (w 0x221c2da84df0cfe 0x20fc55b888d11ce 0x1acc18788911106 0x1444478dbb1102))) (q (q (w 0x96004800b1112 0x21fc72e820b0781 0x846dd8881004a 0x225400588890012) (w 0x1bb2007c00f1106 0x3e004800f1b76 0xc3c3a98a4b13a5 0x180c5e640219b86)) (q (w 0x259c5ae897f0b92 0x20141d980290d92 0x252c5d287cd0e16 0x1ae402889691cba) (w 0x8648e8021120e 0x35a4483865d0205 0x3dc010837b046e 0x13644b789591116)))) (q (q (q (w 0x24005800f0d1e 0x863798868801f 0x3c012c9e30011 0xd6261800c801f) (w 0x592020cea90011 0x46a033c3e1076a 0x1fdc3f5875b134e 0x1b61be81eb0786)) (q (w 0xa448e86191231 0x2e8c4ac40298d66 0x27604e89688123 0x2964308e5b10d9) (w 0x2c0048eb712b5 0x25744af892f11fa 0x2c020894900a2 0x1c2c02440b18012))) (q (q (w 0x2c448280498d72 0x246c004800b00a2 0xca058c00b12b2 0x8ec4f782d70fda) (w 0x248430c8dbf1216 0xce0288189129e 0xa44a68603024d 0x254401985630aaa)) (q (w 0x15c0a840339256 0x524014894d0c2a 0x17c48140298066 0x3c0048fdf0052) (w 0x144a014c0b10082 0x15642b383dd0b26 0xc0c03383ee8067 0x1c2c0e281cf10a2)))))) (q (q (q (q (q (w 0x17c0198b6080bf 0x24cc18781490e7e 0x25a40b888dd12d6 0x241a019c4df00a2) (w 0x247402880330092 0x2405880291296 0x35a014c041001e 0x6340e281370b1a)) (q (w 0x8643bc40338322 0x366408c828306ea 0x180c01980eb021a 0x1b34008868d0c2a) (w 0x36ec431808d107e 0x157c26f800f00a2 0x1047d680230d66 0x1364004800b0042))) (q (q (w 0x14a008c00b0052 0x3b6449589510286 0x15c04840238082 0x4476c80410016) (w 0x194c4b6860c8053 0xf2c16f864d0ca2 0x1eac41c880d0096 0x3bc425683351336)) (q (w 0x1b422c85ad08ba 0xf0c2aa866d0052 0x3b407d837d03d6 0x2744a8892b0046) (w 0x104005809100a2 0x8e00480111db2 0x8c014806d0b51 0x7ac0048051013a)))) (q (q (q (w 0x3b644a8800b0122 0x98a011c0410022 0x24cc4b5894b03a2 0x10400580910046) (w 0x2dc448140238022 0x3c0d280090782 0x1364010820b0082 0x4401187310016)) (q (w 0x632008c595001f 0x23433f80eb1142 0x258c4aa84df025a 0x25bc0088dbd0016) (w 0x2e012800f0082 0x2438386cf0011 0x92c1ad40098016 0x3e07c80548017))) (q (q (w 0x3c12008c4cf0025 0xd2009ca250672 0xc145374023899a 0x345c2b680aa804b) (w 0x6f2014c03d1ffa 0x18ec72887d5080e 0xc1c52982028067 0xcc68b800d002a)) (q (w 0x25dc38683cf13a2 0xb146ed4033807a 0xf60f683e8806b 0xd2020c08d07e1) (w 0x1c341f584c50b3a 0x95403285fc806b 0x12e00482888093 0x129a029c0f90251))))) (q (q (q (q (w 0xc6c11784051c92 0x177a02ac0090932 0x156c03f40578c72 0x64c11c405f89ca) (w 0x19e0048ce080cb 0x192036c71108f9 0x2ddc55340658012 0x1b6004806c80ff)) (q (w 0x33c202ac0c700a9 0x31c13680b7058e 0x19402a81bc8123 0x8bc18d8a3706d6) (w 0x199c15940558012 0xa842058c111c6a 0x1a4421a8e490bbe 0x8bc58b88cf0d9e))) (q (q (w 0x24018805106d6 0xf5418f805a813b 0x2436686cf119e 0x8bc03281bd013a) (w 0x24018876706d6 0x81c5e7403180aa 0x1de405b84bd19fa 0x10e41178715011a)) (q (w 0x20425e40558012 0xeec02a405b837a 0x15601088770b4a 0x110c52380c51f89) (w 0x9cc05b87791d96 0x1c540468ac900b6 0x24117836b079a 0x21dc01080550b4a)))) (q (q (q (w 0x21dc002892880ab 0x1560048055013b 0xc44ab87a91225 0x1eec1cd405580aa) (w 0x15a055c00906d6 0x9cc1b582a70562 0x27202bc009045e 0x6f202ac00900aa)) (q (w 0x241c8892d18d2 0x9cc02b8052813b 0x97c1488079063a 0x24117836b0722) (w 0xc42af895680a7 0x26c456182e28163 0x2e5205ec00913de 0x112c13a8f9f048a))) (q (q (w 0xe9462f829318d6 0x16a4800848d0282 0x260454380c583d6 0x2c401881eb12ae) (w 0x244c281a912fa 0x118c282879a8193 0x9040628b6f08ce 0x21546cd83070a66)) (q (w 0x26040d4897d0192 0x255c80089850162 0x23da064c0090062 0x19e41a58c5901de) (w 0xdbc4be80bd0cf6 0x26042e7802b0352 0x32444f78985045e 0x2401889571362)))))))) (q (q (q (q (q (q (q (w 0x1eb43cf89b11b5a 0x3243fb87ed1f12 0xc44ab80b103d6 0x9cc03c809c8057) (w 0x24117836b060a 0x2740158928813b 0x244c02a8731130a 0x4ec00e8c588057)) (q (w 0x25f41d1839f052a 0x390c5cd817702fa 0x1e943cd87531d36 0x1b441458b0712ca) (w 0xc44ab8381017e 0x764c281df1302 0xc141598205059d 0x24a4004822f0352))) (q (q (w 0x225c0b88fab003a 0x1cc402a89130056 0x760188957130a 0x9c42f08d2b0c71) (w 0x27bc4d88dc907e6 0x158442a81e90fda 0x255c02988970f0e 0x24117864b0062)) (q (w 0x9046cd826a8057 0x2dac18982db05d2 0x2f60f58141074a 0x240158929045e) (w 0x68c2bd81b68193 0xf5c20088af050a 0x1a7c0c985e30bbe 0xdac12380310682)))) (q (q (q (w 0x34600486bd045e 0x163c2c487b31cfd 0xf1457183c30f4a 0xe944b280d106de) (w 0x26042d285cf1dce 0x1c6401889570c96 0x2c406480eb01fa 0x192c01889570b4a)) (q (w 0x74015892903d6 0x14c2058c0551226 0x26c35140c98d42 0x26e004836b1272) (w 0x24a40588fab0179 0x1540b8822f0056 0x74489803112ae 0x18d45bc401d8012))) (q (q (w 0x1d4c33c84e1095a 0x2ff40d983ab0752 0x5042af8c6b02ee 0x1abc00e402b83a6) (w 0x24148401d8012 0x2c600482b880ab 0xc3205ec00905a5 0x2419e40d18012)) (q (w 0x35e00482a081ab 0x45a06dc009021d 0x2408f40dd8012 0x396004812a81c7) (w 0x88a076c0090325 0x241a340f38012 0x3de004836a81eb 0xc7207cc0090635))))) (q (q (q (q (w 0x241c640fb8012 0x406004838e81ff 0x3d1a081c0090271 0x2409f41058012) (w 0x4260048450820f 0x31a2086c009093d 0x2429e410f8012 0x45600485d88223)) (q (w 0x196a08bc0090c71 0x2435641198012 0x47600488be8237 0x8d2085c0090215) (w 0x2438e411f8012 0x49e00487228243 0x1e5a095c0090e81 0x243dc412d8012))) (q (q (w 0x4ce00482788263 0x233a09cc0091135 0x24469413b8012 0x51600488da827f) (w 0x28520a3c00913ed 0x2450f414b8012 0x53e0048a26829b 0x20a8c0091455)) (q (w 0x2411940018012 0x55e0048a7c82a7 0x2aa20acc0091595 0x2412b415d8012) (w 0x5960048a6c82c7 0x44a0b7c0091489 0x242ab41138012 0x48e004812282ef)))) (q (q (q (w 0xe42044c0090111 0x2420741798012 0x496004812482f7 0x10b20b3c00902cd) (w 0x24123417d8012 0x29e00480a682ff 0x120c0c009045d 0x241b440058012)) (q (w 0x61e0048598830b 0x10a0c4c009050d 0x2423f40438012 0x6600480188327) (w 0xf320cfc0090a51 0x2422b41a38012 0x6ce0048498834b 0x1da0dbc00908b5))) (q (q (w 0x2439740778012 0x6ee00485768373 0x1a520e1c0090409 0x2403d41c98012) (w 0x20e004808280f7 0xeda0e6c00904f9 0x240d441cf8012 0x68c532805a8013)) (q (w 0x25c20d4c18101ee 0x1de461684d91e2e 0x3dc0d1805b00ea 0x1d60c085e9003a) (w 0x9b415982d11809 0x21da0eac717060a 0x7403a886b17d2 0x4ec60c8e4880eb)))))) (q (q (q (q (q (w 0x60407b81050d22 0x1d603a89850277 0x744b4805112e1 0xd44be41d780ea) (w 0xd60eb8be900ea 0xd44bd80511309 0x4d44b8403580ea 0x2e22028c01d12de)) (q (w 0x225c7d5812f0ad2 0x5c4018895706c6 0x1d602886a5006a 0x4a4313804b05d9) (w 0x10ac36086f11b16 0x3dc4be85cb02c6 0x4940de404b8302 0x5c465b8b4c824b))) (q (q (w 0xf601e81bc82c7 0x1dfc5a28a510e41 0xd3433d8315052e 0x1f343f0879f18ca) (w 0x26343d1882f0ea2 0x90c26f81491d06 0xdfc5a241d7848a 0xa4c1a68ce90ff6)) (q (w 0x2f0c5b041dd8292 0x19b20f2c243168a 0x2be403f80fd0c46 0x164c0f2837f197a) (w 0xc5c26f81490b22 0xe940eb81dd0cf6 0x28a03fc1490526 0xb6c0758c0502fe)))) (q (q (q (w 0x1fc1a88b950ff6 0x1c340a480f70b9e 0x3d4c09440a3874a 0x135438686f70656) (w 0x225c65b80a281fb 0x2405f86f712fa 0x255c4c089650e1a 0x5c401884d517d2)) (q (w 0xd439880750302 0xb44136400980a2 0x9618280250566 0x24a402585e903a9) (w 0x14435280090302 0x1d65f489288097 0x1ac2b481c716c5 0x9cc44b8fab09be))) (q (q (w 0x2744b2895702aa 0x5c40c08be9060a 0x2402580750062 0x2612004c03500a2) (w 0x2602880091a8e 0x244a01ac17901a1 0x24483891117d2 0x3ec0944009803a)) (q (w 0x21542b487d28097 0x192c0298787112e 0x1fec63240518302 0x6a203ac14901de) (w 0x25c4010887705de 0x1bc0b94021803a 0x2c043c08b450e4e 0x1d541a68c650cf6))))) (q (q (q (q (w 0x90c12289a91362 0x2e543d187a50f4e 0x79c14982e90792 0x21540a083a5013b) (w 0x26044ab87310ebe 0x24018897d0b36 0x1a7404d40a385de 0x284460f80c90d32)) (q (w 0x260a04dc59b0d7a 0x3263d2867b1362 0xe941c08e1f19d2 0x255c0518897025e) (w 0x26c09b81710062 0x387411e81bc8147 0x14c1b084fd02ae 0x26c05189290e22))) (q (q (w 0x192c17786bd0b36 0x25c401881810012 0x25940108171003a 0x72c1208b228043) (w 0x225c05b8273074a 0x6e404681551252 0x1ce2029c877000a 0x58c3fd841b003e)) (q (w 0x74403f8b6f1092 0x2744c080750292 0x24a44c087310b9e 0x604029814900a2) (w 0x744ab89710012 0x9aa00fc0210062 0x67415583670156 0x32a4001862d0db2)))) (q (q (q (w 0x178c2ef88230802 0x60407b85cb1bae 0x79420b8b568007 0x1d60a484df168a) (w 0xc4be83a5003d 0x14449480bf112e 0x844b880530292 0x604004864b003a)) (q (w 0x62a001c03112ae 0x5dc0f981bb045a 0x117c03983e2803b 0x7e388817903f2) (w 0x4ea010c1e10bed 0xc004c0090c96 0x261c0648f068007 0x244a028c38102aa))) (q (q (w 0x6f2001c0030012 0x60407b813f0346 0x14e04880098006 0xc0d9818110ee) (w 0x24400480a480e7 0x6041a485cf00e6 0x255a039c0030366 0x1fe0188955026a)) (q (w 0x6fc0cb8275078d 0x6b424684690a7e 0x1fb43b183bf19aa 0x1b44145820f0f4a) (w 0x25144b888970abe 0x640db80eb06de 0x1464307807f00e6 0x129c12581030692))))))) (q (q (q (q (q (q (w 0x6cc36280f90302 0x3f2051cf170006 0x3c5c4c282d904fe 0x25c2051c0030146) (w 0x28c09a89651fbe 0x2612039c07300fe 0x1ce00180731cb6 0x3e409681130379)) (q (w 0x1bfa03fc003036e 0x3f416a8ca90db6 0x6cc0c084d5194a 0x261438680030d7e) (w 0x3dc0398d3700e6 0x41c125826c80e7 0x6040d98929060a 0x165409a80730006))) (q (q (w 0x396c4ab407380e6 0x922051c0030062 0x78c2c28d9b00ae 0x158436887ed19aa) (w 0x3e438c8971112e 0x6dc07581b306de 0x641dd80730c96 0x28c001807b00fe)) (q (w 0x2ea433c898280af 0x15a052c9ef1362 0x18ec03140579e2e 0x6dc04d823d1776) (w 0x3c5c039864b0006 0x604029405780ae 0x14ba029c0030366 0x3e4093817b036a)))) (q (q (q (w 0xc039864b036e 0xf1c327896c80c7 0x28f41af839d0482 0x187430d860702d2) (w 0x128464886e70dd6 0x297c3d288071072 0x5b45d28569014a 0x21dc35f8063112e)) (q (w 0x25144be896500a6 0xdbc0a980f90062 0x640db80eb0366 0x28c03980570006) (w 0x24a2018c0031cb6 0x6cc36280831e2e 0x24a2029c0310006 0x15e0188003034a))) (q (q (w 0x50c3848b4f1239 0x246c004807f10c6 0x1ae408480830122 0xc402980a300ae) (w 0xe00181810366 0x6f2004ca050019 0x2c2018c0dd01ca 0x14e07a80e50326)) (q (w 0x36c07183f91b31 0x15e001808d031a 0x9cc08c8663198d 0x1604071819300b6) (w 0x23402b815f02b6 0x36c07181bc80b7 0x1ec0b0808d031a 0x1ce0c980d480c7))))) (q (q (q (q (w 0x394039407f837a 0x5ec03f4073837a 0x2460c981bc80ff 0xd607a80d70069) (w 0x852039c14f00e5 0x44c092409b815a 0xe1c1bb87828147 0x2ae05180d0814b)) (q (w 0x6f2064c00312e9 0x3fc0a3808f0846 0x34631e8f0b0a2a 0x47a06ed0050019) (w 0x12e17881c90096 0x1a7427583ff0011 0x21da004c0ff0a1e 0x56c0484005800a))) (q (q (w 0x23402b84270ef2 0x15e01f84d50a2a 0x2460c78be50a91 0x632020c04100ad) (w 0x37428a40578b02 0x23461280d081bb 0x57406e84d50246 0x37600184d502de)) (q (w 0x14ea002c0051251 0x4e4048858101c6 0x1d1c3b580f28123 0xc7108d1481cb) (w 0x3de001848281df 0x35fa07ec08300e5 0x1e8c0d340ff811a 0x163416e8ad914d6)))) (q (q (q (w 0x3e5c0854107874a 0x2b64535875101a6 0x7ac0a4858d020e 0x48c098805681a7) (w 0x7bc0b2832480af 0x2752083c61502ee 0xe9420a8c3d0c9a 0x21540118ae1087a)) (q (w 0x206c7ed874507e6 0x20d441b88050ffa 0x225c1c086eb105e 0x157c0468913020e) (w 0xa1430180c90c2a 0x255c02d89850e32 0x2340ec809100ae 0x21dc06485e90776))) (q (q (w 0x11ca011c5a512ca 0x1044ab89850ad2 0x244c1d28381007e 0x215400e88970396) (w 0x8c4b8809103fa 0x76064887712ca 0x2a4a011c0e90241 0x6f42888cad01da)) (q (w 0x149a020c0f50062 0x26146c78615026e 0xe040208cbb084e 0x25c40f58023112e) (w 0xfc09884e90a72 0x31202bc9650d7a 0x1e6c3ce878b0fe6 0xdfc7e5405b8abe)))))) (q (q (q (q (q (w 0x2dbc5a280918c42 0xe94635829300b6 0x16e2af81eb0282 0x3161b9839f0789) (w 0x255c4c0873100b5 0x32400e891300ae 0x16e00185e90b9a 0xb7c5b780e70f35)) (q (w 0x37bc1758b450b1e 0x33d430a86030056 0x39e0f580c50abe 0x39c1498b4504ed) (w 0x16c67a81410056 0x260439881eb0abe 0x74489805712ae 0xc2f485cd0192))) (q (q (w 0x3bc2b7881e8057 0x135c15b8453019a 0x21546cd88ab03ee 0xe94175809d05b6) (w 0x15c4ab89810e62 0x166c2f485cd0192 0x261400e89130282 0x2594015897106c6)) (q (w 0x15447a0405b8006 0x26a44d884531a42 0x2743d187a510aa 0x261430a83a500b6) (w 0x25c41b1859b0282 0x25944c087310056 0x74489805712ae 0xc2f485cd0192)))) (q (q (q (w 0x255c0b8813c8057 0x12a424380ca80b7 0x3c41838a710cea 0xc26a82030116) (w 0x255c015813c8117 0x3242f485cd00ae 0xc489801d02e2 0xe040f58810803b)) (q (w 0x4aa02bc8970057 0x145422281b10846 0x184400684c101a2 0x3d455e80ff011a) (w 0x29dc358409d81ae 0x215430186150e8a 0x32404e81ef130a 0x21da04ec913074a))) (q (q (w 0x18547e540d18372 0x3b0c77340e7930a 0x276489801d013a 0x37444b838101cd) (w 0xe9404e897101a2 0x6440c681c5026e 0x23448980c90246 0x1ea44b8409d90ee)) (q (w 0x7404e89571226 0x6e4028889681a3 0x7404e895701a2 0x2eaa028c8771226) (w 0x70424d85ab0966 0xa204ec7650fda 0x6f450c80391172 0x3d47f9866101ae))))) (q (q (q (q (w 0x32a41ff8f0281a3 0x135401480150116 0x32dc1d280e70e1a 0x34444b83810776) (w 0x3c6456f8c4e8117 0x25c4069858d048a 0x1440b8873101a2 0x34627b801d1226)) (q (w 0x5c4015808b12e1 0x52406480d1112e 0xae00e891300a2 0x3e5c6338b1d0cd9) (w 0x1e743c58759157e 0x1d462788490f36 0x7440a482930122 0x255c4c08731074a))) (q (q (w 0x324489801d0056 0x4745be401d80a2 0xee4005402b837a 0xaa005c6bf01f2) (w 0xae35f80f50062 0x6d40cf847b0201 0x31c1af835b00b2 0x3d4029811f0056)) (q (w 0xae00586bf01f2 0x14600e806310ed 0x67c0c98bbb098d 0x28c08180d480c7) (w 0x65c34b8c8c80eb 0x6b42c784690176 0xf1c7848c5f2002 0xa2c3d287ed0ec6)))) (q (q (q (w 0x15a41c086d1041e 0x22c60f89708117 0x2f4278839d0123 0x260400c8bbb037a) (w 0x5c47d586bf128a 0x18c03a889700a2 0x255c005896500f6 0x17a42e6801d0056)) (q (w 0x2152051c0030776 0x32c3d689850042 0xa9c3eb80c1016a 0x1c401b859b0a6a) (w 0x5644b881011a3e 0x22c34584dd09de 0x260400c80850122 0x5c44ab8fab128a))) (q (q (w 0x1d444b838100a2 0xac4b2807b00c6 0x2c1dd85e90b9a 0x2f41ce84c70146) (w 0x86001801d0d7e 0xa6c07286070cad 0x6b40d785d7032e 0x1d8c3fe881b086e)) (q (w 0x20ec41a883707ea 0x180c30a86eb0a2e 0x25144c08019130a 0x5c47d589750b92) (w 0x225c2b4838100a2 0x259403d806300ea 0x7401589570016 0x6c1dd85e90b9a))))))))) (q (q (q (q (q (q (q (w 0x31f201bc0030146 0x1d4c3f681750172 0xb644b886d10516 0x21403e81c910aa) (w 0x5c44ab8fab0032 0x1d444b838100a2 0xac4b2807b00c6 0x2c1dd85e90b9a)) (q (w 0x8409b80a3003a 0x17e2010c003006e 0x51406381bd01b6 0x38c0c640379096) (w 0x311c65440518102 0x2ce2031c0810182 0x21544c2861505d2 0x373c4b8817d00c6))) (q (q (w 0x137c4ba8051026e 0x1dc08188970ad2 0x840058877006e 0x173400e802b12ae) (w 0xde00183bb0bd2 0xd7c0cf80c700e9 0x2c35f80f9098e 0x6d40cf80b680a3)) (q (w 0x3e4063807906b6 0x4a2031c01d0d7e 0x3840cf81b5030e 0x5a40de8075030a) (w 0x2c081805100c6 0xdc00e81710a32 0x2a444c240518042 0x161403588390182)))) (q (q (q (w 0x2e944ec8b6314be 0x225c7d583810ad2 0x3f7c0a1897100a2 0x5c426f89750032) (w 0x740158957006e 0x841dd85e90b9a 0x25c39c40518006 0x2d8c28f866d0836)) (q (w 0x26040a18437032a 0x1f344d384df128a 0x1f5c3b181af035a 0x3eac44b8569174a) (w 0xe0400d801902e2 0x1c0c98075112e 0xac4ab800b00a2 0xeec2f485cd003a))) (q (q (w 0x1e00180370042 0x39ec49280e90265 0xd9c276806504ca 0x2e07a804b0dba) (w 0x6600680711c81 0x286431d86b51cd9 0x35c33085750c22 0x60c4be401b81ea)) (q (w 0xb2c43b8965000e 0x21dc4b2800712fa 0x8629c8022803b 0x244c02b802392ca) (w 0x25942658971003a 0x2aa01bc00712fa 0x1b74344869f0206 0x1c4be8c990136))))) (q (q (q (q (w 0x7401b805b12ca 0x8343c587ec806f 0x31434b82ea8097 0x310c5c7405183d6) (w 0x1e8c3d289a91362 0x16142c4858f00a2 0x157c30a81411bde 0x1cc41dd87190096)) (q (w 0x1aec48989751302 0x16940038ae512fa 0x8c01b898503d6 0x25c2011c003003a) (w 0x25f4011803785de 0xda011c965000e 0x259400e802300ae 0x76003897d1226))) (q (q (w 0x39f408d811105e5 0x24043811d0c56 0x3d435d800b0dba 0x25f428c88770246) (w 0x742d283bb000e 0x108468084be8013 0x184438c800d0c86 0x272005c0f5152a)) (q (w 0x30f44d882e505be 0x18541c085650dd6 0x16340ec800b112e 0xeec0468155074a) (w 0x244c4ba89810e62 0x742d2800712fa 0x244c288770246 0x1ea457240098006)))) (q (q (q (w 0x7448980070012 0x1d440238ae88013 0x13dc2c680d315b2 0x1cc4489801d0012) (w 0x2c7ef8ae48017 0x2600e80070012 0x48c0468a190031 0x1c4be887702de)) (q (w 0x25f2005c00912e2 0x244b880070066 0x35b200cc00b02e2 0x215417486150702) (w 0x110c31884ab09ae 0xc421480790bfe 0x6c01c8897025e 0x25c4003897d12ea))) (q (q (w 0x261400581710012 0x3942005c0030032 0x25dc0088a71011a 0x25c44be86370e1a) (w 0xc43b80070012 0x135c02680de8033 0x72c239885503fa 0xe9444b85690702)) (q (w 0x244c4ba808d0372 0x2b94004897112fa 0x7428c80070016 0xc00c898510ee) (w 0x8442c28b808033 0x32dc57a82c50df6 0x1c344bb8011074a 0x25c44be86bb0c6e)))))) (q (q (q (q (q (w 0x244c00c81710012 0x46001801d000e 0x2ddc3c58b1d0921 0x1e8c3d28baf134e) (w 0xf200dc14909be 0x32a421f8f8d0842 0x27c05080f7015e 0x7dc45580cd019e)) (q (w 0xba442a8d9b09ae 0x260400d82eb05b6 0x225c004897112fa 0x1c0058ae5017e) (w 0x444c2801d12ea 0xe9400c8171196e 0x43a004c0031226 0x3e40c980b7094e))) (q (q (w 0x1da005c2530d86 0x462f7808108f6 0x29a40e7800b1761 0x2e07c897d04a6) (w 0x1540de805908f5 0x6607c80f500ca 0x35408b804902d1 0x67c008800b0d7e)) (q (w 0x94c5348e73036a 0x1c00480f912fa 0x39cc0da819f094e 0x3e44be86bf04a6) (w 0x412003c0070012 0x1e00380098d66 0x3f6c12880611b49 0x72425d400b8c2a)))) (q (q (q (w 0x70c03983db00f2 0x24a4008c3050e1e 0x6e4ab80070b2a 0xfe4707824f0879) (w 0x5340a580730c76 0x209437583f306de 0x4c435e84e91362 0x7600189750c2a)) (q (w 0x3c03c82670d01 0x25f405380411b4a 0x1c49480f50b9a 0x4c435e802109d2) (w 0x8e00189750c2a 0x34b465689930061 0x13a407a8a03084a 0x126c73740338042))) (q (q (w 0x17c46798c870c3a 0x1fb4403883711d2 0x172400e87ff1c1e 0x25f41bc80230082) (w 0x77c2b280330b9a 0x1af409888970c2a 0x26042d284e90042 0xc003800512ea)) (q (w 0x4a4126804e803b 0x1cc0cf863b001e 0x5e403380ed01f6 0x255c0038929006a) (w 0xb840008174801f 0x1fdc5a0871b0eb6 0x116462d804501d6 0x1dac3b9807301aa))))) (q (q (q (q (w 0x86407980e506de 0x321c30e86eb005a 0x15944d8882517da 0x630a81df068a) (w 0x15940038e450009 0x13c25989e88043 0x17fc12a841d0c62 0x2a4039804500f2)) (q (w 0xde433c87e306de 0x206c5c786eb0c06 0x1fc44d88001134e 0xd1401087ed0fd6) (w 0x3c44b81df0aca 0x744b281490c2a 0x26044ba80051226 0x1cc44ab80070036))) (q (q (w 0x18ec6c140018006 0x165c2d8800d028e 0x1c3401480150b3a 0x16540088007123a) (w 0x364ab80070002 0x3e4d8861d02cd 0x15ac04b84b708e9 0x15ac00740118c36)) (q (w 0x17244ca800b0be2 0x164c2458522802b 0x15ac0a582f509ba 0xd4a00dc3f30aa2) (w 0x3c7a082430756 0x1e7c55f88150036 0x54407880d100a 0x18547ed8da5005a)))) (q (q (q (w 0x3e02f89b1132a 0x30c0348ec10165 0x23a00ac2550852 0x11840a588b91d9e) (w 0x767ed800b07e6 0x22e41f989bd0295 0x289431884610022 0x20dc30e8c870026)) (q (w 0x94400e87ff0ffa 0x2e3c2a088388027 0x139436a81990b22 0x51c00981bc803b) (w 0xddc18c40138112 0x1f6c2ad801a8043 0x31bc604401b902e 0x6c00e80130b6e))) (q (q (w 0x25d430a898107e6 0x201c4ab803f12ca 0x6aa009c003102e 0xe1c04a8729032a) (w 0x7200dca250896 0x8400d401d8ab6 0x1ff43b188370022 0x4c7ed88030ffe)) (q (w 0x7402286151302 0xfc4b2880704a2 0x4e001897512ae 0x2e7ed83f70015) (w 0xbc008821f1449 0xb9c15140118126 0xfdc0168a25070e 0x1ff441b80210022))))))) (q (q (q (q (q (w 0x1bc00588030ffe 0x9442f880130126 0x1cc42e4800f100e 0x21540ed86151302) (w 0x244c388815500da 0xe4018807901d6 0x7400281710c96 0x255c02e803f12ca)) (q (w 0x25c4494801f112e 0x344ba80070002 0x1e400a400b8006 0x25f41bc800a801f) (w 0xe40b58031001e 0x343258957007e 0x25c4002806d02e2 0x600389290002))) (q (q (w 0xd7c790819f0031 0x1afc00382531ce6 0x3f2005c0f900a6 0x2c2e6802b02a2) (w 0xc4ab80010d7e 0x2e0cf84ba8003 0x70c16783db0566 0x24a4182870f0342)) (q (w 0x66c03f400d800e 0x17f432282550252 0x25f425d8425192e 0x62406a8603033e) (w 0x19e427f80eb02ca 0x27bc4d88b8f0da6 0x26142af86bd12ea 0x4494817912e2)))) (q (q (q (w 0x12ea007c003000e 0x7d430080cf013e 0x21546cd84ab0606 0x3c3f6862f0b5e) (w 0x14494817903a6 0x25c44c2855f000e 0x341c5d4400f8002 0x3692008c9ef1362)) (q (w 0x9c3fe80990536 0x1bac1458517106a 0x20142e485f1014a 0x4e3a18615165e) (w 0x9540568caf0825 0x13c21f81930076 0x24a418184250f0e 0xc003800109ee))) (q (q (w 0x25f43018012802b 0x25144c08899002a 0xefc25581df0096 0x1fb40f18d9b10aa) (w 0x25d40b88fab0022 0x25c400380050abe 0x3c0018001112e 0x36489800d130a)) (q (w 0x34008cfdf12c9 0x4003800512e2 0x9400583da801b 0x5c18284d50386) (w 0x1c494800d0e22 0x8647fd86e88017 0x36402180b106de 0x1a6c3698c1f1996))))) (q (q (q (w 0x27ec49b897d0d32 0x166c35e8c3b05de 0x15a4388800502e2 0x1854494801f112e) (w 0x344ba800b130a 0x2e00180070002 0x2c4b281490fa5 0x1403688551226)) (q (w 0x24a400f88970ad2 0x2e0038001001a 0x2cba006c70f0cf9 0x74c7d58fe30f32) (w 0x9041d98171001e 0x185434380f917de 0x25c42af80050c06 0x7344be800d130a))) (q (q (w 0x54435f8083022a 0x2c0038929021a 0x44001800112ea 0x4003800512e2) (w 0x26bc2ce86fe8003 0x1a1c00680010e22 0xecc0e68083022a 0x2c35f810d02a2)) (w 0x480071252 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h20 h28 h36 h44 h58 h59 h60 h62 h64 h79 h92 h100 h108 h116 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720617 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3782,(R u1 Z5 1),(R u1 Z5 1)⟩,Z823,(R u100 Z1750 100),Z2646⟩,⟨⟨Z181,Z3946,Z181,Z181⟩,(R u85 Z1064 85),(R u101 Z1937 101),(R u57 Z2928 57)⟩,⟨⟨Z476,Z4052,Z476,Z476⟩,Z1224,(R (R Z2141 u44 44) u58 58),(R u127 Z3261 127)⟩,⟨⟨Z593,(R Z4156 u60 60),Z593,Z593⟩,(R u62 Z1516 62),(R Z2380 u126 126),Z3524⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3833,(R u1 Z38 1),(R u1 Z38 1)⟩,Z903,(R u100 Z1797 100),(R u62 Z2771 62)⟩,⟨⟨Z288,Z3985,Z288,Z288⟩,(R u21 Z1086 21),(R u101 Z1996 101),(R u121 Z2944 121)⟩,⟨⟨Z500,Z4072,Z500,Z500⟩,(R u121 Z1274 121),(R (R Z2195 u44 44) u59 59),Z3321⟩,⟨(R (R Z668 u69 69) u79 79),(R u15 Z1556 15),(R u127 Z2425 127),Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3896,(R u65 Z71 65),(R u65 Z71 65)⟩,Z936,(R (R (R u100 Z1868 100) u108 108) u116 116),Z2842⟩,⟨⟨Z375,Z4009,Z375,Z375⟩,(R u21 Z1144 21),(R u100 Z2043 100),(R u121 Z3039 121)⟩,⟨⟨(R u15 Z518 15),Z4095,(R u15 Z518 15),(R u15 Z518 15)⟩,(R Z1337 u92 92),Z2299,Z3378⟩,⟨(R u15 Z747 15),(R Z1627 u28 28),Z2485,Z3668⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3924,(R u65 Z126 65),(R u65 Z126 65)⟩,Z988,Z1905,Z2893⟩,⟨⟨(R u65 Z443 65),(R Z4030 u20 20),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1192,(R u57 Z2070 57),(R u62 Z3178 62)⟩,⟨⟨Z548,Z4128,Z548,Z548⟩,(R Z1392 u92 92),Z2342,Z3456⟩,⟨Z791,(R Z1657 u92 92),(R Z2590 u116 116),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z828 u79 79),(R u100 Z1754 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u100 Z185 100),Z3951,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1069 85),Z1958,(R u121 Z2932 121)⟩,⟨⟨Z481,Z4057,Z481,Z481⟩,Z1231,Z2160,(R u127 Z3296 127)⟩,⟨(R Z613 u108 108),Z1527,(R u15 Z2386 15),Z3546⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R u1 Z43 1),(R u1 Z43 1)⟩,Z921,(R u100 Z1801 100),Z2792⟩,⟨⟨(R u15 Z305 15),Z3992,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u85 Z1105 85),(R u101 Z2000 101),(R u121 Z2976 121)⟩,⟨⟨Z504,(R Z4076 u60 60),Z504,Z504⟩,Z1305,Z2213,Z3327⟩,⟨Z690,(R u15 Z1565 15),(R (R Z2458 u44 44) u64 64),Z3617⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3903,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z959 u20 20),(R u37 Z1875 37),Z2855⟩,⟨⟨Z401,(R Z4017 u20 20),Z401,Z401⟩,(R u85 Z1158 85),(R u100 Z2048 100),(R (R Z3100 u92 92) u116 116)⟩,⟨⟨Z522,Z4114,Z522,Z522⟩,Z1341,(R u101 Z2311 101),Z3408⟩,⟨(R u15 Z779 15),(R (R Z1631 u28 28) u64 64),(R u57 Z2490 57),Z3689⟩⟩,⟨⟨⟨Z139,Z3930,Z139,Z139⟩,Z1027,(R u37 Z1909 37),Z2901⟩,⟨⟨Z455,Z4036,Z455,Z455⟩,Z1202,(R u121 Z2093 121),(R u62 (R Z3183 u58 58) 62)⟩,⟨⟨(R Z560 u79 79),Z4134,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u85 Z1482 85),(R u62 Z2348 62),Z3467⟩,⟨Z795,(R u37 (R u1 Z1677 1) 37),Z2594,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R u65 Z862 65) 85),Z1758,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z247,Z3955,Z247,Z247⟩,(R u21 Z1077 21),(R u37 Z1969 37),(R u121 Z2936 121)⟩,⟨⟨Z489,Z4061,Z489,Z489⟩,(R u57 Z1242 57),(R Z2166 u108 108),(R u127 Z3300 127)⟩,⟨(R (R Z617 u92 92) u108 108),Z1538,(R u15 Z2395 15),Z3566⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,Z925,Z1817,Z2806⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z3998,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R u85 Z1109 85),Z2021,(R Z2998 u126 126)⟩,⟨⟨Z508,Z4084,Z508,Z508⟩,(R (R Z1312 u28 28) u58 58),(R Z2219 u108 108),Z3337⟩,⟨Z713,Z1584,Z2465,Z3632⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3909,(R u1 Z102 1),(R u1 Z102 1)⟩,Z970,(R u101 Z1891 101),Z2875⟩,⟨⟨(R u1 Z408 1),(R Z4021 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1168 85),Z2052,(R (R (R Z3104 u92 92) u108 108) u116 116)⟩,⟨⟨(R u15 Z529 15),Z4118,(R u15 Z529 15),(R u15 Z529 15)⟩,(R (R Z1366 u28 28) u59 59),Z2329,Z3432⟩,⟨(R u15 Z783 15),Z1642,Z2551,Z3710⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3934,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R (R Z1040 u92 92) u116 116),(R u37 Z1913 37),(R Z2908 u116 116)⟩,⟨⟨Z465,Z4041,Z465,Z465⟩,Z1215,(R u121 Z2106 121),(R u127 Z3245 127)⟩,⟨⟨Z565,(R Z4138 u60 60),Z565,Z565⟩,Z1501,Z2362,Z3495⟩,⟨Z815,(R u101 (R u65 Z1704 65) 101),(R Z2616 u59 59),Z3761⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3828,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z883,Z1783,Z2766⟩,⟨⟨(R Z270 u5 5),(R Z3981 u20 20),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1081 21),(R u101 Z1985 101),(R u121 Z2940 121)⟩,⟨⟨Z496,Z4068,Z496,Z496⟩,Z1256,Z2170,(R Z3316 u126 126)⟩,⟨(R u15 Z622 15),(R Z1550 u126 126),Z2413,Z3572⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R u65 Z67 65),(R u65 Z67 65)⟩,Z930,(R u100 Z1857 100),Z2838⟩,⟨⟨Z366,Z4002,Z366,Z366⟩,(R u21 Z1130 21),Z2031,(R u121 Z3029 121)⟩,⟨⟨(R u15 Z513 15),Z4088,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1320,Z2276,Z3351⟩,⟨(R u15 Z727 15),(R u127 Z1597 127),Z2477,Z3645⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3920,(R u65 Z116 65),(R u65 Z116 65)⟩,Z982,(R u101 Z1896 101),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z4026 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1180,(R u100 Z2056 100),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z541,Z4124,Z541,Z541⟩,(R Z1388 u92 92),(R u62 Z2335 62),Z3437⟩,⟨(R u15 Z787 15),(R Z1653 u92 92),(R Z2565 u58 58),Z3716⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3942,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1933 101),(R u57 Z2924 57)⟩,⟨⟨Z472,Z4045,Z472,Z472⟩,Z1220,Z2126,(R u127 Z3257 127)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4149,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1511,Z2373,Z3505⟩,⟨Z819,Z1732,(R Z2641 u116 116),Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3783,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z824 u79 79),(R u100 Z1751 100),Z2648⟩,⟨⟨(R u100 Z182 100),Z3947,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1065 85),(R u101 Z1938 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z477,Z4054,Z477,Z477⟩,Z1225,(R Z2142 u58 58),(R u127 Z3262 127)⟩,⟨⟨Z596,(R Z4157 u60 60),Z596,Z596⟩,(R u62 Z1518 62),(R Z2381 u126 126),Z3525⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3835,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z904 u20 20),(R u100 Z1798 100),(R u62 Z2773 62)⟩,⟨⟨Z289,Z3986,Z289,Z289⟩,Z1102,(R u101 Z1997 101),(R u121 Z2945 121)⟩,⟨⟨Z501,Z4073,Z501,Z501⟩,(R u121 Z1277 121),(R Z2196 u59 59),Z3322⟩,⟨(R (R Z670 u69 69) u79 79),Z1558,(R Z2430 u79 79),Z3614⟩⟩,⟨⟨⟨Z87,Z3899,Z87,Z87⟩,Z954,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u127 Z2849 127)⟩,⟨⟨Z396,Z4010,Z396,Z396⟩,Z1154,(R u100 Z2044 100),(R u121 Z3040 121)⟩,⟨⟨(R u15 Z519 15),Z4096,(R u15 Z519 15),(R u15 Z519 15)⟩,(R Z1338 u92 92),(R u101 Z2304 101),Z3380⟩,⟨(R u15 Z749 15),(R (R Z1628 u28 28) u64 64),(R Z2486 u108 108),Z3670⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3925,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1016,(R u37 Z1906 37),Z2895⟩,⟨⟨(R u65 Z446 65),(R (R Z4031 u20 20) u60 60),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1196,(R u57 Z2074 57),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨⟨Z554,Z4129,Z554,Z554⟩,Z1393,(R u62 Z2343 62),Z3458⟩,⟨Z792,(R Z1658 u92 92),(R Z2591 u116 116),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R u1 Z836 1) 21),Z1755,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u100 Z186 100),Z3952,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1073 85),(R u37 Z1959 37),(R u121 Z2933 121)⟩,⟨⟨Z484,Z4058,Z484,Z484⟩,Z1232,Z2161,(R u127 Z3297 127)⟩,⟨(R (R Z614 u92 92) u108 108),Z1529,Z2387,Z3559⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,Z922,Z1808,Z2795⟩,⟨⟨(R u15 Z308 15),Z3995,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u85 Z1106 85),Z2011,(R u121 Z2980 121)⟩,⟨⟨Z505,Z4081,Z505,Z505⟩,(R Z1309 u28 28),Z2214,Z3328⟩,⟨Z692,(R u15 Z1570 15),(R Z2459 u64 64),Z3618⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3905,(R u1 Z91 1),(R u1 Z91 1)⟩,Z967,(R u37 (R Z1888 u5 5) 37),Z2859⟩,⟨⟨Z402,(R Z4018 u20 20),Z402,Z402⟩,(R u85 Z1159 85),(R u100 Z2049 100),(R (R Z3101 u92 92) u108 108)⟩,⟨⟨(R u15 Z524 15),Z4115,(R u15 Z524 15),(R u15 Z524 15)⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2316 101),Z3410⟩,⟨(R u15 Z780 15),(R (R Z1632 u28 28) u64 64),(R u121 Z2516 121),Z3696⟩⟩,⟨⟨⟨Z141,Z3931,Z141,Z141⟩,(R Z1036 u92 92),(R u37 Z1910 37),Z2905⟩,⟨⟨Z459,Z4037,Z459,Z459⟩,(R Z1205 u20 20),(R u121 Z2096 121),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨(R Z561 u79 79),Z4135,(R Z561 u79 79),(R Z561 u79 79)⟩,(R u85 Z1488 85),(R u62 Z2349 62),Z3488⟩,⟨Z796,(R u101 (R u65 Z1692 65) 101),Z2604,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R u65 Z868 65) 85),Z1763,Z2753⟩,⟨⟨Z258,Z3956,Z258,Z258⟩,(R u21 Z1078 21),(R u37 Z1970 37),(R u121 Z2937 121)⟩,⟨⟨Z491,(R Z4062 u60 60),Z491,Z491⟩,(R u57 Z1245 57),(R Z2167 u108 108),Z3307⟩,⟨Z618,Z1540,(R u15 Z2400 15),Z3568⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,Z927,(R u100 Z1845 100),Z2812⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z3999,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u85 Z1111 85),Z2025,(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z510,Z4085,Z510,Z510⟩,(R Z1313 u58 58),(R Z2220 u108 108),Z3338⟩,⟨Z719,(R u127 Z1586 127),Z2471,Z3635⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3911,(R u1 Z103 1),(R u1 Z103 1)⟩,Z971,(R u101 Z1892 101),Z2878⟩,⟨⟨(R u1 Z411 1),(R Z4023 u20 20),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1169 85),Z2053,Z3105⟩,⟨⟨(R u15 Z530 15),Z4119,(R u15 Z530 15),(R u15 Z530 15)⟩,(R Z1367 u59 59),Z2330,Z3433⟩,⟨(R u15 Z784 15),Z1646,Z2560,Z3712⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3935,(R u100 Z174 100),(R u100 Z174 100)⟩,(R (R Z1041 u92 92) u116 116),(R u37 Z1915 37),(R Z2910 u116 116)⟩,⟨⟨Z466,Z4042,Z466,Z466⟩,Z1216,(R u121 Z2109 121),(R u127 Z3246 127)⟩,⟨⟨(R Z586 u28 28),Z4143,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u62 Z1504 62),Z2366,Z3496⟩,⟨Z816,Z1712,(R Z2618 u59 59),Z3762⟩⟩⟩,⟨⟨⟨⟨Z35,Z3829,Z35,Z35⟩,Z900,Z1785,(R u62 Z2767 62)⟩,⟨⟨(R Z272 u5 5),(R Z3982 u20 20),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1082 21),(R u101 Z1986 101),(R u121 Z2941 121)⟩,⟨⟨Z497,Z4069,Z497,Z497⟩,(R u121 Z1265 121),(R (R Z2191 u44 44) u59 59),Z3317⟩,⟨Z650,(R Z1551 u126 126),(R u127 Z2414 127),Z3574⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,Z932,(R (R (R u100 Z1865 100) u108 108) u116 116),Z2839⟩,⟨⟨Z369,Z4004,Z369,Z369⟩,(R u21 Z1131 21),(R Z2032 u36 36),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z515,Z4090,Z515,Z515⟩,Z1332,(R u37 Z2278 37),Z3352⟩,⟨(R u15 Z734 15),Z1606,(R Z2482 u108 108),Z3651⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3921,(R u65 Z117 65),(R u65 Z117 65)⟩,Z983,(R u101 Z1898 101),(R Z2885 u64 64)⟩,⟨⟨(R u65 Z437 65),(R Z4027 u20 20),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1182,Z2061,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z542,Z4125,Z542,Z542⟩,(R Z1389 u92 92),(R u62 Z2339 62),Z3439⟩,⟨Z788,(R Z1654 u92 92),(R Z2567 u58 58),Z3718⟩⟩,⟨⟨⟨Z178,(R Z3943 u20 20),Z178,Z178⟩,(R u85 Z1060 85),(R u101 Z1934 101),(R u57 Z2925 57)⟩,⟨⟨Z473,Z4046,Z473,Z473⟩,Z1221,Z2135,(R u127 Z3258 127)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4150,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1512,(R Z2376 u126 126),Z3517⟩,⟨Z820,(R Z1734 u36 36),(R Z2642 u116 116),Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3784,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z825 u79 79),(R u100 Z1752 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u100 Z183 100),Z3948,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1066 85),(R u101 Z1939 101),(R u121 Z2930 121)⟩,⟨⟨Z478,Z4055,Z478,Z478⟩,Z1226,(R (R Z2143 u44 44) u58 58),(R u127 Z3263 127)⟩,⟨⟨Z602,(R Z4162 u60 60),Z602,Z602⟩,(R u62 Z1519 62),Z2382,Z3534⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3837,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z906 u20 20),(R u100 Z1799 100),Z2776⟩,⟨⟨(R Z297 u69 69),Z3987,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1103 85),(R u101 Z1998 101),(R u121 Z2974 121)⟩,⟨⟨Z502,Z4074,Z502,Z502⟩,(R u121 Z1280 121),Z2209,Z3323⟩,⟨Z671,(R u15 Z1559 15),Z2435,Z3615⟩⟩,⟨⟨⟨Z88,(R Z3900 u20 20),Z88,Z88⟩,Z956,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u127 Z2850 127)⟩,⟨⟨Z399,(R Z4011 u60 60),Z399,Z399⟩,(R u85 Z1156 85),Z2045,(R u121 Z3041 121)⟩,⟨⟨Z520,(R Z4097 u60 60),Z520,Z520⟩,Z1339,(R u101 Z2307 101),Z3395⟩,⟨Z777,(R (R Z1629 u28 28) u64 64),(R Z2487 u108 108),Z3674⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3927,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1018,(R u37 Z1907 37),Z2899⟩,⟨⟨(R u65 Z447 65),Z4034,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1197,(R u57 Z2076 57),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨Z558,(R Z4130 u60 60),Z558,Z558⟩,(R u21 Z1461 21),(R u62 Z2345 62),Z3462⟩,⟨Z793,(R u37 (R u1 Z1666 1) 37),Z2592,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3791,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R u1 Z842 1) 21),Z1756,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u100 Z187 100),Z3953,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1960 37),(R u121 Z2934 121)⟩,⟨⟨Z486,Z4059,Z486,Z486⟩,Z1235,(R Z2164 u108 108),(R u127 Z3298 127)⟩,⟨(R (R Z615 u92 92) u108 108),Z1532,(R u15 Z2389 15),Z3563⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,Z923,Z1809,(R Z2803 u126 126)⟩,⟨⟨(R u15 Z309 15),Z3996,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u85 Z1107 85),Z2019,(R u121 Z2981 121)⟩,⟨⟨Z506,Z4082,Z506,Z506⟩,(R (R Z1310 u28 28) u58 58),(R Z2217 u108 108),Z3331⟩,⟨Z694,Z1580,(R (R Z2460 u44 44) u64 64),Z3619⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3907,(R u1 Z92 1),(R u1 Z92 1)⟩,Z968,(R u101 Z1889 101),Z2869⟩,⟨⟨Z404,(R Z4019 u20 20),Z404,Z404⟩,(R u85 Z1166 85),(R u100 Z2050 100),(R (R (R Z3102 u92 92) u108 108) u116 116)⟩,⟨⟨(R u15 Z525 15),Z4116,(R u15 Z525 15),(R u15 Z525 15)⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2317 101),Z3412⟩,⟨(R u15 Z781 15),Z1635,Z2537,Z3707⟩⟩,⟨⟨⟨Z146,Z3932,Z146,Z146⟩,(R (R Z1037 u92 92) u116 116),(R u37 Z1911 37),(R Z2906 u116 116)⟩,⟨⟨Z462,Z4039,Z462,Z462⟩,Z1213,(R u121 Z2100 121),(R u127 Z3240 127)⟩,⟨⟨(R Z563 u79 79),Z4136,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1496,Z2356,Z3489⟩,⟨Z797,(R u101 (R u65 Z1698 65) 101),Z2610,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3826,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R u65 Z873 65) 85),Z1765,(R u62 Z2764 62)⟩,⟨⟨Z261,Z3957,Z261,Z261⟩,(R u21 Z1079 21),(R u37 Z1972 37),(R u121 Z2938 121)⟩,⟨⟨Z492,Z4065,Z492,Z492⟩,(R u57 Z1248 57),Z2168,Z3309⟩,⟨(R u15 Z619 15),Z1543,Z2409,Z3569⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,Z928,(R u100 Z1848 100),Z2813⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4000,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1112 85),Z2026,(R u121 Z3027 121)⟩,⟨⟨Z511,Z4086,Z511,Z511⟩,(R (R Z1314 u28 28) u58 58),(R Z2221 u108 108),Z3339⟩,⟨Z720,(R u127 Z1588 127),Z2475,Z3639⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3915 u60 60),(R u1 Z104 1),(R u1 Z104 1)⟩,Z972,(R u101 Z1894 101),(R Z2880 u64 64)⟩,⟨⟨(R u1 Z417 1),(R Z4024 u20 20),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1170 85),(R u100 Z2054 100),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R u15 Z531 15),Z4120,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1381,(R u62 Z2332 62),Z3434⟩,⟨(R u15 Z785 15),Z1647,(R Z2562 u58 58),Z3713⟩⟩,⟨⟨⟨Z175,Z3936,Z175,Z175⟩,(R u21 Z1052 21),Z1931,(R Z2911 u116 116)⟩,⟨⟨Z469,Z4043,Z469,Z469⟩,Z1217,Z2112,(R u127 Z3247 127)⟩,⟨⟨(R Z587 u44 44),(R Z4145 u60 60),(R Z587 u44 44),(R Z587 u44 44)⟩,(R u62 Z1507 62),Z2368,Z3500⟩,⟨Z817,Z1729,(R Z2620 u59 59),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,Z901,(R Z1788 u36 36),(R u62 Z2768 62)⟩,⟨⟨Z284,Z3983,Z284,Z284⟩,(R u21 Z1083 21),(R u101 Z1987 101),(R u121 Z2942 121)⟩,⟨⟨Z498,Z4070,Z498,Z498⟩,(R u121 Z1268 121),(R (R Z2193 u44 44) u59 59),Z3318⟩,⟨Z651,Z1553,(R u127 Z2416 127),Z3578⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,Z933,(R (R u100 Z1866 100) u108 108),(R u127 Z2840 127)⟩,⟨⟨Z371,Z4007,Z371,Z371⟩,(R u21 Z1133 21),(R Z2034 u36 36),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z516,Z4093,Z516,Z516⟩,(R Z1335 u92 92),(R u37 Z2287 37),Z3353⟩,⟨(R u15 Z736 15),Z1609,(R Z2483 u108 108),Z3661⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3922 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,Z985,(R u101 Z1901 101),Z2887⟩,⟨⟨(R u65 Z440 65),(R Z4028 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1190,Z2064,(R u121 Z3150 121)⟩,⟨⟨Z546,Z4126,Z546,Z546⟩,(R Z1390 u92 92),Z2340,Z3452⟩,⟨Z789,(R Z1655 u92 92),(R Z2588 u116 116),Z3721⟩⟩,⟨⟨⟨Z179,Z3944,Z179,Z179⟩,(R u85 Z1061 85),(R u101 Z1935 101),(R u57 Z2926 57)⟩,⟨⟨Z474,(R Z4047 u60 60),Z474,Z474⟩,Z1222,(R (R Z2138 u44 44) u58 58),(R u127 Z3259 127)⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4151 u60 60),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u62 Z1513 62),(R Z2378 u126 126),Z3519⟩,⟨Z821,(R Z1735 u36 36),(R Z2644 u116 116),Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z827 u79 79),(R u100 Z1753 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z184,Z3950,Z184,Z184⟩,(R u85 Z1068 85),(R u101 Z1941 101),(R u121 Z2931 121)⟩,⟨⟨Z479,Z4056,Z479,Z479⟩,Z1227,Z2148,(R u127 Z3295 127)⟩,⟨(R Z612 u92 92),(R u62 Z1520 62),Z2383,Z3540⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,Z920,(R u100 Z1800 100),Z2791⟩,⟨⟨(R Z298 u69 69),Z3988,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1104 85),(R u101 Z1999 101),(R u121 Z2975 121)⟩,⟨⟨Z503,Z4075,Z503,Z503⟩,Z1288,Z2211,Z3325⟩,⟨Z684,(R u15 Z1561 15),(R (R Z2456 u44 44) u64 64),Z3616⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3901,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z957 u20 20),(R u37 Z1873 37),(R u127 Z2852 127)⟩,⟨⟨Z400,(R Z4012 u60 60),Z400,Z400⟩,(R u85 Z1157 85),Z2046,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨Z521,(R Z4098 u60 60),Z521,Z521⟩,(R Z1340 u92 92),(R u101 Z2310 101),Z3401⟩,⟨(R u15 Z778 15),(R Z1630 u64 64),Z2488,Z3680⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3929,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1021,(R u37 Z1908 37),Z2900⟩,⟨⟨(R u65 Z449 65),Z4035,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1198,(R u57 Z2080 57),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨⟨(R Z559 u79 79),Z4133,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u85 Z1475 85),(R u62 Z2346 62),Z3465⟩,⟨Z794,(R u37 (R u1 Z1672 1) 37),(R Z2593 u116 116),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3792,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R u1 Z847 1) 21),Z1757,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z188,Z3954,Z188,Z188⟩,Z1076,(R u37 Z1961 37),(R u121 Z2935 121)⟩,⟨⟨Z488,Z4060,Z488,Z488⟩,(R u57 Z1239 57),(R Z2165 u108 108),(R u127 Z3299 127)⟩,⟨(R (R Z616 u92 92) u108 108),Z1537,(R u15 Z2391 15),Z3564⟩⟩,⟨⟨⟨Z61,Z3873,Z61,Z61⟩,Z924,Z1811,(R Z2804 u126 126)⟩,⟨⟨Z336,Z3997,Z336,Z336⟩,(R u85 Z1108 85),Z2020,(R u121 Z2982 121)⟩,⟨⟨Z507,Z4083,Z507,Z507⟩,(R (R Z1311 u28 28) u58 58),(R Z2218 u108 108),Z3333⟩,⟨Z697,(R u127 Z1583 127),(R (R Z2461 u44 44) u64 64),Z3620⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3908,(R u1 Z101 1),(R u1 Z101 1)⟩,Z969,(R u101 Z1890 101),Z2872⟩,⟨⟨Z405,(R Z4020 u20 20),Z405,Z405⟩,(R u85 Z1167 85),Z2051,(R (R (R Z3103 u92 92) u108 108) u116 116)⟩,⟨⟨Z528,Z4117,Z528,Z528⟩,(R (R Z1365 u28 28) u59 59),Z2325,Z3417⟩,⟨(R u15 Z782 15),Z1641,Z2541,Z3708⟩⟩,⟨⟨⟨Z152,Z3933,Z152,Z152⟩,(R (R Z1039 u92 92) u116 116),(R u37 Z1912 37),(R Z2907 u116 116)⟩,⟨⟨Z463,Z4040,Z463,Z463⟩,Z1214,(R u121 Z2102 121),(R u127 Z3241 127)⟩,⟨⟨(R Z564 u79 79),Z4137,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1500,Z2359,Z3491⟩,⟨Z814,(R u101 (R u65 Z1703 65) 101),(R Z2615 u59 59),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3827,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 (R u65 Z875 65) 85),Z1782,Z2765⟩,⟨⟨Z262,(R Z3958 u60 60),Z262,Z262⟩,(R u21 Z1080 21),Z1983,(R u121 Z2939 121)⟩,⟨⟨Z495,Z4066,Z495,Z495⟩,(R u57 Z1251 57),(R Z2169 u108 108),Z3310⟩,⟨(R u15 Z621 15),(R Z1548 u126 126),(R u127 Z2411 127),Z3570⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R u65 Z66 65),(R u65 Z66 65)⟩,Z929,(R u100 Z1851 100),(R u127 Z2837 127)⟩,⟨⟨Z353,Z4001,Z353,Z353⟩,Z1129,Z2027,(R u121 Z3028 121)⟩,⟨⟨Z512,Z4087,Z512,Z512⟩,Z1319,Z2222,Z3341⟩,⟨Z722,(R u127 Z1592 127),Z2476,Z3641⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3918,(R u65 Z115 65),(R u65 Z115 65)⟩,Z980,(R u101 Z1895 101),(R Z2881 u64 64)⟩,⟨⟨Z429,(R Z4025 u20 20),Z429,Z429⟩,(R u85 Z1171 85),(R u100 Z2055 100),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z532,(R Z4121 u60 60),Z532,Z532⟩,Z1384,Z2333,Z3436⟩,⟨(R u15 Z786 15),Z1648,(R Z2563 u58 58),Z3715⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z3937 u60 60),(R u100 Z176 100),(R u100 Z176 100)⟩,(R u21 Z1057 21),(R u101 Z1932 101),(R u57 Z2923 57)⟩,⟨⟨Z471,Z4044,Z471,Z471⟩,Z1219,Z2117,(R u127 Z3251 127)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4148,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u62 Z1510 62),Z2370,Z3501⟩,⟨Z818,Z1731,Z2636,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3832,(R u1 Z37 1),(R u1 Z37 1)⟩,Z902,(R u100 Z1796 100),(R u62 Z2770 62)⟩,⟨⟨Z287,Z3984,Z287,Z287⟩,(R u21 Z1085 21),(R u101 Z1995 101),(R u121 Z2943 121)⟩,⟨⟨Z499,Z4071,Z499,Z499⟩,(R u121 Z1271 121),(R (R Z2194 u44 44) u59 59),Z3319⟩,⟨(R (R Z665 u69 69) u79 79),Z1554,(R u127 Z2420 127),Z3579⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3895,(R u65 Z70 65),(R u65 Z70 65)⟩,Z934,(R (R u100 Z1867 100) u116 116),(R u127 Z2841 127)⟩,⟨⟨Z372,Z4008,Z372,Z372⟩,(R u21 Z1140 21),(R u100 Z2042 100),(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨(R u15 Z517 15),Z4094,(R u15 Z517 15),(R u15 Z517 15)⟩,(R Z1336 u92 92),(R u37 Z2291 37),Z3372⟩,⟨(R u15 Z740 15),Z1620,(R Z2484 u108 108),Z3665⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3923,(R u65 Z125 65),(R u65 Z125 65)⟩,Z986,(R u101 (R Z1904 u69 69) 101),Z2888⟩,⟨⟨(R u65 Z441 65),(R Z4029 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1191,(R u57 Z2067 57),(R u62 Z3168 62)⟩,⟨⟨Z547,Z4127,Z547,Z547⟩,(R Z1391 u92 92),(R u62 Z2341 62),Z3454⟩,⟨Z790,Z1656,(R Z2589 u116 116),Z3722⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3945,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1062 85),(R u101 Z1936 101),(R u57 Z2927 57)⟩,⟨⟨Z475,Z4050,Z475,Z475⟩,Z1223,(R (R Z2140 u44 44) u58 58),(R u127 Z3260 127)⟩,⟨⟨Z592,Z4155,Z592,Z592⟩,(R u62 Z1515 62),(R Z2379 u126 126),Z3521⟩,⟨Z822,(R u100 Z1749 100),(R Z2645 u116 116),Z3780⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
