import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s2720568 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138553498501216) (lf 57349) (lf 57349)) (lf 15369281669) (lf 647245) (lf 1007715)) (node (lf 112711552868493) (lf 11879702695) (lf 51132995624981) (lf 3383707)) (node (lf 117110136348821) (lf 4228341811) (lf 139103053766813) (lf 3522871)) (node (lf 85837127663781805736280084) (lf 12953575599) (lf 13134568226422340206660) (lf 3391845))) (node (node (lf 4630683653) (lf 15503515783) (lf 7315628109) (lf 8523833435)) (node (lf 82209907429036952849055752) (lf 106114751783057) (lf 1540282755446358038) (lf 3375385)) (node (lf 100615582834835) (lf 68723839311925) (lf 53332690001999) (lf 3227973)) (node (lf 12819030159) (lf 1441187618913386528) (lf 61029808136231) (lf 3211631))) (node (node (lf 2617434119) (lf 1433773) (lf 7449747535) (lf 1153060608667254972)) (node (lf 29138736029715) (lf 3959873587) (lf 6376087635) (lf 3244321)) (node (lf 1261025489527685140) (lf 139100906021021) (lf 14967070935) (lf 3375445)) (node (lf 53330676293657) (lf 55531042021381) (lf 1639370194458083372) (lf 3416479))) (node (node (lf 9731907719) (lf 12684992677) (lf 53331750395921) (lf 141304224555201)) (node (lf 83418980732527781374738436) (lf 12617949332) (lf 53332555767837) (lf 3178801)) (node (lf 10537361555) (lf 1564735) (lf 123709890961617) (lf 3293533)) (node (lf 106113677893777) (lf 118211393151111) (lf 17114718439) (lf 116558702215196)))) (node (node (node (node (lf 1106053) (lf 2064508) (lf 1106053) (lf 1106053)) (lf 1026919682631049348) (lf 1695949) (lf 811059)) (node (lf 9731956871) (lf 16040452263) (lf 1531270608053633044) (lf 3457297)) (node (lf 1237015) (lf 12685107355) (lf 139103322218701) (lf 3309885)) (node (lf 121508719730843) (lf 17114325179) (lf 129757943210180) (lf 3539301))) (node (node (lf 13221568645) (lf 11208532105) (lf 14832771277) (lf 68727732019293)) (node (lf 7674638256168252850312) (lf 11879686289) (lf 123709622509781) (lf 3490073)) (node (lf 14429659287) (lf 33538661785629) (lf 69825364418639) (lf 3424585)) (node (lf 999903581619568790) (lf 1153027620231151792) (lf 13208364209916567142438) (lf 3342703))) (node (node (lf 11208302727) (lf 1417261) (lf 14027448519) (lf 1720444884831944766)) (node (lf 46732801122323) (lf 33538661834789) (lf 104576584825608357357961242) (lf 3326245)) (node (lf 119307280507017) (lf 106115557073053) (lf 17114587343) (lf 3490133)) (node (lf 10805813393) (lf 125908377182341) (lf 15906676909) (lf 3359103))) (node (node (lf 10268778629) (lf 15906218125) (lf 123709085573265) (lf 3187075)) (node (lf 117108257235091) (lf 1499191) (lf 68725718556749) (lf 3326257)) (node (lf 12550627475) (lf 69823350956087) (lf 9445746397716005191888) (lf 3342687)) (node (lf 123708011454617) (lf 126457663250566) (lf 17114718383) (lf 123157382692916)))) (node (node (node (lf 1089541) (lf 56628540137479) (lf 1679437) (lf 2089175)) (node (lf 13892706439) (lf 8781505959783715618958) (lf 120960776315076) (lf 3227925)) (node (lf 47830433718279) (lf 35738222026805) (lf 121510330736797) (lf 3350935)) (node (lf 8117288054694580748428) (lf 9371810785588751548590) (lf 1062977070777794724) (lf 3457383))) (node (node (lf 11074183301) (lf 127555161342116) (lf 13758931085) (lf 1711436586065559612)) (node (lf 1812111379) (lf 11879686289) (lf 123159866687700) (lf 3277083)) (node (lf 14429642899) (lf 95507501207548606221221916) (lf 140202833862875) (lf 3162443)) (node (lf 18143888220177) (lf 1153027620096835744) (lf 197919140266084) (lf 3506547))) (node (node (lf 7305658333200028598407) (lf 4094009381) (lf 14966972559) (lf 17249067261)) (node (lf 29138736029701) (lf 11363464594523139899412) (lf 53332555817045) (lf 3326247)) (node (lf 7969714099905612644488) (lf 139100905971885) (lf 53332690051105) (lf 3424599)) (node (lf 12953329817) (lf 5839118407) (lf 139104127590573) (lf 3506559))) (node (node (lf 15944059559941) (lf 4228259887) (lf 14027432081) (lf 3260675)) (node (lf 86321931657349) (lf 1396149973036711958) (lf 105180088500219139439820828) (lf 3424565)) (node (lf 1286173) (lf 11732417495893935570990) (lf 9445746397715736690848) (lf 3473761)) (node (lf 55528894275589) (lf 7047094341) (lf 17248886993) (lf 1572928)))) (node (node (node (lf 4630585349) (lf 11745419399) (lf 5436448781) (lf 1761463)) (node (lf 26940249612297) (lf 1369121227842879504) (lf 990910679573102740) (lf 3162391)) (node (lf 10256632912558071889926) (lf 68723570860085) (lf 9298154428528259072156) (lf 3473729)) (node (lf 10805797015) (lf 1441187619047702576) (lf 61029942616103) (lf 3342697))) (node (node (lf 1105927) (lf 127555161325704) (lf 8707854109071898083468) (lf 140754468831452)) (node (lf 10403094675) (lf 12953460881) (lf 1794139) (lf 3391773)) (node (lf 1253401) (lf 106115557187741) (lf 15101321431) (lf 3293515)) (node (lf 53328528777233) (lf 6778691653) (lf 1941613) (lf 3219847))) (node (node (lf 13745036271621) (lf 7315234829) (lf 6510223439) (lf 17249067201)) (node (lf 46731190509573) (lf 11363464594523139899412) (lf 51133398294557) (lf 3260715)) (node (lf 972865490711117960) (lf 9298023808194401697948) (lf 12986944728738600452128) (lf 3391835)) (node (lf 15101075617) (lf 56630687948871) (lf 69826438291503) (lf 1179664))) (node (node (lf 95117487743109) (lf 7449468967) (lf 5704933395) (lf 3416479)) (node (lf 117108257235077) (lf 104465886920854) (lf 139103322218715) (lf 3408183)) (node (lf 51131384602653) (lf 12953575611) (lf 1876069) (lf 3228003)) (node (lf 11611185285) (lf 1477224662940811272) (lf 1071986469257216176) (lf 123159664394326))))) (node (node (node (node (node (lf 155653) (lf 139653010145376) (lf 155653) (lf 155653)) (lf 99517413499013) (lf 745549) (lf 1007699)) (node (lf 918828891648401540) (lf 12819243183) (lf 51132995510293) (lf 3178765)) (node (lf 117110136283269) (lf 8254873627) (lf 123709890928845) (lf 3391803)) (node (lf 85837127663781805736280076) (lf 140200686117039) (lf 13134568226422340206628) (lf 3424613))) (node (node (lf 9463472261) (lf 100617059360903) (lf 7315496973) (lf 8523833403)) (node (lf 6493974569610265067656) (lf 12953460911) (lf 1540278906820018198) (lf 3408153)) (node (lf 118207768879251) (lf 35738221912093) (lf 69825498701911) (lf 3211591)) (node (lf 14966513807) (lf 106115557105825) (lf 13208364209916567371846) (lf 3244399))) (node (node (lf 4764917767) (lf 1532077) (lf 6375989319) (lf 2089087)) (node (lf 46730922074131) (lf 3691405331) (lf 8255168603) (lf 3178789)) (node (lf 1261021641035644936) (lf 106115557138605) (lf 17114587355) (lf 3391829)) (node (lf 53330676293649) (lf 11953940565911115702276) (lf 1639378441399271468) (lf 3441021))) (node (node (lf 10268778631) (lf 15906218149) (lf 6510223377) (lf 17248821441)) (node (lf 83418980840616371454885892) (lf 12148048020) (lf 68725987057741) (lf 3211569)) (node (lf 12550643867) (lf 35738356244535) (lf 141302345474265) (lf 3342685)) (node (lf 123705863938193) (lf 127008023044231) (lf 16040911055) (lf 123155772080156)))) (node (node (node (node (lf 1204357) (lf 2080894) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 1794253) (lf 679987)) (node (lf 96216999387271) (lf 12819226767) (lf 12544200348022960848916) (lf 3522833)) (node (lf 30238247673875) (lf 12819325083) (lf 123709890863261) (lf 3162431)) (node (lf 103914654638229) (lf 12819292335) (lf 129757943210148) (lf 3359079))) (node (node (lf 10000375941) (lf 11879620745) (lf 15906513101) (lf 68726792364093)) (node (lf 7674638256168252833928) (lf 1450157) (lf 119311441764505) (lf 3522841)) (node (lf 100615582834823) (lf 68723570810925) (lf 12913153249393756520526) (lf 3457353)) (node (lf 999903581619568782) (lf 1153027620231151776) (lf 1071984270166769830) (lf 3482023))) (node (node (lf 13355786375) (lf 3288703013) (lf 14966989007) (lf 1720444884026638398)) (node (lf 15944596496389) (lf 33538661834773) (lf 14967070875) (lf 3211559)) (node (lf 119307280490633) (lf 139101174472877) (lf 9371954918371161194702) (lf 3539285)) (node (lf 12953329821) (lf 116561924366468) (lf 16980484301) (lf 3383707))) (node (node (lf 10268844169) (lf 8707709976289488437388) (lf 14027448465) (lf 3195139)) (node (lf 99516339626131) (lf 34638307680279) (lf 51132995575837) (lf 3227955)) (node (lf 14698111123) (lf 69823350956079) (lf 8302034753247350751392) (lf 3375457)) (node (lf 123708011454609) (lf 4765294601) (lf 16040714415) (lf 1474612)))) (node (node (node (lf 872488965) (lf 1324087980348203014) (lf 5436448837) (lf 2089143)) (node (lf 13892968591) (lf 1450033) (lf 120960776315028) (lf 3277077)) (node (lf 47832447000599) (lf 35738222026781) (lf 139103053717661) (lf 3375425)) (node (lf 8117414157133615939732) (lf 1581121) (lf 1892455) (lf 3506535))) (node (node (lf 13221666949) (lf 1044931881714614408) (lf 15906611405) (lf 14020088513050138345532)) (node (lf 1812127763) (lf 12953460881) (lf 119311374647448) (lf 3293467)) (node (lf 12282159239) (lf 95509714830349899919622172) (lf 15101321435) (lf 3195211)) (node (lf 35736342732825) (lf 1613893) (lf 15638257893) (lf 3252619))) (node (node (lf 1122313) (lf 3020201997) (lf 16040714383) (lf 141304359002337)) (node (lf 46730922074117) (lf 1387141674136125476) (lf 68725987057755) (lf 3162411)) (node (lf 972865490711134356) (lf 139100905971869) (lf 1585320401457348688) (lf 3473751)) (node (lf 15100813465) (lf 6912925767) (lf 1135037413527748780) (lf 3539327))) (node (node (lf 42333143965709) (lf 7449485359) (lf 15101206673) (lf 3293443)) (node (lf 99516339658901) (lf 1396146124410372118) (lf 105181121531399715726917660) (lf 3506485)) (node (lf 33537051025429) (lf 11732696719620923932718) (lf 9445746396616225063072) (lf 3490145)) (node (lf 1315079681447600132) (lf 5436383241) (lf 17248886961) (lf 123159530176596)))) (node (node (node (lf 1409392645) (lf 15503581351) (lf 6241755205) (lf 8523849851)) (node (lf 44533509398537) (lf 12953460911) (lf 1761367) (lf 3211543)) (node (lf 10256777027746147745798) (lf 68723570860061) (lf 1826911) (lf 3506497)) (node (lf 10403111055) (lf 1441187619047702560) (lf 57731273252903) (lf 3178861))) (node (node (lf 1543577607) (lf 483373) (lf 1695823) (lf 140754468831420)) (node (lf 84672462880915) (lf 3691421747) (lf 6376104027) (lf 3440925)) (node (lf 18143619768341) (lf 139101174472891) (lf 140202833862863) (lf 3342667)) (node (lf 53330676293661) (lf 5704818693) (lf 68726792429645) (lf 3342715))) (node (node (lf 1677795333) (lf 11879686309) (lf 53331750412305) (lf 141304358772929)) (node (lf 46732801187861) (lf 1387141674136010772) (lf 68725718605853) (lf 3309867)) (node (lf 1269787) (lf 9298023808194401632412) (lf 1585320401457250336) (lf 3490139)) (node (lf 88521223381137) (lf 56630687883271) (lf 69826438094895) (lf 85772107743256))) (node (node (lf 112709673787525) (lf 4228243471) (lf 6107619411) (lf 3449251)) (node (lf 117110136316053) (lf 4228358203) (lf 123709890977949) (lf 3424567)) (node (lf 51131384569877) (lf 140200686117051) (lf 59930162520101) (lf 3309923)) (node (lf 15369347237) (lf 1477237857080344584) (lf 1153052362329948336) (lf 1753174))))) (node (node (node (node (node (lf 155655) (lf 1867876) (lf 155655) (lf 155655)) (lf 125906229502117) (lf 745551) (lf 1007667)) (node (lf 918828892453707908) (lf 12819226791) (lf 1531274456545771588) (lf 3244301)) (node (lf 6641530511650192507012) (lf 94905178124558541550665754) (lf 139103322218709) (lf 3178813)) (node (lf 85837127663781805736230924) (lf 17114341567) (lf 13134550210374361710628) (lf 3457381))) (node (node (lf 10000343173) (lf 1035927981531652230) (lf 100344827939109294114897932) (lf 13946306041455445753914)) (node (lf 7674566190327676371080) (lf 11879702673) (lf 1540282755446259734) (lf 3424537)) (node (lf 10268893319) (lf 68723839311917) (lf 69825498701903) (lf 3375433)) (node (lf 855771900466610318) (lf 141300197728433) (lf 13208364209916567371814) (lf 3285391))) (node (node (lf 4765048839) (lf 1532079) (lf 7449731143) (lf 1720444884832075870)) (node (lf 29139004465171) (lf 11289668611578937106450) (lf 6376087579) (lf 3227941)) (node (lf 1261025489527685128) (lf 106115557138589) (lf 14967038159) (lf 3424597)) (node (lf 10625756950164750401552) (lf 125908377247941) (lf 16980484325) (lf 3506557))) (node (node (lf 84122371432581) (lf 12684992653) (lf 12396644407632502292496) (lf 1157564759124213952)) (node (lf 86321931657363) (lf 103366241058964) (lf 53332555702301) (lf 3244337)) (node (lf 14698127515) (lf 69823350956091) (lf 123709890961569) (lf 3211615)) (node (lf 123708011454621) (lf 126458200178887) (lf 16040911023) (lf 126454307012636)))) (node (node (node (lf 1204359) (lf 30239724199943) (lf 1794255) (lf 1666398938913718322)) (node (lf 11745239183) (lf 16040583343) (lf 1531274456545656852) (lf 3490067)) (node (lf 47830433718291) (lf 104466222637210) (lf 139103322218653) (lf 3211583)) (node (lf 121508719730829) (lf 17114325175) (lf 127558718357668) (lf 3408231))) (node (node (lf 11074117765) (lf 15637717129) (lf 14832738501) (lf 1711436586065690716)) (node (lf 1204243) (lf 106114751766673) (lf 123709622509721) (lf 3195163)) (node (lf 118207768879239) (lf 68723570810909) (lf 12913288357932669026382) (lf 3490121)) (node (lf 999903581619536014) (lf 9445602264933595480224) (lf 1908841) (lf 3359091))) (node (node (lf 13355835527) (lf 4094042157) (lf 14027448463) (lf 14093884496544365527102)) (node (lf 29139004497941) (lf 29140480991253) (lf 122060556427418) (lf 3227943)) (node (lf 119307817394313) (lf 139101174472861) (lf 1843297) (lf 3359063)) (node (lf 15100813469) (lf 125358017388676) (lf 16980484269) (lf 3408255))) (node (node (lf 684626317392527492) (lf 1433647) (lf 15101206733) (lf 3227907)) (node (lf 117108525670547) (lf 34638307581975) (lf 68725718556701) (lf 3375413)) (node (lf 14698373275) (lf 69823216705591) (lf 9445746397716005191840) (lf 3408225)) (node (lf 1351717) (lf 7047094343) (lf 1144045712428351662) (lf 1490998)))) (node (node (node (lf 1409359877) (lf 1324114368627269638) (lf 6241787981) (lf 1892567)) (node (lf 927837190414786694) (lf 35737416622097) (lf 118761551593620) (lf 3293461)) (node (lf 47832446984211) (lf 68723839311931) (lf 139103053652125) (lf 3408193)) (node (lf 8117414157133615939724) (lf 35738356260897) (lf 61029942616163) (lf 3539303))) (node (node (lf 13221798021) (lf 127554490237064) (lf 14832738445) (lf 1711436585126035516)) (node (lf 82814444134824463330082835) (lf 1581233) (lf 123159866687640) (lf 3326235)) (node (lf 14429642887) (lf 95509714816837451367415836) (lf 123710025162959) (lf 3244363)) (node (lf 53328528777241) (lf 5704884293) (lf 1908967) (lf 3449251))) (node (node (lf 13745036271623) (lf 7315234853) (lf 8781650092566125265038) (lf 141304359002305)) (node (lf 46732801155093) (lf 1387141674136125460) (lf 53332555816989) (lf 3195179)) (node (lf 972861642219094152) (lf 139100905906333) (lf 12986944728738600452128) (lf 3490135)) (node (lf 12953329809) (lf 5839052807) (lf 1957999) (lf 85771570872336))) (node (node (lf 9887797121270329483268) (lf 4228243495) (lf 5839167571) (lf 3326211)) (node (lf 117108525703317) (lf 1396149973036613654) (lf 105181121517887267174711324) (lf 3522869)) (node (lf 33537319477269) (lf 11732696719070832541742) (lf 6913040483) (lf 3514795)) (node (lf 1315106069726666756) (lf 7047094281) (lf 1153052362330144976) (lf 1736788)))) (node (node (node (lf 2483134469) (lf 12282290311) (lf 7315497029) (lf 8389615707)) (node (lf 82208726765350394861289480) (lf 11879702673) (lf 52232641372183) (lf 3277079)) (node (lf 10256777044238822162438) (lf 35738221977645) (lf 53332690034775) (lf 3522881)) (node (lf 12819062935) (lf 11806208975238779502624) (lf 61029808365639) (lf 3244397))) (node (node (lf 2617319431) (lf 483375) (lf 5436465223) (lf 140754468700348)) (node (lf 1220629) (lf 3959857203) (lf 8255152219) (lf 3490077)) (node (lf 18143619751945) (lf 103916399665309) (lf 15101321423) (lf 3391821)) (node (lf 35736342700049) (lf 6778560517) (lf 68726792429613) (lf 3375485))) (node (node (lf 1677860873) (lf 12685025453) (lf 6510223437) (lf 17249050849)) (node (lf 46732801122309) (lf 103915996881045) (lf 53332555767885) (lf 3326251)) (node (lf 1270064574820999186) (lf 9298010295745849426076) (lf 1585320401323032608) (lf 3178845)) (node (lf 106113677893785) (lf 12027736550504854511622) (lf 1648378493358686254) (lf 1245208))) (node (node (lf 95118293082253) (lf 7449600047) (lf 5839151123) (lf 3514795)) (node (lf 99516339626117) (lf 4094124083) (lf 139103053766869) (lf 3473719)) (node (lf 85835946946058649289785356) (lf 106115691372719) (lf 55531981545509) (lf 3342691)) (node (lf 12148056197) (lf 1477237857751449608) (lf 1153052362061512880) (lf 126458870415456))))) (node (node (node (node (node (lf 141838207991812) (lf 1884262) (lf 141838207991812) (lf 141838207991812)) (lf 125906229436549) (lf 181425459019852) (lf 811091)) (node (lf 1216014783430647814) (lf 11745419407) (lf 1531274456545771540) (lf 3211535)) (node (lf 7822122132367603810436) (lf 12819341499) (lf 123709890928797) (lf 3277117)) (node (lf 103914386186381) (lf 12819325111) (lf 13134568226422339960868) (lf 3506533))) (node (node (lf 11074084997) (lf 11879637157) (lf 14027432133) (lf 2072701)) (node (lf 7674638256168252850316) (lf 12953460909) (lf 999917878962077846) (lf 3473689)) (node (lf 12282175639) (lf 68723839311901) (lf 69825364451415) (lf 3408201)) (node (lf 999887088542466190) (lf 869299194305052832) (lf 13208337187768711561254) (lf 3309935))) (node (node (lf 10134560903) (lf 12483674284) (lf 7449862223) (lf 1720444884832075838)) (node (lf 46731190509587) (lf 1482805) (lf 8255135771) (lf 3309861)) (node (lf 1261025489527668744) (lf 139101174472885) (lf 17114587351) (lf 3473749)) (node (lf 10805813401) (lf 117111747289221) (lf 15906676941) (lf 3539325))) (node (node (lf 9731907717) (lf 15906349229) (lf 15101206735) (lf 3162371)) (node (lf 99516071190675) (lf 103366241058964) (lf 68725987057693) (lf 3309873)) (node (lf 120409073885339) (lf 35738356211759) (lf 141302345441441) (lf 3318163)) (node (lf 123705863905425) (lf 117661570228358) (lf 17114718415) (lf 1277980)))) (node (node (node (lf 9798992004) (lf 56628540203047) (lf 14631420108) (lf 2089191)) (node (lf 13892722831) (lf 16040452239) (lf 121510599237829) (lf 3178773)) (node (lf 30238247673863) (lf 1548349) (lf 139103053717709) (lf 3277119)) (node (lf 6936696433977169445004) (lf 17114325167) (lf 129757741613220) (lf 3424615))) (node (node (lf 13221601413) (lf 96768164659336) (lf 15906480325) (lf 1711436586065690684)) (node (lf 1543675923) (lf 12953460909) (lf 123709622493337) (lf 3244315)) (node (lf 12282159251) (lf 68723570745373) (lf 123710025195735) (lf 3539273)) (node (lf 1318945) (lf 1153027620231053472) (lf 7047274597) (lf 3391859))) (node (node (lf 13355901063) (lf 7315267629) (lf 13893165199) (lf 1153061708313116862)) (node (lf 46731190542357) (lf 33538661720085) (lf 1810525) (lf 3309863)) (node (lf 720660063086346376) (lf 103915996946589) (lf 53332690051153) (lf 3408215)) (node (lf 10805780625) (lf 1630279) (lf 15906480301) (lf 3441023))) (node (node (lf 1155085) (lf 3288719399) (lf 123709085556881) (lf 3252619)) (node (lf 117110136283283) (lf 1396149973036711974) (lf 68725718491165) (lf 3391797)) (node (lf 981886983818403986) (lf 69823216672815) (lf 9445746397716005126304) (lf 3440993)) (node (lf 55528894341157) (lf 5436399625) (lf 17248936173) (lf 123158187999296)))) (node (node (node (lf 2483101701) (lf 12282355879) (lf 7315529805) (lf 1892535)) (node (lf 44531361882121) (lf 35737416605713) (lf 120960574849172) (lf 3326229)) (node (lf 47832446984199) (lf 33539064504349) (lf 9298167940976811278492) (lf 3440961)) (node (lf 8117414157133615890572) (lf 11806208975238779502624) (lf 61029942616135) (lf 3309929))) (node (node (lf 7231862348606289805445) (lf 127555161342088) (lf 15906480269) (lf 139104127525053)) (node (lf 10134659219) (lf 1450129) (lf 123159866671256) (lf 3375389)) (node (lf 14429905047) (lf 106115557187765) (lf 140202833862871) (lf 3260747)) (node (lf 35736342732817) (lf 6778626117) (lf 1908965) (lf 3187075))) (node (node (lf 1677795335) (lf 7315365933) (lf 1712209) (lf 17249067233)) (node (lf 29139004465157) (lf 1387137825643986964) (lf 68725718605909) (lf 3244331)) (node (lf 972865490711134344) (lf 9298023808194401697964) (lf 1585320401457348640) (lf 3539287)) (node (lf 15100813457) (lf 6912794631) (lf 69826438291535) (lf 123154966773776))) (node (node (lf 86321394720901) (lf 3154436111) (lf 6107603027) (lf 3350935)) (node (lf 99516071190661) (lf 11437260579116744491030) (lf 123709890978005) (lf 3359031)) (node (lf 51129505521685) (lf 106115691405495) (lf 194620404039779) (lf 3539297)) (node (lf 12148121765) (lf 1477237857751449668) (lf 1153052362330144944) (lf 139652204838996)))) (node (node (node (lf 2483200005) (lf 15503646887) (lf 5167947789) (lf 8389615675)) (node (lf 82209907356971112272592904) (lf 1450159) (lf 1540282755446358086) (lf 3326231)) (node (lf 10268893331) (lf 35738221977629) (lf 69825498701915) (lf 3547567)) (node (lf 14966546575) (lf 1441187619047604256) (lf 61029808365607) (lf 3309933))) (node (node (lf 4764803079) (lf 163831125229612) (lf 6376005711) (lf 139104060407996)) (node (lf 15944596496403) (lf 3557187603) (lf 6241869851) (lf 3522845)) (node (lf 10330320810210796666888) (lf 139100906021045) (lf 17114603743) (lf 3178833)) (node (lf 53328528744465) (lf 55531042086981) (lf 68726792233005) (lf 3391869))) (node (node (lf 84122371432583) (lf 15906250925) (lf 5436448785) (lf 17249050817)) (node (lf 83417800140907063963435012) (lf 12617949348) (lf 68725987057749) (lf 3457327)) (node (lf 1270064576834265106) (lf 9298023808193998979228) (lf 141302345490649) (lf 3277149)) (node (lf 123705863938201) (lf 127008023109831) (lf 1648386740299874350) (lf 98966515908636))) (node (node (lf 112710479126669) (lf 91277957943850287122137102) (lf 1744981) (lf 3547567)) (node (lf 117108525670533) (lf 8254890043) (lf 121510733455517) (lf 3506487)) (node (lf 85837127537679366701088780) (lf 12953575607) (lf 59930162274341) (lf 3375461)) (node (lf 15369412773) (lf 1477237857751433224) (lf 1153051262549885104) (lf 1835104))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x127a406c3d3093d 0x1f9a407c3d90a42 0xc3c18f863f0a26 0x1a943da876e9023) (w 0x80c1a782e69027 0x7f4173481581fa 0x186c324481781fa 0x206e23a84a09033)) (q (w 0x207631686030909 0xdee1bd8383048d 0x1e0240fc6030c91 0x1d3425248218f82) (w 0x514411c6a10d02 0x209e2188082904b 0x20a615d80d505a9 0x1c94415c7cb0e99))) (q (q (w 0x20be3e586f6905b 0x50417888318d42 0x20d606a88338576 0x1db441bc7c10f7d) (w 0x155c41dc62d1073 0x20fe2dd84e3107b 0x19a4420c6c303e9 0x252421c0070cce)) (q (w 0x44c0a04845851e 0x171401983cc908f 0x212631c84910926 0x1284425c82b0d41) (w 0x192430282f0909b 0x19f43e786ff109f 0x21463a887550cf6 0xbc2429c60b0941)))) (q (q (q (w 0x11d424348558576 0x21663e587c890af 0x33416a485b8f7a 0x217e305831f10bb) (w 0xde61bc8381048d 0x168a430c1d102ad 0x1f0435c48638aea 0x124a433c76d10cb)) (q (w 0x1f2c3a0486981f6 0x7643f8486b8e9a 0x1ed435d486d8ffe 0xb440c2886f8de2) (w 0x1a043d6860c90e3 0x1c52439c7410f5b 0x1ae635c88758f82 0x1daa43bc7b90e65))) (q (q (w 0x21ee3e488798f96 0x21ac244487d8ab6 0x22063da86f090ff 0x1c6c33e87730ab5) (w 0x1fba442c3971107 0x1fbe0ab81d310c2 0x202440586550fe1 0x1e443d58752910f)) (q (w 0x1ac43d287369113 0x20bc376488b880e 0x223e1c682f8911b 0x1d0a448c6070b09) (w 0x22563b688938f82 0x225e33c86ef05ad 0x157243cc8790e99 0x22663a186790eda))))) (q (q (q (q (w 0x1dca44dc879093d 0x227e38d889d8eea 0x57a450c8750ddd 0x1912181c4c70606) (w 0x1ed43a244c78c36 0x61424586bb1147 0x19f437982d68917 0x180c32248a58e92)) (q (w 0x22a630d8646914f 0x186c455c3690c91 0x22be3e58712915b 0xe7a356c7b90d59) (w 0x1f2434088b18e26 0x46634d81189167 0x12fe26284bf0ab1 0x91a2acc82f0e25))) (q (q (w 0x9dc177469b854e 0xad41d8427784f6 0x22de0e381a6916b 0xb4245cc2bb05ad) (w 0x19141ba42d18576 0x1fd21bac605057a 0x1af245dc7eb01f6 0x1d9c39c46bd8cfa)) (q (w 0x22f611f84070db6 0xea245fc0ef05c1 0x7dc17348c1856a 0x7441c283ae9187) (w 0x8fc33b86dc918b 0x231e10e82f88dbb 0x1612464c21d00a1 0xd4c31e48cb8c12)))) (q (q (q (w 0x233e2898492919b 0x91a34fc6770d3d 0x1f04377425b84b6 0x234e2e5864091a3) (w 0x1dd437948d58a2a 0x122246cc74911af 0x1d1a452c2bb114a 0x122446dc7850f56)) (q (w 0x58405d48dd8b0a 0x23861a982e091bf 0x1f22471c21705f1 0x22cc32548af915e) (w 0x239644c848c9167 0x1902473c7750e91 0x14e425348e98b72 0x1e2e3e5878a91d7))) (q (q (w 0x53a476c6210c91 0x14242b448ef83a2 0x23ce305848891e3 0x15c236dc6db047d) (w 0x233247ac1d30a7e 0x7dc11c48f78a1a 0xaac2ff48f9854e 0x128247ec5cd11f7)) (q (w 0x139c0c248ff903e 0x7741a683b09203 0x24162ac839a9207 0x241e34086f705e5) (w 0xb54484c8810f85 0x334273832d0c62 0x24363da87c29217 0x18c2487c9090c61)))))) (q (q (q (q (q (w 0x20bc3de491189ce 0x186c1b4863105de 0x24561b482ee9227 0xbba48bc7130735) (w 0x1efa48cc369120a 0x246e1cd887590ea 0x56248ec0bd02a9 0x132c2a5491f81e2)) (q (w 0x248630582d48997 0x177420388770f41 0x24963da87509247 0x1ed439449278f9e) (w 0xff43b7c76f0e53 0x1bea495c55b1253 0xbbc37dc7cf0f6a 0x1ecc336492d8c92))) (q (q (w 0x24c600386d7125f 0x24ce19f8351048d 0x101c003892f0e69 0x19e43df8630925f) (w 0x24de41c8630926b 0xaec16949398aba 0x24f6291849e9277 0x24fe3a187c10e4d)) (q (w 0x25060b285010999 0xbba4a1c369073d 0xd5412349458576 0x21ec32443558682) (w 0x19d633b8674928f 0x121433bc6070b01 0x1e0633c87430f02 0x1ef24a4c3b30b11)))) (q (q (q (w 0x1dd43aa494b9056 0xb824a7c6ff129b 0xe5440c495181d6 0x1ef43e785570c62) (w 0x1d44340867b0ed6 0x186c23a849f0e9a 0xda44a2475189be 0x138406d848692a7)) (q (w 0x255e30d863092ab 0xeaa41cc8390ab9 0x227c1cd495986ee 0x155a4aec55712b7) (w 0x22542ab489b9136 0x258618783ac92bf 0x18c24b1c475093d 0x22841cd49659236))) (q (q (w 0x155a4b3c2d51143 0x97c2fa4969926e 0x21e42ab496b8bfa 0x17d44b585d292db) (w 0x21d643a862e92d7 0x12944b7c94f05e5 0x1cb24b8c1130576 0x19fc355472d8eea)) (q (w 0x25ce1a483788d57 0x25d60e583b1075e 0x12124bbc3b90919 0x33c3ef49798772) (w 0x25ee45187c28fbf 0x1d243188603090d 0x1bcc33d867d0f86 0x19b4003467d8de2))))) (q (q (q (q (w 0xc3c414466d8cde 0x19ec3a284868cdf 0xb543e1860b0cf7 0x51a378c67d0c62) (w 0x21ac49e47458d46 0x174a3a4c475090e 0x10ae2fb85fd0856 0x1bc24bec1630351)) (q (w 0x18b24bfc0d50642 0x19fc3804981883a 0x260e10d82468e03 0x22e24c2c1630329) (w 0x19fc37a48b981aa 0x1bd6498823e8cff 0x1572498c72707ed 0x19f416a49878ede))) (q (q (w 0x3544c5c6051313 0xe9a4bfc97f0642 0x1b5c11f498d835e 0x263e4bd84868daf) (w 0x1cd420349918c5a 0x264e19b82468e6b 0x26561a7833d048d 0x12144cbc6030c61)) (q (w 0x1d0e33c87430f7e 0x150c4ccc1650999 0x1bbc3e086a29337 0x267e4108726933b) (w 0xb824d0c03105c1 0x1eac39549a384c2 0x1f7a4d2c6a70e57 0x181445547df81aa)))) (q (q (q (w 0x1bdc3e48915134f 0x58c18646f78d02 0x51c409855c8f93 0x26ae30286489353) (w 0x1a4d6c8930d45 0xe9a333c6690cce 0x212c251466986fe 0x212e23a8113108e)) (q (w 0x155a4d7c4e10aad 0x25bc25149b1836a 0x1d4629187509367 0x26d624389ad0281) (w 0x128a4dbc9ad090d 0x121c3a086810e9a 0x1a963da86a48d03 0x25b449e49b98e2e))) (q (q (w 0x11d449e49bb8a46 0x26fe02d8146937b 0x27062fe844907cd 0x128a4e1c3c90b19) (w 0xda44b249c58c16 0x3440a349c78c36 0x241648289449393 0x29a4e5c1610325)) (q (w 0x181431849cd80fa 0x1bbc3df89cf85aa 0xc8448246798cf2 0x1aa446b82d48ddf) (w 0x21e42ad47bf8282 0x51246bc4a510f3 0xac40534905934a 0x12661e48498934b))))))) (q (q (q (q (q (q (w 0x273a4e8c0ed11bd 0x2924e7c7c50de6 0x1ac05449d380ca 0x275e0b2819293ab) (w 0x26224ecc1c702a5 0xb4a4c4c32d01b6 0x11742a948a19142 0x101c43b876493b7)) (q (w 0x274e03b89d290ef 0x69a1abc30906ad 0x1c6c1d049dd82c2 0x1dce2ae87730eea) (w 0xbdc4efc94f0945 0x264e1a1899285ef 0x27524f0c26106b5 0x90c1af49d5856e))) (q (q (w 0x223416a435986b2 0xe7c2ac82f486bf 0x2796224856a93c7 0xee431a897b0909) (w 0x2626276898893cf 0x18c23e5c7cb0efd 0x36c276885712f6 0x180432649e9865a)) (q (w 0x13b442b49eb8b46 0x27be282849093db 0x121a4f8c08d0151 0x26b409f49f389da) (w 0x27de3da87ce93eb 0x1e0a49fc93f07fd 0xb7a3c1c62f121a 0x186c405490d9342)))) (q (q (q (w 0x121a4d0c65b0c62 0x91a4fcc81b10d6 0x4fa19cc3390692 0x263c31849b7936e) (w 0x186c4fdc4ed131f 0x27fe4cf83fa93fb 0x28062eb85d91179 0xfea501c6070b4d)) (q (w 0xf4c3404a05905a 0xa8c1d7468188ea 0x1dd43c985a6940f 0xce23aac7550c12) (w 0x28261d783b106fa 0xa8c123833912b1 0xbda4acca09055e 0x18ca17bc4a30eaa))) (q (q (w 0x236c2c0463392f6 0x27de4fb878e8eab 0xec4504c2af06f1 0x1e463d587909417) (w 0x15c2506c5390ae1 0x15ca507c4670a6a 0x1eac3c24a118a16 0x55c01281528f0b)) (q (w 0xb8418389e09427 0x3cc17349e185c6 0xddc1be869a942b 0x128a34dc3ab0762) (w 0x9c1734a179406 0x58c0c94a19804a 0x28762e2863a9437 0x128c2c287cb0e99))))) (q (q (q (q (w 0x1d362ba83d30772 0x1f9a12dc28304b5 0x1f2e05e80f313e6 0x18b250fc0fb0929) (w 0x19d40034a2192f6 0xc3c1b083aa8ceb 0x289615189929447 0xec41d7837d1325)) (q (w 0x28a604681ac944f 0x18c2515c0890151 0x81c1714a2d89da 0x28c62ba85a4945f) (w 0x1c724d1c9a305c5 0xa1c0d6471d8e3e 0x74c519c38b05f2 0x28de23980aa946b))) (q (q (w 0x169a016c02d032d 0x123251cc3d30aea 0xde41d749f593ea 0x1ed43c74a3b83b2) (w 0x1ed628284928f1f 0x28f61a5833b048d 0xd7251fc0db13e5 0x27e2520c241048a)) (q (w 0x1c741cf49f988ea 0x289c512869a9487 0xd0c15783b0944f 0x21162298844948b) (w 0x287a413c02f104d 0x76c4e94a1f8956 0x28e62d78a3893a7 0x1a1bac2bb06e9)))) (q (q (q (w 0x19ac00346738ce6 0x1e33880068cd7 0x8fa05ac68d0169 0x1b5411f46718da6) (w 0x8fe36c823e8d1b 0xb1213fc6df04fd 0x1c0c18242c58dd6 0x1b4e3988406860b)) (q (w 0x101a36ac733080d 0x1ce420346d98e6e 0x101e39d84068dbf 0x1322212c73d0849) (w 0x1d6c26446eb8eb2 0x1c0e3bc85768993 0x15da398c77d0aed 0x1ebc30645778ef6))) (q (q (w 0x18363d8860c8e67 0xc12312c7bb0c49 0x1f0421243058f82 0x1bae3e086ea884b) (w 0x1a22399c7c10e65 0x1eac13f46898f56 0x1aa63ba86a884ff 0x132205ac7750169)) (q (w 0x1c7c35f44c98eea 0x1a2e38f868a8d7f 0x1a62385c7b70e15 0x1edc33846998f6e) (w 0x1b4e3db86d28ce3 0x1a32335c7b90cd5 0x1ee436a468d8f72 0x1a463d986908dab)))))) (q (q (q (q (q (w 0x1b32362c7b30d89 0x1ecc39046cd8f66 0xb163d982c48e3f 0x1a381c7b30e05) (w 0x1e9411f40078f4a 0x1b663d286d8847f 0x1aca34ac7670d29 0x1d9c3b046b38ece)) (q (w 0x19ce3b386728e43 0x1b2236fc7670dbd 0x1c4435a46c98e22 0x1b4638886d08d6b) (w 0x1ba234bc7110d2d 0x102c42446e98e22 0x1cde2d7874c8e23 0x1bd615f82bd0de9))) (q (q (w 0x1ce60958121001d 0x1f4c39dc70105e1 0x1d360ff82e28e7b 0x19b23acc2670c79) (w 0x1284252847d07aa 0x1cc22f84248eb7 0x10962dd84ef076e 0x15a23b0c1fd05c5)) (q (w 0x214440d476788ce 0xe0e1c183ae8eeb 0x24ba3bcc37d075d 0x12323bdc47908ee) (w 0x33c472477d819e 0x26b424647a589c2 0xffa3d7c1470f57 0x7b42c247b1930e)))) (q (q (q (w 0x121405e860705ce 0x1ece4498821091a 0x234444988f305a9 0x1bc64c586f08f6f) (w 0xab615682a1048d 0xe9a3dcc10b0cd9 0x147c47647bb86c2 0x2126059815c8f83)) (q (w 0x2ea472c5411281 0x23b607581610262 0x1a72479c2ad0fb1 0x47608e869d800e) (w 0x1f044a0c87b0aad 0xbc24c3c4d10a3e 0x291e085898b8586 0x155a524c6190fd9))) (q (q (w 0x29362688a4b8a3e 0x121a2bec57d0e65 0x1dac4498859103e 0xbc2527c5570eda) (w 0x8fc3834a518c16 0x1a4a529c3350e0f 0x13545254a55800e 0x295e08084929497)) (q (w 0x29662a28541081d 0xbba52dc0bf0ce5 0xe141d64a5d8c0a 0x298603e80a294bf) (w 0x1a823dcc10f0f71 0x21644274a6390b2 0x213e3bb876b0e02 0x1c3a198c7050661))))) (q (q (q (q (w 0x8fe17d8373047e 0x125c218802f0799 0x18c21b9c101032e 0x1c3e18d87058c3e) (w 0x29960988135001d 0x299e13882730c8d 0x29a613882730c95 0x170a535c0bd028d)) (q (w 0x93c20b86d30f36 0x9bc52e8a6694db 0x196452f4a5d84e2 0x1cfe369873e94bf) (w 0x1b5a537c24f0b85 0x101a162c301058a 0x9bc17a43018dd2 0x93431a46e984e2))) (q (q (w 0x29ce18a870494e3 0x297a52aca5501c5 0x10c2d34a758396 0x9cc1378a3094ef) (w 0x12341df877a94f3 0x111c2d14a7b890e 0xd1c1704a7d8886 0x29de0208a7694ff)) (q (w 0x1602372c66d0dc9 0x116439a4a818aea 0x2a161a382de9507 0x161e20d84210b0d) (w 0x29da543c4210b01 0x16e431c4a898aea 0x156c22086449517 0xd941cd4a8d8a4a)))) (q (q (q (w 0x2a460578a54951f 0xffa01ac035001d 0x93c5384a9388c6 0x28ae0ea8a2a94e3) (w 0x177254ac101092d 0x149432447a38f46 0x2a663118646952f 0xd4454dc5cd0c75)) (q (w 0x23c23580a6953b 0x178c1ef8454953f 0xf7e2a2808f08d6 0x170222ac6510c79) (w 0x1772550c6df0f3e 0xc545474aa38f52 0x2a963288a9c951f 0x1dbe2ad876f07fd))) (q (q (w 0x1572553c3270fcd 0x29ac24b49299252 0x1dbc3bb83b30d56 0x11dc2424a6b8ab6) (w 0x1a9438b839a9553 0x26e64dc81469557 0x2ab65328a59094d 0x20bc42c89a705e1)) (q (w 0x1a9c39583fe934f 0x2ac642c8648955f 0x2ace15c81d50759 0xf3255ac36f0db5) (w 0x10b62498495085a 0x255a005c00b01de 0x250440c44959236 0x250621f85569237)))))))) (q (q (q (q (q (q (q (w 0x1e5255bc61b12d1 0xc9c4b24ab98e02 0x21d41cd496589ce 0x149428f86de90eb) (w 0x149428f87349577 0x13840678a4e957b 0x2b063e9864a957f 0x155a44fc89f0aad)) (q (w 0x11842ae4ac389be 0x139c2ab446189ba 0xabc1518246958b 0x2b26231876e958f) (w 0x156a54eca9d06f5 0x1d0a565c1471026 0xb9a3d9c7b3061e 0x20bc1784acd868a))) (q (q (w 0xda44d34acf8e26 0x22c61b488b1134f 0x155c568c895090d 0x2b56187896895a7) (w 0x2b5e2ab887b0c89 0x2b662e5850f0c71 0x40456dc99505c1 0x2b7e04480a295bb)) (q (w 0x512549c05d1525 0x16ec2c04ae187de 0x10bc1e64ae3876e 0x16ec1df881c95cb) (w 0x157240ec8371126 0x83c17749419282 0x8441794ae786ce 0x1b6c36b86730f72)))) (q (q (q (w 0x110421e85a295d3 0x1e863d085de95d7 0x2bb60548023014d 0x1232577c2970741) (w 0x18ba578c3c101a6 0x118c2ad4af38642 0x21257bc1bf15eb 0x8e05380a90046)) (q (w 0x252042c1bb135d 0x14cc0d481a70516 0x1ccc3e64095881a 0x2be632e8638935f) (w 0x164257dc5c50c71 0x171c2ff4afd8b72 0x1dac41584a095ff 0x2c0e30184a09603))) (q (q (w 0x1f32580cb010aad 0xcb440c861b126a 0x180c4b4493589ce 0x1db44498a3f065a) (w 0x692582c4df0aae 0x20ac40d4b07811a 0x29141bd83aa9613 0x25a43018b009617)) (q (w 0x2c3e32c88c4961b 0x255241cc8390c69 0x280c4064b119126 0x1724102858a9407) (w 0x3c4032814e840b 0x16e422b85fa80cb 0x1df61dc877c9627 0x155a58ac3d30949))))) (q (q (q (q (w 0x44433a4947928e 0x101c3ad8b17821a 0x22242d14b198e6a 0x22242d34b1b894a) (w 0x2c7e1dc88dc963b 0x124a590c5750b5e 0x2c243504b238952 0x2c9628286409613)) (q (w 0x12224fbc9f70c8d 0x11ec5804b278eaa 0x2cae269851d1653 0xc94538ca710741) (w 0x12ec2608486965b 0x2cc608984a2965f 0x124a599c2bb05a9 0x50259ac4910066))) (q (q (w 0x6d42708b378f56 0x1a448f4b39819e 0x2cf60da855c9677 0x212a59fc1c10281) (w 0x1384246484b819e 0xda44284b41819e 0x148c0424b438a46 0x2d1646c82d4810b)) (q (w 0x6b25a3c5e90c9d 0x2d26327828f851e 0x15ba434c4af10d1 0x2d3632e8b4b88e6) (w 0xb9a049c0930359 0x14d44f24b4f83fe 0x179c29d864e93cb 0x23d632b88f496a3)))) (q (q (q (w 0x1ec25a9c0db05a9 0xad44814b5588c6 0x2d5e15a88c49207 0x5625acc1d102a5) (w 0xd3431e4b5b83a2 0x24e29e809296bb 0x193a5afc53f0c9d 0x7d25b0c5e70a92)) (q (w 0x1cec3ab4b638d8a 0x2d960e883aa8e77 0x2d9e16a886f0301 0x73c5b4c06b029d) (w 0x1c544498b4096d7 0x2dbe567839a96db 0x1cac1fd4b718642 0x2dd60f2856e96e7))) (q (q (w 0x129a5bbc1d70ae1 0x162a1f0c13507c2 0x7342b64b798b8a 0x2df629e856896f7) (w 0x2dfe2e285cb0799 0x22b25c0c05d0289 0x18c11b4b838a46 0x12ac07a88ce970b)) (q (w 0x2e261bc83a6970f 0xe6a5c5c2bb0e65 0x2e3e1938b8d8366 0x13325c8c125029d) (w 0x2d142444b938a5e 0x2e5e29884cc972b 0xaec5ccc36905e1 0x2dda5cec1131737)))))) (q (q (q (q (q (w 0x1c045604b778a7e 0x2e7e43e864a9583 0x11c45d0c07f0155 0x2e960f685909747) (w 0xe6a5d3c5eb0bed 0x77c0a94ba98376 0x2eb622b856e9757 0x2ebe2e286510c71)) (q (w 0xb8a5d8c2cd0e65 0x74c0a94bb381f6 0xa40198154976b 0x7fc07382e2976f) (w 0x2eee0ef814e9773 0x211a5dec3210735 0x214c1794bbf81aa 0x2f0e1c487c89783))) (q (q (w 0x246448985511259 0xb7a5e2c3690c36 0xa7c2fb4bc783fe 0x2f2632083550bca) (w 0x2f2e10d829f046d 0x2f3621084bb080d 0x2f3e1b6836f1179 0x2f4626f861b1079)) (q (w 0x168c2d382790425 0x137c30d8ad68427 0x18fe1aa863e97a7 0x2f5606480dd0ce9) (w 0x2ea5ebc4df0e85 0x13e45c94bd981de 0x5be185816e9727 0x20bc089885305e1)))) (q (q (q (w 0xc1c123430b9056 0x18f431c826717b7 0x2f7e09382f897bb 0x960188025045d) (w 0x69a37ac6f505a9 0xcb4488416f82de 0xcac31849118c36 0x2f8e258815297c3)) (q (w 0x18d25b1cb630dad 0x234419582d304aa 0x148c47f4be5906e 0x11d439b4be786d2) (w 0x139c19389688e6f 0x2aae555814097d3 0x1d3a5f5c25d045d 0xee42c24bed8f66))) (q (q (w 0x2fc6081876097df 0x2fce10b838b05f1 0x79e23981e70151 0x1282453c8a70941) (w 0x1bec323496f92de 0xf2a5fbc36917eb 0x7a41d74bf9885e 0x186c291864497f7)) (q (w 0x2ffe26f885697fb 0x10aa600c4630ab9 0x2e22601c6590bc2 0xcdc5e34c0583a2) (w 0x30260d88146980f 0x29144c9837b140d 0x16d411b4a079616 0x18f2605c2b51617))))) (q (q (q (q (w 0x5a405d4c0d8a26 0x30462258572981f 0x24f2609c6210e65 0x3056546843d0c06) (w 0x276260bc8d9090d 0x1a40ac49d98252 0x2476029891c9833 0x306e2e5846d0bfd)) (q (w 0x2f2a3dac4a90f69 0x13f43884bcb8b6a 0x2076274881c8e23 0x281a4b2c1bb12c9) (w 0x196454e4a078cb2 0x1e960da87a4953b 0x2f2255fc1b5157d 0x13742034bc98b6a))) (q (q (w 0x32c52d4c1d89a2 0x307e5d8848894b7 0xbec36b8a010e05 0x2064322825704fa) (w 0x1ccc37587d10c5a 0x206c3a7894d106e 0x11d416181150162 0x9f417d86d68163)) (q (w 0x18b440c864504ae 0x1d3c4a688370fa2 0x199c1ea81170946 0x2ad2375c68f0d22) (w 0x18b440c825705f6 0x1d3c4a688370fa2 0x18b412b86d6956b 0xbec1b787ad0f7a)))) (q (q (q (w 0x5cc2644c2185d6 0x1ccc165840701be 0x308432487cd0fa2 0x127c1e883d30e62) (w 0x19b43398675156a 0x5ce37581170226 0xb2e338879b0b81 0x206412b82fb06de)) (q (w 0x253441b87d10c5a 0x2c40b9881b0e9e 0xed41dd83b908ea 0x19d439887ac8163) (w 0xf541e9811505d6 0x216424f84a11032 0x2c424341739056 0x5cc3de87410c62))) (q (q (w 0x2c623a83b90776 0x95c0b9c6dd1545 0xf441e982fb06de 0x2064322862d0c62) (w 0x20ac42c87c5093e 0x2c4242874111ce 0x7c416b40b188ea 0xee449f848485d7)) (q (w 0x195c5a544c988ea 0x20bc4158bc08dd7 0x11f408684a28e63 0x12cc2b6493f87a6) (w 0x2ad658481409547 0x182c318897b13e5 0x1b9414c4b098c0a 0xbec17e82ee9697))))))) (q (q (q (q (q (q (w 0x168e1e985a29783 0xd443204c218aea 0x87411a4c238b9a 0x1d942964c2580c6) (w 0xf4c25147658daa 0x45416182f2984f 0x13a44c084849853 0x37a4c0c8371126)) (q (w 0x54a06fc6670d1e 0x562615c12301ce 0x103a616c4af03d2 0x125a617c5490a86) (w 0x47c00745178a2e 0x30ce5f88c31824a 0x23ba61ac0fb0e99 0x145a477cc3301f6))) (q (q (w 0x152c1474517879a 0x10a4147c6590bf2 0x10ce20483af0866 0x125c2178427051d) (w 0xebc28b84090866 0x3c5ec816b06f2 0x23bc0a6822d00c6 0x30d45d98993158e)) (q (w 0xd1c19b83451866 0x12ac5f880fb0686 0x8ba0a6c0fb05c2 0x8b45ad428f8432) (w 0x2fc45c2800e884f 0xe8c1158158885f 0x7fc005842e8457 0x8ae07d814d0456)))) (q (q (q (w 0x53407d822916b5 0x3ec17042299766 0xe8c213822a8747 0x3ec0a68bb30452) (w 0x160412a85c2829b 0x2f12114c6070b0a 0x15b2115c2bb0642 0x45c06f44279822)) (q (w 0x15ba06fc113022a 0x27ba217c46d0a16 0x6f457744338952 0xaec56783988a2f) (w 0x9945ed48ef86d2 0x22dc0c881930516 0x10408d428b8352 0x22f24f7c2f105de))) (q (q (w 0x103a567c5270a52 0x155a237c46f08d2 0x1fea577c55b082a 0x3a5adc7dd0956) (w 0x87411b4b8581ca 0x3c40074bc580c6 0x1b3c10a4bdb81ca 0x1b643af4bf18ce6)) (q (w 0x30ce06a89669823 0x30d63e9871d0735 0x1f640ed806b02ad 0x2b4a61bc7e70fba) (w 0x55a61cc51d09a2 0x1ce40078c3b80c6 0x15d458f4c3d9676 0x30fe0898ab4963f))))) (q (q (q (q (w 0x10f44974c41819e 0x841df80af0086 0x121424f881b0aa6 0x224c492889d090e) (w 0x11d43e687cf0fa2 0xf441fb4c438a46 0x6ec5624c4588b2 0xdbc5fa8944958b)) (q (w 0x17fa5fac20f0bb2 0x9c1184c478b8a 0x18144c44c49846e 0x260c2d54c4b93d2) (w 0x27fe4ff8580989b 0x13c6369875d09e1 0x313e30a83e9094d 0xb4c16a801f1085))) (q (q (w 0x466335811898a3 0x314e290851d0e69 0x2d4a62ac2730bb9 0xed44974b53863e) (w 0xaec08982f098af 0x316e2d9858a98b3 0x8525d6cbad07ed 0x148c0584c5d84f2)) (q (w 0x224c4bc4c5f8c36 0x55c05b815898c3 0x30b607c8c2c98c7 0x562632c0450cd9) (w 0x44c2524c6781f2 0xbcc3058b3098d3 0x31b623e873298d7 0x53a637c15b0351)))) (q (q (q (w 0x4542504c7181e2 0x121401080de98e7 0x70408988b081bf 0x2d0c25248b18a46) (w 0x141c2b74c758a46 0x31e62828b3498ef 0x7ca63dc3671179 0x4a40a74c7d803e)) (q (w 0x320613e88bc98ff 0x320e188831d0db9 0x20ac42c881f1019 0x13b45848872990b) (w 0x25fa439c32713e6 0xc9445e4b0989be 0xf4c5014c87862a 0xf6c08b8a169407))) (q (q (w 0x32260e0839e942f 0x280a645c82b184d 0x192a501c82b0f16 0xda45a188530e7a) (w 0x1b3a646c5230226 0x24b2109c2130ce6 0x2d0c63a88530b42 0x44c1b48c8d0a46)) (q (w 0x323e0f682da98eb 0x1e3c40686070b45 0x148c5fe87cf124a 0x324e29185529923) (w 0xfda64ac0d50f6d 0xe824cfc581133e 0x214c39e489f913e 0x44c456873d90a2)))))) (q (q (q (q (q (w 0x25ec4bc4c9786d2 0xb4a64cc62d12f7 0x1341f4488d911a 0x326e1dc8488809b) (w 0x16c3dc4c9d81aa 0x32861bf83ae993f 0x31a2651c30f05a9 0x42c0a04c698a46)) (q (w 0x14942eb8644994b 0x3541dc87b6994f 0x14e4254856a9953 0x135c5544cab8a0e) (w 0x1192656c3b91553 0x4bc4e844658e7e 0xffc20d855c8e7f 0x15c37249d188ba))) (q (q (w 0x18b2372c29900b6 0x11f43364caf89d2 0x187c18c862e9963 0x32d60e08bbc9967) (w 0x15724d8c4e71361 0xf46354cb789ba 0x1b2a635c113007e 0xd841cd4cb98d1a)) (q (w 0x32e665c82149977 0x32f61b583650db5 0x12624c0c4751301 0x92c169449981fe) (w 0x33060798be2997f 0x19b2638c06918e1 0xd8c36b4cc3822e 0x331e2588156998b)))) (q (q (q (w 0x169250bc211142d 0x16022d2c27504fa 0x1a744f74a6d94da 0xa601483ca8d3b) (w 0x332610581ed045d 0x7d2448c3b91121 0x3743364ccb8772 0x23de32e88f6999b)) (q (w 0x2a1e1df8a870909 0x14a424f8445098d 0x1b643af84f2999f 0x334620284f28ebf) (w 0x326a375c53f0dd5 0x195c3274cd388ea 0x335e2de862e99ab 0x29fc5428031020d))) (q (q (w 0x2a1658b8c1c8063 0x50a66cc3690c8d 0x11d424484a307d6 0xcce383833287d7) (w 0x101a383c3d1080d 0x149c294861b1302 0x1c1e58b870699b7 0x337618e81ef05b5)) (q (w 0x335a64ec4751939 0x3cc4704cd7864a 0xeec1e8892e99bf 0x1364275892e99c3) (w 0xed42034ce381b2 0x1114310840699cb 0x142673c64b0c92 0x10f42ad40518112))))) (q (q (q (q (w 0x1d741e886d299d3 0x1cd2675c41b09e6 0x3342676c4e909ae 0xbfc31244018802) (w 0x339424242ff897a 0x9ee13d8086897b 0x3382312c5c515f1 0x1eb2668c3b507aa)) (q (w 0x45405a42c98592 0x1f9428687fc816b 0x13ca3f2c60f0c7a 0x338a279c5870976) (w 0x4544c54587818e 0x5ec0bb839a8ffb 0x5ee16087ac82ef 0x5ea08cc0af0231))) (q (q (w 0x198c513417b8c3e 0x289e09982f89317 0xcc2670c3670db5 0x13ac3b243318ce2) (w 0x33962f4899299c7 0x196c1d78a250755 0x79445a465b870a 0xf3c2514a25868a)) (q (w 0xad45228a3a99df 0x33941d44a458cc6 0x33c64358c2699cb 0xce2679c2171325) (w 0xad43278a750bd2 0xdea67ac3850cb2 0xa9e1d583b1054e 0x16dc0fd85c90b21)))) (q (q (q (w 0x2b1c1c083ae99ef 0x33e66038b4f1326 0x18042618a7d0ec9 0x29f656383a68987) (w 0x2a744604cfb86f2 0x33f656383ae9183 0xa9c1a5833b06f6 0x195446042a78caa)) (q (w 0xd1c45a437b868e 0x28f456387788cab 0x2d1a34dc69b0676 0x23064998779871e) (w 0xe3c1234b4785c2 0x2440b781ac99ff 0x1dc01b4091824a 0x5be1908634806f))) (q (q (w 0xe62680c60505a5 0x340e1698c510496 0x3416188831d0db5 0x852680cd010c61) (w 0x19cc1b386cf184e 0x128a367c2f105e6 0x1612683c11707aa 0xe3c5a44d098aea)) (q (w 0x71c0e987e29693 0x126c23f8be29a17 0x34362a68127017a 0x1152687c1c717c5) (w 0x2cea460c6511182 0x2340514d118962 0x34561aa863c9a27 0x1540a24d178ca6))))))))) (q (q (q (q (q (q (q (q (w 0x231e09588c680ab 0x346614f82ab048d 0x1f468dc163048d 0x34761aa81970326) (w 0x122268fc12717c5 0x14b420d876917aa 0xa9a296c4bb0eca 0xe1c12342a783a2)) (q (w 0x58c53e47698716 0x331e0318cc694fb 0x462690c293072d 0x71c6604d2381ba) (w 0x34960fb82de9983 0xe72693c1610515 0x3f40074a7994f2 0x4623edc7db01d6))) (q (q (w 0x7bc16941198086 0x2d2468b4d29863a 0x34ae329853f0a1a 0x91a1bbc377048d) (w 0x85250dc3551436 0x34b661487fd04ea 0x2bbc58b843d080d 0x4ec069855b149a)) (q (w 0x341c33a4d2f8a46 0x33ea698c0c301a6 0x33ee0c9816382c6 0xe9c21a82b30105) (w 0x58c1bc8cfb031e 0x10d6330865482c7 0x289a32ac8931935 0x236c2c14cfb843a)))) (q (q (q (w 0x34ce186824691b7 0x24cc69ac76911c5 0x1a6a69cc3511a6f 0x289269dc66103b2) (w 0x19d425e4a258cc6 0x18c5c844bd8b0e 0x2e4608f8d268b0f 0x31e06c80c70979)) (q (w 0x28ea25eca0b16c9 0xd2c19d8a0b958e 0x2d9633084bd1477 0x315a1bbc37d06ed) (w 0x4cc007437d8776 0x34dc693c12f18af 0x34f63b082e11346 0x34fe06180d30ce9))) (q (q (w 0x8d26a0c76917bd 0x2a1a6a1c2210b66 0x351641088930aea 0x53a5b2c1d316c9) (w 0x351e05e80db1a16 0xe626a4c25505a5 0x15ba6a5c64718aa 0x353e32e8d4d88ce)) (q (w 0x91a4acc66312b1 0x29f26a8c76912fa 0x299c1cc4a7d8672 0x3743368cec9aa7) (w 0x355624484850192 0x355e1e98a05093d 0x30945e2838704b5 0x1344668425b918e))))) (q (q (q (q (w 0x356612881f4978b 0x356e4a28c5d0c95 0x19326aec52906f9 0x18ca62ec94518ba) (w 0x18ce51f84ed065a 0x49c5198adb0fd5 0x25ec4024d5f83be 0x13b4193874d12ae)) (q (w 0x2ed26b0c7e70fd6 0x357c6b04bb5824e 0x28cc56d4d5f8ffe 0x28e2519c7611a4e) (w 0x1faa444cc271112 0x146c56dc1cd1466 0x33c3ee4d63817a 0x357c6b18d658fce))) (q (q (w 0x11d405e851b0a46 0x20026afc5230ffe 0x2b6c3f4c7e91a7a 0x349c51a89329003) (w 0x2f417088091aca 0x1fac05e82e303fa 0x148c6af88010fd2 0x202a3f4c51b017a)) (q (w 0x1fa63f488018c26 0xb844d18d351329 0x2f451ac7611a4e 0x1604545880895b7) (w 0x20846b085670aca 0x14c3a7814f02aa 0xf4c1dc8d57093e 0x49c30b88070aea)))) (q (q (q (w 0x5563a6880508ea 0x138458081191135 0x5545f187ff035e 0x359406780d9024e) (w 0x126c23f8adb0fce 0x2f43f482e908ea 0x34bc24f41198fd6 0x11d44a6889d1036)) (q (w 0x46608c880082ab 0x35945ef8cf305c1 0x21b43f88a3306fe 0x159628d8523017a) (w 0x262a2b3c34505c1 0x2b5417047e983d2 0x1ffc0938be3035e 0x1f9c6b284ed0fd2))) (q (q (w 0x29fc404861b0ace 0x2f424d847f0fe2 0x95c19845658aca 0x18b417d827d04af) (w 0x137c40c84c70c62 0x15943f543318c36 0x349208cc1191002 0xbe41c58769132a)) (q (w 0x3f4007821d1a4e 0x2b422b2ca3501d6 0x1fa623a808509c2 0x34da439c61b10e5) (w 0x21cc40482e11346 0x349c30b88070aea 0x11d43b0874d100a 0x2fac16f48738fce)))))) (q (q (q (q (q (w 0x231c10e876903ee 0x3dc073800f00c6 0x186c19389fa9317 0x85c68c802493f7) (w 0x349c4868933067e 0x9623a89fb1012 0x2e43b488e31a65 0x243416f810703ee)) (q (w 0x262c23f80251a72 0x11d43f389fb1012 0x200408c856510e6 0x240958106804b) (w 0x24cc4f04107816e 0x205c693456585c2 0x7dc1bb4873868a 0x3c10e82f905be))) (q (q (w 0x205c43982e101d6 0x21ce01287f1068a 0xc3c318861b1001 0x27cc47387c505c2) (w 0x262e53f880909da 0x1ffc519c86d1489 0x202427689f90a46 0x3dc30980311016)) (q (w 0x42405b8107001e 0x1fc43f3898b08fe 0xddc471403188ea 0x3a083c3431326) (w 0x91c10e830d0172 0x7dc1bb88e305f2 0xc4083890d05be 0x11d43f887e71316)))) (q (q (q (w 0x9608c802510e6 0x1faa018c57513fd 0x22244034025804a 0xa7c117820b0436) (w 0x7f440b8069132a 0x42408f8125001e 0x309c2678bec8173 0x16d42f888070ad6)) (q (w 0x1f62083c3b908ea 0x1324234811980ba 0x13ec2858457081e 0x41c2b68571099e) (w 0x1f742598c970a36 0x126c23f81cd0172 0x255a08fc10908ea 0x132619384ed12f6))) (q (q (w 0x336c4a68d310911 0x11d437c86ff1126 0x22b40ba83308be3 0x253441b87d10c62) (w 0x27e440d8b010e9e 0x186c23a852309be 0x29c0c6856a82eb 0x11c036808d08e6)) (q (w 0x265414f8c49046e 0x2f446e418d839a 0xcc616f82e103da 0xbd4304820b031a) (w 0x325c28d85f105e2 0x2e408f87dd0966 0x11fc1dc84c90fce 0xda408484750936))))) (q (q (q (q (w 0x230c0b1411f8fda 0x1fc20b1c345102e 0x5d43ff811f1466 0x47e01287ed0212) (w 0x1a40c6c8df001d 0x3cc439c587029e 0x119c27d840e9187 0x262e2b8856d085e)) (q (w 0x17944158cef0b55 0x1cdc2c288070efe 0x262c083823103da 0x265414f83b908ea) (w 0xbd4304820b0662 0x325c28d85f105e2 0x230c3ee84b30226 0x11d424d847f0772))) (q (q (w 0x41e3f681cd06d2 0x5d40898cc10fb9 0x126c23f81070ffe 0x41e08f80250fda) (w 0x41c08fc4c90fcd 0x28943ff410788ea 0x3cc3ee811302ea 0x943f681cb02c6)) (q (w 0x2912198c1070fe2 0x317c3ff44c983b2 0xcc43f384ed0992 0x943f681070fe2) (w 0xcc632b898a820f 0x73429f80b90966 0x202c24d847508fe 0x17c65e182468993)))) (q (q (q (w 0x230a264c1070991 0x14fc19848c383be 0x11fc24d84b3039a 0x211a461c80b1186) (w 0x11d424489ad935a 0x41c26488c29467 0x230e570855c8993 0x42405c87dd0382)) (q (w 0x2e467a87f08173 0x424251881b0a36 0x1db43a786a308ea 0x2e626f83b90f66) (w 0x44c0e088c31661 0x28d60e18c009187 0x1f62461c8c3186e 0xe9c5498a7f8566))) (q (q (w 0x33041c281cb0fba 0x230c3f883450ffe 0x1c9c3a7876d0172 0x12c41dc87b30d46) (w 0x126c3f6847508fe 0x2e63ff84df02e2 0x2e2461cb1d1661 0x41c40580250992)) (q (w 0xf4c26189628173 0x1f14318860f100e 0x239c2dd874f0f1a 0xee44bc89e70f66) (w 0x1326405854d08ea 0x1f744f981b31359 0x26b63f384751aca 0x1f9c19384ed0991))))))) (q (q (q (q (q (q (w 0x1fc4436865a8993 0x41c405854d0992 0x29e440344c98172 0x147445e860f06ce) (w 0x1f146228ac50e1e 0x1c54393876d0f1a 0x1ecc47385bd0b76 0x11d41dc897913ce)) (q (w 0x1ffc19381bb09da 0x41c40587e70992 0x279e01287ed0172 0x309c53cc60f100d) (w 0xee43d9874f1517 0x193a3d9c4ed08ea 0x193e32c82b519ca 0x21823d9c7b30fcd))) (q (q (w 0x3dc00780630962 0x1f740e88be301ce 0x11fc3d981090226 0x13244f387f10936) (w 0x1fb4083880b0172 0x11cc2b940b9804a 0x126c23f84b30cba 0x1f740de87d919be)) (q (w 0x41e0d7880919be 0x234207893311a5 0x11cc4ea853d0a66 0x1f74264cb4d0cba) (w 0x1f9c0db81b30fb2 0x1ffc40481af020e 0x14f42074107899e 0x234e47b88088f67)))) (q (q (q (w 0x1ffa3afc3bf0ebd 0x332444449d591a6 0x11d45e588070e6e 0x27046264889853e) (w 0x8b439b88070bca 0x3c07382e303da 0xa7c444806900c6 0x222624d8933067e)) (q (w 0x18f24e0c53d1a9d 0x279e32e8c231112 0xbd2568c7ff099e 0x20bc1b487fd18ca) (w 0xf0435087650e6a 0x310451981410886 0x2b446b287dd1096 0x27543f384eb09b2))) (q (q (w 0x1322083c809020e 0xa3c00744eb83a6 0x53c07380f705ba 0x2560b58094851f) (w 0xb8c207822d1835 0x18c00780e7012a 0x24cc14f828f00d2 0x18f4404865d03a6)) (q (w 0x74c404865d1382 0x44c3ee84eb012b 0x1fb426781070212 0xb7a083c7ff1012) (w 0x17f42d58889044e 0x201c2da85e311fa 0x20ac2518c27079e 0x103c23389790e82))))) (q (q (q (q (w 0x19744f384f90a12 0x132404a422788ea 0x17ea04ac1d31012 0x24cc31b829f0bd6) (w 0x3dc048800e85bb 0x119c16e82e101ce 0x13e4284840f0a7a 0x74c66f865d012a)) (q (w 0x89c0848809012b 0x132608387ff1012 0x1f9c6b281b31369 0x44c46984eb8fba) (w 0x1ffc08384c90fba 0x30c2083c7ed08ea 0x13261a98cc1102e 0x183c05e8681100d))) (q (q (w 0x202c28d8651168e 0x138423a8b010a46 0x126c2a684c90fce 0x13243f381bb08fe) (w 0x18de23f849b0a9a 0x3dc3b2c063001d 0xa3e5f1828f01ce 0x1f644bc84631131)) (q (w 0x24cc14f828f039e 0x1f9c0dd84e108ea 0x11fc24d854d0992 0x20845438ce6851f) (w 0x1db430086751126 0x310c4dd864901b2 0x1fa404289870a46 0x6ec270847506d2)))) (q (q (q (w 0x121c2ba88da81b3 0xb7c05e880703da 0x18ec2dc82e10c1e 0x138423a8651051e) (w 0x45c06c880b0212 0x13243f38637022a 0x36623f849b0a9a 0xa3e2918b431035)) (q (w 0x133c27088cd0fcd 0x17c428d87788993 0x13242758b0106a6 0x70423a8651154a) (w 0x44c147880b0fba 0x1fb408380d90fba 0x33c44bc40d99012 0x21b421a410788ea))) (q (q (w 0x2c0221ac7f10ffe 0x22d429181af0992 0x11d41bd865f1016 0x6fc3ec44c9868e) (w 0x35940d781628c6f 0x11d44fc8b01017a 0x10d426487f0902f 0x197c25e44359012)) (q (w 0x10d408987dd03a2 0x202406c87f1068e 0x2e601287ed0172 0x335206cc3d305ed) (w 0x3641b4880b0a7e 0x260c1448285100e 0xd3c14f82310416 0x3a06cc995067a)))))) (q (q (q (q (q (w 0x3645e342898092 0xfaa06cc1ff0b6e 0xf4c40342f7929a 0x18c4158d430946) (w 0x3dc3e5800f0e82 0x2ee40ff84750e9a 0x3644d643eb900a 0x20143f6847507d6)) (q (w 0x1a400740d98ffe 0xfda1f5c587029e 0x111c261837d082e 0x18d4300861d0b46) (w 0x127c19383d30c62 0x1f146a1880707a6 0x18c415878b0e56 0x1d1c47384ed13f6))) (q (q (w 0x1f2c3f3800f0e82 0xfac05e80f301ee 0x45c3ee81d31772 0x3640848113022a) (w 0x7fc3f684750ffe 0x344461840d9900a 0x3482261ccc1038e 0x16dc45e823906ce)) (q (w 0x1c3c31a842304b2 0x1c7435f87c51202 0x3c3a588e700c6 0x1d3405e80f70f96) (w 0x6ec5958b010a42 0x2ee426187e7064e 0x15340ff849b08fe 0xb8a261c47509be)))) (q (q (q (w 0x1f740e089b5017a 0x137c0ff84750986 0xc0c290888a8987 0x2b1431886350846) (w 0x1db43e289010302 0x1d2c44988e70d7e 0x1d3405e87cb1872 0x33043f383270376)) (q (w 0x42408981150fba 0x3642a684df0986 0x126c3f6847508fe 0x36605c8805004a) (w 0x31a0b1c0f302c5 0x1f0c41588a31a0e 0xc3c4d089fd0f7a 0x13b423a8b4f19f2))) (q (q (w 0x16e462d8806818f 0x31c05e89910d02 0x13b405885290a4e 0x202c30d81630fce) (w 0x7fc23a81e90cb6 0x202c0e88a068163 0x2c605887ff02ea 0x31e318830f05bd)) (q (w 0x6bc0f58119136d 0x31c30d880b0cb6 0x13b44f988e70f8a 0x11d451287e71aca) (w 0x31e3ee880503fe 0x202c28d83850c9d 0x1ffc26f8175102e 0x943f680b1018e))))) (q (q (q (q (w 0x3643f880b9100a 0x18c2db82388163 0x2ee41f580f7001e 0x42408987dd03a2) (w 0x1fc46038ac70162 0x7fc01287ed01b2 0x162a012c0b9100a 0x7fc058c5c50b6e)) (q (w 0x202406cc805018f 0x5d61a98a1482c7 0x9605c802502c5 0x317a05cc97b0c61) (w 0x26542f8416389be 0x132603487648987 0x168e079899505cd 0x25e22f8c66d18a5))) (q (q (w 0x2162708085112a 0x2fe2327c6f905e1 0xce2c6858b0066 0x26bc54c465b85c6) (w 0x512340c6230582 0x137c4da47cb98d6 0x212e2de8ace902f 0x142e27d850b081d)) (q (w 0x1faa3aac7550909 0x9e43234025804a 0x25e44358d069113 0x1f14316486b88ea) (w 0x1d5447386011117 0x22562dd83bf090a 0x226668383d51409 0x2dea466caaf0289)))) (q (q (q (w 0x1f444f548d38a1a 0x127c3a9894d0f22 0x236e1ec85290bae 0x89a16ec46705b9) (w 0xca113c9e7099e 0x24061e988070b66 0x14c6298853b081d 0x2d3a4bdc10714f1)) (q (w 0xee43aa40338066 0x260e2e683788eab 0x1cdc3a78893183d 0x15d41dc8475184e) (w 0x122416685849323 0xb3644988210e66 0x101c0f68bd5163d 0x2bac105822f1343))) (q (q (w 0xfdc51c8a7700a6 0xb34393878d07f6 0x15d427484d71322 0x201c1dc83d30172) (w 0x9423a85b50be6 0x82c4d082348be7 0x28e453b805315d6 0x1c9c3c683fb07ee)) (q (w 0x15d44c883d3059a 0xb361dc802508ea 0x224c4a68d071aa9 0x1dd437c86ff0a52) (w 0x268615d836905e2 0x202c23a86170fda 0x7c445249ad8cae 0x101c3368bd5135f)))))))) (q (q (q (q (q (q (q (w 0x26de26b84e919da 0xf44456892712c5 0x45c4db89278a52 0x185c3f689b7822a) (w 0x135c1668807135a 0x11d41dc80b909d2 0x195c405861b0be6 0xb3640280250642)) (q (w 0x26da2f9c4751341 0x354a4d0c3b908ea 0x7c437a89ad86d6 0x1d2c33f82db19ba) (w 0x12243db87150f9a 0xb361668808936f 0x16aa4eac0570285 0xb243a049e78baa))) (q (q (w 0x2c6a164c48911ba 0xfaa4f5c52907b2 0x7ec3b449f39722 0x3c400788c7184a) (w 0x157c09389f301ca 0x2ed24fec1df0ac6 0x77c4fe8c3d01ca 0x16dc30d89e90fce)) (q (w 0x2bcc1d98afc93fb 0x323c1908837192a 0xc843ab874f0cfe 0x32544984a0581aa) (w 0x14a42b5837d08ae 0x24fc24f81110a36 0x201c1e98a05184e 0x126c23f84b30c2e)))) (q (q (q (w 0x133c2db861b0642 0x1f9c0e6897f09ae 0x1f7401280d513f6 0x6f43ec493188ea) (w 0x944fe8930940b 0x202a498c809059a 0x24c649889fd8cae 0x1c0a50ac85305a9)) (q (w 0x1ccc4a68735184e 0x1bfc1da85290a4e 0xbc42f987750df2 0xda430d82bb08ea) (w 0x158c2af8b90876b 0x17ce0e6815307d6 0x239c4568d5d0911 0x135c37686f310b2))) (q (q (w 0x17cc05e86f105aa 0x44c08b81150fba 0xc8423a83b50212 0x27f415d89890fce) (w 0x2d8a2f9c0250af2 0xbc41698a7306ce 0x1c0433f883717ca 0xaec19087570e9e)) (q (w 0x1c7433f8d0293fb 0x255c26b837c944b 0x28943a587c71aaa 0xed408b8115124e) (w 0xaec190847506d2 0x17ce2f987ec876b 0xb542bb8a1717a9 0x26043c8894d0dbe))))) (q (q (q (q (w 0x149c4688cdb0e66 0x1be437e86ff0a52 0x186c1b482f10eea 0x15de15d832108ea) (w 0xb3440489310be5 0x1c9c6228406859b 0x21ac5eb861d17aa 0x137c44a83b90172)) (q (w 0x15fc0b745f388ea 0x234441b8bd705a6 0x1e4615d84df0642 0x128c40d80450be1) (w 0x1e4437c874f05e6 0xaec37880c901ba 0x11d408481270fda 0x2c243ee84df0642))) (q (q (w 0x87c51c88068be3 0x1e3444787918416 0x21ae40283b917ae 0x21ac3f685f30de1) (w 0x11d440288950be2 0x137c1c983210cca 0xb343ff80251012 0x21ae4fe8a8a8be3)) (q (w 0x49c3f686f101ba 0x137c19084750212 0x223e2bc8b090fba 0x1f9c24d847f1a1d) (w 0x1bc44c48895817a 0x223c30987ed0576 0xc8426f87dd0be2 0x20243ff86651612)))) (q (q (q (w 0xb361668393004a 0x148c4ab894b1035 0x19ea447c4df0be3 0x255c02187c31a46) (w 0x137c19084750ea2 0xb4c2bd862e8cf7 0x24c646888370e66 0x28c24a5c9a10171)) (q (w 0x19ec44749a193ee 0x36c3f4467b8642 0x226401e89b2911f 0x20b440d489987aa) (w 0x19b460e8c53188a 0x137406480dd17aa 0x31141b18c7a905b 0x7bc380872b05e2))) (q (q (w 0x1224452874b0e8e 0x226426e84d1105a 0x20b623a82bb0772 0x25544fbc8d916a5) (w 0x21fc40649fd8576 0x89250bc4750772 0xa0611c82350502 0x1fc20cec19d0325)) (q (w 0x29de3ff82cd0cc6 0x18c440c830f0f75 0x253441b87d10f77 0x206c15a81af0e9e) (w 0x11d430d85231602 0x2a2e40484df0fe2 0x202a11fc275047d 0x29dc0848a8b0cb2)))))) (q (q (q (q (q (w 0x1eea545c2cd0fe2 0x1d0447388590f8a 0x11fc5f180bd090e 0x1eee30d84750936) (w 0x6bc0ee8b050fcd 0x202c29182b50f76 0x196440484df0a9a 0x9453b8a8b0fba)) (q (w 0x26323ddc2cd0fe2 0x18c45618361061e 0x186c2918819056a 0x1d0442c87f11016) (w 0x239c3e288930eda 0x202426f80d5090e 0x29dc3dd865908ea 0xb3616687f1004a))) (q (q (w 0x255427081b512bd 0x201458f88068f77 0x8bc2db85b503da 0x8741c38d19046e) (w 0x351c072800f118e 0x1ffc0ef8c71029e 0x211467b896a846f 0x2e4445b83cb0ac2)) (q (w 0x58407281df085e 0x3c07288de916f 0x77c638823700c6 0x49c4f487e70ffe) (w 0x94404861b08ea 0xbc449886f8846f 0x186c19084750aee 0xed22bbc3690576)))) (q (q (q (w 0x186c19084751296 0x202411b87ed0aee 0x18a42c04237804a 0x15d41dc8991020e) (w 0x11d4613874f1042 0x1f7411b8800876b 0xed453c45778fe2 0x183c14043b59012)) (q (w 0xed440285b70402 0x424618812500d2 0x1fc411b880b004a 0xaec4fb8a3e8503) (w 0x1f742bb8280876b 0x231e1c4897c8503 0x201c3a383d316e5 0x22dc26785b512f2))) (q (q (w 0x2dac2c389f300a6 0x2e5405e8d4707d6 0xf2c67b88050772 0x10bc23a847f18e2) (w 0x103a45bc7ff03be 0x15bc0b2893188ce 0x252e0ef842f0516 0x231c12388b70661)) (q (w 0x1ffc0ef853f1692 0x8dc4058321059a 0x1fb41da87e70576 0x9440487f10aee) (w 0x8de14087dd08ea 0x1bc440585f310d5 0x30c43f6801102c6 0xc8423a8109024e))))) (q (q (q (q (w 0x19ea140c4df004a 0x1bc2198c80b02c6 0x184c3f689fd112a 0x1534012832108ea) (w 0x94198828109be 0x216c5c142818fba 0xa0411b433192ae 0x103a11bc8090fe2)) (q (w 0x109c299828188da 0x4e425985730ada 0x133c27687e7039a 0x126c23f87ff12fe) (w 0x1fc411b8809059a 0x1fc411b8b09004a 0x1f9a11bc809004a 0x74465043b592ea))) (q (q (w 0x26241da45778fba 0xad42bb87ed0576 0x941668809046e 0x15de2368572876b) (w 0x14cc29e840f0a16 0xcb45a245f39316 0xaec2f987e7147e 0xad40ec8ca10fda)) (q (w 0x126c25980d508ea 0x2c4a33dc47f0272 0x2ff431685530baa 0x1fb242dc61b0a46) (w 0xad46508a5f0cde 0x4fc38383fc90d7 0x118c0398071097e 0xcb40c2818100ba)))) (q (q (q (w 0x72c0ea87e70fb2 0x19fc355886b035e 0x1d1c395874b0d7e 0x239c3e2885b1016) (w 0x1d0442c88930eda 0x137c23a80d5090e 0x9415a867b0ffe 0x1ce30987ec80e3)) (q (w 0x8dc40482cd00e1 0x49c3f64071876a 0xb364dc839a846f 0x2dea1dac3b91729) (w 0x5940c8467b8a7e 0x77419c83b08e0f 0x21ae1e789e690b7 0x2256038865d0ffd))) (q (q (w 0x11d450b891d1aad 0x202a45bc5230772 0x185c403491d8ca2 0x12c409388b712bf) (w 0x247423f849b0a9a 0x22de3ee8071112a 0x14c4b5c1c31591 0x4240e38157186e)) (q (w 0x1f7444787e7051e 0x2c443f3497d8a46 0x30c440d8b3b0e9e 0x1fc24c4c4750212) (w 0xee44be898b8cbe 0x2f8c0318b84931b 0x71c59d8c3102ae 0x221c4c8c9fd0fce))))))) (q (q (q (q (q (q (w 0x22542a684b1131a 0x126c23f88b70fda 0x1c4313802508ea 0x118c43c48b78fba) (w 0x201c61b880d0386 0x197c3f88617111e 0x1ffc2918475024e 0x197425887dd0cba)) (q (w 0x21e648e847f0936 0x1c24c6c01707f5 0x16dc2c449e78cba 0x1ffc4be83b30b8a) (w 0x21e43f689e70962 0x22dc0128071100a 0xff245bc47f0936 0x22dc4c5403d807a))) (q (q (w 0x12c44c848b780e2 0x202c44386530ffe 0x11fc43c87ed116e 0x189c01284750936) (w 0x3a43cc7dd00e2 0x2f8c63880e504b6 0x1f6212dc127038e 0x22de029806b12d6)) (q (w 0x1d4c4d9872b0079 0x7d201ecd0707aa 0x25ae16a82d7063a 0x2d4c244875f090d) (w 0x128a3afc8d11126 0x2d4c244848719d6 0x1bfc4688893129a 0xaec23a82f10df2)))) (q (q (q (w 0x19d41e089ae92fb 0x1cec40d499197aa 0x192c2d08d5a8e77 0x1b2c4158859137a) (w 0x7c4380866b12a6 0x1224452874b0e82 0x45408b836908ea 0xb244db49af851e)) (q (w 0x257a164c6090c0a 0xf0454249b7984e 0x279e23a8489090e 0x1c444a85231239) (w 0x206c32a874e923b 0xee4164465588ea 0xbac542855693ef 0x1d2c449867f0eda))) (q (q (w 0x279e0e080d513ce 0x297e0128c9d10f1 0x20ac3b68ce91379 0x279c52f87411126) (w 0x1c43288ab51016 0x35444a81c1123a 0x4444fb802510f2 0x11d4328880b156a)) (q (w 0x247444a81c100e2 0x262c012887901aa 0x29f418649f780e2 0x72c1d388e3158e) (w 0x70455a430d86fe 0x156a471c98b01aa 0x1db40a389bd07de 0x1d0444986ab1056))))) (q (q (q (q (w 0x252424449bd8e96 0x16dc2e2880b137a 0x3540e084750ca2 0xd341864949900a) (w 0x44c3f689490fe2 0x1f9c4fb88e30212 0x21e448e88950f76 0xc36038802508ea)) (q (w 0x143428d812713e5 0x100429647bb83be 0x189c012847512f2 0x183c4038cf100e2) (w 0x352a200c4751016 0x2a1c2798601059e 0x351438987d312f2 0x20bc38088931042))) (q (q (w 0xda420382f10df2 0x1ea420085290a4e 0xaec01e8bd50ec6 0x15bc22b87bb0fda) (w 0x36c3f3850d03be 0x189c0128475017a 0x146c3ee830d00e2 0x20ac4db403d8ffe)) (q (w 0xee424487410803 0x182416c44f388ea 0xf4279452d91ba 0xda43af864e89e7) (w 0xaec23a85290a4e 0x20ac61387e48c9f 0x12245ca8741061e 0xaec23a81710772)))) (q (q (q (w 0x1f9c18f83b48ebf 0x193c405875f076b 0xf427987ed0576 0x1c4313802508ea) (w 0x1424207403d861a 0x2d943f844f389f2 0x252a3afc7dd0c9f 0x2f406d87e70a1a)) (q (w 0x35023ddc1090a36 0xe740db87d90552 0x14b40f6822f0526 0x15bc28687e7063e) (w 0xbe422b805306c2 0x1cac3c883f707f6 0x1d1c38e867f0f16 0xee4244874b0e82))) (q (q (w 0x1274084851b08ea 0x1f743ff875f0f76 0x1f9c2868bac8a5b 0x2e543a3831f0e56) (w 0xee43c8c7ff0912 0x74c29687ed0576 0x1d7c01e849d0f76 0x1c401284750ffe)) (q (w 0xf628d87dd061a 0x184c3f6882d12f5 0x14b601285231016 0x1d7e10883db1365) (w 0x1f963ee82a70fe1 0x201c4318ae70bbd 0x1c043c5880b0c1e 0xefc242874b0e82)))))) (q (q (q (q (q (w 0xaec3d48c1d080e 0x127408b81151322 0x184c3f687e50a5a 0x148c290851d1016) (w 0x1c40128475007a 0x14b60938d46807b 0xffc0298b9b0fda 0x1d5c3a987010e56)) (q (w 0x115c01e880b1036 0x1c428683b90ade 0x9406d87e703be 0x177e18687ff0fba) (w 0x1cec33681ef1989 0x201c15d88990e6e 0x345c30787ed04da 0x11d41dc85df0c26))) (q (q (w 0x143406e80c9007a 0x9406d87e700e2 0x355c40345df8ffe 0x14b439bc0530c2e) (w 0x2e6c3f683b908ea 0x202c40d87570e02 0x1f742ef853f004a 0xf432a87ff007a)) (q (w 0x177e48187e68a5b 0x14b432747e581b6 0x14b63ff87dd00e2 0x1d3a39bc737029d) (w 0x236c4b184071826 0x2f24403857507a6 0x14cc20784110b96 0x45c5ea89c11296)))) (q (q (q (w 0x1cdc3f682bb06d2 0xf418684751016 0x77c038850d017a 0x4241dc80db0fce) (w 0x943ee87ff0a5a 0x77c0848d2a8e6f 0x1cdc3f287f0905b 0x9406d87e7105a)) (q (w 0x1ffc3ee830d00e2 0xf4c4af47378a5a 0x1d0441587e5893e 0x21e623a83b90912) (w 0x2b9c593860118b9 0x190436d86cb0b72 0x1c0442c866b0ce6 0x7bc0f8830f0622))) (q (q (w 0x22945ca874b0e82 0xee41b482bb0912 0x258a365c7ff0a1a 0x20ac42c867519ce) (w 0x2e5437683bf0782 0x1b2c3f3831f16a6 0xaec1b48117022a 0x11d440588790fda)) (q (w 0xf41868071004a 0x184c365c7370a5a 0xaec41683b4912b 0x11d436588950fda) (w 0x1ffc3ee8071004a 0x1ffc32787370a5a 0x347a1dac7dd00e2 0x14b62a6849b08fe))))) (q (q (q (q (w 0x223c365c1c70fcd 0x12c461e47379016 0x1fb439b852d01ca 0x1d5c3f387011736) (w 0x11fc405881b111e 0x14b62a680250936 0x343401280db0d95 0x1d7c53c46558caa)) (q (w 0x11d406480dd0ce6 0xbfc2be46cb8576 0x27e416a82d70912 0x34a436d86dd0d96) (w 0xd8c1b3867f1126 0x206c39d87570e9e 0x190c32a87ed0576 0x189c01284750a5a))) (q (q (w 0x25542ef42ff80e2 0x11d440d874f1126 0x1c401282ff0fe2 0xed401e87dd061a) (w 0x394663800e85ff 0x126c23f8be318e2 0x202c44787e70a9a 0xee44d7452d804a)) (q (w 0x1f9c0e3852c8afb 0x424012880b111e 0xee445b81508a5b 0x177e2a6847f0962) (w 0x177a32ac36319c1 0x71c24d80bd0212 0x177e01280db0fce 0x177c2968a1714f1)))) (q (q (q (w 0xcec1bc8cfc8a5b 0x12f60e884bd0696 0xbfc29685df8fe2 0xc34038803d076a) (w 0x143457d403d8fba 0x201406d87e705ff 0x94038830d007a 0xda44be43b58ffe)) (q (w 0x110c671452d8a4e 0x239c2518b2f090e 0x2d4c37686f31056 0x11d417f86cb8fce) (w 0x14b411b82bb0ffe 0xbfe4028627046e 0x20b624384cf15f5 0x11d44db874f1126))) (q (q (w 0xf4402830d0fda 0x143468b489580e2 0x202c0e98b490d96 0xbfc44a82bb0a5a) (w 0x189c0128475076a 0x1c401e87dd061a 0x201217fc51b0ffe 0x114c0d643b58c4a)) (q (w 0x119c47e85f50ed2 0x103c229c5b70b8a 0xed427c85090beb 0x1fb40e9851b100a) (w 0x1eec3ff46cb8212 0x94038830d0fba 0x239c41647bb85fe 0x19cc363896b0de6)))))))))) (q (q (w 0x74c3dd87910776 0x1b2c15d8117022a 0x11d428d82ff093a 0x20143ee830d004a) (w 0xbfe3ff8071007a 0x143424380db0fcd 0x1d3c31c8893099e 0x185c40383d3093e)) (w 0x1ffc3f684750b8a 0xd97 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(5,1026939476591943827),(17,515044718053547161499015979150),(18,57180443811892),(20,116561924366473),(22,66497856797758229383905413),(24,32644834516288610958344200),(25,8560320691076750287012),(26,108312969494662),(27,59243416400319521383055493),(30,468429892422901784),(38,126457663250575),(40,7305658333200229924999),(42,10330320810210796642311),(50,5903665252851260727429),(56,138545445134421),(57,2089014),(66,314467298934492069413020770333),(72,549711271537550547573542109319),(73,8301967182757513920662),(74,9335065910729262678140),(88,16980418724),(90,1062178850868946647605405974547),(92,37783433323425292444385340),(99,16980418741),(108,16980025444),(111,56494056017969720086927536568496480277),(131,3800484193329906098198),(140,9663881225),(142,3173083187703512612868),(143,47152793000970744503091265),(166,1008923427472842905),(170,1062190940680720776838831611925),(177,4686035998007800537143),(183,14020088505352482988085),(185,4095636594410358423596),(186,1139510222534189209),(187,11806335077677747380245),(189,15237573608719084118071),(198,707147614802460804),(206,66497967581805463070761108),(243,8301827550826086908040),(258,127558718234797),(265,7261360160768925103067105236926468),(275,626465668634166202947055820822),(276,901327947572963502295234478148),(277,38388006895667805359087654),(283,10268893238),(287,4648867771589668995111),(299,32945590042491546430193692),(301,70125962642880394784120985),(315,1396146124410445839),(317,1216014784571498502),(319,128452426897000134244352014),(320,123709689569486),(324,91819019935876),(325,549711874266452900061037904020),(327,38386973832974677137874966),(339,140204712665241),(342,106115355779217),(354,19042574141505591390339090),(356,172880724408515787906727629589565967335430),(357,4021840609816753848364),(358,19647332235236435579535368),(360,11363464595622852853780),(366,77380587521268990300627125),(373,11363649242107861958661),(379,1062255322732092060519150829588),(383,31435613512732309837062168),(384,167681563672652),(385,155039394127890),(386,126035017979635242799349786),(389,15237433991081979469849),(390,141294224203861),(408,314474552489432276284576596023),(409,37479061866046405432672284),(412,106115557081245),(426,139100905914525),(427,9298023808193998979227),(428,1135012671898681500),(431,1400652473018236948),(441,68916889244796382031904925),(442,945882303675396962261567692846),(443,106115691372716),(444,12953575596),(445,140204712665269),(446,3320796782121629925382),(449,9445881489758954578080),(465,117110606307481),(474,139103322210404),(495,127008023109777),(496,999917878962151559),(501,720660063086346386),(512,1860087257257099286),(515,224306412503116),(530,15385147562957692182545),(531,9445746396616225054880),(533,77380550686333686760472748),(534,1026939476591673476),(535,9445746397714998100125),(537,1139534415213011140),(538,6678279848871112212502),(553,5192923325414011238633213848191126),(554,140204712886460),(560,12986944723789791100945),(562,3542180230654153293840),(567,123709689569425),(581,1866192158128120523177374324523020),(586,38388006873149807692054560),(588,8449599696438547423365),(606,140754468479129),(607,12986944727088527310875),(609,1148517422460141725),(611,1720444885033402462),(612,10268852361),(613,9371954918370892693659),(629,47153715189546845982957590),(632,29017651170518961356374044),(633,139103322218702),(645,123709890871453),(651,11806208974138261053457),(662,172884047377117962490721708410870633250836),(664,140202833862860),(684,2629943),(690,7084410011350776119444),(691,106115020071060),(699,9445746396616225038496),(702,21103543196644288889301783401973850132),(707,87971199090823),(721,815247201072816281),(722,13208337187768711503919),(751,140754468151360),(760,314474552489432276285918773270),(761,1153045214161797277),(762,42540427881791580066932838986698457238),(774,1927607717301207090),(786,139103590686940),(793,37783433354946641343717405),(795,79171347030041),(799,1139540462862188701),(807,139103321661504),(810,1819489987813892140),(813,1044961021859897508),(819,213856219611140),(820,869298094457880736),(821,216055242866692),(822,218254266122244),(823,11364045576467592421401),(824,213858904293420),(825,222652312633348),(826,224851335888900),(827,13134568226422340083780),(828,15385147558008749203476),(829,9445881507354093748381),(830,11400650838089163833364),(831,3547445),(832,38387453497858540018556983),(836,3481873),(837,3547409),(838,216057927548972),(840,3252501),(842,3318037),(843,3350805),(844,3186967),(845,1153060605781270688),(846,6287759921559154487898967522721796),(847,3350807),(850,3449113),(852,3514649),(853,3547417),(854,3219739),(857,3318043),(858,3350811),(860,2629917),(862,3514653),(863,3547421),(866,3252517),(868,3350821),(869,5192923325409251402135467205247029),(870,3252519),(871,465557787297453160839183550516648438972420),(872,3350823),(873,213861052039244),(874,216060075294796),(875,217707194990636),(876,220458121805900),(877,222105241501740),(878,224854020571180),(879,222657145061452),(882,14811038588906117376638985),(884,1396146124343336982),(885,1148541614802862225),(887,37781330218940160975093792),(888,4612100396326377136148),(890,762589200042650530362150666244),(891,15237582613718174720038),(893,3137847),(896,3547447),(897,218259904036963),(898,1711436584052031547),(899,8117553768722064375948),(901,3187007),(903,1711436584052023325),(904,1153060607526371541),(910,3547457),(911,3252549),(912,3318109),(916,3449161),(917,3481929),(918,3514697),(920,15237433991081509568534),(921,1878068121400131634),(922,217709342736460),(923,628922204866353252026475356213),(924,100615582834820),(925,28412966877252667945926678),(926,115759333124481663594061846),(927,117110270566547),(929,15385147558010427047996),(930,1873515038850056200),(932,38386973855493776128655380),(934,15369412756),(936,38388006895679902000398401),(938,32644834507279763912695890),(940,1153060608734363821),(941,14648255077280829849604),(943,31133049957870936080433159),(944,12147916933),(946,84122438541444),(947,9445746397716005191887),(948,12819292332),(951,31435650401713008196976648),(953,29319845686888028388589600),(954,38386863152510234679238678),(956,140754602934447),(957,3136320334185749331972),(958,12544240884268098887705),(960,126034501659974905484714052),(961,1607853794636169276),(962,3481957),(965,3383655),(967,3449191),(976,1765480330611507246),(977,1783486482179801134),(978,3579051200253008257049),(981,1265562078530797588),(982,1860053722890649650),(983,27808430103891370167140360),(984,31435650392705808942235656),(985,123710025187532),(986,1139534415213011092),(987,15384967400829514850324),(988,1787959290313760772),(991,18135842874288826065534996),(992,1720444883154198590),(996,104466222637213),(997,6937351691901245574968838457573383),(1005,6678405983748827086872),(1007,810733700538114069),(1010,1540331684183597138),(1012,38386973832974677137661972),(1015,7969682573058013659200),(1022,1396163717401862163),(1024,1499262),(1030,1540287703718486098),(1031,12618036870511105556559),(1032,9335115467911443488821),(1033,2892057),(1034,99517413433477),(1035,309514329408786528776199782420),(1036,1720444885033271358),(1037,1540282755446382614),(1038,1878069770868924493),(1039,1720444882952806462),(1040,3416421),(1041,1265563178176659478),(1042,28412966809682178847457288),(1043,108313439240333),(1044,11363577188362450542617),(1045,3383639),(1047,3383607),(1048,2547993),(1049,18740379584583234373206036),(1050,25691961310803128658108438),(1051,3416445),(1052,37782916796576829731733536),(1053,1589839396126687324),(1054,37783433354953239219109920),(1055,37783433323428041827393568),(1056,1747451633954234372),(1057,3689546993467687747588),(1058,131401304367238),(1059,10330568524683647590420),(1060,1270064574820999191),(1061,2576175537620538743601358491303982),(1062,1265563178176757782),(1063,13023973324872827199510),(1064,12655038443398636167190),(1065,1540282755446104086),(1066,1396149973036736534),(1067,1531274456680013844),(1068,3383679),(1069,9445602257236074406041),(1070,11363464594523139842073),(1071,11363568183911840456729),(1072,972883632652992648),(1073,13208364209916567396422),(1074,3416349),(1075,2892061),(1076,1013430876733087897),(1077,1044962118283944007),(1078,10805313600),(1079,2531613),(1080,1866130252360779871084523250941964),(1081,720662262310944916),(1082,37783433354935644885319712),(1083,192970331111500),(1084,6751963246222945984532),(1085,3137889),(1086,1724931989905735712),(1087,1544781406935744532),(1088,3449141),(1089,1445708813008764960),(1090,240188780329896536974230421536),(1091,141295700901952),(1092,14093884496541143916583),(1093,1927609368179474524),(1094,1400652473018236964),(1095,38386973832974677137858589),(1096,13134550210373489418276),(1097,3416405),(1099,1878030185027371028),(1101,29319919527919614859722784),(1102,3514721),(1103,29319919527907518755242016),(1104,19647332235247982129479712),(1105,3449173),(1107,115465033918161135642271766),(1108,1720444885033402430),(1109,14093884496543291547703),(1110,14093884498192558989367),(1111,3137857),(1112,38386973832963681350451225),(1113,38387453479834795660148768),(1114,140750441906336),(1116,11363577185613537116185),(1117,84122639433780),(1118,3320765255823988736044),(1119,117110606307475),(1120,1148557008100360373),(1121,2109625644049759195788039638269977),(1122,1153061705292841113),(1123,9408839379524223475862),(1124,7305734894393693896839),(1125,13134550210372348305444),(1126,31435023095294520595759112),(1127,1139529467276009620),(1128,3416373),(1129,9445872500154973225117),(1130,1153060606586618013),(1131,29319919505397767626555414),(1132,2793781),(1135,86321730322579),(1136,139100368904340),(1138,139102919516317),(1139,3514709),(1140,1153060607593250925),(1141,1013428677844189334),(1142,118209647976595),(1143,38385793119740276307787798),(1144,77380587521269540660576461),(1145,106115355779088),(1146,1148541614534819993),(1147,139103321890973),(1148,1044941228570157192),(1149,1153051262549885101),(1151,115465033918152339079282710),(1152,8449563639049930596423),(1153,1153060605781057689),(1154,1481701871268839432),(1155,1860016886029533206),(1156,3121461),(1157,37783433305389451108917273),(1158,12617949317),(1159,1391681012522254396),(1160,14020097521897922011165),(1161,314474552304843223513463930918),(1162,11437553318590417354790),(1163,1855518784765788192),(1164,38385793119740276106379296),(1165,38388006895683750760792096),(1167,7969714102104837128325),(1168,1387154318989631508),(1169,4095636601008770613294),(1170,3449175),(1171,38388006850642805812371511),(1172,31435650392705809076453384),(1173,31435650401713008331194376),(1174,38387896201690914952200230),(1175,3320765255821304053764),(1176,123709689569484),(1177,139100905971886),(1178,38388006895683748747452445),(1179,1589839396126556220),(1180,37783433305410893599178784),(1181,1387141674270367780),(1182,12618144956902162448454),(1183,1540287703248216083),(1184,1585320401323024416),(1185,11806488200064608370720),(1186,1396149973036736550),(1187,38387896215219308503482400),(1188,42706581061837474066233515961976528921),(1189,633893310382813270606422917268),(1190,3514711),(1191,2810167),(1192,103366241001619),(1193,11437553318590417379366),(1194,12544222866021097578525),(1195,1711437685778513980),(1196,1013416031312674973),(1197,1589806406750928928),(1198,29319919527907518889558048),(1199,1499238),(1200,9445602264932790042685),(1202,4612235510912603635741),(1203,19647332235247982129446932),(1204,37783433305411993916112928),(1205,762659319474267695125717221380),(1206,1544788004811014176),(1207,28412966863738020437475350),(1208,28412966809694825110355993),(1209,106115691421853),(1210,140750441808029),(1211,1531279404817883156),(1212,1531279404817883218),(1215,4612100396326712680473),(1216,15385147574503235821645),(1217,139104127295679),(1218,8117414171977224265868),(1219,4685909893919564873760),(1220,4381396661448316087131246955241525),(1221,17249050688),(1222,12101532525202183069701),(1223,37783433282889047305846804),(1225,106115557138606),(1226,103915996954781),(1227,1711436584052219964),(1228,122060556427421),(1229,140202498285725),(1230,2531609),(1231,32644834507279763107266628),(1232,314473646274736963223181312038),(1233,12148121748),(1234,7674624745369370738828),(1235,15237582613718174720022),(1236,29319845686869884097691656),(1237,1720444882952634419),(1238,115464222261428487545389103),(1240,12987070831177568067609),(1241,26297162157928486757777430),(1242,27808430166941764950343700),(1244,1445673074249859080),(1245,38386973855493775927328800),(1246,6916616140935117606556350921515028),(1247,1261025489527668741),(1248,1139534415548506272),(1249,1044961021926867077),(1250,1540278906014556182),(1251,38388006873149807557795872),(1252,10330415389651463372805),(1253,8117414157133615890579),(1254,62870636653085369849487502),(1255,15790975927630359339028),(1256,106397573658627413568126984),(1257,7674552683927042113669),(1258,1261021641035644935),(1259,8117553784115428565140),(1260,972895727549358228),(1261,1585320401457348685),(1262,8191075030989150511246),(1263,1400667318371532822),(1264,9298023809293577584788),(1265,19647332212727234408218646),(1266,68010194893611054185111712),(1267,137490195032269961346806627731399170531351),(1268,4612235505416387600413),(1269,314470019275912684101796749334),(1270,12544348967910376710164),(1271,767606847874518221259964350482),(1272,7674638264415596716168),(1274,227806659411078104409348145160),(1276,3468402264857574031380),(1277,38388006841633956350369812),(1278,29319587441478195374104605),(1279,32644834507279762436161544),(1280,38387490413869084560539692),(1281,15237479035876493942822),(1282,79169199546393),(1283,140200686035104),(1284,12953575601),(1285,1153045212618506412),(1286,9445746394417134698656),(1287,9445746394417134690464),(1288,77379554463061318959366301),(1289,972865490711134341),(1290,846844077627690166491336065044),(1292,103366240837765),(1293,76472675441738631404036244),(1294,140754468774076),(1295,968391031027835033),(1296,1535796200598241372),(1297,1153027618216861757),(1298,8782530966036362604872121761021958),(1299,104465886920839),(1300,8191210148874247389329),(1301,7674714826158011121799),(1302,14020088513048594579485),(1303,125906229297285),(1304,13208364209916567396390),(1305,26297272829385728552280084),(1306,1585320401322909713),(1307,8301827554674377588872),(1308,1612345298226176038),(1309,1153060607928836285),(1310,139101174472878),(1311,12544348966810663952413),(1312,1135011022027219100),(1313,1950094376940470304),(1314,123708011618464),(1315,1396149973036507155),(1316,1761334),(1317,12987079838376621506589),(1318,12987079838376621940768),(1319,314466089898014508338383159316),(1320,1396161518378606614),(1321,37478951172067865758367772),(1322,25389360799403214108672004),(1323,990910679572979869),(1324,14967038156),(1325,1823973793681547270),(1326,14094708658021262041135),(1328,53199119357155448965939336),(1329,3137817),(1330,14429642884),(1331,1720444884831576111),(1332,1720444882952527919),(1333,4462657506695753466978508090843144),(1334,59153161088741666315623557156305403953),(1335,1639378441399271473),(1336,940931148534558564588571697184),(1337,1711436584052072507),(1338,1148524020469465245),(1340,2089062),(1341,841829755485587614731245502468),(1343,12953460752),(1344,13134568226422474448964),(1345,1783478784793124940),(1347,881516070503235683983752314957),(1348,13208337187768912502791),(1350,115465402853049207104331808),(1351,11806488233050628382752),(1352,25389360799404313821626372),(1353,12101532540045589946385),(1354,990909029164687517),(1355,14093884496543492988990),(1356,1720444884026376251),(1357,140754468438189),(1358,1148557006153965749),(1359,932341890627543180),(1360,4021840617514677665836),(1361,633893310382813301946463813784),(1362,140204712566957),(1363,85770296107069),(1364,1531292598890307652),(1365,19647332235236435579551764),(1366,972895730703843460),(1368,1860056473280430142),(1369,1153027620231151761),(1370,28412966877236173258014740),(1371,38388006895683750760775712),(1372,2941239),(1373,1824027674583752780),(1374,1783495277937418316),(1375,38386973864499874327928857),(1376,1400689310483333182),(1377,12987070831177568526368),(1378,12987070831177568362525),(1379,12953534641),(1381,29319919473846178935898120),(1382,869294244891959444),(1383,38386900045993434027507756),(1385,29319919527918515347783700),(1387,38387896273767753061204000),(1388,140754468643021),(1390,117110136488093),(1391,6493974569610130817159),(1393,13134644787616005505101),(1394,130307430326404),(1395,11437445232199360462895),(1396,51509674068472335329081600336944316420),(1398,7674638256168252850309),(1399,1585320401457225760),(1400,12544240884268098854917),(1401,14020088513050138124341),(1402,1585320401456857105),(1403,1585320401456799761),(1404,139104060448988),(1405,140754468774108),(1407,9445777926760882086064),(1408,29319919527919614859411478),(1409,1540298698834763798),(1411,7010550965915685666961),(1412,4612122914324849532953),(1413,127005405528200),(1414,309514329740872988338164072470),(1415,140200685994137),(1418,1540287703718486038),(1419,1842020078028251140),(1420,846779399948766841137961050116),(1424,3800484189481279455252),(1425,1013430876867567764),(1426,9445872506202488479932),(1428,29319919527921814218211350),(1429,4612122917624860639254),(1430,114859759342597481028755488),(1433,1387141674270367764),(1434,120960776315013),(1435,27808430103891370167156756),(1436,3579051193653321211926),(1438,12986944727638283100185),(1439,10330613566177009647636),(1440,12544222866020157857817),(1441,103670074941846170930438166),(1442,1535760461839351828),(1444,9445881505701805949078),(1445,14811038588902268951642116),(1446,9335065933273747423377),(1448,1153061707440578750),(1449,11363577191111095369757),(1450,31435650392699209456427016),(1451,140754602696857),(1452,972883632652992660),(1453,119311306506264),(1454,1153060607593291933),(1455,1153061708313141438),(1456,140754602811582),(1458,139103321989273),(1459,227799103071384259407772860436),(1460,720660063086346385),(1461,84122707067025),(1462,11843246591219194896409),(1463,19647332235249081641074710),(1464,309504657153557798708773650454),(1465,1914087020935282696),(1466,77379554490089513994952861),(1467,9445881507353825247377),(1468,139103792046244),(1470,9445746396616225063119),(1471,139104127328388),(1472,1261025489527685137),(1473,115457101809195093984813111),(1475,1139528917520195737),(1476,869298093988085920),(1477,15385134050509878386741),(1478,11806208975238779346969),(1479,11806479192865823236121),(1480,67103500276666613709832339),(1481,1139534415481462938),(1482,25692699239116721896177684),(1483,1148541614803345562),(1484,11437553318590417354774),(1485,11437553318590417379350),(1486,93696436884977388666396697),(1487,38387453493361538668937248),(1488,62871706577752443885592712),(1489,7563957791726800871560),(1490,1062977070777794597),(1491,9445795942808591663279),(1492,11806353092076257116189),(1493,8302007697010741919892),(1495,140204712960220),(1496,126035018141776923609833493),(1497,117110136406169),(1498,1013428675696337044),(1499,972885831676248197),(1500,125906229338259),(1501,8301741982433502462088),(1502,11806479192865823432736),(1503,84628017489329076144701465),(1504,1396149423549374502),(1506,29319882611912369053933586),(1507,15369470133),(1508,9445872506202891190429),(1509,15503581320),(1510,1837528577726980174),(1511,38386715538020300621275180),(1512,38388006945224996063715360),(1513,38388006954232195318456352),(1514,1842018980395655174),(1515,15385147560759206117436),(1516,959366236768223379),(1517,86321931657350),(1518,1153060607593275566),(1520,14020088513049064284205),(1521,67707742059733873673289876),(1523,945889557857517472536567668758),(1524,37783433305411992103944221),(1527,13134550210374361849892),(1528,3763342978061292322820),(1529,12282355862),(1530,4686022490505305563183),(1531,11474446838077608960055),(1533,9445746381771072995481),(1535,12544348973408069525524),(1537,631425590922509368908993396908),(1538,869298093988085913),(1540,10330307299411780313096),(1541,127006546378888),(1542,1153060607123488925),(1543,102814404739219),(1544,191870819483724),(1546,7748752081750438496603893685411872),(1547,1391662868097286164),(1548,972865490711117957),(1550,1837521980522930254),(1552,13208364209916567396439),(1555,1540287703248683030),(1556,1396163716931960851),(1557,7969961813278951940243),(1558,8301994206003068993669),(1559,17114587340),(1560,10268893316),(1561,210469454010749894714980565017),(1562,1724914395572043808),(1565,972865490711134343),(1567,28412966877248818111520788),(1570,12101532540046865457220),(1571,9445872504003733618864),(1572,127555161342085),(1573,562997787881807901),(1574,8781695141206178611372),(1575,8191327264457878585478),(1576,762601289559132622183368638470),(1577,1783478785128718412),(1578,1648378493358686257),(1579,100615448576132),(1580,11437373172956055117849),(1581,129757876101284),(1584,1878056576125411410),(1585,972865490711109768),(1587,7969952794534355206277),(1588,103367843486942513972305945),(1590,15385134050510213890067),(1591,999903581619535899),(1593,12617996332616565317651),(1594,314473646016451012195346997273),(1595,77379554490085665703985309),(1596,1139534415280119941),(1598,1315079681447600149),(1599,968361891083747464),(1600,33551012259561783922475052),(1601,1842007985816510510),(1602,15237582618667923464254),(1603,37782252628212986168188974),(1604,11806353092076257017881),(1605,1860043276791988246),(1606,38387453493357689371549721),(1608,38388006954236044213231703),(1609,12987079838376689066064),(1610,15384967400829514850329),(1611,38388006882169101775986713),(1612,37783433354955438108090450),(1613,1531279404348096532),(1615,1787959290313760777),(1616,1153027619761291424),(1617,1387212592636117012),(1618,10330424396850718212115),(1619,14093884496543895789647),(1620,15385039467769401614361),(1621,8302003224201131196573),(1622,1531292599561445461),(1623,14020088513050138288205),(1624,1787976886391980036),(1625,1711436585125765173),(1626,96718677692073663508422681),(1627,12986944723789992796192),(1628,3763397025106856566790),(1629,1441256888481579040),(1630,1819524072808636460),(1631,11363464594523140005933),(1632,67707742059745418813841558),(1633,14647106637931078631428),(1634,14610114074992051601452),(1637,10773281382950808887300),(1638,14647097629632178044934),(1639,115465033918169381509677135),(1640,3320805793169309999122),(1641,1531279404482338836),(1643,14020088513049668362285),(1644,14093884496544365289527),(1646,11363649248705133256724),(1647,139100368904345),(1654,1783494178157273166),(1658,140202632290461),(1661,12752183431),(1663,140200551858348),(1664,114859316620739711664037924),(1666,1819489987679658030),(1667,1540278906819895303),(1668,13134550211474074664996),(1669,88520954478620),(1673,6494042131851214160008),(1674,1153060607593136285),(1676,1523889),(1677,95669055627419),(1678,76472675441732034132869265),(1683,12282159236),(1684,11363649248705133297709),(1686,93702598165064096694820870),(1689,855787294971756698),(1693,139103321989303),(1695,1842018978516606982),(1699,46246947236024010383204373),(1700,11363685274753373192237),(1702,9445746397716005118112),(1703,9335065933273747808416),(1704,67102135280663800793243798),(1708,1315106070867517444),(1710,314465485287508230436452188166),(1714,85772108210197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720568,get4 s2720568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f9c06d8c1716a5 0x18943c8c4cf0a1a 0x11d417f86cb0576 0xf4402830d004a) (w 0x1ffc32787ff00e2 0x96a17fc7dd00e2 0x1f9c3f6849b0b6e 0x2014012847f111e)) (q (w 0x1f7417f854d007a 0x1c2327c7ed1002 0xf4402830d15f6 0xd5468c8ba68d97) (w 0x16dc2e28a1d0682 0xd0628a8501081e 0x201418680710d96 0x193c4fe87e7007a))) (q (q (w 0x177c23a802505fe 0xf618680710fba 0x11fc28d84b311a5 0x12cc2f942ff8936) (w 0x126c23f8501839a 0x1ffc01e8139061a 0x11b425985728a2b 0x2a8c4e08533081e)) (q (w 0x119c25985708bbf 0x13e4284840f0a7a 0x177e24d847f0bbe 0xee464a805d0e89) (w 0x1f640d9831f01aa 0xc3403885df03ae 0x1f9c01287ff0272 0x31122efc03d0a2a)))) (q (q (q (w 0xb243a389e70e56 0x44423a83b90912 0x3540e08523156a 0x200401e85df004a) (w 0x223c40042c98fda 0x100435045df8fce 0x6cc06a84750282 0xed403844018fce)) (q (w 0x1aba2f9c2c90ffe 0x604009815f0cda 0x1aac35f8147030a 0x1e4424382bd0e96) (w 0x43408885f3099e 0x35423a85270802 0x1f9c0d98025063e 0x184c405803d0a2a))) (q (q (w 0x10063f687ff00e2 0x210a2f9c3b50ffd 0xb6c0c2801704a6 0x1aac33f86bf028e) (w 0x17cc26784870e96 0x100455a810d0222 0xb2406a807108ea 0x1f9c0d98025063e)) (q (w 0x2002129c03d0a2a 0x2bec40244018a46 0x14542678ad28a2b 0x70406a84750802) (w 0x1fb416482530a2b 0x9401e830d00e2 0x1ffc09c82fe84a7 0x1d5c33f88288593))))) (q (q (q (q (w 0x30fc40d873b072a 0xbfe08982bb01aa 0x6cc5a9899d177d 0xb2417f43958576) (w 0x20a2164c3950fce 0xd9c46886dd063a 0x26d43518c1d06c6 0x70459f8521106a)) (q (w 0x44c17f82c9072b 0xc34038847504a6 0x94e012803d01aa 0x94c3f88d3b00e1) (w 0x126c23f8aa28be7 0x1ffc0ec851b0272 0x1b2e1b089608c9f 0x1f6462c88290566))) (q (q (w 0x1d2c0d887010cfe 0x14344da84870fce 0x11d40ec864f099e 0x193e08987ff01aa) (w 0x5e417d82510665 0xbcc41488b904ea 0x1cec3ab87010cfe 0x193c61f881b13f2)) (q (w 0x17cc3f682bb0226 0xc3403886270ffe 0x1fc4012803d01aa 0x118c2aa417984a6) (w 0x255427088930eda 0x7540e587d90fce 0x100434d81af08ea 0x13840da89b484a3)))) (q (q (q (w 0x148c67a880a8667 0x29fc1d644018a36 0x1cec0d781bf06c2 0x1f9c1a68401187e) (w 0x1fb415d81130666 0x94c3f8817904a2 0x11d4186803d01aa 0x15f201ec071004a)) (q (w 0x11d41ca40718a46 0x5e608982ff01aa 0x19ba186ca090755 0x133c3ab863d0cfe) (w 0x35423a89f90942 0x76451d88b4872b 0x17ce00483ca8afb 0x1222337c1170ebd))) (q (q (w 0x239c49e8487178a 0x11d437686f31056 0x1d1647389548e77 0x50a1cac1130729) (w 0x260c1d4475f933a 0x13843f347bb8c76 0x197c25e87dc9037 0x20b61a58378897b)) (q (w 0x1a6a447c5230c9d 0xccc3f3469b90da 0x21b2199c64f0802 0x10060d78c3f0a46) (w 0x10d631381130869 0x44c4fc84cf0c79 0x94434d464f81aa 0x193e25e864f0fda)))))) (q (q (q (q (q (w 0x223c3ff8d3b0fd9 0x193e25e864f0a46 0x11d406a83330729 0x10043f643338226) (w 0xde43ff83af04a2 0x12f43ef834b1476 0x2b1c1a387eb069a 0xccc03942518676)) (q (w 0x12f4128880b0667 0x20a2128c3470fd6 0x193a19dc8b91ab2 0x94632f87eb04a2) (w 0x12f2019c1ff0065 0x1fb21cac251086a 0x201c1ca84018c2e 0x16b401988050b5e))) (q (q (w 0x9441a3847f007a 0xdec19987ea8067 0x12f431388871016 0x91a019c7f10066) (w 0xa944f842518712 0xdee45789aa8667 0x33fa1cac20b10d5 0x4446ae43898712)) (q (w 0x334423a84a3093e 0x128e13688bc886b 0x10e225ec2bb16a5 0xdec4b3443980fe) (w 0x193e2548c7886f7 0x32aa34dc1d70dd5 0xb0c05a46eb839a 0xb0e0f28958816b)))) (q (q (q (w 0xa2a048c00d0121 0x14696428b838e 0x1a061b686808fbf 0xb8216ec65d05b9) (w 0x3082435c3530202 0x11f405a48878b5e 0x2462068090816b 0x15f2447c0e51721)) (q (w 0x14b417f457d8cc2 0x51a17fc113051e 0x1eca296c1bd00ba 0x252428a47b38a66) (w 0x200429189bd1936 0x1fac23a87ff0382 0x257a28ac7dd0066 0xcc12988958b5e))) (q (q (w 0x75c29687d89133 0x4243a584530d56 0x13ac42b87b3081e 0x189426784f90a12) (w 0x2264402865d0a02 0x11d424d847f0a2a 0x1ffa229c7dd0066 0x5e4164880b0ca6)) (q (w 0x5e6019862705fe 0x1f740bc84530fd9 0x96c2ef41798fd6 0x1fac24d847f0ffe) (w 0x5e401982530b5a 0x14243d985f484b7 0x2014312865d09f2 0x49c12d81d3112a))))) (q (q (q (q (w 0x96e019825302f2 0x1c4164c60f1015 0xcc12d87ed0ffe 0x1de468a40718fd6) (w 0x1c42d7880685ff 0x2c2038c03304a6 0x45439d82d703da 0x201401982bb051e)) (q (w 0x2ebc32883408163 0x2014058880b0683 0x1ffc4fe87e700e2 0x1fb401987eb08ea) (w 0x20c0ca407184b6 0x252c5a6816501e2 0x4243d9840f0b9a 0x1f9c5cd88d50c82))) (q (q (w 0xc7c380865d1382 0x326c5ca874b061e 0x1e440bc81d30772 0x1fb415d803300e2) (w 0x20e23a87eb04b6 0x202c058c5af14f1 0xed401982530106 0x1fb415d80710f22)) (q (w 0xcc3f5847504b6 0x337c3f487e680e3 0x20e019880b00e2 0x24041a9881b1375) (w 0x20140ff874d178e 0x148c23a847f10f2 0x20c3ee81c11016 0x1fb43ff80710066)))) (q (q (q (w 0x6cc47b87e68107 0x22643f641798fba 0x189416e84f2832b 0x1c40ca8805178e) (w 0x28a46a840838106 0xda43ba41958ed2 0xcc3ee880b0226 0x33043f3425b8106)) (q (w 0x1ffc14787e90212 0x96c038847f0936 0x1ffc019880b0a46 0x10d451942dd8106) (w 0x1a84417882b148e 0x96c0bc8527108e 0x20c1b480710fba 0x20e16e880b0066))) (q (q (w 0x25611381090129 0x20c16e80710c4e 0x169a041c07101b2 0x25440240d99572) (w 0x230204ac627018e 0x16bc40241798a7e 0x89e30780c7100e 0x1c4041803304a6)) (q (w 0x20e0d9814080e3 0xe6a129c9070d41 0x18244d9425b86f6 0x15ba16ec1131186) (w 0x1ecc2b7437b88d2 0x1a943e543b5839a 0x1c4c38b882f1056 0x17645608ae6886b))))))) (q (q (q (q (q (q (w 0x26245f1445386d2 0x2f440585230e6e 0x11fc24d84b10ffe 0x2012234c0d50fba) (w 0x1f9c23483410162 0xf4019807101b6 0x238404287e68163 0x2f423a80c7100a)) (q (w 0x1fac3ff803300e2 0x89c40540338162 0xf405887eb0066 0x9142f28c4c8067) (w 0x201c5e485cd1436 0x161c40283e70b5e 0x14342d686251382 0xf424d865d03be))) (q (q (w 0x2f401980db0fce 0x1fac03880d50fba 0x1c405e88e0807b 0x2540194085807a) (w 0xf403880851aca 0x17142868bc88067 0xc44628403d8cba 0x21340a040718476)) (q (w 0x502042c47d021a 0x7c437a40959046 0xe6a058ccdd05b6 0x3b446740c7997a) (w 0x89e409814083e3 0x18e21a0c5e50bf9 0x23451e44698eb2 0x30542ad44eb835a)))) (q (q (q (w 0x14262228c808a03 0x145603b80ff032d 0x5940cd846f0149 0x161e04781ac88df) (w 0x23c0d6844b0151 0x312413182088bbf 0x143c20742098462 0xa0c123450f89fa)) (q (w 0x17d61f385aa8507 0xd02304c0531371 0x197468a82b708e6 0x1dc0e6846e8683) (w 0xc4c19186da88df 0xc5c19486da8ca7 0x1cde1de88ca8deb 0x2fc239dc2bd05a9))) (q (q (w 0xe54453475988fa 0x1e4663487310eeb 0xd023e5c0ed1395 0x16d43ec87e70a0a) (w 0x1fc420081130106 0x44c0a1805d0fea 0x1fc21a0c4010066 0x1fa6350882f1736)) (q (w 0xd0620081130682 0x208e0898b3f0ffd 0x1cc4250836f0eb1 0xc2e089882b0616) (w 0xd043f488230fe1 0xd0616484010226 0xc7416d824b0741 0x20ac42c87908eb3))))) (q (q (q (q (w 0x18f23c8c5230226 0x19223f4c5050cc2 0x1fd2411c7010fa6 0x2d23f4c0330fd2) (w 0x2345f881ab02b6 0xc2c179851b06f2 0x9b437686f3105e 0x1fa41a58a3d1946)) (q (w 0x6bc15d85930fb2 0x16c02e81130282 0x2d6089814300ae 0x1a8c4688ca30c79) (w 0x1fd428282bb016a 0x18f205ac0330cc2 0x19861a685130cbe 0x44c0a081b50fce))) (q (q (w 0x2d43ff80330fea 0x2014175830a8fd3 0x1cc463485b3008a 0x1a84468882b0f22) (w 0x1ffc29187e90d46 0x2d415d81130b26 0x1fac20083410592 0x2d61a68c0c808b)) (q (w 0x2d32022c0450fb9 0x78c5a6430b83ae 0xd361e2840e8683 0x1e8a104c29f0411) (w 0x1294453875b088a 0x15c1ea88248b67 0x9f440f47918222 0x16ce2d988a70942)))) (q (q (q (w 0x8223d1c5131331 0xf468a8bc90436 0x2f9a01ec5b50cba 0x24c41da42098226) (w 0x82401e87fe8fd3 0x1bfc380894d0fa6 0x1f9c3f885131736 0x44c01980cd0fea)) (q (w 0xf620080450fd6 0x197c3fa80b50fcd 0xf40228033019a 0x1bec47f403d8fd6) (w 0x148c1b48b9b1686 0x20ac42c85b2808b 0x8260de8b80816b 0xf63ee803d0591))) (q (q (w 0x1286293847b0941 0x16ce333868f01c1 0x11f4639468f802a 0x21360e48d1c908f) (w 0x2bbc2ad8a4b1505 0x29604480a490af 0x15cc21387110501 0x74c32e84af0a0a)) (q (w 0x1fd43ff803d0503 0x35c17544278066 0x13f627e84908ae7 0x21e60a0899d1665) (w 0x1a84468882b1429 0x6b244ac1410d46 0x2342ef81a50996 0xd1c15a87ba8997)))))) (q (q (q (q (q (w 0x1eee48283fc8bbf 0x26cc179860701b1 0x1de206cc2dd0c16 0x28f431e42dd8a92) (w 0x22961c28b609133 0x362457c11310f1 0x2dc08240d98226 0xd7e1af8c58816f)) (q (w 0x2df245bcbcf05e1 0xa8c51e48b988ce 0x2d8416e82509187 0x1174272855c84a3) (w 0x29c132802285bb 0x99615282468047 0x53a152cc1109e9 0x20ac28044e580be))) (q (q (w 0x1dc1e6450190b2 0x191413e85dc9197 0x233e00f85b28c8b 0x1f563ea812716d5) (w 0x1e82469c1151985 0x221c51c86d504f2 0xfdc00c83c28f43 0x30433a43c387fa)) (q (w 0x194417f43fd81a2 0x177e32f85de85ff 0x15ba46accbf0741 0x296c32948db83ae) (w 0x23865288c2691bb 0x84a471c103001d 0x1c2109c3d3127e 0x26fc3394071857a)))) (q (q (q (w 0x2bc2d948f794b6 0x20ac3c5821291fb 0x156c02b805b0ed6 0x1b82109c3d31256) (w 0x2c0a47fc2990ce2 0x148c0898c751686 0x188c1b686489203 0x15be0f1856e920b)) (q (w 0x2dd2483c103145d 0x2484243491d8cc6 0x252606a8140927b 0x252e273832d12d1) (w 0x136c2d94959836a 0x16ce336873519da 0x1702211c42300e9 0x83c4d0441d883a))) (q (q (w 0x239c17b496186de 0x2d1451f42f78d52 0x1c443fa496381b6 0x15d42dc899e92f7) (w 0x18e440383b90b5e 0x189430a83cf100a 0x1fec5c98199094e 0x15a422b897b0066)) (q (w 0xe420ccc4f90ada 0xd2c320428d851a 0xee4540434b8b9a 0x12242dc86768723) (w 0x13e644988210c82 0x66231cc0330ff5 0x6424641998a5e 0x1ddc35580d3028e))))) (q (q (q (q (w 0x266a33bc76d1126 0x540a0497b89fe 0xf6c06c497d828a 0xc5456743db8422) (w 0xec53d4983864a 0x26265788141028e 0xd6a103c2071385 0x134c203435b82d2)) (q (w 0xec00c877a9323 0x5040a3848d090e 0x267e0808b229337 0x24aa4d0cab10e25) (w 0x13043d049ab88c6 0x20ac3c58ae3184e 0x1a8c350843f1042 0x15d441281450f76))) (q (q (w 0xeaa21fc3d30b5e 0xd7a260c1e50672 0x217c613435f8576 0x1a8c35088d11056) (w 0x13c23ddc0cd0106 0x21dc29549af8842 0x163e2e2858e8a57 0xaec06480dd0d39)) (q (w 0x110e22188bc90ef 0xfa24d9c0c91999 0x2aec65e44498892 0x26e664f8146936f) (w 0xf4425249bb8282 0x26fe1b68a98937b 0x15b2214c4290ad9 0x141c4cf456d89ee)))) (q (q (q (w 0x16064748580933f 0x23a6256812911d5 0x2dc2475c4d70c61 0x23419c49c18576) (w 0x14f40e980909387 0x180c30087548123 0x272e0798bba8eab 0x2952335c0c10cd5)) (q (w 0x263a4f3c7fd18b2 0x19f416c86050c16 0x234441b8d008cfb 0x258e1968962931f) (w 0x224c41088910909 0x27c627788bc9123 0x27ce22e84e30ab9 0x784055844d0145))) (q (q (w 0x27de4c7876c889b 0x1952450c3211141 0x116446b49fd852e 0x94c0a248d78a42) (w 0x103a129c0570422 0x15da504c51109fe 0x15414c45778a06 0x1a3433986e30222)) (q (w 0xe841cd82710db6 0x223e0e3888e80ab 0x65e0c88357032d 0x122418786070b01) (w 0xd5e4498821192a 0x124a2a0c5410699 0x3344b3458189fe 0x191a50ac2bb0366)))))))) (q (q (q (q (q (q (q (w 0x21642d988ad088e 0x1c4c00f80c50082 0x22844b38b6f09de 0xaec48c89c70736) (w 0xc9c1b48a150c36 0x285e29c8c4e942b 0x2ada50dc5070925 0x18145b74a1d8a46)) (q (w 0x22743c34a2990ea 0x28ce54f85ec945f 0x28ee0878bf11781 0x326a004c0090209) (w 0x41644988210452 0x2b4a114c52313f1 0x154a4fcc4df08ea 0xe0c42d4937926e))) (q (q (w 0x1cf440c438383ba 0x216e0b281aa8e7b 0x72c45a82a30671 0x44c39e4a5192ea) (w 0x89c2ae4a558a46 0x16c02b866c844f 0xe9c4e181aa94bf 0x29de04481a69387)) (q (w 0x16404f801b028d 0x16640788bc8037 0xa840ea808d0045 0x203e32f8898813f) (w 0x154a322c6450c91 0x17b2324c52508b2 0x22662fc85ff0cb2 0x175c4068cb10e69)))) (q (q (q (w 0x2b9457c4a7b8a46 0x12ee25d852a94fb 0x224ccc4ff1331 0x1ee439a4009801a) (w 0x1c1e27f8706801b 0x215a53fc1bf1701 0x2240534a83957a 0xab419c8984950b)) (q (w 0x194456c42a18542 0x252e30d894a855b 0x36c490c92112a9 0x1db444987770cfe) (w 0x2a2e5ad8492930b 0xf2a54cc1d117c5 0x19aa017c02f0862 0x148c28043cb81a2))) (q (q (w 0xc1c12e82828863 0xa0e0dd8be884bb 0xef423d8a8914f5 0x2b8c2c2880d094a) (w 0x1f3c41089250f1e 0xf4c2ba85230f9a 0x2632280c5af1922 0x10423d8a7b077a)) (q (w 0x203444384a515c6 0xf4c28085af1472 0x24943e688210a46 0x15d43e7878f0e52) (w 0x140623a8962877b 0x238a2c2c6390fe9 0x3e4007463981de 0x105c45e40f981d2))))) (q (q (q (q (w 0xe841cd863504e2 0x95a335cb2d14e6 0x334604425785f6 0x1024205854a910f) (w 0x139609284e48817 0x22f22b7c4730add 0x93c31748e393e6 0x131a492c3250732)) (q (w 0x103a13ec81904fa 0xbd227bc4f70a06 0x140e23a811313be 0x108a452c6591149) (w 0x14341a0425984b2 0x108e3288a9a8683 0x6524b1c5d713d5 0xf4446b41958392))) (q (q (w 0x22461dc889087a3 0x94a150c1e10541 0x3541ab4253821e 0x263c2dc8ba486af) (w 0x20dc1d9848302de 0xc9428b48d78642 0x5140878d3e8a2f 0x117465b498d828e)) (q (w 0x19d469f8ca493bf 0x26364c6805b00ae 0xbc242ec32d10b9 0xb9a17ec2fd05f6) (w 0x197459242e781ee 0xda461a8cd893d7 0x10a45064a738366 0x12c50b44298a72)))) (q (q (q (w 0x23a425681d302ae 0x14e41a04a0d8252 0x15b6299856c8683 0x21fe23a887f184d) (w 0x13ee0b284fb0999 0x13921f6c3ed1925 0x11e41be44e5839e 0x285e246848708ee)) (q (w 0x174a53dc5131529 0x9f2134c269086e 0x13a464c44378a46 0x148c64b45d38b76) (w 0xc541608b6e9513 0x10d60898434952b 0x20bc41589c505e1 0x9961588264938b))) (q (q (w 0x2802508c1cd1421 0x22742184aa38b76 0x1dca218c7130e36 0x1dce0dd832709ce) (w 0x101a557c76d13bd 0x20745574ab1931a 0x147423d889a955f 0x269603e89a4956b)) (q (w 0x156a55bc4e71679 0x70c57a4ab988b2 0xc9c335855c9583 0x9cc2d4466b89ce) (w 0x105c31645a984de 0x19c220bc4e30aa6 0x6ec3354ac986ce 0x2b4602482248cd7)))))) (q (q (q (q (q (w 0x1324eac10f13a9 0x281c3f5404d889e 0x14ee29d8d4c889f 0x1faa4c9c9930fd5) (w 0xdb41824347868e 0x23c2311c6230582 0xd9c66248f18cba 0x1b1434a80e10ffa)) (q (w 0x1a5600f81f50d8e 0x1ff619c82a11a25 0x2d0c291885316dd 0x13fc4eb48538382) (w 0x61c583833893af 0x111c5504a078392 0x1f1c40c864715e6 0x2b4e376867f10b2))) (q (q (w 0xcb44aa86031271 0x137c2ae876d1126 0x2b661de881895ab 0xbca56dc4df090d) (w 0x31641958229047e 0x137c15d8b330226 0x2ffc3a5867f0e02 0x1ee455e423f81aa)) (q (w 0x1a8c305889695c3 0x205e06a8949102e 0x13ea44bc52313f1 0x297413f44fb8a66) (w 0xdbc13b85d9041e 0x9fe4a0898884ef 0x11460d484510349 0xbe24a0c2bf18d9)))) (q (q (q (w 0xa42023c049008e 0xb9a045c2230116 0x139c3f042038406 0x13c0d6422389be) (w 0xa464fb8556809f 0x1fe2173c60515e5 0x25b425247e18066 0x1a8c26784f892db)) (q (w 0xb5227cc1470f5e 0xdfc51342e785ce 0x289e0dc894a93ef 0x8fa572c05d1595) (w 0x3bc172423f9612 0x1fac0808acc95d7 0x2bd60898082959b 0x2cca4dec9bd1631))) (q (q (w 0x1c6c5384afd8642 0xc9435186a9106e 0x2a561b18a9494e3 0x2c0e08b83d50949) (w 0x195408b801f0ce5 0x30a416982d51a52 0x1c0433f894505e6 0x10443b4b058576)) (q (w 0x2e6c4a982d70083 0xaec1b487010cfe 0x25ae64d896a90ef 0x224c14780df17fd) (w 0x2e0c19887cd0642 0x2e6a06fc4df08ea 0x255c3e387010082 0x8ae19083690456))))) (q (q (q (q (w 0xaec178804105dd 0xa3e0ea81ac8083 0x1faa177c7e10fe5 0xe3c0d542e185c2) (w 0x1a1c04341ab811a 0x147426a8b28810f 0x135638e8cba871f 0x9fa3f0c71d1911)) (q (w 0x1b5a13fc1b509c2 0x26741754b07852a 0x2e7a588c05b1392 0x50a589c4590bb6) (w 0x2c4258cc6ff0d52 0xc444b34b1181a2 0x2c7665c89529637 0x2c7e30d8bf71735))) (q (q (w 0x2b4c38a87c71249 0x13a426b88d10cfe 0xda430d83211052 0x18bc4848b3295a7) (w 0xbcc13a8cb89213 0x20cc0a086a1105e 0x1615d80050182 0x9d6066875f10b9)) (q (w 0x2426066832d1211 0x17d62ea843b0be9 0x2c8e1958d490c5d 0x15a42b881df0a31) (w 0xb8a206c40d0812 0xda44e0451981de 0xaec1b489668ad3 0xd8e1b18ac8964b)))) (q (q (q (w 0x27b601989ed1011 0x1faa132c26515d9 0x283c5064345868a 0xd361a684909593) (w 0x2d62248c7011289 0xae45d04b278252 0x2c8c45e4b2983c2 0x243648687ea965f)) (q (w 0x161a563cac714e9 0x83c17a45498a92 0xebc46183aa9663 0x28c02584488757) (w 0x12e026807d139a 0xf1e1e38707081d 0x125a224c0d51335 0x7245048077078e))) (q (q (w 0x230e4cf87ea878f 0x23c2080c1010fd5 0x134c55a48f188da 0xaf41388058933f) (w 0x134c65a83a10c16 0x20ac38d82d50eb2 0x1a8435488d10cf2 0x1660e083210d46)) (q (w 0x1bc2079c0f30fd5 0x138c33c42718642 0x1a5202cc6a300b2 0x263c0b78b2d0b76) (w 0x1c7438088370cf2 0x1a562ae87770eda 0x25940dd860512cd 0x197c1a54967863e))))))) (q (q (q (q (q (q (w 0x6cc06687588697 0xd3e1a787ea956b 0x1faa0fbc1f70fd5 0xb8c3f542df85be) (w 0x205640a87ea85c7 0x1faa19bc3370fd5 0x3ec3f543438686 0xb9617287ea81f7)) (q (w 0x1faa07ec0fd0fd5 0x39c3f540eb81d6 0x3be07787ea81cf 0x1faa07bc0f70fd5) (w 0x7f43f541038206 0xd76163835c83fb 0x1faa19ec33d0fd5 0x7fc3f5433f867e))) (q (q (w 0xd66163835883ff 0x1faa1a9c3530fd5 0x23e43f5435186a2 0x26564ca87ea91f3) (w 0x1faa50cca190fd5 0x268c3f54a1f943e 0x27864f087ea9347 0x2902499c9330fd5)) (q (w 0x23b43f54a41858e 0x2a9655287ea91db 0x1faa1b9c3730fd5 0x2b743f5400b8016) (w 0x2a7654e87ea95bb 0x1faa434c8690fd5 0x2f643f54b2d9766 0x1d363a687ea9677)))) (q (q (q (w 0x1faa59ecbb90fd5 0x30ac3f5414d829a 0x230646087ea9687 0x1faa3edc7db0fd5) (w 0x15943f544c38986 0x25464a887ea8acb 0x1faa5a2cbc70fd5 0x168c3f545678ace)) (q (w 0x196e32d87ea8b47 0x1faa0bac1750fd5 0x5e43f5486b90d6 0x109e163842682f3) (w 0x1faa2efc5df0fd5 0x29143f54207840e 0xf6163803c948b 0x1faa05bc2c7016d))) (q (q (w 0xe8c3f549cb9396 0x65e16381968747 0x1faa45fc8bf0fd5 0x18e43f54205840a) (w 0x2616380088c73 0x1faa163c9070fd5 0x1d843f5490794f6 0x29ee57587ea8ec3)) (q (w 0x1faa101c2030fd5 0x14643f54a5794ae 0x1fae23880aa8a33 0x2064223c4470a55) (w 0x221a295c61b0c8e 0x2c64179488780ba 0x242e30d890a95d7 0xd3219ec33d05c9))))) (q (q (q (q (w 0x27c4c9434d8952 0x286e2578a1a9633 0xa0a042c0bf0109 0x20dc1734b478c06) (w 0x13bc25d42e791a2 0x10be0e6842e8977 0x20ac39887750949 0x2dfc219473190b2)) (q (w 0x20223bac9eb0c9e 0xcb451649eb8066 0x1f644798a60945b 0x224c49e48f38486) (w 0x3dc007493d91a2 0x13240ab8159025a 0xc7465c4a619686 0x1c633f8071144a))) (q (q (w 0xe6c5cd82fd14a5 0xbf61b4871d0e02 0xda45b7860514e5 0x2bcc21085c08c0b) (w 0x22d22e0c3210c62 0xeae32f83ab105a 0x8ae26f822b04e1 0x2b521b1c3631081)) (q (w 0x235c5eb482d8372 0x210626f82710642 0x56245ac5ad0471 0x76452248d781e6) (w 0x5f400e82da83b3 0x229a00ec86511a2 0x5f642c882b0a46 0x19d2432c65716a1)))) (q (q (q (w 0x2ba465c403f807e 0x289622e855c914f 0x14b246dc47311b5 0x4b40a74a4581aa) (w 0x3540204ad580be 0x2d3662589ea8083 0x285a5a7c31f1649 0x8344a24b518072)) (q (w 0xda45d44b5986de 0x266a5b6cb6d16c7 0x27aa209c48d0826 0x15fc4c740df81be) (w 0x137c190816f17ae 0x18ac246416f906e 0xdee29e837a8aff 0xb92315cb150ff5))) (q (q (w 0x141431e499b83fa 0x202a58ac65d0b0a 0xda42c2850502f2 0x14140bc4b71971a) (w 0x238429485dc82f3 0x202c1b489a70c0a 0xc3c499826d02f2 0x20ac41781b30226)) (q (w 0x2bd452d87a70fea 0x1c4c38b84350d4a 0xcc18781b316e2 0x2c541a987e70fba) (w 0xce3fd857d0fe2 0xcc2c2850510d1 0x44c3dd87e68067 0x103c3ee846d1422)))))) (q (q (q (q (q (w 0x109c40388b90502 0x14142a6865d0e22 0xab4298877882f3 0x146c46d44278cba) (w 0x253410484a50fb2 0x2e744e286ff0d42 0x3454213880b06d2 0x1eec1e987e70cba)) (q (w 0xf43ee88070226 0x1fec2828179095e 0x16142be87f10066 0x5e62e585fa8067) (w 0x152c007844b13a5 0x6940d6816502c2 0x109e5b587d8834b 0x20bc42c88891289))) (q (q (w 0x58c4f5443586de 0x2544486800e8897 0x152e67d8bf3132a 0x152c69380fd0ec1) (w 0x19c030800e8a97 0x3fe07f83c68c0b 0xe421e3c61d11d5 0x5401f43918b5e)) (q (w 0x199a00ac3ff07ee 0x157201fc10b021e 0x7a460c461d8372 0x19bc3814869895a) (w 0xf1c39a857b0b66 0x2e2c49d8af312ae 0x186c46888371302 0x37415d84750642)))) (q (q (q (w 0x2641fc43c78192 0x1cd41be81c508be 0x234c293849d0d82 0xe645cd8d071156) (w 0x1c9c3a787cd0736 0x3241e387150df2 0x27a423a832101ba 0x26649381630c36)) (q (w 0x122457989250839 0x1c543e3879b1936 0x234433f86d311ce 0x2ccc26b84e90de6) (w 0x186c493809904e2 0x2a0a04cc4750642 0x50416e805b0f72 0x58e354889d028e))) (q (q (w 0x2aac1df83c115c1 0xf0606a87be838b 0x1ffa1e3c1cf0b0d 0x117e3fd80f710d2) (w 0x12b40f48b43001d 0x117e3fd845f0ffe 0x12260e8812d1875 0x30ea24ec2211815)) (q (w 0x4b43ff81e9095a 0x80a22fc7fb08be 0x74463f42038686 0x159e07985668b0f) (w 0x1f041c8870f1545 0x1e143e288071462 0x16b4105878b10b2 0x1d043a388e7093a))))) (q (q (q (q (w 0x25dc00788f9045e 0xb9405e80e70296 0xd8412481f70406 0x1fd427083a7180a) (w 0x18720a5c54d029a 0x2f45b587d908c6 0x1db43e188a312ee 0x52c18787430c62)) (q (w 0x1fd430d84e10772 0x8e20a5c54d029a 0x2cf40ff85b70992 0x7440a58a608407) (w 0x177c404414b8252 0x1f9c10188050296 0x1fec15a880b0ace 0x4b4007414b88be))) (q (q (w 0x744227412d8246 0x117e07b899a8407 0x6b20a5c2030295 0x2c64132840b1862) (w 0xcdc1a2814b0936 0x102e0e88993011a 0xc3c0a581b91439 0xd143f384e71016)) (q (w 0x24da0dcc3471012 0x6e43ec840b08ae 0x1f9c1bc861b09ce 0xd1c1a283431012) (w 0x52c291854d061e 0xad460241b99016 0x282a205c2e503ee 0x102c33183370686)))) (q (q (q (w 0x264c15188c4893b 0x6e43ff42a38816 0xa8c24e840b0373 0x127432181b88547) (w 0x7f445a41b98816 0x1fdc618802500d2 0x126c0a68a990cb2 0xa8c1d2849d0296)) (q (w 0x22ec0a6c1b90816 0x27ac11187488373 0x202a151c3d30447 0x3cc05e82a30406) (w 0x52c0dc814d01f6 0x88a101c1d90ffe 0x7643ff82c907da 0x13b44f688930eda))) (q (q (w 0x3cc05e87e7100e 0x27ac101814d01f6 0x6e40a580250296 0x53607a8a1a8297) (w 0x3a0dcc98b0e21 0x19407988ed15aa 0xabc13542038252 0x139c0da89388447)) (q (w 0xabe00f88fc8547 0x14aa1d2c82310a9 0x6dc3ec43ed90b2 0x27ea02fc05f0fce) (w 0x224464440b88ea 0x17c3f381b70fb2 0x24430b8a0d07ca 0x39c007405f824e))))))))) (q (q (q (q (q (q (q (q (w 0x6dc213409181ee 0x49c02f80910fce 0x11c4d1876880bf 0x9e01382e28123) (w 0x272c46f8091001e 0x17e02f80f3024e 0x6bc07b8027029d 0x2440c64027824e)) (q (w 0x1f5a07bc0f3029e 0x3dc3f181b716d6 0x17c0d78127004e 0x1fe42058808831b) (w 0x3ec30c87f305de 0x3dc3f1818d017a 0x17c30981af1006 0x1f9a013c027024e))) (q (q (w 0x1f5207bc1bb01e6 0x9c07b81c30376 0xe2c04681a4831b 0x12ac56e87d90122) (w 0x54c0a781c300be 0x49c01380f7035e 0x2f8a048c18d0c26 0x63404887d90406)) (q (w 0x6bc01381c301ee 0x63a013c12700be 0x17e03b8a1908de 0x9c3ff81c10fb9) (w 0x3de1c5854a8123 0x265469380fd00bd 0x17e04881af01ee 0x4bc3ed8761001d)))) (q (q (q (w 0x28140b880270266 0x28143ee405f80be 0x1fc05240f7804e 0x1da40ca80470f66) (w 0x2962398089134a 0x265440a8951001d 0x2942a5838b0ed2 0x6bc048805f01ee)) (q (w 0x1f9c0d987dc80bf 0x2960fb82de8123 0x9e013805f0121 0x13c202fc1db00c9) (w 0x15141f04065882a 0x4ce3a889ea81ef 0x27aa0c6c6570a75 0x11c4594418f912e))) (q (q (w 0x76e0eb837a834b 0x27aa101c9e913d5 0x27e44f542ef9586 0xf862ec896086f7) (w 0x281a1f2c36910a5 0x249c4f5440b92e6 0xb9e19082e6882b 0x55200ec0d70039)) (q (w 0x186c4d641558a46 0x11be0ea87fc884f 0x1d1224ec1d51385 0x186c51687c508ea) (w 0x18a45d844f193d6 0x942ba81070722 0x1d3c4108d0910fe 0x27ac2d78475184e))))) (q (q (q (q (w 0x33c13f40258772 0x160858004820f 0x163202cc32100b1 0xc9c198427f8b6e) (w 0xe442bf8ca88663 0x208444980d50772 0x152e19089c68a77 0xbe41d382170671)) (q (w 0xeba09bc13706fe 0x15fe1bf8567856a 0x31e0de8517018d 0x117427185bf1071) (w 0x19d433984070caa 0x344060825307a2 0xadc0f18a368b1b 0xb5a2dfc0770b67))) (q (q (w 0x177e0688143002e 0x187610f85b50465 0x18a615581fb0465 0x1e415480670155) (w 0x19be10e800e8cab 0x17e2360c2b70fd5 0xfcc25f47038b6e 0xec00386b102be)) (q (w 0x116c03a40078166 0x1c55e823b0aaa 0x2d044aa841f0ef6 0x20a434186f311ce) (w 0xec08e86670cda 0x261449e86a3028e 0x20a2003c0b301aa 0x1c08e818510de)))) (q (q (q (w 0x24f435181470076 0x122a003c0b301aa 0x6400988710c16 0x22044904013802e) (w 0x1c0c086bb1146 0x24f435181470026 0x1494326400781aa 0x251419d82791312)) (q (w 0x20bc42c88a31102 0xdbc06a86b70d76 0x228c3be88428027 0x176c32640198652) (w 0x2d0420f8449157a 0x8cc2da88068677 0x251415a820b041e 0x1f3c19d874b0e02))) (q (q (w 0x51c02981ed0032 0x1bd41b7866d01aa 0x6618f87f10ce6 0x1bcc42c88e70675) (w 0x6416b433b8dda 0x19cc37a836f0676 0x6615d80d50cda 0x21644a282790c99)) (q (w 0x11243a587410e02 0x57c2028403098a 0x354009801902fe 0xca436b836f0d5e) (w 0x25c2aa4013862e 0x663428abd00ea 0x5fc00c84190ab9 0x1d2c44986bf0eda)))))) (q (q (q (q (q (w 0x4c3018303090e 0x1abc19480d5028e 0x9e455e864c8027 0x251442183bf0c06) (w 0x216416b8b4112aa 0x1a844688893105e 0x1b0c1b780130d46 0xaec3dc803f0dae)) (q (w 0xc5c06a810b021e 0x236457840138652 0x1a00cc2bb0ae6 0x2a32003c1b50026) (w 0x2f3c30188590eee 0xefc35086ab0652 0x25241e08835136a 0xaec00c8007166e))) (q (q (w 0x3072009c1b5019e 0xfe2ae855b0a4a 0x164203ac6111015 0x17fa04bc5c7078a) (w 0x171c15a86630b6e 0xa84542417f88da 0xc0e0348c2c8543 0x318c0ab812b001d)) (q (w 0xca6074800e8257 0x2da19dc1fd1659 0x18c3f740b7966a 0x4ae633812a878b) (w 0x2e8a1f9c1ff1659 0x2644f54403856e 0x80411a409986d2 0x101610f8b0a8403)))) (q (q (q (w 0xb2a20cc3190e75 0x18456f42cb8842 0x3c154807d083f 0x11260e4873f032a) (w 0x121e1b585d91151 0x297a245c75f05b5 0x169422144bf927e 0x28043238863098e)) (q (w 0x160a221c61b0aea 0x16f43c185bd03de 0x7dc11c44c58656 0x12610c8049048e) (w 0x17ea2aac5350ecd 0x84450b45739a32 0x16dc2e488fa8b4b 0x1036233840c8c8f))) (q (q (w 0x1b21d8c1e90761 0x124118464d8432 0x17ec52085ec8ccf 0x283c20745fb875a) (w 0x3282214c4290ada 0x12a4214468383d6 0x17440fd858a8853 0x97c13182388ba3)) (q (w 0x2961a880a484bf 0x101a131c0bd16d1 0x120c00a43519906 0x7dc2d140158192) (w 0x7d4362879c8b47 0x23c20741f58b82 0x187c16083048b83 0x1b8c356868d02ba))))) (q (q (q (q (w 0x168c261415d8532 0x130e033800e860b 0x6240c3841f08de 0x78415983a7093a) (w 0x6260ee891e830f 0x2b6a0f0c1df11ad 0x137c4498837132e 0xebc14d84c0893b)) (q (w 0x7741d3429b83ca 0x1f415480aa875f 0x4d402842a98392 0x1461f1822100c2) (w 0x1b92110c3190e09 0x58400743e380ba 0x1fc03080670322 0x130615b8ba30a22))) (q (q (w 0x103c007807f083d 0x16dc11945a381fe 0x13c1f446ad83fe 0x2a84659404f809a) (w 0x16dc57f423b8476 0x1abe32f890287d3 0x7245d185c10151 0x1ac603582b70b83)) (q (w 0x103a35bc1d10755 0xadc5d185c108d6 0x1b9625c86d48d77 0x1642382c2171479) (w 0x17240fd8223005e 0x88e15a83a6805f 0x16a215ec2bd1635 0x1aac3c7814707de)))) (q (q (q (w 0x11643e987cf117a 0x28045cf88b30c96 0x70415e825b063a 0x26344188ae684b7) (w 0x149455d8c1d1a0a 0x3540e0825b164a 0xda415d84dd09a2 0x22cc22d88fe84b7)) (q (w 0xda42928b9f08a6 0x1c7433f875887df 0x16a60e486ba88b7 0x1564020471180a6) (w 0x2b2a2acc3690736 0x1b5c55d845914be 0xc740e08d05117a 0x1a9c1ee8b728e77))) (q (q (w 0xdf44c6872314be 0x134460e86d50e6a 0x1494589437d89ba 0x134412d873b06fa) (w 0xaf415d8c3309ba 0x20d4087810b01aa 0x124212dc1c106d2 0x192c45987d304de)) (q (w 0xdf61b485250bb6 0x2c7212dc49b04b5 0x213c49587010076 0xfc50084450eee) (w 0x22f455d8459173e 0xda415e8c831a0a 0x25aa1eecb25063a 0xe7c38a88d11126))))))) (q (q (q (q (q (q (w 0x132435d87d9052a 0x46c056800308f2 0xe3ee82bb038e 0x1bf208dc5c50c7d) (w 0x2d6401d804316e6 0x10c47280028087 0xe1dc83690936 0xc17881050df1)) (q (w 0xda415d86270772 0x41608d88048007 0x1b2434f879f0006 0x9b41be8c1d0dbe) (w 0x133c26884dd07ba 0x1ddc01f400384b6 0x320c45e887708b2 0x29a208dc311063a))) (q (q (w 0x1cac3e980150a9e 0x10c37e870113c6 0x30745ea8b59041a 0x1564167811b06fa) (w 0x137424d80030906 0xe12d836909a2 0x1f6403588e50d75 0xfba00ac1af0386)) (q (w 0x5400140439402 0x1fb403a825b0fba 0x51c38887d88007 0x7b42c7420d8a5a) (w 0x1edc16d88050766 0x96e46880d51952 0x22f436e8459007d 0x234438d87770eb2)))) (q (q (q (w 0x83435186a90d56 0xfe06a836511ca 0xbc61cd825b0e29 0x1743bb82990fc1) (w 0x11643718acb0ab6 0x341445e868d1576 0xfc15e82f1063a 0x16dc402403f81aa)) (q (w 0xe30c800285e3 0x149422c85d7173d 0x70400a87dc87bb 0x216440f8c9a802b) (w 0x16c43b6876b1126 0x2aec22c80430ab6 0x320c68288bd0f32 0xaec59282bd063a))) (q (q (w 0xb3c08d404386d2 0x412021c0430ab2 0x290a08dc26d0b5e 0x156c5cf877718aa) (w 0x118c35887d8857b 0x10464d42cf88ae 0x20bc21a88930c06 0xa541cf87130e2a)) (q (w 0x223c26486bb0fb2 0x16c416782bd0a36 0x1e9c47281c70236 0x10c1be86df0f2e) (w 0x1374268849b0fba 0x18444058369002a 0x10e3f684cf0006 0x19d43cb8b110b61))))) (q (q (q (q (w 0xdf408d8c1d0dbe 0x20d401f810b021e 0x184440583690086 0x137426887ed0576) (w 0x18642678003002a 0xfe0688b4a8007 0xe7c560820d063a 0x1c74355889d0736)) (q (w 0xe943e987d10216 0x147c31087c108a6 0xaec12983690972 0xf8c4e840438382) (w 0xe7c5738a471a52 0x1c0433f872d113a 0x2a043c487870e3a 0xe6a08dc2bb0382))) (q (q (w 0x2a4c397871d1022 0x17ac381846b0fb2 0x41414f88e5081e 0x108408d88050b8a) (w 0x10c15284110836 0x5c4313880707ba 0xda45c387dd0382 0xc3fa86111016)) (q (w 0x320c4ad4043899e 0x11641be87630ab6 0xda415284f50a4a 0xc74137803e8237) (w 0xe6c1cf820d1582 0x43c38e86ab113a 0x24b43e987d10216 0x147c31087c1074a)))) (q (q (q (w 0xda415d81c10972 0x10e30a8042807f 0x1f6408c846314d5 0xdf630a8806857b) (w 0x2352021c0431491 0xdac65e83751906 0x19fc38e83dd0bae 0x156c3b588590eee)) (q (w 0x1c2c4af84590a4a 0x1fb43ae87630e42 0x46e08d82a509ea 0x166c38b872907f1) (w 0x20441b489190736 0x17ac2fc846b0232 0x201408285c5053e 0x2e1c3ee88070b5e))) (q (q (w 0xaec2d686111016 0x70430a88e5081e 0x11745248b870fba 0x1fd402184110836) (w 0x2922021c4cf0006 0x202c021811b007e 0x7040b886270c22 0xc3fa8b870fba)) (q (w 0x2d8c0b1871a8007 0x334524803f8376 0x202c18f849b16b6 0x2922021c7e70c22) (w 0x2f40dd831f164a 0x184440580430926 0x1f9c27087f50fce 0x832001c003099e)))))) (q (q (q (q (q (w 0x124a021cafd133a 0x126c3ee8b5b01ea 0xf74068800c8237 0xc841b48b250ad2) (w 0x201c08d8a490382 0x138c26780750c2a 0x1fd427387e709a6 0xe001880909be)) (q (w 0x1502006cb110f71 0x17c007411b8a8a 0xeec0fa405f89ca 0xdd6304839a83eb) (w 0x2bf21ddc9a10735 0x1f3433f8b8b0902 0x62c21443ef8fa6 0x62e3da87750cba))) (q (q (w 0x119c20dc999081d 0x108629c86eb08da 0x114e00187ff0fea 0x7342178d4f081d) (w 0x1f62240c65d0a72 0xd063ee8a450682 0xd5c241c5af06f9 0x20141dc83410d46)) (q (w 0x133c3ee865d15f6 0xd5e22980030ffe 0xda42ba83ef0a55 0x186c27484d715a6) (w 0x126c40386190fda 0x114c1ab88090006 0x103a1abc6150fba 0x7340c68657085e)))) (q (q (q (w 0x133c29b84fb031b 0xc3ff83571016 0x23a44f28a0c86af 0x100a1f7c1df095a) (w 0xfbc1ab440380d6 0xd5e00187ff099e 0x1f9c229ca151491 0x1554207449186ae)) (q (w 0x66632e88f10332 0x202c1ab80910921 0x14e40cc88090c22 0x124626780030ffe) (w 0x1a8c522830b0fb1 0x1fd4276880904b6 0x1f7418f84910952 0x1ffc1ab85390fce))) (q (q (w 0x124a248c4cf0006 0x14e40cc40b7816e 0x124426784b9895a 0x1ffa268c0030ffe) (w 0x1f6227ac0030a72 0x6bc0db856b08e6 0x13d430c87ed142a 0x1ffc24884ad099e)) (q (w 0x1f9c26888090006 0x2b92001c07506ae 0x1a8a1abc463037e 0x344a248c1470a76) (w 0xcac45e429d853a 0x1fc2268cb330832 0x2b2a27ac0030cc2 0x22f455d811908b2))))) (q (q (q (q (w 0xc3c18b86f51566 0x1bcc16b82d503de 0xaec06681b502c6 0x6b42388a5883df) (w 0x14c0ea808d0666 0x1aa444381470fb2 0xb543df86f30212 0x6d41bc863d061e)) (q (w 0xaec407834b019a 0xc4c587f1099e 0x13d43f387ff1492 0x262c5ae42d78fba) (w 0x1fd427087e7099e 0xc3f887ff05ae 0x1f2c4b981a885af 0x4c60e5813102c2))) (q (q (w 0x134437986a91375 0x201c1298bf507fa 0xaec203861b0c2a 0x20cc1958bce862f) (w 0x2c8c45b434b90f2 0x1a844688837105e 0x30452f81450d46 0x186c58887b90696)) (q (w 0xc5c3f644f58576 0x149455e81cb026e 0x138c00187f10aa2 0xc5e27387e709a6) (w 0x13ee22c887d194d 0x1bcc35489b90695 0x101c39a83fd09a2 0x186c1298bf509f6)))) (q (q (q (w 0xd840c3434b8576 0x2cba0c3c1311032 0x1f3433f88370476 0xaec30d81870fa6) (w 0x3c0b28a76830f 0x10ec07f85a314ca 0x72c15a8131030e 0x18544038bf50af2)) (q (w 0x11c421c40ff8c36 0x3fc52c811b0b8e 0x201c1a581bf0fb2 0x13d439a40ff8c2a) (w 0x297c3dc81448237 0x241400286d70263 0x20dc42c84351646 0x1db43b586ab0cfe))) (q (q (w 0x46c22c855b0eee 0xaec30d8b110696 0x1dc033846e800b 0x64208dc1cb0a2a) (w 0x3b40b087cb0816 0x296442d40ed8396 0x23cc0d286bb06f2 0x3b4007808900c2)) (q (w 0x6fc3ec811b14ca 0x72c07f8805000a 0x3fe0e58136800b 0x4de3ec81191355) (w 0x1fd400280ff0fd9 0xc5c15a88090ffe 0xc3f884cf056a 0x139c3f384d309c6)))))))) (q (q (q (q (q (q (q (w 0x163ff880909be 0x72c238807f0541 0xb5c00287dc81ff 0x14c0d28118800b) (w 0x160028074830f 0x129c627886d13c9 0x133c24980b70012 0x13b43fa84a90a9a)) (q (w 0x1fc42be88090fce 0xd32004c0050006 0x2205bc52f0a6a 0x198c4ba80050a72) (w 0xc3f882b5000a 0x2cd42448328800b 0x126c3fa8b5b1516 0x133c357881b0272))) (q (q (w 0xc3f880051012 0x48c26440098ffe 0x8ee002815902a6 0x1f9c5ad80f503ba) (w 0x2426f84e70fea 0x1409c849b0ffe 0xca2004c0030fe2 0xa8625684890606)) (q (w 0x3c45ed812d1875 0xa843fa84ed0fce 0x20240f484ad0476 0x1fc4002800916ca) (w 0x1c0a040038006 0x163bb86770d56 0x4c00384771369 0x1e06681b50032)))) (q (q (q (w 0x1606681b50009 0x299403b80670899 0xacc0e5808f035a 0x2994076800e8013) (w 0xfa440240138236 0x2acc0f78a3d013e 0x118c3bb87d91496 0x1aac1b7845708ba)) (q (w 0xad40a08833044e 0x3341c9898b036a 0x31bc0c040198fce 0x23dc3ec86f503aa) (w 0x1aac35f8277110e 0x94c06687770ee2 0x754275409f8576 0x157423187d91566))) (q (q (w 0x1bfc1c9898b013e 0x3340da81630fa2 0x172c6518640813f 0x262c2a28a590a1e) (w 0x42c04f40ed8726 0x663f380190212 0xde42e68a3d0c75 0x1bcc07680190702)) (q (w 0xaec0da800302c6 0x1f9c06683931316 0x115c2db8c468033 0x6d4003855d100a) (w 0x1fd424d8003000a 0x262c3f382b50032 0x462002c0750726 0xe140ad81a903aa))))) (q (q (q (q (w 0x1af40a381810a8e 0x202c37981090d52 0xcb4485885d0f7e 0x6d400180051012) (w 0x1615d87e7019a 0x1e17c87050751 0x1ffc40380051491 0xeaa002c6150fba)) (q (w 0x2cca00cc0050396 0x34419409f921e 0x19dc4f9400d8576 0x293c41a8abb0f72) (w 0xc6419586db0dae 0x23ca076c61b013e 0x2ab425380670342 0x1f641bc81cb14b2))) (q (q (w 0x46423189a881e3 0x22400941818fb2 0x24207885b09fe 0x4a0d0c1cb14b2) (w 0x4a07fc51101fe 0x17240fd8591091e 0x201420f84a70b6e 0x34025807d0212)) (q (w 0x6841b083791066 0xc0c080ff14b2 0x4a006c1cb056a 0x107c009c40f09fe) (w 0x6841bc807d153e 0x340df87d901fe 0x2cda006c1cb056a 0x42400888171996)))) (q (q (q (w 0x2402784a7155a 0x260e5800314b2 0x1ebc248841d1079 0x2420881871576) (w 0x1b6c076818106c2 0x1fd4338879b0d8a 0x2fd419586d7001a 0x186c04f8319100e)) (q (w 0x26308880b0006 0x9aa027c1cb0445 0x11c42e78899045a 0x1f454f80f1034a) (w 0x13c1c083790096 0x12dc00481bf0fb2 0xc3c0e582b5001a 0x201c5fa832b0dae))) (q (q (w 0x202c30d809f0632 0x1f743ff80050c22 0x2600c88090006 0x22006c0ff0341) (w 0x3fc00940098c2a 0xc6419586d68027 0x24e422e8abc8097 0x94c336804b12d2)) (q (w 0x13e30d82bb17ea 0x10d453f87b90095 0x15743bb876b0d56 0x3b630d84631272) (w 0x1f641ef80510025 0xc027880701da 0x103a009c6111016 0xde44eb807d153e)))))) (q (q (q (q (q (w 0x1f6407f800d12e6 0x3043fa8013037e 0x2405e80d501a2 0x202415a87ff0fba) (w 0x292400281cb0032 0xc7c01f8074800b 0x1f743f380cd0fe2 0x155c16e89b68013)) (q (w 0x1c6c3bb8ab51752 0x1a8c35486ab11a2 0x2d9a006c31f0382 0x16c08e82bf0166) (w 0x3404181470076 0x1d4066831f0382 0x1f9c00480030936 0x1ffc3ee80050fe2))) (q (q (w 0x9bc22e83508013 0xe6c4a1855d0c92 0x1c6c3bb89530f82 0x1aa4355882f10b2) (w 0x361b481c10d42 0x1c6c55e889d1449 0x2dbc1cd895d0f72 0x2132009c3690382)) (q (w 0x1f6428f845d0946 0x28d42ab855d0c92 0x297408788a68033 0x21644a18b9b12a6) (w 0x1ddc3b5871d0e02 0x4c18e83110032 0x83405e80d10182 0x152c404851311ca)))) (q (q (q (w 0xaec0e08003001a 0x4e3ff87f100ea 0xc00688e50419 0x2c2440480d50382) (w 0x1fc400987f500ea 0x140048a490ffe 0x186c03a40058fba 0x1f9c066832d013e)) (q (w 0x1fc42be88090006 0x12a004c7dd000a 0x291c4ea82eb0cda 0x1c04355867f086a) (w 0xee4246874b0e82 0x186c06a86f10576 0x16dc0178378801b 0x1bc4187800d100a))) (q (q (w 0x1d41b087f501aa 0x354378830f075a 0x240f284290fea 0x198c2be88090006) (w 0x1f743f882b5000a 0x198c34140099492 0x16440148238801b 0x664bf87f48027)) (q (w 0x12a428280b70331 0x17fc15b87d88053 0x13cc3518467148a 0xa43fa8afb04b6) (w 0x24002865d0b8a 0x114a014c5b70fba 0x1d400487e70122 0xc7c014803b9012))))) (q (q (q (q (w 0x29f2014c0090fce 0x1fd432784330a0a 0x16bc540403f800a 0x1874342880704b2) (w 0x1fb415f81ed14be 0x2d4c16d8185056e 0x46402d805d097a 0x19fc35f878500a6)) (q (w 0xee43a587470f5e 0xc7c3ee80cd0efa 0x12c01f803a8097 0x1f9c0488029100a) (w 0x1892014c0090006 0x186c04f403b8a1a 0x186405e880b0fda 0x12a428384930c22))) (q (q (w 0x2419080050006 0xc01d88090032 0xa43ee8009000a 0xee43d583408077) (w 0xc0c587f501aa 0x1600480050fba 0x2bf45cd813b0a95 0x1c0433f86190fda)) (q (w 0x184440589570f8e 0x2419087dd0006 0xec40280051012 0x3a426440058052) (w 0x4a44308b270013 0xa609c849b16b6 0xee00286b70fe1 0x1fc400280290fe9)))) (q (q (q (w 0x1ac41687d88053 0x16dc2d3823907e2 0x181c402821107ae 0x12344aa8977142e) (w 0x1e340f688a30c92 0x127433e87c30eda 0xec404832d1222 0x1fc40028003056a)) (q (w 0xa43ff87e701b6 0x12014c8070fda 0x202c3f8865916ae 0xa630c86150052) (w 0x198c25681e91591 0xa63f880050052 0x1a7201dc1bb169d 0xfe15d80c501ae))) (q (q (w 0x1c4c108882f0076 0x202c1b48b631232 0x1409c849b0c22 0x1f9c0dd82bb063e) (w 0xfc57e403b8052 0x1f1c10887010cfe 0xc7c1b489571226 0xfe40480750576)) (q (w 0x12e427981d3141d 0xfc00284ad0cba 0x1f9c09c80030936 0x201c01d87ff0052) (w 0xa630a8a49000a 0x4a42c388df0991 0x2f45a88bda8077 0x54c07284c8807f))))))) (q (q (q (q (q (w 0x13240c4404b82ae 0x13e0258123025a 0x301440285b7005d 0x2f84500830f0b76) (w 0x1f0431882210c5a 0x239c42c87c51152 0xbe30d82b50e82 0x146653887b0c91)) (q (w 0xbc01dc03f0075 0x186c02884ab0fea 0x1401486af1012 0xea017c003100e) (w 0xc3c31887c31146 0x7740178361074e 0x14425587f5056a 0xa435788090c36))) (q (q (w 0xbe0018807000a 0x1401481dd009d 0xfe32c83828077 0xad401d802f1016) (w 0xbe3f88029000a 0x254c1ee80410b49 0x224c524803b86d2 0x15743bb876d0e02)) (q (w 0x126c00a88e5059e 0xbc40588070006 0x1401484ab0fea 0x20241158a488083) (w 0xbc09c849b0082 0x1425587f51016 0x1407a89d88083 0x224c01d404f8052)))) (q (q (q (w 0x15743bb876d0e02 0x202400a88e5059e 0x1fd430c87ed0456 0x4e4001849b009e) (w 0x202c0208029000a 0x1ffc308802f100e 0x54407b8bda8007 0x12b41f781290a16)) (q (w 0x56002802903be 0x5402689dd0991 0x77c094853911d2 0x185400280030052) (w 0x5bc42088048007 0x25d40e5830c800b 0xa618f8b62802b 0xbe1188ad10471))) (q (q (w 0x5600a89730535 0x1f6408c81b1027d 0x25342ef89bc8077 0x1be437f88d10d52) (w 0x1f640df81368083 0x101c1fe8894809b 0x322a027c79107a2 0x1fea028c6a10c16)) (q (w 0x103a041c003012a 0x148c40588a5055a 0x6e406681b50106 0x19843ff84b50fce) (w 0x1f7400187fb0afa 0x250457440838fe2 0x241459185df0b3e 0x20dc30d82bb05e6))))) (q (q (q (w 0x1b943864095898e 0x106402983710d76 0x22c68d40b38286 0x2bb4693800f08a2) (w 0x22e235808f134a 0x103c693840b0e0d 0x2824260811b074e 0x1cfc05980bd0116)) (q (w 0xd8415c80950fda 0x206465387d90baa 0x105c57b8437098e 0x20dc3b587d10396) (w 0x1f9c38086ab0cfe 0x1d5c3a7882b129a 0x1fc4291862b12b2 0x20c404861b0fba))) (w 0xc3fd880707a6 0x117 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1761333),(2,126039076547078578135113781),(3,77380587377136758183821462),(4,117108257235081),(5,1026939476591665204),(6,1013416031312806033),(9,71335183677954199131652260),(10,140752589430941),(12,7821982487788168585241),(13,693328631907169929454030012421),(14,126032730542822310992363525),(17,515044718533180521813973803150),(18,463926292795531286),(19,100609676443681),(20,96718751479049957876867101),(22,66497856797758229383905413),(23,8560325178182897877156),(24,32644834516288610958344200),(25,139103322161207),(26,108312969494662),(27,59243416400319521383055493),(29,10330825215568286760980),(30,1139537709519003701),(31,1148524019664003225),(32,6308062146667096170439970172117014),(33,4421954044549729949240681767837716),(34,38386973832963681350492182),(35,104465886683271),(36,8560127016500154392628),(37,972865490979594390),(38,5313130720922220150809),(39,16118796218250352228098923634612183062),(40,1265568125978828822),(42,435607954403384291147500871786886267551748),(44,5699666614769359649473808560234516),(47,5792966772361092284561),(50,29017651170518961557717020),(56,589386009192413587706524269546141305159686),(57,2089014),(58,1761406),(65,76472417088186326131843094),(66,3468379716619109343251),(67,1765453937969848326),(69,569516798979551614348139339798),(72,85772108046369),(73,8301967182757513920662),(75,1044961021927202980),(76,38386604889075007904718872),(79,37783433282875301598502932),(82,16979959860),(88,762601591975086493424551100422),(90,124826276807624029391470596),(92,37783433323425292444385340),(99,1000352270494192412866270928913),(108,31435871731111196889497625),(111,38386973832974677137874972),(115,84122639949876),(117,86321663205428),(119,117107988783156),(121,86321931657268),(124,117108257235078),(125,117108257234996),(126,86321663090740),(128,117108525670452),(129,117107988668468),(130,1139531663682019428),(131,871612556682206555180565241881),(140,9663881225),(141,8117526765266241986693),(143,47152793000970744503091265),(149,7969952807179208827016),(152,119996218021148796307783684),(153,4685909891720541683777),(165,12953264180),(166,123709353599129),(170,129661980063560699528552469),(174,4649875530032168004787088173138456552413478928),(177,1062190940680545106213036302356),(183,126035128835760413234176053),(185,4095636594410358423596),(186,1139500876215558196),(187,11806335077677747380245),(188,9445872507300859191472),(189,15237573608719084118071),(190,15237582622516415488022),(191,125909182554305),(195,923344037019328521),(198,9408852909568586104989),(199,4685909891720541372436),(202,8191178622027387027601),(203,5111711971772292256281481385705525),(204,9335065933273747882199),(206,66497967581805463070761108),(213,9408839372927153684625),(226,11601795565991912381660137296383949365674783219732),(236,15101075508),(237,1153045214430617745),(240,8302007697010741805108),(243,8301827550826086908040),(248,1139529467276009619),(250,63140865403071556289114258217078456357),(251,11611185204),(254,11074052148),(255,15369281588),(256,1044961018772521093),(257,549486988999696413),(258,127558718169140),(259,1044961021926613044),(260,1261043631469543441),(265,17282053276058650089243089997308100633),(276,38386973855493776128262164),(283,10268893238),(287,37782510923167361879416857),(296,140754602811564),(299,32945590051500394952376348),(302,12819341489),(303,130307698565256),(305,720660063086321685),(306,7674683292164526555269),(308,138554371768461),(312,4612100396326712680468),(314,37780887443024900887068680),(317,1216014784571498502),(318,1720444885033271343),(319,15369535652),(320,139103322153113),(321,4612235510914549817373),(324,91819019935876),(325,67103500263154165560295572),(326,9372022455321329352886),(327,8191223667918795579534),(328,309514329740872973494287368224),(334,788217905451991176),(337,37783433305404295186980889),(338,37480131907821365579317276),(339,140204712665241),(340,936843840786145416),(342,140204712829133),(343,25388807397082652425232390),(350,544757997898592520881387601945),(353,123708011634845),(354,19042574141505591390339090),(355,125908376657972),(356,1892478),(357,4021840619162602684460),(358,19647332235236435579535368),(359,981871040697999441),(360,11363464595622852853780),(366,1585320400316006429),(367,12617809972),(368,12617678900),(369,11007066164),(370,103365100077108),(371,15385147566805177770004),(375,12986944728738264948768),(376,1908836),(379,15827698275141298602004),(382,71947041444907012199754482219972001814),(383,1148557008100360349),(384,167681563672652),(385,1013427027099984005),(386,1148513573028438068),(389,1139534415682830481),(408,314474552489432276284576555037),(409,936844940499099784),(411,106115557187636),(412,106115557081245),(413,117108257103924),(414,842263300809064500),(415,139100906020916),(417,106115557072948),(418,106115556941876),(419,139101174472756),(423,103915459944500),(425,139100905775156),(426,139100905914525),(427,436900842579329041),(428,1135012671898484789),(429,76169411036720840517574803),(430,9298010295745312423989),(431,26296424243129542303227924),(433,30225543850852327656562692),(441,68916889244796380622594100),(442,41408107677786795868889108),(443,106115691372716),(444,12953575596),(445,3579091736499086163988),(446,1761382),(452,17114325164),(455,3579078225696647258134),(456,1603340847884836949),(458,1044962114592628775),(465,117110606078004),(466,38387896201690914952224790),(471,7121298999746992775321),(472,9445746381770938777753),(474,9445746396615688159389),(477,38387896201692564689485856),(478,115759333264102050753159255),(480,25691887514817985297719318),(481,812186592599971418776158175302),(482,7969682573057946550336),(483,8191286718313780134033),(485,1769943792292634630),(488,436896997912608790),(493,3837386685925652897799),(494,4685936918815461326880),(496,38387896246749454301323311),(497,1807988108997328781321),(498,314466089639638480372145266710),(501,720660063086346386),(502,1022576860456615285018384236606),(505,125908376821812),(510,1842001386330562566),(512,1892406),(513,923325895078518929),(514,127005875372168),(515,224306412503116),(518,633901470742785173434417143961),(521,6896712539471997919559463507009556),(522,4685864854624353656887),(523,114860939934234693262360653),(524,1387177408666705940),(525,999916229090705565),(527,792721505079361671),(528,123709488275613),(529,140204712624301),(530,15385147562957692182545),(531,115464222261430136812830767),(532,1153045214095122592),(533,77380550686333686760472748),(534,1026939476591673476),(535,1153045214564819101),(536,11843381705806361255968),(538,15237582629110666403887),(543,2555893126203498307696430466383880),(545,520010942184180883266804128604303265316908),(547,4095609582160590848076),(548,67103242125832373004279940),(549,572010484829167671),(551,140200685862964),(554,140204712886460),(557,15975173130948329078804),(559,103364361756724),(560,12986944723789791100945),(562,3542180230654153293840),(564,140754468700333),(576,9335065932174102028445),(577,14429266021),(579,14093884498193162969135),(581,18135842811234582790307848),(586,38388006873149807692054560),(588,8449599696438547423365),(592,1540300897656692758),(605,37782474065712411606368285),(607,14648255082228632199177),(608,7859236301295347466385),(609,80274080735366),(610,37783433336941040000999469),(611,1720444885033402462),(612,10268852361),(613,42207532655818064223487422742362464392),(618,1950163646374445088),(626,84122572824711),(632,4685909891720541544477),(633,139103322218702),(635,123709890928846),(636,348491184375758212094174777731960084267016),(637,38387896242242555669504032),(638,1139531116745236676),(640,4612077878327770497053),(641,26297272838396777641328665),(644,33551012250551835888664620),(645,123709890871453),(647,139103053717710),(651,11806479192864682352657),(652,117108995416116),(661,945824578020921707974638534718),(664,140202833862860),(676,9408771827179080302737),(690,7084410007501277397044),(691,140750441922720),(692,38388006751547119590703126),(694,9445746396066469290144),(695,9445746397716004708497),(697,1153052362329948346),(699,9445746394417000456352),(702,16980385985),(703,140750441865376),(704,986407079945412756),(706,16980295892),(710,766324853044648039957065666642413309552218050106686095381),(724,119857304707208),(729,1013396237553074312),(735,1013396237553041541),(736,8043717261627418091656),(744,139103792046253),(745,4612235513112969232461),(760,314474552489432276285918773270),(761,116561924366471),(762,70126220897272134661693519),(765,23386858734978502828048812712041346104683985600565),(770,9799082121),(774,1927607717301207090),(785,15385156547615750807578),(788,1044961019242528904),(789,1540348727217864726),(793,37783433354946641343717405),(795,79171347030041),(796,117107988676660),(802,115465919361883271307444302),(803,140752857989293),(806,6457112610508662448260),(809,1819489987679600669),(810,936843840987472005),(813,1044961021859758132),(819,8560127016499953066036),(820,869298094457880736),(821,7708187255893969360900892949749789),(822,218254266122244),(823,100616522317956),(824,213858904293420),(825,222652312633348),(827,13023815693936053395461),(828,15385147558008749203476),(829,9445881507354093748381),(831,3547445),(832,4685968444562810036279),(836,3481873),(837,3547409),(838,216057927548972),(839,25388475337673277540737030),(840,3252501),(842,93544966168806816718591329401390858127203166912217112),(843,3350805),(844,3186967),(845,140202833838225),(850,3449113),(852,3514649),(853,3547417),(854,1031421082832273460),(857,3318043),(858,3350811),(859,16980123801),(860,2629917),(862,3514653),(864,923325894273106056),(869,9445602257235134111805),(870,3252519),(871,465557787297453160839183550516648438972420),(872,3350823),(873,213861052039244),(875,217707194990636),(876,220458121805900),(877,222105241501740),(878,224854020571180),(879,222657145061452),(884,1396146124343336982),(887,37781330218940160975093792),(891,15237582613718174720038),(893,3137847),(896,3547447),(897,1071986469055889584),(903,1711436584052023325),(910,3547457),(911,3252549),(917,3481929),(920,1022608598670229526448183894038),(921,1878068121400131634),(922,217709342736460),(923,13134550210371207331845),(924,100615582834820),(926,38388006882169101574660118),(927,117110270566547),(934,15369142324),(938,4538385488073689104469),(940,96725429056282854917668884),(941,14648255077280829849604),(946,84122438541444),(948,12819292332),(951,31435650401713008196976648),(953,4612122911576070422557),(956,140754602934447),(958,12544240884268098887705),(960,126034501659974905484714052),(962,3481957),(965,3383655),(968,423386195876323335),(976,886403153092134329877170602060),(977,1139532766214004893),(978,3579051200253008257049),(982,1860053722890649650),(983,27808430103891370167140360),(984,31435650392705808942235656),(985,15101321420),(987,15384967400829514850324),(988,1787959290313760772),(989,31133049881308641494245398),(992,1720444883154198590),(996,104466222637213),(997,8117526762517664342163),(1007,11438305440071300866067),(1010,1540331684183597138),(1012,9445746396616359248029),(1024,1499262),(1030,1540287703718486098),(1033,2892057),(1036,1720444885033271358),(1038,1878069770868924493),(1040,3416421),(1042,28412966809682178847457288),(1043,108313439240333),(1044,11363577188362450542617),(1045,3383639),(1047,3383607),(1051,3416445),(1052,37782916796576829731733536),(1053,1589839396126687324),(1054,37783433354953239219109920),(1055,37783433323428041827393568),(1058,131401304367238),(1059,1540282755446136851),(1060,1270064574820999191),(1061,2576175537620538743601358491303982),(1062,9335043388883103547537),(1063,13023973324872827199510),(1064,12655038443398636167190),(1067,119696643221686665118744605),(1068,3383679),(1071,11363568183911840456729),(1074,140202833731774),(1075,2892061),(1077,139102516387892),(1078,10805313600),(1081,720662262310944916),(1082,37783433354935644885319712),(1085,3137889),(1089,1445708813008764960),(1090,240188780329896536974230421536),(1091,1261037034668236817),(1093,1927609368179474524),(1094,1400652473018236964),(1095,999920074092650643),(1096,15385052987366524493860),(1097,3416405),(1098,232759023736076107084845989908),(1101,29319919527919614859722784),(1102,3514721),(1103,29319919527907518755242016),(1104,37781330218939061262123040),(1106,17114456257),(1108,1720444885033402430),(1110,14093884498192558989367),(1111,26296350433634148407255060),(1112,38386973832963681350451225),(1118,3320765255823988736044),(1119,117110606028852),(1120,1148557008100360244),(1121,1013428127953821748),(1123,9408839379524223475862),(1125,8412634140247971733645),(1126,31435023095294520595759112),(1127,25388807397082652290990086),(1128,3416373),(1129,1787976884513071108),(1132,2793781),(1133,1153045214564941969),(1134,19647295278696244109811718),(1137,7139717694814981225198842299121696),(1138,139102919516317),(1139,3514709),(1142,118208037281844),(1143,38385793119740276307787798),(1146,1148541614534819993),(1147,122414069556793613960232966),(1152,38387195238940657437827097),(1154,1720444882952609847),(1155,1139527816867717172),(1156,37783433354930146722947097),(1158,12617556020),(1160,14020097521897922011165),(1162,11437553318590417354790),(1163,1855518784765788192),(1165,38388006895683750760792096),(1166,8302034753246813757597),(1169,4095636601008770613294),(1170,114859759342613973703311405),(1172,31435650392705809076453384),(1175,3320765255821304053764),(1176,123709689569484),(1177,139100905914420),(1178,38388006895683748747452445),(1179,37783433305411993916276796),(1180,37783433305410893599178784),(1181,1387141674270367780),(1184,15385134050510213914643),(1185,11806488200064608370720),(1187,38387896215219308503482400),(1189,38388006895683748143300637),(1190,3514711),(1191,2810167),(1192,103364630306868),(1193,11437553318590417379366),(1195,1711437685778513980),(1196,37783433305411991298613273),(1197,1589806406750928928),(1198,29319919527907518889558048),(1199,1499238),(1201,38387232159456451411697686),(1202,4612235510912603635741),(1203,37782510824075525559132180),(1204,37783433305411993916112928),(1206,29319919527919614054105110),(1207,28412966863738020437475350),(1208,28412966809694825110355993),(1212,1531279404817883218),(1213,140202431127709),(1214,1261025489527685125),(1217,314474552415622775944287592494),(1219,4685909893919564873760),(1221,17249050688),(1222,15090697706923012390937),(1223,15385147558008749203492),(1224,15053106167432971141196),(1225,106115557081140),(1226,103915527053364),(1228,122060489269405),(1231,4612122917624860950560),(1233,11611045940),(1235,15237582613718174720022),(1239,32946770778245046251143196),(1240,12987070831177568067609),(1241,1787975784867209222),(1247,1720444884026351671),(1248,37781330218940160975044630),(1250,15237402456538739040278),(1251,38388006873149807557795872),(1252,10330415389651463372805),(1253,8301741982433502363700),(1254,62870636653085369849487502),(1255,15790975927630359339028),(1258,1261038133911388167),(1259,8080633274370245238932),(1261,1585320401457348685),(1263,1585320400853245984),(1264,9298023809291899797556),(1267,51509349614293674749765282574907785220),(1269,8322211925),(1271,767606847874518221259964350482),(1272,309513120667416354780671737885),(1273,1585335794821341216),(1274,227806659411078104409348145160),(1275,106115154362503),(1277,38388006841633956350369812),(1278,14905261980171404451857),(1279,32644834507279762436161544),(1280,38387490413869084560539692),(1281,15237479035876493942822),(1282,79169199546393),(1289,972865490711134341),(1290,38388006751547119590703133),(1294,38388006895682650913603616),(1295,968391031027605556),(1296,1535796200598241372),(1297,1153027618216861757),(1299,38388006895683748143276049),(1300,309517653216830649460676886550),(1301,7674714826158011121799),(1303,2924897),(1305,628945781760990156851004973196),(1306,1585320401322909713),(1308,1612345298226176038),(1309,51509653793491581023410502959863316484),(1311,12544348966810663952413),(1315,1396149973036507155),(1316,1761334),(1317,12987079838376621506589),(1318,12987079838376621940768),(1320,17181450397),(1321,37478951172067865758367772),(1322,38388006895679900456771609),(1323,990910679572783156),(1324,14967038156),(1325,1823973793681547270),(1326,14094708658021262041135),(1327,218254735982601),(1329,3137817),(1330,14429642884),(1331,1720444884831576111),(1334,59153161088741666315623557156305403953),(1335,1639378441399271473),(1336,10367633169960086642720),(1337,314473646274561299195126587417),(1338,1148524020469465245),(1340,2089062),(1341,959370085729984564),(1343,1261061223655587857),(1345,119696643221686663910785053),(1347,881516070503235683983752314957),(1348,38388006895679900658098201),(1351,11806488233050628382752),(1352,25389360799404313821626372),(1353,12101532540045589946385),(1354,4611978784842451255318),(1355,14093884496543492988990),(1357,140754468438189),(1358,1148557006153965620),(1360,4021840617514677665836),(1362,140204712501300),(1363,85770296107069),(1364,1531292598890307652),(1367,4612140935321771155488),(1368,693273625967052098186632232985),(1370,96725429056282854917644313),(1371,12987070831176628543513),(1372,1585320401457242144),(1373,1824027674583752780),(1375,38386973864499874327928857),(1376,1585320401457127441),(1378,12987070831177568362525),(1379,1148524020469547165),(1382,959372834509135924),(1383,38386900045993434027507756),(1387,38387896273767753061204000),(1388,314474552710833743065242067006),(1390,117109666586676),(1392,314466089934835922396606816260),(1393,13134644787616005505101),(1396,51509674068472335329081600336944316420),(1397,16624574865259053319356424),(1398,7674638256168252850309),(1399,1585320401457225760),(1402,84628017399257081986621460),(1403,1585320401456799761),(1404,139104060448988),(1406,11363757335096324431892),(1408,29319919527919614859411478),(1409,1540282755446136839),(1410,1072086602608110823239584227366),(1411,14610114072242869862417),(1412,4612122914324849532953),(1414,309514329740872988338164072470),(1415,140200685994137),(1419,1842020078028251140),(1423,38388006954214600514904086),(1424,3800484189481279455252),(1425,114859316620756203868667949),(1429,4612122917624860639254),(1432,11437445230550092996630),(1433,1387141674270367764),(1436,3579051193653321211926),(1437,959351393092788276),(1439,10330613566177009647636),(1440,12544222866020157857817),(1441,7969961801733610037300),(1442,15369470004),(1443,4612122919273859915805),(1444,9445881505701805949078),(1446,47834460495901),(1447,38385793097221177249865748),(1450,31435650392699209456427016),(1455,1153061708313141438),(1456,140754602811582),(1462,2576106205723566224386490624090137),(1463,19647332235249081641074710),(1467,9445881507353825247377),(1468,139103792046244),(1473,115457101809195093984813111),(1476,869298093988085920),(1479,11806479192865823236121),(1483,1148541614803345562),(1484,11437553318590417354774),(1486,93696436884977388666396697),(1487,38387453493361538668937248),(1489,7563957791726800871560),(1493,8302007697010741919892),(1498,1013428675696337044),(1499,972885831676248197),(1502,11806479192865823432736),(1509,15503581320),(1510,1837528577726980174),(1511,38386715538020300621275180),(1512,38388006945224996063715360),(1513,38388006954232195318456352),(1517,86321931657350),(1518,1153060607593275566),(1527,13134550210374361849892),(1528,3763342978061292322820),(1529,12282355862),(1530,4686022490505305563183),(1533,9445746381771072995481),(1537,631425590922509368908993396908),(1543,102814404739219),(1550,1837521980522930254),(1555,1540287703248683030),(1559,17114587340),(1560,10268893316),(1576,762601289559132622183368638470),(1577,1783478785128718412),(1579,100615448576132),(1580,11437373172956055117849),(1581,129757876101284),(1584,1878056576125411410),(1595,77379554490085665703985309),(1598,1315079681447600149),(1602,15237582618667923464254),(1603,37782252628212986168188974),(1606,38387453493357689371549721),(1609,12987079838376689066064),(1611,38388006882169101775986713),(1613,1531279404348096532),(1619,14093884496543895789647),(1620,15385039467769401614361),(1622,1531292599561445461),(1623,14020088513050138288205),(1628,3763397025106856566790),(1630,1819524072808636460),(1639,115465033918169381509677135),(1641,1531279404482338836),(1643,14020088513049668362285),(1644,14093884496544365289527),(1661,12752183431),(1667,1540278906819895303),(1669,88520954478620),(1676,1523889),(1683,12282159236),(1689,855787294971756698),(1695,1842018978516606982),(1699,46246947236024010383204373),(1704,67102135280663800793243798),(1714,85772108210197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133c23981db0bf5 0x27c2dc811906c2 0xcb4484827506be 0x202c30d87e7019a) (w 0xad415d86631012 0x25600187fb0fba 0x23444e286cb1665 0x27e0a186a30d42)) (q (w 0x2ce20484670769 0x16bc38084c515d1 0x20143ab836d0aea 0x146c0bf862b074a) (w 0xaec331891d076a 0x344001861b17ea 0x106a05bc7dd0182 0x27c05b846d0f66))) (q (q (w 0x1f7415a83d30232 0x141c05980030ff6 0x61c04f40c58cc6 0x31423983b5016e) (w 0x1f7415a80950a0e 0xc3fd880707a6 0x256331880b1012 0x46401d805104e9)) (q (w 0x14606680030ff6 0x1f7402882b90019 0x3416187e6801b 0x1ffc43680950fda) (w 0x20c40487f10116 0xc3fd880707a6 0x1ecc2b7400d9016 0x1a6a045c119030e)))) (q (q (q (w 0x22bc0da87ff09ee 0x1fec066832d00a2 0x18da028c7dd0006 0x2f43ff88250982) (w 0x1de404f8b5f0a36 0x103c19c81870bd2 0x1f9c0e5897b14ea 0xf4c3ee82b500a2)) (q (w 0x229432c80030ff6 0x20240068073070a 0x1fec40383d30106 0x2bda006c0030fe2) (w 0x102028ca7f1026 0x32e4179896f08f6 0x1dac20b89d51646 0x1cc43de86a10dda))) (q (q (w 0x186c15d85930b6a 0x29541b6836f0a46 0x82c2da85f48083 0x1f444b88645098e) (w 0x1ea44a6803907aa 0x1b5c36e875b0cda 0x2d43de86ed1646 0xdb402080d10182)) (q (w 0x186c2918a5506de 0x1fb416482bb0b26 0x1fec01e88090fba 0x27dc26140418006) (w 0x1f6415c821f080a 0x25643f3873f00a2 0x1f74405861b0a46 0xc3fd803d1012))))) (q (q (q (q (w 0x184c3f8800d0082 0x17fa020c00d0082 0x242408c85b908e6 0x1ce3ee82bb04ea) (w 0x10d420c8b231971 0x1a8c35088d1106e 0x27c575814307aa 0x1cc3f385070116)) (q (w 0xaec00186630ff6 0xad430d87dd0fda 0xf440485930b6a 0x1f9a039c0030ff6) (w 0x198c3ee80cd14a2 0x183c039880a8107 0x21b4331857f0106 0x1fc400680410ffe))) (q (q (w 0x20a43318a22801b 0x1bcc3ff886d18b2 0x1fb417b823f0dfe 0x27ac3ee80d50fe2) (w 0x2002020c0030ff6 0x1f7406a84df0452 0x1ce00187fb13d6 0x1ffc43686630acd)) (q (w 0x1041bf80730107 0x363f8800d0fea 0x1e15a898b000d 0x1060e58339074d) (w 0x139c0da8a1d1001 0x202402087e7065a 0xad417c8217000e 0x44c3f6837f0212)))) (q (q (q (w 0x1fec3f887dd001a 0x1fb41bf80830006 0x1fec3ee800d0226 0x2032003c7f10006) (w 0x1a84468882b10be 0x32f4642400d8d46 0x215c3bb876b08b6 0x340a388f714be)) (q (w 0x44406681c10a46 0x1fb440087bb021a 0x1f7400387bb0226 0x2fca006c0030ff6) (w 0x15e424c81051a4e 0x13f2039c5850a26 0x17040558ba31196 0x84c0e484570c0a))) (q (q (w 0x20142d78575009a 0x7c43fd83d300e6 0x1f22026c7ed0b0a 0xa7c68c8355070e) (w 0x240429187ed009a 0xbfa026c1c10ff6 0x202c039c2ad185e 0x20242c28513009a)) (q (w 0x16c02c89c8809b 0x101c0278b1707fa 0x287427d879109c6 0xc840e0861b0a46) (w 0x44c2c689c0809f 0x25ec19082bb0086 0xf4c4cf804f1016 0x1fd400187fb0382)))))) (q (q (q (q (q (w 0x1f9c3ee80071612 0x462021c807001a 0x16a202cc0530b52 0x20043f640838c0a) (w 0x1344cf804f0086 0x70425a800d0fce 0xf4c3ee80070ffe 0x3600187fb100e)) (q (w 0x20243ee8a890801 0x1c00187fb007a 0x363ff800d0592 0x1acc339815f0039) (w 0x202c65e852706ca 0x234438d8613156a 0x43435186a90fda 0x221c16681130222))) (q (q (w 0x201c18f80cd0f76 0x6f408c87fb007a 0x141428d830b0fb2 0x1f7400680030b0a) (w 0x10bc3f4401d800e 0x141400e87e70f46 0x3432e80030b0a 0x127a00ec8090a36)) (q (w 0x1a84468882b10be 0x5e43d940438d46 0xadc18583330bda 0x14c0eb847303b6) (w 0x10c44381470fb2 0x1eec08987ed0c26 0x1c3f38091019a 0x19742c285050fba)))) (q (q (q (w 0xf440383d3001a 0x7400187fb1012 0x1ecc3d1840e803b 0xf42e58af8807b) (w 0x1614282801d0166 0xc404800d0cba 0x109c55a89f0803b 0xc84293852912ae)) (q (w 0x1c6c3508859106e 0x234406684190d52 0x22bc3f688010d46 0x2443fd87e7019a) (w 0x7419087dd0006 0x1af40c2403d800e 0x14a439a84ef139e 0x1bc40083210a4e))) (q (q (w 0x11cc15b8a5f0156 0x1f64086805303ae 0xf44438141028e 0x33445787ed001a) (w 0xc04887fb0fce 0x1c00e83210fba 0x141c4bd818c807b 0x15a43fa880b0087)) (q (w 0x1fb415d81130782 0x343ee80030ff6 0x136003801d0642 0xe845e6824f0db9) (w 0x22e1c58092809f 0x32f424a8bcd10e9 0x103c0458d510492 0x19cc20384111332))))) (q (q (q (q (w 0x4240888b170fea 0x5144e480d50182 0x73419087dd028e 0x186c28d804d001a) (w 0x14a4293801d000e 0x13a045c0030ff6 0x255c3178a8f084e 0x1aa441b88590e36)) (q (w 0x14a404586a30d42 0xc8400187fb0c36 0x3542027c007003a 0x22e15483331a4e) (w 0x14c08c85bf08e6 0x134309880b009e 0xf40e6851b0fba 0x2c8c0ae404f801a))) (q (q (w 0x9cc46888370182 0x23bc58f86f906be 0xaec0898b9d06d2 0x20a049c61b0642) (w 0x3543fa873f1332 0x109c36e40958fba 0x1c6c20c8bcd04aa 0x234433c82e710b2)) (q (w 0x122c35186a10d52 0x15aa04fc3210286 0x23c224850b0966 0x2ce0ca89cd0caa) (w 0x1fb404a809f0212 0x1fec29385290126 0x5c428d801d0006 0x34239803d039a)))) (q (q (q (w 0x13c0de87d9056e 0x12ca04fc0070fba 0x195c5bb80b798ee 0x22a062c473039a) (w 0x24c02987ed0b7e 0x3144058527013e 0x13c0de87d908e6 0x1f7400187fb039a)) (q (w 0x146c00e800d000e 0x15c201ec03d02e2 0x26bc317404f816e 0x132045c61b12ae) (w 0x13630980c5140a 0x2344415885f0fc9 0x51c3f686a30d42 0x1f9c04880cd115e))) (q (q (w 0xc843ee80030ff6 0x24e01e8007003a 0x1c6c3ac80b10595 0x1aa4468867905ce) (w 0x27e19081470d46 0x274050844104f5 0x1c6442c8689098e 0x1b6c06382970e26)) (q (w 0x186c1dd836506d6 0x25426087b2813b 0x65c037809d0fb2 0x1a1c28386db0492) (w 0x3041e587f50ce6 0x27c05e80d501a2 0x1e441dd836b06ca 0x73419086270726))))))) (q (q (q (q (q (q (w 0x1fb430d800d0126 0x1f7400e803d192e 0x25600187fb000e 0x4bc69386050b7d) (w 0x27e0e680b2813b 0x32a416d825503e9 0x234441b82e70f6e 0x248c26340a18642)) (q (w 0x1f34213880d199e 0x282058c7150e9e 0x11d426b80b1017a 0x1cfc0c887f50032) (w 0x2e8c0538605033e 0x1ecc285841100fe 0xadc04e809f0a7a 0x2540de87d908e6))) (q (q (w 0x1fec30d8c970fda 0x7419087dd0006 0x24c0e6803d000e 0x14fc0264019801a) (w 0x1f7400180191016 0x66049800d000e 0x16e440285d50e05 0x1f4c3178cd7098e)) (q (w 0x19cc65e845b0f8e 0x24406680850776 0x15c01e83210fce 0xadc006847300b6) (w 0x1fec3ee80190232 0x74003861b0006 0x2742998194809b 0x1fb402685a90552)))) (q (q (q (w 0x7400187fb192e 0x11cc029803d000e 0x343ee80190232 0x152427b84b2809b) (w 0x75c34d8b77071a 0x22bc44a87ed0212 0x1fec3f38091019a 0x1c00e83210006)) (q (w 0x6408c8473007a 0x13440586570fba 0x14c40274007801a 0x195c00381e31746) (w 0x11cc15b804d1016 0x3400c80530232 0x1ca003c7dd0006 0x1adc003400d8a26))) (q (q (w 0x7640480198fe2 0x248a01ec11b1861 0x128413e844513b6 0x5f444e862b094a) (w 0x1ef43e2882b10b2 0x202c29184e71222 0x2502026c0030ff6 0xb6407083c30b2a)) (q (w 0x16f412a86970e3e 0x329c5e784070e6a 0x1f443178819098e 0x253433f88370e56) (w 0x18ac3ab874f0ea6 0x148c003813907a6 0xaec30d80030ff6 0x8e419c802c809f))))) (q (q (q (q (w 0x13c40385b51796 0x138c01e87d908c6 0x11fc40584cf09a6 0x49c3f68c310022) (w 0x1343f380f5029e 0x1c0e882b5161e 0x20ac31580b4805b 0x4401686310f7a)) (q (w 0x148c0e8814f1862 0x202c30d80030ff6 0x2c3c02687e701ea 0x209a016c007056a) (w 0x1f2c24b81910692 0x133c49b403d82c2 0x1ac3ec8463007a 0x74407a802d0992))) (q (q (w 0x186c00187fb0a46 0x2c3c02687e71016 0x12a016c007056a 0x1fd4258844b046e) (w 0x202c02687e7005a 0xc3fd81d1161e 0xb615a854d000e 0x17da01fc2b5007d)) (q (w 0xad42f08c0304be 0xb43f8404b8cb2 0x17c4405402d803a 0xa9c404404d89be) (w 0x15e07c814e809f 0x53c264806b0079 0x139c3fa87e701ea 0x1c0e884cf09be)))) (q (q (q (w 0xb5413187d8807b 0x19fc44e855308c6 0x186c31887c70f8a 0xad4587880b0a46) (w 0x74400187fb0576 0x424003801d007a 0x15a02dc7f1005a 0x1fd43ec805780d6)) (q (w 0x1f9c29184f1144e 0xad458780411016 0xdfc17c821d042e 0x1fc40e8805b0fda) (w 0x1fec003802d0212 0x213200ec01d0006 0x67401e402d8996 0x275c1678c93099e))) (q (q (w 0x1fd419687e701ea 0xd8440c87d1113a 0xad400381d1074e 0x148c00e830f0fe2) (w 0x202c22580191012 0xdda00cc0030ff6 0x20244c583a91536 0xeba01ec7f1056a)) (q (w 0xf419687e706fe 0x1c00c87ed056a 0x6600e830f0fe2 0x643f8804f000d) (w 0xe143e48ac6807b 0xcb401f87e68083 0x1fc40038019007a 0x220c0144019803a)))))) (q (q (q (q (q (w 0x1884497401d8376 0xeec218845d01ae 0xc7c014801d169e 0x4541b485230376) (w 0x2b0200ec045022e 0xfe2014c1c312b6 0x1bb439282d10d1e 0xf61b483d3190a)) (q (w 0xfe15d888d12a5 0x16c41fb80710e5d 0xfc10a86d10f32 0xf440385ab079e) (w 0x15e42db823303da 0x115c24b83b3079a 0xccc146828500ee 0xb4122826d053a))) (q (q (w 0xadc426840300d6 0x148c09c80290fb2 0x27ac1b482bb05d2 0x11408b81150212) (w 0x20242c280f50a26 0x153400e87e7038e 0x641c980030ff6 0x32e2014c0071016)) (q (w 0x32141cf8953052a 0x1ddc3b5871d0e02 0x16a43ec81c31582 0xc443e589d70992) (w 0x148c014830f063a 0x144c022811706d2 0x71c404858501ea 0xc3fd801d0fce)))) (q (q (q (w 0x76003880b0032 0x2bf41698117055d 0x1f4c06f867f008a 0x741908b83126a) (w 0x1c09c82bb06d2 0x1fec40585230032 0x22407c401d8006 0x1ac054814f0053)) (q (w 0xa4c3ec8457039e 0x1dac1ce8ac10ab6 0x202c2918c850e26 0xd40748c0e805b) (w 0x17445bc8589048e 0x28e42d688050b8a 0x874105878b1406 0xd609382f9042e))) (q (q (w 0x2b043ec81cf00ad 0xbe410e80350ed6 0x185c403802d06c2 0x252c3fa8809024e) (w 0x640dd831f09e2 0xc3fd880b0a46 0xb6003801d0fda 0x49c0e3873f07d5)) (q (w 0xf4c09987f501ea 0xc3fd880b0032 0x1f9c003801d0fda 0x743f6895f005a) (w 0x103c18484cc803b 0x2f742348b61048e 0x19443bc82ad08aa 0x2d8426a8776805b))))) (q (q (q (q (w 0xb4267850f146a 0xc7c0dd801d0ca2 0xd8a01ac51b0032 0x263c2128bbd01ae) (w 0x187c45e871d0cf2 0xa5c14a87770eda 0x139c3b98a351272 0xc7c0dd80351012)) (q (w 0x148428e80190fda 0xd623180030ff6 0x11ac04780230845 0xab4016850f04a2) (w 0x5c400e82b70ca2 0xd43ec81cf0a36 0xc3fd8b4d0fea 0x1ec3604023800e))) (q (q (w 0x9ac2dc8838807b 0x195403c81f908ae 0x2340b68246807f 0xf1c0d681a9081e) (w 0x219c0c14045839e 0x28c22b806f0aba 0x13e0ad819b15da 0x11402781ab1a65)) (q (w 0x73c01e803f0712 0xadc40484e700d6 0x60c35c839a807b 0x69c037836102b6) (w 0xfe044841f035a 0x91c20780810d81 0x6a4046816902d6 0x1ac0e783c7035a)))) (q (q (q (w 0x314c5718c50808b 0x19b446888210b5a 0x1c5406b820b0466 0x92430081ed022e) (w 0x2dbc1cd89670dde 0xd841c489651142 0xfc00780ad008a 0x139c15b803d1862)) (q (w 0x1ac011880906b2 0x146c01a87d9039e 0x5c400e8393000e 0x1fd415d831f0376) (w 0x1fec00c87ed169a 0xd845b040238006 0xb4267850f12ba 0xb632882ad185e))) (q (q (w 0x92c33f8b0518a1 0x1ddc08a811705da 0x2c344ae889f0522 0xb440484e7158a) (w 0xc7c0dd801d0046 0x1fb45a687f50576 0x184c00187fb0032 0x2d1c44d4023803a)) (q (w 0x1612016c1bb09ce 0x27f41d0400d801a 0x1f7a01ac321177a 0x234c070847d184e) (w 0x234457e893b003e 0x1c4c38a882f1056 0x1b7c34886cd006a 0x148428e832118a6)))))))) (q (q (q (q (q (q (q (w 0xc842718694803f 0xf603585a8806b 0x24ec4238b03119d 0x1dac33f882b15fa) (w 0x1f6400f855b0eee 0x25ec1678035007a 0x74003813908fe 0x1fec19080230fce)) (q (w 0xbc200fc0190006 0x1600c800502de 0x27cc4d98c5305dd 0x143a7876d1a0e) (w 0x1fd423a84df04e2 0x6400187fb003e 0x1f9c00e800d1012 0x363f680030046))) (q (q (w 0x54c68381090d9d 0x2f406486f90e9e 0x137c13880dd000a 0x1fd4258847513d6) (w 0x74003803d12f6 0x8c3f3854d0ff6 0x6bc3f682bb0006 0x6400681c30fb2)) (q (w 0x14309801c800b 0xf1407c8152800b 0xc0c25781e91862 0x4a006c7f10ffe) (w 0x15ec402817f0b6e 0x1d0433f87ad05b2 0x36c3198a3f0e96 0x186c00687f508ea)))) (q (q (q (w 0xaec00187fb1016 0x1f9c18788090fda 0xc1c1ae826104ce 0xad41d8857d17f6) (w 0x143ff80070cc6 0x1c15a8b0f0fe2 0x1fc43318a510fe2 0x30c2006c0050ffe)) (q (w 0xa40a9401380d2 0x12bc15b806b03ce 0x15b4498401983a6 0x12bc32b88f50aee) (w 0x13dc2b5401d83a6 0x79c00c81a3011e 0x1f6423982b700d6 0x744058a15036e))) (q (q (w 0x1fb40e982811012 0x143ff84af001a 0x5343ff4019800e 0x643f38007000a) (w 0x8942f985908033 0x16dc31481fb0b92 0x2bf446c8cd2803b 0x594145401f93d6)) (q (w 0x1eb2011c53f031a 0x15cc3a085b90eaa 0x142c2b089790bce 0x7c05e8023099e) (w 0x7440285750b5e 0x342c23a88c7048e 0x10bc3bc860f100e 0x26440586570a7e))))) (q (q (q (q (w 0x143ff80070272 0xaec00685010fce 0x643fa89eb0fda 0x80200ec0030ff6) (w 0x9411288050b6e 0x740848c31024a 0x14fc3bc860f100e 0x4e404c880b0cae)) (q (w 0x1fec00287ff000e 0x1fd43f6800d0006 0xee4018401d8032 0x17f440285b90b5a) (w 0x91c42286470ae6 0x231c0d385611a32 0x1ac0a48161111e 0x7402984c900c6))) (q (q (w 0xaec28087e71a16 0xf4c32b853f0ef2 0x264405860f100e 0x344f580070272) (w 0x1ffc00c87f50fda 0x7600187fb000a 0x7433d840d0a15 0x202c3f386570a7e)) (q (w 0x16144f580990a02 0x4e43fd80190fea 0xc00287ff000e 0x363f6800d0576) (w 0x74c5da80090255 0x3400287ff095e 0x2c844024009800e 0xaac11781ed03f6)))) (q (q (q (w 0x2f6c10e82f90ed2 0x342c6a387e7029e 0x11d4002861b0406 0x201c00487f513d6) (w 0x1fec003800d0c2e 0x49c00688010006 0x2ea002c007001a 0x80c3f3816117b6)) (q (w 0x243fa89eb0c36 0x14264812100c6 0xc3fd8007001a 0x24a2001c00d1002) (w 0x92002c4e308ba 0x149427d40078212 0x1f451985f68013 0x3612082b10b92))) (q (q (w 0x2fc200cc1b502c5 0x6fc0a3401d94ba 0x2394240401f80ba 0x5633180148047) (w 0xa625485050331 0x292c55d8ab90dbd 0x2642018c1bb05ba 0x14fc021403589c6)) (q (w 0xfe04784f2807b 0x1ab2021c00307e5 0xc14f821900c2 0xa7c333800e808b) (w 0xb1c499833f01de 0x7fc5a2874d0b6e 0x1932027c8090006 0x8c4017823903d6)))))) (q (q (q (q (q (w 0xad43318429040e 0x10c0ff86150b6e 0xc0ec40578006 0x10e02187dc80b7) (w 0x3c1e48067006d 0x7240068247008a 0x7fc08088ed067a 0x2b32006c0030b6e)) (q (w 0x121c36d40378006 0x216436f8a8f124a 0x1c94271871d106e 0x1ec428f872f0e4e) (w 0x2a44010876f1526 0x1f6408c8463003e 0x190c23f810f001a 0x186c0e0800906d2))) (q (q (w 0x10c0278615100e 0x462022c0030fce 0x1140a2806f801a 0x10c0e086430c2a) (w 0x249447140458fce 0x1ddc24387c1151e 0x1aac41b88590e36 0x11435186a10d52)) (q (w 0x186c0e0800906d2 0x10c0278615100e 0xe6c4f98c86808b 0x1a3404340718f82) (w 0x2a3c28b801b052a 0x6e38e868b1286 0x1f4c1fc859719b1 0x2a44010801b0e5e)))) (q (q (q (w 0x1f6408c8463003e 0x190c23f810f001a 0x201c30d81c10012 0x1f9c021804f0c2a) (w 0x10a006c003008a 0x6e321861500de 0x10c0e0800d0289 0x1c2006c7e70036)) (q (w 0x216438d8777090e 0x2435086a90d56 0x259400640098c36 0x7041b486650012) (w 0x201c02186270726 0x13c30d86430c2a 0xa3c03640098ffe 0x1241438a6514b2))) (q (q (w 0x81c11c82450702 0x1fc415a802f0462 0x10c09c82e90012 0x18540ff85b7012e) (w 0xadc35640098006 0x3600180530232 0x18d2004c00900e9 0x13c2c585b90976)) (q (w 0x175c38a88370a9a 0xda4539839b0776 0x2440ff85b70c36 0x1fc419380430272) (w 0x1f9c02782e900ae 0x185440380091186 0x1fec03a80030ff6 0x295c2678a708013))))) (q (q (q (q (w 0x1ddc1b389f3117a 0x51435086ab138a 0x1f9c080858100b2 0x2a5409c849b096a) (w 0x44c0e083d11656 0x22f200dc0030ffe 0x340a2800514e2 0x2a5406c820b041e)) (q (w 0x44c0e083d11656 0x93c31a400587a6 0x1db438e883700aa 0x2fc55b87730eee) (w 0x5144be8b3f07ea 0x139c08981c1152a 0x27cc550401f864e 0x29c441b87770c6a))) (q (q (w 0x1400f86a30d56 0xf4c00d84e7064e 0x202c2bc860f100e 0x13c1e88b2b1512) (w 0x10c00481130382 0xc28c40058ffe 0x8e41448230803f 0x7c2db82b5040e)) (q (w 0x863f8800303fe 0x275c02c4005800a 0x1a841cd8145061e 0xda44e281cd0e26) (w 0xbe00181010226 0xbe017803d1015 0x91a022c9c5122d 0x103c5cb816d040a)))) (q (q (q (w 0x14c4432877909ee 0xd841b4880b0cae 0x2a9c02240498006 0x20a017c113005e) (w 0xc0808a7b13ae 0x154187808a80ab 0x202c39e85290a4e 0x6bc04881b3007a)) (q (w 0x153409c847f005e 0x1a8410487d90f7a 0x13c08983d3138a 0x25c02480430012) (w 0xc00285b703fe 0x1f9c08082e4805f 0x44c514830f064e 0x1941fc40578006))) (q (q (w 0x27143de87250c6a 0x86c00685ab079e 0x1542f7830f132a 0x6cc3ec850711b6) (w 0x15c0d781bd0122 0x1cf428d85290a4e 0x9fc2dc880b0766 0xbc4038c5b0c1e)) (q (w 0x11fc2db80970092 0x44c0ff8139009e 0x142a680430012 0x253c25f40058006) (w 0x25f40a086d713ce 0x1143508325028a 0xf4c0898a95138a 0x1600280208013))))))) (q (q (q (q (q (q (w 0x8c411a825d008d 0xb1c00785b7043a 0x1fb40ff8b45003e 0x7fc32d8003000a) (w 0x246a002c0030b6e 0x148c1b480df0376 0x2ac2006c9eb09be 0x554445401f949a)) (q (w 0x134114836f04ae 0x186c321811314aa 0x18443fd40218006 0xdac162860c805f) (w 0x30c0aa83250b3a 0x2874099891b17a6 0x70430d8523031e 0x7a021c00308ea))) (q (q (w 0x1c6c352889d13be 0xd3a00fc1c10e2e 0xc16f40478006 0x13600182e28093) (w 0xcda027c00305c1 0xc1a140558006 0x196001810080af 0x40a036c00301cd)) (q (w 0xc071406f8006 0x1ce001833480e3 0xd1a03ac00303e5 0xc1a940778006) (w 0x1ee001899480f3 0x287a03fc0031325 0xc4d140818006 0x21e00189e0810b)))) (q (q (q (w 0x23b2047c0031265 0xc55240938006 0x25e0018372812b 0xb12005c0030015) (w 0xc52940998006 0x27e0018a90813b 0x113a050c00315b9 0xc48640a38006)) (q (w 0x2b60018a9c814f 0x2d0a058c0031675 0xc46040b38006 0x2de0018564816b) (w 0x5d205dc00312a1 0xc43540c18006 0x32600189ca818b 0x22fa066c0030745))) (q (q (w 0xc31c40d18006 0x35e001890681ab 0x3ca06dc00301d5 0xc07d40dd8006) (w 0x386001834481bf 0x52a071c00301f9 0xc0fe40e58006 0x9e001802681cf)) (q (w 0x117a074c00303ed 0xc0f040eb8006 0x3be001830481db 0x199a052c0030149) (w 0xc63e40f18006 0xe001833a81e7 0x16fa071c0e3001d 0x21245cc406780ce))))) (q (q (q (q (w 0xb0418a86230d6a 0x202207ac8bd080e 0x1b400740f78b0a 0x1dac209855c80db) (w 0x1f9a07cc6a10e82 0x16a207dcd6513f6 0x22403081a702ca 0x10b2030c1c9026a)) (q (w 0x2042558129176e 0x53a040c00501be 0x3740e380e70eca 0x30609480c10126) (w 0x1fec3fa80810fb9 0x1741db87b08103 0x251c14c8abb08c6 0x19c436d80350dc2))) (q (q (w 0x186c1ee83e10dba 0xe6c547824d06fa 0xda440281c11286 0x1cdc0384035800a) (w 0x9e40a3891501e6 0x3d434986c314be 0x27cc36c86d30e6a 0x1f044548a9719ae)) (q (w 0x20dc352889d148e 0x1c6c41788591042 0xd438987150e2e 0xda440289650382) (w 0x201424180050c36 0x4404f4035800a 0x1aac2088147079a 0x233439782a5021e)))) (q (q (q (w 0x2a4c28f85250f62 0x7243ec82bd08c6 0x35c04b80590766 0x20240b8851311ca) (w 0x43dc4011800a 0xf8c36b88f7028a 0x1aac5238a5d0ca6 0xc4c4a1824d0e02)) (q (w 0x160a000c3690736 0x180437f801901e6 0x194c2e18a6714ba 0xc416e86c70f3e) (w 0x93400087770f12 0xda40e0839b1286 0x155c57086e88003 0xb7406581770ca6))) (q (q (w 0x1c0444e80190062 0x1f9c00087d30fa2 0x250c01a88050022 0xda40e0839b061e) (w 0x120c4024001800a 0x60008031800a 0x4640480790021 0xb7406581311505)) (q (w 0x42038c89d0032 0x291c03887e70906 0x1c5c38d882f0d4a 0xda401a80010e26) (w 0x2040e087ed100a 0x63fd87f5000a 0x4600c80bf00e1 0x63ff80010fe1)))))) (q (q (q (q (q (w 0x6606880a7001d 0x1bc01ac0e70099 0x630c8000809b 0x874037c08f0031) (w 0x2943b482f9042e 0x600087fa80e3 0x3cc4f786990d85 0x2244305847904aa)) (q (w 0x224c242848d0f02 0x207429540798772 0x2d52040c893195a 0x20243ec805309be) (w 0x71c060805f029e 0x20141dc809301ba 0x25e00287dd0252 0x1ddc3b6870100f1))) (q (q (w 0x224015806c80f3 0x1ac05480ab029e 0x115c3ec82b7039e 0x138403c855d146a) (w 0x4a440280970fce 0x17a015c0050fba 0x1f9c3ec809301ba 0x4a401581bb0386)) (q (w 0xae3ee87ed06d2 0x155c3b6860318c1 0xc4015405f928e 0x512015c7ff0002) (w 0x1a842ad839f0136 0xda44d3884f0e26 0x741cf40318382 0x1c7438088590dee)))) (q (q (q (w 0x34c061810f0b5e 0x1443b787770ed6 0xda42318af706ae 0x1f6200ec3b90382) (w 0x16400e80518106 0x14402809311ca 0x26fc1c885dc803b 0x1cc4108859047a)) (q (w 0x29bc12686a30d42 0x1e9c1cf839b131a 0x7c60e87090f3e 0x202400e85251576) (w 0xda440284df09ba 0x7600281710382 0x22f44c68a6314cd 0x186c5578a8f080e))) (q (q (w 0x7c1cd839f049a 0xbf2036c1c106d2 0x2742d787011476 0x28d414a87b10eee) (w 0x14412681c108c6 0x1643d780d30186 0xe6c036880911ca 0x1494049801f073e)) (q (w 0x7044c3801d00be 0xee40b887ed06d2 0x241200ec005100a 0x1ffa00fc55b10f6) (w 0x19dc230401d803a 0xc4c32988bd0ce6 0x2db2028c4e10382 0xda455f81c1038a))))) (q (q (q (q (w 0x43c1df8b3880b3 0xc8c1898051117a 0x1a9444e810680a3 0x1c5438b871b1126) (w 0x144370829880bf 0x17c1cf8a5d0ce2 0x291c02c83130646 0x149407c882f10b2)) (q (w 0x1f9c6b284e1157e 0x4e40e08987003a 0x20143ff83690056 0x1fc400280010fda) (w 0x2e22000c7fb0c32 0xea200ec0e10396 0xae03b82b50cbe 0x72008c6ab0021))) (q (q (w 0xde01b80e9056a 0xde4028c0e90091 0x38a02cc0770056 0x14400e405f81b6) (w 0xea00ec2b501c2 0x75447b8a5b0216 0x16f435583a70db6 0x20f43bb836106de)) (q (w 0x186c4d88819120a 0x3943ee81b5100a 0x27ca01dc00509ce 0x1b72028cae3145e) (w 0x1f12036c32f0636 0x1b431887c70022 0x15d41f08051080e 0x147c2928615100e)))) (q (q (q (w 0x6d4402861b0076 0xe427380e50fba 0x20ec4f94011800a 0x216400840398b76) (w 0x3943ee89b10ed6 0x1f643028a2a8023 0x201a01dc45708c6 0x4428f86150886)) (q (w 0x1f740da84e70072 0x14402861b01ca 0xc6c3c588590906 0x2adc151876b065e) (w 0x186c06880190076 0x1407287dd100a 0x99453281ac8023 0x146c3ec81d5011a))) (q (q (w 0x25a41c0845708c6 0xc3c03f80550546 0x6d415a861b0022 0x1f9c27380e50fba) (w 0x4640487ff003a 0xefc2dd8a211681 0x28041be403989ce 0x18b42de8bcf1152)) (q (w 0x1db43e28a4b0e1e 0x224c473845910b2 0xee43be87a50e82 0x139c00887f50072) (w 0x1f7400e87e7036a 0x2024402861b01ca 0x1fec52480050ffe 0x16400040118002))))))))) (q (q (q (q (q (q (q (w 0x17c02740018022 0x7619380b88023 0x1ba01cc0051009 0x1ac0e784e50666) (w 0x156c56084570fb2 0x6ec1b48c850ed6 0x37c06287e70fe2 0x1fd43ee80010a46)) (q (w 0xee000880913d6 0x1563f384e70661 0x1fc400083bd1705 0x1fc201dc0390076) (w 0xee000803b1202 0x1b65e5808f0199 0x16ac0b9843b07cd 0x9b410d85e5052e))) (q (q (w 0x23c00f8b9f110a 0x1f6400c8463061e 0x16d4036806b00c6 0x1fc440381bb06d2) (w 0x148c24d80c50fce 0x1fd43ee80010076 0x7e00089eb1012 0x1f62036cbcb0141)) (q (w 0x154036806b1582 0x201c45687d1113a 0x15600085230fe2 0x1543f8800d0fe9) (w 0xec00f87dd0002 0x12842208300801b 0x21442ad829915de 0xc41268273109e)))) (q (q (q (w 0x32341b481c107ca 0x44c29187f11162 0x1c2006c001001a 0x1fd43f680030e72) (w 0x440489eb0fba 0xd8456c401f801a 0xc6291821705f2 0xc2417c80b10cdd)) (q (w 0xc412380a1016e 0xc06680850e72 0x264399400381be 0x2bc3b685d90b7a) (w 0x2f4c5e8891b1602 0x11d426f818f05de 0x148c2ba80030fea 0x9c40287dd0c36))) (q (q (w 0x257c00287f10fda 0x34000801f0fda 0x126c03885848007 0x16140268d270002) (w 0x20243f680010936 0x12d4249401f801a 0x13c1878a1d099e 0xc6000849b00ca)) (q (w 0x1fd426f804312bd 0x70414187e70062 0x7c30d87f10fda 0x148c00680030272) (w 0x16440440038002 0x3943ee400d8006 0xbec1978508803f 0x20fc48d8ad712da))))) (q (q (q (q (w 0x6d4273838f161a 0x1f9a018c61b0a46 0x44c4028031006e 0xc0068001003e) (w 0xd8467d403b800a 0x139c026891b001e 0xdc3f687e7036a 0xec00f84b50016)) (q (w 0xc07285230936 0x2e002800d0002 0x1fd401884df0041 0x860028113100a) (w 0x1f9c6b281b506f5 0x72c15a86688063 0x1fb43fa803101c2 0x2c006801f0042))) (q (q (w 0x3941c980010a46 0x237457a40018006 0x1141ed86a1041e 0xf4c2d789c501b2) (w 0x13bc42540038226 0x600087fe8017 0x360a9801302b1 0x37c00084af03a6)) (q (w 0x1cfc62b8bf28043 0x1d92018c04d0142 0x4a405981571426 0xde00084ad03a6) (w 0x2eaa011c50d0045 0xdc3ee403b81ba 0x18400740378ff6 0xfc054404380ce)))) (q (q (q (w 0x11cc15b81d70616 0xfe29c80530232 0xfec303843d14d9 0x1c6c1cb8c9b07fe) (w 0x136444988210e56 0x1a8c35386a9061e 0xfc0a384f90f5e 0x2443fa80cf0772)) (q (w 0x14e401180290fce 0xda4404865d0272 0x1fc400080370072 0x292400088090afa) (w 0x8e01c87fb0906 0x91c20781670325 0x17e42f285e300f6 0x16cc5d1826900fa))) (q (q (w 0x78c15b84730b6a 0xfb43504029800a 0x1ebc0a384d709d2 0xfe1b480010a9a) (w 0x10e04985390085 0x1be438087d30101 0x2c1a022c0010a9a 0x2a3c4a185170262)) (q (w 0x1560de871d0d56 0x14ac02cc5bb195d 0x1d2c3e387d31552 0xfc52380d300aa) (w 0x4641b48045037a 0x186402187ed0fb2 0x1fd400a87f10772 0xdc000854d0842)))))) (q (q (q (q (q (w 0x5601c80230c36 0xeec27784db088d 0xc9c1b489c714e6 0x4e4000854d0122) (w 0x18643f687e70c36 0x400a805b0fe2 0x563fd8023006e 0x359427683b913e9)) (q (w 0x8e3f381390fea 0x74c25780df0019 0x8601087dc806f 0x4e07680130075) (w 0x1c044498cad01e9 0x27fc39787270b7a 0x424064805307f6 0x15d41f083d3004a))) (q (q (w 0x174c1dc81710002 0x27ac01c84750c36 0x1d9201fc015082a 0x3ac61880c90176) (w 0x157c447800e8087 0x2f2c215806900c6 0x1414f85b50bca 0x4245f987ec808b)) (q (w 0x1144038025007e 0x1ec02380b9099e 0x40098043061e 0x11d424d85850072) (w 0x3943f889eb0c36 0x5401087f50fba 0x1f7407287f1023e 0x843fa847513d6)))) (q (q (q (w 0x11201fc039002a 0x1ec02380b9099e 0x4e0098043061e 0x4c3f384ed0039) (w 0x186c01f85af100e 0x1fd42c289eb08ea 0x1f7407287f10042 0x5424d80390002)) (q (w 0x21d400583ba8027 0x2441938a95138e 0x186c1b480150fce 0x2b8c4c1400b8072) (w 0x27143de877f0116 0x325c4b183d30a4e 0x15d41f0800b02e2 0x44c09c80010a9a))) (q (q (w 0xe430d8369002a 0x1814014400b88fe 0x82418787d90f96 0x15343de86a10116) (w 0x7340b8847f1012 0x7600080650a0e 0x271417a83951151 0x1f9a010c82f10b2)) (q (w 0x84389801d171e 0x16d464b85290a4e 0x1684454401d900e 0x20bc42c89c505ea) (w 0x1b9c06382988053 0x2a1c4c186df0732 0x1ef43a0877f19ae 0x15d41f080290e26))))) (q (q (q (q (w 0x186c1b481130072 0x325c293852908ea 0x16bc01c403f802a 0x16642cb85028087) (w 0x2b3c3808b30808b 0x11466c86810fa6 0xa43de8cd700b2 0x186c1b481130aea)) (q (w 0x5464b84750072 0x11941ea83f88053 0x334c104813d1a7e 0x1346938070808b) (w 0x20242c280330fda 0x2a019c49b0002 0x44c1b4801d0086 0x5400980330c4e))) (q (q (w 0x13c03287e68017 0x2c200ec30f064e 0x354007808506b6 0x8ba021c04d0032) (w 0x3a415580bd06ea 0x33ec1b08769010e 0xc46938043043a 0x1fb4013804d003a)) (q (w 0xcc1c986270016 0xfa005c0150026 0x1bec374401d8052 0x31c14c802794ce) (w 0x54089861b0732 0x112014c6e706d2 0x260c01389430772 0x335c36f84070052)))) (q (q (q (w 0x1a84392874100b2 0x16d401087130f7a 0x14a4293801d100e 0x15340898369192e) (w 0xcc30d80390002 0x4c00a800b0fea 0x4667d8010803b 0x1ec5f980351a4d)) (q (w 0x4667d801100be 0x1da407480470091 0x3ec00e87ed0022 0x4e400587f508ea) (w 0x2e00a80130066 0x4005805b0fe1 0x2e00f87f08003 0x4633886c300e9))) (q (q (w 0x143c20785430169 0xab4328809504a2 0x4017880a8027 0x126c0098584802b) (w 0x44058809002a 0xec00387f48027 0xb2003c7dd029a 0x21ca00ec52107b2)) (q (w 0x30c200fc1c701ba 0x12c43ee801f009a 0x126c2a681c7001a 0x363ee80dd002a) (w 0x3c5a48563111d 0x1a4031853f01de 0x1fd401281090192 0x1ffc0a681df000e))))))) (q (q (q (q (w 0x202c00a8039001a 0x19aa003c0010fba 0x1e4c38e8837113a 0x1443d087950f1a) (w 0xb40dd801d0a3a 0x41e985af0aea 0x1ffc01b87dc801b 0x5400387e7001a)) (q (w 0x42007c0390026 0xe4410780170b7a 0x1e1451c83fb17de 0x1d1c3c5817b0e56) (w 0xee427684850e82 0x1f9c00787f508ea 0x15d42d783d3000e 0x1fb400a80390026))) (q (q (w 0x940018008800f 0x36410783db0226 0x10fa001c5af07a6 0x2600081bd00ba) (w 0x4c1e9854d0035 0xe401287f502e2 0x543f680070226 0x4601e87fe801f)) (q (w 0x943fa880b001e 0x5400387ed0226 0x13da007c0010072 0x4405869b10ca) (w 0x3c3f3800d0ffe 0x943fa800306c2 0x1fb408980090fb2 0xe40098015000e)))) (q (q (q (w 0x70400880908007 0xc00081391016 0x1c08980250fea 0x200401c80150fda) (w 0x44058a790002 0x1e000880a8007 0x2b401540098c22 0x44c08c843e801b)) (q (w 0x7540028001100a 0x3c400c4001835e 0x300c121805701d2 0x202400088070b6a) (w 0xad400487fb001a 0x2c3f887ed0146 0x1fd400280070006 0x8a000c0070c26))) (q (q (w 0x300c02980570082 0x9440385b50096 0x201405182b5035e 0x11fc001800b0fe2) (w 0x44c0028001000e 0x243fd80f70b0a 0x11fc3f680030016 0x386130002)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h28 h36 h44 h58 h59 h64 h79 h92 h100 h120 h122 h123 h124 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u84 := (R (R (R Z4031 u20 20) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2720568 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4139,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u84 Z925 84),(R u37 Z1873 37),(R u57 Z2923 57)⟩,⟨Z289,(R u85 Z1156 85),Z2124,Z3341⟩,⟨Z504,(R u21 Z1458 21),Z2365,Z3579⟩,⟨Z694,(R u79 Z1587 79),(R Z2562 u58 58),Z3776⟩⟩,⟨⟨(R u1 Z44 1),(R u84 Z972 84),(R u37 Z1913 37),(R u57 Z3117 57)⟩,⟨Z379,Z1216,(R (R Z2193 u44 44) u59 59),Z3432⟩,⟨Z541,Z1513,Z2387,Z3635⟩,⟨(R u79 Z767 79),(R (R Z1632 u28 28) u64 64),Z2613,Z3820⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1060 85),(R u37 Z1961 37),(R Z3210 u122 122)⟩,⟨Z462,(R u57 Z1248 57),(R u37 Z2287 37),Z3471⟩,⟨(R (R Z588 u28 28) u44 44),Z1536,(R u79 Z2421 79),Z3707⟩,⟨Z796,Z1732,(R (R Z2776 u53 53) u56 56),Z3875⟩⟩,⟨⟨(R u84 Z173 84),(R u85 Z1107 85),Z2026,Z3306⟩,⟨Z481,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2342,Z3545⟩,⟨(R u79 Z645 79),Z1553,Z2472,Z3747⟩,⟨Z817,Z1809,(R u120 Z2837 120),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4165 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z934 u81 81),(R u101 Z1889 101),(R u57 Z2927 57)⟩,⟨(R u79 Z331 79),(R u85 Z1168 85),(R (R Z2141 u44 44) u58 58),Z3395⟩,⟨Z512,(R u85 Z1481 85),Z2369,Z3603⟩,⟨Z707,(R u79 Z1595 79),(R (R Z2588 u113 113) u122 122),Z3783⟩⟩,⟨⟨(R u65 Z65 65),(R u84 Z1018 84),(R u101 Z1933 101),Z3166⟩,⟨Z404,(R u84 Z1220 84),Z2250,Z3437⟩,⟨(R u79 Z545 79),Z1517,Z2399,Z3654⟩,⟨(R u79 Z773 79),(R Z1654 u92 92),(R Z2619 u59 59),Z3825⟩⟩,⟨⟨(R u65 Z117 65),Z1076,(R u101 Z1985 101),(R (R Z3234 u59 59) u64 64)⟩,⟨Z469,Z1293,Z2299,Z3496⟩,⟨Z600,Z1540,(R u79 Z2428 79),Z3713⟩,⟨(R u79 Z805 79),Z1758,(R u120 Z2792 120),Z3880⟩⟩,⟨⟨(R u84 Z181 84),(R u85 Z1112 85),Z2046,Z3318⟩,⟨Z489,Z1341,Z2346,Z3551⟩,⟨(R u79 Z656 79),Z1560,Z2482,Z3757⟩,⟨Z822,(R (R Z1814 u97 97) u100 100),(R u120 Z2841 120),Z4041⟩⟩⟩,⟨⟨⟨Z35,Z956,Z1905,(R u123 (R u121 Z3037 121) 123)⟩,⟨(R u79 Z344 79),Z1180,(R (R Z2164 u105 105) u122 122),Z3415⟩,⟨Z521,Z1501,Z2373,Z3613⟩,⟨Z719,Z1601,(R Z2593 u122 122),Z3789⟩⟩,⟨⟨(R u65 Z69 65),(R (R u84 Z1037 84) u92 92),(R u101 Z1938 101),(R (R Z3181 u58 58) u64 64)⟩,⟨(R u1 Z411 1),(R u120 Z1224 120),(R (R Z2270 u100 100) u124 124),Z3446⟩,⟨(R u79 Z551 79),Z1521,Z2411,Z3661⟩,⟨Z788,(R Z1658 u92 92),(R (R (R Z2669 u20 20) u56 56) u60 60),Z3840⟩⟩,⟨⟨Z139,(R u21 Z1081 21),(R u101 Z1999 101),(R u120 Z3292 120)⟩,⟨Z473,(R Z1309 u28 28),Z2330,Z3506⟩,⟨Z613,Z1544,Z2439,Z3719⟩,⟨(R u79 Z809 79),(R u36 Z1770 36),Z2797,Z3885⟩⟩,⟨⟨Z258,(R u21 Z1131 21),(R u120 Z2053 120),Z3323⟩,⟨Z496,(R (R Z1364 u28 28) u59 59),Z2351,Z3566⟩,⟨Z671,(R Z1574 u15 15),Z2486,Z3761⟩,⟨Z903,(R u36 Z1830 36),(R u120 Z2902 120),(R (R Z4076 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u84 Z968 84),(R u37 Z1909 37),(R u123 (R u121 Z3041 121) 123)⟩,⟨Z370,(R (R Z1205 u20 20) u56 56),(R Z2169 u122 122),Z3422⟩,⟨(R Z533 u15 15),Z1507,Z2380,Z3617⟩,⟨(R u79 Z751 79),(R (R Z1628 u28 28) u64 64),Z2601,Z3800⟩⟩,⟨⟨Z88,(R (R u84 Z1041 84) u92 92),Z1957,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u65 Z437 65),(R u120 Z1228 120),Z2276,Z3452⟩,⟨Z565,Z1529,(R u79 Z2415 79),Z3668⟩,⟨Z792,(R u36 Z1726 36),Z2753,Z3868⟩⟩,⟨⟨Z152,(R u21 Z1086 21),(R u36 Z2016 36),(R u120 Z3299 120)⟩,⟨Z477,(R Z1313 u58 58),Z2336,Z3522⟩,⟨(R Z617 u92 92),Z1549,(R Z2459 u64 64),Z3735⟩,⟨(R u79 Z813 79),Z1782,Z2824,(R (R Z3915 u60 60) u124 124)⟩⟩,⟨⟨Z285,(R u21 Z1142 21),(R u57 Z2074 57),Z3331⟩,⟨Z500,(R (R Z1388 u89 89) u92 92),Z2358,Z3574⟩,⟨Z687,(R u79 Z1582 79),Z2541,Z3769⟩,⟨(R u84 Z921 84),(R (R u36 Z1840 36) u44 44),(R u120 Z2908 120),Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4140,(R u1 Z5 1),(R u1 Z5 1)⟩,Z926,(R u37 Z1875 37),(R u57 Z2924 57)⟩,⟨(R Z296 u69 69),(R u85 Z1157 85),Z2135,Z3372⟩,⟨Z505,(R u21 Z1467 21),Z2366,Z3591⟩,⟨Z695,Z1588,(R Z2563 u58 58),Z3778⟩⟩,⟨⟨(R u65 Z62 65),Z979,(R u37 Z1915 37),(R u57 Z3118 57)⟩,⟨Z400,(R u120 Z1217 120),(R (R Z2194 u44 44) u59 59),Z3433⟩,⟨Z542,Z1514,Z2388,Z3644⟩,⟨(R u79 Z768 79),Z1646,(R Z2615 u59 59),Z3821⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1062 85),(R u37 Z1969 37),Z3211⟩,⟨Z463,(R u57 Z1251 57),(R u37 Z2290 37),Z3488⟩,⟨(R (R Z589 u28 28) u44 44),Z1537,(R u79 Z2424 79),Z3708⟩,⟨Z797,(R Z1737 u33 33),(R (R Z2777 u53 53) u56 56),Z3876⟩⟩,⟨⟨(R u84 Z175 84),(R u85 Z1109 85),(R u36 Z2029 36),(R u120 Z3310 120)⟩,⟨Z484,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2343,Z3546⟩,⟨(R u79 Z647 79),Z1554,Z2473,Z3749⟩,⟨Z818,Z1811,(R u120 Z2838 120),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4166 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,Z936,(R u101 Z1891 101),(R u57 Z2928 57)⟩,⟨Z332,(R u85 Z1169 85),(R Z2142 u58 58),Z3399⟩,⟨Z515,(R u85 Z1487 85),Z2370,Z3606⟩,⟨Z709,(R u79 Z1596 79),(R (R Z2589 u113 113) u122 122),Z3784⟩⟩,⟨⟨(R u65 Z66 65),(R u84 Z1027 84),(R u101 Z1934 101),Z3178⟩,⟨Z405,(R u120 (R u84 Z1221 84) 120),Z2253,Z3439⟩,⟨Z546,Z1518,(R Z2404 u15 15),Z3656⟩,⟨(R u79 Z774 79),(R Z1655 u92 92),(R Z2643 u113 113),Z3830⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1077 21),(R u101 Z1986 101),(R (R Z3236 u59 59) u64 64)⟩,⟨Z470,Z1294,(R u101 Z2317 101),Z3500⟩,⟨Z606,Z1541,Z2429,Z3715⟩,⟨(R u79 Z806 79),(R (R Z1760 u97 97) u100 100),(R u120 Z2793 120),Z3881⟩⟩,⟨⟨(R u84 Z184 84),Z1128,(R u120 Z2047 120),Z3319⟩,⟨Z491,Z1353,Z2347,Z3557⟩,⟨(R u79 Z657 79),Z1562,Z2483,Z3758⟩,⟨Z823,(R u36 Z1822 36),(R u120 Z2842 120),(R (R Z4047 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z957 u17 17) u20 20),(R u37 Z1906 37),(R u123 (R u121 Z3038 121) 123)⟩,⟨(R u79 Z346 79),Z1182,(R (R Z2166 u105 105) u122 122),Z3417⟩,⟨Z522,Z1503,Z2374,Z3614⟩,⟨Z720,Z1606,Z2594,Z3791⟩⟩,⟨⟨(R u65 Z70 65),(R u84 Z1038 84),(R u101 Z1939 101),(R Z3183 u58 58)⟩,⟨(R u1 Z417 1),(R u84 Z1225 84),(R (R Z2273 u100 100) u124 124),Z3447⟩,⟨(R u79 Z555 79),Z1524,(R u79 Z2412 79),Z3663⟩,⟨Z789,Z1712,(R u84 Z2677 84),Z3854⟩⟩,⟨⟨Z141,(R u21 Z1082 21),(R u101 Z2000 101),Z3293⟩,⟨Z474,(R (R Z1310 u28 28) u58 58),Z2332,Z3517⟩,⟨(R Z614 u92 92),Z1545,(R (R Z2456 u44 44) u64 64),Z3721⟩,⟨(R u79 Z810 79),(R u36 Z1773 36),(R Z2804 u117 117),Z3886⟩⟩,⟨⟨Z262,(R u21 Z1133 21),(R u120 Z2057 120),Z3325⟩,⟨Z497,(R (R Z1365 u28 28) u59 59),Z2353,Z3569⟩,⟨Z677,(R Z1577 u15 15),Z2487,Z3762⟩,⟨(R (R Z904 u17 17) u20 20),(R u36 Z1831 36),(R u120 Z2903 120),Z4115⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u84 Z969 84),(R u37 Z1910 37),(R u57 Z3106 57)⟩,⟨Z372,(R u84 Z1213 84),Z2170,Z3424⟩,⟨(R Z534 u15 15),Z1510,Z2382,Z3618⟩,⟨(R u79 Z761 79),(R (R Z1629 u28 28) u64 64),Z2604,Z3810⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1046 21),Z1958,(R (R Z3206 u122 122) u125 125)⟩,⟨(R (R Z455 u89 89) u105 105),(R u57 Z1239 57),(R u37 Z2278 37),Z3454⟩,⟨Z566,Z1530,Z2416,Z3670⟩,⟨Z793,(R u36 Z1727 36),Z2770,Z3872⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1103 85),Z2020,Z3300⟩,⟨Z478,(R (R Z1314 u28 28) u58 58),Z2339,Z3524⟩,⟨Z618,Z1550,(R (R Z2460 u44 44) u64 64),Z3739⟩,⟨Z814,Z1785,Z2826,Z3918⟩⟩,⟨⟨Z286,(R u21 Z1143 21),(R u57 Z2076 57),Z3333⟩,⟨Z501,(R u21 Z1449 21),Z2359,Z3575⟩,⟨Z690,Z1583,Z2548,Z3773⟩,⟨(R u84 Z922 84),(R (R u36 Z1842 36) u44 44),(R u120 Z2909 120),(R (R Z4130 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4145 u60 60) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,Z927,(R u37 Z1879 37),(R u57 Z2925 57)⟩,⟨(R Z298 u69 69),(R u85 Z1166 85),(R (R Z2138 u44 44) u58 58),Z3375⟩,⟨Z506,Z1470,Z2367,Z3598⟩,⟨Z697,(R u79 Z1589 79),(R Z2565 u58 58),Z3780⟩⟩,⟨⟨(R u65 Z63 65),(R Z988 u81 81),Z1931,(R Z3129 u53 53)⟩,⟨Z401,(R u120 Z1218 120),(R (R Z2195 u44 44) u59 59),Z3434⟩,⟨(R u79 Z543 79),Z1515,Z2390,Z3652⟩,⟨(R u79 Z771 79),Z1647,(R Z2616 u59 59),Z3823⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1066 85),(R u37 Z1970 37),(R (R Z3232 u59 59) u64 64)⟩,⟨Z465,(R Z1256 u17 17),(R u37 Z2291 37),Z3491⟩,⟨(R (R Z590 u28 28) u44 44),Z1538,(R u79 Z2426 79),Z3710⟩,⟨(R Z799 u15 15),Z1755,(R u120 Z2790 120),Z3878⟩⟩,⟨⟨Z178,(R u85 Z1110 85),(R Z2035 u56 56),(R Z3313 u124 124)⟩,⟨Z486,(R (R Z1339 u89 89) u122 122),Z2344,Z3547⟩,⟨(R u79 Z648 79),Z1557,Z2474,Z3752⟩,⟨Z819,(R (R Z1812 u97 97) u100 100),(R u120 Z2839 120),Z3954⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z953,(R u101 Z1895 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨(R u79 Z334 79),(R u85 Z1170 85),(R (R Z2143 u44 44) u58 58),Z3408⟩,⟨Z516,(R (R Z1496 u89 89) u125 125),Z2371,Z3608⟩,⟨Z717,(R u79 Z1598 79),(R (R Z2591 u113 113) u122 122),Z3786⟩⟩,⟨⟨(R u65 Z67 65),(R u84 Z1031 84),(R u101 Z1936 101),(R (R Z3179 u58 58) u64 64)⟩,⟨Z406,Z1222,Z2256,Z3443⟩,⟨Z547,Z1519,(R Z2406 u15 15),Z3658⟩,⟨(R u79 Z775 79),Z1656,Z2647,Z3833⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1078 21),(R u101 Z1988 101),(R Z3237 u59 59)⟩,⟨Z471,Z1296,(R (R Z2325 u105 105) u125 125),Z3501⟩,⟨Z609,Z1542,Z2435,Z3716⟩,⟨(R u79 Z807 79),(R (R Z1761 u97 97) u100 100),(R u120 Z2794 120),Z3882⟩⟩,⟨⟨(R Z189 u100 100),Z1129,(R u120 Z2051 120),Z3321⟩,⟨Z492,Z1358,Z2348,Z3563⟩,⟨(R u79 Z660 79),Z1566,Z2484,Z3759⟩,⟨Z883,(R u36 Z1824 36),(R Z2858 u117 117),(R (R Z4062 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z959 u17 17) u20 20),(R u37 Z1907 37),(R u123 (R u121 Z3039 121) 123)⟩,⟨(R Z349 u69 69),Z1190,(R (R Z2167 u105 105) u122 122),Z3418⟩,⟨Z528,Z1504,Z2375,Z3615⟩,⟨Z721,Z1609,Z2595,Z3792⟩⟩,⟨⟨(R u65 Z71 65),(R (R u84 Z1039 84) u92 92),(R u101 Z1940 101),(R (R Z3184 u58 58) u64 64)⟩,⟨Z429,(R u120 (R u84 Z1226 84) 120),(R (R Z2274 u100 100) u124 124),Z3449⟩,⟨(R u79 Z556 79),Z1525,Z2413,Z3665⟩,⟨Z790,(R u36 Z1723 36),(R u120 (R u84 Z2680 84) 120),Z3861⟩⟩,⟨⟨Z146,(R u21 Z1083 21),Z2009,Z3294⟩,⟨Z475,(R (R Z1311 u28 28) u58 58),Z2333,Z3519⟩,⟨(R Z615 u92 92),Z1546,(R Z2457 u44 44),Z3722⟩,⟨(R u79 Z811 79),(R u36 Z1774 36),Z2806,Z3896⟩⟩,⟨⟨(R Z270 u5 5),(R u21 Z1140 21),(R u57 Z2067 57),Z3327⟩,⟨Z498,(R (R Z1366 u28 28) u59 59),Z2354,Z3570⟩,⟨Z683,(R Z1579 u15 15),(R u57 Z2490 57),Z3763⟩,⟨(R (R Z906 u17 17) u20 20),(R u36 Z1837 36),(R u120 Z2906 120),(R (R Z4121 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u84 Z970 84),(R u37 Z1911 37),(R u57 Z3111 57)⟩,⟨Z374,(R u84 Z1214 84),Z2188,Z3427⟩,⟨(R Z538 u15 15),Z1511,Z2383,Z3619⟩,⟨(R u79 Z762 79),(R Z1630 u64 64),Z2606,Z3813⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1050 21),(R u37 Z1959 37),(R (R Z3207 u122 122) u125 125)⟩,⟨Z459,(R u57 Z1242 57),(R u37 Z2284 37),Z3456⟩,⟨Z576,Z1532,(R u79 Z2417 79),Z3672⟩,⟨Z794,(R u36 Z1728 36),Z2771,Z3873⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1104 85),(R u36 Z2022 36),(R u120 Z3304 120)⟩,⟨Z479,Z1331,Z2340,Z3525⟩,⟨(R (R Z640 u5 5) u15 15),Z1551,(R (R Z2461 u44 44) u64 64),Z3742⟩,⟨Z815,(R Z1791 u33 33),(R (R Z2829 u53 53) u56 56),(R (R Z3937 u60 60) u124 124)⟩⟩,⟨⟨Z287,(R u21 Z1144 21),(R u57 Z2080 57),Z3337⟩,⟨Z502,(R u21 Z1452 21),Z2361,Z3577⟩,⟨Z692,Z1584,Z2551,Z3774⟩,⟨(R u84 Z923 84),(R (R u36 Z1843 36) u44 44),(R u120 Z2910 120),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z4151 u60 60) u124 124),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z929,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2926 57)⟩,⟨(R (R Z326 u5 5) u15 15),(R u85 Z1167 85),(R (R Z2140 u44 44) u58 58),Z3384⟩,⟨Z507,(R u85 Z1475 85),Z2368,Z3602⟩,⟨Z705,(R u79 Z1591 79),(R Z2567 u58 58),Z3782⟩⟩,⟨⟨(R u65 Z64 65),(R u84 Z1016 84),(R u101 Z1932 101),Z3158⟩,⟨Z403,(R u84 Z1219 84),(R Z2218 u105 105),Z3436⟩,⟨(R u79 Z544 79),Z1516,Z2394,Z3653⟩,⟨(R u79 Z772 79),(R Z1653 u92 92),(R Z2618 u59 59),Z3824⟩⟩,⟨⟨(R u65 Z116 65),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1972 37),(R (R Z3233 u59 59) u64 64)⟩,⟨Z466,Z1288,(R u37 Z2296 37),Z3495⟩,⟨(R (R Z591 u28 28) u44 44),Z1539,(R u79 Z2427 79),Z3712⟩,⟨(R u79 Z804 79),Z1756,(R u120 Z2791 120),Z3879⟩⟩,⟨⟨(R u84 Z179 84),(R u85 Z1111 85),(R u120 Z2045 120),Z3317⟩,⟨Z488,(R (R Z1340 u92 92) u122 122),Z2345,Z3550⟩,⟨Z654,Z1558,Z2480,Z3756⟩,⟨Z821,(R (R Z1813 u97 97) u100 100),(R u120 Z2840 120),(R (R Z3958 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z954,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u123 (R u121 Z3036 121) 123)⟩,⟨(R u79 Z335 79),(R u85 Z1171 85),Z2154,Z3412⟩,⟨Z520,Z1500,Z2372,Z3610⟩,⟨Z718,(R u79 Z1599 79),(R (R Z2592 u113 113) u122 122),Z3787⟩⟩,⟨⟨(R u65 Z68 65),(R (R u84 Z1036 84) u92 92),(R u101 Z1937 101),(R (R Z3180 u58 58) u64 64)⟩,⟨(R u1 Z408 1),(R u120 Z1223 120),Z2262,Z3445⟩,⟨(R u79 Z550 79),Z1520,Z2409,Z3660⟩,⟨Z777,(R Z1657 u92 92),(R u36 Z2650 36),Z3835⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1080 21),(R u101 Z1997 101),(R Z3261 u125 125)⟩,⟨Z472,Z1305,Z2329,Z3505⟩,⟨(R Z612 u92 92),Z1543,Z2437,Z3718⟩,⟨(R u79 Z808 79),Z1765,(R u120 Z2795 120),Z3883⟩⟩,⟨⟨Z247,(R u21 Z1130 21),Z2052,Z3322⟩,⟨Z495,(R (R Z1363 u28 28) u59 59),Z2349,Z3564⟩,⟨(R Z669 u69 69),Z1571,Z2485,Z3760⟩,⟨Z901,(R u36 Z1825 36),(R u120 Z2887 120),Z4070⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u84 Z967 84),(R u37 Z1908 37),(R u123 (R u121 Z3040 121) 123)⟩,⟨Z366,Z1196,(R (R Z2168 u105 105) u122 122),Z3420⟩,⟨Z532,Z1506,Z2379,Z3616⟩,⟨Z723,(R Z1627 u28 28),Z2600,Z3799⟩⟩,⟨⟨Z87,(R (R u84 Z1040 84) u92 92),(R u101 Z1941 101),Z3204⟩,⟨(R u65 Z434 65),(R u120 (R u84 Z1227 84) 120),(R (R Z2275 u100 100) u124 124),Z3451⟩,⟨(R u79 Z557 79),Z1527,Z2414,Z3666⟩,⟨Z791,(R u36 Z1724 36),(R u120 (R u84 Z2686 84) 120),Z3866⟩⟩,⟨⟨(R u36 Z150 36),(R u21 Z1085 21),Z2011,(R u120 Z3298 120)⟩,⟨Z476,(R (R Z1312 u28 28) u58 58),Z2335,Z3521⟩,⟨(R Z616 u92 92),Z1548,(R (R Z2458 u44 44) u64 64),Z3724⟩,⟨(R u79 Z812 79),(R u36 Z1775 36),Z2823,Z3909⟩⟩,⟨⟨Z284,(R u21 Z1141 21),(R u57 Z2070 57),Z3328⟩,⟨Z499,(R Z1367 u59 59),Z2356,Z3572⟩,⟨Z684,Z1580,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3764⟩,⟨(R u84 Z920 84),(R (R u36 Z1839 36) u44 44),(R u120 Z2907 120),Z4123⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u84 Z971 84),(R u37 Z1912 37),(R u57 Z3112 57)⟩,⟨Z375,(R u120 (R u84 Z1215 84) 120),(R (R Z2191 u44 44) u59 59),Z3430⟩,⟨(R u79 Z539 79),Z1512,Z2385,Z3620⟩,⟨(R u79 Z765 79),(R (R Z1631 u28 28) u64 64),Z2607,Z3816⟩⟩,⟨⟨(R u1 Z92 1),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1960 37),(R (R Z3209 u122 122) u125 125)⟩,⟨Z460,(R u57 Z1245 57),(R u37 Z2285 37),Z3458⟩,⟨(R Z587 u44 44),Z1533,(R u79 Z2418 79),Z3689⟩,⟨Z795,Z1729,Z2773,Z3874⟩⟩,⟨⟨Z172,(R u85 Z1106 85),(R u36 Z2024 36),(R u120 Z3305 120)⟩,⟨Z480,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2341,Z3540⟩,⟨(R (R Z644 u5 5) u15 15),Z1552,Z2467,Z3746⟩,⟨Z816,Z1808,(R (R Z2830 u53 53) u56 56),Z3944⟩⟩,⟨⟨Z288,Z1154,Z2117,Z3339⟩,⟨Z503,(R u21 Z1456 21),Z2362,Z3578⟩,⟨Z693,(R u79 Z1585 79),Z2560,Z3775⟩,⟨(R u84 Z924 84),(R (R u36 Z1844 36) u44 44),(R u120 Z2911 120),(R (R Z4138 u60 60) u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
