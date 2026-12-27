import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2743026 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490121) (lf 57349) (lf 57349)) (lf 100616656707719) (lf 1581121) (lf 1117020816129425576)) (node (node (lf 92919001325703) (lf 3416479) (lf 92919001325703) (lf 92919001325703)) (lf 4228243471) (lf 1679555) (lf 141303419347177)) (node (node (lf 99516339626117) (lf 16107044894) (lf 99516339626117) (lf 99516339626117)) (lf 6863008549520194945170) (lf 1728595) (lf 1139548160517701820)) (node (node (lf 8117414157133615939724) (lf 125357211287616) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12819341499) (lf 6510272591) (lf 3522841))) (node (node (node (lf 4630585349) (lf 3178845) (lf 4630585349) (lf 4630585349)) (lf 101716168335525) (lf 9445602264933327044768) (lf 68727060930605)) (node (node (lf 112711552966797) (lf 10200793112) (lf 112711552966797) (lf 112711552966797)) (lf 62125695688745) (lf 100344827939109294114897932) (lf 2056439)) (node (node (lf 47832447049751) (lf 1335403) (lf 47832447049751) (lf 47832447049751)) (lf 34638307581975) (lf 5839151175) (lf 17249050817)) (node (node (lf 1008911880453030032) (lf 16107044931) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 35738221977645) (lf 15504023779) (lf 3408169))) (node (node (node (lf 1105927) (lf 3424613) (lf 1105927) (lf 1105927)) (lf 1925293) (lf 15369609413) (lf 9298240007368015970476)) (node (node (lf 6493974569610265067656) (lf 138548666662936) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 91882494582086001678942224) (lf 909391) (lf 2023607)) (node (node (lf 1261021641035644936) (lf 15771959336) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 9076653869361651925142) (lf 745555) (lf 141303419248833)) (node (node (lf 88253503491431971867082756) (lf 15033262176) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100906021021) (lf 1044961022799544484) (lf 3391797))) (node (node (node (lf 13356032135) (lf 3309935) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 127007486173319) (lf 8855513644349823500462)) (node (node (lf 12013756563) (lf 16644276252) (lf 12013756563) (lf 12013756563)) (lf 132503030800529) (lf 7584096337) (lf 2056411)) (node (node (lf 51129237020685) (lf 105565330604086) (lf 51129237020685) (lf 51129237020685)) (lf 136901614280873) (lf 15101305051) (lf 3211529)) (node (node (lf 8412526040113556504708) (lf 16107044971) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356244511) (lf 9076870068535266394310) (lf 3440961)))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 1106053) (lf 1106053)) (lf 127005875364007) (lf 175926223028284) (lf 909419)) (node (node (lf 756688309476966532) (lf 3539325) (lf 756688309476966532) (lf 756688309476966532)) (lf 11879702671) (lf 1794255) (lf 9445818464107210014896)) (node (node (lf 6641530511650192507012) (lf 12080930868) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1387141674136125460) (lf 1794259) (lf 17249001711)) (node (node (lf 4228112411) (lf 131954281152576) (lf 4228112411) (lf 4228112411)) (lf 12819325107) (lf 5839118367) (lf 3490077))) (node (node (node (lf 4630683653) (lf 3211615) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034123428) (lf 581699) (lf 110016824881924623630434348)) (node (node (lf 25840603766799) (lf 100065759117336) (lf 25840603766799) (lf 25840603766799)) (lf 35737416605737) (lf 14027432077) (lf 2056419)) (node (node (lf 100615582834823) (lf 2031779) (lf 100615582834823) (lf 100615582834823)) (lf 1396149973036613654) (lf 16577650887) (lf 17248952545)) (node (node (lf 1351843) (lf 16912449603) (lf 1351843) (lf 1351843)) (lf 68723839311917) (lf 1603340847750594628) (lf 3522857))) (node (node (node (lf 2617434119) (lf 3359079) (lf 2617434119) (lf 2617434119)) (lf 1925307) (lf 1026932878448541828) (lf 62129856897071)) (node (node (lf 7674638256168252850312) (lf 98966515908636) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030849705) (lf 16040714439) (lf 16712130793)) (node (node (lf 10805780631) (lf 100067638165556) (lf 10805780631) (lf 10805780631)) (lf 106115288719541) (lf 16846119067) (lf 3195139)) (node (node (lf 99517413531813) (lf 138553498501216) (lf 99517413531813) (lf 99517413531813)) (lf 106115557073053) (lf 61029808136231) (lf 3522869))) (node (node (node (lf 22541666164743) (lf 3441009) (lf 22541666164743) (lf 22541666164743)) (lf 12684992653) (lf 5436399685) (lf 1657386792662171728)) (node (node (lf 29138736029715) (lf 11274616862) (lf 29138736029715) (lf 29138736029715)) (lf 8855234388183685070992) (lf 101553901350691461298487312) (lf 68726792364093)) (node (node (lf 10478164998020038606860) (lf 123157516910646) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 136901614182553) (lf 15101305037) (lf 3457297)) (node (node (lf 30239321546759) (lf 16912449643) (lf 30239321546759) (lf 30239321546759)) (lf 34638576148511) (lf 9076870067985174806694) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 1204359) (lf 1204359)) (lf 8486322024707295297670) (lf 106115691421881) (lf 1958123)) (node (node (lf 42333143965709) (lf 92368640737296) (lf 42333143965709) (lf 42333143965709)) (lf 16040452263) (lf 1053962173398220994) (lf 9445818463007429755056)) (node (node (lf 47830433718291) (lf 1335363) (lf 47830433718291) (lf 47830433718291)) (lf 103916265447573) (lf 1810643) (lf 1153058960071049406)) (node (node (lf 10551816850382935736334) (lf 14362894422) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 16845856923) (lf 6510321745) (lf 3178789))) (node (node (node (lf 11074084997) (lf 3440993) (lf 11074084997) (lf 11074084997)) (lf 8560118009301034107016) (lf 1630403) (lf 132507057823917)) (node (node (lf 113811198713999) (lf 117657945423896) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446957) (lf 15906611405) (lf 1859763)) (node (node (lf 819738705199775878) (lf 105564391079976) (lf 819738705199775878) (lf 819738705199775878)) (lf 105015777091735) (lf 2040023) (lf 141304224751841)) (node (node (lf 1351717) (lf 126458199326806) (lf 1351717) (lf 1351717)) (lf 68723570810909) (lf 130307497681093) (lf 3260715))) (node (node (node (lf 10134560903) (lf 3506535) (lf 10134560903) (lf 10134560903)) (lf 4094042157) (lf 6912925767) (lf 132507192058063)) (node (node (lf 1812111379) (lf 13087506460) (lf 1812111379) (lf 1812111379)) (lf 106114751766697) (lf 6510223439) (lf 16712016057)) (node (node (lf 50029859676187) (lf 117659824472116) (lf 50029859676187) (lf 50029859676187)) (lf 106115288719529) (lf 53332555816989) (lf 3293443)) (node (node (lf 125906229469349) (lf 131956697071716) (lf 125906229469349) (lf 125906229469349)) (lf 139100905971885) (lf 1612349146650951718) (lf 3473719))) (node (node (node (lf 1677795333) (lf 3539313) (lf 1677795333) (lf 1677795333)) (lf 1433647) (lf 1477224662940811272) (lf 1657386792661942320)) (node (node (lf 29139004465157) (lf 548894) (lf 29139004465157) (lf 29139004465157)) (lf 3557187603) (lf 132506252353741) (lf 14020088513050138345532)) (node (node (lf 86322065875085) (lf 15772074038) (lf 86322065875085) (lf 86322065875085)) (lf 9150449853405433495704) (lf 139103322218653) (lf 3277077)) (node (node (lf 56628540203047) (lf 16913465468) (lf 56628540203047) (lf 56628540203047)) (lf 106115691405495) (lf 136905372803303) (lf 3342661)))) (node (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (lf 1333091880732508196) (lf 7121298999747529801888) (lf 68727060930661)) (node (node (lf 95118293082253) (lf 123154966773776) (lf 95118293082253) (lf 95118293082253)) (lf 8781505959783715618958) (lf 7315529805) (lf 811091)) (node (node (lf 30238247673863) (lf 15033172003) (lf 30238247673863) (lf 30238247673863)) (lf 828761849185206420) (lf 1810581) (lf 137455464202430)) (node (node (lf 123708011454621) (lf 15302418532) (lf 123708011454621) (lf 123708011454621)) (lf 35738222026781) (lf 1153045214430625952) (lf 3227943))) (node (node (node (lf 13221601413) (lf 3539297) (lf 13221601413) (lf 13221601413)) (lf 10994736881380318609442) (lf 6778626117) (lf 139104127590605)) (node (node (lf 10035244958226898321416) (lf 10201423896) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 62125695639569) (lf 663631) (lf 16712130791)) (node (node (lf 13745439023113) (lf 123156577386536) (lf 13745439023113) (lf 13745439023113)) (lf 100617327796375) (lf 1843353) (lf 141304224555201)) (node (node (lf 55528894308389) (lf 16644751446) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187741) (lf 128108474179749) (lf 3178801))) (node (node (node (lf 11208351879) (lf 3342701) (lf 11208351879) (lf 11208351879)) (lf 7315365933) (lf 56630687883271) (lf 132507191861423)) (node (node (lf 12013707411) (lf 126454307012636) (lf 12013707411) (lf 12013707411)) (lf 132504104607917) (lf 7583965261) (lf 8389615675)) (node (node (lf 119857237680274) (lf 15772057652) (lf 119857237680274) (lf 119857237680274)) (lf 136901614297257) (lf 68725987057693) (lf 3416479)) (node (node (lf 125906229436549) (lf 15772467302) (lf 125906229436549) (lf 125906229436549)) (lf 9298023808194401632412) (lf 135805324288167) (lf 3277119))) (node (node (node (lf 2751602697) (lf 3187075) (lf 2751602697) (lf 2751602697)) (lf 7449485359) (lf 647245) (lf 132507192107185)) (node (node (lf 12147925139) (lf 15301640222) (lf 12147925139) (lf 12147925139)) (lf 12550840499) (lf 1080987069898670284) (lf 141304224653533)) (node (node (lf 121508719763613) (lf 12885450816) (lf 121508719763613) (lf 121508719763613)) (lf 4094124083) (lf 139103053652125) (lf 3408153)) (node (lf 88859811120685952352403462) (lf 12953575599) (lf 132506789388457) (lf 3375433))))) (node (node (node (node (node (lf 155653) (lf 3539273) (lf 155653) (lf 155653)) (lf 127005875314855) (lf 35738356260913) (lf 1117024664621465768)) (node (node (lf 92918464454789) (lf 3441021) (lf 92918464454789) (lf 92918464454789)) (lf 7449600047) (lf 1794253) (lf 132507057856721)) (node (node (lf 10537312389) (lf 2031646) (lf 10537312389) (lf 10537312389)) (lf 1482805) (lf 6107619411) (lf 1153060608667254972)) (node (node (lf 8117414155484147122316) (lf 126456722931776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12685107379) (lf 6510272543) (lf 3244315))) (node (node (node (lf 1409392645) (lf 3244381) (lf 1409392645) (lf 1409392645)) (lf 128104984289447) (lf 9445602263833815416992) (lf 68726792429645)) (node (node (lf 774704907479523460) (lf 10939990040) (lf 774704907479523460) (lf 774704907479523460)) (lf 35737416622097) (lf 14027432133) (lf 2023651)) (node (node (lf 47832446984199) (lf 1925283) (lf 47832446984199) (lf 47832446984199)) (lf 1396149973036711974) (lf 5839151127) (lf 17249018097)) (node (node (lf 303139) (lf 16107724912) (lf 303139) (lf 303139)) (lf 35738221977629) (lf 8634112179769926238370) (lf 3424553))) (node (node (node (lf 1543577607) (lf 3457381) (lf 1543577607) (lf 1543577607)) (lf 1532079) (lf 13758931077) (lf 9298226494919463764140)) (node (node (lf 7674566190327676371080) (lf 10469228572) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 91882494649641645491191824) (lf 14027448519) (lf 16577781975)) (node (node (lf 153933305790472) (lf 131952670539816) (lf 153933305790472) (lf 153933305790472)) (lf 9076626847213796245654) (lf 745499) (lf 9482761497348356702400)) (node (node (lf 88255274378863047984037892) (lf 15772418144) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557138605) (lf 1062975421309026468) (lf 3424565))) (node (node (node (lf 7305658333200028598407) (lf 3342703) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992677) (lf 127008023044231) (lf 1974385)) (node (node (lf 7748434236364146507923) (lf 138548935098396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607889) (lf 6510223377) (lf 2056379)) (node (node (lf 51131384569877) (lf 12214362166) (lf 51131384569877) (lf 51131384569877)) (lf 136901614280857) (lf 16980353243) (lf 3326221)) (node (node (lf 1368103) (lf 16108052592) (lf 1368103) (lf 1368103)) (lf 35738356211759) (lf 9076870068535266394278) (lf 3473729)))) (node (node (node (node (lf 1204357) (lf 3260747) (lf 1204357) (lf 1204357)) (lf 127005875298439) (lf 1441187619047702576) (lf 876643)) (node (node (lf 756688309946753158) (lf 3383707) (lf 756688309946753158) (lf 756688309946753158)) (lf 16040468655) (lf 1925327) (lf 8892402629997261095088)) (node (node (lf 1237015) (lf 12215148598) (lf 1237015) (lf 1237015)) (lf 1387137825643986964) (lf 1728659) (lf 17248936127)) (node (node (lf 2080563215) (lf 16644571200) (lf 2080563215) (lf 2080563215)) (lf 12819325083) (lf 1576312652178243614) (lf 3522845))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (lf 8560081976655523119240) (lf 680003) (lf 110016824868412175078228012)) (node (node (lf 9961593105864873598982) (lf 105563317338136) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 26941055115281) (lf 14832738501) (lf 2056403)) (node (node (lf 118209782161559) (lf 16912769148) (lf 118209782161559) (lf 118209782161559)) (lf 11437260579116744491030) (lf 14430036119) (lf 17248952513)) (node (node (lf 1368227) (lf 16913031292) (lf 1368227) (lf 1368227)) (lf 68723839311901) (lf 1603340847750594596) (lf 3162411))) (node (node (node (lf 4764917767) (lf 3408231) (lf 4764917767) (lf 4764917767)) (lf 1053944579064430754) (lf 1630279) (lf 13503521126143666798638)) (node (node (lf 7674638256168252833928) (lf 100066027552796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783057) (lf 13893165199) (lf 17249018089)) (node (node (lf 12416458905) (lf 105565196386356) (lf 12416458905) (lf 12416458905)) (lf 101717107974313) (lf 1126020867820241050) (lf 3227907)) (node (node (lf 95119098552453) (lf 126459138850916) (lf 95119098552453) (lf 95119098552453)) (lf 139101174472877) (lf 1612349146651181126) (lf 3359031))) (node (node (node (lf 1677795335) (lf 3457393) (lf 1677795335) (lf 1677795335)) (lf 15906349229) (lf 4765294601) (lf 1657386792662171696)) (node (node (lf 15944596496389) (lf 12080021534) (lf 15944596496389) (lf 15944596496389)) (lf 1466419) (lf 132506252353743) (lf 1711436586065690716)) (node (node (lf 10478164998020038557708) (lf 125356540198966) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 7084382990303170461848) (lf 16980386013) (lf 3522833)) (node (node (lf 56628540153895) (lf 16913358972) (lf 56628540153895) (lf 56628540153895)) (lf 34638307647519) (lf 132506789404901) (lf 3178821)))) (node (node (node (node (lf 1335431) (lf 3178833) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 106115691421857) (lf 1925347)) (node (node (lf 9887797121270329483268) (lf 105562780467216) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819226767) (lf 1679437) (lf 1007715)) (node (node (lf 17044108140551) (lf 1597603) (lf 17044108140551) (lf 17044108140551)) (lf 103915996881045) (lf 1728661) (lf 140754267586750)) (node (node (lf 88521223381137) (lf 15033172035) (lf 88521223381137) (lf 88521223381137)) (lf 9224227824150620029082) (lf 193520556802128) (lf 3227941))) (node (node (node (lf 13221568645) (lf 3473761) (lf 13221568645) (lf 13221568645)) (lf 385069) (lf 1728707) (lf 139104396091597)) (node (node (lf 113261375783055) (lf 123155503644696) (lf 113261375783055) (lf 113261375783055)) (lf 62125695672337) (lf 15906480269) (lf 1728691)) (node (node (lf 963853893275631750) (lf 11274838056) (lf 963853893275631750) (lf 963853893275631750)) (lf 101717107859607) (lf 1761433) (lf 141304224751809)) (node (node (lf 29140078370853) (lf 14362173526) (lf 29140078370853) (lf 29140078370853)) (lf 68723570745373) (lf 125909316706469) (lf 3309867))) (node (node (node (lf 11208302727) (lf 3539303) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 5839052807) (lf 132507192058031)) (node (node (lf 1812127763) (lf 117658213859356) (lf 1812127763) (lf 1812127763)) (lf 97318390276241) (lf 7583965263) (lf 1153058410315186360)) (node (node (lf 10404369013426501156891) (lf 123157382692916) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 106115288719513) (lf 68725718605853) (lf 3318163)) (node (node (lf 125905424130181) (lf 16644866148) (lf 125905424130181) (lf 125905424130181)) (lf 139100905971869) (lf 13208364209366475784230) (lf 3506487))) (node (node (node (lf 2751537157) (lf 3359091) (lf 2751537157) (lf 2751537157)) (lf 3288719399) (lf 180324605132808) (lf 1657386792527724592)) (node (node (lf 10182836931262867980292) (lf 1597470) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 3959873587) (lf 123709085556881) (lf 1711436585126035516)) (node (node (lf 103914386186381) (lf 131953610063926) (lf 103914386186381) (lf 103914386186381)) (lf 9150449853405299277976) (lf 16980353229) (lf 3293461)) (node (lf 56628540137479) (lf 12953575611) (lf 132506789404841) (lf 3227975)))) (node (node (node (node (lf 873787397950718084) (lf 3473751) (lf 873787397950718084) (lf 873787397950718084)) (lf 1333088032240467976) (lf 9445602264933595545776) (lf 62129722662989)) (node (node (lf 112710479126669) (lf 131951059927056) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 6241755205) (lf 811059)) (node (node (lf 47830433718279) (lf 15033720928) (lf 47830433718279) (lf 47830433718279)) (lf 846776247694688404) (lf 1613973) (lf 17249050873)) (node (node (lf 123708011454609) (lf 15435874371) (lf 123708011454609) (lf 123708011454609)) (lf 68723839311931) (lf 1859683) (lf 3309863))) (node (node (node (lf 11074183301) (lf 3309923) (lf 11074183301) (lf 11074183301)) (lf 1433773) (lf 5167947781) (lf 139104127590573)) (node (node (lf 10035389073414974177288) (lf 15771828248) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 62126769446929) (lf 7449747535) (lf 16712130743)) (node (node (lf 1261021641035644936) (lf 125355600674856) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 105015642742935) (lf 2039961) (lf 141303956250849)) (node (node (lf 55528088969221) (lf 138552827412566) (lf 55528088969221) (lf 55528088969221)) (lf 139101174472891) (lf 130307497435301) (lf 3211569))) (node (node (node (lf 13355835527) (lf 3211631) (lf 13355835527) (lf 13355835527)) (lf 90673421238059478307602444) (lf 98531217821735768159698950) (lf 16040911055)) (node (node (lf 14161191059) (lf 10469859356) (lf 14161191059) (lf 14161191059)) (lf 132503030833297) (lf 5436448785) (lf 2072827)) (node (node (lf 119859250954395) (lf 131953475846196) (lf 119859250954395) (lf 119859250954395)) (lf 136901614297241) (lf 68725718491165) (lf 3514795)) (node (node (lf 6641602578041397330052) (lf 131956831289446) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298010295745849426076) (lf 128108608413863) (lf 3350935))) (node (node (node (lf 2751668233) (lf 3219847) (lf 2751668233) (lf 2751668233)) (lf 4228243495) (lf 745549) (lf 141303419363561)) (node (node (lf 10537345173) (lf 15435874334) (lf 10537345173) (lf 10537345173)) (lf 12148170899) (lf 1080978823360118928) (lf 1153060609606910172)) (node (node (lf 103914386137229) (lf 13087801408) (lf 103914386137229) (lf 103914386137229)) (lf 8254890043) (lf 9298167940976811278492) (lf 3424537)) (node (lf 100617059377319) (lf 12819325111) (lf 136904835899561) (lf 3408201))))) (node (node (node (node (node (lf 155655) (lf 3162443) (lf 155655) (lf 155655)) (lf 127004935774343) (lf 1441187619047702576) (lf 1117024664621449384)) (node (node (lf 92919001325701) (lf 3473789) (lf 92919001325701) (lf 92919001325701)) (lf 11879702695) (lf 1925325) (lf 141303419347121)) (node (node (lf 12147990677) (lf 16912449566) (lf 12147990677) (lf 12147990677)) (lf 33538661720085) (lf 5839151123) (lf 17249034479)) (node (node (lf 8117414157133615890572) (lf 12885778496) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12685107355) (lf 6510207007) (lf 3293467))) (node (node (node (lf 2483134469) (lf 3277149) (lf 2483134469) (lf 2483134469)) (lf 101716705222821) (lf 1597507) (lf 68726792429613)) (node (node (lf 918828891648401540) (lf 92369177608216) (lf 918828891648401540) (lf 918828891648401540)) (lf 62126769446959) (lf 14832771277) (lf 2023635)) (node (node (lf 84023517546408279781031942) (lf 16107462768) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1396149973036711958) (lf 5839052823) (lf 17249018081)) (node (node (lf 319523) (lf 2031683) (lf 319523) (lf 319523)) (lf 68723839311925) (lf 1876069) (lf 3457321))) (node (node (node (lf 2617319431) (lf 3506533) (lf 2617319431) (lf 2617319431)) (lf 1925295) (lf 125907840311429) (lf 1957999)) (node (node (lf 7674638247921714299016) (lf 10940022812) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751783081) (lf 16040730831) (lf 16577781943)) (node (node (lf 153933305774088) (lf 16644374568) (lf 153933305774088) (lf 153933305774088)) (lf 9076653869361651826838) (lf 16846135515) (lf 3162371)) (node (node (lf 88255274414891845003001860) (lf 131956428636256) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 106115557138589) (lf 1062977070777794724) (lf 3473717))) (node (node (node (lf 1122313) (lf 3375473) (lf 1122313) (lf 1122313)) (lf 11611185293) (lf 963883583311200390) (lf 62129856946225)) (node (node (lf 1220629) (lf 286750) (lf 1220629) (lf 1220629)) (lf 7084346957107568115856) (lf 7583965201) (lf 16846119099)) (node (node (lf 10478020865789331144716) (lf 13087719478) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 136902151184553) (lf 14832853149) (lf 3293455)) (node (node (lf 30239724216359) (lf 2031723) (lf 30239724216359) (lf 30239724216359)) (lf 35738356211743) (lf 9076843046387410583718) (lf 3506497)))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 1335429) (lf 1335429)) (lf 6715398561535624495238) (lf 175926223028272) (lf 1007723)) (node (node (lf 756688309946753156) (lf 83572547584016) (lf 756688309946753156) (lf 756688309946753156)) (lf 12819226791) (lf 1794243) (lf 9445818464107209818288)) (node (node (lf 17044108140563) (lf 12885426211) (lf 17044108140563) (lf 17044108140563)) (lf 1387141674136010772) (lf 14698602707) (lf 16846282943)) (node (node (lf 4228112407) (lf 138551351017536) (lf 4228112407) (lf 4228112407)) (lf 16845889723) (lf 1576309353374924830) (lf 3490079))) (node (node (node (lf 9463472261) (lf 3375457) (lf 9463472261) (lf 9463472261)) (lf 8560118005452542083208) (lf 811075) (lf 139104396091621)) (node (node (lf 96216999387271) (lf 10201096216) (lf 96216999387271) (lf 96216999387271)) (lf 62125695672361) (lf 15906480325) (lf 2056371)) (node (node (lf 118209782145171) (lf 98967321215016) (lf 118209782145171) (lf 118209782145171)) (lf 101717107957911) (lf 1108003719927611542) (lf 17248821441)) (node (node (lf 1466531) (lf 123159664394326) (lf 1466531) (lf 1466531)) (lf 33538661785629) (lf 1603336999258325028) (lf 3195179))) (node (node (node (lf 4765048839) (lf 3424615) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 5839118407) (lf 13503516619794991923246)) (node (node (lf 1204243) (lf 105563585773596) (lf 1204243) (lf 1204243)) (lf 132504104607919) (lf 16040714383) (lf 141303956185273)) (node (node (lf 17044376608787) (lf 12080144436) (lf 17044376608787) (lf 17044376608787)) (lf 101717107974297) (lf 1810525) (lf 3252619)) (node (node (lf 125905692598437) (lf 15301697636) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472861) (lf 1612349146651181094) (lf 3408183))) (node (node (node (lf 13745036271621) (lf 3482023) (lf 13745036271621) (lf 13745036271621)) (lf 15906218125) (lf 5436383241) (lf 13577312605488510795824)) (node (node (lf 29139004497941) (lf 12214255646) (lf 29139004497941) (lf 29139004497941)) (lf 3691421747) (lf 123709085573265) (lf 1711436586065690684)) (node (node (lf 103914654638235) (lf 126456051843126) (lf 103914654638235) (lf 103914654638235)) (lf 9150449853405433594008) (lf 15101304989) (lf 3358995)) (node (node (lf 56627600613383) (lf 16644964464) (lf 56627600613383) (lf 56627600613383)) (lf 11732417495893935505438) (lf 136904835916005) (lf 3227973)))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 1597575) (lf 1597575)) (lf 26940786647049) (lf 106115691389089) (lf 2056427)) (node (node (lf 86321394720901) (lf 9664225296) (lf 86321394720901) (lf 86321394720901)) (lf 16040583343) (lf 5436448837) (lf 1007699)) (node (node (lf 30238650343447) (lf 14362001443) (lf 30238650343447) (lf 30238650343447)) (lf 846777897163571364) (lf 14161584277) (lf 140754267521214)) (node (node (lf 106113677893777) (lf 15033983072) (lf 106113677893777) (lf 106113677893777)) (lf 1548349) (lf 17248821457) (lf 3309861))) (node (node (node (lf 10000375941) (lf 3490145) (lf 10000375941) (lf 10000375941)) (lf 876589) (lf 1859779) (lf 139104396091565)) (node (node (lf 113261375774854) (lf 125354526933016) (lf 113261375774854) (lf 113261375774854)) (lf 35737416572945) (lf 8707854109071898083468) (lf 1126035161941164210)) (node (node (lf 963870386017198226) (lf 13087604776) (lf 963870386017198226) (lf 963870386017198226)) (lf 105015642841255) (lf 16711950551) (lf 141304224686305)) (node (node (lf 55528357437477) (lf 15772336214) (lf 55528357437477) (lf 55528357437477)) (lf 95507501207548606221221916) (lf 130307766132933) (lf 3326251))) (node (node (node (lf 13355786375) (lf 3178861) (lf 13355786375) (lf 13355786375)) (lf 4094009381) (lf 6912794631) (lf 16175194319)) (node (node (lf 82814444134824463330082835) (lf 123155772080156) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132503030833321) (lf 62128917192783) (lf 2056315)) (node (node (lf 10404369013426366930962) (lf 126455917625396) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 136902151184567) (lf 68725987057741) (lf 3326211)) (node (node (lf 125906229502117) (lf 138553766936676) (lf 125906229502117) (lf 125906229502117)) (lf 139100905906333) (lf 131407277777095) (lf 3522871))) (node (node (node (lf 22541666230281) (lf 3252619) (lf 22541666230281) (lf 22541666230281)) (lf 4228259887) (lf 180325276237832) (lf 132507192107241)) (node (node (lf 99516071190675) (lf 14362001438) (lf 99516071190675) (lf 99516071190675)) (lf 3691405331) (lf 132505178579089) (lf 139105067180253)) (node (node (lf 121506840682645) (lf 16644489270) (lf 121506840682645) (lf 121506840682645)) (lf 1531963) (lf 14832738461) (lf 3293463)) (node (lf 88858040197222780681601030) (lf 106115691372719) (lf 136904835915945) (lf 3293511)))) (node (node (node (node (lf 1089541) (lf 3490135) (lf 1089541) (lf 1089541)) (lf 1333091880732508168) (lf 9445602264933595545760) (lf 62129722662957)) (node (node (lf 112711552868493) (lf 16644177936) (lf 112711552868493) (lf 112711552868493)) (lf 35737416622121) (lf 7315497029) (lf 679987)) (node (node (lf 47832447000599) (lf 15302156388) (lf 47832447000599) (lf 47832447000599)) (lf 846777897163456660) (lf 120960373522580) (lf 17249050865)) (node (node (lf 1008894837687255184) (lf 15436636262) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 68723570860085) (lf 6913040483) (lf 3326247))) (node (node (node (lf 13221798021) (lf 3375461) (lf 13221798021) (lf 13221798021)) (lf 1417379) (lf 6778560517) (lf 130307497500845)) (node (node (lf 10035389090457605750792) (lf 131951596797976) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 91880723694654925561987088) (lf 5436465167) (lf 2023655)) (node (node (lf 1261021641035644936) (lf 126455112319016) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 7010591510958326464662) (lf 136354475983000) (lf 141303956250817)) (node (node (lf 55528894341157) (lf 125359358771296) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665309) (lf 1062977070778040516) (lf 3326257))) (node (node (node (lf 11208417415) (lf 3244399) (lf 11208417415) (lf 11208417415)) (lf 11879686309) (lf 127008023109831) (lf 16040911023)) (node (node (lf 10403111059) (lf 15771861020) (lf 10403111059) (lf 10403111059)) (lf 106114751733905) (lf 62128917192781) (lf 16980599003)) (node (node (lf 119859250946194) (lf 16644472884) (lf 119859250946194) (lf 119859250946194)) (lf 106115288703145) (lf 12839366271999406604316) (lf 3547567)) (node (node (lf 8412490009117514285188) (lf 16644882534) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1564735) (lf 127008828350631) (lf 3375425))) (node (node (node (lf 79790579942186610048679940) (lf 3375485) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3154436111) (lf 12175328519692063703106) (lf 132507192074417)) (node (node (lf 99516071190661) (lf 876574) (lf 99516071190661) (lf 99516071190661)) (lf 12550856883) (lf 1080987069898670224) (lf 1153060609606910140)) (node (node (lf 6936696433977169445004) (lf 117660629778496) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4228341811) (lf 6510305367) (lf 3473689)) (node (lf 96218610196615) (lf 12819292335) (lf 136905372803241) (lf 3424585))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100617059360903) (lf 1441187619047702576) (lf 893035)) (node (node (lf 684626317392527492) (lf 3506557) (lf 684626317392527492) (lf 684626317392527492)) (lf 12819243183) (lf 1695939) (lf 9445818464107210014928)) (node (node (lf 12147925125) (lf 11275624488) (lf 12147925125) (lf 12147925125)) (lf 1387141674136125476) (lf 1761491) (lf 17249034431)) (node (node (lf 2080595991) (lf 15772155968) (lf 2080595991) (lf 2080595991)) (lf 16845873339) (lf 6107619359) (lf 3391773))) (node (node (node (lf 2483200005) (lf 3342685) (lf 2483200005) (lf 2483200005)) (lf 6789194545579406164104) (lf 565315) (lf 110016382146554406048989228)) (node (node (lf 918828892453707908) (lf 98966247473176) (lf 918828892453707908) (lf 918828892453707908)) (lf 62125695688721) (lf 15906513101) (lf 2023603)) (node (node (lf 100615582834835) (lf 2031651) (lf 100615582834835) (lf 100615582834835)) (lf 1396146124410372118) (lf 1540278906820018198) (lf 17249018049)) (node (node (lf 811043) (lf 2031811) (lf 811043) (lf 811043)) (lf 35738221912093) (lf 59930162274341) (lf 3506473))) (node (node (node (lf 4764803079) (lf 3539301) (lf 4764803079) (lf 4764803079)) (lf 1532067) (lf 15369543813) (lf 62129856897103)) (node (node (lf 7674638256168252850316) (lf 92369446043676) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318524493969) (lf 14027448463) (lf 16577650871)) (node (node (lf 10268893333) (lf 138549740404776) (lf 10268893333) (lf 10268893333)) (lf 9076653868811560468630) (lf 14832853147) (lf 3187075)) (node (node (lf 88255274414894044026257412) (lf 16644833376) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139101174472885) (lf 1892455) (lf 3506485))) (node (node (node (lf 13745036271623) (lf 3408241) (lf 13745036271623) (lf 13745036271623)) (lf 15906218149) (lf 1035941177349128326) (lf 62129722499121)) (node (node (lf 15944596496403) (lf 1335326) (lf 15944596496403) (lf 15944596496403)) (lf 8855301943827497320616) (lf 62128917192721) (lf 2072701)) (node (node (lf 10478164998020038606868) (lf 117659958689846) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 136902151184537) (lf 139103053766813) (lf 3440913)) (node (node (lf 56628003282983) (lf 2031851) (lf 56628003282983) (lf 56628003282983)) (lf 35738356146207) (lf 9076870068535266164902) (lf 3522881)))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 1597573) (lf 1597573)) (lf 8486285992611741450374) (lf 175926223011888) (lf 1941739)) (node (node (lf 1155085) (lf 9663922192) (lf 1155085) (lf 1155085)) (lf 11745419407) (lf 1925339) (lf 9445818464106941382832)) (node (node (lf 30238247673875) (lf 12886237248) (lf 30238247673875) (lf 30238247673875)) (lf 103916265447589) (lf 14430134419) (lf 140754267586798)) (node (node (lf 4228112399) (lf 14362001475) (lf 4228112399) (lf 4228112399)) (lf 12550824091) (lf 1843297) (lf 3522847))) (node (node (node (lf 10000343173) (lf 3408225) (lf 10000343173) (lf 10000343173)) (lf 8560118009301034123400) (lf 1614019) (lf 132507057823949)) (node (node (lf 113809185431687) (lf 13087473688) (lf 113809185431687) (lf 113809185431687)) (lf 35737416605713) (lf 13758931085) (lf 1859795)) (node (node (lf 118209782145159) (lf 100066832859176) (lf 118209782145159) (lf 118209782145159)) (lf 105015777091751) (lf 1843415) (lf 141304224751857)) (node (node (lf 1859747) (lf 125358687682646) (lf 1859747) (lf 1859747)) (lf 68723570810925) (lf 1603340847750348836) (lf 3244331))) (node (node (node (lf 9597689991) (lf 3457383) (lf 9597689991) (lf 9597689991)) (lf 3288703013) (lf 6912860231) (lf 16175194343)) (node (node (lf 1543675923) (lf 10469531676) (lf 1543675923) (lf 1543675923)) (lf 132503030849681) (lf 1712209) (lf 17249018041)) (node (node (lf 32437673631771) (lf 13087703092) (lf 32437673631771) (lf 32437673631771)) (lf 136901614297269) (lf 68725987057755) (lf 3260675)) (node (node (lf 99517145063557) (lf 15772450916) (lf 99517145063557) (lf 99517145063557)) (lf 103915996946589) (lf 1612345298024710182) (lf 3424567))) (node (node (node (lf 22541666164741) (lf 3506545) (lf 22541666164741) (lf 22541666164741)) (lf 8707709976289488437388) (lf 180325276237892) (lf 13577312605488510795824)) (node (node (lf 29138736029701) (lf 12885426206) (lf 29138736029701) (lf 29138736029701)) (lf 3959857203) (lf 132505178595473) (lf 1711436586065559612)) (node (node (lf 121506840682651) (lf 12214689846) (lf 121506840682651) (lf 121506840682651)) (lf 9150418326558640242840) (lf 123709890863261) (lf 3522835)) (node (node (lf 30239724199943) (lf 138554572243056) (lf 30239724199943) (lf 30239724199943)) (lf 11732412989545260630046) (lf 128108608659625) (lf 3293509)))) (node (node (node (node (lf 1335443) (lf 3408215) (lf 1335443) (lf 1335443)) (lf 10920688686960707141640) (lf 141300197744817) (lf 1941613)) (node (node (lf 112709673787525) (lf 117657408552976) (lf 112709673787525) (lf 112709673787525)) (lf 16040452239) (lf 6241787981) (lf 1007667)) (node (node (lf 47830836387863) (lf 14362632278) (lf 47830836387863) (lf 47830836387863)) (lf 846777897163571348) (lf 1810629) (lf 140753999085758)) (node (node (lf 123705863938193) (lf 15301640259) (lf 123705863938193) (lf 123705863938193)) (lf 35738222026805) (lf 15101206689) (lf 3211559))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (lf 876591) (lf 1613893) (lf 132507057627309)) (node (node (lf 1187857) (lf 126454038577176) (lf 1187857) (lf 1187857)) (lf 62126769446953) (lf 1695823) (lf 2040055)) (node (node (lf 1253401) (lf 117659019165736) (lf 1253401) (lf 1253401)) (lf 105015642841239) (lf 2040033) (lf 141304224686273)) (node (node (lf 29139809902597) (lf 131955757547606) (lf 29139809902597) (lf 29139809902597)) (lf 106115557187765) (lf 130307766132901) (lf 3391789))) (node (node (node (lf 10134610055) (lf 3309933) (lf 10134610055) (lf 10134610055)) (lf 7315234853) (lf 56630687948871) (lf 16175194287)) (node (node (lf 10134659219) (lf 125354795368476) (lf 10134659219) (lf 10134659219)) (lf 106114751766673) (lf 6510223437) (lf 8389615707)) (node (node (lf 10404369013426501148690) (lf 12080472116) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 101717107875993) (lf 53332555702301) (lf 3350935)) (node (node (lf 125905692565637) (lf 15435915366) (lf 125905692565637) (lf 125905692565637)) (lf 7084401006900703232156) (lf 131407277777063) (lf 3178813))) (node (node (node (lf 1677860873) (lf 3449251) (lf 1677860873) (lf 1677860873)) (lf 3288719375) (lf 180325276221448) (lf 141303419363565)) (node (node (lf 10537312403) (lf 15033171998) (lf 10537312403) (lf 10537312403)) (lf 12282405043) (lf 132506252353681) (lf 139105067180221)) (node (node (lf 121506840682637) (lf 138550679928886) (lf 121506840682637) (lf 121506840682637)) (lf 4228358203) (lf 16980353181) (lf 3375385)) (node (lf 88859811084653856798556166) (lf 12953575607) (lf 136905372803301) (lf 3342663)))) (node (node (node (node (lf 1409359877) (lf 3539287) (lf 1409359877) (lf 1409359877)) (lf 1333091880732491784) (lf 9445602264933595480224) (lf 68727060930637)) (node (node (lf 112710479093893) (lf 85772107743256) (lf 112710479093893) (lf 112710479093893)) (lf 26941189333009) (lf 7315628109) (lf 1666398938913718322)) (node (node (lf 47832446984211) (lf 15436374118) (lf 47832446984211) (lf 47832446984211)) (lf 1499191) (lf 1761367) (lf 17249050849)) (node (node (lf 1008911880453062808) (lf 1597547) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 68723570860061) (lf 106993846205060452603936802) (lf 3375401))) (node (node (node (lf 7231862348606289805445) (lf 3391845) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532077) (lf 11953940561512599404548) (lf 8855504637150434525356)) (node (node (lf 10035389090457605734408) (lf 16644243480) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 91882494649641645491191848) (lf 647239) (lf 2023639)) (node (node (lf 153933305790484) (lf 11275165736) (lf 153933305790484) (lf 153933305790484)) (lf 9076653869361651925158) (lf 761947) (lf 141303956119745)) (node (node (lf 55528894275589) (lf 126458870415456) (lf 55528894275589) (lf 55528894275589)) (lf 139100906021045) (lf 1062977070778040484) (lf 3375413))) (node (node (node (lf 13355901063) (lf 3285391) (lf 13355901063) (lf 13355901063)) (lf 12685025453) (lf 118211393151111) (lf 131407143362735)) (node (node (lf 12013723795) (lf 131951865233436) (lf 12013723795) (lf 12013723795)) (lf 132504104607913) (lf 53331750395921) (lf 16980598971)) (node (node (lf 1286173) (lf 138550545711156) (lf 1286173) (lf 1286173)) (lf 136902151184565) (lf 12839492372788972978204) (lf 3383707)) (node (node (lf 8412526037914533249156) (lf 138553901154406) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 35738356244535) (lf 131407143297191) (lf 3408193))) (node (node (node (lf 92918464454791) (lf 3391869) (lf 92918464454791) (lf 92918464454791)) (lf 7449468967) (lf 1695949) (lf 141303419363505)) (node (node (lf 12147957909) (lf 1925150) (lf 12147957909) (lf 12147957909)) (lf 12282388627) (lf 1080987069898653840) (lf 1153060609606779068)) (node (node (lf 8117288054694580748428) (lf 123158187999296) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4228341787) (lf 6510305311) (lf 3490073)) (node (lf 127005338443943) (lf 864796144299327662) (lf 1080992019110461608) (lf 3457353))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23824f9c3e50811 0xe541d187010aee 0xcf4353834493eb 0x1dec43b8830867b) (w 0x27de17b8340868b 0x27e608081cf0639 0x27ee1f983f90495 0x219c41fc881107d)) (q (w 0x29625780a493fb 0x1fe44ffc88b1029 0x280e44587ca9403 0x4fc1928a058eee) (w 0x220443f4a0785da 0x1a505c82f1413 0x178a506c06900de 0x572507c6a70d62))) (q (q (w 0x5fe0bf8185070a 0xc921c2c9ff0eed 0x284e0908a1185da 0x219a50ac6db0df5) (w 0x3b41844a179412 0x286e34e83a31433 0x25fa50ec71b1429 0x263250fc7330e62)) (q (w 0x1cfe50f89c90e7e 0x172a510c6a10df5 0x22043c34a238b3a 0x1b6c39086fe8f0f) (w 0x289e44087de944b 0x28a6393871b1319 0x1bfa515c87b100d 0xf1c5124a2d8db6)))) (q (q (q (w 0x28c6445882c945f 0x1a7e3af88730d3d 0x1c7c36d83d10dfd 0x1f0e43b87c290e7) (w 0x28a44f887211315 0x213c436881a9467 0x28de50187be946b 0x1f9441ac8371069)) (q (w 0x28ee51387c09473 0x28f63ac87c10615 0x92a51fc6db0df9 0x6a40e481d1139e) (w 0x290e38f8a2c9483 0x1f72522c88b10f9 0x7241254a479406 0x292e07f88c89493))) (q (q (w 0xc8a526c2d10495 0x185c3804a4f8f96 0x222c4324a518a9a 0x18b43814a539092) (w 0x1dd63a9877494ab 0x103252bc6ad0df9 0x1d6c3c44a59948e 0x1e264fe86728eb7)) (q (w 0x11f43d9882b1019 0x195c1254a5b8472 0xbec18b4a5d8c22 0x3e400d4a5f81f2) (w 0x298e1e386fe94c3 0x1ed611c87570f69 0xd02532c6c10681 0x1a6c2d64a6785fe))))) (q (q (q (q (w 0x29ae1e986fe94d3 0x292a536c3dd0819 0x9741254a4b81f6 0x29c644087c094df) (w 0x269e49489a70035 0x15e62bc86330e05 0x179a539c8370f8d 0xcf253ac2030d8a)) (q (w 0xfec1254a7783f6 0x29e651d840e87f7 0x29ee35b871b0da5 0x1c0a53ec3610da5) (w 0x222c4244a7f8c2e 0x1a1a541c83d1503 0x1acc1a14a858c5a 0x1b041a146a58d4a))) (q (q (w 0x1ece3d98238950f 0x290a3a9c24d0ea6 0x8141174a898ad6 0x2a362b88a6a9517) (w 0x23ce47388f30035 0x1022547c6c70685 0x1f2c1934a91948e 0x1f0c4414a938ebe)) (q (w 0x2a5643b88828f87 0x298254bc7c30ddd 0x29e41864a61820e 0x22a254cc1b9056e) (w 0x252254dc8a7069e 0x2a6e54d835b06c6 0x21fa54ec7dd0811 0x2a7e2048a27944e)))) (q (q (q (w 0x2a863e088810f41 0x2a8e3d188770fc1 0x1ad2552c4ad0c81 0x160c4504aa78dca) (w 0x206643b88189553 0x20c4555c8770ff9 0x1c3a557c475155b 0x21dc3e74ab18db6)) (q (w 0x2ace03c888c8f9f 0x1ebc55ac8750e95 0x99c3204ab7800e 0x92a55cc5bd0b82) (w 0x21dc3d14abb87a2 0x147255ec8690f47 0xefc55d4abf8a9a 0x1c55a88089577))) (q (q (w 0x282c3774ab588fa 0x28c43e54ac18b26 0x292652483189463 0x22c2561c4471571) (w 0xbb41834ac59552 0x2b2634985aa958f 0x2b12565c2f70631 0xbe41254ac58a62)) (q (w 0x2b3e1768322959b 0x2b461e083d50495 0x1d52569c1b90b59 0xbec07147558eae) (w 0x9843428aa48eaf 0x7442df82310b82 0xbf435a468586c2 0x2b564ff887c954b)))))) (q (q (q (q (q (w 0x1f4c40ec8371039 0x2b660dc821895af 0x164a56dc2fd0495 0x2b7e3758add9416) (w 0x1022570c3f10839 0xe5420f4ae39472 0x2a7e54f86ee95cb 0x164a573ca3b0811)) (q (w 0x18dc2484ae989c2 0x10c434786890986 0x24042c189b695d7 0x1a3c130868695db) (w 0x8341b283fe95df 0x1c5c371828d065e 0x1840d586d30e1e 0xcbe2ef85db0d72))) (q (q (w 0x1bb2578c6e30495 0xe942078af3944e 0x2bde56b832695eb 0x103a57cc58311dd) (w 0x160c4754afb8536 0x2bf62c1890091d7 0x1e9c57fc8371001 0x138410e84751603)) (q (w 0x19943764b03856e 0x1e063ae87808ccb 0x186457a4b05828a 0x1d2c0034b07856e) (w 0x1d7c5274b098e9a 0xa34142841a949f 0x2c3603d8b029617 0x2c3e49d898113a2)))) (q (q (q (w 0x50a588c3950ddd 0x14345534b1380ea 0x2c5603d8472954f 0x1baa58bc10b027d) (w 0x2b6c1a04b19893a 0xc5258dc1ab0412 0x1d743d44b1d85ee 0x1f563ae87d48f53)) (q (w 0x27e458fc2fb0035 0x7fc1254b21862e 0x2c9627084749647 0x1d743e44b2780f6) (w 0x2ade55b82389653 0x164a595c34f1595 0x1ebc11c4aad955a 0x2cb634985a88f5f))) (q (q (w 0x92a404c80908f9 0xef41254b2f876e 0xd845908b31879e 0xc5c0e78b1e9643) (w 0x289c3794b1f863a 0x1ab41c38a489667 0x1ec4a14a498c2a 0x21b44354b3589c2)) (q (w 0x19cc59bc83310d7 0x2ab45924b398b26 0x1c8c4f74b3b89c2 0x22043bc4b3d8e36) (w 0x20fc3fd4b3f8f82 0x2d0e15b8ad89683 0x1f9c339875d10e1 0x2d1601d83168ebb))))) (q (q (q (q (w 0x1ffa5a3c263062d 0x2d263be87ff90da 0xd3c58e4b4b828a 0x2d3e3f0840c969b) (w 0x2d4603d80771121 0x2d2e03d8b4b1649 0x5145a9c3450b25 0x1d343a58a0c96ab)) (q (w 0x1d361a789f68e97 0xca2506c63b0b7d 0x28140a14b57822a 0x1d1c3a2800696b3) (w 0x1d1e43687a48e8b 0x2bdc2934b5b8efa 0x2d7608e82ed15ef 0x832578c61515e1))) (q (q (w 0x50a590c1ab1642 0x21dc3bd4b5f8232 0x4fc5b0c7e10ef7 0xca25b2c40d16c7) (w 0x1b6c3884b6787ca 0x25f41aa896696d3 0x2db608b88ec96d7 0x26da5b7c43108c9)) (q (w 0x2dba5b8c937161a 0x2cfc1854b738a62 0x5125bbc14516eb 0x160c4764b7980e2) (w 0x1ae42ef8ab096f7 0x2dc65b8897c96fb 0x14745bfc43708e1 0x2e0e2c188e89703)))) (q (q (q (w 0x2df25c2c4e1136d 0xcc00d4b7d8e36 0x8c435982fb0a3a 0x2c7c0e4825f0632) (w 0x142c00d4b8794c2 0x298418c86b5039e 0x2c842bd8b87159a 0x119423f84890916)) (q (w 0xd8458f8a490a62 0x176c35c820303fe 0x6ac0308a610bba 0x2e0c49b4a498862) (w 0x163c5248531159b 0x1a741934b1f96fa 0x1b3c38b4b218a4e 0x17025c3c5df0d72))) (q (q (w 0xa345c34b89888e 0x2e2e34e8526970f 0x2c863e588151641 0x1ddc5c6c07b0285) (w 0x474590875f171f 0x1b4c393872316e2 0x78c35c844b170e 0x2df45248ac50bb6)) (q (w 0x259a58fcb1f0b1e 0x82458f8b8796f6 0x2d840a14b1f8a62 0x1ec5c9c40f1723) (w 0x85e5518216972b 0x92c1c383810e31 0x98c29884650916 0xd3c17b8b2b062e))))))) (q (q (q (q (q (q (w 0x29845248b1f041a 0x6ac2c786b90862 0x11965be85df00c2 0xf6258fc11d1641) (w 0x2b7a5cbc26b070e 0x3bc0a24adf8ab2 0x2e6e0dc821a9733 0x2dba5ceca91159d)) (q (w 0x1940644b9f80c2 0x2e8e04c80c69743 0x21fc18486970ddd 0x20bc3e0c7590f82) (w 0x2e9e22e8b86974b 0x2e7a5d4c28f0169 0x2e9e5d38b9f8a62 0x2e125cec3a51739))) (q (q (w 0x20bc2c98b1f08ba 0x21f443f875f0eb2 0x2c3a3acc44b0dde 0x8c44a185bf0c32) (w 0x6c410a829b0c2e 0xc1c20786ed00ca 0x1efc3ee887d0286 0x474590875f0eee)) (q (w 0x2bc243fc3a505da 0x11f40ff880d0ea6 0x263c48a89b316e2 0x15542a786cf10fe) (w 0xf7c38c86d50eb2 0x1c8c5ce83dd07c6 0x78c0d586b90896 0x2b142ee85df0bb6)))) (q (q (q (w 0x2e7c22e84b7074a 0x29cc1844753974e 0x160c48247598efe 0x29ce29889bb10ff) (w 0x2ad23a9cb7d0ea6 0x164c077806b0aaa 0x20b4270813f0286 0x1604590875f0eee)) (q (w 0x2d7408e857d0a0a 0x243456281e30896 0x2df44c6898512f2 0x2436298897c8ebf) (w 0x1d4c39189890ebe 0x50a3a9c727174e 0x2be44be475f9692 0x23a2587c5310e4e))) (q (q (w 0x2dc42c18aed161a 0x512586c40103c6 0x39428e4b1f80f6 0x1ec5cd4b718612) (w 0x112c3918b0c96fb 0x1ad2586cac508ba 0x25425c2c50b05fe 0x2c345874b9d91d6)) (q (w 0x80c3a98b9c961b 0xcbc22e8465161a 0x1d4e582883888cb 0x11945b94b0581ca) (w 0x13e2232c53b00c2 0x64c06080c90136 0x2c3651c85928327 0x222c3cf4b0f881a))))) (q (q (q (q (w 0xc1a3e5c7cb16e7 0x18643754ae795ce 0xe441c786b4973b 0x18841d786ec974f) (w 0x11f451588289757 0xad4207458d8b1a 0xcac56b85269457 0x2cbe1e18b2e975b)) (q (w 0x26f25d7c26307b1 0x1bb430b86190b7e 0xe94590888b10fa 0x26b44a9897f023a) (w 0x27125d8c8b312d2 0x14dc4e44bb38a6e 0x28de51b8308976b 0x2ede2068a470651))) (q (q (w 0x50a5dcc34f0da5 0x1e963d2886d0efa 0xadc03d8bbb843a 0x1c8c4e2872712fe) (w 0x11940f1853b1166 0x23da5dec32f0e4a 0x26b45de8bbf822e 0x1c9429d88b308ba)) (q (w 0x2e7e5cf8465065e 0x103a5b1cb63081d 0x6c45d84bbd8756 0xbb45ae83070d2a) (w 0x1efc4bf8953074a 0x22cc08e8b211116 0x14ec5248969135a 0x17742ed844b03c6)))) (q (q (q (w 0x272439189c50e4e 0x2e7c49c82030e36 0x14c4232832f0e4a 0x1776445883c865f) (w 0xc2c524c69b0b55 0x21dc3e488411643 0x1f2644488830fd2 0x2d7634784a70d11)) (q (w 0x2d5e08a8b5916ad 0x8745cfcb5b0289 0x1ec10e4bb180f6 0x5c00981329783) (w 0x149c34c85ca9787 0x10741658b2e978b 0xb5c4fd4bc78842 0xc525e4c41d0846))) (q (q (w 0x98437e86ad04ba 0x2f3627284749797 0x53e0a7815114b5 0x1ae42f685a10bc9) (w 0x2c004813282a3 0xbec17b8134979f 0x77c0ee8263062e 0x61209acbcf1786)) (q (w 0x19741254bd18132 0xa2c12f82e897a7 0x21025eac421083a 0x2f5e3768a95952a) (w 0x2d1617b8b451699 0x92a5ecc12d134d 0x21225edc3b90792 0x18642e686ed148a)))))) (q (q (q (q (q (w 0x28d42934a458b3a 0x45c4774bdd8ba2 0xbe40ee831497bf 0x6642114be1847e) (w 0x11d45a4813c97c7 0x17c03083429693 0x2f9e5a0847297cb 0x29825f4c6990b9d)) (q (w 0x16842f14a618862 0x2fb643b886897d7 0x21362e6884d0cd6 0x2f6a5f7c2cd0841) (w 0x2fc6210842307ea 0xb341258bdb15c1 0xc62570cbf105b2 0x21dc4204bf381fe))) (q (q (w 0x21de41b88449083 0x213a5fac6170df9 0x2dcc424484f90da 0x2dce30c86ec9093) (w 0xcfa5fbc44b0bd1 0x2fe61fb87110bae 0x210a5fdc46d0b5d 0xe045d7484390da)) (q (w 0x1ff25d7c319062e 0x2fb633987fd97da 0xa142104bfd88ee 0xfd416c824a97ff) (w 0x300620e842307e2 0x149a601c209067d 0xfc41254be997d2 0x301e2b58702980b)))) (q (q (q (w 0x302636083f7067d 0x302e01780310639 0x26da606c62d0df9 0x177440a4c0f88a2) (w 0x20561438a6e8bbb 0x2052537c0550bc9 0x108c18b831d05f2 0x20dc40084749823)) (q (w 0x304e01985c09003 0xc5260ac6a90e21 0x10dc23b4c178d62 0x306e27284769833) (w 0x1c4260ec6b10631 0x1d540034c1f8516 0x308635e85e28eab 0x11da611c2610b85))) (q (q (w 0xb345974c2580f2 0xfd45ff833e984f 0x30a6105834297ff 0x108c21083f5165d) (w 0x30b622885d09857 0xf621fdc3fd07f5 0x76418c4c2f8486 0x30ce148833e9863)) (q (w 0x1b0436d83fd0e22 0x30de3fe8474986b 0x300a61cc59d0b99 0x2d1c18c4c038d8a) (w 0xadc15a889a968f 0x1f9e3f487e69877 0x61261ec3fb13ed 0x16742e74c3f806e))))) (q (q (q (q (w 0x9741734c4188a2 0x30f63608c3c9887 0x31161fb86c113ed 0x311e17b8c351575) (w 0x1dfa624caf10e21 0x17419f487790ee 0x2236272888c9897 0x92a626c28b15e1)) (q (w 0xf6a627c3cb0776 0x1c421edc23b0486 0x16842f04c518d5a 0x315613085be98a7) (w 0x102e30c8b330815 0x2bc23c7c7e90f1d 0x315e38b87130cae 0x31664ef83ab11b1))) (q (q (w 0xc9462dc3dd0e25 0x300262ec6970daa 0x108a613cc2b184e 0x170a615c3c305b2) (w 0x318637d8c5f8d52 0x3044356860f0df9 0x30461e3841d062e 0x1c5638a86a10e2d)) (q (w 0x1c5e01b826503b9 0x2ea2052c0390149 0x6a438b405980b2 0xc060d683008e2f) (w 0x119a330c6110cc1 0x10d42d144678862 0x112621784488b47 0x842106c1ab0419)))) (q (q (q (w 0x6ac10742118356 0x18fe307863e841f 0x190a320c60f0c81 0x6a40ee46438c1e) (w 0x76e0d481da83bb 0x7820efc1a903bd 0x1aec3a641e18352 0x2ea635d8bb88e9b)) (q (w 0x31125cbc6f7172d 0x6a440a4bb98692 0x18ae303862a902b 0x189a314c6070c51) (w 0x6940fa46278c0e 0x7e60d281f883eb 0x10fa0fbc1a503ed 0x10a422d443f884e))) (q (q (w 0x7060d181c088b7 0x1932325c6090c95 0x182c2cf464d8c12 0x70e0d181c28b3f) (w 0x7120e3c1a3038d 0xd3c5a241c58346 0x2f2e1e88bca968b 0x2baa58dc6c51635)) (q (w 0x91c5f04aeb8482 0x2f863608bf8848f 0x1a3a8c751000d 0x1d3c00347498e92) (w 0x1d3e3b680d4800f 0x8e206ac76f01a9 0x1eb411c476d8f56 0x8e63d882388edf)))))))) (q (q (q (q (q (q (q (w 0x11f212dc7b704b5 0x201c23e47ab900a 0x1ec6405847c8f5b 0x11f23dbc80d08f9) (w 0x2044250447d901e 0x167e41d859e8943 0x96a3a7c88b0e9d 0x2204250425b9102)) (q (w 0x1da643687688943 0x1e323bfc8370efd 0x1fa43c5478d906e 0x1dae3f4876a8f17) (w 0x1db206ac7e901a9 0x21e43d5476d90f2 0x1d2643d87488f57 0x1eb23b7c87b0edd))) (q (q (w 0x21d43c947ad90f6 0x1e6643a87988f27 0x1fca3f4c8750fd9 0x217c00347ed90ea) (w 0x8e642f8238800f 0x1d923d8c85f0f61 0x20ac3b947659056 0x1e1641587848ee7)) (q (w 0x1fd23f7c82b0fdd 0x20ac3a847f39056 0x1ede41587b68ea3 0x1d8a3cec7db0f39) (w 0x1f6c3de47638fb6 0x121e243801a8f7b 0x6a219c4330035 0x267c00d442f885e)))) (q (q (q (w 0x1096212801a8fb7 0x6a218c4310035 0x120400d4435886a 0x1236246801a8903) (w 0x6a3fac9350035 0x25ec00d48059332 0x202e4d5801a900f 0x6a406c9a30035)) (q (w 0x259400d480f9322 0x20ae4ce801a9023 0x6a41bc8af0035 0x253c00d483b932a) (w 0x6e468801a90bf 0x124200cc0190921 0x3c248486d9226 0x5600a8490801f))) (q (q (w 0x168a248c92310d9 0x24843ed45a3835e 0x109648884248fb7 0x167a21ac1af0869) (w 0x241c3fa41a7834e 0x1fd648e88048b3f 0x202a402c90f100d 0x249440648079256)) (q (w 0x203648b880e9017 0x20aa407c90b1021 0x228c41b4811923e 0x20de48d883a9057) (w 0x6a41dc90910bd 0x2c6c19e401b918a 0x1a162fd868490bf 0x16ba436c1b91641))))) (q (q (q (q (w 0x29a418348758372 0xe9447148798372 0xbbc55b487b8746 0x20fc43c488185e2) (w 0x644d3487994e2 0x222e4f3800f002a 0x1a4c3ef883f0b55 0x6e430c8b07081e)) (q (w 0x4a409389a6915f 0x2104524830691a3 0x1bb444488831652 0xc92488c1b90c32) (w 0x1792489c3e50242 0x248e10189218d8a 0x24ae31784f10d0d 0x18fc49ac26b0dfd))) (q (q (w 0x2d1c1ec8316929f 0x29924b2c6ad0dc6 0xa541ff497b87f6 0x264636d8ab10e26) (w 0x10e404884db0941 0x1eda048c6230ab6 0x244a250c5890b0e 0x253c37d44db85da)) (q (w 0x26560a6874e929f 0x266632785f3141d 0x139c10f8abd0ce5 0x97c626499d80ea) (w 0x267615c899c933f 0x1a4c3e288430b55 0x18640dc8911060e 0x26ae2bb87029347)))) (q (q (q (w 0x27d2534c1151205 0x29e41834b078c2e 0xb2c16b8c0494f3 0x108258dc423083a) (w 0x15dc37f4b2187ea 0x301621b851c97f3 0x22be15b83a5115d 0x244648886971345)) (q (w 0xc524d1c395081d 0x91c17c8c458076 0x2f2c143824b048f 0x2f2e6088423083a) (w 0x1f8c43584e10ce5 0x304615b8619081e 0x28242d586930dd5 0x138423b4c4d907e))) (q (q (w 0x2ab6556847698c7 0x20e42d387a9043d 0xadc5748aad1672 0x18fa632c4e100f6) (w 0x31a62588c6784ce 0x1a9c37e86ff062a 0x7b455b4c6b8d42 0x1b6c3894c6d83ce)) (q (w 0x31c6322866a98df 0x7725e5c3c71795 0xc5418b803b04ce 0x31ce38186ff0d5a) (w 0x91e17c8247062d 0xb5e16b82cb0495 0x11f263ac10f1611 0x19a263bc4d509ba)))))) (q (q (q (q (q (w 0x7ac61c4c798c36 0x164c528867298f7 0x50c190821c94a3 0x31fe322870e98fb) (w 0x19aa640c2b7081d 0x862641c6070c12 0x21c20d1c1a50346 0xb5c44e41a58f02)) (q (w 0x31f2642c92913ce 0x18aa63ec7a90f02 0x1d52643c7b710ae 0xbd41924c898232) (w 0x31ba646c10f1917 0xfdc4764c8f8d7e 0x324e1a48b1c9923 0x19c264ac4b10c7d))) (q (q (w 0x1a741924c978c8a 0x3940d8831a9933 0x327636f86fe9937 0x1dec0a28c9b043d) (w 0x1c3b84c9f8f46 0x328608a8142800f 0x328e08780e7027d 0xf8c63e874b0f5d)) (q (w 0x103c1d3840d07be 0x328c3d481a30fce 0x7ac2e7474b8f02 0x329e25886fe994b) (w 0x1bfc25885631115 0x50a654c6db147e 0x32b63c08cab94d2 0x32b441c887114a1)))) (q (q (q (w 0x32be36d807b09c2 0x327c418886914a1 0xbdc36d807b09c2 0x1d42657ccaf12ea) (w 0x644024cb181ce 0x19ca659c00f002a 0x138423b821f0b4e 0x21ac4e98cb580f6)) (q (w 0x1f843f187a31556 0xe541e3898b081e 0x7a41934caf995e 0x32e63908c6e996f) (w 0xd0265dc0990181 0x46463a4cbd8692 0x32fe0728abe98eb 0x11dc0a28593086e))) (q (q (w 0x1ad2660c07b09c2 0x6544474cc385f6 0x331e08a8324998b 0x328c0a180eb1911) (w 0x302c0444c89828a 0x31c062841500a2 0x131426484cd0a5a 0x15cc31f826d1562)) (q (w 0x289451f8c8f1952 0xf1c2838a330d7e 0xadc4dc898b113a 0x1b9c657829b0572) (w 0x10563318213026e 0x265c4d486190b51 0x27a2657c427085a 0x3326303860d0dda))))) (q (q (q (q (w 0x1db41dac7d70769 0x1ed463b47d786f6 0x1bac2c986d706f6 0x8e43ec437b8de6) (w 0x1f5a1f6c37707da 0x1f5e37986eb0c1a 0x147425780390891 0x1baa665c105030a)) (q (w 0xdee1bd8ccd8c1a 0xdee1bd86670b25 0xe7c333c6d90ddd 0x334635f8718999f) (w 0x334e1e285071995 0x1e0455588351981 0x1f5c4448883110e 0x274c30c89270606))) (q (q (w 0x141c15b82ad0542 0x59c01180928faf 0x1d8c3da839f02d2 0x240c2bf814f18ee) (w 0x222426a84dd0f16 0x2794493837b0b26 0xab415082b9134a 0x2ee408c89748127)) (q (w 0x50c073810b1612 0x8540dd87af028a 0x1e045048c4d199e 0x1f5c0498839105e) (w 0x26e44d289e5124e 0x10544f889d30c32 0xadc4c582ad0542 0x23840ca8cd28127)))) (q (q (q (w 0x262c049854d0ab2 0x26e415c82b7113a 0x2ce2049c41513e2 0x4bc5ec414f89c2) (w 0x274c30c814e82d3 0x53e049841513e2 0x10dc03d84e117f9 0x238428381050a3a)) (q (w 0x24c0a7854d0ab2 0x274c4dc89f10c32 0x1c8451f4093882a 0x8560898ab4829f) (w 0xc7418d82f706e1 0x50c024821a86f7 0x10563d4878100d2 0x204a26ac0290b5d))) (q (q (w 0x94c31447638f56 0xbdc1a483168c53 0x204e38e8ab08faf 0x16aa443c0290289) (w 0xf0c62b4ab58c16 0x1cac1a483f70836 0x85610a858c97b3 0xb0e16187bd08f9)) (q (w 0x1ef613a82730651 0x1bca5fec6071999 0x33363128cc184a2 0x1a32669c39b0ccd) (w 0x2cb43754cd58c9e 0x3ca66bc623092a 0x6c41bd4007800e 0x336e02585ce99b3))))))) (q (q (q (q (q (q (w 0x30e613c82731871 0x337625f84c10b95 0x1f5a443c06f110d 0x12466d4cdf878e) (w 0x3386327868e99b7 0x157a26ac1bb09a9 0x1ec4584882501ce 0x1ab437f4ce39012)) (q (w 0x339e1e38ce58636 0x181c31487b510b1 0x33a624f85a88c53 0x1472675c64f0e29) (w 0x181c55a4ced8a0e 0x189412886ec956b 0x33c659686ec99df 0x11d265ec2f71979))) (q (q (w 0x33c0034cf389a2 0x33de01e842e99eb 0x1dbc3ba83e10249 0x7e420487970f36) (w 0x16b42d7859d0dd2 0xc03788870436 0xf842044003956a 0x1ba420441258736)) (q (w 0x9dc0c847758642 0x2b24677427784ea 0x18d40ee4cef8c4a 0x105464d814499f3) (w 0x2d7a20ac78100d2 0x9c10d4b5f80d2 0x6400a87f49937 0x94c6604cfb801e)))) (q (q (q (w 0x6ec037821e9983 0x5140248cf499fb 0x68e0d1821d0286 0x87a67fc6c71979) (w 0x33625adc14516b6 0x33660a2821f01ca 0x340628381050a39 0x68a67bc1a919ed)) (q (w 0x1e043d48d0399fa 0x1e043d48cd89a0b 0x32ca66cc213026e 0xf9c2064cb3930e) (w 0x342608a83269a0f 0x28fa685c6551561 0x92a686c3d10c6a 0x1c745164d0f848e))) (q (q (w 0x1edc42b86269a23 0x116c3f6880890af 0x344e1a281428fdb 0x345614e82a90f65) (w 0x345e32982090bc5 0xfdc5ec82d918ad 0x20325ecc72b0d82 0x26d400c800f002a)) (q (w 0x1c0d880029a33 0x10541bd829d0552 0x84c181813719b2 0x1fec41f87a90fce) (w 0x1e040a18145019e 0x12dc23340039006 0xd1c2c682070412 0x2cc420483fd031a))))) (q (q (q (q (w 0x42c2968003072a 0x200c3f387810286 0xbdc363859108ee 0x1ec2a785550ab2) (w 0x1dec3d18d028007 0xa20ac40f0fc2 0x279c4f289271252 0x10dc4ba898b134a)) (q (w 0x238408285071a02 0x274c4dc854d0ab2 0x221c06780f28007 0x1ec5568143028a) (w 0x20e43c0830302be 0x28246698d150ee6 0x249c4f28593105e 0xfbc2c28a5a8ee7))) (q (q (w 0x1bbc20486230dae 0x1dcc47083ab0de6 0x282466982390fb2 0x164c41c882f0fce) (w 0xa744d289e5124e 0x289c09248878552 0x336652d858d19a6 0x340e66c857f1205)) (q (w 0x27944938d1b89ae 0x12e4154829d134a 0x347e4e98d1d910e 0x33f41d5807b0345) (w 0x1f9c3c087a9081e 0x269418185931072 0xfbe3ec83ee9a43 0x327c52d87e11a0d)))) (q (q (q (w 0xc0c20a839b0752 0x15fc4d289e5124e 0x12e417b815f1206 0x1f8220ac9751a42) (w 0x23841d5840f193e 0x348403d84d7082a 0x25d417b89d31a3e 0x1f664438d20882b)) (q (w 0x33f436b80cf0429 0x1e8c3778143028a 0x1f7c3f08a090ef6 0x3474207807b09ae) (w 0x10541ca87d90972 0x274c4d289e5124e 0x1034551821c842b 0x262c0018214882b))) (q (q (w 0x13543ba821a8007 0x50c0a28cf50376 0x1e043d4883f16be 0x11dc40187fb0fce) (w 0x2384680843700f6 0xc0c2a685590b22 0x59a10ac9a5124e 0x1e143a8815701d6)) (q (w 0x334c3778d150dae 0x28244f98b5f1946 0x20bc3f387810f16 0x1dcc47083ab1072) (w 0x26944f289270b26 0x55c25c8d1a82af 0x2794493829d0552 0x262c0018215134a)))))) (q (q (q (q (q (w 0x34220abc9d31372 0x189466c858d03ca 0x1bbc37986970dae 0x280c41f8a0919ae) (w 0x12e420787dd0fbe 0x1ea43a581a289ab 0x2ab441c843d0f02 0x10520d1c07b0b26)) (q (w 0xea468181e507c6 0x68c25c84d709aa 0xc0c10a815700f6 0x26e44d289e5124e) (w 0xe001898b13a6 0x23820abc6a90e31 0x1f5419441a38756 0x85641c83e5022a))) (q (q (w 0x1c7468683fb0e25 0x141c29644d58db6 0x1dce55785928e97 0x27b44f3892909a9) (w 0x1b1c00189f10126 0x343a26ac9b912ea 0x195c55847759576 0x1afc38e8d0d0eea)) (q (w 0x1dd64f889e71252 0x1f663bd87e10811 0x135418f83710ee9 0x27b44dc8213026e) (w 0x512001c0030126 0x24a45ec44d596c2 0x11dc08a875e8eeb 0x238468084371206)))) (q (q (q (w 0x221e2a685590b22 0x164c27184d70585 0x280c4188cc10f7a 0x1de43bb877b1412) (w 0x4542bf85850286 0x2abe41a85928587 0x26944f282c31205 0x1ec443807b0802)) (q (w 0xb0e4f6877512ea 0x221e39589fb18ad 0x133c30b8cd513b9 0x8742c986eb03d6) (w 0x280c3a3883118ba 0x1ddc3be877b1412 0x1fb264fc1430ef2 0x11d40f581e90872))) (q (q (w 0x1d1c3ff821d08ee 0x15fc2c281430efa 0x327a3f6c07b022a 0x240c08a87ed0b22) (w 0x274c4d289e50586 0x1dd44ba872b00f6 0x26e435f888705b2 0x27b4001892913ce)) (q (w 0x34344f842c38126 0x279c49488870586 0xc39589b90d7e 0x11da001c09313da) (w 0x1bc2049c77d0ffe 0x93c12885ab0d26 0xb0e504883f04a6 0xb6416689fb1891))))) (q (q (q (q (w 0x4143eb47758e56 0x15cc44547ed878a 0x327e0f5821a9893 0x50a651ccad1071) (w 0x2d641944cad8efe 0x335e3a3821e99ab 0x33661ca83dd0835 0x51267ec5310005)) (q (w 0x2d140ee487790ee 0x179a681c34f163a 0x18d437e4d0f8ca6 0x11ca68dc24b1576) (w 0x3c2244d1d886e 0x348635485e29a3f 0x17c4391864f0e1e 0x1c3c35485e09a47))) (q (q (w 0x17c4691864f08ca 0x1f544294d238e46 0x15641d58a9e9a4b 0x2bce5798408953f) (w 0x1e7a693ca050651 0xf945ab4a4f949e 0x34a638d8a3e96af 0x27dc0f1810b1775)) (q (w 0x19aa4fbc2f7067e 0x18643394d2b8c9a 0x2aac4358cb49a5b 0x32d63f087e30f46) (w 0x92a26fc4df0b25 0x1c3a697c2d9059a 0x6a418a4d318c2a 0x18446984d33835a)))) (q (q (q (w 0x34d668689fa9a63 0x14b269bc6ad0631 0x41c00d4d398896 0xf1418e4d3b820a) (w 0x30461d58c109a7b 0x34fe3ee8a030649 0x350e2048d418d2e 0x103a6a2c6d70dd5)) (q (w 0x2cce1d486211666 0x83269dc0f91a75 0x351e2f285e10522 0x168a5a7c77b169d) (w 0x311418b45a38c26 0x352614a8660988b 0x34a26a5cc8f1562 0xe545fa4d4d994e))) (q (q (w 0x353e3c0885297eb 0x33540f58d231361 0x1ec47a811507ca 0x26c0c24d518d6e) (w 0x355632b87109aa7 0x355e31985731429 0x1c8c5d48d5112cd 0x354667e800312fa)) (q (w 0x259c3398c7d10e1 0x1b3c4dd89f70c32 0x35661ee86b70e36 0x31f44388c970e29) (w 0xf746ac8ba912ce 0x138415b8cb5081a 0x25f40018d51136e 0x325e67e89af00f6))))))))) (q (q (q (q (q (q (q (q (w 0x21c44fb8c7d12cd 0x1864206867307ba 0x26ec27082b7196a 0x1c8c38d86cd136e) (w 0x59a366c6b700f6 0x39444481890f16 0x1b544b286ef153e 0x25ea4fbc5590756)) (q (w 0xbdc5958b47026a 0x27dc35a4135869e 0x4d4082851311a6 0x25f448b89b511ea) (w 0xd3c17b89bb0d6e 0xc67e8213026e 0x27de5ab88f4826b 0x4d463ec96703d6))) (q (q (w 0x26c42d1897d00f6 0x33f464b80030be2 0xd3c6238d02826b 0x4d46868c7d1a07) (w 0x26d410985f11362 0x325c366807b122e 0xc67e89af12fa 0x19cc6828870826b)) (q (w 0x138403d86191822 0x28b44dd4c11856e 0x153420783951822 0x26dc15b8c65196a) (w 0xc0c64b86cd026a 0x26bc4be898f0006 0x2cc418b413599fa 0x99c5a646cd820a)))) (q (q (q (w 0x1b6c6238d030dfa 0x1b4a608c34f0e36 0x4d41af8c658d6e 0x245c5ec4c7d8006) (w 0x221a64bccfd026a 0x23d265ac41b0786 0xf7466a8d03822a 0x32d433e87749a0b)) (q (w 0x245c4da86b71a0a 0x1ec0f5873d06be 0x325c4b385f11362 0x33f409a873d18fa) (w 0x33e418a4c7d8006 0x1a8435386fd188a 0x1fb456f88d2992f 0x1c9c09a4adf89c2))) (q (q (w 0x1b545f04cb58006 0x186417b8adf0bfe 0x31f410989af136e 0xd7c65a8ba919fa) (w 0x31ca56fc003026a 0x1ccc1e38cdf0a32 0xd7c1098adf1376 0x2b7e67e8003026a)) (q (w 0x332c4ce8195112d 0xc5c18e86b30362 0x156446983c5020a 0xc09a835f0a9a) (w 0x26bc63e89b70c32 0x340c0a1499d99fa 0x267457488390f02 0x26dc56f896700f6))))) (q (q (q (q (w 0x116a4ceccfd18fa 0x322425b8b5f0fee 0x20e44698d190f02 0x15dc2b985630ee6) (w 0x1ec2708ae90b8e 0x263c48a82130bfe 0x31cc369854d136e 0x26ec39983c718d6)) (q (w 0x31f456f8967133a 0xc67e813506be 0x1ac0a140038426 0x1fde1518d06826b) (w 0x16a24cec3e51205 0xc92311c4390c46 0x112256fc11507ca 0x109c2374c7d895a))) (q (q (w 0x8141154c898852 0x337e32585ca996b 0xf944f98d41153d 0x7c41914cf9822a) (w 0x216c325432387c6 0x32401680c699fb 0xabe157840e9a0b 0x2d9a683c2570381)) (q (w 0xcbc2f14b67822a 0x1bb2686c6b70bc2 0x3740ae4d41874a 0x35662dd851c9aa3) (w 0x31c064802d014d 0x78c085833c805b 0x356e3308710814f 0x1bea6aec6c116d1)))) (q (q (q (w 0x18b437d4d5f8e6a 0x313c6978b209ac3 0x30a2590cc010776 0x21ac3384c018d8a) (w 0x358e30c8cf09853 0x359635e864f0ee9 0x358a537c05314dd 0x19e40a74d63874a)) (q (w 0x2da432b8c4f0836 0x359e3908b688cf3 0x172a590c7371641 0x164a6b4c647089e) (w 0x107259bc671166e 0x31aa6b5cc2b13f6 0x16e40ee4c6b992e 0x2a5437945b9807a))) (q (q (w 0x2b7656e86f2992f 0x35b618c8b4703b9 0x16fa6b7c63b0e01 0x1b4a6b8c63103aa) (w 0x17c43694d738d72 0x178a6bbc6b91aeb 0x16fa232c5e108ca 0x17dc3694d798b42)) (q (w 0x16f26bec7231af7 0x185c6bfc5ed0b42 0x30ce14a8c329b03 0x1d326c1c20b02a1) (w 0x312e17b86bb1896 0x1bfa6c2c72f1af5 0x361e36d871b188e 0x24da69acd350cf1)))))) (q (q (q (q (q (w 0x31446044d898a62 0x83a6c5c2090cba 0x15dc5124d8d80ba 0x16842324d8f879a) (w 0x1b4a6c8c6b90bda 0x36126c9c6b90bda 0x108a510c62d1442 0x173a6cac19505ae)) (q (w 0x302c0624d97946a 0x31ba605c29303ba 0x30cc5784d998d6e 0x366e1fd87150e26) (w 0x306a6cec7270e25 0x2a045e24c1b80ee 0x1dc5e64bc593fe 0x36862ce85aa9b3f))) (q (q (w 0x187c5748a0b0de5 0x33042074a0b8aaa 0x149a6d1c3a91983 0x168435a4da5823a) (w 0xc5c17d8cf69b4f 0x244c4784da9863a 0x36b6076813e9b57 0x264a6d4cda90a39)) (q (w 0x32944994daf8a6e 0x26842f885fd1336 0x109c214846f09c2 0x36c642787ff085a) (w 0x1c526d9c53b1159 0x4844784db58cae 0x36de21584290a4e 0x1c3a6dcc4f70b31)))) (q (q (q (w 0x1c526ddc6bd0c9e 0x99c0ed4dbd8caa 0x37061e687029b7f 0x32926e1c65b0bd1) (w 0x1bfa6e2c42d0852 0x15dc3804dc7879a 0x1b6c1e586fc9b93 0xd7c6224dcb8c76)) (q (w 0x149c1c2813e9b9b 0x373e6d28db2870b 0x331a6e8c35f062d 0x1c6c6cc4dd385da) (w 0x375629d89a49b33 0x11ca69fcd3f0811 0x2c544994dd78ffe 0x376e0cc85989bb3))) (q (q (w 0x10326eec4ad0c7d 0x18b42df4ddf87ca 0x16a44fe86689bc3 0x379631e81da9bc7) (w 0x1ec2398a011b49 0xd841b18933115a 0x2806213842b0852 0x280436985f51bb1)) (q (w 0x206c3ff86b9084e 0x263c214842b1b4a 0x36ac4bc4a019b66 0x2684593893306ca) (w 0x1f5440d87ff0c9e 0x10a42158da5103e 0x1c443548d0c9b57 0x264c6d886d31b56))))) (q (q (q (q (w 0x1f5419283dd0a6e 0x4746d2881f1036 0x2534176853b115a 0x263c21584291402) (w 0x2d04657494d8d72 0x2806213842908de 0x32243fc89ff1b9d 0x10a439189a109c2)) (q (w 0x25344c7842b8856 0x25366d789630a62 0x50a644c30f0b7d 0x35243894caf80ee) (w 0x36ae35b8d498e1e 0x3714428881d1b6d 0x2684170868e9b67 0x138c2708645112a))) (q (q (w 0x10a423785cb099e 0x213c6d8842d084e 0x24cc6db881b0ffe 0x258c298898f1b66) (w 0x22566d7894d1336 0x22524a6c2ed0611 0x14c44c78daf0856 0x185c6e4442b92c6)) (q (w 0x258e2b68598912b 0x1a32215c42b1349 0x9b432049a1850e 0x36ce2d085c09b63) (w 0x1c52531c73914c5 0x9ac3204db7898a 0x373e55587e09b8b 0x19ba6ecc2b70ce1)))) (q (q (q (w 0x2aac2374de790d6 0x37ae04d80ca9bd3 0x1a226f6c35f0da5 0x1a226f7c691098a) (w 0x84c3004df18cb2 0x37ce2b68a428c03 0x29526fac2030459 0x1b1c1a34df78e6a)) (q (w 0x18b438e86fa9bf3 0x1cbc3694dfb8db6 0x37fe38f8a149bfb 0x80c1a14e018ad6) (w 0x38162f88dfc9c07 0x76a703c79903f1 0x78c2e94e0984ca 0xd2c0e88aca9c17))) (q (q (w 0x383e28d85c09c1b 0x2932708c3a50811 0xb241174a4d858a 0x1b1419f4e1383fe) (w 0x385e35e85e09c2b 0x386624f853f08f9 0x179a552c6c51549 0x386e32785e78d7a)) (q (w 0x98c70ec03d03b5 0x1aa42df8e1f8b7a 0x1cbc3168a550df6 0x173c13f81f49c43) (w 0x168449141f58b96 0xd3c08283189c47 0x1cdc3814e2585ee 0x644154e27879a))))))) (q (q (q (q (q (q (w 0x38a645d800f002a 0x38ae28580f90ead 0x92a6aec3fb1ab9 0x1bfc37d826b0702) (w 0x220644083089c5b 0x170a717c0fd168d 0x17bc7114e318c7a 0x48c65b81c29c47)) (q (w 0x1ecc3d787510f26 0x38d612b86f29c67 0x38de14b84cd0cc1 0x29c41d78e35060d) (w 0x1ab45ff4e359412 0x1f663ec813e9c73 0x2faa48ac5311229 0x185c2d54beb8412))) (q (q (w 0x38f603a81449c77 0x249a71fc6b30631 0x1dfc5c64e418a6e 0x2392721c3270fa6) (w 0x239672089190b06 0x246632786bd16d1 0x1b4a720c6450e29 0x391e2fe8e458e46)) (q (w 0x1b4a724c10b1a71 0x37b2725c6b70e4a 0x13843384e4d8e4e 0x39462ac85929c9f) (w 0x343a729c4e30b25 0x27ec5f74d0f83fe 0x2fbe6b58c2b165e 0x178c615c4c916dd)))) (q (q (q (w 0x343272ac9231ad7 0xbf419f4e578c9e 0x29fe1ca8a7e9cb3 0x396e259826d0c7d) (w 0x147272ec5171afd 0x195c6274e5f8d56 0x2fae3628bea9cc3 0x395a6bac7231ae9)) (q (w 0x239448a4e578be2 0x245631a870291cb 0x249a731c3cd0af1 0x375445648e591ca) (w 0x69e21681a6915b 0x312a216c4b31b61 0x1c846e54927869e 0x246638e89189897))) (q (q (w 0x35d26d8c6b71c99 0x1cdc7314d758d7a 0x348e35e8d229b97 0x3672232c6b908c9) (w 0x1ae46d34d9d8d6e 0x28863978a209bab 0x3862709c5f31c25 0x17cc6874e198c0e)) (q (w 0x259636d89649a1f 0x309a6a6c6db1a99 0x181c6434c278692 0x352e35f8d4a990f) (w 0x2fba6c3c34f1b0d 0x1b146c54bef8e56 0x33be1278cee9b17 0x366a599c2b11665))))) (q (q (q (q (w 0x1cac69a4d9b8d82 0x19e639086789a6b 0x22e04580090119 0x23627f847f09f9) (w 0x353227ec6b71af9 0xff46c544ff8e36 0x35f62fb8e209a9b 0x32c2569c59d15a5)) (q (w 0x3562658c8e501d6 0x1bfc3818ce50d56 0x356608283d30aee 0x1aac28e803d18f9) (w 0xf4c5358ce50e06 0x2aca535c577020a 0x336c55b4ab380f6 0xc1c13a8377019e))) (q (q (w 0x2b3c19382190616 0xbb43ea87a91652 0xc1a55bc8e503d6 0x2ca455b821904a2) (w 0x2ade0f582ed0f52 0x30e41418a4f0431 0x1d4210ccc7b03d6 0xc9c0148cdb019e)) (q (w 0x20fc501830b0b5a 0xbb43d0879f14e2 0x6e42ce831f0856 0xc2a3cfc8e503d6) (w 0xbb45948ab7003e 0x16b2527c31f0856 0x293e527884708d6 0x173c3d9879f0436)))) (q (q (q (w 0xbb410c859d03d6 0x239463d86090372 0x31ec3048a4e8433 0x16740f585cf0436) (w 0x293e0df830a8f3f 0x36e255bc71f1561 0xd643694c7b8e52 0x17f46fe4ce58d76)) (q (w 0x36e62d186b49b17 0x25fa6fec4ad0e05 0x243429b8e2195f2 0x141408885269c9b) (w 0x17f46724e6388a2 0x138430c8adc9ccb 0x39a622885ca9ccf 0x4740a04e6b8b3a))) (q (q (w 0x33ee4e78cfa9cdb 0x39be36d86c10d69 0x39c631a83d10e05 0x20604082010459) (w 0x18645748c4d105d 0x1eb4414858a9ce7 0x39de22885269ceb 0x1a6421c861b0b51)) (q (w 0x1afc286852c9cf3 0x47c17a83268a1b 0x39f613f864c9cf7 0x2b7273fc24f038d) (w 0x3a0627086190ab2 0x1ad2741c65d0bcd 0x23fa382c7090e0a 0x7444de47098b06)))))) (q (q (q (q (q (w 0x2b265648b7291ff 0x2f4a64bcc971b41 0x1af42f48bd38c22 0x3a1e38d8ab09d0b) (w 0x15be278856f0b31 0x3a26139827f0ce1 0x321a745c83f10d9 0x3a36334867104a6)) (q (w 0x50a747c6af0a39 0x23946364e91822e 0x1d16472874498db 0x1d523a4c8e50e91) (w 0x2394584475591ca 0x1d4647287509613 0x1ed23d9c8e50f65 0x23943d747b591ca))) (q (q (w 0x1db6472876c8f5f 0x8e23b7c8e50edd 0x239452d423991ca 0x34564728d1494b7) (w 0x1a671c8e519c5 0x239467a400791ca 0x18a6472862899eb 0x31d21f6c8e507d9)) (q (w 0x23944404c7591ca 0x23964728e329103 0x38ce45f85331371 0x3a4e298853b1161) (w 0x10e42d44e959c66 0x14ec45e4e9794b6 0x3a6e3978e649d33 0x3a763a8879b03ed)))) (q (q (q (w 0xc1a3d8c7b11049 0x1d443d948259476 0x3a7e50783429477 0x3a864d781b9126d) (w 0x1e52751c15d0305 0x3a1a752c1c30ea2 0x5441b4ea78d6e 0x3aa64e18019001e)) (q (w 0x3452755c75508f9 0x3ab6204840f07be 0x107a5f1cbdb17c5 0x12ac6fe4eaf832a) (w 0x37f60dc830a8957 0x8a2730ce611acd 0x22f2758c22f0062 0x9ac0c2488d911a))) (q (q (w 0x6ac591426d84da 0x16a2759c5e71647 0x20842ae4be797ce 0x9c75248218f56) (w 0x1712752c3070612 0x90c1eb41d783ae 0xd2c58e4eb58476 0x16042be88089d6f)) (q (w 0x25ec0fd8ada9d73 0xd346184adb867a 0xfec38c4ebb81fa 0x291e52389f29d7b) (w 0xe4a701c6c51c05 0x2fda75fc6a90d62 0x4741924ec183c6 0x185437e4ec385da))))) (q (q (q (q (w 0xe7452d4ec58c1e 0x3b2602a8b6e9d8f 0x87a765c5eb0bc5 0x144c35a4ecd8372) (w 0x178c03085e08a27 0x3b4630986111d9f 0x34c2769cec513d5 0x279c20b8ed58d6e)) (q (w 0x3b5e2988d18882f 0x296a76cc6cb13cd 0x14dc4e14edb8c42 0x3b7e34d8e689dbb) (w 0x1c9c770c6b70e21 0x184420b89e71dc7 0x36341a044178c2a 0x123c76b4d8d867e))) (q (q (w 0x36b2247c4850916 0x11442374ed78efe 0x14c421b89b51dcb 0x184c30785fb0b7a) (w 0x87c55083069dcf 0x1c42550c1b905da 0x1ec60c4ee98d7a 0x3bb630c866a9dd7)) (q (w 0x3bbe193869d1b49 0x9042df8e1d0b79 0xfa70ec6130c1e 0x170a01fc095088e) (w 0x1af46b34ef1888e 0x1cec27b86869acf 0x183c30884651386 0x38744e746878c26)))) (q (q (q (w 0xb9434389e68e77 0x91420b824105ce 0xbdc1a68bf285cb 0xe541d28ed28d0f) (w 0xb942f889e697e7 0x105c122824105ce 0x3b4e2fa89e685cb 0x1844769846513cd)) (q (w 0x3b4e4e182e50c26 0x9144e78a410b7d 0x2906309860f0492 0x2dba779cc991b49) (w 0x17d476885e10a6a 0x122c30889e70d72 0xb9676982e50c26 0x96612a82590b55))) (q (q (w 0x1bec53e857707ad 0x18541208d290e36 0x1adc20b860f0492 0x22ec76189708917) (w 0x14c429d8ce5136a 0xe9420387dd1406 0x29f4388895907ba 0x1adc14d86110c2a)) (q (w 0x122c4f58417130e 0x1acc55f8e728a6b 0xc5c2d284490362 0x290408289f9063a) (w 0xeac4ac88dd06c2 0x27ac2428395074a 0x121620b89870916 0x186420585910ce5)))))))) (q (q (q (q (q (q (q (w 0x273c2708ee68817 0x21ac38c83dd0816 0x103c3f087e31556 0xa6c3088615090a) (w 0x261c35b82e513b2 0x1c8c4f1848b13d6 0x3b744f384170a6a 0xbc463642e593ce)) (q (w 0x1ec20a440b85de 0x12161d48a5a882b 0x122e22c812317d1 0x279c35b87230e1d) (w 0x185412082e505ce 0x90620b82450c22 0x90476c8ed513cd 0x7043c987ae8483))) (q (q (w 0xb9635383148383 0x218a173c07b043d 0x18423344178f6a 0x1e4e3248a5a8a6b) (w 0x103a46ec305081d 0xadc3a387e317e6 0x1844120868913c6 0x278c15b82e70c1e)) (q (w 0x183c30882410d12 0x25641aa89870372 0x25041ad88bb1752 0x2ea41ac873b06b2) (w 0x1c4420883fe8e77 0x184412482450d6e 0x92630a8ec50e76 0x1ae42f18ed10419)))) (q (q (q (w 0x92612489ea93f3 0x6e46d08a830431 0x91430889f88433 0xe7410c42458c26) (w 0x273c30c8911075e 0x9144ec82199c3a 0xd7c1b289591282 0x2a44761461392e2)) (q (w 0x18541ee8ee0939f 0x273c24746158c22 0xda445d89710c2a 0x261c1b08959074a) (w 0x278c39d82490c26 0x183c30882410d12 0x250410c8958891f 0x22ec15b84148433))) (q (q (w 0x27640f5821906c6 0x18542478941048a 0x25c41248613130e 0x90434489e30e76) (w 0x866632860f0c22 0x26d2120c9ff1ced 0x1c944e185310e12 0x1d443cd42198432)) (q (w 0xc32124c1f5048b 0x1b2c69843638362 0x200442844158432 0x8643648414891f) (w 0x10565298e688433 0x183e2d48b4108dd 0x296a234c4690cd1 0x3a42308c61d0c36))))) (q (q (q (q (w 0x1dda309c40d16c2 0x13542074615978a 0x1c2626c86728d93 0x87a392c1b9060d) (w 0x2ba239dc40f1546 0x1d4c5744801906a 0x22ee02d84668ea7 0x16a24a0c03b03b5)) (q (w 0x3aaa4acc5ad1a0e 0xbbc183497181d2 0x26d60148cf4930f 0x270e01380cf1475) (w 0x103a42ac76d10a9 0xaa410f49d99a2a 0x1d8c27449e3836a 0x11dc24d859289d3))) (q (q (w 0x33a42c9476389ae 0x1eea4f5c4d70872 0xb04038806b0e92 0x290603d847693f3) (w 0x2a463d781e91611 0x2a8e36b853f0dd5 0x2d06088811b0ea9 0x1bb25f4c06f1611)) (q (w 0x296c5f9c6d9073a 0x33a6158840698cb 0x10e42374d078752 0x11c0228eee9a63) (w 0x1dbc3cb4e1d823a 0x3b1639687149cd3 0x279a734ce6903ed 0x13dc34642198432)))) (q (q (q (w 0x3b4634985cc93cf 0x2c2226fc55509bd 0x7cc2454ed38246 0x3b562a685928917) (w 0x3b66034811b0281 0x3b7626084b90ce1 0x2d043aa84590a4d 0x232c5dc88cc9dc3)) (q (w 0x87c13981f89dcf 0x1d410f4eef8436 0x3bd6026821a80eb 0x3bde1e3873918e5) (w 0x278277cc6d90dd9 0x39fc10e4efb8cd2 0xaec3394e7f8436 0xe840de830c9dfb))) (q (q (w 0x3c0617987b29dff 0x1eba781c39b1df1 0xfdc1a04e079c0e 0x82c2f24f0586a6) (w 0xfd40d5824a9e0f 0x8641a0834307e2 0x326e00f8c9a9e13 0x3c2e00f8027043d)) (q (w 0x3c36306860b0d3d 0x19b214fc29f0f5d 0x19b6150821d04fe 0x17ac32785a11c2d) (w 0x3c163608f049e1f 0xfea788c6c1068d 0x3c4e10c83f7121e 0x3c5615682a10f5d)))))) (q (q (q (q (q (w 0xa7a78bcf131e21 0xe744c3429f8556 0xf841f387ae8557 0x11f43ce81f8930f) (w 0x23223cec44d08a2 0x11c77a4ee79dce 0x124021821a9deb 0x382277acef50a4e)) (q (w 0xfdc65c4e09806e 0x47c2934f198d82 0x16843278eca9e37 0xfdc3894ecb8d7a) (w 0x1aa42de4f1d8d82 0x1af432e8ab69e3f 0x3c862f585bc956f 0x76a645c11f1915))) (q (q (w 0x58c2044f238c76 0x3c862d08f209e4b 0x92a4fdc21913f5 0x864561424b8432) (w 0x217e10c885e9587 0x2b42342c2190d09 0x8645984ad18432 0x2ae610c8ab89663)) (q (w 0x2f6a597c219165d 0x8645f84bdb8432 0x309e10c8c2697e3 0xfea40ac2191029) (w 0x86462743fb8432 0x2aee10c8aba989f 0x30f2623c219188d 0x8645e34c3d8432)))) (q (q (q (w 0x25ee10c897a978f 0x2f2a007c219001d 0x86458d4bcb8432 0x2f2610c8bc89637) (w 0x5216bc21905ad 0x86400c40158432 0x1dd610c87748033 0x221a68dc2191a35)) (q (w 0x86468f48878432 0x1b3610c86cc9a3f 0x19e269ac2191a69 0x86469746798432) (w 0x304610c8c109a5f 0x2fba6c3c2191b0d 0x8646b24bef8432 0x2c8610c8b209acb))) (q (q (w 0x366a570c21915c1 0x8646ca4d9b8432 0x38b610c8e2c9b2b 0x29326aec2191ab9) (w 0x8645f14a4d8432 0x3af610c8ebc97c7 0x2c8a759c2191d65 0x8647304b238432)) (q (w 0x86610c8ada9cc3 0x71a34fc2f30d3d 0xa8433941c784ae 0x1a7a56dc6690c9a) (w 0x2ffc6c6469f8db2 0x3c9e17b86c107ee 0x19ca613c741184d 0xf8c3d94f29856e))))) (q (q (q (q (w 0xed63b683b49e57 0x3cb652d83e91ce9 0x1c04259826d0c7d 0x1aa4387426d830a) (w 0x1cb439589c49e5f 0x3560a680d49e63 0x108c0a6c3c313f5 0x27ec20e4f338842)) (q (w 0x3ccc16282d1165e 0xed636c83b49e67 0x107421182d113f5 0x3c00c859e9e6b) (w 0x27ec52684209e6f 0x127624e8668949b 0x3ce635382f91321 0x3c4e3608f130e25))) (q (q (w 0x1bca0faccdb03e9 0x1a5c1834cdb874a 0x36ce2f78db29e77 0x1eca79ec24f080d) (w 0x231a79fc3970742 0x3cec3774f418756 0x3d1622985269e87 0x3d1e0d681a90631)) (q (w 0x19327a2c1231e89 0x18642d74f4990c6 0x3d360e88db29e97 0x3d3e0d58bc30685) (w 0x3cd41dc83c91499 0x2b4451643b98e5a 0x19c0a14a4d8e3e 0xb2416a824a80cf)))) (q (q (q (w 0x3d4e3c881c29ea3 0x8627aac1d11d6d 0x5400d421987f6 0x1c0a00dc00f0032) (w 0x6c42d54f5784c6 0x3d6e55d86fe9eb3 0x6b40d58a871215 0x3d7e08b88c29ebb)) (q (w 0x42c5ef8c9114c9 0xbfc7014f61822e 0x3cde00a8f369ec7 0x7da1f8c3f10495) (w 0x39ec6458f6584f6 0xfc61fa83f09cf7 0x2b827b3c4eb0b31 0x18b478f4ae18e82))) (q (q (w 0x11ba78fcd610bf2 0x34bc20f4f69892e 0x242459589289ed7 0x35ac2f241a98352) (w 0x39da7b6c5f51ad7 0x160c4814f6f946a 0x23464688c3c9ee3 0x296a516c71b1459)) (q (w 0x17d46b94f73849a 0x3dde0e68a0c9eeb 0x178a7bcc0771139 0x13cc4454f7b8ca6) (w 0x2f144324f7d89da 0x365e6cb8da49eff 0x269a7c0c11d027d 0x1cd46b04f8380a6))))))) (q (q (q (q (q (q (w 0x3e1e0ca84189f0b 0x3432596cb2d1739 0x19027c4c5f50cba 0x21c27c5c5bf095a) (w 0x18643074f8d8fce 0x1c6c53e4f8f89c2 0x7241254f918d6e 0x3e4e18b831d05f2)) (q (w 0x1c9c4c14f959662 0x19240f885cc9f2f 0x3b6e30f8eda9f33 0x19aa7cdcf8d0819) (w 0x3a4225dc6730976 0x2d3c0a14f9d8f02 0x10325a7c0770576 0x28c45744f9f854a))) (q (q (w 0x24e04981429463 0x24027d0c7ff08e9 0xbe41254fa3822e 0x391e35b8e469f4b) (w 0x1f544278edf0649 0x191473b881f1036 0x1adc6cc8e8707ba 0x46c03581409d0f)) (q (w 0x73462a822a9dbf 0x3e9e2298eaa98ab 0x17027d4c2031ed9 0x21047ac4fab8d46) (w 0xcf43858a0e9083 0x103a701c2031c06 0x3eb62c98f599472 0x10c27d7cb3f027d)))) (q (q (q (w 0x17d47014fb197ca 0x3ed614282109f67 0xfb27dbc1e3064d 0x3ee6761832704f6) (w 0x3602313c8550c4d 0x164a42ac669086e 0x2c244c34d8189ce 0x1dc15d86c89f77)) (q (w 0x3ea635d8fa89f7b 0xd0a26ac4d50811 0x17ec3694fbf824e 0xee60cc83b89f83) (w 0x3db27e1c7991d71 0x1ff43344f6d8d72 0x3f1e158840e9f8b 0x3f261ef83e31475))) (q (q (w 0x2932795c3df1e55 0xf7457245718ae2 0x2b9608b813e949b 0x1e7a7e5cad10dfd) (w 0x114c57b4fcd9502 0x1ea47e64fcf83d2 0x6e42d58847107a 0x312c4fd4fcd8b3a)) (q (w 0x3f461e68a249897 0x1ad233ec67d0ee9 0x30ac6a343898712 0x30ae4358e4e8eeb) (w 0x3f4e22581e302a1 0x3bbc10f87991e29 0xd7c1e38c6a9fab 0x2c2c6c64c6b8e66))))) (q (q (q (q (w 0x19e42ff4fd7867e 0xc3453f886c9fb3 0x3f6e31a89fa94ff 0x76a7eecb3f0281) (w 0x3c8c2e04fdf84c6 0x3f6c3444f238b7a 0x3f6e6b2864f1232 0x178a6b3c65d1acd)) (q (w 0x45c4814fe18cba 0xf2c4fd8d669fc7 0x4745b64d67989e 0x3f9659f830c96db) (w 0x1af41258b231fc1 0x3f9e31a824a9fc3 0x3fa631a825f0d11 0x357274fc6c51d3d))) (q (q (w 0x2b441ea8feb8cae 0x19d633a8d5c9fdb 0x19d27f7c00903b5 0x17ac6bc46758c6a) (w 0x3fc632e8d5c9af3 0x10347f9c3dd1b31 0x3fde03481429feb 0x28327fcc07b0d91)) (q (w 0x275a7abc63b1eae 0x18243058c83082a 0x182e13185c2882b 0x3ca20a9c54302a5) (w 0xa9479f454393fa 0x2c065808c629907 0x2faa785c01f1e16 0x191c3c94ffb8cba)))) (q (q (q (w 0x3ff60d983068f27 0xadc5a5852516c5 0x3f3e0918fce9fff 0x20275dc2f71d75) (w 0x1c7c685408186ae 0x345e3628d169a17 0x3af2314c2530c51 0x6b47a74ebd8d82)) (q (w 0x3cce1ae8f329e9f 0x3eca570c19915c1 0x3d1c7ca4fb386b2 0x40063938ce49f2b) (w 0x3e4a7edc72b1fb5 0x1c747f64f939a66 0x19d634086749fdb 0x3c9a340c2f71e71))) (q (q (w 0x181c76d4f278692 0x184630386109db7 0x3d823c9c6090f25 0x1473d4f39863e) (w 0x1e7e0dc879e9cf7 0x31f23cec4530f39 0x14742dd8da90012 0xc5c35687010d66)) (q (w 0xf4c082831d0aee 0x29ae6ac8a6a9b53 0x3812214c4290f39 0x1ec5ad479d8d72) (w 0x38164928c109ab3 0x3d3a736c07b1cd9 0xc7c0d48f5d028e 0xfec31d8d28828f)))))) (q (q (q (q (q (w 0x36340a38c11188e 0xd3c181871b186a 0x3f9a0a3c2f70d76 0x6a637f87030dbe) (w 0xda61b483591151 0x1e7a61ac0770289 0xd1a3cfca810e8e 0x25127a7c6a10d5a)) (q (w 0x34942e74b1f963e 0x28fe6538a3e9ebb 0x1932653ca930eed 0x1a6c57b4417882e) (w 0x23ca6cbc11d1b2e 0x19540078019002a 0x3d8638d86b71562 0xefc1234fe78b06))) (q (q (w 0x2c06580821ea007 0xbdc75d8b4711a1 0x3432468c929069a 0x40162d085ed0cb6) (w 0x1f42803c38107fd 0x38740a1500990d6 0x1f8450189ff0ef6 0xa943da500b8fba)) (q (w 0x3e4a807c2b1201b 0x3fa437e50119576 0x246432783fb0c6a 0x35e27f4c6db0e3a) (w 0x86270fc5a11c3e 0x3274125421986ae 0x193c6104c9d9576 0x3aca610c1ab035e)))) (q (q (q (w 0x90c3298e131d92 0x1d8c1cb86289c27 0x1ffc41c830d10da 0x1e0414e8a71107e) (w 0x5145ad87790efa 0x254a436c07b0372 0x404e4ae8eb38a6e 0x2dda80ac5371205)) (q (w 0x405e03d8b778372 0x406649c89bd12a6 0x6e4538883f14fd 0x406e572890294ff) (w 0x1cd42b58a7f0ef2 0x25144e9886d138e 0x1b9c7f485f112ba 0x21b448d501d8cc6))) (q (q (w 0x241c48e89090a6e 0x198c373901d1252 0x228c2f88fe8a03b 0x1e7280ed01d117e) (w 0x100480e897506d6 0x407e7d7830aa03b 0x2202810c2f10222 0x220677f830d037e)) (q (w 0x2d6a745ca711d15 0x408e15b807b0372 0x23e2436c86d13a1 0x409e81190258b06) (w 0x21b65c186e710da 0x179c3be86451851 0x2ec4225814503c6 0xadc5a5807b09c2))))) (q (q (q (q (w 0x4074436895b125a 0xe8c6f988e09853 0x2ecc4f65029872a 0x40b629b89bca057) (w 0x408c815502f93a6 0x14dc49c5023a05e 0x404a818c945205f 0x407461490312046)) (q (w 0x20e436d8a509853 0xe543be878110d6 0x1ec2708fff028a 0x21b44ad892d056e) (w 0x1de4572890090db 0x2714398856b14fe 0xadc6ac4a5193a2 0x23da6acc1b914a2))) (q (q (w 0x268c5214fff8a6e 0x1ec0a2877f0fca 0x35644de89a38ad6 0x21b43028a51056e) (w 0x268a302c86d2062 0x256c4968953056e 0x4074614886d0c0a 0x227c2bb8a2c8c0b)) (q (w 0x22f454c83950746 0x22fc45388a5116a 0x35f2302d01d0c0a 0x2ec2436c62d1cba) (w 0x268e15b8b4b1fa6 0x3472528c86d15fa 0x5442e08a998896 0x1df40f181b10ffe)))) (q (q (q (w 0x16840a28bb116b6 0x40ac15b807b0bda 0x29463028a5110da 0x3fa2614c5091549) (w 0x10a268ec9290bd6 0x2ba43b18e890a7e 0xadc5a584e11762 0x21ac41c8d1d13da)) (q (w 0x5143be87810ffe 0x34764ba89e500f6 0x17ac3168e1f1bed 0x1f94814840e9ab3) (w 0x27b415b8b1f0efe 0x34744e3856b1ab2 0x3cda528c60514a2 0x3cda58fc5630ae6))) (q (q (w 0x3d5c31c824b1852 0x401438d8b1f0df6 0x24bc2f686db1ff6 0x16845288945120e) (w 0x268c4ad4a518c0a 0x24b429b886d12a6 0x18163028a5112ba 0x14dc436caa91165)) (q (w 0x181630288bf12b7 0x26244878fe912c1 0x25cc4858fda9347 0x268c3998d7306aa) (w 0x2c9c2be84289347 0x1d1c3ff861b1736 0x1de43be82a11d16 0x1ec0dc814516b6)))))))))) (q (q (q (q (q (q (w 0x2ba2214c9851302 0x29fc41c8a518a9a 0x5143bc8c298f02 0x35cc1aa896b00f6) (w 0x91268ec4290e66 0x318c7778111087a 0x1e843fd8ed90282 0x268a122c07b0ef2)) (q (w 0x1ccc36949a39a3a 0x268c4a4894b06aa 0x9cc31449498d72 0xc2c5cd876305de) (w 0x3a2c3a387ff1072 0x1de43be878114e2 0x6e403d814516b6 0x31ba314c6e713a2))) (q (q (w 0x30a40a249a387ee 0x25ac0dc807b048a 0x10a43998f190856 0x25242f888eb0c52) (w 0x25fa122c6050b8e 0x1b4c29b896906aa 0x10a6373873f0d72 0x3f52314c53712fd)) (q (w 0x1df44ff87471dea 0x51434e82ef0eee 0x27040dc807b2032 0x25a239fc537137a) (w 0x1cfc5d949498a6e 0x91421485f11d66 0x4fa122c6050b8e 0x2e0c49c473f868a)))) (q (q (q (w 0x2be42144c298a6e 0x32446cc4d1d8bda 0x17b42148d1d0b06 0x9163028c29048a) (w 0x2892214c5771b81 0x3c644554c299ace 0x91630282451152 0x163c68ec51f0a79)) (q (w 0x30a26b3c2451ab3 0x271c2b5898b1252 0x91630282451ace 0x181636d89351429) (w 0x24d60d681ab0685 0x92a5fccbf9113d 0x320c2064d678412 0x40c0c24c838812))) (q (q (w 0x11042e14dc1812a 0x93c3394e1f8c72 0x17d4672425784ae 0x240a759cf711cbb) (w 0x42c08b8eb31f66 0x1b9c5748b3c9deb 0x20e42c18eb31206 0x153477a813f0f02)) (q (w 0x3ea402f89229deb 0x99c0f04f378bea 0x2be2758c2291d62 0x4fc3bf87e5081a) (w 0xcfc1ee8eb10536 0x1aa435885a10e02 0xd647d9810b1e6e 0x80c362851f0bea))))) (q (q (q (q (w 0xfbe11c83ee9d63 0x3ac47b84f57854a 0x3ac61228ef51d66 0x92a624c5631891) (w 0x38541c08ef5850e 0x3cdc12f86b1035e 0x17d41ac8fb30452 0x6c47598f710406)) (q (w 0x147c7588395061a 0x397480d4eb1848a 0x406c58b8fb29d67 0x3ac43e3877f1d66) (w 0xd6453d4b17848a 0x2c5c4e38eb18bea 0x3ac44ae4b17848a 0x25a258bc245162e))) (q (q (w 0x2c5e58b8eb196f6 0x3f8c398c7311cb9 0x80c3628e549d67 0x3ea61ee8c6e9cab) (w 0x3acc54483950fb2 0x1cc6398898b0d8a 0x1394759cfa10ef9 0x1cc27d0cc3500ee)) (q (w 0x14dc4ba47318e3e 0x91458b87311fa7 0x2c5e7b889c68e63 0x3f6e1b287331ee9) (w 0x9143988f1912ea 0x158c2b9801a8e63 0x4066130822aa027 0x40762d081d31711)))) (q (q (q (w 0x408e21a84311245 0x1c7c2b886051fe1 0x5cc06050298ad6 0xe641d387b282e7) (w 0xa8e151840ca057 0x40c61fd82fd068d 0x29ea819c2ef0611 0x1cc445f85f506d2)) (q (w 0x2b9480a4245848a 0x1cc629b898a86d3 0x1ddc50189132029 0xda6176873106d2) (w 0x17bc334861113a5 0x100c1b18228a06b 0x2c1c33743638536 0x191481a8363081e))) (q (q (w 0x2ba429f85810e32 0x1af448c89ed09c2 0x10ac1b689c70db6 0x21ac3bc8a71063e) (w 0x20e43bf87e50efa 0xf8c1ef83dd0f02 0x280c19381e31d86 0x4741b48f810eee)) (q (w 0x11c21b1c24505da 0x7dc2c984530936 0x1ebc52d879909ae 0x103a1b4c57d0b02) (w 0x11c61d0830d049e 0x1e640fb8e1d06d1 0x7de18f842b0f5e 0xd8c1b4cff31d85)))))) (q (q (q (q (q (w 0x9147c087771406 0x280c62d8ec286c7 0x2c1e36d813f0eee 0xd8c4c58a330d72) (w 0xd8e122811d0dce 0x316e17689131205 0x2c1a81ac3651ee9 0xd8c2008a330d7a)) (q (w 0xd8e122811d0dce 0x7da583c3e5139d 0xca43ec82f304a2 0x1df43ff89ff064a) (w 0x280c3de87811072 0x3ea408e813f0eee 0x1dfc3f2871b1fea 0x14dc4a58953027e))) (q (q (w 0x25744ab86b91fb6 0x4742e3821306c6 0x1dfc73641f7848a 0x262c62d89450fa6) (w 0x280c48988f686c7 0x316e17687771297 0x4fc3bb8a0306d1 0x7dc1228363023a)) (q (w 0xd8e2b58c2883ef 0x28cc1b4c6bd18dd 0x1ddc5018ec307ba 0x47409f84010dce) (w 0x2ba20fbc1f7048a 0x23ac4a94245868a 0x2574475c537068b 0x124c52d41f783ee)))) (q (q (q (w 0x1d443cc8e7a9f53 0x7dc45f4fdb8f5e 0xe541d18bf8a06f 0x3f2e2bb8fca97f3) (w 0x7de0fb895b206d 0x238281bcf790285 0xad410f503981da 0x1dfc7488902a077)) (q (w 0x10ba81ec21f0f4e 0x110424880150032 0x10cc28e503f888e 0x540078d1f0032) (w 0x1ec7484d1f8922 0x3e9a821c9032083 0x3e9e23b84750872 0x11ca822c7eb087d))) (q (q (w 0x46c7fb5047892a 0x6e40d988e49fef 0x17d47d98ce491cb 0x237646e821e9f67) (w 0x1df43bf87470fca 0x2c52824c2b70286 0x24a4814504b886e 0x41361588986a053)) (q (w 0x3b44709029138d 0x2352814c97503ee 0x23921b1c8c506c6 0x239618f842b05da) (w 0x2da4473865d0ae1 0x262c4e783dd07ca 0x1af46f9871f072a 0x7dc07688e1138e))))) (q (q (q (q (w 0x15c46c783628ae3 0xd8e0fb80ed2052 0x15dc3028ff11f95 0x1b6c6dd45718db6) (w 0x15e67f6857896d3 0x40fa1b1cd5906c5 0x1ec8244df38cb6 0x1f9c3d488dc9f97)) (q (w 0x200c2928b2691bb 0x1ec15b8fcb11ba 0x241c48789251f97 0x15c2487cd8f0ae2) (w 0x230a2b8c8d51236 0x3b448789258b06 0x17c46108fe8921f 0x3b472e8571121e))) (q (q (w 0x23522b8c71b0a6e 0xf044c8490f924a 0x15dc6c786ff0783 0x1b6c38d8571121e) (w 0x1ae40fb80ed0a6e 0x23ac4ae81f786c6 0x15c645f836383ee 0x296a487c0291e15)) (q (w 0x256c2b84c218aae 0x14e44e3436386c6 0xadc15d88908ae3 0xd5c0938f629123) (w 0x32de0918cb692b7 0x1c9272ec39510f1 0x3946024f0b9492 0x1c92602ca7f10f2)))) (q (w 0x1b044d14f6385da 0x3fa632d8ab09347 0x3b0c7cc83ad07d9 0x29c45018a810612) (w 0xbb409f87790eee 0xeb62ce80ed023a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8412530502476195242009),(3,19949194611137382822494212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,981897982155915292),(22,515044718053547161499015979150),(31,69217054412140212074381445),(44,13825794191),(51,1261021641035620359),(58,10920688686960572833809),(64,8560113501852780404871),(69,92369178460297),(70,131956429430928),(72,15385147562957692182545),(73,360325355262885896),(82,108313439240333),(83,855785096551391255),(106,1072080858845255452864521863187),(146,1441220604597854239),(154,153933305790471),(163,76473745605119576978661544),(166,869299744128016546),(167,139104060186812),(168,1121523316177813670),(169,1270046982769180699),(171,135255903985854),(180,1117010917370028164),(185,467994533489602041545992814728),(191,66498963579883003948712076),(201,4868332964280174423327107244474504),(209,1116978477883990077),(210,3023129),(211,222108194734179),(212,77380587593326033307549858),(224,262460819671553603842240454660),(225,10773348923201055662084),(226,10773348927599102173188),(227,10773389486384832880644),(235,8707908163811694452869),(237,810742502202318980),(238,1026915284316102788),(239,1026919682362613892),(240,1026919682631049348),(250,886453927976544622506294968343),(251,76473081297118850762317849),(252,10847144912193109417990),(262,819750800968704134),(263,1035923583082487942),(264,1035927981531652230),(266,13023694080253842677785),(267,11843025890646184722440),(268,6752283043033209053334),(284,1806001728584532012),(288,1860043276791988246),(290,154488967798876),(291,8412562077158187901096),(292,59485042142221567771490256506192969732),(293,102266259734690),(299,1657386790648389669),(300,1603336999258267693),(301,126034501461787381667758092),(310,5132068672287477190466749028606100),(315,10551758312384208519190),(335,14610298719827592028177),(337,1441187619047596049),(341,1387177408666705956),(343,1441187618913361937),(353,15385147562958698979373),(363,869296994543485073),(370,1112492474403037348),(371,1333091880732491801),(384,837769598330101906),(401,11437445232199360462895),(407,136904701436071),(414,855785096552431766),(418,123157382619188),(433,1139537711398584407),(436,140754468790462),(445,614076294861681134167680811156),(450,3210102802479491235860),(452,9224480046622017315003),(470,153825244208546614981317006071542401179673),(474,2535605765745018684318307206922268),(476,8301904129063793213597),(480,77380587615828638348787869),(493,1135011022027219100),(503,32038858770779428822024222),(504,869299743725289634),(509,105015642783906),(517,2150190453584401461496005454520324),(522,1035890043883544624),(523,33551602663459632861003820),(530,80273342496835),(532,1153060608667033757),(533,1491011),(534,138554573168781),(535,887298196832829572),(536,896305396087570564),(537,950348591616016516),(538,124804368744580),(543,1459221259950268420),(548,125358017388676),(557,12027736550504854511622),(562,9187550532977523703905),(563,126457663250566),(564,13577312605488510722117),(568,11807303351597028188180),(574,15053020595190753755202),(576,923326993851793540),(578,20771337592410081520240230993746149422),(579,932334193106534532),(581,13209409044479287418887),(582,986377388634980484),(583,197367706468360),(584,119860593524899),(590,13577312605486631723077),(592,14942340129099094704159),(597,1153060606586691772),(605,1657386792527716400),(618,2398355985746165399560),(621,11437373174605322559519),(623,1585335794821341201),(628,2271892347914856037619194541916176),(638,136905372770488),(639,139104932700348),(646,120410953269398),(649,1126035161940902037),(666,126457663250599),(673,13171484234765509861417),(695,9445818456958303469725),(696,16644251744),(700,77380587593317786634698909),(710,32039855021073394857164830),(719,756685010740740136),(721,15436906723),(732,1049447026616762533),(750,2924887),(755,1071984270166769830),(768,1117020816129425449),(770,140754468700333),(773,8707894651363545030829),(775,3984951637365066612804),(776,279807395833728110513388732462),(777,26296534932597334048186376),(778,10367565622014466637846),(785,1603350193599430733),(787,277331515939669825596911108140),(788,136902083346496),(789,13429788191944442740780),(799,1080994217999302828),(800,1135039063399170220),(801,1135037413527748780),(805,1648379043718479918),(806,1648378493358686254),(816,1080995317645164718),(818,114852565098909483380736049),(819,1711436584052031547),(822,911213333594141958286417928200),(826,9335137999114995163298),(828,76473634974183186220122274),(830,9076883579881353781410),(832,1153060605714145459),(834,636377351706831180215142916232),(835,100617461989529),(847,15237573608719084118071),(850,950360688727212182),(868,2398346971949840891912),(870,6789217068525882196125),(898,1157556511042060466),(900,1657386792527700016),(906,17181819070),(907,125355601207437),(914,11363649245956354228265),(920,15101067328),(925,2398346971950914764808),(927,194065480204308),(930,1751936540138848260),(931,3481897),(932,1769950938648330244),(933,135254360244374),(934,1121500773102297238),(935,124824616366432827151122451),(936,1823994134176776196),(937,4169401060401426366472),(938,1842008532686258180),(939,7748447747163028619411),(940,1265544484197122068),(941,3514653),(942,1445717610041311280),(943,180871340670984),(945,1585447395251560456),(946,3318031),(948,3481873),(949,3547409),(950,1751958533056086060),(951,1769972931565568044),(953,436899746759098376),(954,4990064567963310287404147288637574),(957,3449113),(959,3514649),(960,3547417),(962,3318043),(963,3416349),(964,1607847196626649136),(965,3547421),(966,3514655),(967,3547423),(969,279808000370424893023302664236),(972,3252519),(974,1139547611097522360),(975,128463605808585524549951529),(977,3449129),(978,163279154626568),(980,3547433),(981,14352044320389790793794),(982,14499618272979467206722),(983,1783483730447679532),(984,12876304794493026664514),(985,1819512527466643500),(986,1842030525603495980),(987,14942340130748496445506),(990,1396146124343336982),(992,15385147558008749203476),(993,3121461),(996,14056905428455328612372),(997,2548009),(999,3449143),(1002,3547447),(1003,869298094457921684),(1004,2398355985746165415956),(1005,80273342496875),(1011,3547457),(1012,3252549),(1014,106115154485405),(1015,3318085),(1017,3318087),(1018,1026900988382969956),(1019,1441187618040832017),(1022,3023177),(1023,3481929),(1024,235852828254300),(1026,864771401797632064),(1027,1134987379439861884),(1028,14610298737421724516418),(1029,1080944183911415920),(1030,963850593599782998),(1031,819735405523927094),(1032,1035908187637710950),(1033,139104731668718),(1034,105015844151461),(1036,3449175),(1038,3514711),(1040,262472305979671133941301526556),(1042,1445688469291941924),(1045,684627416702812184),(1050,3514721),(1051,1008886589873487968),(1053,810728206269186100),(1055,3416421),(1056,1896106160080855138),(1057,3481957),(1060,2941225),(1062,34156213174254881468710950),(1063,3481959),(1066,911199133069738041490151178309),(1067,2271899778577775274351287710793772),(1071,8523251547150365327510),(1077,3481969),(1078,123155503570968),(1081,1139534415548293293),(1082,13134568224770857803817),(1083,196264503443464),(1084,15385039458423552778281),(1085,1134992872366907445),(1087,138546787393623),(1088,51177428023221085793878941840464576518),(1091,1108018012437708962),(1093,136354073264332),(1094,1080947483116970008),(1096,756683909819277361),(1098,1139548157295960173),(1110,548888),(1111,4612194980714980483113),(1117,126457663250575),(1128,9150616485492067344532),(1134,130868618288730361684992008),(1138,421967749017621098016838501415330152333316),(1141,136901277966388),(1145,80273342496798),(1151,8264956589474239512672),(1158,136902083264576),(1159,4169401036213244305413),(1160,4612194980714644938793),(1161,11437373174605322534943),(1162,9445872508950931800237),(1164,139104396042430),(1168,8560329705973257527462),(1169,8560329705973257527465),(1170,85768417239068),(1171,1121500773102297223),(1173,77380144857964065217847501),(1178,1107986675685154966),(1184,810742502202318997),(1188,136901412257846),(1189,124829855448948881513439282),(1190,1387141674270367764),(1191,77380587633869427754893516),(1196,881501563282706316697627066372),(1197,1040432130579177619),(1201,1153045213624926365),(1202,9261130317297867784340),(1208,17614096554156082120614521895129235460),(1213,6789226075725002719382),(1219,14610298723676822274079),(1224,9445872511697831805110),(1226,1022563257273840241868556894227),(1228,1085494515803168934),(1230,136343804436535),(1231,1130534910794539170),(1232,77380144857966262831538351),(1233,140754468479159),(1235,136349240836228),(1237,1153060608666992797),(1242,20856405592772658254225414),(1249,2150098843603384418180325745795078),(1255,26296534932603932728795161),(1260,122113314174702019414540329),(1265,10920927390935567114248),(1267,77380144857966263972266129),(1269,13135667103081949831245),(1273,1441187618913443871),(1274,76473782579684604398510133),(1275,64680704482127553788846088),(1276,18610530701354691351287750754771795977),(1277,106115691282594),(1278,3023205),(1279,3383639),(1280,1135032458006888515),(1281,3383607),(1282,2547993),(1283,2287643992258225815572),(1284,3416445),(1285,563012082338471996),(1286,9335097462319832473764),(1287,1071984270166614182),(1288,1396149973036736534),(1289,11437373172956055117855),(1290,140754468831452),(1291,3121521),(1292,11363464594523139842073),(1293,11363568183911840456729),(1294,139104932954332),(1295,1157564209166024768),(1296,9335174030110769250488),(1297,1612349146651205702),(1298,139102986444988),(1299,3121473),(1300,141303955292224),(1301,1441187618913329169),(1302,139104932823228),(1303,139102986444981),(1304,170981642215516),(1305,17247993920),(1306,2941271),(1307,1400652473018236948),(1308,2892097),(1309,262463237744553761983627837444),(1310,1878030185027371028),(1311,1153060609606656188),(1312,1477224662806372377),(1313,139103322210492),(1314,309521886228302928163606331430),(1315,1400655222267109407),(1316,1603340847750209572),(1317,84122639171612),(1318,9445602257235134111805),(1319,11363649242107861958661),(1320,193528878473313),(1321,3023207),(1322,9445872508951536042172),(1323,1153060608666992819),(1324,170978420703280),(1325,262470492037476332793191841836),(1326,1085498914319466658),(1327,103366442524819),(1328,896315842521899142),(1329,9335178524913699397813),(1330,855785096552530070),(1331,9076653869361651695763),(1332,136343133036567),(1333,140754468380829),(1334,175934678769712),(1335,9076843046387410083975),(1336,3416373),(1337,138555176222817),(1338,8781695141206178586793),(1339,7010591510958125162646),(1340,2398346974700297912356),(1341,139104932921528),(1342,9445854497302006636713),(1343,1032519373351505834276999733268),(1344,3383655),(1345,2941285),(1346,77380587593335931865440464),(1347,828762948696850582),(1348,16980385980),(1349,70126220762169645747732615),(1350,9445872513899069612189),(1351,7932928714643804045462),(1352,17613609726801645310645872814238875652),(1353,1860016886029533206),(1354,3121509),(1355,1391681012522254396),(1356,180333263233032),(1357,1121498015665127448),(1358,226503757905980),(1359,4612235510912603635741),(1360,30527590802285351592599560),(1361,208915598770267),(1362,9224412492627606724791),(1363,9076816018191838306482),(1364,83569393983512),(1365,3449161),(1366,436899746759081992),(1367,235851754471504),(1368,140754468913390),(1369,83572547723273),(1370,195720251220004),(1371,139103724904623),(1372,76171182117838041390874820),(1373,1139514621721690274),(1374,3023145),(1375,115461875466333),(1376,4612235510914415722556),(1377,76171182117838041390874757),(1378,136899399000088),(1379,1387141674270367780),(1380,940942028867029695485570416676),(1381,828762948898160788),(1382,117659019255848),(1383,1396149973036736550),(1384,1139514621251829917),(1385,13134545706772720951337),(1386,3121495),(1387,2810167),(1388,10920927384338698674214),(1389,911234489795985226393818087465),(1390,4612172460519632535612),(1391,11437274089915626545177),(1392,72846082535910472508784797),(1393,194068164886588),(1394,1261055726500126740),(1395,2398355985748044693540),(1396,193521630584924),(1397,633898146676441616215547707565),(1398,131955757547617),(1399,9445818464106941382829),(1400,138000387637410),(1401,4612235516959917588540),(1402,4612235516959917514800),(1403,26297162157928486757777430),(1404,105559626539072),(1405,175933739245628),(1406,131948912320599),(1407,3514697),(1408,34155733378734739530481672),(1409,34155733387751284634075144),(1410,194073801728008),(1411,26296534923593984560586777),(1412,1787965337157812228),(1413,9445602263833815408807),(1414,176478126571600),(1415,3579082725450198794288),(1416,1711471770639220828),(1417,1261030437330010129),(1418,1477219165248233497),(1419,16644833367),(1420,14020088513049064480837),(1421,633883637721715641268445642897),(1422,846777897297813668),(1423,1139532215585407016),(1424,76473450290564718738555040),(1425,1040433780048076967),(1426,1477242806694625288),(1427,12101573072442370629657),(1428,3547445),(1429,1121496924677243028),(1430,940942028867029695485570678852),(1431,869298644079460514),(1432,851279847053607069),(1433,563012082002829357),(1434,8855193813449732988937),(1435,4169459609949858037808),(1436,4169450602750603296816),(1437,508960090381402120),(1438,141303955292272),(1439,2531609),(1440,15089828501747556081668),(1441,89464680070542517336350758),(1442,1121499673590669445),(1443,828761849185280148),(1444,2951794317512816099336),(1445,4169401048307872243732),(1446,1121499673590669476),(1447,4169256928720676110353),(1448,92368640614409),(1449,154487894016080),(1450,3579082725447514095624),(1451,2398324448454548594696),(1452,170975736021000),(1453,1771072098453726330888),(1454,9445818464106941358256),(1455,1261038134985170951),(1456,2629913),(1457,2398346971949840908308),(1458,2398355979149095649300),(1459,11437274089914821238809),(1460,140754468872423),(1461,9187442420738211446838),(1462,100061396803607),(1463,117661570228358),(1464,93095405623582556569378866),(1465,14020088513050473963580),(1466,1265540635704983572),(1467,30527332525343722908581896),(1468,153933305774085),(1469,100062068400182),(1470,10920927384338228887577),(1471,1477288985042141192),(1472,99140034721629315506159624),(1473,92365487005736),(1474,1126035161940942995),(1475,117659958779958),(1476,1044961022799282309),(1477,1540278906014556182),(1478,153934379556886),(1479,226502146990102),(1480,176473294159880),(1481,2398346971949840908296),(1482,2398346971950914674710),(1483,1130533811484336284),(1484,1261037034399662085),(1485,10920927384338228887560),(1486,14020088513050473963612),(1487,163279154610184),(1488,7674638256168252850185),(1489,62870636653085369849487502),(1490,13023964316573926596628),(1491,1108009767241474203),(1492,1153058409375260853),(1493,14020088513050473570349),(1494,215426352397781691466688806934),(1495,623979815286658158755778363540),(1496,216195324652494868),(1497,136905304703072),(1498,138555176222816),(1499,2398355982998929981462),(1500,106115154485398),(1501,1771072099553237975048),(1502,1441220604597764125),(1503,1008859098927800343),(1504,1333091880732508185),(1505,117658684162199),(1506,15237506057473788264470),(1507,633883637795502616463772221585),(1508,77378373745326614956474513),(1509,5192923325110599020957758645354656),(1510,1477242804882251784),(1511,117657945956485),(1512,66497856833787026402869393),(1513,1076487317018214562),(1514,5192891141994123632034088530215056),(1515,1607853794636169276),(1516,1085473625350774946),(1517,869298643609600157),(1518,33249260460539738727956502),(1519,864738961506115607),(1520,633900866575063791049565986994),(1521,633893309312739995191453434013),(1522,9076694401758298259591),(1523,3984951637364395507720),(1524,119988322751631005075972102),(1525,8781695141208258961583),(1526,1481746407060275248),(1527,8892199939423304171680),(1528,633883637574137181230851162269),(1529,1711436585125765173),(1530,1153060609605869629),(1531,9076870067985174544455),(1532,633901773896261945780009869336),(1533,13134568224771730079753),(1534,208915598762076),(1535,633899656173292975843179880608),(1536,8523224525002509566087),(1537,8523251547150365376687),(1538,8458398706495536285315930752720937),(1539,1153060608667295932),(1540,869295895434641574),(1541,20828717869472982687118714755260691850276870693004),(1542,9445872513900143747260),(1543,1080981565830127687),(1544,76473745596095335159365794),(1545,8560320698771720708229),(1546,1153056760510832830),(1547,1022420481855627428),(1548,180333128056840),(1549,1477242804748099601),(1550,1022418282630906004),(1551,9445859000898815402159),(1552,17614238568165740544017971682778382365),(1553,8449626707038779580580),(1554,1477224662806372369),(1555,72846082535909922618753184),(1556,1139537714083274914),(1557,1914091971422199856),(1558,1612349146651090982),(1559,9298023808193663434908),(1560,8449437547608159715461),(1561,9076874545743393079471),(1562,153933305774097),(1563,202865264607240),(1564,1612345298225864751),(1565,1080943079768596521),(1566,6789226077374270161046),(1567,66497856797758229383905413),(1568,1612345298226176038),(1569,8855301943827497287845),(1570,846777897163571333),(1571,77380587359119061139497122),(1572,139104865722574),(1573,1139536612759691426),(1574,15385147566807594008612),(1575,1139516821281816738),(1576,1153056760510529715),(1577,9076870068535266418886),(1578,70126147164342885991891080),(1579,9445840983751526809762),(1580,9298194926832661831741),(1581,84935303401666118748135477),(1582,11438134382452713906198),(1583,1130533264211607716),(1584,77380587570812985120686244),(1585,1477242806694608904),(1586,517249969098023311461261407400700556984364),(1587,1080994217999302821),(1588,1080994217999442085),(1589,76473745681688467896443048),(1590,2150190453584585897409895756611588),(1591,140754468913342),(1592,1657456062096048176),(1593,633901773084911518939671339176),(1594,14647012062339038109700),(1595,123314603042287727034376258),(1596,13577312605488041033805),(1597,1085491220019675281),(1598,130307430326404),(1599,140754267586671),(1600,1441214007528095785),(1601,122113314206249757130080309),(1602,1116998822943662096),(1603,307042076661112988414421516332),(1604,71335183677961894706487477),(1605,1396163717401862163),(1606,1396149973036507155),(1607,140754468659390),(1608,106115690315806),(1609,869298094457921700),(1610,1080994217999442092),(1611,37782916823603376103587876),(1612,1396161518378606614),(1613,1333088032240345093),(1614,77380587498728999716487330),(1615,10920936392636995239944),(1616,1261038134314082312),(1617,1589907011594821640),(1618,13208332681418425950249),(1619,1265541735216627734),(1620,1153060609472446652),(1621,1261144238796775432),(1622,235846922059784),(1623,153933305790481),(1624,14942159953224739758086),(1625,981897982156210240),(1626,70126220726137000102527111),(1627,11437373169107428777991),(1628,139104731275454),(1629,53199119357155448965939336),(1630,9076667383459068944534),(1631,115461875015701),(1632,114859759342597481028878381),(1633,9224480046622017233043),(1634,869283249304879120),(1635,11437260579116744433689),(1636,208924121587772),(1637,68916889231285583149793437),(1638,14020088501504192159789),(1639,1711436584052023325),(1640,137454927143102),(1641,1711436584052072507),(1642,2287643984011888607240),(1643,1914056232663285768),(1644,9445602261634254364733),(1645,14020088505352482988085),(1646,196819494387791),(1647,906280311750288467691158683694),(1648,9445818460808339390640),(1649,168797668150216573936684183442075429158916),(1650,1153058409375260841),(1651,77380587498735597255950484),(1652,11806425149670295044141),(1653,140753663484094),(1654,120960709066900),(1655,14021128846212858257453),(1656,114861087508179586625601596),(1657,1477234009393643528),(1658,19949194611138482535448580),(1659,108312969494662),(1660,309514328670817699280801996825),(1661,1026940575633997924),(1662,1765472634030112814),(1663,7932969250889076744342),(1664,990910128676315293),(1665,963817602948472855),(1666,7674638256168252850309),(1667,11806479219254303899693),(1668,11437229051169768464409),(1669,1139545961830031567),(1670,1121527164670107874),(1671,9076883578782177681577),(1672,139104395952316),(1673,194065480204296),(1674,14905446628855839596585),(1675,8892375605650314944687),(1676,981902380337037398),(1677,633901773896662832675353378978),(1678,136354475475031),(1679,8412706209390170570900),(1680,9261373541367982907558),(1681,136905372786785),(1682,2941239),(1683,1265545583842869270),(1684,139104932954300),(1685,911234489795985226393683623982),(1686,13577366650332836921392),(1687,1085473625552068770),(1688,1477236208484065350),(1689,103366442524835),(1690,76473634974183185817444514),(1691,1130504673687797908),(1692,1108003719927218247),(1693,99515802632220),(1694,7121271974300132548756),(1695,2398355985748178911254),(1696,14020088513050138124341),(1697,4538191810197216223254),(1698,1711436585126035547),(1699,609136625549358428175966994566),(1700,9445859000902171279566),(1701,9445872508401847296206),(1702,9445773403368434622639),(1703,2941209),(1704,119859250946199),(1705,66498484090639526938181777),(1706,9445859000902238060719),(1707,140754468872397),(1708,136349643186263),(1709,633900867054719689705102229678),(1710,9445872507299181199522),(1711,9335178533710866424028),(1712,9445872513900143747292),(1713,940942028867029691635065167925),(1714,1085494516742758562),(1715,8523233532201361793186),(1716,1612350795918622799),(1717,74357498236005668575559814),(1718,68915560935102388437680260),(1719,9335178527112722612397),(1720,8892375604550803300525),(1721,1153058409375654072),(1722,136905372786872),(1723,1153058409979633848),(1724,1085497268072390820),(1725,9445854497302611009720),(1726,76473745654667421699965096),(1727,1121526065091354820),(1728,1585329197751697425),(1729,9187519006128649724039),(1730,9335174032860353700024),(1731,9335174018562809831586),(1732,136900472651816),(1733,9335174032860353331369),(1734,609136019573626447386241253544),(1735,16980123805),(1736,1121527164602982497),(1737,1153058409308528824),(1738,633883637721724649017456173201),(1739,31133049957879182753316889),(1740,16980582590),(1741,9445561728687987327138),(1742,137455665160382),(1743,1477242804882317329),(1744,1603340847884836900),(1745,14020966716625669070893),(1746,12617964804669589348377),(1747,9224480049372071608498),(1748,139100570427549),(1749,9445859002551438721230),(1750,1261037034668236822),(1751,16710893635),(1752,136904768495797),(1753,1040457421158686884),(1754,140753663148207),(1755,140751515803838),(1756,9224480048822248685746),(1757,140754267545831),(1758,140753663287486),(1759,1067452079008948356),(1760,8117414157133615865989),(1761,9076838540037729075366),(1762,1135039063399170237),(1763,9445872513898734166173),(1764,1139548160517439645),(1765,1139543210634780829),(1766,9187347846801680384133),(1767,2695489),(1768,9187347846801680384148),(1769,11437260579116945760281),(1770,9224493560170953719986),(1771,233650919079944),(1772,13577312605486631624745),(1773,9445746396615688069277),(1774,1080994217999245484),(1775,1441187618577842207),(1776,9335137996365948010660),(1777,34156213174253781957345348),(1778,71637304344289428509073540),(1779,15680241429891399680048),(1780,231452566929476),(1781,62871706577752443885592712),(1782,9445854497302006735029),(1783,9445818463007429746864),(1784,77380144848956864486310063),(1785,1076487319904272581),(1786,70126220762173494038659208),(1787,9335137994716412084412),(1788,7932955736241568268438),(1789,139104396026076),(1790,11363649242107862130708),(1791,139104060448988),(1792,16980476129),(1793,77682044239922806981468310),(1794,626472924366137506478169587824),(1795,262474118076966323544475885574),(1796,98967322140813),(1797,13208620918393862373446),(1798,1031424932129874068),(1799,1044961022799282325),(1800,1441220604597878837),(1801,4888635188481643205669913334481065),(1802,8523251547150365376678),(1803,1071984270166999238),(1804,1837528577592639554),(1805,1085495069048881318),(1806,103374594950219900188172295),(1807,1139536614974398628),(1808,123158187925568),(1809,1040457421293019305),(1810,1121496924677243037),(1811,9335137998564367016093),(1812,981897982155882520),(1813,99516138307731),(1814,77380587633858430155210914),(1815,6789217068525815013509),(1816,8449626711987856973988),(1817,16643702808),(1818,15385147558008279416877),(1819,131957436235919),(1820,633901169285962898889598427296),(1821,1603411766250586148),(1822,1261030437329993745),(1823,950360688592978068),(1824,17181425775),(1825,2029367050631957913622),(1826,1121531563320606904),(1827,136905372401833),(1828,1108003719926571031),(1829,136904768757944),(1830,16711680064),(1831,1657386792662081584),(1832,1585335794821365789),(1833,193520556802065),(1834,70126220951341721758015622),(1835,136905372786914),(1836,9076653871010986516646),(1837,131957302001805),(1838,15385435793333240111145),(1839,138003474841748),(1840,76473634974183186220163234),(1841,1540287703248216083),(1842,1153058409979240617),(1843,4612194980717128286268),(1844,262474118076930293647676858374),(1845,1612349146651205719),(1846,10330568524684251570196),(1847,1139534964633034930),(1848,9445872508950931742893),(1849,4612194980717128286244),(1850,32040076400016677881266206),(1851,1540287703248683030),(1852,1603343596529541197),(1853,93702598165064096694992915),(1854,1648378493358686247),(1855,732948758531360015135107252228),(1856,4612194980717128024093),(1857,1044962120431952038),(1858,69823804902881143901438114),(1859,76473745033092598535217174),(1860,1657386790648406055),(1861,15385071001762416369684),(1862,61147003104704680988997221355635703874),(1863,124809335308436),(1864,1261055726500126728),(1865,16710811672),(1866,704536),(1867,484580037223544979833145699940831188074540),(1868,136905304703000),(1869,1139547611097129129),(1870,252559716987521837668862312452),(1871,71939646596753318401589398),(1872,8412679160296561352741),(1873,544759510679549845812714553484),(1874,51177306242105847302383458256748167174),(1875,16980582638),(1876,1008926177124515936),(1877,262470492037476332790507159556),(1878,122113314174702019414515753),(1879,77378373754336014173970577),(1880,123157516836918),(1881,154486752985096),(1882,864795044384989340),(1883,846777347407683748),(1884,14610298741270619193410),(1885,1031424932129742981),(1886,1126030761008660642),(1887,1022421581635739802),(1888,9076870067985173766183),(1889,11437373172956055117849),(1890,130856984780990),(1891,20771337592410081520240228794185924652),(1892,117661570228361),(1893,132506655170726),(1894,10920927384338698674184),(1895,9076870068535266394247),(1896,1612356293946564646),(1897,119989097627488584571437060),(1898,193528878342224),(1899,1932073379146440726),(1900,10330568516986596392967),(1901,309519165997544756919495245870),(1902,202317723459632),(1903,1261055726097432583),(1904,8296352310013454361379438493581316),(1905,1126036812013772990),(1906,1477237308465479748),(1907,5756059726129482072092),(1908,1153058959534121150),(1909,1477288985041903641),(1910,13577366650333441073200),(1911,732949363068065805943653335046),(1912,1062975421308764293),(1913,846844681832268996679970267158),(1914,860289795288826018),(1915,626466576952146184164456439976),(1916,1711436585125773371),(1917,13577884562641187070032),(1918,13577312604387119996945),(1919,11363649248705133256724),(1920,14905446623357811671084),(1921,1711436585125814331),(1922,869295345343078550),(1923,74357498236005667501957255),(1924,74356059178275094828253334),(1925,881506399244252698647162331172),(1926,227056332455986),(1927,132506655170758),(1928,855784546461073558),(1929,1153058955842650176),(1930,14610330271413866733609),(1931,6752310066280509128768),(1932,16980123831),(1933,12617964804669589348371),(1934,140754267152567),(1935,77380587593330983257538729),(1936,1085497268072390852),(1937,626467786025566774630070681732),(1938,11806335077677747380245),(1939,77379738826905519119466656),(1940,13577312604387119996969),(1941,14905446628856175190060),(1942,17614218278324869805389448653153091628),(1943,140753999085795),(1944,141300197097568),(1945,9445602259984517972128),(1946,77378373745326615426252960),(1947,75264155684703895750516887),(1948,55617340012292486455304215),(1949,1387176309222187044),(1950,11806208975238779478053),(1951,14905446628856040955950),(1952,6198808639032118452264),(1953,114859316620739711664037924),(1954,1540278906819895303),(1955,101167217795220),(1956,1837529677708247086),(1957,13134644792563807584292),(1958,1040457421158785193),(1959,1130507972356915350),(1960,1085469776657326242),(1961,14315123785353289572356),(1962,1031427681043259561),(1963,2292174748148336378253797992267806),(1964,194068164870192),(1965,77380587633858429484122274),(1966,1400676115538296870),(1967,702609372504858647),(1968,9335174030110030921758),(1969,11363649245956488470569),(1970,10847144917140509089798),(1971,9445818456959310487712),(1972,1477231810236170308),(1973,633898145016045481903791554720),(1974,75264155684703894810968198),(1975,1616848896913981462),(1976,16643792983),(1977,428359293447726618612752400430),(1978,1153058409308160169),(1979,9335097462319832473769),(1980,136349105725449),(1981,74357830281905344559308966),(1982,1117016417277452433),(1983,13614192578987347722262),(1984,1261055728110739476),(1985,1116984526607818884),(1986,9335178533710396661980),(1987,58337681405931764137042065),(1988,1121523315976298665),(1989,623994323909329235073576566948),(1990,3023169),(1991,37783101282035265012547652),(1992,1139547610493132969),(1993,6936804533563708219540),(1994,6789217066326523355284),(1995,1157562008867749952),(1996,13208377720165357772847),(1997,202864257908784),(1998,1950106469487812616),(1999,1441214007528112175),(2000,508945242477723665),(2001,1080925489058750487),(2002,815249950523097250),(2003,446468079719961639672241948649216935002116),(2004,507587455961990950708201242668),(2005,1112516666678870180),(2006,3579082725450198777904),(2007,169876224393236),(2008,609126650177158998776142250116),(2009,1121523313090568342),(2010,1035927981732978822),(2011,1396207697397170198),(2012,3456759799952473744267448106246252182475317270),(2013,2150098845719631791801134055735300),(2014,4169256927621164466193),(2015,74355727132375418844422291),(2016,9445854497301805334697),(2017,10884056438381289766978),(2018,1481746407194722384),(2019,1441214007528095789),(2020,2150098845719631841347876782391300),(2021,279803768539647828825739567125),(2022,3984960646211910934569),(2023,3210102794234831904775),(2024,139102986444957),(2025,15100985398),(2026,49183728018801218013165088064927760390),(2027,42540285907390561996526975170991505576),(2028,42041825416410042745706835391311839394),(2029,36997716954740925359774937684648262051865944965124),(2030,1391626030229389320),(2031,851279296895164548),(2032,70126220951326327857029282),(2033,136345280520215),(2034,1265544484197007380),(2035,76473745654661373311590487),(2036,1153060609338433743),(2037,77380587593305691470004386),(2038,9335137972723360481437),(2039,810742502202318983),(2041,16980582463),(2042,1441290985690112048),(2043,1261055727171215367),(2044,2398346971950914674708),(2045,1044962122512392367),(2046,11363464594523139973161),(2047,16710893598),(2048,1121523863517585577),(2049,9335079424828760301736),(2050,136904701681871),(2051,864796144500654254),(2052,3023159),(2053,11843201538727361036295),(2054,123616834497173789994262572),(2055,15089945617330784911409),(2056,76471347307691621823561876),(2057,1139532215585308700),(2058,1843230),(2059,3726481021160122425364),(2060,71637414880632635242348680),(2061,1261144240944259092),(2062,1044962122512277637),(2063,1955580071587468197908),(2064,3209972179398599802899),(2065,574474000446768720772995268740),(2066,125351037247575),(2067,4624669193401120504488799032778772),(2069,14905446628856040898589),(2070,136904499298400),(2071,136900472733736),(2072,74355837812836562566922390),(2073,1387141674538803220),(2074,1153058409308233897),(2075,1261144244769464342),(2076,1116978473051824149),(2077,10920765248154238066696),(2078,74956610765771158812041224),(2079,125908712800453),(2080,1261055727171264537),(2081,1261144240944390169),(2082,1747451636101980164),(2083,1477225213166403592),(2085,1477288984370815001),(2086,119687825583426245512011807)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743026,get4 s2743026 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743026 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbb40f58ca7027d 0x2cfc4a643ed823a 0x2f0c78b4ff1827e 0x8f40d681ab1216) (w 0x242e3ac813e847b 0xbb408e8bc381da 0x3b0c76b87d29e2f 0x3b41f64ed78242)) (q (w 0x34c626b8d3087db 0x39820acc1590725 0x1ad2730c3cb13f6 0x6bc24890298a12) (w 0x18d469441ad835a 0x412635b8e6113f6 0x544c884330711 0x1b6c0d68019001e))) (q (q (w 0x31f428e438998de 0xc041eb800b01ee 0x181450a86b50706 0x168c1c485630a12) (w 0x1b6c1b5879d09fa 0x23ca1c4cd570d6e 0x3c00a83d78b06 0x31bc71685630032)) (q (w 0x14ec1c48fed1d6a 0x1b6c35b8d57035a 0x3ad48038c6e8713 0x3ad60058c7c8f3b) (w 0xe2473283c10f39 0x3b5c40743898d6e 0x38a41ee83fb1ec2 0x31bc00c800f002a)))) (q (q (q (w 0x18d42bb85632026 0x6b41c48d290dfe 0x14ec6ab86b70db6 0xe2432a8ea68713) (w 0x1e761b28fc08783 0x231411e8ed71145 0x1de211ec51f11ce 0x45c6d680ed1d16)) (q (w 0x22a449788cb12d6 0x3b5c71448a391da 0x3c00a88f30036 0xfb447d48c58032) (w 0x230c45088e90cb6 0x228c46285831d4e 0x158c27f8c4b07ee 0x34a430b86db1c5a))) (q (q (w 0x14ec1ee823d189e 0x36641fc84011b1e 0x48408e88a0847b 0x8ec11f83fe87db) (w 0x147406c83009147 0x2cfc6fe40d98d6a 0x3b5e0768dad118b 0x2362462c8c50285)) (q (w 0x51276bc9cb1dae 0x2fd43924eb39d66 0x2e6a5fac2ed1f9a 0x512424cc411092) (w 0xe8c0768f619fca 0x3f963bc81429f9b 0x16f26e3c5771b8d 0x401e3168a210a2e))))) (q (q (q (q (w 0x2f0a3afc75f08e9 0x40fa5e1c2ed0746 0x3c7e6b08f1f0dba 0x145c81f86dd1ac1) (w 0x18b46c88d7f0ca2 0xc9c34c8f5ca027 0x160c1d64f5d95ee 0x3d7434e8e86875b)) (q (w 0x2292827c45103d6 0x14ec55450518a76 0x4748278b82a0a7 0x348c49e5055a0a6) (w 0x416648c88faa0af 0xbac69185091b71 0x41641ee83251fce 0x50c3bb8a030b06))) (q (q (w 0x1adc36d905700f6 0x17126dcc11d1aae 0x303418790578a2e 0x1b6c6fd862d0bee) (w 0x6bc72b891ea0b3 0x416682c84fca0b7 0x416482990551b71 0x171c0a38b7aa0ab)) (q (w 0x30445bd505d8a3e 0x416482a905d20b6 0x365c34e8f5ca0ab 0x319e63386fc9b2f) (w 0x18d43418c0b0339 0x1ab438b86fd1a36 0x146420d8dd1063a 0x400c6398ded1a5e)))) (q (q (q (w 0x14ec5358bcb18d6 0x1a0e1e3835f1a66 0x17dc6c286a3200d 0x1a0e726835f0d06) (w 0x374418e86ad18cd 0xd7c63985730a32 0x10dc43a4717878e 0x2f2e35586170a3a)) (q (w 0x1aac34d8e3b1abd 0x20fc2b58c050e4a 0x2f2c37f4c058372 0x3946028395180e) (w 0x2f2e41f856b14fe 0x25062e189410a39 0x301636083fb18dd 0x252c3df4c0b9236))) (q (q (w 0x302c4b482ed060e 0x254c0dc897f0c0a 0x2f2e5388bca9297 0x1d7a605c1eb1881) (w 0x3fac64e4c6788a2 0x39c43608d0b035a 0x6b66ab86db0ad6 0x6ee0dd843d0b59)) (q (w 0x3fc20d4cc4f0351 0x15cc75445ad823a 0x37c41254c4f8ac6 0x1aa436f8f771ea2) (w 0x28ea635c5f90c5a 0x4746cb4a3b85e6 0x342a68dc1eb1a17 0x3aaa6c2c1eb08a2)))))) (q (q (q (q (q (w 0x39dc7318d690a06 0x37c61ee8e409b2f 0x35c0844e4d978a 0x3d462f78fe09d57) (w 0x252a51bca371d85 0x252e36d86ff072a 0x252a7f5c1eb137d 0x399449c891b1b0e)) (q (w 0x327432e8ea69297 0x413c4df8aa112a6 0x14ec459807b023a 0xe5430289bd1236) (w 0x271449c82b709fe 0x29c441f8f0a9543 0x1ec0dc821f0f42 0x14ec6c388b312a6))) (q (q (w 0x24e415b8aa112d2 0x185c4e289bd1236 0x2a8627f8395142a 0x4740768c5b027d) (w 0x2dd65ba8e6c98b7 0x3a9a6c3c1b91f99 0x47482789bf0cb6 0x361c4a98c1112d2)) (q (w 0x26f448d893900f6 0x168c34086b49ccb 0x254c1b08f750a22 0x1adc73286db18b6) (w 0x313c2bb88d512fe 0x35f43548c888d03 0x18b46b08a2114aa 0x3b40a24a218bee)))) (q (q (q (w 0x316e29d88aa989f 0x2fd2248c4910865 0x39da644c8531652 0x4844898e658d3a) (w 0x27fc2258ef29eeb 0x78c3bb85e71406 0x3bce08e8cd50286 0x345264ece711939)) (q (w 0x40ac7564e718f6e 0x400e2ab85929d5b 0xa74206500789ae 0x3ab6756904f87c6) (w 0x41662be90070f6e 0x40ee0d880792075 0x28541ca86171e15 0x3c2e36d81b90dfe))) (q (q (w 0xb606382690059 0x318663083130a39 0x2422167c2cf0495 0xac47954d339a66) (w 0x400a82dc40f0812 0x1ec42af500389ba 0x1ec617787248abf 0x4176039843d18c5)) (q (w 0x2d02136c57704d9 0x1bc5cc505f80de 0x191c22b8a22a0c3 0x184479f87b088af) (w 0x1ec67948b431d12 0x2c942378073087d 0x8cc643407389c2 0x1cc2288adb0c9a))))) (q (q (q (q (w 0x1eac3d687eb10b6 0x1ce2708e8d0c12 0x170c2e285a10c05 0x87c21b86170362) (w 0xae403c8c250ce6 0x30963a287ea80f3 0x3e7a643c55719c5 0x1edc82d902b07c6)) (q (w 0x3b4e08f8ed29d1b 0x3e7e3048e6b13ad 0x3bee30386091df5 0x31043d6827f19f9) (w 0x416a7cfcf9f1cd6 0x8421f5063a056 0x23ba832c47508de 0x3c6a833c8ed1e32))) (q (q (w 0x1f43b087490a0a 0x122c23784750042 0x3a32010c8ad08a2 0x4746d6407da006) (w 0x3bc07487548ec3 0x1a6429085ca9e37 0x41a61b188b6a007 0x41ae25384a30b79)) (q (w 0x302c45a506d89f2 0x41be45288a9116e 0x2c52838cd8511f5 0x11448254b1588a2) (w 0x182e3058940a097 0x40aa4a0ce9111ed 0x326473b502b9962 0x41ce01484729933)))) (q (q (q (w 0x41d609f8cb120c5 0x9262288e630491 0x2a045e283210ba1 0x10ec03884728643) (w 0x162c73a88290e92 0xf9428186090982 0x32646d2842b178a 0x2a0418f811d0916)) (q (w 0x10ee4ff8e6308a2 0x1e6c3a48cb116f1 0xae403a448b8f2e 0x18fc255851c80eb) (w 0x1c0c255c2670d56 0x1ce41e38ce714c6 0x2de43a845d18ad6 0xc3c11747399962))) (q (q (w 0x1ce43d94a638456 0x32660ec8ef096f3 0x29bc507828b0455 0xbe42178b230496) (w 0x2d8a591c6a705f6 0x1cdc4c54ce78536 0x32246054ef18e5e 0x41de3738a329913)) (q (w 0x2b9a83cc53b162d 0x1b6c5fa507b8746 0x257460588531652 0x2fd64e9894513ba) (w 0x1c743d48b4313d9 0x257460581eb10a6 0x2d0e4e9894513ba 0x1ec22a1c5431b41))))))) (q (q (q (q (q (q (w 0x1edc53887a310d6 0x15f43ef87e10fc6 0xadc270840f0b02 0x250c8248d9c8f63) (w 0x1b6c6c788c7075a 0x24c4483893f128a 0x24e449e893b114a 0x322445a43ada0f2)) (q (w 0x47476b4c899b0a 0x32244c188b71b1e 0x41e41d682ed0db6 0x361449643ada0ee) (w 0xeb4453c955114e 0x412433c43ada0f2 0x347411e8af88cf3 0x1b4a11ed07720f2))) (q (q (w 0x1adc1fb83551fb2 0x246c4e3897f12d2 0xd141d69077047a 0xe242448fe6847b) (w 0x22ca1c4cd570802 0xe244df89391b0a 0xc7c1b58a7b0bfe 0x8f483c8bf50802)) (q (w 0xe2438d8b428713 0xe2683c88a7047a 0x9264ff8a810491 0xeb620083c11ee1) (w 0x13842a1861b0f61 0x22e45fc88bd0372 0xf0636d88ad116a 0x2bf4244cfcb1695)))) (q (q (q (w 0xf062288b830782 0x24f445b8fcb204d 0x8f41d683c113b6 0x2a844a743ada0f2) (w 0x361c46a85771296 0x271c4b488b300f6 0x1b6c1d689bd1272 0xe2411e840120f2)) (q (w 0xeb63b687b88713 0x1c6c45f43c18582 0x147c397853c8f63 0x251424489ec914f) (w 0x11443d888a70e36 0x8f61c49079047a 0xe2411e871b13b9 0x8f438d89c6847b))) (q (q (w 0x251211ec3450712 0x14dc45f43458a6e 0x1ec611e83898a72 0x274c5e587792085) (w 0x8f439a83450a6e 0x268c4ba48a78f62 0x20fc785492d9b0a 0xadc10f87a114e2)) (q (w 0x27b40dc892d1316 0x14dc03d856b13a6 0x1ec4453871f068a 0x14dc4ee4345847a) (w 0x25721a2c23d068a 0x8f611e83450a6e 0x22ca1a2d0511289 0x1ec658b853b20a6))))) (q (q (q (q (w 0x8f2453d0551271 0x30444b4492da0aa 0x114468d892d1236 0x8f458b87b1114e) (w 0x214c3f38ff4914f 0x22f4455906f056e 0x2ea438b853b068a 0xc921a2c5ff047a)) (q (w 0xf7434e90031a4a 0x3a9c6cc8e870c8a 0x321a496c92f023a 0x1dcc48785810afa) (w 0x2c0c2708b4b03da 0x25bc4b988cb056e 0x1ec68d896112d2 0x2ea42158345125a))) (q (q (w 0x229c2ff8b170e2e 0x114411e86e714d6 0xd1438d8b16868b 0x14ec6dc88b6868b) (w 0x30444b648a793ba 0x27744df891f114e 0x10e43f28e8c914f 0x24c2c0857d0efe)) (q (w 0x260c4b6811d0286 0x276c38b8ba909c2 0x22dc03d88a70bfe 0x8f4535853b11b2) (w 0x26fc4eb899b13ba 0x1c6c1a2893d1396 0x41d21a2c34513ba 0x22fa453c7dd0eee)))) (q (q (q (w 0x21cc602491f8a72 0x22fc6c289751252 0x15ac4a289dd0a72 0xd1429b823d068a) (w 0x3bca11ec3450e3e 0x193c48c807b07ba 0x2ea449c88b312d2 0x415439785f106c6)) (q (w 0x2c5c397853b06c6 0x169c10f4345847a 0x138415b8c631e52 0x169e43587ff0e8e) (w 0x169c25f857d00e5 0x20e43b18901164e 0x1e042c187ff10d6 0x1b9c08e81430efa))) (q (q (w 0x1f8c536407380f6 0x25ac15b85a706d2 0x1ec215807312e6 0xe542a68c7280e7) (w 0x1f8c419840f15d2 0x169c48e8c1086d3 0xd3c70282b706d2 0xd8c554807b00e6)) (q (w 0x1bfc1df899080e7 0x1ce0398b8286d3 0x2c5a1b4c6db06d1 0x1ce11e834500e6) (w 0x30441b4868112d1 0xd8c039891b1166 0x100411e8b170d72 0xd8a039cb170a76)))))) (q (q (q (q (q (w 0x1c6c03943458a76 0x1b9c5144073962e 0x2be21b4c073162e 0xda403983630e2e) (w 0x2c5c29d823d162e 0x1cbc341834486d3 0x25fc38b83448d03 0x1cc3408369143e)) (q (w 0x14dc039c23d162e 0x15ac1888a4286d3 0x12ac1bd468186c6 0x17442b58c070dfe) (w 0x46c24581f88957 0x1e8c3bd81431782 0x103c13880e70fc2 0x12ac1ca8abb1ff2))) (q (q (w 0x262c1b882b7063e 0x1cc2e386810ba2 0x1ec4f68929134a 0x29ac4708945117e) (w 0x7e61b4823d06c6 0x103c3f0877b2085 0x262c1ca84ab856e 0x22fc0fc8ef718e6)) (q (w 0x1cc2b5823d06c6 0x14e41b489ed128a 0x1c7c11e8b6900e6 0x2bac125407380e6) (w 0x1b843718d170bc2 0x193c6b28ee90d52 0x3bea0fcc3f70e56 0x26ca11ec9e109c2)))) (q (q (q (w 0x41c61843698a62 0xda61b489e48ba3 0x16dc13386750c7d 0x311c5a68d2909fe) (w 0x35044c244ff9752 0x194462945b792ae 0x1a0641f8ab48ceb 0x2ad2341c72f2025)) (q (w 0x18240dc8a231506 0x21ce0f28a908e2f 0x1e4a48cc5311375 0x213c6d08e6b037a) (w 0x149c40b881b107e 0x1bb477c86950dae 0x20f431184510c32 0xf94309491d90fa))) (q (q (w 0x1a163428fc08c27 0x3bc4398c75064d 0x19ba496c2ed01d2 0x306428e466f9f1a) (w 0x24f60308346925f 0xf2e31a83cb0e05 0x26e24a5c5371371 0x9cc10f49558a5e)) (q (w 0x255e0dc807b1736 0x359a4d1cb0b067d 0x287e2d085e90356 0x344a098c0090261) (w 0x1b846614a6d80f6 0x81481f89a70a12 0x168470b85e50cb6 0x2a0e35e85ef203a))))) (q (q (q (q (w 0x312410290190c81 0x2bc2548cb6f1d92 0xbec18d86b504d6 0x269c53081ff0a16) (w 0x24a426484610bc6 0x15465a4aa18d7a 0xbec59189a704c2 0x40fc28486e10d6a)) (q (w 0x74454185bf1542 0x17bc80e85a11252 0xe3c2a54a838d7a 0x2a4411582611fc2) (w 0x118c22089290b76 0x1b8435a899900aa 0x1af4102903f0a12 0x152a2ddc5a10bde))) (q (q (w 0xec478b49998dc2 0x142428b89989523 0x16fc0e68fe1071e 0x1ad42f789290b76) (w 0x142435e85a10dc2 0x145c2a5438fa07e 0x1ad41c789a701c2 0x168481f85090dc2)) (q (w 0x38635e85ef203a 0xe3e32d845d1c2d 0x152e097812d085d 0x16ee0a1801f027d) (w 0x11660f984591a15 0x1cee15483a90e75 0x1dec64685bb0ea9 0x26663ee87e11406)))) (q (q (q (w 0x2a8678780611d95 0x2e22585c3af1ff9 0x11f2591c1d9183a 0x4b40714b438a9e) (w 0x3e02071c50f05fe 0x139403c4b4d81ca 0x1ed442c862a80f3 0x137626e8c788c57)) (q (w 0xe541d58a4b062d 0x17b42e048598606 0xcd42eb87109497 0xe0c5f043358d5a) (w 0x107412f824b15e2 0xe0e1fb8d4d0842 0x2da636c86d71db5 0x24725e5c7930cd1))) (q (q (w 0x31fc5e2491d8b3a 0x39dc2a08f9e97c3 0x20fc4ff8a810c46 0x1d7c3bc87770972) (w 0x11442ce85c70286 0x6645ed841c8a83 0x2fe606b813297eb 0x106a602c3af1d8d)) (q (w 0x17d46fa4c1984ba 0xbb451b4c5386b2 0x2040429022946f 0x256c1ab8203045a) (w 0x27fc50d8e7686af 0x4fc3bc877714e2 0x190c3454a1b81da 0x1a2e00189368c87)))))))) (q (q (q (q (q (q (q (w 0x18b46bc4c7392a2 0x6ac0098d6a98f3 0x126c7b441ab835e 0x1b6c38e8c0c98ff) (w 0x32262708e50981b 0x1aac32a84670a59 0x32d635f87130e2a 0x34ca661c4c308cd)) (q (w 0x393a484c909078e 0x160c4734d139f36 0x9e41d682bc9a3b 0x18641ce86730cd2) (w 0x14c468e8916875b 0x4c0068017134e 0x34a613c86689a3b 0x3512699c531134d))) (q (q (w 0x1d0c3884d678a9e 0x20fc5248a4e9b73 0x2d6a524c1bf14e2 0x1e7c3e24df5856e) (w 0x2964192479f8f7e 0x347429b891a94b3 0x381615d840e9a3b 0x5c0068d1d134d)) (q (w 0xea479540138026 0xe9469f4d1da0b6 0xbdc7374e1785da 0x39ae2fa90229c9f) (w 0x3234192806b1475 0x1dec3e781430b76 0x3c540348be89477 0x2b6410d82f105de)))) (q (q (q (w 0x3742034c1b91bfa 0x2ae256cc2f7165e 0x2fa63ce85fb0e66 0xd026fec53b1c51) (w 0xfdc1aa8f1d0d5a 0x267c20e4e878d6e 0x296a4cfc7150842 0xa9c1598ec78b02)) (q (w 0x360426f86730a9e 0x153c76342a789ce 0x6f479d42b38aaa 0x23ca26fcbab075e) (w 0x34ec28e44e7822e 0x3ada479c54d0ab2 0x313437981b1072a 0xc9a6c0ca090c32))) (q (q (w 0xbac08e88f31462 0x1c1441588071d52 0x78c29d8a7b1c96 0x17d42f08d73101e) (w 0x10d47358f6d0d72 0xd842198431085e 0x12042438d331a32 0x28ea518c013091a)) (q (w 0x9cc41884038806 0x399c5748b331672 0x186447984e11a16 0x1fd44028ea9023a) (w 0x2ae46d88e4b1056 0x109421a86630a76 0x1f6c1b08433085e 0x3464518881108a2))))) (q (q (q (q (w 0x123424084871a66 0x365a51dc8070026 0x164a6cbc9ff1502 0x47422c8d97105a) (w 0x1384307843d0872 0x23cc22886190b3a 0x3ade29b8ea89b2f 0x28ec2fd87f51b2e)) (q (w 0x20ac5188811084a 0x121c6998d190a76 0x10cc3ed848d0902 0x28ee4038013085e) (w 0x36aa6cbc5fb1571 0x28ec764c6db0e36 0x4c2438a310cc6 0x36043428cfa9477))) (q (q (w 0x2ba43b9882f00ca 0x23cc27086bb06c2 0x114421a8e6f100e 0x10bc2198a311022) (w 0x12042438d331a32 0x203c17b8013091a 0x12042438eb71476 0x2d32342c013091a)) (q (w 0x19b41da4245848a 0x169c5ce86f3036a 0x2824626874710d6 0x186427087790efa) (w 0x347c2bd815f0286 0x1cc40388f3048a 0x351c08e85ed0fea 0x10c43ed8435101e)))) (q (q (q (w 0x1a142cf807b0606 0x10bc219853b1056 0x14dc7548d331a32 0x4c2468481090e) (w 0x287c0ee42458d72 0x1b345a382431866 0x1ae400d8d3b1c4a 0x14721dac2f7069e)) (q (w 0x23cc2bd8ae9160a 0x393c403815f0dce 0x10c421a8245076a 0x20ac342859f00f6) (w 0x3aa421784330a76 0x123424084870a6e 0x23cc57442458026 0x1ffc0a38833100e))) (q (q (w 0x114468d8475101e 0x3aa427082451022 0x14ec415807b0a6e 0x34cc68c8433085e) (w 0x4c2468481090e 0x170a0a3c6850b3e 0x308a122c1db0c82 0xa9c1d643b584ba)) (q (w 0x20b448e8bf3075e 0x206c4ff8a0910d6 0x20442708e77102e 0x14dc81a87f51d52) (w 0x198c35b872717d2 0x10bc21287db086a 0x12042438d331a32 0x20ec1098013091a)))))) (q (q (q (q (q (w 0x356a153c401028e 0x32445328a770d5a 0x20ac08e8117101e 0x346435b87270a76) (w 0x120424684871a66 0x42c1b286630026 0x15ee3939034875b 0x1fd430c82a7075a)) (q (w 0x10bc24086e71b2e 0xa9e33184350026 0x282443584691ac5 0x2bdc3e687d1107e) (w 0x14ec415811d064e 0x78c2f082ed0c8a 0x39ac7b685f5101e 0x121c6998d190862))) (q (q (w 0x18640a3883b091a 0x12043738d970fea 0x198c21a8013085e 0x24721d6c2a7100a) (w 0x139c6fe44698482 0x1adc1d6881108d2 0x121c6998d19084a 0x1b9c6cb87f5091a)) (q (w 0x10d4009842f0902 0xa9c40283a50cc6 0x3b22153c1471076 0x51c1a2c3450cc6) (w 0x12042438d331a32 0xa9c4038013091a 0x2c240358b48854f 0x10f421c85051d72)))) (q (q (q (w 0x114430c86990c1e 0x15343b943ad89c2 0x3943aa851d00d6 0x148c2c083ad08fa) (w 0x10e421e853b1056 0x1a6421287db0c1e 0x114430c85030a0a 0x3aa42708d331a32)) (q (w 0x10d46cb87f50a6e 0x10cc15388070cc6 0x12342408487085e 0x402433443ad8026) (w 0x3aa408e84e1064e 0x14ec32285371056 0x17d440781e30bc2 0x204435c8e6b1eda))) (q (q (w 0x365c3fa8619075a 0x10bc21a8663100e 0x121c6998d190862 0x1a74009848d0902) (w 0x34640a38345054e 0x123424084871a66 0x17247ea42a78026 0x39b45cd8b250cd2)) (q (w 0x1fec433807b1db2 0x3a2c41587790f42 0x34643ed80e501f6 0x14dc75484e11a66) (w 0x4c2468481090e 0x167c0a3883b0372 0x11447a440fb854e 0x2c9433487b5089a))))) (q (q (q (q (w 0x1e843fd88670cda 0x15344158c4d00f6 0x6c07d851d0a76 0x24441d883af073a) (w 0x3464219842f0fb6 0x14dc75484e11a66 0x4c2468481090e 0x167c0a3883b0372)) (q (w 0x314200dc619054e 0xd541fb833f0e4e 0x346c244880f1966 0x83c228853b1056) (w 0x17b411d88110cc2 0x6c67d8ab9048a 0x10bc21a86630dce 0x34cc68c85371d52))) (q (q (w 0x20ec153859f0d6e 0x12342438481028e 0x17b46d5401b8026 0x1cc36d871b1e46) (w 0x51c153801b100e 0x346421784350cc6 0x123424084871a66 0x15b428e401b8026)) (q (w 0x51e1da841e81f7 0x149a00dc01b134d 0x152400c42458d2a 0xa9e2d0845d0d6a) (w 0xd160a189b50289 0xdec2e085eb1b89 0x111c0ec8c990692 0x168470682f71862)))) (q (q (q (w 0xc3c5cb85c286f7 0x38ac2858ba6875b 0x1df415b8cd6884b 0x17ac82089ed00f6) (w 0x11a63709028886b 0x395423080e10b81 0x38609b85a106da 0x3860708a831e99)) (q (w 0x10dc03d8dd70ef9 0x3844a285c12082 0x38622589b90b42 0xac73e81c70cd5) (w 0x2f04239879510c2 0x1d1c3ff886b0942 0x1df415b84d909a6 0x10d4181807b0ebe))) (q (q (w 0x25141b9904113da 0x262c07085ef0bd6 0x171c2d289a513ca 0x112c4dc8117026e) (w 0x71e281869e81c3 0xd245dc805d1811 0x4a4406436d85ee 0x3a43a44487824e)) (q (w 0x322c7618006891b 0x3202273c31f0856 0x148e1d586f3144e 0x167e5388a091e85) (w 0x164c13a83df0565 0x39ea159c40f0812 0x6e481046619f86 0x1ce4831466d81d2))))))) (q (q (q (q (q (q (w 0x1ac1244685821e 0x1fc545424980e2 0x1d263bb813c8d3f 0x164a3edc7a5043d) (w 0x201626b87f58aaa 0x2dd2403c45d0ce9 0xe947b0480f85da 0x32c26380c09023)) (q (w 0x206e39e8d7a898f 0x4745638b3f0285 0x1aec1aa881a9057 0x20ee31785bc9037) (w 0xb2c5ed48f38bee 0x24761d28ae68597 0x26d62718b0d1455 0x289e0f584511eb9))) (q (q (w 0x50a518c2450dd5 0x28ee03581f3194e 0x1a6442782790ba5 0xf8c5d687d114b2) (w 0x174e08e81f10646 0x2214183869716e5 0x368442388431652 0x3a474e4a598c32)) (q (w 0x3c2417e824a94ef 0x2a2e03d8c9e9507 0x2b9e03580490285 0x1e9603d87a51735) (w 0x5f257bc5a11241 0xc3206ec0d701ba 0x572582c0ed0762 0x21ca2a3c1850a8e)))) (q (q (q (w 0x18843794b4d873a 0x32c47564b758766 0x46c03382c0972f 0x1ecc3b787510f76) (w 0x19e207840904ea 0x292a24ac495087d 0x93c1864a4b8b42 0x78c3524b9d84a2)) (q (w 0x2fa63948ce0975b 0x2bca14bc2970169 0x2f543884c239a86 0x30c679785e897ab) (w 0x23ae29888eb12a1 0x30d2422c8351089 0x4225a9c4e316a6 0x139404941098012))) (q (q (w 0x322e3568712986b 0x305635b8c1508c9 0x21ca64fcbdb083d 0x23ac4ae4ca785e6) (w 0x32ce39e8d7691d7 0x2c6a66bc2ad0ce5 0x1432165cbf10596 0x1b0c4034bf18896)) (q (w 0x40fc3178f20900f 0x1cfe39f859299f7 0x2c2214bc4cd052d 0x2dba68dc07100d6) (w 0x221a68fcf0f1542 0x1cac6dd4d3b8d82 0x2ec01181449a87 0xd14520402380da))))) (q (q (q (q (w 0x4192036c07b1fee 0x312c63740bb8fd2 0x312e39086bf068b 0xce635983390a59) (w 0x3aba409c6bf1025 0x19544094d5b85c6 0x201e2f588069027 0x116a6abc71d1aad)) (q (w 0x11e2378477008e 0x6a222dc6bf110d 0x1d044f341a98e6e 0x15fc52d447785c6) (w 0x426008810893cf 0x33b26b1c0770ebd 0x1cac6754d7b888e 0x360604684b499d7))) (q (q (w 0x103420783e70909 0xa545584d97824a 0x375e36d87131c5a 0x297475e4dfd8e3a) (w 0x383614980b494bb 0x39c72acd1b1011 0x14a629487189cd7 0x33c641f8a0919e1)) (q (w 0x39f62d085ef1eed 0xcfa246c0ef0919 0x3aa636087190d5a 0x3ab61c0825f1de9) (w 0x3abe45880ed11a5 0x171c7cf495192a2 0x11fc26186429d6f 0x1b341648d0f1c26)))) (q (q (q (w 0x17f429884650d62 0x12d2321c6b906c2 0x3eea04bc443012e 0x2c22687c10d0226) (w 0x1d5a709c10d0226 0xcce17b83170666 0x2fac3abc295068d 0x2dba5f5c6c50412)) (q (w 0xd1c2648ec9825a 0xe3400889210bc6 0x168417b850b0d6a 0x3e41994ed78d8a) (w 0x1ad45d383871dae 0xbdc2d086c50a16 0x3b5e07c831a8667 0x92c0ea85bf04d6))) (q (q (w 0x5c17b85a10412 0x1c3435a4ed98666 0xbdc06b80db068e 0x1b142d08ed90bc6) (w 0x16fc135831a81b7 0x3b245f54ef583aa 0x132406d8ef50496 0xccc76c89210bc6)) (q (w 0x16843628011002e 0x20ec00a401785ee 0xe3435a8509207e 0x177c5b7805f068e) (w 0x345c6b8824b05ee 0x194436281ab0b42 0x82c0ec89a681b7 0x17045c4842e8667)))))) (q (q (q (q (q (w 0x19dc5d48332871b 0x36c2f2820b071a 0x1b140d585a1002e 0x82c1c68cf70b7a) (w 0x5c2d080db0bca 0xe3206dc6c50356 0x1784105843103b2 0x6ac00b85a10bc6)) (q (w 0x6c40543338d8a 0x202e1c681d90bbf 0x75477a85150b81 0xd1c38683fb0d6a) (w 0x202c105892100be 0x6ac00b82f70b42 0x269a28ac3330d8a 0x145241dc6771752))) (q (q (w 0x178206dc33301b6 0x33dc21885bd1076 0x5c1c6880b03b2 0x5e00986c50b42) (w 0xcce36284631e0d 0x5e2d080db002e 0xd0a06dcb911901 0x1b141a48be50266)) (q (w 0x3efc7d8438d85ee 0x145617b8ebb069a 0x25144c584351205 0x17bc2f689b9117e) (w 0x22fc0708902886b 0x17ac2f689ec81c3 0xfd459745e1802e 0xd241c68a5f1c2a)))) (q (q (q (w 0x8ec1fd438d85ee 0xe342f680e09077 0x176c19f80130a2a 0xc3c17b86c5002e) (w 0xbdc41d830f867e 0x5c00985db0d8a 0x1b1417b830e9077 0x11ca187c0170bb6)) (q (w 0x251403d84071b9e 0xadc4a24921917e 0x9ac2e184371242 0xf741c0824b03aa) (w 0x16841ca883b061e 0x145422585ef0bda 0x5c00985db0d8a 0x6c421a430f8bc2))) (q (q (w 0x1b1428a838d0703 0x178600b80130bb6 0xc3c2f080e11639 0x1b1428a838d0bda) (w 0x262c00b80130bb6 0x176c28a85ed071a 0xc3e36280170026 0x32642a284b1001d)) (q (w 0x15d40ad438d9af6 0xa9c2a484410a3a 0x10c40968e2b084a 0x141c53086b5071a) (w 0x1b14187846308ba 0xa9e00982f70b42 0xa9c187c12d0a59 0x37121c6c6c50a0e))))) (q (q (q (q (w 0x326418d86f50962 0x14b2258cd7b03b2 0x12c228ac6c5025e 0xe3469944b1820e) (w 0x141c35a85150962 0x17ac17b85a10d8a 0xc6a1c6c2a7002e 0x1d5a258c1d507a2)) (q (w 0x1b141258a1f0412 0x1456153801305ee 0x75418d83cf02b5 0x38ac21285490a2a) (w 0x1b145c280f905ee 0x12ac4c5415b8b42 0x22fc4dc894513da 0x12ae6198a1e884b))) (q (q (w 0x1f5c5a383b7165e 0x4c17b86c50692 0x12ac1254515854e 0x145421244ab870e) (w 0xe340ad812701f2 0x5c2f585ed0bde 0xe061c0831a8a8b 0xe3417b8545072a)) (q (w 0x145400b815b024e 0x1b8c742415b81f2 0x17a43708df28a8b 0xeb464c842f0416) (w 0x75418d83cf04d6 0x4c17b85a10d8a 0x287a1d6c15b054e 0xa9c00986c517a6)))) (q (q (q (w 0x10bc1c38380885f 0xe3400b834d075a 0x1b142d082f70d6a 0x2d1c2558316870f) (w 0x168436286b5070e 0xe1e153801305ee 0x1c021d6c3950849 0xeb41c044258ae6)) (q (w 0x92c619834d0703 0x17b417b86c5143e 0x5c2f580130bde 0xe021d6c38d054e) (w 0x17bc2f685eb05ee 0x38c21c0c38d002e 0x4a41c0438d83aa 0xbdc10583fb1e22))) (q (q (w 0x1684220838d0026 0x3aec1c0442f8a2a 0x14541c3842f0866 0x5621c0c15b0026) (w 0x1b8c1fd833f0622 0x82c00982f70d8a 0x414240820b1d0a 0xa9c0098381020e)) (q (w 0x11041c6848302b6 0x75464941598b42 0x258a1c0c3f1165e 0x11a400a4387832e) (w 0x82c2f4838d8cb6 0x168417b8159054e 0x4a460042a78d8a 0x18ec1df83ac885f))))))))) (q (q (q (q (q (q (q (q (w 0x32641bd85150636 0x177c0838ebb03b2 0xbdc2d08159054e 0x56c00b85ed0bd6) (w 0xbdc5a3897a802f 0x103c826840882b3 0x3f7c212415b9a36 0xd1c1fd8e7d1c3e)) (q (w 0x82c00b85a10d8a 0x387a153c6390db6 0x1b6c212437b8b42 0x3f7c1318f50875b) (w 0x5c2d0837b075a 0x5415382fd0c72 0x544700853c854f 0xa9c02f8129025e))) (q (q (w 0xa9e00a820b0c72 0x14743558f1d0869 0x16546a881811d56 0x76c25a823f0b2e) (w 0x170c0d88fdf1c12 0x4bc29e903f0ad2 0x388c00a80170252 0x168436285e502a2)) (q (w 0x2cc031437b8416 0x15a425a84f30116 0x18c3a5853c80c7 0x1b142f4865d02a2) (w 0x16842e18e090416 0x27c2031ce23002e 0xfdc4ae898b123a 0x300419e82eb07ba)))) (q (q (q (w 0x1062045c20b0296 0x2382059c35307ee 0xf744ae898b20f6 0xeb658b89b88297) (w 0x18c1dfc5330a72 0x82c0a88015207e 0x3c4a031c5df06f6 0xdcc29e84010e5a)) (q (w 0xd1c19f8129025e 0x92c1fd854505fa 0x17a432e80630c7a 0x16843628e2302a2) (w 0x177c00a820b002e 0x40fc2de40638026 0x1974125863d06f7 0xd1c38882fd0baa))) (q (q (w 0x1b141fb872d1e9e 0x40c412544258b42 0x17bc6d98ffb039a 0x165c25a44358d8a) (w 0x42430580a10302 0xfec28e815d0c7a 0x2f9419e86a505fa 0x40fc2b4843506e6)) (q (w 0x109400b85a10d8a 0x14dc105801500be 0x5762ef80630026 0x40fc5258dbf1afd) (w 0x5c0ae853d1f66 0x177c031805f08c6 0x1d0c0a5871482bb 0x1f7c2cf89f08297))))) (q (q (q (q (w 0x23220c0c87b0812 0x6044af8953153e 0x1c5434b83dd1316 0x23425a854d0296) (w 0x22c05980c10e86 0x3602045c5390a76 0x175404585750326 0x76c12e863d0b7a)) (q (w 0x16840d88fdf1c12 0x4c1538015002e 0x18c02d805f00aa 0x57429c903f0bbe) (w 0x3d3c1a98db880b7 0x18f42ea83fb10be 0x14e402d85c30b82 0x1684362903f0a76))) (q (q (w 0x4c15380150416 0x5742ef806300be 0x8640e6808080b7 0x17c0ae805b0bde) (w 0x16e2ef801300c6 0x82c36284611b85 0xdec6f28a4a80c7 0x2062f685a1207e)) (q (w 0x22e25984af1afd 0x2ef2046c2fd1029 0x126452d40b3856a 0x103c20486f304ea) (w 0x6a0a5cda319a6 0xc740ec831705f6 0x64e0cb8c7a8303 0xc9a105c80514b5)))) (q (q (q (w 0x2fda10cc3251eca 0x10f423742a78b36 0x15842b4888a86a7 0x10d62f7901c884b) (w 0x2c8a234c12b090d 0x1b8478e4481820e 0x12662f58674890f 0xe02255c7271d0d)) (q (w 0x1c740d6438187ea 0x12be0098c6a835b 0x7e227fc71b09fd 0x176419a41f98d82) (w 0x1456303862a866b 0x151201fc103007d 0x3d1c0ac45458d52 0x1586074902082b3))) (q (q (w 0x30d22cbcc610e05 0x46451d45d980ee 0x92603d82488bb7 0x1e20a5cbfd0295) (w 0xa2405a40798426 0x16da061c0cb0186 0x1b846dd42898c0e 0xfec62b45b78e52)) (q (w 0x17a61fd8e588bc3 0x1782157c3a9055d 0xa142f145e18d82 0xa1635e86a915e2) (w 0x177a305c72d1bb5 0x8ec617462b801e 0x1a9639e8dec8ceb 0x1bd636b853f0ddd)))))) (q (q (q (q (q (w 0xcfa380c24f0b55 0x28623abc34907e2 0xddc19247d78762 0x118424c437986f2) (w 0x1ae42d088f3002a 0x205639a8c068933 0xc9c25f827b1e59 0x280c4ff8da51d86)) (q (w 0xc5241dc11d05da 0x1ab42a28b2f1832 0x1c5438985d50cba 0x145628a86688a8b) (w 0x17022eacd1b0f5d 0x2b446e4487b9d1e 0x23ce5368ae89193 0x125623a849508e5))) (q (q (w 0x3022490c65d15e1 0x4a41c18bff041e 0x2f043e583288707 0x254e61284948f97) (w 0xba24aecb6f1a8d 0x107412f8bd51c72 0x305220ec3f70842 0x1d524afc7230c9e)) (q (w 0x1cac6704a19836e 0x272429b89f0943f 0x298629d89f09477 0x3402547c2f7151d) (w 0x6c464b4a9f8aee 0x186418b8319072a 0x108411183829647 0xfdc36086d30292)))) (q (q (q (w 0x5267828c090e4e 0xe0e09f905f0289 0x15f423e8c770fe9 0x411c23a47f58b02) (w 0x216c42e87ad1a36 0x45c06d4b918c96 0x13643c4862297ab 0x113467947898c32)) (q (w 0xe6c1798d3e97cb 0x20d44cc87f497d7 0x2edc3f281ef17ef 0x7be08e82a5081a) (w 0x2fde08e8bf70fc9 0x4fa5ffc11d2015 0x4002811d01e6 0xc940268b8a8003))) (q (q (w 0x1ddc50189ff0652 0xeac11c87710002 0x341c2068409054a 0x608e8beb17fe) (w 0x280c4ff8b8b0649 0x54454c8a4a81e7 0x87417381e30362 0x87603d8aab0f46)) (q (w 0x1d7a11ccc331b19 0xb6c167477189ca 0x2ba42aa87b6859f 0x2a663f088311a3a) (w 0x3eb25c5c3ab1d01 0x3292603c3ab0ab2 0x289c34d869d1ede 0x30668028d1e982b))))) (q (q (q (q (w 0x19146ec821d10d1 0x309615b84e11b22 0x30be7d9852b1c45 0x1c62124c2491059) (w 0x9545fd4c359e9e 0xac430e840f0ce6 0x7e62f581f884ab 0x2a92243c72d090d)) (q (w 0x30d230ec24b15e2 0x172c2e7864503c6 0xb2c20e4aa58d82 0x1db21dcc72d0772) (w 0x188466b441d87c6 0x141473b8660986b 0x842630ced30eaa 0xde43d7421180a6))) (q (q (w 0x31ae6468d1b0272 0xe4a265c4cb1175 0x14ec4dc43938dca 0x22ee39a8a848dcb) (w 0x371a542cb2f11d5 0xf1c4754b2f9cbe 0x2c6624d8b1898ef 0x31ee2d085eb1ae1)) (q (w 0x325e35e86e10e25 0x2722669cc751719 0x27c4670c53710fe 0xc7248cc9f11232) (w 0x2ba260bcc171c1e 0x2540624cf395c6 0x25964b288ea9a2f 0x3672653c2f5194d)))) (q (q (q (w 0x35461fb8d478d5a 0x171c6a882390e29 0x354639386c107ee 0x35c639383f70e29) (w 0x35c411c85d70da5 0x1b0439383f7067e 0x177a6a3c3f71a8e 0x177a6b8cd6d01ea)) (q (w 0x26da6c0c10301ee 0x3a46364d8d8a62 0x1bae3e486ea98db 0xbb40768faf0fad) (w 0x4cc07c8d6c8f93 0xbdc5dc836d179e 0x28bc634831c8267 0x23aa0a7c3c7029e))) (q (q (w 0x4b42ef43498692 0x14419e43c7825e 0x2f644754c6980a6 0xf242a3817c97b3) (w 0x151e3f688ea82fb 0xe4428e8eb51d45 0xe460c186ab0a92 0x2b610380ad0531)) (q (w 0x2302103c57f08f9 0x14dc758429994c2 0x292a3f6c9670a93 0x17b42d08a619f16) (w 0x19bc2074d6d83b6 0x1fb629887ec8cdf 0x2e1a4b8c0ef12e1 0x21546314b878a62))))))) (q (q (q (q (q (q (w 0x1684232864509c2 0x168472b48558bda 0x36e661289369b67 0x17b42d08333136e) (w 0x2bf46128b828667 0x21a421b8de89b7f 0x13842418dd91572 0x14ec74c88a502ba)) (q (w 0x17b42d084650c8a 0x112c23080111b66 0x1c2c1a0415d9b06 0x1ae41ad81271b26) (w 0xbfc2f685a108ca 0x40140408e2888c3 0x177c2308b850dc2 0x168400b86b902ba))) (q (q (w 0x14ec460415d9b66 0x2ae679b8fb288c3 0x620aec5a102ba 0x2e1437090050102) (w 0x370e00b85a10d72 0x370c2ef8dbf0665 0x36cc2d08ab902ba 0x30944a3415d8a62)) (q (w 0x103c34b88248667 0xcce19983a515ea 0x118444683a50cdd 0x119432288910666) (w 0x292c0e981b10c2e 0x35fc29d801711d6 0x36cc2d085ed088a 0x85c515433382ba)))) (q (q (q (w 0x226c1d28ab31876 0x6c419989ef1286 0x5c4758a4b03a6 0x1794222853b03c6) (w 0x1ae4004847f16de 0x14c46d985a10bda 0x164062421782ba 0x17941048c43042e)) (q (w 0x74c018853116de 0x22c222906d1496 0x17b42d086b908fe 0x246d984010b1e) (w 0x131427c405982ba 0x168402c8ac28413 0x1660ae8db30bda 0x5762d08c2f1571))) (q (q (w 0xd8c45889b71b72 0x14ec298801700b2 0x1fb402c86830fda 0x1e045ef8b8c80b3) (w 0x1ffc4358854842f 0x16457c890c8667 0xd543938d9280b3 0x1663f68059088b)) (q (w 0x177a27cc6971a81 0x16842208ac31b86 0x21a433546838bda 0x1a0c6bf8617043a) (w 0x24e415b86451b06 0x876222897f138a 0x99c0ed800916dd 0x401400b8d7f1496))))) (q (q (q (q (w 0x23dc7ce8802888b 0x111421b807b08e6 0x24e4459821d0896 0x14dc2f685a11a1a) (w 0x8763f680590a62 0x874222c5371359 0x87629d80590a62 0x87429d83630889)) (q (w 0x1fb402c80170a62 0x1663f6815d1b66 0x1ac4491852b1571 0x1ae4701870b067e) (w 0x17d4672820306b2 0x97c131822882bb 0x8a41698086843b 0x80c1ac85f518a6))) (q (q (w 0x262459d897e810f 0x50c2cf877885a7 0x11ce4598bb5074a 0x11ca341cb3b15d9) (w 0x19416986830362 0x1534043825d045e 0x10c4224895b0a3a 0x17d410183590026)) (q (w 0x21e5b7847f0896 0xb4e5e781cb06ad 0x35c5a3808711d5 0x29ec72582d30862) (w 0x1abc08590011d7a 0x283c02f852b0d52 0x57453a85e31d3e 0x16435c83590406)))) (q (q (q (w 0x25a2043c5f50026 0x3a0a043c087170e 0xe94733415d83fe 0x29243fd8c6285a7) (w 0xd5e038843d01de 0x21a218c53b1151 0x3b7c44040878a6e 0x21a4555806c88e7)) (q (w 0x2e2c2d38f290efa 0x1ec30c800309c2 0x134593406d8606 0x1e843fd8b9b1faa) (w 0x296a341c1b900f6 0x11341d9839f0542 0x2b742be8b390872 0x13842ac8aad1676))) (q (q (w 0x2afa1cfc61900f6 0xd5445543b3886e 0x300400d46af86b6 0xbdc07e80f508d2) (w 0x3d61d487b48037 0xee2234c4f90611 0xa9423943b98332 0x13e615b8ff888e7)) (q (w 0xdb46a68bf915b1 0x1c2e1a78bb90e4e 0x1e92412c3fd1805 0x2712440cc0903c6) (w 0x22366c6853715fa 0x1ec244852501b5 0x224645783a5135e 0x1ec24485250fb5)))))) (q (q (q (q (q (w 0xadc4ea89bb0372 0x1aac44a48919122 0x320428e8673072a 0x1f8c21b88710aee) (w 0x2c0446e80e512a2 0x138403d8df50b4e 0x22441b18ea1135e 0x21c2448c8eb056e)) (q (w 0x11943228669042e 0x20fc2d586d10b36 0x244430c839d0d06 0x6e427081f7131a) (w 0x22444c0898516d6 0xd6c44680870b8e 0x1fb41a788eb06aa 0xd8c460421780b2))) (q (q (w 0x22d435788b1115e 0xd6c4468059042e 0x85e3f6834f11d6 0x3d5a341cbe51f4d) (w 0x384474882ab09be 0x1e045948a09081e 0x1a0c40187fb0fce 0xd5c1d284e10ac2)) (q (w 0x1abe169854f0c32 0x38447488bf31ead 0x1f9c3c08a09081e 0x18641d288030ff6) (w 0x3a43ac813a912b 0x2254341811105e2 0xe9427086af037a 0xb4c2a7861906ae)))) (q (q (q (w 0x19cc80687f48277 0x2824435883917e6 0x1abe3bc877d0f02 0x3a468d85811011) (w 0x2ca4239840e8eb3 0x2d043fa88390fce 0x18641ab83a5027e 0x1abc5388efe88e7)) (q (w 0x4ec3ac84730ef2 0x18641698a0b0a9e 0x7dc4a3813b874a 0x2294498893709c2) (w 0x85c49f89331276 0xd6c446808700b2 0x1fb41a788eb06aa 0x147c74a42178a62))) (q (q (w 0xcf419a8d7285a7 0xcd639383f714ca 0x1f6a239c00311d5 0x381a357c07b056e) (w 0x1e943ed8273009a 0x6e4270807b0ebe 0x14c481289ae912b 0x359c341489b80b2)) (q (w 0x20fc5048aff156a 0x1e6c77787a10f4e 0x1ec088811b0ea2 0xcd619a897c8d07) (w 0x1fb42e3810b0d06 0x1b9c5008531042e 0x18641ab84e100b2 0x2252341c88d0372))))) (q (q (q (q (w 0x2256488839d075e 0x225477d89fd1569 0x13840dc85c70d06 0x7dc43f4683911a) (w 0x3f5244ac1370606 0x1a459382ef009a 0x29c43a387ff0616 0x6e40a087790efa)) (q (w 0x396c1c8406980f6 0xf342bb8dc70852 0x1a407289511247 0x25f44c789bb0e66) (w 0x1a0c2e3889506d2 0x14c409b88911136 0x164043888d0606 0x2544399892280d3))) (q (q (w 0x248e072897d1376 0x1a408588950669 0x226c34182170fda 0xc0c29881371122) (w 0x1a602c8087111a 0x3a4a19ac53b1169 0x14ec45046838b06 0x1a444dc6831123)) (q (w 0x256e039893680d3 0x24c209dc4e10275 0x14ec452813b1a8e 0x24dc499893f0fda) (w 0x85c298895b128e 0x164034893b111a 0x5243854069810e 0x1384603413b85ee)))) (q (q (q (w 0x5264c088d7056e 0x1b2385c5590a45 0x1c2e30c870b119e 0x1c2c452cb8b113d) (w 0x26141cf88cc8e17 0x52438588ab12f2 0x2094366853b0293 0x2b34009813b05ee)) (q (w 0xe7e0098c1110fe 0x3ca42ac8c4d10cd 0x6c459884e111a6 0x22c400d8b2b062e) (w 0x26bc4dd80030c32 0x209409d839f12fa 0x23ac17b8acd1822 0x16410b853100d2))) (q (q (w 0x22343f680870026 0x20fc5048ac88037 0x191438c40698c32 0x6c403488671dda) (w 0xe541fd8af11656 0x35c45a28e2f01fa 0x26f400986b9085e 0x24e415b82f7104a)) (q (w 0xeac36688d4842f 0xbdc17387a100d2 0x3947fc439f856e 0x6c458e8b2b072a) (w 0x4c10b88b3073e 0xadc17b8825137a 0x4c09d897f1272 0x85e29d88b28277)))))))) (q (q (q (q (q (q (w 0x26b409d80731391 0x3fdc7ea413b8a62 0x1ec0dc87790f42 0x25fc08b8880873f) (w 0x10dc28e86b3115e 0x26b447b81b91e96 0x153407289390a62 0xe7c41f8c4d1d16)) (q (w 0x24441ce8531135a 0x22cc0dc89c10b8e 0x4ec47589390a76 0x223430c80870fda) (w 0x14dc02c801b137a 0x10be29889ac873f 0xe7c385c9c906c6 0x22343f6813b0a76))) (q (q (w 0x21c29b801b00b2 0x23ac457870a8277 0xd6c1a7835512fe 0x6c4de89390276) (w 0x21c3f68537111a 0x1de44a0401b80b2 0x395a043c07b135a 0x153421b80e51d1e)) (q (w 0x29c42cf8879061a 0x14ec45981b9010e 0x26f40398bb5074a 0x16429889ad0036) (w 0xd5465940598426 0x25a400d805912fe 0x24e41ac8d7480b3 0x16600d896900b2)))) (q (q (q (w 0x164475834f1ae9 0x3ba202cc01b12d2 0x21e72b864f0d52 0x6a02cc53700b1) (w 0x179a00dc0591a46 0x1a9202cc65108ba 0x3b5a09dc6b90be2 0xd7c69e435b85f6)) (q (w 0x20fc5048b2c873f 0x19dc2df445d8c32 0xe7e082839e8cef 0x1ec06d470b91d6) (w 0x19847d347ed8756 0x1df421c8a030ffe 0x15f40a180930eee 0x47418f842b0b02))) (q (q (w 0x3e5460e8f88904b 0x371460b4879820a 0x16842df8a4b0882 0x4fc50282189103) (w 0x10ac3db87590f36 0x4742c082ed063e 0x1fd4033479b80d6 0x3324207824f0f6a)) (q (w 0x1dfc41a87dd060e 0x1f4c5018a711412 0xe9407780e90f9a 0x223670c86ee80cf) (w 0x332412287b51a82 0x93c2c08a0913fe 0x20ac5c987790eee 0x3a74022804d0286))))) (q (q (q (q (w 0xf8c1ef8067064e 0xc7c21583a5139e 0x3bc07482ed023a 0x6c1098af910fe) (w 0x4dc18181f70b8e 0x19e1d2894c808b 0x4fc3bc8a71112a 0x2be400d811d008a)) (q (w 0x1fd427182c0808b 0x1db43da82b30f72 0x1e0441c831f0856 0x1f9420483df07c6) (w 0x74444042b38efe 0x27845b989cd1057 0x84c00d82b30c1a 0x1de450483610bea))) (q (q (w 0x6c08e813f16c6 0x1ed41f181ee8567 0x220618f842b0fea 0x3e5418b86b11f11) (w 0x220244ac361020a 0xe6c44a88df11b6 0x35d415983950756 0x20e42fa8f9106c2)) (q (w 0x6c08e813f0f02 0x2d8c15889008567 0x4742c182b30752 0xace1b08d750036) (w 0x1dfc50487e51981 0x2bf2467c3a90ef2 0x24ce47583611aea 0x1fd42aa86610ea9)))) (q (q (q (w 0x280c50488350de6 0x1f7c3f28bff003e 0x18842078b930fba 0x8d41d489330562) (w 0x84c18f842b0b8e 0x220200fc01b023a 0x2ffc5fb883507be 0x8d618f842b0fca)) (q (w 0x1022330c3df17d5 0xc7c21581ef18d6 0x1f543c08143046a 0x47433088811072) (w 0xf8c7ed8f2a846b 0x50c2dd8e1d046a 0x20b43ea878113fe 0xc7c21588811072))) (q (q (w 0x1d7a11ac11d0cc2 0x160c47e493388a6 0x6c10985c7046a 0x1ac418b401f803e) (w 0x17d47c88f890cea 0x7c57e494186c2 0x23ac1b08d750566 0x17d47c8887e803f)) (q (w 0x2be402288eb003e 0x2b14459401f8af6 0xace29d8537008b 0x34fa4adcbab18c9) (w 0x14dc10b49fd87ca 0xc946538328842f 0x1c52502c31f0856 0x17b40394a0f8cb6)))))) (q (q (q (q (q (w 0x96612c8e969493 0x130e32d84c31861 0xc2415280491385 0x341c5678325060e) (w 0x1f9c3ea8b29080e 0xe94176831f0856 0x10ac1d78b4c880f 0x299618389c3863e)) (q (w 0x5365e4814d178d 0x2061c684830101 0x1c1253ac23f0602 0x3432382c65d1f4a) (w 0x6c18f86b90eea 0xbb40dc891c9567 0x3fe07f88ea923b 0x234a55ac71b1bad))) (q (q (w 0x4746814ab98aee 0x124600784909587 0x3452562cf41128d 0x2b262078c8113c2) (w 0x2b2449f905b1285 0x26240a4898c9593 0x23da57ac93112fa 0x2c0603d82b70c26)) (q (w 0x24dc4a18235128d 0x40fc24c4b2d927e 0x1ec77944998ca2 0x2ef2328c93b135e) (w 0x2b144984b45856e 0x2d360798776958b 0x26b2315c0150c55 0x1b447c4bab8d16)))) (q (q (q (w 0x1b648288e91202 0x24e44e28b0112fd 0x18ae00c862a91d3 0x2eac4db8c2512f9) (w 0xf740434b018566 0x2f1e3278ef2810f 0x24e4043807b0be2 0xacc00d8531135a)) (q (w 0x1a6c0dd4bdf8a6e 0x2f7a502c325140a 0x2f7e29b89c50e46 0x23ac5ef83611ae9) (w 0x23a25efc537138a 0x26b44758beb86c2 0x6c15985370a62 0x305a5ffcbdf0cc6))) (q (q (w 0x1f6c5c981b1072a 0x1cc524807b056e 0x14c44d6811d1272 0x23ac5ff8bdf0036) (w 0x2ffe159853712fe 0x23ac5ff85f51f21 0x2bcc226888c97ff 0x266434b80f31412)) (q (w 0x102469f87dd0fbe 0xc7c21583ab0002 0x1a47f2488d823a 0x8bc4de81b100ca) (w 0x17d415981510452 0xc645b988fe9333 0x280c19382eb0d2e 0x23fe3bc87771412))))) (q (q (q (q (w 0x1f7c600c0691379 0x8c483a81b103a2 0x23fc0a1806500d6 0xc7c215899903c6) (w 0x26b408e89c111d6 0x17d45ef801b0a62 0x14dc4bf83ab0566 0x235247fcbff176a)) (q (w 0x22561ca83ab112a 0x210c122888516e5 0x186403485ab102e 0x5744de859b0896) (w 0x3e540d881d11f12 0x14c44d6811d10f2 0x17d444a801b0566 0x25fc5ff8bb517be))) (q (q (w 0x41d20aec8eb0a6e 0x10ac3ef8779026a 0x7446004135863e 0xcbc47f48798362) (w 0x3434382821d04be 0x4d443c8c1d1c7e 0x25044468f9307c6 0x270448d815d11aa)) (q (w 0xacc29889ad023a 0x1ae453e88950036 0x2ffc5da8bdf0bea 0x576475853712fe) (w 0x177c44c8ce70d3d 0x39408380f91f7a 0x23ac2fa889502ba 0x14c44d6811d12fe)))) (q (q (q (w 0x198c00d82b30a6e 0x5765ff8bb517be 0x38fc1e787051a19 0x8766b9831d183a) (w 0x5745ef866311d1 0xacc00d8531135a 0x2f7c3318beb0a6e 0x6c29b8531135a)) (q (w 0x28120aec8eb0566 0x20fc0348a0319b2 0x1de43bb829b055a 0xd7c47b8e910fb6) (w 0x47409d89c51382 0x24e403d801b0d96 0x24642f689bd0566 0x57447585f51492))) (q (q (w 0x1c542eb8544865f 0x20fc5018a0507ba 0x1ae474887790eee 0x474475801306be) (w 0xacc03d801b0d96 0x26f419781b511ee 0x27042fa85ed1272 0x23ac0ae8db102ba)) (w 0x2bb 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,20771479608894108016313110818638209031),(1,8412530502476195242009),(3,19949194611137382822494212),(7,119860593524869),(9,163),(10,119860593524871),(11,127008962437301),(12,119860593524883),(13,16711999542),(15,9187518973136522108953),(16,59489890207579233004888679977465348112),(17,84634842762101855451463685),(22,515044718533180521813973803150),(31,8449347462419258081413),(34,136904231288856),(35,99143944944950097314693188),(44,8892375605649576943782),(45,594281042772655960526140096644),(49,1040455772629557383),(51,11363757335096324431892),(52,15385147569556372815908),(54,41875550210085094403385531281805918233),(57,139103523110999),(58,10920981420936351916049),(60,7464738912279247243005853398540305),(62,479170744036687511012086748975743252226077),(64,2776777654781484962306900026809298229579014276),(67,1153058409979633727),(69,1121523316177870989),(70,860288146155643045),(72,15385147562957692182545),(73,360325355262885896),(75,8707854109071897665669),(82,108313439240333),(83,855785096551391255),(86,71938096854073946101915783),(89,11806479192864413949969),(93,14648192030184112226374),(97,62871743399174749788635270),(106,1072080858845255452864521863187),(108,5071211535724672334564730135298228),(109,34154552751081375735660552),(110,6936696433976968110220),(112,5030609579222663386548881033822360),(113,968374535534575763),(121,15237402456538739040278),(122,123617277219031559224901678),(125,1013425378033901716),(127,10268876852),(132,810733705035423879),(146,1441220604597854239),(152,819738705199775877),(153,564565342566754763415632543896),(154,8437762201606905936544709327659030),(157,1121528813870129333),(163,5192863903384361133899036948275360),(164,37886892550695451435125739631575490601),(165,63144820480369490933441471402446692412),(166,77378373727310567179550865),(167,76473413554707506147008660),(168,1121523316177813670),(169,1270046982769180699),(171,135255903985854),(172,828762948898046100),(173,53171412006145085557781410714598129673),(174,9187519003373024763956),(180,1117010917370028164),(185,467994533489602041545992814728),(190,477901076598062978133166014604),(191,66498963579883003948712076),(192,69217939977471082215030897),(201,1085491220019650705),(209,1116978477883990077),(210,3023129),(211,222108194734179),(212,9335137989766461898914),(213,1108013067185864867),(214,1139543211976876213),(221,1603336999258103813),(224,262460819671553603842240454660),(225,10773348923201055662084),(226,10773348927599102173188),(227,124826203002631686776643639),(235,8707908163811694452869),(237,810742502202318980),(238,1026915284316102788),(239,1026919682362613892),(240,1026919682631049348),(247,170159960956085298319662338306328173600793),(250,886453927976544622506294968343),(251,76473081297118850762317849),(252,8892371100948961353890),(259,123314344747327852154208287),(260,1080995317242536140),(261,58488567378209362966962027421277470764),(262,819750800968704134),(263,1035923583082487942),(264,1035927981531652233),(266,13023694080253842677785),(267,16710893592),(268,767611684168060962188527058950),(270,5050894465309749651816082098593940),(282,1393950400152352200647839779986611190368509973),(284,609138741132487128346504085672),(286,202326246514785),(288,1860043276791988246),(290,1540298698364862486),(291,8412562077158187901096),(292,874016801191287238682191536137),(293,102266259734690),(298,911231475118410753784009826313),(299,1657386790648389669),(300,484580037223544979833145699940831389499438),(301,126034501461787381667758092),(310,626473226597592412882832957588),(315,10551758312384208519190),(322,75868876875959185482023074),(324,14020390286112150470763),(331,16040190086),(332,16912449560),(335,14610298719827592028177),(337,1441187619047596049),(339,9076870067981147463751),(341,1387177408666705956),(343,1441220604597739537),(345,2039832),(353,15385147562958698979373),(357,633883637574137173534135525521),(359,1085469776657268881),(361,1761304),(363,869296994543485073),(370,1112492474403037348),(371,1333091880732491801),(384,837769598330101906),(391,9076766473646994022547),(400,124825649622825273462874167),(401,11437445232199360462895),(409,128457555853060472757297160),(410,136904499298328),(412,9076766467048917590183),(414,855785096552431766),(418,9445872511700314890402),(420,106115288719412),(425,1477236208484007941),(427,34156139355750087683940357),(429,103366241058963),(433,1139537711398584407),(436,876630),(438,106115154485383),(444,1396149423549374486),(445,8707908163813708087502),(448,8449478085502700003490),(449,123622995624126564679229460),(450,3210102802479491235860),(451,1153045213624901777),(452,1843224),(454,74357756490422699838292103),(455,1044962122311327951),(456,621517536988779257672169062540),(457,8080529691580627828890),(463,1121502422235381917),(470,16644833494),(473,115458653790277),(474,1031448572636569773),(476,609139043179488102065584226461),(479,2031769),(480,277330607474187983474303238160),(483,1080982120351064196),(485,9445872508950931841197),(491,657599221734318167),(493,1135011022027219100),(502,83568722632727),(503,32038858770779428822024222),(504,869299743725289634),(509,105015642783906),(513,573053119504604507091904273447778280218646),(515,8782592877547060045262849730601013),(517,2150190453584401461496005454520324),(522,1035890043883544624),(523,33551602663459632861003820),(526,117571946960034927953240108),(530,136354543149262),(532,1153060608667033757),(533,1491011),(534,138554573168781),(535,136904230830166),(536,136901411913752),(537,950348591616016516),(538,127008962322565),(541,8377447348669462576356891159879705),(543,1459221259950268420),(546,136903559741526),(548,125358017388676),(555,13208377720165559361615),(556,463918594066161671),(557,1085485720649695394),(558,15385147569556373078084),(560,138555176222744),(562,9187550532977523703905),(563,126457663250566),(564,940927521757171778295085572116),(568,11807303351597028188180),(569,8412152194057900466201),(571,8892402629996791210129),(574,15053020595190753755202),(576,1044961019980849285),(578,20771337592410081520240230993746149422),(579,123709756547255),(580,279803768539670353421751623705),(581,89168609670513698986409990),(582,14499438108649850052614),(583,197367706468360),(584,8043730788922128744582),(586,12102523333613012975620),(588,75264524678141514033610887),(590,13577312605486631723077),(592,14942340129099094704159),(597,136902151168150),(599,77380587638373577205080233),(600,9335083925129450070164),(605,1657386792527716400),(609,9445840978255244026022),(611,7637744768020833730696),(613,15436669071),(618,2398355985746165399560),(621,11437373174605322559519),(622,13577312605488041173069),(623,114859316620751259287593005),(627,6287762397439232959580875475959812),(628,2271892347914856037619194541916176),(636,4169256927622238248980),(638,136905372770488),(639,9335173998771600531618),(646,120410953269398),(649,1126035161940902037),(650,61147003104704680988952183158996320300),(657,37783101313557161721536541),(660,1126030763156365502),(666,126457663250599),(672,2535578530158825217404027535540232),(673,279807093676109723846278717476),(675,106115154288692),(676,136901412184118),(677,7932987261437885997188),(687,307041169708493860410606764060),(688,391842307055493139),(695,9445818456958303469725),(696,16644251744),(700,77380587593317786634698909),(701,136904701386921),(710,32039855021073394857164830),(715,633901773380099974109601497269),(719,15385147558008749203492),(721,15436906723),(723,128452537753131901211975688),(726,3210003715043230949396),(731,132506655138011),(732,1049447026616762533),(733,153933305790469),(744,1031425481885761669),(745,255041944812201889348811350041),(746,262463237744553761984097697801),(748,508944142966112273),(749,463901001544572935),(750,2924887),(751,131951194325124),(752,1153054008040325282),(755,1071984270166769830),(756,74355837817346209910931618),(768,1117020816129425449),(770,140754468700333),(773,1013430876397641885),(775,3984951637365066612804),(776,279807395833728110513388732462),(777,26296534901072136656592904),(778,10367565622014466637846),(782,69823804956922690296709282),(785,1603350193599430733),(787,277331515939669825596911108140),(788,136902083346496),(789,131956026753228),(799,1080994217999302828),(800,1135039063399170220),(801,2810232856300132929046583392310570332368117857),(805,1648379043718479918),(806,1648378493358686254),(808,39549238965626509223953459936821174297),(816,562985691509088278),(818,114852565098909483380736049),(819,1711436584052031547),(822,3726634145196720463891),(823,34156213174242234870497328),(826,1135012671898640540),(827,77682376317371322138902692),(828,76473745677192015094677666),(830,9076883579881353781410),(832,229255355867172),(833,136895707471896),(834,3568500366793346693032449944603238202729488390),(835,100617461989529),(837,68916667739741308687400985),(850,9187586566722411831477),(855,4169256917176542240790),(868,2398346971949840891912),(870,6789217068525882196125),(882,14362550358),(885,309521886043794948979329105940),(890,208915598630972),(896,13134568224772871036973),(900,1657386792527700016),(901,1121502421094473780),(906,17181819070),(907,3948067158065498464297),(914,11363649245956354228265),(920,15101067328),(924,122414069709916001290829830),(925,4611978777144930369544),(927,3579082725447514112020),(930,1751936540138848260),(931,3481897),(932,1855496791848550408),(933,135254360244374),(934,1121500773102297238),(935,124824616366432827151122451),(936,1823994134176776196),(937,4169401060401426366472),(938,1842008532686258180),(939,609124836751527081486377599138),(940,17614238560737193540154000016475856905),(941,3514653),(942,1445717610041311280),(943,360326454774513672),(944,10330568524685056909337),(945,1585447395251560456),(946,3318031),(948,3481873),(949,3547409),(950,1751958533056086060),(951,1769972931565568044),(952,4169279426377646481416),(953,436899746759098376),(954,4990064567963310287404147288637574),(957,3449113),(959,3514649),(960,3547417),(962,3318043),(963,3416349),(964,4612194980717195272240),(965,3547421),(966,3514655),(967,3547423),(969,279808000370424893023302664236),(972,3252519),(973,144296673199040753244074486107961162932233),(974,9445854497301805408425),(975,11400551763843150684201),(977,3449129),(978,3726481016212118773782),(980,3547433),(981,14352044320389790793794),(982,14499618272979467206722),(983,1783483730447679532),(984,15033098264),(985,1819512527466643500),(986,1842030525603495980),(987,14942340130748496445506),(990,1396146124343336982),(992,15385147558008749203476),(993,3121461),(996,4611933745545897779222),(997,18740379562070184911118358),(999,3449143),(1002,3547447),(1003,11363757328498918924313),(1004,2398355985746165415956),(1005,1771072098453726347272),(1011,3547457),(1012,3252549),(1014,37783101119874337782046742),(1015,3318085),(1017,3318087),(1018,1010265462141191375150966825026),(1019,1441187618040832017),(1022,3023177),(1023,3481929),(1024,235852828254300),(1026,193522435891277),(1027,1085494519158989007),(1028,14610298737421724516418),(1029,594281345004146879235148103814),(1030,963850593599782998),(1031,26296165957179615255666708),(1032,37781330178397317089099784),(1033,139104395911375),(1034,1139543212715417788),(1036,3449175),(1037,1121528813735911607),(1038,3514711),(1040,262472305979671133941301526556),(1042,144296673280187722819378737073040599875588),(1045,5111783786803894572796979155738793),(1050,3514721),(1051,1008886589873487968),(1053,4605248179172709738345306038479912446600773657),(1055,3416421),(1056,1896106160080855138),(1057,3481957),(1058,2924897),(1060,31133566489221897969254408),(1062,34156213174254881468710950),(1063,3481959),(1066,911223010018767288041026101256),(1067,2271899778577775274351287710793772),(1068,55617266225352479594782781),(1071,8523251547150365327510),(1077,3481969),(1078,123155503570968),(1081,2150098843603716459575852614696964),(1082,13134568224770857803817),(1083,196264503443464),(1085,8560320695475333529748),(1087,138546787393623),(1088,479138344104290253687573979663012788011033),(1091,1108018012437708962),(1093,136354073264332),(1096,16710352920),(1101,16710901784),(1105,105565935550637),(1106,386283236050378982394293657624),(1107,560804118181245895443682772224335388262406),(1110,548888),(1111,4612194980714980483113),(1117,76473450493253093336817872),(1122,250079908047615778067237208072),(1124,9335178530957926088861),(1127,1265580220942393389),(1128,9150616485492067344532),(1134,130868618288730361684992008),(1138,421967749017621098016838501415330152333316),(1141,1474612),(1145,4169401060402500149270),(1156,1139516820946182196),(1157,2213848007114865426452),(1158,136902083264576),(1159,4169401036213244305413),(1160,4612194980714644938793),(1161,11437373174605322534943),(1162,9445872508950931800237),(1164,2064508),(1166,37782658398028115369959465),(1167,16644841496),(1168,1130534913613070498),(1169,41377089711675725032028011960673501205),(1170,85768417239068),(1171,1121500773102297223),(1173,77380144857964065217847501),(1174,540419908405385789073630399235132445892629),(1175,12102055019730141052936),(1177,3210093770541023428615),(1178,1107986675685154966),(1182,74356280566225577106915463),(1188,136901412257846),(1189,15101247574),(1190,1387141674270367764),(1191,77380587633869427754893516),(1192,7896017197252722999317),(1193,812118891499541243854078394372),(1194,16644841558),(1195,10920927384338631565337),(1196,881501563282706316697627066372),(1197,4237311749177297981555786200275051154778791982),(1198,4990047236500344315688310736748678),(1199,9187564043776405520481),(1201,1153045213624926365),(1202,9261130317296189997108),(1208,2150158270771006118239077379776518),(1213,6789226075725002719382),(1219,14610298723676822274079),(1224,9445872511697831805110),(1226,1022563257273840241868556894227),(1230,136343804436535),(1231,77380513590160463412609184),(1232,77380144857966262831538351),(1233,5192905983371837441557511305314479),(1235,136349240836228),(1237,1153060608666992797),(1242,3579082717203525869585),(1249,2535563662182935433296210846433284),(1255,26296534932603932728795161),(1260,122113314174702019414540329),(1265,10920927390935567114248),(1267,2150175601931556113565676156059679),(1269,13135667103081949831245),(1273,1441187618913443871),(1274,76473782579684604398510133),(1275,64680704482127553788846088),(1276,18610530701354691351287750754771795977),(1277,106115691282594),(1278,2398346975799809400854),(1279,3383639),(1280,1135032458006888515),(1281,3383607),(1282,7221305373764612348039637793841174),(1283,2287643992258225815572),(1284,3416445),(1285,563012082338471996),(1286,9335097462319832473764),(1287,140752992198846),(1288,1396149973036736534),(1289,11437373172956055117855),(1290,140754468831452),(1291,3121521),(1292,123615100264526885496700934),(1293,31133049881308641494245398),(1294,139104932954332),(1295,8892375605649107067056),(1296,77380587629366377950445736),(1297,1612349146651205702),(1298,139102986444988),(1299,3800421122591674408982),(1300,141303955292224),(1301,1441187618913329169),(1302,139104932823228),(1303,139102986444981),(1304,940937797626638517488289628182),(1305,17247993920),(1306,2941271),(1307,26296424243129542303227924),(1308,2892097),(1309,16912449632),(1310,1878030185027371028),(1311,1153060609606656188),(1312,1477224662806372377),(1313,139103322210492),(1314,309521886228302928163606331430),(1315,1400655222267109407),(1316,9335174025712856531031),(1317,1121523316177797284),(1318,9445602257235134111805),(1319,11363649242107861958661),(1320,193528878473313),(1321,3023207),(1322,9445872508951536042172),(1323,1153060608666992819),(1324,37783101291044111051563044),(1325,262470492037476332793191841836),(1326,9224457506631835812002),(1327,103366442524819),(1328,5111783786803894572796981974237348),(1329,70124671222156655263531144),(1330,419248647384101933708902064080137991897092),(1331,9076653869361651695763),(1332,136343133036567),(1333,140754468380829),(1334,194066553970710),(1335,9076843046387410083975),(1336,3416373),(1337,138555176222817),(1338,186346393992969624053498880161346085543578596747042948),(1339,16948995716527066676862577939511820292),(1340,2398346974700297912356),(1341,139104932921528),(1342,9445854497302006636713),(1343,1032519373351505834276999733268),(1344,3383655),(1345,609124836788429574634028155030),(1346,869298643609600052),(1347,828762948696850582),(1348,16980385980),(1349,10920936392636995239961),(1350,9445872513899069612189),(1351,7932928714644005372054),(1352,4612077861835095908377),(1353,1860016886029533206),(1354,3121509),(1355,1391681012522254396),(1356,571695147906785515749722611900089872408631),(1357,1121498015665127448),(1358,226503757905980),(1359,1139528916379541661),(1360,132506655170695),(1361,208915598770267),(1362,108205871442498522859716678),(1363,9076816018191838306482),(1364,83569393983512),(1365,3449161),(1366,436899746759081992),(1367,235851754471504),(1368,140754468913390),(1369,75264192600716640456605830),(1370,1139547611432976546),(1371,139103724904623),(1372,1139532216121606172),(1373,1139514621721690274),(1374,3023145),(1375,115461875466333),(1376,4612235510914415722556),(1377,117651435364375),(1378,9298023796647515365416),(1379,1387141674270367780),(1380,1000352274663350228308606795831),(1381,828762948898160788),(1382,117659019255848),(1383,1396149973036736550),(1384,1139514621251829917),(1385,13134545706772720951337),(1386,3121495),(1387,2810167),(1388,75262753538481367301767316),(1389,911234489795985226393818087465),(1390,4612172460519632535612),(1391,11437274089915626545177),(1392,72846082535910472508784797),(1393,194068164886588),(1394,1261055726500126740),(1395,153934245339143),(1396,193521630584924),(1397,633898146676441616215547707565),(1398,131955757547617),(1399,9445818464106941382829),(1400,138000387637410),(1401,4612235516959917588540),(1402,343044507321098804651781537468053635997760),(1403,8560329707622524969126),(1404,105559626539072),(1405,175933739245628),(1406,131948912320599),(1407,3514697),(1408,338961118978919537351459655859682759327785),(1409,34155733387751284634075144),(1410,11363757328497979400217),(1411,26296534923593984560586777),(1412,1787965337157812228),(1413,11363757328498919055401),(1414,176478126571600),(1415,3579082725450198794288),(1416,1711471770639220828),(1417,1261030437330010129),(1418,12101528030948404568089),(1419,16644833367),(1420,1711436586065436741),(1421,633883637721715641268445642897),(1422,846777897297813668),(1423,1139532215585407016),(1424,76473450290564718738555040),(1425,3732411555168788437774706762621020),(1426,1477242806694625288),(1427,12101573072442370629657),(1428,3547445),(1429,1121496924677243028),(1430,2810220601647359201387425286452572638547222549),(1431,77380587498737247328641172),(1432,851279847053607069),(1433,563012082002829357),(1434,8855193813449732988937),(1435,4169459609949858037808),(1436,4169450602750603296816),(1437,508960090381402120),(1438,141303955292272),(1439,2531609),(1440,15089828501747556081668),(1441,1010196854899879905402200621122),(1442,11806479219254303727645),(1443,828761849185280148),(1444,2951794317512816099336),(1445,4169401048307872243732),(1446,10367462021079417413654),(1447,4169256928720676110353),(1448,92368640614409),(1449,436899743067701265),(1450,3579082725447514095624),(1451,2398324448454548594696),(1452,170975736021000),(1453,1771072098453726330888),(1454,9445818464106941358256),(1455,1261038134985170951),(1456,2629913),(1457,2398346971949840908308),(1458,2398355979149095649300),(1459,11437274089914821238809),(1460,37783470270965980770877486),(1461,9187442420738211446838),(1462,100061396803607),(1463,117661570228358),(1464,93095405623582556569378866),(1465,14020088513050473963580),(1466,14020088508101261893661),(1467,30527332525343722908581896),(1468,46525129951315658936051423037645537286),(1469,100062068400182),(1470,10920927384338228887577),(1471,1477288985042141192),(1472,99140034721629315506159624),(1473,92365487005736),(1474,1126035161940942995),(1475,136901412266038),(1476,1044961022799282309),(1477,4612194980717128065053),(1478,153934379556886),(1479,226502146990102),(1480,446469076843822189383541004618663333142546),(1481,2398346971949840908296),(1482,2398346971950914674710),(1483,53171269930242354252782666467992838150),(1484,1261037034399662085),(1485,10920927384338228887560),(1486,1387137825576951828),(1487,163279154610184),(1488,7674638256168252850185),(1489,62870636653085369849487502),(1490,13023964316573926596628),(1491,1108009767241474203),(1492,1153058409375260853),(1493,68917036823248722171969561),(1494,950360688727080999),(1495,623979815286658158755778363540),(1496,216195324652494868),(1497,136905304703072),(1498,138555176222816),(1499,2398355982998929981462),(1500,106115154485398),(1501,1771072099553237975048),(1502,1441220604597764125),(1503,1008859098927800343),(1504,1333091880732508185),(1505,2398324456700751585302),(1506,15237506057473788264470),(1507,596757225155878550303456567304),(1508,77378373745326614956474513),(1509,61146779985817524438604509915531132972),(1510,1477242804882251784),(1511,117657945956485),(1512,66497856833787026402869393),(1513,1076487317018214562),(1514,279800745413419528413704822792),(1515,1607853794636169276),(1516,1085473625350619188),(1517,869298643609600157),(1518,33249260460539738727956502),(1520,1022615852926659422327654629398),(1521,633893309312739995191453434013),(1522,1477234009930588168),(1523,3984951637364395507720),(1524,8892375605650248040624),(1526,1481746407060275248),(1527,8892199939423304171680),(1528,120410952876103),(1529,1711436585125765173),(1530,633893309312767021187264168093),(1531,436943330606093884218115532847272180260870),(1532,963853893275656326),(1533,13134568224771730079753),(1534,208915598762076),(1538,2535563670948496279326199803977774),(1539,4612122911576070422557),(1540,869295895434641574),(1541,13208332683068834242601),(1542,139104396026044),(1543,1080981565830127687),(1545,8560320698771720708229),(1546,3800421130838347161622),(1547,8560320677882342318244),(1548,1121528813870424278),(1549,1477242804748099601),(1550,1022418282630906004),(1551,9445859000898815402159),(1552,17614238568165740544017971682778382365),(1553,37782916652445147639242774),(1554,616563963479319867582147010585),(1555,72846082535909922618753184),(1556,1139537714083274914),(1557,1914091971422199856),(1558,1612349146651090982),(1560,9445840982105011044518),(1561,9076874545743393079471),(1562,13577366650331427348521),(1563,202865264607240),(1564,1612345298225864751),(1566,6789226077374270161046),(1567,66497856797758229383905413),(1568,1612345298226176038),(1570,846777897163571333),(1571,77380587359119061139497122),(1572,139104865722574),(1573,1139536614236102818),(1574,15385147566807594008612),(1575,1261037034668236808),(1576,1153056760510529715),(1578,70126147164342885991891080),(1579,9445840983751526809762),(1580,9298194926832661831741),(1581,136902083084312),(1582,11438134382452713906198),(1583,1130533264211607716),(1584,37364062767750901858131376535997798576900618108932),(1585,1477242806694608904),(1587,3800421136333891878920),(1588,855785096552194183),(1590,144296838723706290205792430200727596605444),(1591,140754468913342),(1592,1657456062096048176),(1593,68916667681155480130322457),(1594,14647012062339038109700),(1595,139101174472756),(1596,1139543212379906212),(1597,1085494519158710445),(1598,130307430326404),(1599,180326148710470),(1600,1441214007528095785),(1601,122113314206249757130080309),(1602,1116998822943662096),(1603,1382790498151249048521751127997607798269591556),(1604,1585335795895246877),(1605,140753998692531),(1606,1396149973036507155),(1607,140754468659390),(1608,106115690315806),(1609,869298094457921700),(1610,1080994217999442092),(1611,140752992297150),(1612,1062975421308903557),(1613,1333088032240345093),(1614,77380587593326032837787810),(1615,633883637795466583818462560413),(1616,1261038134314082312),(1617,1589907011594821640),(1618,13208332681418425950249),(1619,262463237633895815541051154436),(1620,1153060609472446652),(1621,1261144238796775432),(1622,235846922059784),(1623,153933305790481),(1624,14942159953224739758086),(1626,77380144821925919732187270),(1627,11437373169107428777991),(1628,139104731275454),(1629,53199119357155448965939336),(1630,9076667383459068944534),(1631,115461875015701),(1633,126457864577158),(1634,869283249304879120),(1635,11437260579116744433689),(1636,208924121587772),(1637,68916889231285583149793437),(1638,14020088501504192159789),(1639,1711436584052023325),(1640,137454927143102),(1641,119996218070701037666377732),(1642,2287643984011888607240),(1643,13577312604387119833129),(1645,14020088505352482988085),(1646,196819494387791),(1647,906280311750288467691158683694),(1648,138555176222807),(1649,168797668150216573936684183442075429158916),(1652,11806425149670295044141),(1653,132506654875838),(1654,120960709066900),(1655,14021128846212858257453),(1656,15385147566807593812028),(1657,4169401060404111065148),(1658,19949194611138482535448580),(1659,108312969494662),(1660,309514328670817699280801996825),(1661,8892371100950639263949),(1662,1765472634030112814),(1663,7932969250889076744342),(1664,990910128676315293),(1666,7674638256168252850309),(1667,11806479219254303899693),(1668,11437229051169768464409),(1669,3800421130838347137049),(1671,2150098845719631791801134525636612),(1672,139104395952316),(1673,4169459609948045951024),(1675,62870636581019528467644549),(1676,981902380337037398),(1677,1787965337627672585),(1678,1000352270420351415916228501559),(1679,1085494519158980814),(1680,9261373541367982907558),(1681,136905372786785),(1682,2941239),(1683,1265545583842869270),(1684,13577312604387119865903),(1685,911234489795985226393683623982),(1686,13577366650332836921392),(1687,1085473625552068770),(1688,1477236209624916038),(1689,118207298977924),(1690,76473634974183185817444514),(1691,1130504673687797908),(1692,1108003719927218247),(1693,1085473625350701218),(1695,2398355985748178911254),(1697,137455128600769),(1698,1711436585126035547),(1700,9445859000902171279566),(1701,9445872508401847296206),(1703,2941209),(1704,9187347844602791264359),(1705,66498484090639526938181777),(1706,9445859000902238060719),(1707,16980517069),(1708,136349643186263),(1709,77380144655278989489971345),(1710,9445872507299181199522),(1711,9335178533710866424028),(1712,9445872513900143747292),(1713,360326454774513681),(1714,1085494516742758562),(1715,1711436585126076507),(1716,1612350795918622799),(1717,74357498236005668575559814),(1718,5111783786803857670274693641601156),(1719,9335178527112722612397),(1723,1153058409979633848),(1724,1085497268072390820),(1725,1031445275376517253),(1726,76473745654667421699965096),(1727,1121526065091354820),(1728,131951932645510),(1730,463918594066292761),(1731,30527775260712291088408584),(1732,136900472651816),(1733,9335174032860353331369),(1735,16980123805),(1736,1121527164602982497),(1737,1153058409308528824),(1738,633883637721724649017456173201),(1739,53171655395067583412431608611286155295),(1740,16980582590),(1741,9445561728687987327138),(1742,137455665160382),(1743,1477242804882317329),(1744,1603340847884836900),(1745,14020966716625669070893),(1746,12617964804669589348377),(1747,9224480049372071608498),(1748,139100570427549),(1749,9445859002551438721230),(1750,1261037034668236822),(1751,16710893635),(1752,136904768495797),(1754,140753663148207),(1755,140751515803838),(1757,140754267545831),(1758,140753663287486),(1760,8117414157133615865989),(1762,1135039063399170237),(1763,1153060609606557853),(1764,1139548160517439645),(1765,1139543210634780829),(1766,9187347846801680384133),(1767,2695489),(1768,9187347846801680384148),(1769,11437260579116945760281),(1770,9224493560170953719986),(1771,1153060609338343586),(1774,1080994217999245484),(1775,1441187618577842207),(1776,9335137996365948010660),(1777,34156213174253781957345348),(1779,15680241429891399680048),(1781,62871706577752443885592712),(1783,9445818463007429746864),(1784,17180778559),(1787,9335137994716412084412),(1788,7932955736241568268438),(1789,139104396026076),(1790,1139545961829990562),(1791,139104060448988),(1794,1441214007528095761),(1797,13208620918393862373446),(1798,113262516625542),(1800,1441220604597878837),(1801,14647012049144898576388),(1802,8523251547150365376678),(1803,4611978786491718869014),(1805,1085495069048881318),(1807,1139536614974398628),(1808,123158187925568),(1810,1121496924677243037),(1811,9335137998564367016093),(1814,77380587633858430155210914),(1817,16643702808),(1818,15385147558008279416877),(1819,131957436235919),(1821,1603411766250586148),(1822,1261030437329993745),(1823,950360688592978068),(1824,17181425775),(1825,2029367050631957913622),(1826,1121531563320606904),(1827,136905372401833),(1828,1108003719926571031),(1830,124831036072094796651946006),(1831,1139534964633034933),(1832,1585335794821365789),(1833,193520556802065),(1834,262470492037476332790977019913),(1835,136905372786914),(1838,15385435793333240111145),(1839,138003474841748),(1840,9335160519309470965922),(1841,1540287703248216083),(1842,1540287703248429078),(1843,4612194980717128286268),(1844,262474118076930293647676858374),(1845,2150158270771006118225883240243209),(1846,10330568524684251570196),(1847,1139534964633034930),(1848,2150158270771006118245676664365097),(1849,4612194980717128286244),(1850,32040076400016677881266206),(1851,1540287703248683030),(1852,1603343596529541197),(1853,93702598165064096694992915),(1855,732948758531360015135107252228),(1860,1657386790648406055),(1862,53171412006152339592386521244270780445),(1863,124809335308436),(1864,1261055726500126728),(1865,16710811672),(1866,704536),(1868,136905304703000),(1869,1139547611097129129),(1870,252559716987521837668862312452),(1872,8412679160296561352741),(1873,544759510679549845812714553484),(1874,51177306242105847302383458256748167174),(1875,16980582638),(1876,1071961177268347046),(1877,6641530511650326749316),(1878,105016045478050),(1879,7895909108658213396501),(1881,360326454774497288),(1883,7261379967809664439706084396597314),(1884,14610298741270619193410),(1886,1126030761008660642),(1887,1022421581635739802),(1888,9076870067985173766183),(1889,11437373172956055117849),(1890,130856984780990),(1891,2150175605558739445819580415852588),(1893,132506655170726),(1894,10920927384338698674184),(1895,9076870068535266394247),(1896,1612356293946564646),(1897,14647106643980540108804),(1898,193528878342224),(1901,309519165997544756919495245870),(1902,202317723459632),(1904,8296352310013454361379438493581316),(1905,1126036812013772990),(1906,1477237308465479748),(1907,5756059726129482072092),(1909,1477288985041903641),(1912,141304224686144),(1913,589329584920166268654061821960),(1918,13577312604387119996945),(1920,14905446623357811671084),(1921,1711436585125814331),(1924,74356059178275094828253334),(1926,227056332455986),(1927,132506655170758),(1928,855784546461073558),(1930,14610330271413866733609),(1931,3210003715043230982169),(1932,16980123831),(1933,15089733919008555704326),(1934,140754267152567),(1935,77380587593330983257620649),(1938,11806335077677747380245),(1939,77379738826905519119466656),(1940,13577312604387119996969),(1941,14905446628856175190060),(1942,17614218278324869805389448653153091628),(1944,141300197097568),(1945,9445602259984517972128),(1946,77378373745326615426252960),(1948,55617340012292486455304215),(1950,11806208975238779478053),(1951,14905446628856040955950),(1954,1540278906819895303),(1959,1130507972356915350),(1961,14315123785353289572356),(1962,1031427681043259561),(1964,194068164870192),(1965,77380587633858429484122274),(1967,702609372504858647),(1968,2213847999418284015624),(1969,11363649245956488470569),(1971,9445818456959310487712),(1973,633898145016045481903791554720),(1974,75264155684703894810968198),(1976,16643792983),(1977,428359293447726618612752400430),(1978,103374595022295089096876063),(1980,136349105725449),(1981,74357830281905344559308966),(1982,1117016417277452433),(1983,13614192578987347722262),(1984,1261055728110739476),(1985,1116984526607818884),(1986,9335178533710396661980),(1987,58337681405931764137042065),(1991,37783101282035265012547652),(1992,1139547610493132969),(1994,6789217066326523355284),(1995,1157562008867749952),(1996,13208377720165357772847),(1998,1950106469487812616),(2000,508945242477723665),(2001,1080925489058750487),(2003,446468079719961639672241948649216935002116),(2004,507587455961990950708201242668),(2005,1112516666678870180),(2010,1035927981732978822),(2011,1396207697397170198),(2012,3456759799952473744267448106246252182475317270),(2018,1481746407194722384),(2019,1441214007528095789),(2020,2150098845719631841347876782391300),(2022,2398315440155648008200),(2023,3210102794234831904775),(2024,139102986444957),(2025,15100985398),(2027,42540285907390561996526975170991505576),(2030,1391626030229389320),(2033,136345280520215),(2036,1153060609338433743),(2037,8486511133003174191143),(2038,9335137972723360481437),(2039,810742502202318983),(2040,2213857015963387609108),(2041,16980582463),(2043,1261055727171215367),(2045,1044962122512392367),(2047,16710893598),(2050,136904701681871),(2051,193520556679197),(2055,15089945617330784911409),(2056,76471347307691621823561876),(2058,1843230),(2059,3726481021160122425364),(2061,1261144240944259092),(2063,1955580071587468197908),(2069,2150098845719558013830939430526982),(2070,136904499298400),(2071,136900472733736),(2073,1387141674538803220),(2075,1261144244769464342),(2076,1116978473051824149),(2077,1333156203773370385),(2078,74956610765771158812041224),(2079,125908712800453),(2080,1261055727171264537),(2081,1261144240944390169),(2082,1747451636101980164),(2084,9335174030108353093794),(2085,12101951378110745485337),(2087,1441187618577834025),(2089,136895707930648),(2091,1062977070777999524),(2092,479170743894688357843060594225076387520541),(2093,122113314206249757130063927),(2094,12101573074643205824517),(2096,1261037035473543173),(2098,12102523333613684621382),(2099,139092516323358),(2100,9334863232799689334808),(2101,1044961022799651021),(2104,8485894117313296449561),(2105,1477219162093846533),(2106,3568500366793346693032449944603238202729480198),(2108,15033638999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743026 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ba197c8411105 0x6d4173415d82ba 0x14dc0ae4545855a 0xc2f68db082bb) (w 0x3624475815d0566 0xacc00f80038af6 0x36c447545d782ba 0x1c165c68b828d3f)) (q (w 0x2bf457488390f02 0xc00d811d0276 0x23ac2eb815d0566 0x21ac4308ada9083) (w 0x18642c0877d0f6e 0x236c46b8b8d09c2 0x153c2ac88c711be 0x10ac2e388410aaa))) (q (q (w 0x6c08e813b063e 0x1a7c52489190bda 0x175c0ae82b30006 0x2d64192413b91d6) (w 0x16e455f486187ba 0x218420d825d1082 0xbac3598d9516a2 0x4141cf8dd1048e)) (q (w 0x17b4365813b078a 0xc08e85d70d3e 0xacc00d835f0026 0x1aac389400391d6) (w 0xf8c502413b8d72 0x19844f1857d14b6 0x26244f7894313a2 0x91e2c0831f0856)))) (q (q (q (w 0x91c57483b318c5 0x20e43b1823d0276 0x280c3a387ff10d6 0x1ddc3be8781107e) (w 0x6c08e81430ef2 0x5740018d771b26 0x318475c42478566 0x10ac2c987f50aaa)) (q (w 0x9764ff8a03063e 0x21ac09f82550469 0x20cc3f38781107e 0x1ec08e8839105e) (w 0x1f743db8ac8846b 0x220412e85550752 0x19842be82350b26 0x24fc4a189471276))) (q (q (w 0x2cd4038806b1262 0x364c2c0824700f6 0xc7c21585c71aee 0xacc08e800302ba) (w 0x1ec5c142358036 0x2ba42a6892e848f 0x1df43c087ff1072 0x47427082470286)) (q (w 0x6c57e88eb020a 0x257c0ae82b30276 0x41453582350da2 0x1a209dc8eb02ba) (w 0x1d8c4c08a5b06f2 0x1ffc435883910aa 0x1df43c082a1055a 0x1ec5c687db0ef2))))) (q (q (q (q (w 0x10ac4c289891262 0x15f42c08003063e 0x6c159811d02ba 0x220454c8d06846b) (w 0x1f943bd831f0856 0x8f43c088390efe 0x972123c77d10d6 0x1ac1d482b11eb2)) (q (w 0x50c2dd8b2d127e 0x1384123813f171a 0x19842be85810a3e 0x160c4808247823a) (w 0x280c6d485c7046a 0x6c10e81b112be 0x1b3c0ae82b3020a 0x1ae409d86cb0356))) (q (q (w 0x263211ac8eb0a3e 0x8d44a389ef0d5e 0xc4af821d0362 0x6ac082801b023a) (w 0x1b3c6d486b90d96 0xacc28f88eb0276 0x1ddc382413b82ba 0xacc00d811d0276)) (q (w 0x2af466b413b82ba 0x1b3c53541ab8a8a 0x7c159421d9b52 0x4ec12ac15d046b) (w 0xbe45d383928277 0x1264598824b0a12 0x31ec6c887750ca6 0x14c448b868b0b42)))) (q (q (q (w 0xacc00d831f0d72 0x4ec2f8815d11d6 0xde6001890c84bb 0x163c47585311601) (w 0x9746c4815d0006 0x3094159413b8276 0xe4e0828f9484bb 0x16840e886771b21)) (q (w 0x1ae44758a7d02ba 0x19747ca439f8bea 0x4ec4758361020a 0x126608288ea8767) (w 0x5741d9815708c9 0x4ee09d85f50d72 0x190a12ac25506f1 0x126435881af168e))) (q (q (w 0x362c2fa815d08ca 0xe7c47583610d72 0x6bc3298392835f 0xe4a0d7c8eb06c2) (w 0x1a44804379852a 0x1dec650890511f2 0x102403287df0fc2 0xa1c1ca83d314c6)) (q (w 0x3e5418b81b103fe 0x119424c86b1183a 0x9540d783791b22 0xacc00d85f506c2) (w 0x4ec1ee815d11d6 0x102441e8258835f 0x91c30c857d0cc2 0x250c4a38bf703de)))))) (q (q (q (q (q (w 0x160403d806b127e 0x10ac2e386511de6 0x1a2c57c811d063e 0x11942cd8531043a) (w 0xf740ae88eb1b22 0xc15981af0276 0x20fc50241ef8036 0x19a443888670faa)) (q (w 0x263427086190356 0x261449889891302 0x9542c1806c84ab 0x14c410e868b023a) (w 0x6bc1ee815d0856 0x6c18f80030566 0x1b6475813b0c8a 0xe34288808b0305))) (q (q (w 0xffc17c838b1baa 0x1ae429881051566 0x6bc001801b063e 0x4c47582951662) (w 0x4ec386806d0b42 0x112c618408b83de 0x33543bb81e301e6 0x41603d811d171a)) (q (w 0x2fdc4168d071101 0x251c00082470cc2 0x414498893f1286 0x14c410e868b023a) (w 0x22c2f686cb00da 0x23ac21586b90b8e 0x6bc09d83dd02ba 0x6c18f80030566)))) (q (q (q (w 0x1b6691815c8003 0x5424840018002 0xacc5e3801a8117 0xf744af413b8be2) (w 0x57403d85f10276 0x1cc57a41838566 0x15f474688e2835f 0x1d8c0398149035e)) (q (w 0xc7c2158855047a 0x1ec2c0813711d6 0x1f943be886b0ffe 0x2e343c088390efe) (w 0x6c159811d0002 0x1ce0ae80030306 0x26244f0905911bd 0x1f9441c818300e6))) (q (q (w 0x2e342c0877f0f02 0xc000831f0856 0x6c159811d02ba 0x10ac03e894280e7) (w 0x1f9449f8931063e 0x1f63c088390efe 0x1f409d8723010d 0x280c73d8d1b0286)) (q (w 0x57418f842b0b8e 0xc00d82b3023a 0x1f63cc8001118e 0x3e040a180e71a35) (w 0x10ac404807d0eee 0x6c159811d063e 0x1f600088c7127e 0x401438d8b1f1bad))))) (q (q (q (q (w 0x2564564893b158a 0xbcc6d2846b1a46 0x1e4410c869b0d3a 0x1ac3a287390916) (w 0x3e040a185bb01ce 0x1f543c0883f13fe 0x20e4417882d0fce 0x16042be807d200e)) (q (w 0x1cc4988907118e 0x10ac35c85c7023a 0xc000801b063e 0x26da039c15d0566) (w 0x25f449b825d1832 0x23ac15980730d16 0x1ce298800302ba 0x17d447583611055))) (q (q (w 0x26dc5c589ae80fb 0x21e4dd88d312fa 0x3e4400f807d0a62 0xacc03985f500da) (w 0x4001815d11d6 0xe1ba8bd28003 0x344a036c95116ed 0x1b2039c27304fe)) (q (w 0x30a449b857700f6 0x245c00d82ed0af6 0x418181f7135e 0x2f0a036c2b3026e) (w 0x25f400d88d31586 0x418181f700da 0x375a036c2b3026e 0x245c35c806d0aee)))) (q (q (q (w 0x4dc000830303ee 0x832036c71b0566 0x364c0a882211fde 0x18ec37c84c90cbe) (w 0x15cc6bf8a4b1a32 0x6c18f85170ac6 0x7dc29b89ad1b22 0xacc09b80010606)) (q (w 0x10d44ae406d80da 0x375a03ec5a10012 0xc0c0fb89170d72 0x1c6c15981370002) (w 0x2cfc527406d80da 0x1b209dc0711732 0x3bc09d406d8a62 0x4640f487a48277))) (q (q (w 0x158c2b9862a8293 0x1bc462415d9852 0x2994193418381de 0x6be17687d51652) (w 0x524074873b1f91 0x1ec80b81b9123a 0xbb409d831f0856 0x50c0748d1a8293)) (q (w 0x7be03d88c483d3 0x7bc3d280e91385 0x3d8a10ec2ed022a 0x8763bc821d14e2) (w 0x88639383651e69 0x4540c1821d1719 0xf9470b421d85da 0x456188f5048f))))))) (q (q (q (q (q (q (w 0x1b44dd82b30036 0xccc3be42558a62 0x26dc49b807b171a 0x6c5618c190af6) (w 0x25f41598537135a 0x26b212ac53104aa 0x96629885371a46 0x97637687c31299)) (q (w 0x1d7c3bb804d1525 0x13608c806b0286 0x19a470884c11531 0x21ac3ee897d1ace) (w 0x280c3e7857b1412 0xc9c49b87cd0fa2 0xbb418f842b0f4a 0x13844d9801b0002))) (q (q (w 0x26b412c89b70c32 0x26bc03689bb0a6e 0xa1e29882b304aa 0x19a433982790f65) (w 0x282443584df17e6 0x18643e687d114e2 0xa0c260864c852b 0xc7c2158c7510ba)) (q (w 0x24da141c61906ae 0x25f43d9857b12ae 0x282468e84df17e6 0x219c3f387a91652) (w 0x2b3c141866910e2 0xa1c0878751052a 0x26cc18f842b0b8e 0x1b44dd861906ae)))) (q (q (q (w 0x138412a89af009a 0x14dc4d68259136e 0xacc00082ed0a62 0x15ec4be42838036) (w 0x79413d8937080e 0x21c414189b30036 0x18644338a0917e6 0x9544d78259136e)) (q (w 0x1b429889bb0002 0x1ebc6698e68850f 0x282426f8bf3050e 0x21c443387811652) (w 0x26cc18f842b0b8e 0x1b44dd861906ae 0x138412a89af009a 0x14dc4d68259136e))) (q (q (w 0xacc00082ed0a62 0x3c52143c2830036 0x10ac80b81ab125a 0x2e721bcc2ed063e) (w 0xde47348e9d01d2 0xbb4026831f0856 0x3d8c53b894c8717 0xc7c215838b073a)) (q (w 0xe2e176804d0c32 0x2fcc67783791cd1 0x1f1459488431112 0xbb402686190716) (w 0x33bc260841686f3 0x1f3441f8a0917e6 0x19a43398e8906f2 0x26cc2e38283050e))))) (q (q (q (q (w 0x26ec30c835709c2 0x6c12a89af00da 0x26b40008259136e 0x95629882b30a6e) (w 0x209212ccd1b0285 0x15f4176813b0f36 0xacc00f893e8507 0x1174417428784aa)) (q (w 0xd5e2aa843915d2 0x6c2e382870505 0xd5c27082550002 0x148478642838566) (w 0x1d7c1ce877710e6 0x6ac3d28b8d0cda 0x1384141807b1222 0x186408e831f0856))) (q (q (w 0x6c17682550276 0x1de20d5c2b30002 0xebc1ce88730d02 0x24443d2866d0286) (w 0xc7c215807b0372 0xa0e176813b023a 0x261446d81990441 0x41ca83a50762)) (q (w 0xc9c5738e9c8443 0x222407487d50f02 0x24fc1108cc904ba 0x171c30682371382) (w 0x1b4176831f0856 0x954000801b023a 0x11b467842378566 0x1e5c10c87cd052a)))) (q (q (q (w 0x4fc035848d0ea2 0x186418f842b0286 0x20ea143c2ed0276 0x2dcc21c86950dae) (w 0x29c45048cf109be 0xc7c21587790eee 0x3a414343578c32 0xa0c08e8357027e)) (q (w 0xc9c13d8e68850f 0x281c09f87771406 0x16176800501d2 0x91473c84d312b5) (w 0x3a742298f45009a 0x3b0c193827b1546 0x20fc5048a0313fe 0xc7c21587790eee))) (q (q (w 0xbb409d8619023a 0x20fc5fd404d8506 0x1e5c10c87cd052a 0x1ac182848d0ea2) (w 0x140268143027e 0x8dc14383af073a 0x171c09d81ab0506 0x474176831f0856)) (q (w 0x4c00d82b304aa 0x202026c6190002 0x8fc18081510992 0xc0c03680091ada) (w 0x17b43ba80110002 0x1ae42d082550a3e 0x952040c01b063e 0x15543ac413b846a)))))) (q (q (q (q (q (w 0x20d40a1813f15d2 0x78c19387d30efe 0x24ec49f8d910102 0xc7c215857d0276) (w 0x6c08e800105da 0xacc12a804d0cc6 0xc1d7876e8277 0x4fc3bc8a71129a)) (q (w 0x86462a8797091a 0x3db42f1804114de 0x3b0c19381e304f6 0xc7c21586b90b8e) (w 0x47428f800105da 0x17d400d82b304aa 0x15ec4bf40038b42 0x54629b8001074a))) (q (q (w 0x2b1c12681b114c1 0x1ac07481511d4a 0x29c43bf8143027e 0x10ac00187cd0fa6) (w 0x47403682ed063e 0x95433180130036 0x4ec81785f50566 0xe2d08001009a)) (q (w 0x8dc11080ef04b9 0x6c303860d1382 0x40b20a8c2b30002 0x4ec81781510006) (w 0x54a001c04d0026 0x2394282874f0312 0x24b43c2880f036e 0xc7c21587af0f66)))) (q (q (q (w 0x280c19381e51d86 0x270209dc2ed023a 0x15720a8c23d0a6e 0x208c0d387f5038e) (w 0x3a458487510eaa 0x3fc40db86ef0c3e 0xe7415586d917e6 0x2c2c65b81510276)) (q (w 0x280c43588390fae 0x1df43c08a711412 0x1ec0a187790eee 0x10ac2e3804d0006) (w 0x95408e82ed063e 0x4331801b0566 0x1363d590448007 0x5460768fdd0fad))) (q (q (w 0x9720a9cb0711ed 0x39474741898762 0x6260768188834f 0x14fc37889c30f49) (w 0x149c584844d1012 0x10e434986991f9e 0x211c44488750b56 0x6e407481af103e)) (q (w 0x10ac30c81ef0306 0x6ae08e82ed063e 0x25746b6801114e9 0x1f4203ed00500fa) (w 0x2040f183270666 0x4176821300f6 0xacc331801b023a 0xc5da8d9104aa))))) (q (q (q (q (w 0x7c4a3408180da 0x2ed415982550102 0x2ed2040c06d0006 0x9540368003046a) (w 0x1fec41f85ae835f 0x20247d3861b0872 0x280c65b857d1612 0x1604270831f0856)) (q (w 0x60c0dc80e9171e 0x6bc4a3807b03de 0x2ed44f4808113aa 0x1b400082ed0006) (w 0x6c1598255023a 0xf7408289468007 0x2cf4327895f003e 0x2ed412a801b0d72))) (q (q (w 0xc4f785f10566 0x17d44a1408180da 0x4ea082c0030be2 0x4ee17687d71616) (w 0x27440c1c21d1201 0x17c42f6810513c2 0x204001801b0002 0x27840c141058566)) (q (w 0x6c000801f1286 0xc04082550566 0x168403e8d908103 0xc7c35c808113a2) (w 0xc28f806d0606 0x7c00d8001020a 0x669182550566 0x395c39186a91b75)))) (q (q (q (w 0x600180011766 0x1072001c36111d5 0xb3c682401b87be 0x1b61e288ea803f) (w 0x24e203ec51f1b11 0x1f603e8537159a 0x4c2040c35f11d5 0x192415e400b8016)) (q (w 0xc52082c6690ce6 0x2f22098c1d50786 0x1f44a241838e4e 0x6541718dea80fb) (w 0x71e14b80c0835f 0x5020f7cc4511d5 0x330a10cc07101de 0x2645d180c100aa))) (q (q (w 0x1bd40a540c18996 0x195c4d087108297 0x8d659188ea8443 0x2e6211bce631ca9) (w 0x9d476342559a36 0x153c708840f05de 0x1f043f2830908e2 0xe943bc877f14e2)) (q (w 0xa0e3a688ea84bb 0x1de412e85550f81 0xa5617d88ea850f 0x205212ec25d0289) (w 0x1cdc1e542b38c66 0xcce076847085f7 0x23aa1abc3cf11d5 0xc0c18041c98392)))))))) (q (q (q (q (q (q (q (w 0xc5618a88ea8603 0x23aa18cc31911d5 0xd3c4754317862e 0xd7e1db88ea869f) (w 0x23aa1b0c3c311d5 0xc74475431b8636 0x40608088ea863b 0x23aa07cc0f911d5)) (q (w 0xc4447540fd81fa 0x41e08388ea8623 0x23aa1aec35d11d5 0xd2c47541cf839e) (w 0xd361a688ea8697 0x23aa17bc2f711d5 0xef447542f985f2 0x7460e888ea86f3))) (q (q (w 0x23aa0eac1d511d5 0xc0c1b941d983b2 0xdbe181836e86e7 0x76a1b5c30306d5) (w 0xc0c0ef41db8606 0x78618181e083bf 0x23aa189c31311d5 0xf44475438b87a6)) (q (w 0xe4e53e88ea871b 0x23aa1cfcb1d11d5 0x2ea447543b39656 0xef65dc88ea876f) (w 0x23aa1e1cb4711d5 0x2aec47543c5975e 0xf3e62388ea8797 0x23aa1e8cc3d11d5)))) (q (q (q (w 0xc0c1ed43d3983a 0xffe65e88ea87b7 0x23aa203ccff11d5 0x324c475441d9a02) (w 0x114e66588ea886b 0x23aa232ca2f11d5 0x2a34475446b8d9a 0x124669a88ea88db)) (q (w 0x23aa260c92711d5 0x3744475451197de 0x14866e688ea8a2f 0x23aa2a2c3031af9) (w 0x3894475457b9596 0xb9617288ea8b5f 0x23aa2dccf2711d5 0x3ccc47545d79eaa))) (q (q (w 0x17c661388ea8bdb 0x23aa2facda911d5 0x6b4475461b91a2 0x7de18181f6835b) (w 0x23aa06cc30301b1 0xc0c8344643a022 0x165e2cb88ea8c9b 0x23aa328cc9911d5)) (q (w 0x21644754653993a 0x120624088ea8cbf 0x23aa27fc4ff11d5 0xc0c1b1466d9eb6) (w 0x19de1818eaa86c7 0x23aa340cad911d5 0xdb4475468b94be 0x1abe72788ea86db))))) (q (q (q (q (w 0x23aa00bc01711d5 0xc0c14443818702 0x5660ac88ea8513 0x23aa35cc80b11d5) (w 0xc0c08444b18962 0x6060c088ea8213 0x23aa2e8c5d111d5 0x2a3c47546cd8eae)) (q (w 0x1b4669b88ea8d9f 0x23aa377ca9f11d5 0x1a1c47546f99c7e 0xc0e18189228d0f) (w 0x23aa352c6a511d5 0xd6c4754705982e 0x4ce09988ea86b7 0x23aa386cc7b11d5))) (q (q (w 0x534475414f829e 0x1c465d588ea829b 0x23d2098c13111d5 0x6c418d473795be) (w 0x91e09082468e73 0x1d4a3a6c077189d 0x15ac4d6474f80f6 0x245c35b83448ea7)) (q (w 0x342447a43458e66 0x10045618b6a8eaf 0x7ac1768e428eb3 0x26c42008b6b0eb2) (w 0xd9449b80810002 0x1dfc56181428eb3 0xbb43ab807b0fa6 0x1d5e00089b103d6)))) (q (q (q (w 0xc0c6e386a10f39 0x26ec39984011d5e 0x1dd60768a368607 0x1ad23c2c6451d79) (w 0xc6a3cbc6e305f2 0x17021bcc2f906f2 0x1afc3a5479987a6 0x3d61cd80f48e97)) (q (w 0x11a65388a0908d1 0x702129c2530e01 0x313422e8ccf0056 0x1c3a0e0c6191412) (w 0xc6222ec6bf0dc2 0x321465d47018d4e 0x5f23cdc23f113a 0xe8c69f417d847e))) (q (q (w 0x2ae44dd423f85da 0x22c23cec3a50746 0x106a1b3c75906ce 0x3a52166c72b059a) (w 0x6c7a94759826e 0x1f0e1b38e468037 0x2f6c1758eaf202d 0x245c32b8239150a)) (q (w 0x8e61fb89371162 0x78c08587a50265 0x3b8c3568c090682 0x41fb841b0472) (w 0x24dc369867d135e 0xd9c45884fd0f86 0x4ce35b89170e56 0x4cc4b387570e21)))))) (q (q (q (q (q (w 0x13f43e189370a6e 0x1b9445889b906ce 0x8e64db813392fa 0x1f0233ec79d12f9) (w 0x3082388c3b10ab2 0x2b0c4b347a58aa2 0x142404547c396da 0x17c49e408b8a16)) (q (w 0x55e35181568f9f 0x26e2405c72b1aa9 0xbb480f480f9ee2 0x6c481e4815823a) (w 0x20961ca8c809047 0xe0e1c18ff71e35 0x9418647f58fea 0x963c38a7102ca))) (q (q (w 0x13fa415c5871205 0x1ca46de483b869e 0x21560ea831a9083 0x1d2a42cc5751aa5) (w 0x48411f485d8216 0x1adc55a486187ca 0x21e63978a2090eb 0x3b42440c4d30cd1)) (q (w 0x6940a2488d9d12 0x1b1c287830e834b 0x12e41d2814a861f 0x143e1ca8ff08297) (w 0xbb408e90391215 0x2a2429b83cd072a 0x14bc29b88bf1296 0x31dc54448958a72)))) (q (q (q (w 0x27cc80a4895912a 0x231e29b89ec918b 0x2adc4818f7513b9 0x24a41e589ff1406) (w 0xe5446287dd0a6e 0x23464f98902918b 0x225439888c51511 0x2c1c48148c59296)) (q (w 0x2396544839511c7 0x252c29b8539117e 0x1cc644a8731118a 0x1bfa462c3e91425) (w 0x269a37ec6fd192a 0x23a603e808300fe 0x22f446083a51901 0x13a405d48eb9156))) (q (q (w 0x175c03e40bb9012 0x175e2c289e689d3 0x46608781190e89 0x31dc1c087331fad) (w 0xd3c17b80010d76 0x234c48b8fec8e8b 0x11cc03d89af1b0e 0x26b437288b10bee)) (q (w 0x1e7c56348ff8a6e 0x15dc47f8a2c8f3f 0x1e7c4b38d8711a6 0x11cc1098ea100f6) (w 0x17dc4d78537135a 0x44d886e51162 0x24066368b9a91ff 0x1e043d4814520c2))))) (q (q (q (q (w 0x1c0c30b85ab108e 0x23fc1ca83970742 0x1ec6c388d30aee 0x26bc239859d1d42) (w 0x26c44c789b30bee 0x14dc4d6872f0002 0x23fe37288b10426 0x1e043d489010289)) (q (w 0x26ac30b85ab108e 0x22c44c789b300f6 0x26c42ce872f0dca 0xe5c1ca81b90002) (w 0x211e1d188d30742 0x41843bc867d14fd 0x30344d7884701de 0x1cbc20088b1072a))) (q (q (w 0x1bc7b048478dca 0x1ec7b0406f81de 0x240642386e51162 0x241e1098c0d1d42) (w 0x1b9448385771d5d 0x3fb44b34907945a 0x15144d78ea10f3e 0x26c448b8eaf0aee)) (q (w 0x211c37282130002 0x21e22a2c901120e 0x3a843cfc62d20ae 0x23fc10985450362) (w 0x22c43cf84728a8b 0x84c29b89ad0dca 0x2a2a3cfc8ff0a8a 0x234a423c07b173e)))) (q (q (q (w 0x1f8c5af8577172e 0x211c3d387470efe 0x259c3cf81b11516 0x151423983b710f2) (w 0x263c4d9821311fe 0x22c439780011362 0x151629b89ad0dca 0x17f439786b70725)) (q (w 0x28b23cfc54500fa 0x1e7c20083950cfa 0x1bec4218e3a8cfb 0xf41838e5f0f8a) (w 0x26bc0f0859d0076 0xbb439780011362 0x151403e8e9b12ce 0x1e7c33e8a2d04c6))) (q (q (w 0x12bc78f403b8362 0x1f4397803b1ac2 0x280c39b403b8a8a 0x3abc18681e18f7e) (w 0xbb433e803b0aee 0x3a6c4b381b10f3e 0x1b94458854500fa 0x3a6c0f089668077)) (q (w 0x1b94458854500fa 0xbb43ce8eaf0612 0x15dc3728e9b12ce 0xe4a0f0c54500fa) (w 0x14640f080030e02 0x151403e85fd0e5e 0x245c43a403b8076 0xee33182390076))))))) (q (q (q (q (q (q (w 0x26c43ab8d5112cd 0x1f437288b10002 0x7865128c7706ce 0x98e37287571161) (w 0x1f4131834518e5 0x252c37288b1135a 0x1d14757874e84c7 0x1f401d89b7122e)) (q (w 0x1b944588d8f135a 0x259c4a581e10a9a 0x1aec36985ff04c6 0x1ccc1b3826312ce) (w 0x21d20f0c03b0002 0x13843228b370a9a 0x1f415b89171d4e 0x7844be803b136e))) (q (q (w 0x1724615877c83c3 0x1ec5a58bb1028a 0x7842224263856e 0x1534574875283c3) (w 0x28443e9883510ea 0x26dc48b89670f86 0x1b944588ff30076 0x2ba43ce8ae2868b)) (q (w 0x38b429b854d135a 0x245c6cc834507fa 0x1c6c36d803b136e 0x2b0c50343459fe6) (w 0x3fcc4588f1912ce 0xec37281e10606 0xee373834512fa 0xc0e33685190c85)))) (q (q (q (w 0xc0c12183f91321 0xec00184ff1b32 0x245c36d86b70e36 0x2fe4141403b83c2) (w 0x139477e41e18982 0xa0e248814e8487 0xc72118c23100f9 0x74403e430380da)) (q (w 0xd161f8840683a3 0xc5a195cd250655 0x307c20d43938d5a 0x1d62203c9fb0496) (w 0x16e2248c53920f2 0x3672257c72d0bda 0x26f227fc727133e 0x447d45459036))) (q (q (w 0x1726388882e8b73 0x350a116c22d00f9 0x271a2f6c38f0d52 0xd341e846438002) (w 0xb64137412b8256 0x19b62ac8ac087a3 0x271a33ec0011361 0x12640c247018a76)) (q (w 0x241441d89028e6f 0x1b6c51f474591ce 0x1d4e29b89a68e9f 0x38323acc577165d) (w 0x47cb405780ae 0x7de09b81f68f3b 0xa2219cc6a70671 0x1ca47b342898c1a))))) (q (q (q (q (w 0x1a9e23f8cfa8c1b 0x6ba3cfc6bd1fd1 0xfe416641af89ea 0x1f161fc880a859b) (w 0x19e2405c0011b55 0x65416546798d6e 0x1b3617b86cc8597 0x105a421c9351505)) (q (w 0x3400f44178c12 0x7e3038626801b 0x1ae2313c3a50cbd 0x181c42b465f8026) (w 0x11a61d284688c0f 0x35aa012c0f10049 0x242414140f18d7a 0x1ce13d80728507))) (q (q (w 0x1f2070c00101c1 0xb4403e427b8bfa 0xb5616a807c85a3 0x1f20e5c1cb00f9) (w 0xb1403e41c98392 0xb7616e807c858b 0x1f216fc2df00f9 0x17e403e45fb8bf6)) (q (w 0x17be2f7807c8bf3 0x1f22f9c5f300f9 0xd9403e435986b2 0xd461a8807c86cb) (w 0x1f21aec35d00f9 0xb2403e42e185c2 0xb1e163807c8593 0x1f2111c22300f9)))) (q (q (q (w 0x20c03e4085810a 0x1fe03f807c8107 0x1f20e7c1cf00f9 0x7ec03e434b8696) (w 0x7f60fe807c83f7 0x1f20ffc1ff00f9 0x80c03e4205840a 0x7360e6807c8407)) (q (w 0x1f20e9c1d300f9 0x80403e4225844a 0xe001807c8403 0x1f2114c22900f9) (w 0x8bc03e4227844e 0x1f6115807c845f 0x83a106c2130419 0x84c0ee420f8426))) (q (q (w 0x76e10981da83bb 0xdc20efc21303bd 0x84c174422b8426 0xdc6109860285d3) (w 0x2222fec2130bfd 0x84c1b940898426 0xdbe109836e86e7 0x12109c21306d5)) (q (w 0xe941434005821e 0x1e63318078821f 0xffa143c6091721 0x7442e0436b8702) (w 0x170413381da87ff 0x80c2f245ff8b7a 0x1b04628833e8bcb 0x167c65f830c8c07)))))) (q (q (q (q (q (w 0x153434b8b708d73 0x170c30b86f30dda 0x1a5e50486b90362 0xffa106c28d0419) (w 0x1b142f2428d8bf2 0x1ae61a884208bcb 0x20dc69983d71019 0x1adc72243d78ea6)) (q (w 0x1d4e3ea8c5c8d8b 0x35e207dc50b01f5 0x122c0fa480d8c62 0x279400089d683eb) (w 0x429d88b68917 0xb54164824a906f 0x211e7788a548593 0x14722bcc71d0af1))) (q (q (w 0x110e28384430206 0x215e10183511811 0x6400a800f07ad 0x2dbc02f885e801f) (w 0x562f283f106a2 0xc343e3877f2035 0x39445f898b074a 0x1d042fc86908033)) (q (w 0xd444ba485f85be 0x22747bc8bcc90f3 0x22747bc877091cf 0x23fc0cd859891ff) (w 0x14e445f8903022e 0x14bc4dc89dd08a2 0x12a442f89ed0ad2 0x12ce39685370966)))) (q (q (q (w 0xa4c7f888790831 0x240c05a811707b6 0x39407b88e10762 0xf5c4f8850b0a3a) (w 0x12d4041807f0c72 0xb7427980cb018e 0x14bc4dc847f0336 0x14e445f85690882)) (q (w 0x27ec76240f78a6e 0x24a408b8bc50c8a 0x1066481829388a2 0x1a8c6a4487993ba) (w 0x12d42e18c5f0b2a 0x1fe443c863d039a 0x114423f866311ce 0x18bc42f459593ba))) (q (q (w 0x12cc25a485f89e2 0x1652259c4410ad2 0x120c2598f7d0952 0x14bc4dc8539117e) (w 0x217c4f685690882 0x10643fc44b38a6e 0x2774228841991ce 0x142c07c851c8b2b)) (q (w 0x32c041807f07ae 0x16540cd82dd01ee 0x129c31c842d0c7a 0x26e442f89ed0966) (w 0x22fc2b484410a5e 0x12ba07bc5370a72 0x22fc6c289751252 0x66c29b89dd0a72))))) (q (q (q (q (w 0x45c1498748895f 0x17fc74780e51206 0x22fc03d852f1372 0xc4017887a8967) (w 0x12bc25980090186 0x26e44ee85390336 0xdc420c85370a5e 0x129c216863d13da)) (q (w 0x3c64228847f0c5e 0x22fc07b8d8512ea 0x14bc4dc89dd0a72 0xbe29b85690882) (w 0x17143d481b100e9 0x198c47383711006 0x151c0514031913a 0x3daa03ac03703b6))) (q (q (w 0x6640bd81711d7e 0x170c74780350146 0x1d63a083f100ea 0x166c3a68d4f0b95) (w 0x23842e184350c8a 0x28413282690d1a 0x1d0425a807505b2 0x227401889ed09e2)) (q (w 0x36144ba84511252 0x277429c88bf01ee 0x15a4220852f1372 0x83a03ac02f0a6e) (w 0x107c084834707b6 0x1d0417185f10cee 0xdc435186b11d1e 0x14dc29c85c50b86)))) (q (q (q (w 0x12ba051c19b1e32 0x2741f880a303b6 0x13cc04b84b50136 0x36144ba802f00ea) (w 0x14bc4dc892901ee 0x14e445f85690882 0x2d6a017c53713ba 0xdc415b837b034e)) (q (w 0x1104241847f13da 0x12e405d407580f6 0x28e0b584750aa6 0x27c43c387ff0756) (w 0x51415987790efa 0x163c24980e50626 0x1ec22889a513ca 0x1ffc05140bb8cc6))) (q (q (w 0x5143bc877d0f0e 0x1e0482140a388a2 0x1d543f884951006 0xeac05180eb01ce) (w 0x142c21989f10082 0x2ec72f851d1abe 0x6c40ed80750cc6 0x27942d2858f0926)) (q (w 0x262c22889a51252 0x14e445f807b005e 0x110429789b913ba 0x28a03ac5370ad2) (w 0x198c07289f10756 0x317c1b88e8f1abe 0x238403a85c50b86 0x12d4047809b013a))))))))) (q (q (q (q (q (q (q (q (w 0x16942c78493012e 0x26e44ee89a513ca 0x262c2b484410a5e 0x14e445f807b005e) (w 0x1d627980b70a6e 0x87c0f6802b12a5 0x20643d18e631782 0x2aac58a807b08a2)) (q (w 0x27625087b2812f 0x240c5ea81250752 0x1f84434866b0c92 0x27b44f882b7012e) (w 0x1d430b862f0c72 0x26944f285a50926 0x22fc03d802f1316 0x14bc4dc89dd0a72))) (q (q (w 0x185c12140758a6e 0x26e44ee84510062 0x2aa018c89d1316 0x6c402087db022e) (w 0x1d9407d831b07ae 0x1ecc17b8499013e 0x2cc15783a511c2 0xddc14082b313e2)) (q (w 0x2794515840d072a 0x2e405f84bd056a 0x13c431784b5011e 0x1d9c434803113da) (w 0x227415a80970fc2 0x1ec6c2897500ea 0x14e445f89a50b4a 0x110429789b913ba)))) (q (q (q (w 0x14dc017898b0ad2 0x357c00c89f08063 0x1aa474781b103a2 0x18bc2fc837b0b8a) (w 0x26e429c848308fe 0x14dc2b484410a5e 0x2de200cc031005e 0x46c15882a506fe)) (q (w 0x4fc0b2840f0812 0x1d6c3ef88e11cc6 0x29c404d89ff0efe 0xc3444e87bf0f8e) (w 0x22fc4d289e51f42 0x381203ac08f08a2 0x23e44e88e71b9e 0x1d407688e10136))) (q (q (w 0x22fc0d881d1074a 0x3e040fa407588a2 0x2a043bd8e63027e 0x11443ee87e113fe) (w 0x25d41a58340813f 0x1ac4351810b023a 0x2f1412286648147 0x1de43bb8a0913fe)) (q (w 0x10241ee80a3027e 0xf5c020809f081e 0x166c22889a501f2 0x286a04fc3ab01ca) (w 0x26c470809f1fc6 0x39401a8fa1113a 0x22fc03a85c31d1e 0x26e44ee84510a72))))) (q (q (q (q (w 0x644f680311316 0xbc2b484410a5e 0x1d7a01ac53713e2 0x133c7be8f791fc6) (w 0x12d46ff803480eb 0x22fc4ee845100ea 0x110429789b90a72 0xd624185370ad2)) (q (w 0x13a203ac09d07dd 0xdd41be83d90fae 0xa9421d897500ea 0x2aac5de84090562) (w 0x220c3f387d51652 0x26944f2888910fa 0x27c44c588e10756 0xf64274897480eb))) (q (q (w 0x262c1ba83df17e6 0x1ff4832409d93e2 0x1e4c26987ef0cd2 0xa9404e8a5b0f66) (w 0x16945de84090562 0x23841d589a513ca 0x220204ec9f11316 0x3ac24a409f8c8e)) (q (w 0x20243f48d1b028a 0x1dec4358e63013e 0x1f843f189ff1556 0x27942d2809d0fba) (w 0x154c4708451134a 0x23841d580750de6 0x308a03ac9f11316 0x20ac4dc409d933a)))) (q (q (q (w 0x1252051c5370a5e 0x1fa468d814520e6 0x21ac731809f1012 0x22143c089ff1556) (w 0x1144444887d1106 0x1fc426990648157 0x1ac68d87551012 0xe5439b40b380e2)) (q (w 0x208405cc6f319b6 0x65c059847509a6 0x26944f2858f11ce 0x65c05c40bb82be) (w 0x90c04f889d1042 0x57c4d289e50b1e 0x2aac73180ba8173 0x2e4432886913fe))) (q (q (w 0x163c03a80a30156 0x22fc4d289e50b4a 0x14bc4dc84510a72 0x18f429b89f11316) (w 0xd430b8639085a 0x27b401889dd0926 0xbc2b485370032 0x804360833e8033)) (q (w 0x2dbc008805a805f 0x1684241847f0bca 0x238c45f40118bde 0x25d2018c9f1074a) (w 0x18e40e980310022 0x17bc1bd83ff0b82 0x14bc2d089b908fe 0x14e400c84830d4e)))))) (q (q (q (q (q (w 0x2f02008c4410a6e 0x1e8c4ba8697175a 0x1f84085811d14e2 0xe9464080db0fbe) (w 0x16841b981f713e2 0xadc45f807b0802 0x12643f688e08063 0xe5470f831d13e2)) (q (w 0x4743ed8b930362 0xc400b89750456 0x1004008807b056e 0x22fc220852f1372) (w 0x1a9c4f685a10a72 0x4629b84830032 0xc6065804f018d 0x66c279872d0b31))) (q (q (w 0x1a9c4f68079113a 0x1d1c008898b0906 0x50c3be886b0ffe 0x6400b8975023a) (w 0x1ec2b4852f1372 0xd629b8539117e 0x280c09d88c51205 0x50c3bc877714e2)) (q (w 0x1ec4dc89e5023a 0x248438a404f917e 0x6c42e1863d1e3a 0xfdc2d08441160a) (w 0x2f6c0a3824a80b7 0x3c7438a86e30cba 0x23840cc83f70b42 0x50c3bc8a7100b6)))) (q (q (q (w 0x13c4ba807b1252 0x26e445f81f713e2 0x14bc29c80350032 0x444c5872d0882) (w 0x26e445f8fe30a6e 0xd629b852f0a72 0x2384285819902fd 0x205407280ed0a3a)) (q (w 0x18f40d8801512ea 0xffc2e08639085a 0x262c01a85ef06f6 0x26e4494847f0022) (w 0x22fc2b484410a5e 0x120c35385370a72 0x76a008c0190b42 0x170c25a8265006e))) (q (q (w 0xd624c8302802b 0x5201bc6f90a39 0x1c2200ac4f10c5e 0x1ee42ae82bd0c3e) (w 0x13e3da876d104e 0xcf202dc2ff07ad 0x33a203ac201025e 0xfdc35c40798742)) (q (w 0x4a409383d68147 0x2e627a80c48157 0x17bc2d081d31711 0x3f40e7831c8177) (w 0x30e0fe8226817f 0x3161188fb50459 0xcf41a1808d045d 0xcf40fd824a811b))))) (q (q (q (q (w 0x32e4bd83fb05fa 0x40ca07bc1d10af5 0x12fc29340fb873a 0xaac50c847c81fb) (w 0x19a2084cedb0c3e 0x17a2093cc35082e 0x6c403441298d82 0x59607c83d6828f)) (q (w 0x21d20b5c91b1075 0x45c50d88d50aee 0x1c04459891b11ee 0x5ae0b58001137e) (w 0x1b12046c08d0459 0x3f74186417184f6 0x5fe7318d1a82f7 0x2f5c31281bd0b55))) (q (q (w 0x83a0d3c3af0c4a 0xb64094884300ba 0x106c16682df1a5e 0x7ec366412987ee) (w 0x8820dec361150a 0x1d3c37d83cb094a 0x4a20fac6db0c66 0x119c3a541f786a2)) (q (w 0xfdc1a88074843f 0x92c0e4823080eb 0x180a029c1fd00a6 0xe42110c65703f6) (w 0x7fc7bd40398072 0xeec06c41ff8be6 0x253c50a86ff095a 0x57206cc6db08ca)))) (q (q (q (w 0x20c0e3415d8f3e 0x24542f041c78012 0x76e01e81da8487 0x17e431882d50d21) (w 0xaae2f5892a8503 0x193c5f48aef0509 0x1974168824a850b 0x1c4c38a841f0dc6)) (q (w 0xaf60cd814c8567 0xc0e4ef8d8512ed 0xc365078c970c55 0xfdc35e8c8b10ad) (w 0xd1e0cc856e8683 0x8a21b8c199193d 0x231409d405380a6 0xdee275800e86ef))) (q (q (w 0x17cc16f8a1f16ba 0x1a321bec64f0b6e 0x521d0c4f10c6e 0x5635485690882) (w 0xe7a1ddcb5d0c02 0x1fc11343db8392 0x1d4464143ef8402 0x1b3a216cd0f0833)) (q (w 0x10ce1a58201025e 0xe361a5838d07b5 0xf3c1c684e90df9 0xe361a580130db6) (w 0x6a1edd00f08f9 0xa244f4401b804e 0x26c057862a804f 0x18aa04dc0310192))))))) (q (q (q (q (q (q (w 0x26e04d84f309da 0x2be15880711a1d 0x2f6a21acd691db5 0x8861fb81f70442) (w 0x33421dcc3510771 0x1ba45e5443b8c8a 0x8da233c54f0aaa 0x160477284751632)) (q (w 0x8de4ff845109c2 0x3fb400785670485 0x90e38e88130af2 0x5560c8857f02a9) (w 0x3ee07d801f08d1 0x89a0c8c6db08d9 0x312a19dc33b1d5a 0xb747c3446d8026))) (q (q (w 0x10841628bf4894b 0x1c0445944a78332 0xe3c278800e895f 0x1ca46dd86a9050a) (w 0x10ec33444b38b6e 0x11742f6800e8877 0x3b3a25ac64f0e56 0x117400744b98cba)) (q (w 0x7d6409871d03ea 0x17cc22ecb5d0969 0x12d616f872b0c9e 0x31fc4f58645054d) (w 0x17c04642a789ba 0x17bc57b80f100aa 0x17e10186bd0b42 0x3712046c4d308f9)))) (q (q (q (w 0x1e1433440f1895a 0x12f636d86170c76 0x83a28ac7930a29 0x1f3c38c8f110522) (w 0x40461f831a8523 0x149e1ab88548203 0x64229cc2f9154d 0x20142eb41918e3e)) (q (w 0x4e43c88e7e8abb 0x377a08ccc9b0232 0x2a841064139856e 0xe74333420d9d96) (w 0x7d432b83ca8acf 0x175a2b4c6bf181a 0xaac007456f87c2 0xaae32787290b6e))) (q (q (w 0x27e22bcc4b714b5 0x20c2ef457b80ee 0x34e463f459580fe 0x57c081855f078e) (w 0xda628f83690a0e 0x3a216c10d0859 0x204c6fe85638ac6 0x14b22ccc6bf1aae)) (q (w 0x1f22d5c53500ba 0x1442e1c1d10bf2 0x117e22f852d00ba 0x3aa22e5c7211a95) (w 0x37c18045df83f6 0xfcc26486b50a5a 0x1c8465c8ab10b46 0x141c35f86db1896))))) (q (q (q (q (w 0x74c01f40df8026 0x4c390815c807f 0x3c44231805a82bb 0x80c35f83c70a5a) (w 0x230473388b480b7 0x41d2180c8b3117a 0x40c6bd43f38d0a 0x28e39580a28993)) (q (w 0x195417e85351bf1 0xbf60098ebd14ba 0xbf47a781fb15e1 0x17cc25942fd8026) (w 0x37c2e544b38026 0x312c2d180d881bf 0x355c2b9872102ba 0x36600985070d7e))) (q (q (w 0xf1e1e38a6707ad 0x11c206ccf1901b1 0x4fa238c7e71652 0x41ac00745359a4e) (w 0x1a4434486a90cb2 0x4c35f8dfc8ae7 0x240a2f2c54d0b97 0x57c373855f0b0a)) (q (w 0x10622f4c9a513ca 0x281c50180e90fba 0xf9408a82ed198e 0x454049806b00e2) (w 0x240c4f689a513ca 0x1d2a20cc533117e 0x112c6768d7b0a96 0x1afc2a68c7f06d2)))) (q (q (q (w 0x27d21b4c01308f2 0x1f9c4378409097a 0x1b9c1b4880315fe 0x4c36d89ed134a) (w 0x1d2c19b8718897b 0x378c737844b0c8a 0x274c2d1859d0c1e 0x277436d86bf0a0e)) (q (w 0xf74437843a866f 0x1b9c1b484bd15fe 0x127c36d89ed134a 0x21ac41a82a686d3) (w 0x1f8c3f2883f1556 0x1372153c7df0fc2 0x11c20b8aff10de 0x1e43f98397054a))) (q (q (w 0x13846418409081a 0x345c0d0404788f2 0xcc1308009016a 0x2324676826d0c7e) (w 0x82432e810315a2 0xf74668805b0cb6 0x171c10182a7008e 0x147c1b489d3066e)) (q (w 0x27942c784010a9a 0x25d436d86bf0a0e 0x124c24d849f0832 0x17944f684e10bd2) (w 0x14c429f80130a66 0x346c1ed86c8808f 0x16e40482f105de 0x1f645b183e107b5)))))) (q (q (q (q (q (w 0x102401287de80f3 0x1e40c68e13030e 0x26944f285851012 0x3a5448180ed0746) (w 0x172c4f688e10a3e 0x153447085570aa2 0x27f2012c531008e 0xbb44818047822a)) (q (w 0x27c416983a512ea 0x28e470840b5804a 0x6860f487d8830f 0x68408682551c25) (w 0x1f843bd85851012 0x3dca0d0c3a51c22 0x1d2c10f82fd096e 0xce433f822683d3))) (q (q (w 0x1ad43898cd1065a 0x15e444542098d7e 0x82436a86e1034e 0xf42ce81e90a56) (w 0x33b44e985a30066 0x240818d7b0886 0x277428389a513ca 0xbf4126856e8013)) (q (w 0xf8400481690e96 0x240c0d083dd07ce 0x153c2aa89a513ca 0x27c42ac82d311c2) (w 0x2605a854d004a 0x25d410181570bc5 0x27940d083dd07ca 0x193c2f986bf134a)))) (q (q (q (w 0x155416980091206 0x2601289f10a9e 0x3b6c1ed8e410cdd 0xf741f383e10b0a) (w 0xe944d289e50342 0xce16989ed09c2 0x240a01ec5ef0b7d 0x153c00487430066)) (q (w 0x163c20089f10aaa 0x1d746cb4009804a 0xf9c1f083db1db6 0x9627081a10b0a) (w 0x11a019c5fb0da5 0x14c400440b585da 0x3a2407481088013 0x5143398edd0096))) (q (q (w 0x1dec4358b251782 0x1f8c5388aab0f46 0x36c64087df0fc2 0x1ec1d282b709c2) (w 0x6841f3856e8213 0x42c175897a834f 0xaa40d98b9514f2 0xf944ba81a7049a)) (q (w 0x26944f283a50342 0x4c200813706e6 0x201c353888a83d3 0x9560d9873a8413) (w 0x147c74a81e91205 0x242aa854f0a62 0x127c5f68a4083d3 0x161415b855f0936))))) (q (q (q (q (w 0x37f44f685910afe 0x26944f280090a9a 0x277436181e913e2 0x3baa136c9030026) (w 0x39446e8ced1006 0x27b42c882b704c6 0x27c42a686bf1bfa 0x4c004807b03d2)) (q (w 0x32044f6426d84da 0x274c3bf8c790fca 0x3d846c381450362 0xa9e07683a300f6) (w 0x277413185cb13d9 0x153413680ed054e 0xb4c0f489f10012 0x76c2de40098a62))) (q (q (w 0x18b46b086a91bc2 0x28aa0edc72f0bee 0x3a0f4ce3d16c2 0x271a136c4ed09e6) (w 0x14c400482a78a5e 0x26c04a83d68013 0x51204dc197098e 0x1024207813f015e)) (q (w 0xb4a057c7df0ef2 0x18b42b942a9826e 0xfd44d142ef9ac2 0x1b7c31d824b06aa) (w 0x1ccc37f87030d5a 0x3f4446542f18026 0x2b4c03d887685fb 0x113c22a8970865b)))) (q (q (q (w 0x36046bd83d6866f 0x17e436e82ee8673 0x3bc40d482df1ac2 0xac21f41a98026) (w 0x312c06c894e8057 0x153451986db0b96 0x1b9c29880091316 0x31d40a140d98026)) (q (w 0x143c6e042ef9a36 0x1ac7bc8f1b032a 0x2c3a5844b0ebe 0xda645f89a512ea) (w 0x1df472f886b0875 0xdce2ec8caf086e 0x2545ed81c70bbd 0x22740ca82dd1b82))) (q (q (w 0xda41a883f706e6 0x274c30c8103117e 0x384c4f680130992 0x27942c2847d1012) (w 0x27b4270801d134a 0x244c588bf1206 0x1564470854f0aaa 0x14c44e380d913e2)) (q (w 0x3bc185401d8a9a 0x29c4015c43f0056 0x86403887790126 0x1de40e18a3c8207) (w 0x3c6c7f8813f075e 0x40c21f809300d6 0x27c44d2811505da 0xf1a081c5a51206)))))))) (q (q (q (q (q (q (w 0x1afc1a8807507ee 0x1e543f58102838f 0x16143db847d0f56 0x138448189a513ca) (w 0x175a081c9c713da 0x2fcc696866904f2 0x29c4504886b09be 0x186427087790efa)) (q (w 0x3c6c2c2847c8433 0x8640a1813f00d6 0x26944f2810313a6 0x4544e389f113da) (w 0x25d42a785551206 0x27c400e88bf038e 0x244c589c701b2 0xfac52d401d8a62))) (q (q (w 0x3c6c7f88a07073a 0x1432081c11508fa 0x356c3cd888b00ae 0x3de40ca81af0182) (w 0x113c3af806500ee 0x176c08184b709a2 0x7dc4ba82ed022a 0x26944f2824d0792)) (q (w 0x277416f872b0d7e 0x15e0098903096a 0x40c78d83af1fe1 0x1d7a081c11508fa) (w 0x176c081844f09a2 0x116a0d7c2ed022a 0x22fc2a7855500ae 0x3644f8855911c2)))) (q (q (q (w 0x244c5801d138e 0xaa00ec0130a62 0x1de43d58a710fd6 0x8745c680930b0a) (w 0xae03d82ed022a 0x1e0423e8f1b0289 0x1d7c40181130b0a 0x15e270807b164e)) (q (w 0x2e3419c821913a5 0xc3c3a5810b025e 0x112c4f689a513ca 0x240c015897500ae) (w 0x27b44d289e509c2 0x153c2aa854d13e2 0xae4f8855911c2 0x6bc20d820d13b9))) (q (q (w 0x26944f2897506de 0x6be45f807b0e56 0x1d2c35687cf1969 0xfdc0b48f1d03f2) (w 0x1cac35f84c9035e 0x116c16c83c91206 0x77c1e841af8026 0x222c05086370886)) (q (w 0x3c7438a86e10caa 0x274c10e897507ee 0x279422d83c9035e 0x4c481872b117e) (w 0x244c5854f0aaa 0x238445f801d0056 0x271c06c89f10ab2 0x25d2004c5310a9a))))) (q (q (q (q (w 0xae44a801d9e32 0xee2004c52f0011 0x69433840a18026 0x36603d82b909ca) (w 0x696009835115c1 0x2ba2004c2a90011 0x223452d41af905e 0x2a044358d690f26)) (q (w 0x1a4c36b86d90c42 0x2b0456e882d1066 0x27942708ae91416 0xc7c06f41df934a) (w 0x6ba00ec15d003a 0x27c41d880ed0f82 0x22fc00488e1003a 0x363c00ec9ed138e))) (q (q (w 0x576225874a81bf 0x2dc65788e70216 0xca413e8154816f 0x346c3c187af07d6) (w 0x282471a81430ace 0x3a43ea87810f1e 0x2ba439f8839105e 0x55608a82ed09c2)) (q (w 0x26944f280091206 0x7445f815f13da 0x6be4e380df13e2 0x1e0455580b71139) (w 0xe5441c8831094a 0xfdc1a881df15d2 0x2de00489ed13ba 0x399c73983050e7d)))) (q (q (q (w 0x7de00489d309c2 0x17bc0e98c130459 0xcf4358810b03ee 0x27b40e383f710ae) (w 0x25d405b820306a2 0x7406f89f1035e 0x312200ec9c7117e 0x6a42fc862d1bde)) (q (w 0x2de2008ef105be 0x1afc73088131951 0x37e00984011de2 0x27c41d88a691215) (w 0xbb447080ed01be 0xa5c05c888a81bf 0x1c5437082690caa 0x5a40418f1d08b6))) (q (q (w 0x1d41fb819d196a 0xb7c39580a30252 0x37c4ba83510d8e 0x12d4009801d117e) (w 0xf746474075803a 0x292041c115140e 0xbec1c88449012a 0x371c21480b70eb2)) (q (w 0x3bc41e680e50aee 0x20a04acdcb0802 0x25448184011de2 0x20e45f801d00ea) (w 0x5a41eb82010685 0x295c13780e30396 0x18d40ba817702de 0x2c8420d83f105f6)))))) (q (q (q (q (w 0x20c4ba86c706a2 0xb7c20083cd1de2 0x20e0098075003a 0x3a04aca971299) (w 0x2d52051c5750aca 0x2de44e8f7909c6 0x2e61ce83af0f5d 0x3de4271818f0179)) (q (w 0x1ee415f80df913a 0xfac3b48d5b0eda 0xe741d7877d07ba 0x3fc409f8a07072a) (w 0x454331840113ca 0x2e4563416f8e56 0x37c1f582bf049e 0x29c450187691ba6))) (q (q (w 0x32bc3bc87770efa 0x37e08a89e5113a 0x5d66ad8db517b5 0x1d2a0bbc0130e56) (w 0x264060817d01ba 0x6540bb89fb0792 0x123458487bb01be 0x39407780e90bb6)) (q (w 0x198c20089a502de 0x12d44ee82ed05be 0x271c45f80131206 0x20c4f88075003a) (w 0x1cac25a82208107 0x25d400983510d8e 0x7600e80750106 0x9d41bf80d30ba9)))) (q (q (q (w 0x59c207873f028a 0xe8c07684090666 0x1c4216890280eb 0x1cfc23881450086) (w 0x2ba441c87e70f02 0x271c4c589ed09c2 0x20e00489e5134a 0x1ac0a1804b1675)) (q (w 0x261c79f8fc68097 0x2c24641890307ce 0x3bc074804b0ea2 0x20e43f387810106) (w 0x271c4c589ed15d2 0x7400489e5134a 0x31242e5404b917e 0x16644f840839026))) (q (q (w 0x30600987790e22 0x34e8038585040d 0x1f9c2388d0f0811 0x4343aa80d31072) (w 0x51402180711206 0x26944f280c1027e 0x23844c580ed0746 0x12c4e388bf003a)) (w 0x87 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,136901613223976),(2,2150187975286545047489691332583443),(3,19949194611137382822494212),(4,14429167669),(5,100065759912069),(6,72845455315073572302602373),(7,14631420108),(8,15369773261),(9,163),(10,75868987542909532200411177),(11,127008962437172),(12,126459206967501),(13,2150183025642303247206571399487509),(14,74961665925832063668625448),(15,33853944789819433645621292),(16,59489890207579233004888679977465348112),(17,84634842762101855451463685),(18,170159960956085299226725642404023006126105),(19,1711506409751666741),(21,139104865755329),(22,515044718533180521813973803150),(23,7010591510958326210600),(24,7674638256168252833927),(25,9445854497301805334568),(26,869295894159401012),(27,8117450199125244149812),(28,5091471663012079719399848640938117),(29,139104932773974),(30,8707903660214080274472),(31,8449315930624192716840),(33,74961665925811722703511592),(34,136904231288856),(35,2398346975799809400857),(37,74962256262186913648517160),(38,262473514794756239832709087236),(39,275381711741017451308491069494785435337664434278727696),(41,4705979597358883394684320961953832),(43,153825244086824919354218111690062036197401),(44,8892375605649576943782),(45,1260136398395951854121500599447498674978103316),(47,8523427204028574392360),(49,1040455772629557383),(51,11363757335096324431892),(52,15385147569556372815908),(54,106115556941876),(55,2213848002167801323525),(57,508960088569274407),(58,29233467447985926032251665867828891703705776398361),(60,1260136398395951854121500599447486578605342740),(62,8560081975006121230376),(63,79723788034088),(64,136902151184436),(65,139104865886423),(66,84121834528808),(67,623994323761687709795039846486),(68,684622468900487209),(69,14161658060),(70,123314603042283878139658306),(71,74958713987345482345054233),(72,15385147562957692182545),(73,360325355262885896),(74,37783433282875301598502932),(75,1042376646607885932362908114969),(77,4868335443788174236634706569470088),(78,74958012988549934130585622),(79,1657386792527913039),(80,74357793356871106141855784),(81,14832746653),(82,108313439240333),(83,855785096551391255),(85,100615582834820),(86,71938096854073946101915783),(87,8437762201606942875076549736079380),(89,446469242895894759199221553935214574714889),(90,2398346975800010727449),(91,9150233632238767120404),(92,14610384314609596538926),(93,127008962027560),(95,6936804518167793008680),(96,695797264371498792279899086868),(97,55617081744406991669878824),(98,574473698252265853157117050920),(101,6789226072425796649000),(106,1072080858845255452864521863187),(108,4169459579159035674641),(109,34154552751081375735660552),(112,571997517049121409962714890392),(113,968374535534575763),(120,1135039063399112893),(121,15237402456538739040278),(122,15089999660526313381934),(123,8449437548705657290792),(124,10000425012),(125,567642165837541605569224058171043128639508),(126,1540278906820091926),(127,10268876852),(128,66497856856305024539598900),(129,170158797557023387813807927260372323737606),(130,61150653938432733937399144193888419856),(131,10000310324),(132,20771479608897131253217370973187416089),(135,5699666615676054014185331002613780),(140,49183464248426962298819205536252354581),(146,1441220604597854239),(147,61147023387113680251499777186010087465),(148,5192905997880423038979155393175714),(149,7932924204995788873780),(152,8449478081654073696308),(153,132505513148480),(154,8437762201606905936544709327659030),(156,11806425149669825126431),(157,68627642574071256218709179482255990809),(163,15385327720139343044668),(164,309517050082099923503146147865),(165,940931148534558573385067536437),(166,77378373727300121684746292),(167,76473413554707506146738228),(168,37780887443024900887068680),(169,554626155029547350045281919001),(170,170159960956085299830819567783668955185177),(171,15973769406),(172,828762946817654836),(173,53171412006145085557781410714598129673),(174,14429634631),(178,81922609938484),(180,1117010917370028164),(181,76473745578080930944966721),(184,136905372401704),(185,467994533489602041545992814728),(186,77380144655278987745140881),(189,18135842811234582790307848),(191,119998505633616957727252489),(192,69217939977452939333476404),(193,75262753561001013900738705),(195,1589839392301105205),(196,37783433354930146722947097),(200,139103321694260),(201,1085491220019650705),(208,170158797699029965600312514395546214195225),(209,1116978477883990077),(210,8892344059559316529192),(211,170158797699029965600312514390597807890457),(213,2535581006945598152869503780069401),(214,1139543211976876084),(221,1603336999258103813),(222,74356059200793091890380840),(224,567611759503734255397161606097245829398557),(225,10773348923201055662084),(226,10773348927599102173188),(228,95118829191208),(230,125905692565544),(231,90718635196456),(232,125905154768936),(234,125905692565556),(235,8707908163811694452869),(236,125905155432500),(237,626472924403035518565576253481),(238,1026915284114505769),(239,74958013011088825471696956),(240,75263528333258758529654836),(244,2398346968101550194705),(247,846777896961876020),(250,76473634974207926909288500),(253,100617059360808),(254,96218475716648),(255,9076883578784056729640),(256,100616522227752),(257,127005875298344),(258,127004801294376),(260,9150670555079096615127),(261,58488567378209362966962027421277470764),(262,8892371100948827127849),(263,1035923583015108649),(264,1035927981531652233),(265,7084382990301290471465),(266,13023694080253842677785),(267,16710893592),(271,1035946125620854918),(273,128104984272936),(274,101716705189928),(275,6789194543930004275240),(276,8560118009300832780328),(277,9150449853405433364521),(278,8560118003803140194344),(279,8560118009300832550952),(280,8560118009300698333224),(282,3732404118460760474107254697328692),(283,37729248601662889456968688040139439198548542373913),(284,117655261069376),(286,202326246514785),(287,2398355982999265452054),(288,1860043276791988246),(289,9335137987017011642525),(290,1540298698364862486),(291,4612077867332788461599),(292,874016801191287238682191536137),(293,102266259734690),(297,1603336999258169389),(298,4611978781543245357064),(299,1657386790648389669),(300,14647975838706609340434),(301,126034501461787381667758092),(302,170158797699022537960076802108947137986568),(305,34155954870277359087591444),(310,123709689569425),(315,10551758312384208519190),(317,136905372803112),(320,9445818459157528158248),(321,76473634915636390661357620),(322,633901169101671124379312455842),(323,54500619731907052206446685507251544082),(324,1711473419906539573),(326,8892362092100639424552),(328,5071211536932823300849123598712873),(329,8377249252576824004917674306166809),(330,12013690932),(331,16040190086),(332,16912449560),(335,14610298719827592028177),(337,1441187619047596049),(339,16644759648),(340,1761433),(341,1085494519159070926),(343,1441220604597739537),(345,5192905994856743417370327590895656),(350,77379554359465330504507444),(353,15385147562958698979373),(354,106114751782952),(355,97318524297256),(356,1085469776657268776),(357,77378373727311666691154065),(358,1085473625686343855),(359,1085469776657268881),(360,106114751766568),(361,1761304),(362,132503030833192),(363,869296994543485073),(366,106114751537192),(367,132504104607784),(368,132503030603816),(370,1112492474402897972),(371,1333091880732491801),(372,8855234388183684874281),(375,119996218070701036592578564),(376,626472924587502959304082161847),(379,12282388532),(380,12550823988),(382,9335043399330140962844),(384,623994323761732723796785725464),(385,76170812957718852141391897),(390,1153053461505999038),(392,103916265185332),(393,103914923008052),(394,846777896962129972),(395,846777896961998900),(396,828760198978109492),(397,846774597487591476),(398,846777896022474804),(400,124825649622825273462874167),(401,11437445232199360462895),(405,13245041498340280549398),(406,31133566403653505049108500),(407,1715962174986035298),(410,136904499298328),(411,2150190460838805019495259122638869),(412,72543998776573635515793542),(413,3874408231249658874001166062125096),(414,855785096552431766),(416,1153048511153365032),(418,64986884071752070709035060),(419,9445818456958303740061),(420,106115288719412),(421,101717106917416),(422,101717107744820),(423,136901614297140),(424,106115288719400),(425,1477236208484007941),(427,103915459944500),(428,136901614297128),(429,103365100068916),(430,106115287646248),(431,106115557187636),(432,106115557072948),(433,1139537709519003701),(434,136902151184424),(435,1121513967912951894),(437,74357387384380797488382004),(438,106115154108468),(439,9150418326556760252457),(440,633893309312767016789217656989),(443,562197983985518682105849910628963032752153),(444,842263300809064500),(445,1085491219885859020),(446,9445818460258180800552),(448,8449478085502699847732),(449,123622995624126565484666905),(450,3210102802479491235860),(451,1153045213624901777),(452,1843224),(453,139100905775156),(454,9445872508398691844136),(455,1044962122311327951),(457,1130506872912248884),(463,846777897297674292),(464,77380144857960215316136109),(470,16644833494),(473,1121496923536261172),(474,1031448572636569773),(475,1153058409375260724),(477,348490853286043079066130556155036841713705),(478,106115154231348),(479,2031769),(480,277330607474187983474303238160),(481,828760199582089268),(482,623979815286658157105034461236),(485,1139514621251829812),(487,77380587359119061139341364),(489,1022418281489924148),(491,9798992004),(493,2292174755704676234238833057022001),(502,83568722632727),(503,55617340003327623834951720),(504,869299743725289634),(505,435607954930828453739312737378324975919110),(509,105015642783906),(511,8560320698773867495464),(513,573053119504604507091904273447778280218646),(515,5192915902910529514959088899162274),(517,2150190453584401461496005454520324),(522,1035890043883544624),(523,4095636594410358423596),(526,990910128676118580),(530,136354543149262),(533,1491011),(535,136904230830166),(536,136901411913752),(537,968374534258720808),(538,59485488392382837678799481556271841326),(546,136903559741526),(548,125358017388676),(553,68916889231285581740482612),(555,13208377720165559361615),(556,463918594066161671),(557,1085485720649695394),(558,633898146676441623363447169200),(559,40878649498142168648437543460080615464),(560,138555176222744),(562,139102986444852),(563,500916415587222887709215670744273933254700),(564,15385147566805177770004),(565,6789203555527171481652),(566,139103590604993),(569,8412152194057900466201),(571,8892402629996791210129),(574,15053020595190753755202),(576,1044961019980455988),(578,20771337592410081520240230993746149422),(579,123709756547255),(580,279803768539670353421751623705),(581,876646),(582,14499438108649850052614),(583,197367706468360),(584,153),(586,12102523333613012975620),(588,10537312308),(590,13577312605486631723077),(592,14942340129099094704159),(594,58337681405931762861875240),(595,633893309312767021186458820648),(597,136902151168150),(599,15033171992),(600,9335083923479846879284),(601,1085494518890553384),(602,1085494518219284520),(604,9076843046387410395271),(605,1657386792527716400),(608,1121500773101920308),(609,9445840978255244026022),(613,15436669071),(618,2398355985746165399560),(621,11437373174605322559519),(627,6287762397439232959580875475959812),(628,1031427681042202664),(636,4169256927622238248980),(638,136905372770488),(639,9187347847901393207456),(648,8892199939422029086772),(649,1126035161940902037),(650,4103505915361062219786774462631271756716163116),(651,9187347846801478811700),(656,9187347846801478688820),(657,37783101313557161721536541),(659,8449410521610939695156),(660,1126030763156365502),(666,2287643984011888607252),(668,9076816018191838306356),(672,2535578530158825217404027535540232),(673,279807093676109723846278717476),(674,75264524610566625814151264),(675,106115154288692),(676,136901412184118),(686,7139717697535322519705594347487263),(688,391842307055493139),(689,139103053660364),(691,1711436584052023349),(692,9335137994715740520500),(696,16644251744),(701,2271793298505211346592743012057097),(710,32039855021073394857164830),(714,1080944184649654312),(715,633901773380099974109601497140),(719,15385147558008749203492),(721,15436906723),(723,128452537753131901211975688),(725,74357424376962983069540487),(726,3210003715043230949396),(727,1121496923536334900),(731,132506655138011),(732,16710942750),(733,153933305790469),(737,72846230033291969760231464),(740,13023964319322235707412),(741,139104395952343),(744,1031425481684066356),(745,255041944812201889348811350041),(748,508944142966112273),(749,463901001544572935),(750,2924887),(752,1153054008040325282),(755,1071984270166769830),(759,128108608659496),(761,132506789404712),(762,139100570230836),(764,132506789388328),(765,136904835899432),(766,1080992019110461481),(770,140754468700333),(771,277331515718263861816842534956),(773,1013430876397641885),(774,1085491220020060320),(775,3984951637365066612804),(776,279807395833728110513388732462),(777,26296534901072136656592904),(778,10367565622014466637846),(781,9150616485490188255284),(782,69823804956922690296709282),(785,1603350193599430733),(787,6789203543979815608381),(788,136902083346496),(800,1135039063399170220),(801,15503982688),(805,1648379043718479918),(806,9334737104521325355032),(808,1062975421308510260),(809,77380587593326032367927348),(815,72544109497576520995094580),(816,562985691509088278),(822,4612235510913610252317),(826,1135012671898640540),(828,9335174030108353036450),(830,136903559790678),(832,75262753538477518205648948),(833,136895707471896),(835,100616321048628),(837,103366442246196),(847,136904768495668),(850,9187586566722411831348),(855,1139534964633034804),(872,1130504672546816052),(882,14362550358),(885,309521886043794948979329105940),(887,1139528916379344948),(890,208915598630972),(896,15033639008),(898,8560320677882342178868),(901,1121502421094473780),(902,1085494519158644788),(906,17181819070),(907,3948067158065498464297),(914,11363649245956354228265),(920,139103322161207),(924,846774596413063205),(925,4611978777144930369544),(927,3579082725447514112020),(930,100613635866654),(931,3481897),(933,14430027926),(936,1823994134176776196),(937,15976033424585263603734),(938,1842008532686258180),(939,75263527864814021894283289),(942,1445717610041311280),(943,360326454774513672),(944,10330568524685056909337),(945,1585447395251560456),(948,3481873),(949,3547409),(951,1769972931565568044),(952,4169279426377646481416),(953,436899746759098376),(954,26296424243129542303260697),(957,3449113),(959,3514649),(960,3547417),(964,4612194980717195272240),(965,3547421),(966,3514655),(969,279808000370424893023302664236),(971,1108009767241474100),(972,70126147029240944149037108),(974,141303955112000),(978,2150175606465101724096830399414301),(980,3547433),(981,14352044320389790793794),(982,14499618272979467206722),(983,1783483730447679532),(984,15033098264),(985,1819512527466643500),(986,1842030525603495980),(987,14942340130748496445506),(990,1396146124343336982),(992,15385147558008749203476),(993,117659958190103),(994,1126035162947657903),(996,4611933745545897779222),(997,18740379562070184911118358),(999,9076694405056833142919),(1002,3547447),(1003,11363757328498918924313),(1005,1771072098453726347272),(1011,3547457),(1012,3252549),(1014,37783101119874337782046742),(1018,479164098140114835557433659434000871399449),(1019,1441187618040832017),(1022,3023177),(1023,3481929),(1024,235852828254300),(1026,193522435891277),(1027,1085494519158989007),(1028,14610298737421724516418),(1029,1153058960272392398),(1030,1085494519158644900),(1031,16644751457),(1032,37781330178397317089099784),(1037,1121528813735911607),(1038,3514711),(1040,262472305979671133941301526556),(1041,74959488633490891595784200),(1042,1441255792191217705),(1050,3514721),(1051,16710942744),(1053,1139547607204642868),(1055,3416421),(1056,132506252337342),(1058,2924897),(1059,9335137994716076277824),(1060,31133566489221897969254408),(1062,34156213174254881468710950),(1063,3481959),(1068,7564011834922329342097),(1070,14430027799),(1072,3210026233041367851037),(1077,3481969),(1078,123155503570968),(1081,2150098843603716459575852614696964),(1082,139104932823202),(1087,138546787393623),(1091,1108018012437708962),(1093,136354073264332),(1094,911232072313303401007386591279),(1096,16710352920),(1101,16710901784),(1105,105565935550637),(1106,386283236050378982394293657624),(1107,560804118181245895443682772224335388262406),(1110,548888),(1111,4612194980714980483113),(1117,76473450493253093336817872),(1123,16107970672),(1127,1265580220942393389),(1128,1441288224562970679),(1134,130868618288730361684992008),(1137,74956610842342799113101337),(1138,626472621580645208182487425049),(1139,12102181084233474818073),(1140,1116972981668618280),(1141,792357796324581027648926720024),(1145,4169401060402500149270),(1157,2213848007114865426452),(1159,4169401036213244305413),(1160,4612194980714644938793),(1161,11437373174605322534943),(1167,16644841496),(1170,85768417239068),(1177,3210093770541023428615),(1188,136901412257846),(1190,1387141674270367764),(1194,16644841558),(1201,1153045213624926365),(1202,9261130317296189997108),(1219,14610298723676822274079),(1226,1022563257273840241868556894227),(1230,136343804436535),(1235,136349240836228),(1237,1153060608666992797),(1242,3579082717203525869585),(1255,26296534932603932728795161),(1260,122113314174702019414540329),(1265,10920927390935567114248),(1273,1441187618913443871),(1275,64680704482127553788846088),(1277,106115691282594),(1279,3383639),(1280,1135032458006888515),(1281,3383607),(1283,2287643992258225815572),(1284,3416445),(1285,563012082338471996),(1286,9335097462319832473764),(1287,140752992198846),(1291,3121521),(1293,31133049881308641494245398),(1294,139104932954332),(1297,1612349146651205702),(1299,3800421122591674408982),(1300,141303955292224),(1301,1441187618913329169),(1302,139104932823228),(1304,940937797626638517488289628182),(1306,2941271),(1307,26296424243129542303227924),(1309,16912449632),(1312,1477224662806372377),(1313,139103322210492),(1314,309521886228302928163606331430),(1315,1400655222267109407),(1318,9445602257235134111805),(1320,193528878473313),(1321,3023207),(1324,37783101291044111051563044),(1325,262470492037476332793191841836),(1332,136343133036567),(1334,194066553970710),(1335,9076843046387410083975),(1336,3416373),(1337,138555176222817),(1341,139104932921528),(1344,3383655),(1346,869298643609600052),(1347,828762948696850582),(1348,16980385980),(1349,10920936392636995239961),(1352,4612077861835095908377),(1354,3121509),(1357,1121498015665127448),(1358,226503757905980),(1362,108205871442498522859716678),(1364,83569393983512),(1365,3449161),(1366,436899746759081992),(1367,235851754471504),(1371,139103724904623),(1376,4612235510914415722556),(1386,3121495),(1387,2810167),(1390,4612172460519632535612),(1391,11437274089915626545177),(1394,1261055726500126740),(1395,153934245339143),(1396,193521630584924),(1397,633898146676441616215547707565),(1398,131955757547617),(1399,9445818464106941382829),(1400,138000387637410),(1401,4612235516959917588540),(1403,8560329707622524969126),(1404,105559626539072),(1405,175933739245628),(1406,131948912320599),(1407,3514697),(1409,34155733387751284634075144),(1411,26296534923593984560586777),(1414,176478126571600),(1415,3579082725450198794288),(1416,1711471770639220828),(1417,1261030437330010129),(1418,12101528030948404568089),(1419,16644833367),(1420,1711436586065436741),(1421,633883637721715641268445642897),(1427,12101573072442370629657),(1428,3547445),(1433,563012082002829357),(1435,4169459609949858037808),(1436,4169450602750603296816),(1437,508960090381402120),(1438,141303955292272),(1440,15089828501747556081668),(1441,1010196854899879905402200621122),(1442,11806479219254303727645),(1444,2951794317512816099336),(1445,4169401048307872243732),(1446,10367462021079417413654),(1447,4169256928720676110353),(1449,436899743067701265),(1450,3579082725447514095624),(1451,2398324448454548594696),(1453,1771072098453726330888),(1456,2629913),(1458,2398355979149095649300),(1459,11437274089914821238809),(1460,37783470270965980770877486),(1462,100061396803607),(1466,14020088508101261893661),(1469,100062068400182),(1470,10920927384338228887577),(1471,1477288985042141192),(1472,99140034721629315506159624),(1474,1126035161940942995),(1475,136901412266038),(1477,4612194980717128065053),(1478,153934379556886),(1482,2398346971950914674710),(1488,7674638256168252850185),(1490,13023964316573926596628),(1496,216195324652494868),(1497,136905304703072),(1498,138555176222816),(1499,2398355982998929981462),(1501,1771072099553237975048),(1502,1441220604597764125),(1503,1008859098927800343),(1506,15237506057473788264470),(1511,117657945956485),(1512,66497856833787026402869393),(1514,279800745413419528413704822792),(1516,1085473625350619188),(1517,869298643609600157),(1518,33249260460539738727956502),(1520,1022615852926659422327654629398),(1521,633893309312739995191453434013),(1522,1477234009930588168),(1523,3984951637364395507720),(1528,120410952876103),(1529,1711436585125765173),(1534,208915598762076),(1538,2535563670948496279326199803977774),(1539,4612122911576070422557),(1540,869295895434641574),(1541,13208332683068834242601),(1543,1080981565830127687),(1546,3800421130838347161622),(1549,1477242804748099601),(1553,37782916652445147639242774),(1558,1612349146651090982),(1561,9076874545743393079471),(1562,13577366650331427348521),(1563,202865264607240),(1564,1612345298225864751),(1568,1612345298226176038),(1572,139104865722574),(1574,15385147566807594008612),(1579,9445840983751526809762),(1580,9298194926832661831741),(1581,136902083084312),(1582,11438134382452713906198),(1583,1130533264211607716),(1587,3800421136333891878920),(1588,855785096552194183),(1591,140754468913342),(1592,1657456062096048176),(1594,14647012062339038109700),(1598,130307430326404),(1599,180326148710470),(1600,1441214007528095785),(1603,1382790498151249048521751127997607798269591556),(1604,1585335795895246877),(1606,1396149973036507155),(1608,106115690315806),(1611,140752992297150),(1616,1261038134314082312),(1617,1589907011594821640),(1618,13208332681418425950249),(1619,262463237633895815541051154436),(1621,1261144238796775432),(1622,235846922059784),(1623,153933305790481),(1624,14942159953224739758086),(1633,126457864577158),(1634,869283249304879120),(1638,14020088501504192159789),(1639,1711436584052023325),(1642,2287643984011888607240),(1645,14020088505352482988085),(1646,196819494387791),(1647,906280311750288467691158683694),(1648,138555176222807),(1649,168797668150216573936684183442075429158916),(1653,132506654875838),(1654,120960709066900),(1656,15385147566807593812028),(1657,4169401060404111065148),(1658,19949194611138482535448580),(1659,108312969494662),(1660,309514328670817699280801996825),(1662,1765472634030112814),(1667,11806479219254303899693),(1669,3800421130838347137049),(1671,2150098845719631791801134525636612),(1672,139104395952316),(1673,4169459609948045951024),(1677,1787965337627672585),(1679,1085494519158980814),(1680,9261373541367982907558),(1682,2941239),(1684,13577312604387119865903),(1685,911234489795985226393683623982),(1686,13577366650332836921392),(1688,1477236209624916038),(1693,1085473625350701218),(1698,1711436585126035547),(1707,16980517069),(1708,136349643186263),(1709,77380144655278989489971345),(1710,9445872507299181199522),(1713,360326454774513681),(1714,1085494516742758562),(1715,1711436585126076507),(1716,1612350795918622799),(1719,9335178527112722612397),(1725,1031445275376517253),(1730,463918594066292761),(1731,30527775260712291088408584),(1735,16980123805),(1739,53171655395067583412431608611286155295),(1740,16980582590),(1741,9445561728687987327138),(1742,137455665160382),(1743,1477242804882317329),(1744,1603340847884836900),(1745,14020966716625669070893),(1747,9224480049372071608498),(1750,1261037034668236822),(1751,16710893635),(1755,140751515803838),(1757,140754267545831),(1762,1135039063399170237),(1763,1153060609606557853),(1764,1139548160517439645),(1765,1139543210634780829),(1771,1153060609338343586),(1774,1080994217999245484),(1775,1441187618577842207),(1779,15680241429891399680048),(1784,17180778559),(1787,9335137994716412084412),(1789,139104396026076),(1790,1139545961829990562),(1797,13208620918393862373446),(1800,1441220604597878837),(1801,14647012049144898576388),(1802,8523251547150365376678),(1805,1085495069048881318),(1808,123158187925568),(1811,9335137998564367016093),(1817,16643702808),(1818,15385147558008279416877),(1819,131957436235919),(1824,17181425775),(1828,1108003719926571031),(1830,124831036072094796651946006),(1832,1585335794821365789),(1833,193520556802065),(1838,15385435793333240111145),(1839,138003474841748),(1841,1540287703248216083),(1842,1540287703248429078),(1843,4612194980717128286268),(1844,262474118076930293647676858374),(1845,2150158270771006118225883240243209),(1846,10330568524684251570196),(1847,1139534964633034930),(1848,2150158270771006118245676664365097),(1849,4612194980717128286244),(1850,32040076400016677881266206),(1851,1540287703248683030),(1855,732948758531360015135107252228),(1860,1657386790648406055),(1862,53171412006152339592386521244270780445),(1863,124809335308436),(1864,1261055726500126728),(1865,16710811672),(1866,704536),(1868,136905304703000),(1870,252559716987521837668862312452),(1873,544759510679549845812714553484),(1874,51177306242105847302383458256748167174),(1875,16980582638),(1878,105016045478050),(1879,7895909108658213396501),(1881,360326454774497288),(1883,7261379967809664439706084396597314),(1884,14610298741270619193410),(1888,9076870067985173766183),(1889,11437373172956055117849),(1890,130856984780990),(1894,10920927384338698674184),(1897,14647106643980540108804),(1898,193528878342224),(1901,309519165997544756919495245870),(1902,202317723459632),(1904,8296352310013454361379438493581316),(1906,1477237308465479748),(1907,5756059726129482072092),(1912,141304224686144),(1920,14905446623357811671084),(1921,1711436585125814331),(1924,74356059178275094828253334),(1927,132506655170758),(1928,855784546461073558),(1931,3210003715043230982169),(1932,16980123831),(1933,15089733919008555704326),(1934,140754267152567),(1938,11806335077677747380245),(1940,13577312604387119996969),(1941,14905446628856175190060),(1942,17614218278324869805389448653153091628),(1944,141300197097568),(1948,55617340012292486455304215),(1950,11806208975238779478053),(1951,14905446628856040955950),(1954,1540278906819895303),(1967,702609372504858647),(1968,2213847999418284015624),(1976,16643792983),(1980,136349105725449),(1982,1117016417277452433),(1983,13614192578987347722262),(1984,1261055728110739476),(1985,1116984526607818884),(1986,9335178533710396661980),(1991,37783101282035265012547652),(1996,13208377720165357772847),(1998,1950106469487812616),(2001,1080925489058750487),(2003,446468079719961639672241948649216935002116),(2004,507587455961990950708201242668),(2005,1112516666678870180),(2011,1396207697397170198),(2012,3456759799952473744267448106246252182475317270),(2018,1481746407194722384),(2022,2398315440155648008200),(2025,15100985398),(2033,136345280520215),(2037,8486511133003174191143),(2038,9335137972723360481437),(2040,2213857015963387609108),(2043,1261055727171215367),(2045,1044962122512392367),(2047,16710893598),(2059,3726481021160122425364),(2069,2150098845719558013830939430526982),(2075,1261144244769464342),(2077,1333156203773370385),(2079,125908712800453),(2080,1261055727171264537),(2084,9335174030108353093794),(2085,12101951378110745485337),(2087,1441187618577834025),(2089,136895707930648),(2093,122113314206249757130063927),(2094,12101573074643205824517),(2098,12102523333613684621382),(2099,139092516323358),(2104,8485894117313296449561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743026 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x164a069c5770b95 0x28243f288390296 0x3763bc877f0f02 0x240c1f2857f0341) (w 0x27c44d289e5100a 0x1f9c46840df81a6 0x27c41d280df1072 0x37e4e3898b01a6)) (q (w 0x1f7c708818d1205 0x3741d287c1027e 0x962086c009134a 0x15fc0d08809031a) (w 0x52e06e88050b0a 0xf9c2bd8d0f0285 0x2824708840f1b46 0x52c41c882f0fce))) (q (q (w 0x43407780e91206 0x90c4f883a501ba 0x262c4d289e50012 0x37c4ba8663138e) (w 0x7402580430026 0x21745c6401d917e 0x2cec41c844b0f02 0x22fc03d800915d2)) (q (w 0x10e4f6801d138e 0x7403d80c10289 0x22fc07689c70086 0xfdc1b7404b91c2) (w 0x1cac1e484231ab6 0x2dc171819508b6 0x744e388bf0012 0x262c009804b0086)))) (q (q (q (w 0x37406989f0816f 0x2694004807b028a 0x744e388bf016e 0x112205bc04b0086) (w 0x389c6768dc70072 0x15dc77883cd108e 0xfac66a40399b96 0x20e42b3855d10e6)) (q (w 0x1de43c08a091c6a 0x3bc1768115171a 0x167a060c07b01d2 0x2a405c87b30366) (w 0x384c3a8829f017a 0x28245c685670226 0x20e441787810ed6 0x3a407784e30b26))) (q (q (w 0x5d444e40a980f6 0x3044ba83f70152 0x240c01c89f10e56 0x3944d289e50012) (w 0xe64e380131316 0x1f9c3a8812513b1 0x52c5c688390226 0x34c4f880dd074a)) (q (w 0x26944f280091206 0x2dc07780e90072 0x744e388bf0096 0x27ea004c52f0086) (w 0x4c125401d8026 0x10e0098af08073 0x2f6a025c0131509 0x4c1fd40a98026))))) (q (q (q (q (w 0x2e600983ca816f 0xf3a05ec01318ad 0x4c58d40c18026 0x37e00982d681a7) (w 0x221a086c01317b1 0x4c23541678026 0x5d6009851082df 0x366a0bbc0131ac9)) (q (w 0x4c6ae417d8026 0x63e0098be2831b 0x3fb20cac01307e1 0x4c82441a18026) (w 0x6be00986788353 0x20ea0e3c0130ca5 0x4c16541cb8026 0x7de009868083a7))) (q (q (w 0x116a0fcc0130701 0x4c69d42078026 0x8760098dfc8433 0x3ab2110c0131bad) (w 0x4c2f042438026 0x9be009861c8497 0x60a13ac013059d 0x4c0a641838026)) (q (w 0x9f60098874829b 0xdaa14fc0130689 0x4c27f42bf8026 0xb3e00984068597) (w 0x4a2095c0130255 0x4c25341298026 0xace00982b285af 0xcea17dc01306e1)))) (q (q (q (w 0x4c16443058026 0x14e00980528593 0xaf2142c0130509 0x4c0de42bd8026) (w 0x32e00980ca837b 0x15a20fac01303e9 0xa5c23b40138026 0x9a41358031018e)) (q (w 0x66c0698421032a 0x22063c74109ee 0xb7411340098552 0x1cac327845c81a7) (w 0x1e2c03a419582ee 0xec433640759652 0xd943938032852f 0xc2e58688ea8553))) (q (q (w 0x1022004c5310011 0x1f9c3e0859f0036 0x2ccc2c98839105e 0x2da466d401b874a) (w 0x212c44483231ad2 0x1f0459486930f9a 0xe941768067012a 0x6e430c86ea80cf)) (q (w 0x8a41088230812b 0x102c3a38b7c8423 0x405c21e82510efa 0xcb47b08b5b028a) (w 0x4f2128c07b0372 0x3f1463f430f9ef2 0x203a191c49f092e 0x2fcc09d432d8012)))))) (q (q (q (q (q (w 0x1fec3fc8b291412 0x126c24b8a411006 0x16c3eb4333893e 0x222a02dc3a501da) (w 0x1274772433b8022 0x21445408aff10ca 0xac58b434589b2 0x244c589b913e2)) (q (w 0x3c6c68d893286d3 0x3ae42d6847d01d2 0xdae08e84e10b02 0xacc38a865d0151) (w 0xdc635e872d0332 0x27b44f289a506d5 0x23821b9c0091372 0x1864488818906e2))) (q (q (w 0x325c62e833b13a6 0xdcc4e3872d141e 0x1af44f68ec307ba 0x26e44ba811d13ba) (w 0x162448141898012 0x27944d2833b9042 0x96612c8eb886e7 0x25343eb80e906e6)) (q (w 0x1f343e98a710efe 0xbb44f289a50312 0x244dc8975023a 0x1dfc04c90368313) (w 0xf243e980e5030a 0xf7400e8ec3146e 0x23841b8819906ff 0x15542ad8333138e)))) (q (q (q (w 0x15344ee89e50312 0x244dc8975023a 0x242c7853c8313 0xe460768ff08703) (w 0x22fc1b481891315 0x4741768fb88313 0x9641c18004872f 0x11f41cb87d30efe)) (q (w 0x4742aa85810b06 0x13a002c3af073a 0x1764334867304f2 0x3b0c3e8886b009f) (w 0xdcc159849b07ba 0x47435e89ed13ca 0x258c26780091372 0x262c4e3872d0332))) (q (q (w 0xccc19d425991c2 0x27944d2800504b2 0x25d44ee88bf1372 0xebc1ce83950012) (w 0xda40c483b10dd2 0x244400889d2800b 0x626396830d0682 0xda44f68381138e)) (q (w 0x30da12cc98b07ee 0x208425d844d09a6 0x107c249807b0536 0x1cb418680a10332) (w 0x1ba44708381138e 0xfdc12c83950762 0x26e44f289a5000a 0x22fc004898b13da))))) (q (q (q (q (w 0x14fc4ee86bd06d2 0x2478b89b8800b 0x26e408e837e84b3 0x6ac4e942798012) (w 0x9e418683710022 0x279412c88e10332 0x6ae4f680091372 0x3c7430584a31cbd)) (q (w 0xace19689c684b3 0x283c47083dd0ee9 0x244dc84250ada 0x262c159872d0356) (w 0x22fc4ba89dd06d2 0xdc41ee8a068357 0x244dc8975023a 0x1ddc538813a8667))) (q (q (w 0x27941998e6d0ef2 0x4ee4ba80091372 0x2643e98f791959 0xc341ee801d1d86) (w 0x4ec07281850952 0x1cb42b681990c16 0x25d408e898b0566 0xe5400489b9117e)) (q (w 0xda41d888e1073a 0xaca04cc1ab13ba 0xfdc4ee89ed0312 0x39404a89d28277) (w 0x3c7412c80110daa 0x1cb418680a10ada 0x4ec1d888e10566 0xfdc4ee86bd13da)))) (q (q (q (w 0x4ee004853c812b 0xda44c580950131 0x30141b54005800a 0x2562c0857d0aaa) (w 0x282404cc81d1461 0xe5c76d87cd0fa6 0x2540ef839d075e 0x26942be85810b06)) (q (w 0x342c0f8811d13ca 0x25600489b908a2 0x66413c8e410645 0x26941c888e11042) (w 0x244dc811d13ca 0x6262a689c70e5a 0x125c63f87fd009d 0xebc37488210936))) (q (q (w 0x16240c483b1073a 0x27944d2853f1206 0x361408e84511316 0x25d404a80091372) (w 0x22fc4f68369000a 0x159c76d86f2809f 0x1c543228bc510fa 0x23842b6819904f2)) (q (w 0x240c2c385890722 0x342c0f8811d134a 0x1cb400489b908a2 0x144ba8095138e) (w 0x262c45f89ed06d2 0xb7427d4189809e 0x2620d5cdb7083e 0x3b0c07987d310fa))))))) (q (q (q (q (q (q (w 0x3b6c24981ab07ba 0x240c2c385890942 0x23843d9819912c6 0xe541d8839d075e) (w 0x271c396804f0312 0x262c4f289a5012a 0x7c46c2811d06d2 0x244dc84511a16)) (q (w 0x25d400289ed117e 0x2562ac81de809f 0x66c13680df1741 0x2f143bb830f027a) (w 0x23840768903022e 0x121c00489b908a2 0x191436087130dc6 0x262c1fb872d0e2a))) (q (q (w 0x1ea476689d28133 0x13ec40182b90032 0x3df46db8475113a 0x6644b1807b099e) (w 0x1c5471b80990142 0x26e422885c7117e 0x1b041fb89ed0012 0x1415984870e5a)) (q (w 0x40a002c04f1316 0x168401e40198b12 0x3acc68d8eb8807b 0x3b450d85570222) (w 0x4fa027c45109c2 0x11f40358f1b021e 0x11442be85810ebe 0x346c78d825c8133)))) (q (q (q (w 0x15f42c08eb908fa 0x27c41d288e28143 0x2447289b881bf 0x1bd456a8e76821f) (w 0x1fec63f41898a06 0x187c246806708d2 0x6242c58e751052 0x11641d28b07023a)) (q (w 0x43c06f406788a2 0x26e40028975117e 0x37e19689c70012 0x271c38f856b0441) (w 0x43e06f86c1065a 0x161c2c4849f00b5 0x2bc53884690f82 0x11a202dc3a501da))) (q (q (w 0xe9405780790c3e 0x1de40e1859e80f3 0x2ccc68d8e9101b6 0x1edc41088090f2a) (w 0x3a4077805b074a 0x2be2c3858900f2 0x168410185ef0bc5 0x6ae03d8bd481b7)) (q (w 0x38404581cd04dd 0x36c57b8ffb0cb6 0x1684008805f0bde 0x222202fc2030d82) (w 0x20243798d1b1f3a 0x1f7c0ad40db9042 0x136421c8cf10126 0x17c4e9861901b6))))) (q (q (q (q (w 0x161c2c4807901d2 0x16c06f832d138e 0x6ac4d289e50802 0x43c4f883a51206) (w 0x26e445f89ed000a 0x26e47f189dd0012 0x90202fc009117e 0x242c06fc7770d3a)) (q (w 0x26e408b83a515ca 0x1d7420740e18012 0x1ebc36c8af282b7 0x56c15882a5130e) (w 0x2ba0e1c75f1a36 0x11441d281c309b2 0x279400489b9022e 0x90607080e9134a))) (q (q (w 0x27944d2861f015d 0x90400489b9022e 0x134c2c380da8483 0x90430c81c309b2) (w 0x114402d80e101d2 0x45c1d289e5134a 0x17c48180091372 0xcb400288bf13da)) (q (w 0x2532002c10f13e2 0x1ddc53880f3149a 0x54202dc1410ef2 0x26e47bc830f01be) (w 0x50202fc0ed0012 0xd4403d815101be 0x3b402f82e3018e 0x22fc00480051372)))) (q (q (q (w 0x37e5e2887c80bf 0xdda087c10b0fb5 0x1ffc5c041519406 0x50c02d877d01ca) (w 0x64c04584cf1ef2 0x18343a0834712c6 0x66422880050ada 0x26e408b87c911c2)) (q (w 0xac4f889030012 0xe044e3898b117e 0x19147058c0880b7 0xfdc78e87150d5a) (w 0x27fc5408e770d32 0x2384076830f0eee 0x25d41a881a5018e 0x45c4ee845100b6))) (q (q (w 0x22fc00489b91206 0xb7c1c089c70e82 0x1d041be80051316 0x262c1c089c7000a) (w 0x5dc1fc818e80b7 0x1f244ee88e119d6 0x45c4ba836f1b0a 0x22fc00489b91206)) (q (w 0xac4f880050e82 0x16c4c58381138e 0x195c1dd87c4818f 0x121c30682fb1116) (w 0x143a083f70d82 0x17c47081990ada 0xac4f880c713ba 0x26e4481811700b6)))))) (q (q (q (q (q (w 0x271c4c588bf0012 0x1ddc589405f8702 0xb8c16c889d0526 0x262c00289dd00be) (w 0x244dc8903022e 0x16c1c089c7117e 0x141fb8cea80b7 0x16e4c580c700b6)) (q (w 0x37202fc1a11a21 0x1ec5c6875f0b22 0x6843988974818f 0x45c50d88e11486) (w 0x16c00288bf1206 0xd8c4ee813b0ad6 0x5de00489b913e2 0x36ec2f982031a41))) (q (q (w 0x277432786bd0e52 0x16b44ba890301c2 0x144dc88e101da 0xe9409d88bf0012) (w 0xc22070c05b02ee 0x1ddc53889ff1cca 0x2dfa0a0c1410ef2 0x18c40e685c5099e)) (q (w 0x15044e985f90502 0x63e33189a508a2 0x193c2db8aeb1c35 0x63c4ee85f30406) (w 0x136c4ba824b05aa 0x1ddc3be8a030ffe 0x22fc39481171d22 0x5dc00489b900b6)))) (q (q (q (w 0xe1a0c7c13b000a 0x1ca40c78f7909ee 0x22fc00280e11206 0x412c62f40e18276) (w 0x6c440689dc831f 0x361c7e68a1b13a6 0x25d4125811700f6 0x1ddc3bc8a7102a2)) (q (w 0x1ca44f280e12082 0x22fc481813b000a 0x5dc00489b900b6 0x54370888a8343) (w 0xf744e988410e26 0x227415a84051d9a 0x684470856d0326 0x1f940a889750d82))) (q (q (w 0x1dfc3948a710e8e 0x41043bc87770efa 0x2794070807b1206 0x22fc00480051372) (w 0x16c0bb83a50276 0x28ac5b08b12800b 0x742088bd0802b 0x6dc2cf87fa80b7)) (q (w 0x3ae43f48ed320ca 0x2e2c00d40e18a4a 0x312200dc55909c2 0x1b6c10e870f0caa) (w 0x15dc02f413b8e3a 0x4ee360813a80bf 0x16002832d0ae1 0x262a0bbc2d10039))))) (q (q (q (q (w 0x19020d0c9f10056 0x69611885bf05a2 0x441b811d12d9 0x9063bb8dac839b) (w 0x20e43f3878100e9 0x96629d800480eb 0x13e027807515d1 0x1d63b0811d0c29)) (q (w 0x97659d86930491 0x3b450383dd1b39 0x9b636d864d039a 0x3a9c32280751141) (w 0x2dec13684510b06 0x260c43088fa84db 0x82137c26d0002 0xaec4ff8a811556))) (q (q (w 0x22ac4168831056e 0x153403a8593166e 0x1384753827d0c8a 0x86136826f08a2) (w 0x22a44b6804f12c1 0x1384136802112de 0x2622010c42b0002 0x281c50d83dd1b3a)) (q (w 0x22f44b980ed023a 0xec000802113b6 0x8600486db000a 0x1b6c136c71b1e39) (w 0x9e62c188fa84df 0x2401d82818002 0x160c83342b3800a 0x32444742b5863e)))) (q (q (q (w 0x2cec14d82bb00ca 0x15340cf84c5166e 0x9f44058645099a 0x1b6c38d85831d4e) (w 0xacc22882b509c2 0x24002803b04de 0x100415a40c98042 0x3e8c50d426f8076)) (q (w 0x276c45e826f1312 0xec00080210192 0x9f2010c009000a 0x1adc5f0882d14a2) (w 0x32622886db0e36 0x236444f88df1ebe 0x14004803b0002 0x902010c2590042))) (q (q (w 0x1c6c35b811d17c2 0x44df84510db6 0x1b6c13680048483 0x9044b4816b12fe) (w 0xec01084af11aa 0x3942010c0050012 0x26ec120c4e10b92 0x244db86e51d5e)) (q (w 0x22dc54889de84b3 0x1d46f88a0684db 0x38203ac0ed023a 0xaa45138add0c3e) (w 0xec42ac8e670602 0x1c9c03a88b91182 0x114427082ed0d6e 0x263203ac00104da)))))))) (q (q (q (q (q (q (q (w 0x386548811d1436 0x22ac2ac830b0035 0x1d407088b91182 0x14ec270800104da) (w 0x8412c842b000a 0x27bc5488e988037 0x1401082590036 0x394412e82968037)) (q (w 0x1d62ac845109c2 0x25cc4b689770862 0x421582590036 0x223200dc021000a) (w 0x21ac6b48edb0f26 0x1b5c36c86211502 0x282c41688330d26 0x15642c9829715ba))) (q (q (w 0x26c44dd84e10762 0x400489b7131e 0x3b412040e1800a 0x90600088b713be) (w 0xaa443f8a0100e9 0x966270831f0d6e 0x3b412c807b1d65 0x1d212cc4e108a2)) (q (w 0x13a03ac98d12f2 0x13e27089a913d2 0x13c2ac8ba51ca1 0x3b412c80750746) (w 0x1732027c4e1063e 0x1e4c540886b1d12 0x20b441985811db6 0x1a4c36c86210c3e)))) (q (q (q (w 0xa5c2be8add0b26 0x22b446083b10ab2 0x13e2708241009e 0x15643b982491ca1) (w 0x140278afc80eb 0x14ec01080e10036 0x2494469401b800a 0x2ca00dc01b0012)) (q (w 0x30b409e8505068a 0x1ddc3fc8bdd148a 0x6246048bc503c6 0x42c35686d50c8a) (w 0xd542558f1d0e2a 0x1144076872707ee 0x2efc50d404f8762 0x27044c9804f12fe))) (q (q (w 0x25a44e28001137e 0x23540108bb51522 0x1400484af135a 0x6dc037401b8036) (w 0x13e29b80048043 0x1b94458401b8036 0x2ce58388c280df 0x260a070c03b1375)) (q (w 0x6de00089df1b1e 0x32a120cd8f19c1 0x42c08e896106b2 0x15dc3028c5b0192) (w 0x28a4120897f131a 0x14070801b036e 0x9e44df41b78012 0x384124c0010483))))) (q (q (q (q (w 0xbf212cc0050012 0x17f4369425d9b0a 0x1a8412e835505e2 0xf342bb87331b8e) (w 0x6c670815f0002 0x140db800901c2 0x363c23041b784b2 0x6de002801b036e)) (q (w 0x263412cc57704f9 0x6de002801b036e 0x6dc4c48d8f13dd 0x9644ef41b78036) (w 0xb1c03e425d8002 0x9be08e80c884db 0x6c12e87c30191 0x9f6004800501c2))) (q (q (w 0x1814064810b0195 0x6c2bb825d0e36 0x9f41ac800901c2 0xe540a940cb800a) (w 0x5ac516896902a7 0x6c0db85770196 0x32e004800501c2 0x240b5c87f01c1)) (q (w 0x32e00280cb176a 0x97600282590035 0x14065827d88c2 0x277c22884888197) (w 0x1400480e10002 0x9760db80cb04ba 0x185c0c6886518e1 0x1c6c50e860517c2)))) (q (q (q (w 0x36144b486bb0db6 0xadc00089bf08a2 0x2ed42bb800901c2 0x6c12e8bbf000a) (w 0x32c002800901c2 0x32e002827d036e 0x32c00d825913dd 0x32e0028537000a)) (q (w 0x15542a785850205 0xbb447a81550bb6 0x26cc4c7801b02be 0x1400089b10196) (w 0x88c20d41558012 0x1ab46198c090152 0x6361fb8f1d0e2a 0x6de35d87270da6))) (q (q (w 0xd9c00d815512ce 0x26b4002800912fa 0xfe405441558012 0x331444782cb0306) (w 0x4742c184511ac6 0x92447784e106ca 0x5542c180050036 0xd940db88ec8153)) (q (w 0x5542c180050036 0x5542c188ef0152 0x161c21c81028153 0x136400c41038b12) (w 0x25a422c81030c1e 0x27044c98587031a 0x114447b86190b3a 0x1adc15486d3137a)))))) (q (q (q (q (q (w 0x2a44bf872706ca 0x32c00d81550492 0x2447a4019800a 0x2a42bf80248153) (w 0x2450589b3131e 0x9600c80cb074a 0x160c054c5b90009 0x2820aac0250207)) (q (w 0x26604c81110236 0x2861448a170479 0x282c05088f10131 0x32c1d2840109c2) (w 0x6401281550b06 0x26608b88fa804b 0xc843a887dd20b5 0x116432380ef01d2))) (q (q (w 0xe9403385ad139e 0x26fc22889c11326 0x45c05740678002 0x244d685a511ee) (w 0x32c00c89931382 0x294c04f40a1804a 0x3a403c409f88ae 0x39d45a080db00f3)) (q (w 0x2a92057c3a508fa 0x42c43e83dd1502 0x1b5c0c486f515e6 0x29640df809f015e) (w 0x2844de859d0c32 0x26b4033896908a2 0x26fc4c989c10012 0x641d280050002)))) (q (q (q (w 0x9400d815f0196 0x45c03c81c280cf 0x11ec26c861f11ee 0x641d2806708f2) (w 0x11444e089930196 0x944df8009135a 0x2bb200cc0050002 0x64012c9c50012)) (q (w 0x15fc19b80d88033 0x74c47a8645112e 0x282c39383f70e2a 0x1d5c4b383670036) (w 0x263c4d980011362 0x19e00480050196 0xba404984370769 0x42c2fe86a90516))) (q (q (w 0x3c7438a81d30836 0x1c9c1fb84ab0da6 0x138403d801b072a 0x1d5c4b386bb06ce) (w 0x1e600280090002 0x2cec2a7805711e9 0x1ec03c8a0b00ce 0x24065898f1366)) (q (w 0x237444486f480af 0xe9415b82630212 0x32c03d805712fa 0x44d889b3131e) (w 0x1fd202bc009000a 0x21bc419823d11e2 0x200c57f87ff0f02 0x40c2288583164e))))) (q (q (q (q (w 0x15e00c80570196 0x74c08587711131 0x11441aa87270956 0x26fc6c2896900f6) (w 0x187c79440678002 0x1bd476e8e7509b2 0x6ac04b888310d2 0x25fc1d282b7115e)) (q (w 0x26fc4e0899300ce 0x2402b89ad0002 0x6400280cb0036 0x155426b87728033) (w 0x6600c80248037 0x14ec004886d00dd 0xa2200cc019000a 0x1f82012c60901be))) (q (q (w 0x14dc00c4057812e 0x1adc1544019800a 0x64004813280cf 0x259c05a88f480f3) (w 0x1e41d2817106b2 0x1400480e10032 0x3ec14e840e8143 0x37453887e50aaa)) (q (w 0x5140d987790efe 0x1ec1d282511022 0x153c0d388f4815f 0x9544c789b30aaa) (w 0x384050807900f6 0x61a05ac009000a 0x2e3447a814b1a1e 0x3a412a80b501ba)))) (q (q (q (w 0x198c03d8021015e 0x26c44d9898f0032 0x1e41d280a10002 0x1114004800501c2) (w 0x84203cc009000a 0xd6436940a18476 0x1cf44c640af8d76 0x47450340b58e5e)) (q (w 0x641b281708197 0x2be403c40d9800a 0x3762bb821c81b7 0x14dc06c80db12fd) (w 0x1d4c41c40d9800a 0x155426b88051582 0x4742c0857d08fa 0x37e1f288fa81b7))) (q (q (w 0x23641ca85771a21 0x277c06f823f139e 0x47400c80050002 0x3ea400740df80f2) (w 0x195412689e90dc2 0x1c5405e8d990e26 0xf7c1f1857d0b02 0x10ac00c80cb07ba)) (q (w 0x1bfa05ec079000a 0x235436d857702a6 0x37c50d80bd176a 0x1406c8079023a) (w 0x236c79f80b2817b 0x176c3a880dd00f2 0x286c22882ed0ba6 0x6406c8079023a))))))) (q (q (q (q (q (q (w 0x2f407780e919c2 0x1e400280df0856 0x2ce00286b701b2 0x36a05ec3a50b59) (w 0x11442ed8f1b004a 0x10ac20082470152 0xe9403c811d05da 0x9600286b701b2)) (q (w 0x3a9462081f10581 0x1efc4278405195e 0x3cc3e887dd0eee 0x114408e8f2b1d86) (w 0xc1a054c2ed0bb6 0x280c53887dd1e7a 0x23dc56f83e50f9a 0x12343a887bb0152))) (q (q (w 0x3bc17686630bb6 0x944df89c101d2 0x1e42158019017a 0x3641d280050002) (w 0x19542b140258166 0x355c35b8ea70442 0x25a45bd80788153 0x9ec057804f004a)) (q (w 0x1439180050032 0x361447640258032 0x36144a4404f8b06 0x2ce29b89be815f) (w 0x23ea05ec1a918dd 0x1de43bb8a7102a2 0x25b403c89d7004a 0xc0c5c680050002)))) (q (q (q (w 0x1adc0e6879d017a 0x6400280011306 0x13c05ec079004a 0x2f2065c02500f2) (w 0x1e400280cb015e 0x5244e540bd804a 0x275c4b680df09fa 0x84c00280010032)) (q (w 0x4dc01280bd0802 0x13e0128079009e 0x1405ec0010165 0x1402780af0197) (w 0x1e2027c02500f2 0x26600280010132 0x15dc4d583d503b5 0x6431680050e5e))) (q (q (w 0x36678c804e815f 0x86206dcdaf0009 0x5ec07688d90792 0x4a44e583950372) (w 0x1e741aa881b0132 0x1aec00c80011306 0x9403d8005009e 0x1eac2818ee08133)) (q (w 0x398c24a87eb0fe2 0x135c26889ff0ffe 0x51475987770efa 0x1ec07682510042) (w 0x206c47c40dd88a2 0x2124053814081bf 0xd5403d801901be 0x942c18c91000a))))) (q (q (q (q (w 0x29e027831f00f2 0x1efa076c1af13a9 0x1604392864b178a 0x123408582eb10b6) (w 0x79c0f6833d067e 0x29c076884903c6 0x23bc1aa881b1922 0x13c35d831f0cc6)) (q (w 0x2642c1845100f6 0x1400c8079004a 0x23bc1aa8128814f 0x405a80a7072a) (w 0x1400c804f0d76 0x23ba053c0790b06 0x42c2a040b581be 0x198c1aa8c91067a))) (q (q (w 0x78c47780df863e 0x13c03d80b51092 0x2642c180050032 0x2660538079004a) (w 0x1fec0948e5d132d 0x2c5439e83551036 0x4213899b12f2 0x1aec01280790032)) (q (w 0x1512053c005009e 0x150205ac6290a6e 0x2ed406f80ed822e 0x13c00c866301b2) (w 0x1ec42481e3000a 0x2d43148079004a 0x640538099017a 0x1e204cc005009e)))) (q (q (q (w 0x29e002800104f2 0x26447e83a301b9 0x1e401280a70b06 0x230c0578904816b) (w 0x17c46b40af804a 0x13c00c80af13aa 0x2824013847c809f 0x1fc424a87fb0036)) (q (w 0x31c01085811682 0x100437383a50afa 0x2d4027401b80f6 0x29c228801b0b06) (w 0x6e03c80250132 0x2ca44f1840b0e49 0x2f9466f40218f52 0x3cfc010880310a6))) (q (q (w 0x3bc3aa875110c6 0x9442b081e703da 0x6e42ce88490e2e 0x1ec00c86630036) (w 0x29c22880250132 0x1e42c188f100f2 0x2a2010c0cb0037 0x6c7ff40278e46)) (q (w 0x9fc2e7404f800a 0x1ffc73b82870d32 0x3a44ff8a81178a 0x1ddc3be85890b0e) (w 0x13c08b90410282 0x198c0138bb5074a 0x1144012807b0132 0x6400d80790042)))))) (q (q (q (q (q (w 0x6600d80db000a 0x210432a8aef016d 0x8672680f28037 0x14004905300dd) (w 0x1400c82170032 0x11540358474800b 0x660fd833e8013 0x3c22012c4f106f5)) (q (w 0x9e363812d05fe 0x13ac507801b0419 0x6e3948d1f0bd6 0x3514027c5551685) (w 0x36ea02fc7b514b6 0x1ca415584eb050a 0x141c58dc880f3 0xe9c1cc87a48133))) (q (q (w 0x14e2053c15b1672 0xa3481f8039000a 0x1684386880703fe 0xc32057c0050d86) (w 0x16e2b6885900b6 0xa541ad86f71b4d 0x17440b240b5800a 0xbdc1a5843301ee)) (q (w 0x4645c640bd800a 0x32e29889f0818f 0x14298801313d9 0x2274032826c81b3) (w 0x4542ec81fd0126 0x10dc2da89030072 0xde404c83391ade 0x25d42bb84990dde)))) (q (q (q (w 0xd6c33180bd0a62 0x2ba206dc00503a2 0x20d43ee813f1e4a 0x2b7c3e98a030efe) (w 0x240c06ec11507ca 0x2f44ba831b05d6 0x1b6c06d88e103a2 0x14c44c580d909c2)) (q (w 0x21ac28a40df800a 0xa942ab85510efa 0x1cfc09f82f30562 0x4541f280dd16ca) (w 0x39448180e989c2 0x169406d88e101be 0x262c05e89750856 0x3644ee86db09c2))) (q (q (w 0x36e29880cb05a6 0x2aac6b4800919c5 0x1f842ab85511502 0x33cc34d80eb0fba) (w 0xf9406e80e913e6 0xe2c470890309c2 0x16944ee80db072a 0x2f44ba89e50856)) (q (w 0x14c44c582d301b2 0x269a004c0050196 0x283405a80390972 0x17bc01e80bb0f2e) (w 0x141c35f80090b42 0x1429881d10196 0x14c415380cb08da 0x1400980ca8013))))) (q (q (q (q (w 0x8ac2d886ae8027 0x141c2fa86ef0132 0x2eea05ac0050db6 0x1ec0f58b031c92) (w 0x153440040bb856e 0x16cc173851d0f4e 0x14b206cc2b70362 0xe545ca810b0522)) (q (w 0x12c405b80d90636 0x2ec4ba82f71cde 0x141c4ee826301ca 0x1436d86bf056e) (w 0x118c42e87da8177 0x1418e81810362 0x12fc0f287a481b3 0x2ec45aa8399074e))) (q (q (w 0x1ec15b84f91696 0x29a45ca40db89c2 0x36c07280d9072a 0x2ec00b89750456) (w 0x27b415b80b511c2 0x279406584910026 0x2403d898b134a 0x14c4153800505a6)) (q (w 0x2423680ca8013 0x229a009c80f0013 0x277422884590042 0x9c44ba8ab7023a) (w 0x2e41c688e113da 0x2a2438f81911bf6 0x279400989c70ad6 0x26e424888bf134a)))) (q (q (q (w 0x144c589f10012 0x3ac0248c868043 0x2c0c59d875f0afa 0x1604270845104c6) (w 0x15c207404980f6 0x1a342f5829b13ba 0x40fc27586591176 0xe5435586dd0b2e)) (q (w 0x1cd46fb8f85038e 0x22fc4d285a50c5a 0x262c00489b90922 0x4c4e3856b0042) (w 0x277202bc00513e2 0x320455b87e1012e 0xadc54483950172 0x4c4e3805713da))) (q (q (w 0x26942d2898b0042 0x244dc8491117e 0x14f2009c00513e2 0x12444f880130056) (w 0x19411640138012 0x240b5402183c6 0x382015c013176a 0x4c29b80090f62)) (q (w 0xc2fd8a7a80af 0x2dea05ac0051b0a 0xac02b80b50396 0x14009800901c2) (w 0xce0018032816b 0x1c6c0e589691b0a 0x15c29b80b50d6e 0x4c00480e10056))))))))) (q (q (q (q (q (q (q (q (w 0x14019402b800a 0x14dc01582408067 0x24009800101c2 0x4e17587388013) (w 0x17bc01e80f10b81 0x140e880090dce 0x19cc15081268057 0x3cc760832880af)) (q (w 0x2e62c18700816b 0x66c24c806d00b5 0x16e002872d057a 0x2c642c485871e59) (w 0x3cc237824507d6 0x4844ff831f0856 0x156c66780568177 0x79478040578c3e))) (q (q (w 0x1ed2065c329064a 0x1edc06583e907d6 0x32e18f842b08fa 0x30d405d844d00ae) (w 0x188469540578242 0x32c42d8233055a 0x15c26c84d30f5a 0xc7c21581210b0e)) (q (w 0xefc45f40579412 0x11f407587548177 0x3e418c40cb81ce 0xd7401a40d9852a) (w 0x91411b4035800a 0x37e53480ba81b7 0x3344d3845f0b55 0x3de4003803f0b86)))) (q (q (q (w 0x4fc2dd806500d6 0x2ec18f842b0286 0xde416480af0a0e 0x140e888e10932) (w 0x16140f88484807f 0x10ac5b389f30afe 0x20e44818805063e 0x1dfc3c08a030fca)) (q (w 0x198401f80e98eee 0x2bc4ee89e501be 0xfe05d80090d7e 0x78c4818a4716cd) (w 0x3be00483ab0176 0x1947bc82e10b85 0xfc0778cab000a 0x7a077c0bb13da))) (q (q (w 0x102440283df07c6 0x28243f288390de6 0x1de43bf8781119e 0xfc2ac83ab01de) (w 0x7e4f680090b4a 0xd7416f80a102cd 0x2bc35f801f1316 0x74418f89ed0bf2)) (q (w 0x2ba200fc005138e 0xea4435883508ce 0x2b7c02387d10fa6 0xfe270831f0856) (w 0x1ac00382f51206 0x10ac0a1813f0b76 0x2ec06f8661063e 0x277400489c7003e))))) (q (q (q (q (w 0x37c33080e9000a 0x2ec4e389e513ba 0x228c64b40478012 0xffc256903f0c82) (w 0x16842f7803d071e 0x140e880090dce 0x15641d581de8143 0x1d0c05089dd008e)) (q (w 0x198c18f86e70802 0x11e4e3801f0012 0xc6411382eb1f6d 0x1947bc80e505ba) (w 0x1e045348143027e 0x238472888390faa 0x11c4c5835d006a 0x244e3801f09c2))) (q (q (w 0x14bc00281d10176 0x11e58b801f9372 0x8a2050c00501b1 0xb7c24082311f06) (w 0x7441ae80a10bf2 0x2d3465740af800a 0x64c481889d07ca 0x2a7206cc11d0ada)) (q (w 0x3640d180df81e6 0x7c0048451023a 0x366023899d0176 0x17e406c807913b9) (w 0x2b5c0bf4079808e 0x16ec09f87af09ce 0x37c3bb83a90286 0x198418f842b01e6)))) (q (q (q (w 0x267406cc451023a 0x7c422c89e50012 0x7c05d84511a16 0x10d437640e993ba) (w 0x1a5434c85031502 0x10ac7c083850eee 0x114408e8661063e 0x58412d40ef8756)) (q (w 0x7141588b750c42 0x3ac65887950f66 0xeac09a8a0901de 0x114468581f101d2) (w 0x10ac2d289dd08b2 0x19844f689e5063e 0x7c08e800900f2 0x379a074c0050176))) (q (q (w 0x1df427282bb0c8a 0x1540a1889d0bce 0x81403e80650b2a 0x19041ad82610cbe) (w 0xac1ff8617095a 0x3a42d085ef007a 0x4740e880090dce 0x1e44f6801f0176)) (q (w 0x1940694055800a 0x1ddc3fc814311ce 0x3b1203cc00506ba 0x3cc5e283dd0c8a) (w 0x114468581e300f2 0x69203cc11d13ba 0x197c25682e514de 0x17bc01e802b07fe)))))) (q (q (q (q (q (w 0x28400486e70b42 0x1e400281d106ba 0x1544c580af13da 0x2ec0e8801f008e) (w 0x2d5c481401f800a 0x7c03d81eb0057 0x1b84294403d8176 0x824787864f041a)) (q (w 0xc7c01e89dd008f 0x4c545403d803e 0x1df45018747064e 0x50c00281eb0eee) (w 0x126403d8903022a 0x4e00288e100da 0x4c4ee85eb0329 0x2ec00f803d1316))) (q (q (w 0x20e476a841c8027 0x50c0498781086e 0x240c01ec005022a 0x271c00989ed09c2) (w 0x7c03d88e10a5e 0x113c67e40138176 0x93c65285cd0ede 0x1d1c1938a8b0d36)) (q (w 0xfac1f48a031502 0x33545dd87770efa 0x279448181151942 0x7c0f580bb00f6) (w 0x1ea43ca8e7e80ab 0x20e422a80291962 0x2ba459d8b55155a 0x16940f5805509c2)))) (q (q (q (w 0x7c03d831f0856 0x4c00485590176 0x328c5744055800a 0x1544ee804713da) (w 0x1ec18f80090ab2 0x26e400980bb003e 0x3564009c9b9054e 0x6a023c0bb026e)) (q (w 0x277402389c70a3e 0x7c05d80131b0a 0xadc30989028037 0x1f2a02ac9ed00f6) (w 0x130c1ee82b903c6 0x182c186889d09f6 0x262c35e872d00b6 0x4400d89ed00aa))) (q (q (w 0x47402389c70ada 0x2ec0098d8513ba 0x15c4814011803e 0x20e46448a0313ca) (w 0x1df43c087ff10d6 0x1ec0a187790eee 0x2400d89ed1b0a 0x47400888e1003e)) (q (w 0x36a008c0bb0026 0x20c450489ff1556 0x15f4644882f105a 0x1cb415e401388a2) (w 0x90c634401b800a 0x8041a58229045a 0x4bc1eb401f800a 0x4c414f80270ba2))))) (q (q (q (q (w 0xbdc46988cd0692 0xb141134027800a 0x7440fc804b18d2 0x11e002820109d2) (w 0x444ba80ff0c35 0xfba02ac005117e 0x27b4047802f0486 0x7c02385f91316)) (q (w 0x26e41ca89a708a2 0x2f427480a10ba2 0x277417b81d10696 0x1540088975002e) (w 0x8c3aa402f800a 0x44c0c5877b0ed2 0x1f8c2c2804f019e 0x26d400a81e90fc2))) (q (q (w 0x3200ac4e31456 0x28c0bc84ef0162 0x3600284991af6 0x38c147816d02e5) (w 0x5a44d380891e22 0x227413a80ad001a 0xe41ca8657002a 0x279400483790636)) (q (w 0x271c0178137134a 0x149c05b80550a5e 0x444ba849905ee 0x39c46cb400d800a) (w 0x1d8c2bf8585024a 0x1d1c57f88350fc6 0x3c440f1821b0f4e 0x340d881d902d2)))) (q (q (q (w 0xbc03d89a513ca 0x2429789c700aa 0x126417b8527016e 0x240c002801112ea) (w 0x2dc3e7874a801b 0x1409786c705ee 0x1dcc5f8888a802b 0xc426784ef09ea)) (q (w 0x4bc00a82db04d2 0x564da889d00f6 0xa74011c8390ab9 0x2e345ca8781119e) (w 0xf6478883750216 0x100417b86e7016e 0x11fc0164031800a 0x14b410f84cb1986))) (q (q (w 0x19ec389402d8d8e 0x75c3288c5f02ae 0xb40b48331088e 0x83c018863105b6) (w 0x27943738675002a 0x1b1c2838017134a 0xeac2ac89b5113a 0x271c017800911c2)) (q (w 0x25d4297800d033e 0x100402a81370022 0xf840114015800a 0x13543c088cf07ce) (w 0x8e2ac83ab028a 0x39417b80150635 0x271c00688e10046 0x1ec00889750a5e))))))) (q (q (q (q (q (q (w 0x27944d28055005e 0x181a00ac0050012 0x1bcc3b1857f0b0a 0x1e9c5048aff106a) (w 0x3c440f1821b0f42 0x76439d80b702d2 0x169400a81b103aa 0xbc03d82f7134a)) (q (w 0x23842ac83ab00aa 0x271c00489ed001a 0x1400889750a5e 0x17440b48158802b) (w 0x240c011801501ca 0x244f6800d11c2 0x1ec17b89a513ca 0x26e429789c7005e))) (q (q (w 0x14008897500aa 0x140898cf4801b 0x153c227804c802b 0x23cc3af80930aaa) (w 0x243c6038903002a 0x3415b826309c2 0x26944f280090b4a 0x5c4ee802f00f6)) (q (w 0x25d44dc852f138e 0x3600280550022 0x4c478485d102d1 0x1b1c006898b0692) (w 0x444ba82f71372 0x567b8800d800a 0x1df45f087ff031d 0x114408b90410eee)))) (q (q (q (w 0x92c0ea86311206 0x15401786c10e52 0x25d400b89dd001a 0x1400a89c70022) (w 0x1264411831a802b 0x32045a2839511c2 0x27b415b80970fc2 0x269400485a5002a)) (q (w 0x2774017807b05ee 0x340088975002e 0x1dda00ac00500aa 0x160c74889c70526) (w 0x262c1a481311206 0xbc03d800d002a 0x25d400b89dd05ee 0x3600280550022))) (q (q (w 0x14c400640119d26 0x340018170802b 0x37142df4017800a 0x1b9c3cc83d30882) (w 0x842011c0050012 0xb633a8c070536 0x1384011849911a6 0x17ec3828017136e)) (q (w 0x2437381d10006 0x14dc4d684010002 0xbe0028015001a 0xbc0f5807b13ed) (w 0x400a89671362 0x8e2017c011001a 0xc60178663002a 0xd7c02582c500a5))))) (q (q (q (q (w 0x12041eb8705008f 0xc2fd80a112fa 0x1400681d10a62 0xe4c17c82ce809b) (w 0x1c2c03681d50a2e 0x3439380810932 0x1ea40634053800a 0x32245aa88390f02)) (q (w 0x1adc02988d30ab2 0x14dc03d89ad09c2 0x26c44be89b703d6 0xc4026801512ce) (w 0x242d28011005e 0x14215800d0002 0x1264016889e802b 0x5c445e802309c2))) (q (q (w 0x400486e7095e 0x17ec0e887050a76 0x3420085370006 0x1f9457d402d800a) (w 0x4fc33a877f0422 0x5c01180e50932 0x400486e7023a 0x1c140168395002a)) (q (w 0xc2fd840103a2 0x1d2017c005001a 0x138446583ff0b36 0x8c4b984990a36) (w 0x25b44b48451002e 0x1c1429b802d005e 0x240e880030bf6 0x3400080150856)))) (q (q (q (w 0x114460a402d800a 0x14ec45b83ed005f 0xb40068001002a 0x90400a802d1b0a) (w 0x5400680010a6e 0x13c07a815a805b 0x152400a40318b22 0xb6006802d009b)) (q (w 0x243c3af8b41009d 0x98c27085810ee6 0x14e15b807b08a2 0x3429d80671155) (w 0xbc090889080ab 0x3400a883700aa 0x1adc3524055805a 0x17dc00b8d851306))) (q (q (w 0x154016800d0002 0x262200bc005002a 0x845a4405b80ce 0x114402d84e11a16) (w 0x5402a811d005a 0x5c382802301ca 0x340e885fb0006 0x3eac019879d000a)) (q (w 0x17ec38280230a36 0xb400681d10006 0x15200bc005002e 0x5e00b80151b0a) (w 0xa02010ca6d1911 0x5e00a800d002e 0x25fa011c2170019 0x120429b83d7008e)))))) (q (q (q (q (q (w 0xc2fd80a10e0a 0xce002800d03a2 0xcc00a8d850045 0x5c059802d002e) (w 0x34026800d0002 0x28400f83d6802b 0xbdc2e881d109d2 0x5e002800d069e)) (q (w 0x3400a834f09f9 0x17ec00b401f800a 0x6c40874017801a 0x3941d9802382b2) (w 0x26c44db82b704c6 0x7c03d80010a62 0x4400b800d069e 0x82016c005002a))) (q (q (w 0x151c15f80270216 0xb429889b712fa 0x5c35d80090022 0x140068015003e) (w 0x3429d8aa90023 0x16bc24c80228043 0x230c011c005069e 0xadc2708583180e)) (q (w 0x24010807b15fa 0x5400f8011002e 0x1c9c0be4021801a 0xbdc45580278262) (w 0x14006853b069e 0x160c64488c2805b 0x86c57e87a7106a 0xcfc1d981e30362)))) (q (q (q (w 0x2be42a381f903c2 0x147c010802d00f6 0x1aec004801f0022 0x341a782f70a76) (w 0x460028015002e 0x860068531088a 0x45c01187ed11a9 0x14dc25788f700f6)) (q (w 0x440048bb3056e 0x3400a8017003e 0x9c4bf40098042 0xd3c00880090a6e) (w 0x14006801505ee 0x3600283568013 0xc62008c0050629 0x1418b4015800a))) (q (q (w 0x7e0028348802f 0xc6a010c00506c1 0x1418e4027800a 0xce0028498805b) (w 0xc42023c00501f1 0x14083404d800a 0x16e002829480ab 0xbe2033c00505ed)) (q (w 0x141894079800a 0x226002838a8103 0x2a6a047c005073d 0x140254093800a) (w 0x25e00283b68097 0xf0a056c0050779 0x141e240af800a 0x2ce00280c08163))))) (q (q (q (q (w 0x107205ec00512c9 0x1422940c1800a 0x33e002810c818f 0x1a069c00508c9) (w 0x142394007800a 0x38e002816e81b7 0x5d2074c0050981 0x140f740ef800a)) (q (w 0x3d6002852081e3 0x1a7a07bc0050b5d 0x1477340f9800a 0x40e00281ac81f7) (w 0x7da083c0050395 0x143454109800a 0x43e002836c821b 0x8d2089c00502b1))) (q (q (w 0x143684119800a 0x48600286ee8237 0x53a092c0050d0d 0x142fa4127800a) (w 0x3fe00280fe8253 0xd3a097c0050699 0x140364131800a 0x4ce002814c80db)) (q (w 0x1e5a09ac0050381 0x140014141800a 0x52600282828007 0x1d120a5c00506b9) (w 0x141c9414d800a 0x54600281ce829f 0xd2a095c0050255 0x140e44153800a)))) (q (q (q (w 0x2fe00280be82ab 0x10ca01bc005006d 0x140de4157800a 0x58600281f482b3) (w 0xe2002c0050201 0x2d5c47b410184e2 0x59e6c289b882cb 0xfca0b4c06d002d)) (q (w 0x26e20b5c7dd0eee 0x5dc211416d8cfa 0x1cb4036819905ae 0x4e45b08ca082df) (w 0x1c4c32e80428273 0x83a021c01d0e2a 0x3c41eb41738cea 0x1541eb40f1821a))) (q (q (w 0x54400a4175808e 0x4b4089417780aa 0x55c0bb83d7008e 0x89a023c06702a6) (w 0x4b60a582d102aa 0xf5c02a81510059 0x55e019816880ab 0x201202ac10d00a9)) (q (w 0x274a086c623108a 0x2bc0ee41698012 0x5ee2c1814c82f3 0x3e020bec2c7045d) (w 0x11643bb81f12056 0x11440798d0b01be 0x14c44c540df823a 0x60601d89b881e7)))))))) (q (q (q (q (q (w 0x23820c1c9e3194d 0xe541d580170066 0x9c13281dc830f 0x61406386b3000a) (w 0x6642b6803300da 0x5e400a40058012 0x5cc07840158012 0x19c00080e9067e)) (q (w 0x23e2074c6bb0262 0x56402a40f18012 0x5e658b8e3282e7 0x31f4237800b02b9) (w 0x1ffc0908099086e 0x2b7c06e87d111c2 0x1b6c4ba81371206 0x2404189ed09c2))) (q (q (w 0x1ad44e3800b85d6 0x171c2d185070a5e 0x1afc4f886db0176 0x2c5a041c0091372) (w 0x27c4041851f0e62 0xf7c204408392ea 0xf8c15140dd8736 0x1dc271803c82bb)) (q (w 0x30e469287bc830b 0x377c1d481850782 0x61606e811513e6 0x13c227848f19b9) (w 0x31d4657404f93ca 0x2ab441c80290f02 0x1ebc0278e5316a6 0x138c157815d0f6a)))) (q (q (q (w 0x240a014c0dd13ca 0x25d44f28083030a 0x13e74a81691372 0x16ec64681f3000d) (w 0x4541f28b67027e 0x1f84501877b1206 0x25d4215804f0fba 0x1eba027c15f1d2a)) (q (w 0x9c68d81550202 0xe541d482eb05ea 0xf43308c23007e 0xcc270811507ca) (w 0xa603b80288203 0x141c0a081011205 0x171c2d1804f0c32 0x25d44f280830856))) (q (q (w 0x3a540b489b90d7e 0xeac67c404f8012 0x94c54a8ccc8203 0x37401483e30782) (w 0x16742158409177a 0xeac04a897513ca 0x23842ac8e9502d2 0x1632014c083009e)) (q (w 0x2a0450486f519ba 0xa41d587dd0fbe 0x43402788e10202 0x3a54041859d0856) (w 0xa9c0b4897513ca 0x186461140299372 0x3dc4014404f93da 0x36204ac8bf0ae2))))) (q (q (w 0x342c0f8845901be 0x10ac06cc3e508a2 0xa404a89e50106 0x2e12014c90312ea) (w 0x62041c3d7017a 0x1b040a9806707fa 0x1b040ba80828033 0x554182808e8107)) (q (w 0xd0c19f8051016e 0x5dc07180830402 0x64360815300ce 0x171c2d180290107) (w 0x82a014c0090802 0x20e43fb80dd055e 0x16143bf87810fca 0x23e08a8caf0afe))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,16711622696),(2,123708011421737),(3,2435096330065307287556),(4,229),(5,626472621212138231347878043673),(6,12684992669),(7,14631420108),(8,103366442500260),(9,20771479608898944900295786089203048470),(10,828760197904236585),(11,103366442500244),(12,12282355752),(13,123708011643025),(14,12953575596),(15,12953526455),(16,12953559213),(17,75262384486433176349253640),(18,132506252427473),(19,103366039732372),(20,136346354589736),(21,9149877824774836789256),(22,103366442385556),(23,463918594066292758),(24,170159960996672403470983547764718963130414),(25,1286293),(26,106113879220264),(27,990899682510405780),(28,12483674284),(29,139104932773974),(30,532361670810162060910223630344),(31,20771479601469490095131851343536578585),(33,1153056760040792236),(34,136904231288856),(35,14429904936),(36,168798831488416402769369581232816583319577),(37,12953559214),(38,12685090965),(39,5030631830707129645698985604079638),(41,20771479608898944900295786091619098649),(42,103366442139688),(43,2556511639072721461943427122119258920105945607678049116189),(44,8892375605649576943782),(45,1466515),(47,517249969098023313576881591726301948264492),(49,1040455772629557383),(51,1499315),(52,15385147569556372815908),(54,12953559197),(55,14362001432),(57,508960088569274407),(58,170158299258831290346124376510185773178905),(60,1532083),(62,8560081975006121230376),(63,79723788034088),(64,12684927125),(65,124257700339752),(66,84121834528808),(67,623994323761687709795039846486),(68,16980091037),(69,14161658060),(70,123314603042283878139658306),(71,2535563673063673692248386601951249),(72,15385147562957692182545),(73,136901613240344),(75,140754200363191),(76,139105000063133),(77,4868335443788174236634706569470088),(78,74958012988549934130585622),(79,4169450606049742217295),(80,12349374611),(81,14832746653),(82,108313439240333),(83,153825576576382884385822334307607022780445),(84,140754468937969),(85,100615582834820),(86,12953510038),(87,101167016550548),(88,76169411045734638318485652),(89,1153060605512843447),(90,68627683438511852894578252223651176470),(91,12819292332),(92,123155570679839),(93,2031640),(95,846777895284154408),(96,120960709066909),(97,55617081744406991669878824),(98,574473698252265853157117050920),(99,8412706204990915739805),(100,76473745078137391908839446),(101,2150158270771006118225883240243206),(103,16174817463),(105,16980345025),(106,1072080858845255452864521863187),(108,2535563674877837189430524961349657),(109,1026874047126118425),(110,1441220604597854263),(111,2150190459931741692879016397348889),(112,136903559970902),(116,76171513979065939705167913),(118,2535578530158825217404027938217992),(119,132504104665248),(120,819230),(121,14429978688),(122,1121502422705258629),(123,136901479923869),(124,16712007873),(125,702644009537290268),(126,1540278906820091926),(127,1253525),(128,37782510824071675792039961),(129,139104395993271),(130,61150653938432733937399144193888419856),(131,16980582583),(132,1121502422369681556),(134,563005485335978061),(135,12953510023),(137,101167351906452),(140,455615737116792050061920739420),(141,138001058660500),(144,139102650925213),(146,12282265753),(147,9335133490564881121428),(148,16980050077),(149,118209782317209),(150,869289846979493928),(151,12416639129),(152,16711622839),(153,1153027619828269201),(154,69288544861295685473286325570623569949),(156,34154552728563378001485832),(157,139104865886391),(160,135255098540219),(163,15385327720139343044668),(164,9335160512162645344404),(165,12953526312),(166,12281937950),(167,138001327259796),(168,11074052136),(169,12416639016),(170,11611185192),(171,106115221569693),(172,1107991623890296872),(173,4169450593402942357552),(176,1139545961830138071),(178,67703387966045600916643848),(179,9150548887508735041561),(180,2031716),(181,68457533957671618096152682156290940934),(182,14362132566),(183,1013416031379759144),(184,136905372401704),(185,9076667380160533676072),(186,1220742),(188,16644833304),(189,100613636235351),(190,70124486727688821234794536),(191,119998505633616957727252489),(192,16980295766),(193,402911936754022088577029833949677082443780),(195,9150413820756297785405),(201,1085491220019650705),(208,136354542354496),(221,1603336999258103813),(254,96218475716648),(257,127005875298344),(259,132505581133996),(266,13023694080253842677785),(274,101716705189928),(278,8560118003803140194344),(280,8560118009300698333224),(284,117655261069376),(286,202326246514785),(290,1540298698364862486),(299,1657386790648389669),(300,16980582557),(311,626472919680101514517213011993),(315,10551758312384208519190),(316,126450683093079),(323,54500619731907052206446685507251544082),(332,16912449560),(353,15385147562958698979373),(358,1085473625686343855),(359,633900867054507997431529406636),(366,106114751537192),(368,132503030603816),(375,119996218070701036592578564),(385,76170812957718852141391897),(386,472950223541218124266982146088),(391,10331293653151451889684),(405,13245041498340280549398),(407,1715962174986035298),(410,136904499298328),(425,1477236208484007941),(446,9445818460258180800552),(452,1843224),(464,77380144857960215316136109),(470,16644833494),(480,277330607474187983474303238160),(491,9798992004),(493,2292174755704676234238833057022001),(513,573053119504604507091904273447778280218646),(522,1035890043883544624),(523,4095636594410358423596),(533,1491011),(535,136904230830166),(548,125358017388676),(556,463918594066161671),(574,15053020595190753755202),(581,876646),(584,153),(594,58337681405931762861875240),(599,15033171992),(601,1085494518890553384),(602,1085494518219284520),(618,2398355985746165399560),(636,4169256927622238248980),(649,1126035161940902037),(657,37783101313557161721536541),(666,2287643984011888607252),(672,2535578530158825217404027535540232),(673,279807093676109723846278717476),(686,7139717697535322519705594347487263),(714,1080944184649654312),(721,15436906723),(723,128452537753131901211975688),(731,132506655138011),(733,153933305790469),(750,2924887),(761,132506789404712),(766,1080992019110461481),(775,3984951637365066612804),(776,279807395833728110513388732462),(777,26296534901072136656592904),(787,6789203543979815608381),(788,136902083346496),(801,15503982688),(816,562985691509088278),(833,136895707471896),(906,17181819070),(920,139103322161207),(927,3579082725447514112020),(931,3481897),(933,14430027926),(936,1823994134176776196),(938,1842008532686258180),(945,1585447395251560456),(957,3449113),(959,3514649),(960,3547417),(964,4612194980717195272240),(966,3514655),(978,2150175606465101724096830399414301),(982,14499618272979467206722),(983,1783483730447679532),(990,1396146124343336982),(1005,1771072098453726347272),(1011,3547457),(1014,37783101119874337782046742),(1023,3481929),(1026,193522435891277),(1028,14610298737421724516418),(1042,1441255792191217705),(1050,3514721),(1055,3416421),(1062,34156213174254881468710950),(1068,7564011834922329342097),(1077,3481969),(1101,16710901784),(1106,386283236050378982394293657624),(1110,548888),(1123,16107970672),(1140,1116972981668618280),(1159,4169401036213244305413),(1161,11437373174605322534943),(1167,16644841496),(1170,85768417239068),(1194,16644841558),(1226,1022563257273840241868556894227),(1230,136343804436535),(1265,10920927390935567114248),(1273,1441187618913443871),(1279,3383639),(1281,3383607),(1284,3416445),(1297,1612349146651205702),(1306,2941271),(1309,16912449632),(1325,262470492037476332793191841836),(1337,138555176222817),(1341,139104932921528),(1344,3383655),(1347,828762948696850582),(1348,16980385980),(1365,3449161),(1367,235851754471504),(1395,153934245339143),(1396,193521630584924),(1404,105559626539072),(1406,131948912320599),(1415,3579082725450198794288),(1416,1711471770639220828),(1433,563012082002829357),(1436,4169450602750603296816),(1437,508960090381402120),(1438,141303955292272),(1440,15089828501747556081668),(1444,2951794317512816099336),(1447,4169256928720676110353),(1451,2398324448454548594696),(1459,11437274089914821238809),(1462,100061396803607),(1466,14020088508101261893661),(1469,100062068400182),(1475,136901412266038),(1478,153934379556886),(1482,2398346971950914674710),(1498,138555176222816),(1499,2398355982998929981462),(1501,1771072099553237975048),(1511,117657945956485),(1520,1022615852926659422327654629398),(1522,1477234009930588168),(1523,3984951637364395507720),(1534,208915598762076),(1540,869295895434641574),(1541,13208332683068834242601),(1543,1080981565830127687),(1549,1477242804748099601),(1553,37782916652445147639242774),(1568,1612345298226176038),(1574,15385147566807594008612),(1580,9298194926832661831741),(1581,136902083084312),(1587,3800421136333891878920),(1600,1441214007528095785),(1604,1585335795895246877),(1616,1261038134314082312),(1656,15385147566807593812028),(1659,108312969494662),(1667,11806479219254303899693),(1669,3800421130838347137049),(1673,4169459609948045951024),(1677,1787965337627672585),(1684,13577312604387119865903),(1686,13577366650332836921392),(1688,1477236209624916038),(1715,1711436585126076507),(1730,463918594066292761),(1735,16980123805),(1742,137455665160382),(1743,1477242804882317329),(1744,1603340847884836900),(1757,140754267545831),(1774,1080994217999245484),(1775,1441187618577842207),(1802,8523251547150365376678),(1805,1085495069048881318),(1808,123158187925568),(1839,138003474841748),(1841,1540287703248216083),(1843,4612194980717128286268),(1844,262474118076930293647676858374),(1845,2150158270771006118225883240243209),(1849,4612194980717128286244),(1851,1540287703248683030),(1862,53171412006152339592386521244270780445),(1863,124809335308436),(1864,1261055726500126728),(1866,704536),(1870,252559716987521837668862312452),(1873,544759510679549845812714553484),(1883,7261379967809664439706084396597314),(1897,14647106643980540108804),(1921,1711436585125814331),(1941,14905446628856175190060),(1944,141300197097568),(1948,55617340012292486455304215),(1954,1540278906819895303),(1976,16643792983),(1980,136349105725449),(1983,13614192578987347722262),(1991,37783101282035265012547652),(1996,13208377720165357772847),(2003,446468079719961639672241948649216935002116),(2025,15100985398),(2033,136345280520215),(2037,8486511133003174191143),(2043,1261055727171215367),(2047,16710893598),(2077,1333156203773370385),(2087,1441187618577834025),(2094,12101573074643205824517),(2104,8485894117313296449561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743026 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1ac13b80d1000d 0xac29a878d00e2 0xf043de82730fa6 0x102406e8ddf0752) (w 0x240c04783e5022a 0xae21589e512ea 0x3a3c23180cd19ed 0x386c03e80070146)) (q (w 0x2b9c03280590bc6 0x4fc65085bb03c6 0x1f84501877b0652 0x2274170802b0fba) (w 0x240c08a83e5011e 0x198c4ba89e50856 0x193c0b089f10be6 0x271c019815f0d7a))) (q (q (w 0xa44ee89b90966 0x404481402b9d2a 0x3a544ba802b11c2 0x1af4327816113e2) (w 0x27744dc84b3138e 0x2c013402b8052 0x2640448ddd02aa 0xcc74a86db0242)) (q (w 0xac4dc852f138e 0x39a410a400b8012 0x377c68382a50aba 0xf6a02cc3e501ba) (w 0x359c69688050b0a 0x282443588351e06 0x1643ef87e30fca 0x1864270803d00d6)))) (q (q (q (w 0x271c00589f11206 0x274c4f2842b0a5e 0x3a544dc802912ea 0x2e004802b13da) (w 0xbba01ec5850f49 0x20e407580e70f02 0x1ebc01e8ae90e7e 0x377c1d38399054a)) (q (w 0xf608a84e113e6 0x2b9c03980e71d39 0x1dec5b3813f0b76 0xf43ee87e11406) (w 0x14bc4e38903022a 0xa44ba89e50856 0xac00588e113da 0x3dc4005c9b91d2a))) (q (q (w 0x155c2c08e8c8057 0xd4c3aa403d8aa2 0x2aac2c0847d0a4a 0x155c2a8803d0fc2) (w 0xf608f812309c2 0x2ccc59c82a50805 0x20c427086191cce 0x247c4e3405995d2)) (q (w 0x3de430940658056 0x240c347829b05c2 0x193c39485b7004a 0xa44ee89750be6) (w 0x19401589c70016 0x23a4112809a80d7 0x14240458027030e 0x216406386b30a16))))) (q (q (q (q (w 0x2d3c1ca889d032e 0x27b408e89d3009e 0x1cc44f8806500d6 0xcc4ba800b0a3e) (w 0x2401589c70ada 0x272027c975133a 0x47402788e10756 0x1cc44f8861900ca)) (q (w 0xac4e3800b0a3e 0x274c03589ed12ea 0xc1405f400b8012 0xae0a980ab010a) (w 0x441eb80510609 0x2f3c0a980670142 0x2dc0aa802b008e 0xae1018a871c2a))) (q (q (w 0x2c033815313ba 0x11429d800b8052 0xa600585370016 0xe41eb81fd02f9) (w 0x1e402d815502a2 0x7f412f8038808b 0xb4062822d0462 0x408c8079008a)) (q (w 0xf6c01840458006 0x50c6988e6a8063 0x15f43bb87f9027e 0x303c08e8be10b02) (w 0x14c44e288df0076 0x2cf429b86db0252 0x25cc4ed89e113de 0x1adc215800113a2)))) (q (q (q (w 0x29cc00540478012 0x2db40648278809f 0x13c298803b0002 0xc0148171008e) (w 0xf8c0b5403b8016 0x114422c80df17c2 0x26fc4e088d5023a 0x1b6c38d89ad12d2)) (q (w 0x2ed4298853704b2 0x10ac00080470076 0xc0b886b70052 0x28d40bf403b8016) (w 0x16042a088091d6e 0x14c44db811d0afa 0x276c4f0859d021a 0x24215800113a2))) (q (q (w 0x13e298800a808f 0xfc1ca82eb002d 0x4541f286611846 0x21c30c803311ea) (w 0x1b9c20089af1362 0x5c401d80470002 0x13c00580030052 0xc402c403f8012)) (q (w 0x8f2018c6190cc2 0x7c401886091efe 0x1674228810d1a16 0x2c00181710856) (w 0xec08e857d0b02 0x407888fb0052 0x2c0018171008e 0xa401d803f0b06)))))) (q (q (q (q (q (w 0x3ffa018c00b170e 0x270429889ad01b2 0xc429b8969137e 0x2c014842b0002) (w 0x100404140298076 0xa400580010b46 0x1464069400b8012 0xb3a014c9f1024e)) (q (w 0xd4356803182aa 0xee0a5815700da 0x4b4030805d0e95 0x154166807f0072) (w 0x12d42d181410296 0x141c35f800b1316 0x8410340398012 0x50401d819d0072))) (q (q (w 0x141c25a86bf0b46 0x3bc39580bb026e 0x24005898b0296 0xe62c789ed075a) (w 0x112405284831d45 0x742a684a50182 0x6c40aa81511ce6 0xcc4f8805b00f2)) (q (w 0x363c0ab806d006a 0x2c4c5814b13a6 0xa44c540358012 0x34a409a40298012) (w 0x20bc41982c310d6 0xfe64485591672 0xd447080290c32 0x198c4e989e509c2)))) (q (q (q (w 0x24005898b0296 0xe405d81370a7a 0x15044dc40298b1e 0x277408a8f790a5e) (w 0x6c0d0837d1206 0x27b44e3814b1e62 0x274c05d898b12ea 0x24014842b0016)) (q (w 0x28245ba8134806b 0xe540d8802c8073 0x1dc2728c66808f 0x32c09e404f913a) (w 0x1e044ff8f4501fa 0x16a440187f90d32 0x14608e80771836 0x3e9c17a85051329))) (q (q (w 0x1ddc3be844d0ffe 0x274c4f2830f1692 0x2408e889d00ee 0x58c0a3803680b3) (w 0x1bca02ec0e50a9a 0x186402e8c4d008e 0x10a023c0e51412 0x1d5402080550042)) (q (w 0x8635e814b08fa 0x10f402c80e70b12 0x18644f2858700a2 0x47402789dd09ca) (w 0x20fc00580bb1316 0x2444e89d30122 0x10e422680208083 0x367c2c380e701d6))))) (q (q (q (q (w 0x1de43fd813d1836 0x13c4ee89030082 0x1dc29789b9023a 0x6840b7889d11c2) (w 0x271c0a5872d0036 0x274c05d898b12ea 0x10ac014803513ca 0xaa010c0090016)) (q (w 0x5ca014c15300ce 0xa42d18083021e 0x2401081530d82 0x60413788aa8043) (w 0x260c4c685310a76 0xc0b889890002 0x82014c00b0042 0x14ec010402b8a62))) (q (q (w 0x39dc2ee8da0806b 0x147401b85010362 0xc00089831302 0xde004800b0042) (w 0x412020c0771675 0x20f44328da104ae 0x165402286cb17c2 0x1ab402d80411126)) (q (w 0x22ac01b854d0232 0x20243dd8ed3006a 0x10dc21c843d0f5a 0x114404f857d1f1e) (w 0x25e4019802b12fa 0x260c2ce86b7130a 0x260430c84e10002 0x26244bf89610052)))) (q (q (q (w 0x2c010800302e2 0x4c45540378012 0x10f44048ed3006a 0x27c2be8f8f0872) (w 0x2334015897d08a2 0x25e40148619006e 0x25844c0859d130a 0x5c44c480011306)) (q (w 0x2c4bf80210006 0x42d180830012 0x8429b80090042 0xe45408f988053) (w 0x1564644882f105a 0x34c28c81488057 0xa401086b70006 0x1e401d40358012))) (q (q (w 0x1c9c35b800302ae 0xc201bc0210052 0x5c016814f00f2 0xa439386b70006) (w 0x367401040178042 0x2bf411c402d8052 0x5c400589c50a62 0x4a018c0210006)) (q (w 0x26bc46b89cb023a 0xcd44b589d5137a 0x14c42158001139a 0x2401b80350042) (w 0xee44d80208073 0x10601a8a730041 0x259c4d9802b11a5 0xdc492402b8b3a))))))) (q (q (q (q (q (q (w 0x20bc5048bfc8087 0x10c2ac8c890026 0x47403a80fa8027 0xac22880130216) (w 0x14c4215800b0b3a 0xec27080370042 0x122c01f88d88017 0x138402086190016)) (q (w 0xe401b80210002 0x2d2402387fa8017 0xb2009c0771b3e 0xa400b8e5f0826) (w 0xbd428280d48057 0x2d240bf8d1b103e 0x4cc47b802b01ca 0x183c21b80131132))) (q (q (w 0x47401b88d50e4e 0x11442ce84911166 0xc0148531135a 0x28ec30c8001137e) (w 0x5fa009c0350042 0x10dc6788be7102e 0x167400b802b072a 0xcac620402b88a2)) (q (w 0x4b400881e305d6 0x106c1ee801d02aa 0x8401487270006 0x12c04080c28023) (w 0x460ba807f0022 0x226416e81330056 0x27c404801309ca 0x44df89c10e4e)))) (q (q (q (w 0xc29889ad023a 0x186401484911166 0x23542ad85530a9a 0xd40108a3b006e) (w 0x39472f8be08027 0x183c5a487f9086e 0x167427280771b3e 0x914588401d88a2)) (q (w 0x146450489ff002e 0x367c00e87fb0ff2 0xa401087270d6e 0x1bc200ec61908a2) (w 0xb436a811b065e 0xc00b83950826 0x442ce80210052 0x7444c82dd0266))) (q (q (w 0x28ec08e86190026 0x25a44df88b3135a 0x14c401a80390016 0x1c9c24880030002) (w 0xc421580210052 0x42406b83d68007 0x2b4087815901ea 0x1adc01480670032)) (q (w 0x8429b80030042 0xc00480da8007 0x545e781128017 0xc09880670066) (w 0x4e82780028023 0x14ec48180b91d29 0x228434188be802f 0x36a00bc0171166))))) (q (q (q (q (w 0x2400180199ee2 0x862c19070803b 0xa6004800301b6 0xa44b5854112d9) (w 0x2db400e80010606 0x24215807b01b6 0x47f540298006 0xae4b489c702ca)) (q (w 0xa6001807b0052 0x278c3b1801314b5 0x1d1c3ff87e51072 0x272c3be877f0f02) (w 0x1604330857d0916 0x1ec08e8d85171a 0x4e004800301b6 0xac38e80a90039))) (q (q (w 0xc00b807b0052 0x15f41438a228053 0x114473188f111f2 0x103462c829d0b06) (w 0x1ddc54089ff09aa 0x1ffc5f2877f0fca 0x1ec06d81450efa 0x2c407280030012)) (q (w 0x4c400880e907ba 0x4dc200801d0002 0xc06d851f00ce 0x41c09d40118012) (w 0x14c407689ac803b 0x23dc5da8001137e 0x444de8993138e 0xc004801d00f6)))) (q (q (q (w 0x82008c0170052 0x3dc45bd80030002 0x361411c401d8016 0x271c32189bf0a62) (w 0x4400b801d12d2 0x33c62d40178006 0x7600b80110176 0x14f4010c0cf01e5)) (q (w 0x2f3c0ba80148053 0x4dc57c80ad021e 0x5600180670262 0xa400a80cf12fd) (w 0x7409b80210472 0x3a52008c011002e 0x2bf406d401595fa 0xc00889c5002a))) (q (q (w 0x561c480118012 0x1c5435483dd0169 0x5e32786bd1b76 0xc0f5807b16ad) (w 0x14bc4b3816d11ea 0x1ddc5018016803b 0x1ec4ee8143002f 0x860018d85023a)) (q (w 0x244c34d81bb0305 0x1df441f8a030e8e 0x2d5c74887790eee 0x8400088fb1396) (w 0x3614245872900f6 0x747e980090006 0x7600880150856 0x1ec4ee8fe30a81)))))) (q (q (q (q (q (w 0x26942c781031476 0x24001853713a6 0x193c39487148043 0x9c81d889c8053) (w 0xcc2b6800d0326 0x5d4013400d8006 0x3c133826b00c6 0x101414d83a10d1a)) (q (w 0x1aa400688e10756 0x14dc03387291b76 0x193c2c781031476 0xf7405b85b7004a) (w 0x1dfc3a387e50052 0x844818e910efa 0x1ec29b852f1372 0xc00e8011002a))) (q (q (w 0x25d40b389dc801b 0x3a42007c0030a6e 0x25d408e8903002e 0x14bc11c800f0002) (w 0x44001872900f6 0x262a007c00d002a 0x340078537019e 0x3600888c70022)) (q (w 0x9a007c611014d 0x1dfc0d887e5104a 0xc15b81430fb6 0x214401e8aae8023) (w 0xc2708c0b005e 0x2aac82e8750802b 0x164c58788311e56 0xadc01e811f0246)))) (q (q (q (w 0x105a00bc00309c2 0xadc6898bb703ca 0xf8c007401d8006 0x5c2c0857d003a) (w 0x138415b8399074e 0x227a007c003002a 0x22d445c88b7002a 0x14ec257806f0126)) (q (w 0x9642fe853114f6 0x198c14c81790002 0xc004842b001a 0xc00c89c6802b) (w 0x36c21740178012 0x236200cc0030012 0x26fc4e58b95001e 0xadc20a8d85023a))) (q (q (w 0x232a007c0090006 0x3c4b4896d0092 0x64181841504b2 0x10ac00a80170002) (w 0x3e001800d056e 0x3fc09780af0255 0x3dc403388bf1372 0x3c14c8107138e)) (q (w 0x2406d89c6802b 0x269400340198006 0x2ba4088890f02c6 0x32047fb8143028a) (w 0x169c3f1877d1066 0xc03d800d056e 0x1e00c8169138e 0x3840bd81071391))))) (q (q (q (q (w 0x3c00a80070a62 0x25d46ef8902801f 0x5a469688710fce 0xc4e384e1056e) (w 0x219a00ac00d001e 0x34b40d8862700d2 0x22fc4e98125025e 0x271c270801500ce)) (q (w 0x24006800f056e 0x3c0c02f40158006 0x6d450486470c92 0x150c4338789109a) (w 0x1864696859d03d6 0x22d445c88a9116e 0xc27088ad056e 0x3dc45240198012))) (q (q (w 0x186427085430362 0x22d445988b70032 0x3c00a80010a76 0x560048003001a) (w 0x14c4b64007800e 0xadc06d84150026 0x4e00480030856 0x25a44df8d85085d)) (q (w 0x4e00180010026 0x3a438385130161 0x1aec09880970046 0x168c2fe801300ce) (w 0x5403d80070002 0x1004331800f0dce 0x24001800d056e 0x240a007c91f000f)))) (q (q (q (w 0x3c03d89750272 0x1a009c003001a 0x134008401592aa 0x2a240a680b3022e) (w 0x1ec03389f10e3e 0x3f8c00840198006 0x232008c0670066 0x56c2a984971682)) (q (w 0x148c3f684f901d6 0x186400888e10756 0x644f289d3134a 0x4c007807b002a) (w 0xc003800d056e 0x14dc003400f8012 0x5c05d4007801e 0x1ffc4358056801f))) (q (q (w 0x1de43bb877d1406 0xc6c2807b1d22 0x27942c789751206 0x26e400288e10342) (w 0x3c003898b0a5e 0x1600180bb001a 0x22740f182b91775 0x7c00d8c091e72)) (q (w 0x26e403d800500ce 0x2ec007898b0a5e 0x160018007001a 0x14003800b0c51) (w 0x17f407c400b9d2a 0x6000800d0cc6 0xc004800b000a 0x12003c0071c42)))))))) (w 0x1400080070a6e 0x30012 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h16 h28 h36 h44 h47 h52 h58 h59 h64 h79 h106 h108 h122 h127 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743026 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3658,(R u1 Z3 1),(R u1 Z3 1)⟩,Z970,Z1606,(R Z2697 u100 100)⟩,⟨⟨Z175,Z3875,Z175,Z175⟩,(R u21 Z1143 21),(R u101 Z1890 101),Z2896⟩,⟨⟨Z502,(R Z3977 u79 79),Z502,Z502⟩,Z1282,Z2064,(R Z3209 u122 122)⟩,⟨⟨Z721,Z4071,Z721,Z721⟩,(R u85 Z1475 85),(R u47 Z2387 47),Z3439⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3742,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1017,Z1657,Z2768⟩,⟨⟨Z293,(R Z3919 u79 79),Z293,Z293⟩,Z1189,Z1931,(R u121 Z2935 121)⟩,⟨⟨Z531,Z4007,Z531,Z531⟩,Z1358,(R u47 Z2181 47),(R u127 Z3294 127)⟩,⟨⟨(R Z828 u79 79),Z4095,(R Z828 u79 79),(R Z828 u79 79)⟩,Z1511,(R u121 Z2516 121),Z3509⟩⟩,⟨⟨⟨Z88,Z3778,Z88,Z88⟩,(R u85 Z1064 85),(R u106 Z1755 106),Z2803⟩,⟨⟨Z400,Z3938,Z400,Z400⟩,Z1205,(R u47 (R u37 Z1972 37) 47),(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4029,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1390,(R u47 (R u37 Z2287 37) 47),Z3310⟩,⟨⟨Z904,Z4135,Z904,Z904⟩,Z1536,(R Z2591 u122 122),Z3564⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3824,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1106 85),Z1810,Z2855⟩,⟨⟨(R u65 Z449 65),(R Z3958 u60 60),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1227,(R u36 Z2028 36),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z689,Z4050,Z689,Z689⟩,Z1435,(R u106 Z2356 106),Z3352⟩,⟨⟨Z934,Z4154,Z934,Z934⟩,Z1556,Z2641,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R u65 Z19 65),(R u65 Z19 65)⟩,Z980,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z191 u100 100),Z3879,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1158 85),(R u101 Z1895 101),Z2907⟩,⟨⟨Z506,Z3984,Z506,Z506⟩,(R (R Z1311 u28 28) u58 58),(R u121 (R u106 Z2096 106) 121),(R u127 Z3242 127)⟩,⟨⟨(R u47 Z740 47),Z4075,(R u47 Z740 47),(R u47 Z740 47)⟩,(R u85 Z1484 85),(R u47 Z2400 47),Z3456⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3752,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1037,(R u37 (R u1 Z1672 1) 37),Z2777⟩,⟨⟨Z308,Z3924,Z308,Z308⟩,Z1193,(R u101 Z1935 101),(R u121 Z2939 121)⟩,⟨⟨Z546,(R Z4012 u60 60),Z546,Z546⟩,(R (R Z1366 u28 28) u59 59),(R u108 Z2204 108),(R u127 Z3298 127)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4099,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1515,(R (R Z2562 u52 52) u58 58),Z3515⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3784,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1073 85),(R Z1761 u100 100),Z2813⟩,⟨⟨Z404,Z3944,Z404,Z404⟩,Z1215,(R u101 Z1996 101),(R u108 Z3086 108)⟩,⟨⟨(R u108 Z598 108),Z4034,(R u108 Z598 108),(R u108 Z598 108)⟩,Z1421,(R u101 Z2322 101),Z3319⟩,⟨⟨Z920,Z4139,Z920,Z920⟩,Z1540,Z2613,Z3570⟩⟩,⟨⟨⟨Z149,Z3828,Z149,Z149⟩,(R u85 Z1110 85),(R u36 Z1819 36),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z462,(R Z3963 u79 79),Z462,Z462⟩,Z1231,Z2035,Z3178⟩,⟨⟨(R Z695 u16 16),Z4056,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1440,(R u106 Z2366 106),Z3395⟩,⟨⟨Z944,Z4158,Z944,Z944⟩,Z1565,Z2646,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,(R u65 Z25 65),(R u65 Z25 65)⟩,Z988,Z1633,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z262,Z3900,Z262,Z262⟩,(R u85 Z1168 85),(R u101 (R Z1904 u69 69) 101),Z2911⟩,⟨⟨Z516,Z3991,Z516,Z516⟩,Z1326,(R u108 (R u106 Z2144 106) 108),(R u127 Z3259 127)⟩,⟨⟨(R Z745 u16 16),Z4084,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u85 Z1493 85),(R u47 Z2437 47),Z3488⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1041,(R u101 (R u65 Z1698 65) 101),Z2792⟩,⟨⟨Z336,Z3930,Z336,Z336⟩,Z1197,(R u101 Z1939 101),(R u121 Z2943 121)⟩,⟨⟨(R Z559 u79 79),Z4019,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1373,(R u108 (R u106 Z2252 106) 108),Z3302⟩,⟨⟨Z883,Z4126,Z883,Z883⟩,Z1519,Z2573,Z3522⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3791,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1078 21),(R u36 Z1773 36),Z2838⟩,⟨⟨(R u1 Z411 1),Z3948,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1219,(R u36 Z2016 36),(R u108 Z3098 108)⟩,⟨⟨Z622,Z4040,Z622,Z622⟩,Z1425,Z2333,Z3325⟩,⟨⟨Z924,Z4144,Z924,Z924⟩,Z1544,(R (R Z2619 u52 52) u59 59),Z3577⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3832,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1129,(R (R u36 Z1840 36) u44 44),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z476,(R Z3967 u79 79),Z476,Z476⟩,(R u57 Z1245 57),Z2051,(R Z3183 u58 58)⟩,⟨⟨Z702,Z4060,Z702,Z702⟩,Z1445,Z2371,Z3417⟩,⟨⟨Z954,(R Z4165 u60 60),Z954,Z954⟩,Z1580,Z2678,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1011 u28 28) u52 52),Z1653,Z2764⟩,⟨⟨Z287,Z3909,Z287,Z287⟩,Z1180,(R u37 Z1908 37),(R u57 Z2926 57)⟩,⟨⟨Z520,Z3999,Z520,Z520⟩,(R Z1338 u122 122),(R u108 (R u106 Z2156 106) 108),(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨Z819,Z4088,Z819,Z819⟩,Z1503,(R Z2485 u111 111),Z3501⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u36 Z1724 36),Z2796⟩,⟨⟨(R Z374 u16 16),Z3934,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1201,(R u47 (R u37 Z1960 37) 47),(R u121 Z3027 121)⟩,⟨⟨Z567,Z4025,Z567,Z567⟩,Z1381,(R u108 (R u106 Z2262 106) 108),Z3306⟩,⟨⟨Z898,(R Z4130 u60 60),Z898,Z898⟩,Z1529,Z2583,Z3545⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3817,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1085 21),Z1785,Z2842⟩,⟨⟨(R u65 Z440 65),Z3954,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1223,(R u36 Z2023 36),(R u57 Z3112 57)⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4045,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,Z1429,Z2345,Z3331⟩,⟨⟨Z929,Z4149,Z929,Z929⟩,Z1550,Z2629,Z3610⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3866,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1133 21),(R u37 Z1873 37),Z2889⟩,⟨⟨(R u106 Z495 106),(R Z3973 u79 79),(R u106 Z495 106),(R u106 Z495 106)⟩,(R u121 Z1268 121),(R Z2058 u100 100),Z3198⟩,⟨⟨Z713,Z4065,Z713,Z713⟩,(R u21 Z1452 21),Z2375,Z3433⟩,⟨Z962,(R u127 Z1588 127),Z2686,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3660,(R u1 Z5 1),(R u1 Z5 1)⟩,Z971,Z1608,(R Z2698 u100 100)⟩,⟨⟨Z179,Z3876,Z179,Z179⟩,(R u21 Z1144 21),(R u101 Z1891 101),Z2897⟩,⟨⟨(R u106 Z503 106),(R (R Z3978 u60 60) u79 79),(R u106 Z503 106),(R u106 Z503 106)⟩,Z1288,(R u57 Z2076 57),(R Z3210 u122 122)⟩,⟨⟨Z722,Z4072,Z722,Z722⟩,(R u85 Z1478 85),(R u47 Z2389 47),Z3445⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3745,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1022,Z1658,Z2770⟩,⟨⟨(R Z294 u69 69),Z3921,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1190,(R u101 Z1932 101),(R u121 Z2936 121)⟩,⟨⟨Z532,Z4008,Z532,Z532⟩,(R (R Z1363 u28 28) u59 59),(R u47 Z2183 47),(R u127 Z3295 127)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4096,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1512,Z2537,Z3510⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3780,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1066 85),(R u106 Z1756 106),Z2804⟩,⟨⟨Z401,(R Z3940 u79 79),Z401,Z401⟩,Z1206,(R u101 Z1985 101),(R u121 Z3039 121)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4030,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1391,(R u47 (R u37 Z2291 37) 47),Z3316⟩,⟨⟨Z906,Z4136,Z906,Z906⟩,Z1537,(R Z2592 u122 122),Z3566⟩⟩,⟨⟨⟨Z139,Z3825,Z139,Z139⟩,(R u85 Z1107 85),Z1811,Z2859⟩,⟨⟨Z455,Z3959,Z455,Z455⟩,Z1228,(R u36 Z2029 36),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z690,Z4051,Z690,Z690⟩,Z1436,(R u106 Z2361 106),Z3380⟩,⟨⟨Z936,Z4155,Z936,Z936⟩,Z1558,Z2642,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3666,(R u65 Z21 65),(R u65 Z21 65)⟩,Z982,(R (R Z1630 u16 16) u64 64),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z192 u100 100),Z3881,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1159 85),(R u101 Z1896 101),Z2908⟩,⟨⟨Z512,Z3986,Z512,Z512⟩,(R (R Z1312 u28 28) u58 58),(R u121 (R u106 Z2100 106) 121),(R u127 Z3246 127)⟩,⟨⟨(R u47 Z742 47),(R Z4076 u60 60),(R u47 Z742 47),(R u47 Z742 47)⟩,(R u85 Z1487 85),(R (R u47 Z2406 47) u63 63),Z3458⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1038,(R u37 (R u1 Z1677 1) 37),Z2778⟩,⟨⟨(R Z326 u5 5),Z3925,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1194,(R u101 Z1936 101),(R u121 Z2940 121)⟩,⟨⟨Z548,Z4014,Z548,Z548⟩,(R Z1367 u59 59),(R u108 Z2205 108),(R u127 Z3299 127)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4100,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1516,(R (R Z2563 u52 52) u58 58),Z3517⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3786,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 (R Z1075 u69 69) 85),Z1765,(R Z2830 u63 63)⟩,⟨⟨Z405,Z3945,Z405,Z405⟩,Z1216,(R u101 Z1997 101),(R u108 Z3095 108)⟩,⟨⟨(R u108 Z610 108),Z4035,(R u108 Z610 108),(R u108 Z610 108)⟩,Z1422,(R Z2325 u111 111),Z3321⟩,⟨⟨Z921,Z4141,Z921,Z921⟩,Z1541,(R (R Z2615 u52 52) u59 59),Z3572⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3829,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1111 85),(R u36 Z1822 36),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z470,(R Z3964 u79 79),Z470,Z470⟩,Z1235,Z2045,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z697 u16 16),Z4057,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1441,(R u106 Z2367 106),Z3399⟩,⟨⟨Z945,Z4159,Z945,Z945⟩,Z1570,Z2674,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3689,(R u65 Z26 65),(R u65 Z26 65)⟩,Z989,Z1635,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z270 u5 5),Z3903,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1169 85),Z1905,(R u57 Z2923 57)⟩,⟨⟨Z517,Z3992,Z517,Z517⟩,Z1331,(R u108 (R u106 Z2147 106) 108),(R u127 (R Z3260 u111 111) 127)⟩,⟨⟨Z814,Z4085,Z814,Z814⟩,Z1496,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3491⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1044 21),(R u101 (R u65 Z1703 65) 101),Z2793⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z3931,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,Z1198,(R u101 Z1941 101),(R u121 Z2944 121)⟩,⟨⟨(R Z560 u79 79),Z4020,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1375,(R u108 (R u106 Z2253 106) 108),Z3303⟩,⟨⟨Z894,Z4127,Z894,Z894⟩,Z1520,Z2577,Z3524⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3792,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1080 21),(R u36 Z1774 36),Z2839⟩,⟨⟨(R u1 Z417 1),Z3951,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1220,(R u36 Z2017 36),(R Z3100 u122 122)⟩,⟨⟨(R Z642 u5 5),Z4041,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1426,Z2339,Z3326⟩,⟨⟨Z925,(R Z4145 u60 60),Z925,Z925⟩,Z1545,(R Z2620 u59 59),Z3578⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3833,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 Z1130 21),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z484 u42 42),(R Z3968 u79 79),(R Z484 u42 42),(R Z484 u42 42)⟩,(R u57 Z1248 57),Z2052,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z705,Z4061,Z705,Z705⟩,Z1446,(R u106 Z2372 106),Z3418⟩,⟨Z956,(R u127 Z1583 127),Z2680,Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3721,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1013 u28 28) u52 52),Z1654,Z2765⟩,⟨⟨Z288,Z3914,Z288,Z288⟩,Z1182,(R u37 Z1910 37),(R u57 Z2927 57)⟩,⟨⟨Z521,Z4000,Z521,Z521⟩,(R Z1339 u122 122),(R u108 (R u106 Z2158 106) 108),(R u127 Z3291 127)⟩,⟨⟨Z823,Z4089,Z823,Z823⟩,Z1504,Z2488,Z3505⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1060 85),(R u36 Z1725 36),Z2797⟩,⟨⟨(R Z375 u16 16),Z3935,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1202,(R u37 Z1961 37),(R u121 Z3029 121)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4026,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1384,(R u108 (R u106 Z2265 106) 108),Z3307⟩,⟨⟨Z899,Z4131,Z899,Z899⟩,Z1530,Z2586,Z3546⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3820,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1102,Z1791,(R u127 Z2849 127)⟩,⟨⟨(R u65 Z441 65),Z3955,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1224,(R u36 Z2024 36),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4046,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1430,Z2349,Z3337⟩,⟨⟨Z930,Z4150,Z930,Z930⟩,Z1551,Z2630,Z3613⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3868,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1140 21),(R u37 Z1875 37),Z2890⟩,⟨⟨(R u106 Z498 106),(R Z3974 u79 79),(R u106 Z498 106),(R u106 Z498 106)⟩,(R u121 Z1271 121),(R Z2060 u100 100),(R Z3205 u122 122)⟩,⟨⟨Z714,Z4066,Z714,Z714⟩,(R u21 Z1456 21),Z2379,Z3434⟩,⟨Z967,(R u127 Z1592 127),Z2688,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3661,(R u1 Z9 1),(R u1 Z9 1)⟩,Z972,(R (R Z1627 u16 16) u28 28),(R Z2699 u100 100)⟩,⟨⟨Z181,Z3877,Z181,Z181⟩,(R u85 Z1156 85),(R u101 Z1892 101),Z2900⟩,⟨⟨(R u106 Z504 106),(R Z3979 u79 79),(R u106 Z504 106),(R u106 Z504 106)⟩,Z1305,(R u57 Z2080 57),(R u127 Z3239 127)⟩,⟨⟨Z723,Z4073,Z723,Z723⟩,(R u85 Z1481 85),(R u47 Z2391 47),Z3447⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3746,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1026,Z1659,Z2771⟩,⟨⟨(R Z296 u69 69),Z3922,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1191,(R u101 Z1933 101),(R u121 Z2937 121)⟩,⟨⟨Z538,Z4010,Z538,Z538⟩,(R (R Z1364 u28 28) u59 59),(R u47 Z2188 47),(R u127 Z3296 127)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4097 u60 60),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1513,Z2541,Z3512⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3782,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1068 85),Z1757,Z2806⟩,⟨⟨Z402,Z3942,Z402,Z402⟩,Z1213,(R u101 Z1987 101),(R u121 Z3040 121)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R Z4031 u60 60),(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1392,(R u101 Z2310 101),Z3317⟩,⟨⟨Z907,Z4137,Z907,Z907⟩,Z1538,(R Z2593 u122 122),Z3568⟩⟩,⟨⟨⟨Z141,Z3826,Z141,Z141⟩,(R u85 Z1108 85),(R Z1813 u100 100),Z2863⟩,⟨⟨Z459,(R Z3961 u79 79),Z459,Z459⟩,Z1229,(R u36 Z2030 36),(R u121 Z3150 121)⟩,⟨⟨(R Z692 u16 16),Z4052,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1438,(R u106 Z2362 106),Z3388⟩,⟨⟨Z941,(R Z4156 u60 60),Z941,Z941⟩,Z1559,Z2644,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R u65 Z22 65),(R u65 Z22 65)⟩,Z983,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z193 u100 100),Z3895,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 Z1166 85),(R u101 Z1898 101),Z2909⟩,⟨⟨Z513,Z3987,Z513,Z513⟩,(R (R Z1314 u28 28) u58 58),(R u121 Z2102 121),(R u127 Z3252 127)⟩,⟨⟨(R u47 Z743 47),Z4077,(R u47 Z743 47),(R u47 Z743 47)⟩,(R u85 Z1488 85),(R (R u47 Z2408 47) u63 63),Z3465⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1039,(R u37 (R u1 Z1678 1) 37),Z2790⟩,⟨⟨Z332,Z3926,Z332,Z332⟩,Z1195,(R u101 Z1937 101),(R u121 Z2941 121)⟩,⟨⟨Z554,Z4017,Z554,Z554⟩,Z1370,(R Z2222 u111 111),(R u127 Z3300 127)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4124,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1517,(R (R Z2565 u52 52) u58 58),Z3519⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3787,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,(R u36 Z1770 36),(R Z2832 u63 63)⟩,⟨⟨Z406,Z3946,Z406,Z406⟩,Z1217,(R u101 Z2000 101),Z3096⟩,⟨⟨Z619,Z4036,Z619,Z619⟩,Z1423,Z2329,Z3322⟩,⟨⟨Z922,Z4142,Z922,Z922⟩,Z1542,(R (R Z2616 u52 52) u59 59),Z3574⟩⟩,⟨⟨⟨Z152,Z3830,Z152,Z152⟩,(R u85 Z1112 85),(R u36 Z1831 36),(R Z2882 u52 52)⟩,⟨⟨Z471,(R Z3965 u79 79),Z471,Z471⟩,(R u57 Z1239 57),Z2046,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z700,Z4058,Z700,Z700⟩,Z1443,(R u106 Z2368 106),Z3401⟩,⟨⟨Z946,(R Z4162 u60 60),Z946,Z946⟩,(R Z1577 u63 63),Z2675,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1001,Z1638,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z284,Z3904,Z284,Z284⟩,(R u85 Z1170 85),(R u37 Z1906 37),(R u57 Z2924 57)⟩,⟨⟨Z518,Z3997,Z518,Z518⟩,(R Z1336 u122 122),(R u106 Z2152 106),(R u127 (R Z3261 u111 111) 127)⟩,⟨⟨Z817,Z4086,Z817,Z817⟩,Z1500,(R u108 Z2478 108),Z3495⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1048 21),(R u101 (R u65 Z1704 65) 101),Z2794⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3932,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1199,Z1957,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z561 u79 79),Z4021,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1378,(R u108 Z2255 108),Z3304⟩,⟨⟨Z896,Z4128,Z896,Z896⟩,Z1521,Z2579,Z3525⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1081 21),(R u36 Z1775 36),(R u127 Z2840 127)⟩,⟨⟨Z429,Z3952,Z429,Z429⟩,Z1221,Z2019,Z3105⟩,⟨⟨(R Z643 u5 5),Z4043,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1427,Z2343,Z3327⟩,⟨⟨Z927,Z4146,Z927,Z927⟩,Z1546,Z2626,Z3579⟩⟩,⟨⟨⟨Z158,Z3854,Z158,Z158⟩,(R u21 Z1131 21),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2886⟩,⟨⟨Z488,(R Z3971 u79 79),Z488,Z488⟩,(R u57 Z1251 57),Z2053,Z3192⟩,⟨⟨Z710,(R Z4062 u60 60),Z710,Z710⟩,Z1447,(R u106 Z2373 106),Z3428⟩,⟨Z957,Z1584,Z2682,Z3649⟩⟩⟩,⟨⟨⟨⟨Z35,Z3722,Z35,Z35⟩,(R (R Z1014 u28 28) u52 52),Z1655,Z2766⟩,⟨⟨Z289,(R Z3915 u60 60),Z289,Z289⟩,Z1187,(R u37 Z1911 37),(R u57 Z2928 57)⟩,⟨⟨Z522,Z4002,Z522,Z522⟩,(R Z1340 u122 122),(R (R u106 Z2168 106) u122 122),(R u127 Z3292 127)⟩,⟨⟨(R Z825 u79 79),Z4090,(R Z825 u79 79),(R Z825 u79 79)⟩,Z1507,(R u57 Z2490 57),Z3506⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3775,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1061 85),(R u36 Z1728 36),Z2798⟩,⟨⟨(R Z378 u16 16),Z3936,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1203,(R u37 Z1962 37),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4027,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1388,(R u108 (R Z2274 u100 100) 108),Z3308⟩,⟨⟨Z901,Z4133,Z901,Z901⟩,Z1532,(R Z2588 u122 122),Z3551⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3821,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1103 85),Z1808,(R u127 Z2850 127)⟩,⟨⟨(R u65 Z443 65),Z3956,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1225,Z2025,(R u121 Z3137 121)⟩,⟨⟨(R (R Z670 u69 69) u79 79),(R Z4047 u60 60),(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1431,(R Z2351 u42 42),Z3339⟩,⟨⟨Z932,(R Z4151 u60 60),Z932,Z932⟩,Z1553,Z2636,Z3614⟩⟩,⟨⟨⟨Z162,Z3873,Z162,Z162⟩,(R u21 Z1141 21),(R u37 (R Z1888 u5 5) 37),Z2892⟩,⟨⟨Z499,(R Z3975 u79 79),Z499,Z499⟩,(R u121 Z1274 121),(R Z2062 u100 100),(R Z3206 u122 122)⟩,⟨⟨Z718,Z4069,Z718,Z718⟩,(R u21 Z1458 21),(R u47 Z2383 47),Z3436⟩,⟨Z968,(R u127 Z1597 127),Z2691,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3663,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z979,(R (R Z1628 u28 28) u64 64),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z189 u100 100),Z3878,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1157 85),(R u101 Z1894 101),Z2906⟩,⟨⟨(R u106 Z505 106),Z3982,(R u106 Z505 106),(R u106 Z505 106)⟩,(R (R Z1310 u28 28) u58 58),(R u121 (R u106 Z2093 106) 121),(R u127 Z3241 127)⟩,⟨⟨(R u47 Z737 47),Z4074,(R u47 Z737 47),(R u47 Z737 47)⟩,(R u85 Z1482 85),(R u47 Z2395 47),Z3452⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3749,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1036,(R u37 (R u1 Z1666 1) 37),Z2776⟩,⟨⟨(R Z298 u69 69),Z3923,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1192,(R u101 Z1934 101),(R u121 Z2938 121)⟩,⟨⟨Z541,(R Z4011 u60 60),Z541,Z541⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2194 u44 44) u59 59),(R u127 Z3297 127)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4098 u60 60),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1514,Z2560,Z3514⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3783,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1069 85),(R u106 Z1758 106),Z2812⟩,⟨⟨Z403,Z3943,Z403,Z403⟩,Z1214,(R u101 Z1988 101),(R u121 Z3041 121)⟩,⟨⟨(R u108 Z595 108),Z4032,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1393,(R u101 Z2311 101),Z3318⟩,⟨⟨Z908,(R Z4138 u60 60),Z908,Z908⟩,Z1539,Z2594,Z3569⟩⟩,⟨⟨⟨Z146,Z3827,Z146,Z146⟩,(R u85 Z1109 85),(R Z1814 u100 100),Z2875⟩,⟨⟨Z460,(R Z3962 u79 79),Z460,Z460⟩,Z1230,Z2031,Z3158⟩,⟨⟨(R Z694 u16 16),Z4055,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1439,Z2365,Z3394⟩,⟨⟨Z943,(R Z4157 u60 60),Z943,Z943⟩,Z1561,Z2645,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R u65 Z23 65),(R u65 Z23 65)⟩,Z985,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z247,(R Z3897 u79 79),Z247,Z247⟩,(R u85 Z1167 85),(R u101 Z1901 101),Z2910⟩,⟨⟨Z515,Z3988,Z515,Z515⟩,Z1325,(R u121 Z2106 121),(R u127 (R Z3258 u111 111) 127)⟩,⟨⟨(R u47 Z744 47),Z4083,(R u47 Z744 47),(R u47 Z744 47)⟩,(R u85 Z1490 85),Z2435,Z3467⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1040,(R u101 (R u65 Z1692 65) 101),Z2791⟩,⟨⟨Z333,Z3927,Z333,Z333⟩,Z1196,(R u101 Z1938 101),(R u121 Z2942 121)⟩,⟨⟨Z558,Z4018,Z558,Z558⟩,Z1372,(R u108 (R u106 Z2250 106) 108),Z3301⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4125,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1518,(R (R Z2567 u52 52) u58 58),Z3521⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3789,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1077 21),(R u36 Z1771 36),(R u127 Z2837 127)⟩,⟨⟨(R u1 Z408 1),Z3947,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1218,Z2011,(R u108 Z3097 108)⟩,⟨⟨Z621,Z4037,Z621,Z621⟩,Z1424,Z2332,Z3323⟩,⟨⟨Z923,Z4143,Z923,Z923⟩,Z1543,(R (R Z2618 u52 52) u59 59),Z3575⟩⟩,⟨⟨⟨Z155,Z3831,Z155,Z155⟩,Z1128,(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z2883 u64 64)⟩,⟨⟨Z473,(R Z3966 u79 79),Z473,Z473⟩,(R u57 Z1242 57),Z2047,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z701,Z4059,Z701,Z701⟩,Z1444,Z2370,Z3410⟩,⟨⟨Z953,Z4163,Z953,Z953⟩,(R Z1579 u63 63),Z2677,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3718,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1010 u28 28),Z1641,Z2753⟩,⟨⟨Z286,Z3908,Z286,Z286⟩,(R u85 Z1171 85),(R u37 Z1907 37),(R u57 Z2925 57)⟩,⟨⟨Z519,Z3998,Z519,Z519⟩,(R Z1337 u122 122),(R u108 (R u106 Z2154 106) 108),(R u127 (R Z3262 u111 111) 127)⟩,⟨⟨Z818,Z4087,Z818,Z818⟩,Z1501,(R u108 Z2479 108),Z3500⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1052 21),Z1712,Z2795⟩,⟨⟨Z353,Z3933,Z353,Z353⟩,Z1200,Z1958,(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z565,Z4024,Z565,Z565⟩,Z1379,(R u108 (R u106 Z2261 106) 108),Z3305⟩,⟨⟨Z897,Z4129,Z897,Z897⟩,Z1527,Z2580,Z3528⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3816,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1083 21),Z1782,(R u127 Z2841 127)⟩,⟨⟨(R u65 Z434 65),Z3953,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1222,(R u36 Z2022 36),(R u57 Z3111 57)⟩,⟨⟨(R Z644 u5 5),Z4044,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1428,Z2344,Z3328⟩,⟨⟨Z928,Z4148,Z928,Z928⟩,Z1547,Z2627,Z3598⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3861,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1132 21),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2887⟩,⟨⟨(R u106 Z492 106),(R Z3972 u79 79),(R u106 Z492 106),(R u106 Z492 106)⟩,(R u121 Z1265 121),Z2057,Z3193⟩,⟨⟨Z712,Z4063,Z712,Z712⟩,(R u21 Z1449 21),(R u106 Z2374 106),Z3432⟩,⟨Z959,(R u127 Z1586 127),Z2684,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3724,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1015 u28 28) u52 52),Z1656,Z2767⟩,⟨⟨Z291,Z3918,Z291,Z291⟩,Z1188,(R u37 Z1913 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z528,Z4004,Z528,Z528⟩,Z1341,Z2170,(R u127 Z3293 127)⟩,⟨⟨(R Z826 u79 79),Z4093,(R Z826 u79 79),(R Z826 u79 79)⟩,Z1510,Z2511,Z3508⟩⟩,⟨⟨⟨Z87,Z3776,Z87,Z87⟩,(R u85 Z1062 85),(R Z1737 u42 42),Z2802⟩,⟨⟨(R Z379 u16 16),(R Z3937 u60 60),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1204,(R u47 (R u37 Z1969 37) 47),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4028,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1389,(R u47 (R u37 Z2278 37) 47),Z3309⟩,⟨⟨Z903,Z4134,Z903,Z903⟩,Z1533,(R Z2589 u122 122),Z3563⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1104 85),Z1809,Z2851⟩,⟨⟨(R u65 Z446 65),Z3957,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1226,Z2026,(R u121 Z3138 121)⟩,⟨⟨Z671,Z4048,Z671,Z671⟩,Z1433,(R Z2354 u42 42),Z3341⟩,⟨⟨Z933,Z4152,Z933,Z933⟩,Z1554,Z2639,Z3615⟩⟩,⟨⟨⟨Z173,Z3874,Z173,Z173⟩,(R u21 Z1142 21),(R u101 Z1889 101),Z2894⟩,⟨⟨(R u106 Z501 106),(R Z3976 u79 79),(R u106 Z501 106),(R u106 Z501 106)⟩,(R u121 Z1277 121),(R Z2063 u100 100),(R Z3207 u122 122)⟩,⟨⟨Z719,Z4070,Z719,Z719⟩,(R u21 Z1461 21),(R u47 Z2386 47),Z3437⟩,⟨Z969,(R Z1600 u79 79),(R Z2696 u100 100),Z3656⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
