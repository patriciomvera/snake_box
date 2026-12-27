import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s2730340 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16644833376) (lf 155655) (lf 155655)) (lf 97318121808009) (lf 1679437) (lf 3457297)) (node (lf 110512261177481) (lf 11879702673) (lf 1540282755446259734) (lf 3342667)) (node (lf 47830433718279) (lf 9150449853405433594024) (lf 131407143297191) (lf 10939990040)) (node (lf 12953329809) (lf 106115691421881) (lf 17181909176) (lf 100067638165556))) (node (node (node (lf 13221568645) (lf 16912449643) (lf 13221568645) (lf 13221568645)) (lf 1532079) (lf 5436465223) (lf 3490077)) (node (lf 918828892453707908) (lf 169328347856932) (lf 139103322218701) (lf 3440993)) (node (lf 153933305774088) (lf 139100906021021) (lf 1941613) (lf 92369446043676)) (node (lf 417827) (lf 11953832472922519257092) (lf 1153060608667254972) (lf 12214517814))) (node (node (lf 11208351879) (lf 15906218149) (lf 8781650092566125265038) (lf 3178801)) (node (lf 97317584773257) (lf 1396146124410372118) (lf 15101321423) (lf 3391859)) (node (lf 12483526811) (lf 1564735) (lf 69826438291503) (lf 12214255651)) (node (lf 125905424130181) (lf 56630687883271) (lf 17249067233) (lf 15772155968))) (node (node (lf 40134926082057) (lf 11745419407) (lf 14027432137) (lf 3375425)) (node (lf 29139004465157) (lf 106115288719513) (lf 1153045214430625952) (lf 3506559)) (node (lf 12819112091) (lf 140200686117039) (lf 17248936113) (lf 17046683683)) (node (lf 127005338443943) (lf 114912455598217) (lf 3195139) (lf 13422649416)))) (node (node (node (node (lf 1335431) (lf 15301697636) (lf 1335431) (lf 1335431)) (lf 792726454291169416) (lf 5436448781) (lf 3293461)) (node (lf 1155085) (lf 12953460909) (lf 68725987057755) (lf 3359063)) (node (lf 10256632912558071889926) (lf 9150449853405299277976) (lf 130857387475110) (lf 105563317338136)) (node (lf 106113677893785) (lf 106115557105825) (lf 8523833435) (lf 12080300084))) (node (node (node (lf 11074183301) (lf 16913465468) (lf 11074183301) (lf 11074183301)) (lf 1417261) (lf 7449731143) (lf 3309861)) (node (lf 96216999387271) (lf 169328347742228) (lf 14832738461) (lf 3309923)) (node (lf 101715631349897) (lf 106115557073053) (lf 13429720636300764741676) (lf 109961632350236)) (node (lf 1351717) (lf 13490495621) (lf 1720444884831944766) (lf 12214689846))) (node (node (lf 13356032135) (lf 8707709976289488437388) (lf 53331750395977) (lf 3424565)) (node (lf 7674638256168252850316) (lf 101717107859607) (lf 1843297) (lf 3187075)) (node (lf 1279072873654468620) (lf 69823350956087) (lf 16040911055) (lf 1335363)) (node (lf 8412490009117514285188) (lf 127007083520135) (lf 141304224751841) (lf 13422362691))) (node (node (lf 110510650499207) (lf 8781505959783715618958) (lf 15101206729) (lf 3506497)) (node (lf 99516071190661) (lf 136901614297241) (lf 7315693605) (lf 98965710602256)) (node (lf 855771900466610318) (lf 17114325179) (lf 140753462198480) (lf 105564391079976)) (node (lf 100617059360903) (lf 110514207752328) (lf 3326211) (lf 15033172054)))) (node (node (node (node (lf 1409359877) (lf 139653278580836) (lf 1409359877) (lf 1409359877)) (lf 385069) (lf 14027432133) (lf 3375385)) (node (lf 95117487743109) (lf 12953460881) (lf 53332555702301) (lf 3539287)) (node (lf 12282159239) (lf 12685107355) (lf 6912811049) (lf 123155503644696)) (node (lf 123708011454621) (lf 9445602264933595480224) (lf 208915598884972) (lf 12080472116))) (node (node (lf 1543577607) (lf 3020201997) (lf 14966989007) (lf 3309863)) (node (lf 13892706439) (lf 103366442524820) (lf 53332690034775) (lf 3178861)) (node (lf 828746454143238280) (lf 139100905971885) (lf 16980484301) (lf 15771861020)) (node (lf 55528894341157) (lf 15369543813) (lf 140754602934462) (lf 139650191573046))) (node (node (lf 22541666164743) (lf 7449485359) (lf 12396576851988690042896) (lf 3408183)) (node (lf 1812127763) (lf 101167352037526) (lf 1585320401457348688) (lf 3416479)) (node (lf 121506572230797) (lf 11732696719070832541742) (lf 16040714415) (lf 15301640227)) (node (lf 30239724216359) (lf 126457663250566) (lf 141304224555201) (lf 15435874371))) (node (node (lf 84122371432581) (lf 35737416605737) (lf 1810629) (lf 3227975)) (node (lf 10537312389) (lf 101716973658265) (lf 15839568036) (lf 9664380944)) (node (lf 999903581216882830) (lf 17114325167) (lf 140753461969072) (lf 123156577386536)) (node (lf 6715398561535624495238) (lf 745549) (lf 3514795) (lf 1925206)))) (node (node (node (node (lf 2483200005) (lf 138553901154406) (lf 2483200005) (lf 2483200005)) (lf 1433773) (lf 14832738445) (lf 3522841)) (node (lf 112711552868493) (lf 3557187603) (lf 12839492372788972978204) (lf 3342685)) (node (lf 1261021641035644936) (lf 106115557187741) (lf 876643) (lf 15771828248)) (node (lf 123708011454609) (lf 581699) (lf 140754468831452) (lf 139650057355316))) (node (node (lf 4764917767) (lf 11879686285) (lf 13893165199) (lf 3244331)) (node (lf 10035244958226898321416) (lf 1499191) (lf 69825498701903) (lf 3309935)) (node (lf 1270046982634954770) (lf 9298023808194401697948) (lf 130307497500845) (lf 11274616867)) (node (lf 95119098552453) (lf 56630687899719) (lf 17249067261) (lf 123158187999296))) (node (node (lf 40133852209157) (lf 7449600047) (lf 15101206735) (lf 3391803)) (node (lf 29139004465171) (lf 101717107974313) (lf 1013431976714698912) (lf 3359103)) (node (lf 8117414157133615939724) (lf 106115691372719) (lf 9372022478413690945710) (lf 2031651)) (node (lf 56628540137479) (lf 5436416009) (lf 17248821441) (lf 13422477384))) (node (node (lf 110511187370117) (lf 97318524493969) (lf 188022797295686) (lf 3195211)) (node (lf 1237015) (lf 136902151184553) (lf 7449927779) (lf 16644177936)) (node (lf 15100813469) (lf 21475369022) (lf 2097401) (lf 15771959336)) (node (lf 3288670217) (lf 1695949) (lf 3211529) (lf 125359358771296))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138553498501216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716168319113) (lf 5436448837) (lf 3178773)) (node (lf 110512261243017) (lf 97318390276241) (lf 6376104027) (lf 3391821)) (node (lf 47832447000599) (lf 9150449853405433594008) (lf 15973802182) (lf 92369177608216)) (node (lf 15100813457) (lf 141300197744825) (lf 8523849851) (lf 105565196386356))) (node (node (node (lf 10000375941) (lf 16913358972) (lf 10000375941) (lf 10000375941)) (lf 1925295) (lf 6376005711) (lf 3522845)) (node (lf 1171471) (lf 169328347856916) (lf 123709890863261) (lf 3490145)) (node (lf 101715094462613) (lf 106115557138605) (lf 68726792429645) (lf 98966515908636)) (node (lf 811043) (lf 13758963909) (lf 2089087) (lf 123157516910646))) (node (node (lf 13355835527) (lf 12684992653) (lf 1712209) (lf 3211569)) (node (lf 6493974569610265067656) (lf 1396149973036613654) (lf 17114603743) (lf 3506547)) (node (lf 1286173) (lf 35738356244535) (lf 13503516619794991923246) (lf 12215148598)) (node (lf 125906229502117) (lf 98531217785703672605851654) (lf 17249067201) (lf 16644571200))) (node (node (lf 79791760605864921497911300) (lf 16040452263) (lf 114912724066449) (lf 3408193)) (node (lf 10182728842672787832836) (lf 136902151184567) (lf 6913040483) (lf 3539327)) (node (lf 10805764239) (lf 17114341567) (lf 17248919761) (lf 17046986878)) (node (lf 100616656707719) (lf 114362699792580) (lf 3227907) (lf 16644636744)))) (node (node (node (node (lf 10872733828) (lf 15772450916) (lf 10872733828) (lf 10872733828)) (lf 828755251310133384) (lf 7315628109) (lf 3326229)) (node (lf 42333143965709) (lf 11879686289) (lf 53332555816989) (lf 3408215)) (node (lf 10268893319) (lf 4228341787) (lf 130857387475110) (lf 10201096216)) (node (lf 123705863938201) (lf 7121298999747529801888) (lf 8523833403) (lf 123157382692916))) (node (node (node (lf 13221798021) (lf 17047683198) (lf 13221798021) (lf 13221798021)) (lf 3288703013) (lf 7449862223) (lf 3326245)) (node (lf 11745239183) (lf 103916265447589) (lf 16980353181) (lf 3391845)) (node (lf 6789122479188201341064) (lf 139101174472877) (lf 16980484325) (lf 10469687324)) (node (lf 29140078370853) (lf 125907571875973) (lf 1720444884026638398) (lf 15772074038))) (node (node (lf 7305658333200028598407) (lf 1433647) (lf 44535388905489) (lf 3506485)) (node (lf 7674638256168252850312) (lf 105015642742935) (lf 53332690051153) (lf 3219847)) (node (lf 1279072873654419468) (lf 69823350956079) (lf 16040911023) (lf 13423108168)) (node (lf 8412526037914533249156) (lf 127007486173319) (lf 141304224751809) (lf 704579))) (node (node (lf 92919001325703) (lf 1450033) (lf 123709085524113) (lf 3522881)) (node (lf 10268876933) (lf 106115288703145) (lf 13134568224772871192612) (lf 100065222246416)) (node (lf 999887088542466190) (lf 12819292335) (lf 140753462198448) (lf 11274838056)) (node (lf 127005875364007) (lf 114362699792520) (lf 3350935) (lf 15301640278)))) (node (node (node (node (lf 2483101701) (lf 15435915366) (lf 2483101701) (lf 2483101701)) (lf 483373) (lf 14832771277) (lf 3408153)) (node (lf 112709673787525) (lf 7084346957107568115856) (lf 68725987057693) (lf 3359067)) (node (lf 100065759912070) (lf 12819325083) (lf 6778593321) (lf 125354526933016)) (node (lf 106113677861009) (lf 9445602264933327044768) (lf 208915598884956) (lf 15772057652))) (node (node (lf 2617319431) (lf 7315234853) (lf 16040730831) (lf 3424553)) (node (lf 13892968591) (lf 101167217803412) (lf 69825498701915) (lf 3309933)) (node (lf 828750302635278472) (lf 139100905971869) (lf 16980484269) (lf 16644276252)) (node (lf 55528894275589) (lf 1026932878649892996) (lf 1153061708313116862) (lf 12885450816))) (node (node (lf 40133852209159) (lf 4228243495) (lf 123709085573321) (lf 3424567)) (node (lf 1220629) (lf 855785096552431766) (lf 193520556818512) (lf 3441021)) (node (lf 6936696433977169445004) (lf 106115691405495) (lf 140203773452495) (lf 15302156388)) (node (lf 30239321546759) (lf 1646665) (lf 17249018081) (lf 2031683))) (node (node (lf 92918464454789) (lf 35737416605713) (lf 1613973) (lf 3293511)) (node (lf 12147990677) (lf 136901614280873) (lf 15369535652) (lf 123154966773776)) (node (lf 10805813401) (lf 9371810785588751548590) (lf 140753327751344) (lf 125355600674856)) (node (lf 8486285992611741450374) (lf 647235) (lf 3547567) (lf 2031702)))) (node (node (node (node (lf 9463472261) (lf 139653412798566) (lf 9463472261) (lf 9463472261)) (lf 1417379) (lf 15906480269) (lf 3293467)) (node (lf 112711552966797) (lf 3959873587) (lf 15101305037) (lf 3318163)) (node (lf 153933305790484) (lf 139101174472891) (lf 1007723) (lf 16644243480)) (node (lf 8265006124671490523280) (lf 811075) (lf 140754468831420) (lf 105565330604086))) (node (node (lf 10134560903) (lf 15906250925) (lf 16040845519) (lf 3260715)) (node (lf 10035389090457605750796) (lf 34638307581975) (lf 69825364451415) (lf 3342703)) (node (lf 1270064574820999186) (lf 9298023808194401632412) (lf 9298226494919463764140) (lf 11275624488)) (node (lf 125905692598437) (lf 47833655336967) (lf 141304359002337) (lf 125357211287616))) (node (node (lf 22541666230281) (lf 11879702695) (lf 123709085573265) (lf 3522875)) (node (lf 15944596496389) (lf 101717107974297) (lf 1153045214564941984) (lf 3383707)) (node (lf 8117414155484147122316) (lf 12953575607) (lf 17248936173) (lf 2031779)) (node (lf 88859811084653856798556166) (lf 12101424440460528091144) (lf 9482770506747171569856) (lf 123158724870216))) (node (node (lf 110512261111941) (lf 11879702697) (lf 188022797295638) (lf 3244363)) (node (lf 30238247673875) (lf 136902151184537) (lf 7449927751) (lf 138548129792016)) (node (lf 10805780625) (lf 175926223028272) (lf 17181909176) (lf 16644374568)) (node (lf 10920688686960707141640) (lf 1925325) (lf 3178765) (lf 126458870415456))))) (node (node (node (node (node (lf 1106053) (lf 139653010145376) (lf 1106053) (lf 1106053)) (lf 6789194545579406164104) (lf 6241787981) (lf 3227925)) (node (lf 6198790635083801870468) (lf 11879686313) (lf 12765696389844770185242) (lf 3178833)) (node (lf 47832446984211) (lf 9150418326558640242840) (lf 15973802150) (lf 98966247473176)) (node (lf 15101075617) (lf 106115557171377) (lf 8389615707) (lf 12080144436))) (node (node (node (lf 11074117765) (lf 17046683755) (lf 11074117765) (lf 11074117765)) (lf 1532067) (lf 7449747535) (lf 3178789)) (node (lf 1216014783430647814) (lf 1387137825643986964) (lf 139103322218653) (lf 3514795)) (node (lf 88520954929289) (lf 106115557138589) (lf 68726792429613) (lf 100066027552796)) (node (lf 1351843) (lf 125907840344261) (lf 1720444884832075870) (lf 125356540198966))) (node (node (lf 11208417415) (lf 15906349229) (lf 53331750412361) (lf 3375413)) (node (lf 7674566190327676371080) (lf 11437260579116744491030) (lf 17114587343) (lf 3252619)) (node (lf 1279038238836817932) (lf 69823350956091) (lf 13503584176538449985582) (lf 12885426211)) (node (lf 125906229436549) (lf 127007486189767) (lf 141304358772929) (lf 138551351017536))) (node (node (lf 84122371432583) (lf 16040583343) (lf 15101206733) (lf 3440961)) (node (lf 86321931657349) (lf 101717107875993) (lf 106993846205060452603936802) (lf 85771570872336)) (node (lf 14966595735) (lf 12819325111) (lf 17248919729) (lf 98967321215016)) (node (lf 127005875314855) (lf 936859236700815496) (lf 3252619) (lf 138551887888456)))) (node (node (node (node (lf 1089541) (lf 16644866148) (lf 1089541) (lf 1089541)) (lf 828759099802173576) (lf 7315496973) (lf 3211543)) (node (lf 9887797121270329483268) (lf 12953460905) (lf 68725718605853) (lf 3424599)) (node (lf 12282175639) (lf 11585104751532957909018) (lf 6913040457) (lf 109961363914776)) (node (lf 106113677893777) (lf 9445602264933595545776) (lf 2072701) (lf 125356405981236))) (node (node (node (lf 7231862348606289805445) (lf 139654889193596) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288702989) (lf 7449731087) (lf 3211559)) (node (lf 13892722831) (lf 101716973625493) (lf 1135030266232406172) (lf 3424613)) (node (lf 720660063086346376) (lf 139101174472861) (lf 15906676941) (lf 123155772080156)) (node (lf 29139809902597) (lf 15369609413) (lf 140754603065566) (lf 16644489270))) (node (node (lf 1122313) (lf 3288719399) (lf 53331750395921) (lf 3522869)) (node (lf 7674638256168252833928) (lf 104465954168998) (lf 1585320401457348688) (lf 3375485)) (node (lf 88521223397525) (lf 69823216705591) (lf 17114718415) (lf 1335382)) (node (lf 8412526040113556504708) (lf 126457663258823) (lf 17249050849) (lf 15033172035))) (node (node (lf 110511187370119) (lf 35737416622121) (lf 14027399313) (lf 3547567)) (node (lf 12147957909) (lf 106115288703129) (lf 130307497435301) (lf 105562780467216)) (node (lf 999903581619568790) (lf 140200551833775) (lf 130857723101360) (lf 109962437656616)) (node (lf 127005338427527) (lf 114362699776136) (lf 3416479) (lf 15435874390)))) (node (node (node (node (lf 4630585349) (lf 15772467302) (lf 4630585349) (lf 4630585349)) (lf 876591) (lf 15906513101) (lf 3424537)) (node (lf 95118293082253) (lf 3691421747) (lf 68725718491165) (lf 3490139)) (node (lf 1253401) (lf 104466222637210) (lf 893035) (lf 126454038577176)) (node (lf 123705863905425) (lf 9445602263833815416992) (lf 1711436586065690716) (lf 16644472884))) (node (node (lf 4764803079) (lf 11879686309) (lf 14966972615) (lf 3162411)) (node (lf 927837190414786694) (lf 103366241058964) (lf 53332690001999) (lf 3211631)) (node (lf 828750302635262088) (lf 139100905906333) (lf 15906480301) (lf 138548935098396)) (node (lf 88255274378863047984037892) (lf 1630279) (lf 140203706269886) (lf 109964048269376))) (node (node (lf 13745036271621) (lf 7449468967) (lf 14027448521) (lf 3506487)) (node (lf 15944596496403) (lf 104465886920854) (lf 193520556802128) (lf 3506557)) (node (lf 8117288054694580748428) (lf 12953575611) (lf 140203773452463) (lf 15436374118)) (node (lf 56628540153895) (lf 5436416071) (lf 17249018049) (lf 16912449603))) (node (node (lf 110510650499205) (lf 35737416572945) (lf 14765555860) (lf 3424585)) (node (lf 12147925125) (lf 136901614280857) (lf 129757741613220) (lf 125353990062096)) (node (lf 10805813393) (lf 1581121) (lf 1007667) (lf 126455112319016)) (node (lf 1384489) (lf 745551) (lf 3383707) (lf 16912449622)))) (node (node (node (node (lf 10000343173) (lf 2031723) (lf 10000343173) (lf 10000343173)) (lf 1532077) (lf 8707854109071898083468) (lf 3326235)) (node (lf 918828891648401540) (lf 3691405331) (lf 16980386013) (lf 3375457)) (node (lf 1261021641035644936) (lf 103916399665309) (lf 1941739) (lf 138548666662936)) (node (lf 303139) (lf 1613893) (lf 140754468700348) (lf 12214362166))) (node (node (lf 11208302727) (lf 12684992677) (lf 14966972559) (lf 3309867)) (node (lf 10035389090457605750792) (lf 1396149973036711974) (lf 69825364418639) (lf 3482023)) (node (lf 1270064576834265106) (lf 9298010295745849426076) (lf 1957999) (lf 12080021539)) (node (lf 99517145063557) (lf 56630687948871) (lf 17249067257) (lf 126456722931776))) (node (node (lf 40133852274697) (lf 12819243183) (lf 14027448465) (lf 3277119)) (node (lf 29139004497941) (lf 136901614297269) (lf 9445746397716005126304) (lf 3408255)) (node (lf 8117414157133615890572) (lf 140200686117047) (lf 16040960209) (lf 16912449571)) (node (lf 100617059377319) (lf 110514274869385) (lf 3162371) (lf 125357748158536))) (node (node (lf 92919001391241) (lf 106114751783057) (lf 188022327394326) (lf 3260747)) (node (lf 47830433718291) (lf 136901614182553) (lf 61029808365607) (lf 139647641436176)) (node (lf 12953329817) (lf 175926223028272) (lf 17181909176) (lf 138549740404776)) (node (lf 101716705222823) (lf 1925327) (lf 3211535) (lf 15033262176))))) (node (node (node (node (node (lf 1335429) (lf 126459138850916) (lf 1335429) (lf 1335429)) (lf 828759099802173604) (lf 7315529805) (lf 3277077)) (node (lf 7379454317793297612932) (lf 106114751766673) (lf 1810525) (lf 3211601)) (node (lf 47832446984199) (lf 9150449853405433495704) (lf 15503769766) (lf 100065759117336)) (node (lf 88521223381137) (lf 141300197728441) (lf 8389615675) (lf 109963242962996))) (node (node (node (lf 13221601413) (lf 17047576702) (lf 13221601413) (lf 13221601413)) (lf 1053944579064430754) (lf 6375989319) (lf 3227941)) (node (lf 9731956871) (lf 1387137825643986964) (lf 16980353229) (lf 3539297)) (node (lf 101715094462601) (lf 139101174472885) (lf 68726792233005) (lf 105563585773596)) (node (lf 1368227) (lf 15369576645) (lf 1720444884832075838) (lf 126456051843126))) (node (node (lf 13355901063) (lf 15906218125) (lf 53331750412305) (lf 3391797)) (node (lf 7674638247921714299016) (lf 105015777091751) (lf 139653010940110) (lf 3449251)) (node (lf 1279072873654468628) (lf 35738356211759) (lf 17114718439) (lf 12886237248)) (node (lf 6641602578041397330052) (lf 113812943986823) (lf 17249050873) (lf 139650862661696))) (node (node (lf 92918464454791) (lf 16040452239) (lf 14027432081) (lf 3473729)) (node (lf 10537345173) (lf 136901614297257) (lf 1876069) (lf 92368640737296)) (node (lf 14966595727) (lf 140200551866551) (lf 17248690353) (lf 100066832859176)) (node (lf 127004935774343) (lf 936859236700815496) (lf 3293443) (lf 139651399532616)))) (node (node (node (node (lf 872488965) (lf 138553766936676) (lf 872488965) (lf 872488965)) (lf 828759099802157192) (lf 100344827939109294114897932) (lf 3227927)) (node (lf 86321394720901) (lf 11879653521) (lf 68725987057741) (lf 3490135)) (node (lf 100615582834823) (lf 12819341499) (lf 6913040425) (lf 10201251864)) (node (lf 123705863938193) (lf 9445602264933595545760) (lf 1711436586065690716) (lf 126455917625396))) (node (node (lf 1105927) (lf 7315267629) (lf 14027448519) (lf 3227943)) (node (lf 11745222791) (lf 103366442524836) (lf 1826911) (lf 3359079)) (node (lf 828750302635278484) (lf 103915996946589) (lf 15906676909) (lf 126454307012636)) (node (lf 55528894308389) (lf 13758931077) (lf 140754603065534) (lf 138550679928886))) (node (node (lf 13745036271623) (lf 4228259887) (lf 53331750363153) (lf 3359031)) (node (lf 1543675923) (lf 104465954168982) (lf 193520556818524) (lf 3391869)) (node (lf 121506572230805) (lf 69823216672815) (lf 17114718383) (lf 15033720928)) (node (lf 1368103) (lf 113263121064070) (lf 17249050817) (lf 15301640259))) (node (node (lf 110512261111943) (lf 35737416622097) (lf 15101206673) (lf 3227973)) (node (lf 99516339626117) (lf 136902151184565) (lf 15839568068) (lf 109960827043856)) (node (lf 999903581619536014) (lf 17114325175) (lf 1153052362329948336) (lf 11274993704)) (node (lf 127005875298439) (lf 647245) (lf 3449251) (lf 876630)))) (node (node (node (node (lf 2483134469) (lf 16644882534) (lf 2483134469) (lf 2483134469)) (lf 10994736881380318609442) (lf 15906480325) (lf 3490073)) (node (lf 112710479126669) (lf 3959857203) (lf 12839366271999406604316) (lf 3277149)) (node (lf 13745439023113) (lf 106115557187765) (lf 909419) (lf 10201423896)) (node (lf 123708011454617) (lf 565315) (lf 208915598770268) (lf 138550545711156))) (node (node (lf 2617434119) (lf 12685025453) (lf 16040714439) (lf 3195179)) (node (lf 44533509398537) (lf 846777897163456660) (lf 69825498701911) (lf 3285391)) (node (lf 1269787) (lf 9298023808194401697964) (lf 139104127590573) (lf 139648446742556)) (node (lf 99517413531813) (lf 47834058006599) (lf 141304359002361) (lf 12885606464))) (node (node (lf 22541666164741) (lf 4228243471) (lf 114912858284177) (lf 3522871)) (node (lf 29138736029715) (lf 106115288719541) (lf 1153045214564942032) (lf 3539325)) (node (lf 8117414157133615939732) (lf 140200686117051) (lf 131407143362735) (lf 1925283)) (node (lf 56628540203047) (lf 4899528713) (lf 141303956119745) (lf 17046683715))) (node (node (lf 92919001325701) (lf 11215841098488869093392) (lf 52232641372183) (lf 3162443)) (node (lf 810733705035423876) (lf 106115288604825) (lf 1892455) (lf 126453501706256)) (node (lf 12953329821) (lf 175926223028272) (lf 203417839222834) (lf 11275165736)) (node (lf 26940786663461) (lf 12175328519692063703106) (lf 3178761) (lf 17046683734)))) (node (node (node (node (lf 11074084997) (lf 2031851) (lf 11074084997) (lf 11074084997)) (lf 1925293) (lf 1695823) (lf 3391773)) (node (lf 918828892453732493) (lf 1482805) (lf 15101304989) (lf 3408225)) (node (lf 153933305790472) (lf 139100906021045) (lf 1958123) (lf 139648178307096)) (node (lf 319523) (lf 55530505183301) (lf 139104060407996) (lf 109963377180726))) (node (node (lf 13355786375) (lf 11611185293) (lf 16040714383) (lf 3326251)) (node (lf 10035389090457605734408) (lf 1396149973036711958) (lf 140202833862863) (lf 3359091)) (node (lf 12550643867) (lf 9298023808193998979228) (lf 69826438291535) (lf 12080930868)) (node (lf 125906229469349) (lf 47834057990151) (lf 141304358969537) (lf 12885778496))) (node (node (lf 40134926016521) (lf 12819226791) (lf 123709085556937) (lf 3350935)) (node (lf 29138736029701) (lf 106115288719529) (lf 1153045214564843680) (lf 3441023)) (node (lf 10805797015) (lf 12953575599) (lf 17248936145) (lf 16912769148)) (node (lf 96218610196615) (lf 114912455614601) (lf 3187075) (lf 126457259802696))) (node (node (lf 110511187435657) (lf 12953460911) (lf 1540282755446259734) (lf 3293515)) (node (lf 30238247673863) (lf 7084382990303170461848) (lf 13208364209366475784230) (lf 85772107743256)) (node (lf 15100813465) (lf 21475369008) (lf 2039992) (lf 139649252048936)) (node (lf 101716168335497) (lf 15705161932) (lf 3326223) (lf 15772418144))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11e2417c3b908f1 0x1a82418c3bd096a 0x133c350c6150d8e 0x20d62c185a89067) (w 0xd5e1ab8361044d 0xd8603680790015 0x11fa355c6d10d55 0x184441bc5f50d12)) (q (w 0x1a2241dc11f1073 0x1b6c327483d8db6 0x1b3a420c611107f 0x211634f88438da2) (w 0x148c24784cf0b1e 0xd3c0e882bc908f 0x189431c81b5042e 0x17742f185df0bca))) (q (q (w 0x99c05a48498006 0x11ec41e86109097 0x16a42ba82be909b 0x17bc2f886df0caa) (w 0x1dea427c68d0d1e 0x19403586f904ea 0x214e26083fe90a3 0x1b3442ac6db0db1)) (q (w 0x2166085800a90af 0x1da242dc0dd0545 0x4ca42ec7c305fa 0xd7c113485f82fe) (w 0x5f4099435586aa 0x187a431c2f710c3 0x6143e148658da2 0x1b4433148679002)))) (q (q (q (w 0x217230fc61f10d3 0x1b2c33c486b85f6 0x21ac17b877a90db 0x11a426b485d90ba) (w 0x21be36d869c90d7 0x21ce26988718db2 0x1afe2fa86bf0aed 0x21d617882f50ef5)) (q (w 0x192243bc5b70af1 0x218c3dc46498d8e 0x218e099817f0ee2 0xb3a43cc83f0c89) (w 0x14ac277487b86de 0x21bc344487d874e 0x1a8a43fc47910df 0x220e33488818d4a))) (q (q (w 0xdee1bd888589a6 0x1e6a443c8690c8d 0x1c6a444c7c710f6 0x2174381870905f2) (w 0x2236368869e9117 0x21d43b282fd0f29 0x223e1a485a890eb 0x422448c6db0cc1)) (q (w 0x20fc330460d8c1a 0x22560b981689127 0x11d244bc0ed0e45 0x193c15e48998746) (w 0x227623484e09137 0x1e5244fc0ed0ec9 0x14ac2d048a181da 0x18862f886209147))))) (q (q (q (q (w 0xfdc31e869b0cfd 0xd8c1c948a5842e 0x17ac31f48a782fa 0x5cc096463f842e) (w 0x183e362860e9153 0xfaa44bc0e7112d 0x191a455c3e90822 0x1d6c00548ad8da2)) (q (w 0x22c6352864a915f 0x1b62459c367044d 0x221c1bf48919122 0x6940d3820a916b) (w 0x22e60c5812c916f 0x16a2357c6db0d5d 0x18f410b48bb8b12 0x5fc26184de8c7b))) (q (q (w 0x22fe249814a917b 0x1f62460c28d0419 0x224c1bc48c3878a 0x17d432782c0918b) (w 0x192632486d28c9f 0x3d400548c78b26 0x160c24985929193 0xfb400f82b49197)) (q (w 0x11d425384130676 0x23241ff800b0746 0xe8c0788474919b 0x233e1ff800b0952) (w 0xffc468c4a91131 0xfb4209847491a7 0x23561ff83610746 0x2a46bc53b0ad9)))) (q (q (q (w 0x4b246ac8d501d6 0x16f438f48d980fe 0x1c1416e870691b7 0xba417a878091bb) (w 0xd2415e48dd91ba 0x2386330837891bf 0x238e1a488c50579 0xde4434c8690d9d)) (q (w 0x18cc363866491cb 0x5bc21a84c68c67 0x69c1e288d491cf 0xe9c27948d58092) (w 0x6a40d7871311d3 0x164c2f986d691d7 0x23be23083ec91db 0x3cc46948f18746))) (q (q (w 0x7c410c8221119a 0x124c46382a0919b 0x16fc2c1871e91a7 0x7d447582ff11a6) (w 0x16fe38282950572 0x16fc38181ff11e1 0x1c24471871e8b7f 0x16fc38e85cb0b6e)) (q (w 0x16fe38281cf052a 0x23ac469858311b5 0x1c7a479c5c70e3a 0x11e425784b70b6a) (w 0x164c36685f50d12 0x1c7424988f30aea 0xb9c16387030b8e 0x15fc38285bf0e0e)))))) (q (q (q (q (q (w 0xb7446645bf8af2 0x15fc0d382ef05e6 0xffc1da85be919b 0x1c3c46786ff119a) (w 0x140402481a7078a 0x171c2bc45bf8e32 0xfdc43686b48dff 0x12241a5886d8a86)) (q (w 0x164c41a85a5091e 0x17d42f786cd0dbe 0x160c23c86890d1a 0x10d42da871f096e) (w 0xb1c38783cf083e 0x1241da837505fe 0x17be38e870b0e2e 0xbfa479c049079d))) (q (q (w 0x7d42bc857f0baa 0x1c242e385ee91eb 0x13dc0fa88f505c6 0x16fc2bc857f0a02) (w 0x17c434784788b7f 0xd2425b82bd0caa 0x1c1c14a88db0bdf 0x16fc445870303ca)) (q (w 0x73c1da87050e1e 0x15e22dfc5790afe 0x1b1c34645f18b7a 0x223c23c86df0d1b) (w 0x17be25b85ef0aea 0x1c242f8871f0e1e 0x16fc14f82ef11ba 0x16fe0e783b50afe)))) (q (q (q (w 0x194a33ac6c70ce9 0xaf4329c6df0d8e 0x1b142f148db8b52 0x89a47ac0030c72) (w 0x150a18fc31f0662 0x160c41a85a50696 0x23e6290859091ef 0x23ee2f686cf0b25)) (q (w 0x135447ec8450b25 0x240614a82a091ff 0xaf2481c4b708f1 0xcd41134905852a) (w 0x21c42d443218642 0x5ac1898372920f 0x17ac2f4437382de 0xd9411e82268bd3))) (q (q (w 0x17ae16782b30562 0x1954347c6a50d1d 0x242e03a83ec9213 0x191a486c5830b25) (w 0x211426a488d911a 0x243e1a9838e908b 0x133c488c88306f1 0x21fe43f84ce9227)) (q (w 0xde248ac8e50b25 0x24661518917910e 0x15a248dc8fd099d 0x133a11dc5710476) (w 0x8ec29d491d90de 0x7f40f8491f8ad2 0x21a42c8492184b6 0x238a492c37f1247))))) (q (q (q (q (w 0x24241604927852a 0x40c14a847f1253 0x184a496c4b71257 0x24be09085971086) (w 0xd5230cc5f30c31 0x5dc1ca83930652 0x24ce2f180029263 0x17d444d45e58bca)) (q (w 0x20ce41981209137 0x15ac2b884150a75 0x24de09f816c926b 0x1aea49cc05b023d) (w 0x14842b6493b8c7e 0x15b249fc443127b 0x17cc32b49418886 0x250e09f81588caf))) (q (q (w 0x85a2f9c5f30c99 0xb74159464d91ea 0x18e631c821691eb 0x89a4a2c67b07ed) (w 0xc741134947862e 0x21a42cb4949865e 0x25362de88269297 0x253e2de85c71059)) (q (w 0x184a4a8c04d0241 0x3324a9c6470da2 0x7c043495582ea 0x256611e82b092af) (w 0xdf24adc575111d 0x174373495d8cca 0x1a8426a495f80c2 0xb7416749618242)))) (q (q (q (w 0x25962ba85a892c7 0xa420c841023d 0x11f22eec5df0bba 0x40c14a85df9252) (w 0x25a607f811e92cf 0x19944b5c6c70c29 0x12dc48e890292db 0x24860d3892092df)) (q (w 0x24ea4b8c5750b49 0x16a412c8543068a 0x164090493b8b4a 0x25d614a82c092e7) (w 0x1e6c3c1892d0f6d 0x1241e288cc92ef 0x25e616e857e919b 0xbcc2bf497b83e2))) (q (q (w 0x25fe34e84ce92fb 0x235c4c0c3b109e5 0x69c28082ab0016 0xfe412d82190dfe) (w 0x88c46683cf085e 0x232415949838092 0x2c0e288d6930b 0xf3c21783f911af)) (q (w 0x96c4668983130a 0x140437f82190446 0x11f24c1c1a70092 0x235c15a49858d12) (w 0x1bfc0d388c90a02 0xfe44c1825b0432 0x88c46683cf085e 0x25b408f48c98092))))))) (q (q (q (q (q (q (w 0x18cc0fd48cd86fe 0x18ce030811e83f7 0x69c4be88c912f5 0x23b433548c98092) (w 0x160c1a4891491af 0x25ee1b785b491db 0x24fa4c1c0df0241 0xdfc269859104d6)) (q (w 0x24fe330869d0d9a 0x1f124c3c8c51209 0x24b43d749898baa 0x233c1e7498b8fea) (w 0x1eda467c049034e 0x16fc49689270baa 0x240a496c3b5039e 0x24fc4c6c5f50d12))) (q (q (w 0x1e8425b85d512ee 0xed44c58583125a 0x1bfc2df8501039e 0x15d42c9492d9192) (w 0x1b3c4c5c2a312ef 0x1a7c4c7c5ed0c8e 0x24b42de87b09323 0x2656135893c9327)) (q (w 0xed42de89670fed 0x16fc4c9892d039e 0x259e2de8736925b 0x22c630b88b10545) (w 0x264e23f886f09a5 0x265e0a388650c25 0x15fa4ccc49312dd 0x2676496899b85c6)))) (q (q (q (w 0x240a4cfc28b0191 0x113c4d0c4d310de 0x1ed447381750dda 0x10e41e282c9058e) (w 0x266439388cf0afe 0x24b43e084c9076a 0x26743db87c7096e 0x266c3e242c78b7a)) (q (w 0xb1e49686ff058e 0x203c164c3b108e9 0x1844090851301a6 0x2c34484870bea) (w 0x1841da890312de 0x69c1e287e5129e 0x7943be85bf0092 0x17d637f87f5125a))) (q (q (w 0xdfa4cec98d0c21 0x17b433189a383f2 0x203c0d782a90c8e 0x1bec23683ed074e) (w 0x2674090804d00b6 0xf3c39a80dd129e 0xed43fa85f5119e 0x208c2df82c70092)) (q (w 0x1bfc49681e50efa 0x1bee27988108beb 0xa843bf81a9035e 0x14842c885750b06) (w 0x1b341bf826b0ada 0x1bf2411c6450cc2 0xd0413a816f02ea 0x1bea4cec37906fe))))) (q (q (q (q (w 0x191c15085130352 0x3e44ce86630bda 0x13bc47c857508fa 0x144c06e88110e6e) (w 0x1b1c36786150242 0x18433186650da2 0x32c00d800a8bdb 0x1bf413581750192)) (q (w 0x24ba30ac37f04ea 0x185439b80dd0926 0xdfc135856d0a42 0x1f9c3fb80610bda) (w 0x1b6c34481a70efe 0x1843ec45ed9046 0x185606e89990242 0x5d408f80f902dd))) (q (q (w 0x1f64378872b00c2 0x10d41da82750c2a 0x184c2df83c50872 0x14842c886cf0da2) (w 0x1404217826b0ada 0x240c3b785f50b06 0x1a241bc837f0682 0xf142f688230db6)) (q (w 0x16fc21a842f0872 0x17d41da80490a02 0x12dc292893a8c2b 0x160c39c876f0ee6) (w 0x144c3f546f18a2a 0x240c39cc7d90df7 0x164429084ef0de2 0x185433186d10d9e)))) (q (q (q (w 0x1a2436c85ed0b06 0xed427b88230db6 0x10d420f85010092 0x16fc1e28439085e) (w 0x1dfa2f6c5bd0bea 0x1f9a30ac76f096e 0x1bc61e288c3096e 0x8401380c70de9)) (q (w 0x1bc4289800b0762 0x9ac2de861504ea 0x198c34f837f099e 0x10e42178049034e) (w 0x144c40848238bda 0x26663bf87e7125f 0xa840d485bd09e2 0x165c2ba85830a42))) (q (q (w 0x1b4432386cf0b26 0x191e2fa83c51046 0x1b1407e81011265 0xfdc25b867b1076) (w 0x1d443e788090fd6 0x1b3e03085131022 0x1b6c35a86d911ed 0x160c33c893f0d96)) (q (w 0x1f9c37886d987ee 0x107c27b87c90fc2 0x185436c46f1878a 0x1b3c3b587770efe) (w 0x2c1d8800d0de2 0x191c24784890b7a 0x13dc0d385f50bda 0x107c2808049076a)))))) (q (q (q (q (q (w 0x12244b745ed8b7e 0x12dc2c1891a8c8f 0xc006800a8d9f 0xfdc33d86c50bc6) (w 0x40432386cf091e 0x1e6425b883b01fa 0x1e1c3b280610b7a 0x1e5c39e87850f22)) (q (w 0xed40d385ed0f12 0x232437f85bf0092 0x1e0a2f1c3c5083e 0x23242f182c70baa) (w 0x178e1b485b4858f 0x17bc2f6c5bd0f31 0x1e042ea86478f06 0xb1c0f2892d0f12))) (q (q (w 0x15e446483b5039e 0x124c47685ec858f 0x12416383ce8cf7 0x17b625b85ec8db3) (w 0x1b6c249869d099e 0x40c46789850e46 0x1e043c487970f26 0x1bfc2df83b5125a)) (q (w 0x1bc616385791192 0x1e6429085830b29 0x1ba423685bd0ada 0x1b541bf826b04ea) (w 0x133c35186a50cd2 0x233c39184930bda 0x1e243c987650f06 0xb1c2bc88c90a02)))) (q (q (q (w 0x15fc37882e305ce 0x192c4c545958db2 0xe8c1ff45ed8daa 0x1354026844307da) (w 0x1a9430b86a30242 0x16fc06e84930bda 0x16562ca86d9058e 0x23ba2dfc96f12cd)) (q (w 0x16fc2438475003a 0x1cac00583a907fe 0xed40d388cf0b2a 0x1b6402482c70af2) (w 0x16564b7894c858f 0x124c23a80f10e61 0x2c1d48595090e 0xed40d382c70fe2))) (q (q (w 0xb1e36c80490af2 0x15e416385f50f2d 0x1e22163c6ff1192 0x1e0c2db87990bde) (w 0x237417a82fb0f2e 0xed40e7857f0af2 0x13522cac2c7022a 0x1c406245bf9106)) (q (w 0x1b66174857e8beb 0xbf42bf46f1858e 0x15c23a8c2c70e63 0x1d440f8825b0b8e) (w 0x10bc3788501034e 0x23523a8c049079e 0x15fc17e81f10446 0xb1c02481a70ea2))))) (q (q (q (q (w 0xbec2bf47518de2 0x208c49387c49047 0xb1c4a787af039e 0x15e437887510b2a) (w 0x1d4648b82a08b2b 0x5c40b781730281 0x7c4110826104be 0x1240d3857f05fa)) (q (w 0x10d426484c69193 0x23de39881f0919f 0xb1c37888cf1191 0x11d4243858e8de3) (w 0x216436d83b10d9a 0x69c25b847f0d12 0x1a2607c8583076a 0x1a243d089270f6d))) (q (q (w 0x10bc2b685210a76 0x16340e783cf07f2 0x235409180491242 0xbf417d81f10432) (w 0x1240d3857f05d2 0x1bc42ca82c70a02 0x88c08688f68247 0x1240d386f10246)) (q (w 0x1a8c26a4123858e 0x19a43f386a5089e 0x124c13a837f11aa 0x5cc0bd87370dfa) (w 0x177a280c7c7104e 0xed43fb88e701f2 0x1ec414a84c9039e 0x1dfc280825f04c2)))) (q (q (q (w 0xba417e82fb03e2 0x16541638049034e 0x17d2091c57f0246 0xc4419b4501811e) (w 0xcde13080b48623 0x11f22cac27506fd 0x48a162c2c51212 0xbd42bf41238b7a)) (q (w 0xbec32387888beb 0xed40e788dd05ea 0x48e09182c7022a 0xcea163c323128d) (w 0x48c2bf4647847a 0xce410e833e8247 0x48e09185788673 0xb0a19fc8790545))) (q (q (w 0x15ea344c37d1126 0x105c27846a385ba 0x48c2e988048de3 0x1e41f648798af2) (w 0x15e42de88789127 0xba408682ce90f3 0x15c420a856a9193 0x235605580ca919f)) (q (w 0x89a47bc09502b9 0x16c218cc3190652 0x3e444449178986 0x8740e482ae9113) (w 0x14fc2a088a4925b 0x4d400f82b29267 0x9fc1c9493f81d2 0xe541ac8318928f)))))))) (q (q (q (q (q (q (q (w 0xc6448749678726 0x259c144827f044e 0x259e07682b2921f 0x1ab222fc45f09c1) (w 0x1e4c42946ad8d8e 0xe5414483548d8f 0x128c2704853871e 0x4cc00e812e92df)) (q (w 0x262e2438474930b 0x16024cec02108e9 0xc3c32349a58ba6 0x89a323c2b30562) (w 0xe541a983590512 0xed428349a7871e 0xb324d5c1cf1353 0x4fc18a49ad83d6))) (q (q (w 0x26be09f8156862b 0x141a4d8c52b0b35 0x17a400149b3807e 0x26d6055816e8bd3) (w 0x22ca4dbc0a70195 0x714159436d86da 0x26e613182cc9167 0x26ee167825f05a1)) (q (w 0x19aa4acc9590565 0x11bc066466b8cda 0x26fe012815c937b 0xb3a2f5c9bb0bd5) (w 0x2b422049bb86ba 0x6141aa83929383 0x271602282cc9387 0x13ba4e3c1a512cd)))) (q (q (q (w 0x89a1d2c52d074a 0xcf24e4c32b0636 0x4ba19ec2190442 0x160c2d349cb821a) (w 0x273e086887a939b 0xe5619182890729 0xcda425c43f1095 0x147c2ac40418082)) (q (w 0x7c60d381f0866f 0x14ea0f9c1a703e5 0x6940e4453b8a3a 0x71e0d281c68393) (w 0x7320e5c1a50395 0xb5c4dd41cd834a 0x273e16d89ce8ab3 0x76a294c5150a51))) (q (q (w 0xe641e141db833e 0x151628b85448787 0x150a1cbc3970741 0x146427243a18a2e) (w 0x6d60ce81b489cb 0x15fa280c1870a01 0x40c444454385ce 0x24b6112892c9113)) (q (w 0x2122499c5171265 0x179c0014849833a 0xe2f080028bcf 0x85a2f0c635042d) (w 0x18ec10b46358c6e 0x18de32c830c842f 0xfda186c65b0619 0x19e41fb463b8cee))))) (q (q (q (q (w 0x196e33e83f68cb3 0xfda33bc67f07ed 0x1a0c20743f78d02 0x19e63498484881f) (w 0x1392242c6950909 0x1b042bb44e58d52 0x15de36185768cfb 0x18da33cc6db0cf1)) (q (w 0x1b4420746378da2 0x19f6368867c881f 0x185a300c6bd0c01 0x1a9424246178d4a) (w 0x188e3368622890b 0x1782186c66d0619 0x1b2431d45e18d92 0xe36580028c77))) (q (q (w 0x196231ac6cb0c69 0x1b1430246598d96 0x189e36286268c0b 0x19ba317c6c50c5d) (w 0x1b14338466d8d8a 0x85e35b82168cdf 0x182232dc6b70cb5 0x1a6c30d46098d36)) (q (w 0x19c634d86728c37 0x19da2f3c69b0bcd 0x197c2ff46738d36 0x18ae32f862a8bff) (w 0x182a30ec65f0c39 0x1d5c1ff460b8cbe 0x13960d184e48cbf 0x2a33bc73b0015)))) (q (q (q (w 0x1d2c005467f8ea6 0x1a0e3a3800a8d03 0x2a349c75f0015 0x1d3400546958ec6) (w 0x1a963a1800a8d37 0x2a354c7550015 0x1d3c00546b78e02 0x1b0639f800a8d7b)) (q (w 0x1b0e2d6854d07fd 0x1b0c362c4bf07fd 0x12742cc851d0a62 0x1b261d4800a8d87) (w 0x1932365c49d08ea 0x6b4326c299052e 0xfb2368c2a90546 0x1d5e23486db874e))) (q (q (w 0x2a4e8c81f07fd 0x43c45749d3821e 0x14b4232856893ab 0x1e1c1dc878e93af) (w 0x22c225840e93b3 0xe7e2918495073e 0x103e25f845909ad 0x1412225c10f0d81)) (q (w 0xa824edc54703ca 0xd641c949dd916a 0x278601482ae93bf 0x89a496c2b1125a) (w 0x1792143c28704fa 0x12cc45d49e381f6 0x4ee068813a9177 0x133a4f2c0db0241)))))) (q (q (q (q (q (w 0xa7415f49e790e2 0x133a07dc0fb13d3 0xd8c3d849eb8966 0x122c4f549ed86b6) (w 0x27be06a85e693d7 0xffa4f8c1d30581 0x1d406649f3904e 0x1a44db49f5811e)) (q (w 0x27de1b18390936f 0x20824f1c0ff13c5 0x27e628a851b0b22 0x164a4fdc51b0b1d) (w 0xea41f649fd8b0e 0x27d44db88ae93ff 0x93c12885a69403 0x27de2e189f69407))) (q (q (w 0x18ee228863b0d09 0x16c2342c2d70561 0xd742d84a0586de 0x14544fd4a078b86) (w 0x28262a3857093f7 0xd52505c4451289 0x145c2d24a0d8a66 0x162c2d44a0f8a36)) (q (w 0x151c2d94a11868a 0x134c21285a49427 0xd141bc4a158972 0x2866015800a942f) (w 0x25a250dc0610241 0x8bc2cb496980a2 0x287e2a385b4943b 0x2862510c5470a11)))) (q (q (q (w 0x1f041ff4a19834a 0x2896299859a9447 0x11740644a278662 0x16e42ce4a29815a) (w 0x170c1b185b09457 0x19cc3598528945b 0x28c635d83a0945f 0x28361c88a0d0ae5)) (q (w 0x18f2519c5470a09 0x141251ac26d04e2 0x28e62a58a3783d6 0xffa51dc5b9144d) (w 0xd6c1c64a3d8fe2 0x19ac50b4a3f85ae 0x198442a85a89483 0x28060ba8a009487))) (q (q (w 0x24321a8c65d06a1 0xde232ec6631086 0x290c1bc4a458cd6 0x284650888a49487) (w 0x291e4b5866506f1 0x2034524c5130fc5 0x29364b681209497 0x20fc42a895b057d)) (q (w 0xa241ab85ae92b7 0x3cc3424a4f8b86 0x129c4e84685864a 0x210642082c294a3) (w 0xe42529c50f102d 0x283252ac2910302 0x173c148846d0302 0x293c2a388ce941b))))) (q (q (q (q (w 0x31a52bc5c30a8e 0x27420b1c0cd02c6 0x11844e84a598a92 0x5d40624a5b88aa) (w 0x2976056845d095a 0x20d2472c8e51219 0xc7c51249e793ce 0x144c3d24a5f844e)) (q (w 0x298e28987e694c3 0x16f4532c5470b59 0x2456249891494cf 0x2512491c92306f1) (w 0x1422534c4b90966 0x133a461c5491186 0x10dc2da4a6b9106 0x29b622684d48b6b))) (q (q (w 0x89a537c493099d 0xaba144c28904fe 0x289c1ab4a71834a 0x29ce177857e944f) (w 0x29d609086a109a5 0x29de330883f057d 0x245453cc3790aea 0x29f64a5837e94f7)) (q (w 0xfaa434c86906fd 0xd244ad4a7f80d2 0x140c13181f092b7 0x25ac4ae4a818a0e) (w 0x1a423683ea92bb 0x1eec28787bc9507 0x256c330837c950b 0x27841584a878692)))) (q (q (q (w 0x133c43885a493c3 0x2a2e2c185a49513 0xa0411383690b5d 0x153448f4a8d8516) (w 0x2a4604b815c951f 0x2a4e29884a70b31 0x153c54ac3710b5d 0x2a661b589ac952f)) (q (w 0x2a6e07989490561 0x2a763f989790f41 0x15c254fc0a70185 0x17c43f94a8d951a) (w 0x2c1e38a3c9543 0x143c3f6474d8e9a 0xfac01e88c31547 0x1a6c51e874d08aa))) (q (q (w 0x121c23a83a30752 0x19741be474d87a6 0x3cc3a688ec8cbb 0x160c48a872b0e72) (w 0x1edc54e83490fd6 0x1ce63fa8aa10fee 0x1ce639c86ff0fe5 0x1ce43a6c2ef0af5)) (q (w 0x1fcc39c85d50fe6 0x105e20b83b28e73 0xf6a461c1e70411 0x75c15e43db876a) (w 0x76416042bd868e 0x18e42f389e3153b 0x6c0644aa18c7a 0x151c2b64aa58196))))))) (q (q (q (q (q (q (w 0x2aa6139837e954f 0x168c28188790a09 0x2ab61d381c89557 0x134a557c5d50b01) (w 0x6c0504ab1889e 0x4d200dc0c90196 0x1b72559c07901d6 0x10d41e84ab58cfa)) (q (w 0x2ae62e68598956f 0x166255dc49d08e9 0xa244ef4abd8a56 0x269e4d3831b1392) (w 0x26ca4efc547149d 0xf409849b3807a 0x124c3be4a4f85a2 0x133c437847a957f))) (q (q (w 0x160c47d86dc90df 0x269a47dc493106a 0x1c409a49a78b9e 0x172e2e5857c9583) (w 0x2a561c5c70af9 0x42c0994ac580da 0x2b26032817b158f 0x2b2e1ca8357071d)) (q (w 0x2b36097803b0269 0x229a556c3a91559 0x21142cb48a78b86 0x2b3e04a80cc908b) (w 0x2b4629781c309e1 0x2b4e28181230a09 0x2b5607280710255 0x19da4dcc2651371)))) (q (q (q (w 0x2ab423a4ad78222 0x2b6607a8676955b 0x258a56dc1ef0a0d 0xee423f49c5938a) (w 0x2b7e12d81f295bb 0x2b8624484b110dd 0x137a571ca1d06fd 0x40c23e4ae588d2)) (q (w 0x12dc1a4884e95cf 0x2bae29e8ad295d3 0x11d2576c54f0b65 0x1372577c0f10752) (w 0x2bce2e68af188de 0x140a57ac0710259 0x2be62a98af7878a 0x2bd257dc0b302dd))) (q (q (w 0x12fc2d94af581ca 0x22f257fc54d15fb 0x9040e348bd8b82 0x2bee2608afa9603) (w 0x2c0e2a684c50b65 0x213a582c4ab0b3d 0xe640818903096e 0x2c2617d8580960f)) (q (w 0x1f5a46cc17b11b1 0x29dc1bc4b0b8be2 0x2c3e13a837c961b 0x223a588c3130b61) (w 0x160c55a888f8b06 0x2c4e2e98578956b 0x160c1cd82950aed 0x2c5624d84748aef))))) (q (q (q (q (w 0x15e258bc2ef0f09 0x1bfc3ea4b198baa 0x2c7629584f09637 0x47a58fc539038d) (w 0x2c5c3d94b2180ba 0x2c1c34783490aee 0x2b9a2bbc39915ce 0x12dc4474b078732)) (q (w 0x2c8e14a82a2962f 0xfb2592c3a307c5 0x127c26e4b2788aa 0x2cae26184dc9653) (w 0x4b2596c3a708e9 0x130426c4b2f81f2 0x2cce20a85989663 0x1f4a59ac19709bd))) (q (q (w 0xd2415f4b379626 0x2cee0818b39852a 0x2cca59ec5c90af1 0xbd42be4b338826) (w 0x2cfe41e84788afb 0x2ad25a0c8730b55 0x2cdc3e6839b096e 0x1f2c585879d052a)) (q (w 0x2c1c2fa870a956b 0x12dc44786df0d1a 0x2ad43c285f10fae 0x1e743e58b370f9a) (w 0x15dc2c04ab59636 0x1f2c59b87cd0f3a 0x1f5c55a87b30baa 0x1c2a2bbcb1b0be2)))) (q (q (q (w 0x1ecc2ea85771612 0x7542f74577956a 0x1e7604b80cc8bdf 0xbfc2bf47cd88ce) (w 0x2c1e22a8570956b 0xf8a2bbc5770fa5 0x3ac0984b09874e 0x13cc58084ee9617)) (q (w 0x2c6e23483ec9603 0x228a527c10f149d 0x16e42cc48a38b9a 0x1b642bb4b378a56) (w 0xdbc16a4b438fa6 0xfe422c8a8e968b 0xda418a4a8f8b82 0xa041138949168f))) (q (q (w 0x9ec2b54b498516 0x2d2e2d083210a96 0xfb421b803f07a1 0x120c1fb4b4d87c6) (w 0xd3c4524b4f8816 0xac0e34b51869a 0x2d56277823d16a7 0x27025abc2e70b01)) (q (w 0x3cc15949c188ae 0xc4c0a04b5985ba 0x2d761b685ae96b7 0x2d7e41e810308f5) (w 0x1664122830f044d 0x19341514b618b3a 0x22a608588a88c9b 0x6d25adcb5b02d5)))))) (q (q (q (q (q (w 0x179c313810713e2 0x165a5b1c63d0c72 0x210c45682a10466 0x2d9e21083c296cb) (w 0xa825b4c4b708f5 0x246a0cec19d0342 0x291c08d4b6b8926 0x2db64bc8758948f)) (q (w 0x2dbe23781950195 0x16025b8c05b0241 0x151c2d74b738b92 0x17c4471876096eb) (w 0x2db43a081a1033e 0x169a0cfc2ef0e8a 0x15fa329c3490ca6 0x12dc2d2419f833e))) (q (q (w 0x124c26a47418b06 0x2db622784d48e8b 0x2dde2e185471269 0xe541638357128d) (w 0x67c3ac4acb9596 0x2de621b83ce833f 0xbe45574b7b8a0a 0x2c1e2a68b06955f)) (q (w 0x17c43b085830d7d 0x67432281a30342 0x6760cf873d0eb2 0xf8a0cfc5471555) (w 0x1d720d0c3b50886 0x4b20cec19d0dfe 0x10c427041a38106 0x6760ce87588d7f)))) (q (q (q (w 0x15ca39ec4211205 0x25023acc53108ca 0x2d0c385475d8a7a 0x13961cd84e48e17) (w 0x2dd23b0c2dd1389 0x170420749418b72 0x271628a8b4e881f 0x1b0a1fec3fd151d)) (q (w 0x170c56546c38b82 0x289e2e18a26951f 0x295a52ec3f914b9 0x20437c43fb87f6) (w 0x36c4f740818ef6 0x6cc15240db833a 0x295e2e08af093df 0x11f2565c83d08f5))) (q (q (w 0x2d0e1dc8af181fa 0x11ea5a7c1030239 0xee423e4b7d81fa 0x41414e82c096ff) (w 0x3a60748ac0853b 0x12a560c1970269 0xf361338551079a 0x137226dc6bf09b5)) (q (w 0xdda2a8c4650946 0xd2414a86bf94ee 0x162425d85a494ef 0x12ec25e88a49703) (w 0x16ec5024b83833a 0x134c20284ce8b77 0x24ee0ce893a880b 0x1b42499c19d1265))))) (q (q (q (q (w 0x6742ee46d1833a 0xe0ce80028bbb 0x17922f4c19d0bd1 0x6742f345e5833a) (w 0x18f60ce863c8bcf 0x18e231fc19d0c7d 0x6742f04639833a 0x18d60ce86348bc3)) (q (w 0x284210bc19d042d 0x6744524a11833a 0x28d60ce8a34914b 0x2a824f1c19d13c5) (w 0x6745a84aa1833a 0x19360ce864c96a3 0x22920cec19d16c5 0x171c5ab4b63888a))) (q (q (w 0x2e1e07288ae970b 0x76a5c4c40507ed 0x1a5a318c5e70c62 0x9cc45246978cb6) (w 0x6bc3b74b8b8c76 0x29143714b8d8fd6 0x90411a856c948b 0x18c2ee85f6971f)) (q (w 0x6d42f386288bef 0x2e4e3ff83fe9723 0x28d25cac5e907ed 0x2e5e1bc837f0686) (w 0x81a5ccc50f0e29 0x2e425cdc20d003e 0x2e4615082a30032 0xaba306c0030c19)))) (q (q (q (w 0x12c44a24b9d85b2 0xb9c1674b9f896a 0xea407584749743 0xa5408182be9747) (w 0x2e9e07682b0974b 0x2ea628280490a05 0x19bc1e14bab8a3e 0x1d345a94bad928a)) (q (w 0x87c2ea84ef09e2 0x1d36405881f0a3a 0x1d345d7c50f0ef1 0x2b060758ac08e9b) (w 0x24823a6c28d0e99 0x13825d8c58105c6 0x175c5d84bb38332 0x14145d58ad30ffe))) (q (q (w 0x207c3a688150a3e 0x2eae5698b928e9b 0x2d4e2788b5309dd 0xb25d8c51d043e) (w 0x11ea5dac08f0762 0x11bc2b44bb7820a 0x147c56987ff0ba6 0x127c26c4bb98a3a)) (q (w 0xa4c5dc881e9777 0x87e3a68223043e 0x88e25b8103150d 0xa4e25b8ae908fd) (w 0x207a543c2db12cd 0x2ee628f87ff15a6 0x207c28281fd1349 0x7f65dc821f0a3e))))))))) (q (q (q (q (q (q (q (q (w 0x207a10fc3471149 0x20f44174bb98be2 0x5640118156977b 0x56644383768047) (w 0x1e4c53b81030fe1 0x1d343e087ab04d6 0x2f062e987fe977f 0x209c2a1897d177d)) (q (w 0x1c625dfc81f1772 0x2efe40f8bbf0e62 0x2f0e1a485430f55 0x174c3ff82230fe1) (w 0x143c40542238af2 0x1de40fe88150fff 0xbd41118718978b 0x9ac5e28bb10afe))) (q (q (w 0x1ffa111c74d0f82 0x1de40fe88151762 0x15fc11187ab05ba 0xb520fec81f177e) (w 0x209a111c34101f2 0x245a0fec1fd1772 0xba42bd474d86de 0x245e28e84f08fff)) (q (w 0x147c28e81fd0ad5 0x14764628ba483fb 0x11ea5dcc5d503f9 0x12dc0818ae995d2) (w 0x754493894c977f 0xbd43d587790f26 0x20542bf82e905fa 0x1f040fe851f15a6)))) (q (q (q (w 0x1de60fe8bc11772 0x2ba24a6c83d16fd 0x16f40fe4ae9896e 0x1eac1738bae978b) (w 0x1de438c857f177e 0x2f144138ad3102a 0x147e5dc87c10a3e 0x1fc240ac4891265)) (q (w 0x2efc3f8451f8a3e 0x2ee43e082dd0f56 0x209c2bf87790e32 0xa543a84719978a) (w 0x2ec417387ab1786 0x245c0d487190f26 0x2ee43e0851f1016 0x2f045e288270afe))) (q (q (w 0x12dc26641fd83fa 0x1c66073812e8a3f 0xdfa3bcca6b06fd 0x213c23d4793949a) (w 0xd243e0c1030f57 0x202e0d782a08fe3 0xa82413c89106ed 0x14fc2d2484f852e)) (q (w 0x178435849178972 0x29ae2f38a348d63 0x17925d7c0570bcd 0x17a25d8c63903a6) (w 0x16425dcc0fd0202 0xd45734bc18b0e 0x2f1631a862c9787 0x76a5e3c34106f1))))) (q (q (q (q (w 0xd1431e4bc5978a 0x3c41644bc98696 0x2f3624381569797 0x1792536c48f14d9) (w 0xd0c31c4bcf820e 0x177430180e297a3 0x24140fb82a08bbb 0x19ac32b85f306ee)) (q (w 0x6260c487188c07 0x16ea0fec1fd103d 0x10a454545bb8986 0x295a38cc4bd08f2) (w 0x17042d9481f8986 0x295e2a384c306de 0xaa25e9c5250b21 0xb844dd4bd58362))) (q (q (w 0x2f5e0d582a89377 0x21225ecc58907ed 0x21260d782950356 0x140a5edc0a70095) (w 0x19cc2724bdd8a8e 0x2272272c3b70772 0x95c0524bdf8316 0x95e2ba858e814b)) (q (w 0x2f7a2e2c5c51655 0x4144f44b2b894a 0xf0e0ea83c293d3 0x89a1abc1fd06ad) (w 0x7f41aa422783fa 0x17ae0fe85ea86ab 0x24d2498c1fd1261 0x7f4190493583fa)))) (q (q (q (w 0x25260fe89488643 0xc62163c1fd058d 0x7f448f431983fa 0x214e0fe8852923f) (w 0x270a1b6c1fd06d9 0x7f44e449c383fa 0xc7e0fe831e9393 0xa1a1ffc1fd07fd)) (q (w 0x7f4362428783fa 0x28360fe8a0c8d8b 0x2a6a52fc1fd14bd 0x7f41444a9b83fa) (w 0x2a360fe8a8c8513 0x289a547c1fd151d 0x7f44ef4a2783fa 0x269e0fe89a693bf))) (q (q (w 0x2d82487c1fd121d 0x7f45ae4b6183fa 0x2d2e0fe8b4a96bb 0x2dda5a4c1fd1691) (w 0x33c30641fd83fa 0x444169460d8e16 0x2f7e1a3863c96ef 0x2bb25f0c53d0ae1)) (q (w 0x2f8e18f8aed86e2 0x5ba1b8c371044d 0x2d6e08580b116b6 0xa8201ac03508f9) (w 0x11f25f2c5930aea 0x6941594be78776 0x5cc0bf872c97d3 0x5cc0bd86e497d7)))))) (q (q (q (q (q (w 0x16e45f18a2a8dcb 0x2fb605580c297c7 0x89a5f7c04f023d 0x5740ab8095027e) (w 0x18940da4bf18642 0x2e760df8b9c8c4b 0x2fce1b58365044d 0xb3a5fac1b10541)) (q (w 0x222607c888913da 0x76a1a9c353044d 0xa744f481db84a6 0xd4e1ac835284a7) (w 0x13724f6c2330541 0x2fe62e68bf788b2 0x89a487c5d9121d 0xdda5fdcbf3126e))) (q (q (w 0x4444574a039406 0x2dee5bd850697fb 0x14125ffc10b115d 0x2d1c1134c018a96) (w 0x300e081811a968f 0x2fe2602c4c113a1 0xf44574bf98982 0x30262e68abc980f)) (q (w 0x217a605c25d02dd 0x264a42fc06b0216 0x14945c14c0d877a 0x304612a85a6981f) (w 0x47a609c509102d 0x128c4e8495d92ba 0x305625f89d08947 0x24d260bc4c513a1)))) (q (q (q (w 0x306618c83290a9e 0x472501c34b1405 0x10bc1e84c1b80a6 0x142260ec3e907da) (w 0x2fcc5d04c1f8a7a 0x308608586a49743 0xdfa611c10b0d29 0x46a612c4d51106)) (q (w 0x73c1604c2792a6 0x1ac635885289853 0x274249bc369126d 0x215c58b4c2b88b2) (w 0xdac16a4857921a 0x30be23284e0985b 0x2322618ca4d06f1 0x69c10348c986de))) (q (q (w 0xef45ca4c33834a 0xed460f4c358782 0x30de05680ca983f 0x184c34580350239) (w 0x10cc4e840358202 0x7641e085de9873 0x142e1e7850a9877 0x2a525efc34317bd)) (q (w 0x2fcc16a45558aaa 0x12dc502882a952b 0x5d40614c3d895e 0x31060d28b1c987f) (w 0x11ea424c1ad1091 0x41c61d49299252 0x74c1dd85de9877 0x73c1da85de83a7))))) (q (q (q (q (w 0xf3a2efc5050a06 0x10fc1b94c438086 0x2a0221dc5570876 0x11b45f0443f96f2) (w 0x2f5c36845578522 0x2de62a485088da3 0x4725f0c53306ad 0x2bc1134c4592a6)) (q (w 0x312620f89d0988f 0x151c4a08be10ad5 0x144c4064be193be 0x313603688ae9897) (w 0x313e1d581c509e5 0x22da022c0450a0d 0xaa245bc74b0106 0xf145bc4c5192a6))) (q (q (w 0x151c2a489f296f3 0x31561b4822698a7 0x315e29982370ad5 0x263262cc28111a9) (w 0x26c4e84c5b876a 0x1e46264c5d82ba 0x2bde2a48af6989b 0xc8419a854f16b9)) (q (w 0x2596448896496bb 0x317e1a488e306f2 0x13c2630cc171409 0x307a631cb53046a) (w 0xda41b84c1f839e 0x17be1dc85ee86e3 0x20ea632c50f1035 0x130426b4c67876a)))) (q (q (q (w 0x31a65f982ce89af 0x4ca635c44709a5 0xba44e54c6d821a 0x31be3398bc89397) (w 0x29d2638c051023d 0x15541904c7380c2 0xa5c4524c758b3a 0x30b60f58c2c98ef)) (q (w 0xa823c9c0610f25 0x259448c4c798356 0x31ee03288ae92cb 0x142a0e9c10703a5) (w 0x2ce05980af04ce 0x1d62133c10d1841 0x173459547598b9a 0x207e0c1881e9657))) (q (q (w 0x243a5a3c949168d 0x16e45ae490f8322 0x17ae5f485ea96bb 0x13925d6c3991759) (w 0x154c21d439b8736 0x13961cc8c348877 0xf32059c2610165 0xae444443cd8a96)) (q (w 0x600082529113 0x24ea129c5c31831 0x14641cd493b941e 0x98e13183cc8737) (w 0x94a1e6c5a31111 0x1845a74253865a 0xda61b48a5e8a33 0x482444c3210b39))))))) (q (q (q (q (q (q (w 0x23c5fe4a5f80ba 0x2fa65768888969f 0x1dea60cc06d07d5 0x26d45fd4a1b9436) (w 0x130c5f149b597e6 0x15541b4894097c7 0x154c4e043698b72 0x193c3084555898a)) (q (w 0x270601788ae8c9f 0xde24d3c2e1134d 0x16c4ae496592ca 0x24e40ba86f892bb) (w 0x1a44243861902ba 0x28ca610c47b10de 0x2aaa61ac94104be 0x116c26e4aab8aa6))) (q (q (w 0x302e605837288b7 0x31f60bc8c0509b9 0x20f44b58bc3023d 0x166a63fc6610cca) (w 0x151c1b6853318ae 0x2cc22cdc5b91282 0x2d54278445388a6 0x2d562108bac9663)) (q (w 0x26a641e89a91205 0x310429584a51695 0x44434a44a58b9a 0x315e18f859c9883) (w 0x32060d38a330ec5 0x20ac641c94f0af1 0x321e37f8800990b 0x22043388b6709a5)))) (q (q (q (w 0xaa4114864b1792 0x20340d78c6912ca 0x207418487950ef6 0x1dea338c37509ee) (w 0x48437f89a39346 0x2d9e348866b0c32 0x3e408086ff0ce1 0x12dc5b3847b1206)) (q (w 0xde4111811a8ce3 0x32141e986708447 0x482338c58d0b36 0x22b430b86631346) (w 0x20340d782a90c96 0x321c59e87950ef6 0x1bfc3ad46718ce2 0x2d9e37f871a9347))) (q (q (w 0x1912338c9a30ce2 0x22240f582a91352 0x27ac5aa4c858956 0xd4481840509a6) (w 0x192c456883d1102 0x321439482a90c8a 0x6bc3f084b709ee 0xd63c3876d0fba)) (q (w 0x12dc1eb83d91341 0x240c1ea84d287af 0x184430c883d0d4e 0xd425b83d70242) (w 0x1dea01ac59b1332 0xd42e383d59496 0xf5e2bc87e2806b 0x184c0d788ad0551))))) (q (q (q (q (w 0x15e450d877b101a 0x286e2bc87949343 0x20021ebc3d71342 0xf5c2e389a18b9a) (w 0x1d2a01ac671006a 0xd439d87530a26 0x144c38640358ce2 0x19c401a87030e26)) (q (w 0x1eb417f8ac2806b 0x46a01ac375006a 0x309c15243d7909a 0x24ea338c29901fa) (w 0x3f41eb474b942a 0x20e641c811a909b 0x2f5415481b30c99 0x292e5e483788c9b))) (q (q (w 0x16ac202844518dd 0x215425b8b8118e6 0x48430c86a70c22 0x1d746394ac380c2) (w 0x318c41584b71586 0x1f4c40e852b0b36 0x184c4568bd70eb6 0x21f43f180610242)) (q (w 0x2cc4451459b8f5a 0x200424e875d8a56 0xd601a86ff0b36 0xd601a86ff0ef5) (w 0x2d9c01a86ff0f29 0x21544b882a4806b 0x166e353869d0be6 0xf24088806917b5)))) (q (q (q (w 0x144c3dd48a383de 0x166c2ab86f892e3 0x6bc53a84d300b6 0x166e2a585708aaf) (w 0x1be450682911392 0x155c2218c5116e2 0x1d6c3f18be11056 0x155e28981af187a)) (q (w 0x318c2b583ad14b1 0x203252cc52b09de 0x1c6c3ca8a590aae 0xa423a45578ef6) (w 0x2b0e1d8898114b3 0xd43e185cf0aad 0x166a2abc6ff0f5a 0x22742ce89c90712))) (q (q (w 0x29242e8849d08d2 0x1dec3ad875d101a 0x155c3e18801093a 0x167a01ac0350dfe) (w 0xe2663483210a66 0x134a2abc1a705a1 0x155c634459b8e7a 0x2cc6056816e8e7b)) (q (w 0x10c40654b558982 0x2f5e056816f16cf 0x81c5cd82410399 0x20ac25b89649737) (w 0x3e416a834106de 0x20aa5f0c7c303ca 0x85c1a84c2796d2 0x20f44ed8c26842f)))))) (q (q (q (q (q (w 0x2e145f0811b0c22 0x9741134351806a 0xde41a082d493b7 0xd442a18800970b) (w 0x150c3ca4351806a 0x1eb21a8c03506a2 0x2d5a1a8c3510dfe 0x9142cc45c98b92)) (q (w 0x1d6c0f2859d152a 0x3e424e82458b92 0x22740b2886a97c3 0x20f45f3864c984f) (w 0x18441a5880d115a 0x46c5238c090c26 0x20741228c270fc6 0x1e543e1849d0fa6))) (q (q (w 0x17242dd882b17c2 0x17260268a4c848b 0x1eb2122c5cd0489 0xd41a88245167a) (w 0xb7c1ad82cc848b 0xbe42e5435183ca 0xd412283510f5a 0xd460e08980848b)) (q (w 0x2ae22e5c4110765 0x9bc1be4a478a62 0x2ae614b82a2949b 0x91438385430e35) (w 0x8ac1bf4035806a 0x22b459142458552 0xd45f0cc030c26 0x309e2558c7497cf)))) (q (q (q (w 0x1e6261ec4b716bd 0x46c3088c3d10ee 0x2f9c3ca8b3d0f16 0xa2201ac0350206) (w 0xd438d431b8636 0xd42e38579006b 0x2f9e2898712806b 0x7940f088890e49)) (q (w 0x28e44444c63834e 0x1d3c3968a398956 0x2fe41ff472d8f46 0x12742cc853102f2) (w 0x1cb401a80dd0e66 0x2bca396c03501ba 0xeb41ff4af38306 0x31a60f782d297f3))) (q (q (w 0x2e6a637c1eb1111 0x318c2958b9b84f6 0xc0c2558b4b1112 0x1cca631c7430e4a) (w 0x374631875b1472 0xcd439e4a39806a 0xcd6565859d01f2 0x15c2631c1a718dd)) (q (w 0x134c22182cd04ba 0x22242a583350d3a 0x1d6c39984ab18c6 0x37451c83090f5a) (w 0x97639684b7006a 0xcd602983bb1075 0x167a396c9a104b9 0x300428283210ab6))))) (q (q (q (q (w 0x7943ad87330956 0x30824d0c0dd0f5a 0xc8407c8bfd004e 0x11d43ad8a990712) (w 0x34c399877b0956 0x26843d684b701ba 0x97439689a10612 0x12ac2ce425d806a)) (q (w 0xe26399832d865a 0x173c12e803501ba 0x404638425d84ba 0xcd608083348e5b) (w 0x2e6a12ec25d0f29 0x12944448b4b03c2 0x40c5b444a58b9a 0x28e66158c7c9343))) (q (q (w 0x1dec3ae880b1019 0x1a3c4d08801094a 0x2ce43288655115a 0x1d6c39987c30956) (w 0x1e54081829501ba 0x97415c80350606 0x6bc0d5819c84bb 0x3742e78388833b)) (q (w 0x9763ca825d006a 0x2a181c4b712fd 0xf241d483a30cbe 0xe261f583ed078a) (w 0x141c4d981a70015 0xe2423a802107ba 0x97637f825c894b 0xdfc1bc83451469)))) (q (q (q (w 0x15dc14a819c8cbf 0x16e4613419d8572 0x9743ad882b0e66 0xd637f803501ba) (w 0x1314253c4a707fd 0x25045328a9716c2 0x9743cc873f0b72 0x840624035806a)) (q (w 0x177212ec3b3004e 0x5d45f843b38e16 0x134c4f58a0a8bbb 0xd438d475d880a) (w 0x25fe306847a806b 0x31201ac6ff0069 0x10cc28149a1814e 0x104421983fe9417))) (q (q (w 0x10ce08389f08823 0x136c4f8c46507fd 0x13862e6849d09c2 0x2d2e01a8a9982fe) (w 0xb3a518c63f1461 0x5f44d3435386a6 0x1bfc5a58800934f 0x5660ac880a9697)) (q (w 0x1f1a5cdc2951015 0x13ba5f8c71f05f6 0xbd43c14c21874e 0x3844f74c2785f6) (w 0x374458811a93df 0x318e14a81031163 0x2032637c5110fc5 0x3741eb4c718a1e)))))))) (q (q (q (q (q (q (q (w 0x2f5c263816e98eb 0x40c49c4bd78156 0x1be402e87e2990b 0x32265af8610990f) (w 0x374628cc510241 0x22c614a88b09917 0x1462614cc290a0d 0x1bf2646c4b71912)) (q (w 0x14343b94c8f80ba 0x324e0cf87549923 0x167264ac4c515d9 0xd8c5814c979392) (w 0x15762ae84dc9933 0x2e9264dc19709b5 0x116426b433f867e 0x2b9e1da8ae689af))) (q (q (w 0x73c3088509107a 0x21060818841023e 0x31565818c9518a9 0x32762678449173d) (w 0x135264fc6731469 0xdf2650c4490922 0x2b14096437d84da 0x2b400d4ac59746)) (q (w 0x2e8c42c8ac49947 0x2b1607384ab10b3 0x6a1bec34b06f9 0x241a00dc0c90486) (w 0x13ba121c4cf0682 0x3296295890797f2 0xaa2653c281044d 0x2edc1d94ca981a6)))) (q (q (q (w 0x32b603f83ec9957 0x19da538ca710e7d 0x32be0ba89f5136e 0x2e9a24cc6970931) (w 0x194095469785da 0x32ce02b8bb89963 0x260a4f2c05713c9 0x20f42cd4cb580ae)) (q (w 0x1b7c34689028b37 0x134c50a8421196f 0x9c41bf4421896e 0x169412c83a0942b) (w 0x11ec01c8bac9973 0x115c1ff403988f2 0xa045eb4bad88c6 0x32ee22483f68503))) (q (q (w 0x4c265ec0190765 0x4145e749d393a6 0xed423b8c28979f 0x2b160b98ac488ef) (w 0x30a606f80d70bd1 0x2fa222bc457186d 0xe9c1f34be98b72 0x33064c185e6997f)) (q (w 0x1c52661c0a70d29 0x13ec4814cc5806a 0x37411144fb9702 0x2e060d288e88447) (w 0xf8a523c49d148d 0xb52663c3ed007e 0x61444e4cc98222 0x179c5e78a9c913b))))) (q (q (q (q (w 0x2a761a18bdf0c72 0xffa665c0f50d6d 0x11fa666c45508c2 0x3022667c1010782) (w 0x23cc2824c09893a 0x25cc2f348f38a06 0x7bc664497381b6 0x334606783b29993)) (q (w 0x1f0a276c4ed0569 0x1e7a669c5c70b9e 0x17843204cd58a22 0x144c403464184ee) (w 0x203266cc51119af 0x40c1494cdb8a1a 0x33761a288a48527 0x202a1eac6ff07a9))) (q (q (w 0x1dc2443c37f110e 0x337e3fc87db0a26 0x33863bf83490ecd 0xa5413988b517e9) (w 0x162c1a685a8916b 0x18c40d982a099c7 0x24144f482bf020e 0x339614a86570be6)) (q (w 0xd745bac5c316e9 0x339e0c784dc86bb 0x2c2a459c0f51165 0x26e42b74b0b80f2) (w 0x33a62a485029373 0xbec3c1867b11b9 0x2ec217dc2f5022a 0x12341d9467b83a2)))) (q (q (q (w 0x2ec638585e5128a 0xa82675c5d31005 0xa5432b85f3033a 0x236206808c99db) (w 0x2dbc189828b044d 0x31645aa80ad02d6 0xb02189c19508b2 0x35c06f867b13c6)) (q (w 0xc5c144440d852a 0xc5e1ca88531386 0x16821cac04905a9 0x1f8a2d0c5330656) (w 0x8fc5a949c38a1a 0x4408d4b6f89e2 0xcc5ca4011823e 0x12d4008811f14da))) (q (q (w 0x25ac44080fb0586 0x1994334883f16be 0x40c57083790cc2 0x2b8c4fe86388067) (w 0x1afe5ef86be81f7 0x33be374807f0f0d 0x28ca195c32b06a9 0x25fa678cbdd0092)) (q (w 0x7144c0497f9956 0x33ce24483f69957 0x1a5267ac26f0c75 0x33de29e85470b4e) (w 0x6a42ba88f909e9 0xcfa27ac2a90546 0x2534308433f852a 0x253606e811b11f3)))))) (q (q (q (q (q (w 0x1d4267cc7390edd 0x33ee1a48295035e 0x19fa619c28d1865 0x643184cfd8a1e) (w 0x7dc1268037019e 0xddc59c89010546 0x1b8c33586570be6 0xd2414a892719ee)) (q (w 0x160c3a48009000e 0xbd44b347498eaa 0xba4133855692cf 0x99e00480070d4a) (w 0x1c45b8cfb0ced 0x143c33b45578012 0x1c286855705fa 0x6944b345578012))) (q (q (w 0x1d8c2ab8266916f 0x2445b86c10d06 0x1d7a2abc5f1000e 0x324c3b189a30e92) (w 0x1d540d3875b0a0a 0x1b04341855704ce 0x1c004875b116e 0x14142ad857884cf)) (q (w 0x155e0d284f1034e 0x1d2614a81d511c5 0x17c435286770ec6 0x2400386d90e62) (w 0x99c3a985570d52 0x1d6c45b86c10d06 0x99e38080070012 0x155e0d3800916f5)))) (q (q (q (w 0x26c23a9c1a509e1 0x68c18047558b72 0x192446541a3825e 0x117e24d845e8ebf) (w 0x22de39f82ed138d 0x259e39f832714e1 0x29c415980f30675 0x271e24f84748677)) (q (w 0xcea2ebc5d70af1 0x1cfc11281a50436 0x89614a8b0c8437 0x123c24484b51149) (w 0x13040bf8b5a8677 0x17642378bb28e7f 0x2d6e2af8ad294e3 0x35c0014b7b894a))) (q (q (w 0x210c4bb880a9767 0x210c5f24977915a 0xd0c19d4be5915a 0xde426a84d3049e) (w 0x6bc338433b86fe 0x14443f34c9381ae 0x33ee2fa879899ef 0x2e8267fc4951149)) (q (w 0x1f1a5d0c7631882 0x25f43cc4d018baa 0x144c3bf4d039056 0x12d41db883a9a0b) (w 0x112424784d49a0f 0x11041e38cf69a13 0x2b4c1ff881b0162 0x12bc2b1855b0a5a))))) (q (q (q (q (w 0x11c443784ef0d2a 0x158e081877f090e 0x2dfc40d8c5315a5 0x18408f8611107a) (w 0x11d455683ad0fce 0x1dfc0e181c50ac6 0x31922b1c7f70206 0x1dfc49787e716f6)) (q (w 0x11b437e492f9022 0x2ab6026805b07da 0x1a9c23e81a109a9 0x47c3088619107a) (w 0x121c2388a63155a 0x1dfc2b18811125e 0x1fdc16e87b10206 0x320a0d0c579055a))) (q (q (w 0x68438f45638b1a 0x340c2bf879919f6 0x2c4c40241a19056 0x68641581a1125f) (w 0x11d4596802b0395 0x2cb61d38b00955b 0xa655680290396 0x232556cb190f8d)) (q (w 0x30842fd81cb001a 0x1484136830b0bc2 0x16541bf8a1506f2 0x20942bc894f0b2e) (w 0x22b4331877f053e 0x52c0a385f30dae 0x6a4154864b0c42 0x23638f873701ba)))) (q (q (q (w 0x31022fdc1d512e9 0x5d4056816f13ea 0x15fc17f84cf095e 0xd0437e826b08da) (w 0x1a7c1bc859506fe 0x20b44f98be50cc6 0xdd404684ab0952 0x1dfc14f81a9155a)) (q (w 0x2362438b13100a 0x1cdc2558be51059 0x1840d484871916 0x1c7c04687e70efe) (w 0x327426a49759056 0x260c06b81010bca 0x184c34f8121023e 0x1f5c41287f712ea))) (q (q (w 0x1f9c3bf8061090e 0x2c4c402871f011a 0xac52c408d9056 0x9d40e781fa92eb) (w 0x57c37e82d50b2a 0x56c0ae817502c2 0x1f1c17f8c8b0e6e 0xa7c23985790baa)) (q (w 0x15fc580871f0efe 0x8f411f87e700c2 0x25d40e581c70052 0x1dfc14f81a9011a) (w 0x206a046c82b0e3e 0x2f9434f415b8a22 0x24044a9811e82bf 0x14b427741618206))))))) (q (q (q (q (q (q (w 0x8f6456890083f7 0x30e0bd8cc30185 0x1bf4061807f19ed 0x240445686630b2a) (w 0x2fe252cc7c70efe 0x198a094c1290876 0x30c37e8595047a 0x1ec43e3877f0252)) (q (w 0x13bc6118ad305d2 0x90411f8a591036 0x6a40e581c7046a 0xba43d88823053e) (w 0x16fc2ca40c38afe 0x5ec37e8129889e 0x2dfc23b881a8397 0x8d641f883d08fa))) (q (q (w 0x21bc11a86451201 0x72c5974235852a 0x33341f641cb846a 0x1f1c0e587e7046b) (w 0x1fdc24382e90f62 0xac4ba877f01d6 0x6a42bf80c3003e 0x1ec2061c92f1046)) (q (w 0x30c04641cb8db2 0x9cc5ef408d9056 0x234398882a8187 0x11de41e847c847b) (w 0x11144c945bf8c8a 0x193c08f492f896a 0xb12327c05303b2 0x75e08181d7068e)))) (q (q (q (w 0x1ec2162caad1055 0x22d42fb4a598a86 0x2f0c06b8a9d0a1a 0x40c0b0811b0022) (w 0x1f5c4128a59052a 0x22d641e883f03ea 0x445e180d70c61 0x40c0b0811b0582)) (q (w 0x1fdc45a8a59052a 0x20f441f81f50fae 0xdfc12788110352 0x22b430b866306f2) (w 0xb1438f86450c96 0x20ac0d0808d047a 0x6a44808a58916b 0x20ac0d0808d116a))) (q (q (w 0x2aa45bf8062916b 0x18c40018a9d0bf2 0x47c00880d71786 0xa5408182c10236) (w 0x185c322883d107e 0xde41bf824f0c96 0x209448088ad0cc6 0x6a43fb871f0fae)) (q (w 0x1ec411e82c503ea 0x22d40e081bb1742 0xe41581a1011a 0xffa022c0451501) (w 0x126c61740638952 0x68606e82a8811b 0x190c0808bef04ed 0x93c31e86350bce))))) (q (q (q (q (w 0x85a11ec37f06f2 0xb161bf8379049e 0x5560aa831102b9 0xaa2188c0e7138d) (w 0x37448c45f98456 0x10ac2d34631852a 0xdc42a8bb1111e 0x1254330801901b2)) (q (w 0xde43a88919161a 0x160c14a88e311da 0x2a318c3490c62 0xc4456681350042) (w 0xfe425647d78316 0x271e1d68b14916b 0x137c52cc45907fd 0x174c0bf808d0d8e))) (q (q (w 0x29e653c89228d8f 0x1cc402280470d81 0x104c1f6444b8896 0xffc1e783af1746) (w 0x49c0228ad3086e 0x1b1c3c5857f0db2 0x11622580050e62 0x27c2225c6ff0f2d)) (q (w 0x23f426646c788b2 0x27c618c83908f2f 0x286a556c5f10f29 0x24d250dc7950baa) (w 0x2c5618c83290a96 0x5dc429827f0631 0x12dc3e049319262 0x9fc4e489b08f83)))) (q (q (q (w 0x54e09f81529363 0x7ea597c143112d 0x14c2f24ba197f2 0x33c41e74bb180b2) (w 0x1b1c3c54bc397ba 0x308e1a485a69843 0x2292617c4871219 0x30bc3cc4c419062)) (q (w 0x135434f88430be2 0x112c6108443090e 0x173c4d84c218f2a 0x604055801a9363) (w 0x32e42d44c2f84fa 0x320e03289a08b53 0x1332549c5b91525 0x325a25cc4b9088a))) (q (q (w 0xf1c65f4c978b9e 0x3ac4ce4c9d80de 0x64c14880cc933b 0x22e607388b88327) (w 0x1e5465cc5f10f31 0x95612a863c997f 0x322661c5d90119 0xc644a140c9814e)) (q (w 0x284a13ec27d050e 0x9942d642878b86 0x9962dc85b116c2 0x2c3a4a1cbb11289) (w 0x160c5b54a138692 0x1df417e871c96c3 0x2ece06f8bb299f7 0x276a2cdc4b70b35)))))) (q (q (q (q (q (w 0x5a211bc30f046e 0xb5609f82d50082 0x16d200ac015072d 0x2b6a187c3cf086a) (w 0x2e042ab43978792 0x2fe40fd83fe8b6b 0x260400549db8a92 0x14140f7800b038a)) (q (w 0xb22dac9db0b6a 0x9b410b40ef81de 0x340e2a983fe93b7 0x13ca29cc539120d) (w 0x2c7e5fc8907163e 0xaa424380d316f5 0x1b8c36e85f317ca 0x174c38884b7106a))) (q (q (w 0x2d6e5ad83e296f7 0x165c12784071149 0x2b8c4fe837f06f2 0x343606e81209a17) (w 0x1792687c3f9098d 0x32c2688c9e50e5a 0x11bc6734cb18216 0x134c2448b6299cf)) (q (w 0xb025b1c405099e 0x2a2a0edc2bf03b6 0x274212cc83504b2 0xd2432e4d138936) (w 0x345613081f08cbb 0x332a64cc5c31931 0x60c5aa4ccb81da 0x28962dc8a2496ab)))) (q (q (q (w 0x2ed2196c5cf0659 0x145c5184bb581e2 0x26d60ba89b49463 0xc5a68bc5cf1579) (w 0xedc49743178bb2 0x9f60c6827c925f 0x19c24aec27512b9 0x1304189467181ae)) (q (w 0x85610a8cf48627 0x2e2a327c0ff0c9d 0x27ec07d4215842a 0x27ee4fd8d0a81f7) (w 0x2e2e08182950bbd 0x33d62ec819715c9 0x1362685c5150b21 0x16c25f5c4c917d6))) (q (q (w 0x146c2c84d1986da 0x146e5dc83f70a2a 0x1aec1fb84bb0b51 0x143c3fd4bd997b2) (w 0x120c2c94d1b8ff2 0x14d420e4d1d8b0a 0x40c437409b8136 0x14d628887da883b)) (q (w 0x7ec1ff83cb19d1 0x1e1c2e9857c83f7 0xd245228c229a3f 0x348e67585789a43) (w 0x14443f24d258992 0x34a6287880e9a4f 0x166a695c2dd0bd5 0x34b630886190d4e))))) (q (q (q (q (w 0x2a72697c3cf1501 0x151c5694a9d857a 0x28262e18a089a63 0x20a2699caf707fd) (w 0xbd44144d358afe 0x200c69288289a6f 0x349669b8d349007 0x32c2587c66b161d)) (q (w 0x1844194cb182f6 0x46c65981209067 0x9c42928a7c9967 0x34de23488bc9a6b) (w 0x91e123841b0a75 0x21aa20dc4b704b1 0xf2453f4d398b82 0x34ee14d8b0c94ff))) (q (q (w 0x11d263fc10318fd 0xa2c6534d3d875e 0x25be0bc896e994f 0x284a48fc437123d) (w 0x1a9a69fc6e30cd6 0x118c1ff4b0f961e 0xfb41f486e9085e 0x23a2231c04d00b6)) (q (w 0x7c47440298052 0x2efc65c4d419602 0x1e2c50d87830f02 0x350e2a187891626) (w 0xdf45e987191421 0x19ac421883d10aa 0x160c353869f0d3a 0x229452086e28e33)))) (q (q (q (w 0x21a45e94a419422 0x22441be486984e2 0x2f2452088351a8b 0x122438c84210ce6) (w 0x211c3c287910d9e 0x1e2c2c18869096e 0x112c50d87831626 0xdf4448841a8f0b)) (q (w 0x19a4440859a8f23 0x1e143c44a418cc2 0x1e1665f8d430eca 0x17c43cc898d0f11) (w 0xa24c6cb130f16 0xed44ec8b091842 0x2a2c29e8ad3131a 0x17c43cc84b710aa))) (q (q (w 0x112c6a187850f1a 0xa63c48b130f16 0x1e3c4c6c54915a5 0xeb43c383ff0a22) (w 0x34c2438475074e 0x184434e8121099e 0x17c43cc84b70052 0x350c3b287850f1a)) (q (w 0xa63c48b130f16 0x1843c383a708c5 0x1d943c2878d0052 0x3e424040299a86) (w 0x61c1f5812d076a 0x225c50986e908da 0x2454335868d0e46 0x2c5c1a486e30dbe)))))))))) (q (q (q (q (q (q (w 0x1e043cc8583096e 0x2c4c3c586d9155a 0x1c143c48a1b0f06 0x3092231c44b0052) (w 0x34fc58b44818926 0x1e2c6778cbf0e47 0x237450d87831626 0xa438288750f12)) (q (w 0x21d43c384630896 0x4b2231c0290e0a 0x225c3c786e5008a 0x17c43cc85ef0e46) (w 0x1e0c2258b130f16 0x1c1443a87891436 0x116231802911ba 0x1ba403880650d81))) (q (q (w 0x112c589878b0e46 0x21d43c48a1b0f06 0x32e4014870511ba 0xde2022c57f008a) (w 0xbec2bc44638692 0x2c4c3c580450afe 0xa622580290e0a 0x21fa022caab1785)) (q (w 0x176444e42fb8962 0x1b0604a899e8897 0x134a016c3a90059 0x27ec26a46e9888a) (w 0x2b8c16247058926 0x4427242c593fa 0xea460e476588fe 0x101c2c74781800a)))) (q (q (q (w 0x26da203c48f099a 0x1e522c7c29108da 0xd1c2f040298052 0x1e0e244886c8bc3) (w 0x2eea07fc0ff1835 0x2a923c2c4c302f2 0xa223c3c37f04d6 0xa3419389b1125a)) (q (w 0x1e2e2c188d28f13 0xa23c6c4bf17ed 0xc9c01442c7858e 0xa6c1a68636864f) (w 0x1f4180429b8b16 0x2f4231bc12d025e 0x182407189e9068e 0x640da86290c4e))) (q (q (w 0x169c2158a2e8c13 0xd7c18c4627906a 0x18a65d08a2286bf 0x24fa3c7c49b1a79) (w 0x15f40144125824a 0x1e560368ac68afb 0x2c523ccca730051 0x278c5344897870a)) (q (w 0x237628787dc913b 0x682496c9331461 0x644bf475f8ebe 0x226624d8898927f) (w 0xf1c1f1497f81da 0x7cc56f8bec933f 0xfdc5cf8c6a83e7 0x5b421e8168936f))))) (q (q (q (q (w 0xb5e16b802882d3 0xb4a4ecc2990cf9 0x14ea4f4c03d0076 0x1a14014453b8432) (w 0x7a405482688d0b 0x7a611982a88153 0x9fc1448319135d 0x4440b4427f82ee)) (q (w 0x32c5528151010e 0x26be22e80ad1452 0x1c72509c9750015 0x101424c4a1b9a4a) (w 0x205624788148933 0x29a62ad8549120d 0x174c3d18aab95a6 0x32dc3a04aad8af2))) (q (q (w 0x2b4c5348578958f 0x241e2ad890694d3 0x133a56fc6d90e39 0x15d42c8415f82be) (w 0x2f463248590962b 0x2fcc6648ac30d79 0xf2c1ff4bed8e9e 0xac1d686bd15b6)) (q (w 0x2fb429784ef09e2 0x11c42774adb9626 0x5d44d74bed8a5e 0x140c5c984ad078a) (w 0x2fcc296855b0aca 0x16543798bed16a6 0x121c48686d70cd6 0x1dc43dc880515b6)))) (q (q (q (w 0x1b642bc8b130e9e 0x266c0cf86ff1a46 0x150c5348aad0b6a 0x247423f474f955a) (w 0x26be3988706923b 0x1f5a534cb7d1a21 0xb8c38447d781ce 0x2c5415142e385d2)) (q (w 0xd661ac89ac955b 0x25124d6c9770db9 0x35c08b8bb1125e 0x121c22184a4822f) (w 0xa256dc4cf09a6 0xd6c5bb4b158e72 0x11542308b9296a7 0x14f44ca4bed8fb6))) (q (q (w 0x242a4cac37f0b22 0x242e53f86bd0752 0xaa424380d30949 0x165433188ad17ca) (w 0x1bfc675890b0de6 0x6bc3ed8bed0af2 0x1fe4289874f0ff2 0x266c3dc44a58e9e)) (q (w 0x1e8a252c7a3094a 0x129625287710a86 0x1294379c9790051 0x1082252cb130f46) (w 0x1d3c53044218e32 0x1c644d787668e33 0x1c6455787669217 0x19344468b62935f)))))) (q (q (q (q (q (w 0x22364b2834b068a 0xfdc5e48a4106f1 0x37c06b85e90bce 0xcd42c18847111a) (w 0x22363678489096e 0x166c26788470f05 0x160c25b87410836 0x1b5444086cd10aa)) (q (w 0x1ec23c1c88d17a6 0x13dc3c1888d9a62 0x1d3c3d287a90aee 0xbcc01484a51216) (w 0x1e6c38c87670afe 0x160c4464719935e 0x1c9238cc4a50e32 0x1c643d0488d96d6))) (q (q (w 0x7fc01e8d148e33 0xffc2a48b790882 0xe241f1857f0746 0x242e38c879f199a) (w 0x12dc23a848710fd 0x26bc00e800a935f 0x242c1da803f07ba 0x299c3d887430712)) (q (w 0x1e7c66684a50f42 0x14ec2b6401d8e32 0xf40ff892103e2 0x33342a48b790712) (w 0x15e42de8d0f098e 0x1294264874f0afe 0x7438c879f0b1a 0xfe37f87ae803b)))) (q (q (q (w 0x26b43a0401d803a 0xba438187130e1e 0xf7637d876e8713 0x14ee34f86dd0e95) (w 0x229406f83bf0bcd 0x213c1548d0b0c7a 0x122429d88ad1086 0x246c4348791108e)) (q (w 0x6bc25b85831926 0x10821ccc3990052 0x22b44278a3107e6 0x21a442385170a76) (w 0x1e440d78399158e 0xa42c1891b0912 0x22443a04399896e 0x1e44339886d0cbe))) (q (q (w 0x33c660865e877f 0x341c5208d2d18e6 0x123c24483bf088a 0x246c19a87cf1012) (w 0x12dc2c180290732 0x17544b843bf80c2 0x1da21f9c74f0af2 0x15e42ea83f30a86)) (q (w 0x2bdc03143f3803a 0x34c56d442195de 0x1bb4308869d16e2 0x1a0c0f788a31352) (w 0x1c9c21085430ed2 0x1edc25b801d16d6 0x171c3e28583094a 0x15e42ea83f30f6a))))) (w 0x7e7 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,93702598165064096694992915),(1,17047003262),(8,153933305790469),(10,1459208065542299657),(13,515044718533180521813973803150),(14,136904701296694),(17,8117414157133615939717),(20,1474612),(22,7416329789343385321605),(25,20771337609743961784390301034488209425),(26,1139537711398584407),(28,6936846558568276579038940359131208),(31,136901412487222),(32,113260906021007),(34,140204444541128),(49,14832746653),(64,1117003217700716560),(70,140752589529248),(77,8117504253867792375965),(82,1216014784571498502),(84,71938096854073946101915783),(89,127007016214671),(97,122105418783589787157012497),(100,7674638256168252833927),(109,14942159953224739758086),(116,6789217058628868120709),(119,59244043621148172366184581),(125,119697677108564913964982318),(127,10330505474288394600455),(139,144295842289559089481199881114190740627465),(145,1121523314164293729),(146,6789217054780443140229),(148,3579082721601907925009),(157,1270064574820999191),(169,6936818032816577216652),(170,5111711971772587458231506138464396),(172,30527775301251286213984297),(173,1144040757645615145),(175,4612122919274463797284),(176,3209981195944441618440),(177,7674638251220450508936),(180,932349587209011350),(196,869295893689606294),(201,7674714813513627435144),(206,421967749017621098016838501415330152333316),(207,17114800359),(208,1387137824704405529),(209,5030535291636561755090362555351188),(218,10773348923201055662084),(227,810742502202318980),(228,1026915284316102788),(229,1144051204818452534),(230,1026919682631049348),(233,3210062261838185570311),(235,255041944812201889348811350041),(237,767611684168060962188527058950),(244,1387168612170965012),(248,819750800968704134),(249,569503199117631917162293690502),(253,127008962543751),(254,77078319199902630703136940),(266,17614096561584327188257083269163991089),(267,38085074311363111413989420),(269,1135012671562997812),(271,17614096554156082120668585983862038572),(273,792366256702272364231193239577),(274,292768064330965014),(275,102266259734690),(282,13490487432),(283,105016045478050),(285,140753461969069),(286,3568500365629886830938179284745815317526233092),(289,7047228260386444394588),(290,11807303351597028188180),(291,138554371768461),(297,77077433585028865186873501),(298,14905469169393964777511),(299,1711436585126035507),(300,1720444885033271343),(302,564563529583925776382690467982),(305,8818444483375974645895),(306,1148557008100360354),(307,12886237208),(318,66498041319243261519470732),(319,8117436684477937197204),(320,628941246813422564797955842184),(323,1148544913472233662),(324,106115355779234),(329,38386973832966430800666649),(333,1878070867561734170),(334,1396163716931960851),(350,11437445232199360462895),(354,940931148571600694065830043702),(355,869298643609600052),(356,125908846542981),(362,510088727061914898414886371472),(363,106115288719412),(369,1121498024322269208),(381,436899747497435206),(385,1855552871975321687),(390,15975429841075831193626),(391,1148527869498474630),(392,123708212748441),(393,68009715035036669172654216),(394,104466222637213),(395,8301904129064598519968),(396,869298643609600157),(397,1139516821281841314),(399,1139514621721690274),(400,1139514621251829917),(403,139101174472756),(405,1139516821416157346),(406,16980123805),(410,423386198627786759),(411,1144045712428351662),(412,1135012671898681500),(413,479170744280076426255796122605867265089580),(414,1135011022027219100),(415,3210012722242485690388),(424,15369314437),(425,7121271975400181088406),(426,106115691282594),(427,1148524020670759074),(428,1040437629144195247),(430,140203236270263),(431,869299744127860893),(432,110511791480969),(436,1148557008704020642),(438,1148522920622260386),(440,140200551743650),(441,628940642424331266672850813070),(445,3579091732649453535280),(446,1441221704109383721),(452,2776753145477803976469764546016823957361434648),(458,896320791733518471),(459,127007083389063),(460,29910206080696112058903941812259725337),(461,30226798351064124178899015),(463,126035128835749417312296977),(464,1648378493358686254),(466,15369609417),(473,1033125766064871882756),(479,310367428837976574790508926923302337060889),(481,807160482324201356930176049158),(486,77075810226458299862294551),(490,139103523373224),(491,423386195406536724),(493,12101960372664677203976),(494,125355600560201),(505,9187518950044563062809),(507,15053020595190753755202),(509,1148544912331382946),(510,1148556458747240655),(511,1687756),(514,193520556818509),(515,114860939934234693262360653),(518,540419908405385789073630399235132445892629),(519,140202833838287),(520,16040730821),(523,1067478469435760772),(525,14093884498192760496175),(526,3579091739247999639577),(528,127007083176069),(537,11437373169107428777991),(541,72241841050086835198623894),(543,8818584108710466224262),(549,123709823721665),(553,1013430876330598560),(555,7637857366808617689224),(557,77379554490089513927573649),(559,1153045213423935648),(561,175930383802423),(571,227054990180374),(576,4612122911576070422557),(578,15827855906080555753498),(588,58488547095799759462933123253595029532),(593,1117016417478754461),(594,136904700592182),(595,16980353230),(604,12987079838376689000521),(619,140752589652175),(621,1153045214430617760),(624,16980385952),(626,262474421489161483201370275844),(630,8744788123567508594836),(634,114859317089171251877290004),(637,115465033918157287552933975),(640,7674552683927042113669),(645,8781690623862789947526),(652,84628017435285879810891796),(653,63140865323839464507713281792051175428),(654,3210026236889792946201),(655,12987079838376689066064),(660,1639370194458083372),(666,1008916274606768169),(668,125907907485869),(673,16711606441),(674,1648386740299874350),(680,9445746397714998100125),(682,9408879922918737887377),(683,15503786147),(684,1148524020133961878),(686,77380071066480321991770272),(689,16980582526),(699,1491011),(702,140754199715892),(711,905329638712156295),(714,175926222856209),(717,15238595941778422685775),(720,1153060607593291949),(724,115465919361883271307444302),(730,127008962437301),(733,140204712927415),(735,169880385536022),(738,9408852908468268966048),(740,176480810377236),(741,1026935627428962436),(747,16711950529),(750,76472675441733133644497041),(751,8781690558432116359190),(752,117571946960034927953240108),(753,140203706269883),(754,1787965337157812228),(755,1823994134176776196),(756,1842008532686258180),(757,828762948898046100),(758,1927609366165757972),(759,314467903397401870129397424169),(760,2089209),(761,3547445),(762,16711590041),(763,178283314408939000453610389508),(764,1387137825576951828),(765,11437445226701668032534),(767,3350799),(768,3481873),(769,130868618329266607427567657),(770,3252501),(772,3456759802112935742742340370331298469932892181),(773,3350805),(774,1992356458997481521156),(775,3252503),(778,1144006670839177256),(779,3514649),(780,3547417),(781,3318043),(782,3350811),(783,2629917),(784,3514653),(785,3547421),(786,14315123785353289572356),(787,4259615217133407014786686390476987362814967852),(788,125907907379264),(789,3350821),(791,3252519),(792,38388006936200202005422109),(793,1261048030589820950),(794,1769972931565568044),(795,5030513005693466192156705556693137),(796,1783483730447679532),(797,262470492148165809933201719312),(798,1819512527466643500),(799,1842030525603495980),(800,32038674262801896899411984),(803,76169411045734638519812244),(804,3121461),(806,762603104460553606615871422470),(807,3800358072196891090951),(809,11474446838077608960055),(811,3547447),(812,14499618272979467206722),(813,14794766178158820032578),(814,4686035995257544826928),(815,14906410433264178700329),(821,3547457),(822,3252549),(823,3252551),(824,391842307055493139),(825,14942340130748496445506),(826,3449161),(827,92367970402344),(828,15237560095721850101786),(829,2150098843603716459575852614696964),(830,229256362475570),(831,125353319235684),(832,109960156446792),(833,105562109935680),(834,106115154288692),(836,2398355982998929981462),(838,3449175),(839,3514711),(841,138547458769020),(842,139646970396798),(843,106115490029721),(845,8993669206),(848,2892057),(849,140754199961781),(850,100064551796790),(852,126452830863462),(853,3416421),(854,3449189),(855,3383655),(856,32947139744644019507281964),(859,83571877380120),(862,123154295980128),(863,1000287590675131504844381454358),(864,7674624745370176069774),(865,17114833121),(866,140202833862860),(867,1843409),(868,110514140364934),(869,9335065921724982919302),(871,572025878663102551),(872,762603103169222970812420751366),(876,16711606425),(877,125908041670792),(882,88520953921552),(884,1585320401457242185),(888,125907840311460),(889,16711606324),(895,2072825),(898,63145470000283397004500115044417675293),(901,548888),(913,314474552489409746191140593681),(918,1261055727171215367),(920,16711491737),(924,1026920227353051177),(926,101167352086678),(927,1013423726082072711),(928,14093884498193632993367),(930,1585335794821365789),(932,4685936901221664596009),(934,140754602959031),(935,136904701681718),(936,292768064196722724),(937,15839568035),(938,140204712960188),(939,125909182521480),(940,139103322087600),(942,8032705751221024315005589015511069),(943,38388006895661207014055961),(944,1121500773102297223),(946,465552803077886752121695516220810607116306),(956,436900847075991600),(960,126457327190149),(961,11602063208964359474606087427587538842157937238041),(962,140202833739933),(963,96721740135360661652807745),(964,9334921797192333533346),(965,38388006895661207953637405),(966,9445881507354093674656),(967,123708816654469),(969,2693517395128404353044),(970,905324690909896839),(971,4612235510914550038608),(972,16711688244),(974,62871706577752443885592712),(981,4685896380920115945494),(992,4685909891718998056985),(998,7563957791726800871560),(1003,1013411082101039257),(1016,4685896380920317272089),(1023,140754199961753),(1025,16912449632),(1029,1387164214124494889),(1034,2576175538225075449395465035399212),(1039,140202833838225),(1041,16711688345),(1043,210560839303216),(1047,1540287703718486089),(1048,1540287703919812687),(1049,29319919527911915526496276),(1050,1720444885033271358),(1051,1860038328989564950),(1052,3468379737509561810964),(1053,3468379737509561810952),(1054,3383639),(1055,3383607),(1056,71939609054679745840750600),(1057,3416445),(1058,563009333559525456),(1059,4612235513113774637133),(1060,421971238626495623837783361260723659489286),(1061,131401304367238),(1062,423386195406520339),(1063,169328750534692),(1064,9150274186628532019249),(1065,9445602263833815302304),(1066,3383679),(1067,38388006895682650913644599),(1068,8117472705028484702356),(1069,1387137825643929625),(1070,101715093749800),(1071,1013411082570768519),(1072,869295893421146248),(1073,55616233081574214498517032),(1074,3416349),(1075,136350247157824),(1076,4612235513111626752041),(1077,1153045214564942025),(1078,274854729019115366590001463342),(1079,436900847076171798),(1080,3137889),(1081,210562987049040),(1082,101715093651496),(1083,17114833145),(1084,1121523314164293758),(1085,140200082071702),(1086,16980418761),(1087,436900847076171846),(1088,3514721),(1089,2892097),(1090,176478126587984),(1091,3726535066005522481193),(1092,9445872497402972487837),(1093,101709120864280),(1094,55011880739633654970171446),(1095,14093884498192558989367),(1096,3137857),(1097,936859236566245509),(1098,7010469897823791005838),(1099,5192920850138506127530136230445213),(1100,123708817088660),(1101,1860020734655873062),(1102,21103644608692608973194863281422131204),(1103,756688860037414952),(1104,136349710721076),(1105,1040442027123286151),(1106,262470492037476332793191841836),(1107,1148524020201029785),(1108,707149264069918855),(1109,112713432350856),(1110,3416373),(1111,16644096132),(1112,247727118509875222),(1113,125906430894213),(1114,1135030266232430748),(1115,106113812078644),(1116,1013396238090027144),(1117,1720444883154198590),(1118,140202833739929),(1119,10478313637148706897932),(1120,869295894495019144),(1121,8523188488507969568903),(1122,20871389246),(1123,169882936098908),(1124,140204444147865),(1125,1711437685778554909),(1126,292760365736050696),(1127,140753461944496),(1128,112713432014996),(1129,37783433305389451108974621),(1130,7674638264415596716168),(1131,176480005865564),(1132,905307647808536721),(1133,38387896201690914952200230),(1134,1026930673116053545),(1135,11437553318590417354790),(1136,27649384510),(1137,571992890495352870),(1138,572025878327337022),(1139,76775054583194764662980750),(1140,15369576612),(1141,7416275693914409967640),(1142,572025878327337015),(1143,112713432334472),(1144,13758963848),(1145,130857387540680),(1146,1121496924677243028),(1147,66497856833787026402869393),(1148,1265568125979009046),(1149,4686035998008270110749),(1150,194072191909980),(1151,563017030140919888),(1152,169328482099236),(1153,1540300898059345990),(1154,1396149973036736550),(1155,141303285063886),(1156,2810167),(1158,208915733127260),(1159,8301904129064732737693),(1160,23689961534),(1161,436900847075991614),(1162,4612235510912603635741),(1163,14093884496543895789647),(1164,292768064196722708),(1165,563017030140936284),(1166,3579091739247999762454),(1167,77380550641284494938177735),(1169,563017030878896190),(1170,563017030878896176),(1171,571992890495377446),(1172,3468379729264902455318),(1173,28412966809694825110355993),(1174,2576140869556192473976843096408108),(1175,436896997912944662),(1176,1153027619828285597),(1177,314470321470415540720478142508),(1178,9445868003702573760684),(1179,9408839379524223475862),(1180,1261030437330010129),(1181,945824577910268267328631742508),(1182,130855843790957),(1183,846779399837861169223054827526),(1184,140204712976574),(1185,2150158270771006149771421596925961),(1186,14610298737421724516418),(1187,9445602264933327036576),(1188,851279847053607069),(1189,176480005750876),(1190,31133049917337438513209366),(1191,141303955308668),(1192,153940822007828),(1193,2531609),(1194,7674638254518985392264),(1195,7379454324941129851014),(1196,101167217877140),(1197,15237582613718174720022),(1198,2398355975300804952081),(1199,756683907134595081),(1200,3579082725447514095624),(1201,1121500773102297238),(1202,4685896368825488023572),(1203,1139516820946182196),(1204,1261038134985170951),(1205,3449113),(1206,2629913),(1207,1153045213625295005),(1209,1002816059322052934992117514246),(1210,14765301893),(1211,15385147562958699012137),(1212,16711606453),(1213,140203706269879),(1214,16711590057),(1215,1013422629590573209),(1216,15369273477),(1217,1261037034399662085),(1218,828750302635278469),(1219,292768064330965030),(1220,1157563659410440256),(1221,13154549853),(1222,136904701501537),(1223,1878069770264682516),(1224,1589839394112970772),(1225,3579091736498750930966),(1226,114859759716414395868110913),(1227,1265562074772357140),(1228,1144039663100821630),(1229,16711688375),(1230,120956547833989),(1231,936862535437025415),(1232,7674566190327542120583),(1233,2072739),(1234,16711950520),(1235,1139516820879065241),(1236,15238051027666000945239),(1237,15502729255),(1240,1139536612759576738),(1241,15503270023),(1242,67102135271651103778979985),(1243,67798660490775583349783266487892983825),(1244,77379960255388947934740655),(1245,1148524020133732502),(1246,8301827554674377588872),(1247,66497856797758229383905413),(1248,16644079623),(1249,136352864460901),(1250,15053034108739421585474),(1251,125909182554260),(1252,1139516821281816738),(1253,1121496923267866772),(1254,1720444885033402430),(1255,140200014946457),(1256,16644686028),(1257,55617339940271181939146884),(1258,1116993323170717828),(1259,1153052361860325581),(1260,1878068121399894035),(1261,2555846072995808093765112258986025),(1262,292763116193054756),(1263,1148544911525945506),(1264,103366442524805),(1265,14647012062339038109700),(1266,1261030437598470149),(1267,4686035998008270356542),(1268,855785096552194183),(1269,1585336894333083677),(1270,1387168612171005997),(1271,11363649242107862032389),(1272,633883637795466583818462560413),(1273,139651802824830),(1274,62871559003799854209179781),(1275,1148524020469465248),(1276,25503432811),(1277,7708107968795103873711117114556481),(1278,208915598639163),(1279,114362699284613),(1280,9150521919795161702545),(1281,14094753694022032171055),(1282,140754602934455),(1283,140202632290487),(1284,1148544912532709552),(1285,127007620456646),(1286,9334957830937624461457),(1287,210015244607582),(1288,519972560299795235629690440237428496515116),(1289,120957353345158),(1290,175926222889001),(1291,175930383802427),(1292,13221798022),(1293,138550612819992),(1294,1711436584051941421),(1295,140203236507838),(1296,140203236311206),(1297,113263389442112),(1298,140204712624301),(1299,9408978994413287415970),(1300,932341890627543180),(1301,140204712886460),(1302,17114579137),(1303,269902968788186869195566759980),(1304,4095636594410358423596),(1305,17114652838),(1306,14905446628855839596585),(1307,130857387352239),(1308,9445849982156702056605),(1309,140204712566957),(1310,13826097238),(1311,9445602263833748349104),(1312,1445725305884565583),(1313,572024229194113086),(1314,25703227454),(1315,16980385997),(1316,136352864444457),(1317,14906410433264178700332),(1318,1441187619047596049),(1319,828762947018981511),(1320,139104865722574),(1321,136354877710377),(1322,1153027620231151761),(1323,140203236532407),(1324,15101206732),(1325,16644710601),(1326,76170591772475986719899784),(1327,1261048029516038161),(1329,1144024264971427881),(1330,140754603008222),(1331,140204444541150),(1332,8052963448264860111174443603304473),(1333,2150098845719447346883892655210500),(1334,1585335794821341201),(1335,1585335794821480477),(1336,123709823656081),(1337,16711688373),(1338,3579091732646768836616),(1339,4685765758938132119574),(1340,4612172442925433020438),(1341,37782510824075525693349910),(1342,563009333223759920),(1343,1040445876621942919),(1344,1040440377788924038),(1345,110514207334535),(1346,1035953271506206761),(1347,100617461989529),(1348,4686022494356415168604),(1349,1720444885033402462),(1350,9445881514500113580177),(1351,9408708773487171616928),(1352,66498484090639526938181777),(1353,17114833101),(1354,824253300950188182),(1355,17181958319),(1356,16980385945),(1357,828761848916754589),(1358,3456759802611396243640586916833859183545827332),(1359,6493974569610130817159),(1360,3456759802610970293228846808983953707041439748),(1361,126450615894057),(1362,7674638256168252850309),(1363,1148547662855405744),(1364,175926222888977),(1365,1157562008935899233),(1366,14020912673431214268436),(1368,1585320401457192977),(1369,905324690909896837),(1370,9187343339903450939544),(1371,126458804101254),(1372,169328750534676),(1373,139103322013844),(1374,140754468774108),(1375,9297915671219567656989),(1376,8301904129062719258757),(1377,15369732229),(1378,1139521217516249241),(1379,4686036005155297222726),(1380,101165338599559),(1381,227055460081686),(1382,828750302635262087),(1383,62870636653085369849487496),(1384,15369412781),(1385,136905171460193),(1386,55616491367525793297211525),(1387,824251100920053800),(1388,815243901531111464),(1389,12987548269916298420318),(1390,12618036868861838041110),(1391,1135044007576961048),(1392,563003285842878486),(1393,14020966716625669070893),(1394,1153045214564786336),(1395,1540340479806595097),(1396,4685909891719199383574),(1397,136904700715105),(1398,140754602934447),(1399,120959769223301),(1400,1540278906014343187),(1401,1139534415682830481),(1402,5903665252851260727429),(1403,15503843529),(1404,140203236384969),(1405,8301967182757513920662),(1406,9445881514501254799550),(1407,1153061707440578750),(1408,1031432078888337540),(1409,140754602811582),(1410,139104060145821),(1411,1153061706232570032),(1412,125908041670854),(1413,905324690440110213),(1414,292768064330940438),(1415,1589806406750773265),(1416,1153061707239088283),(1417,2040033),(1418,1026874047126208553),(1419,115457101809195093984813111),(1420,2040001),(1421,123708548612232),(1422,16980418724),(1423,8449536639994235781252),(1424,1261048029516054545),(1425,169328482099220),(1426,114362968252614),(1427,113812943962248),(1428,9445746397715199426717),(1429,1139534414273028249),(1430,1031434827667406980),(1431,86321931657268),(1432,8191286718314249896081),(1433,140754468610253),(1434,9445746397715199697049),(1435,140204712960220),(1436,11437553318590417379350),(1437,93696436884977388666396697),(1438,16980582625),(1439,227055460081734),(1440,4685968444013859700798),(1441,12618036865012607426579),(1442,140200014823574),(1443,9408654724793481052317),(1444,9408654726442077364369),(1445,1139537711398125655),(1446,1076486768739033284),(1447,9150409305613543809165),(1448,2576128490155799620174094440783916),(1449,869295895434543239),(1450,1013423728363749521),(1451,140754199961769),(1452,1121496924677243037),(1453,77682671429230659961913441),(1454,9408978992213727133853),(1455,1860038328989442073),(1456,572025878663118877),(1457,58488567378209363114513462012817031212),(1458,15385147558008279416877),(1459,67405252188283597323616392),(1460,1540300898059345942),(1461,563017030140936221),(1462,1585320401322975249),(1463,1062975418221789325),(1465,139104932864184),(1466,140203236270270),(1467,855785096552431751),(1468,127007486189734),(1469,2865984717634173847388889084603192486777880600),(1470,1540282755445891091),(1471,1540287703248609302),(1472,15369576611),(1473,2576128491667288936085707345477676),(1474,1441252497213800513),(1475,1116979029519540358),(1476,1010265461440143036158426333250),(1477,8781690558432116383769),(1478,1026913079789002789),(1479,130855843766437),(1480,6247229765881803170348101124898822),(1481,123159128408160),(1482,262470492037476332790507159556),(1483,14906410421716555063337),(1484,1035911483957256216),(1485,1387164214258737193),(1486,1031427681043259561),(1487,119687567288493311217205314),(1488,15369617613),(1489,120959769190533),(1490,11437373172956055117849),(1491,103366442524825),(1492,15973802119),(1493,9187550532427297964236),(1494,14027399313),(1495,122406174390860263425384454),(1496,14647043593583743614985),(1497,14499438108649850052614),(1498,8449347462419258081413),(1499,1540282755446136851),(1500,15089828501747556081668),(1501,1013431975908999325),(1502,1860043277261791305),(1503,4685909891719199383577),(1504,208915598770235),(1505,140203236376776),(1506,262474118076930293647676858374),(1507,21476401217),(1508,14905541226988472623148),(1509,125908846616709),(1510,6936696433977169444957),(1511,14647106643980540108804),(1512,169882936098924),(1513,1711436586065633325),(1514,1387164214124453908),(1515,5152286693895594611872493982589064),(1516,8276168942867201505423600160178242),(1517,7305658333200229924999),(1518,17114652870),(1519,14905446628856175190060),(1520,391843407707971604),(1521,9408979012007419617442),(1522,1878069770264682532),(1523,1026904282823467032),(1524,9408979010358152020125),(1525,8302034753246813429788),(1527,1261021641035620359),(1528,9372067487464949284888),(1529,105015642783906),(1530,1387164214124494893),(1532,15369617605),(1533,549700692219197857197966205078),(1534,136351724003460),(1535,136349710737540),(1536,15503581350),(1537,1261055728110739476),(1538,136354543165644),(1539,136350650146948),(1540,16980418785),(1541,628940642424331268322118254734),(1542,31133418946813199999688726),(1543,172884213794315999365151217887529065201710),(1544,14093884496541143916583),(1545,1117023562760503398),(1546,1148554259522642124),(1547,140204377366732),(1548,936859236700463239),(1550,1035938428368257158),(1551,127001042673703),(1553,14093884496544365289527),(1555,1121498022309003316),(1556,15089733919008555704326),(1557,136354543050956),(1558,127005875363990),(1559,62871669760841434258440337),(1560,292768062317428744),(1561,106115221495971),(1562,140204712976559),(1563,7674777876553801015432),(1564,136355482575052),(1565,463918594066366471),(1566,15237582615368918556697),(1567,6493961058811382956168),(1568,465523892308116344900996872957946289831980),(1569,113263121064079),(1570,1391626030229389320),(1571,837764099563708551),(1572,16644669519),(1573,136354743263273),(1574,136352931979401),(1575,125907571744901),(1576,238710573137821704),(1577,131407143338110),(1578,1153061706232332450),(1579,9445872497403442348194),(1580,936844940499099784),(1581,1860096056034598999),(1582,614084758006532751171349880980),(1583,572008834085085222),(1584,1153061708984058039),(1585,391843407708004377),(1586,1144040757645844521),(1587,7342227527531808079880),(1588,8523251547150365147271),(1589,1585320401457242129),(1590,828762947488784520),(1591,136352864460841),(1592,136354743509033),(1594,3468379728163981434902),(1595,2150158270771006118239079124811820),(1596,1387137825644060713),(1597,1116976829959315588),(1598,77380403053827703516528797),(1599,1445703312832929799),(1600,15503483006),(1601,7674566194725924208775),(1602,10330568524684251570193),(1603,1117002668414541833),(1604,1265563178176536601),(1605,238710573406298120),(1606,314466089639674506419445637140),(1607,9371594577064925274121),(1608,1026913080930017320),(1610,140754602811567),(1611,1139531664957227170),(1612,17114456257),(1613,9445746396615620960409),(1614,8449545648294411444359),(1615,2150158270771006118245676664365097),(1616,1585320400316342301),(1617,515045625780947561594479673489),(1618,16980418766),(1619,102266460979345),(1620,169334790332452),(1621,15369412741),(1622,936859236566245521),(1623,62871559003804252255690792),(1624,828746454008995975),(1625,123622995624126564679229460),(1626,1261037035473543173),(1629,1010191112170163810792387452994),(1630,1365185175439622160390),(1633,123708817023136),(1634,9334863232799689334808),(1635,114362699776135),(1636,127006345191559),(1637,99515802632216),(1638,1712329),(1639,12618036868861837647879),(1640,1033125767164584837124),(1641,17249050688),(1642,900819987944882217),(1643,1035953265466482729),(1644,126459138613289),(1645,136354743509065),(1646,21103644591356310488466182758950354988),(1647,1026943873765933152),(1648,9371765736939972976680),(1649,1720444882952609847),(1650,71946534327728328598774704618162470952),(1651,9445746397716004708497),(1652,15503843526),(1654,71946615422695656987404639681611186180),(1656,17114652807),(1657,1010196854899879905402200621122),(1658,1013431975439507609),(1659,1144024264971444265),(1660,1026920232117870678),(1661,9298280511169976664088),(1662,1026894391178747945),(1663,20771337599841348607198328976205774877),(1664,1157564758922084416),(1665,140203773452492),(1666,1144006672785383497),(1667,29319661214948087363190792),(1668,1585335794821341257),(1670,1261037034668236808),(1672,983009019209995691254937231378),(1673,136354543149262),(1675,139103590645953),(1676,9445881505702342918306),(1677,1035953273653952553),(1678,208915598663771),(1679,9187491968584946090036),(1680,572024230267854903),(1681,138555176222816),(1682,138550613057660),(1683,1135017065582485545),(1684,1135032458745274409),(1685,1121496924677128340),(1686,1265581320789745743),(1687,8523323613540429136006),(1688,140204444541025),(1689,15503818953),(1690,4612140932571649646633),(1691,140202833682585),(1692,1148541614937571529),(1693,292768064599416854),(1694,120960037585029),(1696,8449514117048296603785),(1698,1724948480633724969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730340,get4 s2730340 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730340 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x741f982e30afd 0x1f643a783dc85c7 0xfce2a1801c87bb 0x171c3fa43dd87ba) (w 0x144c3be453b8af2 0x1d3c40787e507e6 0x1dca37dc5790b8e 0x1dac2c187770f06)) (q (w 0x1d3c27b83bf07e6 0xf7414f86fb05c6 0x1b6438143bf894a 0x1b645f34719803a) (w 0xfcc38c801d0e9e 0x1b6438643bf877e 0x1db238cc3bf003a 0x1f7438c83f30732))) (q (q (w 0x1d3c27b829f077e 0x1bec1ee82e3094a 0xf764bc801c877f 0x20d21dfc3bf0052) (w 0x12dc1f9c3791122 0x1c6636c870e8df7 0x1cac21083970d35 0x1fd438c8b8d0ebe)) (q (w 0x15e42e384a50e9e 0x15fc17383dd0052 0x254238cc3bf003a 0x157c56d83eb01a6) (w 0x26a428486110d3a 0x15e400e81ef0792 0x129438c84b7077e 0x1f54410864c8e57)))) (q (q (q (w 0x19dc014839906fa 0xe6608d81210062 0x20243b98baf0cbd 0xfb41d483990f9e) (w 0x213408d804d0062 0x134c06984430242 0x1844322869d15b6 0x1d3c27b89a90cc2)) (q (w 0xb9c1ee85790b8e 0x12dc00e83bf0afe 0x1cac252871905c6 0x48c3648b5a85c7) (w 0x15e439582e3034e 0x2a2a091c4a5077e 0x12dc322885515d6 0x15e42e3871d0e32))) (q (q (w 0x48c00e86d9094a 0x121c575838885c7 0x34c252874f08ea 0x171c38e82e30552) (w 0x48c38188eb0af2 0x1b641df857f05ce 0xb8e1ee8029003a 0x332417183a90d6d)) (q (w 0x1c0c4758b7b0682 0xb9c38c81230e3a 0xf74014857f0db2 0xefc2bc85c7003a) (w 0xb8e4d986948247 0x1a521c4c1af18a1 0x1dfc28987e7072e 0x1d3c408801d0a86))))) (q (q (q (q (w 0xe5e2bc85bd0246 0x17cc33186d70589 0x6bc24981a112ee 0x1cdc2108a62858b) (w 0xe5c2a1877f058a 0x20943a78811094a 0x253c00e89790052 0x17542de81230f8e)) (q (w 0x1b6438f42c58af2 0x16f4091801d058a 0x157c1f5401d8af2 0xae42838a81007a) (w 0x2fc42bf4123803a 0xe5e591801c858b 0xe66037807b0d29 0xea400585671185))) (q (q (w 0xfb21dfc3eb07d2 0x2c10483a90ace 0x1d8c1df83c910f2 0xe661cc85790006) (w 0xefe02d82751199 0xf7603a80690d29 0x2e8c23a80f505fd 0x108420989f28843)) (q (w 0xfa41e483c50016 0x27ca252c76307da 0xfac1d1856788aa 0x12941d4800b0792) (w 0xae42bf83991632 0x2a252c763003a 0x7415c84211366 0x104c2b346c98afe)))) (q (q (q (w 0x12943b183e10d92 0xefa1f0cb190732 0x1a5403c871f0206 0x741f187f70792) (w 0x2c643e383990efe 0xf8425283dd0dfa 0xe641df877e87c3 0x2c643e383dd0dfa)) (q (w 0x1b438f87f70206 0x12941f083a90d2a 0xc2c452406d803a 0x15e42ad84f08733) (w 0x79c4d9820887bb 0x158462983af0016 0x25f42bc80291716 0x1c7c3fb80030ec6))) (q (q (w 0x23321d7c01d0e62 0xf86135828f191e 0xf82010c02105c5 0x8ac11e42e38206) (w 0xa84008837f01ae 0x22b430b86611646 0x15dc3288655107e 0x40c58683430572)) (q (w 0xebc3bf43e1852a 0x20fc0fb82c0875f 0x47c3088161119a 0xa5438f80610206) (w 0x314c2ef41f78052 0x15dc13888a50802 0x129600e88250572 0x20f416089ab08f9)))))) (q (q (q (q (q (w 0x12941bf8661107e 0x2c3457083470686 0xa5403687e7125e 0x2e7c53744a5803a) (w 0xecc2f285679942 0x22041cb82a10032 0x15dc3318669115a 0x1b43f388250572)) (q (w 0x4b21cbc01d052a 0x165437e817b0042 0x129407c8105072e 0x1b43f381d3022a) (w 0xa4416801d052a 0x20143fb83af03ee 0x7403687e70f8e 0xaca010c56308e6))) (q (q (w 0x100433941d385ea 0x2b4c5708c53172e 0xae42bb8579129e 0x185c3348d07104a) (w 0x1b43f38061023e 0xc0e9871f0206 0x11ea0e9c01d0fee 0x74c01041f78962)) (q (w 0x1f1c4028473075e 0x2c32010cb191626 0x19cc4f181d397be 0x14942918585128a) (w 0xae42bb85970b26 0x132c19d42f5852a 0x19a43538b6305ea 0x18640d981b11086)))) (q (q (q (w 0x47c0b086130c2e 0xd0c0e78209009a 0xb8c5d282c1068e 0xd414a882d07c2) (w 0x15dc0fa897d0052 0x13cc40888250572 0x24bc08a80030042 0x1b43f3801d0206)) (q (w 0x26643fb8b13100a 0x1b4001802109e6 0x3412171c5791a02 0x1f9c171871f0e62) (w 0x84279881100da 0x862f880038006 0x1b61ff80631a79 0x185c421866915c5))) (q (q (w 0x25b459042e38c26 0xd0c69d42f59552 0x41c1dd847e8677 0x246400c8bce872f) (w 0xae42bb8751161a 0x16143cb43af852a 0x93467243b38912 0x41c49f424d86ee)) (q (w 0x1a3459c82a10546 0x1b8c36f86570be6 0xd241f0cb1711f6 0xa546988003096e) (w 0x222c1798029003a 0x33ea252c70f03ea 0xbf40fa84a50dfe 0x158e5898710894b))))) (q (q (q (q (w 0x179a252c2fd094a 0x2fd45ef81070032 0xb0414e82a10546 0x15dc32b85f3120a) (w 0x15fa2efc2950572 0x215461144a5894a 0x175c41187108d93 0x1bf62fa80288baf)) (q (w 0xc1a48b130f71 0x154c57e4719803a 0x175c2f887188aa7 0x180e14a86028e33) (w 0x84413681590a51 0x10ac339886d0d66 0x223c2d384830816 0x1b8c48682118b22))) (q (q (w 0xa414a86030dae 0xae42bb84f70bea 0x1dc43fe87190ac6 0x1ee42c1801d094a) (w 0x120e2f880030bae 0x120e24186ff1a45 0x1b8c48689f90421 0x15dc2c186030dae)) (q (w 0x120a108c2950572 0x26cc45444839626 0x1c9c073806d0016 0xc14a81af0f16) (w 0x17c461387bb0f8a 0x742bf86290dfe 0x1da4133848307f2 0x15245114529894a)))) (q (q (q (w 0x208c294848315a6 0x14a458c87088a53 0x15561e285548a53 0x158e1a48a45162d) (w 0x8400e84830a52 0x5ec64145a78e1e 0x18a62b080cc8baf 0x2b4c21f857900fe)) (q (w 0x120c252801d0572 0x1c661a482108d67 0x17c42fa80030052 0x129400e84f70ee6) (w 0x1aca395c58d0a52 0x175e2d3817b0bae 0x15e42fa855b16dd 0x1cac24184a515a6))) (q (q (w 0x2b4a2adc5a70bae 0x2c5a1eec48307ba 0xa84001864510aa 0x70c0148d03052a) (w 0x120c5698529003a 0x17d40e345d78352 0x12941ee85d70d67 0x14e425286b287bb)) (q (w 0x1bc4279453987f2 0x169c1ee85390baf 0x10fc1d5889287bb 0xae456983dd000a) (w 0x169c24184a5003a 0xf7603c89fe8757 0x1dcc37a87230041 0x129400e855b0756))))))) (q (q (q (q (q (q (w 0x15e21d5c5290906 0xeac2418ad30abe 0x10fe2fa85a68757 0x13dc0cf87190005) (w 0x10fc014858d003a 0x14a425283ab0ede 0x15c42188a3c833f 0x16f45338547119e)) (q (w 0x8440ac800304d6 0x1dbc0cf858d09ee 0x14a400e8295094a 0xd24698800282b3) (w 0xeae2948483003a 0x169c1d581590df9 0x3b6076802882b3 0x844371866b0499))) (q (q (w 0xae42bb8b17124e 0x7427b80210b1a 0x5640cf85290906 0x5662d386fd0756) (w 0x1c720cfc58d0e31 0x9360ac82118dfe 0x120a21fc6ff101d 0xf544074539931a)) (q (w 0x2c7a2adc159094a 0x34bc00283ff0bea 0x934252801d0572 0xffa126c55b0a72) (w 0x15e40918437074a 0x10fc24184a515a6 0x1d42091c159049a 0x7414a85290756)))) (q (q (q (w 0x1c746928029035e 0x129437f877d0246 0x26cc1f4412382b2 0x157c5d541598792) (w 0x212c1b9424d88c2 0x45415c80750336 0x1a6a0cdc123003a 0x152c0cd8683177e)) (q (w 0x7415c811315a6 0x44e0018123022a 0x66e69188ed0f71 0xfb41ff84a90226) (w 0x16f400184c7049a 0x56454083c50dfe 0x25f400e82b908e2 0x121c2bf82ef0af2))) (q (q (w 0x1a6c1498c808227 0xed400586830d7a 0xa4e61e8302849b 0xa2181c45507fd) (w 0xc0a089cb130226 0x141c01e83eb1156 0x25f400e82b91502 0xeae1d484208607)) (q (w 0xeac35e83c90605 0xae44be857f05de 0x30f40104303803a 0x34c08d84218c22) (w 0x10fe091801d0206 0x104623a84110a05 0x2afa21fc43f0e71 0x1a9c00184d50b6e))))) (q (q (q (q (w 0x300c3088619187a 0x1c843b78123003a 0xab407988e9087e 0x25f4221841101a6) (w 0x82208c57f0af2 0x743b7843f977e 0x10fc39c44718246 0x25f4091801d08e2)) (q (w 0x1edc2108c8488e3 0x29fc23887690dda 0x48c00e84111612 0xc0c2bf82ef12fa) (w 0x7415c897d1502 0xc0c1e4824c8607 0xbbc58981130756 0x48c00e82b90afe))) (q (q (w 0x2a089c02912fa 0x2b4c66f43038aae 0x11d41e783b1086e 0xc0e4be830301ea) (w 0x25f400e82b91501 0x25f466f43038606 0x18cc5df87b48757 0x840818c3d0c22)) (q (w 0xbbc4be801d19f2 0xa010c1230afe 0x843b48bbf0b7a 0x33e42bf82ef0af2) (w 0x864be801d0246 0x24bc570821f0065 0x1db43be86e70676 0xae42bb87770ed2)))) (q (q (q (w 0x841d5421f8206 0x15245fc81fa85df 0xeae23984ec83f7 0xab623a82ad09e5) (w 0xc0c17781fb0a05 0x15fc5fc82ac83f7 0xab40108cde855b 0x25f40fd83030796)) (q (w 0x10bc50540219626 0xa4089802083f7 0x3d44ba82b28043 0x31411c80a08227) (w 0x33e43f440a18196 0x241c569819a818b 0xc45a8487003a 0x66c00e42398b7a))) (q (q (w 0x1da4476877c855b 0x8e415682930e72 0x1bfc2bc85bd0006 0x845398b13090e) (w 0x74014897d0246 0x48c14980c48473 0x16f4001897d003a 0x2c4c243819b0af2)) (q (w 0x16f4001801d14e6 0x2ea435e40c58af2 0x2aac6558b930a92 0x12a45898579018a) (w 0xa401082390956 0x31607980288043 0x66e258848b10dd 0x34ba11cc66b178d)))))) (q (q (q (q (q (w 0x1fd2156c00506a2 0x348c091801d087e 0xbbe58c86ff0f8a 0x7fc03d824d0a0d) (w 0xe8c0ac8123003a 0x23bc6998b190afe 0x2ce20accd330746 0x2ad20ffc5830ca6)) (q (w 0x48c08a801d0572 0x2c640ac8021053e 0x2c643da41599626 0xd462c18d208607) (w 0x14f41a880450005 0x7437f87f515a6 0x11658987e902b2 0x1160228b190f6d))) (q (q (w 0xd462c886491645 0x216a1d8cbb1023d 0xd42208c0dd188a 0x242423d435181ba) (w 0xae42bb8639081a 0x1ed43df85190206 0x18443228c791632 0x740ac8021052a)) (q (w 0x2efc61e8123008a 0x1f041a7834d096e 0x103600e8123008a 0x14c23d890903b5) (w 0x107c28541db8206 0x2f64210c1cf0a7a 0xeec370892b0e82 0x11ec2f2868f005e)))) (q (q (q (w 0x15dc27b863f0c72 0xd3c1a681030572 0x160c36684070f82 0x35c61e869d096e) (w 0x27b42c8443f81be 0x10fc0ed811c88e3 0x184425b810309ee 0x191423886350c5a)) (q (w 0xa542c18c3d0d9a 0x1ed43e0834d069e 0x103458c8bbf0f7e 0x564091801d0042) (w 0x1ff20acc2ef008a 0x102c48641db9626 0x944421886d0b22 0x7fc32884bb097a))) (q (q (w 0x1ee453b8b3b0fe2 0x160c08182b90aee 0xbbc0ed8b131632 0x740918021008a) (w 0xe001815909ee 0xa00ecb130fb5 0xbcc01440038be2 0x1162a187068043)) (q (w 0x892091c5831249 0xd2448c41598692 0xd0c2f041db852a 0x23c0f982cc83ff) (w 0x44456b8bf312ae 0x1cec47a85eb12b2 0x2bba0f9c1750006 0x329c55242ef8956))))) (q (q (q (q (w 0xc96192802885e7 0x1dfc2c186151235 0x227c6018702881b 0x39c468443f81a6) (w 0x634148879c88e7 0x120e4f08028831b 0xe3a252c4c51661 0x24f218dc3930636)) (q (w 0x34744fd438f8a7a 0xc400785f6898f 0x51c08d812101a2 0xc630c8623117e) (w 0x3e430a82dd10f5 0x300c08d8a6f0ece 0x1994334896b1102 0x12d453740d18ede))) (q (q (w 0x186417188a50d4e 0x40c1a1843f0336 0xd0412787610ece 0x124c068837906fe) (w 0x3cc56c87030e42 0x1ddc3b580d3113e 0xa43b78b190ed2 0x1345a489548337)) (q (w 0x40c5df877f1076 0x2c643b480290e76 0xb740f9443f8e42 0x25c21f876703e7) (w 0x1db41dc8ab10dce 0x134c390844311a2 0xa4001877514de 0x1dbc08a84010336)))) (q (q (q (w 0x40c6958766887f 0x2df43b244ed81f2 0x1a9c34e8619107a 0x13b45708777087e) (w 0x1dd401484010336 0x16c221fc76f0006 0x18541bc83410b7a 0x2c643b4843f095e)) (q (w 0x17d4381443f8efa 0x10fe014843f0a0f 0x11f2283c5070051 0x1ddc39080d509ca) (w 0xc3ba8ae10802 0x250a285c76f0efa 0x23443b6892f1686 0x46c08f80110a16))) (q (q (w 0x25ac28384ed15c2 0x10fc3308665107a 0x1ddc3b580290336 0x1dd43b784010efa) (w 0xeb4648443f8006 0x1dcc1d684f48a0f 0x314430981b3115a 0x2ee45d880df1306)) (q (w 0x1ddc3b583f7128a 0x2dfc41884f58802 0x1dd4468876d1686 0x122417d450b8006) (w 0x2ee45d8898285f7 0x1ba228cc3f7128a 0x14641d84529896a 0x18644408529128a)))))))) (q (q (q (q (q (q (q (w 0x2d0c28586d70daa 0xbec20087770ed6 0x1dd4468876d0772 0x45c08f43b18006) (w 0x3f427a450b8236 0x210c34e85290a16 0x1a44345883d0c32 0x1db41dc82fb0762)) (q (w 0x10043bb876b11a2 0x17921d8c0030eea 0x40407e8b9f001e 0x46c0908a6f117e) (w 0x17b4309869f0c42 0x3e24980dd131e 0x1543738bad195d 0x1dac5d885e50eda))) (q (q (w 0x25c0ba89a089eb 0x134c22180b70dce 0x1dac13584f5173e 0x3f401784010eee) (w 0x20c428d450b809a 0x263c15484890026 0x198c41e88ad1086 0xa5c31c45198cc2)) (q (w 0x1a9c2f982a30bf2 0x9ac127850b09ea 0x1dd428c837906fe 0x1da400787210006) (w 0x1dac3bb84011632 0x310227ac0fd005e 0xde41bf8297049e 0x19a415182450912)))) (q (q (q (w 0x185c456898f107a 0x482285c6130c22 0x19dc285811b09ea 0x1c841d880d301e2) (w 0x1dd43bb876b001e 0x2c643b484010006 0x12d411683988763 0x22fc0a3824f0962)) (q (w 0x18841bc837f14de 0x263c2f686630d3e 0x141c3b641478926 0x8b625488d108ea) (w 0x1dac0a3872101ce 0xc3ba84010eee 0xec43818b190ed2 0x1d9c14a8c3a8733))) (q (q (w 0x21fc5cf85e51192 0xc3ba87770ed6 0x2daa27ac6cf0efe 0x13d427285850962) (w 0x1ddc24980d901c2 0x1c8227ac0030eea 0x100406984f5045a 0xec438180030eea)) (q (w 0x1df421f876f0732 0x1354204814a845b 0x263c2f6869f0c42 0x39c3908493028e) (w 0x1df43bb876b113e 0x1dbc0698b190ed2 0xec62f8877e8733 0x328453680310dad))))) (q (q (q (q (w 0xfc4331869f0e0a 0x3e249800f131e 0xc60b8814d02dd 0xd041b7851d0ecd) (w 0x3c433b80b10062 0x1ddc3b5800f0e42 0xc6262841f01a6 0x5c40a085bd1621)) (q (w 0x2c406883790682 0xa40798ad90e42 0x1da41ff84c50062 0xc658c80d30ede) (w 0x52c26a84090335 0x1ddc3b58493001e 0x2c64069876f0ed2 0x1864353861310ca))) (q (q (w 0x142c247898e801f 0x3c39040d18c26 0xa40cd80f307de 0x1dd43bb876b01a2) (w 0x34c3b787690006 0x123c121400f9632 0x160c014819b12c6 0x8bc5e8824481e7)) (q (w 0x20541de8ac6829b 0x14641bf814d114a 0xd141a58489091e 0x160c07986fb0d9e) (w 0xc43b3877f0c2a 0x46c09080f90206 0x1ddc3b5876f001e 0x1da406980030eea)))) (q (q (q (w 0x1df41cc87031632 0x256468c400f845a 0x1dfa018c5bd05ba 0x1dbc3be84c50d9e) (w 0x3ce11683ff090e 0x1dfa0b8c8750afd 0xb743b38bbf098a 0x2c643b483ff0afe)) (q (w 0x66e01481710e06 0x45e1eb81171075 0xdfa121c50b0241 0x37c1218519029a) (w 0x123c45283f71772 0x1bec1a2834b0912 0x13143bf840d0b06 0xc3ba87770ed6))) (q (q (w 0x53658c8769083e 0x1db40178aef0ced 0x13941fb81170bd2 0x37406f848f0e42) (w 0x2b841eb886f01ae 0x1dd43bb876b029a 0x45e20f84af0006 0x6d42c384e313b1)) (q (w 0xa64150822b114a 0xfdc305862b01c6 0x6d61748a4e829b 0x6433b89010ece) (w 0x1ddc3b5814d001a 0x53638180030eea 0xa861228c770545 0xde41bf824f029a)))))) (q (q (q (q (q (w 0x1a44345866b0be6 0x21bc23d8493091e 0x1da43bb876b15c2 0x93c150414d9632) (w 0xfaa150c37906fe 0x20f4417876d06c2 0x1ddc3b582a10c8a 0x1da400187750e76)) (q (w 0xe66257876f1632 0x2bbc1b082e913a5 0x20bc591876d0ece 0x1984331883d115a) (w 0xba600187750e76 0xfbe2c284891235 0x51c39082e90731 0xfbc3b787770ed6))) (q (q (w 0x51e2578b190ed2 0x51c24789910809 0x1b3c1d84147895e 0x33821ccc48f05d3) (w 0x6d43b383af098a 0x182c071800d0cee 0xe641fb894509ea 0x5341f78147019e)) (q (w 0x1da425787770ed6 0x10c421a841f1632 0xffc3b781170e06 0x8b43be80f30336) (w 0x1d9a067c76f001e 0x16cc1a0836f075e 0x107c4a285bd0a9a 0x1da43bb876b07fe)))) (q (q (q (w 0x3ce24784891632 0x198208bcbbd11c1 0x2a9456b4147977a 0x5d4056845d136a) (w 0xdfc13582730dce 0x19cc5e48229028e 0x1cec3bb876b083e 0x124c390848f0912)) (q (w 0x1dd458c8769022e 0x45c67083ff0006 0x1da4079877f0c2a 0xc3ba876d1632) (w 0x7cc4af40f38ede 0x18543f8883b0ece 0xee458c87690efe 0x1dbc00187750eda))) (q (q (w 0x117454641478e06 0x53639d85bd0a9a 0xbd410f80310ecd 0x2c643b4873b0dce) (w 0x1dbc3b680cf001e 0x13b40a383ff029a 0x3cc01481710e06 0x3c3b780cf045a)) (q (w 0x1df42498721091e 0x1d9c3358b84801f 0x1c0c3a08bbf0dc6 0x306429e803b007a) (w 0x11543bf844107d6 0xffc05883c70be2 0x1da40078aef0cee 0x1dbc067822d1632))))) (q (q (q (q (w 0x1df42498721090e 0x148c2268844801f 0x3c174876e8063 0x3ac3c7400f8efa) (w 0x3ce2e785a0819f 0x9120a3c2ed0051 0x1a5c014414d81ba 0x66e197802882e3)) (q (w 0xa20dac1b70051 0xacc01441b7855e 0x87e158802883e7 0xa2116c2dd0051) (w 0xad401442af8646 0xace15b80288563 0xa207bc29f01ed 0xbac01440f581ea))) (q (q (w 0xade1788028856b 0xa20dec1bd0051 0xb6c01442d985b2 0xb7618e802885b7) (w 0xa20dfc1bf0051 0x71401441c38386 0xba614f8308838b 0xbfa175c29f0609)) (q (w 0xa7c18042ed853e 0x71e14f81c685e3 0xce20e6c29f0399 0xaac01442f5853e) (w 0xbfe19980288557 0xa2180c3310051 0x252401443058bd6 0xc7635180288613)))) (q (q (q (w 0xa2191c5590051 0x2564014432f939e 0xcce32380288663 0xcf218fc31f0051) (w 0x28ec0144339853e 0xe6651f8028867b 0xa21d7ca9b0051 0x289c01443b1951e)) (q (w 0x103614f8b0087e3 0xa2218cb590051 0x3a4014443f9692 0x11065a3802881d3) (w 0xa2226cb9d0051 0xda401444c597c6 0x13b6627802886d3 0x331227ac29f1695))) (q (q (w 0x315c0144507853e 0x146665580288a17 0xd218bc3170051 0xa7c0d14035853e) (w 0x146e5d380288347 0xa20aac29f02a9 0x3bc014451d8b6a 0x14e6665802881df)) (q (w 0xa22abc8b30051 0xa7c6a045599a4a 0x157e54380288ab7 0x18da2d0ca1b0051) (w 0x49401445a7853e 0x16ce3c48028824b 0xa214fc29f1659 0x2b4401445b592fe))))))) (q (q (q (q (q (q (w 0xeae1d580288b6f 0x332014c1130051 0x174686411388ce 0x1786331837e80bb) (w 0xb1a16ec2dd0561 0x3ac16445eb985e 0x20f44b58a688593 0x197c2fac6610cca)) (q (w 0x122c25b8673128a 0x36c42645f98922 0x2f2431c872d0bca 0x28541be89e5068a) (w 0x17e45208d2d06f2 0x101450845f9896e 0x34b442a86a713d6 0xdf450a86110c32))) (q (q (w 0x18ae06a884c8c2b 0xd042878941102d 0x121c59b880d06f2 0x20ac5378829099e) (w 0x344430c86150d4e 0x18ac3e9881d0bea 0x22b44218aac8beb 0x18b658988ae8c2b)) (q (w 0x251231bc1790aa1 0x191e06f85e5080a 0xd2458685751a41 0x194e2f887f68c93) (w 0x23a4002801f1839 0x19de1d38003053e 0x1a5e3b780031545 0x1fac28886770fb1)))) (q (q (q (w 0x1dbc00187ed0d2e 0x1fb400187f28cef 0xc6c19588528d2f 0x1cc43f9431b8b9e) (w 0x7fe0ff86248657 0x1fca312c5c70af9 0x3372195c32b0cee 0x19de1bc837d142a)) (q (w 0xcae19586fd0fe5 0x1b6a18bc185062d 0x263a351cb8106c2 0x10bc1ff46b38926) (w 0xe9c27783e9082a 0xd863518b8106c2 0x2d821f4cca50959 0x1a8e3998415896e))) (q (q (w 0x104c234845507d1 0x15c2209c3a707c6 0x156a060c4df0182 0x165a2adc3a700f6) (w 0x17cc2b686d70a42 0x2e3c0e381a10402 0xf441ef855b086e 0x104c24383a7183a)) (q (w 0x6a439983610e36 0x344c1f442019052 0x104c1d28201078a 0x15a2100c8e910fa) (w 0x2c4c45a852b0b8e 0x30741e883df086e 0xe9c20982010006 0xe943ab84ac8403))))) (q (q (q (q (w 0x1443e829f00de 0x2b0c07b42018402 0xd841d3820108ea 0x1bc59383fe81ef) (w 0x2f2c206800b074a 0x80607b83a71702 0x103400584551939 0xa7e1d38b8107fe)) (q (w 0xe961ff8455133d 0x3dc10084a9053d 0x3dc2ad823481ef 0x2e0400540f7874e) (w 0xe942308cc68403 0x3dc27683a70402 0x80635784fe81ef 0x304a023c0470729))) (q (q (w 0xdfa11ac1cf03aa 0x21ec3d6429f842a 0x344406a8cb2872b 0x5c15443a592d6) (w 0x5e43288ad028a 0x172a0a2c83d16d1 0x11a45dd43a797f2 0xf7e0c184d8878b)) (q (w 0xac21f4c5c115fd 0x12a454841c38386 0x104e589877a881b 0x1dc43bd86ff001d) (w 0x2c4025400f8826 0x108e21184c68827 0x112a05bc0b706fd 0x61426d4437893a)))) (q (q (q (w 0x116a225c5d1093a 0x2b743f9445b8982 0xbdc00744ad8fc6 0x131e17c8b7285ef) (w 0x128668b84a107fd 0xa343ac84c713a1 0x10dc25083d50896 0x845b944378896)) (q (w 0x173424e859c8897 0x1d6c262882a8943 0xde41a4849d0896 0x13b6225871a898f) (w 0x13163ad849d0989 0x19245bf84bd0741 0x92c262882b12b6 0x40c225875b063e))) (q (q (w 0x300c06d86b9107a 0x19843328c7f12d6 0x36e15c8577098e 0x13b2262c44b0e65) (w 0x128417f84c501b6 0x36c22587c281b7 0x112c3f940db886e 0x217c00540db81b6)) (q (w 0x99c15b849d0052 0xa621b80db022a 0x1cca06dc1031071 0x11944b78103129a) (w 0x135c54c89d10e36 0x13242e684f5102e 0x1fca15bcb3d093a 0xa601482b7167a)))))) (q (q (q (q (q (w 0xa601483d307a9 0xf5215bc5310add 0x24121eac07d00fe 0xd3c41f88551822) (w 0x32d42f3865e8897 0x1cc03388ae8943 0xa5c18644c5801e 0x116022800e852f)) (q (w 0x2252186c44d001d 0x1060b981690082 0x113606f805718a1 0x3a263c17b1661) (w 0x6fc007420f841e 0x135e05388ae837f 0x2742276c1d10d11 0x2b3c22044ff88ba))) (q (q (w 0xcaa298cc59087e 0xc9c41483250d46 0x22dc18b455b9056 0xd843fc45d1828e) (w 0x156e2ad88008c93 0x22dc1638355128d 0x5c4157814702fa 0x51a344c5c3028f)) (q (w 0x1a242ad41478baa 0x51e0a381710ba2 0x3a0b8c17d0f29 0xd843cf406b80d6) (w 0x124c2cb455b8f4a 0x82e105800e8ba3 0x15c2344c8c1001d 0x151c5e189df085e)))) (q (q (q (w 0x140a357c5c317ba 0x9c431f46db95ce 0xdf41bc837f068a 0x1676528859c8dcf) (w 0x1bda374c01919a1 0x150c00746ed8a22 0x17160c285c48de3 0x22ba37acd1d07dd)) (q (w 0x2c38082671046 0x1a945df874684cf 0x1d8c2f8875a8def 0x3c2a186f68e03) (w 0xc354850f1632 0x1a6c33f862d0d7a 0x22bc005870104ce 0x19fe17c8c328a87))) (q (q (w 0x1bde2c183491245 0x2d5c1738565040d 0x19fc3a386f70e86 0xc3548511001e) (w 0x1d4c34085210eb6 0x1a4c00581a71702 0x1c0450c8543163a 0x268c34941a78016)) (q (w 0x19fe58c88ae8a87 0x2bd22a1c5430015 0x61c56a4693830e 0x163e0c0858e8def) (w 0x1b2380c5c10f19 0x49c092406d81e2 0x49e4b385b2824b 0x6322d9c3f91741))))) (q (q (q (q (w 0x60c22d418d88ce 0x6960d28a1288b7 0x1ac2179c00705e5 0x145c43646b18a2a) (w 0x1c0e28a8a2e8a2f 0x17aa00bc0e1002d 0xd9416a45eb864a 0x1c162c18a0285ab)) (q (w 0x672060c46f0181 0xe1c44b419d835a 0x1afe14a86be8e33 0x160417ec2fd001d) (w 0xa0e141800e8e43 0x3a142c285001d 0x6d400741b98372 0xa36146800e836b))) (q (q (w 0x3a173c2e7001d 0xb7c00742f985f2 0xad615a800e85bf 0x3a147c28f001d) (w 0x9e4007427b84f6 0x1f603e800e84f3 0x3a041c083001d 0x1cc007407780ee)) (q (w 0x19e033800e80e7 0x3a037c06f001d 0xb9400741bd837a 0xb6616c800e85cb) (w 0x3a0eec1dd001d 0x78400741df83be 0x79e0f3800e83c3 0x3a0f2c1e5001d)))) (q (q (q (w 0x70400741bb8376 0x1ee03d800e8383 0x3a101c203001d 0x8400741e383c6) (w 0x81e103800e8043 0x3a102c205001d 0x824007420d841a 0x7c60fa81f0801f)) (q (w 0x71a0e4c1f50391 0x7d418341c783ea 0x2160fa80848413 0xba2043c1f5010d) (w 0x7d417542e983ea 0xbb60fa82ec85d7 0x189a0fac1f505e1 0x9040e342f18a2a))) (q (q (w 0x1ed2120c4ef09e6 0x7c2183c7bb06c2 0x90467e425f84be 0x99e08a82668a2b) (w 0x189e0f282df05a5 0x1cae14682df0725 0x15ea398caa91495 0x1a0a17cc5d505f2)) (q (w 0x149c422467f8cfe 0x2f7c39cc449091e 0x1a5239dc5e707ee 0x1a9434acbbf0be2) (w 0x19fc13386b705ce 0x15fc34d862d0d7a 0x69c00186a90a2a 0x9dc24789b68a2b))))))))) (q (q (q (q (q (q (q (q (w 0x17942f4864301f6 0x193406f80d71766 0x3ee1bc824f0dea 0x30213bc515115d) (w 0x2d341f18085156e 0x2694234802107da 0xc13b8267034e 0x1a5434140858ba6)) (q (w 0x30613386b71632 0x1a0428880210b01 0x30435e85d3010a 0x21600186a904ee) (w 0x21435282770639 0x175410d800a8183 0x214352822d0182 0x9dc45785430b1a))) (q (q (w 0x216010857e8017 0x26f2005c00b0d35 0x306047828f031e 0xa9210dc0f71a51) (w 0x4e06f811d0026 0x332152c2df0d11 0xc76048828300e6 0x1f12089c28f0225)) (q (w 0xe321f1cb190dfe 0x208c3de43ed856a 0x89a28ac0030e2a 0x8322a1c28504f6) (w 0x20c1f545e983ca 0xa342ec85728c5b 0x322296c4650a5a 0x3c45fe40c984fa)))) (q (q (q (w 0x190e03b8ac084fb 0x43e099810f0015 0x43e08789e90015 0x2a078c0f10015) (w 0xbf42bf410b8216 0x19cc5e786be8267 0x12a41d684748cff 0xf240f38508875b)) (q (w 0x7060e089808953 0x1a0603582f710c5 0x732341c5c70e41 0x12400780c7047e) (w 0x11b4541828f0086 0x1ac0054005800a 0x126142820e801f 0x5bc09f8c470015))) (q (q (w 0x143c32440c782da 0x14d409980030ff6 0x200400187fb0266 0x8fe03e812a839b) (w 0x109e23e842708f5 0x2a7a205c40b0d61 0x78c168453580ce 0x1bc0f182a48c93)) (q (w 0x12a62a384a88d13 0xf411381b5041d 0xd8c143469583be 0x1a960f08c008d37) (w 0x14be29782850ae5 0x27c22a8c1910aa1 0x1a5410346a98322 0x28244678a588d2b))))) (q (q (q (q (w 0x9da35bc547051a 0xcda35ec0070012 0xce61c8856f0672 0x65c59a808d14b1) (w 0x1afe26083fe8adf 0x152c0f580b304d1 0x2ce1ad86bd0d52 0x137e66186bf09bd)) (q (w 0x6ee29b81bb09e1 0x14de035807704ed 0xb6418081b5036d 0x8fe069823e8603) (w 0xffa354c3e907fd 0x12941ff46bd815a 0x6d402446f582f6 0xb2c11b82048093))) (q (q (w 0x153c46783fe8597 0xb1e2e18b07058e 0x17a22a7c1cd0e21 0xb341b385370a86) (w 0x4d21b3c1e505ca 0xa0c06647118a6e 0x832141c175012a 0x16b23a1c27b03c2)) (q (w 0x1d1e2e085470986 0x43a0cdc19b0385 0x33c412f410f930a 0xa5463c41c39466) (w 0x1bd608686f484bf 0xffa3a5c4b518d5 0x1d3e2a385c113ae 0x1f34033807304ed)))) (q (q (q (w 0x240054067851e 0x1c0c5e04007800e 0x3ac13340098426 0x99e0c387cc8427) (w 0x32a13bc08311e1 0x1af60ba87cd0d7a 0x1d5e03e8753851e 0x1c17b817d0635)) (q (w 0x1af422e83fe85ef 0x27223adc28f0f9a 0x112433b476183ba 0x202c35844b38966) (w 0x17cc122476398f2 0x5d43ad47658cd6 0xa823b3c04d0eb7 0x184c30b88ad0cd2))) (q (q (w 0x4843b386f88543 0x1d5c37c476794be 0x167a3abc443089e 0x1c190880d0a56) (w 0x2043a986f88ed3 0x944518475394b6 0x19ac30c822284a3 0x2c8c4a987668447)) (q (w 0xfcc06f889c8ed7 0x1db61a481db02b2 0x205a167c341059d 0x39c38a476f8a22) (w 0x3dc63847718e5e 0x1dd607b8d268ee7 0x1fea3bbc5c71579 0x25b42ca477b9626)))))) (q (q (q (q (q (w 0x17262e483788efb 0xffa0ddc1bb0e79 0x5e438085c10c6e 0x111443989168e03) (w 0x119c04b80c88eff 0x2d9a064c00702ee 0x634643443d887a 0xb7c487418d809a)) (q (w 0x1d841c64783800e 0x1d8600382df05a6 0x27423c4c8c71645 0x108c26a478b9452) (w 0x210c33486a7099e 0x108e30986170c32 0x12ca268c44709a1 0x246c36b84450cd6))) (q (q (w 0x13562c1890d11fe 0xd5a3c6cc451645 0x1c1134357800e 0xd560038354844f) (w 0xc22190c0070641 0x1c18c4309800e 0xdb6003836c8633 0xc7a3c7c0071391)) (q (w 0x1c365431f800e 0x1e460038a0c8d97 0xeba1fdc00707f5 0x1c14443af800e) (w 0xec600383b08513 0x277a1f8c00707e1 0x1c21f4797800e 0x1e760038bf2887f)))) (q (q (q (w 0x2fea220c0070881 0x1c54a47d5800e 0x94e00382528fb7 0x2d723eec0071111) (w 0x1c64b47f1800e 0x177600385dc8feb 0x2b123fbc007134d 0x1c42c47fd800e)) (q (w 0xd4e00383529013 0xc4a285c0070a15 0x1c1b84313800e 0x996003826486e3) (w 0x8da411c0071361 0x1c68c4237800e 0x212e0038ca69063 0x9fa429c0071261))) (q (q (w 0x1c38c427f800e 0xd7e003835e8e33 0xc5a1b4c00706d1 0x1c18d4317800e) (w 0x1f5e00387d68637 0x1aba2f5c0070bd5 0x1c5f446af800e 0x14c6003853090b3)) (q (w 0x31a42fc00718a9 0x1c1b340c7800e 0xb1e00382c686cf 0x150a165c0070595) (w 0x1c34a4543800e 0x6641ad8392800f 0x294407941998bb2 0xe4e07b880c81e7))))) (q (q (q (q (w 0x1a5665886f7115d 0x12ca431c76f0fc5 0x126c1ff44b392da 0x180c36b890c8937) (w 0x135440c48658692 0x48226ac7d11036 0x111403088330966 0x206a222c06112c2)) (q (w 0x67c40c44b399ee 0x32a2419c7a7033f 0x321c08c486d835e 0x21ce09f82268233) (w 0x12dc40081790789 0xf7a43cc4af078b 0x30a41eb43df980a 0x21f619a892f07ee))) (q (q (w 0x90a444c0d10235 0x2e7c1fb8bb11852 0x22461dc82fb096a 0x1fca3c2c4690f09) (w 0x2a4c4e848399072 0x20e425b882b1932 0xcb4400873301ba 0x1f0c38d87f3086e)) (q (w 0x13f44ec8aa0886f 0xb0467184710026 0x2a2c4218583052a 0x5a4054887289fb) (w 0x1b045528bfd115e 0x2742054c45d015a 0x1eb4054851100ce 0x14f41a0829109fa)))) (q (q (q (w 0x106c54588350df2 0x1a7437081771562 0x1ccc32b86190be6 0x1a44345883d0d1e) (w 0x1f4c25b84ad16d6 0x160c38d87c3103a 0x205c1dc84371052 0xce2033c7e30fe6)) (q (w 0xd04243846f08b6 0xcfc3c48521190e 0x1ccc06e83510822 0x1764414882b0b06) (w 0x1c6c288828d052a 0xce63f988170fc6 0xcfe1fc845918f9 0x176463e852d19b5))) (q (q (w 0x27421fcc7e30a22 0x127c19f83f908ca 0xce640b83390bb2 0x1f8c3f988f90231) (w 0x23e408e411981ba 0xa440cc82df00c2 0x1f8c3f980dd0232 0x218c3c141198e36)) (q (w 0xce43d681190e66 0x1f0c033880110ce 0x1fcc40b83b9086e 0x339a033c82b0fc6) (w 0x466643818d180a 0x16c219cc4af1075 0x170c48e83f9895e 0x1f8c3f983b90926))))))) (q (q (q (q (q (q (w 0x11942e2441b86c6 0xce227ecc991a26 0x106c3998a2d031a 0x32644e884fd1002) (w 0xee421b882900ce 0x1f8c3e187f3102e 0x1a8455840678e36 0x2f14494418d9642)) (q (w 0x184432280ff08e2 0x13dc6468acb0d9a 0xd3c25b8583052a 0x2a2a07fc7c1069a) (w 0x1b8449585a90842 0x1aec347802f0776 0x18e431f847b0bca 0x2b2c366864508e2))) (q (q (w 0xd3407f80df01ae 0x160c25b87c1069e 0x20aa07fc29509ee 0x1eb407f83398d5e) (w 0x1c6c3f1881d0fa6 0x3fe3f980351052 0x2a20dc1450c21 0x7942f48b5300e6)) (q (w 0x1844319829105be 0x12dc0c686f91596 0x1fcc38d87e31056 0xd743e1806701fe) (w 0x1ce03387c301fe 0x321c290846f0ae5 0x1c6c14a841106a2 0x127c08c878c81ff)))) (q (q (q (w 0x1eb42ec80ff0e66 0x20a414685830e36 0x1cca07fc7f3006a 0x184175841110a6) (w 0x1c6c3d682950fc6 0xcfc2a889d08233 0x5721a8c5d9093e 0x119438c8573048e)) (q (w 0x127c1a88c050b66 0x34c06e873310a6 0x17643f980350e36 0x3fc4154351851a) (w 0x176408c83510d6e 0x140c689855c81ff 0x20341da8ce909e2 0x6a40d7847d095e))) (q (q (w 0x1fcc38d81a108f6 0x184441e8613115a 0xcfc13e82d48233 0x127c148828904fe) (w 0x472059c5d90166 0x2cc39980dd0232 0x3fc1ad872b00c2 0x1cc40088670bb2)) (q (w 0x1c6c3f187c300ce 0xa34669876080cf 0x5dc18c838a80e7 0x1b3c1e6882a81ff) (w 0x20a407f87330926 0xb7c16981dd00e6 0x1eb41ad80f9051a 0x1f0c38d80670206))))) (q (q (q (q (w 0x32445741198fe6 0x1b6031806d13a2 0x1f8c40b85110231 0x124c36783388193) (w 0x4663f980351052 0xd6c1c88c2d0631 0x5a416a411d82ee 0xd6c1488289027e)) (q (w 0x113c53a41a182ee 0x1b42a480a884fb 0x1b60d0817706b6 0xeb435a8c490b51) (w 0x1a740698bb310aa 0x144c558827d101a 0x1f4c4158583096e 0x170c38d80610fe6))) (q (q (w 0x68408e806d0df2 0x20a431381190e66 0x1f8c06484f7006a 0x1eb41ad810101f2) (w 0x1fcc38d80670206 0x265c02e406d8f86 0x137437c8137090e 0x11642608b5502d2)) (q (w 0x3012054c71b01ba 0x203405a816f0bae 0x6a40d78cc9185a 0x29c438d80dd18a2) (w 0x2cc39980a91a26 0x1764395806110c6 0x1f8c036880110ce 0x40c3d6835b01f2)))) (q (q (q (w 0x1f0c3f9871b00ce 0x1b663187ac80cf 0x11c455040a98fe6 0x191432b89d90026) (w 0x1b8c36e86cd0c22 0x1f041a68741028a 0x24d4415853d0b06 0xc6419482530496)) (q (w 0xa5440e87d30722 0x1fcc38d87ad0206 0x2ce414880d09c6 0x179c32a868f199d) (w 0x1914238863d1542 0x37c06b8c3d0d9a 0xd3c25b8583052a 0x2d65f087c1069a))) (q (q (w 0x20743e985c31056 0x205c38d87ad0fe6 0x20aa064c32d1052 0x2cc1a083630f82) (w 0x1ccc19681770192 0x1eb43f980f70152 0xa3403388170e36 0x19c07b8c710f86)) (q (w 0x11a426f40a9902e 0x2ce40088670bb2 0x2a603387c30152 0xe4441583410f81) (w 0x5dc429871913ee 0x4662368a008193 0x1eb438d8be10fe5 0x179c5f78752823b)))))) (q (q (q (q (q (w 0x11c431e811d01ae 0x1b3430886450026 0x1f041a7834d187a 0x3242e1882b0b06) (w 0xa5440e87d3051a 0x318c39980f70206 0x1c6c01a88290f5a 0x191440540138fe6)) (q (w 0x214c2e1882b187a 0x3dc406801305d6 0x1eb414a8c630e66 0x2a405987f30e36) (w 0xa92009c0670f86 0x2ff4054c1dd00f6 0x1f0c1ad80730f1e 0x296c59289d080e7))) (q (q (w 0x1b3c4158c9907a2 0xe3403988290926 0xb7c146835b0fe6 0x1ce39987c30d12) (w 0x173c41584151051 0x1f0c39980730b86 0x1ce3f9801300ce 0x1cc07f80a90015)) (q (w 0x1a2416f828d06b6 0x1ce00980670f86 0x19a054c1190df1 0x1ce03988170ee6) (w 0x189c2f4807b17f9 0x3261ad828d05be 0x2ff457b80630045 0xe4414481a1027e)))) (q (q (q (w 0x5dc1ad88530e32 0x16c1c4402381ee 0x152c62e82268233 0x4fc123856d0a92) (w 0x3dc0ab815d14b6 0xe1c1ac8318823b 0x47424386ce82af 0x3240bb811901a6)) (q (w 0x8c0ab80f7101a 0x160c25b8b6b0e66 0xd4414835d1056 0x1cc03387f30e36) (w 0x1ccc05487c30026 0x20ac2c184b716d6 0x1f0c009806706ba 0x1fcc03980351052))) (q (q (w 0x3e402d8c668233 0x15840d086f90a06 0x1ccc01181190522 0x20ac2c184b716d6) (w 0x1c6c01a882906ba 0x4c03980c90fe6 0x19c05987c300ce 0x1dcc40b40138f86)) (q (w 0x15cc5998c388047 0x2ef430840678ad6 0x1d745de869c80e7 0x12dc03981211762) (w 0x1ce4a680fd01ba 0x2ce2dc8a9318c1 0x1f4c03980c99056 0x253408187ad103a))))) (q (q (q (q (w 0x1ce3f9871b0fc6 0x48434f8bb10acd 0x1cc41480d10d66 0x1f4c06e894d01fa) (w 0x4c3f187f3103a 0x80c58e40738e36 0x2bc13482d304c6 0x2ff4005836b03ba)) (q (w 0x12ac2738bcb0ed2 0x2be3d687e319b6 0x150c19083650629 0x2efc3d680af04f6) (w 0x305c42c40af8fe6 0x2bc41581199526 0x260a057c8290956 0x2ee4614805901a2))) (q (q (w 0xcd424783f710fa 0x160c25b86cf0efe 0x30a4497873a82af 0x89432780df01ae) (w 0xbec14a876b0206 0x20743f987e30772 0x1ccc38d80130fa6 0x25ea0d0c81700e6)) (q (w 0xeb4101c9d10a9a 0x1343ad8c8684a7 0x1f4c068876684c7 0x1c6c3f187f3103a) (w 0x34600980730e66 0x94e1d68c1704a5 0x336a13ec4c50eb5 0x1eb406880d304a6)))) (q (q (q (w 0xbec0ab882b0342 0x1f4c0398733015e 0x1c6c0098801103a 0x1f8c3f988170772) (w 0x12c436b89fa80e7 0x29bc29487450446 0x1eb4331869f03ca 0x37463184930d66)) (q (w 0x20a438d87e30fa6 0x2be00987f3006a 0x1a743ed822916c5 0x79443e89a901f2) (w 0xd143d683ef091e 0x12dc36783f30696 0x1f8c40e87d3177e 0x1fcc01a88290e36))) (q (q (w 0x123c21140d18026 0x8945ef811f0ce6 0x20743e987ad0206 0x686009871b0fe6) (w 0x684111c1e50a09 0x1a942f182270452 0x20a425784b1096a 0x94e2a387f3006a)) (q (w 0x40c437848f10f9 0x1fcc40e87d30f5a 0xa9638d83ef0fc6 0x151c13182530446) (w 0xd441480d11056 0x2bc399871b0fe6 0x28aa039c80100e6 0xd43b740af8fe2)))))))) (q (q (q (q (q (q (w 0x1cc3f187f31052 0x1f8c3b7807281a3 0x124c21181208447 0x9c446642d581ba) (w 0x1c6c3d681a10206 0x1fcc25a84b10026 0x22bc5c789808343 0x7ec0d08a37044e)) (q (w 0x151c6788bc30bc6 0x88c25784b71056 0x3443f98513101a 0x20043f1807300c2) (w 0x31a400541fb8e36 0x121c1a08bcb17fa 0x4c3f986cf07e6 0x33c41b7830e85bf))) (q (q (w 0xa9416f882b17ba 0x20341ba82e903f6 0xb5439982230a26 0x1f8c039806101a2) (w 0x1f4c38d80131002 0x179c09e801680e7 0x2f2425d83450c36 0x19a42dd814d1056)) (q (w 0x184c30b87ad115a 0x30c4081810101fa 0x1f4c06e894d00ba 0xd440b87e3103a) (w 0x2bcc37c8c870fe6 0x1c6c039849d095e 0x18dc51c40178026 0x173424e80170e66)))) (q (q (q (w 0x5e41484af00e6 0x3012068cb3f0c21 0x2bcc62c8337056e 0x60c237845b051e) (w 0x17409086f9009a 0x40c3d685bb01a2 0x1c6c39980dd129a 0xee403985cd093a)) (q (w 0x1fcc4148035102e 0x27420fdc0170fc6 0x1f7419f827b0eb2 0x1cc2e6849d03f6) (w 0x34409041fb9052 0x1c6c3f9873301ba 0xcfc04689d081a3 0x3442e6849d02f2))) (q (q (w 0xee400b81fb00c2 0x1fcc4148035102e 0x5e039871b0fc6 0x2434382814d19fd) (w 0x215442184bb097a 0x2ae430b86690c22 0x53630988ad01ba 0x1aa4232852f19b5)) (q (w 0x1704418836f102e 0x1f4c0a6882b0e8e 0x12bc03987e3103a 0x1ccc06e8be10f5a) (w 0x4c00b871b0fe6 0x17b4310814a83f7 0x12ec25e8945092a 0xdbc04c86a88297))))) (q (q (q (q (w 0x52c41585c11062 0xa3c5d880cd0112 0x3f4026818308de 0x17408d81210df2) (w 0x1f8c40e87d303f6 0x2f843d684af00e6 0x1c6c3f9873301ba 0x127c380405d802e)) (q (w 0x1eb408181591056 0x4c039871b0fe6 0x2714117863e8133 0xdac57d40cd86fe) (w 0x23944e2892283f7 0x7ec3ea82291792 0x179c1fb840113a2 0x35c07c81011772))) (q (q (w 0x1f4c090811f1306 0x1cc0bc871b103a 0x4c2c184af0132 0x1fcc25e84bb002e) (w 0x285c38280cc83f7 0x2154334890d0b22 0x184c30886171086 0x1f4c2c184bd03f6)) (q (w 0x4c00b87f3103a 0xdbc31b86a8819b 0x2ff43ea41fb8b82 0x304237828318b2) (w 0x20ac066804d190e 0x12bc38d809903f6 0x176039805d02f2 0x1ccc06e814d0241)))) (q (q (q (w 0x4c3f9881d0fa6 0x1f8c02e8061002e 0x1f8c03080cd0e36 0x1dba060c05d0e36) (w 0x3745f087ad14ae 0x1f8c02e87f30e66 0x1cc060882b0e36 0x2660fd809880bb)) (q (w 0x1cc060882b00ba 0x8a449d405d895e 0x295c1db87db1056 0x15d440b80d103ca) (w 0x20f442a885b105e 0x3e43098611115a 0x2f841eb81210f5a 0x1f8c3f9873301ba))) (q (q (w 0x17400980730e36 0x914326840a8183 0x22b44c786150cd2 0x33609086130c2e) (w 0x2e405f84250149 0x199c42a86011516 0x18f439882730cc2 0x160c52183450696)) (q (w 0x2e413e86f88173 0x18f411481550112 0x2ecc2f385fd093e 0x33406980df01ae) (w 0xcd4521834b068a 0x1f8c1ba881d0fa6 0x1cc06081790b1a 0x1c6c00b805d0b06)))))) (q (q (q (q (q (w 0x26205cc7f30026 0x2e441580998986 0x29aa05cc0c100e6 0x290c3c981ad068a) (w 0x374645862b066a 0x1f8c40e87d30e66 0x1fcc05c805d0e36 0x30600b80130b06)) (q (w 0x2a2c28883f50741 0x149c42a8be5092e 0x48c33086630356 0x1a6451a865f1792) (w 0x2ecc61485e70d6a 0xd1406680df01ae 0x160c19a8a430696 0x20743e980c10286))) (q (q (w 0x132438d87e30fe6 0x2e402e801700e6 0x1d343d640b98026 0x1fcc39980dd17c2) (w 0x2e441585c10e36 0x26403940c180e6 0x26606080b91056 0x1b8c2c8838f1515)) (q (w 0x179c5e487650dae 0x1ccc06e862b1486 0x14c02e881d0fa6 0xa3c039846f00b2) (w 0x1f8c04c8061190e 0x4c2c187f30e36 0x184026875b002e 0x1c6c04c8c870fc6)))) (q (q (q (w 0xdbc2528d12802f 0x1eb407c8183103e 0x1ccc06e8be107ae 0x264643805d0fe6) (w 0x1cc00b882b0e36 0x1f3460a8b2880a7 0x20ac2e08053031e 0x184237828f002e)) (q (w 0x1cc04c804d190e 0x21aa00bc71b0fc6 0x52a029c49d0b9a 0x2ee42f283f70116) (w 0x48425e84bb00aa 0x3f408080dd029a 0x2840568d1280b3 0x16437c818307be))) (q (q (w 0x46c58d88f10752 0x534090804d08d2 0x12dc40080531052 0x1f4c40e8017095e) (w 0x1c6c009873301ba 0x281403640598fe6 0x12bc38d87f30b72 0x17602c882b0e66)) (q (w 0x1d1405b84090c75 0x18844408663117e 0x124c16a85ed131e 0x1b606e84b1096a) (w 0x3dc69c83fd1a25 0x1b44008073802e 0x164415805d1052 0x1fcc40e87d30e66))))) (q (q (q (q (w 0x5c1e9871b0026 0x21644154059895e 0x1fcc41484ab10f2 0xf143f9405d895e) (w 0x1b600b8059095e 0x266211848f0541 0x2e7c247899114d9 0x212a050c0550bca)) (q (w 0x1be40ba8a01126e 0x3e408080fd0142 0x1f4c04c81210236 0x12d425884af103a) (w 0x1c6c02e801314b6 0x1fcc02c806d1056 0x13a442740a1802e 0x13945dc847c8173))) (q (q (w 0x108c41e848f07ee 0x123c01840c18c22 0x47c5dc80d187ee 0x1d4c12988170182) (w 0x12d4258881d0fa6 0x20343f9806d1056 0x16402e801301ee 0x28406b80df002e)) (q (w 0x327c1bf414b8e36 0x22b4334848f109e 0x53630986170846 0x53408f80f910f5) (w 0x52c17481af0342 0x12c41ba881d0fa6 0x1fcc036882b096a 0x17400980f7101a)))) (w 0x52e00b871b00b2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,93702598165064096694992915),(1,2040039),(2,68916187962248216017543208),(3,56221839806623085169639464),(4,940872212478506147679471943739),(5,1097860),(7,84121834520616),(8,153933305790469),(9,136349642915893),(10,1459208065542299657),(11,136352864862261),(13,515044718533180521813973803150),(14,136902620217416),(16,136901613223976),(17,136354878529577),(20,1139536065150394423),(22,7416329789343385321605),(24,4612140935322240917521),(25,20771337609743961784390301034488209425),(26,1139537709519003701),(28,6936846558568276579038940359131208),(31,136901412487222),(32,57430138351365318950174864),(34,1121479873723170840),(35,109414159147143),(36,828757448319205416),(41,139103322226889),(44,1116978479696175157),(46,1117003219043582047),(49,14832746653),(51,1153060609472692400),(53,84121834545192),(54,1116976278995198005),(55,110510113611816),(57,77078319276462177046954037),(59,84121834528808),(61,110510113595432),(62,84122371432488),(64,1117003217700716560),(65,110511187370024),(66,16710533160),(67,7379382251952721133609),(70,140752589529248),(76,46691668915618234594940739761759232020),(77,8117504253867792375965),(80,9150269661035987640340),(82,1216014784571498502),(84,1117003220318920720),(87,1148557007965839517),(89,140204713115831),(90,21104029996760417688566825223033626649),(91,1441196415341699081),(92,1387168615392305205),(96,25669016446495730017438787215604196661631939395588),(97,122105418783589787157012497),(98,10537312308),(99,67102393526067036201074820),(100,139104865411198),(102,170158797070213365444500573038952633663494),(103,123708816695429),(104,8275532635339963777028412878110737),(109,3468379737511575101460),(116,6789122479187865673780),(118,10268876852),(119,59243416400315122732539956),(120,10537312390),(121,1139547058992586925),(122,10000310324),(123,1876169),(125,156340611225826199587454925324633355531647176175028343143189913606),(127,7121298997547969659037),(133,10268893316),(135,7010591510957118398614),(137,7563885725885284810792),(139,3800452665382795747390),(140,1148557009845190813),(142,41875712476801352097097444054101368980),(145,572025879401078832),(146,689133765310586932),(147,1139516820946296884),(148,3579082721601907925009),(153,16711360552),(157,1270064574820999191),(162,1860056471602651158),(163,12953264180),(165,9150269661035987640328),(169,6936818032816577216652),(170,5111711971772292256281481385705525),(171,1416267478904515311246132898013367328699752473),(172,571992890495377430),(173,1144040757645615145),(175,4612122919274463797284),(176,3209981195944441618440),(177,7674638251220450508936),(180,932349587209011350),(184,905329640322834567),(196,869295893689606294),(198,3579091728798478155793),(201,7674714813513627435144),(204,8301904129064732852369),(205,1031419432960950324),(206,51509734987502575441508606129801043986),(207,623991297720391897348741439529),(209,5030535291636561665014521515900981),(210,14765301894),(211,13221544068),(218,95118829191208),(219,103366442385460),(220,95118829854760),(221,9335083926779052867624),(222,90718635196456),(223,125905154768936),(224,15369019432),(225,1148544911391768617),(226,125905155432500),(227,774709854475821097),(228,1026915284114505769),(229,1144051204818452534),(230,15033639008),(233,122105418783585388774916118),(235,255041944812201889348811350041),(237,571992890495377428),(238,100617059360808),(239,96218475716648),(240,127005338427432),(241,100616522227752),(242,127005875298344),(243,127004801294376),(244,1387168612170965012),(248,819750800901324841),(249,101166076821556),(250,9150449853405432553513),(251,1540284404982276118),(254,77078319199902630703136940),(255,2150183025642303247206571399487492),(256,15237506057474526461990),(257,1148554259321159863),(258,6789194543930004275240),(259,828759099600830504),(260,9150449853405433364521),(261,828753601908244520),(262,828759099600601128),(263,828759099466383400),(264,136899399221272),(265,10268876934),(266,17614096561584327188257083269163991089),(267,38085074311363111413989420),(269,1135017615338299433),(271,103366442254388),(274,292768064330965014),(275,12483674284),(278,136901614297140),(282,9150657026126594252839),(283,12819341489),(284,29059702849),(285,140753461969069),(286,3568500365629886830938179284745815317526233092),(287,55616491349509745183883285),(288,1031432075666169897),(289,1393940871747516479141375800033539079272562696),(291,138554371768461),(294,571996005338413012378173497369),(296,4095636594410358448172),(298,14905469169393964777511),(299,1711436585126035507),(300,1720444885033271343),(302,564563529583925776382690467982),(303,1387138925357015081),(305,9150485866799759040521),(306,140204712902876),(307,7563957790077264994440),(315,112713431982120),(316,97318524297256),(317,11879702568),(319,990898032773144724),(320,628941246813422564797955842184),(321,7674624743720103247912),(322,11879686184),(323,1148544913472233662),(324,12953534641),(326,12953460776),(327,11879456808),(329,4685909894469454848025),(331,15975429841075831218202),(333,1878070867561734170),(334,1396163716931960851),(335,53171269989668312690467255199698788410),(341,103916265316404),(342,8523427199631601614981),(343,106115557072948),(344,103365100077108),(345,846777896022474804),(346,106115287646248),(350,11437445232199360462895),(354,1144051203006005272),(355,9408744807232529891380),(356,125908846583941),(357,472950223541218124266982146088),(359,101167351906367),(363,106115288719412),(364,101717106917416),(365,101717107744820),(366,842263300809064500),(369,1265580220942393389),(370,101717107744808),(371,136901614297128),(372,9150449853403419287593),(374,7084382990301290471465),(375,139101711081605),(376,519972560685230348484481522552444830597164),(377,7674683292164526555269),(378,1135012671898484789),(379,139101174177832),(380,16711688232),(381,563003285842878534),(382,136901614051368),(383,139100905775156),(384,1139511322648936488),(385,136902620020800),(386,828762946817654836),(387,864775247806136384),(388,103915527053364),(390,1031427681042202664),(391,1148527869498474630),(392,123708212748441),(393,8301967162414870962312),(395,123708011642932),(396,106115557081245),(397,139101174431904),(398,7674624745369370665000),(399,139100905914420),(401,1148524020133707828),(402,106115556941876),(403,139101174472756),(405,1253462),(407,140200014716980),(408,101166680801332),(409,76169411045734636842025012),(410,423386198627786759),(413,35738087776278),(414,140204712501300),(425,869295895434592406),(426,12953575596),(427,140200686117036),(431,106115691421853),(432,15369576601),(435,9408879909721375940648),(436,140204712976436),(438,140200551833772),(440,17114325164),(441,628940642424331266672850813070),(445,3579091732649453535280),(446,1441221704109383721),(457,16644644964),(458,1148554256770580534),(459,12617996332615961337863),(460,9445602263833748308020),(461,30226798351064124178899015),(463,126035128835749417312296977),(464,1648378493358686254),(466,1042469140390452431277776936985),(467,941365585241481348),(469,1067479018990174260),(470,125907839983764),(471,101166747983924),(472,1148524020200898612),(473,563003286044237904),(479,292756517445353489),(481,807160482324201356930176049158),(490,1139536060319146121),(491,423386195406536724),(493,12101960372664677203976),(494,114362699423877),(495,9150598491436335333521),(496,172884213550897369328041037776403357384728),(497,16711123008),(500,140202833731774),(502,77378373754336014173110312),(503,68725987065947),(504,1148557006153965620),(505,572025878461554750),(507,15053020595190753755202),(508,140754602672223),(509,140203236368577),(510,1148556458747240655),(511,1687756),(514,193520556818509),(515,114860939934234693262360653),(518,7564011834922329342097),(519,140202833838287),(521,7637843850511506276487),(523,1067478469435760772),(525,1265581320789745686),(526,3579091739247999639577),(529,10367633172710677823553),(531,188022327468054),(536,1121496923536334900),(537,11437373169107428777991),(541,72241841050086835198623894),(542,8228180198765087563912),(543,1148515222295814196),(544,1148513574035103796),(546,21103644608691702168149693365915688980),(549,15237582629110666403887),(550,238713322655129605),(553,1013430876330598560),(555,7637857366808617689224),(559,1153045213423935648),(561,175930383802423),(568,114859316620756203868667949),(569,112713432015001),(571,227054990180374),(576,4612122911576070422557),(577,103366442131508),(578,15827855906080555753498),(588,58488547095799759462933123253595029532),(589,15101305038),(592,435607955214782188190436114303638191620102),(593,1117016417478754461),(595,16980353230),(596,1148544912062472232),(598,12618689949082996949014),(601,1144040762612105257),(604,12987079838376689000521),(611,8191286718313780134033),(616,12986944728738600443921),(618,42208100602875657554710113780989698089),(619,136349173801092),(621,1153045214430617760),(624,16980385952),(626,262474421489161483201370275844),(630,19647332212727235012272150),(634,1139537705760907317),(637,115465033918157287552933975),(639,136353469268113),(640,7674552683927042113669),(643,9334737104521325355032),(645,1153060607593136180),(650,136896043286552),(651,33551455035463848864268334),(652,15369019444),(653,103366442295348),(654,127008962437172),(655,12987079838376689066064),(660,1585320400987480137),(664,77076695566629534834950196),(666,6493974569610130808872),(667,84121833873448),(668,81922609283096),(669,16711123030),(673,12483698728),(674,1648386740299874350),(679,15033171992),(681,9445881510652964102334),(682,1148544912465666193),(683,125906430500916),(684,138548733771828),(685,819739251532431414),(687,100616321048628),(689,4686035998007800373303),(695,1153045214564720793),(699,1491011),(702,140754199715892),(711,110513871790215),(714,175926222856209),(717,15238595941778422685775),(718,1153060609472446652),(720,138546787024920),(723,5030513005692728290866910381350965),(724,115465919361883271307444302),(729,1876173),(730,1013422629590343732),(731,15369347124),(735,169880385536022),(740,617028887238615060),(741,1026935627428962436),(744,1711436585126076445),(747,15369609380),(750,9335043388883103547537),(751,1072088114281993257530501275686),(752,27917819952),(753,140203706269883),(754,1787965337157812228),(755,1823994134176776196),(757,7674764375102713897012),(759,314467903397401870129397424169),(760,2089209),(761,3547445),(762,8052730660229118212312928069328921),(763,178283314408939000453610389508),(764,21103644608692004916113431087076843545),(765,11437445226701668032534),(767,3350799),(768,3481873),(769,15975173135896802664489),(770,3252501),(772,3456759802112935742742340370331298469932892181),(773,3350805),(774,1992356458997481521156),(775,3252503),(779,3514649),(780,3547417),(781,3318043),(782,3350811),(783,2629917),(785,3547421),(786,139104932274228),(788,77682302390743850795761800),(789,423386195674996755),(790,936859236700463144),(791,3252519),(792,38388006936200202005422109),(793,1261048030589820950),(794,1769972931565568044),(796,1783483730447679532),(797,262470492148165809933201719312),(798,1819512527466643500),(799,1842030525603495980),(800,32038674262801896899411984),(801,8301904129062719234088),(803,3925075450783760369066426662858031348259635206),(804,828762946817548328),(806,762603104460553606615871422470),(807,3800358072196891090951),(809,16711139414),(811,3547447),(812,14499618272979467206722),(813,14794766178158820032578),(814,4686035995257544826928),(815,14906410433264178700329),(821,3547457),(822,3252549),(823,3252551),(824,391842307055493139),(825,14942340130748496445506),(826,3449161),(827,6490685541978368007296442444554281),(828,15237560095721850101786),(829,2150098843603716459575852614696964),(830,229256362475570),(831,36264691438284659809163575032249929333343424708612),(832,58336316175706580385792040),(833,139104932274216),(834,106115154288692),(838,3449175),(839,3514711),(841,707149264204210309),(842,74960189925075398151012497),(843,835670),(845,140203236507841),(849,9150287691929185165399),(852,140202833707198),(853,3416421),(854,3449189),(855,140203236327617),(856,4021840609816753848364),(862,936845490053587080),(863,15101321420),(864,7674624745370176069774),(865,17114833121),(866,140202833862860),(867,1843409),(868,15237582629114357489719),(869,1139534414272954502),(871,572025878663102551),(872,762603103169222970812420751366),(876,16711606425),(877,12618644930128079413273),(882,88520953921552),(883,15090877874001274216489),(884,1365185175439756402694),(886,1035907084031696912),(888,16711606312),(889,16711606324),(890,9408758316381741719697),(891,6789108968389319204997),(893,4686035998007800373310),(894,16711360564),(895,2072825),(897,32946918338680239438708780),(898,14094753694022233497647),(901,548888),(904,6789122479188066345000),(908,76170850058410522416980125),(912,140754199715880),(913,314474552489409746191140593681),(918,1261055727171215367),(920,14906410433264178700305),(924,563003284903239725),(926,101167352086678),(927,1013423726082072711),(928,14093884498193632993367),(929,1040432680737505320),(930,1585335794821365789),(931,17114652897),(932,4685936901221664596009),(933,1585320400987480081),(935,1148544913942257870),(936,292768064196722724),(937,1117003219042893840),(938,140204712960188),(939,74959193782850228369039400),(941,86321394679848),(942,8032705751221024315005589015511069),(943,38388006895661207014055961),(945,762604010232545085105524555817),(950,21104029996758603524979576041539805209),(951,136354877481001),(952,1035909834756816920),(953,136352931569705),(954,1135033008501088297),(955,139104932896988),(956,436900847075991600),(957,136904633532512),(958,154485746114577),(960,126457327190149),(962,140202833682589),(963,96721740135360661652807745),(965,9150503891651683033228),(967,139101174472878),(968,1139521219596877969),(970,905324690909896839),(971,140203236270257),(972,16711688244),(974,12819292332),(981,4685896380920115945494),(998,7563957791726800871560),(1003,123707407442073),(1016,1148557005885464733),(1018,139102986444974),(1019,139101174423705),(1022,139101711081625),(1023,140754199961753),(1025,16912449632),(1028,990902429678772372),(1034,2576175538225075449395465035399212),(1041,139103590424753),(1043,210560839303216),(1048,1153061707239055532),(1049,623991299749646355789112582185),(1050,1720444885033271358),(1051,1860038328989564950),(1053,3468379737509561810952),(1054,3383639),(1055,3383607),(1056,71939609054679745840750600),(1057,3416445),(1058,563009333559525456),(1059,4612235513113774637133),(1060,421971238626495623837783361260723659489286),(1061,12483698833),(1062,423386195406520339),(1063,169328750534692),(1064,9150274186628532019249),(1065,140750441873565),(1066,3383679),(1067,38388006895682650913644599),(1070,101715093749800),(1071,140754602811564),(1072,869295893421146248),(1074,38388006873149807222235177),(1075,136350247157824),(1076,4612235513111626752041),(1078,1387190605624811561),(1079,436900847076171798),(1080,3137889),(1082,101715093651496),(1083,17114833145),(1085,140200082071702),(1086,144295842370696158860698991028647724523542),(1087,436900847076171846),(1088,3514721),(1089,2892097),(1090,176478126587984),(1091,3726535066005522481193),(1092,170158797820741757707318536198358858645524),(1093,101709120864280),(1094,55011880739633654970171446),(1095,14093884498192558989367),(1096,93545788386145527065908552389117127930400909899743238),(1098,7010469897823791005838),(1100,123708817088660),(1101,1860020734655873062),(1104,136349710721076),(1105,1040442027123286151),(1106,262470492037476332793191841836),(1107,1148524020201029785),(1110,3416373),(1111,16644096132),(1112,247727118509875222),(1116,1013396238090027144),(1117,1720444883154198590),(1118,140202833739929),(1122,20871389246),(1125,1711437685778554909),(1126,292760365736050696),(1128,112713432014996),(1129,37783433305389451108974621),(1130,7674638264415596716168),(1131,176480005865564),(1132,905307647808536721),(1133,38387896201690914952200230),(1134,1026930673116053545),(1135,11437553318590417354790),(1136,27649384510),(1137,571992890495352870),(1138,572025878327337022),(1139,76775054583194764662980750),(1142,572025878327337015),(1144,13758963848),(1145,130857387540680),(1147,66497856833787026402869393),(1150,194072191909980),(1151,563017030140919888),(1152,169328482099236),(1153,1540300898059345990),(1158,208915733127260),(1160,23689961534),(1161,436900847075991614),(1162,4612235510912603635741),(1163,14093884496543895789647),(1167,77380550641284494938177735),(1169,563017030878896190),(1174,2576140869556192473976843096408108),(1175,436896997912944662),(1177,314470321470415540720478142508),(1180,1261030437330010129),(1181,945824577910268267328631742508),(1186,14610298737421724516418),(1189,176480005750876),(1191,141303955308668),(1198,2398355975300804952081),(1202,4685896368825488023572),(1204,1261038134985170951),(1205,3449113),(1209,1002816059322052934992117514246),(1213,140203706269879),(1219,292768064330965030),(1220,1157563659410440256),(1221,13154549853),(1223,1878069770264682516),(1224,1589839394112970772),(1225,3579091736498750930966),(1226,114859759716414395868110913),(1229,16711688375),(1230,120956547833989),(1234,16711950520),(1236,15238051027666000945239),(1244,77379960255388947934740655),(1245,1148524020133732502),(1247,66497856797758229383905413),(1248,16644079623),(1249,136352864460901),(1250,15053034108739421585474),(1251,125909182554260),(1253,1121496923267866772),(1254,1720444885033402430),(1256,16644686028),(1258,1116993323170717828),(1260,1878068121399894035),(1261,2555846072995808093765112258986025),(1262,292763116193054756),(1267,4686035998008270356542),(1268,855785096552194183),(1269,1585336894333083677),(1271,11363649242107862032389),(1274,62871559003799854209179781),(1276,25503432811),(1278,208915598639163),(1280,9150521919795161702545),(1283,140202632290487),(1287,210015244607582),(1290,175926222889001),(1294,1711436584051941421),(1295,140203236507838),(1296,140203236311206),(1298,140204712624301),(1300,932341890627543180),(1301,140204712886460),(1304,4095636594410358423596),(1305,17114652838),(1312,1445725305884565583),(1313,572024229194113086),(1315,16980385997),(1316,136352864444457),(1318,1441187619047596049),(1320,139104865722574),(1321,136354877710377),(1322,1153027620231151761),(1325,16644710601),(1326,76170591772475986719899784),(1330,140754603008222),(1334,1585335794821341201),(1335,1585335794821480477),(1336,123709823656081),(1338,3579091732646768836616),(1340,4612172442925433020438),(1341,37782510824075525693349910),(1342,563009333223759920),(1346,1035953271506206761),(1348,4686022494356415168604),(1349,1720444885033402462),(1353,17114833101),(1355,17181958319),(1356,16980385945),(1358,3456759802611396243640586916833859183545827332),(1362,7674638256168252850309),(1363,1148547662855405744),(1364,175926222888977),(1368,1585320401457192977),(1369,905324690909896837),(1372,169328750534676),(1373,139103322013844),(1379,4686036005155297222726),(1380,101165338599559),(1381,227055460081686),(1382,828750302635262087),(1391,1135044007576961048),(1392,563003285842878486),(1394,1153045214564786336),(1396,4685909891719199383574),(1398,140754602934447),(1399,120959769223301),(1400,1540278906014343187),(1403,15503843529),(1404,140203236384969),(1409,140754602811582),(1410,139104060145821),(1413,905324690440110213),(1414,292768064330940438),(1415,1589806406750773265),(1417,2040033),(1418,1026874047126208553),(1419,115457101809195093984813111),(1420,2040001),(1422,16980418724),(1424,1261048029516054545),(1425,169328482099220),(1429,1139534414273028249),(1431,86321931657268),(1435,140204712960220),(1439,227055460081734),(1440,4685968444013859700798),(1442,140200014823574),(1447,9150409305613543809165),(1448,2576128490155799620174094440783916),(1450,1013423728363749521),(1455,1860038328989442073),(1456,572025878663118877),(1458,15385147558008279416877),(1461,563017030140936221),(1462,1585320401322975249),(1466,140203236270270),(1467,855785096552431751),(1468,127007486189734),(1470,1540282755445891091),(1471,1540287703248609302),(1473,2576128491667288936085707345477676),(1475,1116979029519540358),(1476,1010265461440143036158426333250),(1480,6247229765881803170348101124898822),(1482,262470492037476332790507159556),(1483,14906410421716555063337),(1484,1035911483957256216),(1485,1387164214258737193),(1487,119687567288493311217205314),(1489,120959769190533),(1492,15973802119),(1494,14027399313),(1498,8449347462419258081413),(1499,1540282755446136851),(1500,15089828501747556081668),(1501,1013431975908999325),(1502,1860043277261791305),(1503,4685909891719199383577),(1504,208915598770235),(1505,140203236376776),(1508,14905541226988472623148),(1510,6936696433977169444957),(1511,14647106643980540108804),(1513,1711436586065633325),(1514,1387164214124453908),(1515,5152286693895594611872493982589064),(1517,7305658333200229924999),(1518,17114652870),(1519,14905446628856175190060),(1520,391843407707971604),(1522,1878069770264682532),(1525,8302034753246813429788),(1527,1261021641035620359),(1530,1387164214124494893),(1532,15369617605),(1534,136351724003460),(1535,136349710737540),(1538,136354543165644),(1539,136350650146948),(1540,16980418785),(1541,628940642424331268322118254734),(1542,31133418946813199999688726),(1543,172884213794315999365151217887529065201710),(1546,1148554259522642124),(1547,140204377366732),(1548,936859236700463239),(1551,127001042673703),(1556,15089733919008555704326),(1557,136354543050956),(1558,127005875363990),(1562,140204712976559),(1563,7674777876553801015432),(1567,6493961058811382956168),(1569,113263121064079),(1572,16644669519),(1573,136354743263273),(1574,136352931979401),(1580,936844940499099784),(1581,1860096056034598999),(1582,614084758006532751171349880980),(1583,572008834085085222),(1585,391843407708004377),(1586,1144040757645844521),(1590,828762947488784520),(1591,136352864460841),(1594,3468379728163981434902),(1597,1116976829959315588),(1598,77380403053827703516528797),(1602,10330568524684251570193),(1604,1265563178176536601),(1610,140754602811567),(1612,17114456257),(1613,9445746396615620960409),(1616,1585320400316342301),(1617,515045625780947561594479673489),(1622,936859236566245521),(1624,828746454008995975),(1629,1010191112170163810792387452994),(1630,1365185175439622160390),(1633,123708817023136),(1636,127006345191559),(1638,1712329),(1641,17249050688),(1642,900819987944882217),(1643,1035953265466482729),(1644,126459138613289),(1645,136354743509065),(1649,1720444882952609847),(1652,15503843526),(1654,71946615422695656987404639681611186180),(1656,17114652807),(1657,1010196854899879905402200621122),(1658,1013431975439507609),(1661,9298280511169976664088),(1668,1585335794821341257),(1672,983009019209995691254937231378),(1673,136354543149262),(1677,1035953273653952553),(1679,9187491968584946090036),(1680,572024230267854903),(1681,138555176222816),(1686,1265581320789745743),(1689,15503818953),(1690,4612140932571649646633),(1691,140202833682585),(1692,1148541614937571529),(1698,1724948480633724969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730340 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3460278c2901a1 0xfdc331848f17c9 0x6bc1358c2906fe 0x1be43a986bd00a2) (w 0x2840a5804d01a2 0x12d407b880d14b6 0x1fcc40e87d30962 0x5c02c805d0e36)) (q (w 0x127c69c40518026 0x20ac028880100bb 0x5c257805900da 0x166c4f5829e80a3) (w 0x220433184d3080a 0x1934322864b115a 0x1664b2834b068a 0x1f4c07b880d0192))) (q (q (w 0x37400b83d3103a 0x31d463187ad0202 0x1fcc009873300a2 0x2644537406d8e36) (w 0x14403688290926 0x1b638d873301ba 0x14e0298a471809 0x2860368801002e)) (q (w 0x198c36b89951515 0x191445685f310aa 0xd2c07b880d0c9a 0x1f4c415858312ca) (w 0x1b44008469103a 0x4040508829002e 0x1ccc02880dd07ae 0x32638d87f30026)))) (q (q (q (w 0x200406484c300e5 0x1d4a036c0a100da 0x48426984a1016e 0x22b430b88810cc6) (w 0x4041a5864d0c96 0x20743e983d712ca 0x5c07b880d00da 0x1fcc38d8013109a)) (q (w 0xa3c500407380a2 0x40c3d640a188da 0x20ac51587f107ae 0x1fcc028871b00e6) (w 0x1ce03688290956 0x11a42e68a4718f9 0x20a425580731002 0x24b2039c06d002e))) (q (q (w 0x1b5c545859b17a6 0x192c2f988551102 0xd14423864d0c8a 0x20ac1f985830696) (w 0x4041f7881d0fa6 0x20343f9805107ae 0x1c6c039801301ee 0x111c04c40c9802e)) (q (w 0x2661f78a750242 0x1a9c5ea80fb06fd 0x186445688430cd2 0x2cfa07dc6130c2e) (w 0x8f4423866109ca 0xfbc1518ab90aea 0xf5c08080fb01fa 0x198c05b84d281f7))))) (q (q (q (q (w 0x48632588ad1102 0x2f5402a80fb102d 0x1f4c40e80990242 0x1443f9806d0ea6) (w 0x1c6c03980f7101a 0x2d1204cc013002e 0x2f843d6809903ca 0x1441eb80c901f2)) (q (w 0x21ea04cc71b0fe6 0x3e4064809905d2 0x1fcc5f083d70f5a 0x4c028871b06ea) (w 0x48c45681e88133 0x18e439882730cc6 0x15602a85e50bce 0x179431c82290e79))) (q (q (w 0x1543a982e900ae 0x213407c8101019a 0xdd440e87d307ae 0x1eb403687f3002e) (w 0x25941a2834b03b6 0x4c02880730e36 0x1e1400b40579056 0x15c04c880100da)) (q (w 0x30a40fb8b8880af 0x34b41e0883d0d4e 0x47c41d86110c32 0x1a4433580b680e7) (w 0xf9c1da847b1326 0xf1c2094099809a 0x69c5fe81e313a2 0x1d4a05bc3a30752)))) (q (q (q (w 0x13405b8a5b0132 0x14440e87d300e6 0x2efc3d6806d00ae 0x20ac3f98035102e) (w 0x26600b871b0026 0x215444084fb0c8d 0x19843348a41107a 0x2a205bc10101ae)) (q (w 0x2dc1bf873104d6 0x1f4c04c81010bce 0x35c06f8051103a 0xd440b806d002e) (w 0x15c009882b0fe6 0xd440b850f0e36 0x1fcc00b80f7101a 0x179c3308730806b))) (q (q (w 0x106c0f28bef1352 0x1eb440e87d3102e 0x111c0684099977e 0x139403980a99326) (w 0x37c40e87d30132 0x160c42383ef01ae 0x14400987f31056 0x1c6c02b80f7101a)) (q (w 0x1ce00b80351052 0x179c1fb8a410e61 0x1be403981011772 0x37c40e87d30142) (w 0x160c42383ef01ae 0x5c07b880d00a2 0x20ac01a882900da 0x1c6c02b87f30026)))))) (q (q (q (q (q (w 0x179c696872c80e7 0x1cc4348bc9114a 0xfbc423834b068a 0xd4414858307e6) (w 0x144009881d0fa6 0x3dc40680d701be 0x20ac00b871b00ae 0x30145dd40358fe6)) (q (w 0x2004234889902f2 0x34c0368017006a 0x12ac08c403580ae 0x26601a806d00e7) (w 0xed41de8bdd102d 0x1eb2050c4471326 0x205c5108b5f03ca 0x20ec30880c1076a))) (q (q (w 0x1f4c05080d1023e 0xfbc06b80df103a 0x3dc40687f300a2 0x1d4c00980991052) (w 0xd438d8057002e 0x305c10140a180da 0x18e405c8bc0816f 0xde41bf8aa9049e)) (q (w 0x1a7c33585f31086 0xfdc22384d30d4e 0x1eb42f280b70802 0x28408181011772) (w 0x37c40e87d30ea6 0x1fcc02883ef01ae 0x20a400b80f7101a 0x1c6c02b80130132)))) (q (q (q (w 0x1af2050c03500da 0x5844ee804d04d6 0x2d3c0aa40b7852a 0x1eb4500828b0e7a) (w 0x296c0698175016e 0x121c1ba82e900da 0x203405081af02be 0x14400b805701ee)) (q (w 0x4c04c88290fe6 0x3e41ca40518e36 0x1be402d83bf02c2 0x28417481af00a2) (w 0x5c07b880d06ea 0x4c38d87f3006a 0xfbc054883a8027 0x226460a805c80a3))) (q (q (w 0x34c01a80131002 0x4e00b806d00ae 0x5e47384391885 0x218409a80eb17fd) (w 0xbdc009403582fa 0x14ac03340578f86 0x312c036c82300bb 0x10c00540998fc6)) (q (w 0xe142a58269046a 0x167418d87f51746 0x73c5bc817d14a2 0x20fc15f82c10682) (w 0x2e6c2878645102e 0x3dc4068013052a 0x10c3fb87ac8087 0x334c02b80130132))))) (q (q (q (q (w 0x1b32021c7c31052 0x20ac02bc8cb028a 0x13e44ec40998fe6 0x8cc30582a701c6) (w 0x2a2c48b8b5107ee 0x210c3708591106a 0x1a44345868f0be6 0x45440e87d3095a)) (q (w 0x160c3f984b70026 0xc644df40a1852a 0x28440b8743041e 0x20ac2438489091e) (w 0x4343d68bff001a 0x26439980e70256 0x4c0be828d114e 0x164c56586cc8143))) (q (q (w 0x160c3f984b70142 0x4c14688a71056 0xd2050c0130a6e 0x217405080a98106) (w 0x28602187c30026 0x1cca05bc38111ed 0x20ac25b8b610312 0x20aa05cc0130fe6)) (q (w 0x30625784b70d36 0x170c2a383630b5d 0x164420387628193 0x51436686450d3a) (w 0x160c3d5834f069a 0x32441540cd852a 0x205c06080c9819a 0x4c17087ad0a22)))) (q (q (q (w 0x1dba068c7f30fc6 0x21ba07dc7f30182 0x170c42987330926 0x3fc0f5876e8233) (w 0x10409f82890243 0x4341ad82d30d2a 0x1ccc07380cd0f5a 0x3ec009882b0132)) (q (w 0x1063f187f301a2 0x229c6378797102d 0x10606880130082 0x19444568b9b0725) (w 0x4c17087ad0bf6 0x10204cc8170082 0x1fcc06088170ee6 0xfec60b82868183))) (q (q (w 0x3243d640cd86c6 0x4c3f982e10132 0x2ffc05c40998182 0x464009803500f2) (w 0x30402087f30132 0x5c403c88ae8083 0x1040504035806a 0x4aa020c7c30086)) (q (w 0xbdc41440438a6e 0x10a03cc0130f86 0x5f4249873301ce 0x8fc37c40998026) (w 0x2204266844f0546 0x164c36b86d50be6 0x229c41584b70b06 0x1fcc3f18295051a))))))) (q (q (q (q (q (q (w 0x217403c809902fa 0x1f0c02080f90026 0x3fc351882a8133 0xb4c0ee828d114e) (w 0x1f0c04c87ad06b6 0x4c42e804101f2 0x4a03cc0790fe6 0x4c42e80790152)) (q (w 0x1b440640798f86 0x20a435385f31736 0x29545eb878e80db 0x117461b40998522) (w 0xa4404c835501e6 0x26402e83d48133 0x1b455886f90522 0xb843d6882b096e))) (q (q (w 0x1fcc3f1801302fa 0x1fd202ec8290992 0x326460b8a5115da 0x3e4669805d1526) (w 0x20a402087c300f2 0xf2452d8c1880bb 0x313409680eb0016 0x3dc4068a5302fa)) (q (w 0x1f0c03c80f900ba 0x1b7202ec0410026 0x187441a813b0536 0x1b61fb8b51114a) (w 0x19f435c86dd0b51 0x2661db839b0ce6 0x236c1a78517158d 0x1f4c20f8549046a)))) (q (q (q (w 0x160c3f984b7052a 0x2fe412040a1902e 0xe0c2b840a9855a 0x15240508017085e) (w 0x144c40680990152 0x1f4c243848f04fe 0x5f414a80f9103a 0x39c22783b30b06)) (q (w 0x144440b8b610e66 0x1f8c264882b096e 0x1fcc00982e10f5a 0x2e447e851e8173) (w 0x160c3f987e3089e 0x21542d440b99056 0x19cc5cd86b90c8a 0x26614a83b70132))) (q (q (w 0x3e400b80a10151 0x12dc2c180990992 0x1f8c41587d3103a 0x30640b87ad0fe6) (w 0x312a05bc0b706a9 0x1ccc07380b70182 0x121c244848f0926 0x144405c86f902fa)) (q (w 0x2de00982e10fc6 0x21544808ce31091 0x1b5c36686570be6 0x160c05b80b98b26) (w 0x20743e9882b096e 0xb843d68107020a 0x1dba05bc7f30026 0x1f8c05b836316ea))))) (q (q (q (q (w 0x1743e1804100f2 0x205c38c811c816f 0x39c13f880d0a1e 0x121c249873301ee) (w 0x3062c6801302fa 0x112c4808ce30339 0x1b3432b85f310aa 0x160c06085930dae)) (q (w 0x1eb43f9881d096e 0x8a060c01305c2 0x414060882b019a 0x4c3f982e10f5a) (w 0x1043e1805d016e 0x2a4406402380f2 0x205c15c85130142 0x12dc28885830132))) (q (q (w 0x1fcc3f187d3103a 0x123c24484c9002e 0x3e4415831b1052 0x1b202ec01302fa) (w 0x8a462e81d1083e 0xd041aa835f11b6 0x124c39980e700ba 0x1f4c2438489091e)) (q (w 0x160c25b8295103a 0x4c0be831b1052 0x160c05c87f31056 0x20743e9882b096e) (w 0xc6c4148107020a 0x1763f9801302fa 0x17445387970edd 0x20a202ec7e30026)))) (q (q (q (w 0xb4a036c7c30fee 0x39c1ad827f0242 0x1b424384930e66 0x1f8c3e1805d0f5a) (w 0x10407c80790046 0xc2c31a40998026 0xd4c24286b50452 0x112428885170742)) (q (w 0x2a2c12c851f0972 0x1b5442a8881106a 0x160c04c85930d9a 0x1f4c41584b700da) (w 0x1f8c07c8013103a 0x8c02e87ad0fe6 0x26ec3e1804100f2 0x1f0c009805d0f5a))) (q (q (w 0x8c03c804101f2 0x1f0c01a80128083 0x31a011c0410046 0x3ac26b403597fe) (w 0x118a020c8d902de 0x16245ca405d910a 0x290c520844901c2 0x12dc231805d03b6)) (q (w 0x2ba408381050692 0x1b64888ab080bb 0x1be403cc07d0eb5 0x1ccc1a484b700da) (w 0x1f4c40e87e300ba 0x4c41580230fe6 0x8640e38b1c80db 0x12ac2ee86f707aa)))))) (q (q (q (q (q (w 0x2660b980e70256 0x26437c8b0f1561 0x174399806d03ea 0x1f4c3f18ae901f2) (w 0x12dc1ba8013103a 0x8c1a482b90fe6 0x16aa036c8291056 0x162c42a85e704aa)) (q (w 0x6cc0d880d9006e 0x317c1128a430cc2 0xa54231875103b6 0xf1c60c40378692) (w 0x205a04cc27707fe 0x11cc1ff850f15ee 0xbbc4578a5b0132 0x3dc40680370e66))) (q (q (w 0x20743e9882900da 0x20ac25b80230026 0xa541a483e10fe6 0x12dc0118013022a) (w 0xb42036c7f31056 0x84a04cc2e503ca 0x6ec40640a1814e 0x205c08682e50a1a)) (q (w 0x2d84414810d0132 0x1fcc3f1882b096e 0x266009806d0f5a 0xb9408681730085) (w 0x1b43d6804381ce 0x26604c87330026 0xfda054c7e30a22 0x1b9c65089eb0a52)))) (q (q (q (w 0x165205bc6610d3a 0x42205ccab11106 0x15d41dd82a301b2 0x16a4456890308f6) (w 0x183c33b86b50cc6 0x1d744f585290cb2 0x215441e84b71942 0x183436840c1816e)) (q (w 0x31c1dd8478818f 0xdf42f9800d1596 0x304353866b107a 0x45403680b70152) (w 0x1f8c04c87d3103a 0x20ac25b80230026 0x7bc5ed40b78fe6 0x5c40b80b70016))) (q (q (w 0x1a9c33583790682 0x207408a80a90182 0x1b43d6810d0fa6 0x26405c86f902f6) (w 0x8c3f984b70fc6 0x2de26480131056 0x14ac2778ce917f1 0xd0400b80b707aa)) (q (w 0x304353866b06f2 0x205c05c86f902f6 0x2d84414810d0152 0x4c08a881d0fa6) (w 0x1b43d6882b096e 0x26426487f30fc6 0x1c463d40178046 0x2de52e80628153))))) (q (q (q (q (w 0x55414587cd0f15 0xa02060c01301ce 0x12ac2ee40c786d6 0x132405b80c08193) (w 0x225205bc02306ea 0x1e7411380a7027e 0x2dc0478095115e 0x39c05480c70192)) (q (w 0x2e437c86e5021a 0x1eb441584b70026 0x13243f987e300da 0x5c39980230132) (w 0x2c2c32488ae802f 0x4c086801705ca 0xe204ac06d0f5a 0x1244245883d0a1e))) (q (q (w 0x16543bc86611482 0x16201cc4b704ea 0x236406980eb1382 0x3dc40680390df2) (w 0x20ac25b881d0fa6 0x25400b83d30fe6 0x1eb4009810d0046 0x3134096403980da)) (q (w 0x5cc08680e700b3 0x4c01c8733012b 0x5e00b806d0f5a 0x2db458182390d4d) (w 0x16e4132848714a2 0x12bc01180170073 0x3840ff406d8fc6 0x263c5f2839f06f2)))) (q (q (q (w 0x1a7c2c388a50cd6 0x23fc139826f0d4e 0x20a4249848116da 0x1eb440e87d300da) (w 0x1fcc25a84b10046 0x2892036c7e3089e 0x1174056801b8036 0x2a4c1328a5110be)) (q (w 0x50c00b828f0b72 0x1b437c817b095e 0x24c08940998026 0x92429088448183) (w 0xc7404881b90886 0x31e26389d08123 0x2444e8845d1945 0x1f40bd81430182))) (q (q (w 0x1f614788290926 0x4dc0a4861f06f1 0x5bc0b580890682 0x2ffc00580a70a6a) (w 0xbd4249828f00fa 0x1be40bd80991052 0xdd400984af00da 0x2c0a036c0230286)) (q (w 0x121c52889130682 0x16e45498c1704ca 0x17cc2ef8b908113 0x41408382bb0456) (w 0x244c3bc815f0d4e 0x20a42498a6f10de 0x20743e9806d0112 0x8c3d68295002e)))))))) (q (q (q (q (q (q (q (w 0xa2c00d406d8fe6 0x5ec42f845d015a 0xe413286f914a2 0x287a00dc5b91526) (w 0x144411288170682 0xe601187e3002e 0x29c10980a90255 0x4c0bd84af02de)) (q (w 0x6b433d409181f2 0x1d444c382290b0e 0x2441a08371122a 0x4a437c8039020a) (w 0x12bc00d88290926 0x5c009881d0fa6 0x1f8c3d682950286 0xdd403681f50fe6))) (q (q (w 0x6b467640398046 0x161c3538105068e 0x29bc437891302be 0x224414849316d6) (w 0x20743d6806d0072 0xe601187f3002e 0x1b608682e510f5 0x24c233862912f5)) (q (w 0x4340bd8831018e 0x502038c07106de 0x5ec0b68071043a 0x29c005836f021a) (w 0x4a437c817b02de 0x50c00d88290926 0xe4036810d06de 0x1f8c0118013002e)))) (q (q (q (w 0x93c13882168037 0x2dac48987790b0e 0x12bc04488290926 0xe415c806d0036) (w 0x5c2d18013103a 0x124c43f401b8046 0xde4061837e8073 0x38c5bf800080db)) (q (w 0x2c8c4808019179e 0x198c41f883d115a 0x1814317806d0cc2 0x12d42588b9f0ce6) (w 0x263c3048be48003 0x1a7c29185270cae 0x123c68488450d4e 0x2edc1cb8cbc8033))) (q (q (w 0x17cc41e8b231202 0x426986a70d3a 0x1d5c00c80790df2 0x4c08a881d0fa6) (w 0x1fcc00d87330fc6 0x19fc5cf40018046 0x277424781ab035a 0x12c414a82750252)) (q (w 0x1ba40e94019896a 0x10cc12f8b231202 0x1984331883f115a 0xd2038c295172e) (w 0x180c28086c10682 0x2744353845d015a 0x1be433984011a12 0x12bc25884b50032))))) (q (q (q (q (w 0x1c40b987e30fa6 0x1ccc03988290002 0x8c00d87ad002e 0x20743f98013022a) (w 0x24bc07c86948033 0x1ba44c7403581ce 0x21bc0af869f020e 0xd4339848f1a12)) (q (w 0x6405c83ef0df2 0x45440e87d300e2 0x40fa87e30026 0x6c39980731052) (w 0xdd43d680170fe6 0x12ac05740018046 0x1ccc02180008033 0x2f201ac0130036))) (q (q (w 0x199c0b786010146 0x9d405c8595095e 0x2da021c05f089e 0x1be437a80a9012e) (w 0x5cc1b7810d0086 0x400c87e30026 0xd400b801b0e66 0x8ec42f40018046)) (q (w 0x994528854d08aa 0x161c48a40198b72 0x6e33988a517be 0x27bc5ef8bcf0449) (w 0x1b433188ad16ca 0xa540188b9f0ce6 0xd625a84b10926 0x145ff82130b4d)))) (q (q (q (w 0xd437c807d02f6 0x1fcc1ba881d0fa6 0x8c07b880d0f5a 0x305c00c88290106) (w 0x5c000801304ee 0x52406c813c806b 0x1b5c2f986230546 0x148c045861b0ba2)) (q (w 0x124c14a801b17be 0x9cc2f04043868e 0xa54021805f96ca 0x9c5ff40438926) (w 0x11b40208163195a 0x9e37c817b051e 0x28cc31e82bd102d 0x6cc2c385e7107e))) (q (q (w 0x41c33081cf0362 0x261c3a88915020a 0x20743e9822506f2 0x20343d682950fe6) (w 0x20a4011873301ee 0x4c13b8c170032 0x20da020c0170002 0x6cc36683b5179e)) (q (w 0x296c46985930c5a 0xa543f987d30b0a 0x3dc40680130f5a 0x10a036c4930002) (w 0x1f4c31c806d1892 0x9dc07b880d103a 0xd1c41480130002 0x17c01187ad0686)))))) (q (q (q (q (q (w 0x124c01187ad052a 0x1041a080271052 0x305c00c82f5006a 0x8c1ba808304ee) (w 0x1ccc0098001002e 0x2b2410981348033 0x1be403f817b004f 0x640fa888704ea)) (q (w 0x1eb414a802306ea 0x407b880d0026 0x296c1ee8bfe8033 0x6407381730346) (w 0x4c000802306ea 0x4c432482128033 0xd9c172878113aa 0x400b80190106))) (q (q (w 0x28406540358026 0x106086817b025a 0x10e23683a91959 0x9ac03f846d0081) (w 0x198c2ca837f0df2 0x4c399849317ca 0x203401a81af0046 0x2cc414800101ee)) (q (w 0x4c04a80170032 0x4ba000c0190002 0x65c5ff86810426 0x1f0c42e88010c86) (w 0x30aa00bc0010026 0x5fc2e088bd011a 0x64318882a8033 0x1eb440e8a991052)))) (q (q (q (w 0x4c0008801002e 0x301461584d8802f 0x8e24f818b019e 0x8c5ff85371171) (w 0x1ccc00980011002 0x14dc6364017802e 0x440082e502fe 0x5aa00bc013002e)) (q (w 0x15ba01ac14f0162 0x65c2ec8cc3180a 0x10600980011002 0x4400817f0025) (w 0x1384318882880bf 0x1ccc02087c300be 0x1060008801103a 0x17646618c9b13a1))) (q (q (w 0x1f5a02fc49f0316 0x5c020805f03ea 0x4c00088010f5a 0x400c880080bf) (w 0x6602f882b0026 0x5a01ac035170d 0x66202fc7e30ede 0xffa036c2e10522)) (q (w 0x65c2ec8cc309b6 0x1c600088010026 0x15bc689843519d1 0x440080130bb2) (w 0xd2c178407180e2 0x71c42782290d62 0x125416484f10352 0x24344068487091a))))) (q (q (q (q (w 0x215445688430a26 0x48c33086630a42 0x1c43e182750b2a 0x5c00987d30df2) (w 0x1f8c27a88290b06 0x1c641587f30002 0xf7c039c5b31895 0x1c43f1801708de)) (q (w 0x4400873300be 0x1c1414b8a3080f3 0x21544e68229026e 0xd043ce816b0cd6) (w 0x2d5405686d70d9a 0x344c486841f0982 0x1f0c0868079090e 0x160c038819500da))) (q (q (w 0x17c27b84f51052 0x200400987f31056 0x6639980190002 0x103c289874f1019) (w 0x17c00c87e3002e 0x2992036c0011002 0x200402f85c1097e 0x1b200cc0190002)) (q (w 0x440080191a26 0x136422c83a68033 0x640c583110046 0x17e00980011002) (w 0x5c60280730fc5 0x17a036c0011002 0x200400c806d093e 0xd6c08740198002)))) (q (q (q (w 0x203202fc10d05c2 0x2ffc01a406d90da 0x104415403581ca 0x121c46b85948083) (w 0x11a467a84d90f86 0x3dc036889880e3 0x9d41bf8663115a 0x1c4602805f0f86)) (q (w 0x20a42c180410f5a 0x6400b817f09c2 0x20ac00088010026 0x43402c40418df2) (w 0x128c43280350f5a 0x33d45f587c3090e 0x62c0a18469002e 0x44008b2b1052))) (q (q (w 0x301201ac0130032 0x104415803508e6 0x4c00c80011002 0x64c20c8c04806b) (w 0x1fc2358cf514e2 0x1040fa80268083 0x65400c807f002e 0x4c0008801006a)) (q (w 0x4341898d12802f 0xd400c807f002e 0x5e00980011002 0x11ac00b88f107bd) (w 0x200401a801900fe 0x6469b80130002 0x600088010026 0x1132009c6d90f4d))))))) (q (q (q (q (q (q (w 0xdc4034017835a 0x141c40d851506c2 0x400185771026 0x6600080031032) (w 0x9e38e8361101d 0x124c63186cf0f61 0x1e7c28887a6806b 0x166195870e8083)) (q (w 0x272a02fc1730e21 0x1264267406d82e6 0x1ec037800a80e7 0x1ee088800a80f3) (w 0x32ea03ec5f7023d 0x193c49789931852 0x22614a810301b6 0x179444887390c71))) (q (q (w 0x75c19d80df01ae 0xa540818be10c9e 0xc4211807c8117 0x2b841e084e5091e) (w 0x1514100864480fb 0x179435a8bf503b2 0xa545cf8659114a 0x195c54e408d89c6)) (q (w 0x16fc2cb8bf50dae 0x24614a848f0a46 0x1dc4049c2fd00bd 0x2560a180030e2a) (w 0x1c1a049c0e70125 0x40c0ac40978ab6 0x417c87b68133 0x1db424788ec8143)))) (q (q (q (w 0x28c37887a08147 0x429d87ef0f96 0x2c4c3f440a18142 0x432980010142) (w 0x144407b87d88143 0xc3f687eb0147 0x1fb428780010142 0x28600080a10006)) (q (w 0x2622057c2e70af5 0xf8c00040b18b8e 0x2e62bc8000816f 0x1f1c37880b50f35) (w 0x1ee43d987bd0f7e 0xc05c85bd0baa 0x2c4c05b80a10002 0x2b8404440b58002))) (q (q (w 0x209440283b90116 0x22608185771036 0x348a02ac84d00a9 0x1e9a045c7af177e) (w 0x28405a80030132 0xbec0ab40b78002 0x15412140c18772 0xd141a586cf091e)) (q (w 0xffa02ac4b707e6 0x15461483f7083e 0x23c401780050dd6 0x3dc57780790016) (w 0xfbc243848f0f3e 0x12dc36780c10e4a 0x2643d487a3006a 0x174c04585770b7a))))) (q (q (q (q (w 0x405080b90b8e 0x1142002c0b7016a 0x234343899300a2 0x1f420f80910cb2) (w 0xd1c468881107fe 0x34c06f80d701ee 0x1f9c19d8b0d0e6e 0x224458888915c2)) (q (w 0x206c41282950206 0x144a787b1100a 0x16f405a80030aee 0x28400080b90ba6) (w 0x852002c0010de2 0x19ac370837f122e 0x264c23f86910d1e 0x222406f80d709ca))) (q (q (w 0x1b3c24783ef0b06 0xd625b83f3068a 0x2a028c7c90fc2 0x14440024055801a) (w 0x2c64176857e80fb 0x22608a80050002 0x22e3f380f71021 0xc044899b0f79)) (q (w 0x17e422240898002 0x1ddc66b408d81ba 0x224046872f0956 0x28400287d11026) (w 0x197a046c0010006 0x2461fb85e71482 0x5c43e8bb901fa 0x206426a848f0912)))) (q (q (q (w 0x1425b8335011a 0xc40987d10b46 0x1dec04480a10002 0x2a044c0010006) (w 0x2f2457785e7005e 0x290c434872f090e 0x1d7c338801702be 0x6bc2c187fb096e)) (q (w 0x15e440388190ba6 0x1f7c3de80f70dfe 0x1f4440980891632 0x28400080050006) (w 0x42558776805f 0x23603e802e8113 0x3dc3dd850f0009 0x23458c87b5005e))) (q (q (w 0x1bfc00040998002 0xfdc29f8ac6816b 0x3f42478bb909ca 0x14436783ef002e) (w 0x242028c4b70fca 0x3f4080848f1772 0xd436783ef002e 0x86c0284017896e)) (q (w 0xbc0028017016a 0x5e04c80a1011a 0x1f2407b850f0f9d 0x1b7442189f8806b) (w 0xd400b8a0f0dfe 0xbc0508005096e 0x7200bc001011a 0x2c4c3fc401d81ee)))))) (q (q (q (q (q (w 0x23400b850f003a 0x5e0008005005e 0xbe00185f11035 0xd603e80170002) (w 0xfa42a6823b06d9 0x1f6287808a80a3 0x5c01a802f000a 0x1600085f10002)) (q (w 0x2543d3805d0e5d 0x145438a881b0db2 0x16438580031026 0x200bc001000a) (w 0xd6002888b0b02 0x1c9a02fc0e700bd 0x2c4384805f16c2 0x12dc44580010baa))) (q (q (w 0xb1401a800500b2 0x240201ac0050002 0x23614a82a3197a 0x2ef408281070c8a) (w 0x12dc574805d0123 0x1c5c38f80af0e0e 0x5c000870b0e42 0x2560028059006a)) (q (w 0x1ebc02f805d0e69 0x1c7467d8adf1042 0x1402c870b129e 0x2ba204cc0010b8e) (w 0xee425b80390122 0x1c92048c00500b2 0xe404887070126 0x1641dc8001096e)))) (q (q (q (w 0x4cc38f4091800a 0x26400080910127 0x1400b8035012a 0x38c08880548123) (w 0x181c16782a90532 0x229432d823308e2 0x1c1441a84890012 0x24342c88407122e)) (q (w 0x17cc421869d0dc2 0x1a2c41e868f0cd6 0x4173870b0d22 0x160c0028059096e) (w 0x3e416781168013 0x15625b83b908fe 0xe402a850d0011 0xb9c38b871f096e))) (q (q (w 0x25404c80910db2 0xd400b83b90002 0x1c92004c00500b2 0x72c38f401780be) (w 0x4288851480ab 0x1c52048c009000a 0x2400080030a22 0x267420b4095800a)) (q (w 0x5cc096859908ea 0x1cbc3b880890956 0x1e9c574805d01f2 0xf4c38585c70ffe) (w 0x25400280590122 0x17600080031026 0x2d84397877100d9 0xc02e88331032))))) (q (q (q (q (w 0x16425b80910012 0x14440008095000a 0xc004815b0012 0x2600085f10002) (w 0x16400084b70125 0x3dc389405d800a 0x9c3f2406d8e1a 0x1cd2013c06d0d06)) (q (w 0x20b4410803700be 0x1c2c05a871d19f6 0x40028027006a 0x1b6434187ae804f) (w 0x40028027008a 0x1b8c2f9808c804f 0x2ba44478105020e 0x1c5c38f806d006e))) (q (q (w 0x1402c80090e16 0x9c01a80010266 0x5a01ac00900ba 0x160c17e86d916d6) (w 0x9c01a8055008a 0x14004800100ba 0x206a00bc0010be2 0x16400184b700fa)) (q (w 0x842013c001000a 0xc1a01ac001000a 0x2c6401bc5150a1e 0x1cba022c0050002) (w 0x1f7c40c80190ffa 0x16415c80010006 0x238c0454019800a 0x5c0ea82950012)))) (q (q (q (w 0xd402280190a1e 0x660048017004e 0x6405a86d90f5d 0x1c7a00cc001006a) (w 0xc38a87090e92 0xda013c0050002 0x458c8027000a 0xc0cf881a804f)) (q (w 0x1d2403e40358002 0x9e2c68027006a 0xc38a850f00d9 0x4a01ac001000a) (w 0x1b6404b40138006 0x9c01a80130a1e 0x1400480010032 0x2600085f1002e))) (q (q (w 0x40028b130a9d 0x1440e140018012 0x17045e184590aa6 0x2613c88d4800b) (w 0x1afa009c9f50015 0x4a00bcae508be 0x4e0c082910b1e 0x4a00ccaf907fd)) (q (w 0x123c679401388da 0x19e45be8138804f 0xd641e84b10b0a 0x127c44c845307fd) (w 0x11607e85e4806f 0x126a01bc179006d 0x14607b8d3907fa 0x2fe455d40558986))))))))) (q (q (q (q (q (q (q (q (w 0x17620683fe80b3 0x2c7202fc0650015 0x2c12032c001037e 0xeaa036c00105fe) (w 0x1f6000806d05fe 0x1f8a044c0010df9 0x244a045c0010c4a 0x316c11a408d890e)) (q (w 0x118c62f854b0cc2 0x167c00084b7063e 0x14ac25b8817011a 0xd8404585ef0692) (w 0x4312408d80ca 0x428e876e8123 0x22c048808d0f5a 0x129a046c06506c2))) (q (q (w 0x1d5459b831f192a 0x234048882b0b72 0x1cfa046c32b0002 0x2aec164800b00fa) (w 0x2340e6849d00b2 0x1f0a02cc00101da 0x51c2ac80590dfe 0x70412640598002)) (q (w 0xac203eccf117ba 0x23600080c505fe 0x2062042c0010109 0x20a404280030eea) (w 0x25660488008127 0x290a032c0651051 0x18e45e480978b16 0x186450a837d12e6)))) (q (q (q (w 0x18ac3ae86a70cd6 0x207425b83350bea 0x30d440b40998fa6 0x20ac3aa831f0a22) (w 0x14ac03687330132 0x1c6c00080f70fc6 0x1f0c41487f300b2 0x166414809500ca)) (q (w 0x14ac669882300cd 0x1bfc414805906ea 0x21d40f940598126 0x19600081bf01da) (w 0x418b40678e36 0x2560a3871a8127 0x302c62c826709fd 0x2ed204cc17b06e6))) (q (q (w 0x95a050c001038a 0x148409f88df179a 0xf2c2b4884b046a 0x17422e843b087a) (w 0x168c26485db0572 0x110c1ed40af8b1a 0x31640fc839d0a12 0xddc279854b03da)) (q (w 0x26405782ab0612 0xd2402c85a30572 0x1a540bd83610fc6 0x2a4050800b014e) (w 0x205c399800101da 0x19d444085ef14de 0x3e433586571086 0x1b7c37087e30df2))))) (q (q (q (q (w 0x1c8c3d586e30dba 0xd8425b8349162e 0x16204cc7c300b2 0x301426c848711da) (w 0x271c1ff845902fe 0x404c81cd01da 0x1c6c033832b0f86 0x4192805c80cf)) (q (w 0x404a80668133 0x256000851880cf 0x2f7467881c3061d 0xae428888170143) (w 0x1941b0882b0fc6 0x1842032c71b00ce 0x1ccc131811f08ee 0x287411e40678206))) (q (q (w 0x1a9c34f866b1086 0xf6406a87450902 0x15dc08f80110236 0x124c081833b0572) (w 0x165c6848702814f 0x186417188430d4e 0x19c24980a70c26 0x139c03e88170772)) (q (w 0xdd440e82b90aee 0x24bc5708bbf1056 0x1943f9810300b2 0x1f640080f70fc6) (w 0x14641078c07040d 0x40df82b5051a 0x1f603e80a78f86 0xd041a486a91055)))) (q (q (q (w 0x14840818a788153 0x1642eb80a909e2 0x1f403287f3037e 0xf0a03ec0a70002) (w 0x179414e8af1084e 0x40c15c85770cde 0xf41e58508814f 0x117435e403d810e)) (q (w 0x1f0c0c686f90522 0x21e0818bbf096e 0x1abc678824d17b9 0x25401e80871056) (w 0x1f428888170a92 0x13241d683ff0fc6 0x3dc03281150fe6 0x1b22054c001018a))) (q (q (w 0x47c42086110a7a 0x7c2057c3490206 0x2ea401e850518b2 0xc2402e403d91e6) (w 0x11bc01e854b0a92 0xd244ae81790df2 0x31408181150572 0x2004002882b012a)) (q (w 0x1fcc28888170152 0x3dc3f1807d00ca 0x15241ff40058002 0xa442378571007b) (w 0xc940c8815d013a 0x25400287c30bb2 0x1f428888170b6e 0x271c24f80f70fc6)))))) (q (q (q (q (q (w 0x406280a91002 0x1762c180ae800b 0x1b6a04ac4930525 0x205c308883d007a) (w 0x3dc3f1807d0a22 0x295201ec0650fe6 0x2c8437c846f0bd6 0x20042ec8103007a)) (q (w 0x1f0c2db8355012a 0x205c002873300ba 0x1f8c03087f30a22 0x164032807d01ee) (w 0x1f0c4338cc30002 0x254400806100ba 0x144440b80050e66 0x1fcc07b87e300fa))) (q (q (w 0x20aa002c05900ca 0x205c15c80050142 0x3dc3f1807d0a22 0x82c11b89e8800b) (w 0x40f182d9040e 0xb641868557115e 0x400287ad037e 0x4062819a807b)) (q (w 0x416b831680bb 0x1f8c288803c80cb 0x1eb428e881701ee 0x214002c001000a) (w 0xc05187ec807b 0x110203ec03d000a 0x142de805d152e 0x1444386405d8002)))) (q (q (q (w 0x153c2e9857d0e2a 0x25600080030ac6 0x40c0ea88c50585 0x10ac1388250813b) (w 0x348446687ab0676 0x40c04e87df00c2 0xf4001807d012a 0x3dc1a480590b06)) (q (w 0x1bf438f4061800a 0x18400080050be2 0x124c1fc841c812b 0x17404e87290682) (w 0x16f402c8511003a 0x18404a80f70966 0x14001807d007a 0x760308005005e))) (q (q (w 0x1e9c01e80f719a9 0x760028003003a 0xc0c28887990f79 0x1400180f7007a) (w 0x1200ec001003a 0x16000801d0de6 0xde433085751135 0x5d4298401d922a)) (q (w 0x3a4005403d8002 0x45978187159a 0x1a403a800a80b3 0x18600081b680bb) (w 0x87a034c00103e5 0x416b40758002 0x25600082ae80fb 0x31204ec0010565))))) (q (q (q (q (w 0x407a40a18002 0x2a600083268147 0xc12057c0011141 0x419140b18002) (w 0x2de000832e816b 0xcca05cc0010661 0x418f40c18002 0x316000833c8187)) (q (w 0x2c52063c0010731 0x41d740c98002 0x33e00083b08197 0xfc2068c0010905) (w 0x421840d78002 0x36e000843e81b3 0x142a06ec0010881 0x428d40df8002))) (q (q (w 0x38e00080ee81c3 0x347a072c0010a71 0x42af40e78002 0x3ae00086f281d3) (w 0x492077c0010b41 0x409340f38002 0x3de00085b481eb 0x3b207dc0010d09)) (q (w 0x416d40ed8002 0x406000822c81ff 0xc92082c001165d 0x41b441078002) (w 0x43600082dc8213 0x51a010c0010041 0x443a410f8002 0x44e00082b48223)))) (q (q (q (w 0xb6208bc0010379 0x40da41198002 0x48600083ec823b 0xc02091c001058d) (w 0x402441258002 0x600080068093 0x414096869300bd 0x1e54559800a800f)) (q (w 0x41601089a480bf 0x1be2049c1130125 0x39c3f1405980b2 0x45c01640e78e1a) (w 0x5cc0bd810b013e 0x9dc02f81310092 0x2a016c0ed0106 0x28c005405f81a2))) (q (q (w 0x34608b8068813f 0x30c02f41278146 0x1e7416981dd03c6 0x29202fc119024a) (w 0x13e05f80bb009e 0x296269887119c5 0x2a414685cf0241 0x27608b809c8177)) (q (w 0x27205fc0e50016 0x1d204ec00b0146 0x44c03ac1070142 0x39601581c88147) (w 0x2ec1aa811d00c1 0x1fca092c0a90226 0x2e643894129810a 0x140648128825b))))))) (q (q (q (q (q (q (w 0x23c0a982f28267 0x23e0ba80f10016 0x1fcc00181331a35 0x1c6a078c0050252) (w 0x30c05f41298222 0xf540bd8cb118b2 0x134c55884430df2 0xb43f18bbd0d3a)) (q (w 0x3c409484b701da 0xb6077871b000a 0x296c1f5891f07fd 0x4de002808304ee) (w 0x4dc3f18ab100b1 0x1ccc249885680b3 0x2c5c370888100b2 0x3c409484b700b3))) (q (q (w 0x176c3e1871b0b1a 0xb62d1802d0b1a 0xb409bcbbf0f85 0x30c070402d81e2) (w 0x107c1e740e18e86 0x152c13985091462 0x2d041bd824b03c2 0x1f8c22780c3014a)) (q (w 0x1ac04186f9017e 0x205c1a480e107aa 0x4a401684b70f86 0x3bc38d800501e2) (w 0x1ae3a180ca805b 0x3c425b80590f85 0x1c6c2d1858d0bb6 0x3c409b8129005a)))) (q (q (q (w 0x7741b582d2805b 0x78c5bb40598232 0x159410640a58232 0x37c04e859f00de) (w 0x1e410640bf8186 0x17a05fc0bf04f6 0x46402fc12717fa 0x30e01688290f5a)) (q (w 0x1a4106806f0349 0x121c13d81dd0232 0x105c2e589b881c3 0x1b3c24380e108ea) (w 0x49c05080cb04f6 0x1ccc002811901e2 0x160c2ed87ad16d6 0x168c01680c30b1a))) (q (q (w 0x1f12016c0f1096e 0x21401640c3977e 0x11d41d18d32805b 0x38457b84a681c3) (w 0x2034287881701c3 0x14cc0724137800a 0x12ac036808d08ea 0x4dc524406d800a)) (q (w 0x1c6c00280af101a 0x2512046c02d01de 0x1ce20280731a22 0x12dc13885f90ef1) (w 0xd2c1a2863881cb 0x220445d8072826f 0x19a4520885512d6 0x18e41be86610cca))))) (q (q (q (q (w 0x39425b862b012e 0x12dc2fa80e5026e 0x1b2039c81d0fa6 0x20a403987330142) (w 0xb404687c301e2 0x61c07c800680db 0x1c8c1a486f90f56 0x12dc5b587330e36)) (q (w 0xac4c540078b06 0x3a405c81c90d9e 0x2bc00387ad01fe 0x1f0c00280f10e36) (w 0x1a72003c06d005a 0x24cc40a84cf006a 0x34022402b896e 0x1094005872d1326))) (q (q (w 0x24ec6648d2d0852 0x1f4c3a0802b102e 0x2efc3d68869108e 0x160c25b880d16d6) (w 0x228c40b4035800a 0x3428786f90016 0x134c2f38027088e 0x22043968b7d099e)) (q (w 0x1b7c37086190d1a 0x18fc30d80350dc6 0xd041a28bc90c72 0x21a440e87d30df6) (w 0x12dc4068bbf0f5a 0x962006c0050b06 0x3452440359a8a 0x3c425b880d006a)))) (q (q (q (w 0xb400387c3000a 0x244389400780da 0x2445cc400d800a 0xb40778003001a) (w 0x1bfc0614045800e 0x3c402280eb007e 0x224096403f800e 0x1c01680050006)) (q (w 0x9c0158a88808b 0xd145e4863f0c36 0x21a41ff841f07e6 0x50c05088d1108e) (w 0x22343d287a90f4e 0xd45df85830aee 0xc0758005096e 0x2efc020402b81e2))) (q (q (w 0x1ca4288872e806b 0x1062c184b716d6 0x98461f86ed0ddd 0xefc1a082cd04b6) (w 0x3e45218025003e 0x32c05c80b10392 0x40402080a101b2 0x12dc022802b006a)) (q (w 0x1c001802d01e2 0x2a14002803f0b06 0x140038003005a 0x7e0928828800f) (w 0x20a405487910df1 0x40c5658611190a 0x96087871b096e 0x2a42e780f5018d)))))) (q (q (q (q (q (w 0xae3d6807d1052 0x3c4003801f004a 0x1f8c6448632804b 0x43c38d8103096e) (w 0x1c012801f0056 0x43c38d401f81e2 0x15c03a8732804b 0x7c07880250206)) (q (w 0x292015c0070226 0x49c4f3800b0682 0x28c3d687330926 0x1c25b81130056) (w 0x1a015c01f01e2 0x106c642402d804a 0x1ccc08180130df2 0x5a2009c10300ae))) (q (q (w 0x97401d847502a2 0x28a4043845d011e 0xa4404c840d015a 0x4c3f1818d0df2) (w 0x1ccc0bb81070142 0x40c3d5834100ae 0x3c400384b7005a 0x4e002802b003e)) (q (w 0x4c3d680fb0d45 0x2c640788007003e 0x144064007800e 0x1fe428780848027) (w 0x1400380030ff6 0x303a003c0071002 0x44053401f892a 0x2032008c10312d2)))) (q (q (q (w 0xae00280071626 0x4bc09a80770215 0x3b4003811102fe 0xd60508036805b) (w 0x49c065807b00b1 0xfe0498006806f 0x412020c09f0d95 0x1c3f986970a1e)) (q (w 0xb438d40458056 0xa402987e2805b 0x1408c87ad00af 0x248c00f8a4280b3) (w 0x114399833b11da 0x160c1a487d3103a 0x307c4e6401f8056 0x20fc42a84770586))) (q (q (w 0x3482036c81711c2 0x1f8c01a801f0a82 0x40c01580070a1a 0x40c0368583008a) (w 0x164414806d8692 0x44c3e18007008a 0x16601681190f5a 0x37c02081df017d)) (q (w 0x17c3d640418b9a 0x127402087e30052 0x1400384c91006 0xb402c806d0053) (w 0x49c0054041808a 0x34c2e4820480bf 0x1e74060811d050a 0x17c0f180a50682))))) (q (q (q (q (w 0x163402087ad006e 0xb402c802906ea 0xa401f87c28053 0x4bc079800a8053) (w 0x3b40bf8135159a 0x2a64003402d81fe 0x1be403f8456806f 0x121c32e807104d6)) (q (w 0x3dc4048c0507fe 0x3b42c1810f0f86 0x20d201fc00702fe 0x22e42578851104e) (w 0x2ffc2e5800b09b2 0x1f0c011849f0622 0x14003817f021e 0x43c1f987c28047))) (q (q (w 0x1be40568aa48083 0x1cfc13582750016 0x13642438d130cba 0x8c3638041095e) (w 0x3bc003817f007e 0x1f0c1a48029006e 0x8e3d6871b021e 0x1c6c011802d000d)) (q (w 0xb600280568047 0xd2400f826d09d9 0xbcc0e48068803f 0x32c10c82210156) (w 0x2844ae86f908de 0x20a400f800502f2 0xdd41a48209005a 0x40c08a8029000e)))) (q (q (q (w 0x7e02280230f5a 0x176401480171491 0x7c3e181850056 0x10b405e4017800e) (w 0xfdc5c185a5084a 0x18042c9848d092a 0x198c33388551086 0x16c13a85950cc2)) (q (w 0x27a00fc63f0b06 0x22641d183e5008e 0x1e1a016c3df00ba 0x2d5436b8bfd0cd6) (w 0x121c689890d015a 0x7c37c8183005a 0x7e1a0834b068a 0x19944e283a51289))) (q (q (w 0xde425e84bb0a46 0x114521892311ca 0x21a400f802b0b06 0x14c39988290b06) (w 0x1140158469006a 0x8c3e9881d0052 0x5c00380650f86 0x2c4c014802b1492)) (q (w 0x943e14007800e 0x7e0108128802f 0x20c09880d117fd 0xffa010c0af0222) (w 0x2a4c2dc80c510be 0x20a4003882b0047 0xa61a38a4c804b 0xae25a83bd0071)))))))) (q (q (q (q (w 0x4c4e180210e35 0x226436280508043 0x111c606402d8142 0x8c42754035896a) (w 0x180400a84cb009e 0x199c4668acb0d56 0x9cc33686610cc6 0x25142ff85251552)) (q (w 0x138c2478027114a 0x40c01a8033068e 0x14944a58aa8802b 0xd400a8031114a) (w 0x560818033068e 0x2eb4141800901b9 0x5437c808102ea 0xb44008ae10676))) (q (q (w 0x942c680130aee 0x84081882b103a 0x1c1e987f30f5a 0x18ec29288448013) (w 0x190200dc4930036 0x1ab41bf84eb0456 0x100c36b86d30cd6 0x6c29188450b2e)) (q (w 0x5453d83470926 0x138c0158ae10676 0x15440040158206 0x15dc0048733002a) (w 0x2074012858d0026 0x1fcc3d680211056 0x4c4e1800707a6 0x47416580608013)))) (q (q (q (w 0xb44166803b06da 0x464093800b03c6 0x2600380091056 0x38c2a18247154d) (w 0x45c1d48ccd021a 0x28425480790016 0x1dc007400b800a 0x2a00ac06b001f)) (q (w 0x7c00a400b8212 0x5600488170e36 0xed40b381e70095 0x2ffc01c812b00be) (w 0x89c2f18127095e 0x20a400787430092 0x1c6c076801f0046 0x2440b882b0a8e))) (q (q (w 0x1c00a87330fe6 0xd042578a1e801f 0x562498a7b10de 0x20a4081800b0e66) (w 0x205c3f9800f0046 0x1c41587ad0012 0x19c1da85028017 0x1eb400488170a8e)) (q (w 0x2c00787f31056 0x8c4148015000e 0x40c4158009102e 0x1c3f9800f0f5a) (w 0x17 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6863017554519419576360),(1,2040039),(2,229),(3,127),(4,136346354589736),(5,1116992769656102952),(6,139104931840024),(8,8052963457338665947082881841307673),(9,2031716),(11,16643522584),(12,140203236360393),(13,93545788363844781036427890195273892604155054084300816),(14,37782510824075525693423645),(17,2089213),(20,1441187618577834001),(23,16711139430),(24,4612140935322240917521),(28,4612122919274128392221),(30,1148532264726044808),(33,110511187435653),(36,101166680703016),(46,13490069641),(49,14832746653),(55,110510113611816),(62,12953526455),(66,2039848),(68,2039961),(69,139101643939912),(74,12953559213),(77,8117504253867792375965),(78,103366442139688),(89,140204713115831),(90,140200686051478),(91,17114259609),(93,139101174480936),(100,125350835830825),(102,140204377432257),(103,140200686059680),(107,140204712665279),(109,140199612096657),(110,140199410892957),(112,139103724707988),(115,123708480487448),(117,2039991),(118,1253525),(119,16912449560),(123,123708817088665),(133,10268893316),(137,12953526312),(140,12416639016),(142,11611185192),(144,9445602264933595480104),(145,1148528418851627184),(153,794710),(242,127005875298344),(254,77078319199902630703136940),(326,12953460776),(413,35738087776278),(427,140200686117036),(479,292756517445353489),(510,1148556458747240655),(511,1687756),(569,112713432015001),(616,12986944728738600443921),(682,1148544912465666193),(699,1491011),(714,175926222856209),(760,2089209),(779,3514649),(780,3547417),(796,1783483730447679532),(811,3547447),(865,17114833121),(901,548888),(931,17114652897),(933,1585320400987480081),(956,436900847075991600),(958,154485746114577),(1054,3383639),(1057,3416445),(1079,436900847076171798),(1083,17114833145),(1088,3514721),(1106,262470492037476332793191841836),(1132,905307647808536721),(1134,1026930673116053545),(1180,1261030437330010129),(1261,2555846072995808093765112258986025),(1278,208915598639163),(1280,9150521919795161702545),(1283,140202632290487),(1321,136354877710377),(1325,16644710601),(1334,1585335794821341201),(1342,563009333223759920),(1364,175926222888977),(1392,563003285842878486),(1404,140203236384969),(1487,119687567288493311217205314),(1558,127005875363990),(1573,136354743263273),(1586,1144040757645844521),(1602,10330568524684251570193),(1644,126459138613289),(1645,136354743509065),(1672,983009019209995691254937231378),(1673,136354543149262),(1689,15503818953),(1690,4612140932571649646633),(1692,1148541614937571529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2730340 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x20ac0048747102d 0x2e003800b1002 0x205c0f2836f0599 0x2400581191056) (w 0x20aa004c085000e 0x1241ab400b800e 0x48c04e812100de 0x1f8c08985c3051a)) (q (w 0x3e00580090f86 0x336a00ac0d70175 0x404e401f800a 0x7f410e8095023a) (w 0xa3400a801f102e 0x2c00487c30226 0x6042800f000a 0x1c38f80891055))) (q (q (w 0x3bc006880c8013 0x143c000400b800a 0x205c07680e0801b 0x3bc006871b0116) (w 0x21dc077400b8016 0x4a005c0090016 0x11cc699400f801a 0x1c6c00787e3102e)) (q (w 0x2364021810a801f 0xd1c0e8801c802b 0x12d4268401d8002 0x27f42c98585114a) (w 0x29f442188810a46 0x165413a86630cd2 0x7e00084931a6a 0x7400f80150df1)))) (q (q (q (w 0x207400b87e30e66 0x2004009870b01da 0x2c007871b0fe6 0x2e00485f10f5a) (w 0xf2007c009016e 0x1c6a009c46d00ba 0x2e00580eb001e 0x3dc1ff86c307f9)) (q (w 0x14004800b01ce 0x2c2f8871a8017 0xc63240098012 0x1c00088111056) (w 0x13401e400b800a 0x40c642811f0df2 0x1d2c452400f8002 0xcec53680291552))) (q (q (w 0x185c334810315c2 0x280200ac6190d4e 0x3c00a86f901b6 0x8c414881d14b6) (w 0x20f4008400f8be2 0x1b5c36686570c32 0x12d400d85230b2e 0x34d4437801f0c72)) (q (w 0x3c3998493003a 0x8c414833b15c2 0x17c4406881d0aee 0x2400581330206) (w 0x294a007c0050002 0x203400787c3019a 0x14000800b0be2 0x3e00585f10f5a))))) (q (q (q (q (w 0x3c008c5f11001 0x118404d400f8016 0x6406e80630746 0x20a200acc2d15f2) (w 0x294a00bc5f10166 0x203449c80f9002a 0x42f880130df2 0x4c37c877d000a)) (q (w 0x400585f10012 0xc45cf87788027 0xe200ac00104ea 0xe8c5cf83e7076a) (w 0x662aa83ff0802 0x1be4006881700ba 0x207407e8d11002a 0x32440684930fa6))) (q (q (w 0x5600280010be2 0x344400c800d102d 0x47c37c80d5009a 0x207400a83bf0236) (w 0x17c4064880d0fa6 0xde2006c0050002 0x19a44fe837f13b6 0x3430986171086)) (q (w 0x1ccc2498d3514b6 0x17c440e880d0026 0x2c00b80090572 0x3c00280070002) (w 0x281c0b280ce8013 0x17c43e1807d016a 0x340048010801b 0xba004c00b001e)))) (q (q (w 0x24006c7e311ba 0x2600280070002 0x34e4689854d0b59 0x2c2e085f10986) (w 0x1c000800d0012 0x33640004007800a 0x2001c003000a 0x1c00180051896)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h30 h44 h52 h58 h59 h60 h64 h79 h105 h106 h108 h120 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have good : Claims4 f s2730340 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4138 u60 60),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1027,Z1905,Z3395⟩,⟨Z186,(R u120 Z1218 120),(R (R Z2196 u41 41) u59 59),Z3670⟩,⟨Z521,Z1442,Z2639,Z3921⟩,⟨(R u79 Z811 79),Z1633,(R (R (R Z3104 u108 108) u116 116) u122 122),Z4034⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4158,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1066 85),(R u37 Z1959 37),Z3456⟩,⟨(R Z298 u69 69),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2369,Z3760⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1536,Z2753,Z3943⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1734 u42 42),(R Z3210 u122 122),(R Z4055 u107 107)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1109 85),Z2009,Z3545⟩,⟨Z396,(R (R Z1365 u28 28) u59 59),(R u79 Z2417 79),Z3835⟩,⟨(R (R (R Z669 u69 69) u73 73) u109 109),Z1553,Z2824,Z3985⟩,⟨Z925,Z1785,(R u120 Z3298 120),Z4074⟩⟩,⟨⟨Z161,(R u85 Z1167 85),(R u120 Z2049 120),Z3614⟩,⟨Z476,Z1426,(R Z2487 u108 108),Z3885⟩,⟨(R u79 Z753 79),Z1588,(R u120 Z2894 120),Z4015⟩,⟨Z969,Z1857,Z3319,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4142,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1038 u116 116),(R u37 Z1909 37),Z3418⟩,⟨Z247,(R u120 Z1223 120),Z2332,Z3716⟩,⟨(R Z533 u15 15),Z1446,(R (R Z2645 u116 116) u123 123),Z3925⟩,⟨Z815,Z1646,(R u57 Z3117 57),(R Z4040 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4165 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1076,(R u37 Z1970 37),Z3495⟩,⟨Z332,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u106 Z2373 106),Z3773⟩,⟨Z608,Z1540,(R Z2776 u56 56),Z3949⟩,⟨Z883,(R u106 Z1753 106),(R (R Z3234 u59 59) u64 64),Z4059⟩⟩,⟨⟨(R u65 Z130 65),Z1128,Z2022,Z3566⟩,⟨Z403,Z1375,Z2435,Z3866⟩,⟨(R (R Z695 u16 16) u30 30),Z1560,(R u120 Z2838 120),Z3991⟩,⟨Z932,Z1801,Z3302,Z4079⟩⟩,⟨⟨Z174,Z1180,(R u120 Z2054 120),Z3618⟩,⟨Z499,Z1430,(R u52 Z2554 52),Z3901⟩,⟨(R u79 Z771 79),(R u79 Z1595 79),(R u120 (R Z2906 u116 116) 120),Z4019⟩,⟨Z979,(R (R Z1868 u108 108) u116 116),Z3327,(R Z4124 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4147,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1044 21),(R u101 Z1932 101),Z3432⟩,⟨Z285,(R u120 Z1228 120),Z2344,Z3724⟩,⟨(R u79 Z555 79),(R u85 Z1481 85),(R u52 Z2657 52),Z3931⟩,⟨Z819,Z1656,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4044⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1082 21),(R u101 Z1986 101),Z3505⟩,⟨(R u79 Z344 79),(R (R Z1337 u89 89) u122 122),Z2383,Z3810⟩,⟨(R Z615 u108 108),Z1544,(R u120 Z2793 120),Z3956⟩,⟨Z901,(R u106 Z1758 106),(R (R Z3260 u123 123) u125 125),Z4064⟩⟩,⟨⟨Z149,(R u21 Z1133 21),(R Z2034 u56 56),Z3574⟩,⟨(R u1 Z417 1),(R (R Z1391 u89 89) u123 123),(R (R Z2459 u16 16) u64 64),Z3875⟩,⟨Z706,(R Z1579 u15 15),(R u120 Z2842 120),Z4001⟩,⟨Z941,(R (R Z1817 u97 97) u107 107),Z3306,Z4089⟩⟩,⟨⟨Z178,Z1193,(R u106 (R u105 Z2148 105) 106),Z3645⟩,⟨(R u106 Z503 106),Z1434,(R (R (R Z2589 u113 113) u116 116) u122 122),(R Z3908 u107 107)⟩,⟨(R u79 Z776 79),(R u79 Z1599 79),(R u120 (R Z2910 u116 116) 120),Z4025⟩,⟨Z983,(R u37 Z1875 37),Z3337,(R Z4128 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4152,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1060 85),(R u101 Z1940 101),Z3439⟩,⟨Z289,(R u57 Z1245 57),(R Z2354 u42 42),Z3749⟩,⟨(R (R Z587 u16 16) u44 44),Z1529,(R u37 (R u21 Z2719 21) 37),Z3935⟩,⟨Z823,(R u37 (R u1 Z1672 1) 37),(R (R Z3205 u122 122) u125 125),Z4049⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1105 85),(R u101 Z1997 101),Z3521⟩,⟨(R Z374 u16 16),Z1341,Z2390,Z3824⟩,⟨(R (R Z639 u5 5) u15 15),Z1549,Z2798,Z3981⟩,⟨Z921,Z1773,(R u120 Z3292 120),Z4070⟩⟩,⟨⟨Z156,(R u21 Z1144 21),(R u120 Z2045 120),Z3591⟩,⟨Z465,Z1422,(R Z2483 u108 108),Z3880⟩,⟨Z721,Z1584,Z2858,(R Z4011 u60 60)⟩,⟨Z956,(R u52 Z1837 52),(R u120 Z3310 120),(R Z4104 u107 107)⟩⟩,⟨⟨Z182,Z1214,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3663⟩,⟨Z512,Z1438,(R u52 Z2595 52),(R Z3915 u60 60)⟩,⟨(R u79 Z807 79),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),Z4029⟩,⟨(R u52 Z1008 52),(R u101 Z1889 101),Z3352,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4139,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1029,(R u37 Z1906 37),Z3412⟩,⟨Z187,Z1220,(R u37 Z2278 37),Z3672⟩,⟨Z522,Z1443,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3922⟩,⟨(R u79 Z812 79),Z1639,(R u57 Z3106 57),Z4035⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4159,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1068 85),(R u37 Z1960 37),Z3458⟩,⟨Z300,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2370,Z3762⟩,⟨Z594,Z1537,Z2770,Z3944⟩,⟨(R u21 (R u1 Z849 1) 21),(R u106 Z1749 106),Z3211,Z4056⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1110 85),Z2011,Z3546⟩,⟨Z400,(R (R Z1366 u28 28) u59 59),(R u79 Z2418 79),Z3840⟩,⟨Z671,Z1554,(R Z2829 u56 56),Z3986⟩,⟨Z927,Z1788,(R u120 Z3299 120),(R Z4076 u60 60)⟩⟩,⟨⟨Z164,(R u85 Z1168 85),Z2050,Z3615⟩,⟨(R Z481 u42 42),Z1427,(R u57 Z2490 57),Z3886⟩,⟨(R u79 Z755 79),(R u79 Z1589 79),(R u120 Z2899 120),Z4016⟩,⟨Z970,(R (R Z1865 u108 108) u116 116),Z3321,(R Z4111 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z4143,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,(R Z1039 u116 116),(R u37 Z1913 37),Z3420⟩,⟨Z262,(R u120 Z1224 120),Z2333,Z3718⟩,⟨(R u79 Z543 79),(R u21 Z1461 21),(R (R Z2646 u113 113) u123 123),Z3926⟩,⟨Z816,Z1653,(R u57 Z3118 57),Z4041⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4166 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1077 21),(R u37 Z1972 37),Z3496⟩,⟨(R u79 Z334 79),Z1325,(R u106 Z2374 106),Z3776⟩,⟨Z612,Z1541,(R u120 Z2790 120),(R Z3951 u107 107)⟩,⟨Z894,Z1754,(R (R Z3236 u59 59) u64 64),Z4060⟩⟩,⟨⟨Z139,Z1129,Z2024,Z3569⟩,⟨Z404,Z1384,Z2437,Z3868⟩,⟨(R (R Z697 u16 16) u30 30),Z1562,(R u120 Z2839 120),Z3994⟩,⟨Z933,Z1810,Z3303,(R Z4083 u107 107)⟩⟩,⟨⟨Z175,Z1182,Z2055,Z3619⟩,⟨(R u106 Z500 106),Z1431,(R Z2566 u58 58),Z3902⟩,⟨(R u79 Z772 79),(R u79 Z1596 79),(R u120 (R Z2907 u116 116) 120),Z4020⟩,⟨Z980,(R (R Z1869 u108 108) u116 116),Z3328,(R Z4125 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4148,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1046 21),(R u101 Z1933 101),Z3433⟩,⟨Z286,Z1229,Z2345,Z3733⟩,⟨(R (R Z562 u73 73) u107 107),(R u85 Z1487 85),(R u52 Z2663 52),Z3932⟩,⟨Z820,Z1657,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4045⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1083 21),(R u101 Z1987 101),Z3510⟩,⟨(R u79 Z346 79),(R (R Z1338 u89 89) u122 122),Z2385,Z3816⟩,⟨(R Z616 u108 108),Z1545,(R u120 Z2794 120),(R Z3958 u60 60)⟩,⟨Z903,(R Z1761 u97 97),(R Z3262 u123 123),Z4065⟩⟩,⟨⟨Z150,(R u21 Z1140 21),Z2042,Z3575⟩,⟨Z459,(R Z1392 u123 123),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3876⟩,⟨Z718,Z1580,Z2849,Z4002⟩,⟨Z944,Z1818,(R u120 Z3307 120),(R Z4097 u60 60)⟩⟩,⟨⟨Z179,Z1196,(R u106 (R u105 Z2152 105) 106),Z3649⟩,⟨(R u106 Z504 106),Z1435,(R (R (R Z2591 u113 113) u116 116) u122 122),Z3909⟩,⟨(R u79 Z804 79),Z1601,(R u120 (R Z2911 u116 116) 120),Z4026⟩,⟨Z985,(R u37 Z1878 37),Z3339,(R (R Z4130 u60 60) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4153,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1061 85),(R u101 Z1941 101),Z3447⟩,⟨Z293,(R u57 Z1248 57),(R u106 Z2366 106),Z3756⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1530,(R u37 (R u21 Z2720 21) 37),(R Z3937 u60 60)⟩,⟨Z829,(R u37 (R u1 Z1678 1) 37),(R (R Z3206 u122 122) u125 125),Z4050⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1106 85),(R u101 Z1998 101),Z3522⟩,⟨(R Z377 u16 16),Z1358,Z2394,Z3825⟩,⟨(R (R Z640 u5 5) u15 15),Z1550,Z2804,Z3982⟩,⟨Z922,Z1774,Z3293,Z4071⟩⟩,⟨⟨Z158,(R u85 Z1156 85),Z2046,Z3596⟩,⟨Z470,Z1423,(R Z2484 u108 108),Z3881⟩,⟨Z722,(R u79 Z1585 79),(R u120 Z2887 120),(R Z4012 u60 60)⟩,⟨Z959,(R Z1840 u44 44),Z3313,Z4105⟩⟩,⟨⟨Z183,(R u120 Z1215 120),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3665⟩,⟨Z515,Z1439,(R u52 Z2600 52),Z3916⟩,⟨(R u79 Z808 79),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z3100 u116 116) u122 122) u123 123),(R Z4031 u60 60)⟩,⟨(R Z1010 u28 28),(R u101 Z1892 101),Z3372,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4140,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1036,(R u37 Z1907 37),Z3415⟩,⟨Z188,(R u120 Z1221 120),(R Z2299 u41 41),Z3689⟩,⟨Z528,Z1444,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3923⟩,⟨(R u79 Z813 79),Z1643,(R u57 Z3111 57),Z4036⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4160,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1069 85),(R u37 Z1961 37),Z3488⟩,⟨(R (R Z326 u5 5) u15 15),(R (R Z1312 u28 28) u58 58),Z2371,Z3763⟩,⟨Z596,Z1538,Z2771,Z3945⟩,⟨(R u85 (R u65 Z862 65) 85),Z1750,(R (R Z3232 u59 59) u64 64),Z4057⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1111 85),Z2016,Z3563⟩,⟨Z401,(R Z1367 u59 59),(R u79 Z2428 79),Z3854⟩,⟨(R (R Z692 u16 16) u30 30),Z1557,(R Z2830 u56 56),Z3987⟩,⟨Z929,Z1797,Z3300,Z4077⟩⟩,⟨⟨Z172,(R u85 Z1170 85),(R u120 Z2051 120),Z3616⟩,⟨Z496,Z1428,Z2511,Z3896⟩,⟨(R u79 Z757 79),(R u79 Z1591 79),(R u120 Z2900 120),Z4017⟩,⟨Z971,(R Z1866 u108 108),Z3322,Z4112⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4145 u60 60),Z35,Z35⟩,(R Z1040 u116 116),(R u37 Z1915 37),Z3424⟩,⟨(R Z270 u5 5),(R u120 Z1226 120),Z2339,Z3719⟩,⟨(R u79 Z544 79),(R Z1470 u30 30),(R u52 Z2650 52),Z3928⟩,⟨Z817,Z1654,Z3158,Z4042⟩⟩,⟨⟨⟨Z87,Z4167,Z87,Z87⟩,(R u21 Z1079 21),(R u37 Z1974 37),Z3500⟩,⟨(R u79 Z335 79),Z1328,(R Z2379 u109 109),Z3778⟩,⟨(R Z613 u108 108),Z1542,(R u120 Z2791 120),Z3952⟩,⟨Z897,(R u106 Z1755 106),(R (R Z3258 u123 123) u125 125),(R Z4062 u60 60)⟩⟩,⟨⟨Z141,(R u21 Z1130 21),Z2026,Z3570⟩,⟨Z405,(R (R Z1389 u89 89) u123 123),(R (R Z2456 u44 44) u64 64),Z3873⟩,⟨Z698,Z1566,(R u120 Z2840 120),(R Z3998 u107 107)⟩,⟨Z934,(R (R Z1812 u97 97) u107 107),(R u120 Z3304 120),Z4085⟩⟩,⟨⟨Z176,Z1187,(R u120 Z2056 120),Z3620⟩,⟨(R u106 Z501 106),Z1432,Z2586,Z3903⟩,⟨(R u79 Z773 79),Z1597,(R u120 (R Z2908 u116 116) 120),Z4022⟩,⟨Z981,(R (R Z1870 u108 108) u116 116),Z3331,(R Z4126 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4149,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1052 21),(R u101 Z1934 101),Z3434⟩,⟨Z287,(R u57 Z1239 57),Z2349,Z3739⟩,⟨Z565,(R (R Z1496 u89 89) u125 125),(R u37 (R u21 Z2710 21) 37),Z3933⟩,⟨Z821,Z1658,(R (R Z3182 u30 30) u64 64),(R Z4047 u60 60)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1103 85),(R u101 Z1995 101),Z3517⟩,⟨(R Z349 u69 69),(R (R Z1339 u89 89) u122 122),Z2387,Z3820⟩,⟨(R Z617 u108 108),Z1546,(R u120 Z2795 120),Z3959⟩,⟨Z906,Z1765,(R (R Z3263 u123 123) u125 125),Z4067⟩⟩,⟨⟨Z152,(R u21 Z1142 21),(R u120 Z2043 120),Z3578⟩,⟨Z460,(R (R Z1393 u89 89) u123 123),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3878⟩,⟨Z719,(R u79 Z1582 79),Z2850,Z4004⟩,⟨Z945,(R u52 Z1824 52),(R u120 Z3308 120),Z4099⟩⟩,⟨⟨Z180,Z1199,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3654⟩,⟨(R u106 Z505 106),Z1436,(R (R Z2593 u116 116) u122 122),Z3910⟩,⟨(R u79 Z805 79),Z1606,(R u57 Z2925 57),Z4027⟩,⟨Z989,(R u37 Z1879 37),Z3341,(R Z4131 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z4156 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1062 85),Z1957,Z3449⟩,⟨(R Z296 u69 69),(R u57 Z1251 57),(R u106 Z2367 106),Z3758⟩,⟨(R (R Z589 u28 28) u44 44),Z1532,(R u101 (R u85 Z2736 85) 101),Z3938⟩,⟨(R u21 (R u1 Z836 1) 21),Z1712,(R (R Z3207 u122 122) u125 125),Z4051⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1107 85),(R u101 Z1999 101),Z3524⟩,⟨(R Z378 u16 16),(R (R Z1363 u28 28) u59 59),Z2399,Z3830⟩,⟨(R (R Z644 u5 5) u15 15),Z1551,Z2806,Z3983⟩,⟨Z923,Z1782,(R u120 Z3295 120),Z4072⟩⟩,⟨⟨Z159,(R u85 Z1157 85),(R u120 Z2047 120),Z3610⟩,⟨Z471,Z1424,Z2485,Z3882⟩,⟨Z723,Z1586,(R u120 Z2888 120),Z4013⟩,⟨Z967,Z1848,Z3317,Z4106⟩⟩,⟨⟨Z184,Z1216,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3666⟩,⟨Z516,Z1440,Z2607,Z3917⟩,⟨(R u79 Z809 79),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4032⟩,⟨Z1020,(R u101 Z1896 101),Z3384,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4141,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1037 u116 116),(R u37 Z1908 37),Z3417⟩,⟨Z191,Z1222,Z2329,Z3690⟩,⟨Z532,Z1445,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3924⟩,⟨Z814,Z1645,(R u57 Z3112 57),Z4038⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4161,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1969 37),Z3491⟩,⟨(R u79 Z331 79),(R (R Z1313 u30 30) u58 58),(R u106 Z2372 106),Z3764⟩,⟨Z599,Z1539,Z2773,Z3946⟩,⟨(R u85 (R u65 Z868 65) 85),(R u106 Z1752 106),(R (R Z3233 u59 59) u64 64),Z4058⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1112 85),Z2020,Z3564⟩,⟨Z402,Z1372,(R (R Z2429 u107 107) u109 109),Z3861⟩,⟨(R (R Z694 u16 16) u30 30),Z1558,(R u120 Z2837 120),Z3988⟩,⟨Z930,Z1798,(R u120 Z3301 120),Z4078⟩⟩,⟨⟨Z173,(R u85 Z1171 85),(R u120 Z2053 120),Z3617⟩,⟨(R u106 Z498 106),Z1429,Z2541,Z3900⟩,⟨(R u79 Z759 79),Z1592,(R u120 Z2905 120),Z4018⟩,⟨Z972,(R Z1867 u116 116),Z3325,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4146,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1041 u116 116),Z1931,Z3425⟩,⟨Z284,(R u120 Z1227 120),Z2343,Z3722⟩,⟨Z546,(R u85 Z1475 85),(R u52 Z2651 52),(R Z3930 u107 107)⟩,⟨Z818,Z1655,(R (R Z3179 u58 58) u64 64),Z4043⟩⟩,⟨⟨Z88,(R u21 Z1080 21),(R u101 Z1985 101),Z3501⟩,⟨(R u79 Z343 79),(R (R Z1336 u89 89) u122 122),Z2382,Z3784⟩,⟨(R Z614 u108 108),Z1543,(R u120 Z2792 120),Z3954⟩,⟨Z898,(R u106 Z1756 106),(R (R Z3259 u123 123) u125 125),Z4063⟩⟩,⟨⟨Z146,(R u21 Z1131 21),Z2029,Z3572⟩,⟨(R u1 Z408 1),(R (R Z1390 u89 89) u123 123),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3874⟩,⟨Z704,Z1571,(R u120 Z2841 120),Z4000⟩,⟨Z936,(R (R Z1813 u97 97) u107 107),(R u120 Z3305 120),Z4087⟩⟩,⟨⟨Z177,Z1190,(R u120 Z2057 120),Z3635⟩,⟨Z502,Z1433,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3906⟩,⟨(R u79 Z775 79),(R u79 Z1598 79),(R u120 Z2909 120),(R Z4024 u107 107)⟩,⟨Z982,(R u37 Z1873 37),Z3333,(R Z4127 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4151 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1937 101),Z3437⟩,⟨Z288,(R u57 Z1242 57),(R Z2351 u42 42),Z3746⟩,⟨Z567,Z1527,(R u37 (R u21 Z2716 21) 37),Z3934⟩,⟨Z822,(R u37 (R u1 Z1666 1) 37),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4048⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1104 85),(R u101 Z1996 101),Z3519⟩,⟨Z372,(R Z1340 u122 122),Z2388,Z3823⟩,⟨Z618,Z1548,Z2797,Z3960⟩,⟨Z920,Z1770,Z3291,(R Z4069 u107 107)⟩⟩,⟨⟨Z155,(R u21 Z1143 21),Z2044,Z3579⟩,⟨Z462,Z1421,(R Z2482 u108 108),Z3879⟩,⟨Z720,Z1583,Z2851,Z4008⟩,⟨Z954,(R u52 Z1828 52),Z3309,Z4101⟩⟩,⟨⟨Z181,(R Z1205 u56 56),Z2188,Z3661⟩,⟨(R Z506 u73 73),Z1437,Z2594,Z3911⟩,⟨(R u79 Z806 79),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z4028⟩,⟨Z990,(R u37 (R Z1888 u5 5) 37),Z3351,(R Z4132 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z4157 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1064 85),Z1958,Z3452⟩,⟨(R Z297 u69 69),Z1288,(R u106 Z2368 106),Z3759⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1533,(R u101 (R u85 Z2742 85) 101),Z3939⟩,⟨(R u21 (R u1 Z842 1) 21),Z1724,(R (R Z3209 u122 122) u125 125),Z4053⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1108 85),(R u101 Z2000 101),Z3525⟩,⟨(R Z379 u16 16),(R (R Z1364 u28 28) u59 59),Z2416,Z3833⟩,⟨(R u79 Z647 79),Z1552,Z2823,Z3984⟩,⟨Z924,Z1783,Z3297,Z4073⟩⟩,⟨⟨Z160,(R u85 Z1166 85),Z2048,Z3613⟩,⟨Z473,Z1425,(R Z2486 u108 108),Z3883⟩,⟨(R u79 Z751 79),(R u79 Z1587 79),(R u120 Z2893 120),Z4014⟩,⟨Z968,Z1851,Z3318,Z4107⟩⟩,⟨⟨Z185,(R u120 Z1217 120),(R (R Z2195 u44 44) u59 59),Z3668⟩,⟨Z520,Z1441,(R Z2620 u59 59),Z3918⟩,⟨(R u79 Z810 79),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123),Z4033⟩,⟨Z1023,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z3390,Z4136⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
