import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s2744077 : Store4 := (node (node (node (node (node (lf 57349) (lf 35738221977645) (lf 123709823778976) (lf 139649252048936)) (node (lf 117108525670533) (lf 1459221259950268420) (lf 1957999) (lf 117108525670533)) (node (lf 1368103) (lf 14966972615) (lf 16980599003) (lf 1368103)) (node (lf 26941189333009) (lf 51133398294557) (lf 3178821) (lf 26941189333009))) (node (node (lf 11074117765) (lf 139100906021021) (lf 8707908163813707907236) (lf 126458065109076)) (node (lf 51131384569883) (lf 15503909063) (lf 15906709681) (lf 51131384569883)) (node (lf 57727649128487) (lf 1712273) (lf 1139548160517701820) (lf 57727649128487)) (node (lf 12953460881) (lf 123709890928845) (lf 3293521) (lf 12953460881))) (node (node (lf 13356032135) (lf 532543) (lf 8781695141208057757862) (lf 139654889193596)) (node (lf 4362346525) (lf 14631420108) (lf 2056437) (lf 4362346525)) (node (lf 12483674284) (lf 50583239802900) (lf 3162371) (lf 12483674284)) (node (lf 103915996881045) (lf 6510338139) (lf 3187075) (lf 103915996881045))) (node (node (lf 10403094675) (lf 35738289143856) (lf 15638241449) (lf 10403094675)) (node (lf 55528357437477) (lf 15906480269) (lf 16980549845) (lf 55528357437477)) (node (lf 8707709976289488437388) (lf 1108007568553951430) (lf 3227941) (lf 8707709976289488437388)) (node (lf 12886417576) (lf 140202833862863) (lf 92369446043676) (lf 12886417576)))) (node (node (node (lf 1106053) (lf 68723839311917) (lf 15436906723) (lf 126455917625396)) (node (lf 1237015) (lf 14295801989) (lf 1648386740299874350) (lf 1237015)) (node (lf 56627600613383) (lf 1712209) (lf 16846119099) (lf 56627600613383)) (node (lf 35737416605713) (lf 68725987057741) (lf 3342661) (lf 35737416605713))) (node (node (lf 1543577607) (lf 106115557073053) (lf 1892455) (lf 125358687682646)) (node (lf 51131384569877) (lf 1035945575865442438) (lf 1071986469257216176) (lf 51131384569877)) (node (lf 468400752277372936) (lf 6107603027) (lf 69827243532351) (lf 468400752277372936)) (node (lf 483379) (lf 123709890863261) (lf 3162467) (lf 483379))) (node (node (lf 11342520453) (lf 8523358271) (lf 1908841) (lf 11342520453)) (node (lf 6510092321) (lf 7315529805) (lf 2056439) (lf 6510092321)) (node (lf 7315267629) (lf 1098999269653364932) (lf 3252619) (lf 7315267629)) (node (lf 9002839869819446395028) (lf 6510338127) (lf 117657408552976) (lf 9002839869819446395028))) (node (node (lf 46731190509587) (lf 106115691389089) (lf 68726792429645) (lf 46731190509587)) (node (lf 55528894341157) (lf 6376005711) (lf 16443416757) (lf 55528894341157)) (node (lf 4228243495) (lf 1108007568553853078) (lf 3309863) (lf 4228243495)) (node (lf 8254906427) (lf 1843297) (lf 117658213859356) (lf 8254906427)))) (node (node (node (lf 1409359877) (lf 68723570810909) (lf 59930430971973) (lf 117660629778496)) (node (lf 5838659591) (lf 1630279) (lf 17114718415) (lf 5838659591)) (node (lf 127005338443943) (lf 15101206735) (lf 68727664902204) (lf 127005338443943)) (node (lf 106114751783081) (lf 68725718556701) (lf 3342663) (lf 106114751783081))) (node (node (lf 4765048839) (lf 139100905971869) (lf 56631493189671) (lf 126458870415456)) (node (lf 4228128795) (lf 1044949476048404616) (lf 1007715) (lf 4228128795)) (node (lf 97318121808009) (lf 14698586323) (lf 69826371108926) (lf 97318121808009)) (node (lf 12550824083) (lf 139103053717661) (lf 3342697) (lf 12550824083))) (node (node (lf 1187857) (lf 516143) (lf 7047258153) (lf 1187857)) (node (lf 106113677893777) (lf 7315628109) (lf 2056419) (lf 106113677893777)) (node (lf 11879686309) (lf 9003002017000365523092) (lf 3178761) (lf 11879686309)) (node (lf 4161159206) (lf 8523604059) (lf 1572928) (lf 4161159206))) (node (node (lf 46732801187861) (lf 869299194305118368) (lf 15906676941) (lf 46732801187861)) (node (lf 99517413531813) (lf 5302181903) (lf 2056315) (lf 99517413531813)) (node (lf 12819243183) (lf 4501428942933745877018) (lf 3260715) (lf 12819243183)) (node (lf 16845856923) (lf 53332622835744) (lf 138548935098396) (lf 16845856923)))) (node (node (node (lf 4630814725) (lf 106115557187765) (lf 468429893160960036) (lf 138551351017536)) (node (lf 1946378259) (lf 1468229558850871302) (lf 140203773452463) (lf 1946378259)) (node (lf 126455515504774) (lf 1712333) (lf 139104127525053) (lf 126455515504774)) (node (lf 11879686313) (lf 123709890977949) (lf 3260747) (lf 11879686313))) (node (node (lf 10134610055) (lf 4362592315) (lf 468430992672604198) (lf 138553766936676)) (node (lf 6375858209) (lf 745549) (lf 811059) (lf 6375858209)) (node (lf 8560081976655523119240) (lf 14698569875) (lf 1148555360443547838) (lf 8560081976655523119240)) (node (lf 32988906012692) (lf 9298154428528259072156) (lf 3211631) (lf 32988906012692))) (node (node (lf 3422724115) (lf 140200686117039) (lf 128108608659625) (lf 3422724115)) (node (lf 105563922071696) (lf 14832738501) (lf 1859763) (lf 105563922071696)) (node (lf 11611185293) (lf 51682885648406) (lf 3277077) (lf 11611185293)) (node (lf 34088216215574) (lf 123710025195735) (lf 1867876) (lf 34088216215574))) (node (node (lf 99516339626131) (lf 1613893) (lf 15906480301) (lf 99516339626131)) (node (lf 125906229436549) (lf 4058707078566841466894) (lf 8523833435) (lf 125906229436549)) (node (lf 16040452263) (lf 1810525) (lf 3211569) (lf 16040452263)) (node (lf 68723839311931) (lf 1013431976714698912) (lf 123156577386536) (lf 68723839311931))))) (node (node (node (node (lf 155653) (lf 35738221977629) (lf 6913040483) (lf 105565196386356)) (node (lf 117110136348821) (lf 14295867589) (lf 69826438291535) (lf 117110136348821)) (node (lf 3154452519) (lf 16040714439) (lf 16980598971) (lf 3154452519)) (node (lf 35737416622097) (lf 53332555767885) (lf 3227973) (lf 35737416622097))) (node (node (lf 11074183301) (lf 106115557138605) (lf 9003056068993060733092) (lf 138552693194836)) (node (lf 33537319477269) (lf 14430036103) (lf 15906513073) (lf 33537319477269)) (node (lf 216195324652584968) (lf 15101206673) (lf 9335178535360133824700) (lf 216195324652584968)) (node (lf 434227) (lf 139103322218709) (lf 3178845) (lf 434227))) (node (node (lf 22541129293831) (lf 8523358271) (lf 9076843046387410583718) (lf 22541129293831)) (node (lf 6509830173) (lf 1679437) (lf 2007267) (lf 6509830173)) (node (lf 1417261) (lf 46734747664404) (lf 3187075) (lf 1417261)) (node (lf 6936804533563976614036) (lf 53332690001999) (lf 3219847) (lf 6936804533563976614036))) (node (node (lf 10403111059) (lf 35738289143840) (lf 15638241449) (lf 10403111059)) (node (lf 29139809902597) (lf 8707854109071898083468) (lf 16980549813) (lf 29139809902597)) (node (lf 3288719399) (lf 999917328870719638) (lf 3260709) (lf 3288719399)) (node (lf 4228358203) (lf 140202699612375) (lf 98966515908636) (lf 4228358203)))) (node (node (node (lf 1204357) (lf 68723839311901) (lf 1876069) (lf 138550545711156)) (node (lf 188435) (lf 15369543813) (lf 17114718439) (lf 188435)) (node (lf 6912598055) (lf 53331750412305) (lf 2072701) (lf 6912598055)) (node (lf 35737416572945) (lf 68725987057693) (lf 3211591) (lf 35737416572945))) (node (node (lf 4764803079) (lf 139101174472877) (lf 61029942616135) (lf 126458199326806)) (node (lf 3394471143134332141580) (lf 14027382981) (lf 130857723101360) (lf 3394471143134332141580)) (node (lf 468400752277356552) (lf 5704933395) (lf 69827176546398) (lf 468400752277356552)) (node (lf 417811) (lf 139103322218653) (lf 3195235) (lf 417811))) (node (node (lf 11342585993) (lf 516155) (lf 7047274597) (lf 11342585993)) (node (lf 35736342732817) (lf 6241755205) (lf 2023651) (lf 35736342732817)) (node (lf 4094009381) (lf 990909030104334484) (lf 3293443) (lf 4094009381)) (node (lf 9002857884217955877012) (lf 8523620447) (lf 1277980) (lf 9002857884217955877012))) (node (node (lf 46732801122323) (lf 106115557171361) (lf 68726792429613) (lf 46732801122323)) (node (lf 55528894275589) (lf 7449747535) (lf 17114783975) (lf 55528894275589)) (node (lf 7449468967) (lf 9076798001593970114710) (lf 3162411) (lf 7449468967)) (node (lf 4501284810151336230938) (lf 53332622934096) (lf 123155772080156) (lf 4501284810151336230938)))) (node (node (node (lf 4630585349) (lf 68723570745373) (lf 59930162274341) (lf 123158187999296)) (node (lf 712727) (lf 56630687948871) (lf 17114718383) (lf 712727)) (node (lf 127004935774343) (lf 1712335) (lf 68727664771132) (lf 127004935774343)) (node (lf 11879702697) (lf 105181121531399715726917660) (lf 3162443) (lf 11879702697))) (node (node (lf 10134560903) (lf 139100905906333) (lf 61029808136231) (lf 138553498501216)) (node (lf 6375612443) (lf 127557309087880) (lf 1007699) (lf 6375612443)) (node (lf 101716168319113) (lf 14295916691) (lf 140203773386943) (lf 101716168319113)) (node (lf 1482805) (lf 139103053652125) (lf 3178861) (lf 1482805))) (node (node (lf 26940249612297) (lf 8523341871) (lf 1621353597059760168) (lf 26940249612297)) (node (lf 123705863938193) (lf 14027432133) (lf 2056403) (lf 123705863938193)) (node (lf 12685025453) (lf 1098999269653250196) (lf 3326217) (lf 12685025453)) (node (lf 4161159190) (lf 69825364418639) (lf 1736788) (lf 4161159190))) (node (node (lf 46732801122309) (lf 869299194305052832) (lf 15906676909) (lf 46732801122309)) (node (lf 99517145063557) (lf 7449862223) (lf 8523849851) (lf 99517145063557)) (node (lf 16040468655) (lf 14967087323) (lf 3309867) (lf 16040468655)) (node (lf 1548349) (lf 53332488618016) (lf 139648446742556) (lf 1548349)))) (node (node (node (lf 10000343173) (lf 106115557187741) (lf 486445941139210276) (lf 139650862661696)) (node (lf 120407060603027) (lf 14430101703) (lf 16040960233) (lf 120407060603027)) (node (lf 1384489) (lf 15101206733) (lf 1139548161054703836) (lf 1384489)) (node (lf 12953460909) (lf 139103053766869) (lf 3293515) (lf 12953460909))) (node (node (lf 11208351879) (lf 4362592315) (lf 495453140528185382) (lf 139653278580836)) (node (lf 6375858199) (lf 181425459019852) (lf 679987) (lf 6375858199)) (node (lf 8560118009301034123400) (lf 1744981) (lf 1148555359906676926) (lf 8560118009301034123400)) (node (lf 29140413874196) (lf 1826911) (lf 3285391) (lf 29140413874196))) (node (node (lf 3422740499) (lf 105565935583406) (lf 1908967) (lf 3422740499)) (node (lf 123156108116112) (lf 15906480325) (lf 1728691) (lf 123156108116112)) (node (lf 15906218149) (lf 47834259308566) (lf 3326229) (lf 15906218149)) (node (lf 106115288703145) (lf 140202833862875) (lf 1884262) (lf 106115288703145))) (node (node (lf 117108525670547) (lf 55531042086981) (lf 139104127590605) (lf 117108525670547)) (node (lf 810742502202318980) (lf 14027448519) (lf 8523833403) (lf 810742502202318980)) (node (lf 16040583343) (lf 53332555817045) (lf 3178813) (lf 16040583343)) (node (lf 33539064504349) (lf 123709958095008) (lf 125355600674856) (lf 33539064504349))))) (node (node (node (node (lf 155655) (lf 68723839311925) (lf 194620404039779) (lf 123157382692916)) (node (lf 117110136283269) (lf 15369609413) (lf 69826438291503) (lf 117110136283269)) (node (lf 2751782919) (lf 16040845519) (lf 17114816731) (lf 2751782919)) (node (lf 35737416605737) (lf 68725987057749) (lf 3260741) (lf 35737416605737))) (node (node (lf 13221666949) (lf 106115557138589) (lf 9003074083391570215076) (lf 139652204838996)) (node (lf 51129505521685) (lf 15503777927) (lf 130857723298000) (lf 51129505521685)) (node (lf 468400752277372964) (lf 1728595) (lf 1139544861982818492) (lf 468400752277372964)) (node (lf 3959857203) (lf 123709890928797) (lf 3277149) (lf 3959857203))) (node (node (lf 1188959098322862084) (lf 4362592303) (lf 9076870068535266164902) (lf 1188959098322862084)) (node (lf 4362346513) (lf 5436448837) (lf 2007251) (lf 4362346513)) (node (lf 3288703013) (lf 50583239688212) (lf 3195139) (lf 3288703013)) (node (lf 9002857885867424759972) (lf 69825498701911) (lf 3342715) (lf 9002857885867424759972))) (node (node (lf 1220629) (lf 35738289045536) (lf 1908905) (lf 1220629)) (node (lf 55528894308389) (lf 1695823) (lf 16443547861) (lf 55528894308389)) (node (lf 4228259887) (lf 1108007568553951382) (lf 3309861) (lf 4228259887)) (node (lf 4094124083) (lf 140202699579599) (lf 105563585773596) (lf 4094124083)))) (node (node (node (lf 1204359) (lf 33538661785629) (lf 59930162520133) (lf 139650057355316)) (node (lf 5838659603) (lf 125908377182341) (lf 16040911055) (lf 5838659603)) (node (lf 6912532487) (lf 53331750395921) (lf 68727731888189) (lf 6912532487)) (node (lf 11215841098488869093392) (lf 68725718556749) (lf 3227975) (lf 11215841098488869093392))) (node (node (lf 2617434119) (lf 139101174472861) (lf 57731273252903) (lf 139652339056726)) (node (lf 8117414157133615939724) (lf 127557309087940) (lf 130857454665904) (lf 8117414157133615939724)) (node (lf 97318121824421) (lf 6107619411) (lf 69827176546366) (lf 97318121824421)) (node (lf 12550840499) (lf 139103053717709) (lf 3309923) (lf 12550840499))) (node (node (lf 756683911430455428) (lf 8523341883) (lf 57731273498665) (lf 756683911430455428)) (node (lf 53328528777233) (lf 7315497029) (lf 2023635) (lf 53328528777233)) (node (lf 7315234853) (lf 1098999269653364884) (lf 3326211) (lf 7315234853)) (node (lf 9002857885867424645268) (lf 69825364451415) (lf 1376296) (lf 9002857885867424645268))) (node (node (lf 29139004465157) (lf 106115557105825) (lf 1639370194458083372) (lf 29139004465157)) (node (lf 10773348923201055662084) (lf 6375989319) (lf 17114783959) (lf 10773348923201055662084)) (node (lf 7449600047) (lf 6376104027) (lf 3195179) (lf 7449600047)) (node (lf 12819341499) (lf 436900847076114464) (lf 125354795368476) (lf 12819341499)))) (node (node (node (lf 2483200005) (lf 95507501207548606221221916) (lf 486445941139456068) (lf 125357211287616)) (node (lf 5838659591) (lf 56630687883271) (lf 16040714415) (lf 5838659591)) (node (lf 127005338427527) (lf 15101206735) (lf 563017030879117372) (lf 127005338427527)) (node (lf 12953460911) (lf 123709890978005) (lf 3195211) (lf 12953460911))) (node (node (lf 11208302727) (lf 7084401006900703232156) (lf 495453140528414790) (lf 139653010145376)) (node (lf 4228128791) (lf 127557309071496) (lf 1007667) (lf 4228128791)) (node (lf 6789194545579406164104) (lf 14698602707) (lf 1148555360443678942) (lf 6789194545579406164104)) (node (lf 33538661720085) (lf 8265136760400524181660) (lf 3309933) (lf 33538661720085))) (node (node (lf 2951695242168969052172) (lf 1040447) (lf 15638257893) (lf 2951695242168969052172)) (node (lf 123708011454621) (lf 14832771277) (lf 2056371) (lf 123708011454621)) (node (lf 15906250925) (lf 1761367) (lf 3178773) (lf 15906250925)) (node (lf 3355754518) (lf 6376054863) (lf 1753174) (lf 3355754518))) (node (node (lf 10182836931262867980292) (lf 869299194036617376) (lf 16980484301) (lf 10182836931262867980292)) (node (lf 125906229469349) (lf 6375989263) (lf 8389615707) (lf 125906229469349)) (node (lf 12819226791) (lf 16846135515) (lf 3326251) (lf 12819226791)) (node (lf 35738222026805) (lf 123710025212065) (lf 98967321215016) (lf 35738222026805)))) (node (node (node (lf 11074084997) (lf 139101174472891) (lf 9003074085041039229124) (lf 117661971955796)) (node (lf 120409073885339) (lf 15503843527) (lf 16040960209) (lf 120409073885339)) (node (lf 26940786663461) (lf 1843409) (lf 1139548161054703804) (lf 26940786663461)) (node (lf 12953460905) (lf 121510733455517) (lf 3342667) (lf 12953460905))) (node (node (lf 11208417415) (lf 69823350956091) (lf 9076870068535266394310) (lf 138553901154406)) (node (lf 6375858191) (lf 1695949) (lf 67076786634802) (lf 6375858191)) (node (lf 8560118009301034107016) (lf 51132995510293) (lf 1148553160883421374) (lf 8560118009301034107016)) (node (lf 32988905898004) (lf 53332690034775) (lf 3342703) (lf 32988905898004))) (node (node (lf 3025491222364862709779) (lf 1581121) (lf 15638257833) (lf 3025491222364862709779)) (node (lf 1351717) (lf 13758931085) (lf 9224480056518695862450) (lf 1351717)) (node (lf 15906349229) (lf 51682885550102) (lf 3178789) (lf 15906349229)) (node (lf 105565532881064) (lf 123710025162959) (lf 2064508) (lf 105565532881064))) (node (node (lf 117110136283283) (lf 55531042021381) (lf 139104127590573) (lf 117110136283283)) (node (lf 1026915284316102788) (lf 14966989007) (lf 13946306041455445753914) (lf 1026915284316102788)) (node (lf 1450033) (lf 68725987057755) (lf 3277117) (lf 1450033)) (node (lf 68723570860085) (lf 1013431976714698912) (lf 126455112319016) (lf 68723570860085))))) (node (node (node (node (lf 141838207991812) (lf 35738221912093) (lf 15504023779) (lf 125356405981236)) (node (lf 810733704834072708) (lf 15369674949) (lf 1648378493358686254) (lf 810733704834072708)) (node (lf 6912548903) (lf 8781650092566125265038) (lf 17114816699) (lf 6912548903)) (node (lf 26941055115281) (lf 53332555767837) (lf 3293509) (lf 26941055115281))) (node (node (lf 13221798021) (lf 139101174472885) (lf 9003074085041038983332) (lf 123159664394326)) (node (lf 33537050976269) (lf 127008023109831) (lf 130857723297968) (lf 33537050976269)) (node (lf 468396903785332744) (lf 5839167571) (lf 2089087) (lf 468396903785332744)) (node (lf 3557187603) (lf 139103322218701) (lf 3318163) (lf 3557187603))) (node (node (lf 11342520455) (lf 69823350956079) (lf 9076870067985174806694) (lf 11342520455)) (node (lf 6509830161) (lf 6241787981) (lf 2007219) (lf 6509830161)) (node (lf 4094042157) (lf 121510330671253) (lf 3227907) (lf 4094042157)) (node (lf 9002857885867424759956) (lf 6510338135) (lf 1179664) (lf 9002857885867424759956))) (node (node (lf 29139004465171) (lf 35738154827808) (lf 1941613) (lf 29139004465171)) (node (lf 55528088969221) (lf 5436465223) (lf 16443547829) (lf 55528088969221)) (node (lf 7449485359) (lf 1108003719927611542) (lf 3211559) (lf 7449485359)) (node (lf 4228341787) (lf 1008928926708973774) (lf 116558702215196) (lf 4228341787)))) (node (node (node (lf 9798992004) (lf 68723570810925) (lf 55531981545509) (lf 116561118134336)) (node (lf 188423) (lf 1026937276964839556) (lf 16040911023) (lf 188423)) (node (lf 10847144907794660253702) (lf 1513254010252525584) (lf 68727664902236) (lf 10847144907794660253702)) (node (lf 11215908654132681342992) (lf 51132995575837) (lf 3293511) (lf 11215908654132681342992))) (node (node (lf 4764917767) (lf 139100905971885) (lf 61029808365639) (lf 125359358771296)) (node (lf 8117414157133615890572) (lf 114362498449544) (lf 129757943038128) (lf 8117414157133615890572)) (node (lf 101716705222823) (lf 14430150867) (lf 69827176415294) (lf 101716705222823)) (node (lf 12148170899) (lf 121510330736797) (lf 3211625) (lf 12148170899))) (node (node (lf 112711552966797) (lf 8523341883) (lf 7047274537) (lf 112711552966797)) (node (lf 53330676293661) (lf 5167947789) (lf 2023603) (lf 53330676293661)) (node (lf 7315365933) (lf 1098995421161226388) (lf 3350935) (lf 7315365933)) (node (lf 3422871575) (lf 6376087639) (lf 1474612) (lf 3422871575))) (node (node (lf 46731190509573) (lf 869299194305118384) (lf 16980484325) (lf 46731190509573)) (node (lf 10773348927599370608644) (lf 7449731143) (lf 16577781975) (lf 10773348927599370608644)) (node (lf 11879702695) (lf 6376087635) (lf 3244331) (lf 11879702695)) (node (lf 12819325083) (lf 53332622934048) (lf 126454307012636) (lf 12819325083)))) (node (node (node (lf 4630683653) (lf 95509714830349899919622172) (lf 486445941139456036) (lf 126456722931776)) (node (lf 10134634630) (lf 1468220762757849094) (lf 140203773452495) (lf 10134634630)) (node (lf 95668787273862) (lf 15101206733) (lf 68726725247036) (lf 95668787273862)) (node (lf 106114751766697) (lf 139103322218715) (lf 3244363) (lf 106114751766697))) (node (node (lf 13355786375) (lf 1564735) (lf 495453140528414758) (lf 126459138850916)) (node (lf 6375612439) (lf 647245) (lf 811091) (lf 6375612439)) (node (lf 8560118009301034123428) (lf 14430134419) (lf 1148555360443678910) (lf 8560118009301034123428)) (node (lf 32988906012708) (lf 9298167940976811278492) (lf 3342701) (lf 32988906012708))) (node (node (lf 1543675923) (lf 140200686117051) (lf 15638257893) (lf 1543675923)) (node (lf 123708011454609) (lf 15906513101) (lf 1859795) (lf 123708011454609)) (node (lf 12684992677) (lf 51682885648454) (lf 3227925) (lf 12684992677)) (node (lf 4161060886) (lf 8523604055) (lf 1835104) (lf 4161060886))) (node (node (lf 10182981046450943836164) (lf 869298094524989600) (lf 16980484269) (lf 10182981046450943836164)) (node (lf 125906229502117) (lf 7449731087) (lf 8389615675) (lf 125906229502117)) (node (lf 11745419407) (lf 9224371956933029675162) (lf 3178801) (lf 11745419407)) (node (lf 35738222026781) (lf 123709958095056) (lf 105564391079976) (lf 35738222026781)))) (node (node (node (lf 13221568645) (lf 139100906021045) (lf 9003074085041039229092) (lf 123159530176596)) (node (lf 1286173) (lf 13893165191) (lf 16040960177) (lf 1286173)) (node (lf 57727112241189) (lf 15101206673) (lf 1139548161054572732) (lf 57727112241189)) (node (lf 11879653521) (lf 139103053766813) (lf 3178833) (lf 11879653521))) (node (node (lf 13355901063) (lf 4362592303) (lf 9076870068535266394278) (lf 139653412798566)) (node (lf 1318945) (lf 1794255) (lf 2023669) (lf 1318945)) (node (lf 163831125229612) (lf 50583239802948) (lf 9408965512754617893054) (lf 163831125229612)) (node (lf 103916265447589) (lf 69825498701915) (lf 3252619) (lf 103916265447589))) (node (node (lf 10134659219) (lf 35738221944865) (lf 1908965) (lf 10134659219)) (node (lf 29140078370853) (lf 15906611405) (lf 16980549861) (lf 29140078370853)) (node (lf 15906218125) (lf 135804653068439) (lf 3195173) (lf 15906218125)) (node (lf 12416614568) (lf 140202833862871) (lf 2080894) (lf 12416614568))) (node (node (lf 99516339626117) (lf 1459212463857246212) (lf 1135037413527748780) (lf 99516339626117)) (node (lf 1026919682631049348) (lf 16040730831) (lf 17114833147) (lf 1026919682631049348)) (node (lf 35737416622121) (lf 68725718605909) (lf 3350935) (lf 35737416622121)) (node (lf 68723570860061) (lf 123709957996704) (lf 138549740404776) (lf 68723570860061))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x190e060824104c5 0x191614983c306ad 0x70e0e184c70399 0x9540e6c4f30a5d) (w 0x191e1938358898f 0x192628784b3067d 0x95e12b82590281 0x1482325c4b30a5d)) (q (w 0xd82290c5250982 0x752292c4ed07ca 0x131a326c4390972 0x130c213464f8796) (w 0x136421f44218842 0x134c29a4427899e 0x12d40e94651899a 0xd6232ac52f0ca7))) (q (q (w 0x13141a546578976 0x68c0e9434b86a6 0x146a32cc09306a7 0xd0232dc4e109fe) (w 0x13b41b2465d864e 0x72c09981c68cbf 0x24c1eb83588267 0x13341b44661864e)) (q (w 0xf7414d836386c6 0x214144834e86d3 0x182c23786068cc7 0x199e264851a8ccb) (w 0x196a334c4ff0a3d 0x186430d861508de 0x170c2ca466b8c1e 0x19be18e83f68cdb)))) (q (q (q (w 0x177c27482270cd1 0x19c62e985d10bba 0x19ce11384e30cd1 0x107233ac32706ad) (w 0xa841b3467788c6 0xd5c259852a8cf3 0x17340ed85d08cf7 0x19fe14183488cfb)) (q (w 0x14ba340c4ff0a39 0x112c31746838486 0x1a1e26781c68d0b 0xd2a0cbc1970281) (w 0xc7420046898506 0x1a360d181ba8d17 0x166a347c46f0a41 0x4fc15d85730b4e))) (q (q (w 0x1a4e24981408d23 0x1f434ac1af038d 0xbc417b867a8d2f 0xbde0ce826e85e3) (w 0x129a33dc2a3001d 0x147a34cc46f0926 0x15d234dc4e3044e 0xd9a2bac13f0a9e)) (q (w 0x12e420c469d898a 0x8c4271851e8d3f 0x1a8e11b82648d43 0x1a961d884e10699) (w 0xecc353c4750a41 0xebc03d834a8d53 0x119c29046ab8506 0x1abe19383428d5b))))) (q (q (q (q (w 0xfda27cc4f90a5d 0x12ec1a146b1874e 0x15ce2b9813e8d67 0xdda35ac3ab0d41) (w 0x12ba04dc3390136 0xd6235bc4770332 0x67409d46b98c96 0xdd426e413b88ca)) (q (w 0x1aee1d7868886eb 0x74235ec4f30a25 0xa1c21146bf8486 0x142628484dc8d83) (w 0x6e2361c3190569 0x3241f746c58976 0xaec33685b88d8f 0x1b2612482648cdb))) (q (q (w 0x151a365c4ff0a69 0x1c2b786cd8b7e 0x87c11781408d9f 0x1b4e12481cc8da3) (w 0xaec00386cd0b2d 0x1b5600c81268d9b 0x165a36bc1a3036d 0x12c420b46d98b7e)) (q (w 0x1b761e283568db7 0x74236fc47b0839 0x8cc0a046e18346 0x153c2a642338442) (w 0xcfc25b84148a9b 0x1b8e02081168a9f 0x1b9619f82790839 0x49234ac0790d29)))) (q (q (q (w 0x90c37046e781ca 0x137628084dc8dd3 0x129c17d84790581 0x55425242fb895a) (w 0x129423f8155895a 0x5bc09781168dd7 0x1bb62838140825f 0x1a377c30907e5)) (q (w 0xd022a3c5490a8e 0x11fa2a4c1bb0976 0x1bc625384ad05ae 0x75a379c1f30a25) (w 0xb3428746f58112 0x1be608881408def 0x4fa367c6cf027d 0x12e40e8456f8ade))) (q (q (w 0xd04259850e8df7 0x165e2cb82ba8dfb 0x144a37fc2190281 0x1c0e19f87018966) (w 0x71a382c46f083d 0x12d4341470782ae 0x1c2e23e841e8e13 0x1a386c4b50a5d)) (q (w 0xfba2a0c5430a82 0x9040eb4543870e 0x1c4627f85368e1f 0x108a389c1a303a9) (w 0x12d42894715851a 0xd2a38cc1b90e2f 0x1c40dc471b851a 0x1c7e12086e08e3b)))))) (q (q (q (q (q (w 0xd5a390c32f06c9 0x88c37f47238966 0x1c961e383ee8dff 0x1a0a393c2790695) (w 0xe44289472987ae 0x12e420b472b8422 0xb5c253472d8376 0xe4432e472f895a)) (q (w 0x9d60ca82748e63 0xd82399c3910681 0xf641b0473587ba 0x3540574737866a) (w 0x86c1148140815f 0x1ce60cd82768437 0x1cee24184850d21 0xad239ec4b70871))) (q (q (w 0xf5c263473f863a 0x1ce611187388e83 0xe9c3a1c3170801 0xc541ee83fe8e8b) (w 0x1cf639e835a8e8f 0x45a3a4c2790831 0x11bc28e474b807a 0x1d3e01b84428e9b)) (q (w 0x13ac22384d10a6d 0x9d612b82748ea3 0x12b23a9c48b0a69 0x1a3aac45f063a) (w 0xf641b1454d8a9a 0x1d661ef83628eaf 0x7223adc403086d 0xf7c32f47078e0e)))) (q (q (q (w 0x1d7e20184388ebb 0xaca3b0c6ed0a6d 0x5023b1c31d08b6 0x1cca3b2c22b043a) (w 0x101c21e476780e2 0x1dae279852c8ed3 0x1bb23b1c2a50ec5 0x1db629e85390926)) (q (w 0x13c40e982370a71 0x1b642c1476f896a 0x109236cc2810576 0x14f23b8c51b09a2) (w 0x1b0229dc53b0992 0x137c385453d89ca 0x1c2e27287148d83 0x1dc2387c0930e1d))) (q (q (w 0xf4c178471589be 0x152e2a5800685e3 0x4fa003c545000d 0x15b409f45458ad6) (w 0x4fe2b8813e8ad7 0xaea2b6c5930575 0x166415d45718b2a 0x16562cd82ba8b27)) (q (w 0x101215dc59d0575 0x16b420245998b56 0x10162d484048b37 0x151227ec5c509f9) (w 0x17042b645458b82 0x10162e084048adb 0x1a2afc5c30abd 0x170c2b540078b86))))) (q (q (q (q (w 0x15c62e185708ad7 0x155a2ccc5c30b31 0x16fc2b045578b7e 0x160e2df85828ac3) (w 0x158a2c6c5bf0b19 0x16ec2c245638b76 0x4fe2dd813e8b0b 0x161a2c9c5bb0b25)) (q (w 0x169c2c745878b4e 0x16762d385a08b1f 0x16522a5c5a70a95 0x15fc2a945958b4e) (w 0x156e2bf855a8aa7 0xb022bfc0e50e59 0x90432c45a18922 0x16a6072841a8b4f))) (q (q (w 0x16ae072869f036d 0x1b3a2d6c3e10581 0xad22ddc1a7034a 0x16fe18e845f050e) (w 0x9042e0c09303a5 0x140c0cc82348b87 0x11bc290851b095e 0x16b211ac46109be)) (q (w 0x95432c45c587b6 0x1cb60d181b88d3f 0xaca3b8c24904c5 0x129a3b9c31d08ca) (w 0x1dde22e87758916 0x1b2c29c817b04b5 0x82c2f1477989fe 0xc541fb477b840a)))) (q (q (q (w 0x190a3bfc3e10efb 0x9e41a847818416 0x105c258850e8f07 0xcac19486cc8f0b) (w 0x1e2635981b88f0f 0x3f23c5c4ff0a71 0x7140e3802302b6 0x1356290851f09aa)) (q (w 0xd9a1dfc3bf09f1 0x41c3ad44f989a6 0x1e3e1e083ee8f1b 0x74a3c8c2cd0689) (w 0x13b43c547938356 0x1e561bd878e8f17 0x10e23cbc5030a3d 0xf2c2984799820e))) (q (q (w 0x20c1a6479b84aa 0x1e7e14d85248f3b 0x7423d0c3ad0cfd 0x4140ea47a3896a) (w 0x1e9e1bc83408f4b 0xfca3d4c24f0a5d 0x15ec10a47ab870a 0x15ee0d484bc842b)) (q (w 0x7fc3d6c4f70a25 0x1ec6276853e8f5f 0x14b2331c4e90cc5 0x14c23d9c16502ce) (w 0x1eca3dac16502ce 0x1e8e0b281630f46 0x63e0c785450aed 0x15de187856d0b3d))))))) (q (q (q (q (q (q (w 0x167e27782a106c1 0x5c13f854d0b11 0x5940b181d68f6f 0x1eee0b281d08f73) (w 0x153a3dec1470a2d 0x1eb22a7c46904f6 0xbc21c47ad83f2 0x59c0b1875a8f7f)) (q (w 0x14ec245863c8eb7 0x1f0e20184168f83 0xd041a2827b0f0d 0xbb417984348f8b) (w 0x1efe01687be8f8f 0x74213fc2c504fd 0x122c25647c9846e 0x1f3620184148f97))) (q (q (w 0x1f3e16582d10835 0x10523e8c5750b6d 0x122c29d47d385a2 0x1f5e150843c8fab) (w 0x1efa3ecc48b08b6 0x8f413147db8806 0x13a4197879c8fbb 0x7e411d82628fbf)) (q (w 0x1f8600a81268477 0xeda3dec1490f79 0x1b2a3f1c34f05b2 0x11dc34047e58922) (w 0x1fa6271822f0fcf 0x1fae16282c90c91 0x165a3f6c5bd090d 0x119c25747ef8b1a)))) (q (q (q (w 0x1fce1c283ee8fe3 0x1fd622d848b087d 0x15ca3eec1f90fb9 0x10f23fbc17f030a) (w 0xa84245836b09ae 0xca419f47f988b6 0x1c2638481d28ff7 0x1d823fec2570ed9)) (q (w 0x1d860cd819504ae 0x11343c682ef0871 0x1cba3ffc1070806 0x122c3b0845b0916) (w 0x167e197859e9003 0x1112401c5030a39 0x82c2894805891e 0x20262408530900f))) (q (q (w 0xfba405c30d07e5 0x6540a0480d8716 0x1fa412b480f8336 0x224148836a9023) (w 0xdac26b84429027 0x2056042800e8887 0xb0213bc1a104ed 0xcbc33148178536)) (q (w 0x205603e88149033 0xab2384c2430e11 0xab200fc2b3003e 0x1f41a7481b851e) (w 0x207e01982ae903b 0x14aa37ac6f506c5 0x1244375482189e6 0x11d41d6865a9047))))) (q (q (q (q (w 0x1bce27886f28cb7 0x1d6e11f875b04c9 0xa5a3e3c7c707e1 0x161c2da48258062) (w 0x5c413c46d0502 0x1922414c341029e 0x752415c46904f6 0xb9c21a482d821a)) (q (w 0x1f1e3e3882f85d6 0x1f62418c3e306c1 0x81428847d989da 0x20d606785429067) (w 0xd5a41bc3010551 0x11bc28d48398776 0x1d8241ec4df1077 0x1d3a41fc4eb0916))) (q (q (w 0x11c42574035806a 0x9bc24f86808e9f 0x127e38884930eca 0x9c2420c4770a41) (w 0x191a138c73904ae 0x160414048438126 0x3dc20f48458a82 0xf1c1f8484788e6)) (q (w 0x101c20f48498192 0x213619783669097 0x12aa24fc811093d 0xbc417c484f8612) (w 0xbe60ca826e85e3 0x1482428c2870691 0xc7425748538746 0x8243de826690ab)))) (q (q (q (w 0x216618e83fe90af 0xdbe1b6836f0681 0x216e1a480250699 0xfba41ac3c51069) (w 0x217e1e3885d8186 0x218604082890695 0xfe2431c32307f9 0xa7421e43f9863a)) (q (w 0x219e275849710cb 0x1f5a3a9c4eb0ea5 0xf8429d47d789de 0x82c35e48698922) (w 0x1d3626f874c90d7 0x21b62728287069d 0x19e2437c15b01f5 0x76c0e1467989de))) (q (q (w 0x7c40d487181ea 0x215418e84751037 0x21d610881b890e7 0xd3a35ac4ff0d69) (w 0xd3243bc34d05b2 0x7bc29c47e38fc6 0x62c13241f183e2 0x21ee240843490f3)) (q (w 0xff243ec1a30979 0xfc1b2487f81aa 0xc54160403f86c2 0xfea441c31b1103) (w 0x32413243fb8752 0x67c25648858482 0x222610181b8910f 0xcbc3d0c4e10f41)))))) (q (q (q (q (q (w 0x223618982b49117 0x131a43ac1a310e9 0xf7c42c488f8776 0x224603286ae90b3) (w 0x19e2449c3330699 0x11bc4014679865e 0x22560b884aa9007 0x108a44bc33310d9)) (q (w 0x90c1304899880e 0xf6c28283769137 0xbf417f853a913b 0x2286269851a913f) (w 0x1112451c25503a5 0x74a452c4ef0542 0x8140db48a78486 0x22ae27f874c9153))) (q (q (w 0x1d32456c2310d1d 0x12b2457c4ff0462 0xbfc25348b18626 0xa1c15642ff895e) (w 0x22ce14d831308be 0xaba45ac0dd0841 0x124425642fd85fa 0x22e644f84aa916f)) (q (w 0xd9245dc0c904c5 0x135c20e48bd866a 0x108c437841c917f 0x20ea437c4c509ae) (w 0x1f9241dc4df09fe 0x56407d47e587c2 0x2306102826282b3 0xab400f82db051d)))) (q (q (q (w 0xaf418a8822803f 0x230e32b81d49047 0x71607a81ad0389 0x129a0c8c191032d) (w 0x1484119848f0326 0x2316193835a832f 0xad418180370551 0xd1c1474303855a)) (q (w 0x13ac21e48c7804a 0x122c27584449193 0x93412986909197 0x9e01380fa849b) (w 0x233603580730a99 0x74a381c3850e05 0x7b40a048cf8cae 0x234628f851b02ba))) (q (q (w 0x20c22ddc5bb0371 0x19fa418c4ed066a 0x53428b467f8742 0xd6a469c20f036e) (w 0x235604a81d50062 0x191a46bc2e70531 0x30413148d9878e 0x7cc3b848db8416)) (q (w 0x237e233841691bb 0x1a02470c4070fb1 0x3dc36048e388ea 0x1b06197886c81ef) (w 0x122c472c4eb0e21 0x154e2a9804491cf 0x14fc474c4d306d5 0x23ae1c2865c8a7f))))) (q (q (q (q (w 0x2012476c46d0a21 0x8640e248058222 0x1bfa0e2c1db09ce 0x866138873904ea) (w 0xc741d280d50801 0x9d624888b084e3 0x1c9a356c1f30d59 0x124c3b2472780ca)) (q (w 0x11d418d84ae8e73 0x23be11686a89163 0x1d7a463c2d9118d 0x112c3ed475f8896) (w 0x214627288508fb7 0x2012401c4df1005 0x13b43fc480588ba 0x23c622587c28ff3))) (q (q (w 0x2002415c38d1055 0x138c26a480189d6 0x65e22e819689ab 0x110622084cb0889) (w 0x153a222c44d0f19 0xe343f5454f871a 0x127e271849e8f1b 0x1fae22784510c6d)) (q (w 0xaea479c0e50d19 0x22b247ac37b0706 0x1efc36748ad8756 0x6dc0b281e300ae) (w 0x1b840ea81250376 0x6da47bc1070346 0x68c47b8125028e 0x440dd48f7820e)))) (q (q (q (w 0x23de09381a311ee 0x3942018107089a 0x3ae07581ba91f3 0x23ee280839f0d41) (w 0x148247ec59d0b69 0x7940e842db85b6 0x1bec21b41e583c6 0x23fe0b381650df7)) (q (w 0x8be23b822f0a41 0xd32480c4510c01 0xcd41b54903902a 0x6ac0ea490589da) (w 0x1bdc19f4907811a 0x155403a4909871a 0x514077490b8a82 0xf2c1e3862c921b))) (q (q (w 0xf5c12a86b8921f 0x25448549118126 0xf7c1b54913811a 0xdc1b1491589da) (w 0xa8439b49178066 0x164414c473789de 0xf341e986909233 0xfc416383ee9237)) (q (w 0x152c2b4810e858f 0x15dc0c48690923b 0x248612488ba923f 0x1542491c8cd0575) (w 0x152c2b249258a82 0xc64252492781da 0xe7c160492988ea 0x33c406492b8766)))))))) (q (q (q (q (q (q (q (w 0x173433e82f6901b 0x9fc1f642f784ba 0xeec1fa85810bae 0xa5429d85410f8a) (w 0x11143ff84390902 0x72c2ea8065120e 0xde427184cf09da 0x41c05f8403089a)) (q (w 0xdcc18282c084ff 0x19cc16f87fd0e22 0x204411384e30d02 0x128c15643058fd2) (w 0x9fc14882730942 0x72c46384150872 0x41c47880dd01ce 0x11342018305099e))) (q (q (w 0x204447382f70bb6 0x138c34084670ce6 0x13fc3a685d9044e 0x344139427f844e) (w 0x75425c843685ef 0xfb611b8658860b 0x6ea16dc2d905b5 0x1ce438841bb81ca)) (q (w 0x6e400a8926882b 0x15c48544a1836e 0xf0c1de85968947 0x121e0b384868e23) (w 0x1b1a38ec2030e39 0x40421f4739870a 0x1fa6032868c8f8b 0xa62463c455087d)))) (q (q (q (w 0x742478c5970b1a 0x41c0944927820e 0x249e0d18926925b 0xf4439d492f846e) (w 0x75a498c52d039a 0x13ac29b493384aa 0x24662a68918926b 0x1fb249bc4f30a1d)) (q (w 0x9c20e47ed8aea 0x3043644027883e 0x94030800e9273 0x18638681d0804b) (w 0x15d23a4c74906a1 0x164249dc1f50402 0x11249ec2970a9a 0x25439e4925924a))) (q (q (w 0xdfc287473d852a 0xeec030493f89ea 0x250e06e81b69283 0x6f24a2c4f30a21) (w 0xc9c19f494781ba 0x252e07281b69293 0x152a4a6c02301f5 0x9f420c47db8fb6)) (q (w 0xa543af494f81ce 0x4142a349518212 0xdb428749538ade 0xc42a6495589ea) (w 0x91c11e857292af 0x91e1938908847b 0x249a040c0810e35 0xc8c255471b84aa))))) (q (q (q (q (w 0x256e0a281b692b3 0x1a424aec4b1086d 0x41c483495f85d6 0x258e082890a92c3) (w 0xf1c04986570b85 0x202e1c4880a8caf 0x1b8246cc09311b1 0x10da08ec261023a)) (q (w 0xfc24b2c16902da 0x30c2a1484f909e 0x25a6044835292cf 0x23da4b5c3790d8d) (w 0x1b8247bc0e50806 0x151a4b6c2370202 0xc4094496f80e6 0x9824b8c2990056))) (q (q (w 0x23124b9c2650146 0x42414a81290052 0x9ec3e9833e8213 0xd5c17788208fa7) (w 0x16941c9497587a6 0x235c1ab45938b26 0x25e627a851292ef 0x11ac288497b86fe)) (q (w 0x41c48386cc92fb 0x2606176856c92ff 0xfe24c1c031024d 0xe4a4c2c0d50756) (w 0x22b431a45a38b46 0x13dc47649878c76 0x15b434888ed8b66 0x15b42d1898986fe)))) (q (q (q (w 0x262e121852c8b47 0x186c27382310cd1 0x263630a85e50c32 0x41c496890d024d) (w 0x263e2a589190aca 0x261e32089870be5 0x2646093890d0251 0x15f24c9c0131089)) (q (w 0xaea09fc217027e 0xf341e984f3048e 0xf36104897c842f 0x177c2e586b50bb9) (w 0xab22bec5cf0bae 0x12ba35ac45b063a 0xb024bec46f08be 0x2024220499587b6))) (q (q (w 0x183441d86069013 0x7e42d149978c16 0x21122d1c37f0d22 0x1b564c981070daa) (w 0x13fc41d86a10bd9 0x177413f85de9333 0xe3c366427f8b9e 0x1f821c0c06f0702)) (q (w 0x5409547e18022 0x116c465499b8022 0x6060c0856e9197 0x1ea24cec16b0add) (w 0x117c15647a989f6 0x154492499f863a 0x13ec0f1852e80ab 0x122c20388c889f7)))))) (q (q (q (q (q (w 0x161414049a188aa 0xe4e16583930b4a 0x1b642c082930809 0xe4c28684bd0502) (w 0xdfc2cb44058596 0x61c0c04585871a 0x11bc22f84208303 0x16961d5883a830f)) (q (w 0x6040b18925024d 0x18524d1c5470ade 0x14524cfc613133e 0x4a20ffc4f703fe) (w 0xb2c422405580aa 0x1a324d2c3410686 0x15ba071c07301c6 0x7a425e49a782ca))) (q (q (w 0x79c05541e983a2 0x6040d481e503a2 0x263c083892500a6 0x211415b82cf1232) (w 0x143a029c547067a 0x7960e880ab896a 0xfaa0f3c8cb0bb5 0x251c38a42b791ae)) (q (w 0x235e237868f03e6 0x1db436581ed0d25 0x61c20e81570996 0x1d3423784df08be) (w 0xac4c1418789fe 0x562349c09106b6 0x23402e40218042 0x38c05089a500bb)))) (q (q (q (w 0xd040d181b911aa 0xf0c36c4159864e 0xdbc16581590726 0xc9c07183410686) (w 0x754083891882b3 0xc9c04983d506b6 0x5641c9c06b0346 0x68c46a80e31086)) (q (w 0x122c49a4159864e 0x3941c9868c928f 0x68c07188d502b2 0x11b20acc843064e) (w 0x263e28b8983859a 0x13ac203848b118d 0xe340bf8988918f 0x98405c82669313))) (q (q (w 0x21124c4c989134b 0xe34202835b011a 0xd0c1b781b9070a 0x235407187670682) (w 0x10ea202c3270346 0xf542c2443b820e 0x210c1c984049353 0x68c46a80e302b2)) (q (w 0x5943704393864e 0x152c2b981030dce 0x6dc03581fd041e 0x23541c980e50d1a) (w 0xc9c0ac81a301c6 0xe4e1fc85d682b3 0x159204cc09900b9 0xb44c882810b0e))))) (q (q (q (q (w 0x4176835b0052 0x25c2000c0010db2 0x244486835b052a 0x1a403783810d26) (w 0x15c42c985650b16 0xb02048c3270b2a 0xfe61cb83a70fca 0x1016302860d132e)) (q (w 0xf3c1ea80010d99 0x161e268841c8acb 0x23c21c0c0690701 0xf54387835b020e) (w 0x262366c3270126 0x12f204cc5650356 0x41436645298a52 0xd0c165836f0e1e))) (q (q (w 0xa624d5c3270682 0x2642c580030daa 0xd6c00085930ae2 0xb2c1b7809307aa) (w 0xe19383410686 0x1b4427584990d95 0x15c622a841c8133 0x185a36ac08d0f25)) (q (w 0x138c33986690132 0x6ac29486d48133 0xa640e7835a8a53 0x153400c8013024e) (w 0xc9c2cd8529097a 0x4c09341cf87a6 0x14a6483854d0032 0x181c30688c70c11)))) (q (q (q (w 0x26b600b89188f27 0xde41c08999130d 0x41c3c989ad067e 0x1c3c36a8101020a) (w 0xc9c049835b0482 0xa4413f899e8703 0xe04193809306b6 0x9e400183d707aa)) (q (w 0x19cc1c7898c8f27 0x1e4c19f83790122 0xc1c085cf0bbe 0xc9c1e783d507ae) (w 0x41c463863c8123 0x2442ee43818202 0x1e4e01589908123 0x1e4c1ad4987820a))) (q (q (w 0x157c0038095020a 0x2a405282628abf 0x210c0ac8090814b 0x15c620385708153) (w 0x1ee40c08145031d 0x261c4b881a90ac2 0x162c4d688d50d26 0x60600b83270abe)) (q (w 0x7a22afc50b0151 0x1f8403a41e98352 0xf1c2af4793920e 0xb141f9455f9086) (w 0x242c2a680cf0576 0x231c30b47b9802e 0x1dbc27585da930f 0x166425e498d8bbe))))))) (q (q (q (q (q (q (w 0x16414c858b131a 0xf5c1dd8181000a 0x24c1ad884307aa 0x15ea0c0c159064e) (w 0x414478457b89ee 0xe342c285570f26 0xf54048835b0722 0xdb446c81590126)) (q (w 0x210c1938181067e 0x4242b1890c8303 0x1d448585590d26 0x152084c159064e) (w 0xb3c05c80bd00a6 0x15940eb835b058a 0x242c42183270126 0x241c39e81590fc2))) (q (q (w 0x242c1c8833f020e 0x41c483873d0fc2 0x2440c08159064e 0x14e0ac884311b2) (w 0x14a40808107130d 0x185430d83d50576 0x18641a0838d0002 0x14c1b783430abe)) (q (w 0x246193884302b2 0x14a42c68107039d 0x13cc10b85850b2a 0xe34000809107a6) (w 0x18641a0834306de 0x157c0ac8843064e 0x3541c9409180a6 0x210c1dd85d70b96)))) (q (q (q (w 0xde439888eb0122 0x24602983270682 0x210c04883c70005 0x422001c05302b2) (w 0x6144d2405392c2 0x10c42cd40919312 0x1fdc07784bd024a 0x2440fc82090a1a)) (q (w 0xbb42c285950ac2 0x242c251805906b6 0xdb40018159064e 0x168a02cc38d1086) (w 0x266c0bf818507aa 0x2f63c080028123 0x90438786d512c5 0x564193833f002e))) (q (q (w 0x1c3a077c0bd0006 0x2f40018059020a 0x3bc1c6809101de 0x23640018843017a) (w 0x24611f857280b3 0xc42180591355 0x1a400087b880b3 0xfcc1a0833f058a)) (q (w 0x56419380cf070e 0x2a442183bd0786 0x1b62001c00300b2 0xa444d040bd802e) (w 0x244c029835b0c7a 0xc9c1a0833f002e 0xf14320863902b2 0x1642af88430152))))) (q (q (q (q (w 0xe0431c40538006 0x14a2084c64101df 0x4243c983430002 0x14c1c188f50ab6) (w 0xf0c1e283bd0006 0xc9c2af80590152 0x852000c1591086 0xf3c47840038a8a)) (q (w 0x14483810700a7 0x210c17680010a9e 0x3844d3812880b3 0x1a4c01581a903ae) (w 0x242c2ab88d5020a 0x244c1ad805900ea 0xc9c1a0833f04fa 0x1a4202cc00102b2))) (q (q (w 0xbb447840a98496 0x234483835b020e 0x42a78327000a 0x26a2084c84306da) (w 0xc9c34981298a8e 0x9f402c81091086 0x4a442141818002 0x413e80590212)) (q (w 0xbb412880a88253 0x254082835b03ae 0xc9c0c080e10252 0x1641b680010a9e) (w 0x2a42e041299086 0x40c1ea80010a9e 0x11ac25c890b0fc2 0x56420d84190d26)))) (q (q (q (w 0x164084884306da 0x419381290686 0xd6c4c085548303 0x60400a891300ea) (w 0xdb408481290686 0x564421832700b2 0x49202cc0010a9e 0x4264d1856f0206)) (q (w 0x151c206846b0af6 0x4262a381088253 0x42425882130a29 0x1a4c09481ff082e) (w 0x104c4aa85968213 0x4242a388430a9e 0xcfc399806900de 0x419380590722))) (q (q (w 0x6061c885168253 0x29c02a816503c9 0xba417a81810146 0x151c2b781030252) (w 0x103c2bd80e11086 0x1a403781090826 0xe44193833f0e66 0x235202ac00100b2)) (q (w 0x42420980550156 0x1ccc19f806900de 0x419380590722 0x16625c85c280ab) (w 0xd6c08382ed00a5 0xc9c002808d120e 0xf541e7859680a7 0xf3c05440a384f6)))))) (q (q (q (q (q (w 0x384176897102ca 0x1a4c4a8835b03ae 0x16342a38095020a 0x9ec13e80530146) (w 0x210c0008327067e 0x56402a827e80a7 0x1f4c4a7897e8147 0xc9c20187ff12a2)) (q (w 0x26430d40a78002 0x56405186030c32 0x29c1bc80550776 0xf5c421805306da) (w 0x1643e940999086 0x15400083270b26 0x210c1b688d90132 0x4141c786cc8003))) (q (q (w 0x2641ea870f0002 0x6421805306da 0xa542a340538b9a 0x165c1ad806f00d2) (w 0x24c193854f0682 0x16628282c080ab 0x122c41185350e5e 0x1542ed84eb08ba)) (q (w 0x67410c80d50b96 0x175c02985dd0816 0xeec000867d0ba2 0x177c1e783d5078e) (w 0x12441cc82c080ab 0x2662eb839307f6 0x23542a789230681 0xc9c2ee85cf0346)))) (q (q (q (w 0x15602a83d5079e 0x2334051c1a311a9 0x88c26787fc814f 0x3d427388710392) (w 0x1941dd81db0bb2 0xd0402a85df00a6 0x11cc12b4109864e 0x674230853b094e)) (q (w 0x172c2eb80d50132 0xeec2ec85cf00e2 0x4242ef83c700a6 0x1744193834100aa) (w 0x266285827e80ab 0x1c42eb89850b95 0xf1c32e83bb0132 0x1de202ac5d100aa))) (q (q (w 0x1a1a04cc4cf035a 0xc9c0534109897e 0x4a61028516814f 0x17720acc4b5036d) (w 0x90436a80750f02 0x5c1ea82bb0ab6 0xc9c02a81b3067e 0xd6a03ac3cf0cba)) (q (w 0x24c38786d512ae 0xf541e782bb0482 0x91c25a85c2830b 0x226203ac05500ea) (w 0x1d42ee41cf88b2 0x6dc20984a080eb 0x68c094820511a6 0xcfc1a0806b0146))))) (q (q (q (q (w 0x1d400085cf064e 0x51413041e580aa 0x43a0ffc1b70942 0x8042b942138862) (w 0x169c30541f583ea 0x1d602a807503ca 0x6120acc1590a25 0xd0419f827b002e)) (q (w 0x10820f2c32700aa 0x9e410ac46108de 0xc9c2ec80f5067e 0x14e0f2805300ea) (w 0x173a0f2c1f30c85 0x61210bc5cb00e2 0x169c193860704f6 0x14c1a0833f002e))) (q (q (w 0x19da14ac32700aa 0x142c20286650996 0x14ea167c4df0816 0xb3c2fa42f58902) (w 0xcfc13c80750002 0xa541e3832700a6 0x17e42d285e0859f 0x7cc4a1436f8002)) (q (w 0x1c41b7874d042a 0xf1c14a82cf0346 0xcfc13c807509fe 0x183203ac3270682) (w 0x14c02a80750b4e 0x156232885480a7 0x60c0c481f90d21 0x171c120826504c6)))) (q (q (q (w 0x2fc06a80d30ba2 0xde41dd85d70726 0x14c1b6838d07aa 0x177203ac5dd0b96) (w 0x1d602980750722 0x62628583c70af9 0x1bc2ec827d0685 0xe3c2e881851076)) (q (w 0xc9c03a86730312 0x1d61e3805306f2 0x61627380f5039d 0x173a0c4c0c50b8d) (w 0x83c054407580ea 0x29c32c872d04a2 0x14c1c6836d0576 0x6640a040a980ea))) (q (q (w 0xf5405441cf8326 0xa561e385d68153 0x12f2167c55d01d9 0x1c27e85670426) (w 0xd0c039806b014e 0xd6c128824b0596 0x24c32c859303aa 0xdb400080a907aa)) (q (w 0x28c14a83e900a6 0x1e03a81a3064e 0x157425e840f01d9 0x1742a6854109fa) (w 0x640fd80a1041a 0xe4434681b90686 0x28c0d1800700e2 0xdb4000832700ea))))))))) (q (q (q (q (q (q (q (q (w 0x1742000c5df00a6 0x4421400784fe 0x14e0b986d08003 0xc64494851d095e) (w 0x12aa02ec4e308ea 0x87c36881cf0926 0x11d428d851d05aa 0x239a03ac4e309fe)) (q (w 0x3a050c8cb12da 0x2a62e5807900fe 0x1a8a076c4f506e1 0x1194256421382fa) (w 0x6da14ac31d043f 0x43a100c20101d2 0xc0c14a410f82d2 0x129a181c19d08ca))) (q (q (w 0xdbe303866508c2 0x21b8c4030fa5 0x8f43b540019222 0x14b42438260847b) (w 0xe3e0a3895a8703 0x1b1a1c9c48f087d 0x125425543bd878e 0x1b4428c8193079f)) (q (w 0x11bc230841e87ab 0x103623e8140880b 0xb02207c0311231 0x10c61cc84198752) (w 0x234223ec0d310c5 0xf52243c6cb02f6 0x64c3aa43d5862a 0xa1421044fd8926)))) (q (q (q (w 0xeec3a9450d88e2 0x8a424986f08a2b 0x124c1b7421b8436 0x142c1108233039e) (w 0xe5c1d382c08443 0xdbe14883568453 0x1e22294c4810881 0x104c09445578032)) (q (w 0xe141028703036e 0xbb420745598346 0xc9c1ad864703aa 0x1c4415b867485db) (w 0xe341bf8690856f 0x103e3e8846c86b7 0x12ba2adc97707d5 0xe442e5455d8632))) (q (q (w 0x157e08686ce8723 0x229a294c2910a51 0x11dc0a045618346 0x24611c80908ac7) (w 0x137c41e84d10809 0x15ee18d82c08acb 0x20f411a85011105 0x15f60d1871c846b)) (q (w 0x1d322c2c0710be5 0x1ab42bf458d89a2 0xa3c158457f837a 0x166e23b82568b27) (w 0x12b22d1c8e70d02 0x123425245a5891a 0x170e1f688e68b83 0x122c473859b094d))))) (q (q (q (q (w 0x3e4211459b907e 0x166c2ef40f98516 0x422485db0cc2 0x156c46685908bc3) (w 0xb022adc3270682 0x1404407828505fe 0x137c38242ff883a 0x200c26882fe8beb)) (q (w 0xbfe23784df0e9a 0x2392301c9010c75 0x126421f460b8932 0x186e17789ac8933) (w 0x422482ff0bb1 0x19762f080010896 0x17643b281910d31 0x198410e85cd0bbe))) (q (q (w 0x112c22784490cba 0x1b920c8c5e10002 0x1a3c3a6837909a2 0x77a2f0c4df08de) (w 0x166a0efc1b30236 0x95c305465d88b6 0xbfa305c7650456 0xc744be42ff88be)) (q (w 0x19ce17f862e8ccb 0x235a33ac48f0529 0x200c407467786f2 0x1a6624682c08d0f) (w 0x13ac0a086f90931 0x1ab614286de8933 0x17422d2c3130b49 0xeec42141918322)))) (q (q (q (w 0x147a366c7530d8f 0x2741bb46df873e 0x219204ec4c50982 0x5bc25346e5891a) (w 0x1c4622687c28e0b 0x1c12398c4950949 0x54420f470582f2 0xe7c291473d804e)) (q (w 0x40429447898a02 0x1e4e22a884a8a53 0x10323dcc54b03e9 0xecc28d440d8a06) (w 0x134401343b388f6 0x1034290447b8a36 0x10361d582330a3e 0x24123e1c0df036d))) (q (q (w 0x117c28647d187c6 0x101626f84048a1b 0x1b9207cc4e701f1 0x137c1d946e588b6) (w 0x1f86227892c8767 0x1032221c4ef0885 0x13a4481440d89be 0x212e33288729087)) (q (w 0x1a52431c10b11fd 0xd3234ac4e30462 0x138c1d881c709b6 0x264a432c2310106) (w 0x8c411048718056 0x86e116821a8443 0xde41c386a10b95 0x1484281856290e7)))))) (q (q (q (q (q (w 0x125425645638a3e 0x161c29148998626 0x12922c3c37904f2 0x33c2e5405380a6) (w 0x5c41b9853a914f 0x117c02e84a7076a 0x124c457883d08de 0x17627f874d0da2)) (q (w 0x14c21dac5850c19 0x112c2fe45858486 0xd022fdc7eb0bf6 0x112419386af0b0e) (w 0x113c31845878002 0x113c31f45fd8bf2 0xdec47848cb8c02 0xd64017855b0706))) (q (q (w 0x13fc366437b864e 0x14c21c1c0010bf6 0xf1436e80610a52 0xe0c33086028a53) (w 0xed435743838002 0x1b9435682c10f12 0x9c0ab841d04f2 0x1e4c20380010892)) (q (w 0xb021dac4df08de 0x101c26f86e50d5a 0x140437282c08ab7 0xde419f46ad8992) (w 0x148e23784df0a46 0x45409782ab0951 0x5042478393087a 0x6fc29184c90a06)))) (q (q (q (w 0x107413c81dd01ee 0x112419384070f26 0x137c000819104ba 0x161207bc38308de) (w 0x124c25241158856 0x1743a6831d0da2 0x161a02ec46f09fe 0x14c427885230c36)) (q (w 0x90c341808d0462 0x20d423784df0bde 0xf141ac86dd005e 0x45608a83270322) (w 0x419383c50dba 0x14c2f041bf8322 0x6fc2fe831d0cca 0x3dc0ee805d1196))) (q (q (w 0xc9c19d838308de 0x40c8825d0892 0xeec1b788c880a7 0x6fe121852881ef) (w 0x112439e87750769 0x101c23784df0002 0x132429141dd8706 0xc9c01381dd02ae)) (q (w 0x101c20e82790f26 0x11241c1846f09be 0x13241c941dd8002 0x1b441bc8705107a) (w 0x107413c85e1067e 0x77423784df080e 0xe0c0008449064e 0xbc162884483bb))))) (q (q (q (q (w 0xd641ab83eb00ae 0x5c13c81870776 0x20ec1bc8341067e 0xc9c0ee85fd1196) (w 0x61e1c1840b0002 0x148c26485010ab5 0x107413c879302ae 0xe0c23784df080e)) (q (w 0x77619380010892 0xc9c0008449037d 0x4242ad41bf8322 0x2942f582310f12) (w 0xcfc02981bf0486 0x107413c86af00ca 0x101c0ee8027030e 0x6441c1846f09be))) (q (q (w 0x14e19380010892 0xbbc215837b0c11 0xf1436e85850002 0x402985fd014b) (w 0x4541938191030e 0x14c2fe83c50dba 0x6440008327030e 0xe9c2d040538706)) (q (w 0xc7441d84a5072e 0x45623784491196 0x129428d83970d31 0x1074142831d0d5a) (w 0x42248115080e 0x14c1c1846f09be 0x1e4c0ab8026822b 0x5f444d4027880e)))) (q (q (q (w 0x4542f081f30cca 0x1124193838300a6 0xdea029c0010322 0x243c424835705ce) (w 0x18d419383550c1a 0x73c17d8498822b 0x122c07b875282af 0x644193811509fe)) (q (w 0x3de21480010892 0x15c00b82e51231 0xdcc1a0833f07ce 0xbc40288d106f2) (w 0xeec1ac83570522 0x130c08a88e70ea6 0xd5407b84cb09a2 0x10a40298191064e))) (q (q (w 0x130c11488d081ef 0xd5c14888c9100a 0x1d4c27587e50776 0x177c27f88e70916) (w 0x4224832701ee 0x112c304411580a6 0x1a1431841878c0e 0x4542d38186837f)) (q (w 0x45633081910002 0x65a07bc66101ed 0x17020c3c46f0756 0xe5c1d382c1063a) (w 0x112407b8187046a 0x14c0c8825d0002 0x64207bc11508de 0x1bbc25741878b4e))))))) (q (q (q (q (q (q (w 0x178c067826702fa 0x1a04110837903e6 0x61c30689970c0a 0x422481910a16) (w 0x45423784df0816 0xc9c052418780a6 0x37410a40a58322 0xd0c0f98279037a)) (q (w 0x137c02983270b0e 0x10ac1ab419788de 0x9241eb8531039f 0x419380a50c62) (w 0x2960c380f70322 0x64c206857d0be5 0x45405281910cca 0x1e9c41d40f780a6))) (q (q (w 0x3dc41d83ab042e 0x2960528115064e 0x90c0d180a303fd 0x65c03585e103e6) (w 0x11240c88327014a 0x102c029811b0002 0xef2052c5cf022a 0x2940c885d710e6)) (q (w 0x176a07bc5df09fe 0x3da08ac5d90896 0x1e5c0a040f78cc2 0x19d20c3c4e30da2) (w 0x8bc0cbc1870326 0x14c193834106f2 0x17120eec0f7014a 0x177c27f875300ea)))) (q (q (q (w 0x16940be897280eb 0xe9c1d582c10b96 0xc7435b8197072e 0x11240ee80750486) (w 0x3dc05280530002 0x1d600081150322 0x13443a683d50581 0x15942028397074e)) (q (w 0x29407b807501ea 0x130c28f405380a6 0x3942bf407589a2 0xe6c1d682c0814b) (w 0x1c2c011834a81ef 0x115c29e4191851a 0x5c40a04197880e 0x7ec106857282e3))) (q (q (w 0x11d445087a083bb 0x85630585a283ff 0x1da110c7450581 0x177a11ac5410aaa) (w 0x1b82146c5cf0d3e 0x173a129c2530206 0x992146c28d0b86 0x24c38442c58182)) (q (w 0x2543d242e587ae 0x16ac0328782812b 0x6f2177c4e1014a 0x152a17dc5ab0e4e) (w 0x7760ee806700da 0x21b21b7c1a31295 0x11bc143845f117e 0x1b4075437b89c2))))) (q (q (q (q (w 0x6f40d387b68707 0xe6c1988348834f 0x41c46143b589c2 0x124444f821e87ab) (w 0xe6c23b82c104ae 0x196c27086690d02 0x22e4160421f833a 0x1941a6839b0a32)) (q (w 0x124c20a84cd0e5a 0x7cc115876504ae 0x196c270819d043e 0x87c1ea85cc843f) (w 0x87e2ed83c70126 0x10160d1810703a9 0x170c10fc21f0ba1 0x11bc22a8026881b))) (q (q (w 0xf5604983d4804f 0x1d22215c4b706ad 0x1a247c325096e 0x95c20a45038a16) (w 0x3a436744158456 0xd4413c85a88a47 0x146a294c4d308ce 0x252c26984b911be)) (q (w 0x3941d184e105de 0x214c294851e85df 0x29403282ef03e6 0xd22052c3a309c2) (w 0x117c23d42ef89a6 0x12aa23dc22b08de 0xeb416084950626 0x1d94407847b0736)))) (q (q (q (w 0x19cc23784e1043a 0x19446b447b8816 0xd4224ac4e106a2 0xf3a212c425129a) (w 0x87610e8765101e 0x1dfa1e7c3db0ea5 0x24c46745298746 0x89c3394531846e)) (q (w 0xf6c33745418816 0x14a632d85290582 0x158a2adc3a30bbe 0x196c4ca45638eca) (w 0xa5424985de8acb 0xe8c11781870326 0x8be02f8086830f 0x17ca2bfc10711ed))) (q (q (w 0xd640ee848f0762 0x244432c809304a2 0x140a247c06509c2 0x18042c3c65d043e) (w 0x123a2d0c9110bee 0x23cc0728451081a 0x68c4a58095078e 0x140a04ac5a10a06)) (q (w 0x244404a448f8366 0x18542c3863a812b 0x24c35c45879222 0x161a2d0c3c504aa) (w 0x175c32b85d7012a 0x161e22d85a4812b 0xb022d1c0c10bd5 0xa1c21245a58506)))))) (q (q (q (q (q (w 0x1344269822b044e 0x1384212c83d0d1e 0x109433545a988de 0x102c27080530a16) (w 0xde4392442588de 0x9c10f45c1884a 0x9e23784e10d02 0xec401380c30be5)) (q (w 0x123c28185c1084a 0x87e2d485d0804f 0x14ac24086870955 0xb02212c74d09e2) (w 0xe6c2378425043a 0xfac18485d1075a 0x9c1e2821f06f2 0xa1c24a4027812a))) (q (q (w 0xd4210ec83d09a6 0xa1c27087150382 0x134c41d846f0c1a 0x1ca20e0c68f107a) (w 0x70441e821f89e2 0xde41de41c1843a 0x9e04a80270382 0x9c04a854108f5)) (q (w 0x87649786308383 0x1a041d881e50bd5 0x25423784e11076 0x79601381c10c26) (w 0x18d40e087290c25 0x20f4278802703ca 0x30446e4351812a 0xd441d885eb0c26)))) (q (q (q (w 0x9c0f286350382 0x30410f874c8183 0x70430981e50c6a 0x171a013c095004e) (w 0x147a04ac5cb019a 0xc12060c4e105de 0x69c2d540cd820e 0x23c20d3c0e51296)) (q (w 0xbe1ab8359005e 0x1a0e0c2390ad5 0x195c293850b081a 0x7942d085de83cb) (w 0x87e2c7856883cb 0xac623182870561 0x17342ec80a50b9d 0x18bc2bf8604814b))) (q (q (w 0x9a177c6310bf2 0x2941774351814a 0x1a052c5fb03ca 0xd440d9850b1222) (w 0x1dc42ad40078bf6 0x2fc0f084d503e6 0x29412e83a30d16 0x2142003c027000e)) (q (w 0x9c1d1851b09a6 0x1e270800708de 0x9e1d184e103fd 0xde15a80370559) (w 0x177a052c1e50bad 0x22642b281e59222 0x158c0ce84650cde 0xe8c00384e10ba2))))) (q (q (q (q (w 0xb940c341ff814a 0x29400385a70b9e 0xc64160400783fe 0xa3400341878626) (w 0x7fe2ad80a4800f 0x14c28589110ce1 0x1e05283a3000e 0x1e00382e503fd)) (q (w 0x4e2052c0570469 0x50401a842702e6 0x6bc0d6800f0df2 0xf7c1b04035899e) (w 0x5ce1c285128273 0xd820d6c48d0ed1 0x1b141a041ff898a 0xb960818952846b))) (q (q (w 0x10aa177c4671065 0x6f21a8c82f05d2 0x1b8c21e43578406 0xe5c3374359887e) (w 0x10361158840875b 0x1df2212c29b06c1 0xf74212442787ba 0x10ae26b8360884b)) (q (w 0x199a231c4ed0d95 0xf641d6447b897e 0x7fe25f81fe875b 0xa3a09cc4ed0271) (w 0x245c15782b308be 0xb0421383dd0746 0xeb440b800f1106 0x173c47985d8851f)))) (q (q (q (w 0x174c06a82170b9a 0x89c13680ff026a 0xb6c142822b04d6 0x222c019803d055e) (w 0x3fe1518745062e 0x146a09ac4c909f1 0x11d409a847b0d3a 0x3c1d382a301fe)) (q (w 0x2404b40ff851e 0xa9c46440ff81fe 0x7e448d422b892e 0x104463426b8412) (w 0x83c3e1428f9342 0x12360c1857688f7 0x123e26784db06c1 0x184224ac2411175))) (q (q (w 0xbbc21044978002 0x6f40dc80dd096a 0x1c30f41b9840a 0x7a42b542ef80a6) (w 0x7a614b87870b16 0x38438881490249 0x7540d4856a89ab 0x7a424487bf0b72)) (q (w 0x16c49e41e98002 0x1f840eb81d10056 0x7a4083886312ca 0x16e035896e8057) (w 0x1ac27cc32b0681 0xfac05c83f28a07 0x14ae1d087428173 0xa5a2a0c7010681)))))))) (q (q (q (q (q (q (q (w 0x209421a42978fde 0xe943ef4435886e 0x15960d188a28ab7 0xfa2b4c4e90691) (w 0xf6401f457787ba 0x141c0ab88c88aff 0x122c22e84d10a0a 0x1c5c4a541578ea6)) (q (w 0x6b615381ac8b17 0x1686436828710dd 0x22a20c3c1870569 0xe7416045a98346) (w 0xa9c39a45ab875e 0x13a440e45b989de 0x170e11b83528b83 0xb922e0c3330b81))) (q (q (w 0xba418745c583fa 0x19da2f0c3f307de 0xd0e1a1834104f2 0x1ad22f1c3d91179) (w 0xe741a645f78542 0xccc03e834c8bf3 0x31443c407d89d2 0xe143c683f28bf7)) (q (w 0x180623c855c8bfb 0xaf615e82bf076d 0x21a0bdc17b0281 0x34413b42bf8012) (w 0x12b40ae817a81a3 0x20820bdc1ed095e 0xf5c0ce82950902 0xa560d482e484ef)))) (q (q (q (w 0x10f421f8041025d 0x4be18c874e8083 0x6560ca87650d0d 0x15c20d6c4ef0359) (w 0xb940ea460588e2 0x190a195c4bb0656 0x194429246078ef6 0x18263df882c8a4b)) (q (w 0x221a2c2c3cb0b09 0x205a305c32108ca 0x68417b461b9162 0x12441f284628343) (w 0x6b622a81ac85ef 0xac231dc4ed0ff9 0x106a158c047053e 0x3415f465d8296))) (q (q (w 0xd240128376857f 0x199e1ef866e804b 0x121e27f84870a71 0xb9c1a8466b89c2) (w 0x7b40a9817086a3 0x130c25f87f482a7 0xdd619c837482e3 0x211a19cc3390a11)) (q (w 0xcd426e450989ce 0x19c602985d489bb 0x8417146738ba6 0xd241ce82be8043) (w 0x3b2171c331069e 0xb02076c32906fe 0x1a42194c3950742 0x98c28b81650592))))) (q (q (q (q (w 0x59642b87ad04ce 0x87e14c821f021d 0x19b214cc4b50d7d 0x1af4288838105a2) (w 0x13cc289836d09e6 0xe063b581cd05e6 0x126626885070931 0x43e0e9810f03a9)) (q (w 0x82413081490a21 0xec0bb81168293 0x1a5a01dc441060e 0xeac23e417789d2) (w 0x15fe19a857e8a0f 0x5ea097c45f025d 0xf94292415382a6 0xc6018821e82f7))) (q (q (w 0x135202ec45f00b9 0x123448f421f889a 0x123618e87ca889b 0x22d226ac0530bb9) (w 0xcf4094815908ce 0x102094c20504f2 0x177c24587cb09d6 0x9e444881c88083)) (q (w 0x72c0f989448a4b 0x1042ee86af00ca 0x9e401a84670a4a 0x61428480f90f26) (w 0x112402984e701ea 0xd6203831d0002 0x17742e784f310f9 0x1664020c32700a6)))) (q (q (q (w 0x102c08d84530b5e 0x61600080350852 0x177c0ab88671329 0x1124203850d030a) (w 0x1042ef41578002 0x1f2c09688c68083 0xc7422481570082 0x46c22985af0b32)) (q (w 0xd4214840b0002 0x11c4010850c806b 0xcfc05e83408043 0x2f61eb802e8083) (w 0x1fea096c2850c09 0xdfc4bd893f1052 0xea0abc3270572 0x1a64160829d0d8e))) (q (q (w 0xd418e80010892 0x10fc0b783588077 0x1d9c2f941858952 0x61424586410c1a) (w 0x12fc27380210752 0xec1428471025a 0x4224832700a6 0x198401a8407063a)) (q (w 0xd628283ce8043 0x8633080210bbe 0x173a01dc39910fd 0x11cc3b38141038a) (w 0x173427e819d095e 0xec2ed85cb089e 0xee1ed831d0892 0x24c387842d1189)))))) (q (q (q (q (q (w 0xec2e885db0002 0x4193802103ca 0x23b201dc0530bba 0x12142b6873b04d6) (w 0x20820e2c595047a 0x16a42e841cf839e 0x3d406e819d0b9e 0x9d416041e58a1a)) (q (w 0x1124097823d8bbe 0x992135c03b0002 0x14ec15cc237018a 0x17442e3849107c2) (w 0x67c0f285df0582 0xec135817d033a 0x71201dc5cd09aa 0x174436982430292))) (q (q (w 0x25d42ed85cd04ee 0xec2798157048e 0x1354010840b064e 0x52622785da8077) (w 0x8601080010076 0x24fc0ab84110ff5 0x45201dc00106fe 0x24d20abc0010042)) (q (w 0x12642e880c50d46 0x5540be883f0b8e 0xc7424587cb0c16 0xec21480bc838b) (w 0x25d401085d91056 0x17740ab81c50bbe 0x4224832700a6 0x25d412380bc838b)))) (q (q (q (w 0x10a4193803b09e6 0x11442ff40bd82ae 0x20e41fb41e58c72 0x129400f82df0522) (w 0x2f4301848b0dd6 0x14c19d81c503ca 0xc740008449064e 0x1f2a010c1570042)) (q (w 0x5bc21f40bd907e 0x55e27584d10dda 0x1b5a0b7c315060d 0x7161078945029a) (w 0x6b439b82850581 0xdb428941e58bee 0x84308426b89ea 0x1eec09242778c1e))) (q (q (w 0x5b417587ec86b3 0x73441083eb0e76 0x115c145842286db 0xf3e03d88928517) (w 0x10f407a82ab0309 0x15c43c9840709de 0x21e20c2c4e708aa 0x10b417640cb8196)) (q (w 0x14c00386208557 0xba441042ed8c56 0x31413143d785d6 0x206a1fbc20507c3) (w 0x218216cc2ad05b2 0x41c326443d874a 0xfec40b4457889e 0xcc41ca8850890b))))) (q (q (q (q (w 0x231421680308933 0x404689070daa 0x1b5c0ee868c8063 0x77612a8654811b) (w 0x11fa216c44b0f99 0x1a420afc15f05c2 0x7429e42e18792 0x252200ec4d710de)) (q (w 0x11b449f44a9870a 0x143a27ec5b70576 0x11b40b1816712ba 0x1a44122875b04ca) (w 0x16542da823b10ae 0x5960b283f282cf 0xe241f582c90a1d 0x7544098438848b))) (q (q (w 0xc9625d8325096e 0x4aa21cc23f0a89 0x1f2a25bc0130032 0x1f5a292c19d08ba) (w 0x13bc150845b0856 0x189c4b385e88a7b 0xfc40a3895e8adb 0x1ed41df87a9058e)) (q (w 0x32413287710b0a 0x40c1ac41478492 0x6560ca8664858f 0x18aa1acc6ff0b9d) (w 0x116c05e457191ce 0xc7418140bd863a 0x16160d188888607 0x1bda113c2270b9d)))) (q (q (q (w 0xa6429642cb8596 0xb0214cc243020e 0x14222bbc57f0aee 0x188a22ac40708aa) (w 0x47436b4509870e 0x6ae0d58294823b 0xd1214ac3850681 0x91412643419306)) (q (w 0x71627981c5039a 0x14141f1809b0cf5 0x93616688268137 0x234c0ac85170826) (w 0x1c642598073067e 0x5660d1838502e6 0xd1400c8413104d 0x157a2cac68d0dfa))) (q (q (w 0x68c1a981d502d2 0x13b41f188bc82d3 0x16661d086888abf 0x11fa14fc29f0559) (w 0xf7418342df85be 0x8442e543078536 0x16d610889448b5f 0x17520cdc19b0c01)) (q (w 0x17ce2e985b78042 0x1002301c29d0d69 0x179a302c3ff06e6 0x1daa305c5e90042) (w 0x84310460d8902 0x2c407646218c56 0x13ec1f7824506da 0x53c27983cb039a))))))) (q (q (q (q (q (q (w 0x11b2058c385126e 0x3b6164830f11fa 0x9161c2838b0bcd 0x189a164c01b001d) (w 0xce416042ef85de 0x179c02985e8861f 0xbee07282fa8673 0xbee17d83790b15)) (q (w 0xdb630284190801 0x1772200c37900e9 0x11fa20cc05311d6 0x814396415d82ba) (w 0x13ee102849488db 0x1ba404481010885 0x6ac0eb44438ac2 0x83c2e241ab83a6))) (q (q (w 0x15861e5885c841f 0x83e0358073041d 0x20ca2e2c3310bf1 0x82c2f445e78db6) (w 0x14c30845f98c22 0x6c418746058c1e 0xc3e12088c08363 0x10e2288c2110a21)) (q (w 0x8942e744398472 0x188e1f182c0844b 0x165a2e1c5c30a71 0x23542a384a108d2) (w 0x12cc27a806700da 0x234c289872d0a2e 0x1c8a250c1a30422 0x844250851305ce)))) (q (q (q (w 0x13d64b4855e85cf 0x165e05c80b706a5 0x91c28784110081 0xaac0ea4041864e) (w 0x231400b8041096a 0x425484190062 0x2c435e4031870a 0x116c4524041870a)) (q (w 0x91e33e85ce8163 0x12320a3c3cb028d 0x156c2e742ab88b6 0x20e04185ce8823) (w 0xbdc160831b0d61 0x14da246c3ad07be 0x1c622adc493112a 0x6bc2e74641840a))) (q (q (w 0x3c607885ce835f 0x173a0e4c1c90b9d 0x88c2e741c7838e 0x72e0e585ce8447) (w 0x21a0e1c1c30b9d 0x1fc2e740878366 0x1e603c85ce80ff 0x173a042c0850b9d)) (q (w 0x13a42e744e389c6 0x139e27385ce89d3 0x173a0edc1db0b9d 0x4cc2e740f381e6) (w 0x3d607a85ce8267 0x173a07dc1b301f5 0x1a842e742318462 0x195638385ce8c9b))))) (q (q (q (q (w 0x173a330c6d10b9d 0x20542e746638cc6 0x127e24f85ce8ccb 0x173a10cc2190b9d) (w 0x1a6c2e7466d9022 0x19de45785ce8ceb 0x173a33ec1b310dd 0x210c2e746819032)) (q (w 0x1a1645685ce8d07 0x173a343c8fb0b9d 0x6cc10b40998132 0x2a605485ce842f) (w 0x173a084c1090b9d 0x1a542e7468990ca 0x3e607c85ce8d1f 0xa3202ec05d0b9d))) (q (q (w 0x6cc117428d8366 0x1f603e85ce845f 0x173a2b4c5690b9d 0x5dc2e745c18b82) (w 0xb8e0d982e282ef 0x181a15fc1b3057d 0x6142e746078366 0x760d9801c830b)) (q (w 0x173a0d9c1b30b41 0x1e742e7445588aa 0x9f435980ea8b43 0xa2e203828a8b9f) (w 0x152c12582510ae5 0x1cc2ab81bc8d2b 0x12bc1698420837b 0xe2c25042d388e2)))) (q (q (q (w 0xf0c17383ea8943 0x1e7a173c38b0942 0x207c42644a1865e 0x177234bc2a30aaf) (w 0x3a34cc5df098e 0x222c34c469b80f6 0x17c04b46678cce 0x199c1dd87210d33)) (q (w 0x166433f84bf0d2e 0xc5e19783170506 0x8bc1b480250581 0xcbc25f84c910b6) (w 0x9543b54025862e 0x178c40b83668ccf 0xb021b3c577012e 0xa8e15183690eae))) (q (q (w 0xa8e151835f0cdd 0xd9c25f885b001e 0x22f21afc317065e 0xda416083d9004a) (w 0xc5c006807d00be 0xc5c151402586be 0x9403d8861001e 0xcbc012807b06ce)) (q (w 0x18c1bb4025862e 0xd7c16083d9117a 0xd3425f84c1084a 0x961978317004a) (w 0x24c2031c5650bbd 0x15203dc1a909e6 0x3641ff4055833a 0x12c099815d00aa)))))) (q (q (q (q (q (w 0x7fc031848f0ee6 0x128418883dd0112 0x17c36083a5102e 0xe841ca82c106d2) (w 0x177a031c0250746 0x18c2e681071266 0xb041b484a10112 0x176c01283a1072a)) (q (w 0xe841ca82c10b72 0xb22031c32f004a 0x1f61a382af122e 0x1832099c6670c71) (w 0x3c01c830704aa 0x18fc03e834f0512 0x18c01283a30c7a 0x16e41b484a1063a))) (q (q (w 0xcbc14d83dd03fe 0x199c22285fe80fb 0xcc3b985df0266 0x18c01283a3012e) (w 0xa6c1b488b30942 0xe404b407d80fa 0x18c03e848102de 0xb0414d83dd06d2)) (q (w 0x9601283950742 0x18e1cb83a7102d 0x1f60e884b90f31 0x16e41b4833701fd) (w 0xa4443d865081ff 0x4ce1ef87590eba 0x13b428283e30a69 0x5be11382fe82bb)))) (q (q (q (w 0x133c26d81af06cd 0xa4421986f483ff 0x1bf43c885948537 0x1f6083807c8547) (w 0x1f411b82f50875 0x41404781d4855f 0x11c422f841c8593 0x117c0c342f5850a)) (q (w 0x1b5c21c82ce830f 0x1c0a167c0731176 0xe1432082050252 0x5ac0b686e08253) (w 0xc46455862882db 0x1c6218bc2d5076d 0xfca19bc2110716 0xc8404ac5d7012a))) (q (q (w 0xa1c1568309063a 0x21b21a7c37908be 0x3741db83310fd2 0xaf41548197025a) (w 0xd3c2728355000e 0x19419b40dd87d2 0x222c1da82c0832f 0x177415ec8b3050e)) (q (w 0x175436085cb032e 0xe8c17740dd81ba 0xcde06e85d6832f 0x35c436801b0099) (w 0x20dc18183ff003a 0x16fc18e845f050e 0x6c00e886c809b 0x174200dc2870092))))) (q (q (q (q (w 0x194301804d0372 0x3c44b82c10bba 0x16fc24c83a10036 0x117c1438197066e) (w 0x144200ec0dd069e 0x18d420e84f308ce 0x1394390865f0996 0x136012832f050e)) (q (w 0x4bc0a8813101f5 0x1341b983b70a1a 0x1b0422f801b045e 0x942f582bd0c66) (w 0x13206bc0dd003a 0x18d2026c6c100be 0x119c24e815d0b6a 0x13400780230842))) (q (q (w 0x35c15a831706e6 0x9415e86330bd6 0xa1c06e801d0d82 0x16fc1db401d88be) (w 0x6cc26b804705ea 0xafc171886d06f6 0xa1c272801d0012 0x644043401d88be)) (q (w 0xd241a584d70666 0x117c14384e5003a 0x11c44682c0803b 0xcc433e800f05ea) (w 0xd2404083cf09ae 0x7422f828709ca 0x3c18982b08047 0xa1c19982c10cfa)))) (q (q (q (w 0xc4c14f404d88be 0x1a6c43640818582 0xebc1ce8081009a 0xa1c22f801d0046) (w 0x13400d8186809b 0xa1c00e8023073a 0x3e4007401b88be 0x21b42e284d70102)) (q (w 0x117c27280830d76 0x76143801b0b82 0xa1c00d85c1001d 0x20418c80368047) (w 0x3e426b8662809b 0xa1c02680228103 0x8e22f801b0102 0x126400e83090129))) (q (q (w 0x3c01b832106f2 0x15a42e0845f0102 0x8c19882870036 0x7639886608037) (w 0x25e2011c3cb0f51 0xd0a026c69106b6 0x206038871d0976 0xd4a043c0c902cd)) (q (w 0xb3a016c6e1005a 0x81432081a311a6 0xf041e48086812b 0x1aa42ad8232810f) (w 0x10d206bc31908ea 0x12440bd40dd8912 0xea41cc82c1102e 0x3ee03985ce81f3)))))))))) (q (q (q (q (q (w 0xc2098c14f0cb9 0x106448986470786 0xe9c353403189aa 0x174c00385d482a3) (w 0x177c24681678ce2 0xeb43a3822082f7 0x67430d801e830f 0xeb4012846500aa)) (q (w 0x1a9a02ac195063a 0x18e1d6881700c6 0x132426983f506c1 0x72a0c8c51d0a42) (w 0x25c005805f01fa 0x126c1b483070072 0x11d400f82c103fe 0x138c031819108ee))) (q (q (w 0x1542e68927044e 0xeb4012831d032a 0x5ec0b3818704aa 0x215413682da8017) (w 0xb0422d85f708ea 0x61c00585db01fe 0x174a005c167075a 0x8fc0e0401f842e)) (q (w 0x15c08783530ace 0x1962002c1a3000a 0xf4c17840398496 0x45202ac3d70906) (w 0x1bf202bc4290036 0x14242f8405f870a 0xe8c2944063848a 0x2c46e8610812f)))) (q (q (q (w 0x10b437282ec81ff 0x132428082790582 0x1d428f80c108ce 0x9c05f80ff10a6) (w 0x13841d186290d16 0x9e00d80970c5a 0x1d625584810a59 0x71a04bc13d0b99)) (q (w 0x1732060c4c309b2 0x3d42e640ff833a 0x43e1c3856081eb 0x48a09ec38b0ac1) (w 0x12a426a4167802a 0x4ee09d85cc82f7 0xf9411584d10ea5 0x117416b81878582))) (q (q (w 0x57441f87770a4a 0x1d2c22341918916 0x194412c84d106d6 0xf9415387d50ea6) (w 0xb020cac4eb0916 0x6440ae81951002 0x14c431341918916 0x14143a981910776)) (q (w 0x200441f85870582 0x65e04988c2832b 0xeec18087510202 0x189c24581950faa) (w 0x14143ea83e70322 0x122c27581950a6e 0xa8421541958322 0x1cba0cec4eb0fb2))))) (q (q (q (w 0x179a0d9c5370426 0xbcc3f641b981ca 0x12d4386898b0383 0xb400a80a4838f) (w 0x3242eb40a586a6 0x88645385a28427 0x91623482cb0859 0x9b61ec83dd0581)) (q (w 0xa1e11885070d52 0x173203ac46700e9 0x13a42d0429f88ca 0x96612c82f8854f) (w 0x172158c7f309a9 0x94425405d8036 0xee01d84d4856b 0x3aa15ec09f0c0d))) (q (w 0x146400e407380e6 0x1561498054803b 0x1732075c1990b99 0x11842e640f181e2) (w 0xa4e22c85cc8333 0x15fc45d0b99 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6980034645),(1,19345063877848428137775132),(2,30830006715617598387691539),(3,16980287575),(5,16980385985),(13,1876181),(14,76473118375285377283366964),(15,116558701961237),(16,15100207189),(17,8523620411),(18,15101255893),(19,1139534415145902166),(21,94294533954879155141702430063041102843575993264029700),(22,4161183751),(23,30831076793430702073430092),(24,240187571662421405870636367876),(26,140203236532443),(27,127557309071495),(28,5838954549),(29,6107619413),(31,1108007568553951367),(32,69827377766485),(38,309510702373046261654355296300),(41,16979255381),(42,572025879065714767),(43,14295048295),(44,140204578554060),(45,1787975784867209222),(46,140204712960052),(47,563009333559468052),(48,69825297104934),(49,1135023664799686749),(57,454910295165779973),(58,7674638238024767217726),(60,86321663205428),(61,38388006922695450907009068),(62,468430990793490473),(63,86321663090740),(64,9335083872345307652125),(65,117108525670452),(66,117107988668468),(67,309516445693121229664322945089),(70,238716071434231814),(72,222105711403052),(74,309515236545918162653126500392),(75,8560118009300698333224),(76,9408979010356273111092),(77,77077138554231571340304516),(78,9039904516195933970589),(80,1148557008704159797),(81,47834259169287),(82,3099332256699643035669),(83,1842020082055028757),(84,81922609283100),(85,68726725247027),(87,68010194790013415992754316),(88,130857387614374),(92,53332488618047),(94,140203236532417),(96,1022420481855356980),(101,292768063391244305),(102,495453140527947798),(104,869298094524833937),(107,9408979025753059991709),(110,7424169089927126147656722250580014),(113,46732801286149),(117,11879686184),(118,4021840612566875078672),(119,9408974452874400833575),(120,95118829191208),(121,92919806599220),(122,125905154768936),(123,139103053717710),(124,1148541614870421661),(125,55531041890309),(127,12953460776),(132,1112492474402766900),(135,69825498619933),(138,15436906601),(142,292768064666509353),(148,70126146709437536547643445),(150,134155922612429),(151,15369609392),(152,468429891147636781),(153,77077323003622169422651490),(154,138003139313814),(156,1148541614467727558),(157,869295894293446696),(158,69827377766429),(159,37479061866046405432672284),(163,8523620417),(164,15435898921),(168,139103322087612),(169,127557309030589),(170,130857454665901),(171,77078282337941882249027756),(172,563003285440004149),(174,140203706245335),(175,138554371768461),(178,309514329667076999896604573728),(179,1771072099552969424901),(180,31131979916104222539661316),(182,7449518127),(183,139103590424628),(184,140204176105638),(185,563017030140862524),(187,959370087072161844),(189,53332153114692),(192,563009332753956893),(194,8781713155606768705588),(195,9408884439713645781196),(196,9664208929),(199,2361444477154332344336),(200,140203236450497),(202,1148544913606451296),(203,6308945958),(204,15638241320),(205,127557107720365),(206,140203236507863),(208,869299194304897169),(211,257522056647699677509469937670),(213,279247368904425476),(214,127008962699471),(215,12013690932),(216,74357940935334443680751763),(217,631424986976139923055492735008),(220,37782916828106973918961705),(221,454892702778335252),(222,46733271146501),(223,1035953273654026336),(224,4095636603756207259692),(225,846777896022474804),(226,38388006895683750626705461),(227,314467599985242747516731375660),(228,9002839868169239298100),(229,9002857882567748780084),(230,69827377741886),(231,38388006931717495716503634),(237,106115288604724),(238,8523595798),(239,12415574057),(242,127008962781399),(243,140201021456486),(244,11510563226913959367881119424032257530272235700228),(248,1148553159809392795),(250,1819489987679658030),(255,1013428127350022196),(256,454899300049502253),(263,37782068084198409412861973),(265,15032918049),(266,1148557009576845505),(267,85767611654165),(268,1148524020200898612),(269,77077581316609641717039261),(270,8486511185232728072233),(271,463926289976598566),(272,123155771826209),(273,106115557072948),(274,106115556941876),(275,139101174472756),(276,139103322218702),(277,9408884439714182652111),(279,702644564997996597),(280,139100905775156),(281,139100905914525),(282,414377898989232148),(285,68723839295520),(286,1044954974009032830),(290,563017030543646797),(291,101709120962600),(294,490947339595644932),(297,69822545518633),(299,140200686117036),(300,1148524020469530799),(309,68725852823612),(310,123710025162956),(312,123709353894045),(314,140203303493808),(315,1013427578131185728),(319,106111328813108),(323,9335065929421228744756),(325,1099005318040682629),(326,139103723774005),(327,140203236565127),(329,128108608659496),(330,563003285440184340),(331,3320801285721727492102),(332,572017632728326185),(333,8191322703676733710398),(335,1908776),(337,4612100396325907300372),(339,990909030104014900),(341,140203236532400),(343,9408839333890665005097),(344,436900846740611104),(346,9335097460120071225520),(347,8032641370782863038724689525047302),(348,105007722922001),(349,224306412503116),(350,68723839246365),(351,15638257704),(354,35738289045533),(355,468401852191678500),(356,3355779079),(359,2028481146424860419953625416400917),(361,1044961021390094500),(364,8560316192426536075462),(367,1135037413527888044),(368,29319956412394514099322924),(370,2140020493476518051844),(371,4612122915423555747869),(374,139103657705574),(375,139103255052384),(378,134155788370125),(379,140204712845519),(381,64379912048927321551708201),(382,1004416529646256264),(383,139103590424764),(386,495453140527923222),(391,68723839246368),(392,9408979005957957517398),(395,9298167940976811319452),(402,74357129228999522687541286),(404,123709890928846),(405,25692736087560076143017988),(412,1139528367697264668),(416,110016271425549869557055508),(421,120960574849172),(424,468430991934496847),(425,4161183766),(427,292763115253374996),(428,106115557081140),(433,122060220711062),(438,1013424279193387165),(439,55529364168745),(440,3837386693624248025165),(442,74357940935342691024519315),(448,4686036000755103023164),(449,454892702778236933),(455,29140413980717),(456,85770296336469),(457,9076843046387410395302),(470,139103322202327),(473,1139548160047816861),(478,53332488675393),(479,69825498669118),(486,563017030409134125),(490,56631157776425),(496,35738289143825),(502,12818505781),(507,562985691710398481),(508,1148557009711014109),(509,1013431975707672733),(512,139103456165981),(514,56628405936150),(518,139102986444973),(519,4021840609816753848364),(520,1013428127953821748),(522,1148557009710751933),(524,53332153114644),(531,123709823836367),(536,123709890871453),(540,213859374194732),(541,495453140528185385),(542,123709353599109),(544,1071984270166769830),(545,574474001885821943895133003829),(546,60480052568105),(550,27203819665191654117556273),(554,127008962355252),(555,56629546786838),(561,1148557009174118615),(566,68723839246356),(573,562979093835259945),(574,1013431976714281105),(578,68010268689594547740868765),(579,9408979023553902657756),(586,6510092348),(587,963875880353570880),(591,9408979023550479794228),(592,140202162692303),(593,1918587497101152796676),(603,468412297619251205),(611,8523849822),(618,8322211925),(622,76473634987712128990503090),(625,16980549684),(627,16443547700),(628,16443416628),(634,1148538315931631669),(636,50583239294995),(637,68725986828341),(638,123315045737117300424278060),(641,50583239565331),(646,15369609380),(650,140204511649887),(657,250081419315593285390900969476),(661,123709353992352),(669,140203706269886),(670,130857387671767),(671,631423777755100336306609701014),(672,563000536660934676),(673,436900846605959197),(674,213858904293420),(675,218254266122244),(676,414377898519330836),(677,222652312633348),(678,224851335888900),(679,563007134804648013),(681,1841981044291584004),(683,74356870965632472479989895),(684,4612140935321771057205),(685,9408965512754483560623),(686,129757943013552),(687,140202431144086),(689,1139544860908855470),(692,990909030104334388),(693,216057927548972),(694,8265105201110352314453),(695,217707194990636),(696,9408979005958091751510),(697,222105241501740),(698,224854020571180),(701,123709689569486),(702,46733606690845),(703,1108009218089869447),(705,3252549),(706,35737684910100),(707,15503843504),(709,4612140932571314167849),(710,139103590703292),(711,3318087),(713,574473094822490829554969542788),(715,3579096242847157231649),(716,123709353992340),(717,1148557008771539137),(718,3318097),(719,127008492937429),(722,119861063303365),(723,5839003701),(724,68723839246372),(725,121510330744989),(726,1148541615004664012),(727,85770296074293),(731,15101247573),(733,18135842856281024290144260),(736,117111142899764),(737,9408965512753542766614),(738,1098998719897116820),(752,12396648917279309037584),(761,15101247700),(762,1139538264443338916),(763,127008694264004),(764,7896071240446439505981),(765,35738288988177),(766,563003285440143392),(768,127557107581101),(770,1139528367697559616),(772,468430992672440327),(773,1013427578130890780),(784,1035951623716372582),(785,1148540514956067020),(797,1148539965200146604),(801,4362567709),(802,463924093772251215),(804,563009333223923780),(805,69825297276990),(806,1139548159443443764),(807,8523849825),(808,140203706269907),(809,8254898198),(810,9002839868169843277876),(811,6510272577),(813,140204712829133),(816,139100905914420),(818,117107988676660),(820,1148557009576755388),(821,9408979023552426246357),(822,1148557006153965620),(823,15101313244),(825,16980295892),(826,1139548159443738676),(827,1148557008569606196),(828,127008023158934),(829,118210855846020),(831,1099002018432434381),(832,118211795263540),(833,990909030103826484),(834,1139536614906896436),(835,139102919041076),(836,1139527816062410804),(838,3557064724),(839,1139511871331786804),(840,3320765255823988736044),(841,3837314625581896466439),(842,283750966988161028),(844,10134659206),(850,1139527817807241364),(852,139101979771037),(853,117111746961555),(862,69827377725500),(865,127557107744904),(868,69823350833184),(873,69827377741889),(875,4026966052),(876,3689754181594427990020),(879,9335178535358992711837),(880,4161183782),(883,3837377660034230853670),(884,69823350874150),(888,9298230997419579277484),(889,138001393885276),(893,495453140528119846),(896,68725651431484),(897,563003285440069692),(902,69825297104947),(905,3557081110),(909,69825901010985),(911,4362510374),(912,1108007568553975958),(917,563017029335293981),(918,4026966036),(919,130857454641328),(921,562996688168656916),(924,563003286044188737),(925,38387490413869084560539692),(927,127558449922184),(928,8523849815),(931,123709488226464),(937,140204511650014),(938,130857253478576),(941,3837386693622905561120),(943,56631627399206),(944,1148553160883183793),(945,127008693616775),(949,69827377872958),(950,1148553159809417388),(951,1148553159808868374),(952,69823350931488),(956,9408979023552426016954),(959,140202833838287),(960,8389140509),(962,4612172464368527310884),(964,9335151509363181977757),(965,1148557008100319422),(966,68725181653069),(967,53332488708128),(970,53332421550112),(972,468430992672604201),(973,8523726945),(977,8523227183),(979,121501739794452),(980,8523595835),(981,563003285440167968),(982,68725651284027),(983,68725651234845),(984,9408965508355497582782),(985,69827176046639),(988,19647295310230786880356356),(990,68725651152941),(992,9408974506756511072358),(994,9076870068535266394151),(995,3837386691975785865248),(996,12818202662),(997,1148545463832150192),(999,468429892825489444),(1000,1148538315932745878),(1001,3837377684775725842509),(1002,140203236507838),(1003,1071984270166999255),(1004,140203236540631),(1005,14942326625993236824068),(1006,572025876515348512),(1008,56628070391816),(1009,623995532539951397781544075412),(1010,1148557009711014095),(1011,1148557009576493229),(1013,126459138875433),(1016,127557308907629),(1019,1819489987478298665),(1020,1148544913472413846),(1022,1148553159809441964),(1023,56631627472937),(1024,140203236368577),(1025,139103590383803),(1027,563017029805154333),(1028,70126220825214540153864254),(1029,563003284902903825),(1030,563003286044024861),(1035,119861197504711),(1037,8560316187478465282246),(1041,9408974512256620175567),(1045,68726255427661),(1048,140202431144134),(1053,140204712960220),(1054,139105000005852),(1055,140203236270257),(1060,53332153073729),(1062,1108003720128938134),(1063,8781713125361339580448),(1066,129757943177392),(1067,563000535318634528),(1068,140202833797280),(1069,1098999269653364869),(1071,53332488675357),(1072,120960574529669),(1073,57181517258799),(1075,1148545463832297679),(1076,140202833731774),(1077,572025878327336989),(1080,3689691127350883926025),(1082,68723033743380),(1083,1098995421161300116),(1088,123709689569484),(1090,6510092336),(1093,139102651064525),(1095,14966317181),(1100,127557241798831),(1101,69823350931504),(1102,9408852908469007302810),(1109,140204712960188),(1112,1139538264174731440),(1115,1148545462288638128),(1117,53330676531260),(1123,140203236565158),(1129,563000534513369133),(1132,6510272597),(1133,68723839320093),(1136,140203236565207),(1137,1148557009576632508),(1139,140204712976574),(1140,9261373532570748764310),(1143,139101979811997),(1145,55528894308372),(1148,56631627259945),(1156,563017029335531597),(1160,1040471),(1162,9408852905719624155286),(1166,30829305680793252013326340),(1168,69825498456124),(1170,81073589989720068),(1171,56629010014249),(1172,139104194724045),(1173,139103053660317),(1178,1148555359906750654),(1180,69823350833181),(1181,1842007985816510510),(1183,68726725238869),(1184,122604069830694),(1187,140204511649982),(1191,3837377684775725506565),(1196,1071986468787191953),(1203,53332622876701),(1205,121502545199169),(1210,572025877991931983),(1213,68725584339004),(1221,69827176546369),(1223,110016861721360227189096492),(1229,468400752277233669),(1230,1783486479226732583)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2744077,get4 s2744077 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2744077 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x17320edc1db0b99 0x64c2e6419f833e 0x12e02585cc8327 0x1732023c0470b99) (w 0x4442e640f381e6 0x44e08985cc8223 0x1732024c0490b99 0x46c08b4137826e)) (q (w 0x3f608d80fc822f 0x1e3a08dc11b03c1 0x42c21b41e186fa 0x5d408b416d82da) (w 0x5d60148694822f 0x6dc0d384bb0d25 0x6a40b581c6834f 0x5920dbc1d303ae))) (q (q (w 0x5961f982e904d6 0xf340db41c787de 0x6de27982431316 0x1b7a135c4f90a95) (w 0x9ba165c501045a 0x3ac04b42d783b6 0x3ac0c9814085b7 0x177400385d285c7)) (q (w 0xbe62d5886085e3 0xbe4418839d0135 0x81417d409b8942 0x1f243d8430188a2) (w 0x10ec3cc84810972 0x44c2204303820e 0x216c11742a5854a 0xa1422f86c2845f)))) (q (q (q (w 0xc1e04587b8850b 0xc4e23580e9082d 0x18d430981910c61 0x138407b834c8663) (w 0x10c0c74333865e 0x19c17286e7024e 0xb1c10681fb011a 0xe0c1b780e50376)) (q (w 0x13b420a40438346 0x198416a855a811b 0x13fc23a88e30a36 0x200c204412789c6) (w 0x1de426e878b03da 0xb041f187530132 0xbdc27f84e3024e 0x6ee31982ef09da))) (q (q (w 0xf8c3c587530439 0x18ba10ec4ff05de 0x1c41ab80e50102 0x874160865b0c3e) (w 0x18ba040c2ef05ee 0x1aa41d981f306de 0x87416080810bd6 0xbdc27f86130376)) (q (w 0x121a040c63305de 0xf8c1cf8779013a 0x35c160409d89da 0x13fc2f5809d813a) (w 0x18cc17784ed05ee 0x187c032833281af 0x80c177857d0e5a 0x18cc17782f701ae))))) (q (q (q (q (w 0x124c0ae40d78c26 0x13b409386610582 0x1c411a41bb85ee 0xde41cd821d8c1e) (w 0x20ec49585e503e6 0x22ac0dd808d05ee 0xb0432d821c85ab 0x17940f9837905aa)) (q (w 0x23417b883b1256 0x96a046c8ab0376 0x15220ddc49303e2 0x7c60728071070e) (w 0x7ec2a3816d0add 0x1cc074823509f2 0x1c420181a30d1a 0x876078825680e7))) (q (q (w 0x18ec01984730b25 0x19ec16083e30fa2 0x127424d800d0012 0xa7c24582a48013) (w 0xce1e38196801b 0x1f620cbc15d0581 0xe4a12dc93509a2 0x1572088c2bf0222)) (q (w 0x41c37d42a5853e 0x95403e829b05ab 0x742c685f48537 0x12ba00ec19901ea) (w 0x3ae0cc847301d6 0x3e61ef80f90cdd 0x1f2c0abc15502ad 0x16429c42ef8916)))) (q (q (q (w 0x16627683df10d2 0x120404486511229 0xabc16a81d70522 0xff2199c3df020e) (w 0x220219bc39507b6 0xafc07f87cb0e5e 0x12aa1a1c48b006a 0x1d1c160434988f2)) (q (w 0xcdc2d683fe869f 0x4da19bc52b063a 0x2402c811904d2 0xf7c31d819b02b6) (w 0x124c13a8855017a 0xa7c18e80ff095a 0x133426985368013 0x14ec1ed82c10cfe))) (q (q (w 0x125c307405990d2 0x92c128813e82b7 0x15641c28094827f 0x9a62cb83f2812b) (w 0x17721abc1270581 0x3b40554095812a 0x9940c1816303a2 0xba427e8575047e)) (q (w 0xfbc2fe885707e6 0xfaa076c3850f5a 0x1f6c0b4416384d2 0x8fe1fc84868307) (w 0xb0423c804f02c1 0x1db429c80f10a0a 0x13e27683df10d2 0xe640ae81bb1139)))))) (q (q (q (q (q (w 0x58627683df066a 0xb4c1608315116d 0x12aa0ddc19901ea 0xb04191847f0922) (w 0x5841fd85c70376 0x172c05f80c502fa 0x8dc321826304c2 0x31627683df0eda)) (q (w 0x5f40cf818904c9 0x13c0b081ba8313 0x8fa027c2410312 0x17b20b0c4ed07be) (w 0x1ec20c4c5f1011a 0xbdc04e41bb8902 0xa8a04ec4ed09fe 0x25211fc1a311a6))) (q (q (w 0x17442be85cb013a 0xbdc11440958bae 0x98e05f830e813b 0x15f413180f90be1) (w 0xc7433783ff013a 0x174c2e8809507be 0x2440c182ce812b 0x24645d823900d6)) (q (w 0x24ec2c785bd01b9 0x100c3ad87c703ea 0x177445586290192 0x149c24a81f3040a) (w 0x27600086270c56 0x1354158838502c9 0x1b5c0a2809081bb 0x3240de82670e5a)))) (q (q (q (w 0x135418885dc8123 0x112c04881f3040a 0x156409486368123 0x175c04882ed0c7a) (w 0x16dc04a829f013a 0xf1c1f54091812a 0x191400b86d90f1a 0xc9c01d817b0832)) (q (w 0x184c22585dd070a 0x9dc0ad86050c22 0x24604a80910c2e 0x24430785a70c39) (w 0x26426e4091812a 0x102416083e30133 0x138c17b805d024e 0x3c416d409d89da))) (q (q (w 0x4a604e85dc81e3 0xe142fe808707dd 0x175c09485db0426 0x42ea85d10122) (w 0xacc1cc8484810f 0xc7c025847d01a6 0x4a6048809c81a7 0x7cc105804f0b95)) (q (w 0x13e2ee80eb018a 0x2242e5876f100d 0x208c20181330862 0x1774276804f0bb2) (w 0x19bc1bc831d053e 0x24409485db07be 0x602027c0870ba2 0x1752043c60b0bf2))))) (q (q (q (q (w 0x3b2027c001009e 0x176c22580c58426 0x2742ee804f0bae 0xa5204ec5d10122) (w 0x72a099c3850e02 0x54c2bf855f0d32 0x14343b681ff0772 0x13b407a84e701d6)) (q (w 0xf7c33780f9063a 0x13c2248091022a 0x18a204ec09d0252 0xbb433b80eb8896) (w 0x3142eb40f980a6 0x5c01840c58816 0xc601d817b0832 0x6fc01880eb0c55))) (q (q (w 0x177404f80c50253 0x274027809101f2 0xbb402e80ea818b 0x3b42eb405380a6) (w 0x1762ee840b0442 0x18c10580cf038d 0x177402e81bf0252 0x13c04880c500a6)) (q (w 0x27c018404f813a 0x14c42f85e480a7 0x18443098619070a 0x274048804f0c0a) (w 0x13e2e9809d0be6 0xe1c201860900e5 0x14e0d185cb0bb2 0x13d202ec3e30ff9)))) (q (q (q (w 0xf8c2828539046e 0x3fc13a812f0582 0x172031c4ed053e 0x23bc49582c1081a) (w 0x1fc420b405d89da 0x8fc0b181b50612 0x1742ee838502b2 0x4542ec80530806)) (q (w 0x9d42eb85db00c6 0x14e027829f01fe 0x14c2ea88d90bad 0x4dc023811880a7) (w 0xa7c12c805d812e 0x2442c406381fe 0x174c02780530b6e 0xb5c10e80628013))) (q (q (w 0x36a029c1db01fe 0x1bc425687550642 0x89c10c83590926 0x14c031c223044a) (w 0x2414f80ff03b6 0x7cc45d4009809e 0x5c4160839f0cd2 0x15f4080829d0672)) (q (w 0x24a411b86e10142 0x13542ee862711ce 0x13e00482bf0916 0x13c10281590bad) (w 0x9ec15b404f812a 0x16c2c885b108a6 0x28c19f823f014e 0x184430c8327070a))))))) (q (q (q (q (q (q (w 0x13c309815b0c0a 0x13e0048429012a 0x1344177822b0af5 0x14e01a83df0ea6) (w 0x67c29b82b90b91 0xc7415582ef02fa 0x14c010848b09d6 0x9dc00482bf009e)) (q (w 0x2415f804f00a6 0x2d405d83ee809f 0x122c0ae818680e7 0xfac27885148123) (w 0x119c2ee83850a1e 0x1f2c253859b0612 0x3fc24582bf032a 0x13c1a1804f0012))) (q (q (w 0x9e4324404f8012 0x139c20f842308ce 0x65a04ac40701ea 0x25204bc2f7024e) (w 0x25c2ee40958526 0x13ac050c48b013b 0xf2422683f28147 0x84c39c8795110a)) (q (w 0x1eb42ec882b070a 0x17440518385012a 0x2562eb8009009e 0xc4067820b01b9) (w 0x5f4343823c8063 0xeec06482650ada 0x239c0938753046e 0x13542ee861109fe)))) (q (q (q (w 0x25402784eb0a4e 0x3a051c009057e 0x44443381410362 0x3d4273812d0516) (w 0xafc275840708aa 0xc42ea400d801a 0x17440518095009e 0xc243d540318bae)) (q (w 0x127c3e580bf0bba 0x3fc15f81950432 0x24275803103b6 0x1f941ab4031809e) (w 0x2fc0568086812b 0x119c01082770366 0x7bc0f6831b094a 0xb8c16f894702be))) (q (q (w 0x1cbc0aa82ef094a 0x3441182c10636 0xd402980950bba 0x24275848b057e) (w 0xc41a18031009e 0x10e42aa40098012 0x1400a8077014a 0x2600485d2800b)) (q (w 0x22414888e90a71 0x249c20282af046e 0xa44181400d89da 0x13b41b2836309a6) (w 0xc602d85ba802b 0x13e0fe84f702e5 0x40c1a983070239 0x68c164871f0482))))) (q (q (q (q (w 0x33411b81ba80ef 0xa52043c10703ae 0x9442b740958946 0x4e2051c1ab0496) (w 0x115c043829109a6 0xf7c00a808907be 0x239c3184015889e 0x15c42ee40878c66)) (q (w 0x1fac4738638814b 0x18f2053c00908a2 0x113c05388e1011a 0xbd4160408d8012) (w 0x251c3798272815b 0x49c31140b5907e 0x2ee276878b05ee 0x3161c2898f0e05))) (q (q (w 0x1d7c10f894f03d1 0x41c22287ff0806 0xb24018856e819b 0x38c0d182510496) (w 0xe1c13540318012 0xb2409f857300e2 0x78c0d180e304a2 0x904018c0090062)) (q (w 0x62435480ee81b7 0x31c49240dd8012 0x374098833d07de 0x1c40f981050582) (w 0xeec1f283e300d6 0x1a3436b81250256 0x36c0a180df0eda 0x234276800901c6)))) (q (q (q (w 0x8dc12084d50baa 0x23605d85dc80e3 0x8dc26a85d500e2 0x140c071817480e3) (w 0x8fa06dc1a308f6 0x36c0918159036a 0x140c23d82e50e26 0xe1407181a3009e)) (q (w 0x145c4cd824c81b7 0x3761c285410e06 0x1e342c08281067d 0x1cc05c85450656) (w 0x37e0f1838504a2 0x17e1c2834100bd 0xd1206ec0df01b9 0x11206fc4b71336))) (q (q (w 0x41405c85510616 0x4940958545009a 0x12d427b8413058e 0x37c28987030a2e) (w 0x150a022c54f070a 0xc06181e105c2 0x153c02281e304a2 0xe1406f80db01ba)) (q (w 0x16241858552808b 0xe1405c82810db2 0x4940958105009b 0x25ec28b82cd029a) (w 0x3761c280df0e06 0xe1405c878d0099 0x4ac49f8649020a 0x3740a5814f024a)))))) (q (q (q (q (q (w 0x1e12026c38501be 0x11402680e108d6 0x5c1264045870a 0xe1409987030a2e) (w 0xcfc2fe8280802f 0xc19585830186 0xe1412880730146 0x114400b80db03c6)) (q (w 0x1bc02f404d808a 0xe2a280030b66 0x4e00c80130245 0x4c1a2801102cd) (w 0x78c02680030206 0x114406d8385002e 0x122c0584003808a 0x1cc0ea81010bb6))) (q (q (w 0xe1428984b50023 0x42009c009089e 0x2ac004844f070a 0xc1c28013029e) (w 0x1c41208009008a 0x4646c85d48007 0x105445540038006 0x23e427680d70c5e)) (q (w 0x18cc04386270176 0x175a009c00909aa 0x116c0ab40038006 0xc7424589470556) (w 0x5417a8636802f 0x122c26884c10012 0x14e428282c10a76 0x17541ef84ed10d2)))) (q (q (q (w 0x11142ed40198042 0x14ec24584810012 0x6401085d507be 0x2b2001c2370006) (w 0x1fac26084d10a0a 0x13b41ef80530a72 0x6622488690012 0x113c00c80170c41)) (q (w 0xc9404a40178012 0x37c3f081070052 0x22429f4019870a 0x1f40eb84810522) (w 0xa6276810705aa 0x116001821304c9 0x1363c580290f81 0x185c47789670bdd))) (q (q (w 0x239c2ee405f8c7a 0xeec004892700be 0x2341f183e50582 0x1360048013009a) (w 0x1b84027850305c9 0x1f542ed404f870a 0xa600180090052 0x38c493804f0661)) (q (w 0xbac217802a809f 0x408382d500fa 0x176c05a85d08057 0xfbc1f580bf0056) (w 0xc293838501be 0xb0416183bb0012 0xa42eb83e307ca 0xa60018045009a))))) (q (q (q (q (w 0xae463828f022d 0x18ec3f384c506c9 0x13b431e8617082a 0xd4c0448009124e) (w 0x1be1a980890ff2 0x185c231848105a9 0x24293827f0bba 0x1be276806f0142)) (q (w 0x1b8408080b100bd 0xb0404e8009124e 0xeec1f283e30a66 0x21c202fc4ed00de) (w 0x2ac484833f0826 0xc943998069096a 0x1f400c81d1024a 0x661c287e1020e))) (q (q (w 0x13b400c87f90bb5 0x224004800300be 0x1d8418483488033 0x17441f582c104ae) (w 0xeec1f283e30a66 0x13c06f81ab0032 0xc293805f070a 0x114004802909da)) (q (w 0x13e493866c8053 0x42ea80290bad 0x82406480808053 0x2412e826504c2) (w 0x132034c0290006 0x13600085d500be 0x143a02fc1a308f5 0x176a037c513029e)))) (q (q (q (w 0x14cc0584071928e 0x41c03880190bb6 0x13c432981d10202 0xe1402f806f096a) (w 0x17540148003009a 0x175c004800100d2 0xccc0ce85da8033 0x17541ef80030012)) (q (w 0x29a00cc0190002 0x2424207402991c2 0x52400c405f8156 0x8542ee40698012) (w 0x1a3430a84c3041e 0x47c463843f0dae 0x112400186e10202 0x114004801908a2))) (q (q (w 0xe034848b09d6 0x122c0c284710121 0x2422884490bb2 0xc008c011008b) (w 0xe00c85d700d2 0x18a2037c1490011 0x1a4029802b8056 0x11440018021002e)) (q (w 0xe00480190892 0x31412f85fd0bc1 0x15cc2a2859d0b66 0x26200bc3850f5a) (w 0x49c04b82c10a66 0x177417b80bb09c6 0x14e06485e08033 0x24034c0e300ed)))))))) (q (q (q (q (q (q (q (w 0x25c249866080e3 0x1c42ee84ed1156 0x1024038801880ef 0x6612e84ed00ee) (w 0x6600c80010ba9 0x68c001838f0061 0x17540268237011a 0x13a00cc0010032)) (q (w 0x2040098633046e 0x4e00480190c62 0x14a00cc0730e25 0x1fdc00b859d1056) (w 0x1ef40c5817f0f5a 0x240018017870a 0xc3418584fc8063 0x92c05c818f0aea))) (q (q (w 0x17a027c3850f7a 0x14e25a84bb0352 0x218c029804f03a1 0x13e1c287bd020e) (w 0x218c027882b0199 0xc29380310bb6 0x1bc00985d70012 0x11d412f884e8027)) (q (w 0x8dc1dd82c1023a 0x239c04b846302ba 0x122c275817d05ee 0x2400980030bba) (w 0x15b44b5864c8063 0x13fc3a980690776 0x400980310bba 0x8dc12d40318012)))) (q (q (q (w 0x122c018804d0baa 0x202018c0010026 0x4c0048031032a 0x17540c885d08063) (w 0x4c0018009002e 0x5e2eb80310002 0xae214802b0149 0xa411b86e10089)) (q (w 0x114400984d50056 0x2400180170242 0x4400c86e08053 0x4840098029070a) (w 0x175c0048003002e 0x2400a85da8023 0x2600880210baa 0x44001817d0555))) (q (q (w 0x3940d340038012 0xe00185d28013 0xbdc335839b0581 0x592008c4ed0cb6) (w 0x4e105880d0716 0x4a00ac2bd0bd5 0x1aac40b4013819e 0x128417c809b0cf6)) (q (w 0x6627d85e4802f 0x19c46987af02d1 0x185c0d1872d00da 0x64108838b057a) (w 0x6400a86128033 0xd8404480170bba 0x4419784ed0e42 0x14142e140158006))))) (q (q (q (q (w 0x18041b08089102e 0x3fc3fe829f0e42 0xc19784ed002a 0x142364015833a) (w 0x162e885a90026 0x1a0c0d783750fc5 0x102433d8665002e 0x6c340803f06c2)) (q (w 0x13a4008832f09da 0x167c00180150023 0x4e00180250006 0x1fac009800d0bb5) (w 0xc009859f0036 0x4e18085d8801b 0x34001859f0021 0x1772006c003004a))) (q (q (w 0xaf42e540119116 0xa0c18c82ad002e 0xc00885d1053e 0x341f283e30582) (w 0xb040088002802b 0x6600683e507c6 0xd2c2e5806510e9 0xa9415682df002e)) (q (w 0xa0c18c819b0036 0x6428580ff053e 0xf8c1608003002a 0x4a00ac00d07ca) (w 0xf8c16080110036 0x1744001800d07ca 0x23e42ec4011802a 0x54400801b0bb6)))) (q (q (q (w 0xf941f182c10022 0x155a008c003001a 0x20c332867b062e 0xa0c43b85c10ad2) (w 0x4427486811116 0xf7c001832f09da 0x341f283e30582 0x12043e28060801b)) (q (w 0x461e5879b04aa 0x90c08e802d0f71 0x22c2a3401384a6 0x4b43c482c0802b) (w 0x41c374401788de 0xa621382c08033 0x174a015c22f0699 0x205c15a40318722))) (q (q (w 0x5201fc3ad1162 0x16142e54015811e 0x11c0074045803e 0x13442fa40498092) (w 0x6c2ec404d907a 0xab401b82a8809f 0x93c05981ea806f 0x13cc0fe81a50f52)) (q (w 0x2e00585dc80a7 0xbc202fc7410bb9 0xeec40440698e82 0x90c37484430202) (w 0x137c0d6801680df 0x1c60018624802f 0x1ce1e1835107e1 0x169203bc0ff0959)))))) (q (q (q (q (q (w 0xca201bc03707b6 0xa7c00d866f1046 0x162c168800880fb 0x20610284510372) (w 0x3942c587cf0011 0x1cac2e5400988a2 0xe02043c5d309e6 0x23600685df0492)) (q (w 0xe341bf80530e75 0xc4c35e87710ed6 0x174c04684030896 0x342ef8249004a) (w 0x34c142826c80a7 0x171a025c29f0096 0x14c2ec804b07ee 0x177c01280870492))) (q (q (w 0x1d1c1b64053801a 0x14c2e8808d81aa 0x9400685df010e 0x2342e54053863a) (w 0x14c10282110ba2 0x193c2ef4053863a 0x14c2ea85d7001a 0x226c2e840538baa)) (q (w 0xb02043c00d0bbe 0xeac119842702a2 0x80c043408d875a 0x5f40c9808d0b96) (w 0xa7c005803f0ba2 0xe1c11a403f8bba 0x177a00fc5d3003e 0xfc2eb800d1242)))) (q (q (q (w 0xaa043c5d500a6 0x138433c858701ee 0x8c291402b865e 0x19c085810d0dae) (w 0x176c396806100da 0x259c2e9804f0056 0x177c12a83cb0b96 0x22641604067801a)) (q (w 0x13841d882cb0ac6 0x3a44ce406d91de 0x1b5c011879b00b6 0x174c030802d0e5a) (w 0x8b417f85d900da 0x3fc1e5825500ce 0x342ef80870ba2 0xfc2eb85dd053e))) (q (q (w 0x15ba011c5d500a6 0x42c1a98383002a 0x174c01585db00c2 0x68c1e5825512ce) (w 0x174407f82ff0bb2 0x172c0fd8203041a 0x175c2ee800d0bbe 0x7cc2ea8053007e)) (q (w 0x51c2ef402b8046 0xfc2eb800d00b7 0x120c1b882ba80cf 0x5ac48e854d0896) (w 0x1e6c32583bf0116 0x184016835301f6 0x1b42ec85d304aa 0x19c2e880ff05fe))))) (q (q (q (q (w 0x8c0f9802b0796 0x14c2ee803f0bae 0x175400685df053e 0x7e00f85ca8047) (w 0x1cfc3b18289001d 0x17a015c29f0092 0x362016c023051a 0xb0419b819f0d56)) (q (w 0x2f4155802b1046 0xae00d829f006a 0x68c2e882010009 0x251c282823c800b) (w 0x1407f83ed1002 0xcec027802b0bae 0x177401685df0006 0xa7c0118429051a))) (q (q (w 0x175c0108068800b 0x1f44118036805b 0x1c00d802d0bbe 0xd542eb85f3063a) (w 0xb6002829f0046 0x13540008327039d 0x68c19684bc806b 0x13cc02a8403038a)) (q (w 0xd42e982f1009e 0xb400285db078a 0xe2422640358046 0x1cc0f082670476) (w 0x81406483bd1092 0x176c02b802d0ba2 0xc19d82f1000a 0xde01180350bbe)))) (q (q (q (w 0x78440580730d21 0x9cc2e380bf0072 0x3fc1f6821b0342 0xb9c0b685cb006e) (w 0x15c17884030626 0xc19d804f0036 0x176c01680350bbe 0x16011829f000a)) (q (w 0x1742011c4d505e1 0x1bc16c82dd015e 0x19410b81f31036 0xdbc150845b0bee) (w 0x176447c85db11e6 0x177c01285d3000a 0x176a016c31d001a 0x1401681e50e36))) (q (q (w 0xb62eb800d0bbe 0x174413885af05f5 0x1402784510602 0xb42f985d50046) (w 0x177c327802d8bae 0x172a01ac5d5001a 0x116c352806f0086 0x1a342ed80650542)) (q (w 0x1144072832f11f2 0xde00685df000a 0x44063840107dd 0x174406885c70796) (w 0x7cc277845b0026 0x1a3436b85db00d6 0x3ec2e581df11f2 0x177401b85d303e2))))))) (q (q (q (q (q (q (w 0x142ec80e5006a 0x175400685df005a 0x176c0f980168023 0x1141218019023a) (w 0x342ef80050036 0x7cc116801e8027 0x177400985d105fe 0x1754008801b006a)) (q (w 0x20fc1374011805a 0x176c3a085df07da 0x7cc2e881df11f2 0x114400080090102) (w 0x2600280110046 0x113c4ba8909005d 0x419383c509e6 0xc2e985df0076))) (q (q (w 0x440118009009e 0x132002c02d000a 0x2600280f50332 0x4600283a5054d) (w 0x4e00d800300b5 0x174a00bc16f0ba1 0xc2ef85dd0082 0x4c00280170036)) (q (w 0x5e00d85d28027 0x2411483150039 0x2600280130bae 0x72a00cc0050391) (w 0x140e1401d800a 0xb60028082803f 0x138a017c0050109 0x142744035800a)))) (q (q (q (w 0xe600284e6806f 0x8c201dc005044d 0x14123403f800a 0x11600286548087) (w 0x1a02026c0050ce9 0x14342404f800a 0x156002868680a7 0x2a202bc0050945)) (q (w 0x14084405b800a 0x196002868e80bf 0x5da033c0050821 0x143444069800a) (w 0x1b6002807880d7 0x1fa037c0050449 0x140ff4073800a 0x1f600280f480f3))) (q (q (w 0xa1a03fc00503b5 0x140604081800a 0x21600280f28107 0x18a043c00505ad) (w 0x140784063800a 0x2600485dc800b 0x177400980530bad 0x22e4a0829a80a7)) (q (w 0x24e42e3817d12b1 0x90c14c84810196 0x175c2e5800b0ba2 0x1774009846f00a6) (w 0x5842ef40098012 0x6c01c85d70ce6 0x2600485dd0026 0x1b433d80470565))))) (q (q (q (q (w 0x14e04f807300b6 0x1e400e81f307c1 0xc7428685c700a6 0x175c01c807d0096) (w 0x21aa00ec1990026 0x90c00e85cb0062 0x2400d80030bbe 0x1740bc8754803b)) (q (w 0x174402180ff026e 0x66403e8429003a 0x175c2db80130bae 0xa6a00ec0170026) (w 0xc2ef844f111e 0x16dc00e80090036 0x2600b80130bae 0x702009c0130bad))) (q (q (w 0x7343b581f90412 0x7942ea401b8702 0x2400b85db0042 0x540d540098026) (w 0x56083808a8027 0x194c28f80570f4d 0xfc04f84f10966 0x7612082c4802f)) (q (w 0x1772010c0030bbd 0x51c2e840318c9e 0x1ac01840398bae 0xbf407b403180fe) (w 0x4d402f804d068e 0x19ec024884d06c6 0x13c03f803b00d2 0x12e03f813a8087)))) (q (q (q (w 0x1240078043007a 0x1fc01d8069009e 0x7e042801e8077 0x172c09e803b0bb9) (w 0x7a018c5d30062 0xe2007c00f005e 0x1a4007401f8062 0x7e00f85d6801f)) (q (w 0x22408386790bb5 0xf2c12a81dd00c2 0x7e2eb801f0ba6 0xbe24182970ebd) (w 0xafc3eb805b0105 0x23c01785db0226 0x1f4c025810103b2 0x1c3432584810962))) (q (q (w 0x1fc3cd83bf0a5e 0x1bc12a83cb0bb2 0xb02017c0090b96 0x3fc477858700aa) (w 0x194024802f022a 0xbe00485cb00fe 0xbc018c0410bb9 0xe400f83cb12ce)) (q (w 0x253c00b402f8bae 0x774297808f0962 0x176422883cb04aa 0x5e0188009006a) (w 0x175c00b810f0b95 0x24442ea801f005e 0x7e02280fc802f 0x9a017c0090bb1)))))) (q (q (q (q (q (w 0x19c2ea4027804a 0x1e0401285e88063 0x9c2ee80170062 0x1aa40144027802e) (w 0xa61d5803f00aa 0x14406c83ad069d 0x5442b58579031a 0x1e8c0f9820703ee)) (q (w 0x172c12e801d0c86 0x7600b85dd0052 0x7dc0bf80130add 0x90c3218939040e) (w 0x106c25880748027 0x5f413e894f01ce 0xc8c2e589390026 0x90c2fd85c70102))) (q (q (w 0x742e9801708a2 0x17542ee8027005e 0x6c12286908027 0x7343d982f307a2) (w 0x1f7412486c90ed6 0x6e01784f3079a 0x6dc0e9824500f5 0x13cc1e6801b016e)) (q (w 0x4c01786d30486 0xc7414f80768027 0x954005876b0902 0x542ed401b802e) (w 0x1dac1dd84810a7a 0x6c2288255098e 0x175400b85d10016 0x2e488802f0026)))) (q (q (q (w 0x4e004801f0031 0x2c2ea800d0bbd 0x562ee8007001b 0x8200bc00b0bbd) (w 0x177a00ac00b002a 0x16642e282c10efe 0xdc32b85d7074a 0x112c0008071005a)) (q (w 0x6005800d005e 0x412088db0b95 0xac2ed4001802a 0x1c00086570bae) (w 0x174400b800d0006 0x11c00282568003 0xa7c031800f010e 0x5c00080ff00fe))) (q (q (w 0xa000c00b00e2 0x600b80010676 0xf54080829103cd 0x24c1e3803306ba) (w 0x175c00b8001001a 0x46c26d80128007 0x9c40168011087a 0x162002c001006e)) (q (w 0xc140eb8481046e 0x2f42ed8093020e 0x142e587810ba2 0x17542ec84510046) (w 0x240008037004a 0x82000c003002e 0x10016 0x0))))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h27 h28 h44 h58 h59 h60 h64 h76 h91 h100 h108 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2744077 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1511,(R (R Z2487 u108 108) u128 128),Z4033⟩,⟨Z503,(R (R Z1735 u33 33) u36 36),Z2806,Z503⟩,⟨Z936,(R u101 Z1995 101),(R u121 Z3137 121),Z936⟩,⟨Z1188,Z2336,Z3632,Z1188⟩⟩,⟨⟨(R u65 Z67 65),Z1536,Z2590,Z4117⟩,⟨Z681,(R u100 Z1799 100),(R u120 Z2898 120),Z681⟩,⟨Z996,(R u120 (R u100 Z2056 100) 120),(R Z3208 u128 128),Z996⟩,⟨(R u120 Z1228 120),Z2366,Z3694,(R u120 Z1228 120)⟩⟩,⟨⟨(R u65 Z130 65),(R u27 (R u15 Z1559 15) 27),Z2643,Z4167⟩,⟨(R u15 Z780 15),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2931 121),(R u15 Z780 15)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3317,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1331,(R u15 Z2386 15),Z3866,Z1331⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2686 120),(R u65 Z437 65)⟩,⟨Z896,(R u101 Z1941 101),(R u121 Z2978 121),Z896⟩,⟨Z1128,(R Z2217 u108 108),Z3491,Z1128⟩,⟨(R (R (R Z1445 u76 76) u91 91) u124 124),Z2416,Z3943,(R (R (R Z1445 u76 76) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1515,(R (R (R Z2537 u81 81) u97 97) u117 117),Z4043⟩,⟨Z512,(R u100 Z1753 100),(R (R Z2830 u53 53) u56 56),Z512⟩,⟨Z946,Z2011,(R u121 Z3150 121),Z946⟩,⟨Z1196,Z2343,Z3641,Z1196⟩⟩,⟨⟨(R u1 Z90 1),Z1540,Z2594,Z4125⟩,⟨Z690,(R Z1817 u97 97),(R u120 Z2908 120),Z690⟩,⟨(R (R Z1014 u28 28) u148 148),(R u57 Z2070 57),Z3227,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2370,Z3765,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u100 Z183 100),(R u15 Z1563 15),Z2647,(R u100 Z183 100)⟩,⟨(R u15 Z787 15),(R u37 Z1908 37),(R u121 Z2935 121),(R u15 Z787 15)⟩,⟨(R u21 Z1080 21),(R Z2164 u108 108),Z3322,(R u21 Z1080 21)⟩,⟨Z1338,(R u15 Z2391 15),Z3908,Z1338⟩⟩,⟨⟨Z466,Z1638,Z2770,Z466⟩,⟨Z901,(R u37 Z1960 37),(R u121 Z2982 121),Z901⟩,⟨(R u21 Z1140 21),(R Z2221 u108 108),Z3505,(R u21 Z1140 21)⟩,⟨(R u21 Z1462 21),Z2435,Z3951,(R u21 Z1462 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1519,Z2553,Z4069⟩,⟨(R u15 Z530 15),Z1765,(R u120 Z2840 120),(R u15 Z530 15)⟩,⟨Z969,(R u100 Z2042 100),(R (R (R Z3180 u58 58) u64 64) u190 190),Z969⟩,⟨Z1213,Z2348,Z3651,Z1213⟩⟩,⟨⟨(R u1 Z104 1),Z1545,Z2610,Z4134⟩,⟨(R u15 Z727 15),(R u100 Z1867 100),(R u57 Z2923 57),(R u15 Z727 15)⟩,⟨Z1027,(R u121 Z2096 121),(R (R (R Z3236 u59 59) u64 64) u191 191),Z1027⟩,⟨(R u121 Z1280 121),Z2374,Z3800,(R u121 Z1280 121)⟩⟩,⟨⟨Z353,(R u27 (R u15 Z1570 15) 27),(R u60 Z2662 60),Z353⟩,⟨Z817,(R u37 Z1913 37),(R u121 Z2939 121),Z817⟩,⟨(R u85 Z1103 85),Z2168,Z3351,(R u85 Z1103 85)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u15 Z2398 15),(R (R Z3925 u12 12) u76 76),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z478,(R Z1655 u128 128),(R u120 Z2791 120),Z478⟩,⟨Z920,(R u37 Z1971 37),Z3105,Z920⟩,⟨(R u85 Z1157 85),(R Z2299 u173 173),Z3522,(R u85 Z1157 85)⟩,⟨(R u85 Z1493 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3959,(R u85 Z1493 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1527,(R (R Z2565 u58 58) u178 178),Z4077⟩,⟨(R u15 Z619 15),(R (R Z1788 u33 33) u36 36),Z2850,(R u15 Z619 15)⟩,⟨(R (R Z988 u81 81) u91 91),(R u120 (R u100 Z2049 100) 120),Z3204,(R (R Z988 u81 81) u91 91)⟩,⟨(R u120 Z1221 120),Z2359,Z3666,(R u120 Z1221 120)⟩⟩,⟨⟨(R u65 Z125 65),(R u27 Z1554 27),(R (R Z2618 u59 59) u179 179),Z4146⟩,⟨(R u15 Z734 15),(R u37 Z1875 37),(R u57 Z2927 57),(R u15 Z734 15)⟩,⟨Z1038,(R u121 Z2109 121),(R Z3260 u128 128),Z1038⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2380,Z3820,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z414 1),Z1588,Z2677,(R u1 Z414 1)⟩,⟨(R (R Z824 u76 76) u79 79),(R u101 Z1936 101),(R u121 Z2943 121),(R (R Z824 u76 76) u79 79)⟩,⟨(R u85 Z1108 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3417,(R u85 Z1108 85)⟩,⟨(R (R (R u27 Z1367 27) u59 59) u155 155),Z2409,(R (R Z3932 u12 12) u76 76),(R (R (R u27 Z1367 27) u59 59) u155 155)⟩⟩,⟨⟨Z491,Z1712,(R u120 Z2795 120),Z491⟩,⟨Z929,(R Z1983 u167 167),(R u57 Z3117 57),Z929⟩,⟨(R u85 Z1168 85),Z2329,Z3546,(R u85 Z1168 85)⟩,⟨Z1504,(R Z2483 u108 108),Z4025,Z1504⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1512,(R u57 Z2490 57),Z4035⟩,⟨Z504,(R u100 Z1749 100),Z2823,Z504⟩,⟨(R u27 Z941 27),(R u101 Z1996 101),(R u121 Z3138 121),(R u27 Z941 27)⟩,⟨Z1190,Z2340,Z3635,Z1190⟩⟩,⟨⟨(R u65 Z69 65),Z1537,Z2591,Z4122⟩,⟨Z683,(R u100 Z1800 100),(R u120 Z2901 120),Z683⟩,⟨(R (R Z1010 u28 28) u148 148),(R u120 Z2057 120),Z3209,(R (R Z1010 u28 28) u148 148)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2367,Z3742,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z147,(R u27 Z1560 27),Z2644,Z147⟩,⟨(R u15 Z781 15),Z1905,(R u121 Z2932 121),(R u15 Z781 15)⟩,⟨Z1076,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3318,Z1076⟩,⟨Z1335,Z2387,Z3868,Z1335⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u100 Z2689 100),(R u65 Z443 65)⟩,⟨Z897,Z1957,(R u121 Z2979 121),Z897⟩,⟨(R u21 Z1130 21),(R Z2218 u108 108),Z3493,(R u21 Z1130 21)⟩,⟨(R u21 Z1449 21),Z2420,Z3944,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1516,Z2541,Z4048⟩,⟨(R u27 (R u15 Z524 15) 27),(R u100 Z1754 100),(R u120 Z2837 120),(R u27 (R u15 Z524 15) 27)⟩,⟨(R u27 Z954 27),Z2020,Z3158,(R u27 Z954 27)⟩,⟨Z1199,Z2345,Z3644,Z1199⟩⟩,⟨⟨(R u1 Z92 1),Z1541,Z2600,Z4126⟩,⟨(R Z695 u142 142),(R u100 Z1845 100),(R (R u120 Z2909 120) u128 128),(R Z695 u142 142)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u57 Z2074 57),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R Z1015 u28 28) u148 148)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2371,Z3767,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u100 Z186 100),(R u27 (R u15 Z1565 15) 27),(R u60 Z2649 60),(R u100 Z186 100)⟩,⟨Z791,(R u37 Z1910 37),(R u121 Z2936 121),Z791⟩,⟨(R u21 Z1081 21),(R Z2165 u108 108),Z3325,(R u21 Z1081 21)⟩,⟨Z1339,(R u15 Z2392 15),(R (R Z3918 u12 12) u76 76),Z1339⟩⟩,⟨⟨Z469,Z1644,Z2771,Z469⟩,⟨Z903,(R u37 Z1961 37),(R u121 Z3036 121),Z903⟩,⟨(R u21 Z1142 21),Z2222,Z3517,(R u21 Z1142 21)⟩,⟨(R Z1470 u157 157),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3952,(R Z1470 u157 157)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1520,Z2560,Z4070⟩,⟨(R u27 (R u15 Z531 15) 27),Z1782,(R u120 Z2841 120),(R u27 (R u15 Z531 15) 27)⟩,⟨Z972,(R u120 (R u100 Z2043 100) 120),(R (R (R Z3181 u58 58) u64 64) u190 190),Z972⟩,⟨(R u120 Z1215 120),Z2353,Z3661,(R u120 Z1215 120)⟩⟩,⟨⟨(R u65 Z116 65),Z1546,Z2613,Z4139⟩,⟨(R u15 Z728 15),(R (R u100 Z1869 100) u108 108),(R u57 Z2924 57),(R u15 Z728 15)⟩,⟨Z1029,(R u121 Z2100 121),Z3257,Z1029⟩,⟨Z1288,Z2375,Z3810,Z1288⟩⟩,⟨⟨Z370,(R u27 Z1571 27),(R (R Z2670 u36 36) u56 56),Z370⟩,⟨Z818,(R u101 Z1932 101),(R u121 Z2940 121),Z818⟩,⟨(R u85 Z1104 85),(R Z2169 u108 108),Z3359,(R u85 Z1104 85)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2399,(R (R Z3929 u12 12) u76 76),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z479,(R Z1656 u128 128),(R u120 Z2792 120),Z479⟩,⟨Z923,(R u37 Z1972 37),(R u57 Z3106 57),Z923⟩,⟨(R u85 Z1159 85),(R u101 Z2304 101),Z3524,(R u85 Z1159 85)⟩,⟨Z1500,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3960,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1529,(R (R Z2567 u58 58) u178 178),Z4078⟩,⟨Z651,(R u100 Z1796 100),(R u120 Z2886 120),Z651⟩,⟨Z989,(R u120 Z2051 120),(R Z3205 u128 128),Z989⟩,⟨(R u120 Z1223 120),Z2361,Z3668,(R u120 Z1223 120)⟩⟩,⟨⟨(R u65 Z126 65),(R u15 Z1556 15),(R (R Z2619 u59 59) u179 179),Z4147⟩,⟨(R u15 Z743 15),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2928 57),(R u15 Z743 15)⟩,⟨Z1040,Z2117,(R Z3261 u128 128),Z1040⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2382,Z3823,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1600 u79 79) u91 91),(R u120 (R u100 Z2679 100) 120),(R u1 Z420 1)⟩,⟨(R (R Z825 u76 76) u79 79),(R u101 Z1937 101),(R u121 Z2944 121),(R (R Z825 u76 76) u79 79)⟩,⟨(R u85 Z1109 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3420,(R u85 Z1109 85)⟩,⟨Z1431,Z2411,(R (R Z3933 u12 12) u76 76),Z1431⟩⟩,⟨⟨Z492,Z1729,Z2796,Z492⟩,⟨(R Z930 u81 81),(R u101 Z1985 101),(R u57 Z3118 57),(R Z930 u81 81)⟩,⟨(R u85 Z1170 85),Z2330,Z3598,(R u85 Z1170 85)⟩,⟨Z1506,(R (R Z2484 u108 108) u128 128),Z4026,Z1506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1513,(R (R (R Z2511 u17 17) u33 33) u53 53),Z4041⟩,⟨Z505,(R u100 Z1750 100),Z2824,Z505⟩,⟨(R u27 Z944 27),(R u101 Z1998 101),(R u121 Z3143 121),(R u27 Z944 27)⟩,⟨Z1193,Z2341,Z3637,Z1193⟩⟩,⟨⟨(R u65 Z70 65),Z1538,Z2592,Z4123⟩,⟨Z684,(R u100 Z1801 100),(R (R u120 Z2906 120) u128 128),Z684⟩,⟨(R (R Z1011 u28 28) u148 148),Z2064,(R Z3210 u128 128),(R (R Z1011 u28 28) u148 148)⟩,⟨(R u57 Z1242 57),Z2368,Z3746,(R u57 Z1242 57)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u15 Z1561 15),Z2645,(R (R Z163 u12 12) u36 36)⟩,⟨(R u15 Z785 15),(R u37 Z1906 37),(R u121 Z2933 121),(R u15 Z785 15)⟩,⟨(R u21 Z1077 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3319,(R u21 Z1077 21)⟩,⟨Z1336,Z2388,Z3872,Z1336⟩⟩,⟨⟨Z459,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 (R u100 Z2692 100) 120),Z459⟩,⟨Z898,Z1958,(R u121 Z2980 121),Z898⟩,⟨(R u21 Z1131 21),(R Z2219 u108 108),Z3495,(R u21 Z1131 21)⟩,⟨(R u21 Z1452 21),Z2425,Z3946,(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1517,Z2547,Z4049⟩,⟨(R u27 Z528 27),Z1758,(R u120 Z2838 120),(R u27 Z528 27)⟩,⟨(R u27 Z956 27),Z2026,Z3168,(R u27 Z956 27)⟩,⟨(R Z1205 u56 56),Z2346,Z3645,(R Z1205 u56 56)⟩⟩,⟨⟨(R u1 Z102 1),Z1542,Z2604,Z4132⟩,⟨Z721,(R (R u100 Z1865 100) u108 108),(R (R u120 Z2910 120) u128 128),Z721⟩,⟨Z1016,(R u57 Z2076 57),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1016⟩,⟨(R u121 Z1268 121),Z2372,Z3773,(R u121 Z1268 121)⟩⟩,⟨⟨(R Z188 u76 76),(R u27 Z1566 27),Z2651,(R Z188 u76 76)⟩,⟨Z792,(R u37 Z1911 37),(R u121 Z2937 121),Z792⟩,⟨(R u21 Z1083 21),(R Z2166 u108 108),Z3327,(R u21 Z1083 21)⟩,⟨Z1340,Z2394,(R (R Z3922 u12 12) u76 76),Z1340⟩⟩,⟨⟨Z476,Z1646,(R (R Z2776 u53 53) u56 56),Z476⟩,⟨(R Z906 u17 17),(R u37 Z1969 37),(R u121 Z3037 121),(R Z906 u17 17)⟩,⟨(R u21 Z1144 21),(R u37 Z2278 37),Z3519,(R u21 Z1144 21)⟩,⟨(R u85 Z1475 85),(R (R Z2457 u44 44) u176 176),Z3953,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1521,(R (R Z2562 u58 58) u178 178),Z4071⟩,⟨(R u27 Z532 27),Z1785,(R u120 Z2842 120),(R u27 Z532 27)⟩,⟨Z981,(R u120 Z2045 120),(R (R Z3183 u58 58) u190 190),Z981⟩,⟨(R u120 Z1217 120),Z2356,Z3663,(R u120 Z1217 120)⟩⟩,⟨⟨(R u65 Z117 65),Z1547,(R (R Z2615 u59 59) u179 179),Z4140⟩,⟨(R u15 Z730 15),(R (R u100 Z1870 100) u108 108),(R u57 Z2925 57),(R u15 Z730 15)⟩,⟨Z1036,(R u121 Z2102 121),(R Z3258 u128 128),Z1036⟩,⟨Z1305,Z2377,Z3816,Z1305⟩⟩,⟨⟨(R Z377 u136 136),(R u27 (R u15 Z1572 15) 27),(R u120 Z2674 120),(R Z377 u136 136)⟩,⟨Z819,(R u101 Z1933 101),(R u121 Z2941 121),Z819⟩,⟨(R u85 Z1106 85),Z2170,Z3412,(R u85 Z1106 85)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u15 Z2400 15),(R (R Z3930 u12 12) u76 76),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z480 u12 12),(R Z1657 u128 128),(R u120 Z2793 120),(R Z480 u12 12)⟩,⟨Z924,(R u37 Z1973 37),(R u57 Z3111 57),Z924⟩,⟨(R u85 Z1166 85),(R u101 Z2310 101),Z3525,(R u85 Z1166 85)⟩,⟨Z1501,Z2465,Z4017,Z1501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1530,Z2588,Z4114⟩,⟨Z654,(R u100 Z1797 100),(R u120 Z2888 120),Z654⟩,⟨Z990,(R u120 (R u100 Z2054 100) 120),(R Z3206 u128 128),Z990⟩,⟨(R u120 Z1226 120),Z2362,Z3670,(R u120 Z1226 120)⟩⟩,⟨⟨(R u65 Z128 65),Z1557,Z2641,Z4152⟩,⟨(R u15 Z744 15),(R u101 Z1889 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u15 Z744 15)⟩,⟨Z1041,Z2135,(R Z3262 u128 128),Z1041⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2383,Z3825,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z429 u137 137),Z1606,(R u120 Z2680 120),(R Z429 u137 137)⟩,⟨Z883,(R u101 Z1938 101),(R u121 Z2945 121),Z883⟩,⟨(R u85 Z1111 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3488,(R u85 Z1111 85)⟩,⟨(R (R Z1442 u91 91) u124 124),Z2413,(R (R Z3938 u12 12) u76 76),(R (R Z1442 u91 91) u124 124)⟩⟩,⟨⟨Z495,Z1732,Z2797,Z495⟩,⟨(R Z932 u81 81),(R u101 Z1986 101),(R Z3129 u53 53),(R Z932 u81 81)⟩,⟨Z1182,Z2332,Z3602,Z1182⟩,⟨Z1507,(R Z2485 u128 128),Z4027,Z1507⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1514,(R u121 Z2516 121),Z4042⟩,⟨(R Z506 u76 76),(R u100 Z1752 100),(R (R Z2829 u53 53) u56 56),(R Z506 u76 76)⟩,⟨(R u27 Z945 27),Z2009,(R u121 Z3144 121),(R u27 Z945 27)⟩,⟨Z1194,Z2342,Z3639,Z1194⟩⟩,⟨⟨(R u65 Z71 65),Z1539,Z2593,Z4124⟩,⟨Z688,Z1808,(R (R u120 Z2907 120) u128 128),Z688⟩,⟨(R (R Z1013 u28 28) u148 148),(R u57 Z2067 57),Z3211,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u57 Z1245 57),Z2369,Z3756,(R u57 Z1245 57)⟩⟩,⟨⟨(R u100 Z177 100),Z1562,Z2646,(R u100 Z177 100)⟩,⟨(R u15 Z786 15),(R u37 Z1907 37),(R u121 Z2934 121),(R u15 Z786 15)⟩,⟨(R u21 Z1078 21),Z2161,Z3321,(R u21 Z1078 21)⟩,⟨Z1337,(R u15 Z2389 15),(R (R Z3895 u12 12) u76 76),Z1337⟩⟩,⟨⟨Z465,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2753,Z465⟩,⟨Z899,(R u37 Z1959 37),(R u121 Z2981 121),Z899⟩,⟨(R u21 Z1133 21),(R Z2220 u108 108),Z3500,(R u21 Z1133 21)⟩,⟨(R u21 Z1461 21),(R Z2430 u79 79),Z3950,(R u21 Z1461 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1518,Z2551,Z4068⟩,⟨(R u27 (R u15 Z529 15) 27),(R Z1763 u97 97),(R u120 Z2839 120),(R u27 (R u15 Z529 15) 27)⟩,⟨(R Z959 u17 17),(R (R Z2034 u36 36) u56 56),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z959 u17 17)⟩,⟨(R Z1206 u56 56),Z2347,Z3649,(R Z1206 u56 56)⟩⟩,⟨⟨(R u1 Z103 1),Z1544,Z2606,Z4133⟩,⟨Z723,(R (R u100 Z1866 100) u108 108),(R (R u120 Z2911 120) u128 128),Z723⟩,⟨Z1020,(R u121 Z2093 121),(R (R (R Z3234 u59 59) u64 64) u191 191),Z1020⟩,⟨(R u121 Z1271 121),Z2373,Z3794,(R u121 Z1271 121)⟩⟩,⟨⟨Z293,(R u15 Z1569 15),(R u60 Z2656 60),Z293⟩,⟨Z793,(R u37 Z1912 37),(R u121 Z2938 121),Z793⟩,⟨(R u21 Z1085 21),(R Z2167 u108 108),Z3328,(R u21 Z1085 21)⟩,⟨(R u27 Z1355 27),(R u15 Z2395 15),(R (R Z3923 u12 12) u76 76),(R u27 Z1355 27)⟩⟩,⟨⟨Z477,(R Z1654 u128 128),(R u120 Z2790 120),Z477⟩,⟨(R Z908 u17 17),(R u37 Z1970 37),(R u121 Z3039 121),(R Z908 u17 17)⟩,⟨(R u85 Z1156 85),(R u37 Z2287 37),Z3521,(R u85 Z1156 85)⟩,⟨(R u85 Z1487 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3954,(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1524,(R (R Z2563 u58 58) u178 178),Z4072⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R (R Z1787 u33 33) u36 36),Z2849,(R (R (R Z559 u76 76) u79 79) u91 91)⟩,⟨(R (R Z983 u81 81) u91 91),(R u100 Z2048 100),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R Z983 u81 81) u91 91)⟩,⟨Z1219,Z2358,Z3665,Z1219⟩⟩,⟨⟨(R u65 Z118 65),Z1553,(R (R Z2616 u59 59) u179 179),Z4141⟩,⟨(R u15 Z731 15),(R u37 Z1873 37),(R u57 Z2926 57),(R u15 Z731 15)⟩,⟨Z1037,(R u121 Z2106 121),(R Z3259 u128 128),Z1037⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2379,Z3817,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z408 1),Z1583,(R u100 Z2676 100),(R u1 Z408 1)⟩,⟨Z823,(R u101 Z1934 101),(R u121 Z2942 121),Z823⟩,⟨(R u85 Z1107 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3415,(R u85 Z1107 85)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u15 Z2401 15),(R (R Z3931 u12 12) u76 76),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z481 u12 12),(R Z1658 u128 128),(R u120 Z2794 120),(R Z481 u12 12)⟩,⟨Z927,(R u37 Z1974 37),(R u57 Z3112 57),Z927⟩,⟨(R u85 Z1167 85),Z2325,Z3545,(R u85 Z1167 85)⟩,⟨Z1503,(R (R Z2482 u108 108) u128 128),Z4019,Z1503⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1533,Z2589,Z4115⟩,⟨Z671,(R u100 Z1798 100),(R u120 Z2889 120),Z671⟩,⟨Z993,(R u100 Z2055 100),(R Z3207 u128 128),Z993⟩,⟨(R u120 Z1227 120),Z2365,Z3689,(R u120 Z1227 120)⟩⟩,⟨⟨(R u65 Z129 65),(R u27 Z1558 27),Z2642,Z4153⟩,⟨Z777,(R u101 Z1895 101),(R u121 Z2930 121),Z777⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3263,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1325,Z2385,Z3854,Z1325⟩⟩,⟨⟨(R u65 Z434 65),Z1620,(R u120 (R u100 Z2685 100) 120),(R u65 Z434 65)⟩,⟨Z894,(R u101 Z1939 101),(R u121 Z2977 121),Z894⟩,⟨(R u85 Z1112 85),Z2215,Z3489,(R u85 Z1112 85)⟩,⟨(R (R (R Z1444 u76 76) u91 91) u124 124),Z2414,(R (R Z3939 u12 12) u76 76),(R (R (R Z1444 u76 76) u91 91) u124 124)⟩⟩,⟨⟨Z502,(R (R Z1734 u33 33) u36 36),(R Z2804 u117 117),Z502⟩,⟨(R Z934 u81 81),(R u101 Z1987 101),(R u121 Z3132 121),(R Z934 u81 81)⟩,⟨Z1187,Z2335,Z3613,Z1187⟩,⟨Z1510,(R (R Z2486 u108 108) u128 128),Z4032,Z1510⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
