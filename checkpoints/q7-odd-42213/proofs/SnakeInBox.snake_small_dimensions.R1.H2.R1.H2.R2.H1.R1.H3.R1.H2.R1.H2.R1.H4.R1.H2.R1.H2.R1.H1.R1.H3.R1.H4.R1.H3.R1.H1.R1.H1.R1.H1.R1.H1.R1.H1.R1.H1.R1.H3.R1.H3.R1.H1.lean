import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2753221 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539287) (lf 57349) (lf 57349)) (lf 1026919682631049348) (lf 14027432133) (lf 1071983720075411622)) (node (node (lf 756688309946753156) (lf 3408255) (lf 756688309946753156) (lf 756688309946753156)) (lf 7449485359) (lf 117112149942421) (lf 3080313)) (node (node (lf 117110136283283) (lf 2031736) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163571348) (lf 53332555767885) (lf 141304359002337)) (node (lf 119859250946194) (lf 103915996946589) (lf 193520556818524) (lf 3457321))) (node (node (node (lf 4630814725) (lf 3424613) (lf 4630814725) (lf 4630814725)) (lf 1384489) (lf 5302181903) (lf 13429788191944442740780)) (node (node (lf 10035389090457605750792) (lf 139647641436176) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 16040452239) (lf 122610110881943) (lf 16980599003)) (node (node (lf 1677910035) (lf 125359358771296) (lf 1677910035) (lf 1677910035)) (lf 101167016493206) (lf 139103322218715) (lf 3350935)) (node (lf 6936696433977169445004) (lf 4228358193) (lf 141302345441441) (lf 3473717))) (node (node (node (lf 4764803079) (lf 3408241) (lf 4764803079) (lf 4764803079)) (lf 8560118009301034123400) (lf 6510223437) (lf 140203773452495)) (node (node (lf 10134659219) (lf 116558702215196) (lf 10134659219) (lf 10134659219)) (lf 97318524493969) (lf 136903762043033) (lf 141304224768221)) (node (lf 13745439023113) (lf 4094124059) (lf 8265136760400524181660) (lf 3490067)) (node (lf 123705863938201) (lf 125358554316997) (lf 59930162274341) (lf 3547567))) (node (node (node (lf 22541666164743) (lf 3506553) (lf 22541666164743) (lf 22541666164743)) (lf 7315365933) (lf 14430150867) (lf 1007667)) (node (node (lf 29139004497941) (lf 138549740404776) (lf 29139004497941) (lf 29139004497941)) (lf 12550824083) (lf 8255168603) (lf 1720444884831944766)) (node (lf 119309428007049) (lf 68723570860085) (lf 6376054863) (lf 3522845)) (node (lf 10773132750418941878276) (lf 745551) (lf 61029808136231) (lf 3359055)))) (node (node (node (node (lf 1106053) (lf 3342685) (lf 1106053) (lf 1106053)) (lf 56627600613383) (lf 15906480325) (lf 136904835899561)) (node (node (lf 95118293082253) (lf 3539327) (lf 95118293082253) (lf 95118293082253)) (lf 7449600047) (lf 972894631594852500) (lf 140754200363224)) (node (node (lf 99516071190661) (lf 123159530176596) (lf 99516071190661) (lf 99516071190661)) (lf 12819308723) (lf 53332555702301) (lf 141304291885280)) (node (lf 51129237020685) (lf 851282596235411612) (lf 123710025212121) (lf 3195179))) (node (node (node (lf 13221568645) (lf 3359079) (lf 13221568645) (lf 13221568645)) (lf 1333088032240467976) (lf 14027448519) (lf 139104127393965)) (node (node (lf 97317584773257) (lf 1245208) (lf 97317584773257) (lf 97317584773257)) (lf 26941189333009) (lf 118211661586583) (lf 1144052860663316666)) (node (node (lf 47830433718279) (lf 139653010145376) (lf 47830433718279) (lf 47830433718279)) (lf 12416622745) (lf 139103053766813) (lf 3547567)) (node (lf 8117414155484147122316) (lf 175926021685296) (lf 9445746397716005126304) (lf 3391803))) (node (node (node (lf 4765048839) (lf 3506545) (lf 4765048839) (lf 4765048839)) (lf 163831125229612) (lf 123709085573265) (lf 131407076245678)) (node (node (lf 10403111059) (lf 126454307012636) (lf 10403111059) (lf 10403111059)) (lf 97318457376912) (lf 136904298930329) (lf 141304224653533)) (node (lf 1261021641035644936) (lf 12819341499) (lf 69825498701915) (lf 3277077)) (node (lf 123156108116120) (lf 56630687948871) (lf 1603340847750348836) (lf 3342661))) (node (node (node (lf 9740061023700435124228) (lf 3277179) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 15906250925) (lf 14430134419) (lf 1666398938913718322)) (node (node (lf 46732801155093) (lf 117659824472116) (lf 46732801155093) (lf 46732801155093)) (lf 29140480991253) (lf 14832853147) (lf 141304358887647)) (node (lf 7969822186296669536392) (lf 8389107765) (lf 140202833862875) (lf 3195173)) (node (lf 95119098552453) (lf 1794255) (lf 1612349146650951718) (lf 3342673)))) (node (node (node (node (lf 1089541) (lf 3440993) (lf 1089541) (lf 1089541)) (lf 11745435815) (lf 8707854109071898083468) (lf 1941613)) (node (node (lf 112711552966797) (lf 98965710602256) (lf 112711552966797) (lf 112711552966797)) (lf 12819243183) (lf 1540282755446358086) (lf 2056315)) (node (node (lf 117108525670533) (lf 138552693194836) (lf 117108525670533) (lf 117108525670533)) (lf 12819308695) (lf 68725718556701) (lf 3187075)) (node (lf 10478164998020038557708) (lf 516155) (lf 141302345490649) (lf 3326251))) (node (node (node (lf 11074183301) (lf 3539303) (lf 11074183301) (lf 11074183301)) (lf 101716705222823) (lf 14966972615) (lf 8523735143)) (node (node (lf 7674638256168252850316) (lf 125354526933016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288703017) (lf 972895731106496662) (lf 68727731888189)) (node (node (lf 118207768879251) (lf 139653278580836) (lf 118207768879251) (lf 118207768879251)) (lf 16711622809) (lf 139103322218701) (lf 3227913)) (node (lf 4228046863) (lf 55531042086981) (lf 6913040483) (lf 3326269))) (node (node (node (lf 11208351879) (lf 3424627) (lf 11208351879) (lf 11208351879)) (lf 12483674284) (lf 123159329751184) (lf 7449747505)) (node (node (lf 1220629) (lf 98967321215016) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 1117015867454570648) (lf 1153060609606910140)) (node (lf 101715631349911) (lf 16845889723) (lf 6510338135) (lf 3424537)) (node (lf 29140078370853) (lf 1468229558850871302) (lf 130307497435301) (lf 3293511))) (node (node (node (lf 92919001325703) (lf 3391869) (lf 92919001325703) (lf 92919001325703)) (lf 12684992653) (lf 51132995510293) (lf 1859795)) (node (node (lf 46732801122309) (lf 136351522422836) (lf 46732801122309) (lf 46732801122309)) (lf 1387137825643986964) (lf 9224371956933029675162) (lf 140204578824383)) (node (lf 3959660571) (lf 33538661785629) (lf 140202699612375) (lf 3326245)) (node (lf 125905424130181) (lf 6241787981) (lf 131407277777063) (lf 3473749)))) (node (node (node (node (lf 4630585349) (lf 3539297) (lf 4630585349) (lf 4630585349)) (lf 15503581351) (lf 7449747535) (lf 8389501005)) (node (node (lf 113261375783055) (lf 123154966773776) (lf 113261375783055) (lf 113261375783055)) (lf 11745419407) (lf 122610110882003) (lf 8523833435)) (node (node (lf 7822122132367603810436) (lf 126458199326806) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12013854871) (lf 105181121531399715726917660) (lf 3252619)) (node (lf 103914654638229) (lf 1040447) (lf 123709890961617) (lf 3309875))) (node (node (node (lf 1105927) (lf 3211631) (lf 1105927) (lf 1105927)) (lf 6789194545579406164104) (lf 14966972559) (lf 8523735087)) (node (node (lf 1543675923) (lf 139648178307096) (lf 1543675923) (lf 1543675923)) (lf 3288670225) (lf 136903762043093) (lf 1711436586065559612)) (node (node (lf 14429642899) (lf 138555109113976) (lf 14429642899) (lf 14429642899)) (lf 136901614182553) (lf 121510330736797) (lf 3244303)) (node (lf 1288081174635429910) (lf 125908377247941) (lf 1876069) (lf 3440961))) (node (node (node (lf 13356032135) (lf 3408249) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 6107603027) (lf 202317522141232)) (node (node (lf 29139004465171) (lf 123156577386536) (lf 29139004465171) (lf 29139004465171)) (lf 12550840499) (lf 6241869907) (lf 2089087)) (node (lf 119307817394325) (lf 1548349) (lf 69825364451415) (lf 3244315)) (node (lf 55528088969221) (lf 117661570228358) (lf 1062975421309026468) (lf 3244363))) (node (node (node (lf 92919001391241) (lf 3506557) (lf 92919001391241) (lf 92919001391241)) (lf 1433647) (lf 12544200348022960848916) (lf 2039929)) (node (node (lf 99516071190675) (lf 1753174) (lf 99516071190675) (lf 99516071190675)) (lf 103916265447573) (lf 53332555816989) (lf 1153061709118423230)) (node (lf 120407060603027) (lf 95509714816837451367415836) (lf 1144036915530088654) (lf 3326247)) (node (lf 125906229436549) (lf 7315497029) (lf 1071984270166999238) (lf 3408215))))) (node (node (node (node (node (lf 155653) (lf 3178845) (lf 155653) (lf 155653)) (lf 1368103) (lf 14832771277) (lf 136904835916005)) (node (node (lf 9887797121270329483268) (lf 3441023) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228243495) (lf 121510599237781) (lf 3080313)) (node (node (lf 86321931657349) (lf 2064508) (lf 86321931657349) (lf 86321931657349)) (lf 828761849185206420) (lf 68725987057749) (lf 141304358969569)) (node (lf 1286173) (lf 139100905971885) (lf 1585320401457348688) (lf 3506473))) (node (node (node (lf 9463472261) (lf 3457381) (lf 9463472261) (lf 9463472261)) (lf 26940786663461) (lf 7449862223) (lf 139104127590605)) (node (node (lf 88520417992841) (lf 85772107743256) (lf 88520417992841) (lf 88520417992841)) (lf 8781505959783715618958) (lf 119311441649815) (lf 16980598971)) (node (node (lf 47830433718291) (lf 126458870415456) (lf 47830433718291) (lf 47830433718291)) (lf 104465954029718) (lf 123709890977949) (lf 3416479)) (node (lf 8117288054694580748428) (lf 175926021685296) (lf 9445746397716005191888) (lf 3506485))) (node (node (node (lf 1543626759) (lf 3441009) (lf 1543626759) (lf 1543626759)) (lf 8560118009301034107016) (lf 53331750395921) (lf 140203773452463)) (node (node (lf 10403094675) (lf 117658213859356) (lf 10403094675) (lf 10403094675)) (lf 97318390276241) (lf 136904298930389) (lf 141304224768189)) (node (lf 1261021641035644936) (lf 8254890043) (lf 9298167940976811278492) (lf 3522835)) (node (lf 123705863938193) (lf 116561924366468) (lf 1603340847750594628) (lf 3178821))) (node (node (node (lf 22541666164741) (lf 3539321) (lf 22541666164741) (lf 22541666164741)) (lf 90673421238059478307602444) (lf 14698586323) (lf 811091)) (node (node (lf 46731190542357) (lf 139649252048936) (lf 46731190542357) (lf 46731190542357)) (lf 1482805) (lf 6376087579) (lf 1720444884026638398)) (node (lf 6789122479188201341064) (lf 68723570860061) (lf 8523604055) (lf 3359007)) (node (lf 10773348923201055662084) (lf 181425459019852) (lf 1612349146651181126) (lf 3178833)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (lf 1324083581899038726) (lf 13758931085) (lf 136355080093924)) (node (node (lf 112710479126669) (lf 83572547584016) (lf 112710479126669) (lf 112710479126669)) (lf 7449468943) (lf 990909030104334484) (lf 140754200363192)) (node (node (lf 117108257235077) (lf 125358553464916) (lf 117108257235077) (lf 117108257235077)) (lf 12416606375) (lf 68725987057693) (lf 141304291852512)) (node (lf 51131384569877) (lf 1135011022429913260) (lf 141302345490653) (lf 3244331))) (node (node (node (lf 10000375941) (lf 3408231) (lf 10000375941) (lf 10000375941)) (lf 1333091880732508168) (lf 14966989007) (lf 130307430383788)) (node (node (lf 6493974569610265067656) (lf 116558433779736) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288719401) (lf 122609976533143) (lf 2072701)) (node (node (lf 5838659603) (lf 126459138850916) (lf 5838659603) (lf 5838659603)) (lf 16711622837) (lf 123709890928845) (lf 3383707)) (node (lf 8117414157133615890572) (lf 21475344432) (lf 9445746397715736690848) (lf 3178813))) (node (node (node (lf 10134560903) (lf 3539313) (lf 10134560903) (lf 10134560903)) (lf 1433773) (lf 123709085556881) (lf 139654017433774)) (node (node (lf 14161207443) (lf 136349911810076) (lf 14161207443) (lf 14161207443)) (lf 97318323159184) (lf 1117015867454570708) (lf 141304224522429)) (node (lf 153933305790472) (lf 12685107355) (lf 6510338139) (lf 3293461)) (node (lf 123156108116112) (lf 56630151012359) (lf 130307766132933) (lf 3162439))) (node (node (node (lf 9740061028098481635332) (lf 3309947) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 12684992677) (lf 14698569875) (lf 2056419)) (node (node (lf 29139004465157) (lf 123157382692916) (lf 29139004465157) (lf 29139004465157)) (lf 33538661720085) (lf 16846151899) (lf 141304358887615)) (node (lf 7969822190145161576584) (lf 4094009373) (lf 123710025162959) (lf 3227941)) (node (lf 125905692598437) (lf 14631420108) (lf 128108608643271) (lf 3375445)))) (node (node (node (node (lf 872488965) (lf 3473761) (lf 872488965) (lf 872488965)) (lf 127005338443943) (lf 1695823) (lf 8389501029)) (node (node (lf 918828892453707908) (lf 1179664) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702671) (lf 1540282755446358038) (lf 8523849851)) (node (node (lf 117110136348821) (lf 139652204838996) (lf 117110136348821) (lf 117110136348821)) (lf 12416508055) (lf 68725718491165) (lf 3195139)) (node (lf 88521223397525) (lf 8523341883) (lf 123710025179297) (lf 3391789))) (node (node (node (lf 13221666949) (lf 3260781) (lf 13221666949) (lf 13221666949)) (lf 128104984289447) (lf 16040714439) (lf 7449927759)) (node (node (lf 7674638256168252850312) (lf 126454038577176) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 26941055115281) (lf 999917878962077846) (lf 68726792364093)) (node (node (lf 10268893319) (lf 136354877866086) (lf 10268893319) (lf 10268893319)) (lf 101716973658265) (lf 123709890863261) (lf 3326217)) (node (lf 6375530511) (lf 55531042021381) (lf 194620404039779) (lf 3350935))) (node (node (node (lf 13355835527) (lf 3506547) (lf 13355835527) (lf 13355835527)) (lf 1417261) (lf 123159329734800) (lf 202317522370640)) (node (node (lf 15944596496403) (lf 1376296) (lf 15944596496403) (lf 15944596496403)) (lf 3959840787) (lf 1117015867454554264) (lf 1153060609606779068)) (node (lf 119307817394327) (lf 12550824091) (lf 69825498701903) (lf 3473689)) (node (lf 55528357437477) (lf 127008023109831) (lf 1062977070778040516) (lf 3342663))) (node (node (node (lf 84122371432581) (lf 3416479) (lf 84122371432581) (lf 84122371432581)) (lf 15906349229) (lf 1531274456545771588) (lf 1859763)) (node (node (lf 83417800140907063963435012) (lf 138550545711156) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11363464594523139899412) (lf 1810525) (lf 140203773386943)) (node (lf 6107144219) (lf 68723570810925) (lf 140202699579599) (lf 3211559)) (node (lf 99517413499013) (lf 7315529805) (lf 128108608413863) (lf 3490133)))) (node (node (node (node (lf 4630618117) (lf 3309923) (lf 4630618117) (lf 4630618117)) (lf 127005338427527) (lf 5436465167) (lf 8389500973)) (node (node (lf 113261375774854) (lf 125353990062096) (lf 113261375774854) (lf 113261375774854)) (lf 16040452263) (lf 119311441748167) (lf 8523833403)) (node (node (lf 7822230218758660702340) (lf 136353804124246) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12819161239) (lf 105181121517887267174711324) (lf 3260675)) (node (lf 121506840682645) (lf 17114325179) (lf 141302345474265) (lf 3375413))) (node (node (node (lf 1006706695) (lf 3285391) (lf 1006706695) (lf 1006706695)) (lf 8560118009301034123428) (lf 16040714383) (lf 69826438291535)) (node (node (lf 3422724115) (lf 92369446043676) (lf 3422724115) (lf 3422724115)) (lf 401449) (lf 119311441764505) (lf 14020088513050138345532)) (node (node (lf 14429642887) (lf 139654620758136) (lf 14429642887) (lf 14429642887)) (lf 1116994424494424216) (lf 139103053717661) (lf 3293455)) (node (lf 1288081174635429902) (lf 117111747289221) (lf 59930162520133) (lf 3473729))) (node (node (node (lf 7305658333200028598407) (lf 3424633) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094009381) (lf 5704933395) (lf 202317387923504)) (node (node (lf 46731190509587) (lf 125355600674856) (lf 46731190509587) (lf 46731190509587)) (lf 12148170899) (lf 8255152219) (lf 69826438225983)) (node (lf 119309428007061) (lf 4094124085) (lf 6376087639) (lf 3293467)) (node (lf 29140078338053) (lf 126457663250566) (lf 1892455) (lf 3260747))) (node (node (node (lf 684626317392527492) (lf 3539325) (lf 684626317392527492) (lf 684626317392527492)) (lf 3288719399) (lf 1531274456545656852) (lf 3080313)) (node (node (lf 117108257235091) (lf 1835104) (lf 117108257235091) (lf 117108257235091)) (lf 101716973625493) (lf 68725718605909) (lf 1153061708313116862)) (node (lf 102265051635858) (lf 103916399665309) (lf 1843297) (lf 3375401)) (node (lf 810742502202318980) (lf 5167947789) (lf 1071984270166999206) (lf 3424599))))) (node (node (node (node (node (lf 155655) (lf 3277149) (lf 155655) (lf 155655)) (lf 25841275035655) (lf 15906513101) (lf 128108608659625)) (node (node (lf 86321394720901) (lf 3473791) (lf 86321394720901) (lf 86321394720901)) (lf 3154436111) (lf 990910679573217476) (lf 141303956185273)) (node (node (lf 99516339658901) (lf 2080894) (lf 99516339658901) (lf 99516339658901)) (lf 846776247694688404) (lf 53332555767837) (lf 141304224751841)) (node (lf 33537051025429) (lf 139100905971869) (lf 193520556818512) (lf 3522857))) (node (node (node (lf 10000343173) (lf 3506533) (lf 10000343173) (lf 10000343173)) (lf 10920688686960707141640) (lf 7449731087) (lf 139104127590573)) (node (node (lf 114909770817679) (lf 92369177608216) (lf 114909770817679) (lf 114909770817679)) (lf 1450033) (lf 122609976631495) (lf 17114816731)) (node (node (lf 1677910023) (lf 136354475212896) (lf 1677910023) (lf 1677910023)) (lf 104465551376534) (lf 139103053766869) (lf 3449251)) (node (lf 8117414157133615939732) (lf 175926021685296) (lf 8302034753247350751392) (lf 3522869))) (node (node (node (lf 2617434119) (lf 3457393) (lf 2617434119) (lf 2617434119)) (lf 385069) (lf 6510223377) (lf 131407143362735)) (node (node (lf 12013707411) (lf 123155772080156) (lf 12013707411) (lf 12013707411)) (lf 97318457409704) (lf 123709622493337) (lf 139105067180253)) (node (lf 1261021641035644936) (lf 4228341811) (lf 1826911) (lf 3178773)) (node (lf 123705863905425) (lf 125358017388676) (lf 1603340847750594596) (lf 3227973))) (node (node (node (lf 22541666230281) (lf 3187075) (lf 22541666230281) (lf 22541666230281)) (lf 11879686309) (lf 14295916691) (lf 811059)) (node (node (lf 29138736029701) (lf 1474612) (lf 29138736029701) (lf 29138736029701)) (lf 33538661834789) (lf 14967087323) (lf 141304358985967)) (node (lf 7969714099905612644488) (lf 4094074925) (lf 8523604047) (lf 3522847)) (node (lf 10773348927599370608644) (lf 1695949) (lf 1612349146651181094) (lf 3244369)))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (lf 1324114368224616454) (lf 15906611405) (lf 128108541542568)) (node (node (lf 95118293049477) (lf 85771570872336) (lf 95118293049477) (lf 95118293049477)) (lf 91277957943850287122137102) (lf 990910679573102740) (lf 140754200232120)) (node (node (lf 117110136316053) (lf 126458065109076) (lf 117110136316053) (lf 117110136316053)) (lf 12416606359) (lf 68725718556749) (lf 141304157634784)) (node (lf 10478020865789331144716) (lf 1135011022429847708) (lf 123710025212065) (lf 3260715))) (node (node (node (lf 11074117765) (lf 3424615) (lf 11074117765) (lf 11074117765)) (lf 1333091880732491784) (lf 16040730831) (lf 138554371571884)) (node (node (lf 7674566190327676371080) (lf 117657945423896) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288719377) (lf 999917878962176198) (lf 68727732019293)) (node (node (lf 5838659591) (lf 136354743648356) (lf 5838659591) (lf 5838659591)) (lf 12416524441) (lf 139103322218709) (lf 3178761)) (node (lf 4228079639) (lf 21475328048) (lf 9445746396616225063072) (lf 3195197))) (node (node (node (lf 11208302727) (lf 3359091) (lf 11208302727) (lf 11208302727)) (lf 1532077) (lf 123159329751244) (lf 7449976913)) (node (node (lf 14161240211) (lf 138548935098396) (lf 14161240211) (lf 14161240211)) (lf 1466419) (lf 1008925627905638552) (lf 139104127525053)) (node (lf 153933305774088) (lf 16845873339) (lf 53332690001999) (lf 3375385)) (node (lf 123156108083344) (lf 56630687883271) (lf 130307766132901) (lf 3211591))) (node (node (node (lf 84122371432583) (lf 3342715) (lf 84122371432583) (lf 84122371432583)) (lf 11611185293) (lf 981902380739747986) (lf 2056403)) (node (node (lf 46731190509573) (lf 125356405981236) (lf 46731190509573) (lf 46731190509573)) (lf 1387141674136125476) (lf 14698569883) (lf 141304358756543)) (node (lf 7969822190145161560200) (lf 8389107757) (lf 140202833862871) (lf 3260709)) (node (lf 99517145063557) (lf 1679437) (lf 128108608643239) (lf 3391829)))) (node (node (node (node (lf 1409359877) (lf 3490145) (lf 1409359877) (lf 1409359877)) (lf 11342766215) (lf 5436465223) (lf 7315693645)) (node (node (lf 3154255887) (lf 116557896908816) (lf 3154255887) (lf 3154255887)) (lf 16040468655) (lf 1540278906820018198) (lf 8389615707)) (node (node (lf 117110136283269) (lf 123159664394326) (lf 117110136283269) (lf 117110136283269)) (lf 12819259559) (lf 105180088500219139439820828) (lf 3219847)) (node (lf 88521223397517) (lf 516143) (lf 141302345490641) (lf 3522863))) (node (node (node (lf 13221798021) (lf 3309933) (lf 13221798021) (lf 13221798021)) (lf 101716168335497) (lf 13893165199) (lf 7449927727)) (node (node (lf 7674638256168252833928) (lf 136349643374616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288702993) (lf 999917328870719638) (lf 1711436586065690716)) (node (node (lf 118207768879239) (lf 138553901154406) (lf 118207768879239) (lf 118207768879239)) (lf 136901614280873) (lf 139103322218653) (lf 3178765)) (node (lf 6375858199) (lf 1459212463857246212) (lf 15504023779) (lf 3375425))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (lf 3288703013) (lf 1728595) (lf 202317522370608)) (node (node (lf 29138736029715) (lf 116559507521576) (lf 29138736029715) (lf 29138736029715)) (lf 1378133375302656018) (lf 1794139) (lf 1139548160517701820)) (node (lf 119307280507017) (lf 16845856923) (lf 6510338127) (lf 3490073)) (node (lf 29139809902597) (lf 127007486173319) (lf 1062977070778040484) (lf 3162443))) (node (node (node (lf 92918464454789) (lf 3441021) (lf 92918464454789) (lf 92918464454789)) (lf 15906218125) (lf 1531274456545771540) (lf 1728691)) (node (node (lf 83418980840616371454885892) (lf 139650057355316) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1387141674136010772) (lf 53332555817045) (lf 1153061709118554334)) (node (lf 10404369013426366930962) (lf 68723570810909) (lf 1008928926708973774) (lf 3227943)) (node (lf 125906229502117) (lf 5436448781) (lf 127008828350631) (lf 3539285)))) (node (node (node (node (lf 2483200005) (lf 3375461) (lf 2483200005) (lf 2483200005)) (lf 15503515783) (lf 6375989319) (lf 68726792429645)) (node (node (lf 44531361898505) (lf 126453501706256) (lf 44531361898505) (lf 44531361898505)) (lf 12819226767) (lf 119311441748119) (lf 13946306041455445753914)) (node (node (lf 7822230220957683957892) (lf 138552827412566) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 104465954128038) (lf 105181121531399715324264476) (lf 3293443)) (node (lf 121506840682637) (lf 17114325167) (lf 123709890961569) (lf 3391797))) (node (node (node (lf 1543577607) (lf 3342703) (lf 1543577607) (lf 1543577607)) (lf 8560081976655523119240) (lf 1712209) (lf 69826438291503)) (node (node (lf 3422740499) (lf 98966515908636) (lf 3422740499) (lf 3422740499)) (lf 3288670225) (lf 136904298930391) (lf 1711436585126035516)) (node (node (lf 963853893275631750) (lf 139654889193596) (lf 963853893275631750) (lf 963853893275631750)) (lf 4228358203) (lf 139103053652125) (lf 3326223)) (node (lf 1288081174635397134) (lf 125907840311429) (lf 59930162520101) (lf 3506497))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (lf 3020201997) (lf 6107619411) (lf 1007715)) (node (node (lf 46732801122323) (lf 126455112319016) (lf 46732801122323) (lf 46732801122323)) (lf 1532083) (lf 6241869851) (lf 1720444884832075870)) (node (lf 119307817394313) (lf 4094124061) (lf 8523604059) (lf 3326235)) (node (lf 55528894341157) (lf 647245) (lf 61029808365639) (lf 3293515))) (node (node (node (lf 756688309476966532) (lf 3359103) (lf 756688309476966532) (lf 756688309476966532)) (lf 4228259887) (lf 121510599237843) (lf 3080313)) (node (node (lf 99516339626131) (lf 1867876) (lf 99516339626131) (lf 99516339626131)) (lf 103915996881045) (lf 51133398294557) (lf 1148555359906676926)) (node (lf 119857237680274) (lf 139100906021045) (lf 53332690051153) (lf 3408169)) (node (lf 1026919682631073957) (lf 7315628109) (lf 1044962122311188646) (lf 3473751))))) (node (node (node (node (node (lf 141838207991812) (lf 3293533) (lf 141838207991812) (lf 141838207991812)) (lf 56628003282983) (lf 14832738501) (lf 136904835915945)) (node (node (lf 95117487743109) (lf 3506559) (lf 95117487743109) (lf 95117487743109)) (lf 7449468967) (lf 990910679573217428) (lf 141303956054201)) (node (node (lf 117108525703317) (lf 117661971955796) (lf 117108525703317) (lf 117108525703317)) (lf 846777897163456660) (lf 68725987057741) (lf 141304291885304)) (node (lf 51129237069845) (lf 139100905906333) (lf 193520556802128) (lf 3162411))) (node (node (node (lf 11074084997) (lf 3539301) (lf 11074084997) (lf 11074084997)) (lf 1333091880732508196) (lf 100949364644900102929432590) (lf 130307497500845)) (node (node (lf 97316510998665) (lf 98966247473176) (lf 97316510998665) (lf 97316510998665)) (lf 3288719401) (lf 122609976631447) (lf 17114816699)) (node (node (lf 5838675991) (lf 138553498501216) (lf 5838675991) (lf 5838675991)) (lf 12416622761) (lf 121510733455517) (lf 3514795)) (node (lf 8117414157133615939724) (lf 21475344444) (lf 9445746397716005191840) (lf 3359035))) (node (node (node (lf 4764917767) (lf 3482023) (lf 4764917767) (lf 4764917767)) (lf 483375) (lf 12396644407632502292496) (lf 140203773255855)) (node (node (lf 14161191059) (lf 125354795368476) (lf 14161191059) (lf 14161191059)) (lf 97318457409680) (lf 136903762026649) (lf 139105067180221)) (node (lf 153933305790484) (lf 94905178124558541550665754) (lf 53332690034775) (lf 3227925)) (node (lf 88521156264080) (lf 1630279) (lf 1603336999258325028) (lf 3293509))) (node (node (node (lf 9739988966106397196292) (lf 3219847) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12685025453) (lf 14698602707) (lf 679987)) (node (node (lf 46730922074117) (lf 116560312827956) (lf 46730922074117) (lf 46730922074117)) (lf 33538661834773) (lf 16846135515) (lf 141304358985919)) (node (lf 7969822190145161576596) (lf 4094074909) (lf 123710025195735) (lf 3178789)) (node (lf 99517413531813) (lf 1794253) (lf 1612345298024710182) (lf 3293521)))) (node (node (node (node (lf 9798992004) (lf 3408225) (lf 9798992004) (lf 9798992004)) (lf 1324114368627269638) (lf 15906480269) (lf 136355080077480)) (node (node (lf 112710479093893) (lf 92368640737296) (lf 112710479093893) (lf 112710479093893)) (lf 11879702695) (lf 1761367) (lf 136904768684216)) (node (node (lf 99516339626117) (lf 136353669906516) (lf 99516339626117) (lf 99516339626117)) (lf 12819308711) (lf 51132995575837) (lf 3162371)) (node (lf 10478164998020038606868) (lf 1564735) (lf 123710025179345) (lf 3309867))) (node (node (node (lf 13221601413) (lf 3457383) (lf 13221601413) (lf 13221601413)) (lf 101716168335525) (lf 14027448463) (lf 1957999)) (node (node (lf 7674638247921714299016) (lf 123155503644696) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 401455) (lf 999917878962176150) (lf 68727732019261)) (node (node (lf 10268893331) (lf 138553766936676) (lf 10268893331) (lf 10268893331)) (lf 16711622825) (lf 123709890928797) (lf 3211529)) (node (lf 6375858203) (lf 1613893) (lf 1859683) (lf 3277117))) (node (node (node (lf 13355786375) (lf 3391859) (lf 13355786375) (lf 13355786375)) (lf 1532079) (lf 114912791199888) (lf 7449976881)) (node (node (lf 7748434236364146507923) (lf 139648446742556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959857203) (lf 1117012018962530456) (lf 1153060609606910172)) (node (lf 88520954929301) (lf 12819325083) (lf 69825498701911) (lf 3408153)) (node (lf 1351717) (lf 1468220762757849094) (lf 128108474179749) (lf 3227975))) (node (node (node (lf 92918464454791) (lf 3375485) (lf 92918464454791) (lf 92918464454791)) (lf 15906218149) (lf 1744981) (lf 2056371)) (node (node (lf 46732801187861) (lf 126455917625396) (lf 46732801187861) (lf 46732801187861)) (lf 1387141674136125460) (lf 16846119067) (lf 140204578824415)) (node (lf 1946378259) (lf 8389107741) (lf 140202833862863) (lf 3309861)) (node (lf 125906229469349) (lf 5436448837) (lf 131407277777095) (lf 3424597)))) (node (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (lf 15503532199) (lf 6376005711) (lf 7315693613)) (node (node (lf 9961593105863934074886) (lf 117657408552976) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12819226791) (lf 1540282755446259734) (lf 8389615675)) (node (node (lf 6641530511650192507012) (lf 125358687682646) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819259543) (lf 105181121531399715726983196) (lf 3227907)) (node (lf 103914654638235) (lf 8523341871) (lf 141302345490593) (lf 3227955))) (node (node (node (lf 7231862348606289805445) (lf 3342701) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128104447402121) (lf 16040845519) (lf 8523735119)) (node (node (lf 1204243) (lf 138548666662936) (lf 1204243) (lf 1204243)) (lf 401453) (lf 123709622509781) (lf 1711436586065690684)) (node (node (lf 14429659287) (lf 139653412798566) (lf 14429659287) (lf 14429659287)) (lf 136901614280857) (lf 139103053717709) (lf 3244301)) (node (lf 1288063580033433614) (lf 1459221259950268420) (lf 15436906723) (lf 3408193))) (node (node (node (lf 13355901063) (lf 3375481) (lf 13355901063) (lf 13355901063)) (lf 4094042157) (lf 5839167571) (lf 1657385143260282928)) (node (node (lf 46730922074131) (lf 117659019165736) (lf 46730922074131) (lf 46730922074131)) (lf 1482931) (lf 6376104027) (lf 1153060608667254972)) (node (lf 101715631349909) (lf 9224227824150620029082) (lf 8523620447) (lf 3522841)) (node (lf 55528894308389) (lf 127008023044231) (lf 1044961022799544484) (lf 3195211))) (node (node (node (lf 92919001325701) (lf 3473789) (lf 92919001325701) (lf 92919001325701)) (lf 8707709976289488437388) (lf 1531270608053633044) (lf 137454121795762)) (node (node (lf 86321931657363) (lf 1736788) (lf 86321931657363) (lf 86321931657363)) (lf 103916265447589) (lf 68725987057755) (lf 1153061709118554302)) (node (lf 102814874558611) (lf 68723570745373) (lf 1144037465621479630) (lf 3309863)) (node (lf 125905692565637) (lf 6241755205) (lf 131407143297191) (lf 3359063)))) (node (node (node (node (lf 4630683653) (lf 3391845) (lf 4630683653) (lf 4630683653)) (lf 1035923583082487942) (lf 7449731143) (lf 68726792429613)) (node (node (lf 10035389090457605750796) (lf 138548129792016) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 16040583343) (lf 122610110881991) (lf 17114833147)) (node (node (lf 1237015) (lf 139652339056726) (lf 1237015) (lf 1237015)) (lf 104465954128022) (lf 123709890978005) (lf 3326211)) (node (lf 121508719730829) (lf 139650796044462) (lf 123709622460577) (lf 3424565))) (node (node (node (lf 2617319431) (lf 3375473) (lf 2617319431) (lf 2617319431)) (lf 8560118005452542083208) (lf 6510223439) (lf 13503584176538181550126)) (node (node (lf 82814444134824463330082835) (lf 1277980) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 401425) (lf 123709622509721) (lf 141304224768237)) (node (lf 1253401) (lf 4094124083) (lf 9298167940976811344076) (lf 3522833)) (node (lf 88521223381137) (lf 125908377182341) (lf 55531981545509) (lf 3522881))) (node (node (node (lf 13745036271623) (lf 3473785) (lf 13745036271623) (lf 13745036271623)) (lf 7315234853) (lf 5839151123) (lf 1007699)) (node (node (lf 15944596496389) (lf 136350717116456) (lf 15944596496389) (lf 15944596496389)) (lf 1466515) (lf 6376087635) (lf 1720444884832075838)) (node (lf 119309428072601) (lf 8389107771) (lf 69825364418639) (lf 3391773)) (node (lf 55528894275589) (lf 745549) (lf 56631493189671) (lf 3342667))) (node (node (node (lf 756688309946753158) (lf 3383707) (lf 756688309946753158) (lf 756688309946753158)) (lf 3288719375) (lf 119311307530437) (lf 3080313)) (node (node (lf 117108525670547) (lf 1884262) (lf 117108525670547) (lf 117108525670547)) (lf 846777897163571364) (lf 68725718605853) (lf 141304359002361)) (node (lf 119859250954395) (lf 139100906021021) (lf 1585320401457348688) (lf 3424553)) (node (lf 1026915284316102788) (lf 6241755149) (lf 1071984270166769830) (lf 3490135))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24fe1e4854d0921 0xd9c36a853b1195 0x2174408494186b2 0xc1a4a2c7511287) (w 0x7ce08781f30702 0xc1a4a3c2d7063d 0x1b824a4c10f03da 0x115c249494b8d26)) (q (w 0x9ac13681a0929b 0x1ad432f8472929f 0x254e32f86e092a3 0x21044aac873103d) (w 0x25662a8849692af 0x12b24adc0e905dd 0x21fc3fb495d8ae6 0x2586439887092bf))) (q (q (w 0x160435a8963901e 0x259e30e850712cb 0x25a620584070351 0x25ae0308063000d) (w 0x1b7a4b6c6730bf5 0x19b437a496f8c62 0x64c061817a92e3 0x6ac1a581808327)) (q (w 0x257c3a649738346 0x124a4bbc49312eb 0x3fc00749798cce 0x1214243803312f7) (w 0x1b3c336848692fb 0x260634f86ce92ff 0x3a4c1c45708e9 0x261e07c89858212)))) (q (q (q (w 0x21bc4c4c87f10f9 0x158c35c86e11317 0x2584420498d8d26 0x264632986b5131f) (w 0x25624c9c0e105dd 0x1bfc4c04959824e 0x265e2d885e2932b 0x24044ccc4c711ed)) (q (w 0x23ea4cec8a91337 0x2686480899f8992 0x21cc3af49a39152 0x21f443f88568ebf) (w 0x43424349a58cfe 0x1fdc43f87ea934f 0x26ae43987b69353 0x20ca4d6c8670fad))) (q (q (w 0x1a7c36948339076 0x26c643f880c935f 0x26d62c289b390fa 0x2136395884d0cd1) (w 0x1c0434f83830da5 0x23ec26288f6936f 0x26ee37f86889373 0x23e24dec85d0f3d)) (q (w 0x1ff24dfc8fb097e 0x1fb24e0c82f108e 0x271640789c390e6 0x20524d8c9b10fed) (w 0x27263de89c7902e 0x26ac3ce49cb8b0a 0x273e42e87ee939b 0x1b424e8c65f0db9))))) (q (q (q (q (w 0x21fc3da49d38d3e 0x275e38089ae93ab 0x21ba4ecc6a306ad 0x26f417a49db90fe) (w 0x9424eec3a30f72 0x43446049df83ce 0x184436a49e1917a 0x1bfc48249e389e6)) (q (w 0x23924f3c90313cb 0x27ae47b89e9821a 0x20a44f6c87f107d 0x27c633786d093df) (w 0x27ce47a810d1225 0x205433f872710c1 0x27de406858493eb 0xf8c3c7880b0fb9))) (q (q (w 0xb6c18049f98492 0x3a4fec10113f7 0x79c18349ff8202 0x280e1c7831e9403) (w 0x1e4612487210f21 0x28163ce887310b1 0xc8a503c461090d 0x85402d4a09842a)) (q (w 0x283633285c69417 0xeaa507c3850da5 0x41c4734a11871e 0x121a4f0c9e1020a) (w 0x14e41f54a138a76 0x27241d54a158a4e 0x6c60d981b10b0a 0x6ce194832d11a1)))) (q (q (q (w 0x94250bc32d1175 0x21cc3ce4a1984ca 0x1fcc40b87a29437 0x11dc50fc2f1143b) (w 0x240426088f89443 0x208c42387f09447 0x161a512c5c708ee 0x85c2ff4a27938a)) (q (w 0x28ae1c283009453 0x942516c2110645 0x275443e4a2f8736 0xeb2518c3ab13ab) (w 0x289c23d4a33939a 0x28d640b87f2944f 0x1b4a51bc6ff0d15 0x184436b4a398b2e))) (q (q (w 0x28f642e885a9477 0x290633e8a3f8f72 0x270c42c4a438756 0x291e33f8477148b) (w 0x20a2524c1c102c9 0x1a643704a4b90fe 0x293e33a8320949b 0xfaa528c6a109e1)) (q (w 0x199c23b4a538a52 0x1e3e3c7824894ab 0x1b7c4f6c9ed10f9 0x296629a8a0e94af) (w 0x139452dc40707d5 0x29762d585ad0862 0x5e6235817909e1 0xbc2235ca450cf5)))))) (q (q (q (q (q (w 0x27544b74a5f8cc2 0x298e285819094c3 0x3a515c2d71455 0x23e2532c133025e) (w 0xc4c2574a6787a6 0x21d2534c68f08c2 0x28544be4a6b937a 0x29b642e8874942b)) (q (w 0x1a4417a8a6b0d71 0xc2c469867703ae 0x27fa537c375065e 0x29ce4728a71822a) (w 0x122447e80d114de 0x103420389030ba6 0x13cc27283eb0a6e 0x118450a88bf0d1e))) (q (q (w 0x29be2858a6e94eb 0x75c15d8a3305e9 0x8bc13b825094ef 0x29dc46982130462) (w 0x240c35186c306ce 0x102420588fd14de 0x19dc27583eb0772 0x3c08080c511ca)) (q (w 0x121c24280d10066 0x29a450a88bf14ea 0x23dc230868f0d12 0x17d42f9805907b2) (w 0x1b0e37e87088463 0x1ada50ac2bb0759 0xcac4534a699316 0xcc44554a6f8662)))) (q (q (q (w 0x29e607b800e94eb 0x26ac4384a7b8206 0x1df253ec3a71357 0xeb253fc79d10e6) (w 0x40c0b64a81857e 0x1dfc42e87b89507 0xaec11383ad150b 0x2a26204862c950f)) (q (w 0x3a545c32b0d1d 0x12bc0198a8d8182 0x139c2758485090e 0x26b441c44eb88c2) (w 0xdbc1d649ad87c6 0x1fee42e87fa951f 0xd9c1d64a919106 0x2a561cc83aa9527))) (q (q (w 0x1bd254bc30f0df5 0x215438b4a998d3e 0x2a76003878b1537 0x174c2eb826f0c59) (w 0x9a41378242953f 0xe0c1284aa18c5a 0x2a9642e877e9547 0xc04551c37d1545)) (q (w 0x1c54d87d8954f 0xd443544a9b87c6 0x2aa616f8677063e 0xc0a555c9630d71) (w 0xefc54f4aad93be 0x2ac643886b6955f 0x1712559c8550fb1 0xb5c1814ab58cba))))) (q (q (q (q (w 0x2ae62a78490956f 0x94255dc3590601 0x294a1bfc37f070e 0xa6404d4a538a7a) (w 0x2afe0eb85c6957b 0x1614560c9b30dc1 0x1c7a561c3990aae 0xb6c067471f8e42)) (q (w 0x1cd443287d48e43 0x9a4544473587c6 0x7bc2ea82430bae 0x198c2e14ac5866a) (w 0x1c8c3f6881f08e6 0x2b1e07e800e903f 0xb5c1808ac9821e 0xdbc4538a6f1146))) (q (q (w 0x19da565c35906d2 0x205c3ff4acd85ba 0x2b3e40685808fff 0x1fdc2484ad18a06) (w 0x2b4622b8ad10e56 0x28aa4fdc0fd13f5 0x1a443704ad381fa 0x2b5e0eb822695ab)) (q (w 0x28aa56cc2dd04a1 0x1cac5674adb821e 0x2b762488acf8fee 0x19da56fc6930d69) (w 0x3bc23a4ae18d42 0x13343444ae38a0a 0x258e4b1858695cb 0x1a24345849f152d)))) (q (q (q (w 0x16044e483a695cf 0x2bae4e2858095d3 0x1ae2576c49f0d11 0x27341d34aef94fa) (w 0x1602579c2ef15e3 0x2b3c4ac4aab9556 0xf642188a9695eb 0x1bd254bc0590d16)) (q (w 0x2b9c54b4aed95da 0x2b9e25c8688952f 0x2a5a57bc2bb0755 0x94254bc5f70be6) (w 0x26ac35b4af98d4e 0x2bf61b483ad15f7 0x161257fc2bb0455 0x205436e86b70c9a))) (q (q (w 0x1c8c393887d10e2 0x1ed43db87bd0e56 0xaec4694b018d26 0x2c04582c3ad1607) (w 0x1ada580c8e506d2 0x2c261b48b078c36 0x2ac2580c54f1601 0xcac5804ab18e46)) (q (w 0x2c0610b890511f2 0x23da3abc7290ead 0x2c062f98b0115ce 0x2c2e15d861315f9) (w 0x52a580ca971601 0x11142c24b0d823e 0x17cc580868a961f 0x2c4607188bc9603))))))) (q (q (q (q (q (q (w 0x11ec589c9cf10e9 0x175c30883af0d6a 0x197c23a4b158baa 0x21d43f98b178d72) (w 0x1e7c3d187250e4e 0x1c6438b80068f3f 0x75c58a89309633 0xbbc17a8661039e)) (q (w 0x2c5628183690f3e 0x199c39287ef08e9 0x1e7c35c82ef10ea 0x17cc58a88e29637) (w 0x3a454b82170bea 0x2ae258acb011152 0x2c7622b84751352 0x1fb4178866708e9))) (q (q (w 0xda458d4b1f8f3a 0x22a407485031637 0x2c0658a86931602 0x170a58ac6130d69) (w 0x2b3c55c4b218c26 0x153c5684b238a9e 0x2c9630988fc95a3 0x1a2c593c32b11c9)) (q (w 0x2c062f98b011653 0x51a58dc0e91635 0xfe435a4b2b823e 0x3c07e88be965b) (w 0xb5c18082ff0062 0x86456c831e965f 0xf0c1f38aa89663 0x174c2ea8035001e)))) (q (q (q (w 0x2cce16b82fe9553 0x250e2c389430efd 0x2cc416e83510ced 0x1e1259ac21904a2) (w 0x84c12847858e52 0x1aac2bd87088427 0x2aa259bc6d91602 0x2aa634784a30936)) (q (w 0x23f23d2c7290f49 0x2a741244b398766 0x2cee0fa8b32953b 0xa459ec4090785) (w 0x7bc56285d50bae 0x1641958aa8958b 0x2cfe1958ab69553 0x19422289430449))) (q (q (w 0x2bc46988930576 0x944112c299051e 0x102c33b8aa90d4e 0x1f423482db0802) (w 0x7bc0fa800f0786 0x174c2ea8035039e 0x892147c0590406 0x18b4128840f080a)) (q (w 0x19dc48282030d4e 0x3c03e846905b6 0x1640e781f503f2 0xcc59f42258d56) (w 0x8942eb84090786 0x896355828f158a 0x175a147c0e9163d 0xa3c23d81cf075e))))) (q (q (q (q (w 0xbba147c0e90fda 0x3a433082998f3e 0x23943cfcb1b06d2 0x140c3cf49438a06) (w 0x2cdc11289429553 0x11bc45485f50be6 0x1e7c45442258a06 0x1e2c12449438a06)) (q (w 0x2c6e5898474958b 0xcac5974b418d6a 0x21d435e835906de 0x2a6a3f7c7ef0e4a) (w 0x51c2c3803d087e 0x1c8c3a7880f029a 0x116422d86b510e2 0x11d459c83b10cbe))) (q (q (w 0x184c28187ef08f6 0x85c46947ef91fa 0x1fbe02c87ee965f 0x23925a1c65d0b85) (w 0x1f641f147ef8fde 0x8943f788a8968b 0xdec12847ef9286 0x26ac35e4b478702)) (q (w 0x19bc1a68aac9693 0x2d2e32f86b8955b 0x1c8c3f6887108e6 0x1954144863e969b) (w 0x1c8c3db88410756 0xf8c34a86b510e2 0x1c5441c843f0882 0x1c5c38c87d90e26)))) (q (q (q (w 0x211642388448e2b 0x161c32d8b4f9026 0xe3c2a286fc96a3 0x1ad41d585810d22) (w 0x1c9443887b91022 0x8ac3be877f0e46 0xaec5a8871512d6 0x80c2ed88d3164a)) (q (w 0x17dc10b89050a06 0x8943f78b3701ae 0x1bfc49842259152 0x1a7c5764715925e) (w 0x17dc2f989051206 0x21cc3a747ef93ce 0x9ac0fd49e78f3a 0x101c36b82f715db))) (q (q (w 0x2cde2e980350786 0x2d4e17b826b03f9 0x1a8c5aac21904a1 0x1a2c137830b0cee) (w 0x1c8c58f8b2696af 0x38c15d82270efa 0x1b5c2798a53117e 0x234c5ab8b3716a6)) (q (w 0x1a24345849b045e 0x11bc2fa85f30406 0x2cde0e788a907a6 0x23f45abc2bb15ad) (w 0x12ba5acc8d311ca 0x1b642bd83130aee 0x1a841e982250fde 0xc2c34385f50cee)))))) (q (q (q (q (q (w 0x38c45f4b5b966e 0x1fb4529847516bb 0xaec113877d10e6 0x2d4c36a84f311a6) (w 0x11a400780350ba6 0x1645ad84550cda 0x8bc1e985f50be6 0x294e10188a9039e)) (q (w 0x1efc32d87291095 0x188c19581fc8e53 0x9bc33b846707d6 0x8bc1858a530d7e) (w 0x8be59b83d30bea 0x3a41788a7f16b1 0xb5c00788e503ee 0x80c1668b3505be))) (q (q (w 0xe7c18f41f7839e 0x7dc33b86a30432 0xc418041f78db2 0x2cde013807c94a7) (w 0x1a3c251849b03ed 0x22a411287ef045e 0x7de02c85f30bea 0x7da117c26b0601)) (q (w 0x3a417841f7842e 0x2c460748b1096a7 0x224a5adc09b015d 0xcac5994b5f888a) (w 0x2d8e195894696c3 0x11da5b2c6250ba9 0x3a42eb8b67875e 0x2d825b4c8e516b2)))) (q (q (q (w 0x141445f8b69070a 0x1dfc40a89530b02 0x1c94393887d0fda 0x1ee43de872b0e46) (w 0x155c1d587b50f6e 0x80c46982bb0732 0x8943f785f50be6 0x7de10b81f71152)) (q (w 0x1d3a3f7c6610dc1 0x1c3c00348159386 0x7dc4814b698e22 0x1edc1d641f7844a) (w 0xc040188ac6844b 0xb5c1958b4716c2 0x2dae0658676958f 0x1d4c5b6c8470f01))) (q (q (w 0x2dc6093814696df 0x2dce39587f712b1 0x1c443e18b57076d 0x18c09180070e1e) (w 0x5340a3847700c2 0x115c3a6877b0fd6 0x1a3a5bac50101d2 0x14142c04b77899a)) (q (w 0x2dee08f849696f3 0x140c57ac55115e9 0x20540a34b7d878e 0xdbc1d34b7f88ea) (w 0x51c08f8b63071e 0x1ae25c0c74f0f6e 0x21c423a865f06de 0x230c5c087230fda))))) (q (q (q (q (w 0x140c02c8219158e 0x240c5be894311d2 0x2b1a3f6c8a903ee 0x1fb407188c30432) (w 0x1645be894311d2 0x1fb648181f71152 0xa3c58f81d7122d 0x6d42c0428f81d2)) (q (w 0x1edc40781470756 0xaec14787230e9e 0x17d42f9821711ae 0x3a41e38b1d01d2) (w 0xa3c57a891e851f 0x2dd2147c6ff078e 0x80c10b88e316e6 0x250e1e3828f0dfe))) (q (q (w 0x1cb45ba844500d1 0x64003870f0e22 0x11dc2c281230252 0x1fac4068147029a) (w 0x2ae43fb872b0e9a 0xf1c22b89430a9e 0x1c3e14780e90406 0x1c4615d87b51529)) (q (w 0x1ee44a1c85d0ea1 0x2c7e1d58ac7828e 0x51a5bac3990242 0x204439287510362) (w 0x18dc21f84270b0a 0x1c643ec83e30aa6 0x1f845ba896b0e2e 0xaec07487110e56)))) (q (q (q (w 0x1ee454a41b1878e 0x6c40a687510e4a 0x247c10b88d70576 0xa3c28084f50e1e) (w 0x2a520d8c6ff01d2 0x1c44468428f8576 0x2ae43fb82170e56 0xf1c47488f508ae)) (q (w 0x15ec1958b76884f 0x6c4213846f0be6 0x1fb40fb86ff1152 0x109e34f86f68363) (w 0x1c3e2828aeb15c5 0x2b92388c4571571 0x11bc0fb85f30362 0xa3c46941b18af6))) (q (q (w 0x279c17841f78f6a 0x25ac07281d5029a 0x1e2c38c8717000e 0x234c38bc8e50492) (w 0xe5c351825104a6 0x254c09486770726 0x125c22a866708be 0x1cac3fb887d0922)) (q (w 0x17d41e3854f03ee 0x17cc345830b0656 0xc3c21389051152 0x17dc2f9868b0432) (w 0x299c1ec4719842e 0x16438c88f70972 0x1c662f986890362 0x12ba3a8c1b111ed)))))))) (q (q (q (q (q (q (q (w 0xc4c47c878b88c2 0x23e23ecc5f30d1e 0x153c3ec87e18972 0xe5c38b47ed8a8a) (w 0x2ae44a986670726 0x4a409187f710fa 0x20441298b349023 0x1fdc55c849708aa)) (q (w 0x17d41e381f70e56 0x1c5a408c21711a6 0xb9c1c9839706ca 0xeac1d6806101aa) (w 0x1d343da814b028e 0x47c24b87f70e56 0x239446982bb1022 0x2b3238bc217078e))) (q (q (w 0x23e2408c2510d7e 0x1fb434384b90e2e 0x1c5e45487190ea2 0x7de1e38b7303ed) (w 0x7dc3ec84310461 0x85c45487510362 0x1c6437f89050e2e 0x1c5e16b8aa683ef)) (q (w 0x17cc54586870432 0x1d440fb805914e2 0xefc2eb41f78e32 0xd341a486c28e33) (w 0x12e41ec843104a2 0x1a2c347830104d6 0x86419582d7167e 0x17cc02c857b14e2)))) (q (q (q (w 0xe32361c1f70bee 0x23da3ecc273069a 0x21e2361c1b10d86 0xda435b47278e4e) (w 0x21f615d8afc8fdb 0xaec1d68b730f69 0x3940a6496b86d2 0x2b9602c83d8954f)) (q (w 0xbbc575c6610d71 0x1c8c3ce887116eb 0xb341c78af296fb 0x125c4d885849703) (w 0xf1c57a8a669707 0x2bd6166831e94cf 0x240a5c2c3bf0919 0x12e41184b8783ee))) (q (q (w 0x1d440d883d30463 0x1644be88be9713 0x51c0da83a692fb 0x21c4391874f0f6e) (w 0xda427986b91556 0x1b9c354497d92fa 0x19b459a831f049a 0x125447c46e78cde)) (q (w 0x1fdc3ce82ef0cce 0x1d343a7872b0e46 0x1a1c373811f028e 0xda42fa83c712fa) (w 0x2b941f486910cda 0x7dc3a88b871712 0x6a445f47239152 0x3c136826b0192))))) (q (q (q (q (w 0x2be459283bf0baa 0x122c308857b0e12 0x1ae435b84f30cda 0x256447c479d8d22) (w 0x1e74437872b0fee 0x299a395c369078e 0x1b9c343848709e6 0xfa439180d10e56)) (q (w 0x17cc02c866d15ca 0x8643a881f70bea 0x1b9e5c48b871152 0x1c9454f877f16b1) (w 0x1a3c33b87b908fe 0xe3c1878315074e 0x80c2bd87090dfa 0xda43db8b04862b))) (q (q (w 0x1a4418a4723970e 0x1c8c43988710d72 0x7dc2fb85f50be6 0x10c41f287510d86) (w 0x19da391cb8706d2 0xc52392c46505be 0xda4391850b0dce 0x17dc2fa85f3170e)) (q (w 0xf943a886c303ee 0x85c36188e50862 0xc545808902862b 0x8c41ec41f783ee) (w 0x1643a881f70362 0x21e43d18b748363 0x131c537868e83ef 0x8c60d8813f0be6)))) (q (q (q (w 0x2ac059808b0899 0xcc40d84315837e 0x19dc097846c8bef 0x9441a4834d128e) (w 0x86459f830104d6 0xfa4472898705ae 0x17dc34784c107b2 0x6c42fa85f300b2)) (q (w 0x141458e42318462 0x69446680ef0bef 0x244448e853f127a 0x1a8c1a686a706aa) (w 0x1304347453f8af6 0x1b0e0d883310be6 0x2042373c0730159 0x2c2ea8b6508da))) (q (q (w 0xf061e083c3006a 0xb74005846d0ced 0x1afc312825103f6 0x2412391c5d30bae) (w 0x17de45f80ef0bee 0x1cae2798b231209 0x5642fb81810352 0xdc1358a2308ae)) (q (w 0x5640ae800b0cf2 0x17dc5114159849a 0x2cd40ac808d811a 0x1bfc347867902a6) (w 0xcc448183e50782 0x2c2368219078e 0x8c436183d907d2 0x1642f985f50362)))))) (q (q (q (q (q (w 0x14fc046825082b3 0xac0b183190cee 0xae19886790046 0x1b0433b82dd0301) (w 0xdfc53d81a10356 0xac51185f700b2 0x19e4005846d02b2 0x240c1f286ff0d1e)) (q (w 0xf641f483c70662 0x8640d886c300b2 0xae2f985f50462 0x1b52046c177073d) (w 0x19b4126862b0e56 0x29ec04680cf073e 0x288c22b85f706fe 0x299400782df063e))) (q (q (w 0x1bfc1e087230056 0x86417186791206 0xf6434783e907ca 0x85c2fa86c300b2) (w 0xcc42f983c70462 0xcc434789990362 0x17cc34585f30362 0x1a3a015c1b10662)) (q (w 0xcc4015808d898e 0x1dea015c1b10be6 0x3bc14c415990fe 0x2bc417641a986ea) (w 0x125a14cc3690463 0x1b821e0c551159e 0xd4c33b453f8732 0x205c0fb435386aa)))) (q (q (q (w 0x154456e41f78fe6 0xac28183c708ae 0xd2c1c5402b91f2 0x1a9c1cd86fc86ab) (w 0x19e44cd868e8717 0x6c419881b10be6 0xcc4046402b8056 0x17d6198868e811b)) (q (w 0x17cc01585f78982 0xcdc347402b8362 0x1b06135838c8363 0x1b0e36e89ed0ca9) (w 0x1a2a391c6390556 0x2a5c482472b8656 0x1dfe1d7848c8ea3 0x89a3cec6110ca9))) (q (q (w 0x1d4c0a548118f0a 0x8ac3c0c781108e 0x1c0c01588fa90e3 0xeb23a8c751120a) (w 0x1184244497d958e 0x6a628881a89333 0x171229fc5630a7d 0x299e1788a238cca)) (q (w 0x14444c18b130d71 0x1a3a537c37501de 0xf4c2664a978972 0x295e52b8654958f) (w 0x1254567c6630bc5 0x38c288898295cb 0x2c06060811895e3 0x11d258ec6310db9))))) (q (q (q (q (w 0x5cc4fc4b358a22 0x27b432c4b5982e2 0x21744414b878dba 0x2e2e261868c9713) (w 0x2e36125824d073d 0x180c5c7c5b50bf9 0x2c004813c9723 0x2e5632182509727)) (q (w 0xe325cbca6d1041 0x15ac2564b998692 0xb5c5298b609737 0x4e423484b094a7) (w 0x2e7e09c800e973b 0x11d23fbc1590fed 0x224a4d4c94d1352 0x276c4144ba180ca))) (q (q (w 0x16c430985e50d6e 0x144458d86b893b7 0x2e8e07186931637 0x93416c81ff05fd) (w 0x15c02c8320974b 0x2ea60e78306974f 0x6aa5d5c4330c95 0x18f44fc4bad84da)) (q (w 0x16d42fd4baf8c76 0x2ece026816a9763 0x2ed6349863113b5 0x4240b680270605) (w 0x255e4ab8654976f 0x1aea5dcc65d0bc5 0x2082589c4791626 0x2e24416482190ba)))) (q (q (q (w 0x2e1e3498b869713 0x20a2417c847105d 0x184c35b415982b2 0x18bc1e386009053) (w 0x24742b1893c9777 0x12c42f98320977b 0x208e4238822977f 0x211e0b5802502cd)) (q (w 0x1a3a5e0c4f30919 0xd243604bc38c06 0xc7a360c3030602 0xc025e2c38f023e) (w 0x86418e4bc78cde 0x216e536885a9793 0x1a4c536c67b0d72 0x2f364af88569797))) (q (q (w 0x115c5e7c67b0926 0x2f4e548894c97a3 0x1e2a5eac9a51295 0x291423a4bd7896e) (w 0x18c44864a458cf6 0x243422b891897b3 0x28661488a1897b7 0x12225eec04f0bf9)) (q (w 0x5ec2784bdf821a 0x2f8e339830297c3 0x16b25f2c46117bd 0x1c7c0034be7880a) (w 0x2fa62b684b28e3f 0xc825f5c2690bb1 0x20ac2f24bed843a 0x2fc61a4839e97df))))))) (q (q (q (q (q (q (w 0x28ba4c6c3991319 0x144435c4a2f873a 0x2fd60fc830297e7 0xc722d5c43d0b55) (w 0xe7437b8bf78536 0xa5c1904bf98d3e 0x1b8a5fdc2d7128e 0x18c41d48bfd93aa)) (q (w 0x1a8c5fd825097ff 0x300e2d885e49803 0x30164a38bfb17e1 0x115c603c46b1669) (w 0x8be11783029813 0x2ffa605c56d095d 0xe645ff4c0d8576 0xe3c1914bff8ac6))) (q (q (w 0x1952608c203181f 0xd645d44c138c62 0x305631786fc9753 0x26361b785111319) (w 0xea43dfc7c10f7d 0xc7260cc889182f 0x28bc4a34c1b871e 0x307e01681aa983b)) (q (w 0x124a610c5b10bcd 0x308e2b1853f1522 0x9941624c258d26 0xb5c6028300984f) (w 0x30ae34986b89853 0x30b616b8bf91545 0x19da5d1c4571745 0x2408c4c2f818e)))) (q (q (q (w 0x15418e4c31801a 0x30d65c486e29867 0x121a416c85d1059 0x15142d34c378a5a) (w 0x30ee0778b349873 0x1af24d4c4571351 0x1d92393c7f30e4e 0x29a44a547658f82)) (q (w 0x29a62e586ce8fe7 0x290a61ec6930a7d 0xdbc4644c3f8732 0xdbc45f4c41926a) (w 0x2acc3e24c439206 0x18643e2c3b707c6 0xe645184ab38c26 0x158c4a54c45987a))) (q (q (w 0xb413681fe988f 0x2af60288abc9893 0x2f923ecc6c70fb1 0xcac5294be58976) (w 0x1c7638e800694a7 0x1a389c713000d 0x1d0405f40078e36 0x2fe3a180be8e37)) (q (w 0x9223a0c7870491 0x1e3412447438f12 0x98e3c982628493 0xb52146c7950519) (w 0x1e6416a47878f2e 0x1e263d3834685ab 0xf8a1a3c7a9068d 0x1f5c1f1478d8faa))))) (q (q (q (q (w 0x1e563ed83e28f27 0xf8a3cbc7dd07c5 0x206c2d943e38fbe 0x1e6642786688b67) (w 0x19a23d3c8510cd1 0x21a434e466990a6 0x1f56436869c8f53 0x1d8a34ec86b0d39)) (q (w 0x21fc3c4476390fe 0x98e43982628f13 0x1e621a3c873068d 0x21743d3479990e6) (w 0x1d5640b87548f4f 0x1d8238dc8170e35 0x1f0439f47618f82 0x2fe3e080be8e7f))) (q (q (w 0x1f2a146c7c10519 0x21943a047c190ca 0x1e36432878c8e83 0x1eb23b4c8670ed1) (w 0x219c38947ad90ce 0x1d0e43387428e27 0x1cc23c9c8670f25 0x21543a3473190aa)) (q (w 0x1dae42a876a8e8f 0x1f3a3bac8550ee9 0x21543c347cb90aa 0x1db641d876c8f0f) (w 0x922003c83b000d 0x20ec3ca42499076 0x1cee405873a8f2b 0x1d6a3a5c80b0e95)))) (q (q (q (w 0x202c3e3475b9016 0x1f3e40587d08f8f 0x201a3e8c80b0fcd 0x202c38e47d79016) (w 0x1e5e40587968e3b 0x1dc239ec7b30e79 0x1ecc3ae47718f66 0x1de63d987788ebb)) (q (w 0x1ec2399c7b30e65 0x2cc419147b18f66 0x1f6e33282f08f67 0xeb23eec1d714cd) (w 0x75c2e447df9482 0x75c50682ec8fcf 0x14440fb8c3a900f 0xda446641f781de))) (q (q (w 0xb3c54e480b86ce 0xbbc0ea881785a2 0x9c0ff481b85ea 0x201a41dc303045e) (w 0x1712403ca1b12aa 0xeb432e87b712aa 0x213e0eb86131616 0xbb2428cb7d0f6d)) (q (w 0x21d43d288211446 0x75c30986b710f6 0x215610b85fc90a7 0x1b4a42ec6c10639) (w 0x219e315886584e6 0x121c24684090cda 0xb1a434c52d12fe 0xe3418042c78522)))))) (q (q (q (q (q (w 0x21ae33786a7045e 0x21b633e8a0505dd 0x21ce0f782db0605 0xe9a43fca2f063d) (w 0x283633f8a05947e 0xd9c3ef4a678732 0x2cc61b38a669617 0x171c12c83f913f1)) (q (w 0x156c3cb4c4b8b8a 0xafc5214c4d8ac2 0x31460f68302989f 0xdbc45e4c5385ae) (w 0x8540074c5586d2 0x219e43386ce98af 0x219a62cc465001d 0x1a7c62dc4850812))) (q (q (w 0x208c2e24c5d9302 0x1974630c7a118bf 0x184c0eb885305da 0x3196279858098c7) (w 0x213a633c3af0915 0x318a427c2bb06d2 0xeb2429c8530cc2 0xa740554c6386b2)) (q (w 0xc417f4c698522 0x2e965d282d918d7 0x764636c7c30769 0x31be2e285c30f1a) (w 0x31c61838c490355 0x25842e2865d0d69 0x116454d4c7392aa 0x161c21f845b88b6)))) (q (q (q (w 0x23dc28280e308ea 0x89c031803f117e 0x31d630a82bb045a 0x23dc45f80e308f5) (w 0x23da63bc7b71386 0x31dc63cc8bf0a0a 0x1edc4e18c750b82 0x1ef44e387b9154a)) (q (w 0x4c01e845a98eb 0x6444be814d08ea 0x23dc45f80e30a0a 0x31d432d843f0882) (w 0x250c3db89c30ebe 0xeb43dd88450f72 0xd641c288fd0576 0x31d628188f68027))) (q (q (w 0x240c47e86130d7a 0xeb43db89610026 0x289a009c3590576 0x11ea513c50501c6) (w 0x1414071814d102a 0x31de3c2822c902b 0x51c1c7811f16c5 0x31ee3df87570756)) (q (w 0x31f630a844116a1 0x74c141833d13f1 0x8ac1d683ab08b2 0x2db43dc8475045a) (w 0x1d3c3a989431386 0x9bc3154c7f829a 0x320e030845a9903 0x286c4e18a5505dd))))) (q (q (q (q (w 0x321e25c868c990b 0x322610382091539 0x1952645c69f0df1 0x109c3088c8d8c5e) (w 0x7fa647c91313a6 0xbfc180803104de 0x324636b86d30cde 0x324e16c8ba50601)) (q (w 0xf8a64ac5491499 0x1b5264bc43f0882 0x22c182862b0cde 0x32660d58c490112) (w 0x53264dc66d0961 0x278c32d4c9d81be 0x152c2c049e38b0e 0x1eac1bc84f9193f))) (q (q (w 0xcf43c88741192e 0xc9425386769943 0x18bc10185af0dfa 0x74c32a82270b8a) (w 0xe5465044a78c2e 0xe3c651c4a71943 0xaec1d589e3075a 0x15ec38582d70d3e)) (q (w 0x1efc48586ab05c6 0x21644aa88630f0a 0x217c4228861138e 0x3296483890f0d06) (w 0x323c653c2bb187d 0x329415d83ab071e 0x217c42288630f7e 0x2852647c90f0d06)))) (q (q (q (w 0x1efc6478ca586b2 0x323e487868310c6 0x320e23a80631905 0x32a628280e3029a) (w 0x32ae3cb88350c41 0x1c7a656c9b30b01 0x52c07380d7024a 0x217a657c757029a)) (q (w 0x11ca658c68316da 0x15242c04cb389ea 0x89a65bc4f5196b 0x13cc51d4cb9841e) (w 0x32f62c3865b1977 0x51a65fc4f5193d 0x1c7c660c0d70242 0x3316206862a9987))) (q (q (w 0x270c4c4895308e9 0x331e2c0880f101a 0x2c62664c57107d5 0x32bc03180611982) (w 0x1d5c65f8b45192e 0xc12665c441087e 0x278a666c0d1039e 0x218c34f8ccf9996)) (q (w 0x217c4228861138e 0x32f2668cc8f0d06 0x2114668870b1996 0x218c430885f138e) (w 0x3346647857b0d06 0x155c6328ad50da5 0x1ed43de8989138e 0x1c2c49d83990756))))))))) (q (q (q (q (q (q (q (q (w 0x320c63f4ad58af6 0x18fa632c50501c6 0x74c32a85c50b62 0x212c3c888390c2e) (w 0x332c64b8793104e 0x31fe220843f197e 0x320e1bc82490f5d 0x255442283ad094e)) (q (w 0x203c40987bf0f0a 0xe5463f8cd39032 0x10fc2208c650722 0xb5c48d86ab05c6) (w 0xe3c56a869f0db2 0x18406b871e98ff 0x1d5c657814700c6 0x161442583e3036a))) (q (q (w 0x319466989e3197e 0xe441c7869f0d56 0x49465c4c65872a 0x38c51381470b82) (w 0x18cc3ba87ab06f2 0x196c32c8ac50e82 0x255442283ad094e 0x204c3df87570f0a)) (q (w 0x15542c28819101e 0x1eae2808c7c894f 0xe441ca84a718c9 0x1aac171838f18fe) (w 0x2b5434f82d71236 0x333411644a78f56 0x289e5528943029a 0x18465f8cc3192d)))) (q (q (q (w 0x271c4f18a2700c6 0x1eec3de8943108a 0xb5c25383ab0f72 0x333a253cad50d3e) (w 0x1fc44e18845101e 0x2b5434f84a70fea 0x129e6478cd1125a 0x289e29d81131931)) (q (w 0x228256ac89b118e 0x1d22513c8cf144e 0x13e465a4007800e 0x17140ec83b498cb) (w 0x30fc5134c7d8b86 0xdac6504a278442 0xb8c51383ab075a 0x111443187bf0d56))) (q (q (w 0x271c42f8845197a 0xf12513c68310c2 0x10241828c7f806a 0x1b4c36b848b0cde) (w 0x724230853b0226 0x15ec09f870b144e 0xb5c6514a27894e 0x2b541d583ad071e)) (q (w 0x25543df86ab05c6 0x1114431878510b2 0x21844e3869f13c6 0x884341885f108a) (w 0x1aac1718ca095ab 0xdac1d58c8f93c6 0x218c3df8ad5075a 0x21844e38a270d3e))))) (q (q (q (q (w 0x129c341885f108a 0x1024129862a95ab 0xeb436a848b191e 0x72429d81130756) (w 0x1a7c230857b027e 0x271c3df8a2715aa 0x217c422886310c2 0x129e47c84a70d06)) (q (w 0x14ec513c113090d 0x323e20686d295ab 0x240264cc115090d 0x34c38e44a7894e) (w 0x16c431885e29943 0x32d621f85869947 0x32a63d585051952 0x218c65ec7bf0759))) (q (q (w 0x33361ac87de9987 0x161a253c901094e 0x4940a54ccf8882 0x6040d34cd180c2) (w 0x129e15d84a699a7 0x20a266ac5030b0d 0x1e4464b4cd78d26 0x161c34a834319b3)) (q (w 0x161266dc6bd0d6a 0x325c1f186590846 0x197434a8c6e99bb 0x332e665858698df) (w 0x89c2e285b1041d 0x184122861703a6 0x1de43d88caf06f2 0xb8c66584f519ba)))) (q (q (q (w 0x1d5c3c28ca90f56 0x24bc1d683ab067a 0x21844e389c30f7e 0x2114431885912aa) (w 0x332a3d8c68310be 0x21844e387b10a06 0x33723d8c68310c6 0xa243c88cdb09ee)) (q (w 0x19541af836d0882 0x184c1d683ab0cb6 0xaec3d889111216 0x271c4b088630f7e) (w 0x216442f884510c2 0xed23d8c4a70d06 0x32a611685c900c6 0x18fc3c8833d17a9))) (q (q (w 0x32bc14483aa995f 0x31f42d88ca903a6 0x1e343c987c31072 0x1ad427b857d19ba) (w 0x10fc2208c6f1052 0x1efc309865b0caa 0x271c42c896112aa 0x2114431878510c2)) (q (w 0x1ae241cc68310be 0xd8e1b18c6f8d2e 0xaec481883911f9 0x129e25387b108de) (w 0x24023d8c13b173d 0xa0436f44a7894e 0xa04371483984fa 0xb5c1824c7d84fa)))))) (q (q (q (q (q (w 0xed438f87c89953 0x1e1c5624caf803e 0x19942f34787868a 0x336e12b86bc9997) (w 0x337630e83b1103d 0x1ad266fc35f18dd 0x338630e83ef1686 0x179a003c00701e9)) (q (w 0x9ec60140f5808e 0x39c0a64ce38502 0x208c42f4ce580c6 0x16c434085c519cf) (w 0x11ec1d8845a99d3 0x108c2f1445b88ea 0x11407a447b883a 0x33ae3ab886281eb))) (q (q (w 0x170a676c6810296 0x5d40dd4cef8b62 0xfdc1fe85c899e3 0x35c069851a99e7) (w 0x2d143ca8b19100a 0xc1433786d299eb 0xe4c34d86e099ef 0x9f413f81bc99f3)) (q (w 0x33f61fe85c299f7 0x3d267fcceb0d05 0x11842454d018b62 0x6361ae818c9a07) (w 0x1b72682c6110d9d 0x341e2a985850832 0x2132684c393074d 0x1ada2dec6ad0b7a)))) (q (q (q (w 0xd40074b439686 0xd7c1c883a69a17 0x9fe13f8cf09a1b 0x336a678c0d10609) (w 0x1c3437c4cdb84b2 0x764031822c9a1f 0x344e3aa81469a23 0x2dbe0a68b6f0459)) (q (w 0xc9268ac65d1a0d 0x32c41164d17843a 0x1184089848a9963 0x346e1c786e09a33) (w 0x207e1f783f3103d 0x1b7a68ec3950755 0x20bc42f4d1f8d36 0xfcc4a84d218d02))) (q (q (w 0x330454d495187de 0x348e6728cbf19a2 0x12d2692c7cb1689 0x2a72693c6fd0636) (w 0x34346728cd11982 0xac415387bf0eae 0x254420b89f89a53 0x161c2c08cbf19be)) (q (w 0x34a43fa881910f6 0x34a628182b1054e 0x33041ca836d1539 0xeb46868ce519a2) (w 0x1efc3ab8d2b8756 0x34b628185811032 0x1e3a684c35f1a11 0x8aa697c2a70562))))) (q (q (q (q (w 0x12ba542c3ab150a 0x1efc1d34d318f62 0x250c3dc83a69a67 0x2ff65fe83aa9a6b) (w 0x12ca69bcb970b85 0x34a46964d39878e 0x116c63d87f49a53 0xcac16b830101a2)) (q (w 0x101c1e24c7b91fa 0x404696c4870912 0x29f46154d3b8016 0x32b6656894a94fb) (w 0x30a46028ba5073d 0x7fa5d2cb6317f6 0x30161958b3314a6 0x33446608ce51631))) (q (q (w 0x34f63498aaa99a3 0x296e2438a5b0911 0x2bbe285836f15dd 0x1e5a57dcafb074d) (w 0x2d1269fc5530a92 0x32ca2a4c5530a92 0x12e42434cb388b2 0x45452d4d4188c2)) (q (w 0x27264e485809a87 0x19dc00784eb1a85 0x18342f5813b07a6 0x2a5c69d84af095a) (w 0xcac16b84610972 0x17ae37f89d289d7 0x140c694855518f5 0x301413785eb1206)))) (q (q (q (w 0x18c11080131666 0x23dc19582bb00c2 0x250c4e38d228027 0xeac31b87b90f7a) (w 0x155c63dc39917fa 0x23dc3d58013120a 0x88447e82bb09d6 0x80c08f887089d7)) (q (w 0x34a616b831d128e 0x80c4a18b0d0641 0x2a161d58a850f72 0xb5c1958d29071e) (w 0x129c2758b0d8576 0x2cfc685848889d7 0x2efc09d800f022a 0x12e454b8d3b0c1a))) (q (q (w 0x2efe19582d708c2 0x4c3d58c7b1209 0x23f415d8bbf11ee 0x13ac2a28b0d0442) (w 0x184c32d4013894e 0x13ae2818580894f 0x161a3d5c50b0b01 0x2d3c2c14b0d992e)) (q (w 0x31ee34a86b4977f 0xdb430d8b490759 0x34a64d583ac9693 0x11d26a1c3590d79) (w 0x35162c089c5938a 0x1922635cc6b0601 0x322c54c8d47853e 0x323e64785ea9a93))))))) (q (q (q (q (q (q (w 0x29863498a610755 0x1b726a5c469001d 0x1b724d9c5811366 0x30b46024d4d8d26) (w 0x2d1c1804d4f8656 0x4c47c4d518226 0x1b441378b608027 0x1bfc34f8c2d1a9e)) (q (w 0xe645fe4d4f8656 0x18c46aac5571aa7 0x192a6acc2bb1aaf 0xc9c46d4d5b885a) (w 0x35761568d1c91b7 0x16026afc36d0fbd 0xd646784d6193ea 0x27d64fa858699e3))) (q (q (w 0xf126b1cce30755 0x11ec2c24d658812 0x359e02483ce88f7 0x20d61db87c71069) (w 0x35a620c84150bc5 0x73c181447b88f6 0x35b62aa85849ad7 0x51a6b7c2110639)) (q (w 0x15c42564d718e9e 0x35d632f8a6c9ae7 0x17e46bbc7510bf5 0x10cc1ed4d798db2) (w 0xf626bec5ef1af7 0x12ae02b84310956 0x11b26bfc0c90301 0x13043464d818196)))) (q (q (q (w 0x2cc01180929b07 0x41418040238162 0x18c434986c29b0b 0x3626382868c9b0f) (w 0x295a6c5c7030d19 0x291252bc6130d26 0x163451c4d8d88ae 0x28e62648d888b1b)) (q (w 0x219a6c7c52d0919 0x184c5a14d918b96 0x19743318b129b27 0x209451a84789627) (w 0x2c4c35d85c30cbe 0x1aee0268bdc88f3 0x5a2412c4c91b15 0x364a589c321009a))) (q (q (w 0x197c2494bdd86d2 0x184c69b86bc9b2b 0x26c42494d3786d2 0x4dc25749b18b02) (w 0x36662858d609b2f 0x30ec1ba865f1555 0x140c2c0880f1386 0x366e2828cc69877)) (q (w 0x367609b8a4f0961 0x20a6cfc4450cb5 0x15444d847358e6a 0xafc2228b509b43) (w 0x368e21883da96a3 0x11a42588da5895e 0x36a631886e29b4f 0x161a39bc76b0e6d))))) (q (q (q (q (w 0x5aa6d5c659169e 0x173c0ff4dad826a 0x2e5c35e4daf806a 0x59c025816c9b63) (w 0x2aac32f89b09b67 0x2da43e183b69b6b 0x258e4b186bc9b6f 0xc0c6dcc22f03fd)) (q (w 0x36f631286d49b77 0x107c31c869b13f1 0x262424886e30dc2 0x151437c4dbf92be) (w 0x17e401585fa9b83 0x37162a885849b87 0x174a6e3c95f0925 0x2fda6e4c6030b6a))) (q (q (w 0x11842584bf7853e 0x373610e8b909b97 0x30ce16b8c3316c5 0x2b0c406865f1b8d) (w 0x15410f4ac38b0a 0x373e15286549b8f 0x370a560cac10b01 0x1a2a6e8c6030b6a)) (q (w 0x18dc36e4dd38c06 0x27064e085e29bab 0x16c45904dd7892e 0x2c744f686529643) (w 0x2fdc57c4dd98c62 0x376e51786fb0df2 0x2b926eec4b7140d 0x1b5a572c95f1496)))) (q (q (q (w 0x3441174ddf8a5a 0x2cee1c08b3a9bc3 0x372a6f1c10f17e9 0x16c42e24de58276) (w 0xdb466d83ac9bcf 0x1a4c4d286de99b7 0x135c26f84749bd3 0x2f365e6867e89bf)) (q (w 0x19da673cce70cf5 0x344c3d14deb8b6a 0x121401984869a27 0x37be03b8a829bdb) (w 0x51a6f8c757028d 0x153c5bc4df381c2 0x37de50e82ee9beb 0x29f26fcc4c5134d))) (q (q (w 0xe9a6fdc36f0a22 0x23c4b94dfd86d2 0x37fe07782ee811f 0x122a700c26f03f5) (w 0x14ec36a4e038ba2 0x381e3b581e29c0b 0x1b8a408c811104d 0x1c1452c4e098ca2)) (q (w 0x38363d288269c17 0x383e25784310961 0xc02708c4b9095d 0x1e6c1774e13866e) (w 0x10c42bb4e15909a 0x322a70bc4af0962 0x101c2444e198dfe 0xf4c4ae4e1b890e)))))) (q (q (q (q (q (w 0x387e2b98e109c3b 0x209a710c3691051 0x180c3444e238f7e 0x389e38186889c4b) (w 0x38a62568057095d 0x6ea715c4090c55 0x12e47144e2d812e 0x1542584e2f88c2)) (q (w 0x363c2e586889c63 0x351c37c4e3392fe 0xd9c1774e358dea 0x38e60838a129c6f) (w 0x1b4a71dc4610976 0x13a42434e3d8cda 0x184470244e989da 0x39063368e289c7f))) (q (q (w 0x3e416d8469019d 0x11942434e438262 0x391e13a862c9c8b 0x175a724c2bb0fbd) (w 0x159c5284e4b8b6a 0x37de6fb847694a3 0x39362b486a509e1 0x393e215842d0df5)) (q (w 0x1214728c66d0d9d 0x328a729c401080a 0xdb45834e55905e 0x395e1b78a14960f) (w 0xe9272cc2730c59 0x119c7144e5b8576 0x397e0e2844e9cbb 0x1a3a730c52110cd)))) (q (q (q (w 0xaec32c4e638c0e 0x399e1b486bc9ccb 0x35024dac9b50dc5 0xd645024e69820e) (w 0xe3c1d34a058cfe 0x39b62a885809cd7 0x281a737c3db0959 0x12ba503c10d0976)) (q (w 0xb7c1904e7188ce 0x175c70085d29ce7 0xd9c1d34e758ce2 0x39e610b823e9cef) (w 0x32f2589c1331625 0x7040b34cbd8576 0xaec3188bfc9cf7 0x39fe73583249cfb))) (q (q (w 0x1f7a740ca110649 0xda43ef4e8385d6 0x1a32743c2bb1d0b 0x39543fe4e898dfe) (w 0x3a2e263868c9cab 0x3a362e184f31a09 0x2602747c52d0909 0xc82748c52d0e02)) (q (w 0x4341814e93842e 0xa401981689d2b 0x1340278d9c9d2f 0x3a6e1f385769d33) (w 0x330e34182bf1985 0x179a74ec4f30da9 0xa945214d219a42 0x3a863ba820e9d3f))))) (q (q (q (q (w 0xc02751c26d03f5 0x7bc55b4ea5864e 0xf5c6a54ea7864e 0x192a6a5c4b3095e) (w 0x135c1f14ea9852a 0x130c3444eab87fa 0x140c34989649d5b 0x3ac601a81fa9d5f)) (q (w 0x178c2f382870415 0x3ad62da88549d67 0xb5c19581130605 0x140c34989b29d6f) (w 0x374078871e9d73 0x3af62818b4c9d77 0x3afe23281010e41 0x2946290846714a1))) (q (q (w 0x942760ca2f084d 0x1b4c36782730692 0x205e40b82ee9d87 0x12ca6b9c4671ae5) (w 0x1762762c137097e 0x181475a4ec78c4e 0x3b2612f86bc9d6b 0x3b2e150843b0c91)) (q (w 0x286c1b98ec905d9 0x10541e84ec992c2 0x3b3e3cb869c9d9b 0x254a768c4550f31) (w 0xe645e68493134a 0x33fc0a349a58ac6 0x1e9c44186e0979b 0x142c1b78aaa8f4f)))) (q (q (q (w 0x30be1a88c2e99ff 0x11d269acd35028d 0x4546284de19bc2 0x3b4e08f8bcc98a3) (w 0x3b1276ac36f1419 0xe3c5214ed78ada 0x314a76dc31f1db3 0x53276ec3270212)) (q (w 0x8fa675c67f19d6 0x269276fc1ed004a 0xe3c50649a5824e 0x3b8e4c489529dc3) (w 0x3b9637e8545179d 0x299a5d8c2191761 0x3445e64ee786b2 0x3bae30885c49dd3))) (q (q (w 0x124a776c557198d 0x1940a649d193a2 0x3bc633a83029ddf 0x1b52779c1f516c9) (w 0x1f7c279861106b2 0xafc22285870cb6 0x30d661a85e49deb 0x3bde31785450df5)) (q (w 0x3be637e866d0969 0x1a2a77dc4bd1b15 0x140c4c14efd8e06 0x17ec21983d89307) (w 0x4cc03881629dff 0x3c0e197868e9e03 0x59a51dc3591475 0x14046674f058996)))))))) (q (q (q (q (q (q (q (w 0x28e61988a389e0f 0x30da3bfc0d10efd 0x38f6262852d1c7a 0xe9a215c42b0b59) (w 0xfc428d4f098732 0x105432f8ab89e17 0x2eec4e84d079a0e 0x287423a4f0d892e)) (q (w 0x3c46197868a9e1f 0x3c4e23084b7186d 0x3c5603c832d02c5 0x2e2458e4f17837e) (w 0x391e2078e469e33 0x3842619c32b1865 0xc9c6294e1188c2 0x387e2308e1e98a7))) (q (q (w 0x3c02729c4031ca5 0x1a7c4354f01865a 0x3c6e2868cdc90d7 0x323a6d3c00d1b4d) (w 0xdd40fb4c8f8d3e 0x2d2615b8b4883ef 0x2e92561c54f1585 0x240404ba58656)) (q (w 0x92c165407f80fe 0xf9422840818592 0x119469d42c988a6 0x114637f8c8e8597) (w 0x3382229c3f1103d 0x14344a8481f87e2 0x101c20581a692a3 0x13d428083e2991f)))) (q (q (q (w 0x2afe2d88abe99c3 0x380a06fc0df1941 0x1b4c36b8cf70cda 0x328608983850a76) (w 0x19b41378e2b0915 0xe145078cf70dae 0x22a2507c53b0226 0x321442c4ba19742)) (q (w 0x37044a64cf78d02 0xc5e337811f062e 0x2a6269dc1df05e1 0x287417a4dc18e02) (w 0x13cc1ac8475143b 0x19da701c6cf0da2 0x102436b4f1d8b6e 0x3c86195868c9e3f))) (q (q (w 0x3c8e64884830601 0x3c9622f81230929 0x25d60a389751299 0x3c9e01a85cf0789) (w 0x82a794c69f0ced 0xccc6c24f2b807e 0x3cb609184929b0b 0x3cbe0388215047d)) (q (w 0x48c798c3c91535 0x12d2799c94d0922 0x13ec2394f3588ce 0x3cde38f8db707c6) (w 0x270c2868b2d08e5 0x1d140794b2d92c2 0x9540f24f3996d2 0x4346dc8e949e77))))) (q (q (q (q (w 0x155c2a8891e9b73 0x3cfe37286769e7b 0x379a55acab51051 0x2e543004db19b62) (w 0x10ae21585a6972b 0x1b527a0c6ff1531 0x15b425a4f438a6a 0x9ec14386589e8b)) (q (w 0x375632f8dd4850f 0x1f727a3c4b71d1d 0xb5c7524f4992aa 0x3d2e3848e8a9d4b) (w 0x21ce08088730595 0x3d3602a80590965 0x17141fc861713f1 0x156436e4f4f8b8e))) (q (q (w 0x156c2494f518d32 0x1f4c1e84f53824e 0x15642af89f89eab 0x305e60b887a9eaf) (w 0xfaa4adc2cf12b5 0x52a224c44b0892 0xfc42c04f59824e 0x18247814f5b8b0a)) (q (w 0x22d425d891a9ebb 0x12e426388ac9ebf 0x2e341004f5f9ebe 0x3d8e081800e9ec3) (w 0xe642ab87ef15e5 0x3d9e3ca88049ecb 0x27341764f699e16 0x6ec021871e939b)))) (q (q (q (w 0x3ac0c380d90372 0x6e402181ba9ed7 0x3c2c06e8ebb02ea 0x1e343ae88031ed6) (w 0x16147ad841907c6 0x271c3da87630b02 0x13942bb40438f7a 0x1b8c02183a69e17)) (q (w 0x1b8434d8c951296 0x10e7b283990aae 0x3d9638e87770415 0x17ea7b5c96d0641) (w 0x3db62da82170c0a 0x22227b7c0c309e1 0x34ce1cc80431a66 0x3dc62d886311869))) (q (q (w 0x1a47b9cb690e59 0x78c38e876e9eeb 0x1e3c3ac827e9eef 0x82a13fc71d1632) (w 0x1b8a3accac50eea 0x12f46c44f798abe 0x3df62a78cc69ef7 0x1e6422d84db1d9d)) (q (w 0x13d46a2445b9386 0x1c40b54ecf8a8e 0x3dfe6f78a65001e 0x3e062348139095d) (w 0xbc278fc4071e3d 0x9c11d4f8383ae 0x19bc3674f858482 0x3e2607088c09f0f)))))) (q (q (q (q (q (w 0x29be53786610351 0x3e2e13a82730355 0x1e2a7c6c32917f5 0x200c28a478b826e) (w 0x3dda28ac4dd0f1a 0x3dde17682ef003a 0x18dc36e84170ca5 0x217c42288571312)) (q (w 0x3e4609389749f1f 0x3e4e125824f0711 0x3ce27cac3271665 0x151c5a24f978172) (w 0x84456c4f998a9a 0x2dd256cc32310fe 0x258450d851101de 0x4241948bf496eb))) (q (q (w 0x3e7651786fc9f37 0x31426ffc3671bfd 0x49c2494c51864e 0x80c3004f9f8ac6) (w 0x3e8e02783d89f43 0x3e965a287cb07a1 0x5b27d3c1370641 0x25ba7d4c16b0182)) (q (w 0x18c452b4fab8d26 0x3eb6074814894af 0x27e269ccd390bd1 0x371c18f4faf8c36) (w 0x20442e24dc7863a 0x3d5638f8f549023 0x180419283c716f5 0x3ec601983c296f7)))) (q (q (q (w 0x3ac62ea8eb10ba5 0x27d27d9c10302c5 0x1545d94fb589e6 0x2ece09b816a80ab) (w 0x36e616b83291b71 0x3d1a7dbc4bd07b1 0x11846f64f4788c2 0x293c2574fb98a5a)) (q (w 0x3ef616b831c9f77 0x3efe12d82610b89 0x1e427e0c28913f1 0x27e27e1c35b06ca) (w 0x3f1e1af8fc586da 0x3f261c7811f0649 0x1f7a7b9cf7300cd 0x8841624fcb84b6))) (q (q (w 0x1a5427d86b49f9b 0x3f4652784b49f9f 0x38c27e9cc89044d 0x1e4441e4e3180b2) (w 0x3f5602c83da907b 0xeb27ebc63513f1 0x5646014fd985d6 0x1a4c35b415995ae)) (q (w 0x3f7608683009fb7 0x25ba7efc2b713f1 0x221441486550742 0x292c4178961107e) (w 0x1a4c31886131056 0x3f862ba8e34910b 0x27e24e4c9c90759 0x328a7f1c6170c2a))))) (q (q (q (q (w 0x75c1764fe5910a 0x306660c8faa9fcf 0x7ea7f4c05307b5 0x18ec36e4feb8062) (w 0xecc2e345538aa6 0xf346104fed83b2 0x742e34fef8412 0x33de0748cf69fe3)) (q (w 0x12427f9c3931a3d 0x1c726eac4151baa 0x3fde0a68ff580c6 0x1ad27fcc2bb0cb5) (w 0x325a7fdc69509ae 0x3ff62c0858509ee 0x3ffe09181290e3d 0x400634b83610d6d))) (q (q (w 0x27e2801c327128d 0x1a4c58e500584ae 0x402664b8584a00f 0x169a805c70d0ded) (w 0xfc432d500d899e 0x1ad41f88652a01f 0x211442c89610c32 0xe4c3c7501190be)) (q (w 0x404469f9013872e 0x2ee65dc896ea02b 0x30fa596c4571659 0x107c1f15017857e) (w 0x2e160888b84a033 0x17a619182030bd1 0x218c3df83691429 0x407652083a4a037)))) (q (q (q (w 0x2c7480fc65d0bc9 0x10644fc50218c62 0x218c3df8af6a047 0x1dc7d950258d06) (w 0xa0c14485e49f67 0x40a60858168a04f 0x2b8a815c2610cb5 0xeaa816cdff0cce)) (q (w 0x4a40a4502f857e 0x124115503180c2 0x40d61e880412067 0x40de21184170cb1) (w 0x124481cc0471f2d 0x215c4af845717a2 0x185c7ab503b8d02 0x1b6c32c865508a6))) (q (q (w 0x8b2229c393072e 0x2f327abc01503b2 0xdbc5f9503d824e 0x40fe3808c8a97e7) (w 0xa0c19e825b0f1d 0x1f7c115822d0e3a 0x41060a081291486 0x3f2e1138fcb03c9)) (q (w 0xfcc7558db708e5 0x3f2c2f086590caa 0xf3438e871f0ede 0x41044a68495206e) (w 0x270c431878508ae 0x39c42b895f10b2 0x217c42282bb01ae 0xf3424a50418d02))))))) (q (q (q (q (q (q (w 0xe92821cfff0e3e 0x411616a8345067e 0x33f61d88cfd08e5 0x1462823c4db1099) (w 0x14623cac795100a 0x12447ff84df1012 0xfdc42b895f092a 0x270c22b847508ee)) (q (w 0xf8428c480590b2 0x12540309032a093 0xe8a819cfff0e3e 0x52a825c28306f2) (w 0x413e094904d80c2 0x29b627d869514d9 0x160420a84f51689 0x115c2c284911eb6))) (q (q (w 0xf247a983e2a0a3 0x410c67e8127092a 0x25544e184570b62 0x1a0442b895f10b2) (w 0x275c4d288e2a087 0x415630f86b6a0a7 0x10747aa80411eb1 0x410c093894d092a)) (q (w 0x257c431875708ae 0x35c073868110ae 0x10747aa5043a07a 0xb5282bc0d701ce) (w 0x9ec1074345868a 0x8b282cc229045a 0x10743c6505b80ca 0x137c28c88051006)))) (q (q (q (w 0x115c23a847707ee 0x8a2402c8591386 0x18424a905d8092 0x48c6db505f8252) (w 0x418e1fb812920c3 0x419636a86910db9 0x1ada831cce520c5 0x418c23b50678d2e)) (q (w 0x270c431875708ea 0x2f44340845710b2 0x8ac122820ea0c7 0x410482c8f3b03ca) (w 0x1c4c38e87730ede 0xb8c83180e70282 0x48c43187852086 0x418e3408bd10252))) (q (q (w 0x11d41fb8ce520c1 0x410c43187572062 0x21644e1845708ee 0x8b2818cbcd0d02) (w 0x3cec82f50618576 0x40ce3b890330e3e 0xe441d38341036d 0x417e1538d2f012e)) (q (w 0xcf42ef869d1099 0x1f7c5218fcb208a 0x1c747aa876f20be 0x334403080650e72) (w 0x1efc1f1850d1eb2 0x40cc24a87650eae 0x215c4af80e701ae 0xb8c34088630f0a))))) (q (q (q (q (w 0x107426b856308ae 0x40c40939063092a 0x410c340885712be 0x336c3ea469d88ae) (w 0xcf42ef8c89109a 0x1f7c5218fcb208a 0x25843b287bf20be 0x334439c80651ea6)) (q (w 0x1dbc3c2903310b2 0x12540308f550e3a 0x39c22b885712be 0x1d5c7ac82e301ae) (w 0x1a742b1868110c6 0x125420e90312086 0x1a0442b895f024e 0x8aa34ed06308ae))) (q (q (w 0x36da39cc2291e76 0x640a64f3b8032 0x1a415f865a9f97 0x3cec39783ef07f2) (w 0x410c7ac80410e26 0x217c42288630eae 0x125481e80d701ce 0x1a0442b895f024e)) (q (w 0x52a818c69d08ae 0x10741f1871f0082 0x410e26b895f092a 0x1434470838520a5) (w 0x40c423984f32086 0x270c431875711b2 0x22ec06b80e710b2 0x49c4a6903d01c6)))) (q (q (q (w 0x115c340885712be 0xfbc4fa469d8d3a 0x1c7c1f18ce108e6 0x1a742a3814b0082) (w 0x21644e188630eae 0x107481e80d701ce 0x49c4a68457092a 0x1a76340885712be)) (q (w 0xbd2818cc8916ad 0x3cec0a6504386ce 0x414e0938bd09e77 0x3d4c1f1904f0e3d) (w 0x16c48269056a0bf 0x125420e905f19fa 0x218c3ab8457024e 0x257c42c89551386))) (q (q (w 0x413606b868110ae 0x3d64030904107a1 0x1d5c0938495083a 0x215c4af90330fa6) (w 0x35c34088630f0a 0x414c074904d08ae 0x218c3ab8ce5207a 0x10542c250338d02)) (q (w 0xbd2826cce12083 0x406282bc36503ba 0x404c37086e309b6 0xecc82b8fff0e3a) (w 0x4a409183f701d2 0x2344074903ca033 0x14fa34ec69d2066 0xdb482a505f9312)))))) (q (q (q (q (q (w 0x418e4eb8904a0ab 0x2f438e82bb2089 0x412a822c5b1109a 0x89c1078247048a) (w 0x16fc82c80670572 0x21343d687790e66 0xf4405e87cd0fa6 0x124402390451eaa)) (q (w 0x136c27e84fb12be 0x2f4434e845707c2 0x218c3c287bf10ae 0x300a05ec3b30d02) (w 0xca460e42238446 0x1cce69783a2848f 0x1eb620a841f1cc9 0xf241f1812b0e3d))) (q (q (w 0xe046385045808e 0x41143d68fa498e3 0xfdc340885f108a 0x257c24883b3008e) (w 0x2f4422b868110ae 0x270c23b8475017a 0x2f622b868110b2 0x3d441e885dd1099)) (q (w 0x41164c483e109b6 0x412e00c802120c1 0x28aa830c56907d5 0x36da834c1050652) (w 0x41ae02383f70256 0x41aa836c3290641 0x218c3c28bd12096 0x1a0442b895f0922)))) (q (q (q (w 0x794113506b88ae 0x41c61af9066a0df 0x270c23a906b08ed 0x2f422b868110b2) (w 0xf2410389f8817b 0x41ce8208fa4a0d7 0x1f1283ad069119d 0x41de27a83f72096)) (q (w 0x30468108c111b51 0xc7a83cc21d0bf9 0x2a6a68dc6911a36 0x41ee07684fd0a1e) (w 0x41f600a801d0459 0x420681d907f8576 0x4202836c2d720d9 0x420634088630f0a))) (q (q (w 0x34bc115809f00cd 0x6ec1ca8391041e 0x41ec20a84210792 0x1c4c38e872f0ee6) (w 0x42040768189030e 0x1cfc3b287850172 0x257c248804710c6 0x2f4422b868110ae)) (q (w 0x61e05e869d013f 0x194a0c4d0751171 0x2b1283ac415083e 0xd9417a42a98552) (w 0x1a641f1507b83a2 0x420637186e1083e 0x1b8c34c841f0f29 0x1dd482c50838dc2))))) (q (q (q (q (w 0x42161148ac520d6 0x1a6e34d833d0dc1 0x2b1469783950749 0x7540eb8db6a10f) (w 0x8b2844c04707ee 0x2b146978d5d1ee6 0x422e0238b190e3a 0x1cec1f084dd1c59)) (q (w 0x34bc15c83a1210a 0x64114822d04f6 0xbc417a82cf2116 0x11c1fb907b2112) (w 0x1e943b287850f7e 0x270c23a847710c6 0x215c4af849110b2 0x4ac5e884570d02))) (q (q (w 0xf8634e80bd17a2 0x1cee38e8b19210d 0x2d12155c2ab1589 0xaa2716c50d09f6) (w 0x14d445f42a98566 0x98c39d42b391f6 0x1c7416782e71a5e 0x9ec7b9822884c7)) (q (w 0xaa658c8ac50552 0x1cee1c883951589 0x2541428f730455 0xd740c28ac50376) (w 0x25658c873b0746 0x89c1d28395041d 0x61616782e71a5e 0xbac1d1c73b074d)))) (q (q (q (w 0x3c4842cb1903a2 0x4122843c0470172 0xb9c3ef504987ba 0xb9e11385df109a) (w 0x1cec1ad82cf0f11 0x137417382b11a5e 0x1e2638e8b1909b6 0xd941ad8d2f1fa5)) (q (w 0xffc1fe826305da 0x3d5438e87890a32 0x216422b90872092 0x1e943c287bf10ae) (w 0x2024077867b10c6 0x2e402380f11d76 0x14343d683e287ff 0x21141ff836914da))) (q (q (w 0x11c75d867b10be 0x1e2605c908487ff 0x1eb61b2835b2115 0xfec3c4826305da) (w 0x2e40788db707f2 0x34bc1734263808e 0xbb433082cf030a 0x11cc13181d70f5a)) (q (w 0x1efc42b845707fe 0x270c43187a50f0a 0x1dcc38e867b10b2 0x2e402380f10e26) (w 0xa0c14281ba830b 0x322415482268377 0xf8434e818484c7 0x19ec42b895f0922)))))))))) (q (q (q (q (q (w 0x11ca0c2cbd108ae 0xd741d3409f813e 0x2c6404a873b1a5e 0xdac3ef40958e3a) (w 0x2e481d80950562 0x218c3b287850f7e 0x215c4af8491008e 0x2565e884570cf6)) (q (w 0x1a7404a801f013d 0x19ec42c89c307c2 0x36da04ac18508ae 0x27e23a847707ee) (w 0x61626d83430fa9 0x1af2173c6cd0bb1 0x38b479b847307f2 0x410483b43439632))) (q (q (w 0x21844e388630f0a 0x1a0442b895f0922 0x271c82843e188ae 0x2e40788b1910c2) (w 0x215c4af8491008e 0xfee5e884570d02 0x270c22b83e108ee 0x15fa1f0c68110b2)) (q (w 0x2e40788db707de 0x271c1f0847508e6 0x11c42c89c310c2 0x1a0442b895f0922) (w 0x61c04a8bd108ae 0x124400f9038830f 0x215c4e1895f08e6 0x115c33d8bd110b2)))) (q (q (q (w 0x2540c38d6087c3 0x2b5c7668286830f 0x98c3c782a90fa6 0xb44167871f0e3a) (w 0xbc417a83b304c2 0xfec0eb84770fba 0x257c2488bd1008e 0x1e9442f884510ae)) (q (w 0x2544aa88630f0a 0x1a0442c89c30d3a 0x3d5a131c18708ae 0x1a74282903b0576) (w 0x98c05e8187012a 0x2f634088630f0a 0x25605e8d610129 0x4b424a804120b9))) (q (q (w 0x156c1f18ebb017b 0x1e520c3c4570ac2 0x32ac32d857d1616 0x11dc26f907b07ee) (w 0x98e15d903708ea 0xfbc1fdc3f90cb5 0x3c481b87c507ff 0xff480746cd8ab6)) (q (w 0x1b3423987898f2a 0x3bc81b84570ab6 0x1eb60168ea28d9b 0x135c3c447d58bb2) (w 0xaec3664789a06e 0x325c1fd83e28d9b 0x3aec74180bc87f7 0x257c3c283fb1d07))))) (q (q (w 0x98c15d903710ae 0x21644e1885f108a 0x115c34088630f4a 0x3a0c67043fb8a8e) (w 0x257c3c283fb08e6 0x98c15d903710ae 0x21644e1885f108a 0x115c34088630f4a)) (q (w 0x25422b82630d9a 0x21644e188630f4a 0x98e340885f108a 0xb441678c890bc9) (w 0x3fb8cca 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,25389360799403214108672004),(9,8412530502476195242009),(17,515044718053547161499015979150),(21,1121523314164293729),(33,1720444883153944629),(42,7969822193993922060423),(63,92369178460297),(64,11879645328),(70,136904768659609),(71,544759511306622050728527675525),(74,6198650996004206845993),(79,841829452995864751357164568580),(94,103374078441400680801665031),(95,130869245464505973024653331),(111,1823973793681547270),(122,1612345298024325127),(172,33249260523574189116170278),(188,9224371956933029240979),(194,15053110685878018875453),(195,56830500648282739198170905870862680085),(196,9372085499664435216408),(198,10478016362189703774220),(201,102265387180181),(212,562996686222671901),(216,1121523865061073049),(217,101715093651496),(221,1288081173628903450),(249,828761848849604741),(251,562996688168853533),(265,1040433780048076967),(273,108202919603131817482592293),(274,27917778992),(279,828761849185280148),(280,279256165802983460),(291,1148517422325768342),(292,220455974060076),(305,415985334364858299505430667305),(319,389298648012074461388361259449365779496964),(323,202315508604967),(326,130870278536229392593764366),(327,21475876905),(332,562984041838952484),(340,49182612345130322641103634858099392516),(341,1783457341564616745),(345,139103052759068),(355,105015240130704),(356,15034097808),(357,1026939476591943827),(362,1819486138784964626),(371,76473007717346079250292900),(394,554659403773521579766935830664),(395,103372603458532855132119125),(417,517285692445196137545942978297451652366340),(418,1819488887564034066),(419,126035017979635242799349786),(425,124258908332187),(426,1135011022027194523),(433,1711436584052023325),(447,139100905914525),(453,140203706269883),(465,217724777627692),(480,436899747228860438),(496,2454404322577741740229152429244437),(497,224306412503116),(509,886398317388639677134995267588),(511,202315307458608),(531,1153061709319880894),(533,9445746396616225054880),(548,123709689569425),(552,1148557009912176828),(553,8458675966978782049625494228820016),(557,312047956284874770178542230684041802311858688381468676),(565,2793593),(572,7707625167042179892444456842395668),(573,13209454080476299665487),(595,1657393389127729200),(597,14966907031),(623,1531276106215890964),(628,986407079945396372),(629,1585335794821480533),(650,29017651143494064922656795),(671,210015244730455),(676,1783495277937418316),(681,14093884496543895789647),(710,9335178524913900683425),(725,9445746397715736297553),(729,222108194734179),(734,1022576255403432186992226877477),(756,108205871447002122956890182),(757,1148557009912430780),(762,136904768684185),(763,136904768675993),(820,1927607717301207090),(845,1720444882952626235),(846,756671263690891289),(861,1044962122310688903),(864,76169374120719644240347284),(865,4686022494357153366064),(883,62870046267194771252543621),(903,3579091735399373381661),(904,12618144956902162473030),(905,216055242866692),(906,9482747975546707083364),(907,1139511872942620820),(908,8560320698775009263749),(909,129660319644891343849947155),(910,222652312633348),(911,224851335888900),(912,7748447747163028619411),(913,4686022493256701829161),(914,137454121820307),(915,1535796199658586172),(916,176478864670768),(917,140754200363189),(920,3252489),(921,14906410397526963732521),(922,27203708975702417130758148),(923,2400525),(924,732948758531360015135107252228),(925,26575626284),(926,3350799),(927,3547409),(928,213858904293420),(929,216057927548972),(931,3252501),(933,3318037),(936,1121523314164293758),(938,3514649),(939,3547417),(940,2140029502325107515398),(941,3318043),(942,3350811),(943,3416349),(944,3547421),(945,3383583),(946,3547423),(948,3219749),(949,3252517),(950,3285285),(952,3350821),(954,3252519),(956,3350823),(959,990910679572062229),(960,163279154626568),(962,3547433),(963,2324523968508660645906),(964,111225750629473961313173532),(965,999917878962200729),(966,213861052039244),(967,222105241501740),(968,224854020571180),(969,216060075294796),(970,37480242601799905253621788),(971,222657145061452),(972,1878068121400131634),(974,202326045212720),(975,563000536660877337),(978,3547445),(979,38387896219722907459764274),(980,14757962780698666025018),(981,1585335794821480477),(982,98967322140813),(984,14429642884),(985,1040435979876663446),(991,3547457),(992,3187015),(994,3689754181594427990020),(995,3318085),(997,3252551),(999,3318087),(1000,3318097),(1002,71335072983970160288530573),(1003,3318109),(1004,138004615635100),(1005,1387163114612752404),(1006,107605761626495690282967060),(1007,8120664112),(1008,136903762026582),(1011,13134568224770857803817),(1014,1711436586065690677),(1015,1720444882952634419),(1017,38388007008281438160666684),(1019,2810153),(1021,3449175),(1023,3514711),(1026,62642384557868216058849627587030974468),(1027,15385039458423552778281),(1029,138548934582325),(1032,32644723813277031559643172),(1034,3579051193653321211912),(1035,762589200042650530362150666244),(1037,762589200042650530363560067078),(1039,14021128846212858519629),(1040,3449189),(1041,3481957),(1042,1148554809278136473),(1044,1711436586065633340),(1046,3449191),(1047,3481959),(1049,3285357),(1050,1643868844672458756),(1052,1720444884831576111),(1053,68915560935102388437680265),(1054,201764276387884),(1058,3481969),(1059,7969822190145161576581),(1062,1860053722890649650),(1063,68726255165481),(1064,11843372695856515293204),(1065,563005482785480745),(1066,1044962122311188649),(1069,3121529),(1070,76169115852790163351765140),(1074,9445872513899875238061),(1075,9445872513899271258316),(1076,77380587534781988810170516),(1077,9408969982265559056532),(1078,544968543817842708),(1080,1771072099553237975048),(1081,7969952807730374058131),(1086,563017030878797865),(1087,1148519071996018838),(1090,1616862093603823717),(1133,1026922432013565992),(1183,12618036870511105556559),(1184,626473226892776360600414953525),(1185,3449113),(1186,2892057),(1187,104465954152598),(1188,6936804533563372576901),(1189,1720444885033271358),(1190,1540282755446382614),(1191,6383316631413488566420),(1192,14021056788617746849869),(1193,1720444882952806462),(1194,3416421),(1195,196270208417840),(1196,1540284404713701401),(1197,11363577188362718978073),(1198,9408812373322977894598),(1199,3383639),(1200,3416445),(1201,4612172460519632535612),(1202,4612235516962065334364),(1203,4612235513113774637133),(1204,7564052382712138514580),(1205,37782510923159115407892505),(1206,1071984270166614182),(1207,1720444884832018494),(1208,1153061708313116883),(1209,66498963579883003948712076),(1210,3468379745755899019284),(1211,1265563178176757782),(1212,1540282755446104086),(1213,959353042293014660),(1214,270242367599198228),(1215,77380587570808037050065044),(1216,1153061709319864540),(1217,12544348973408069525524),(1218,815235655194001542),(1219,99516071190662),(1220,3383679),(1221,3137917),(1222,572025877991956509),(1223,3121521),(1224,4612235518062315143248),(1225,11363464594523139842073),(1226,1148557009912430812),(1227,1612349146651205702),(1228,972895731307806868),(1229,119307280253012),(1230,119305065365528),(1231,136903761535072),(1232,119307280253024),(1233,119305065463832),(1234,69827109249049),(1235,8117540287063797440665),(1236,3468402264857574031380),(1237,3121473),(1238,201766424133708),(1239,1153061709319733436),(1240,3579091739247999860758),(1241,4686022494356415168604),(1242,4685968444013859700798),(1243,9408979012007419617453),(1244,119307280056404),(1245,1148557009912398040),(1246,3449141),(1247,119307280056406),(1248,1544795152240623686),(1249,3416405),(1250,1589821251701587988),(1251,3514721),(1252,436900847075950640),(1253,176478126587984),(1254,1445688469291941924),(1255,3449173),(1256,115465033918161135642271766),(1257,1153061709319864508),(1258,3137857),(1259,1148557008301686972),(1260,9334908288592877338778),(1261,37783433363963737478234150),(1262,2287666510257906286612),(1263,837769048171552933),(1264,689132662241525788),(1265,911230263721344474257608540208),(1266,141304224751742),(1267,2531609),(1268,117108257234996),(1269,84122639433780),(1270,3137905),(1271,3023207),(1272,1153060608666992819),(1273,9371635122109512581172),(1274,66526963794000),(1275,226505905651792),(1276,3320765255823988736044),(1277,846777897163399315),(1278,959370087072440467),(1279,959366236432547972),(1280,6936804533563641110676),(1281,101167016362047),(1282,12684566590),(1283,990910129817165977),(1284,855785095612776583),(1285,7305671843998910709895),(1286,8120680508),(1287,9445872501803636400285),(1288,21476401200),(1289,9335025395928627650708),(1290,21475328041),(1291,833251703238492188),(1292,105015844151461),(1293,3416373),(1294,1535760461839237140),(1295,1535756613347213332),(1296,25692699239112873404039188),(1297,1603340847750209572),(1298,30528992889958886600376340),(1299,8117540287063797440669),(1300,1071984270166769833),(1301,1139511872942481556),(1302,855785096015585430),(1303,17114325164),(1304,25703202864),(1305,20737130544),(1306,3514709),(1307,1148557009912398008),(1308,139104932864153),(1309,1153060607592603709),(1310,3449209),(1311,3088705),(1312,2629753),(1313,8120680496),(1314,544986138151632916),(1315,544982289659494420),(1316,68010047053911997807755400),(1317,3383655),(1318,1720444882952871998),(1319,116010826121366),(1320,1139534415481462938),(1321,136901815607429),(1322,1531270607113969684),(1323,4686036001307274756144),(1324,9445872513899069612189),(1325,8043753310768959438996),(1326,77379554463061318557016224),(1327,1387176308752285716),(1328,572025879065509936),(1329,85838345315539249942134796),(1330,10268893316),(1331,8523817020),(1332,77380587633865579531305157),(1333,3121461),(1334,563016479982395452),(1335,562997787881807901),(1336,117110136283270),(1337,117107988676660),(1338,1121512867863625752),(1339,454896551270359060),(1340,707149264137011332),(1341,86321931657350),(1342,572025878327312444),(1343,2531625),(1344,21475328017),(1345,65288783381671362859958405),(1346,55617155022412750564565000),(1347,32988100608036),(1348,138554371514540),(1349,136904768684213),(1350,83023128215684),(1351,175930249445405),(1352,3137879),(1353,175925417607197),(1354,21475876912),(1355,1121523864994226360),(1356,1153061709319880926),(1357,3320765255821304053764),(1358,2140029502323630850052),(1359,9298203974172413624516),(1360,76171071437359852419358856),(1361,139100905971886),(1362,3449129),(1363,1261037034399662085),(1364,563003285439946777),(1365,4612235510914550038588),(1366,75867068878839691840135316),(1367,76170886956420413016080517),(1368,1878069772278399036),(1369,4612176960270029594628),(1370,114861087508179586625536036),(1371,101167217803412),(1372,12618144956902162448454),(1373,828761849185075261),(1374,13825794191),(1375,13134545706772720951337),(1376,4686022487209388245054),(1377,572010484829126678),(1378,217707194990636),(1379,69823731201487537983512728),(1380,99516339626118),(1381,9187163169526385188888),(1382,137454121795771),(1383,1612349146651058246),(1384,4686035998007800537158),(1385,1139511872942481555),(1386,9335025395928627847325),(1387,10920927384338698674214),(1388,9408695262687685582998),(1389,1139511872942481541),(1390,3579091739247999860806),(1391,1711437685778645084),(1392,1139534965237235890),(1393,12544222866021097578525),(1394,15237506057473788264470),(1395,1153058409375523029),(1396,436900847075967036),(1397,1711436584052031539),(1398,851279296895164548),(1399,563017030140674077),(1400,12544348967910376710169),(1401,279256165802983444),(1402,104465953898547),(1403,21475344425),(1404,140204578291884),(1405,563017030878871612),(1406,563017030878797872),(1407,162730472685576),(1408,7822122132367738052740),(1409,1376305),(1410,21476212796),(1411,208915598884909),(1412,1711436586065240109),(1413,66524010643485),(1414,1837662168523964506),(1415,193520556818449),(1416,810733700538114069),(1417,7969822200040766210183),(1418,1711436586065633372),(1419,114860497212360430753120276),(1420,218254266122244),(1421,37783433251362199170162708),(1422,1720444884832018526),(1423,279249566853939220),(1424,1603350193733673028),(1425,4685909894469455069254),(1426,15301845101),(1427,16711622708),(1428,140754200363060),(1429,153941761531924),(1430,15385147574503235821645),(1431,15503515688),(1432,69827108970525),(1433,103366442524836),(1434,12544348966810663755796),(1435,756695457309204614),(1436,125350030385157),(1437,1031425481885720733),(1438,130306356584580),(1439,136901345706132),(1440,37783433354950489835978772),(1441,114861087508179586625601596),(1442,217709342736460),(1443,103915996954781),(1444,8389361709),(1445,1711436584052219964),(1446,15385147558010427047996),(1447,3023201),(1448,59380138213393),(1449,11363577184513824161817),(1450,127006076666023),(1451,1333121018595975206),(1452,2878034374362090676251),(1453,515045322516465967765447049350),(1454,85767611424789),(1455,9664471121),(1456,136901815607460),(1457,136901949825174),(1458,9335097462319832473764),(1459,1531332180906229780),(1460,213856219611140),(1461,1126024163603177619),(1462,3481897),(1463,1771072098453726330888),(1464,153937466564628),(1465,1860039978257006617),(1466,15385147554160458506269),(1467,75264192569184845861159064),(1468,1585320401457291293),(1469,6937173413731375992848760355668055),(1470,15385147558008749203476),(1471,3394583760612538630164),(1472,860285939145416724),(1473,3579091736498750930966),(1474,8449599696438547423365),(1475,4686036005155095838768),(1476,3137895),(1477,1153058408905744568),(1478,17047216301),(1479,1044962122512515238),(1480,1121523316177813670),(1481,117657945956485),(1482,77077544414117043620905126),(1483,3121509),(1484,1135012122142802076),(1485,8302007728900404797638),(1486,118761685827731),(1487,118207634522244),(1488,83572547723273),(1489,38388006850642804537008153),(1490,9372067511108141121686),(1491,109413756452999),(1492,828761847171096613),(1493,139654017376430),(1494,66497856833789775383339156),(1495,38387490413869084560539692),(1496,1071984270167023791),(1497,7969961814928219381896),(1498,4686036001307274739750),(1499,65288783476258500376731781),(1500,115465624213971494951764030),(1501,1040455769877504071),(1502,1144052858179518559),(1503,1661881595122647120),(1504,972894630654935133),(1505,1121523316177961144),(1506,101167015649303),(1507,1130506872912519316),(1508,1040435979876712623),(1509,572025880273715260),(1510,66522131382292),(1511,544987237797478422),(1512,544987237797502998),(1513,1724930340168572950),(1514,572025880273731646),(1515,1013431976379195542),(1516,1035944471051493460),(1517,1035945576267300947),(1518,14021128846212858413109),(1519,7969952822025031950489),(1520,619037123143232545580559597714),(1521,1022418282630906004),(1522,968391031027835033),(1523,77379997225458082443272352),(1524,9408852906269715513494),(1525,8449626707038779580580),(1526,1040432680938946695),(1527,1873557925038669862),(1528,139650796069038),(1529,1711436586065502237),(1530,8449437547608159715461),(1531,131403989008559),(1532,9445881522744840306863),(1533,101167217893526),(1534,572017632124321840),(1535,572013783363846192),(1536,9335183005970720981142),(1537,1612349146651205670),(1538,9187505472788638302376),(1539,4612231000717047078932),(1540,4612231001816760033300),(1541,9408852906269715611798),(1542,4685936917165053018153),(1543,101166211055679),(1544,115465624470698665555320926),(1545,1657394489109307440),(1546,1148555358832672879),(1547,209461126332464),(1548,4686036001304657494064),(1549,101167016493119),(1550,1148519072197345430),(1551,66497856797758229383905413),(1552,1612345298226036774),(1553,572024228724490262),(1554,572025877991931926),(1555,97318457376933),(1556,1144015472569794708),(1557,1711437685778513980),(1558,9445881522745175900341),(1559,8338788611661828890771),(1560,954848893111279751),(1561,136901949825159),(1562,38387453520385336395939878),(1563,9335065929974743187604),(1564,9445746396616224669791),(1565,4612122919273994035229),(1566,210015244755031),(1567,8523817008),(1568,1135033560404377661),(1569,16912711741),(1570,69827377684528),(1571,1720444885033214014),(1572,125355601207437),(1573,7220787912409933663545093641322532),(1574,222657480679500),(1575,8120680465),(1576,959366238378991749),(1577,99517144924293),(1578,98966516506685),(1579,92919940923524),(1580,117112149426308),(1581,5192923331761314540496532849467602),(1582,633902378470194576331089027282),(1583,1914089222039158820),(1584,1391671665264181284),(1585,21476384816),(1586,1585336894333083677),(1587,990909030103941189),(1588,7047444454062500708488),(1589,846777897163571333),(1590,1747442840008957956),(1591,1711436584052031547),(1592,4624934138867132626823659052572820),(1593,15385147566807594008612),(1594,116556621946973),(1595,1950085029682249736),(1596,116558702321757),(1597,1711436585126035547),(1598,1720444882952527919),(1599,125358017388709),(1600,130307430383781),(1601,37478951172067865758367772),(1602,15384967400829514850324),(1603,1153058408234655928),(1604,31131979875570177766735876),(1605,1153061709319749822),(1606,202326179414064),(1607,7564052382712339865754),(1608,633901773084911518939671339176),(1609,8412562077158187901096),(1610,1720444883154198590),(1611,224306882363473),(1612,8117540287063797440645),(1613,1130522268155822230),(1614,1261023840260128773),(1615,193520556802139),(1616,9445872502353392214173),(1617,1612358492500041798),(1618,21476384809),(1619,8523817001),(1620,103366241058964),(1621,37480722248671019093557292),(1622,4686035998008270356542),(1623,3099395315889445421062),(1624,544961945942654984),(1625,1531277205727518788),(1626,193520556802127),(1627,1585336894333083733),(1628,732949363068038787095003955206),(1629,1153060605445120093),(1630,29058629673),(1631,193520556793941),(1632,153937332346899),(1633,8120664081),(1634,130307430523052),(1635,38386973864503724162400276),(1636,1148540514956067020),(1637,1612345296145506342),(1638,12684566576),(1639,193520556802125),(1640,1788082989398564889),(1641,544759510679549847462585974924),(1642,1585335794821406800),(1643,1711437685778587708),(1644,3579073718800229974060),(1645,1711543788650594349),(1646,15385147562958699274317),(1647,208915598639163),(1648,1837521980522930254),(1649,1612345298225864751),(1650,1261054627659587589),(1651,2924665),(1652,544994935452770340),(1653,66522131365896),(1654,66522131382280),(1655,1603340847884836932),(1656,815249400095285269),(1657,1603336998922854436),(1658,2515249074903823188992562502352900),(1659,4464494909193460293657),(1660,210015244501051),(1661,1288081173763186710),(1662,107606942186589563183054925),(1663,563017030140936221),(1664,1612345298225651719),(1665,990910129817288852),(1666,1153060609606778989),(1667,945892588104301574292467490895),(1668,175930384293947),(1669,108312969494662),(1670,21475860539),(1671,77078319285482020820205758),(1672,10920927381589449711621),(1673,169876224393236),(1674,14094897809208564785231),(1675,1040435979473830023),(1676,8117535783463230546077),(1677,115461676867482286417764446),(1678,21475229743),(1679,1720444884026376251),(1680,544992186337902630),(1681,871594416043331936725246484505),(1682,179776191578188),(1683,631424986680919950936589779111),(1684,25568968752),(1685,96724396308848297212452889),(1686,8412688192243149996164),(1687,222105241526313),(1688,999917878962176132),(1689,69825498415157),(1690,279256163923705876),(1691,4612140935871996657717),(1692,886432171481282684980134993958),(1693,11363649242107861958661),(1694,4686035998008270356540),(1695,1824027674583752780),(1696,1121517267924459668),(1697,1711471770639106140),(1698,3579091739247865643028),(1699,131407076245695),(1700,9445881522747927675086),(1701,8523395679932774531204),(1702,1720444885033402462),(1703,9408979025202096021672),(1704,7859141737249454276765),(1705,69826371108912),(1706,69826371133488),(1707,69825901371440),(1708,69825901371433),(1709,139654017458350),(1710,21475221521),(1711,68727597301805),(1712,66526963810396),(1713,13209309965288424849455),(1714,130307430326404),(1715,1468220762757849127),(1716,1612345298024800335),(1717,828761849185075237),(1718,193520556703823),(1719,855785096216961193),(1720,228700096479252),(1721,1148538315999994054),(1722,563016480049487932),(1723,75264413966151874183225470),(1724,9408961004756541432034),(1725,131407076188294),(1726,131407277514886),(1727,119859250946199),(1728,981902380739747991),(1729,1153058408234418329),(1730,6936791021115223023769),(1731,4686036004056188305456),(1732,1139547610023657656),(1733,1148554809278398648),(1734,544986138285875220),(1735,9335065929974743072916),(1736,633901773896644844117984641221),(1737,14021128846212858413116),(1738,1540298698834763798),(1739,999917878962176153),(1740,563016480385122333),(1741,38386973864499874327928852),(1742,7969961822626411495577),(1743,1657384043010195473),(1744,436899747228958742),(1745,126458804101254),(1746,69521204589670402033369222),(1747,1035946675980648595),(1748,1720444883556876350),(1749,495449291499372592),(1750,65289927187891973176492167),(1751,1049447026616762533),(1752,37782916823603376103587876),(1753,7969822190145161560199),(1754,37782510954696409709248534),(1755,3689691126247949647876),(1756,8412674663849263308932),(1757,68915560935102388437680260),(1758,9335178527112722612397),(1759,8376949631491195938415345142317100),(1760,1148557009174143198),(1761,9187550532977523703905),(1762,193520556761168),(1763,8486358059002610696360),(1764,1121526065091354820),(1765,972895731307823254),(1766,1121523316177813639),(1767,202322018680940),(1768,1121527164602982497),(1769,1153058409308528824),(1770,115465033918152339079438415),(1771,33249260510085932839911446),(1772,4686022493257306194000),(1773,9445881505702410076332),(1774,1013430876867567764),(1775,9445872506202488479932),(1776,841854843980283950403901104210),(1777,8449437547608159789189),(1778,972895731307823239),(1779,1603340847884836900),(1780,572025880273862718),(1781,1126026915805282482),(1782,990910679573217413),(1783,65288783422205409042309253),(1784,238045945315348),(1785,1261037034668236822),(1786,12987079838376353505309),(1787,25692699239116721896177684),(1788,8302025742199402438809),(1789,572025877857550365),(1790,175930249560117),(1791,1387155418031472669),(1792,1067452079008948356),(1793,5192923331761277002917761473871892),(1794,9335178530960543547549),(1795,14647165178680061501444),(1796,14093884481149256319025),(1797,9335178538108174377117),(1798,2924853),(1799,972895731106570390),(1800,1121518367436087446),(1801,9187325324955051303060),(1802,36875853429412795251048468),(1803,76775054668777454925660310),(1804,1148557009912316094),(1805,972894631594926228),(1806,9408879927867479834831),(1807,9408960992110882447510),(1808,1711436586065633333),(1809,2924865),(1810,1153058409308528856),(1811,1148554809748234456),(1812,999917878962176135),(1813,130307430326444),(1814,1783494178157273166),(1815,1121518367436087431),(1816,972895731106242695),(1817,5192923331458787924176897320853652),(1818,9445881521098660233422),(1819,1387137825643929620),(1820,9335025395928627650713),(1821,1139528917520195737),(1822,77380587521264590978752660),(1823,9335178518314481852525),(1824,1130525566757953671),(1825,968373436022988947),(1826,990910679572709523),(1827,16913375373),(1828,8120664105),(1829,1044962122512498852),(1830,9408852908469007302810),(1831,1153061706366836926),(1832,1153060608667254995),(1833,9445872495206566863053),(1834,1544804498089484358),(1835,175930249388061),(1836,138554371571901),(1837,175926021685289),(1838,999919528296767623),(1839,8301976198754807849113),(1840,77380587633862830483792076),(1841,1121523315305283753),(1842,202317522141225),(1843,1711436585126035509),(1844,9187469458837173674137),(1845,21476401212),(1846,193520556802135),(1847,69521425955105635693084806),(1848,999919528296767638),(1849,101166211055763),(1850,70126147096801536703266948),(1851,175926021627933),(1852,8560329682881567031432),(1853,68010047175511386971357332),(1854,572013783833624617),(1855,1441249748434731068),(1856,1441249748434731056),(1858,68727597342768),(1859,68727597342761),(1860,1148557009912266936),(1861,1153058408100200601),(1862,881490688558824548731148017732),(1863,9335065929974743187652),(1864,1148557009039925461),(1865,1040432680939102358),(1866,7859141737249454194841),(1867,7969880750134456926341),(1868,7969961814927749488775),(1869,1144037465621381325),(1870,1139548160517439581),(1871,11879260222),(1872,1787985130246430726),(1874,103366241099924),(1875,125906229469332),(1876,139654017433777),(1877,1837528577726980174),(1878,1153058409375604949),(1879,4686036004055785652309),(1880,71335183677961894102401192),(1881,108209708004949294739423238),(1882,127008962560169),(1883,1121513417351659677),(1884,4686036005155297280085),(1885,1842018980395655174),(1886,15385147560759206117436),(1887,959366236768223379),(1888,1153061709319880876),(1889,9445872513898734149806),(1890,1013431976379072665),(1891,8449626711987856973988),(1892,15385147558008279416877),(1893,16040902799),(1894,1468229559052197894),(1895,3579078225700204462100),(1896,1878117051278311474),(1897,83021248274452),(1898,68727597416477),(1899,1148541614467629209),(1900,12818784304),(1901,828760198038364208),(1902,99517144965253),(1903,70124486754712069675851909),(1904,12818784316),(1905,1860056471401291838),(1906,631424986680775784063212077078),(1907,12684615801),(1908,81921736646678),(1909,1603411766250586148),(1910,4685909894469320687636),(1911,1261030437329993745),(1912,950360688592978068),(1913,9335097462319832539309),(1914,111234163051921928396480529),(1915,1153061705090981983),(1916,77077802650529023699435670),(1917,1148554809278390456),(1918,1148554809748234424),(1919,70126220951341722831732870),(1920,761196308224704647),(1921,136904768684201),(1922,5030592243528567713122289458528404),(1923,193520556744781),(1924,21475876924),(1925,1144037465621504206),(1926,7748727289405614060789395989651478),(1927,1391662868097286164),(1928,140754200363177),(1929,1139534415213011092),(1930,6235720156976914792593),(1931,6235706646178032681105),(1932,1616862093402497118),(1933,1878069770868924493),(1934,1126026365982359730),(1935,1153060606586691772),(1936,140754200232117),(1937,42540427879313281804546336867707404456),(1938,1540278906014343187),(1939,128106796458149),(1940,1148557008368713906),(1941,1324083581899038729),(1942,12617996332616565071891),(1943,8560118005452407775367),(1944,255042852133805447216663412740),(1945,465523393665058907057361380230751223595012),(1946,999919528229519510),(1948,15717068780756244143063044),(1949,693276647949519180996255301638),(1950,139652338819167),(1951,9482775003198496850098),(1952,1148557009912447198),(1953,9335178530961348853917),(1954,9408852905719624155286),(1955,1139534415213011140),(1956,126041880375618785197236244),(1957,76776087826061569021116569),(1958,999917878961823879),(1959,881443836964103230413219414052),(1960,1720444884026613847),(1961,1540281106178916377),(1962,3763487110841554223108),(1964,153937466564616),(1965,193520556818509),(1966,136904567357609),(1967,977398225181523992),(1968,9371972915174934093956),(1969,707149264137109638),(1970,1697280620208058318852),(1971,191870819483724),(1972,307037240588872628475169177628),(1973,8781695141205238923414),(1974,130857387729065),(1975,75566055071195379098886291),(1976,4685936921015491215398),(1977,885524789128048197636),(1978,1475820599486753849348),(1979,6247229764068414440926157362839558),(1980,14093884489945752133694),(1981,1139547610023649464),(1982,38386973855493776128589844),(1983,65288783422205409042309266),(1984,122060287959187),(1985,11363649242107862130708),(1986,8560118009301034123397),(1987,1153060608667254963),(1988,7822122094977765023765),(1989,8744747577974843482260),(1990,99517547618454),(1991,1697926886695206991),(1992,423386199433093140),(1993,103915929854108),(1994,103366241099940),(1995,15717068780757343856017412),(1996,1783478785128718412),(1997,1031423832416788613),(1998,1148555359906676908),(1999,1540300897388216345),(2000,1071983720075411495),(2001,117661570228361),(2002,3763541157889266212870),(2003,968375086901149849),(2004,7969822190145161552008),(2005,1720444885033345086),(2006,10330559516384411435016),(2007,37782953658532082909397038),(2008,116561924366485),(2009,55616823422432118175875205),(2010,121504155836496),(2011,9187491977934352736390),(2012,9335065929974877429893),(2013,8191327264456402321558),(2014,104465954152614),(2015,1603336999258267693),(2016,33551012259561783922475052),(2017,224854221955118),(2018,37782252628212985899728942),(2019,4612091385279905505326),(2020,97867675459607),(2021,1261045830492782597),(2022,97318457409577),(2023,1711436585126027349),(2024,8191322751510926114966),(2026,126457663250599),(2027,33551491928951996283306028),(2028,1441181021038223381),(2029,1711437685778645052),(2030,7859159753297432559769),(2031,3320765255823988760622),(2032,633902378359523121287243940046),(2033,4021845121114304888878),(2034,572025879065829446),(2035,11363649245956354228265),(2036,126457663250575),(2037,810742502202318997),(2038,13134536697925339521029),(2039,13208332683068834127879),(2040,13134536697924198506501),(2041,210015244632123),(2042,14942047361034562379782),(2043,122414069597323811247767558),(2044,202317387923497),(2045,1711436585126060123),(2046,1837662170403053662),(2047,1842020078028251140),(2048,1711436585125765173),(2049,104465752727702),(2050,27203708975711765798461486),(2051,1720444885033345118),(2052,1837662168523980890),(2053,77078319285482021759746238),(2054,5192910944804581875748044407046296),(2056,1697925787183595597),(2057,222109872152620),(2058,7646782895130091600378376653103148),(2059,8523816977),(2060,34896786078916106694137081771841899567829884280855),(2061,207266330877993),(2062,66524614721584),(2063,1612356293946564646),(2064,14094924830806597419046),(2065,33551012273072582468943916),(2066,8120680489),(2067,1612345298024652847),(2068,65289853400911829846261893),(2069,1657368647431487533),(2070,12545173132139743846429),(2071,21475344401),(2072,6003848288856504240121924827627524),(2073,544983389372227609),(2074,98538375230493961503506473),(2075,202316515500080),(2078,66526292156436),(2079,1148557008301703358),(2081,1387137824704405524),(2082,68628007662391953244709155911043006470),(2083,15237452008780970213426),(2084,12839492374438441771036),(2085,162732351758341),(2086,123323420545420914487631943),(2087,1261055727171215367),(2088,119696644189960585003851861),(2089,544987237797503001),(2090,1711436586065633325),(2091,1387164214124453908),(2092,89471357796387604540751878),(2093,10920688686960572833809),(2095,227057674960983),(2096,1148541615004565708),(2097,1139534415548350590),(2098,945862663279975253389777682526),(2099,1711436585125773371),(2100,139100368904345),(2101,2089311044680134223620899460161575),(2102,99516943638678),(2103,6004316229888901275515296751599620),(2104,208915598770235),(2105,871540618844399624720688406534),(2106,202317387915335),(2108,1044962122311188615),(2109,1387137825308483604),(2110,1333091880732368901),(2111,162730472546309),(2112,123324527485173324740878398),(2113,63473212971787544124152450113423786012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753221,get4 s2753221 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753221 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbd2366c2e51099 0x1c7a1b8c1d106e2 0xbc41d98eab05a2 0x75c23a84770fba) (w 0x61a741c4570ac2 0x270c4aa8e830762 0x75c05e87a510b2 0x218c3c2885712be)) (q (w 0x1462751c4570d02 0x11cc67984d71f32 0x3aec58c88091d46 0x3a0c07780f101ba) (w 0x115c13181d7017a 0x218c3d28785012a 0x257c42c89551386 0xf8a131c68110ae))) (q (q (w 0x108c7324cf3a06e 0x3aae3e28ea3882e 0x14341b482f503aa 0x1e9423a847709be) (w 0x270c42f884510c6 0x3cde22b868110b2 0x33ca7abc50d030d 0x34bc53686bd07f2)) (q (w 0x21644b0836919be 0x1c74340885f108a 0x11c406e80f11d76 0xfe47554cf39e6e) (w 0x21644b08a6d0d7a 0xbac340885f108a 0x218c3c2895f017a 0x1a0442b847119e6)))) (q (q (q (w 0x98c79b80f108ae 0x15841f14cf3812a 0xbac7244eab9d76 0x3cdc67984731eae) (w 0x257c4318785012a 0x21644e1826310ae 0x3a0a679c4570d02 0x75c78d80bd030e)) (q (w 0x1e1404a845719e6 0x25544e188630f4a 0x1a0442b895f10b2 0xcfc1d3418784c6) (w 0xedc00182d5068a 0x1efc3cb878d0f86 0x11dc1fb84df10c6 0x1a0442c89c308ea))) (q (q (w 0x3a001c56108ae 0xc04a42638266 0x4ac38d4003830e 0x2d640c642d582de) (w 0x8b410382b11a5e 0x6400d90590452 0x1ddc16a871f0042 0xfdc3cb83e30f2a)) (q (w 0x63615d87888037 0x1e144308ea30035 0x211400188630ec2 0x11dc04a84df10be) (w 0x1a0442c89c308ea 0x43e2400388ae 0xedc3e3876e8037 0xf402287390453))))) (q (q (q (q (w 0x1f14000841d092a 0xfdc00182d58002 0x257c23a847709be 0x216442b87851386) (w 0x25422b868110c6 0xe04a8551030e 0x1c0415d8ed91915 0x6340c587de867f)) (q (w 0x1a0442f88450576 0xd165328c1c831b 0x1c6e16b8bf5045e 0x1dbe2b0801f0f89) (w 0xffe15d83ff0ab6 0x634239885f108a 0x115c34088591386 0x2d660e780bc831b))) (q (q (w 0x1544001818d0129 0x18940fd4003812a 0x32e612d8cb8831b 0x1254022803d0e71) (w 0x1d243c6876d083a 0x1400080f30e8a 0x10747d2404592be 0xfe416a8db68e73)) (q (w 0xdbc2398a6d0d7a 0x115c06d80ed0a22 0x218c3c28187012a 0x257c42c89611386) (w 0xb56110868110ae 0x1d2616b83290601 0x217c42283ff0129 0x1a0442c89c308e6)))) (q (q (q (w 0x16ca1ffc4570442 0x79442682270bbe 0xd7c1b686b11a5e 0x38b43cb876b1c92) (w 0x3e5c05d8495083a 0x40cc0c384571e72 0x215c4af88630f0a 0x88404a84d70d02)) (q (w 0x1434022907f0a1a 0x25422b83ff09ae 0x218c3c29033030e 0xb54110868110ae) (w 0xb563e483b6808b 0x137c23b85610f89 0x11423a850d012a 0x1a0442c89c308ae))) (q (q (w 0x412c23b43ff8442 0x1e1442c89c3008a 0xffc22b868110c6 0x1252001c2210006) (w 0x1af2022c22b007a 0x89a1ffcc731752 0x27e426fd06b19c6 0x3e5c24a841d1f4a)) (q (w 0x1a5c2e0861f017a 0x25453686b90d7a 0x1e141109033030e 0x257c78d896110c6) (w 0x11cc1d988571496 0x115c33d88591386 0x2ec79c45b38006 0x17042dd80bd109a)))))) (q (q (q (q (q (w 0x16ee4af84e11ff6 0x747f685b120b1 0x760798001002a 0x213416984df0f1d) (w 0x292c2e286ad0c3e 0x19c11542d38b62 0x27e43988d2f1aba 0x3e948358b450f2e)) (q (w 0x2e424a841d00cf 0x81402244df800a 0x1e343a08d2f083a 0x3cc79c87450e96) (w 0xecc1b685bb09be 0x36342398cdf0b66 0x61c04a903308ae 0x270c43187850f7e))) (q (q (w 0xc42c8f1b12c2 0x884340885712be 0x3ce5fb8f9c808b 0xb5c19481050605) (w 0x81645788eb118a 0x74c2e0907100cd 0x4ac24a8fa505a6 0x1426b895f0f2e)) (q (w 0x25481984570ac2 0x255443187850f7e 0x215c42c8f1b12c2 0xecc02282210d02) (w 0x41c469740678006 0x2f424a85c1206a 0x1f2c58c812d1fde 0x19c2b08b450f2e)))) (q (q (q (w 0x218c3c284570766 0xc42c8f1b12c2 0x1a0442b8a4b12be 0x88404a804509ae) (w 0xb4c2de85c280cf 0x135c39c42d38b62 0x125420e879705a6 0x1e1400280b90176)) (q (w 0x7205dc4d712be 0x38b200ec7470eea 0x11dc05d801d0ac2 0x40cc0c3845700ce) (w 0x25544e188630f0a 0x215c00188591e36 0x88404a80450d02 0x11630985c8803b))) (q (q (w 0x290c11382831589 0x187c05e82a91632 0x1af406d80ed0b82 0xdbc1b18c0908e6) (w 0x40cc22b801d0a22 0x270c43187850006 0x215c4af885912c2 0x154404a401d8d02)) (q (w 0x7448140678442 0x22bc19f88b88177 0x3e745fb8aa28553 0x1a7c117830105a7) (w 0xcfe49482d70652 0xb5c194822f1bb5 0x34404a85450e02 0x21644e1845708ea))))) (q (q (q (q (w 0x2c6226fc2210d02 0xca406d830316b2 0xcfc26f818905ae 0x15842ad8b450552) (w 0x1e1404a85452066 0x19c42b895f10c6 0xec41d9847501a2 0x1a0442c89c308e6)) (q (w 0x2ec00184570442 0x158c110818711ca 0x1be20c4c221012a 0x1c0434f89b7145e) (w 0x229c45788b9116e 0xaec0998eda8553 0xca407c8109001e 0x376a26fc33f05ae))) (q (q (w 0xca416b8701136e 0x2ec26f89050ab7 0x19c0c484f30552 0x61c04a8545003a) (w 0x61c47282212066 0x114c521401d8442 0x216400180950576 0x884340885f108a)) (q (w 0x1a744524003803a 0x25841ff401d8006 0x2560748a4480cf 0x184c33d806710b1) (w 0x2ee6168ea480cf 0x61e66f8cdb0f1d 0x61c3ef827d074d 0x6260208494830f)))) (q (q (q (w 0x35c7ff814b0e3e 0x198417643ff88ae 0xca4193801c88a7 0xffc1f783e289bf) (w 0x257c431875713ea 0x270c239801f10ae 0x363422b867b10b2 0x16ee03c88928b67)) (q (w 0x392a0c3c71d030d 0x9541d245bd8c0a 0x1e3a2e1c2ed1eee 0x19a2efc35b06ca) (w 0x1dbc26f8d8d01a2 0x19ec42c89c308e6 0x1af2033cd8d08ae 0x34403383f91576))) (q (q (w 0x270c23989611b1a 0xb5c22b867b10b2 0x2aec35c406789be 0xb5c26f806709c2) (w 0x21644b08d8d01a2 0x3a447540678cf6 0x114c35c44e1915e 0x399c1b485c10d3b)) (q (w 0xc46946ad91ca 0x1ce603388e48d63 0xbb4114c22903c5 0xfe435c86611d92) (w 0x1ab439c8e6706d2 0x2584239801f00ce 0x218c42c87a51386 0xc22b867b1b1a))))))) (q (q (q (q (q (q (w 0x1ab60688d8c80cf 0xfaa033c0671205 0x151c2d945318a62 0x8bc16945b38a9a) (w 0x1a7c6c680d11d4a 0x137c16b801d1172 0x233c3808dda85a7 0x38c515822f118a)) (q (w 0x21644e1847501a2 0x137c16985b30d02 0x19c2a2845705ae 0x16ce2d885c685a7) (w 0x3ca39cc6250da1 0x2a8c79e80f38d3e 0x36340688301045e 0x137c16b8545091e))) (q (q (w 0x376c4e18de08e8b 0x2364340870110b2 0xb5c001845711c6 0x1c0405d474789be) (w 0x137c356833f0e97 0xb4c3a289050e8e 0x229a169c0670a8a 0xcfe58888a301de)) (q (w 0x23b43a2c0e91161 0x1db61bf89ae8e8f 0x222a3b7c7010a6a 0x1dba445c1c3189e) (w 0x13843808c8b073a 0x2392522cd8d067e 0xd944fc42d385a6 0x714627888c94db)))) (q (q (q (w 0x1db445f4abb8382 0x1c04645839d0566 0x363416980ef11f6 0x241403385450aa2) (w 0xb4e07383fe80cf 0x8bc079c0f31545 0xc723b6c2d71d4a 0x28bc5acc00f042a)) (q (w 0x2b4c56d8f9503ce 0x226256dc2d7070a 0x7bc2de4ba9989e 0x1d5c4af83fe9813) (w 0x1a04073886310ae 0x15841ffc3e3207a 0x22bc03384d70a1a 0x34481e4c738aa2))) (q (q (w 0x31cc493876d19e7 0x236426f8545115e 0xd12639c5510006 0x3ca6f0c1e703da) (w 0x14444938f950706 0x31cc09f8de1040a 0x19c2a2800311b2 0x3ce26f82d70aa2)) (q (w 0x35ba102cb3b18e1 0xe045a38c71945e 0x8e2639c2d71d4a 0x28bc0f38d6f9d3e) (w 0x854025831d071e 0x85419082d7027a 0x31cc07e810f001e 0x123c16b84df0d62))))) (q (q (q (q (w 0xffe1ff88a29c97 0xe745178b471401 0x158472583fe9403 0x19c288850d09ae) (w 0x2d1c4a4800e87ff 0x400c18e812f0422 0x3c0408282d71402 0x22fc26f81050382)) (q (w 0x144435883ff1293 0x721ffc0f300ce 0x392e00188e10ab6 0x31ce81e80d118e5) (w 0x23343808c2d13ad 0x3a0c071903c9d07 0x392c26f82a918e6 0xaa42ad89028553))) (q (q (w 0x13cc2a880f307fe 0x23aa079c54500ce 0x3cc47242a98aa2 0xffe1ce8ec281e7) (w 0x31ce34f855b8df2 0x4cc5044e4b8e02 0x3ad46c989209413 0x12541e383cd1246)) (q (w 0x115c2388ebb025a 0x364e001850311b2 0x1adc58c85c10035 0xbd433082d10042) (w 0xf8c6c9847705de 0x143426b84571c5a 0x270c43187a506d2 0x257c42c896112aa)))) (q (q (q (w 0x3cc033867b10ae 0x3f2c402401b8ac2 0x21644e1845708ee 0x201634088630eae) (w 0x1d5c40281271be5 0x22bc270868110c6 0x6c07982e30aa2 0xbbc1ad845a900b)) (q (w 0xecc2d88b1905a2 0x1e2222dc9c308ee 0x23140df8899057e 0x6c33d885f108a) (w 0x201603388050aa2 0x3e7404483870355 0x194c15f862f1132 0x11dc06888050f12))) (q (q (w 0x216442f89c3108a 0x1a7c27984570cf6 0x1e541fb83f107fa 0x19c26b85450ac2) (w 0x154400d8927118a 0x9541ca89f88037 0xbd43ef8a0d059e 0x19ec43187a51bfe)) (q (w 0x6c287836701de 0x3cc03384d70ac2 0x97c3b381e28037 0x8435b8b690b82) (w 0x33dc43682f50cc2 0xc07481290246 0x2f7475a88fc900b 0x12541e383cd11fe)))))) (q (q (q (q (q (w 0x115c2388eab025a 0x1434469896112aa 0x1a0442c885712be 0x1f125eec00309ae) (w 0x198401086b70b82 0x2f7423b82ef05ea 0x115c28683690ac2 0x270c43187a509ae)) (q (w 0x3cc340885912c2 0x392c48140f380ce 0x6c279854501e6 0x7bc7ca401b80ce) (w 0x6e00d890480cf 0x228a079c48f1e79 0x3f2c23b47c595b6 0xb4e22b82d31ffe))) (q (q (w 0x229c45b84df0f89 0xb4c82647c5803a 0x271c24887c505a7 0x21843ab89c312be) (w 0x2f44431885910ae 0x358428185050cf6 0x2523e2c01b08ae 0x271c24888a905a6)) (q (w 0x21843ab89c312be 0x2f44431885910ae 0x6c22b87c50d06 0x109c21b857485a7) (w 0x28bc56c47c59916 0x16fc0c2884c95b3 0xbc41778d3b0e3e 0x2804801418588ee)))) (q (q (q (w 0x23344798bdd820a 0x23426c9c1b311c2 0x2242741c8bb20d2 0x22460df8585088a) (w 0x2c6431283b311d9 0x11dc09586d520a2 0xe1c4488f0501a2 0x123c2378adb15b2)) (q (w 0x11c08f857b0cf2 0x224634f84570922 0x30741c181e71f29 0x3a0c44888bd15b7) (w 0xc08f81b31b26 0x21844e388591386 0x2f4433d885712be 0x3584282850309e6))) (q (q (w 0x1792169c01b05a6 0x27e40ba81bb0c6a 0x1f6c17a82cf06ca 0x3aec23b802105e2) (w 0x325c58c8fa50eba 0x37140959051082a 0x270c43187a50eca 0x21844e38a4b10b2)) (q (w 0x215c4af8491008e 0x13d45e884570cf6 0xb4c6b085050a02 0x2a8c36941bb8036) (w 0x1d7609388ae85a7 0x36345e8812707c1 0x38c05d88b69123 0x3634068801d1122))))) (q (q (q (q (w 0x22cc67183a88177 0x2b14071836f1162 0x3a4c1298891071e 0xb5c56c8ea7128e) (w 0x1efc068801d19be 0x2c64525896110c6 0x215c4af8491008e 0x115c239801f0172)) (q (w 0x19ec42c89c31b1a 0x364e00d8bd1023e 0x2ec0718701116d 0x36343ae8d931122) (w 0x2ee0dd801b17a2 0x22da3aec75d17a1 0x2b244514891824e 0x49c4518a011b27))) (q (q (w 0xb5c4a38321042a 0x2f4408f801d0a22 0x2b644db88909403 0x745e8811f1402) (w 0x6c05d84f30eba 0x414c45340bb8376 0x229a05dc01b0176 0x2ec5e884df024e)) (q (w 0x3b40c340bb8036 0x115c23a836f0172 0x1efc42c89611386 0x11d41f0867b10c6) (w 0x11c42c89c3027e 0x19ec42b895f0922 0x2f720c3cbd108ae 0xf8646c88c50666)))) (q (q (q (w 0x307408281c10409 0x6cc00189491176 0x1444279811f0006 0x2f4408f800307c2) (w 0x61e47281870a22 0x30746f0838305fd 0x2f4408f833305ae 0x81600188d9124e)) (q (w 0x47c16b822f1839 0x2f4435680030366 0xf86472801b0176 0x47c5fd8ec3128d) (w 0x23845e8869f0e02 0x1d2c48144df8006 0xf8410284f309be 0x6cc00d81bb030e))) (q (q (w 0x41b2356c0030176 0x1ab407c810918ae 0x6cc26f8bd1023e 0xf8410284f30006) (w 0x6c0dd80bb030e 0xda440240bb91ca 0x21644b088630f4a 0x8404f41878d02)) (q (w 0x6ec00d875c840b 0x2c6439d8a0c87c3 0x137e1b480b901e2 0x8435b85c1013d) (w 0xbd423b866105a2 0x137a356c45705de 0x47c1968ad904a6 0xc46c83690d5a)))))))) (q (q (q (q (q (q (q (w 0x25844e188630f4a 0x137e023868110b2 0x2c6439d81bf1751 0x3bc0788f05118a) (w 0x123c23780d10172 0x47c56c82530cf2 0x1d2e00188d9065a 0x2c64166802105e1)) (q (w 0x1d761c7873b063e 0x11d417881850409 0xe1c36a418588ee 0x248446288058c4a) (w 0x2b144fc845b09fa 0x80c1e485e50c6a 0xb3c74983211246 0x292c0c282cd0cca))) (q (q (w 0x47c56c82530d3e 0x4ac1fb84f3065a 0x270c3a5847508ee 0x11c26f892710b2) (w 0x115c42b895f0922 0x236434088630f4a 0x6ec1f08bd10006 0xbb21f0c01b0176)) (q (w 0x1e3a22dc36503ba 0x8e226fcf7706b6 0x61c454474b8096 0x194c15f8446830f) (w 0x3b04317865520ea 0x15a41f583ed0c52 0x18443808a450ade 0x3e2c39d888a9123)))) (q (q (q (w 0x14d4380898104a6 0x1cec1a3878e9117 0xadc15782eb05d2 0x136c26e86550b92) (w 0xfb431185190e8e 0x18bc2b7856907d6 0x222c5178ec11916 0x2604308889108e2)) (q (w 0x1fa440485350e02 0xcfc45b871d1632 0x2e407780f11d76 0xf8417180d101d2) (w 0x216442f884512aa 0x257c2488187008e 0x2f4422b868110ae 0x6ee0dd80bb0036))) (q (q (w 0x80c10b85e51165 0x28bc76083250c5e 0xe9226dc665059a 0xb943c7873b055e) (w 0xecc2e2871d1632 0x136c12986251162 0x26043088665059e 0xbbc1ac89d685cb)) (q (w 0xb9445b847509e6 0xf8445b87010256 0x1e943df811f003a 0x11c525895510c6) (w 0x215c4af8491030e 0x11d4279801b17a2 0x270c22b81bb08ee 0x414c05d868110b2))))) (q (q (q (q (w 0xb7c74941878036 0xe9c15a873a8377 0x71444642b58fbe 0x3c5444942e58382) (w 0x47c15a88d305ca 0x9541d644db81a2 0x3c458c84da8b93 0x7dc1b486ad01ba)) (q (w 0x1e943df800308ae 0x21644b089c310c6 0x2aea0fbc0470d02 0x285c56c82530e76) (w 0x177c15a44db8382 0x3e2c4c042b59aba 0x227a356c7010a6a 0x1ab445f4747856a))) (q (q (w 0x2b640b180790e8e 0xc46984db065a 0x1a0443187bf023e 0x1c7407780d103ee) (w 0x37402380f11632 0x1a0442b895f0922 0x61c00d8bd108ae 0x28226dc0bb07c2)) (q (w 0x1054210878f055a 0x1cbc5a2905700d6 0x1c4c38e8b19013e 0x13f416782f50042) (w 0x223c0958dff06ce 0x11d41fb80471176 0x2aea035c45708ee 0x4ac56c82530eba)))) (q (q (q (w 0x1e9408f8003142e 0x270c22b847710c6 0x2860e0868110b2 0x2c6404f90570745) (w 0xd9c16882f50042 0x71403580a11bfe 0x1efc09f80030382 0x11c431873f0f4a)) (q (w 0x21644e1845708ee 0x3dc669406b8d02 0x1ab41c382750ad2 0xc7c1cd89811c96) (w 0x1c040958185059a 0x13cc481832d15b2 0x22fc08f845708ea 0x3a4c47f40a1808e))) (q (q (w 0x2c645a283c9065a 0xb3416882f50042 0x2846ff836709fa 0x1e9408f806b0d62) (w 0x12440fb804710c6 0x6c5e8885712be 0x11d41fb83e1030e 0x270c22b84db08ee)) (q (w 0x6e05d868110b2 0x233a035c3b31535 0x28606880e31456 0x241205dc2d71d25) (w 0x10541f1401b8036 0x161465b8f5b1ffe 0x9420c2c54f01ce 0x2a8c599418786ae)))))) (q (q (q (q (q (w 0x9d62b1801a83ef 0x6cc16b8ee70601 0x3e941b58bae855b 0xe6437183a7083e) (w 0x11dc45d84fd07ee 0xab406881051b1a 0x33e45e88491008e 0xc22b801d04ea)) (q (w 0x21644e188630f7e 0x19ec42b898912be 0x18e436f401d8036 0x215c4c48c3c855b) (w 0x23f21cdc01b0cf6 0x7c7f843a39d4e 0xe8c67e83e30e3e 0x197434c86e3083e))) (q (q (w 0x25544e1853f0732 0x11c00e898910b2 0x215c4af84570922 0x9d45e880b90cf6) (w 0x1c7c84040b98036 0xe8c1d983990256 0x115c24880471312 0x363423b83f712be)) (q (w 0x115c42c89c30172 0x9d45e8867b10ae 0x3e9200ec01d0036 0x1a64371841f1b52) (w 0x11c4c4853f0732 0x215c4af84570922 0xfdc00d8bd10cf6 0xe8e6fa88be8173)))) (q (q (q (w 0x3446c680b908ed 0x9d442c89c3003a 0x33f200ec67b08ae 0x2e64aa89c30b62) (w 0x291a00ec01d11c9 0x17a21f0c2e309c2 0x20e41d244db871e 0x1ab631c86548bd3)) (q (w 0xb942ddc5bb02c5 0x218c3df82e5856a 0x11c38e8b190cf6 0x34406e80ef01e2) (w 0x270c4af84770922 0x2f4442c8857023e 0x9d400e84570cf6 0xad444c473f865a))) (q (q (w 0x1c7c82688c5037e 0x11c782871d1632 0x34406e80ef01e2 0x257c4e384770922) (w 0x218408f87bf1386 0x2f44431885910ae 0x115c247846f0cf6 0xcb413a801d0cf2)) (q (w 0x18f426f473f8e7e 0x33f42e183d106ca 0x198432e86e32102 0x200c824853f0732) (w 0x2da438e871f0f9a 0x3bc07880470e26 0x262423b849101ba 0x1e944e1895512be))))) (q (q (q (q (w 0x218c42c88570f7e 0xc22b867b17a2 0xe6c13a801d0036 0x1c7c82640038af6) (w 0x124406e80f1008e 0x270c4af89c708ee 0x2f4442c885710c2 0x9d400e84570cf6)) (q (w 0xf4400183e087a3 0xe00e84570e7e 0xfdc59883992105 0x257c24889890af6) (w 0x6c33d885708ae 0xc1cd8275003a 0x40640918f3a87a3 0xf8602383f708e2))) (q (q (w 0x137e8098baf0dc5 0x1e5c26f83650085 0x14fa021c3f70f2a 0xf2402144df8d32) (w 0x85c2c289228087 0x107c371838f0646 0x137c0218fa5082a 0xcb41fb8cf91662)) (q (w 0x271c2488047023e 0x215c430895f1312 0x6c22b867b17a2 0xc1cd8275003a) (w 0x9bc12844df87a2 0xf861f088ae8b87 0xf8427a804320e5 0x11c1fb8cf91662)))) (q (q (q (w 0xe6c4a684570922 0x262443187a50eae 0x215c4af8861138e 0xf4426f801d0cf6) (w 0xe00d82750006 0x6e10587751689 0x11c58c871d05c9 0x47c3df895f0922)) (q (w 0x19ec5e8886310ae 0x374068832d04ea 0x11ac23a80f101de 0x10e00e800308ae) (w 0x226458c871d0569 0x231424881bf008e 0x3c43df895f1e0a 0x47c06880dd01de))) (q (q (w 0x36346b0886310ae 0x123c237867b17a2 0x10c22b801d0cf2 0x10e0018275065a) (w 0x7400180951151 0xe358804308ae 0xbc4177825b03c5 0x842df8db6803b)) (q (w 0x10e23b82f107ee 0x17f204ac2d710b9 0x17ea13ac6071dfe 0x22d215ac5fd1756) (w 0x2412172c8cb01c6 0x2d1c108831d073a 0x3bf21cdc2d70602 0xe6c47243d18c12))))))) (q (q (q (q (q (q (w 0x11b41f4864887c3 0x1962235c6770dfa 0xc48044df969e 0x19dc065800e8b7f) (w 0x85c1a686b18b6e 0x2541c68b631866 0x8bc1808ea70d82 0xe3659f81ed05ae)) (q (w 0x28e43b680a11171 0xe3606885bf071a 0x22e239fc5511249 0x30a453288cf01c6) (w 0x2dac235474781a2 0x2545fb82170b6e 0x1db460e8a2f1f3a 0x8bc0f6874710d6))) (q (q (w 0x3a9c1c6873f167e 0xc247846f05ae 0x23c204ac54501a2 0xaa419f8003104a) (w 0x158c1f0809511ea 0x3b74532409581a2 0xe3c4a589028553 0x28ac5a38211063a)) (q (w 0xe3606882d70602 0x47c1f0c4571849 0x1cfe36c8c2908d7 0x19dc6c083e71cc1) (w 0x1c1439586070b6e 0xb5c23786911206 0x3a9c247873f0a7e 0x47c4a687ff110e)))) (q (q (q (w 0x1cfe06886d91852 0x30ac28885031189 0x23346fa89268ebb 0x231407188ae8edb) (w 0x371432883a88fd3 0xe3c3718a650fd2 0x1db45518211063a 0x221c1c6873f0eba)) (q (w 0x1ffc3df8961101a 0x253440087f912be 0x30a40f68359023e 0xb5c2df8b3f0602) (w 0x25636c809501a2 0x23921c6c1290e39 0xa7c5d54095812a 0x25340c284908ca3))) (q (q (w 0x61622b87ff138e 0x314c49d834505c9 0xd1606882d7045e 0x30cc18e82170d61) (w 0x1d1c4358c1d145e 0xd1459f822f03da 0xc16b8ea70736 0x25604a88e501a2)) (q (w 0x140c1a2c3991ef9 0x1d1e0938c248e7f 0x1ffc41788871821 0x25546f3475d8ffa) (w 0x14144e2476d839e 0x312a401c4571bea 0x2c6a42ec4250cba 0x462445c69306de))))) (q (q (q (q (w 0x29945fd488d9726 0x361459f8b4703da 0x2172448c2d7020a 0x14fc67c86e309ba) (w 0x221c1d481b9037a 0x1ffc3df876512aa 0x26a44a688010ff2 0xe3c1f0892f177a)) (q (w 0x2d1c13c8211063a 0x2cfc18081cf06b2 0xb5c2478ea71456 0x1d2c09e485d8db2) (w 0x2d1c108831d0522 0x123c3a5c2fd05ae 0x18dc7a7494981fa 0x1b8c32e86990c72))) (q (q (w 0x2554443853f19f2 0x158c4a687f90ffe 0x27404b49c59162 0xf8c3ca873d1586) (w 0x1374145842507ee 0x6e40de84770dc6 0x1d944e18887028a 0x20043fc87ff0eae)) (q (w 0x115c2b189a9129a 0x30cc1c789c5012f 0x73c235813d0072 0x3f44a48b6100ce) (w 0x254247811f10ba 0x2762df88910306 0xc8410a8ac91851 0x27616b86d9013a)))) (q (q (q (w 0x2412145c0fd0e95 0x1376619846b945e 0xa2c5b081e7027a 0xc82145c0fd091e) (w 0x43c145873d98ae 0x224404e839b01fa 0x299204ec5bf05ae 0x14fa145cb3f03da)) (q (w 0x19dc348856317a6 0xe6e16b8ea70b6e 0x17fc3828ac707b1 0xe6c303872b0d1e) (w 0x123c237813d0196 0x109454d439b823e 0x11dc371801902de 0x221c0a281b9037a))) (q (q (w 0x1ffc3ab87651386 0x143c27e88010ff2 0x158c04b89a9129a 0x27145fb839b0072) (w 0xc6c36083e11546 0x3a9c08f8457071e 0x2cfc0e782d70602 0x2542df809d0516)) (q (w 0x85c55686b0812f 0x30cc18e81458422 0x2cfc18081ed012e 0x25e2df82d71d4e) (w 0x223406081331309 0x123c23780970182 0x3e40074097813a 0x115c44588be82df)))))) (q (q (q (q (q (w 0x300433b41b99206 0x4640f385b7018e 0x2a8c5298b6100ce 0x85461489870372) (w 0x25c05d8bfb0642 0xb5c04a846f0db2 0xc7204bc09d0b7e 0x51416b822f08d6)) (q (w 0x7b416b83011d4e 0xb5c11784dd167e 0x3c0848b92828b 0x16fc04b81450182) (w 0x4cc08c41b9891e 0x5140dc80c10012 0x25c04e85bf08de 0xc0455186c0812f))) (q (q (w 0x18241e88b76828b 0x115c58d88be8373 0x16dc33b86911206 0x3e40638b8d0372) (w 0xa2e16b848f08de 0x28d443c8b250d79 0x115c45f8511166a 0x9412186091206)) (q (w 0x944133828b0e7a 0xd6417e83491546 0x2d8c5fd81450176 0x30bc007428b85ae) (w 0x19c0f385b704a2 0x5141458a5316c2 0x2d8c5fd8321042a 0x16fc04e80970176)))) (q (q (q (w 0x25647282d7012a 0x215204bc6ff135d 0xc8c303896d0ca2 0x1a2a04ec3210ce6) (w 0x7ac5b241458c0e 0xcbc19388f08517 0x20a204ac003012a 0xec43ca42fd931e)) (q (w 0xf4638089d28737 0x1752212c701084d 0x3682235c5d71512 0x2c647cc44dd823e) (w 0x10142bc85a28bff 0x219c36783e507ce 0x19463df884a8af3 0x22fc7058385178d))) (q (q (w 0x2a22358c0d101c6 0xc1c2eb85d504e6 0x1cf60f7860917c6 0x175c2ea80331679) (w 0x1e561cb894a8e97 0xc0418382d913bd 0x10fc1e48b8290bb 0x18647d7488d8a9a)) (q (w 0x148c29983ea9123 0x252632e8f4e8a47 0x19524c2ce8d08e5 0xc124c7c65b0832) (w 0xf0c54f49a98702 0x27163208dc0935f 0x171a298c5210a61 0x25543cc847705d2))))) (q (q (q (q (w 0xe5c2f449df9386 0xbd482b81df102e 0x1edc44087f50f4a 0x2dc22f4c477190a) (w 0xbbc3d1c7a30eaa 0x29166f8887a9403 0x29143f686611401 0x49c04a80e906d2)) (q (w 0x262429f89049403 0x2541b4882910de 0x291e15786ac948b 0x291652286931209) (w 0x2ef47c84a898e06 0x240a54dc0e9091e 0x1faa544c5bf1512 0x1b3623b8a250d9a))) (q (q (w 0x375a54dca9b116d 0x23f2556c55f0792 0x19041ec4a899512 0x24e43a3893a958f) (w 0x25e41774b1b916a 0x1e3c50d895f189a 0xe543a7874d056e 0x34d40a3897d0722)) (q (w 0x3a43cf850d024e 0x210e4de8842967b 0xc7a13ac21704e9 0x1d1c4d149bd9cd6) (w 0x1824781800308ae 0x2d3e381857b120a 0x2a225b5c0211909 0x2a6a5a7c5bf169e)))) (q (q (q (w 0x2543048f030992 0x2a242df8703169e 0x368254dc70d1513 0x181c47f4b4f88ae) (w 0x2e0e1b48d3296ef 0x3a4c19186eb12d9 0x271c7364ba9842e 0x2543098e6710f2)) (q (w 0x2a2447e88fb0a06 0x115c28184dc977b 0x2f460e78de6978f 0x200a5e9cba7001d) (w 0x181c5d44bdd81de 0x2ef65de890297c7 0x2682612c5511f21 0x11bc38481b90006))) (q (q (w 0x1824781832f091e 0x6e65448a9b177a 0x3c20480771541 0x19cc16f85d70baa) (w 0x7c13f49a19e5e 0x270c75e83a908ea 0x1a5434b87bf0eca 0x2064407812b025a)) (q (w 0x13ac6d08c3b1556 0x268418f838f0aa2 0x1c2456c825303d6 0xcbc1b4860908ae) (w 0x2a6c5de8bc70a06 0x9fe04a81b91512 0x3af423a801f0685 0x4b41e489c312c2))))))))) (q (q (q (q (q (q (q (q (w 0x368456e880f0256 0x2f8c459855109d6 0x115c5c1827f1172 0x140c19783690b72) (w 0x2ef40dc8bc71552 0x6e648180951536 0x27e213fc63713f1 0x1a3a1a1c50d09f6)) (q (w 0x381c39d49a18c12 0x2a6e58c873a9513 0x3aec30c861305a9 0x3af423a8e6701e2) (w 0x203c09689c312c2 0x115c2a884eb1b42 0x25e216ac50306d2 0x182478849798a8a))) (q (q (w 0x2a8452288fc9543 0x22a2522c1b90b7e 0x2ef62df832f104a 0x29125e3c12f0641) (w 0x13243464a45977a 0x6e452288b70672 0x2c945004a458b7e 0x29140dc85bf1542)) (q (w 0x280619781448373 0x23ea0dcc1b91205 0x6e60dc809505aa 0x240a16ac6090d15) (w 0x144445141b98372 0x2ef61e68f30948b 0x6a617cb891b51 0x2ab47a883cd0506)))) (q (q (q (w 0x2e46518da92042 0x88422b85b10c62 0x221c3fe882f0ff2 0x196200dc94d0ffe) (w 0xe6c23a47fd888a 0x286c4e18dff08ee 0x1ae1d8806a8737 0x20be074839b1ae1)) (q (w 0x199433086cd0bd1 0x1b36168806b0bd3 0xf8c5628615148d 0x1e9469d871f1632) (w 0x37dc3fa836506b6 0x48c035c06b08ee 0x1b341cd882f1082 0x3a40dc86ab08ae))) (q (q (w 0x6240a4482f812a 0x626094874f0ff2 0x25d2556c71d2025 0x1aa625c09501d2) (w 0x1ae366839b1082 0x404c3db82b70759 0xd9c6ff8af31436 0x3ffc38e88090a32)) (q (w 0x115c23b84750766 0xe6e094812301d2 0x37547bc83a10cb1 0x257c4c4884505de) (w 0x1fd43f587f10f4a 0x1ac31b83dd0736 0x3a462581230252 0x115c04a81b90d56))))) (q (q (q (q (w 0x834157828c8737 0x3ccc3c790130842 0x1fec3b990570922 0x220c389871d0f4a) (w 0x17a436e83b31112 0x18dc1cd8661059e 0x88422b806b07ba 0x25407481b90d56)) (q (w 0x1ae62581290246 0x415c02190130f4d 0x11dc1d9871d08ea 0x257c82284908087) (w 0x3ffc3e980430f36 0x115c23b84750766 0x1a64094812301d2 0x34ec55686e08087))) (q (q (w 0x1fac3d2898920ae 0x48c07480430fea 0x2ff2021c6990252 0x404c157820d8c72) (w 0x185c630428d8f1e 0x1c74146905703ba 0x199416785e90766 0x48c094806b0086)) (q (w 0x25407484571896 0x1ae15f8d9e8087 0x2ef431989c1127d 0x115c28084f519c2) (w 0xe6e1cc8da8851b 0x18942948a2f0f89 0x3e421d0c9d30da6 0x81417a43dd8ac6)))) (q (q (q (w 0x81650d89c3190a 0x23ea210c3ad0f6e 0x16fc0dc85198e0a 0x17a437f80f28bd3) (w 0x2a52079c1b90b7e 0x17a41cc8ac31c12 0x1ffc44388010f7e 0x3552366c0f3129a)) (q (w 0x1c743c78639055e 0x34cc096836506b6 0x25407880dd0bd2 0x32ac52347a78d9a) (w 0x10fc38f87910766 0x20fc23b8585192e 0x14046df87eb101a 0x3b3c663836506b6))) (q (q (w 0x34cc1cc812d0256 0x6e4355809508ae 0x2c3a079c0f30bd2 0x17a622282bf09be) (w 0x241436687a701e5 0x3ce2df81b90dfe 0x1a32366ca391245 0x1f4e4d187a7865e)) (q (w 0x1252404cb771e21 0x20bc09483cd1caa 0x16fc22b8aa111fa 0x1f4c2ac855f01e6) (w 0x16fc07988090006 0x2a8402188fc8ab3 0x1f4c2ac80f30b7e 0x10e07985bf0006)))))) (q (q (q (q (q (w 0xc8414e82dd073d 0x3c50482151416 0xf1c2dd8fb301ee 0x224c3888079037e) (w 0x18c408f85e90eba 0x2ddc266801b117e 0x2a84788868d11fa 0x16fc247846f065e)) (q (w 0x153c2bd86d901e6 0x6e04a804317ba 0x25544ef86911309 0x32fc5de40439386) (w 0x1fe440784911e0e 0xe9a14ec55108ae 0x1b443088de705d6 0x1efc3e28387071e))) (q (q (w 0x47c40c84d515b2 0x2b744d88581177a 0x255405c804308e2 0x115c06e80f1053a) (w 0x1a7c2d8832f012a 0x15ec2df81b9091e 0x3f82021c55101e6 0x2e643383e507ce)) (q (w 0x22fc0218d4509e6 0x241434f85510e1e 0x15ec0a288fd16ee 0x1f4c1978aa11e22) (w 0x2540018457091e 0x6c07981b90b7e 0x1514279855a8087 0x1a7c0938f9116fe)))) (q (q (q (w 0x1b4a0a2c457120a 0x3a40a2429d86fe 0x3cc0dc80950086 0x374c490401b8036) (w 0x287c23a40439246 0x1b5c30887e6828b 0x30420dcc4f308e2 0x292c4c48493023e)) (q (w 0x10dc64544d592be 0x27c22acc69f0dee 0x156e1838e130b9a 0x1f722ddc6651449) (w 0x1fd43f887a51046 0x1c3e14d83228bd3 0xbd2388c3711035 0xb3c644475d8f4a))) (q (q (w 0x292c42686171806 0x1f162d887eb0bd2 0x1f4e17a8a3b0fb9 0x32dc030843f19e9) (w 0x52c4d885851e0e 0x20043ab80e708ae 0x153c4a6895f101a 0x3c47878d3a9003)) (q (w 0x20be83a8fa49013 0x3c41d985bb1011 0x18e431b89488b77 0x202667c86e30dc2) (w 0x6362e9818d0bad 0x1f724a4c6430bf5 0x270c4aa84751976 0xa545d849859436))))) (q (q (q (q (w 0x277e31586d49383 0x28941d9871f0519 0xa3622b85b103ae 0xbd24f8c75d10c5) (w 0x84c4a449e793ce 0x11c7aa494984a2 0x287e3f782f09417 0x11d2550c0e91a89)) (q (w 0x208c6f34aad8bd2 0xbd470187a10c22 0x27543f74ac383ae 0x2dc44c2874e961f) (w 0x17525bbc45701d2 0x1332625ceb104ca 0x313634586890662 0x1b8436e8393175d))) (q (q (w 0x315e36688b2975f 0x17ac3088aad11f9 0x2ab2630c457120a 0xd1447d4aad88ae) (w 0x282c4a64c6198c2 0x2bdc3da895f0922 0x19041c78f410a8a 0x176c22b89050ab2)) (q (w 0x1fdc249494d8826 0x3d54024804715ae 0x1fde2a782bb1646 0x104c4a688fd11f6) (w 0x115c07880dd07d6 0xd6465e4a0b8bb6 0x11d463087f515ef 0x24da505c4571416)))) (q (q (q (w 0x3bac2f54c61a062 0x5141ad866518c2 0x208c3c281d705ea 0x1fd43d2907b0fe2) (w 0x51416885bb08ea 0xcc43464c6183ae 0x115c63088fc996f 0xb443e24cbb868a)) (q (w 0x16ec0a286310cc2 0x248449181d718c2 0x51622b84751976 0x179c13c83cd1035) (w 0xb3c4958c8906fe 0x7540eb866505a2 0x5141ac82f505de 0x1fac3d28a4b20f6))) (q (q (w 0x51622b84750fea 0x209c1048f7318ed 0x18446f3881116a2 0x16c415d89050bd6) (w 0x3a406e80f111fe 0x268c65b45bb83ae 0x3a42dd87c589c2 0x2d466ac88fe8b77)) (q (w 0x3a42dd87c58f8a 0x28bc2ac45bb91fa 0x1a2a65dc3eb18ef 0x241265ec3310c1a) (w 0x5142dd83871976 0x13cc294853d1416 0x1f1607487c48b77 0x14f450581450b76))))))) (q (q (q (q (q (q (w 0xdfa0a2c4f30a52 0x28ec17a45298c86 0x1e9447e81d7155a 0x16ee22b84750fea) (w 0x2412505c8411919 0x29da51dc6d30d3e 0x28ee51d8c8d86b2 0x20bc55c4cbb91fa)) (q (w 0x1df43fc8841017a 0x115c28084f5130a 0x331e30881d70bb6 0x80c317838f16f5) (w 0x2d5c32a87890dc2 0x1df43fc88411102 0x1a4466382bb130a 0x1b4c308866b0cde))) (q (q (w 0x323435584570dae 0x270c672809e8f13 0x27e44488810eae 0x16ec65d878911f9) (w 0x1d722ddc1450306 0x11d463087f506b2 0xb441464c6183ae 0x204440e8209109a)) (q (w 0x24dc15d85b11bce 0x1844348869f1252 0x75c22b86d70da6 0xa3622b8c61191a) (w 0xa34498869f0171 0x2c7441740b9891e 0x210444080bd1572 0x13d44c2877d0ff2)))) (q (q (q (w 0x75c22b854f0a02 0x204642086548ff3 0x248c15d8631130a 0x18443488aad0ff2) (w 0x323422b86d70da6 0x184434886c28ff3 0x24aa361c6d70da6 0x2e43fc89211ab2)) (q (w 0x3d0205cc1450b76 0xf9c29485bb8aea 0x241434f86d310ce 0x2f2294c48f129a) (w 0x207475d878512be 0x1fdc0dc8ce1104e 0x115c2a786c30c6e 0xaec0eb80dd01e2))) (q (q (w 0x18dc5df8658817b 0x153c15d87f7087e 0x2f41ac8d328373 0x176c47e852911f6) (w 0x22e205ec0dd01e2 0x14a6369869f197a 0x379c2dd89551415 0x219c30883e507ce)) (q (w 0x23fc482869f0d9e 0x16ee15d81d7091e 0x16ea112c8070449 0x23f40a280b9017a) (w 0x51405c80bd0f8a 0x2f63218ec08173 0x233c2f586110bd1 0x75c17a835906ce))))) (q (q (q (q (w 0x2a4a0a2c7f50f4a 0x1efc0a288c70576 0x13cc51d41458fea 0x16ee22b814508ea) (w 0x1b0e4908ae3118d 0x16ee22b81450b76 0x1fd446287a52085 0x1f1622b8475068a)) (q (w 0x1e243fbc36714ed 0x23f40eb87c509e6 0xa322ddc0b90b76 0x51423a86c309e6) (w 0x13cc3fc414588ae 0xa360a281d70f8a 0xa344908bdd118d 0x51605c85bb028a))) (q (q (w 0x2e40a280ef117d 0x1dbc1c380bc8173 0x14d4482814593ae 0x14d45bb8528851b) (w 0x379c30b8c888a53 0x208c16882cf16ae 0x1e84348884d16da 0xd6417a8ac30f36)) (q (w 0x16c451283b30a52 0x115c14681d7126e 0xd6456188fe8a53 0x115c294869f13ae) (w 0xa3647e828d0a6a 0x18dc3bb87d1088d 0x83c23a83f100ca 0x3fe45ab822d0caa)))) (q (q (q (w 0x21040c485e90d5a 0x1b5c4c286110efa 0x32340eb82bb08ae 0x14a651c88a88313) (w 0x15ec2ed88fd0312 0x20420c4c28d0a6a 0x16ee36b89850c22 0xb446518f511779)) (q (w 0x1e6c70a8a4b1312 0xd6456182f50d22 0x28941d983b10b76 0x75c22b85b10c62) (w 0xa3429a88ff0576 0xf7451c88b08b77 0x2e414681890b76 0xa3632484268313))) (q (q (w 0x62447e87f7117d 0x1b3c5f388668313 0x17a607485288b77 0x622356c9571bcd) (w 0x2e646980b90bd2 0x2d405682930589 0xd946df87b48313 0x153c6998a950732)) (q (w 0xd142f4c50109ea 0x2dba1a2c2bb08ae 0xd1447d46c380ca 0xd1605c870513ca) (w 0x17a213fc63904fd 0x6e22f4c2bb08ae 0x3c422b85e91aae 0x23f428c82bb01ba)))))) (q (q (q (q (q (w 0x234c05c834513ca 0x104c13c89f88173 0x1a8c31283eb04a2 0xd6c36986d70d42) (w 0x16e4210835906ca 0x25f422b81290246 0x1b4c36783590c46 0x13cc28089050d3e)) (q (w 0x154422b8ecf1542 0x115c6a241b98576 0x195442182ee868b 0x3b045fc862f059a) (w 0xe1c1bf86110662 0x1b4c36788bf06b2 0x1a7c1a284f30a0a 0x6e415d89051152))) (q (q (w 0x25e470c41b98aa2 0xd643128a2f05de 0x257c27986d30d9e 0x1d3c3a68b7f1436) (w 0x241434f8b71024e 0x14a447d451988ae 0x2e40dc85190a53 0x4a409184208373)) (q (w 0x6e2210c45712fa 0x1a7c1d041b993ca 0x257c18b83228743 0x2fe476087b50536) (w 0xdfc1c383ad073a 0x22fc19883a106b2 0xc5e2bd848f1152 0xe86311853d0d9d)))) (q (q (q (w 0xaec07780e9062d 0x41842d34317920a 0x7041d085198856 0x22a447d88bf0566) (w 0xc5c4d189050d3e 0x6e407780e90172 0x404a0dcc8d313ca 0x1b7437086370f2e)) (q (w 0xd943698691013e 0x48c15d842106b2 0x3b3c27985010252 0x153c22b8aa112ea) (w 0x10fc655409f8b72 0x399432a850109ea 0x1fac41f907b08ea 0x23fc31884d50f36))) (q (q (w 0x22a41988c4d0c06 0x153c46982bb013e 0x115c247846f0af6 0x206a04fc5b90d56) (w 0xf742944317872e 0x27e05c81b9013e 0x180c210cd5711fd 0x15ec247846f189a)) (q (w 0x3a429488d30576 0x27e0dc80b9013e 0x3552294c7912011 0x39f447f8dd10c5e) (w 0x234c1cc82bb0a9e 0x1dbe1f98caa8bd3 0x27c38285e911f5 0x27e47280b90372))))) (q (q (q (q (w 0x28ba05cc40510cd 0xa320dcc5eb0c4a 0xd241c4428d8ab2 0x1e262ac90608bd3) (w 0x399205cc0b90d9d 0x18a436b476f8ede 0x17623d0c37f04a2 0xabc2ef47c584d6)) (q (w 0x1fde3218bb08fd7 0x1fe61ca8ea10e75 0x3f5a40dc09f1201 0xfc3fc482f8c66) (w 0x2d5c116884386ca 0x1e14426c3ad0756 0x25360eb82bb0f7e 0x2bca4abc9cb0759))) (q (q (w 0x25e61d28975961e 0x33606684ed08d9 0x13b616e8acd06ae 0x31424c2c5711e69) (w 0x12ec3c549cb85ae 0x279616b8f9a8f17 0x2822505c4b71f71 0xc9c05d4a09865a)) (q (w 0x28961968f2e8177 0x2f8a51dc45d1ea5 0xcd439e4a93865e 0x2a861968f7e8e7b) (w 0x40f2556c66f1a35 0x105c6ea4ac381c2 0x17441378e2a95c7 0x19bc36a86750916)))) (q (q (q (w 0x44c183853b0602 0x1c145c54b0f870a 0x283e6508a0e96ef 0x24125bac37516e9) (w 0x28dc4824bbf9a9e 0x27c1958bbf0c06 0x353c61681b897bb 0xcac37f8bf91b8e)) (q (w 0x2f7404f890505ae 0xcac266868c8373 0x41a440188be97bb 0x268c6c488fa9007) (w 0x200c45443dd87ba 0x14d46484803984a 0x200c1ee4be3870a 0x6c0dc809f0656))) (q (q (w 0xf762668f028373 0xc92401c5630735 0x6e42df4be78cde 0x16fe13086548373) (w 0x275c4db80bd1545 0x274c64985c2936f 0xca45fc8c2d05fe 0x20f641e863e8b87)) (q (w 0x222450fca1b143d 0xaec1d5894d0f6e 0x287a5fcc1d70732 0x287e3da87b71312) (w 0xe9a2e1c2d70b85 0x200445d497592ea 0x28ac35580a101c6 0x14144d840a181a2)))))))) (q (q (q (q (q (w 0x28445c88a30a9e 0x1fa40688a2b08ae 0xcac6148a2b023e 0x2860dc809f01a2) (w 0x124c4af880d0745 0x115c2478f3d120a 0x344614811f20d2 0x6e404f88fb0662)) (q (w 0x1a6c64140a18142 0xeac1d382a70562 0x6143de88870732 0x1aac45a80e901c6) (w 0xe8e2a788df0372 0x1c741cc8cf90e65 0x26c43df8989008e 0xd6440c880d1646))) (q (q (w 0x3b406d8df50a0a 0x41a416b88cb0602 0x6e406884570652 0x24ec1d1881b0a9e) (w 0x28605088df124a 0x11bc24786ff17b9 0x170a06dc0a11036 0x30b42ad40ed8dfe)) (q (w 0x36c19b868b01da 0x1bfc40d81b901a2 0x1c6a050c9010142 0x19046bc40db8652) (w 0x22a2076c5b50c06 0x22a21d1c32b0d62 0xe8c0dc455b96ba 0x28451c809f0142)))) (q (q (q (w 0x49c611409f9202 0x6e680f896e8143 0x1e4204fc01b013d 0x21721d1c2b7055e) (w 0x47c05d45c39546 0x1c6e20083c28d63 0xc7a04fc003013d 0x3a40a347338ce6)) (q (w 0x20061968ad88fd3 0x252240dc66b0da5 0x3f240a3496f85ba 0xd9c6994a2b874e) (w 0x2c8e1cc897495b3 0x2d765b8812712ed 0x23ea5eecc4d121d 0x308e48088f71d5a))) (q (q (w 0x75c50d89550fa5 0x25de4bb81468fa7 0xbc250fca1f0755 0x309616881231a26) (w 0xd946979013143d 0x3fd2626c1d706b6 0x29dc5b78c4d00c2 0x153c0eb8c250576)) (q (w 0x177c519907a989b 0x287c38e83972026 0x18c030854f184a 0x404c106878e943f) (w 0x117c0918976841b 0x8341ad897892ef 0x287c0e8871d2026 0x25dc15d806100c6))))) (q (q (q (q (w 0xd941064a1f8a9e 0x77c40b4a3386b6 0x1242628d05705ea 0x1f3c3cb8ecd09b2) (w 0x28ce3f58a3298c3 0x2b5a646ca1b1e91 0x1edc3be83ab0506 0x184438e85df191a)) (q (w 0x2dbc4a0806100c6 0x23f24a0c69f184a 0x14ec45f4c93989a 0x32861ac83670da6) (w 0x2f7447e8cbb94ee 0x1a7c2bd809f091e 0x2f7437f890097bb 0x23944698c93120a))) (q (q (w 0x20466468810997b 0x308a663c7051d59 0x27c611c8fb0e0a 0x23da65eccbd1202) (w 0x1bfc47e8cbb9976 0x27c64989050d3e 0xaec4a0893a9927 0x24b46268a7703ae)) (q (w 0x234c04f8c93121e 0x30e4519494191ca 0x1c740e184c30e0a 0x2e8445f82b311f6) (w 0x24141b3806100c6 0xaec53b8c2516de 0x1bfc65d4c2583ae 0x27c47b8c250d3e)))) (q (q (q (w 0x30e663189d6984b 0x25043078c2511f9 0x250665e88e511a6 0x2fe2107c03f041d) (w 0x25c45c4bf98a9e 0xd9c451853b17f2 0x27c4558a7706b2 0x210c1d54bf98bb6)) (q (w 0x2d5c11682bb14ee 0x14b43e987b70efa 0xaec5fc88af0e0a 0x229445888ab03ae) (w 0x176c4a088b5114e 0x3d442944843813e 0x286c4c4881920f6 0xe5c3a7874d0eae))) (q (q (w 0x287c5fe814d0726 0x25f2294c2bb0a9e 0x1a7c37f8ca1024e 0xaec47b8529120a) (w 0x308c04f8dd10c5e 0x24044218603013e 0x149429b83ea9087 0x239442188d29283)) (q (w 0x137c2c248439152 0x3fc2328a1289bf 0x287e018848c9427 0x2ab25abc3bf0e32) (w 0x21944c04aad8a9e 0xd6c69748658d3e 0x2bd61c78af497f3 0x612c3a705de))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(3,25389360799403214108672004),(9,8412530502476195242009),(13,11342110805),(14,762659319474213650280250245124),(17,515044718053547161499015979150),(21,1121523314164293729),(33,77380439942792452984569952),(34,1603350193599184932),(42,7969822193993922060423),(51,125906699329705),(53,202317388062737),(63,92369178460297),(64,11879645328),(70,136904768659609),(71,544759511306622050728527675525),(74,92914571714612),(75,1148557009912299708),(78,76775977064510340285644950),(79,16979255381),(80,572024228724490265),(92,9445872513899271258321),(93,127005741097110),(94,9445881522747994398892),(95,130869245464505973024653331),(102,117661972979867),(109,1148543811208814740),(111,1823973793681547270),(118,1148554809681158351),(121,141298586280021),(122,1612345298024325127),(162,77380661434351573471559837),(172,33249260523574189116170278),(183,815235655193903236),(188,9224371956933029240979),(194,1062190940680720776838831611925),(195,75564874335436931207626906),(196,62870489056614781230874760),(198,626467786025566774630070681732),(201,102265387180181),(212,562996686222671901),(216,1121523865061073049),(217,101715093651496),(220,115465624213971494951698470),(221,1040432680334966931),(249,828761848849604741),(251,1139511872942620836),(258,8458012418423302845925057982775302),(262,14905541220390932971564),(263,1324114368627269641),(265,1040433780048076967),(273,108202919603131817482592293),(274,3726548580652896616489),(276,30225949706237499448532996),(279,828761849185280148),(280,279256165802983460),(291,1148517422325768342),(292,220455974060076),(305,84122774159492),(314,9187519004480455909510),(319,4685972943763988234284),(323,202315508604967),(325,9335097462319832473769),(326,9445881522747927412910),(327,21475876905),(332,562984041838952484),(334,9445872513898734010525),(340,99517144965271),(341,1783457341564616745),(342,1720444884831682607),(345,139103052759068),(346,9371990951566763212966),(355,105015240130704),(356,15034097808),(357,1026939476591943827),(361,9445872513898734067886),(362,1153058409173942441),(370,9150287705672744869909),(371,76473007717346079250292900),(382,1661896990164557884),(394,554659403773521579766935830664),(395,6247296613737488484099804679536646),(415,810733705034899477),(417,37782363340203724858834988),(418,3579091739247999885332),(419,126035017979635242799349786),(425,124258908332187),(426,1135011022027194523),(433,1711436584052023325),(440,11363433064927097757716),(447,139100905914525),(453,140203706269883),(454,14942254526617757040644),(461,210015244574814),(464,9445872513899338244253),(465,27448000561),(480,436899747228860438),(488,1148557009039925436),(494,75264192569184845861036184),(496,572025877991956502),(497,224306412503116),(509,886398317388639677134995267588),(511,9445881522749269835967),(528,126452360814640),(530,1148557009174143166),(531,1153061709319880894),(533,9445746396616225054880),(548,123709689569425),(552,1148557009912176828),(553,1387176309222187044),(557,1387164214124494893),(565,9298203974172413362340),(572,7707625167042179892444456842395668),(573,13209454080476299665487),(595,1657393389127729200),(597,14966907031),(618,124828379849043371237236818),(621,108205649932928860409086015),(622,680096876221620306),(623,495449291633590320),(624,8264952076524132671509),(628,986407079945396372),(629,1585335794821480533),(630,75566202618122521378521275),(650,29017651143494064922656795),(652,77380661308244735987122336),(657,123709890871453),(660,314470019017586184733726023700),(664,139103322218702),(671,210015244730455),(676,1783495277937418316),(681,14093884496543895789647),(684,1153061709319626942),(685,85772108210197),(700,5192925808548567091316720024617174),(710,9335178524913900683425),(725,9445746397715736297553),(729,1603338098971279396),(733,633901773896604307323291893920),(734,1040457421158686884),(735,1657385140105904173),(737,9334881263145949929620),(740,175925887344677),(751,222105442885678),(756,860291444757594268),(757,1148557009912430780),(762,136904768684185),(763,136904768675993),(767,29319956398883712532529156),(808,3023169),(820,1927607717301207090),(845,1720444882952626235),(846,114859316620739711664037924),(854,4058770141607484588068),(856,127005741096983),(861,1044962122310688903),(864,76169374120719644240347284),(865,1771072098453726330897),(870,9335174024058354057312),(883,62870046267194771252543621),(903,1076464776895651990),(904,762589200042650528713487319046),(905,216055242866692),(906,9482747975546707083364),(907,1139511872942620820),(908,8560320698775009263749),(909,116562259910788),(910,222652312633348),(911,224851335888900),(912,7748447747163028619411),(913,4686022493256701829161),(914,137454121820307),(915,1535796199658586172),(916,176478864670768),(917,140754200363189),(920,3252489),(921,124807321944214),(922,27203708975702417130758148),(923,2400525),(924,9445872513899338105005),(925,26575626284),(926,9298280535363058737300),(927,4686035998007800537108),(928,213858904293420),(929,216057927548972),(930,8412399899736201928725),(931,572025877991931929),(932,103366240968852),(933,8560320698774942154901),(936,1121523314164293758),(938,3514649),(939,3547417),(940,2140029502325107515398),(941,3318043),(942,1950091627557322772),(943,3416349),(944,3547421),(945,3383583),(946,3547423),(948,3219749),(949,3252517),(950,1878091761571389541),(951,7464233776523039370340580437884969),(952,3350821),(954,3252519),(956,3350823),(959,990910679572062229),(960,163279154626568),(962,3547433),(963,2324523968508660645906),(964,77380661434348274802327742),(965,122060220833945),(966,213861052039244),(967,222105241501740),(968,224854020571180),(969,216060075294796),(970,1720444885033271343),(971,222657145061452),(972,1878068121400131634),(974,202326045212720),(975,563000536660877337),(976,77380587498742194661343389),(977,169880385167380),(978,3547445),(979,140754200232105),(980,14757962780698666025018),(981,1585335794821480477),(982,98967322140813),(984,14429642884),(985,1040435979876663446),(991,3547457),(992,3187015),(994,8707894651363545030829),(995,3318085),(997,3252551),(999,3318087),(1000,3318097),(1001,1032519373351505834276999733268),(1002,71335072983970160288530573),(1003,3318109),(1004,138004615635100),(1005,1387163114612752404),(1006,107605761626495690282967060),(1007,8120664112),(1008,136903762026582),(1011,13134568224770857803817),(1012,1261054628464893974),(1013,222105442885681),(1014,1711436586065690677),(1015,1720444882952634419),(1017,38388007008281438160666684),(1019,1148545463832322223),(1020,459401799561175046),(1021,3449175),(1022,1657385142521823249),(1023,3514711),(1024,1148512474322116758),(1025,210015244574807),(1026,9335178527112722489501),(1027,15385039458423552778281),(1028,945893789097904141987157098532),(1029,138548934582325),(1032,33249444991014926211686420),(1034,3579051193653321211912),(1035,762589200042650530362150666244),(1037,1153060608063275196),(1039,14021128846212858519629),(1040,3449189),(1041,3481957),(1042,1148554809278136473),(1044,1711436586065633340),(1046,3449191),(1047,4095641104608263618604),(1049,3285357),(1050,1643868844672458756),(1052,1720444884831576111),(1053,68915560935102388437680265),(1054,38085258954455229361668140),(1057,626467481986069718777570451476),(1058,3481969),(1059,7969822190145161576581),(1062,792371089416885542233760407588),(1063,68726255165481),(1064,11843372695856515293204),(1065,563005482785480745),(1066,1044962122311188649),(1069,3121529),(1070,6936804533563708219540),(1074,1153061709319733421),(1075,9445872513899271258316),(1076,77380587534781988810170516),(1077,9408969982265559056532),(1078,544968543817842708),(1080,1771072099553237975048),(1081,7969952807730374058131),(1086,563017030878797865),(1087,1148519071996018838),(1090,1616862093603823717),(1093,4686035991410394767380),(1094,463924093772226582),(1096,4612176960270029504558),(1133,1026922432013565992),(1183,12618036870511105556559),(1184,139103053717710),(1185,3449113),(1186,2892057),(1187,104465954152598),(1188,77077581330138582339649705),(1189,1720444885033271358),(1190,1950114720522870825),(1191,6383316631413488566420),(1192,14021056788617746849869),(1193,1720444882952806462),(1194,3416421),(1195,436900846270644272),(1196,1540284404713701401),(1197,11363577188362718978073),(1198,9408812373322977894598),(1199,3383639),(1200,3416445),(1201,4612172460519632535612),(1202,4612235516962065334364),(1203,4612235513113774637133),(1204,7564052382712138514580),(1205,37782510923159115407892505),(1206,1071984270166614182),(1207,77077581330138581869887657),(1208,1153061708313116883),(1209,66498963579883003948712076),(1210,4685896367176086364180),(1211,423386195406520339),(1212,38386863039906499495591956),(1213,959353042293014660),(1214,270242367599198228),(1215,77380587570808037050065044),(1216,1153061709319864540),(1217,12544348973408069525524),(1218,1148538315932745878),(1219,99516071190662),(1220,3383679),(1221,3137917),(1222,572025877991956509),(1223,202317387915312),(1224,4612235518062315143248),(1225,11363464594523139842073),(1226,1148557009912430812),(1227,1612349146651205702),(1228,972895731307806868),(1229,119307280253012),(1230,119305065365528),(1231,136903761535072),(1232,1121522215793655977),(1233,119305065463832),(1234,69827109249049),(1235,8117540287063797440665),(1236,6678523090535292575892),(1237,3121473),(1238,201766424133708),(1239,76170886956420412948971652),(1240,3579091739247999860758),(1241,4686022494356415168604),(1242,4685968444013859700798),(1243,77380661434351573471559861),(1244,119307280056404),(1245,1148557009912398040),(1246,1441253047774920764),(1247,119307280056406),(1248,1044962122512343215),(1249,3416405),(1250,9408979015306290381007),(1251,3514721),(1252,436900847075950640),(1253,117110136447109),(1254,1445688469291941924),(1255,3449173),(1256,115465033918161135642271766),(1257,1153061709319864508),(1258,3137857),(1259,1148557008301686972),(1260,9334908288592877338778),(1261,37783433363963737478234150),(1262,2287666510257906286612),(1263,76473782489603825087250604),(1264,689132662241525788),(1265,911230263721344474257608540208),(1266,125906229338245),(1267,1265544484197007380),(1268,117108257234996),(1269,84122639433780),(1270,3137905),(1271,3023207),(1272,1697890048424574996),(1273,9371635122109512581172),(1274,66526963794000),(1275,226505905651792),(1276,3320765255823988736044),(1277,846777897163399315),(1278,959370087072440467),(1279,959366236432547972),(1280,140754200354985),(1281,101167016362047),(1282,12684566590),(1283,990910129817165977),(1284,104464947290247),(1285,1139534415213011077),(1286,8120680508),(1287,1153060607123431581),(1288,21476401200),(1289,1139529467276009619),(1290,21475328041),(1291,833251703238492188),(1292,105015844151461),(1293,3416373),(1294,1535760461839237140),(1295,8117540287062857785477),(1296,25692699239112873404039188),(1297,1603340847750209572),(1298,1044928033289609351),(1299,8117540287063797440669),(1300,1071984270166769833),(1301,96724396547583608489189396),(1302,855785096015585430),(1303,17114325164),(1304,25703202864),(1305,1819524074754777141),(1306,3514709),(1307,1148557009912398008),(1308,139104932864153),(1309,188022595969049),(1310,3449209),(1311,3088705),(1312,2629753),(1313,8120680496),(1314,5756068766866458976280),(1315,202318663221295),(1316,68010047053911997807755400),(1317,3383655),(1318,1720444882952871998),(1319,116010826121366),(1320,1139534415481462938),(1321,136901815607429),(1322,1531270607113969684),(1323,4686036001307274756144),(1324,9445872513899069612189),(1325,8043753310768959438996),(1326,77379554463061318557016224),(1327,1387176308752285716),(1328,572025879065509936),(1329,85838345315539249942134796),(1330,10268893316),(1331,8523817020),(1332,77380587633865579531305157),(1333,3121461),(1334,27203708975711765798494254),(1335,562997787881807901),(1336,117110136283270),(1337,117107988676660),(1338,1121512867863625752),(1339,454896551270359060),(1340,707149264137011332),(1341,86321931657350),(1342,572025878327312444),(1343,2531625),(1344,21475328017),(1345,65288783381671362859958405),(1346,55617155022412750564565000),(1347,32988100608036),(1348,3689632565710375133188),(1349,136904768684213),(1350,83023128215684),(1351,175930249445405),(1352,3137879),(1353,9482775008696390197398),(1354,21475876912),(1355,1121523864994226360),(1356,1153061709319880926),(1357,283750966988161028),(1358,2140029502323630850052),(1359,9298203974172413624516),(1360,7969754636151019479186),(1361,139100905971886),(1362,3449129),(1363,1261037034399662085),(1364,563003285439946777),(1365,4612235510914550038588),(1366,115461676867466891711225943),(1367,76170886956420413016080517),(1368,1878069772278399036),(1369,4612176960270029594628),(1370,114861087508179586625536036),(1371,101167217803412),(1372,12618144956902162448454),(1373,8301759996830065082396),(1374,13825794191),(1375,13134545706772720951337),(1376,4686022487209388245054),(1377,544983387224645657),(1378,217707194990636),(1379,9408915964910768808070),(1380,99516339626118),(1381,9187163169526385188888),(1382,137454121795771),(1383,1612349146651058246),(1384,4686035998007800537158),(1385,1139511872942481555),(1386,9335025395928627847325),(1387,10920927384338698674214),(1388,69825498357789),(1389,9408978989464813904022),(1390,3579091739247999860806),(1391,1711437685778645084),(1392,1139534965237235890),(1393,14094852773211485642831),(1394,15237506057473788264470),(1395,1153058409375523029),(1396,436900847075967036),(1397,1711436584052031539),(1398,851279296895164548),(1399,563017030140674077),(1400,12544348967910376710169),(1401,279256165802983444),(1402,101165136601139),(1403,29059686441),(1404,140204578291884),(1405,563017030878871612),(1406,563017030878797872),(1407,162730472685576),(1408,7822122132367738052740),(1409,1376305),(1410,21476212796),(1411,208915598884909),(1412,1711436586065240109),(1413,66524010643485),(1414,1837662168523964506),(1415,1139527816062607517),(1416,810733700538114069),(1417,7969822200040766210183),(1418,1711436586065633372),(1419,114860497212360430753120276),(1420,218254266122244),(1421,76776087821518380733227090),(1422,1720444884832018526),(1423,279249566853939220),(1424,1603350193733673028),(1425,572008833749524500),(1426,15301845101),(1427,16711622708),(1428,140754200363060),(1429,153941761531924),(1430,15385147574503235821645),(1431,15503515688),(1432,69827108970525),(1433,103366442524836),(1434,12544348966810663755796),(1435,756695457309204614),(1436,125350030385157),(1437,1031425481885720733),(1438,4612077878328240283673),(1439,136901345706132),(1440,37783433354950489835978772),(1441,114861087508179586625601596),(1442,217709342736460),(1443,103915996954781),(1444,8389361709),(1445,1711436584052219964),(1446,15385147558010427047996),(1447,436899747228983318),(1448,126452360814633),(1449,11363577184513824161817),(1450,127006076666023),(1451,70126147164368727669645445),(1452,7010591508208943251588),(1453,515045322516465967765447049350),(1454,423386199231766548),(1455,9664471121),(1456,136901815607460),(1457,136901949825174),(1458,9335097462319832473764),(1459,1531332180906229780),(1460,213856219611140),(1461,126033652911562739270451205),(1462,3481897),(1463,1771072098453726330888),(1464,153937466564628),(1465,1860039978257006617),(1466,1878069769794920477),(1467,1139547610023633080),(1468,1585320401457291293),(1469,6937173413731375992848760355668055),(1470,15385147558008749203476),(1471,3394583760612538630164),(1472,860285939145416724),(1473,69827377766453),(1474,8449599696438547423365),(1475,4686036005155095838768),(1476,3137895),(1477,1153058408905744568),(1478,17047216301),(1479,1044962122512515238),(1480,1121523316177813670),(1481,117657945956485),(1482,77077544414117043620905126),(1483,3121509),(1484,1135012122142802076),(1485,8302007728900404797638),(1486,118761685827731),(1487,118207634522244),(1488,83572547723273),(1489,38388006850642804537008153),(1490,9372067511108141121686),(1491,109413756452999),(1492,77682892794679635838574742),(1493,139654017376430),(1494,66497856833789775383339156),(1495,945824577910272770929064509484),(1496,1071984270167023791),(1497,7969961814928219381896),(1498,4686036001307274739750),(1499,65288783476258500376731781),(1500,115465624213971494951764030),(1501,1040455769877504071),(1502,31133160660864922755940356),(1503,9335174022960722018430),(1504,972894630654935133),(1505,1121523316177961144),(1506,101167015649303),(1507,828760199112368275),(1508,1040435979876712623),(1509,572025880273715260),(1510,66522131382292),(1511,544987237797478422),(1512,1603372184301789285),(1513,896317492863058052),(1514,572025880273731646),(1515,1013431976379195542),(1516,1035944471051493460),(1517,1035945576267300947),(1518,348491518001430733595244814074934272008212),(1519,7969952822025031950489),(1520,619037123143232545580559597714),(1521,633901773084934034738583503005),(1522,968391031027835033),(1523,138001461330070),(1524,9408852906269715513494),(1525,8449626707038779580580),(1526,1040432680938946695),(1527,1873557925038669862),(1528,139650796069038),(1529,1711436586065502237),(1530,8449437547608159715461),(1531,131403989008559),(1532,1819487788119498793),(1533,101167217893526),(1534,572017632124321840),(1535,572013783363846192),(1536,9335183005970720981142),(1537,1612349146651205670),(1538,9187505472788638302376),(1539,4612231000717047078932),(1540,1040457421158785193),(1541,9408852906269715611798),(1542,4685936917165053018153),(1543,101166211055679),(1544,115465624470698665555320926),(1545,1657394489109307440),(1546,1148555358832672879),(1547,209461126332464),(1548,4686036001304657494064),(1549,101167016493119),(1550,1148519072197345430),(1551,66497856797758229383905413),(1552,1612345298226036774),(1553,9335174025155651043412),(1554,96725429592264537895510036),(1555,97318457376933),(1556,1144015472569794708),(1557,1711437685778513980),(1558,9445881522745175900341),(1559,1616862092127354942),(1560,954848893111279751),(1561,136901949825159),(1562,38387453520385336395939878),(1563,9335065929974743187604),(1564,11807064764182414721072),(1565,4612122919273994035229),(1566,210015244755031),(1567,8523817008),(1568,1135033560404377661),(1569,16912711741),(1570,69827377684528),(1571,1720444885033214014),(1572,125355601207437),(1573,71335183677961894102442152),(1575,8120680465),(1576,93091014622874453569339398),(1577,99517144924293),(1578,98966516506685),(1579,9335174024054931456024),(1580,117112149426308),(1581,5192923331761314540496532849467602),(1582,633902378470194576331089027282),(1583,1914089222039158820),(1584,67299104123263996139504997664673071110),(1585,21476384816),(1586,1585336894333083677),(1587,990909030103941189),(1588,7047444454062500708488),(1589,846777897163571333),(1590,1747442840008957956),(1591,1711436584052031547),(1592,9408668237791587827881),(1593,1153061709319749852),(1594,116556621946973),(1595,1153061709319626924),(1596,116558702321757),(1597,1711436585126035547),(1598,1720444882952527919),(1599,125358017388709),(1600,130307430383781),(1601,37478951172067865758367772),(1602,15384967400829514850324),(1603,1153058408234655928),(1604,31131979875570177766735876),(1605,1153061709319749822),(1606,15385071001762416369684),(1607,7564052382712339865754),(1608,633901773084911518939671339176),(1610,1720444883154198590),(1611,224306882363473),(1612,8117540287063797440645),(1613,1130522268155822230),(1614,1261023840260128773),(1615,193520556802139),(1616,9445872513898263322677),(1617,1612358492500041798),(1618,21476384809),(1619,8523817001),(1620,103366241058964),(1621,37480722248671019093557292),(1622,4686035998008270356542),(1623,3099395315889445421062),(1624,544961945942654984),(1625,1531277205727518788),(1626,193520556802127),(1627,140754200232089),(1628,6004321182253853368238137487466502),(1631,193520556793941),(1632,153937332346899),(1633,8120664081),(1634,130307430523052),(1635,1139547610493493461),(1636,1148540514956067020),(1637,1612345296145506342),(1638,12684566576),(1639,193520556802125),(1640,1788082989398564889),(1642,1585335794821406800),(1643,1711437685778587708),(1644,3579073718800229974060),(1645,1711543788650594349),(1646,15385147562958699274317),(1647,208915598639163),(1649,1612345298225864751),(1650,1261054627659587589),(1651,2924665),(1652,544994935452770340),(1653,66522131365896),(1654,66522131382280),(1655,1603340847884836932),(1656,815249400095285269),(1657,81921737154585),(1658,2515249074903823188992562502352900),(1659,4464494909193460293657),(1660,210015244501051),(1661,1288081173763186710),(1663,563017030140936221),(1664,1612345298225651719),(1665,990910129817288852),(1666,1153060609606778989),(1667,945892588104301574292467490895),(1668,175930384293947),(1669,108312969494662),(1670,21475860539),(1671,77078319285482020820205758),(1672,10920927381589449711621),(1674,14094897809208564785231),(1675,1040435979473830023),(1676,8117535783463230546077),(1678,21475229743),(1679,1720444884026376251),(1680,544992186337902630),(1681,871594416043331936725246484505),(1682,179776191578188),(1683,631424986680919950936589779111),(1684,25568968752),(1685,96724396308848297212452889),(1686,8412688192243149996164),(1687,222105241526313),(1688,999917878962176132),(1689,69825498415157),(1690,279256163923705876),(1691,4612140935871996657717),(1692,886432171481282684980134993958),(1693,11363649242107861958661),(1694,4686035998008270356540),(1695,1824027674583752780),(1696,1121517267924459668),(1697,1711471770639106140),(1698,3579091739247865643028),(1699,131407076245695),(1700,9445881522747927675086),(1701,8523395679932774531204),(1702,1720444885033402462),(1703,9408979025202096021672),(1704,7859141737249454276765),(1705,69826371108912),(1706,69826371133488),(1707,69825901371440),(1708,69825901371433),(1709,139654017458350),(1710,21475221521),(1711,68727597301805),(1713,13209309965288424849455),(1714,130307430326404),(1715,1468220762757849127),(1716,1612345298024800335),(1717,828761849185075237),(1718,193520556703823),(1719,55616823449457563089707070),(1721,1148538315999994054),(1722,563016480049487932),(1723,75264413966151874183225470),(1724,9408961004756541432034),(1725,131407076188294),(1726,131407277514886),(1727,119859250946199),(1729,1153058408234418329),(1731,4686036004056188305456),(1732,1139547610023657656),(1733,1148554809278398648),(1735,9335065929974743072916),(1736,633901773896644844117984641221),(1737,6678405983748827086872),(1738,1540298698834763798),(1739,999917878962176153),(1740,563016480385122333),(1741,38386973864499874327928852),(1742,7969961822626411495577),(1744,436899747228958742),(1745,126458804101254),(1746,69521204589670402033369222),(1747,1035946675980648595),(1748,1720444883556876350),(1749,495449291499372592),(1750,65289927187891973176492167),(1751,1049447026616762533),(1752,37782916823603376103587876),(1753,7969822190145161560199),(1754,37782510954696409709248534),(1755,3689691126247949647876),(1756,8412674663849263308932),(1757,68915560935102388437680260),(1758,9335178527112722612397),(1760,1148557009174143198),(1761,9187550532977523703905),(1762,193520556761168),(1764,1121526065091354820),(1765,972895731307823254),(1766,1121523316177813639),(1767,202322018680940),(1769,1153058409308528824),(1772,4686022493257306194000),(1773,9445881505702410076332),(1774,1013430876867567764),(1775,9445872506202488479932),(1777,8449437547608159789189),(1778,972895731307823239),(1779,1603340847884836900),(1780,572025880273862718),(1781,1126026915805282482),(1782,990910679573217413),(1783,65288783422205409042309253),(1785,1261037034668236822),(1788,8302025742199402438809),(1789,572025877857550365),(1790,175930249560117),(1791,1387155418031472669),(1792,1067452079008948356),(1794,9335178530960543547549),(1798,2924853),(1799,972895731106570390),(1800,1121518367436087446),(1801,9187325324955051303060),(1803,76775054668777454925660310),(1805,972894631594926228),(1806,9408879927867479834831),(1807,9408960992110882447510),(1808,1711436586065633333),(1809,2924865),(1810,1153058409308528856),(1811,1148554809748234456),(1812,999917878962176135),(1813,130307430326444),(1814,1783494178157273166),(1815,1121518367436087431),(1816,972895731106242695),(1817,5192923331458787924176897320853652),(1818,9445881521098660233422),(1819,1387137825643929620),(1820,9335025395928627650713),(1821,1139528917520195737),(1822,77380587521264590978752660),(1823,9335178518314481852525),(1824,1130525566757953671),(1825,968373436022988947),(1826,990910679572709523),(1827,16913375373),(1828,8120664105),(1830,9408852908469007302810),(1831,1153061706366836926),(1832,1153060608667254995),(1833,9445872495206566863053),(1835,175930249388061),(1836,138554371571901),(1837,175926021685289),(1838,999919528296767623),(1839,8301976198754807849113),(1841,1121523315305283753),(1842,202317522141225),(1843,1711436585126035509),(1844,9187469458837173674137),(1845,21476401212),(1846,193520556802135),(1847,69521425955105635693084806),(1848,999919528296767638),(1849,101166211055763),(1850,70126147096801536703266948),(1851,175926021627933),(1852,8560329682881567031432),(1853,68010047175511386971357332),(1855,1441249748434731068),(1856,1441249748434731056),(1858,68727597342768),(1859,68727597342761),(1860,1148557009912266936),(1861,1153058408100200601),(1863,9335065929974743187652),(1864,1148557009039925461),(1865,1040432680939102358),(1866,7859141737249454194841),(1867,7969880750134456926341),(1868,7969961814927749488775),(1869,1144037465621381325),(1870,1139548160517439581),(1874,103366241099924),(1875,125906229469332),(1876,139654017433777),(1878,1153058409375604949),(1879,4686036004055785652309),(1880,71335183677961894102401192),(1881,108209708004949294739423238),(1882,127008962560169),(1883,1121513417351659677),(1884,4686036005155297280085),(1886,15385147560759206117436),(1887,959366236768223379),(1888,1153061709319880876),(1889,9445872513898734149806),(1890,1013431976379072665),(1891,8449626711987856973988),(1893,16040902799),(1896,1878117051278311474),(1897,83021248274452),(1898,68727597416477),(1899,1148541614467629209),(1900,12818784304),(1903,70124486754712069675851909),(1904,12818784316),(1905,1860056471401291838),(1906,631424986680775784063212077078),(1908,81921736646678),(1910,4685909894469320687636),(1911,1261030437329993745),(1912,950360688592978068),(1913,9335097462319832539309),(1914,111234163051921928396480529),(1915,1153061705090981983),(1916,77077802650529023699435670),(1917,1148554809278390456),(1918,1148554809748234424),(1920,761196308224704647),(1921,136904768684201),(1923,193520556744781),(1924,21475876924),(1925,1144037465621504206),(1926,7748727289405614060789395989651478),(1928,140754200363177),(1929,1139534415213011092),(1931,6235706646178032681105),(1932,1616862093402497118),(1934,1126026365982359730),(1935,1153060606586691772),(1936,140754200232117),(1937,42540427879313281804546336867707404456),(1938,1540278906014343187),(1939,128106796458149),(1940,1148557008368713906),(1941,1324083581899038729),(1942,12617996332616565071891),(1950,139652338819167),(1951,9482775003198496850098),(1953,9335178530961348853917),(1954,9408852905719624155286),(1955,1139534415213011140),(1957,76776087826061569021116569),(1958,999917878961823879),(1959,881443836964103230413219414052),(1960,1720444884026613847),(1962,3763487110841554223108),(1964,153937466564616),(1965,193520556818509),(1966,136904567357609),(1967,977398225181523992),(1968,9371972915174934093956),(1969,707149264137109638),(1970,1697280620208058318852),(1971,191870819483724),(1972,307037240588872628475169177628),(1973,8781695141205238923414),(1974,130857387729065),(1975,75566055071195379098886291),(1976,4685936921015491215398),(1978,1475820599486753849348),(1979,6247229764068414440926157362839558),(1981,1139547610023649464),(1984,122060287959187),(1985,11363649242107862130708),(1986,8560118009301034123397),(1987,1153060608667254963),(1988,7822122094977765023765),(1989,8744747577974843482260),(1990,99517547618454),(1991,1697926886695206991),(1993,103915929854108),(1996,1783478785128718412),(1998,1148555359906676908),(1999,1540300897388216345),(2000,1071983720075411495),(2001,117661570228361),(2002,3763541157889266212870),(2003,968375086901149849),(2004,7969822190145161552008),(2005,1720444885033345086),(2006,10330559516384411435016),(2008,116561924366485),(2009,55616823422432118175875205),(2010,121504155836496),(2011,9187491977934352736390),(2013,8191327264456402321558),(2014,104465954152614),(2015,1603336999258267693),(2016,33551012259561783922475052),(2017,224854221955118),(2018,37782252628212985899728942),(2019,4612091385279905505326),(2022,97318457409577),(2023,1711436585126027349),(2024,8191322751510926114966),(2026,126457663250599),(2028,1441181021038223381),(2029,1711437685778645052),(2030,7859159753297432559769),(2031,3320765255823988760622),(2033,4021845121114304888878),(2034,572025879065829446),(2035,11363649245956354228265),(2036,126457663250575),(2037,810742502202318997),(2038,13134536697925339521029),(2039,13208332683068834127879),(2041,210015244632123),(2043,122414069597323811247767558),(2044,202317387923497),(2045,1711436585126060123),(2046,1837662170403053662),(2047,1842020078028251140),(2048,1711436585125765173),(2050,27203708975711765798461486),(2051,1720444885033345118),(2053,77078319285482021759746238),(2054,5192910944804581875748044407046296),(2056,1697925787183595597),(2057,222109872152620),(2058,7646782895130091600378376653103148),(2059,8523816977),(2061,207266330877993),(2062,66524614721584),(2063,1612356293946564646),(2065,33551012273072582468943916),(2066,8120680489),(2067,1612345298024652847),(2068,65289853400911829846261893),(2069,1657368647431487533),(2070,12545173132139743846429),(2071,21475344401),(2072,6003848288856504240121924827627524),(2078,66526292156436),(2079,1148557008301703358),(2083,15237452008780970213426),(2087,1261055727171215367),(2090,1711436586065633325),(2091,1387164214124453908),(2093,10920688686960572833809),(2095,227057674960983),(2097,1139534415548350590),(2098,945862663279975253389777682526),(2099,1711436585125773371),(2100,139100368904345),(2101,2089311044680134223620899460161575),(2102,99516943638678),(2103,6004316229888901275515296751599620),(2104,208915598770235),(2106,202317387915335),(2108,1044962122311188615),(2109,1387137825308483604),(2110,1333091880732368901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753221 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d52626d03d1085 0xd647844c93883e 0x13cc38586d31977 0x22e42a78aad0b02) (w 0x22c2556c57b0cf2 0x1ecc30886250fba 0xd64451838f1c0a 0xaec3ef8b0b1486)) (q (w 0x22ac4528aad0d3e 0x107c7e047dd813e 0x125c4e8845d12a6 0x153c67c8f5b0926) (w 0x3b9422e89f8883f 0x184432a862f0512 0x278c7028441087e 0xd641ad88a3071e))) (q (q (w 0xaec3ef8b0b1486 0x229420f88b90d3e 0x1f7408f809f1156 0x1efc453833b20f6) (w 0x21644aa88630f4a 0x271c42b898912be 0x19fc42f884510c2 0x41923eec679114a)) (q (w 0x1f72326c6110c9a 0xeaa3eec843189a 0x404c3f5c3a70fd6 0x32f61cb82ac955b) (w 0x334e31183b90bb1 0xd644eb8ca71171 0x229c452811f184a 0x1efc04f88ab0a5a)))) (q (q (q (w 0x22bc33f88630f4a 0x19e419d8c4d0fba 0x392442148a79086 0x3652612cc4d114a) (w 0x22e4670c53f0ac6 0x229c612835913ae 0x257c04f88ab0a5a 0x22bc33f88571312)) (q (w 0x1f764218c4d0fba 0x123c487860707b9 0x2a4c04e43dd813e 0x39b2421c217065e) (w 0x49c0a387571032 0x262478648a789e6 0x24ec0a3874d12be 0x154434f81271402))) (q (q (w 0x309610b881b0da6 0x181c13a805710a9 0x3e14137820084eb 0xa9458f4c4d8476) (w 0x1b5418e838f189a 0x9d433586730b6a 0x181c1978843023e 0x30944808217091e)) (q (w 0x2d72453c7dd114e 0x1544612c2ef0cce 0xa46148825099fb 0x99c339831d0692) (w 0xcbc421823b04ea 0x33f2689c2170c0e 0x1e8e3d188a706b2 0xeac70282a51899))))) (q (q (q (q (w 0x1d541b387bd118a 0x80468981471a6a 0xc741c78b93171a 0x47c33586730b6a) (w 0x280451b809d04ea 0x1e8c4928607065e 0x1f7410b848f07ba 0x1c14500409d91ca)) (q (w 0x1d3c50d8c2487bb 0x14fc49d47a3828e 0x14b436989d70d22 0x1e8a453c09f121e) (w 0xe3c34f86f90a8a 0xd647848d351276 0x1d544c487bd114e 0x23c40938b710e9a))) (q (q (w 0x3b8c3a648a787ba 0xe642b18b7116ba 0xf7445387011276 0x28aa04ec7dd013a) (w 0x404a1eec2ef059a 0xd9c1ee47dd856e 0x16d40f8871887bb 0x27681e809c914f)) (q (w 0x28ae29685351181 0x51629687010289 0x19bc33a8c5b1f0d 0x30962ef8c5096bb) (w 0x34ec0a381230719 0xd741b5878e871b 0xe9c3ee83ac989b 0x316e00c85c68fbb)))) (q (q (q (w 0x2ab43ee82450bbd 0x3182556c71d048b 0x33f62a78245087e 0x344e4c4895f19c1) (w 0xc9204ec09d1151 0xbba68dca2f05ba 0x19cc18e4d35859e 0xf1c317838f0c02)) (q (w 0x124c24b89d112a6 0xbd26b0c95f1312 0xa722e4c3650b92 0x2694480429d8a76) (w 0x36064d2892c9ae3 0x35826c2cfd90459 0xee41f54d8d823e 0x3940308aac9b2b))) (q (q (w 0x26944874d9f81aa 0x117434c80a09b7f 0x3940948aac8143 0x158c6b04aad81aa) (w 0x27440308c929b8f 0x3c42649c14b092e 0x47c421c6071086 0x2e4c7b04dd19a26)) (q (w 0x16d402e831d1cf2 0x210c13a814b0ce6 0x1b64247832f042e 0x210c08f8d710c0e) (w 0x37466b88dd10e9a 0x1c142618e2510d1 0x2db43de8d849bab 0x2db60a587530eaa)))))) (q (q (q (q (q (w 0x180c11681d71241 0x1ee45528dd79846 0x27404f8141155a 0x236415d8d710cf2) (w 0x1dec6cf8dd68283 0xaec0a08d130f6a 0x34404f8dd511b2 0x37446b88679013a)) (q (w 0x367c15d8b6c8283 0x39464987550f7a 0x257c2a7898901aa 0x1dee09385db11a6) (w 0x1ed40a58d9f11a5 0x1ed4556877b0e9a 0x5046e8809d0ef6 0x1dee04f88f68283))) (q (q (w 0xd7410641418282 0x8363ee82bb06d6 0xeb41d383931a5d 0x5060a088e48fbb) (w 0x5160a28aad920a 0xa723cec2890f39 0x1a7c29d8865017a 0x35742ef87de817b)) (q (w 0x1efc38e8f75057e 0x1cea14ec67f10c6 0x51447d4b6d86ca 0x51604e80e1117e) (w 0x22542a281c32019 0x123c020805f092e 0x1f7c5b68a4280bf 0x17c58c829d0576)))) (q (q (q (w 0x218c3ab81271eb2 0x243c33f885712be 0x230448487011456 0x50404f81451226) (w 0x27406a80e501c2 0x506020829c80bf 0x36520a2c43f1ea9 0x1040a2429d8c82)) (q (w 0x215c4af8dc512b2 0x3940a58861138e 0x19fc431875701aa 0x27402f85db024e) (w 0x1e146c2405f9202 0x2f445f41458f7e 0x15d205ec6ff01c2 0x2ab2515c3e507ce))) (q (q (w 0x1dec02f809d017a 0xd2c1c4405f91ca 0x2f622e8492813b 0x2aea02fc05f1151) (w 0x1c4504816b071e 0x25e2504c133065a 0x22ea18bd07b062e 0x3c4658a09194e)) (q (w 0x29947494aad919e 0x218c3d282ef059a 0xc8a55dc32d0cfe 0xcb45328e931702) (w 0x299468b4b6d842e 0xb341d3838f001e 0x218c3df87a505de 0x42c07d80d10cfe))))) (q (q (q (q (w 0x2eec2484b8186ce 0x286c2b183169777 0xe415d83ad0f6e 0x2e0449d800f11be) (w 0x3ec085836716da 0x3ec2628aad01a2 0x32f218bc1070216 0x236417787110cc2)) (q (w 0x215c55d87a51312 0x19fc1b3803910c6 0x24944628929001e 0x2ab610e8e7e8e23) (w 0x42c08383170e21 0xc5e02f80d101f6 0x215a388c11f19c1 0x2a8255dc11f1b8e))) (q (q (w 0xbc4b94aa18382 0x24ec6e387b496db 0x47c1c78a0d074e 0x85c1968321063a) (w 0xaec15f888e9703 0x344e0e28b0b111f 0x6ee196812f0375 0x30dc2328aa1117d)) (q (w 0xdfa550c09f1372 0x3d0c10e86010c8a 0x13c30785cb1b2a 0x7040b2800f0d76) (w 0x19c43368d8f117e 0x345e61b846308ca 0x345c0148a49117d 0x33844824a499b1e)))) (q (q (q (w 0x33864c4895f023e 0x19fc42b8aa11492 0xc5c02f809f1372 0x2ab40074a499202) (w 0x1efc1b384650cea 0x592550c67f10c6 0x2e0455080291a26 0x17c33f885719c2)) (q (w 0xd9c61b86751b1e 0x2ab621d805a9543 0xc5c5248aa11201 0x23ec02f809f1372) (w 0xf545568600862f 0x254c5dd86e29493 0xc5e18b88e492a7 0x3f9a163cb8d058d))) (q (q (w 0x319a550c1d71446 0x1f4c4038aad81a2 0x201c3bf82f49703 0x2eee1e28e8e8eff) (w 0x16b42bc8e530cda 0x1c1408581570c06 0x37545bb8cc70a5a 0x2db45324579898e)) (q (w 0x284c246816709d2 0xbd20d2c107034a 0x398a274c22d14fe 0x15e447d4a7f8672) (w 0xc5e02f848f062e 0x34417881cf1add 0x3c1c78f0100e2 0x3a4c7d98323059a))))))) (q (q (q (q (q (q (w 0xd9c46088630f4a 0x6ec10b832d013e 0x257c4c487110cfe 0x27c489867f10ae) (w 0x2db465388d496db 0x27c487809f1226 0x319e03b800e96db 0xbbc0688f0102c6)) (q (w 0xcb40dd8e93059a 0x344e1cc83a499c3 0x2db467088d50576 0x1c4443187a50f7e) (w 0x19fc42b895f1312 0xc5c489890f11ce 0x2302388c09f00be 0x243c38881c11662))) (q (q (w 0x242448988e700be 0x3622388c09f062e 0x242438884c914ea 0x17c09f809f062e) (w 0x149423184848e23 0x2db612487a89663 0xd5a3f3caad0fcd 0x73c674435782fa)) (q (w 0x33862318676955b 0x121268bc62307d5 0x35be3678ded1aca 0x5323d1c0e10f45) (w 0x102424649e793ce 0x260634f898110ce 0xbd26b8c66d0909 0x3fac2454d859c1a)))) (q (q (q (w 0x1940a14d9f8bb2 0x363c01a8e9480cb 0x131416b83291b72 0x37b45dd4db9821a) (w 0x4344c04bbb8a5a 0x2726e3c52d098a 0x118c7268df91c72 0x276262852d13ae)) (q (w 0x393c4b88df90bd1 0x10ac2d181c1085a 0x18026e8c56f098a 0x86e322821b07aa) (w 0x53c0ab85e9063d 0x2d744c085ad020e 0x21944eb84c51b8e 0x2d76296869f0172))) (q (q (w 0x45a6ebc3271859 0x18144a44de18182 0x37c62638cb69293 0x15e40ab869f0b75) (w 0x130c4348b770a5a 0x16ee3368bba8af3 0x35946fac66d1d1d 0x4546fbcddf0da6)) (q (w 0x2e841164e0385f2 0x14b47014e078576 0x2e472985ba9c07 0x14b47194e098a5a) (w 0x29a45984e0b8986 0x172c6fa4a698d42 0x172e2968ddf0da6 0x365468b8e511d1d))))) (q (q (q (q (w 0x172c6634b318a5a 0x3e4c14645cb8986 0x275c43281990bd2 0x1db411c4d178a5a) (w 0x15be2b789c49beb 0x3b024e2c3f90769 0x14242c34e0d8c5e 0x385615383aa8a13)) (q (w 0x379a70ccc4d0fbd 0x25dc7fb4e338446 0x34bc70c497781be 0x324e0948c929a5f) (w 0x25dc00280011fde 0x218c3ab8cf91a5e 0x215c4c48a4b12be 0xe5c70a4d2f8cfe))) (q (q (w 0x1a0c82f88569c2b 0x83c1134e198d22 0x304c3188e32841f 0x215c525885912aa) (w 0x1f4a719c85f108a 0x2c123f3c9550fce 0x2c1634188630f7e 0x13cc7364e3986b2)) (q (w 0x2ae2725c69f0da6 0x27e4630845d008e 0x944129841f2026 0x18bc46e8b7b0432) (w 0x1b8436e8b1d071e 0x291c33786910d46 0x193468386d31036 0x16042c28f5b09e6)))) (q (q (q (w 0x211443089c712be 0x215c4c48cf910be 0x31943cb441f8d06 0x32e2106cf5b041a) (w 0x33f46308c830eee 0x117455c8493008e 0xb1613382c48dbb 0x135658e865f09a9)) (q (w 0x238a40dcd710da5 0x1a0c43089c71c96 0x195477b85809573 0x274c369861109e6) (w 0xeac1c789050d3e 0x21844e388630f7e 0x1a0c42f88450576 0x107a4e9ce391572))) (q (q (w 0x304c36e441f8a9e 0x10fc326820d1ed2 0x16047ad858509e6 0x27c3558e491c2a) (w 0x218c3c287bf0576 0x217c4228861138e 0x215c4c48cf912be 0x274c20f854f0d06)) (q (w 0xaec666441f9c72 0x1c7a326c41f11b2 0x89c06c80eb0412 0xf8c65581d106e2) (w 0x304c7a8865907e6 0x218c3d287850c62 0x217c42288571312 0x19b468240d98cfa)))))) (q (q (q (q (q (w 0x3ae4aa8b811542 0x15621b8c3171245 0x1efc15d83ab071e 0x250446c867d10c6) (w 0x107c326869f0da6 0xdc236ec41f1252 0xb3c168801f1912 0x3f9c40382f50c2e)) (q (w 0x21644aa87a51542 0x218c3c28ad705c6 0xc5a403c1d70cfa 0x274e36e86d9083e) (w 0x1b4c308866d0fcd 0xd9c462853b0dae 0x1b7436c864d100e 0x19f442c88d90576))) (q (q (w 0x1b6c69747e7883e 0x195419488af0756 0x1b5c6488611148e 0x236415d86dd0c9a) (w 0x217c42288630f7e 0x23ac50788c50cfa 0x201e20f89210fce 0x1b6c1948d2f115d)) (q (w 0x195413783ab1666 0xaec308862b148e 0x217c42288630f7e 0x14fa550c9210cfa) (w 0x14dc55086d10d22 0x23ac50788c5100e 0x19f442b89890fce 0x236436e864d1242)))) (q (q (q (w 0x304c1b8453f883e 0xaec36e86d90c22 0x217c42282e311b2 0x248a1b8c41f0cfa) (w 0x250420989d301b2 0x1aac17183710dae 0x236415d86dd0c9a 0x36629f85b9083e)) (q (w 0x324a29fc10d0e91 0x1b6c4bb80050002 0xeb432a8c13189a 0x262442283ab1c2a) (w 0x217c3df875712be 0x22bc341886310ae 0x1615d86110a7e 0x23ac0028e190da1))) (q (q (w 0x236436e864d01b2 0xdc44754005883e 0x231429d8a0f0dae 0x16326841f000a) (w 0xd64626879d0da9 0xdc6220850881b3 0x146a20fca3b1ed1 0x18c7ff453f9ece)) (q (w 0x1b6e0318c9c8c9b 0x265a36ec063154d 0x3623a4c6330792 0x10fc7248a430f2e) (w 0x161427984f90576 0x21844e38f5b0b02 0x36633f885f108a 0x3ffc38f845f0929))))) (q (q (q (q (w 0x1a7c2a880d88f3b 0x15ec00286790e16 0xac41d640d991a6 0xa9c62647e786d6) (w 0x151c27c8580854f 0x17840ea8226900f 0x23942ef8c610e3a 0xa24023812b20d2)) (q (w 0x124c24886110caa 0xeac1ac845d1c0a 0x22fc15d8e491ed2 0x16147ad843f11a6) (w 0x1efc04f86ab0b02 0x215c4af88630f0a 0x19e4385869f01b2 0x21844e3857b000a))) (q (q (w 0x1544341885f108a 0x3da451d88a8800b 0x16042c28f5b087e 0x215c4af809f0d56) (w 0x143418861138e 0x30a2002c55101b2 0x13e464b40d98652 0x3d42095c5850b02)) (q (w 0x31f462649778c62 0x3f7a4e9cf09187e 0xe9c13e8391087e 0x218c3df83671616) (w 0x21fc4824aa18d06 0xb5c4e9824b14ca 0x23943cb85c31396 0x218c3df82210366)))) (q (q (q (w 0x2a8421f88571312 0x16140028f5b100e 0x27ac3418861138e 0x16147ad88071542) (w 0x27c3418861138e 0x274e5328168900f 0x47c4498f17117d 0x117629f845d0926)) (q (w 0x111422e8107117d 0x161442b895f087e 0x21844e385811eb6 0x27c35588070d06) (w 0xd9c506445d800a 0x11762a8845c900f 0x125c20a84f919e9 0x2a862c285811eb6))) (q (q (w 0x2a847cc84430a11 0x2c64389872f00d2 0x22a2221c01501a6 0x31c4551450988ba) (w 0x2a8616b83270706 0x52c22f80e51ee9 0x218c3ab8bcf179a 0x257c24b83cd0d02)) (q (w 0x3da255cc68110ae 0x2b0c51d89590792 0x2b5e340885712be 0x107a26ac98909a9) (w 0x1a0442b895f1586 0x2dee1578758883f 0x88477a81271571 0x271c42f8845000a)))))))) (q (q (q (q (q (q (q (w 0x1a7c284868310c2 0x110c22f80069573 0x124c24b80150082 0x49c221c14b028e) (w 0x215c4af8861138e 0x88434188630eae 0x1455c86ab013e 0x77c62d4ab98a12)) (q (w 0x1aac56b4aa7954e 0x16042c28f5b013e 0x14243418861138e 0x2b5c4d288f495af) (w 0x107a55cc5091572 0x3d6c04f86ab087e 0x21844e385810b0a 0x2ae447785090d06))) (q (q (w 0x107e2a8845d00be 0x110c08f832715b5 0xb8c110809f0d56 0x215c4af88630eae) (w 0x107c3418861138e 0x110a22ec509000a 0x218c42b875712be 0x28b455144438d06)) (q (w 0xc9c1ac8a0d071e 0x300438586d291df 0xc9c4778b3303ce 0x13cc08f857b0cf2) (w 0x21844e385810886 0x27c355845d0d06 0xb8c28480050442 0x2cac43f4443883e)))) (q (q (q (w 0x3a9459980d103ce 0x1d5c19382d71542 0x1420f868310c6 0x123c2218f3d0a12) (w 0x107e26a8856800b 0x113420284010ba5 0xf7607083dc8887 0x117633f836713e1)) (q (w 0x3222061c0c3022d 0x1f146cf45098726 0x23be00288fa8f8b 0x38f24f8c2bb1871) (w 0x218c3df810d18c6 0x30e445c4a2d8576 0x218c3df852d145a 0x9841d64a2d8576))) (q (q (w 0x304c4824ab99956 0xd646ef89d70c22 0x217c3df8845075a 0x234c15d868310c6) (w 0x41aa56bc8ef0a5a 0x328c2f28f511fe6 0x292c4c486170c2a 0x18c433e88571c66)) (q (w 0x234c47e89050b62 0x2b6e4778ad70e02 0x39941f98ae31571 0x26244228f511826) (w 0x215c42f87bf12be 0x18c415d868310c6 0x2b6c2dc88d3120a 0x23bc3558ad70e02))))) (q (q (q (q (w 0x27c629689f09573 0x1efc4f88ca7126d 0x2ae446e868310c6 0x345c2d648dd91de) (w 0x1c044c08dc70172 0x22e24c0c52d0d3e 0x37bc00749f193e6 0x233c50481c11426)) (q (w 0x27ce19684c51cee 0x23d44f882a91851 0x260448242a9865a 0x260645488ef098a) (w 0x19ec42b89891005 0x5024c0c98113e3 0x3d64553849701aa 0x218c3ab8127207a))) (q (q (w 0x215c4af885912aa 0xf347b241418d06 0x125a504cc03132e 0x3cb255cc129079a) (w 0x16c40a04ad788be 0xb4406a838c95b7 0xe345538a08871b 0x265c1e6820b0eee)) (q (w 0xe362d890271806 0x18bc37e854515b5 0x218c3d28757071a 0x215c525885912aa) (w 0xe3c494869f0d06 0x272c3928b58871b 0xe34475832705ae 0x24a434f8221071e)))) (q (q (q (w 0x8840a0438d800a 0x3dd47ac41418b62 0xd042718b6c8eef 0x2fc22d879905de) (w 0x117c09182d101aa 0x88435581410eee 0x218c3d2875710b2 0x2a9c62785b10d06)) (q (w 0x21644aa88630eae 0x3d6205fc6830b62 0x2fc1e68c21007e 0x215c52588630eae) (w 0x38fc32a40bf8d06 0x9e4157863506fe 0x211440388c5017e 0x24a434f868310be))) (q (q (w 0x33cc18040bf800a 0x23ac19382d71542 0x14494838d017e 0x1ea4768848a817f) (w 0xba46778249075e 0x3447a78fe303ba 0x255481e8a3b0722 0x216435587490b62)) (q (w 0x16c4813852d12be 0x2fc34188571496 0x48e4c088dd0b6e 0x28ec1c88fdf0fbd) (w 0x1d24341885712be 0x275c433835907da 0x409c296869f0e02 0x1a0c42b8a4b0b62)))))) (q (q (q (q (q (w 0x3446b58f4e8283 0xb5c81e8a3b0722 0x50447a8749064e 0x292c4af90270246) (w 0x16dc05f85b110ae 0x1a0c42c895511ba 0x28144eb41239302 0xbac7a741418a5a)) (q (w 0xeac5068ce306b6 0x218c3df903d1476 0x16c44af885912aa 0x1a0c42b8a4b0e92) (w 0x3a92124c1231302 0x23d4506835919e6 0x2fc09182490282 0x2fe4c085b711ba))) (q (q (w 0x3943178bbd15c9 0x40f451d8ec101aa 0x1a0c42b895f024e 0x275c74882730e02) (w 0x14490852d1262 0x48c6eb88ec8247 0x275c139862b07da 0x24c42968e910e02)) (q (w 0x237400280bf1242 0xf3457240bf9302 0x269405f41238252 0x2741f540bf9302) (w 0x14b44eb87011ba2 0x27674886250c46 0x1c0431187890df1 0x2992094c69f1d22)))) (q (q (q (w 0x5060b6816b0216 0xcb42628079038a 0x233c0e081a48493 0xafc1d68b0b06b2) (w 0x131419682491142 0x1efc1c781291172 0x237405f867d10c6 0x4a20d2c8ef0a5a)) (q (w 0x4a67488625145e 0x69409489f31171 0x19f443187bf11de 0x19ea094c8dd017e) (w 0x27c409441a5883e 0x37e41998ef08253 0x27c47289eb03de 0x2fc477852d0252))) (q (q (w 0x48a094c8a911ba 0x39415f8f751c1a 0x40f47ac87df01aa 0x1a0c431875710ae) (w 0x275c1ac870110ca 0x4a447782210a5a 0x4a44d2890511ba 0x92675388e48247)) (q (w 0x1d5c12480d116e1 0x2fc091868310c6 0x2d7205fc12911ba 0x2fc47f41238e02) (w 0x4a615e905a817f 0x23ba124cfbf1905 0x1438881238246 0x36e415ec0bf00be))))) (q (q (q (q (w 0x3204182433391de 0x1c0451643418daa 0xaf44528ca71172 0xcce47783330d06) (w 0xe364718701136d 0x218c3df8ca520c5 0x14b415e838d0d06 0xccc4d280bf11de)) (q (w 0x22e455089d68667 0x48c154438d8a5a 0xb8c477809f071a 0x19ea091c333057a) (w 0xc9c10b80bb1576 0x48c19982bd017e 0x84c1938fbc8247 0xd64770838306fa))) (q (q (w 0xccc15e80bf1d4a 0x1d5c35881468553 0xaa4068868310c6 0xccc15e80bf0246) (w 0x1b542e883048247 0xaf61df85d88553 0x1402f809d062d 0x2a8a002c123017e)) (q (w 0x3654154800f0436 0x19d42328463077e 0x4346fc8d8f0cda 0x27629685b5098a) (w 0x241210dc1f90579 0x22a471c89d7134a 0x48c05f8005013a 0x23ba04ec8ef0a5a)))) (q (q (q (w 0xa5411e4005800a 0x84c12886bb12da 0x84e16d82d9001e 0x48c04e8ea70009) (w 0x17543638676847b 0x181414581ef0426 0x8f424080670b6a 0x143028c09114e)) (q (w 0x1605f8123013a 0x240204ec3670461 0x183404680bf800a 0x14ec50d80ea8247) (w 0x3841d688bf0f6e 0x1434f8bdd1942 0x1422075c2bb11fa 0x56406a80e50c2e))) (q (q (w 0x56629486ad17fa 0x3ac482854f0c62 0x23fc0eb860d0576 0x48c45488fd11a6) (w 0xaec0ac40eb91f6 0x1bfc482854f0c62 0x234c45481d701d6 0x240447f88fb11fa)) (q (w 0x3ae4728123000a 0x14480860d198d 0x131c0d840eb81d6 0x3ac306872a8247) (w 0x8320acc0051202 0x22fc106c7b5101a 0xcac21f8b0f09aa 0x153c31882bb09be))))))) (q (q (q (q (q (q (w 0x234c0ac86ff120a 0x1448088ff11f6 0x1c1448040eb81d6 0x3ae00280eb02b2) (w 0x2fa0acc3991275 0x37c4075805f177e 0x37c402f4213817e 0x2fea118c0eb017e)) (q (w 0x1ed455182191b1a 0xb5c7918359075a 0x234c15d854f01d6 0x84c118832b0d1a) (w 0x2022109c8fb017e 0x209c4448231949a 0x2f7c70d8c7e847b 0x131c1838e130cea))) (q (q (w 0x36bc74a42a9821a 0x1b2c4d3848d0cea 0x131c08682a90706 0x1c5c52989fe8553) (w 0x30cc18e82191546 0xaf602f832b05ae 0x19d470284090681 0x1a1c56a848d0cda)) (q (w 0x14ec0898b0f070a 0x3ac1c782bc85b3 0x2b5c38f812a857b 0x1ed43de895f138e) (w 0x2a141d5806300c2 0x22a4482854f0576 0xb5c19588d3117e 0x3ac02f82d9057a)))) (q (q (q (w 0xaa409142bd8dfe 0x2b644714123866e 0xe644a6823c8553 0x153c47e81d70bb6) (w 0x22fa11ec6ff120a 0x8f4472431795b2 0x23ec15e812311a6 0x48e05f80eb0426)) (q (w 0x3754701857900bd 0x123c38284c316ee 0x3ae05f812301d6 0x3c42091c4330c91) (w 0x1a2a109c6071526 0x8f64b683230dd6 0x195215ec36915f5 0x3f5419143338576))) (q (q (w 0xe1642d867c8683 0x32021c6c11517e9 0x2d842f584510b9a 0x3b0a1e6c72b185a) (w 0x12dc256441f8e02 0x1304744445b88c2 0xe3c2a286e288bf 0xaf2271c3231f76)) (q (w 0xaec6aa42bd8732 0x14a61cc86e28a13 0x35a420b86630921 0x174630986548af3) (w 0x5ea331c7011a91 0x1b4c064834b032e 0xf9c1f4844e82f7 0x1ac639483ac889f))))) (q (q (q (q (w 0x397a35dcce719dd 0x169c2d183e707d2 0xc4c2fd47178a42 0x1cae04f88f88e53) (w 0x29440bdc17b1ce1 0x14842d386a10e56 0x169c350817a8eef 0x64a0bdca510a42)) (q (w 0x30dc47484f106fa 0x1484350800508c6 0x244c1c78c8a8f13 0x22ac48389a5141a) (w 0x1a8436983590f12 0x5ec29085a70e2e 0x2b0c46047898eee 0x13c23ccc8ab120e))) (q (q (w 0x118c61b8ded0186 0x70c3c482e30f32 0x168c3508717089e 0x5ec3bb85210b4e) (w 0x13c41a581928187 0x14843508463186e 0x244c15d8bfe8327 0x182471a890d11aa)) (q (w 0x168c34480b91c4a 0x241c48786d306b2 0x5ec06186d30326 0x14842d386a107d2) (w 0xb4410240b98eee 0x16419240c38cce 0x282c08b8c3680b3 0x9020bdc461096e)))) (q (q (q (w 0x3ac20c9cf8500f6 0x1802102c5d504da 0x234a1a5c5b516aa 0x1486675844f9742) (w 0x2e22d3c42907d5 0x7ac4b740b98ace 0x540a347178baa 0x202c47947778296)) (q (w 0x1e662b6903e8f13 0x1b5c36a869f0e15 0x16d430185f88f53 0x20b411185c49013) (w 0x361c440888312aa 0x184c2d890070c62 0x216e33a8e1a8447 0xfc433c0410bcd))) (q (q (w 0x3772453cd010296 0x4e406748dd8226 0x12b2476c46905be 0x20dc31048ef8cea) (w 0x278418048378f22 0x23d6171835906de 0x3daa4a6c6030bad 0x92c10c87b3053e)) (q (w 0x15442858ae88f67 0x1ae434a889092df 0xe921b1c50b06c6 0xaec60c498186d2) (w 0x26de060813c934f 0x275e19786071cf1 0x85c11f8a2518cd 0x24224f0c1bb065a)))))) (q (q (q (q (q (w 0x33224f5c09f000a 0x96411349f18ae6 0x218c3c281d31bce 0xa324f9c85912aa) (w 0x15b46e049ff8dfe 0x123427986bc940b 0x28b61948e949413 0x12c2526c3b90c59)) (q (w 0x118409b878b1b46 0x17045044a518976 0x188c2ec4a09875e 0x10d421d8ef8950b) (w 0x2a861ed84b49527 0x11d2553c42907b5 0x34941e74abb9aea 0x17946b385e29587))) (q (q (w 0x2b6e27b8c7a95ab 0x34ea571c65d18bd 0x77c50d89551446 0x2b9615d8b6e9447) (w 0x2f5a574c52f0919 0x389c5d54b2b8ada 0x2d563018b910bf6 0x19525acc7031e41)) (q (w 0x184c318869305fa 0x102c20080b485fb 0x6646fb4b5d8786 0x21a470481170b5a) (w 0x35d46034b6d8a5a 0x11c435e4b818a22 0x237629788dc977f 0x2db25e7c03f0291)))) (q (q (q (w 0x12f42564b6d896e 0x2f7627d86b897af 0x2c325efc6ff15cd 0x130465b4b0d997e) (w 0x17e414d864a97ff 0x12e42444c078bfa 0x30e62b68bd69813 0x11d45a08ae30fe1)) (q (w 0x2b8e2618d8a8fe3 0x2faa5a0c26b1759 0xcc44124bad84ca 0x17e410b860e97d7) (w 0x1314574460f8c02 0x313632f849495d3 0xf4c33b84ef07d5 0x39646544c5b8b6a))) (q (q (w 0x317e2da81f90436 0x1f6617b87d90bb1 0x318675f846506a5 0x243a631c6a519c1) (w 0x319645a88f101d2 0x286c6ff80ef14a9 0x409c6b140ef9386 0x26ac50a4c678b62)) (q (w 0x1222638c36f0d7a 0x1a7263dce1b1e4e 0x2bac7f3469d92c2 0x1a72575ca1b12c2) (w 0x382c434469d9436 0x364434448698986 0x12344bf866d0812 0x1e04116497f890e))))) (q (q (q (q (w 0x31fe28385868f03 0x287a640c7b71429 0xda44f34a1f806a 0x2d421780aa93cf) (w 0x324615d8980885f 0xbb4649c6611051 0x209c41187a510ee 0x3022411c6131bce)) (q (w 0xc46044c9d88c2 0x12b2604c461006a 0x12ca650c5f9086e 0x2e6a654c433086e) (w 0x9643ef4b9b87a6 0x3240d04cb984c2 0x186c35e40c98182 0xd540d541a186ee))) (q (q (w 0x8d403e43558346 0x3404d80af064a 0x3e4c0e38267171a 0x1a8c0cc838902f6) (w 0x1b3c36b8f8714ba 0x282c6b28c370a5a 0x2eec205840107ca 0x5ee23084b11e8e)) (q (w 0x25320e3c5671ce1 0x13040d842358b6a 0xdde29384868363 0x59a1c4c10715d1) (w 0x121a293c331098e 0x2022367c4650202 0x3a36bc5b51aee 0x7ea062c031018a)))) (q (q (q (w 0xa462c4809929e 0xe246d9816d090e 0x2fa24a6c1c10a5e 0x1be437a83110bde) (w 0xc4437d494f8ada 0x39046058c391afa 0x12f4381894f0cda 0xeaa4a7cefb0ada)) (q (w 0x49c5a74a5d8e76 0x2d3e09884b095d3 0x12ca5ddc54f1a79 0x10ac2d181510852) (w 0x14cc0474be98ad6 0xe6453e408f87ce 0xd0a53ec36f0a67 0x4c40074c398c6e))) (q (q (w 0x1a6458e4c59826a 0x1f343e587930a92 0x1ecc5d58f6a8f27 0x2408b47b38946) (w 0x2db407f8de0822f 0x1c14505817b10d2 0x2dba0bdcf7b097a 0x31c20ecc1d901ce)) (q (w 0x9546f34b1d8a22 0x37925b6c6171826 0x140c1a24b6f87ae 0x2c363c88b0c868b) (w 0x26243c9c79315a9 0xb840674cc99496 0x35cc72e83da819f 0x2b7e1c28ade85c3))))))))) (q (q (q (q (q (q (q (q (w 0x1314474800311cd 0x25c44ae4ccd897e 0x27e2670c42d0852 0x26245dc493f927e) (w 0x14a25dcc6311496 0xc6425a45298aae 0x15b433143198cea 0x339e1f28e9a8cc7)) (q (w 0xc82679c3d70961 0x2ba267ac2df0272 0x27bc3294ae98a06 0x33f6442899693df) (w 0x25ea682cce70789 0x2a34708497b8222 0x14ac1f54d079c5e 0xa2434d8fc49a2f))) (q (q (w 0x1a6e34986e11a9a 0x38d208bc00d022d 0xefc68146e18d4a 0x34be16484109a4b) (w 0xc8a20dc41b13f1 0xe547e24d3d8dda 0x352668683ab075a 0x12e46f68d071a81)) (q (w 0x70c2d24d0788c2 0x2bc0ca80b28b4b 0x345e28f8d16832b 0x2bc05981bf0125) (w 0x25544b08b429ac7 0x359e14f864a9687 0x7040058103011d 0x3e40fa8ab6811f)))) (q (q (q (w 0x2a72123c329048e 0x2a762d88ce3114e 0xa2e2da86050515 0x338e017840b0785) (w 0x239445f81051151 0xe6c5c48ca29ad7 0xf3c3e087e29713 0x12420a82bf088e)) (q (w 0x179467e8dd91b0e 0x1a4c2d88631110a 0xff43cb47c18c26 0x1adc35c855f2026) (w 0x21ec7a88d4d0dbe 0x1a4c3cd87a51312 0x105620a85788fc7 0xa461a482670521))) (q (q (w 0x3b7c59f45798472 0x7b410b83270c0e 0x8ac3178fa099fb 0x10426b8c2bb1cca) (w 0x38446147d58faa 0x23926b9c8e9115a 0x13144544d7581c2 0x4840928a9a9aef)) (q (w 0x4840928b189537 0xe541c887409afb 0x14741ef85169b1b 0x28bc6b385fa87bf) (w 0xb5c2768301061e 0xc0418987208a2f 0xa7c192451d85ae 0x364610c8bb11b1f))))) (q (q (q (q (w 0xc9421983490a2d 0x93416b85b50bfa 0x31c23484650cda 0xc3c18045178196) (w 0x11aa6d1c2d70692 0x13b44a3837d05ee 0x1194336824d0b6a 0x17ea065c0cb08d2)) (q (w 0x31c0658da30a2e 0x2be415a40cb8b6a 0x16d416b80cb0cee 0x11aa17bc24d049e) (w 0x1474060894705f6 0x1a8c1a6835105ee 0x934065867706a6 0x237a065c2d70b6a))) (q (q (w 0xbde48788cb163a 0x9cc18281010e95 0x86412881f50baa 0x11ae06582d70b6a) (w 0xc9433b86f11acd 0x10cc16b80c1018e 0x16d423585fb0bfa 0x1754139830489db)) (q (w 0x4e41ec451783ea 0x13b428b82511b22 0x11ac2fe85fb0866 0xb5c2da800d0196) (w 0x7e43a58bf48197 0x17f410e800e88d7 0xb5c2da846b17a6 0x2e8440a446b8196)))) (q (q (q (w 0x22b448388c3122a 0x364432544ed91ae 0x17f42fd805707aa 0x3c2da82d7043a) (w 0x2a8c182451d8196 0x7e45c9874b1b22 0xca416b85b50a3a 0x263445f446b88d6)) (q (w 0xc49d451d920a 0xdf412848159226 0xef428b83050c5a 0x7e42eb85d50e96) (w 0x17ec5d8821d001e 0x263606582d70b6a 0x28bc0668aa3030d 0x11ac794869f0c86))) (q (q (w 0x263416b85b51de6 0x17540fc83c2830f 0x11b41f3862d153e 0xb5c2da8af90cee) (w 0x145a235c1870196 0xb5c2da81f50e96 0x8745d585fc9763 0x32c007898d0b6a)) (q (w 0x18b2235cbb108d6 0x7e42eb85d5077a 0x2ec40c385b508d6 0x17f402b83d8830f) (w 0x61c10c86451b22 0x61e4c682d70b6a 0x3c0fc8719001d 0x16d42fd821d08d7)))))) (q (q (q (q (q (w 0x3a4c6c1870196 0x12042eb4da383f2 0x28bc33b81f50a2e 0x36441928bab0de2) (w 0x11ac10e85fd00ae 0x61c06582d70b6a 0x32c2354187931a 0xf5c83c446b8b6a)) (q (w 0x17541be862c8903 0xcc68583bd060a 0x175a28bc5b5001e 0x2ec412885171b46) (w 0x32c16b85fd0432 0x16d40c3848108d6 0x19dc363862c8a2f 0xef418283eb08ce))) (q (q (w 0x7e42eb85d50e96 0x32c16b8bb1001e 0xf4c2da848108d6 0x1aa2065c1870a2e) (w 0xd443138623145e 0xbec476418787ce 0x145e2338ae088d7 0x7e41f583bd1509)) (q (w 0x240481288d28d8f 0x3c09c8325071e 0xb5c2da85170d8e 0x32c2f986050c06) (w 0x2a024c6c3d307ae 0x4a40e78eef19e2 0x218c3df87570f0a 0xb5c45488d30d06)))) (q (q (q (w 0x43c01b4a859202 0x180c542889295c3 0x26a2542c0cb0c0a 0x5dc3548a2f03ea) (w 0x3f439083250cee 0xb5c2da813908d2 0xe3c50689008e43 0x28c05482a29353)) (q (w 0x2d1c20689a912e6 0x2b8418285d906b2 0x3c0fc83bd021e 0x16d4542808b0e42) (w 0x17cc2f7860305ae 0x28e1f383d70196 0x22da17bc2f71271 0x1a0c5e688591562))) (q (q (w 0xdbc6c947218c22 0x3443908147116e 0xbdc34188630eae 0x17643ec8611060a) (w 0x19dc0fc83bd0d22 0x47c09c84a9001e 0xb5c2da831d064a 0x32c2f986050c06)) (q (w 0x1c864c680a307ae 0x940c485211151 0x2e64182452181a2 0x12942d181c90a42) (w 0x1c1c234849b001e 0x61c17b8a2f0cee 0x391c313840d080a 0xb5c2da86110b9a))))) (q (q (q (q (w 0xf5c06586050c06 0x61e390898d0146 0x10160fc83bd0bb1 0x9dc1528a431201) (w 0xe3c0bf88ed05f2 0x17646718cf5145e 0xd443548a2f03ea 0x101400784690cee)) (q (w 0x180c16b85b5030e 0xf9c1eb80cb0be6 0x28e390898d0146 0x31ac0198e590bb1) (w 0x33d45e981f917ea 0x32c2f982d70b6a 0xd465828900830f 0xcc182840586b2))) (q (q (w 0xb5c2da81f90bb2 0x126e06586050c06 0x11a462d846b0bb1 0x16d424d800f0786) (w 0x28c0c383d705ae 0x310c35b4187931a 0x1a0c42c89611206 0xbde33b82f70d22)) (q (w 0x11ae16b846901fa 0xfac087846705ed 0x3964182846b001e 0x28c0c386110b9a) (w 0x181430182d70b6a 0x26341e983d70196 0x61e67a800e8147 0xf5c05189e50652)))) (q (q (q (w 0x2f4a051c0cb0be6 0xb5c4f28329178e 0x11ae00188f885ef 0x11ac24dc6031201) (w 0x23dc05180cb094b 0x238462388e28147 0x1efc4c483a50576 0x14341886310ae)) (q (w 0x92c1c78a2f1202 0x180c3ef8900874b 0xa8c15285218196 0xc9402b83d9086a) (w 0x181430182d7074a 0x32c2f980a30bde 0x9c405743a586b2 0xd342908251111e))) (q (q (w 0x317c007807d0e4a 0xf641f284350852 0xc7419282f900ae 0xb141ac82d70b6a) (w 0x18142f982f70146 0x9c606583a51546 0x22ea290d01d1201 0xaec46f88e11daa)) (q (w 0x2a8c138838f0a42 0x180c1ac83a5168e 0x2c0a138c0cb0c0a 0x6221d2c0cb0c0a) (w 0x122c297859d0126 0x7d459b84d11c0e 0x31ec62f81cf0b9e 0x11541f28429060a))))))) (q (q (q (q (q (q (w 0x15c24a83d914e2 0xf1c30182d7023e 0x257c4698785000a 0xbdc341886310ae) (w 0x18142f980a304e2 0x218c3df8e810196 0x32c2f982d70d06 0x126c0654271874a)) (q (w 0x9c647c827105ef 0x139c1d2c40d07d5 0x5fa273cd250436 0x14861dc848b0a72) (w 0x3afc6308c5b09de 0x19dc273800f0272 0xf5c1e9846114e2 0xb5c2da80a304e2))) (q (q (w 0x13bc23085208147 0x189429d87a884e3 0xd2c354817f070e 0x9c41f584370ae6) (w 0x2e7425a84ef096e 0x180c09c8ebf18c2 0x118433b80a30196 0x3962138c5b505ae)) (q (w 0x86c18286c5081a 0x359a273cd2503f2 0x180419284370dde 0x148609d821d096a) (w 0x9c2273c11509cd 0x1484273800f0202 0xb5c2da84610cee 0xe0c18242718146)))) (q (q (q (w 0x8646c744e783ea 0x28c16b82510696 0xc141c0817e8a43 0x3184277852103ea) (w 0x1c9408082d71d7e 0x2fdc1a5417f8b6a 0xd422f9c34d04a2 0xd4606586030c0a)) (q (w 0x624454844f0295 0x166443180930eae 0x1a0c2ce852b0a5e 0x31ec24d848b09a2) (w 0xd6418285cf03ea 0x9c430182d706a2 0x4bc03e811f08ca 0x32c006860502fe))) (q (q (w 0x2e52049c1010016 0xfa4325417f8d4e 0x1a9414e41898d52 0x3c10e86010312) (w 0xe0413987d90436 0x92c12681f5060a 0x24c05182d70b6a 0x23e461e890484e7)) (q (w 0x1a0c42b89891206 0x19dc051817f04e2 0xc120bfc5b505ae 0x8741a5834d1b46) (w 0x32c139817f0be2 0xb5c33b80930146 0x14dc245417f8b6a 0x9443228d9507d6))))) (q (q (q (q (w 0x1a8435184e70696 0xb5c33b80a302fe 0x5fe065849b0b6a 0x5fc11785f30601) (w 0x28c16b85b50cee 0x9ce29b86d482ff 0x37a448e89a5116d 0x126c139829d8732)) (q (w 0xc142e6890507d6 0x2fdc3228329080a 0xd2c128862f0c86 0x32c302860305ae) (w 0x118c33682710146 0x38e4182417f82fe 0xdb4481434b839e 0x23e403080050ff2))) (q (q (w 0x28541d5822d044e 0x1efc3c288d30576 0xd2c454868310c6 0x32c30282d70bb6) (w 0xd2e065849b04e2 0xd2a1a6c1f51d8d 0x192c51783250266 0x28c16b821d0c02)) (q (w 0xd340bf824f07ca 0xd2a1a8c5b50772 0x24c1a8800f13ca 0xc7417c83568697) (w 0x93c32586a7145e 0x22e2127c21d05ae 0x246a14ecbcd053a 0x19dc22a829d1636)))) (q (q (q (w 0x2fdc17d8cd30d52 0x2e542908251023e 0x874300862f049e 0x4540868113001e) (w 0x180c16b834b01a2 0x24c13880a30196 0xee41a683e707ca 0x28bc6b3424f8b6a)) (q (w 0x24146f48902853b 0xd2e00288f885f7 0x28c436f42fb85f6 0xe642b18bfc86a3) (w 0x237c49d82bb080b 0xe6417d444f9236 0x1814317844f120a 0x9c405185b50c02))) (q (q (w 0x9c610e80cb0c06 0xbee3208c6307d5 0x28c10e860104e2 0x9c62da82d7049e) (w 0x5fa227c13317d9 0x317c182862506fa 0x3c08a81f90436 0xb5c2da824f04e2)) (q (w 0x3d1435440938126 0x19dc269835309de 0x5fe2348b9d11da 0xca410dc44f001d) (w 0xc12127c2d713ca 0x9c600781f9194a 0x2924300829d0649 0x89c007805d0406)))))) (q (q (q (q (q (w 0x73c0fc81f5045a 0xa7605182d70b6a 0xc141bd83810a41 0x9c214ec2d7053a) (w 0x2a3c45f829d0276 0x1a0c43187bf0f0a 0xc47c82bb05ae 0x5fc12380d884e3)) (q (w 0x23e448182710272 0x28c30182d70b6a 0x36606580030126 0xb5c117887f1851) (w 0x1bdc2b6870c82ff 0x1a9c19285f10716 0x180c16b8521145e 0x36446942718196))) (q (q (w 0x24c47b80cb0c0a 0x14441b78aba81b3 0x3c10e8e80853b 0x2a3c45f80fd021e) (w 0x1a0c43187bf1206 0x93a1a9c2bb05ae 0x11545b3437b81f2 0x1bc41f58677069a)) (q (w 0x238c4c282710c82 0xc94317838f1bd2 0x22ec564821d0c02 0x235c42c89c3053a) (w 0x235447080030cf6 0x28c16b85b506a6 0x34406586050126 0xa746c9427181b2)))) (q (q (q (w 0x3b4c45688b70276 0xc34188591386 0xdec13888f701a2 0x30a206cc09301b2) (w 0xca4127824706f6 0x180c06c8900848f 0xc4c0fb40d98196 0x276412841f78432)) (q (w 0xc440be85d90c4a 0xc1417f8ac90066 0x7dc30086451546 0x4ec00781f90d8e) (w 0x28c16b85b50a2e 0x1cac47b403381b2 0x235404f88d682fb 0x24c019817c83ef))) (q (q (w 0x4e40be403381b2 0xce06c80930066 0x3c7c1a64247848e 0x15ac29083eb0706) (w 0x12d426986a30b22 0x145c2348b9d0cee 0x24c019824702fa 0x36406586030146)) (q (w 0xc92127c5b505ae 0x3c10e86011ace 0xcc0be85170d8e 0xb5c06c80a30126) (w 0x1b52138c24f0b6a 0x234a14ec6d10b36 0x2a8c14e86110666 0x12d4336862f0c8a))))) (q (q (q (q (w 0x12cc341885f108a 0xcc0be82710ad6 0x1814051809301b2 0x2bfa17bc2f70196) (w 0x2b241ab43339742 0x1894182830f0a42 0x3c14e81f918d6 0x180410c821d1546)) (q (w 0x12d4259866d05ee 0xcc0be85170ad6 0xb5c06c80a30126 0xbde138824f0b6a) (w 0x15040fc8ac90609 0x87455182d3001e 0x326c65486010432 0xf9417b870b09a6))) (q (q (w 0x91c0be851704e2 0x180c05180930066 0x16d416b80d90196 0x1bcc1924271849e) (w 0x1b1c007821d0c02 0xcc0be85170ae6 0xb5c06c80a30126 0xb4e138824f0b6a)) (q (w 0x28bc363811909cd 0x1e642b7870114b2 0x1a7c16984b309a6 0x5f428b824f04e2) (w 0x24c06c8033048e 0xb5c06586030146 0x2bb417340338b6a 0x1bac63986d1080e)))) (q (q (q (w 0x24e311869f0de6 0x11b46698aed04e5 0xa2c049860107ae 0x16d47948325145e) (w 0x188c34f821d0066 0xa7413984ca8147 0x132c203841e8197 0x32c5768cd30bb2)) (q (w 0xa2c04985fb0c06 0xcc2da839d145e 0x132a06cc6230d3e 0x334c30185ef084a) (w 0x91e31185b50baa 0x93e34f84510195 0x93c576826b1291 0x16d41eb80d9048e))) (q (q (w 0x366311821d0066 0x1b4406586e90969 0x2d7404c40cb8d3e 0x2bb41338cd30bb2) (w 0x57c0b0805b0196 0x190c04983230676 0x3ad45c88601172a 0x28c33a82dd01b2)) (q (w 0x188c10e80330b6a 0x3a44268409387d6 0x4cc09d8b91099e 0x874311809300ae) (w 0x35d445f409387d6 0x35dc0d3849b179a 0x1044126859f1afe 0x176457687ad03f6)))))))) (q (q (q (q (q (q (w 0x133c2688d950a56 0xcc08f81330276 0x17f45c88eb507d6 0x16a065c21d0b6a) (w 0x1044225807f0132 0xcec191407f8a56 0x134423084b50de6 0x18043218b9100fe)) (q (w 0x16d42ec87ad043a 0x24e203fceb50066 0xbb204cc8f10532 0x315450a40d99016) (w 0x1e9406c88f311a2 0x58634188630f7e 0xb34123c38f0132 0x8740af8bed0646))) (q (q (w 0x19dc3788324849f 0x2404166816084e3 0xfac23e853904e2 0x232a139c21d0c02) (w 0x234204ec8f1013a 0x1e9442280d91cca 0xa2e341886310be 0x19bc37c838f013a)) (q (w 0x1e2204ec70d059a 0x236214cc3a715de 0x399450b429d9cca 0xa2c330829d0532) (w 0x218c42f87bf108a 0x202c4b7428b8d06 0x24e4465891b124a 0xc941c7828b11e2)))) (q (q (q (w 0x2940d3809d0642 0x1b402d81811456 0x9cc208843d0592 0x93403f84bb098a) (w 0x73c57687ad03f6 0xfac0198d950bb2 0x18043178b911d6a 0x24c065821d0b6a)) (q (w 0x2e44480405b801e 0x293c7a2406d843a 0x1fe26784d30676 0x2aec00f80dd1b6d) (w 0xc4df85031d7a 0xfb401c83691386 0x240c472868310b2 0x3ad45c8807f0b72))) (q (q (w 0x7e019800f043a 0x23544888e8711cd 0x32c02d806d003e 0x3ad404983eb0066) (w 0x4cc19d401f801e 0x28bc16e8325063a 0x190c00f862704a2 0x16d475a8b910c02)) (q (w 0x3c1f5821d0066 0x16e6ca85d2803f 0x7ac036cd1b04a1 0x1fe30285bd0fee) (w 0x2440d3859f0821 0x60431381170f8a 0x293c16e8a2f0916 0x1fc19d8ba70646))))) (q (q (q (q (w 0x16d42678d950a56 0xfac1eb80570066 0x6a4461409d843a 0x29648388e9123a) (w 0xcfc22b8a2111c9 0x73c05280cb91ee 0x17541028973075e 0x189c2c985890ba6)) (q (w 0xb7418482510df2 0x1fdc13882cd0cde 0x35e4236811b1ba6 0x130c3818a010c06) (w 0x87401985b5013a 0x15c1eb809307d6 0x372204ec00f003e 0x3654052c2351c02))) (q (q (w 0x1344266884304e7 0x15c1eb8033013a 0x1bea04ec00f003e 0x91e3868a2b048e) (w 0x1a7451e86831271 0x202c1d387b70f72 0x23ac57788bc8517 0x19841c7828b11e6)) (q (w 0x13cc51582470df6 0x2ac38682c90822 0x91e26284c7049e 0x91c29c83151a5d) (w 0x99431385d30bde 0x16d40e787ad03f6 0xf5c04983eb0066 0x7c0298057009e)))) (q (q (q (w 0x2742628d95001e 0x28bc5f3900a848f 0x17642eb86270bde 0x365426384c5048e) (w 0x24c1f5821d0b6a 0x274007801f00ae 0x180c11e8ba6848f 0x8f602b821d0662)) (q (w 0x73c2d481c1049d 0x174c2ea871b080e 0x28bc37986eb0c4e 0x132c02b80330646) (w 0x8742fd83d7047a 0x6a4465424f8b6a 0x6a648788f11272 0x333443187a501b1))) (q (q (w 0x2bb40d581a90d06 0x17541028407039e 0xb7412886270ba6 0x36601985b5059a) (w 0xc46a8e871221 0x235c648891c8357 0x6ae43187bf0356 0x25ca102c683199a)) (q (w 0x29bc46585230122 0x243c47889391236 0xc941c78a2f040a 0x93c0af815b01b2) (w 0xfac10e80330fee 0x91c26580570126 0x7c04e823d07ae 0x33344784091801e)))))) (q (q (q (q (w 0x1bf42c886f681b3 0x6ac341415b97ce 0x3640d5c90102bf 0x56c1c780330996) (w 0x91c26580910bde 0x15c1eb8093043a 0x3c00f809d047a 0x20040f58a248123)) (q (w 0x27404880938c0a 0x7e007801f00ae 0x232c06881c11011 0xaec537836913ba) (w 0x243c46f89391236 0x23a2048c15f039e 0x36647388f10006 0x24e448d8a6f1195))) (q (q (w 0x3640e08161121e 0x5940d3811c82b7 0xb342e9840702b6 0x364048838f064a) (w 0x13c1eb821d0b6a 0x2bb40e7800f00ae 0xf440c080330f5a 0x15c0498aed047a)) (q (w 0x262048c033001e 0x19bc37c838f02be 0x6aa04cc0d9059a 0x28ac04c8325071e) (w 0x1c3406c800f00ae 0x73c1eb823d043a 0x24402b80930066 0x93431385b500b6)))) (q (w 0x16e00783eb003e 0x1a7c0c684070da9 0xcc2da8aed00b6 0xfac31380570126) (w 0xfac31385d5001e 0x8743fb806d0b6a 0x2dc00f00ae 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8120885333),(2,139102516093015),(3,25389360799403214108672004),(9,8412530502476195242009),(13,11342110805),(14,762659319474213650280250245124),(15,631419243951217374821971280004),(17,515044718053547161499015979150),(21,1121523314164293729),(25,15504023733),(33,77380439942792452984569952),(34,1603350193599184932),(42,7969822193993922060423),(44,896320791397974151),(45,42373848456669757833074097404660301956),(47,1139537711398584407),(50,10330361342607443001361),(51,125906699329705),(53,202317388062737),(63,77077544427626741850488982),(64,11879645328),(70,136904768659609),(71,1013422626637553797),(73,77077544427611897369641095),(74,92914571714612),(75,1148557009912299708),(78,5172586446448372734541589128560772),(79,16979255381),(80,69825095983129),(81,347130055780527591572672390367121568227460),(82,75264155698204798826643588),(92,9445872500154771898583),(93,127005741097110),(94,1540282755714834454),(95,139104865656919),(97,1032472219045714252643984113670),(98,98417364869254),(100,6936696433976968110220),(101,524940984074952640844150489124),(102,117661972979867),(103,7748474768760792842387),(108,1117010369560608820),(109,1148543811208814740),(111,1823973793681547270),(117,1139536064345866327),(118,1148554809681158351),(119,1878047778421514269),(121,141298586280021),(122,1612345298024325127),(139,810733705035423879),(145,131407076188334),(148,1333088032106160145),(149,1837662168523980829),(160,7969952807728964640904),(162,15975119085003753037832),(172,139654620708927),(175,76170222797040673794539573),(183,815235655193903236),(188,9224371956933029240979),(189,5152358512251447689838106418512024),(190,16980295892),(191,101167217688724),(194,1062190940680720776838831611925),(195,968375086095581316),(196,9372081034555299414190),(201,574459795310133834047684739206),(202,62870636581025026227159176),(208,1711436584051908637),(210,6788973842805157511255),(212,76171477175644285463101490),(213,76171477184669077708718133),(216,1121523864993964185),(217,101715093651496),(220,115465624213971494951698470),(221,127004935659667),(227,1013430327178879126),(236,30528513107957241065046021),(249,828761848849604741),(251,1139528367697362984),(262,124524045330202373357117469),(263,732949363068038787095003955209),(265,1148554809680666774),(269,8523224522252052742276),(273,4686036001307275018281),(274,3726548580652896616489),(276,30225949706237499448532996),(279,828761849185280148),(280,115465550426990251707187236),(282,1121523316177797284),(286,77078208519438738604105863),(290,222122824687669),(292,7220844858558730227092696770920476),(305,84122774159492),(312,77077839562028819506577558),(313,5050891988826462693983508990591108),(314,9187519004480455909527),(319,4685972943763988234284),(323,202315508604967),(326,9445881522747927412910),(327,21475876905),(328,12819341489),(339,1819487787850997789),(340,9371702647511721508893),(341,1783457341564616745),(342,1720444884831682607),(345,139103052759068),(346,9371990951566763212966),(350,572025880340955189),(354,103915728519336),(355,139650795970704),(356,15034097808),(357,1026939476591943827),(362,1153058409173942441),(364,77682819084262887344480413),(368,77077507502626044578029774),(370,9150287705672744869909),(381,77077839584555616085573810),(382,4686036001307274739760),(395,85770430586933),(396,999917328065257639),(409,1333149062249390118),(415,810733705034899477),(416,8486430124843791220886),(417,37782363340203724858834988),(418,4612122919274128515092),(419,126035017979635242799349786),(421,139102583955577),(424,572024230267830320),(426,623988277361513036796581281932),(433,940872212810579066202561560605),(440,193520556679197),(443,8080646798916378140820),(447,139100905914525),(450,3121273),(452,1013427027301343385),(454,8449568153646822473861),(461,210015244574814),(464,9445872513899338244253),(465,27448000561),(466,130306960736462),(480,436899747228860438),(486,9445881522749202432181),(494,96725430024618897746141209),(495,12839492374438441811996),(496,572025877991956502),(497,224306412503116),(509,886398317388639677134995267588),(511,9445881522749269835967),(514,69826371051568),(522,13209409044479287631951),(525,27203819656174557982982159),(528,126452360814640),(531,1153061709319880894),(533,9445746396616225054880),(535,7637744768020833730696),(545,8560320698775747829966),(548,123709689569425),(551,1040432680938971271),(553,1387176309222187044),(557,1013431976379195590),(558,544964694386122772),(559,9408979025201223631001),(565,14362288213),(572,7707625167042179892444456842395668),(573,13209454080476299665487),(576,1044962122311327879),(594,1049465722140016725),(595,1657393389127729200),(597,14966907031),(618,15237839337041427152983),(621,108205649932928860409086015),(622,680096876221620306),(623,495449291633590320),(624,8264952076524132671509),(625,945851479941218425294440882286),(628,18135842865286575351300104),(629,1585335794821480533),(630,4543789653634055565951068199895108),(644,69826371133481),(650,29017651143494064922656795),(651,1139534965237276850),(652,77380661308244735987122336),(654,1144000075648393301),(659,9187437903399185727636),(660,210015244632161),(664,139103322218702),(665,69827377725500),(671,37480131907821365579317276),(676,1783495277937418316),(681,14093884496543895789647),(684,1153061709319626942),(685,85772108210197),(700,57733181584613656612864136),(710,9335178524913900683425),(722,68010268698602297355378833),(723,119860794851527),(725,9445746397715736297553),(729,1603338098971279396),(733,76473819383094722090934476),(735,1657385140105904173),(737,9334881263145949929620),(740,1441321209106374676),(741,77380587629359780612186300),(744,1657393389731881008),(751,222105442885678),(756,860291444757594268),(757,1148557009912430780),(762,136904768684185),(763,136904768675993),(767,29319956398883712532529156),(775,9150657044280147460294),(806,15089828488003660734473),(808,3023169),(817,9408979014756534509774),(820,1927607717301207090),(845,945824578020912700774846922813),(846,15385147558008749203492),(854,4058770141607484588068),(856,59378997100592),(861,544994935452770372),(864,76169374120719644240347284),(865,1771072098453726330897),(870,9335174024058354057312),(871,990910679572979859),(875,9187550532977523728510),(877,1261030437598470149),(878,1261037035473543173),(880,9445881510103007060174),(883,62870046267194771252543621),(903,1076464776895651990),(904,9372085527155850346583),(905,216055242866692),(906,9482747975546707083364),(907,631420755219230910944265003177),(908,8560320698775009263749),(910,222652312633348),(911,224851335888900),(913,4686022493256701829161),(914,137454121820307),(915,1535796199658586172),(916,8781695141208057651351),(920,3252489),(921,124807321944214),(922,27203708975702417130758148),(923,2400525),(924,9445872513899338105005),(925,26575626284),(926,9298280535363058737300),(927,4686035998007800537108),(928,213858904293420),(929,216057927548972),(930,8412399899736201928725),(931,572025877991931929),(932,1612345298226176079),(933,8560320698774942154901),(936,1121523314164293758),(938,3514649),(939,3547417),(940,2140029502325107515398),(941,3318043),(942,1950091627557322772),(943,3416349),(944,3547421),(945,3383583),(946,3547423),(948,3219749),(949,3252517),(950,1878091761571389541),(951,7464233776523039370340580437884969),(952,3350821),(954,3252519),(955,153933305790469),(956,3350823),(957,16980279383),(959,69292256807205571728195901653097193508),(960,1771072098453726347272),(962,3547433),(963,2324523968508660645906),(965,122060220833945),(966,213861052039244),(967,222105241501740),(968,224854020571180),(969,63477898215837859468165237650764709964),(970,1720444885033271343),(971,222657145061452),(972,1148557008301646014),(974,123625283020393902612987908),(975,563000536660877337),(976,77380587498742194661343389),(977,28412966764657727714304022),(978,3547445),(979,140754200232105),(980,9335169523762027266236),(981,1585335794821480477),(982,98967322140813),(984,14429642884),(985,628943666177883989524696465574),(991,3547457),(992,314474552710833742515486244940),(995,3318085),(997,3252551),(999,3318087),(1000,3318097),(1001,1032519373351505834276999733268),(1002,4787215711312213236697871265726632),(1003,3318109),(1005,1387163114612752404),(1006,1819630179841441833),(1007,8120664112),(1008,136903762026582),(1009,93394205601235258371964972),(1011,175924880678941),(1012,1261054628464893974),(1013,222122824155189),(1014,1711436586065690677),(1015,1720444882952634419),(1016,309517654545131344502293037076),(1017,38388007008281438160666684),(1019,1148545463832322223),(1021,3449175),(1022,1657385142521823249),(1023,3514711),(1025,210015244574807),(1026,9335178527112722489501),(1027,66524614664221),(1029,138548934582325),(1032,33249444991014926211686420),(1034,1144050659022061655),(1035,762589200042650530362150666244),(1037,77380587498748243787415740),(1039,14021128846212858519629),(1040,3449189),(1041,4612149944718371233828),(1042,1148554809278136473),(1044,1711436586065633340),(1046,3449191),(1047,4095641104608263618604),(1049,3285357),(1050,1643868844672458756),(1051,37480722248663321169739820),(1052,1720444884831576111),(1053,68915560935102388437680265),(1054,38085258954455229361668140),(1057,136904701190294),(1058,3481969),(1059,7969822190145161576581),(1062,792371089416885542233760407588),(1063,68726255165481),(1064,11843372695856515293204),(1065,563005482785480745),(1066,1044962122311188649),(1069,972894631259168916),(1070,6936804533563708219540),(1074,1153061709319733421),(1075,13208332681416278089735),(1076,9445872513349314060436),(1077,9408969982265559056532),(1078,544968543817842708),(1080,1771072099553237975048),(1081,7969952807730374058131),(1086,563017030878797865),(1087,1148519071996018838),(1090,1616862093603823717),(1093,4686035991410394767380),(1094,463924093772226582),(1095,11275468849),(1096,4612176960270029504558),(1107,108209191496116882018344967),(1133,1026922432013565992),(1134,1013428127954018461),(1143,999917878962077875),(1146,55617266225352479594938429),(1183,56826586148181901351099326660969087020),(1184,139103053717710),(1185,3449113),(1186,2892057),(1187,104465954152598),(1189,1720444885033271358),(1190,68010047306130619840536724),(1191,9408961002007695204567),(1192,14021056788617746849869),(1193,7748727289405614060789395989651518),(1194,3416421),(1195,436900846270644272),(1196,1540284404713701401),(1197,11363577188362718978073),(1198,9408812373322977894598),(1199,3383639),(1200,3416445),(1201,4612172460519632535612),(1202,4612235516962065334364),(1203,4612235513113774637133),(1204,7564052382712138514580),(1205,37782510923159115407892505),(1206,1071984270166614182),(1208,1153061708313116883),(1209,66498963579883003948712076),(1210,4685896367176086364180),(1211,1720444883556851799),(1212,38386863039906499495591956),(1213,117108525670534),(1214,270242367599198228),(1215,77380587629354832205881492),(1216,1441220604396478512),(1217,12544348973408069525524),(1218,1148538315932745878),(1219,99516071190662),(1220,3383679),(1221,3137917),(1223,202317387915312),(1224,4612235518062315143248),(1225,11363464594523139842073),(1226,1148557009912430812),(1227,1612349146651205702),(1228,972895731307806868),(1229,119307280253012),(1230,119305065365528),(1231,136903761535072),(1232,1121522215793655977),(1233,119305065463832),(1234,69827109249049),(1235,4686036001304657494057),(1237,3121473),(1238,201766424133708),(1239,76170886956420412948971652),(1240,3579091739247999860758),(1241,4686022494356415168604),(1242,4685968444013859700798),(1243,963853893275656326),(1244,119307280056404),(1245,1148557009912398040),(1246,1441253047774920764),(1247,119307280056406),(1248,1044962122512343215),(1249,3416405),(1250,1459226208289464324),(1251,3514721),(1252,436900847075950640),(1253,117110136447109),(1254,1445688469291941924),(1255,3449173),(1256,115465033918161135642271766),(1257,7969822186296535220356),(1258,3137857),(1259,1121523312151003272),(1261,37783433363963737478234150),(1262,2287666510257906286612),(1263,76473782489603825087250604),(1264,1044962118485704857),(1265,911230263721344474257608540208),(1266,125906229338245),(1267,4611924729000525725704),(1268,117108257234996),(1269,1139533859148005463),(1270,3137905),(1271,197369720045648),(1272,140202699579596),(1273,13909308957866978517030),(1274,66526963794000),(1275,226505905651792),(1276,3320765255823988736044),(1277,846777897163399315),(1278,959370087072440467),(1279,9408979025202230313134),(1281,101167016362047),(1282,1148557009174143191),(1283,990910129817165977),(1284,7707850503865366739109016880250917),(1285,1139534415213011077),(1286,8120680508),(1287,1153060607123431581),(1288,21476401200),(1289,1139529467276009619),(1290,21475328041),(1292,105015844151461),(1293,3416373),(1294,1535760461839237140),(1295,990910679572848773),(1297,15385071001762416197637),(1299,8117540287063797440669),(1300,1071984270166769833),(1301,123160269340877),(1302,959366238378950809),(1303,17114325164),(1305,1819524074754777141),(1306,3514709),(1307,1148557009912398008),(1308,139104932864153),(1309,188022595969049),(1310,3449209),(1311,3088705),(1312,2629753),(1313,8120680496),(1314,5756068766866458976280),(1315,202318663221295),(1317,3383655),(1318,9298226492169678004396),(1319,116010826121366),(1320,1035946126090641542),(1321,136901815607429),(1322,1531270607113969684),(1323,4686036001307274756144),(1324,9445872513899069612189),(1325,8043753310768959438996),(1326,217724777529388),(1327,1387176308752285716),(1328,572025879065509936),(1329,85838345315539249942134796),(1330,10268893316),(1331,8523817020),(1332,633901773269419509667948331221),(1333,3121461),(1334,27203708975711765798494254),(1335,562997787881807901),(1337,117107988676660),(1338,1121512867863625752),(1339,454896551270359060),(1340,707149264137011332),(1341,86321931657350),(1342,69827377725469),(1343,1121523315305160857),(1344,21475328017),(1345,65288783381671362859958405),(1347,32988100608036),(1348,3689632565710375133188),(1349,136904768684213),(1350,83023128215684),(1352,3137879),(1353,77077212323189069018480783),(1354,21475876912),(1355,1121523864994226360),(1356,1153061709319880926),(1357,283750967458062340),(1358,59488632141110183389940690316769247236),(1359,9298203974172413624516),(1360,69521425950599287017750662),(1361,139100905971886),(1362,3449129),(1363,126457864577158),(1364,563003285439946777),(1365,4612235510914550038588),(1366,743160466218213477),(1367,76170886956420413016080517),(1369,4612176960270029594628),(1370,114861087508179586625536036),(1371,101167217803412),(1372,12618036868861837647879),(1374,13825794191),(1375,13134545706772720951337),(1376,4686022487209388245054),(1377,3320801285721727492102),(1378,217707194990636),(1379,9408915964910768808070),(1380,99516339626118),(1381,9187163169526385188888),(1382,137454121795771),(1383,1612349146651058246),(1384,4686035998007800537158),(1385,1139511872942481555),(1386,108210888628097960200814670),(1387,1540282755445891091),(1388,69825498357789),(1389,1711436585126076507),(1390,3579091739247999860806),(1391,572025880273846364),(1393,1148554809278374072),(1394,184667377609375752),(1395,1153058409375523029),(1396,563003285574426649),(1397,126035128835757662777286697),(1398,851279296895164548),(1400,12544348967910376710169),(1401,279256165802983444),(1402,101165136601139),(1403,29059686441),(1404,140204578291884),(1405,563017030878871612),(1406,563017030878797872),(1408,7822122132367738052740),(1411,208915598884909),(1412,1711436586065240109),(1413,66524010643485),(1414,106389051208815565882114092),(1415,1139527816062607517),(1416,810733700538114069),(1417,7969822200040766210183),(1418,1711436586065633372),(1419,114860497212360430753120276),(1420,218254266122244),(1422,563009332753801245),(1423,279249566853939220),(1424,1603350193733673028),(1425,572008833749524500),(1426,15301845101),(1427,16711622708),(1428,140754200363060),(1429,1148541614467752086),(1430,15385147574503235821645),(1431,15503515688),(1432,633901773121827541580049457358),(1433,103366442524836),(1434,12544348966810663755796),(1436,125350030385157),(1437,1031425481885720733),(1438,4612077878328240283673),(1439,136901345706132),(1440,8117346605888185802900),(1441,15385147566807593812028),(1442,217709342736460),(1443,103915996954781),(1444,8389361709),(1445,1711436584052219964),(1446,15385147558010427047996),(1447,7969961829224420679827),(1448,126452360814633),(1449,11363577184513824161817),(1450,616563963479828844718918582438),(1451,70126147164368727669645445),(1452,1148554809278398645),(1453,515045322516465967765447049350),(1455,9664471121),(1456,136901815607460),(1457,136901949825174),(1458,9335097462319832473764),(1460,213856219611140),(1461,126033652911562739270451205),(1462,13578406989543475290157),(1463,1040450275608535175),(1464,153937466564628),(1465,1860039978257006617),(1466,1878069769794920477),(1467,1139547610023633080),(1468,1585320401457291293),(1469,2140043013123989626886),(1470,15385147558008749203476),(1471,3394583760612538630164),(1472,4612231000715570683924),(1473,69827377766453),(1474,8449599696438547423365),(1475,4686036005155095838768),(1476,572013784303648838),(1477,1153058408905744568),(1478,17047216301),(1479,1044962122512515238),(1480,1121523316177813670),(1481,117657945956485),(1482,77077544414117043620905126),(1483,3121509),(1484,1135012122142802076),(1485,8523409190731657134287),(1486,118761685827731),(1487,118207634522244),(1488,83572547723273),(1489,38388006850642804537008153),(1490,9372067511108141121686),(1491,109413756452999),(1492,77682892794679635838574742),(1493,139654017376430),(1494,1031448572636569773),(1495,945824577910272770929064509484),(1497,7969961814928219381896),(1498,4686036001307274739750),(1499,65288783476258500376731781),(1500,1860056472005165118),(1501,4686035998008136097852),(1502,31133160660864922755940356),(1503,114852565035843692616187925),(1504,972894630654935133),(1505,1121523316177961144),(1506,101167015649303),(1508,1040435979876712623),(1509,572025880273715260),(1510,66522131382292),(1511,10330352335408188260359),(1512,1603372184301789285),(1513,896317492863058052),(1514,572025880273731646),(1515,9187491980683735875782),(1516,1035944471051493460),(1517,1035945576267300947),(1518,14020088513048997437500),(1519,9408979025202364735701),(1520,619037123143232545580559597714),(1521,633901773084934034738583503005),(1522,968391031027835033),(1523,138001461330070),(1524,633893310309008311802536599705),(1525,140204444491929),(1526,1040432680938946695),(1527,1873557925038669862),(1528,139650796069038),(1529,1711436586065502237),(1530,8449437547608159715461),(1532,1819487788119498793),(1533,101167217893526),(1534,572017632124321840),(1535,140754200223897),(1536,9335183005970720981142),(1537,1612349146651205670),(1538,9187505472788638302376),(1539,9371990951566763475142),(1540,1121514519010779269),(1541,9408852906269715611798),(1542,4685936917165053018153),(1543,101166211055679),(1544,115465624470698665555320926),(1545,1657394489109307440),(1546,1148555358832672879),(1547,209461126332464),(1548,4686036001304657494064),(1549,101167016493119),(1550,1148519072197345430),(1551,66497856797758229383905413),(1552,1612345298226036774),(1553,9335174025155651043412),(1554,122112871430319654238846982),(1555,97318457376933),(1556,1144015472569794708),(1557,1711437685778513980),(1558,9445881522745175900341),(1559,1616862092127354942),(1560,954848893111279751),(1561,136901949825159),(1562,38387453520385336395939878),(1563,9335065929974743187604),(1564,314474553005945612848089907244),(1565,4612122919273994035229),(1566,210015244755031),(1567,8523817008),(1568,1135033560404377661),(1569,16912711741),(1570,69827377684528),(1572,125355601207437),(1573,71335183677961894102442152),(1574,1540298698364862486),(1575,8120680465),(1576,93091014622874453569339398),(1577,99517144924293),(1579,9335174024054931456024),(1580,118207768879236),(1582,633902378470194576331089027282),(1586,9150539922647188176917),(1587,1612464595372122159),(1588,7047444454062500708488),(1589,846777897163571333),(1590,1747442840008957956),(1591,1711436584052031547),(1592,563009333223563293),(1593,1153061709319749852),(1594,116556621946973),(1595,1153061709319626924),(1596,116558702321757),(1597,8597155632980245651604),(1598,1720444882952527919),(1599,1585335794821365837),(1600,27917778985),(1601,37478951172067865758367772),(1602,15384967400829514850324),(1603,1153058408234655928),(1604,31131979875570177766735876),(1605,1153061709319749822),(1606,15385071001762416369684),(1607,7564052382712339865754),(1608,1441220604396478505),(1609,1711436584656011315),(1610,1720444883154198590),(1611,224306882363473),(1612,8117540287063797440645),(1613,1130522268155822230),(1614,1121514519011033236),(1615,193520556802139),(1616,574474002033400409435856822470),(1617,1612358492500041798),(1619,8523817001),(1620,1076479072627450006),(1621,37480722248671019093557292),(1622,4686035998008270356542),(1623,3099395315889445421062),(1624,544961945942654984),(1625,1531277205727518788),(1626,193520556802127),(1627,140754200232089),(1628,8121065517),(1629,21476384895),(1630,210015244730415),(1631,193520556793941),(1632,153937332346899),(1633,8120664081),(1634,130307430523052),(1635,1139547610493493461),(1636,8376949636327378881767621198987340),(1637,1612345296145506342),(1639,193520556802125),(1640,1788082989398564889),(1641,9335083949870810767524),(1642,1585335794821406800),(1643,1711437685778587708),(1644,3579073718800229974060),(1645,1711543788650594349),(1646,15385147562958699274317),(1647,208915598639163),(1648,77380661294731738014687439),(1649,14228693133),(1650,1261054627659587589),(1651,139653010940109),(1652,544994935452770340),(1653,66522131365896),(1654,66522131382280),(1655,1603340847884836932),(1657,8523368657784918950023),(1658,118209849376915),(1659,4464494909193460293657),(1660,210015244501051),(1661,1288081173763186710),(1662,1121523312956350597),(1663,563017030140936221),(1664,1612345298225651719),(1665,990910129817288852),(1666,9371972933319761895556),(1667,1121518367771648213),(1668,175930384293947),(1669,108312969494662),(1670,21475860539),(1671,77078319285482020820205758),(1672,10920927381589449711621),(1673,175930383761456),(1674,14094897809208564785231),(1675,123709890928846),(1676,8117535783463230546077),(1678,21475229743),(1679,1720444884026376251),(1680,544992186337902630),(1681,871594416043331936725246484505),(1683,631424986680919950936589779111),(1684,25568968752),(1685,96724396308848297212452889),(1686,8412688192243149996164),(1688,999917878962176132),(1689,69825498415157),(1690,1387141674538803220),(1691,4612140935871996657717),(1692,886432171481282684980134993958),(1693,11363649242107861958661),(1694,9482774994399584895126),(1695,1824027674583752780),(1696,1121517267924459668),(1697,1711471770639106140),(1698,3579091739247865643028),(1699,131407076245695),(1700,11806479206610792710192),(1701,8523395679932774531204),(1702,1720444885033402462),(1703,9408979025202096021672),(1704,7859141737249454276765),(1705,69826371108912),(1706,69826371133488),(1707,69825901371440),(1708,69825901371433),(1709,139654017458350),(1710,21475221521),(1711,68727597301805),(1712,1022608294704956338390071697430),(1713,4219246330294658315468693994274948),(1714,130307430326404),(1715,139654017433791),(1716,1612345298024800335),(1717,81917106159640),(1718,193520556703823),(1719,633901773896604304574244364498),(1720,911213337948105049311302459400),(1721,7896017197252722999317),(1724,9408961004756541432034),(1725,131407076188294),(1726,218254736023556),(1728,9150611951100678037529),(1729,1153058408234418329),(1730,1607818055877165076),(1731,4686036004056188305456),(1732,1139547610023657656),(1733,1148554809278398648),(1734,26105864236),(1736,8560329707621182726294),(1737,6678405983748827086872),(1738,1031444175731146949),(1739,999917878962176153),(1740,563016480385122333),(1741,38386973864499874327928852),(1742,7969961822626411495577),(1743,39216871107069651019518920144064970920),(1744,436899747228958742),(1746,69521204589670402033369222),(1747,1035946675980648595),(1748,1720444883556876350),(1749,495449291499372592),(1750,65289927187891973176492167),(1752,37782916823603376103587876),(1753,7969822190145161560199),(1754,37782510954696409709248534),(1757,68915560935102388437680260),(1758,9335178527112722612397),(1759,9150539893505767669785),(1760,1148557009174143198),(1761,9187550532977523703905),(1762,193520556761168),(1764,1121526065091354820),(1765,972895731307823254),(1766,1121523316177813639),(1767,202322018680940),(1769,1153058409308528824),(1772,4686022493257306194000),(1773,9445881505702410076332),(1776,6641530511650326749316),(1777,8449437547608159789189),(1778,972895731307823239),(1779,1603340847884836900),(1780,572025880273862718),(1781,1126026915805282482),(1782,990910679573217413),(1784,140754200207513),(1785,1261037034668236822),(1786,8458220419856175396940076362293349),(1789,572025877857550365),(1790,175930249560117),(1791,1387155418031472669),(1794,9335178530960543547549),(1795,1333149062249390116),(1796,77380587534781988810170577),(1797,77380587629359780612186260),(1799,972895731106570390),(1800,1121518367436087446),(1802,175930383654953),(1803,76775054668777454925660310),(1805,972894631594926228),(1806,9408879927867479834831),(1807,9408960992110882447510),(1808,1711436586065633333),(1809,2924865),(1810,1153058409308528856),(1811,1148554809748234456),(1812,999917878962176135),(1813,130307430326444),(1814,1783494178157273166),(1816,972895731106242695),(1817,13909417048110218911785),(1818,9445881521098660233422),(1819,1387137825643929620),(1821,1139528917520195737),(1824,1130525566757953671),(1825,968373436022988947),(1826,990910679572709523),(1827,16913375373),(1828,8120664105),(1835,175930249388061),(1837,175926021685289),(1842,202317522141225),(1843,1711436585126035509),(1844,9187469458837173674137),(1845,21476401212),(1846,193520556802135),(1847,69521425955105635693084806),(1848,999919528296767638),(1849,101166211055763),(1850,70126147096801536703266948),(1851,175926021627933),(1853,68010047175511386971357332),(1858,68727597342768),(1859,68727597342761),(1860,1148557009912266936),(1861,1153058408100200601),(1865,1040432680939102358),(1867,7969880750134456926341),(1868,7969961814927749488775),(1870,1139548160517439581),(1874,103366241099924),(1876,139654017433777),(1878,1153058409375604949),(1879,4686036004055785652309),(1880,71335183677961894102401192),(1881,108209708004949294739423238),(1882,127008962560169),(1883,1121513417351659677),(1884,4686036005155297280085),(1890,1013431976379072665),(1893,16040902799),(1898,68727597416477),(1899,1148541614467629209),(1900,12818784304),(1904,12818784316),(1908,81921736646678),(1910,4685909894469320687636),(1911,1261030437329993745),(1912,950360688592978068),(1914,111234163051921928396480529),(1917,1148554809278390456),(1918,1148554809748234424),(1921,136904768684201),(1923,193520556744781),(1924,21475876924),(1925,1144037465621504206),(1928,140754200363177),(1929,1139534415213011092),(1932,1616862093402497118),(1934,1126026365982359730),(1935,1153060606586691772),(1936,140754200232117),(1938,1540278906014343187),(1940,1148557008368713906),(1941,1324083581899038729),(1951,9482775003198496850098),(1955,1139534415213011140),(1957,76776087826061569021116569),(1958,999917878961823879),(1964,153937466564616),(1965,193520556818509),(1966,136904567357609),(1967,977398225181523992),(1969,707149264137109638),(1972,307037240588872628475169177628),(1973,8781695141205238923414),(1974,130857387729065),(1975,75566055071195379098886291),(1976,4685936921015491215398),(1978,1475820599486753849348),(1979,6247229764068414440926157362839558),(1981,1139547610023649464),(1984,122060287959187),(1985,11363649242107862130708),(1986,8560118009301034123397),(1987,1153060608667254963),(1988,7822122094977765023765),(1989,8744747577974843482260),(1990,99517547618454),(1991,1697926886695206991),(1993,103915929854108),(1998,1148555359906676908),(1999,1540300897388216345),(2001,117661570228361),(2002,3763541157889266212870),(2003,968375086901149849),(2004,7969822190145161552008),(2005,1720444885033345086),(2006,10330559516384411435016),(2008,116561924366485),(2010,121504155836496),(2011,9187491977934352736390),(2013,8191327264456402321558),(2017,224854221955118),(2019,4612091385279905505326),(2022,97318457409577),(2023,1711436585126027349),(2024,8191322751510926114966),(2026,126457663250599),(2029,1711437685778645052),(2030,7859159753297432559769),(2033,4021845121114304888878),(2034,572025879065829446),(2036,126457663250575),(2038,13134536697925339521029),(2041,210015244632123),(2044,202317387923497),(2045,1711436585126060123),(2046,1837662170403053662),(2048,1711436585125765173),(2050,27203708975711765798461486),(2051,1720444885033345118),(2056,1697925787183595597),(2057,222109872152620),(2058,7646782895130091600378376653103148),(2059,8523816977),(2061,207266330877993),(2063,1612356293946564646),(2065,33551012273072582468943916),(2066,8120680489),(2068,65289853400911829846261893),(2069,1657368647431487533),(2070,12545173132139743846429),(2071,21475344401),(2072,6003848288856504240121924827627524),(2078,66526292156436),(2083,15237452008780970213426),(2087,1261055727171215367),(2090,1711436586065633325),(2091,1387164214124453908),(2099,1711436585125773371),(2100,139100368904345),(2102,99516943638678),(2103,6004316229888901275515296751599620),(2104,208915598770235),(2106,202317387915335),(2109,1387137825308483604),(2110,1333091880732368901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753221 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103c2058d9f0239 0x162c0b280ad0116 0x2042ba85970b2a 0x19d416e82510546) (w 0x2f9c19286fd0dee 0xfac01985b5145e 0x14c02783d7003e 0x3c10e80570126)) (q (w 0x246a036c05b0bde 0x15d2048c90f013e 0x1bdc37e83d70e02 0x3c02b821d17ce) (w 0x240204cc05b0bde 0x474647835910da 0x3443ea83b901b2 0x16542c5818102ca))) (q (q (w 0xb3404c870d0b2e 0x2f9c19286fd0dee 0xf5c00f80330b6a 0x15c11e8093009e) (w 0x93402d85ef043a 0x3c1f5806d0c4e 0x66404082768133 0x5ac0b4811d037e)) (q (w 0x56e0078057009e 0x56c1848f290355 0xee4205846d01b2 0xf5c01985b50b9e) (w 0x3c02b823d0126 0x3620adc38f0c4e 0x2f0434e41618356 0x26044ee87b701a2)))) (q (q (q (w 0x24e415d816586d2 0x12320c6c8f111be 0x2bc055840302ae 0x23844478164834f) (w 0x6340d388e5204a 0x17645d681cf0f5a 0x16d40518bd302c2 0x14c02783d70066)) (q (w 0x3c02b823d0126 0x2bc0e540a38c4e 0x1214083852b0806 0x66c16487d482cb) (w 0x59408e81bf0382 0x2eb40b581690f5a 0x28c33a83090bb2 0x189c04c838f02b6))) (q (q (w 0x16d4049805b00da 0x13c00f83eb0066 0x16e007805300ae 0x174c02f84a5120d) (w 0xe3c517862702c2 0xcc2da83231786 0x1b602b83d7043a 0xcc03680a50675)) (q (w 0x25a406584ec80db 0x2bc049c3af0302 0x2b3416681cf15da 0x1b9479f85d51896) (w 0x38943018d791c4e 0x46c23685b50676 0x102c20484010066 0x2bc2d180928133))))) (q (q (q (q (w 0x1bcc37581cf15da 0x16d42fd85d51896 0x101c20484010236 0x17c27640938816) (w 0x73437a89730e1a 0x319457940a38aea 0x36438080a582be 0x32c7c380a48197)) (q (w 0x20413b83590146 0x20606c866f059a 0x1b544b4815f0351 0x173c04080af058a) (w 0x60406c80930bde 0xb741c7839d145e 0xc8c5e182cd0cde 0x101c2058099174e))) (q (q (w 0x1b41d784010812 0xf5c00f83eb043a 0x3c0298057009e 0x14e02d80330236) (w 0x216c2428539022d 0x189c6e4406d8cea 0xc945e98a2f0676 0xcc0298d9500da)) (q (w 0x15c00f83eb043a 0x1fa00fc05b001e 0x102438b40539b2a 0x18142da807f04e2) (w 0x7c029846d1eda 0xfac10e83d700ae 0x102c6e4401f801e 0xb7450c4053881e)))) (q (q (q (w 0x9f41f989f880b7 0x337c1d683a70d7a 0x413c58c406d99b6 0x180c36b407f8db6) (w 0x24e50e84768103 0x172a04cc7051c15 0x10e454940a38e0a 0x32e3828868814b)) (q (w 0x338206cc469169d 0x14f43d0411b8ae6 0x56e2928a68823b 0x32820afc6ff0799) (w 0x12fc5f4416187a6 0x60633c8c2282cb 0x1b0a0c6c5b516a9 0xfc47b4419b8572))) (q (q (w 0x6a603181d8834f 0x2d405682930135 0x1e5c156878e8357 0x22dc07488f2839b) (w 0x391c7c5835483b3 0x1a5426b86b8840b 0x93e04f890a848f 0xa2e61e89d51e11)) (q (w 0x2a82149c2550b89 0x1f214cc00d0272 0x2c5203ec00b001a 0xdd44c9429d8d26) (w 0xab609a800e8547 0x300c1e382031b39 0x182447e88851fca 0x240c04a88f90362)))))) (q (q (q (q (q (w 0x29fc47f86310e0a 0xcdc41289050992 0x1d6204ac8f711ca 0xadc02489891fe6) (w 0xbf47f2886f055e 0x310c47e8cd713b6 0x254086894d0e7a 0x88453f88ff0c62)) (q (w 0x1c1448186930992 0x239419b8825120a 0x5b4013800e812b 0x35ac0e083071b66) (w 0xd641b78c4313f6 0x239419b84c9027e 0x344a086c7051206 0x2c9435b887b0f7e))) (q (q (w 0x6c634983371786 0x23fc15cc3991831 0x234c15d810d0362 0x13243828903012a) (w 0x239419b8825120a 0x25647284c91e42 0x3912086c56d1c51 0x1448640ff81fe)) (q (w 0x390473741b1813e 0x3812162c66d07ca 0x21146b842c986fe 0xb9e09e817e85a7) (w 0x21c217bc3d9180d 0x3e45e9430980c2 0xc8218ac2d70212 0x11a4605433785ae)))) (q (q (q (w 0x36c219dc4bf0262 0xc041818359039e 0x19340a6434d8c26 0x325c63f4353828e) (w 0x3ff42a6854707c6 0xe4c60b906686ab 0x1e34636435786be 0xdf66688a5c86f7)) (q (w 0x34aa1bfccd10e75 0x81c2f2438b8576 0x388c50a43cd8c6a 0x10061b68a1487a3) (w 0x4152201c5070f2d 0x101e1b682b11a52 0x3ad2205c9d51c29 0x3b12109c2130946))) (q (q (w 0x2b32207c3d30ad6 0x1c32208c25115f2 0x16c4124441f8d3e 0x1b603685868493) (w 0x2ef2212c50b06de 0xfcc35a44398eee 0x10e2228c5070afe 0x15444ac812715ae)) (q (w 0x115629785a48873 0x3fa223ec3e90dc1 0x29944a3449b886a 0x95c81144a593ca) (w 0x325467c8f5b0b0a 0x271c784852918fa 0x215c43087bf1312 0x133e1cc8a4310c6))))) (q (q (q (q (w 0x2442268c6a50df1 0xca40bf44e78a0a 0x93e002824e89db 0x732277c3c50915) (w 0x108e4a586df0846 0x3a042c085015d 0x3ec007452199e6 0x149609a8cf28a47)) (q (w 0x28b2294c86b11c9 0x5bc6dd452b85ae 0x14f62b8847c82df 0x2afa23ac50308e9) (w 0x1a4c3f9456f875e 0x15fe2b88e708aeb 0x3f6a2c5c0d30bfd 0x2c447c44385870a))) (q (q (w 0xc489459591ca 0x23022cec91f0b33 0xc8a2cfc8c30006 0x24322d2c04d0096) (w 0x3a2dec9190006 0x30a22e5c6cf143e 0x23022e6c465027a 0x24622ebc5030a16)) (q (w 0x27ac48a41b18362 0x17c628289068bdf 0x1752127c24f122d 0x180c2da8235149a) (w 0x1fb453582f48be7 0x17ce0fd85f28bff 0x1fb2321c69310f9 0x256a322c9811356)))) (q (q (q (w 0x177c3ee464d86b6 0x2e0c45c46a39c2a 0x23da353c8e5098e 0x1c9448346b7877e) (w 0x120447c46c39f02 0x3722362c6030b6a 0x2d5c55783bf081a 0x23dc206c6030b6a)) (q (w 0x1b0c362800f0d8f 0x16d46e186e50dd2 0x15ec71287090c06 0x1b0e01988e51552) (w 0xcc4728aa90d8d 0x239455488f68d8f 0x3547bb46cf8066 0x2dcc3cd46d785de))) (q (q (w 0xda42dc896b0dae 0xf1c19282cd0daf 0xe410e8dcd00ae 0x17cc3928253001e) (w 0x3d7436186c70d9e 0x1b94375803311ca 0x1c2430185b51b86 0x3a361c57b1c4a)) (q (w 0x1b1e2da8725081a 0x17d445486c31205 0x11bc4ce46c38c06 0x374a367c6c30cf2) (w 0x1334198823d0e12 0x1b0c2bd8dcd0d9e 0xc7c3758708847b 0x15ec198812f1ba6))))))) (q (q (q (q (q (q (w 0xb7c30185b51b86 0x1a9407682728d9f 0x133439286a704e7 0xcc11e800f0d9e) (w 0x8f636185b50af6 0x240a13ac2751085 0x8f62da8275047a 0x16d439282730311)) (q (w 0xcc2f9824d0496 0xb3436b890284e7 0x2eac04e83e705f6 0x37341ea86c5078e) (w 0x94c139800f0072 0x4fc26685f30496 0xcc4728275047a 0x180c2da8dc30af6))) (q (q (w 0x18b4758409d8d86 0x1bbc01584b4847b 0x26bc1f2864b04e2 0xb7c2348d910cee) (w 0x12e424087b1001e 0x180c2da8dc3013a 0x1a1c37c409d8d86 0x19d424e8499063e)) (q (w 0x1fdc2088af9145e 0x244a138c6030b6a 0x240c5548afd0d26 0xa8405788a9111e) (w 0x12e4138864b1d52 0x14c3618dc30982 0x180c2bd83e50886 0x372431386110b6a)))) (q (q (q (w 0xef411a81f1004e 0x9ce01988e5013a 0x2bf41d686611399 0x1844447890306d2) (w 0x239411a81f1039e 0x2741de8dc90066 0xa8455e80ae8543 0xf642fe8219184e)) (q (w 0x8d40f8802704e6 0xf9402983bd0886 0x242bd86030b6a 0x2aa435b4273813a) (w 0x9cc54f88a91206 0x239404e86030b6a 0x115c47c42a18066 0x399c43a89cf08e6))) (q (q (w 0x130448188f70a06 0x342c2ea86110542 0x9cc54f8aaf075e 0x180c2da803311ca) (w 0x274004800b0d86 0x9ce3fb8410813b 0x1eca150c509123d 0x3d7475a82750426)) (q (w 0x180c2da832f042e 0x234c28489048427 0x180c2da8dc30c5e 0x9ac2f542fb8426) (w 0x26ec1388b650c4a 0x180c2da88f905f6 0x9ae019809d00be 0xa8217dc3131951))))) (q (q (q (q (w 0x28dc10981f7013e 0xcc42fa84c111ee 0x16d46e1862f04d6 0x3a0fbc09d0c06) (w 0x1afc364872516ae 0x584325824b1d62 0x12e4573848108c2 0x16d430180330426)) (q (w 0x9ae02f88f882c3 0x582150c033013a 0x7dc04682a117be 0x27430185b51b86) (w 0xb7c2348dea813b 0x180c2da84811a16 0x7de5d08b2e82c3 0x7ec1f2800905ed))) (q (q (w 0x372411a8a9f04de 0x23ea150c6030b6a 0x1a4c2ff42f7897a 0x24141eac36901d2) (w 0x110e472890311ee 0x240c22186431171 0x73c13781fb1812 0x23946e48611046a)) (q (w 0x110e01986030bee 0x229446a83d511c5 0x23942fb89030886 0x7ec60481cf0c22) (w 0x8d40198dc904de 0x12f405c43d58c06 0xfac47d80b98e0a 0x110e1e98dc90c46)))) (q (q (q (w 0x11ce33a84a90649 0x1fdc2088a2f0ea2 0x16d422183d50db2 0x372411a826f0c06) (w 0x1ba418984b287ab 0x17f41388e251786 0x9c62da86030bf2 0x242444c80e90335)) (q (w 0x66e25e88d9115e 0x2bc0cd82fb1785 0x9c46038d5b0876 0x17f42fc8219184e) (w 0x7ec604802707aa 0x8d40e787ad04de 0xcc47285b51b92 0x8f2013c6030bee))) (q (q (w 0x3cfc28b8bab0496 0x2e441e984a907d6 0x38945e1830d0626 0x1ca401986030b6a) (w 0x1ec41de82f71786 0x66e01386030b6a 0x9c628b81c70e11 0x15da17dc3bd07d5)) (q (w 0x3ac412686a90e0a 0x352c23484090cee 0x365417d800f0786 0x38945e1830b04e2) (w 0x66c01380330902 0x17e41e98d790bf6 0x9c617b85b50c06 0x92c64d86e51755)))))) (q (q (q (q (q (w 0x16d42ea8eb102c2 0x58671280330c06 0x39c449485451aa5 0x236415d83eb0afe) (w 0x301c1258baa861b 0xc343828e27047a 0x389465481610812 0x66c138862f05ee)) (q (w 0xcc30185b5004e 0x2c4d74027813a 0x586363867708da 0x6246e6830b07d2) (w 0x9345d5818d0c96 0x16d4382823d0496 0x389401986031786 0x245402f8708831b))) (q (q (w 0x636204818c8337 0x9c6472859513cd 0x37341f286c7135d 0x9345d5864b0312) (w 0x175475880350496 0x16d40cd8705031a 0xcc30185f51c4a 0x63633087ec806b)) (q (w 0x21e42ea82ef0c22 0x1fd451a81cf0f4a 0x3a422b84770126 0x1c0c47d409386d2) (w 0xa8201ace25006a 0x10341f3846d04e6 0x2c30185b5153e 0xcc6e4826f03f6)))) (q (q (q (w 0x1c1448a419b846a 0xda4145423580be 0x934354816084e7 0xf641f283e9047a) (w 0x17e46bc821d0616 0x8d40cd80350bf6 0x16d42fa8e251786 0x239201ac0330c06)) (q (w 0x206040803304e6 0x3eda0b0c2bb1889 0x25cc28e419b8866 0x374c2d0859b11ee) (w 0x6242368deb0616 0x26bc7d8824d0016 0x8641f283e9047a 0x180c2da85fd180e))) (q (q (w 0x130c01982a119c6 0x3ac4204823c846b 0xa8411a8bab0496 0x8d601986030b6a) (w 0x92c758861115f9 0x239430185b51756 0x24a434988d90576 0x11fc33b42a19206)) (q (w 0x93404981891212 0xf9454f823d075e 0x17f460382190616 0x22bc38480430542) (w 0x16e42ed8081046a 0x240c01a86030b6a 0x7a021c03311ca 0x3400489af07ce))))) (q (q (q (q (w 0x16d46bc80ed0336 0x134200fc4c30c06 0x24c47b40818ad2 0x2b2c543409391ca) (w 0xebc0e78093114a 0x2be431385d30baa 0x24e38184c30df2 0x62647b8a6f1145)) (q (w 0x73c0c481f704e1 0x2b40d184090baa 0x2c03e80c71cea 0x19dc04d80cd08da) (w 0x163c2c486ef0b26 0x2041f580530126 0x3734101830b061e 0x3bf4381801f0bfa))) (q (q (w 0x35e43fb88fb0986 0x180c2da804301da 0x2744818027006a 0x9c47c803311ca) (w 0x2740138035133e 0x23dc04f8914803f 0x7c13584c9011a 0xcc3018027006a)) (q (w 0x1a4c15e401f813a 0x7e109801e804f 0x19cc42a84a304e9 0x2ea4375831d006b) (w 0x3c447818217065e 0xd419140438c0e 0x3c0c10b832f063a 0x3a458f40358c0e)))) (q (q (q (w 0x35544894053823e 0xa9447d88a900a6 0x1ec467e8f8511ca 0x85c2fb84b917ae) (w 0x10dc317838f1e06 0x19cc74986711ace 0xd414f8bab10aa 0x14e19786070086)) (q (w 0x277a03ec26b0e11 0x170c17f848304ca 0x1f6266870900fa 0x24c4040c4570e8d) (w 0x2044824093922e 0x3cc456409b91f2 0x240c26188f70136 0x14c148807d0e0a))) (q (q (w 0x2eac42a866b0ce6 0x10c14f8d6707ca 0x3c441978f03006a 0x1472029c607003e) (w 0x12c053800f0192 0xb1c5c6820113ae 0x168401a82911726 0x3c4438289031e06)) (q (w 0xcbc3398e930c0e 0x181c78184c311ee 0x184c349864480fb 0xd41c7807d123e) (w 0x3c443828903054a 0x22c203ec8e50c0e 0x130c03e890b0126 0x3c0c78887051206)))))))) (q (q (q (q (q (q (q (w 0xd2442e407d8c0e 0x3045c682510402 0x8ec120804b001e 0x3a4c10b80531f0a) (w 0xa7c5d588550ce6 0x181c00f8043006a 0xb43734053865e 0x4cc120800f058e)) (q (w 0x27840dd815302aa 0x21543398e9300a6 0x359c5d58d5b0876 0x85c1978043053e) (w 0x10e01a86071e06 0x90401680ad058d 0x6ec0a9815517a6 0x2c7a016c21713c2))) (q (q (w 0x1c2402f88ad1ae6 0xa9401a838f00fa 0x29c06486071e22 0x3a9410089d70152) (w 0x4f41638b8d0182 0xd4148811f1726 0xf642148435005a 0x3c0c01a80570946)) (q (w 0x2412029c607065e 0x1f647b88f907c2 0x2b4c0cf890309de 0x8e19780230162) (w 0x16840e48ad30e11 0x2e3410083010046 0x8ec0c9800f0182 0xcbc01680531f0a)))) (q (q (q (w 0x19c401a8f11042e 0x10d421483e5023e 0x181c78184a307b2 0xb0c03d402380ae) (w 0xcbc30389d70476 0x1a743a7402d842e 0x22bc48183690296 0x14e1e088f8806b)) (q (w 0x17402981cf0069 0x13cc01682650482 0xf140dd84cd0916 0x3c0c10b832f001e) (w 0xf641f283c70c0e 0x2e4c0f489e0805b 0x8bc01688e4806b 0x3bf401a800f0182))) (q (q (w 0x47c0118f9d146e 0x15c251866b0ce2 0x17ec7b5896d0956 0x85c78180431452) (w 0x8e303801f065e 0x2592016c44b0b59 0x3d8a01ac6950a8e 0x10e0b6816b026a)) (q (w 0x14e23085231a59 0x14c74b810b1939 0x1184263801f19e6 0x1ee01188d280a7) (w 0x2544544093909e 0x42407c821a8137 0xdb43c8409d85ae 0x23f4049809a814f))))) (q (q (q (q (w 0x6341774093803e 0x23f442788d28137 0x31a2054c023003e 0x1ee45528e070386) (w 0x2d1c5e4838f1cb6 0x20ec0e78c4906b2 0xcac16b8b3f0602 0x34415d8b1e815b)) (q (w 0x47c5648c33071e 0x234c0568ac917da 0x2a4472832b05ae 0x24c09f8023003e) (w 0x2e345cc8c048153 0x30242e640ad9866 0x3c08a8b3f18f6 0xb2c3478b59015a))) (q (q (w 0xcac09f86ab0986 0x23dc58e88be8163 0x8c00f80b1164a 0x8c46980a90126) (w 0x2a642788fc8127 0x8c00f88d311ca 0x11242d640938126 0x2e43be8e070386)) (q (w 0x22fc47c87d3097a 0x75c382857b0566 0x31e07488f68163 0x28e402f88e50162) (w 0x7c45488d311fa 0x24c4818a390046 0x230404f88c280bf 0xcac7bd8be30163)))) (q (q (q (w 0x1c14011801f00be 0x2e9202fc0931206 0x294c18081190182 0x28e419582d70306) (w 0x2e4c5808dba8193 0x3dec0648aa317f6 0x28e419582d71a9e 0x29dc47e40c98306)) (q (w 0x23940c1859511a6 0x23dc19f8a76819b 0x60c06688a51162 0x324472836711ca) (w 0x28e4011801f00be 0x5ea02fc0931206 0x3c846638a39129e 0x3ac47c87050986))) (q (q (w 0x7c049890300be 0x286c3bf405f8046 0x13cc575409383ae 0xe745e440938126) (w 0x3363d885208193 0x332029c13700a5 0x3b629d8a131bda 0x240a049c3690125)) (q (w 0x2394135810b8152 0x234c00f832b0662 0x1c7c1aa41198046 0x54e1a98354826b) (w 0x21320aac6111021 0xaec0eb87b70efa 0x63629d8d408313 0x28ca0c9c3311151)))))) (q (q (q (q (q (w 0x18438e8b190a92 0x23dc48281a915ca 0xb4453b81d70576 0x184430a85eb0337) (w 0x286c64683591f06 0x23942ed818914ee 0x7c47e81930656 0x2394063802311a6)) (q (w 0x17aa063c1930656 0x29dc64683590c22 0x2b64498419f8312 0x22fc472836714ee) (w 0x22fa0d1c32b003e 0xcac47281a301c2 0x12e407641a38326 0xaa445d40ed88c2))) (q (q (w 0xcac47280230346 0x68e08c80c701da 0x1bfc70e894118b9 0x31c25c84610346) (w 0x234a063c119003e 0xcac47280c70216 0x33d2063c01f0046 0x293a06cc0d90056)) (q (w 0x466066800f043a 0x2064409878505a5 0xdc5af805d0b06 0x15040ce81bf0206) (w 0x7f431586d509e6 0x2e943848ce70692 0xc7c376839f171a 0x19d423385451b06)))) (q (q (q (w 0x12c464d84b30bda 0x3a5c10c802b0bee 0xae06c8119108e 0x1b541ac8d331209) (w 0x15dc5c684e50c56 0x360c376870919ce 0x3eec472866f07a6 0xcdc1908d9d0646)) (q (w 0x17c01180530056 0x22a403d801f018e 0xac26088a88057 0xac09b88a88057) (w 0xde00988e48057 0x286c30a819b16a5 0x3a40c4819f191a 0x4c472810b03ae))) (q (q (w 0x366247801280a7 0x3b408cc3171209 0x23dc08584b91d12 0x31c01580d911ca) (w 0x23f206cc07b003e 0x176c06c846f00a6 0x1ec00f802b091e 0x27c07588f68057)) (q (w 0x1ee47c810b00a7 0x36cc0978073001d 0x131c0df852702da 0xac03d4073820e) (w 0x8c469801f0046 0x404056800e80f7 0x2b616b8dbb0226 0x2c004811505cd))))) (q (q (q (q (w 0x2b60758f4b015a 0x37c47a586cb0b95 0x3d7c227852b1fba 0xb5c33c8013115a) (w 0x1f2009c8d3015a 0x240c084817f023e 0xb5c227805302de 0x1c22029c01311f2)) (q (w 0x14c2668f210ef6 0x4e472801311f2 0x140c22b84dd02fd 0x270c4078e6c80a7) (w 0x14a03ec5031306 0x14e481807d01a2 0x184c45f850b18e1 0x32447b8d5111fa))) (q (q (w 0x234c6a7805305ae 0x4c47c8d4f1206 0x31c015807b11ca 0x4e02f8023003e) (w 0x184c4aa89611569 0x4c02f88fa803f 0xd9c0708a768027 0xae0df88c48047)) (q (w 0x240a029c26b1205 0xaec2e8405f9552 0x1f64a889f880f7 0x2b604f89831205) (w 0x296a05ec5470179 0x1212063c51f1736 0x255a06cc4610972 0x18644b140eb857e)))) (q (q (q (w 0x284c088800e81db 0xd9413f410b831a 0x14b470485ac82df 0x6361568d4a8313) (w 0x132406581570311 0x6340988d4a82af 0x66e2318376831b 0x184c5a18a09003d)) (q (w 0x1bfc639419d92c2 0x68e1b78ba2833f 0x326408a8a1f1de1 0x7261b788c28377) (w 0x2a62016c1c30059 0x23da0fbc6410ae6 0xd6c57941fd8fc2 0x84e4b08cd68403))) (q (q (w 0x23e2016c02d0a31 0x2e2c00dc8f70036 0x85e381832f1df6 0xcbc16a85911eb9) (w 0x86e19a88e48433 0x401c10ec98b19ad 0x8f60248b7a846b 0x864440821311f9)) (q (w 0x4c47f8905200e 0x84e4818545042e 0x220447e8b250ed9 0x2414803821916c2) (w 0x151410b801311fe 0x84c1b488e506b2 0x130c00d42139206 0x2efc177401b897a))))))) (q (q (q (q (q (q (w 0x86650d89611686 0xd0c4179075132d 0x1af48388fcf0a1a 0xfc441742658c26) (w 0x5f2135c6550cb6 0xcbc0becb771ef6 0x20447b42138426 0x23dc04f8903120a)) (q (w 0x9548094081842e 0x3eac6f386550f9e 0x2624410884515aa 0x21bc43a88771ad2) (w 0x22142d8829d1322 0x9c634986130c62 0x107456a87cb1c59 0x18c4138850d0f82))) (q (q (w 0x1c1448188851fca 0x4c47f85b10af6 0x85c48287a704eb 0x20647b80810036) (w 0x9d647c82751b05 0x9fe34985631bb1 0x9fa14fc1c10a39 0x9d414f80f30b56)) (q (w 0xce40be8903164a 0x84c2dc80811152 0x85c482801311fe 0x23f2040c8f70036) (w 0x20600d80811eba 0x12c44082a51be9 0xe3c1908fab14ae 0x2c940078c33042a)))) (q (q (q (w 0x3d744e582d711fa 0x241400988ff10e6 0x2ddc481801b042e 0xaf2079c081065e) (w 0x3cc4728f5d164a 0x2ddc48186930036 0x85c4828081065e 0x2062d88d368037)) (q (w 0x862079c52f01fd 0x3fe30989611926 0xe6478489d51f55 0x84e382868882fb) (w 0x264443784411991 0x16c43188613162a 0x27bc3c942178d26 0x154c10b85070afa))) (q (q (w 0x184c34985b1200e 0x77435642178c62 0x11f210cc2b70c2e 0xa7213ac0130ad2) (w 0x36210bc2171316 0x26ca13fc9411b2a 0x10cc54c429f8cbe 0x2392150c57312ba)) (q (w 0x155c26742a998d6 0xaf646e88e4855b 0x2392089c11311c9 0x9f449f42d3869a) (w 0x37f41d68667059e 0x1ef417785c909ee 0x1d5450d8b7d12be 0xb561b4874f0e9a))))) (q (q (q (q (w 0x2392082c10511c9 0x141c5be42e796c6 0x3b216ac74f05aa 0x15c417040ed8882) (w 0xb5c47242e187d2 0xb6e16d88e485af 0x2aaa17bc3311625 0x1722185c69509ee)) (q (w 0x954229430d81c2 0xd9465c83ad0fda 0x1fd443d8b1684ab 0xe9c0d68146861f) (w 0x1d840c787570f7e 0xe0447241ad86de 0x79e0f388e48627 0x239217fc2ff11c9))) (q (q (w 0x7cc47243038606 0xcae4a388e483e7 0x2392180c30111c9 0xc1c4724305860a) (w 0x43e08788e4860f 0x239207ec0fd11c9 0x40447240f981f2 0x42608488e48203)) (q (w 0x239217cc2f911c9 0x7b44724115822a 0xc9e19388e483db 0x2392194c32911c9) (w 0x7d447241ef83de 0x7e60fc88e483eb 0x23920fdc2e303f5 0x2ccc47243358706)))) (q (q (q (w 0xd365b088e48693 0x23921a9cb4711c9 0x2f944724377967e 0x8be11788e48703) (w 0x23921c1c6c111c9 0x30a447243bd9546 0xf0e61688e48783 0x23921eacc1d11c9)) (q (w 0x2edc47243d997f6 0xf9e5fa88e487c3 0x23921f8cc5311c9 0xb2c472440d9a32) (w 0x10d66a888e48597 0x239221dca5911c9 0x236c47244439866 0x112e59d88e48893))) (q (q (w 0x2392229ce4311c9 0x378c47244639932 0x11f655b88e488db 0x239223fca0711c9) (w 0x283c47244839d6e 0x12767c688e48933 0x3e4a251c9e511c9 0x300447244a985c6)) (q (w 0x132683488e48957 0x1382267d06d11c9 0xb8c19f44d185c6 0x13766c988e4867f) (w 0x239205dc0bb11c9 0x27ec472406780ce 0x13be58788e489c3 0x17a206dc0db11c9)))))) (q (q (q (q (q (w 0xb8c388450985c6 0x146647a88e48a2f 0x23920afc15f11c9 0xb8c6f0451d9e42) (w 0xb6616c88e48a3f 0x2392290cfdd11c9 0xb8c0bd452793fa 0x76617181d882f7)) (q (w 0x23920bfc17f11c9 0xb8c08b45499592 0xe361c688e4822f 0x812019c03311c9) (w 0xcdc472420585c6 0x154e77888e4866f 0x239218ac31511c9 0x14ac47244a5894a))) (q (q (w 0x27604e88e48a57 0x23922b4ca8b11c9 0x13b44724577930e 0x14e171805289db) (w 0x23920ddc1bb11c9 0x295469d42e3944e 0x199c5a9457d8766 0x6600c801708ee)) (q (w 0x11de48780131219 0x21640788b6b05e9 0x40122c1c8630f4a 0x19547fd833d1072) (w 0x21644b083851f1e 0x35346f4885f108a 0x19f480888571312 0x8dc10f45898d26)))) (q (q (q (w 0x163e0b5832100aa 0x107e37e841f0df5 0xc1a2c8c8511429 0x207c4fc4593839e) (w 0x1ec7fc82890832 0x33744fc44198c26 0x184c4b08fcf0686 0xbbc53582648b2b)) (q (w 0x20ac41181dd0cc2 0x9961b480ff1082 0x1dd40a18f2b10cd 0x256c6288ac501ea) (w 0x9943f6887b0f4a 0x3a430983ad055e 0x1edc41181dd0b62 0xda407f882b0e9e))) (q (q (w 0x996262894c8287 0x30dc0608e29001d 0x2cac2b684611416 0xd7c053459b896e) (w 0xdcc0ee8822814f 0x3b628380ec86e7 0x11e66778b9708f1 0x33fa2d0c3290655)) (q (w 0x258404d45ab8cbe 0xda4533409b9436 0xa4e12c82928b5b 0x36522e1c09f1205) (w 0x12dc7a38e0f038e 0xcc01b41c788c2 0x12cc0a883028b97 0x167c465415191de))))) (q (q (q (q (w 0x173606885908b3f 0x19fa10ec21d1f55 0x142c5be45d3855a 0x15c02c45e986ea) (w 0x1146228869a80b3 0x17ae4af898913a1 0x196a2c8c3690b21 0x28ec21c45ed9956)) (q (w 0x292c56784908873 0x153431983c912be 0x271c3bb81348923 0x4d63ff8ab90eaa) (w 0x17ae2a786310bd5 0xffe34f86ed07fd 0xc120afcb2702bd 0xa8413f45f383ea))) (q (q (w 0x1f8c43d8b088543 0x1d622fcc6930f4a 0xd6c69a40498092 0x180e6be8ac48bff) (w 0x169a303c4bf1b2d 0x19b425685a3058a 0x19743e68ad4858b 0x169e68f86df0e86)) (q (w 0x9ee41c827b203d 0x185623481390969 0x16ea2bec0f10af9 0x14b440d86d31e3e) (w 0x287c53284ec8b77 0x1b4a276c52b13d2 0x12a634f828d0952 0x1b4a30bcf191945)))) (q (q (q (w 0x1a8a313c6d1198a 0xc72316c6dd0e3a 0x262c61e45798af2 0x26240dc464399ae) (w 0x3fa322c6311496 0x19c46940ff86d2 0x192e34a8bdc80cf 0x12ba333ced51145)) (q (w 0x3bec2b6831112e2 0x351a257c703097a 0x3bec25783111952 0x2332257c013097a) (w 0x247a273c5d709ce 0x17f2335c913013e 0x225a2fec5fb158e 0x1502337c895013e))) (q (q (w 0x35122a0c3e507d2 0x26dc173429f853e 0x1efc03642e78886 0x271c42c896110c6) (w 0x90c469406d90c2 0x7be0f788d28487 0x1a1e07c82db0605 0x385a34dcbcb1209)) (q (w 0x127234ec66d0d42 0x268446946a1826e 0x1c603888d28d47 0x369a227c2d7089d) (w 0x1a9e26080130262 0x6e00d885311a5 0x1af2132c10704c9 0x234a354c3750a16))))))))) (q (q (q (q (q (q (q (q (w 0xca41ea423f847e 0x83c65846ad826e 0xc3413e8816841f 0xf43df87a5074e) (w 0x33ac5e687df10c6 0xc3607083670cfe 0x1b4436984e50749 0x247434f8c8b0ab2)) (q (w 0x2e020e4c3590392 0x4c48c43a581c6 0xef4108857889cb 0xb5c1f882a9004a) (w 0x2b8a1f8c1ed064e 0x115c4454559964e 0xfc43d880ba8af3 0x2ee24785cb11a6))) (q (q (w 0x38a40078a0b11f5 0x18bc2df43f188c2 0x15142a586fd13f2 0x11044e388450b02) (w 0x27d4430885f087e 0x325c6b645bf8d06 0x1ade1b28fc313f2 0xe444e38cbf13f1)) (q (w 0x2834430843f0882 0xadc157868313ea 0x1b06123830a8d7f 0x122e06889410915) (w 0x170a13ac70304e9 0xca422746c395e2 0x1b1656885c2889f 0x1b32363c0131b4d)))) (q (q (q (w 0x4c4ff46c98026 0x1b3e39f85c28d9b 0x38d2368cba30b85 0x13ac2e146d78026) (w 0x1b9659685c28dc3 0x170a16cc2d90931 0x2ba42e14345868a 0xa6623482988933)) (q (w 0x129218ac3290629 0xcc403944a58652 0x276194809c80e7 0x170a085c4b90215) (w 0x4c68741a38346 0x56600981588dcf 0x183a28cc3690a31 0x70c016460f8026))) (q (q (w 0x9ee140827a805b 0x26a140c013083d 0x153c0c2409b86d2 0xd627b8034830b) (w 0x2dda075c44501d5 0x39c00c415782ae 0x107e2d888a68033 0x234a19cc33911a5)) (q (w 0x7a446942c38586 0x79e0f388d283d3 0x234a304c60911a5 0xcbc46946058c0a) (w 0xb0616088d2865f 0x234a119c23311a5 0x1dc469407980f2 0x1d603a88d280ef))))) (q (q (q (q (w 0x234a037c06f11a5 0xcb446941ed83da 0xc9e19388d2865b 0x234a11bc23711a5) (w 0x7ac46942118422 0x7c60f888d283d7 0x234a10ac21511a5 0x8ec469421b8436)) (q (w 0x8e611c88d28477 0x87a120c24111a5 0x8840ff421f8442 0x7ee11081fa83ff) (w 0xb52110c2210c19 0x13dc64f42d586d2 0x1bae19c868e8c1b 0x24c42c46ef8982))) (q (q (w 0xca429040938cfa 0x91c036452185ae 0x161c20b885912c2 0x61a123c861138e) (w 0x3eb20c3c32d00ee 0x3e9a378cd01007e 0xb4400e46f3865a 0x2d237ac7690e26)) (q (w 0x21e04382c300ea 0x33ac43180170eb9 0x3841b3867f061a 0xc3610a800e816b) (w 0xeda37bc5031ccd 0x3a1dbc6190c26 0x1dc03882371ce6 0x33ec20d4237865a)))) (q (q (q (w 0x6f465f8b1f0b0a 0x1c1e1ca8cd88837 0x1d343b185850836 0x51c3ab8819197e) (w 0x1c2e10a831c8837 0x98e7d4826302d5 0x1c4613185a5001d 0x22aa389c1271151)) (q (w 0x254a38bc8b7000a 0xc8c190838f0ce6 0x257c5978d61023e 0x1c4007471b9312) (w 0x1447b426384c6 0x85409d83228e3f 0x372c70783408e43 0x1e40b5434188c2))) (q (q (w 0x59c74c8a788e53 0x1cae423813702d6 0xbc606a82d105e1 0x11e02080470291) (w 0x1bca067c177019d 0x1bb43464177965e 0xcc42588fd50646 0x12c600981371b2e)) (q (w 0x3d3410f468d9c1e 0xc7c304839d0dda 0xcc465b85f70642 0x1bba39ec013026e) (w 0xcbc34746ef8c12 0x14e41dc848c8d1f 0x1d4609b83408e7f 0x19d423282f7001d)))))) (q (q (q (q (q (w 0xa8623082a085ef 0x14aa375c6090dd5 0x1dc814475d83da 0x1da66d28dca8ec7) (w 0x18142da81f10e31 0x386c08b83da83e3 0x74c13543e587ca 0x7c63890670d2a)) (q (w 0x258415d86131052 0x28543dd88450f6e 0x213c0a141d386de 0x9ae1df89988287) (w 0x138c2a282031a71 0x18c452589891822 0x1a5671b88c489c7 0x1a521c0c3bf0701))) (q (q (w 0x3f521dfc0d114f6 0x7b418346958862 0xbdc63d47198212 0xbde2b489e90a56) (w 0x1db65e98de5001d 0x1dee08a8c0906ed 0xf1c2a28c2f1945 0x1da23becdcb1c22)) (q (w 0x13c6e5476988c2 0x2cbc0c3477f8096 0x1e3619483c08f13 0x33d418f8297043d) (w 0xbda3c9c2df0272 0x16c120479b8946 0x94202dc3230642 0x28bc16e83230422)))) (q (q (q (w 0x88404647a190fe 0x18c42fc408d8026 0x292c26d8bb88bf3 0x7bc23e44db8c62) (w 0x1e9e1b08d3488fb 0x107624a841d0925 0x1e945258ccb05d9 0xbb6340886310ae)) (q (w 0x1eb65978605171d 0xca416b85191429 0x3c51784428f67 0x8fa3e0c1ed03ce) (w 0xa4411d47c580b6 0xda459e47cd863a 0x18c0ea84e88fa7 0x187c0ee85c489d3))) (q (q (w 0x134c098898483bb 0x1a945f082e107b6 0x4c61f484670ae2 0x3c5ce86951f01) (w 0x1c403b815d030e 0x7dc2988c7282bb 0x43473741878ada 0x2bd450641f78ada)) (q (w 0x1b541ac83db85de 0x218c3d289f509e6 0x119e5af83e98cf6 0x126c23485731a4d) (w 0x2cc0078abd1d96 0x21e10a82c3010e 0x8e4043843d07d1 0x1e8434f84670586))))) (q (q (q (q (w 0x1c8453d88c4810f 0x313c15f838f1616 0x39da059c32d1132 0xefc46282cd1406) (w 0xb0c11c821514f6 0x1efc3d280870166 0x7ac068867b10c6 0x1e8411b81630c4a)) (q (w 0x1c34305832d026e 0x12741de40878cf2 0x182c043813700ce 0x3482043c6790e1a) (w 0x1bb410184b5078e 0x19c42d787330de6 0x2ce09b832d0ce6 0xfa631281eb0ba9))) (q (q (w 0x126e16f84691e51 0x134e0388077001d 0x9a6134826f0485 0x134c0b180d108ce) (w 0x4dc3d0869f0936 0x2af4055426f865a 0x90c120826d085e 0x23ea055c0790586)) (q (w 0x4dc3d080ab04de 0x1c340598087065a 0x3a72043c8ff0cf2 0x2d7c0e589f5070e) (w 0x2a9c057426d8c4a 0xc7c2b980a50632 0x2834098838f05f6 0x8541ac86cb001e)))) (q (q (q (w 0xb0c0df823904ee 0x574126869f04da 0x7ac33c870d0c4a 0x338c19681370f42) (w 0x313c1198c0e814b 0x6fc1c3889904ee 0x29448480ef118a 0x126c2ec83af19c6)) (q (w 0x1c34305862503d6 0xcb409b87a10cf2 0x29633d88590166 0x16e02d81e90619) (w 0xb0c36a8b5f1f69 0x126c02d824304ce 0x4dc3d082690d3e 0x19e438680b3065a))) (q (q (w 0x23fc0ae80a511f6 0x8dc0b5405b810e 0x2a2473b4087865a 0x40c058845d0b92) (w 0x3c0b6801101a2 0x21c099812f09a6 0xcb433c860b0b72 0x1a0c43187a50f7e)) (q (w 0x37142f880b0814b 0x134c5af80f713ea 0x1e840b581670156 0x1a0c43089c7065a) (w 0x2c41528b0a8157 0x5b401881030486 0x4cc09784d3001e 0xc6052832d0156))))))) (q (q (q (q (q (q (w 0x23da052cef50cdd 0x2940df80b1205a 0x270c43187a50d3e 0x211443089c710b2) (w 0xc42f7868310be 0x16c018c5ef0996 0xd2202dc6790e1a 0xf541de80a583ce)) (q (w 0x2ae0d98137093a 0x2c609780f902fd 0xb5c0d983e104c5 0x133c084830c8167) (w 0x3be0d980b102fe 0x3c081c1ed0605 0x2cc0778133029e 0xb5c05584cb0162))) (q (q (w 0x19e4386805b0366 0x854037823880b7 0x2a6c38e87ea8157 0x1d5c3f488a88167) (w 0x1a2097c68310c6 0xf437a872f1dea 0x22a40748ceb0032 0x218c3d2869f025e)) (q (w 0x21844e388591386 0x16e4341885f108a 0x646338602825f 0x33ac2e488ff11fa) (w 0x22a407487e90c9a 0x1d5c3df88f7025e 0x21644e188630f4a 0x4be34188571496)))) (q (q (q (w 0x172409280190165 0x13446608bcd19d6 0x1efc0978909115e 0x270c43187a50eae) (w 0x19e4386868310b2 0x4ec19b405b80b6 0x292059c327042a 0xc02098c327066a)) (q (w 0xef410a82a9151a 0x1e84517831d0422 0x16c19382d70262 0x1ada02dc6790e1a) (w 0xd6c78382af197e 0xa341c78a0d0756 0x21844e387bf0496 0x10ba0d9c68310c6))) (q (q (w 0xfac03c81bf0112 0x2304817811d112a 0xeac0d98367054a 0x1a0c43187bf141a) (w 0x92c126828d071e 0x14f419681370f42 0x19e401888fb00b6 0x140c35f83ac8063)) (q (w 0x218c3df890306d2 0xc4044c8f70d06 0x11ac47b403191f6 0x4c40338626823b) (w 0x3ba0d9c69f0786 0x47401880ef826e 0x23ec09780888063 0xc9c0d940318062))))) (q (q (q (q (w 0x376c1ac80a48113 0x140c2c08545048e 0x271c19382d71206 0xe8c1f140a590c2) (w 0x23da097cd49023b 0x23ec0448683014a 0x40aa018c05b0062 0x35ec256405b84ae)) (q (w 0x1be437d866d1c82 0x6ce26c9046814b 0x32a2119c2930fbd 0x12fc3318a05026e) (w 0x90e1968bb2846f 0x281429a842d0b51 0x70c2b687010cc6 0x201c62788bf1126))) (q (q (w 0x23e44818799071e 0x134c12142478006 0x15ec4df833b0382 0x2dd445f800311f2) (w 0x178a126c67d10b2 0x1994061882f0796 0xbd4286825f1566 0x1e7c67b809b05de)) (q (w 0x93445480e90c9a 0x292c43187a50b06 0xda432580ff10ae 0x23fc33e885912c2) (w 0x1e6207fc031048e 0x1c0404442479cd6 0xc9c2a4847c8113 0x3bc47c424d8166)))) (q (q (q (w 0x2d0c59c8a9c84af 0x23f415b83911982 0x93450683ad164a 0x218c3ab87bf10b2) (w 0x22fc33d88571496 0x1efc1238903074a 0x95c454867b10c6 0xc400188f901fe)) (q (w 0x2ab4183424791fe 0x310c2a48b2511fa 0x2cc19380671206 0xd6400188f90112) (w 0xc407f824711fe 0x226770831e8063 0x35b2018c03111ed 0x4741d640ff887e))) (q (q (w 0x1fac1ca83910d6e 0x1efc78380ff0f2e 0x21844e38cbf10c6 0xafc3fe42478d06) (w 0x3dd46ae8ac4849b 0x95e66081251afa 0x3a42e4864d0032 0x97c2e0822884c7)) (q (w 0x160c17a8c850a1a 0x21641b4879f0136 0x8a607488630f4a 0x2f3400b812500d1) (w 0x218c3d28ceb05ea 0x104176425f8cfa 0x2a7467681e31e56 0x354072871d1afa)))))) (q (q (q (q (q (w 0x1cc43b5877504be 0x1d5c1c8873b0f1e 0x19f442b8a4b10c6 0x1f6c75941e384fa) (w 0x1f2c00b83cf04bf 0x1e9439d8a9b0eea 0x19f442b8a4b10c6 0x1dd412f4267824a)) (q (w 0x1f3c5628017079e 0x40bc3f582af1eea 0x48409282670756 0x1e943df8ceb179a) (w 0xd9442b8a4b10c6 0x21844e380ff06b6 0x2a040f1425f8cfa 0x8a6114867e84cf))) (q (q (w 0xc7415482110779 0x4c443f8a2f0f62 0xe92134c2d7064e 0x1f432d426d86de) (w 0x1af203ecfcf131e 0x38b43258b450c32 0x9de34f843a84df 0x270c4b08b4b08e9)) (q (w 0xa4411c428d8a06 0x1f12176c31b0527 0x2cbc09b832d0f12 0xbd630285b50902) (w 0x104217dc24711f5 0x16d41f48a2f08e6 0x2cbc3028b8f0fee 0x61e3808186861b)))) (q (q (q (w 0x240a18dc2f51151 0xc4186831b0452 0x4dc1968fba8453 0x2cbc2b688a9097e) (w 0x33ac12b8bcc8637 0x193447e857d20ae 0x1e944e1831b01d2 0x218c42c87bf0eae)) (q (w 0xbec01882290d06 0x240a114c00311f2 0x5da12bc22904d2 0x9b445f417785ae) (w 0x3c51788a903e6 0x33d40598177063a 0x8a416b8327165e 0x23dc23582570062))) (q (q (w 0x13c02b87c483e7 0x16d43028b8f0bfa 0x1c3c7ce404f965e 0x283202bc24b073a) (w 0xc62114ca4317f2 0xc8c18f86fd0246 0x8dc481405780ae 0xa6c10f412385f6)) (q (w 0x16602c86fd064a 0x19d402c838f1921 0x3b5c30381370cda 0xbec43187bf0ada) (w 0x1660f986810246 0xdf2091ced90f31 0x22dc0ec821fa0f6 0x1d5c3df82bb0246))))) (q (q (q (q (w 0x7cc34088630f4a 0x406c02c812385f6 0x16623581f30d02 0x1d5c3df82bb043d) (w 0x76634188630f4a 0x1c742e4873b0451 0x18c3df87a51632 0x33ac4318121024a)) (q (w 0x2852090c683179a 0x15fc1f5808f1016 0x290425f840f026e 0x61c25f818d03e6) (w 0x48c17d856d00b2 0x16474381f280b3 0x284418f405988d6 0xaec16b8329026e))) (q (q (w 0x23e34188630f7e 0x320a091c05903e6 0x18bc32a8261072a 0xeac1c7833d0dfa) (w 0x218c3df82bb142a 0x7cc341885f108a 0x16fa0c3c69f00b2 0x1b542a0864904f2)) (q (w 0x1bf431786550c22 0xeac1ac835d071e 0x61c0c18505142a 0x211443187bf0576) (w 0x1a7c0f9868310be 0x1ebc4198620831b 0x984641837918ce 0x18bc32c865507e6)))) (q (q (q (w 0xeac1c7833d0dfa 0xdf210fc2bb142a 0x63445781870fce 0x1d5c3df82bb0246) (w 0x61e0f9868310c6 0x22c414482491165 0x18443118655006e 0x19e42c084f30f52)) (q (w 0x21844e3885912aa 0xcf41ac885f108a 0x1efc50a82bb0756 0x111a0c6c68310c6) (w 0x1f940948229931e 0x334402d825b04c2 0x1d5c15d88af06fa 0x285442f88450f0a))) (q (q (w 0x16e34188630f7e 0xfb402d8b790319 0x1640c3854513e2 0x21844e38123091e) (w 0x32ca02dc1f30d06 0x9846558621106a 0x61e32c8655087e 0x3c1c0c386331a45)) (q (w 0xdc3ef8ce50b72 0x16c49388b7126a 0x1d5c4e189c7108a 0x218c42c886110be) (w 0x123c02c82bb0d06 0x348a02dc12303e6 0x16fa0c3cf0701fe 0xeac1c7833d072a)))))))) (q (q (q (q (q (q (w 0x63634188630f7e 0x195430886d509e6 0xd641c782810c5e 0xaec02d8a150756) (w 0x217c42288630f7e 0x8de34f81f30d06 0x195414489ad0c7d 0x13cc27a87a90c22)) (q (w 0x278c1d58581087e 0xd643df89c7108a 0x3924431886110be 0xfb433c82bb0d06) (w 0x1b6411b854513e2 0x1a7c02d85db03e6 0x172c02d423791f6 0x22dc4938059091e))) (q (q (w 0x16e0f98123046e 0x1ad465f83951121 0x151420b86f90d22 0xeac2c089f5071e) (w 0x271c43187bf0576 0x21644b08cdf10c2 0x19e438685030d06 0x8de02d86ab03e6)) (q (w 0x1d5c3df838b115d 0x23e047867b10c6 0x9260878c1f0609 0x16c0f98059011d) (w 0xdb439d405b846e 0x240c1c588a8811f 0x1a0c43187570f7e 0x95e18985f2846f)))) (q (q (q (w 0xeac1c78799046d 0x1a0c43187bf0576 0x9863808276846f 0x7cc02d8123046d) (w 0x1f7c0478a4280b7 0xe544f989f8811f 0x245c10180ff197e 0xb5c19484a5063a)) (q (w 0xcf443089c71e0e 0xe3c43187bf142a 0x48c0c388ac8247 0x271c48c82bb1486) (w 0x218c3ab891510c2 0x48e0f980030cf6 0x22b4194809d0601 0x48c3ef85cb06b2))) (q (q (w 0x245402c82d70576 0x2760f9800300b6 0x80c2bb8593044d 0xca4195831d0266) (w 0x9840e4412385ae 0x22b41c589030e02 0xeac1ac838f0246 0x1efc3ab8785142a)) (q (w 0xc15d868310c6 0x16c04e805903e6 0x18458c405991ee 0x48439d80d5028a) (w 0x1d5c36e87bf0756 0x1f7c1b2868310c6 0x6340c58bcc80b7 0x218c3df83ab1536))))) (q (q (q (q (w 0x141c667409d8d06 0xa0c03d906e8243 0x1dc4053907d0512 0x1f7c1aa815306da) (w 0x1d5c3df82bb0756 0x21844e388630f0a 0x1ee341885f108a 0x110464b8fa50f39)) (q (w 0x224432a40a7887e 0x89c10785610bc2 0x2c640f28ad71e4a 0x1ddc20c876b0eea) (w 0x49c51d808f072a 0x21644b089550f0a 0x217c422885712be 0xaec1d58757209e))) (q (q (w 0x1efc50a835f06da 0x1002047c67d10c6 0x1682091c8630f7e 0xd846374133826e) (w 0x62e1588d5e828b 0x1be0378075001d 0x4ba03acd0d0239 0x22a2097cd0d0c1a)) (q (w 0x1d420c6c0590f16 0x334a0e4c4bb065a 0x19cc305880b03d6 0x2f4c3e28107141a) (w 0x8543d08169071e 0x340048de50efe 0xcb409b81c901de 0x16433c8a510976)))) (q (q (q (w 0x3be0c689f11152 0x18bc47e88051f39 0xfdc1fe86530d76 0x16144fa84d70a7e) (w 0x211443089c708de 0x1a7c355868310be 0x7ae02c88bf0a76 0x172450681e30fbd)) (q (w 0x218c3d287bf04be 0x373c04241e38d06 0xb2403787b10c22 0x10cc3238615096a) (w 0x216317869f08c2 0x1bc0458295015d 0x21414c83eb0c92 0xd6c54e408b9d96))) (q (q (w 0x36f45068a4311fa 0x3e741c78253070e 0x292c43187570dfa 0x14ec34f868310ae) (w 0x2be02c80b5117e 0x192403782950329 0x22c042817909e2 0x35407280af1d96)) (q (w 0x14ec0f5843d03c6 0x23fc44980b5117e 0x9a4247846101fe 0x211434f80591dea) (w 0x1a0c43089c710be 0x99c6a4406f81de 0xda40908dfd04aa 0x23fc48180ff0c1a)))))) (q (q (q (q (q (w 0x258443187a50f7e 0x1a0c43089c710b2 0x376c539822e810b 0x21416b83270166) (w 0x19e4037870d00b2 0xb340d9406f81de 0x16dc47e86770b62 0x38424581a71b2a)) (q (w 0x11bc21f88ff03c6 0x15cc42b848f08c2 0x15142c085850ae2 0x1aac3418861138e) (w 0x111413480590d3e 0x21844e385450b0a 0x4bc48140858d06 0x15142c28f5b087e))) (q (q (w 0x218c3df806f010a 0x3bc3418861138e 0xc9c081406f91f6 0x29cc045c7b105ae) (w 0x2e140ce889a815f 0x22fc29784550222 0x240c1b48df31502 0x1efc42c811f096e)) (q (w 0x1ec434188630eae 0x37042148b2b031a 0x11840fb845b0866 0x2bc0378059096e) (w 0x1bc59584b7021a 0x3a057c05908c2 0x12d419283d705be 0xfaa077cb2f0f62)))) (q (q (q (w 0x35943148d031ede 0x283400783590f52 0x12d41c78a2f07ae 0x118433c87b101de) (w 0x2504057830d0d3e 0xb0c5ad410380b2 0x65c3d48e2b0496 0x113427888930356)) (q (w 0xeec017802907d6 0x2bc18681111a06 0x211443089c71dea 0x2434f868310be) (w 0x1644a084610206 0x2cbc1ee88bf0cf2 0x1e943ab87bf031a 0x23ec057868310c6))) (q (q (w 0x2c943f640099206 0x1b9c077869103e2 0x2bc2308dfd071e 0x21644b088630f7e) (w 0xa635580590d06 0x52c152805d0471 0x218c3ab87bf0756 0x47c3d881e90d06)) (q (w 0x12d41c78a2f0622 0x2432083d30502 0x2cbc230818d0052 0x37b2004c059015e) (w 0x2cac3d880591a2e 0x2bc00484b71736 0x22a004c05908c2 0x33d419b800f022a))))) (q (q (q (q (w 0xa659783270166 0x2602c80af0012 0x634017c2bb00b5 0x24c47e405b8012) (w 0x1b6c3f3809c80bb 0x1d5c5258845043e 0x218c42b885f0f7e 0x23fc3418e490576)) (q (w 0x240c454869f0176 0x16c00480590f16 0x48407f8d488117 0x1efc049c60d0576) (w 0x1a0c43089c710c6 0x22e47d808b0012 0x23f406381d311fd 0x29cc23188bf04d6))) (q (q (w 0x3c481805b057a 0x12dc086859b0272 0x1184004808b1656 0x1ba4432400980b2) (w 0x19cc16e860f172a 0xffc24f84a1064a 0x15cc2b883eb0a6e 0x22e6ca8d0280b7)) (q (w 0x118425d89e91c35 0x164014806e813b 0x148a014c0090ada 0x12ec2928e1b1bda) (w 0x2832057c4611152 0xda468682550e0e 0x258443187a50f7e 0x21844e3860d10b2)))) (q (w 0x13cc05740bb8d06 0x1a0c43089c70b02 0x15b42a2805900de 0x242b9857107d6) (w 0xdf 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,8120885333),(2,139102516093015),(3,25389360799403214108672004),(4,140202632470649),(9,2040039),(12,102770058244427991996243973),(13,9187491927349770289205),(14,762659319474213650280250245124),(15,1878069770868719652),(17,454892702174257177),(19,69827377856565),(20,1148536110600060968),(21,8264866508684256870428),(22,77380661308244735986737297),(23,66524010586137),(24,1148544363044741160),(25,15504023604),(26,563009333559517271),(27,8412152194057900466201),(33,534855083523211046461988028552),(34,1603350193599184932),(35,1261046930004410375),(36,2619698892536864374823),(39,9408879935014238093352),(41,1040449171868319797),(42,7969822193993922060423),(43,631424986385772045755894661270),(44,17114497145),(45,5172640916414933162990122774995110),(46,68916741670809153711808553),(47,1134960438115999769),(50,10330361342607443001361),(51,125906698272808),(53,202317388062737),(54,113945870621596974534213692),(55,9408807818038719348760),(56,84121834545192),(57,1121513415740956817),(58,11806479206610792710193),(59,84121834528808),(60,84122371432488),(61,37783396411919995521802265),(62,63145794568354657408447949823552110636),(63,119996218165268932454457362),(64,4612149944720518840373),(66,5172640916112517204564146888441881),(67,8597155603839362187304),(68,828760198038364220),(69,69219120722232883017269396),(70,1121521665836261417),(71,4612231001814545539097),(72,1139547059529613432),(73,1585442999084261417),(74,136904298405940),(75,1148557009912299708),(76,9335174023513430990996),(77,1878069771338424340),(78,968391031631585332),(79,16979255381),(80,69825095983129),(81,9335174023513430991036),(82,77380661330763833635692734),(83,6936836653536657434011764047003652),(84,125352714608681),(85,6789194542829217570856),(86,1531277205459083284),(88,101165338615860),(89,118206560108584),(90,66524010487833),(92,1139547610023682263),(93,563016480385015861),(94,1540284404982276118),(95,139104865656919),(97,1032472219045714252643984113670),(98,98417364869254),(100,1148544910921973935),(101,1139547610023633044),(102,8523368657784918917252),(103,7748474770410060284051),(108,1121517267924459716),(109,1148543809329725492),(111,1823973793681547270),(117,53332622671889),(118,68725986926652),(121,1013428677709635731),(122,1612345298024325127),(124,84122639949876),(126,86321663205428),(128,117107988783156),(130,86321931657268),(132,84122639835188),(133,9335174015816043831430),(135,86321663090740),(137,117108525670452),(138,117107988668468),(139,702645114753835061),(140,139648446505013),(141,9445881502405955821775),(142,405366852517576753),(144,193522435891277),(145,207266330812457),(148,1333088032106160145),(149,1837662168523980829),(152,139099831173160),(153,118210251923508),(154,8701463236109806903755291890991122),(160,7969952807728964640904),(161,4612149944720048955417),(162,1711436584052023349),(168,4503229787094710572013413173723188),(169,871594417076403652993963204628),(170,71632913550755697346813972),(171,77380587629359230856372377),(172,139653479858239),(173,77380587557302186171629781),(174,8486470636347233214504),(175,140204713123892),(176,69827377684521),(178,77379554481079565893968025),(183,38387490355314591816695861),(187,1040449721690652712),(189,5152358512251447689838106418282549),(190,69827377815612),(191,101165137297460),(192,1139547610492436564),(194,129661980063560699528552469),(195,12987768889119206613017),(196,77380587534781988810170528),(197,68727597277225),(201,16711622680),(205,986407079945412756),(206,126038486647613026869223484),(207,1148557009912316124),(208,1711436584051908637),(209,572004987136352281),(210,6788973842805157511255),(211,37480131907821365780660252),(212,3726625135248686653445),(214,15975443368365374251028),(216,1139537163924217958),(220,115465624213971494951698470),(221,8117540287062052216884),(227,9335083949321189236886),(228,8486470664937018695720),(230,7748194942240474852039688454619180),(233,563006585048473629),(236,4464494900945847787540),(238,13134644785966536368173),(243,95118829191208),(246,90718635196456),(247,125905154768936),(250,125905692565556),(252,125905155432500),(253,774709854475821097),(254,136903760986196),(255,1026915284114505769),(256,279255616047169556),(258,76171071383292465822990389),(262,124524045330202373357117469),(264,11745419304),(265,1139547610493493464),(266,11208286248),(267,38388006922709197151502422),(268,495452590638014509),(269,136901613223976),(270,4686036001307274756156),(272,128108541542441),(273,4686036001307275018281),(274,3726548580652896616489),(276,911225422667816621197243056144),(279,828760199582089268),(280,115465550426990251707187236),(281,13134626771568026943533),(282,4686036001307275018300),(284,6789194543930004275240),(285,8560118009300832780328),(286,2619698894186131816487),(287,8560118003803140194344),(288,8560118009300832550952),(289,7969961801733609947176),(290,222122824687669),(291,66526963736629),(292,66497856856305024539598900),(294,202317522280465),(295,1139536064412590180),(298,114859760166774358537576493),(299,8449410521610939695156),(305,56498680954587785276299941865201000457),(306,1013427026496037017),(309,8449581681490282053765),(310,563016479579283481),(311,14611532742961547296828),(312,4686036001307275001942),(313,69827377684533),(314,140204444491995),(317,14094924830806597050415),(319,76473745600618178522292430),(323,202315508604967),(325,69827377684540),(326,15385147560759206051860),(327,21475876905),(328,12819341489),(329,57733181584612007210975272),(334,1711437685778587740),(335,38387453493361539474432020),(336,5192928284428608773088873471992021),(337,11363757328498918924313),(339,1819487787850997789),(340,846777896961876020),(341,1783457341564616745),(342,207266465652833),(345,139103052759068),(346,9371990951566763212966),(348,572025879065493552),(350,1013428127953821748),(352,97318524297256),(354,5192918373956085552022920720220375),(355,139650795970704),(357,1026939476591665204),(361,455615737116792044564228309044),(362,84931650977870220683026452),(363,1466420),(364,9335174022962869411892),(365,12013690932),(368,1148544363515281623),(369,8117540287063797243956),(370,9150287705672744869909),(371,9187442423491420397620),(374,57733181584610906826932264),(376,1387137824704372755),(378,1040457422433624104),(379,9187451443335125827636),(380,103916265185332),(382,4686036001307274739760),(383,846777896962129972),(384,846777896961998900),(385,828760198978109492),(386,846774597487591476),(387,846777896022474804),(388,1771072099553237975047),(389,563003286044237884),(390,9408979015306558758952),(391,15938549880221713530900),(394,109411675840564),(395,85770430586933),(403,12415565864),(404,12416393268),(406,12416393256),(407,16711622696),(409,1333149062249390118),(411,101166211055668),(412,136901614051368),(415,702645110458195989),(416,69521204589672050697109654),(417,37782363340203724858834988),(418,436900846740611092),(419,126035017979635242799349786),(420,103366442385460),(421,139102583955577),(422,136901815468084),(424,572024230267830320),(425,103915527053364),(427,572025879401029680),(433,940872212810579066202561560605),(440,193520556679197),(441,563006585048571949),(443,136900204724276),(445,3320792278522472734724),(446,96724396128683970884083737),(447,10330559521883244797977),(448,8449577176787116400692),(449,76169374120717993496444980),(450,572025880273846332),(452,1013427027301343385),(454,8449568153646620778548),(461,210015244574814),(464,9445872513899338244253),(475,1459235006060208132),(478,139100905914420),(479,762638769691067465144967012402),(480,1144015470489403444),(486,1612345298024521769),(488,23958356009),(492,101166815035444),(493,93094077187752040153391124),(495,12839492374438441811996),(498,4665489063319903932123921270374453),(499,8449437545956878884916),(504,76472749417889753648480352),(509,886398317388639677134995267588),(511,1148557008167469247),(513,14942425702990713929806),(514,69826371051568),(515,563017030408970281),(517,210564999929897),(518,8117535783463230349364),(522,13209409044479287631951),(525,1967626489974075515757607545651220),(526,1540278906820091926),(527,13209129821303329726471),(528,126452360814640),(529,7748194943148349862414573275398188),(530,940940827135494306750597283869),(531,1153061709319880894),(533,9445746396616225054880),(538,7859141735599918260276),(540,103373488217656165558485017),(545,136901949448244),(548,1026922426577354792),(549,1031425481348718644),(551,127003861770292),(552,520014602124716410714799112222355755745341),(553,968358592548855860),(559,9408979025201223631001),(566,8449437545957482864692),(571,116556286443604),(572,2535568626638510956890274725855252),(573,13209454080476299665487),(574,1031425479670136872),(575,990910129816936500),(577,1121513416210751540),(584,1860043277463117903),(588,53332153114649),(593,125904350126132),(595,1657393389127729200),(596,633902378470203583528598470709),(597,9335183005970116821044),(599,1148554809278390463),(600,77078208451877048350785689),(612,139098758258740),(617,84122438541352),(618,15237839337041427152983),(621,15237839349687421558854),(622,5608481308422950846488),(623,495449291633590320),(624,846777895552704564),(625,124829560837025389836492903),(626,136903559790678),(627,1135023664799686749),(628,18135842865286574613102597),(629,1585335794821480533),(630,990910679572750388),(631,1139527816062410804),(644,860291444220592181),(650,29017651143494064922656795),(651,9372085527150213128245),(652,6789203543979815764029),(654,140754200231988),(655,5756068781163868618805),(656,117110606078004),(659,959370087072161844),(660,9408969982263881269300),(661,117108995465268),(665,69827377725500),(671,37480131907821365579317276),(676,86321663098932),(681,950360687451996212),(684,1148554809278373940),(685,85772108210197),(692,136904768684084),(695,13134969046239419998249),(698,4686036004055584063548),(700,4686035992510107721748),(708,572025880273862764),(709,1967628966458616865710637108477956),(710,9335178524913900683425),(711,4726370955357693946451665618149526),(712,563000534513295380),(714,1032479775422495258170081263660),(716,1144030862041358423),(717,1148557008301646037),(718,1144031967324389497),(719,1117010369560412188),(722,104465953792135),(723,63477898215837859468111184008264925228),(725,563003286044172317),(726,69827377963061),(729,1603338098971279396),(733,77380587534781988810170556),(734,1035945576267456614),(737,8322211925),(740,1441321209106374676),(742,5497692734500429537321),(744,1657393389731881008),(745,8523817057),(747,954848891298914397),(751,222105442885678),(756,15385147560757058314260),(757,15237582618668124790806),(758,7464233773500023754950616786796588),(762,136904768684185),(763,136904768675993),(764,93394205601231410081267765),(767,169328750534676),(770,128108608659496),(772,136904835899432),(774,193522435891291),(775,1071983720209858758),(779,4686022490508392906822),(790,792366254635728108021811920902),(801,572025878931497020),(802,1860056472005099558),(805,1711436583985127484),(806,1387155418434150425),(808,3023169),(819,5756068766868337836056),(820,1927607717301207090),(821,1144053407936053374),(835,828752501658509364),(838,77078208451877048350351510),(839,136904768684072),(845,1143983032949768252),(846,76776124728556915896541334),(848,118209245290548),(849,1121522215793655848),(851,136903627317395),(852,14020088505352818434077),(854,1148536114023440436),(856,59378997100592),(859,871539107428789608664866922542),(864,1711436584387829820),(865,1531271707766267929),(866,572010484829167686),(867,1121515068900688019),(868,1139547605190885472),(870,1148557009912053934),(871,572010484829167636),(872,4685864854623078293529),(875,9445881521099935301838),(877,1261030437598470149),(880,1585320401457307733),(882,1878068120661958733),(885,1121522215793401896),(887,1121522215726293032),(888,7261795915662864304941758050148359),(889,968371787560853544),(891,14020088505352818696245),(901,855785096216633384),(904,65289004850688287698993284),(905,10201260055),(906,9482747975546707083364),(907,5608368711287790272536),(908,6936804518167793008680),(909,124830114099704672834740264),(910,222652312633348),(911,139096341798996),(912,968378385838432296),(913,4686022493256701829161),(914,137454121820307),(915,1535796199658586172),(916,65288783381669163635449896),(917,65289927187891973445066902),(922,27203708975702417130758148),(923,2400525),(924,9445872513899338105005),(925,26575626284),(926,77078208510424393597730969),(927,8449581680390233628820),(928,213858904293420),(929,216057927548972),(930,8412399899736201928725),(931,572025877991931929),(932,1612345298226176079),(933,8560320698774942154901),(938,3514649),(939,3547417),(940,2140029502325107515398),(941,3318043),(942,959350842195345448),(943,3416349),(944,3547421),(945,65289853400911829846237224),(946,3547423),(948,8486475169637701173382),(949,3252517),(950,65289927318509558187573380),(951,7464233776523039370340580437884969),(955,153933305790469),(956,3350823),(957,1121514519010517044),(958,5050854846393859012713110408306750),(960,1771072098453726347272),(962,3547433),(963,2324523968508660645906),(965,122060220833945),(966,1143998428059172916),(967,222105241501740),(968,224854020571180),(969,8486470648991214256169),(970,1720444885033271343),(971,222657145061452),(972,1148557008301646014),(973,9187509991783575789620),(975,563000536660877337),(976,1148519071593185320),(977,28412966764657727714304022),(978,3547445),(979,1387177408666705940),(980,9335169523762027266236),(981,1585335794821480477),(982,127008962560040),(984,14429642884),(985,11806605326642215026729),(991,3547457),(992,9408960964618594189352),(994,8560118003802200670248),(995,3318085),(998,70124671235668553455927336),(999,3318087),(1000,3318097),(1001,562997787881807897),(1003,3318109),(1007,8120664112),(1008,136903762026582),(1011,175924880678941),(1012,1261054628464893974),(1013,222122824155189),(1014,1711436586065690677),(1015,1720444882952634419),(1016,309517654545131344502293037076),(1021,3449175),(1025,210015244574807),(1029,138548934582325),(1034,1144050659022061655),(1040,3449189),(1041,4612149944718371233828),(1046,3449191),(1047,4095641104608263618604),(1051,37480722248663321169739820),(1054,38085258954455229361668140),(1058,3481969),(1063,68726255165481),(1074,1153061709319733421),(1087,1148519071996018838),(1090,1616862093603823717),(1094,463924093772226582),(1096,4612176960270029504558),(1184,139103053717710),(1185,3449113),(1186,2892057),(1192,14021056788617746849869),(1194,3416421),(1199,3383639),(1200,3416445),(1203,4612235513113774637133),(1210,4685896367176086364180),(1211,1720444883556851799),(1212,38386863039906499495591956),(1213,117108525670534),(1214,270242367599198228),(1215,77380587629354832205881492),(1220,3383679),(1223,202317387915312),(1226,1148557009912430812),(1229,119307280253012),(1230,119305065365528),(1233,119305065463832),(1234,69827109249049),(1235,4686036001304657494057),(1237,3121473),(1240,3579091739247999860758),(1242,4685968444013859700798),(1243,963853893275656326),(1244,119307280056404),(1245,1148557009912398040),(1246,1441253047774920764),(1248,1044962122512343215),(1249,3416405),(1250,1459226208289464324),(1251,3514721),(1252,436900847075950640),(1257,7969822186296535220356),(1262,2287666510257906286612),(1268,117108257234996),(1269,1139533859148005463),(1270,3137905),(1272,140202699579596),(1275,226505905651792),(1276,3320765255823988736044),(1285,1139534415213011077),(1286,8120680508),(1288,21476401200),(1289,1139529467276009619),(1290,21475328041),(1293,3416373),(1297,15385071001762416197637),(1301,123160269340877),(1303,17114325164),(1306,3514709),(1308,139104932864153),(1309,188022595969049),(1310,3449209),(1311,3088705),(1312,2629753),(1313,8120680496),(1314,5756068766866458976280),(1315,202318663221295),(1317,3383655),(1319,116010826121366),(1320,1035946126090641542),(1323,4686036001307274756144),(1327,1387176308752285716),(1328,572025879065509936),(1329,85838345315539249942134796),(1330,10268893316),(1331,8523817020),(1334,27203708975711765798494254),(1337,117107988676660),(1338,1121512867863625752),(1339,454896551270359060),(1342,69827377725469),(1344,21475328017),(1345,65288783381671362859958405),(1352,3137879),(1354,21475876912),(1355,1121523864994226360),(1357,283750967458062340),(1362,3449129),(1365,4612235510914550038588),(1372,12618036868861837647879),(1375,13134545706772720951337),(1376,4686022487209388245054),(1377,3320801285721727492102),(1378,217707194990636),(1381,9187163169526385188888),(1387,1540282755445891091),(1389,1711436585126076507),(1390,3579091739247999860806),(1391,572025880273846364),(1395,1153058409375523029),(1401,279256165802983444),(1403,29059686441),(1405,563017030878871612),(1411,208915598884909),(1413,66524010643485),(1414,106389051208815565882114092),(1420,218254266122244),(1423,279249566853939220),(1424,1603350193733673028),(1425,572008833749524500),(1426,15301845101),(1427,16711622708),(1428,140754200363060),(1431,15503515688),(1432,633901773121827541580049457358),(1434,12544348966810663755796),(1440,8117346605888185802900),(1442,217709342736460),(1444,8389361709),(1446,15385147558010427047996),(1448,126452360814633),(1455,9664471121),(1460,213856219611140),(1462,13578406989543475290157),(1463,1040450275608535175),(1464,153937466564628),(1467,1139547610023633080),(1471,3394583760612538630164),(1473,69827377766453),(1474,8449599696438547423365),(1475,4686036005155095838768),(1476,572013784303648838),(1477,1153058408905744568),(1478,17047216301),(1481,117657945956485),(1483,3121509),(1487,118207634522244),(1488,83572547723273),(1491,109413756452999),(1495,945824577910272770929064509484),(1498,4686036001307274739750),(1500,1860056472005165118),(1501,4686035998008136097852),(1502,31133160660864922755940356),(1506,101167015649303),(1509,572025880273715260),(1510,66522131382292),(1511,10330352335408188260359),(1512,1603372184301789285),(1514,572025880273731646),(1516,1035944471051493460),(1517,1035945576267300947),(1525,140204444491929),(1527,1873557925038669862),(1528,139650796069038),(1529,1711436586065502237),(1534,572017632124321840),(1535,140754200223897),(1537,1612349146651205670),(1542,4685936917165053018153),(1544,115465624470698665555320926),(1545,1657394489109307440),(1546,1148555358832672879),(1549,101167016493119),(1552,1612345298226036774),(1554,122112871430319654238846982),(1557,1711437685778513980),(1560,954848893111279751),(1562,38387453520385336395939878),(1564,314474553005945612848089907244),(1565,4612122919273994035229),(1566,210015244755031),(1567,8523817008),(1568,1135033560404377661),(1569,16912711741),(1570,69827377684528),(1574,1540298698364862486),(1575,8120680465),(1579,9335174024054931456024),(1580,118207768879236),(1587,1612464595372122159),(1594,116556621946973),(1595,1153061709319626924),(1596,116558702321757),(1597,8597155632980245651604),(1600,27917778985),(1603,1153058408234655928),(1604,31131979875570177766735876),(1608,1441220604396478505),(1611,224306882363473),(1613,1130522268155822230),(1619,8523817001),(1622,4686035998008270356542),(1623,3099395315889445421062),(1626,193520556802127),(1629,21476384895),(1630,210015244730415),(1631,193520556793941),(1632,153937332346899),(1633,8120664081),(1635,1139547610493493461),(1640,1788082989398564889),(1642,1585335794821406800),(1643,1711437685778587708),(1644,3579073718800229974060),(1647,208915598639163),(1651,139653010940109),(1652,544994935452770340),(1653,66522131365896),(1658,118209849376915),(1663,563017030140936221),(1664,1612345298225651719),(1666,9371972933319761895556),(1667,1121518367771648213),(1668,175930384293947),(1670,21475860539),(1672,10920927381589449711621),(1674,14094897809208564785231),(1678,21475229743),(1688,999917878962176132),(1689,69825498415157),(1693,11363649242107861958661),(1694,9482774994399584895126),(1695,1824027674583752780),(1696,1121517267924459668),(1697,1711471770639106140),(1698,3579091739247865643028),(1705,69826371108912),(1707,69825901371440),(1708,69825901371433),(1713,4219246330294658315468693994274948),(1715,139654017433791),(1717,81917106159640),(1719,633901773896604304574244364498),(1726,218254736023556),(1728,9150611951100678037529),(1730,1607818055877165076),(1731,4686036004056188305456),(1732,1139547610023657656),(1733,1148554809278398648),(1734,26105864236),(1738,1031444175731146949),(1740,563016480385122333),(1741,38386973864499874327928852),(1742,7969961822626411495577),(1744,436899747228958742),(1748,1720444883556876350),(1749,495449291499372592),(1750,65289927187891973176492167),(1754,37782510954696409709248534),(1759,9150539893505767669785),(1762,193520556761168),(1765,972895731307823254),(1778,972895731307823239),(1779,1603340847884836900),(1780,572025880273862718),(1782,990910679573217413),(1784,140754200207513),(1789,572025877857550365),(1790,175930249560117),(1791,1387155418031472669),(1799,972895731106570390),(1805,972894631594926228),(1807,9408960992110882447510),(1808,1711436586065633333),(1816,972895731106242695),(1817,13909417048110218911785),(1821,1139528917520195737),(1828,8120664105),(1835,175930249388061),(1842,202317522141225),(1843,1711436585126035509),(1844,9187469458837173674137),(1853,68010047175511386971357332),(1858,68727597342768),(1859,68727597342761),(1860,1148557009912266936),(1861,1153058408100200601),(1878,1153058409375604949),(1879,4686036004055785652309),(1881,108209708004949294739423238),(1884,4686036005155297280085),(1890,1013431976379072665),(1908,81921736646678),(1910,4685909894469320687636),(1911,1261030437329993745),(1917,1148554809278390456),(1918,1148554809748234424),(1923,193520556744781),(1924,21475876924),(1925,1144037465621504206),(1929,1139534415213011092),(1934,1126026365982359730),(1955,1139534415213011140),(1964,153937466564616),(1965,193520556818509),(1976,4685936921015491215398),(1981,1139547610023649464),(1984,122060287959187),(1991,1697926886695206991),(1999,1540300897388216345),(2001,117661570228361),(2005,1720444885033345086),(2017,224854221955118),(2019,4612091385279905505326),(2022,97318457409577),(2024,8191322751510926114966),(2033,4021845121114304888878),(2034,572025879065829446),(2038,13134536697925339521029),(2041,210015244632123),(2048,1711436585125765173),(2051,1720444885033345118),(2057,222109872152620),(2058,7646782895130091600378376653103148),(2059,8523816977),(2063,1612356293946564646),(2071,21475344401),(2072,6003848288856504240121924827627524),(2078,66526292156436),(2087,1261055727171215367),(2091,1387164214124453908),(2109,1387137825308483604)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753221 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23f2057ce3b1205 0x12140688a770772 0x22fc29b83671c36 0xfac23080af1206) (w 0x12ec00485730ae2 0x1cfc02e40af80b2 0x366445f405d820e 0x15c41f5854500ba)) (q (w 0x16425d80090ae6 0x17603788a9015e 0x16402e809d1151 0x242b9857107d6) (w 0xc34597805a80bb 0x161405d8903010a 0x15143418861138e 0x16e004805d00b2))) (q (q (w 0x1ec406682df0649 0x2141ff8ded165e 0x161427980bb1206 0x1a0c43089c70b02) (w 0x17402c854508c2 0x17202dc05b0012 0xa4017c05b005e 0x35f421f8b448053)) (q (w 0x22fc5e686db09f2 0x13cc045840d01a2 0x1d5c4e385810b0a 0x1514341886310c2) (w 0xdc6ca83eb07da 0x174017848f0052 0x242b980590ae2 0x26004856d11f6)))) (q (q (q (w 0x19cc25a84370c01 0x4dc59786f3149e 0x23da014c3d3065a 0x4dc0b1402f848e) (w 0x18a44f8405b865a 0x2cbc36687a900ae 0x1e84125869f0646 0xcbc19688b480af)) (q (w 0x1be167820080bb 0x12843d0838700ad 0x1944126405787fe 0x15c7444085a05e) (w 0x2404482832f033e 0x250c00c814c80af 0x1ee46be8a1b1386 0x4743f58b1f0f6e))) (q (q (w 0x3a40378797168a 0x30c0ed82f28033 0x4946be8a1b184a 0x3f0c1d6897d0f6e) (w 0x1e5c5a2811d13f2 0x22e074843f192e 0x15e2bd84f300ad 0x26d45fe843f0239)) (q (w 0xe64037897502de 0x140427a80e90aae 0xa1c024409d80ae 0x2e241ad883f16be) (w 0x34cc27181bf186a 0x8642d885570732 0x17dc47e8631010e 0x1304377813711fe))))) (q (q (q (q (w 0x17448088a90026 0x172202bc057013a 0x11ea02ec7bf0f4a 0x206441888891a2a) (w 0x1f5c3df8244810f 0x21e29f851b010e 0x339a02bc05711ed 0x2762bd8409132a)) (q (w 0x2be304832f152d 0x37b406c809d078a 0x15c25c84611a0e 0x142202bc4f31202) (w 0x1bfc4f884a90c52 0x4c4ca819f012e 0x2ee02b8c78813b 0x30e28f81170ed1))) (q (q (w 0x27406186ef1a09 0x36425c8d411bda 0x4c05d84611a0e 0x15ec27980571202) (w 0x1ec469e8c8680af 0x37b448280bb865e 0x38c468384b908c2 0x118425c8d4112f6)) (q (w 0x8543b440c79706 0x34cc46787b10176 0x37b406384b90026 0xda468384b908c2) (w 0x31d448184f30a16 0x1a2a05dc0571202 0x2ec48140c78c12 0x361455f405780ae)))) (q (q (q (w 0x365447e80bb83ae 0x23fc48282e10ae6 0x12e400983691706 0x3646a080d1075e) (w 0x140c48088f71a0e 0x25f2077c4f300ae 0x641ca81b50bbe 0x3fe07485550f2e)) (q (w 0x2a6c26f843f0031 0xd941ad841b105e 0xaec0748a770352 0x211483d85ec8207) (w 0xaec3db87bb1436 0xd6c3c29030821b 0x2afc112882706ca 0x20bc0aa41118576))) (q (q (w 0xd641b2835b0daa 0x399208bc2bb14ee 0x1eec08688450c66 0x1bfc1d089f0821b) (w 0x1caa092c69f033e 0x23fa097c4c10662 0x58e48081558026 0x242c0eb83d11bcd)) (q (w 0x25c092861106b2 0x35ba0b7c913132a 0x118434f86ff024a 0x5bc48281798972) (w 0x5be27989031ab2 0x13cc04e8d591209 0x3bc02b816f1206 0x4420b7c1631202)))))) (q (q (q (q (q (w 0x44623880f101ba 0x6363a2871517fd 0x2412097c137025d 0x13cc088818d024a) (w 0x141445f8d591206 0xaec07f81028223 0xe544e386b68207 0x20bc73280851092)) (q (w 0x227c1b2835b088a 0x22dc09781bf14ee 0x44428084f50206 0x22e434f8116810b) (w 0x1a7408b41038206 0x130409b833108be 0x15ec27980850206 0x216088850109ea))) (q (q (w 0x641ca83910115 0xe445364019887e 0xeac50a86350c66 0x3fc00c810d09be) (w 0x3fe45b808b8576 0x4dc39e86750d19 0x24bc07f81038982 0x44428084f5127a)) (q (w 0x49445840ff810a 0x2412045c08b1172 0x3fc045833108be 0x140427a84f3010a) (w 0x141445f8d590222 0x2404077805702de 0x37b4061405782c6 0x4c23084b91a82)))) (q (q (q (w 0x9fc2188de4810b 0x4c573822102b6 0x18c46a9408b8972 0x24a42a282bb0187) (w 0x25ec0bc808b0e0a 0x4c47f8d071a82 0x5ec490408b91ee 0x404c3d8877c81df)) (q (w 0x3bc49486310432 0x37b40bc80af02f6 0x4c47f84610972 0x3be1978f7a815f) (w 0x2422057c0af1212 0x2bc19c8e691ef6 0x1aac1ef87d70116 0x22e0c1805709e6))) (q (q (w 0x2c8a057c0bb1261 0x15b4482854506d2 0x341c6a080d111f6 0xda40be40bb9206) (w 0x46c16286d681ff 0x1c0c13a856d0b46 0x12f407f8913021b 0x4c05d84771212)) (q (w 0x15c279808b1206 0x2ee304868e8117 0x1b4a088c05711f5 0x3994162884b15ee) (w 0x30a08bc5a3087a 0x30e31881170a8a 0x12f415d80b90026 0x15b4482411b8e0a))))) (q (q (q (q (w 0x4940cf8904824b 0x3dec197811b8236 0x4c27988ff0222 0x4c0068792824b) (w 0x5be1cc89a6801b 0x2624211417986d2 0x5ee03787b50c36 0xaec1cc8a95004e)) (q (w 0x4c0bc88b301d2 0x20bc1fd41798d26 0x193483d82ef031b 0x1ed43db8a4b1436) (w 0x3a415d83ad09d2 0x12f4009810c832b 0x4340ca88b8821b 0x43449b419586d2))) (q (q (w 0x4c2798179032a 0x494481850d09f6 0x4ba0bcc1110116 0x4be08881790382) (w 0xe64013817b1e11 0x1a4c07f88b301d2 0x24c2013c3690026 0xcbc35189370286)) (q (w 0x4c013810d1172 0x134c0214027897a 0x9c0e083390d4e 0x143408884bd025e) (w 0x22c092890309f6 0x26241cd402789e6 0x285408b87b50a8a 0x274489801317b2)))) (q (q (q (w 0x23041b380b90e0a 0x3dec19784bd010a 0x240c04284771212 0x4340be89128087) (w 0x10c1b484771212 0x13cc0614043810a 0x12f405c87050026 0x26240e640858576)) (q (w 0x1ed42b281d10cc2 0x25e44ee806f15e6 0x2a5427e850f06ce 0x4c04288c90732) (w 0x274482833f0576 0x1be47d84f31206 0x144400980ff1191 0x4340378511119e))) (q (q (w 0x240a037c4f311f6 0x1be03788fb01de 0x144446480ff119d 0x10c47d810d00de) (w 0x9c009805709e6 0x3646ca81568087 0x3dec38281650172 0x1be09f8f7b14ea)) (q (w 0x37b42cb86c70e21 0x4dc19884611a0e 0xe3c26088f71be2 0x36544954085934e) (w 0x364427856b0ace 0x202c042890d1a0e 0x23ec009806f1206 0x3446ca80ae80df))))))) (q (q (q (q (q (q (w 0x35042b58567075e 0x24dc1b38d0701b2 0x4c03788cf1226 0x36b2037c8fb021a) (w 0x3ec007859709a6 0x341c6a08ded1d16 0x23dc19c84c108c2 0x5ba037c8fb00de)) (q (w 0x23ec51c89031016 0x14443648902810b 0x21600980851192 0x233c2888a391205) (w 0x13cc47d810d010a 0x144400d88c6810b 0x1bbc7bd89031016 0x1bc47d80850672))) (q (q (w 0x15c27980270086 0x282c50980cc804f 0x2402021c4b708c2 0x7143944027804e) (w 0x1be4e3818680af 0x22aa042c6391871 0xe64776408b948a 0x32fc00c409d81d2)) (q (w 0x532057cf070b0e 0x1e944e187e904c6 0x206440787bf0eae 0x5cc39a40af815e) (w 0x30e07d84d28173 0x932066c4e3107d 0x3be31884e3107e 0x33631880cd0cb1)))) (q (q (q (w 0xf5c0b480c50471 0x134a062c4d3058e 0x3de0b5816701ee 0x324207dcabf106d) (w 0xda41cc8c2b1356 0x4462ab829e821b 0x45e48084b911ed 0x9c08b809d1151)) (q (w 0x241448084bd11f6 0x3a401380ae822f 0x22a448084b911ee 0x2be48084bd11f6) (w 0x18bc3df8a11084d 0x4962c38dab1032 0x642a584591a89 0x1bfc15d81250882))) (q (q (w 0x23dc02f801981d2 0x2bc47d84b91152 0x240401384bd022e 0x2be304868880bf) (w 0xf9208bc6ff0541 0x36541f580d90a72 0xb842308dcb1c3e 0xda42e641258026)) (q (w 0x49609287b104d6 0x4c3be838f0681 0x4ec0858316825f 0xcbc35188fd025e) (w 0x42e480801311fe 0x9c085809d11ed 0x2ba04ec8a900be 0x240c10b88fd0e12))))) (q (q (q (q (w 0x9c2478905013a 0x4c47f857b00be 0xcbc744409d9202 0xed41f685428217) (w 0xcbc39087c912f6 0x1e9c1c782af0f22 0x1e940688dfd075a 0x21ec06c84890f7e)) (q (w 0x208c35e83af03be 0x2ec47e8b250102 0x11bc23083691692 0x4c17088ff0af6) (w 0x23da06cc10b1206 0x240c06c812f8f3e 0x17c013809d0216 0x2d4204ec9011152))) (q (q (w 0x366480809d0026 0x88408b801911ed 0x36448282e11376 0x17c4808013004e) (w 0x241200cc09d1152 0x240a06cc903021a 0x240c05480d9024a 0x27400c8903025e)) (q (w 0x17c48080271152 0x2761978d888033 0x15b438184af0149 0x9c405d88fc814b) (w 0x123c482809d1206 0x23ec052801311fe 0x17c4808013004e 0x3e041f8409d8032)))) (q (q (q (w 0x2ff453085451206 0x241431882bb0732 0x20da054c01311fe 0x19541fa8665079a) (w 0x6446ff907b1cca 0x1d7c50d88451fe6 0x1edc3dd8a4b1312 0x18c41b38a150f6a)) (q (w 0x46a06cc2bb01d2 0x8842dc80d90566 0x23fc45486ab0426 0x241405488f70026) (w 0x17c04e801911f6 0x240a054c0271202 0x241405480d9821a 0x29204ec09d004e))) (q (q (w 0x6404e88fb0026 0x12c200cc90100be 0x118426081371c3e 0x224c0df831680bf) (w 0x23ec09b824301de 0x241413889031b12 0x134c19c84c1091e 0x23fc37788fd0d4e)) (q (w 0x2e40c7409d8026 0x34445f8cb514c6 0x4dc1218169037e 0x224c02f88f70762) (w 0x7746f3806b03be 0x1d844108845138e 0x21d443b887911f6 0x204733801b10f6)))))) (q (q (q (q (q (w 0x3a244818b2506d2 0x23fc47e85b1013a 0x9c377833909a6 0x240435384c10026) (w 0x8842fa405f8032 0x20626080130206 0x355c47d8a3901b1 0xaec00988ff120a)) (q (w 0x9c00c805f0102 0x157c30b40199202 0x401a013c6930792 0x115c2b18f9f1522) (w 0x276010837a80bf 0x1e8a052c2d5028d 0x10fc4fb40a986ce 0x18142fd40b98922))) (q (q (w 0x195a06cc5b5165e 0x3be34886af182a 0x42e28585ab15b9 0x2da437b87c3076d) (w 0x3c40968961169a 0xd146da880f01ba 0x170c1b4850309d6 0x3c608c88fa81bb)) (q (w 0x22fc2a887130151 0x2a600c88f91152 0x1bfc0548df111ed 0x6447c809f01e2) (w 0x109204fc8fb1202 0x6b43db880f10f6 0x142c2a3854d0bd2 0x49c6da40a981c2)))) (q (q (q (w 0x6447c88a90152 0x1baa054c50b06ea 0x1aa41b18b25079a 0x19741e489611496) (w 0x42c4cd880f101a 0x23fc61d85811556 0xdd400c88f90026 0x2a42a889010a16)) (q (w 0x6447c8903117e 0x1d3204fc8fb013e 0x3042054c1470bd6 0x23e2078ca4b1312) (w 0x2ddc47b410b8032 0x304a08bc32f021b 0xaec31889770ede 0x46e4328c768233))) (q (q (w 0x2cc42098119120a 0x23f4261852d02b6 0x41ec47f818111ee 0x1eec4c48a1b108a) (w 0x8c50a87b50f6e 0x240c2e18705022e 0x3841b3857b0026 0x3f92011c10b1202)) (q (w 0x2ed417e8373047a 0x1e9c26180bb11fa 0xd9c36885f911ee 0x49600988ff01c2) (w 0x2e2c47e814311ed 0x4944828703018e 0x4c47f810b065e 0x1e9c0c641259202))))) (q (q (q (q (w 0x292c50d907b0546 0x13fc28987b50f6e 0xaec2c88a1509d2 0x4c01188ff024a) (w 0x27c07083671202 0x15ec0098c568047 0x46c45c40e19202 0x286c422907b0232)) (q (w 0x1ed43db87bb1312 0x16e45988413142a 0x3ab4068822102b6 0x45c261852d0196) (w 0x1c1451c80e111ee 0xd9c00989030b86 0x386480801911f2 0x1e60e280790281))) (q (q (w 0x268c00d86eb11f9 0xa2c49b401b9152 0x362c1458904822f 0x38445489a30662) (w 0xd9c04f857b1202 0x8e00c802311f2 0x27e48681a3126d 0x21a011c023117d)) (q (w 0x20342c08f5b0142 0x153c2e1818309aa 0x21e0aa88fb065e 0x21940638a2b0c55) (w 0x241437f819f132a 0x23e4043853b065e 0x240c48080230032 0x9344f68802810f)))) (q (q (q (w 0x24140df86311126 0x41c2698e8902da 0x26744548a130672 0x8c47c81550b86) (w 0x6404388fb1202 0xd9407d40879206 0x28548278c13195e 0x35422083970726)) (q (w 0x1ed43a6881d107e 0x17ac05484df17fa 0xaec2e186310a9e 0x69c4af80bc8143) (w 0x28544e486b10f6a 0x26541ac85450c22 0x170c4828097033e 0x60c44680a10576))) (q (q (w 0x8c38981550a76 0x21c480801911f2 0x25e47d8903027e 0x21c0b18d5911f5) (w 0x41c37f897e810f 0x21c29d88a9120a 0x25c01185c3133a 0x240c00c890111f2)) (q (w 0x25e2e188f6810f 0x21c00c80a191f2 0x16ec0cc8188810f 0x32c2618705015e) (w 0x6642158b308153 0x1c1429a80a302b6 0x4c66382210986 0x21c48180a90196)))))))) (q (q (q (q (q (q (q (w 0x170c47b89010046 0x42a043c01911f2 0x257c21c40a98aa2 0x3b440c880d0eae) (w 0x1d41d640af86d2 0x29406a81350f7a 0x2bc2c2843f0e26 0x3b4054830b02c6)) (q (w 0x21c1b4813f0216 0x1cc449407591f6 0x22a41b4855101d6 0x6447d808711f2) (w 0x1ce011890100ea 0x2ed41cb83930091 0x1d61b98fe5043a 0x2ec6c58917123e))) (q (q (w 0x4c00c8919065e 0x45a052c3691202 0x130c009832f1b16 0x1d448240a986d2) (w 0xcbc05d8d8b11fa 0x21c05280a906d2 0x1d648080730986 0xd1c20986190a29)) (q (w 0x1cec34b81452002 0x123458c8c891b2a 0x75417480d101aa 0xccc116806503a2) (w 0x1ee44b08aa51286 0x224c5d08a810f6e 0x1c0c13a802d0e26 0x3c01c80ff120a)))) (q (q (q (w 0x42c0b188fd170a 0x4fc1b482bb109e 0x15ec23780870306 0x8c26180f30a5e) (w 0xb6480807500e6 0x1a142ea8b4103f5 0x66c5c28d950856 0x130c29784870ce2)) (q (w 0xe24132808d040a 0x22a429781070382 0x21c3558075005a 0x8e01180731202) (w 0x8c47b855101b9 0x6600c88f911f6 0x21c3e9802311ed 0x15ec00d40238216))) (q (q (w 0x21c00c802306d2 0xae40b1401b9202 0x6c15d808706d2 0x24145f588a88037) (w 0x6448080230036 0xe9c5e281468033 0x24d200dc7b70e9e 0x1446140238362)) (q (w 0x1242f2402d919a 0x84418e40398bc6 0x19605a80188093 0x1ce50587b1038d) (w 0x226203ac0030e2d 0x2472043c019005e 0x24a2052c93d0012 0x249a054c9150012))))) (q (q (q (q (w 0x8a432d40af93d6 0x15747f140b5906e 0x1e9469d8a230fde 0x215c4c4885910c6) (w 0x33aa05ec0190d06 0x218c3ab8147007a 0xec0a5403d8d06 0x6201dcd7d036e)) (q (w 0x36447e40c78ba6 0xe6405e8d7c8197 0x23fc3ab81470196 0x1a0c43187a50bfe) (w 0x2f631b862f0032 0x22fc47b804311f5 0x1b7c00b8a5e8087 0x51c67583991afa))) (q (q (w 0x262443187a50eae 0x2f400c868310ae 0x218c3d285ff158a 0x5d200bc0190d06) (w 0x8c401dc03b0aba 0xe641ad82eb158a 0x1d6c38e80cb1e12 0x1d943ab87bf048a)) (q (w 0x262442c895510c6 0x19447f868310ae 0x6400b80e501aa 0xe6401d86e2817b) (w 0x3fcc43187650eae 0x1a0c42b89890c5e 0x2b143ad871d0032 0x2f43178ff30f1e)))) (q (q (q (w 0x19400b80e501aa 0x6434188571312 0x241400488f8802f 0x5e00c80170077) (w 0x1efc00b82af1a39 0x5e00c868310c6 0x123c029c0530045 0x6200bc019002e)) (q (w 0x5c1b282b70fbe 0xab42378042802f 0x10e00c80650cfe 0x3a4660803d0c59) (w 0x1efc00b804311ee 0x6433f88630eae 0x24482401791fe 0x5c021c019007b))) (q (q (w 0x5e00c80531206 0x6400480c71209 0x1961a5801880a7 0x31c03280590cd5) (w 0x3082029c01900a6 0x19607480470de2 0x18f410383970371 0x32e1cc8644817b)) (q (w 0xe4759863b079d 0x43ac80ca81ab 0x215c43187a50bfe 0x179a000c0190cfa) (w 0x1c7402380f5179e 0x400e866505a2 0x1d5c3c787410ece 0x1e942ff88571496)))))) (q (q (q (q (q (w 0x17400c867d10c6 0x600c867d10c6 0x1dcc3c787cf01a9 0xd942d3401d8e86) (w 0x3c245ec839b0aca 0x34447d8f130732 0x218c3df85db0002 0x19f442b89891496)) (q (w 0x308202ec48f0032 0x1d5c0238149007e 0x340442b8a4b10c6 0x1e942ff9057003a) (w 0x215c2478a4b10c6 0xfe2d880190cfa 0x1f1c2d989c50b89 0x3c242d885df05d6))) (q (q (w 0x1efc02e803f01ca 0x19f442c895510c6 0xfe00b80530032 0x2624525827b187d) (w 0x11e00c867d10ae 0x16c403290570039 0xfc074864d0002 0x1e943ab848f008e)) (q (w 0x19f442b8a4b10c6 0x23e2000c019002e 0x60008019134a 0x7647b807311f9) (w 0x23dc00e856f1e8d 0x19f442c895511f6 0xfcc05a403f8032 0xaec3188c130cb2)))) (q (q (q (w 0x1f4442f8845008f 0x1e94326907b0f1e 0xfc07487571dde 0x215c5258989017a) (w 0x17600c867d10c6 0x3fb403282f10e39 0x174032c1d70b62 0x3a4326907b0f1e)) (q (w 0x25543d28757007e 0x292c4c480bd10b2 0x6433e886310ae 0x17638f88f8807f) (w 0x11a01fc019007e 0x3bbc3c787d100ca 0xfc074864d20f6 0x292c4c48845017a))) (q (q (w 0x217c3ab87a512aa 0x19f4431885910ae 0x6400b80530002 0x6401e805c8003) (w 0x2f341318cea802f 0x21644e187570f7e 0x6433f88630f4a 0x3a40ec801701d2)) (q (w 0x240c00c8001002e 0x233c00488c28003 0xfe02c8912802f 0x11e2a684150b09) (w 0x31342b088910fd9 0x1cb40348041092e 0x9541d382af1b1a 0x49c51d80151d0a))))) (q (q (q (q (w 0x1d5c7ac8d0d16e2 0x258442b895f0f4a 0x218c3df8a8110b2 0x41b480190cfe) (w 0x1062d68018802b 0x5400c803b0002 0x547438018802b 0x27e2000c8a90002)) (q (w 0x34404d4015808e 0x14e1b48613033a 0x19600082f511f1 0x2a0a034c6931c41) (w 0xcb407b8a6500ee 0x31419140738002 0x33d402b86f31b3a 0x241968b2f026e))) (q (q (w 0x15e00084bf0032 0xaa03bc8f911fe 0x313c506808706ce 0xefc02d81690976) (w 0xe3c6b3860f07ae 0xc8c166867309a6 0x4dc01486f319ea 0x24000832d165e)) (q (w 0x6433d88630f4a 0xa603b892311f2 0xa601480651231 0xa2015c32d009d) (w 0xa647d88ff00ae 0x227a027c5171205 0x1041968079202e 0xa447d84c5000a)))) (q (q (q (w 0x13a020c0190002 0x19f442c896100d2 0x242c00c80290db2 0x6401480030082) (w 0x14c661889a8083 0x6433e885906d2 0x2c2c132802c809f 0x1e4027889f057e)) (q (w 0x1314002848f065a 0x640008003007e 0xb601488fb0082 0x10cc7d189c10481) (w 0x2cbc06c87ad056a 0xac2da8605065a 0x4014848f005a 0x59c061816a8057))) (q (q (w 0x330c44e402d8002 0x16f4262832d00f2 0xac011836911f6 0x400c8029091e) (w 0x64063803a8057 0x3362020c5db0056 0x95436083a704fa 0x641b48d0d1d0a)) (q (w 0x1e943df8dc51206 0x258443089c710c6 0x176c015867f10b2 0x10600c8041000a) (w 0xba027c0590b39 0x642ed802b0082 0x472020c8ff0057 0x3d6c1858e85008e))))))) (q (q (q (q (q (q (w 0x1efc1b485511a1a 0x215c525895f10c6 0x6433f8861138e 0x2a0444940418082) (w 0x218c3df832d00f2 0x13141b480190cfa 0x240c02088fb0002 0x10647c8019000a)) (q (w 0xac02080310b31 0x10404b82730032 0xc42d6891e80a7 0x6401580530082) (w 0xc402080a08063 0xb042e780aa8063 0x41c1cf83c50396 0x1f1416e8ce7090a))) (q (q (w 0x8545d38f0b13a6 0x372c3b18e0f02ba 0xb452881c90f16 0x15ec01784bb08c2) (w 0xcb400c80090056 0xae0188001026e 0x33c18f8211073d 0xb616f846919ea)) (q (w 0xf1c2a282031fa1 0xe6426d80f10c8a 0xcb400c867b10ae 0xac0148001026e) (w 0xf6a014c031091e 0x4dc196816901a2 0xbe00c80310002 0x2a425f81c100e5)))) (q (q (q (w 0x123c00080190056 0x12ec017402b8062 0xb7c6ff84d31226 0x218c3d28001059a) (w 0x6401880090cfa 0x5c1b3808906ce 0x6424780290056 0xc40008137065a)) (q (w 0x10c00c8ca70003 0x6472480008053 0x174c47d402b86d2 0xa601488f8805f) (w 0x6401480051205 0x30fc489402b8056 0xa4001802b00b2 0x600082bb0032))) (q (q (w 0x383a00cc1370f19 0x11fc1c0894118b2 0x448184bb08c2 0xae1a589028053) (w 0x131c3cd40298052 0xa448080318002 0x2cc539847c8053 0xea020c001064e)) (q (w 0x1a0c47d8005055a 0x240c23785b9003a 0x343b6401d8056 0xb5c593877b0057) (w 0x7600e89008087 0x10400e84b90085 0xbe405140438002 0x14e000809916ee))))) (q (q (q (q (w 0xb9c1de82970f99 0x7bc16b806708fa 0xa400086090436 0xa6481801d0086) (w 0x22fc05c84d50419 0x42a78b2709de 0x14c47d801311fe 0x7402188f90052)) (q (w 0x57c48240299206 0x240c01480438002 0x404181401d803a 0x23e2014c00105b6) (w 0x445f88fb057a 0x7bc29588a880a7 0x27a400c40578002 0x2445480198002))) (q (q (w 0x21fc34d405b91f2 0x13b40fa835909e6 0x128c53285210652 0x416b801d0a56) (w 0x404c201806c80cb 0x11c3608a0d120a 0x7d443f83590316 0x2994290832911fe)) (q (w 0xb5c019852b0946 0x292c4af885912c2 0x19fc43089c710ae 0x15c4548001003a) (w 0x192023c05b11f6 0x22a42bd846f1372 0x162c0a94047808e 0x1eac1b886db209e)))) (q (q (q (w 0x16e81e88f880af 0x8ec11f82910b49 0x1960008215064e 0x10423e80d100b5) (w 0x4052020c001064e 0x3eac31890070246 0x7434988ff00a6 0x215c4c481830066)) (q (w 0x1a0c020803b0002 0x48469f405b808e 0x23240299013200e 0x395c09183ab002e) (w 0x1efc019801d0576 0x271c42b898910c6 0x104341800110c2 0x102029c04700b6))) (q (q (w 0x740298047011e 0xb8a020c9010002 0x3a023c0010a5e 0x7bc033802900ca) (w 0x10459382d7071a 0xd6414540298002 0x416b81130602 0x104304802880a7)) (q (w 0x1f8401588f88053 0xae0008b2705ae 0x28bc2328443001d 0x120c089844b18f6) (w 0x15a459382d7071a 0xaa02dc0010082 0x10459382d7071a 0x15a015c0010052)))))) (q (q (q (q (q (w 0x1ee43de8943138e 0x22a462188bf142a 0x1c2402d80578d56 0x15ec01486ab0a3a) (w 0x7402080310056 0x2dc003405b8002 0x110c0308063027a 0xd64517897d0f02)) (q (w 0x5fc1808905023e 0x44c2258053039e 0x15c15d81830906 0xa416b846f133a) (w 0xc4593802b091e 0x16c00e80410cf2 0x311448240318002 0xa400e802b0576))) (q (q (w 0x742ac88fa803b 0x7600080410062 0x19a2014c75500dd 0xdb42ee83970f0e) (w 0x32b475c80d7030a 0x153c3678bbb0d8a 0xae00084570d26 0xdf2018c5c311f1)) (q (w 0xa43de8093128a 0x1062818b490576 0xc0a029c00105fd 0x4180405b8002) (w 0x1a6000830480c3 0x44a036c001060d 0x407c406f8002 0x1de000810080e7)))) (q (q (q (w 0x45203cc0010211 0x40f040878002 0x24e00082d68113 0x7d204cc00103c9) (w 0x40fc409b8002 0x28e00083488143 0xd4a055c0010699 0x41bb40b58002)) (q (w 0x2e60008b28816f 0xe0a05ec001045d 0x41de40c38002 0x31e00083d8818b) (w 0x14a2065c00107cd 0x416540cf8002 0x1e000800681ab 0x10d201bc001006d))) (q (q (w 0x422140d98002 0x386000844881bb 0x112a072c0010551 0x422940e98002) (w 0x3c6000846c81d7 0x12aa079c0010945 0x426440f58002 0x3e600083c081ef)) (q (w 0x138207dc00109b9 0x406d40ff8002 0x406000815e81b7 0x1472083c0010579) (w 0x416c41098002 0x44e00085268217 0x5fa08ac0011ad5 0x453941178002))))) (q (q (q (q (w 0xce00080328233 0xcda04ac0010129 0x4169411b8002 0x49600085528247) (w 0x15a2096c0010629 0x407e412f8002 0x4d6000832881fb 0x4120a0c001164d)) (q (w 0x44f441058002 0x51600081ba8287 0x43a0a4c0010a91 0x40a8410f8002) (w 0x53600081ee8297 0x113a0a8c00105cd 0x40f641538002 0x56e00086ac82af))) (q (q (w 0x79a0aec001064d 0x417b415f8002 0x59600086a082c7 0x19a0b3c0010d0d) (w 0x423e40678002 0x5ae000852082d3 0x1eca0b6c0010e31 0x4058416f8002)) (q (w 0x4c600081308163 0x2ca0b9c0010f81 0x43bd40b38002 0x5e6000875c82eb) (w 0x9220bdc00104ad 0x4047417f8002 0x1ee000807a811f 0x4ca0bbc00102ed)))) (q (q (q (w 0x12f405d40018002 0x7426680ba8267 0x22a404a89008303 0x61600e88f6812b) (w 0x243a0c3c4e51235 0x2a44924189807e 0x246c02c891e831b 0x22d402c88b8832b)) (q (w 0x24a402c8924832f 0x47c3df89bc8333 0x24c33f8bcd10c6 0x5a4068806706b2) (w 0x59c007419b82ba 0x59e0ae814d01e6 0xd6400e8533032d 0x676059816700ce))) (q (q (w 0xfc48485d71795 0x3c407e800e807f 0x3c60ae81690126 0x244408f80c70189) (w 0x19c1ac803f179a 0x3c40ae816901a2 0x7405981671156 0x243c0fe80ba807f)) (q (w 0xfe247801d007e 0x1640cd8a671171 0x59c0338359003a 0x9417640bb8166) (w 0x844063831d0f62 0x24c05d8939018a 0x5740b48067029a 0x74045819c804b))))))))) (q (q (q (q (q (q (q (q (w 0x22e05980f102ce 0x94045819b1201 0x8440628902804b 0x24c0ae814d0f9a) (w 0x22e012860900ce 0x5c40d7811d0751 0x10fc45f818f0c1a 0x203c3b08cd509d6)) (q (w 0xa34076830f0f6e 0x197c5f940bb8a06 0x3b64e18961166a 0xfc04580bb11f5) (w 0x5a4068806706b2 0xfe05980f102ba 0x9601f81330049 0x13a01fc1850062))) (q (q (w 0xcc00e85bd02fa 0xfc012806706b2 0x854149870a8117 0x534049816700e2) (w 0x612038c06702ba 0xcc499803f00be 0x1c445a80251236 0x28bc38540bb8116)) (q (w 0x5a404980e90292 0x22c05d893b02ba 0xc84101901e8177 0x68430c882f136e) (w 0x192c66f86b90d7a 0x3b451a882b10f2 0x167c61886c30a22 0x246c03888b50176)))) (q (q (q (w 0x24c00e808b1266 0x34403383590066 0xfc012815d02d2 0x940c04071830a) (w 0x534304806502ce 0x22e2045c07100ce 0x34447c80fb0af2 0xfc0c2802502d2)) (q (w 0x534033806502ce 0x1c4304808b1dfa 0x3b45f740bb82ba 0x3a648f88c30c62) (w 0x3a448281a3117d 0x61c04f88c881d3 0x1d2c2d780bb01d2 0x3c4101808b1dfa))) (q (q (w 0x19e430480650f9a 0x940c2803f00e2 0x5340198093003a 0x5740b480d100ce) (w 0x32c3d88116804b 0x26c051403f8126 0x329c0124065818a 0x19641f98ac280cf)) (q (w 0x2ee442282091826 0x1eec34c85650c8a 0x2a541a88bfd0f6a 0x1c631882bb0732) (w 0x123c01980671266 0xa4012408b804a 0x70c0bf87b08137 0x14d410188a1064a))))) (q (q (q (q (w 0x96c00b82270252 0xd64247809306d6 0xeac1c787850fbe 0x16433e88630f7e) (w 0xdfc01282bb003a 0x40cb809b031a 0x1efc3ab83ab071e 0x29433e886310c2)) (q (w 0xaec0c2848f003a 0x56a04dc08b004a 0x19609a816500ca 0x14143f388191619) (w 0x43c0a388cb0eae 0x1ec4050806901a2 0xcf468e8093023e 0x28541ac82bb0756))) (q (q (w 0x22d40c280290f7a 0x24e4045893b00ca 0x1cea034c0250136 0x18c12d80990ed6) (w 0xc94101822b044e 0xeac50a838f00d2 0x16e401487bd0f06 0x9415d81850126)) (q (w 0x22c49d8065116a 0x740cc809b1272 0x31439c40298116 0x1c043cc839d145e) (w 0x24e449d869f0052 0x5a014c08b0136 0xe3c0828a0d06de 0x4d45328001022e)))) (q (q (q (w 0x18e247806701e6 0x334468682ab0755 0x18c0cb818b06fe 0x19f443187bf0eae) (w 0x19c00e8025030a 0x37ec46540298052 0x3440bd82e480c7 0xa448040658126)) (q (w 0xfa021c0430053 0x366c0148141022a 0xfc06881850aae 0x19e1cc80290282) (w 0x10f47e68ce71ac5 0x12cc028804d0396 0x46c2c780cd171a 0x40b2812d001e))) (q (q (w 0x17dc53280f70982 0x19c49188af01e6 0x3404981010086 0xcc012803f0576) (w 0x22a201fc0290282 0xfc014870917fe 0xfc08188a8807f 0xcc210403f8052)) (q (w 0x10e48280250576 0x10c49180711251 0x10e012848f0066 0x404481804111f5) (w 0x940c2803f0086 0x298447f403f8052 0xfc7bd89030732 0x9415d80290282)))))) (q (q (q (q (q (w 0xfc77d89050066 0x622014c0290282 0x240c2e180910ba6 0xa447d88f9003a) (w 0x271c37088f6807f 0x154400e8c3d110e 0x10e01488fb11f2 0x36a026c01d1029)) (q (w 0x65c1a2804d01a2 0x7401f80430312 0xa447c88fb0aa2 0xd6408f8db4807f) (w 0x35140688061022e 0x23dc2e184570a06 0x23ec2a8803f0282 0xa447c8093003a))) (q (q (w 0x10142e18bd8807f 0x23e4019801d188a 0x10e01282bb0052 0xfc021804f0129) (w 0x241a01fc029003a 0x2984018404f9b7e 0x1ee451e867f1266 0x741cc804f152a)) (q (w 0xaec01f80290066 0x211403e404f804a 0x1acc1b689c312c2 0x1d3c3a983950722) (w 0x2dc458f8b7f12fa 0x3ba028c457024e 0x151413786e512a2 0x125420e8cd1177a)))) (q (q (q (w 0x250c4228a3b0926 0x1eec4af89c312c2 0x49c3da87b70f72 0xc2458c406788ae) (w 0x34341b68ac51912 0x28bc0338a151a3a 0x14407380d700ca 0x49c02680031266)) (q (w 0x13c0c481950062 0xa4019801d0576 0x76012803f027e 0x2412026c02911f1) (w 0x19c50a40438086 0x18405e8359145e 0x14406880e701ae 0xaec0a0803f0126))) (q (q (w 0x61400e80290062 0x23fc021804d004a 0x140c015401d8066 0x21c0ab805a804b) (w 0x1dc09c81168053 0x5740598029001e 0xaec0bb402b8126 0x1efc32283ab121a)) (q (w 0xe3c33e886310ae 0x4dc19082030002 0x942019c093026a 0x3ac036834f02be) (w 0xfe0b6800f00e6 0x28c021cb8d03fd 0x59408b80c500f2 0x13600e81350002))))) (q (q (q (q (w 0x240201fcbf1007d 0x55c036402f805e 0x13a028c00f009f 0x142027c00f010e) (w 0x44c02740518292 0x34408f80f8809f 0x3e40ab8b9e80cb 0xcbc0598149016e)) (q (w 0x3740a4806080cf 0x2b04555838f06b2 0x22fa034c0930d26 0x85408c407399fe) (w 0x19a045c32100ef 0x23e2048c8f90db2 0x24401740998056 0x40b2803e8123))) (q (q (w 0x1b64454803f8166 0x26e01788f9065e 0x23fc2ad86310221 0x4c09f88f718f2) (w 0x24401780990136 0x5d43b6409191f6 0x3e204cc4b90126 0x3564048409b826e)) (q (w 0x4dc0268708813f 0x1b6404f88b317fe 0xdc01780910026 0x242026c01d0122) (w 0x4c026892300e2 0xdc456402f805e 0xbe01788f8809b 0x54c0bc80b1001d)))) (q (q (q (w 0x24600e832d1256 0x84410a80c5009d 0x7447e404f82ba 0x153c0348072813f) (w 0x1ce47b85030d26 0x7449580251215 0x1b3c03289b0804b 0x153c36c84570a06)) (q (w 0x286205879480cb 0x1840ff86cb0289 0x50404980b7017a 0x7fa05dc01d0212) (w 0x2dc07c80bd1726 0x24c09f848f0db2 0x52065c01d0282 0x1fec41689c71a12))) (q (q (w 0x222444188870f7e 0x230403484f7175e 0x2840a0806508ee 0x33fc0128967080e) (w 0x19e4009802f0a9e 0x1d445a40158d26 0x24b4127892e804b 0x1c6c0114065803a)) (q (w 0x220c3fd8ab880d3 0x1d67b88da90416 0x28601780bf1205 0x123c0ae81a500d1) (w 0x243c3418857194e 0xbc2a785c30142 0x24407081a480d3 0x742a7892d1162))))))) (q (q (q (q (q (q (w 0x335c56d84508123 0x3e3c4b08989138e 0x1a0c42c885710c2 0x28630986930a9e) (w 0x1a401780911202 0x2fe00e8d808123 0x1841ac8c1b0ae9 0x232c06c806f0422)) (q (w 0x28467f809302ba 0x153c04880bf0c26 0x2460348693005e 0x2fe33d8a3f02dd) (w 0x33600e892d1162 0x24c0ac85190ae9 0x1b6445a8933026a 0x88c30980a108de))) (q (q (w 0x35e237854f019a 0x1ee00e807b1259 0x27e431b843f170d 0x259c01a840706ae) (w 0x1ec30987230576 0xbc2a7809101ae 0x243a03dc0690d26 0xc48540919d5e)) (q (w 0x24206bc01d125a 0x1ec06b86130142 0x1a6017854f00d2 0x22a44ce817902c5) (w 0x2ea03dc46f0cf2 0x10c05540918286 0xe3c60683590087 0x22cc05d808702a2)))) (q (q (q (w 0x153c24786d90122 0x267400e807b0026 0x1ee23786791206 0x1d43b282850379) (w 0x3dc46d487791112 0x20341c7811f0256 0x13c26a831d0642 0xcbc08588bf0126)) (q (w 0x55400e854f013e 0xbc034807b1206 0x2ff41c7815080eb 0xaec06588ff0c62) (w 0x123c03d813f00ea 0x1a4009802f0a9e 0x361c1af811c80eb 0x184c2a78235004e))) (q (q (w 0x184c4b3803511fe 0x1a4c009854f013e 0x9e034802f00ea 0x1d60138097005d) (w 0x1a4017832f00e5 0x1ca03dc075004e 0x1d403d80150326 0x23ec0178069004e)) (q (w 0x24c04580f8802b 0x641cc8666804f 0xbe00a86d9020e 0x1a60a5814f0965) (w 0x18c039c1051cf5 0x4dc09a8399121e 0x5425f86d90032 0x22ac08388a280c7))))) (q (q (q (q (w 0x187456f850d0a26 0x2cbc78e4075802a 0x11a409c8cf501ea 0x2cc09880e5001e) (w 0x1ee00e809302ba 0x5743d8802d001d 0x24ca016c0b30292 0x34c45b78545175e)) (q (w 0x12dc2438ded0232 0x1ed4487898908c2 0x144c27f85110c3e 0x29f457d83a709e6) (w 0x1a4c00a839906de 0x326c2c68054810f 0x1e4096800f1d8a 0x26c058811b018a))) (q (q (w 0x1b6425f813702ca 0x15647c8135002a 0x329c045ccbb00f5 0x22d433e88630f7e) (w 0x231a02ac055115a 0x18e431b88590b2a 0x19f41b7835f06da 0x18c0198a0d1bd2)) (q (w 0x4dc0008073071e 0x5436c84bf0032 0x3f1a00cc01d026a 0x22ac27d86390c6e) (w 0xbc56f8589070a 0x22c445a861300ea 0x15448188f90032 0x7fc0344019803a)))) (q (q (q (w 0x4b401f8b8d0b2e 0x59404d858f00f2 0x4c36c81370002 0x4bc08481410126) (w 0xbe00e8015097a 0xe3c09d8acb0439 0x300c101831d0642 0x22c44598631110a)) (q (w 0x5046c48903005e 0x4c47c84bd0126 0x6600e80150032 0x319c5b68ff30071) (w 0x21644aa86310b62 0x211442b89891496 0x240a017c67d10be 0x2404520828f0116))) (q (q (w 0x2b7c1a188f68067 0x2f546f485650c9e 0x26241cc8c3f197a 0x218c3df8d0910ae) (w 0x19f442c8961160e 0x329c019802b0d26 0xb4005805080ab 0x2bec1ac836f1196)) (q (w 0x1b640ae80b30732 0x7449686130d26 0x243c523807c8017 0x41c4e18961108a) (w 0xa3c46587b70f76 0x1a4c2038015010e 0x184c00582bb06ae 0xcc02a801d125a)))))) (q (q (q (q (q (w 0x240c38281088017 0x6a019c015097a 0xdbc5f980e312c2 0x74049890b118e) (w 0x1aac6218afa8037 0x6c1cc86130d26 0x1a4c36c802b00ce 0x24aa00dc1410066)) (q (w 0x2c00d801300e2 0x1742028c01d0032 0x2584422829d010a 0x295c3db87bb121a) (w 0x184c1ab8399051e 0x26402884070576 0x1a4c0a0801b001a 0x6400580130066))) (q (q (w 0x3f8c719400b91f2 0xbc3a489771fe6 0x1efc525898918ce 0x19433e886310ae) (w 0x2c24786310cf2 0x54c4d28024801b 0x18407280c1001e 0xc841c78a0d06b2)) (q (w 0x19e40ae8b2f063a 0x123c00680230126 0x2c61e8ca70016 0x3633e88571312) (w 0x335a00ccc410c85 0x73c1ac8045172e 0x19d409283af00c2 0x14bc0378047091a)))) (q (q (q (w 0x24aa00dc0150986 0x2c009890b00be 0xbe0068900804b 0x542e1810d1205) (w 0xce01781410016 0xcc3558c430439 0xe3c04f801b0032 0x354532813d01ba)) (q (w 0x1b642618029004e 0x24c005848f002a 0x1aac01781410026 0x5200cc01d0066) (w 0xba006c00d012a 0x5600e8033004a 0xd644aa8bd10155 0xe3c7d5821d1102))) (q (q (w 0x22146018203063a 0xbc0a080930c62 0x1d1a00dc0330c26 0x3400a801b17b6) (w 0x4c005848f0032 0x2c0b08033005e 0x2445c400b8066 0xdea006c00b115a)) (q (w 0x29943d0401587de 0x50c01480bd123e 0x2c0ae80930056 0x16401f81948033) (w 0x2c0ae800d0032 0x3c06787248033 0x299408b400f8232 0x24c01488a90286))))) (q (q (q (q (w 0xc0c4401b82ba 0x6600580190036 0x4c40278a2f0639 0x57404980a5123e) (w 0x1dc08b401b8016 0x960ae80930642 0xfe41c8882f0071 0x171c50687df04b2)) (q (w 0x1840e7835919d2 0x2f340688a3b00b6 0x319c00d8025023e 0x1efc4aa895f1496) (w 0x19f4431885910ae 0xac00c80650b62 0x12200dc09302ba 0x960ae8093073a))) (q (q (w 0x30a013c00b1209 0xc8418e811f1dd2 0x9406c800f042a 0xa400d86ab004e) (w 0x57404985db0b6e 0x306a00dc01d0032 0xd6406283a70422 0xae0ae809300f6)) (q (w 0x1b456283590465 0xb400881571632 0x5c0a48cc11a1a 0x319c015893d04da) (w 0x255452580b3083e 0x215c48f87bf0eae 0x16c4001886310b2 0x62402c89310cfe)))) (q (q (q (w 0x2c0ae80190036 0xbb40514003803a 0xc740258a2f02be 0x36400782150642) (w 0x940ae80930052 0xe0018900801f 0x16dc49b800f00b1 0x462008c01d0016)) (q (w 0x14c02d82ed0096 0x9c02c8a2f02be 0x445978321063a 0x24040ae80930006) (w 0x23f409188fe8007 0x3fc0b94011803a 0xc19780b50156 0x3c47b4017804a))) (q (q (w 0xc00985b7004e 0x350c055400f803a 0x1fc451a81cf10f2 0x24c09180d1015a) (w 0x1b0a00cc61308ae 0x1cdc041401b8e4e 0x379c035825d0112 0x1d8441088450322)) (q (w 0x21d443b83b10766 0x34435e847910f6 0x4459288bf1886 0x139c48188fd11fe) (w 0x11bc0138101002e 0xc1978013001e 0x23e2008c01d0126 0x310c77d85110036)))))))) (q (q (q (q (q (w 0x23ec04a8b25117e 0x240c00b832f001e 0xc33c80270202 0x379a001c01d0022) (w 0x184c5908749013a 0x1ddc56b8006801f 0x413c093855116e2 0x290a003c1830006)) (q (w 0x1fc39d8a0d054e 0x1f9c81e80d301be 0x1d5c82787bf119a 0x46001867f10c6) (w 0x4c38182211d59 0x240200bc003003a 0xc00e88a9011a 0x7e00f8c808037))) (q (q (w 0x96013800900b9 0x129c56d80210029 0x1d243098b211bce 0x21140b588b1001a) (w 0xd644aa89611496 0x1f7c42c885710be 0xaec01289030cfa 0x31200ac003003a)) (q (w 0x3409a816b0192 0x24c4818023000a 0xa2441e40098012 0xd7c4228655131e) (w 0x62c521885f0c26 0x2433f80cd1c92 0xaec33c88fb002a 0x6c001800b004e)))) (q (q (q (w 0x2fc481400991ee 0xc01e88a900ba 0x2600480950016 0xc00e80370151) (w 0x14008400d8016 0x215c4af80af000e 0x1a0c00688630eae 0x23c00640058012)) (q (w 0x1600480050006 0x9c48081011205 0x3c0534007800a 0x344482784a70242) (w 0x2a944a18845138e 0x1ef44af8a4b12aa 0x1ed43db87b90f76 0xc3098037006a))) (q (q (w 0x504030400d803a 0x1bc50a83590126 0x240401b8057001a 0x1400388fd11f6) (w 0xc004813f0576 0x5045bb4005803a 0x166c02e40079206 0x1c48289031202)) (q (w 0xea003c00b000a 0x241400b8901011e 0x2c0048005000e 0x11bc002c8f70006) (w 0x9c02c8900800f 0x1e40214007800e 0x40b2809b018a 0x22e41988bff0e12))))) (q (q (q (q (w 0x1c2478929006e 0x6005801d0006 0x1840e78359003d 0xc0a08093016e) (w 0x2d40ff80aa8013 0x4ec06e80c7171a 0x233c0048149021e 0x5047bd890303a6)) (q (w 0x4c49889370002 0x2c00e8003000e 0x2604080028003 0x2424780371151) (w 0x1c47d801d0006 0x50477d40098002 0x600380010012 0x351408f80d1022d))) (q (q (w 0x115c19885511b42 0x4018850311f2 0x23ec004c005000e 0x245c24c88b08017) (w 0x7400580011242 0x74026400d800a 0x50400c400f8006 0x1c00080310a06)) (q (w 0x23ec000800f000a 0x22ca005c00b001a 0x2c49180090082 0x1c00080310026) (w 0x2e2000c0050006 0x4c11080270e06 0x740018001000e 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h32 h36 h44 h52 h56 h58 h59 h64 h79 h91 h100 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3969 u36 36) u79 79) u100 100)
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2753221 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3724,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z934 u81 81),(R u101 Z1932 101),(R Z2646 u123 123)⟩,⟨⟨(R Z193 u100 100),Z3882,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u21 Z1133 21),Z2152,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z495,(R (R Z4111 u36 36) u100 100),Z495,Z495⟩,(R Z1337 u122 122),Z2340,Z3293⟩,⟨(R (R Z670 u69 69) u79 79),Z1543,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3512⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3778,(R u1 Z45 1),(R u1 Z45 1)⟩,Z989,(R u37 Z1971 37),(R Z2778 u53 53)⟩,⟨⟨(R Z378 u16 16),Z3917,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u85 Z1171 85),Z2203,(R u121 Z3137 121)⟩,⟨⟨(R u15 Z513 15),Z4133,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R u91 Z1391 91) u123 123),Z2358,Z3328⟩,⟨Z718,(R u32 Z1608 32),Z2480,Z3568⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3827,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1040,(R u56 Z2025 56),Z2849⟩,⟨⟨(R u65 Z434 65),Z3950,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1214,Z2259,Z3187⟩,⟨Z567,(R u21 Z1455 21),Z2377,Z3408⟩,⟨Z816,(R (R Z1759 u97 97) u100 100),Z2560,Z3620⟩⟩,⟨⟨⟨Z149,Z3863,Z149,Z149⟩,(R u21 Z1085 21),(R u121 Z2093 121),(R u57 Z2925 57)⟩,⟨⟨Z471,Z4032,Z471,Z471⟩,(R u121 Z1280 121),(R u37 Z2290 37),(R (R Z3234 u59 59) u64 64)⟩,⟨Z611,Z1507,(R u15 Z2400 15),Z3458⟩,⟨(R Z904 u17 17),(R u37 Z1879 37),Z2613,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3749,(R u65 Z19 65),(R u65 Z19 65)⟩,Z946,(R u101 Z1937 101),Z2688⟩,⟨⟨Z287,Z3886,Z287,Z287⟩,(R u21 Z1144 21),(R Z2167 u122 122),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z499,Z4115,Z499,Z499⟩,(R u91 Z1368 91),Z2344,(R (R Z3314 u96 96) u120 120)⟩,⟨Z689,(R Z1547 u96 96),Z2462,Z3519⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3784,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1013 u28 28) u52 52),(R u101 Z1985 101),Z2799⟩,⟨⟨Z396,(R (R Z3928 u36 36) u100 100),Z396,Z396⟩,Z1188,Z2211,(R Z3155 u117 117)⟩,⟨⟨Z521,Z4140,Z521,Z521⟩,(R u91 Z1423 91),Z2365,Z3339⟩,⟨Z722,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2485,Z3591⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3831,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2046,(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u65 Z443 65),Z3954,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1233 u96 96) u120 120),Z2268,Z3198⟩,⟨(R (R Z589 u28 28) u44 44),(R u85 Z1475 85),Z2385,Z3417⟩,⟨(R (R Z826 u79 79) u96 96),Z1782,(R (R Z2567 u52 52) u58 58),Z3641⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3870,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1106 85),(R u121 Z2106 121),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z475,Z4040,Z475,Z475⟩,Z1296,(R u101 Z2311 101),Z3245⟩,⟨Z615,(R u32 Z1513 32),Z2411,Z3489⟩,⟨Z921,(R u101 Z1895 101),(R (R Z2619 u52 52) u59 59),Z3696⟩⟩⟩,⟨⟨⟨⟨Z35,Z3760,Z35,Z35⟩,(R u91 Z967 91),Z1957,Z2753⟩,⟨⟨Z293,Z3901,Z293,Z293⟩,(R u85 Z1157 85),(R (R Z2191 u44 44) u59 59),Z3105⟩,⟨⟨Z503,Z4122,Z503,Z503⟩,(R u91 Z1373 91),Z2348,Z3318⟩,⟨(R Z697 u16 16),(R u32 (R u15 Z1556 15) 32),Z2467,Z3525⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3792,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1020,(R u101 Z1995 101),(R u56 Z2811 56)⟩,⟨⟨Z403,Z3932,Z403,Z403⟩,(R u32 Z1193 32),(R Z2220 u123 123),Z3168⟩,⟨⟨Z542,Z4147,Z542,Z542⟩,(R u91 Z1430 91),Z2369,Z3353⟩,⟨(R u15 Z741 15),Z1729,(R u57 Z2490 57),Z3604⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3837,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2062 u100 100) u120 120),(R u56 Z2869 56)⟩,⟨⟨Z459,Z4017,Z459,Z459⟩,(R u57 Z1245 57),(R Z2274 u100 100),(R Z3206 u122 122)⟩,⟨Z597,(R u85 Z1488 85),(R u15 Z2389 15),Z3434⟩,⟨Z894,(R (R Z1788 u33 33) u36 36),Z2586,Z3649⟩⟩,⟨⟨⟨Z175,Z3874,Z175,Z175⟩,(R u85 Z1110 85),Z2135,(R u121 Z2942 121)⟩,⟨⟨Z479,Z4047,Z479,Z479⟩,(R (R Z1312 u28 28) u58 58),Z2325,Z3252⟩,⟨(R u15 Z621 15),Z1517,Z2420,Z3496⟩,⟨Z925,(R u37 Z1907 37),Z2627,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3764,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u91 Z980 91),(R u37 Z1961 37),(R u56 Z2767 56)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z3909,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u85 Z1167 85),Z2197,(R u57 Z3117 57)⟩,⟨⟨Z507,Z4126,Z507,Z507⟩,(R u91 Z1381 91),Z2353,Z3322⟩,⟨Z709,(R u32 (R u15 Z1563 15) 32),Z2472,Z3560⟩⟩,⟨⟨⟨Z88,Z3820,Z88,Z88⟩,Z1036,(R u101 Z1999 101),(R u56 Z2815 56)⟩,⟨⟨(R u1 Z408 1),Z3939,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1199 32),Z2252,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u91 Z554 91),Z4165,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1440,Z2373,Z3385⟩,⟨(R (R u15 Z747 15) u16 16),Z1755,Z2541,Z3616⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1080 21),(R u57 Z2070 57),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z465,Z4025,Z465,Z465⟩,(R u121 Z1268 121),(R u37 Z2281 37),Z3211⟩,⟨Z604,Z1500,Z2394,Z3445⟩,⟨Z899,(R (R Z1813 u97 97) u100 100),(R Z2592 u122 122),Z3665⟩⟩,⟨⟨⟨Z184,Z3878,Z184,Z184⟩,Z1129,(R Z2142 u58 58),Z3052⟩,⟨⟨Z488,(R (R Z4104 u36 36) u100 100),Z488,Z488⟩,Z1326,Z2333,(R Z3260 u123 123)⟩,⟨Z651,Z1525,(R Z2434 u79 79),Z3506⟩,⟨Z929,(R u37 Z1911 37),(R Z2641 u123 123),Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3742,(R u1 Z5 1),(R u1 Z5 1)⟩,Z936,(R u101 Z1933 101),Z2675⟩,⟨⟨(R Z270 u5 5),Z3883,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1140 21),Z2156,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z496,(R (R Z4112 u36 36) u100 100),Z496,Z496⟩,(R Z1338 u122 122),Z2341,Z3296⟩,⟨Z671,Z1544,(R (R Z2459 u16 16) u64 64),Z3514⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3780,(R u65 Z62 65),(R u65 Z62 65)⟩,Z990,(R u37 Z1972 37),Z2796⟩,⟨⟨Z384,Z3918,Z384,Z384⟩,Z1180,Z2205,(R u121 Z3138 121)⟩,⟨⟨Z516,Z4134,Z516,Z516⟩,(R (R u91 Z1392 91) u123 123),Z2359,Z3331⟩,⟨Z719,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2482,Z3569⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3828,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1041,Z2026,Z2850⟩,⟨⟨(R u65 Z437 65),Z3951,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1220,Z2261,Z3188⟩,⟨(R (R Z586 u16 16) u28 28),(R u21 Z1456 21),Z2379,Z3410⟩,⟨Z818,(R (R Z1760 u97 97) u100 100),(R (R Z2562 u52 52) u58 58),Z3632⟩⟩,⟨⟨⟨Z155,Z3864,Z155,Z155⟩,Z1102,(R u121 Z2096 121),(R u57 Z2926 57)⟩,⟨⟨Z472,Z4033,Z472,Z472⟩,Z1288,(R u37 Z2291 37),(R (R Z3236 u59 59) u64 64)⟩,⟨Z612,Z1510,(R u15 Z2401 15),Z3460⟩,⟨(R Z906 u17 17),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2615 u52 52) u59 59),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z957 u17 17) u27 27),(R u101 Z1938 101),(R (R Z2694 u100 100) u120 120)⟩,⟨⟨Z288,Z3895,Z288,Z288⟩,(R u21 Z1145 21),(R Z2168 u122 122),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z500,Z4116,Z500,Z500⟩,(R u91 Z1369 91),Z2345,(R (R Z3315 u96 96) u120 120)⟩,⟨Z690,(R Z1548 u96 96),Z2464,Z3521⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3786,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1014 u28 28) u52 52),(R u101 Z1986 101),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z400,Z3929,Z400,Z400⟩,(R u56 Z1189 56),Z2214,Z3158⟩,⟨⟨(R u15 Z525 15),Z4141,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u91 Z1424 91),Z2366,Z3341⟩,⟨Z723,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2486,Z3598⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3832,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1060 85),Z2052,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R u65 Z447 65),Z3958,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1234 u96 96) u120 120),(R Z2270 u100 100),Z3200⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u85 Z1481 85),(R u15 Z2386 15),Z3418⟩,⟨(R (R Z827 u79 79) u96 96),Z1784,Z2579,Z3642⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3871,(R Z165 u36 36),(R Z165 u36 36)⟩,(R u85 Z1107 85),(R u121 Z2109 121),(R u121 Z2939 121)⟩,⟨⟨Z476,Z4041,Z476,Z476⟩,Z1305,(R u101 Z2316 101),Z3246⟩,⟨Z616,(R u32 Z1514 32),Z2413,Z3491⟩,⟨Z922,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2623,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3761,(R u1 Z36 1),(R u1 Z36 1)⟩,Z969,Z1958,(R u56 Z2764 56)⟩,⟨⟨(R Z298 u69 69),(R (R Z3906 u36 36) u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1158 85),(R (R Z2193 u44 44) u59 59),(R u57 Z3106 57)⟩,⟨⟨Z504,Z4123,Z504,Z504⟩,(R u91 Z1375 91),Z2349,Z3319⟩,⟨Z698,(R u32 Z1557 32),Z2468,Z3528⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3814,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1022,(R u101 Z1996 101),(R u56 Z2812 56)⟩,⟨⟨Z404,Z3933,Z404,Z404⟩,Z1194,(R Z2221 u123 123),Z3178⟩,⟨⟨(R u91 Z546 91),Z4151,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1434,Z2370,Z3359⟩,⟨(R u15 Z742 15),Z1732,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3840,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1076,(R (R Z2063 u100 100) u120 120),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z460,(R (R Z4022 u36 36) u100 100),Z460,Z460⟩,(R u57 Z1254 57),(R Z2275 u100 100),(R Z3207 u122 122)⟩,⟨Z598,(R u85 Z1490 85),Z2390,Z3436⟩,⟨Z896,Z1808,(R Z2588 u122 122),Z3651⟩⟩,⟨⟨⟨Z178,Z3875,Z178,Z178⟩,(R u85 Z1111 85),(R (R Z2138 u44 44) u58 58),(R u121 Z2943 121)⟩,⟨⟨Z480,Z4048,Z480,Z480⟩,(R Z1313 u58 58),Z2329,Z3257⟩,⟨(R u15 Z622 15),Z1518,Z2425,Z3500⟩,⟨Z926,(R u37 Z1908 37),Z2630,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3773,(R u1 Z42 1),(R u1 Z42 1)⟩,Z981,(R u37 Z1962 37),(R u56 Z2768 56)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3910,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1168 85),Z2198,(R u57 Z3118 57)⟩,⟨⟨Z509,Z4130,Z509,Z509⟩,(R u91 Z1384 91),Z2354,Z3323⟩,⟨Z710,(R u91 Z1592 91),Z2473,Z3563⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1037,(R u101 Z2000 101),Z2823⟩,⟨⟨(R u1 Z414 1),Z3943,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u56 (R u32 Z1200 32) 56),Z2253,(R Z3183 u58 58)⟩,⟨⟨(R u91 Z558 91),Z4166,(R u91 Z558 91),(R u91 Z558 91)⟩,(R Z1446 u96 96),Z2374,Z3388⟩,⟨(R (R u15 Z748 15) u16 16),Z1756,Z2547,Z3617⟩⟩,⟨⟨⟨Z139,Z3860,Z139,Z139⟩,(R u21 Z1081 21),(R u57 Z2074 57),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z466,Z4026,Z466,Z466⟩,(R u121 Z1271 121),(R u37 Z2284 37),Z3231⟩,⟨Z607,(R u32 Z1501 32),(R u15 Z2395 15),Z3447⟩,⟨Z900,(R (R Z1814 u97 97) u100 100),Z2594,Z3666⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3879,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u21 Z1130 21),(R (R Z2143 u44 44) u58 58),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z489,(R (R Z4105 u36 36) u100 100),Z489,Z489⟩,Z1328,Z2335,(R Z3262 u123 123)⟩,⟨(R (R Z665 u69 69) u79 79),Z1532,Z2435,Z3508⟩,⟨(R Z930 u81 81),(R u37 Z1912 37),(R Z2642 u123 123),Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3746,(R u1 Z9 1),(R u1 Z9 1)⟩,Z942,(R u101 Z1934 101),Z2677⟩,⟨⟨Z284,Z3884,Z284,Z284⟩,(R u21 Z1141 21),(R Z2164 u122 122),Z3096⟩,⟨⟨Z497,(R (R Z4113 u36 36) u100 100),Z497,Z497⟩,(R Z1339 u122 122),Z2342,Z3302⟩,⟨Z677,Z1545,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3515⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3782,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1010 u28 28),(R u37 Z1974 37),Z2797⟩,⟨⟨Z388,Z3922,Z388,Z388⟩,Z1182,Z2207,(R u121 Z3143 121)⟩,⟨⟨(R u15 Z517 15),Z4138,(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R u91 Z1393 91) u123 123),Z2361,Z3333⟩,⟨Z720,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2483,Z3570⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3829,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1044 21),(R u56 Z2031 56),Z2851⟩,⟨⟨(R u65 Z440 65),Z3952,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1230 u96 96) u120 120),Z2262,Z3192⟩,⟨(R (R Z587 u16 16) u44 44),(R u21 Z1458 21),Z2382,Z3412⟩,⟨Z821,(R (R Z1761 u97 97) u100 100),(R (R Z2563 u52 52) u58 58),Z3635⟩⟩,⟨⟨⟨Z158,Z3866,Z158,Z158⟩,(R u85 Z1103 85),(R u121 Z2100 121),(R u57 Z2927 57)⟩,⟨⟨Z473,(R (R Z4038 u36 36) u100 100),Z473,Z473⟩,Z1293,(R u101 Z2304 101),Z3239⟩,⟨Z613,(R u32 Z1511 32),(R u15 Z2402 15),Z3467⟩,⟨(R Z908 u17 17),(R u101 Z1889 101),(R (R Z2616 u52 52) u59 59),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z960 u17 17) u27 27),(R u101 Z1939 101),(R (R Z2696 u100 100) u120 120)⟩,⟨⟨Z290,Z3896,Z290,Z290⟩,Z1154,(R Z2169 u122 122),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z501,Z4117,Z501,Z501⟩,(R u91 Z1370 91),Z2346,(R (R Z3316 u96 96) u120 120)⟩,⟨(R Z692 u16 16),(R Z1550 u96 96),Z2465,Z3522⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3787,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z1987 101),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z401,Z3930,Z401,Z401⟩,(R u32 Z1190 32),(R Z2217 u123 123),Z3166⟩,⟨⟨(R u15 Z530 15),Z4145,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u91 Z1428 91),Z2367,Z3351⟩,⟨(R u15 Z736 15),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2487,Z3599⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3833,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1062 85),(R (R Z2058 u100 100) u120 120),(R u56 Z2862 56)⟩,⟨⟨(R u65 Z450 65),Z3959,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1235,(R Z2271 u100 100),Z3204⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u85 Z1482 85),Z2387,Z3432⟩,⟨(R (R Z828 u79 79) u96 96),Z1785,Z2580,Z3644⟩⟩,⟨⟨⟨Z172,Z3872,Z172,Z172⟩,(R u85 Z1108 85),(R Z2112 u97 97),(R u121 Z2940 121)⟩,⟨⟨Z477,Z4042,Z477,Z477⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2320 101),Z3247⟩,⟨Z617,(R u32 Z1515 32),Z2414,Z3493⟩,⟨Z923,Z1905,Z2624,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3762,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u91 Z970 91),(R u37 Z1959 37),(R u56 Z2765 56)⟩,⟨⟨(R u15 Z308 15),Z3907,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u85 Z1159 85),(R (R Z2194 u44 44) u59 59),(R u57 Z3111 57)⟩,⟨⟨Z505,Z4124,Z505,Z505⟩,(R u91 Z1378 91),Z2351,Z3320⟩,⟨Z699,(R u32 (R u15 Z1561 15) 32),Z2469,Z3543⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3816,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1023,(R u101 Z1997 101),(R u56 Z2813 56)⟩,⟨⟨Z405,Z3937,Z405,Z405⟩,(R u32 Z1196 32),(R Z2222 u123 123),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z547,Z4152,Z547,Z547⟩,Z1435,Z2371,Z3372⟩,⟨(R u15 Z743 15),(R (R Z1734 u33 33) u36 36),(R u121 Z2516 121),Z3614⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1077 21),Z2064,(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z462,Z4023,Z462,Z462⟩,(R (R Z1256 u17 17) u27 27),Z2276,(R Z3209 u122 122)⟩,⟨Z600,(R u85 Z1493 85),(R u15 Z2391 15),Z3437⟩,⟨Z897,Z1810,(R Z2589 u122 122),Z3661⟩⟩,⟨⟨⟨Z179,Z3876,Z179,Z179⟩,(R u85 Z1112 85),(R (R Z2140 u44 44) u58 58),(R u121 Z2944 121)⟩,⟨⟨Z484,Z4049,Z484,Z484⟩,(R (R Z1314 u28 28) u58 58),Z2330,(R Z3258 u123 123)⟩,⟨(R Z643 u5 5),Z1519,(R Z2430 u79 79),Z3501⟩,⟨Z927,(R u37 Z1909 37),Z2636,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3775,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u91 Z982 91),(R u37 Z1969 37),Z2770⟩,⟨⟨Z360,Z3911,Z360,Z360⟩,(R u85 Z1169 85),Z2200,(R Z3129 u53 53)⟩,⟨⟨Z510,Z4131,Z510,Z510⟩,(R (R u91 Z1389 91) u123 123),Z2355,Z3325⟩,⟨Z712,(R u91 Z1597 91),Z2474,Z3564⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3825,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1038,Z2011,Z2824⟩,⟨⟨(R u1 Z420 1),Z3944,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u56 Z1201 56),Z2255,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z560 u79 79),Z4167,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u21 Z1449 21),Z2375,Z3390⟩,⟨(R (R u15 Z749 15) u16 16),Z1757,Z2548,Z3618⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,(R u21 Z1082 21),(R u57 Z2076 57),(R u57 Z2923 57)⟩,⟨⟨Z469,Z4027,Z469,Z469⟩,(R u121 (R u91 Z1274 91) 121),(R u37 Z2285 37),(R (R Z3232 u59 59) u64 64)⟩,⟨Z609,(R u32 Z1503 32),(R u15 Z2398 15),Z3449⟩,⟨Z901,(R u37 Z1873 37),Z2606,Z3668⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3880,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 Z1131 21),Z2144,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z491,(R (R Z4106 u36 36) u100 100),Z491,Z491⟩,Z1331,Z2336,(R Z3263 u123 123)⟩,⟨(R (R Z666 u69 69) u79 79),Z1533,Z2437,Z3509⟩,⟨(R Z931 u81 81),(R u37 Z1913 37),(R Z2644 u123 123),Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3747,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z943,(R u101 Z1936 101),Z2682⟩,⟨⟨Z285,Z3885,Z285,Z285⟩,(R u21 Z1142 21),(R Z2166 u122 122),Z3097⟩,⟨⟨Z498,Z4114,Z498,Z498⟩,(R Z1340 u122 122),Z2343,(R (R Z3312 u96 96) u120 120)⟩,⟨Z678,Z1546,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3517⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3783,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1011 u28 28) u52 52),Z1983,Z2798⟩,⟨⟨Z391,Z3923,Z391,Z391⟩,(R u32 Z1187 32),Z2209,(R u121 Z3144 121)⟩,⟨⟨(R u15 Z519 15),Z4139,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u91 Z1422 91),Z2362,Z3337⟩,⟨Z721,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2484,Z3589⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3830,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1050 21),(R Z2033 u36 36),Z2852⟩,⟨⟨(R u65 Z441 65),Z3953,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1232 u96 96) u120 120),Z2265,Z3193⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1470,Z2383,Z3415⟩,⟨(R (R Z824 u79 79) u96 96),Z1765,(R (R Z2565 u52 52) u58 58),Z3639⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3868,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1104 85),(R u121 Z2102 121),(R u57 Z2928 57)⟩,⟨⟨Z474,Z4039,Z474,Z474⟩,Z1294,(R u101 Z2310 101),Z3241⟩,⟨Z614,(R u32 Z1512 32),Z2409,Z3488⟩,⟨Z920,(R u101 Z1891 101),(R (R Z2618 u52 52) u59 59),Z3694⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3759,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R Z962 u17 17) u27 27),(R u101 Z1941 101),(R (R Z2699 u100 100) u120 120)⟩,⟨⟨Z291,Z3900,Z291,Z291⟩,(R u85 Z1156 85),Z2170,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z502,Z4121,Z502,Z502⟩,(R u91 Z1372 91),Z2347,Z3317⟩,⟨(R Z694 u16 16),Z1553,Z2466,Z3524⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3789,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1017,(R u101 Z1988 101),Z2806⟩,⟨⟨Z402,Z3931,Z402,Z402⟩,(R u56 (R u32 Z1191 32) 56),(R Z2219 u123 123),Z3167⟩,⟨⟨(R u91 Z541 91),Z4146,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u91 Z1429 91),Z2368,Z3352⟩,⟨(R u15 Z740 15),Z1712,Z2488,Z3602⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3835,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1066 85),(R (R Z2060 u100 100) u120 120),(R u56 Z2863 56)⟩,⟨⟨Z455,Z3960,Z455,Z455⟩,(R u57 Z1242 57),(R Z2273 u100 100),(R Z3205 u122 122)⟩,⟨Z592,(R u85 Z1487 85),Z2388,Z3433⟩,⟨Z883,(R (R Z1787 u33 33) u36 36),Z2583,Z3645⟩⟩,⟨⟨⟨Z173,Z3873,Z173,Z173⟩,(R u85 Z1109 85),Z2117,(R u121 Z2941 121)⟩,⟨⟨Z478,Z4043,Z478,Z478⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2322 101),Z3251⟩,⟨(R u15 Z619 15),(R u32 Z1516 32),Z2416,Z3495⟩,⟨Z924,(R u37 Z1906 37),Z2626,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u91 Z971 91),(R u37 Z1960 37),(R u56 Z2766 56)⟩,⟨⟨(R Z323 u5 5),Z3908,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1166 85),(R (R Z2195 u44 44) u59 59),(R u57 Z3112 57)⟩,⟨⟨Z506,Z4125,Z506,Z506⟩,(R u91 Z1379 91),Z2352,Z3321⟩,⟨Z700,(R u32 Z1562 32),Z2471,Z3557⟩⟩,⟨⟨⟨Z87,Z3817,Z87,Z87⟩,Z1025,(R u101 Z1998 101),(R u56 Z2814 56)⟩,⟨⟨Z406,Z3938,Z406,Z406⟩,(R u56 (R u32 Z1197 32) 56),Z2250,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u91 Z548 91),Z4153,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1436,Z2372,Z3375⟩,⟨(R (R u15 Z745 15) u16 16),(R (R Z1735 u33 33) u36 36),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3615⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1078 21),(R u57 Z2067 57),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z463,Z4024,Z463,Z463⟩,(R u121 (R u91 Z1265 91) 121),(R u37 Z2278 37),(R Z3210 u122 122)⟩,⟨Z603,Z1496,(R u15 Z2392 15),Z3439⟩,⟨Z898,Z1811,(R Z2591 u122 122),Z3663⟩⟩,⟨⟨⟨Z181,Z3877,Z181,Z181⟩,Z1128,(R (R Z2141 u44 44) u58 58),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z486,(R (R Z4103 u36 36) u100 100),Z486,Z486⟩,Z1325,Z2332,(R Z3259 u123 123)⟩,⟨Z650,Z1520,(R Z2432 u79 79),Z3505⟩,⟨Z928,(R u37 Z1910 37),Z2639,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3776,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z985 u81 81),(R u37 Z1970 37),Z2771⟩,⟨⟨(R Z377 u16 16),Z3916,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u85 Z1170 85),Z2201,(R u121 Z3132 121)⟩,⟨⟨Z512,Z4132,Z512,Z512⟩,(R (R u91 Z1390 91) u123 123),Z2356,Z3327⟩,⟨Z717,(R (R Z1603 u79 79) u96 96),Z2479,Z3566⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1039,(R u56 Z2019 56),(R Z2832 u53 53)⟩,⟨⟨Z429,(R (R Z3949 u36 36) u100 100),Z429,Z429⟩,(R u56 (R u32 Z1202 32) 56),Z2256,Z3186⟩,⟨Z565,(R u21 Z1452 21),Z2376,Z3399⟩,⟨Z814,Z1758,Z2551,Z3619⟩⟩,⟨⟨⟨Z146,Z3862,Z146,Z146⟩,(R u21 Z1083 21),(R u57 Z2080 57),(R u57 Z2924 57)⟩,⟨⟨Z470,Z4031,Z470,Z470⟩,(R u121 (R u91 Z1277 91) 121),(R u37 Z2287 37),(R (R Z3233 u59 59) u64 64)⟩,⟨Z610,(R u32 Z1504 32),Z2399,Z3452⟩,⟨Z903,(R u37 Z1875 37),Z2610,Z3670⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3881,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u21 Z1132 21),Z2145,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z492,(R (R Z4107 u36 36) u100 100),Z492,Z492⟩,(R Z1336 u122 122),Z2339,Z3291⟩,⟨(R (R Z668 u69 69) u79 79),Z1536,(R (R Z2456 u44 44) u64 64),Z3510⟩,⟨(R Z932 u81 81),(R u37 Z1914 37),(R Z2645 u123 123),Z3722⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
