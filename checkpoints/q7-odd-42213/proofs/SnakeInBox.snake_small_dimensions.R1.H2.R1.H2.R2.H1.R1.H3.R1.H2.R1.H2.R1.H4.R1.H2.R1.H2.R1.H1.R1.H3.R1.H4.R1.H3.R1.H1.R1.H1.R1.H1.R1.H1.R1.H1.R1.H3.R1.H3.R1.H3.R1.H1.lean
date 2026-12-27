import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2749861 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 101716705222821) (lf 15101206733) (lf 3514795)) (node (lf 112710479126669) (lf 12550840499) (lf 68725987057741) (lf 3375445)) (node (lf 1237015) (lf 68723570810909) (lf 15504023779) (lf 17046929436)) (node (lf 121508719763613) (lf 8486466157489704943750) (lf 1007699) (lf 2031723))) (node (node (lf 4630683653) (lf 1053944579064430754) (lf 14295916691) (lf 3440925)) (node (lf 7674638256168252850312) (lf 846777897163571348) (lf 123709890863261) (lf 3440993)) (node (lf 47832446984199) (lf 4228309039) (lf 130857387475110) (lf 1925283)) (node (lf 123156108116112) (lf 1794253) (lf 2056315) (lf 123156108116112))) (node (node (lf 10134560903) (lf 15906218125) (lf 117112082825364) (lf 3424565)) (node (lf 46731190509587) (lf 855784546461073558) (lf 52232641437727) (lf 3219847)) (node (lf 1261021641035644936) (lf 565315) (lf 15906676941) (lf 138550545711156)) (node (lf 125906229502117) (lf 14027432133) (lf 1153060609606910172) (lf 125906229502117))) (node (node (lf 11342520455) (lf 3288702993) (lf 6376087635) (lf 3178821)) (node (lf 117108257235091) (lf 12819341499) (lf 193520556818524) (lf 123155503644696)) (node (lf 1269787) (lf 15369543813) (lf 140203773452463) (lf 16644735060)) (node (lf 127005875314855) (lf 14027448519) (lf 141304358969569) (lf 127005875314855)))) (node (node (node (lf 1204359) (lf 828759099802173604) (lf 1843409) (lf 3178765)) (node (lf 43432789794823) (lf 12550824083) (lf 105181121531399715726917660) (lf 3539285)) (node (lf 17044108140551) (lf 103915996946589) (lf 129757741859012) (lf 15301640222)) (node (lf 8117414157133615890572) (lf 14027366537) (lf 2056419) (lf 2081003))) (node (node (lf 11074117765) (lf 7315267629) (lf 8043744303020015894674) (lf 3490079)) (node (lf 10134659219) (lf 1499191) (lf 139103053717661) (lf 3359079)) (node (lf 118207768879239) (lf 140200551866551) (lf 876643) (lf 2080931)) (node (lf 1466531) (lf 1794243) (lf 16980599003) (lf 1466531))) (node (node (lf 11208417415) (lf 12819243183) (lf 1540282755446358038) (lf 3408183)) (node (lf 46731190542357) (lf 101717107875993) (lf 140202833862875) (lf 3441021)) (node (lf 88520954929289) (lf 1630403) (lf 15906480301) (lf 15772074038)) (node (lf 8412490009117514285188) (lf 14832738501) (lf 1153060608667254972) (lf 8412490009117514285188))) (node (node (lf 10268778629) (lf 11879702673) (lf 16846135515) (lf 3260743)) (node (lf 86321931657349) (lf 16845856923) (lf 123710025212065) (lf 16644243480)) (node (lf 10404369013426366930962) (lf 1630279) (lf 17248936145) (lf 17047404630)) (node (lf 6715398561535624495238) (lf 16040714439) (lf 17249050849) (lf 6715398561535624495238)))) (node (node (node (lf 873787397950718084) (lf 828759099802157192) (lf 1728595) (lf 3277077)) (node (lf 26939175837705) (lf 1387141674136125460) (lf 123709890977949) (lf 3490135)) (node (lf 47830433718279) (lf 851282596235411612) (lf 1892455) (lf 2080798)) (node (lf 10551960965571011592206) (lf 13289160840) (lf 1859763) (lf 10551960965571011592206))) (node (node (lf 13221798021) (lf 11879686309) (lf 12544200348022960848916) (lf 3195179)) (node (lf 14161207443) (lf 1396149973036613654) (lf 9298154428528259072156) (lf 3309933)) (node (lf 819738705199775878) (lf 139650796044462) (lf 1925347) (lf 17047027752)) (node (lf 29139809902597) (lf 5436448837) (lf 16846119099) (lf 29139809902597))) (node (node (lf 13745036271623) (lf 11745419407) (lf 122060220809414) (lf 3277119)) (node (lf 29139004465157) (lf 136901614280873) (lf 140202699612375) (lf 100065222246416)) (node (lf 101715631349909) (lf 55531042086981) (lf 1648378493627121710) (lf 15302418532)) (node (lf 30239321546759) (lf 15906480269) (lf 1153061709118554302) (lf 30239321546759))) (node (node (lf 11342585993) (lf 797232803100295312) (lf 14698569883) (lf 3244363)) (node (lf 117108257235077) (lf 8389107771) (lf 141302345474209) (lf 98966515908636)) (node (lf 1286173) (lf 14430101703) (lf 17248919729) (lf 17047486560)) (node (lf 3288670247) (lf 1712209) (lf 3227907) (lf 3288670247)))) (node (node (node (lf 2483101701) (lf 1532077) (lf 6107619411) (lf 3490073)) (node (lf 97317584773257) (lf 103916265447589) (lf 123709890928845) (lf 3211615)) (node (lf 47832446984211) (lf 1135011022027194524) (lf 131407143297191) (lf 14228414548)) (node (lf 123705863938201) (lf 745551) (lf 17181909176) (lf 123705863938201))) (node (node (lf 2617319431) (lf 11611185293) (lf 1531274456545656852) (lf 3326251)) (node (lf 15944596496403) (lf 855785096552530086) (lf 53332690001999) (lf 3359091)) (node (lf 13745439023113) (lf 21475344444) (lf 68726792429613) (lf 117659824472116)) (node (lf 95119098552453) (lf 6241755205) (lf 1711436586065559612) (lf 95119098552453))) (node (node (lf 9740061023700435124228) (lf 1450033) (lf 999917328870719638) (lf 3440961)) (node (lf 83417800140907063963435012) (lf 1116994424628641944) (lf 1144036915530088654) (lf 10200793112)) (node (lf 828750302635278484) (lf 15369609413) (lf 17114718415) (lf 2080835)) (node (lf 100617059377319) (lf 6376005711) (lf 141304359002361) (lf 100617059377319))) (node (node (lf 15944059559941) (lf 3557187603) (lf 68725987057755) (lf 3178833)) (node (lf 117110136348821) (lf 4094009373) (lf 1153045214564843680) (lf 117658213859356)) (node (lf 10478164998020038606868) (lf 14430036103) (lf 130857723101360) (lf 15772467302)) (node (lf 101716168335525) (lf 15101206735) (lf 3326211) (lf 101716168335525))))) (node (node (node (node (lf 1106053) (lf 97318121808009) (lf 1712333) (lf 3547567)) (node (lf 112711552868493) (lf 12148170899) (lf 68725987057693) (lf 3391829)) (node (lf 17044108140563) (lf 103916399665309) (lf 8634112179769926238370) (lf 12080021534)) (node (lf 121508719730829) (lf 14027382981) (lf 1007667) (lf 2031851))) (node (node (lf 10000343173) (lf 3288703013) (lf 14698602707) (lf 3490077)) (node (lf 7674638256168252833928) (lf 828761849185206420) (lf 139103322218653) (lf 3490145)) (node (lf 100615582834835) (lf 4228309023) (lf 6913040425) (lf 2031651)) (node (lf 417827) (lf 1695939) (lf 8389615707) (lf 417827))) (node (node (lf 11208302727) (lf 8707709976289488437388) (lf 120960574849172) (lf 3506485)) (node (lf 46732801122323) (lf 101717107974313) (lf 12913153249393756454942) (lf 3375485)) (node (lf 153933305790472) (lf 581699) (lf 15906676909) (lf 17047126068)) (node (lf 125905692565637) (lf 14832771277) (lf 1153060609606910140) (lf 125905692565637))) (node (node (lf 92918464454789) (lf 3288670225) (lf 6376087579) (lf 3227973)) (node (lf 99516339626131) (lf 16845873339) (lf 1585320401457348688) (lf 125354526933016)) (node (lf 17044376608787) (lf 125908377247941) (lf 9372022478413690945710) (lf 17047388244)) (node (lf 127004935774343) (lf 14966989007) (lf 17249067233) (lf 127004935774343)))) (node (node (node (lf 1597575) (lf 792726454291169416) (lf 15101206673) (lf 3293453)) (node (lf 113261375774854) (lf 1482805) (lf 105181121517887267174711324) (lf 3359063)) (node (lf 30238650343447) (lf 139100905971885) (lf 129757741858980) (lf 15435874334)) (node (lf 34636696870935) (lf 13960265924) (lf 2056403) (lf 16913465468))) (node (node (lf 13221601413) (lf 7315234853) (lf 1744981) (lf 3522847)) (node (lf 12013707411) (lf 1396149973036711974) (lf 139103053652125) (lf 3457383)) (node (lf 118209782161559) (lf 140200551833775) (lf 1007723) (lf 98967321215016)) (node (lf 1859747) (lf 1925339) (lf 16980598971) (lf 1859747))) (node (node (lf 13355901063) (lf 11879702671) (lf 1540278906820018198) (lf 3506487)) (node (lf 29138736029701) (lf 136901614297257) (lf 123710025162959) (lf 3506557)) (node (lf 101715631349911) (lf 1728707) (lf 139104127590573) (lf 16644489270)) (node (lf 8412526037914533249156) (lf 15906480325) (lf 141304358756543) (lf 8412526037914533249156))) (node (node (lf 11342520453) (lf 11879686313) (lf 14832853147) (lf 3342663)) (node (lf 99516339658901) (lf 9224227824150620029082) (lf 141302345490593) (lf 138548666662936)) (node (lf 120407060603027) (lf 56630687948871) (lf 17248936113) (lf 126458870415456)) (node (lf 8486285992611741450374) (lf 16040845519) (lf 17249018081) (lf 8486285992611741450374)))) (node (node (node (lf 1089541) (lf 876591) (lf 5839167571) (lf 3375385)) (node (lf 44531361882121) (lf 1387137825643986964) (lf 139103053766869) (lf 3539287)) (node (lf 47832447000599) (lf 1135011022429913260) (lf 13208364209366475784230) (lf 12080930868)) (node (lf 10551960982613777399830) (lf 13960265864) (lf 1728691) (lf 10551960982613777399830))) (node (node (lf 1105927) (lf 12685025453) (lf 1531274456545771540) (lf 3244331)) (node (lf 14161240211) (lf 105015777091751) (lf 1826911) (lf 3211631)) (node (lf 963853893275631750) (lf 139650796011694) (lf 2056427) (lf 100067638165556)) (node (lf 55528894308389) (lf 6241787981) (lf 2072701) (lf 55528894308389))) (node (node (lf 22541666164743) (lf 16040452263) (lf 122060220809366) (lf 3350935)) (node (lf 46731190509573) (lf 136901614280857) (lf 140202699579599) (lf 16644177936)) (node (lf 101715094446217) (lf 55531042021381) (lf 17114718439) (lf 15436636262)) (node (lf 56628540153895) (lf 8707854109071898083468) (lf 1153061709118423230) (lf 56628540153895))) (node (node (lf 11342651529) (lf 1466419) (lf 9224371956933029675162) (lf 3260747)) (node (lf 117110136316053) (lf 4094074925) (lf 1153045214564942032) (lf 100066027552796)) (node (lf 51129237069845) (lf 15503843527) (lf 15906513073) (lf 16644866148)) (node (lf 2751782921) (lf 53331750412305) (lf 3252619) (lf 2751782921)))) (node (node (node (lf 4630585349) (lf 1532079) (lf 5839151123) (lf 3522841)) (node (lf 7674566190327676371080) (lf 103916265447573) (lf 139103322218709) (lf 3318163)) (node (lf 30238650327047) (lf 1564735) (lf 130857387704518) (lf 14362632278)) (node (lf 123705863938193) (lf 12175328519692063703106) (lf 17181909176) (lf 123705863938193))) (node (node (lf 4764803079) (lf 15906218149) (lf 121510330671253) (lf 3211569)) (node (lf 29138736029715) (lf 855785096552530070) (lf 53332690001951) (lf 3252619)) (node (lf 1261021641035644936) (lf 175926021685296) (lf 68726792233005) (lf 123157382692916)) (node (lf 99517145063557) (lf 7315497029) (lf 1711436585126035516) (lf 99517145063557))) (node (node (lf 9731907719) (lf 3288719401) (lf 1794139) (lf 3506497)) (node (lf 83418980840616371454885892) (lf 1116994424494424216) (lf 1843297) (lf 98966247473176)) (node (lf 828746454143238280) (lf 13758931077) (lf 17114718383) (lf 2080963)) (node (lf 96218610196615) (lf 7449747535) (lf 17249067261) (lf 96218610196615))) (node (node (lf 42333143965709) (lf 3959873587) (lf 68725718605909) (lf 3211601)) (node (lf 117110136283269) (lf 8389107757) (lf 1153045214430625952) (lf 126454307012636)) (node (lf 10478164998020038606860) (lf 15503777927) (lf 1153052362329948336) (lf 16644882534)) (node (lf 92919941079177) (lf 1712335) (lf 3350935) (lf 92919941079177))))) (node (node (node (node (lf 1204357) (lf 101716168319113) (lf 15101206733) (lf 3383707)) (node (lf 918828892453707908) (lf 12550856883) (lf 68725718556749) (lf 3424597)) (node (lf 30238247673875) (lf 139100906021045) (lf 1876069) (lf 14227767326)) (node (lf 6936696433977169445004) (lf 13356277897) (lf 679987) (lf 16912449643))) (node (node (lf 11074084997) (lf 4094042157) (lf 14430134419) (lf 3522845)) (node (lf 1543675923) (lf 846776247694688404) (lf 139103053717709) (lf 3514795)) (node (lf 118207768879251) (lf 4228243487) (lf 893035) (lf 2031779)) (node (lf 1351843) (lf 1794255) (lf 8389615675) (lf 1351843))) (node (node (lf 13355786375) (lf 4228259887) (lf 1761367) (lf 3522869)) (node (lf 15944596496389) (lf 101717107974297) (lf 12913148743045081579550) (lf 3391869)) (node (lf 153933305774088) (lf 680003) (lf 16980484301) (lf 116560447045686)) (node (lf 125906229436549) (lf 15906513101) (lf 1153060609606779068) (lf 125906229436549))) (node (node (lf 9731907717) (lf 11215841098488869093392) (lf 104576584825608357357961242) (lf 3293509)) (node (lf 117108525670547) (lf 16845889723) (lf 193520556818512) (lf 126454038577176)) (node (lf 32437673631771) (lf 125908377182341) (lf 17248936173) (lf 16644751446)) (node (lf 127005875364007) (lf 16040730831) (lf 17249050873) (lf 127005875364007)))) (node (node (node (lf 1335443) (lf 828755251310133384) (lf 1712273) (lf 3326221)) (node (lf 1187857) (lf 11363464594523139899412) (lf 123709890978005) (lf 3408215)) (node (lf 47830836387863) (lf 139100905971869) (lf 125909249589412) (lf 2031646)) (node (lf 52231030431771) (lf 114362498449544) (lf 2056371) (lf 2081016))) (node (node (lf 11074183301) (lf 7315365933) (lf 51132995510293) (lf 3424553)) (node (lf 14161191059) (lf 1396149973036711958) (lf 8265136760400524181660) (lf 3539303)) (node (lf 118209782145171) (lf 105015844192430) (lf 1941739) (lf 16644374568)) (node (lf 1351717) (lf 1053962173398220994) (lf 17114816731) (lf 1351717))) (node (node (lf 13356032135) (lf 16040468655) (lf 1540282755446259734) (lf 3522871)) (node (lf 46730922074117) (lf 136901614297241) (lf 140202833862871) (lf 3539325)) (node (lf 101715094462601) (lf 1859779) (lf 9298226494919463764140) (lf 138550679928886)) (node (lf 1368103) (lf 15906611405) (lf 140203773386943) (lf 1368103))) (node (node (lf 92919001391241) (lf 11879686289) (lf 16846151899) (lf 3162443)) (node (lf 117108525703317) (lf 1548349) (lf 141302345474257) (lf 17046896664)) (node (lf 119859250954395) (lf 56630687883271) (lf 16040730801) (lf 16644833376)) (node (lf 8486322024707295297670) (lf 14966972559) (lf 3162371) (lf 8486322024707295297670)))) (node (node (node (lf 872488965) (lf 10994736881380318609442) (lf 6107603027) (lf 3408153)) (node (lf 44533509398541) (lf 1387141674136010772) (lf 121510733455517) (lf 3391835)) (node (lf 30238650327059) (lf 1135011022429913244) (lf 131407143526599) (lf 12215148598)) (node (lf 10551960982613777367054) (lf 13960249480) (lf 137454121795762) (lf 10551960982613777367054))) (node (node (lf 1006706695) (lf 15906250925) (lf 1531270608053633044) (lf 3260715)) (node (lf 7748434236364146507923) (lf 101717107859607) (lf 53332690034775) (lf 3285391)) (node (lf 963870385950048390) (lf 175926021685296) (lf 1941613) (lf 12080144436)) (node (lf 55528894341157) (lf 7315529805) (lf 1711436586065690716) (lf 55528894341157))) (node (node (lf 22541666164741) (lf 16040583343) (lf 118211594469526) (lf 3375425)) (node (lf 46732801187861) (lf 136901614182553) (lf 1008928926708973774) (lf 17046831120)) (node (lf 101715631349897) (lf 11953940561512599404548) (lf 16040911055) (lf 2031683)) (node (lf 56628540203047) (lf 1695823) (lf 1153061708313116862) (lf 56628540203047))) (node (node (lf 6198790635083801870468) (lf 3691421747) (lf 1810525) (lf 3293515)) (node (lf 99516339626117) (lf 4094074909) (lf 1153045214564941984) (lf 13087506460)) (node (lf 51131384569883) (lf 13893165191) (lf 140753462198480) (lf 138553766936676)) (node (lf 3288670217) (lf 53331750395921) (lf 3260675) (lf 3288670217)))) (node (node (node (lf 4630618117) (lf 1925295) (lf 14430150867) (lf 3244315)) (node (lf 7674638247921714299016) (lf 101716973625493) (lf 123709890928797) (lf 3375457)) (node (lf 47830836371463) (lf 4228341815) (lf 130857387704486) (lf 15302156388)) (node (lf 123705863905425) (lf 1695949) (lf 2039992) (lf 123705863905425))) (node (node (lf 4764852231) (lf 12684992653) (lf 120960574963908) (lf 3375413)) (node (lf 46730922074131) (lf 828762948696850582) (lf 53332689936415) (lf 3449251)) (node (lf 1261021641035644936) (lf 21475344432) (lf 13429720636300764741676) (lf 15772057652)) (node (lf 125906229469349) (lf 7315628109) (lf 141304224522429) (lf 125906229469349))) (node (node (lf 92919001325703) (lf 3288719377) (lf 6376104027) (lf 3522881)) (node (lf 86321931657363) (lf 4228341787) (lf 53332690051153) (lf 100065759117336)) (node (lf 828750302635278472) (lf 15369674949) (lf 16040714415) (lf 123159530176596)) (node (lf 127005338443943) (lf 5436465167) (lf 141304359002337) (lf 127005338443943))) (node (node (lf 9887797121270329483268) (lf 3691405331) (lf 68725987057749) (lf 3293521)) (node (lf 6641530511650192507012) (lf 8389107741) (lf 1859683) (lf 16644276252)) (node (lf 10478164998020038557708) (lf 127008023109831) (lf 140753461969072) (lf 138553901154406)) (node (lf 101716705222823) (lf 15101206735) (lf 3416479) (lf 101716705222823))))) (node (node (node (node (lf 1597573) (lf 6789194545579406164104) (lf 14027432081) (lf 3178761)) (node (lf 17043571204103) (lf 12282388627) (lf 68725718556701) (lf 3490133)) (node (lf 47830433718291) (lf 139100906021021) (lf 59930162274341) (lf 15033171998)) (node (lf 8117414155484147122316) (lf 14027382921) (lf 1666398938913718322) (lf 2080875))) (node (node (lf 13221568645) (lf 3288702989) (lf 14698569875) (lf 3408159)) (node (lf 1812111379) (lf 846777897163456660) (lf 121510330736797) (lf 3539297)) (node (lf 100615582834823) (lf 11732412989545260630046) (lf 909419) (lf 2080803)) (node (lf 1368227) (lf 1925327) (lf 17114833147) (lf 1368227))) (node (node (lf 11208351879) (lf 11879702695) (lf 1540282755446358086) (lf 3359031)) (node (lf 29139004497941) (lf 136901614297269) (lf 123710025195735) (lf 3416479)) (node (lf 101715094462613) (lf 1614019) (lf 16980484269) (lf 123157516910646)) (node (lf 6641602578041397330052) (lf 14027432077) (lf 1139548160517701820) (lf 6641602578041397330052))) (node (node (lf 92919001325701) (lf 11879702697) (lf 14967087323) (lf 3227975)) (node (lf 117110136283283) (lf 12550824091) (lf 193520556802128) (lf 10201423896)) (node (lf 50029859676187) (lf 8412670172895966150788) (lf 16040960209) (lf 138552827412566)) (node (lf 127005875298439) (lf 14966972615) (lf 141304224751841) (lf 127005875298439)))) (node (node (node (lf 1597587) (lf 828759099802173576) (lf 15101206673) (lf 3178773)) (node (lf 44531361898505) (lf 1387141674136125476) (lf 139103322218715) (lf 3473751)) (node (lf 30238247673863) (lf 139100905906333) (lf 129757741613220) (lf 16912449566)) (node (lf 52231030431767) (lf 114362498449544) (lf 1859795) (lf 17047715964))) (node (node (lf 13221666949) (lf 7315234829) (lf 1531274456545771588) (lf 3162411)) (node (lf 10403111059) (lf 1396146124410372118) (lf 9298167940976811278492) (lf 3178861)) (node (lf 118209782145159) (lf 139650796044470) (lf 1958123) (lf 138549740404776)) (node (lf 29140078370853) (lf 1679437) (lf 17114816699) (lf 29140078370853))) (node (node (lf 1122313) (lf 12819226791) (lf 12617996332616565440534) (lf 3359035)) (node (lf 46732801155093) (lf 101716973658265) (lf 140202833862863) (lf 3383707)) (node (lf 88520954912905) (lf 1613893) (lf 1957999) (lf 17047142454)) (node (lf 30239724216359) (lf 14832738445) (lf 1153061709118554334) (lf 30239724216359))) (node (node (lf 10268844169) (lf 11879653521) (lf 14967070875) (lf 3195211)) (node (lf 99516071190661) (lf 4094124061) (lf 123709890896033) (lf 10940022812)) (node (lf 119859250946194) (lf 12027736546106338197510) (lf 17248919761) (lf 138553498501216)) (node (lf 1384489) (lf 16040714383) (lf 3187075) (lf 1384489)))) (node (node (node (lf 1409359877) (lf 1433773) (lf 5704933395) (lf 3424537)) (node (lf 44533509398537) (lf 101716973740181) (lf 139103053766813) (lf 3277149)) (node (lf 47830836371475) (lf 1135011022429847708) (lf 127008828350631) (lf 1597603)) (node (lf 88521223381137) (lf 745549) (lf 2097401) (lf 88521223381137))) (node (node (lf 1543577607) (lf 12684992677) (lf 12544200348022960848916) (lf 3309867)) (node (lf 1220629) (lf 105015642742935) (lf 53332690034719) (lf 3482023)) (node (lf 1253401) (lf 175926021685296) (lf 68726792429645) (lf 116560312827956)) (node (lf 99517413531813) (lf 5436448781) (lf 1711436586065690684) (lf 99517413531813))) (node (node (lf 22541666230281) (lf 16040452239) (lf 122060220711062) (lf 3408193)) (node (lf 46732801122309) (lf 833265998702641304) (lf 1144037465621479630) (lf 85772107743256)) (node (lf 720660063086346376) (lf 14295867589) (lf 16040911023) (lf 2031811)) (node (lf 56628540137479) (lf 5436465223) (lf 1148555359906676926) (lf 56628540137479))) (node (node (lf 1155085) (lf 3959857203) (lf 53332555817045) (lf 3342667)) (node (lf 117108525670533) (lf 8389107765) (lf 9445746397716005126304) (lf 116558702215196)) (node (lf 51131384569877) (lf 15503909063) (lf 140753462198448) (lf 17047519332)) (node (lf 10920688686960707141640) (lf 1513254010252525584) (lf 3293443) (lf 10920688686960707141640)))) (node (node (node (lf 2483200005) (lf 1532067) (lf 14698586323) (lf 3391773)) (node (lf 7674638256168252850316) (lf 846777897163571364) (lf 139103322218701) (lf 3408225)) (node (lf 47832447049751) (lf 4228341791) (lf 127008761233574) (lf 15436374118)) (node (lf 88521156264080) (lf 1679555) (lf 17181909176) (lf 88521156264080))) (node (node (lf 4765048839) (lf 15906349229) (lf 120960574963860) (lf 3391797)) (node (lf 29139004465171) (lf 855785096552431766) (lf 52232909938719) (lf 3187075)) (node (lf 153933305790484) (lf 21475328048) (lf 16980484325) (lf 16644472884)) (node (lf 125905424130181) (lf 7315496973) (lf 139104127525053) (lf 125905424130181))) (node (node (lf 10268778631) (lf 3288703017) (lf 6241869851) (lf 3547567)) (node (lf 99516071190675) (lf 94905178124558541550665754) (lf 1585320401457348688) (lf 116558433779736)) (node (lf 828750302635262088) (lf 14295801989) (lf 140203773452495) (lf 126458065109076)) (node (lf 100616656707719) (lf 6375989319) (lf 17249067257) (lf 100616656707719))) (node (node (lf 86321394720901) (lf 12282405043) (lf 53332555767837) (lf 3342673)) (node (lf 7822230220957683957892) (lf 68723570810925) (lf 6913040483) (lf 138548935098396)) (node (lf 103914654638235) (lf 127008023044231) (lf 140753327751344) (lf 17047535718)) (node (lf 101716168335497) (lf 14027448465) (lf 3449251) (lf 101716168335497))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x111a3c8c3230671 0x1a823c9c36b0972 0xaea350c6170d7a 0x6ec153479584fe) (w 0x104c224479781ea 0x16d42c0842e8f33 0x17c03480108f37 0x1814345844c8f3b)) (q (w 0x11323cfc1430c26 0x33c14847a18976 0x134c22847a384ea 0x1e9e367868a8f4b) (w 0x184c3d4c6cf0c8d 0x9d409f82ad0f57 0x1b1c36247ad819e 0x23d8c69f0f5f))) (q (q (w 0x14723d9c05300aa 0x44c09f47b58b22 0x1ee62c585ce8f6f 0x11223ddc7a70c25) (w 0x39400847bd8b0a 0x1efe21e843f005e 0x17043e0c58b087d 0x47c13a82ac8f87)) (q (w 0x1f1e2d385c08f8b 0x115a3e4c4130865 0x11023e5c4cb06e2 0x1f3e07d87cd86be) (w 0x161417a80c70521 0x1e8608687a08fa3 0x187a3e9c2d10b39 0x3cc21f461f8d8e)))) (q (q (q (w 0x1f5e169859e8fab 0x1f6634586cf0d01 0x1f6e20984470862 0x5f432086bd0c41) (w 0x1b1c32b428d851a 0x1f7e360866e8fbb 0x1a723f0c5a70b89 0x1f6421a47e38d9e)) (q (w 0x1ae42c347e5888e 0xb4c39645878c0a 0x17842cf46b9859e 0x1fa62ec85968fcf) (w 0x167a3f5c6bd0c81 0x1ea431e47ed85a2 0x1fc636386828fdf 0x137c21887f38d3e))) (q (q (w 0x1f8c34544318826 0x1fd635286a28fc7 0x1f7431f47f78cb6 0x1fee34f84e28ff3) (w 0x1a123fec37708a9 0x10dc31087ff8d7a 0xd5c21e480182fa 0x1cac16a873e9007)) (q (w 0x169c2e1472b8d72 0x201e1bc8456900b 0x1b3c32a4809899a 0x20362ee87e09017) (w 0xa52407c7a90ca9 0x204619a86590fd6 0x117e231845f09bd 0xaaa409c3570885))))) (q (q (q (q (w 0x102427d48158c8e 0x206613a8292902f 0x206e39f80f30ec1 0x19d240ec6010c45) (w 0x8541cd86370d36 0x20862ad8220903f 0x42411c2830541 0xde4008482581ce)) (q (w 0x8542fd8638904f 0x20a620e843e8c73 0xcf2415c30d0b89 0x12a421f482d8636) (w 0x125425383ac905f 0xe441e083929063 0x20d611882209067 0x4241bc6c70c7d))) (q (q (w 0x1d2a3abc7250eae 0x172241cc2c905aa 0x190a41dc4ab0a8a 0x20fe343883d8d4a) (w 0xd5c25380e50885 0x210e18682a09083 0x1a1a422c3290441 0xd2441348478d4a)) (q (w 0x13ae27585c4904f 0x21260d281a70419 0x1aa2403c4c7100d 0x14fc2ba46a98d9e) (w 0x21362c982bc9097 0x852427c49f09e5 0x128c41546378c6e 0x214e1e5857490a3)))) (q (q (q (w 0xf9c23383c90759 0x11ca42ac4f909f6 0x15fa239c42702d6 0x5f242bc54704d6) (w 0xaf438a48598906 0x210a38ac1a70352 0x203c19c484384fe 0x21763f586c890b7)) (q (w 0x120c18085b90522 0x20c43df485f818e 0x20c642e85b88f7f 0x3ec412485d852a) (w 0x21862ef8768904b 0x9415248638b2e 0x12941e18317072a 0xeb400883570886))) (q (q (w 0x21962c9841f0842 0xa0c433c4690b29 0xd7c1ab8011075a 0x20944328441087e) (w 0xd5c07b8442904b 0x10841d68011094e 0x204a432c7bf083e 0x107c1d68869894e)) (q (w 0xe541e1844290d7 0x10841d6879d06ae 0x15342bc479d883e 0xd741c183ad0926) (w 0x1e74220843f06ae 0x384008479d8692 0x1e761a4879d01e2 0x21b636f82d30e6d)))))) (q (q (q (q (q (w 0xaaa437c6550671 0x1f74362487190b6 0x57a43ac33910e7 0x1af432c487781d2) (w 0xdcc3ce462d8c5a 0x1e7628c804d034e 0x165243cc35d0a19 0x100c1ca487b8b62)) (q (w 0x21aa43fc35710fb 0x86c41287bf01f2 0x1bb23dfc1e9042e 0x1efa412c5970bbe) (w 0x16740d382d1058e 0x21ae2c282908f7f 0x114c01780a90021 0x11a4236843d087e))) (q (q (w 0xbf419f4881883a 0x22162d385ce9107 0x18cc443c6bb0be1 0xc2c11048898002) (w 0x221c338488b860a 0x22361cd8001110f 0xa3a447c7b10b71 0x1aec338489184ea)) (q (w 0x221e443839a9127 0x205244ac27f0545 0x9d415548158c0a 0xc1c1878220912f) (w 0x946128808a860f 0x2d22fcc5fb0bf1 0x38c00845fb8506 0x226e14285949133)))) (q (q (q (w 0x1a4244ec69f09c1 0x2286325889f8d4a 0x11f4451c69d09c1 0x18143458446914b) (w 0x208a452c413114a 0xa14110482381c6 0x1a2c30288a2914f 0x1652454c4471147)) (q (w 0x35421948ab8b52 0x1ec427348ad88fe 0x13843fb83388f63 0x22c632582b0915f) (w 0xa42459c2f70f45 0x21d42dc48b585ee 0x1fe63fc833890eb 0x223c27048b78522))) (q (q (w 0x15f411a8574911f 0x22ee2ba854d1173 0x7f612381fd03d1 0x16da45ec5af0441) (w 0x228415748bf90e6 0x44c13a844d1183 0x186e301861a9187 0x1b22462c0c90de1)) (q (w 0x160421947ff8ffe 0x1b2434388c78b72 0x190432185ff0c02 0x17cc2f880008c83) (w 0x17fc34284328be3 0x16e414886c90b0a 0x17fe17b85f38c82 0x17fa342c0570285))))) (q (q (q (q (w 0x2dc21c45ff819e 0x1b2613f829e8d0f 0x2062326c6030c99 0x180c3224819819e) (w 0x191644482148c07 0xa42444c5350b69 0x33c320c5830c82 0x11f42ffc5ff05ee)) (q (w 0x18ce31982149193 0x882338c6710735 0x16ea465c3090606 0x177c3c448cd90e6) (w 0x23462c085b8919f 0x17f434186c5085e 0x177c2f2878e91a7 0x18fc363861491ab))) (q (q (w 0x236611b82a091af 0x1b22462c0cf1189 0x196419e48db858e 0x237e35084e691bb) (w 0x142a470c2c70f29 0x42c158454b8a96 0x1eae3d5814291c7 0x2472c7f10c29)) (q (w 0x10ca2f6c5ef0bda 0x17be30a85fd0d06 0x192c15883230e1d 0x44c22586910c02) (w 0x104c0e683690e9a 0xa84016889891cf 0x9fc16388cb11b6 0x236e163859c9133)))) (q (q (q (w 0xddc3b3882511ce 0x23a63d3863c91cf 0x104c08988190896 0x1e3c46a85d49033) (w 0x14641b484470966 0x4fc086870e888f 0x111c34586050c26 0xda440c874d0566)) (q (w 0x112a223c0cf0826 0x44c3db88198f76 0x1e8438748eb8826 0x10d434086050d16) (w 0x6cc3ba850d069e 0x23ac3a681e10e5e 0x33c209851706d2 0x239c3a08447035a))) (q (q (w 0x167441283770ece 0x1cbe460844a888f 0x1c0a3a0c11304ea 0x8b440f47758976) (w 0xc842da85b90a4a 0xec40d1858304f6 0xac41a084b9096a 0x10bc27084e7055e)) (q (w 0x1a0434e86c30c96 0x1a2c34886050c02 0x104c23e81130896 0x40418d88e08347) (w 0x185432b813f0672 0x8b621986830bfa 0x8b2299c5331179 0x226438080c905fa))))))) (q (q (q (q (q (q (w 0x1e243a1874f03ca 0xda41a481a30bbe 0x11f402681cd034e 0x239409f41a38826) (w 0x68a348c433045b 0x12cc44e41a39192 0x68c43048998bfa 0x20941bb84470b2e)) (q (w 0x111e08781428347 0x196430bc6bd0c2d 0xac2430c13f0d7b 0x17940d1489d8646) (w 0x22f62d385d08347 0x1a0a0fec1a703f9 0x68c2cb46838fba 0x1f76405868a8347))) (q (q (w 0x165a405c275055d 0x11d421f48c18bca 0x1a7409f84e7016e 0xdcc3df48e18c26) (w 0x1efe28b804d0692 0xaba473c8db03d1 0x1432476c44b0b0a 0x161422548ef86ca)) (q (w 0x191c34588ec91e3 0x87610e87be8d17 0x1af619f86bd0285 0x69c3e9821d11cd) (w 0x177c3b1421d809a 0x68e0d187bf8b2e 0xbdc2db421d843a 0x23b642d889691cf)))) (q (q (q (w 0x138408084b308a5 0x69c1a4886491e7 0x160c2dc4865809a 0x1b1447bc29111eb) (w 0x22da47cc5fd0c7e 0x16542eb82730636 0xce247dc41f0b5a 0x175c2fe831b0cae)) (q (w 0x217c14885a10c7e 0x1b4247ec0c705ee 0x9641f88077013a 0x139c42c804f012e) (w 0x1a7c3118145067e 0x17f430086150cae 0x1de24186c50d96 0xa4447e88990c7d))) (q (q (w 0x180624180c705ee 0x160c2dc825100ed 0xbdc06384830c02 0x1dc43286f280ef) (w 0x1d343a4874f06e6 0x23044128519009a 0x233c43240778346 0x1b4617b88ec8d8b)) (q (w 0x1b160d183730d89 0x1b0c47084dd0b71 0x10442c0868b0c0a 0xda43a088c30226) (w 0x10441bb86f88823 0x209403b81a3039a 0xaba208c6c505ee 0x191c34f841d11e6))))) (q (q (q (q (w 0x1d0430285fd0ed2 0xa442c0863d0c7e 0x31c241860110be 0x7341b482f70822) (w 0x1dc13a81a30a32 0x20f41484411904a 0x1c3a26ec13f0c32 0xddc3b388c30976)) (q (w 0x20940e683690822 0x139203bc0771182 0x110a208c44d0fc6 0x7d419f45fd86ca) (w 0x108414385948c03 0x191e2ef87428c0b 0x1de2cb821d00ee 0x8762cb821d0c8d))) (q (q (w 0x1a2e365864311ed 0x1c9c3ac88870f65 0xeb447d87310f0e 0x12cc25c839506ae) (w 0x41c23183b707e2 0x5f427384e1009e 0x1a8c0a2813f02f2 0x1a2c35286190c46)) (q (w 0xd24063848310c6 0xb2c1bb85190a2e 0xdcc17b882500ee 0x1de10e81a30b3a) (w 0x219403b85df0e01 0x233c0d183730b2e 0x1de2cb88d50b2e 0x1c420d1c2cd0b39)))) (q (q (q (w 0x145e44b821d8646 0x165a28cc2d50b39 0xc8c44b462391aa 0x1bce3fc828e8d8b) (w 0x228c22646f985ee 0x1074229470f8976 0xba417385948e83 0x9d4191887085cf)) (q (w 0x1c443a4c2f705d3 0x1dc0e682cd0e9e 0x1a623d9c59d0c46 0x1316262839b0fbe) (w 0x1a8c352865b067d 0x98c19f46a389ce 0x1ece2ef87b28fbf 0x16723fcc8a10895))) (q (q (w 0x1cf43ce482585a6 0x1cdc3ba88a48e7b 0x1ce40f482170e7a 0xb3416982d503fa) (w 0x1dc0268369034e 0x16741bb87b30c46 0x1ce611b831680ef 0xc5618a82190631)) (q (w 0xa4203bc0770b2d 0x203c15843198fde 0x192428b473d867a 0x166228bc63f0d8e) (w 0x17ac3b8463f858e 0x165a3bac59700ee 0x1ece3b8879d8bd6 0x142241ec0c911d5)))))) (q (q (q (q (q (w 0x218419f485f86b2 0x165c2ef877490c3 0x15f41e285768eeb 0x42c3d588e290cb) (w 0x32424387c88f57 0x1634118829e90e3 0x10ca443c2350b86 0x102c1c64899890e)) (q (w 0x85c10c83309143 0x2296280851e9147 0x230e21184c708a1 0x4b4467c42508a9) (w 0x23b6096875691c3 0x1f663cc87d90865 0xa7a2f7c5ef0279 0x23ce10c82810392))) (q (q (w 0x23ee025804d0579 0x57247ec5010a39 0x9415148ff8086 0x13ea480c0ef02be) (w 0x241624f89038802 0x1f2483c16702f1 0x1adc355401d803a 0xff426584f88d57)) (q (w 0x21de03488768d6f 0x1ce2484c5eb0b3d 0x1ce615182a105c2 0x93c15b804903d1) (w 0x243629f85c29217 0x147a41ac2491069 0x3cc220490f808a 0x244e2c8829e9223)))) (q (q (q (w 0x15f248ac5910545 0xf4404249178812 0x17e62fc8000810b 0x115a48cc4c708ad) (w 0xb84198491b899a 0x211619588448663 0xa8a48ec4870b71 0x94c15c491f838a)) (q (w 0x24862d3832b0ba2 0x9fc3ca824f0579 0x24962d582211247 0xcc63ca89230661) (w 0x114a46cc8d90545 0xc09a4923899a 0x1a0c19d4927800a 0x13c6278815e8d07))) (q (q (w 0x1e5232ec65f0cb9 0xcc41504929908a 0x2484445433184fe 0x10241c9492b84fe) (w 0x217e2a0885e925b 0x1f62497c5010a35 0x197c31547d98826 0x24c61bd892c8c57)) (q (w 0x14ca499c2fd0fbd 0x24d62ea85d30ab6 0xd541cd88930cc5 0x224e32e833c8cc7) (w 0x4d613f82830269 0xa601482390391 0x242a11cc04704a1 0x6940144251834e))))) (q (q (q (q (w 0x14be29785628053 0x140a1c0c3490701 0xd2c2144503869a 0xd9e1a383668853) (w 0x7b20f4c1a703d1 0x69c0f541ed834e 0x1536296854c83d7 0x71a0e4c1a50391)) (q (w 0x6940e541c7834a 0x158e0d288348397 0xd5229ec5250a79 0xd0c1b743558682) (w 0x149e293855086df 0x22722a8c2cb0b39 0xc2c4434835823e 0x21561a38854910f))) (q (q (w 0x220210fc21f11e5 0x17dc00048818752 0x62fa80008bef 0x8522fac62f0429) (w 0x18d410a462f8c62 0xb7e32782de842b 0xe6a318c66d0735 0x19cc1cd46358cde)) (q (w 0x19b633a839a8c9f 0x11921cdc6770735 0x1b3c16f44658d2a 0x1196363846485bf) (w 0x18a230cc6a50c31 0x197c31246298d4a 0x17d635f85f48c4b 0x18ba318c6bf0c61)))) (q (q (q (w 0x1b0431a462f8d82 0x197e35d86668c6b 0x2333c6b50cd1 0x1ad410a40018d6a) (w 0x193e35a864e842b 0x1992305c69b0c15 0x1a6c33e46658d36 0x17de34d85f68cd3)) (q (w 0x1832336c69b0cd9 0xe8c008460d8ca6 0xd2e1a580108747 0x421a3c3470021) (w 0xd3400843498692 0xe7e1cf8010869b 0x421d4c3a90021 0x1d6c00846538ea2))) (q (q (w 0x19ce3a980108cdf 0xeb2008c6f50021 0x1c5c1d6400f801e 0x1e00383ac8ceb) (w 0x19d2005c00b0759 0x6ac28143ad8e42 0xd360d5834c8a07 0x19ba329c71d0ca5)) (q (w 0x1c7c339466f8e52 0x4637780108ce7 0x19d600580070695 0x19de21087b90ab2) (w 0xc8c3e2880f0669 0x19dc26786748cfb 0x108420f852d0a8a 0x14b624d843f0f86)))))))) (q (q (q (q (q (q (q (w 0xd2a33ac05f1261 0x10fc221842106be 0xbdc37f46778936 0x9dc322469585ea) (w 0xd741ca469b84f2 0x1d5a35ac4090d4b 0x1e0c003800b001e 0x10241b083948d77)) (q (w 0x49c09187568d7f 0xc8c08f82ac8d83 0x150420285748d8f 0x1324267800a8d9f) (w 0x1bd611f85c48ddf 0x16bc46c83170541 0xa0c15143178b1a 0x211415d46ff837a))) (q (q (w 0x174c12a832c8e2f 0x1d3a196c5a7110a 0x9d4363471d8646 0x133c1fe84f28e3f) (w 0xae419485628e43 0x154c3da820f041a 0xbd433e475183c2 0x9d418c87c48cfb)) (q (w 0x78428e43198646 0xb414f47538aa6 0x87e10f82810eb7 0x105e20b84151119) (w 0x174a2f9c6410be5 0x87c15046418b4e 0x4142f8421f8502 0x203e25b84e08f87)))) (q (q (q (w 0x2236082827d0559 0x4fa23bc477101d 0x1aea081c0bd0206 0x19041f588f389a2) (w 0x1614156490b917a 0x184c3f887a90866 0x24de085813f0c2a 0x171249cc3230e19)) (q (w 0x4308493b8b56 0x18461ba838c8003 0x171249ec0f9087d 0x201448583cd879a) (w 0xdc43d2490b8b4e 0x25062528802927f 0x17da4a1c0fb087d 0x2c33749458172))) (q (q (w 0x28a4a3c789000e 0x50a03fc07f00ca 0x1f0a084c0530212 0x4bc337410f821e) (w 0x252623e84e68f87 0x149429585b70f09 0x252e29585b48f0b 0x1aea4a6c5a50b71)) (q (w 0x10fc49f8495094e 0x1bf24a7c0f9083a 0x4bc476495185fa 0xd141a0842e91db) (w 0xa9413f82d88683 0x18c433c4953854e 0xddc228463187ee 0x255e2ed888492ab))))) (q (q (q (q (w 0x252a4acc5db0c81 0x8942dd494b8a4a 0x2536178894c844b 0x512000c00101b5) (w 0x105a06dc055019a 0xd04219843906a2 0x256e2a9857c8683 0xe5e1cc839707ed)) (q (w 0x1a5c05e80b90915 0x2e6338864f0be2 0xe66152858d0b89 0x154c4aec3770a35) (w 0x258620e893c92bf 0xce24b1c031068d 0x111a4b2c2f1063e 0x8a4112444780a6))) (q (q (w 0x259e2a985d6844b 0x1d8a4b4c41d0ff9 0x4fa4b5c70112c2 0x154c290496d8c32) (w 0x258e0d2896292df 0x19fa4b8c3250679 0xedc03e83f70c1a 0x11041e484ae8c1b)) (q (w 0x25d62ac888492e7 0xc2c4bbc5471009 0x25ee10f822092f3 0xd223f0c5db0fc1) (w 0xed43cd497d801e 0x1ac429e497f8762 0x40c322466d8cda 0x186c4b280db0212)))) (q (q (q (w 0x260612f825b0cba 0x25344bf83d9103d 0x1b3427384e108ee 0x96c4c086890d4e) (w 0x19124c0c47d04be 0x424081832505f6 0xcf419f896501b6 0x1384353865d0c36)) (q (w 0x154c28e464588fa 0x26162ad888a9307 0x261e12d825f0c6d 0x1c324c4c5db12f1) (w 0x1c8c4a787611302 0x25924c5c7550f02 0xc9a439c94d10e6 0x163c28d498d8ca2))) (q (q (w 0x263e1bb855308b2 0x134435d84070af1 0x165428185530bae 0x207c3b083d5083a) (w 0xc9c29a85371302 0x16ec2d085a30636 0x1d543c1888f0672 0x19743c6874b04fe)) (q (w 0x98c36982590d4e 0x253412d82150ca2 0x1dcc270869f0f5e 0xc9e12f87230f02) (w 0x120c3b089610df9 0x175a2d0c47508fa 0x263c28d82510b12 0x9461bb855312de)))))) (q (q (q (q (q (w 0x175e0f784b30f1a 0x1684193898b12a1 0x253c37e43278f1a 0xcfc32282fd0ec2) (w 0x1c8c3c6870d064e 0x1a9c32e87550f02 0x1b4a193c5a109c2 0x175c1934645881a)) (q (w 0xc9e3b985230ef6 0xc8c085864d0561 0x12cc270870d0d4e 0xddc4b78251039a) (w 0x1dec2d083270f1a 0x1dcc3b281ef0a46 0xde4097845484a3 0x100c1ab838c864f))) (q (q (w 0x115426880410d76 0xde420e893f08a2 0x22f44c2890a8b43 0x1c942ed8979108a) (w 0x25ea2ebc78b0f06 0xf0c2e046519116 0x92435d85450af6 0x22142e884d109a6)) (q (w 0x176c4bc86510ab6 0x1e2c3c187250b4e 0x185c32c83388ca3 0x175c16c86509217) (w 0x12ac24b86ba8baf 0x9442eb878c8ca3 0x94609b81ef0eca 0xe4a2ebc41d12a9)))) (q (q (q (w 0x100c35d494f86ee 0x16ac2e1495187f6 0x25e61ec84e092ab 0x1d3a4bdc5df0eed) (w 0x36c2f849858bbe 0x165a06dc1090206 0xbf443a41098bbe 0x22fc19c48758906)) (q (w 0x262e3f88434917f 0x251e3c4800f128d 0x13823d5c3230f55 0x176440247f78fee) (w 0x264623e84e0931f 0x13824c9c3f509cd 0x11f43a649958906 0x3e407d80108e9b))) (q (q (w 0xdc41bc897c932f 0xa9411d854c92fb 0x26660c080990af2 0x6124cdc5df0e21) (w 0x27a0c2c2a50052 0x614465818304d2 0x19bc14180af1332 0xe4c1f583ed00b6)) (q (w 0x251c4be845108aa 0x25ac22083c9092a 0x10ac20e87cf01f2 0x10343c487290e02) (w 0xac40f98142813f 0x195432c87a90c2e 0x27c3b18981067a 0x1e1c39383230216))))) (q (q (q (q (w 0x23543a786d50eb2 0x177c2f282c703de 0x27e128899b04a2 0x60e32a87a90559) (w 0x21d40c2c3390b06 0xc8c08581f385fa 0x177c3a788d51303 0x267607383489333)) (q (w 0xb1c4cd8999013d 0x10743e7409f84a2 0x2336466833e9333 0xe424cdc05b0725) (w 0x265a4cfc83306ce 0x12541d6499781ce 0x7a2008c0110692 0x94e28f851b04a6))) (q (q (w 0xe4a46ec61711b9 0x1c2a4d0c05b081a 0x135a384c7090a46 0x11441c9846707f6) (w 0x1de424a800e8e17 0x148c3bb46fb8df6 0xddc1b880110df6 0x110441483570e16)) (q (w 0x136c09b899700ea 0x266420e808d03de 0x104385896a8023 0x136c008837908aa) (w 0x1652008c41d0856 0xeac44086fb8a06 0xd5c38584af06ee 0xa0c07384411052)))) (q (q (q (w 0x136c03a866f001a 0x1de60b88999083a 0xa5c1d5846d0df5 0x15a441484d70a42) (w 0x1241c9870b07f6 0xde422884550082 0x4dc2f280110ef2 0x107404681ef09b6)) (q (w 0x14c428140118bbe 0xeae03a899e852f 0x11b61c980270715 0x115c21184d707f6) (w 0xeac002813108aa 0x140e291877e8757 0xd9c1c5453186ee 0x135c1ce83fb0df7))) (q (q (w 0x10422a84570846 0x14c41d58003133e 0x136c09b85df12f6 0xb1c008808d03de) (w 0x1102008c09f04a2 0x1fcc219408d81ce 0x1d6c150409f89c2 0x944008859c8757)) (q (w 0x115a008c2510b2e 0x22ea298c379025e 0x12943e3470b8ab2 0x232c150475b8a8a) (w 0x424128477981f2 0x25c2008c0110ed2 0xc8c156425184ba 0x1eac38647f38216))))))) (q (q (q (q (q (q (w 0xd5433286b08f57 0xd443cd46658a7a 0x1ac63d787f10a6e 0x139a440c9810e19) (w 0xc8c0ca496b92f2 0x75415549718216 0x75c15742ab8642 0x18cc2fb810f12f3)) (q (w 0x98419f410f8c6e 0x1344228497b85f6 0x268e0c784e0932f 0x10e244ec10b1139) (w 0x14724d2c353019a 0x269e28d87758eea 0x13e24d4c0eb0541 0x86c19949ab87f2))) (q (q (w 0xf9c1c0432f865e 0x13a627484ea8667 0x243a275c53f0b81 0x15042bf490f8086) (w 0x13843f18448935b 0x26be09584528fc7 0x11522cdc5e50b35 0xd2a426c12b109a)) (q (w 0x12ec3f149b180be 0x223c2c087e29367 0x26de48a850c936b 0xd562f6866106a9) (w 0x142a330c7b10b75 0x14723d8c5430382 0x13924dcc51b00ee 0x140428549bb8976)))) (q (q (q (w 0x16662ef8598937b 0x11524dfc5010a11 0x1240f549c1883a 0x27161bb838a9387) (w 0x10f24e3c41d0879 0x10242bf49c986ba 0x5d60ba81929397 0x1f8a4e6c12f1381)) (q (w 0x273e23c84b50832 0x89617d8225067d 0x10ca4e8c40909f1 0x112a230c45d08c2) (w 0x14042ca49d38226 0x275e13a829093ab 0x10fa4ecc96d0c85 0x258a4edc43d005e))) (q (q (w 0x277615382a10506 0xa424efc3230679 0x47c4d949e1907e 0x279620484f293c7) (w 0x279e07b835f0885 0x146a27bc40f09ed 0x27ae2af89e986e6 0xce24f6c5530b9d)) (q (w 0x133c2ea49ef85ee 0xd7422049f18ab2 0x27d606a829093e7 0xe424fbc23b038d) (w 0x11b437d49f986ee 0x272c20485450df7 0x27f6280887893f7 0x165a4ffc35d0a1d))))) (q (q (q (q (w 0x17643204a018bce 0x10fc1e484409407 0x25ce4b9843e940b 0xce2503c1090eb1) (w 0x282617b81838306 0xcf2505c2750646 0xddc4194a0d84c6 0x284632a8790941f)) (q (w 0x114a2f0c5e10b2d 0x216a509c4510096 0x18a43254a158646 0x1fcc19181930c53) (w 0x108c0054a178216 0x20cc22a845707c6 0x20ce02180490726 0x115250cc53f0a15))) (q (q (w 0xd742844a1b8092 0x250620e8940943b 0xe52417c0ed105d 0xd641c64a1f87f6) (w 0xd742214a218802 0x1f2c403800a9447 0x2896210843e900f 0x15ea4aac53f12a9)) (q (w 0x1a435f4a278492 0xde451088068d7f 0x27ca403c05f0252 0x14042864a218842) (w 0x27864f084349453 0x1482515c0730725 0xbdc2dd4a2d86ee 0x28c621287fc945f)))) (q (q (q (w 0xddc12988330a3d 0x28a419c50104a7 0x2432519c4070102 0x15f251ac5a7061a) (w 0x281c3aa4a3787f6 0xfec1ae838a940f 0x6b42874a3986e2 0x28f602f81569477)) (q (w 0x271a51fc4bb09c1 0x108c22949c786ba 0x290e2c785089483 0x1422522c5530f71) (w 0x163c4fbc50d13ee 0x29262048394948f 0x2882525c2f50671 0x17c0ae4a2181c2))) (q (q (w 0x14fc2ed85c0949b 0x1cc1ca4a4f8b4e 0xbc0ad4a518812 0xe8426b4a53804e) (w 0x5de0bb833889af 0x29560de80df0545 0x2d24bac4cf12e9 0xa820b5c42702d6)) (q (w 0x1941c64a578586 0x11b41e5836694b3 0xff43854a5b8716 0xa7a385c5e3073a) (w 0xe0252ec1bd0502 0xe2c1ca83e9008a 0xbc21d836694bf 0x298e01881c694c3)))))) (q (q (q (q (q (w 0x234a532c2cb0b3d 0x211445e4a6788fa 0x44c3de82ac94d3 0x882535c7a70f52) (w 0x17142e0823f05c2 0x1a6e34d829094db 0x200a4cbc423132d 0x8ac2dd4a6f8932)) (q (w 0x1ebc41b82ff051e 0x85c10d83128457 0xbfe1eb836e8437 0xc4e325889f0f31) (w 0x1f8a3e2c7c5023e 0x4fa3f1c41308fa 0x10341ca490b9216 0x23f60f288fc94e3))) (q (q (w 0x257a452c3771149 0x15c0a24a738a02 0x29de2c982a294eb 0x27ca53cc1ef05b1) (w 0x154c45e4a7b883a 0x1c9e084872694fb 0x1c8a3e4c47d0f91 0x156451b47238e4e)) (q (w 0x269e2a989a68e4f 0x1712356c6030d59 0xf8c27d4a378952 0x28c60928a3094ff) (w 0x2a062a284050afd 0x103e0ce840f09f1 0x29f2530c3c914c1 0x178c3904a7d8bb6)))) (q (q (q (w 0x28d62ed8a348e43 0xc5a52ac2cf14a9 0x121435843178b4e 0xe9e1d3870a8d63) (w 0x27ea296c5e30a59 0xa0c52a470b8bd2 0x25fe242897e93f7 0xbe1c8802f133d)) (q (w 0x295639680710da5 0x2a0e39680610ead 0x2512467c0a9119d 0x20aa4a2c723018a) (w 0x1f0625480f90f82 0x22121aac72306a9 0x178c27b4a858bba 0x2a1e136857e89ef))) (q (q (w 0xbb4219883f0529 0x20fe2e085c308ea 0x7240c3800502dd 0x125c41540058052) (w 0xa5c2ca40298b52 0x61e20584fa82df 0x16a609f87bb0f31 0x16142dc87ff1131)) (q (w 0xc2c2e447bb8b06 0xb3c4d447ff8a8e 0x4a4092866e9353 0x2400180fe9513) (w 0x18d434c84c29517 0x1a6607d899c8987 0x108c22c499d887e 0x17b430780d888b3))))) (q (q (q (q (w 0x37c0ac40d98e46 0x12ec3b4460f824a 0x120c37e4a8d8e22 0x29fe53f84f4951f) (w 0x230a52bc27f14ad 0xd7c52c48c386ee 0x43425f844894b3 0x19ae335836e9523)) (q (w 0x1382549c10d0285 0x17b21d9c4e50766 0x1c8c20b45ed8e46 0x17e639185f8882f) (w 0x17da2f8c7230be1 0x1c8c31b45f78e46 0x18e639186388c6f 0x17d2319c7230c65))) (q (q (w 0x1c8c31745f58e46 0x85639182148c5f 0x207a1a0c7230681 0x1c8c4c3481f8e46) (w 0x36e39180da930f 0x205cc7230171 0x1c8c08740018e46 0x1a6e391869a821f)) (q (w 0x2992391c46709a9 0x3a43ab4a958bca 0x17dc31b40dd81ba 0x18c4130881e81d3) (w 0x2a5e3da82bc84c3 0x2a6611d82310af1 0x2a6e02c85ed0c0d 0x2a762a284030ae9)))) (q (q (q (w 0x261a54fc5f90735 0x2a8619c833f063a 0x2a8e212812d08a5 0x1d02552c53f0afd) (w 0x70c2874aa78256 0x16a608685a88387 0x147a554c2c30d91 0x362555c1e306fe)) (q (w 0x12d433840a5814a 0x76445340d98972 0x23da453c2bf0e2e 0x1ebc41b848701aa) (w 0x3bc162891e91ef 0xc8c50a82ac923f 0x27d617a89f4942b 0x2ab61af80f10885))) (q (q (w 0x2abe2c4859105d5 0x2ac613a81130559 0xdbe338865f06dd 0x238a32fc12b0579) (w 0xd3c21c48e383a6 0xae44e182ba9567 0x19ae2fc866a9387 0x2ad6157858513a5)) (q (w 0x298e2858a630a11 0x57247fc04911fd 0x10744ed415d8256 0x1e240848782956f) (w 0x1e2616a859a8f07 0x20b255cc2fb103d 0x13450d482d84b2 0x216e42d8ab09437))))))))) (q (q (q (q (q (q (q (q (w 0x10ba55dc0f30541 0x1fdc19f4abd8826 0x2afe0d9828e8fef 0x1aba560c105027d) (w 0x17dc4c34ac38bea 0x18cc0e885f0958b 0x41c08885f8958f 0xec01c8ab49593)) (q (w 0x3dc2fe4ab58226 0x47c3de86c68bfb 0x12044c94acb8976 0x2b3609085f09327) (w 0x94612883f3103d 0x502567c0d70be1 0x2472568c0530222 0x17a4428491d85fa))) (q (q (w 0x193c34b848890a3 0x44402981428913 0x2b4e1a8842e8c9f 0x5041ef801b0cc5) (w 0xee43cc84610896 0x11862098433086a 0x198e0d982f50529 0xe2a56ac0cf0e05)) (q (w 0x261c19a4ad78812 0x3ac162884295b3 0x2b6e16282bc9087 0x249256ec5a709d5) (w 0x79c28f49258f06 0x2b6e13f8ada95bf 0x14a629585290b0d 0x205a295c553125d)))) (q (q (q (w 0x11ec33845878332 0x14fc2874ae1890a 0xc7c192863295c7 0x10d41dc835495cb) (w 0xb8441043558866 0x69411b8935110a 0x1e0c2d3890d15c6 0x20862a985d08773)) (q (w 0x8824c1c5011305 0x1e0c42a42218f06 0xc1e3c1830690ab 0x22ea465c7831195) (w 0x1e0c2b148bb8f06 0x21163c188448ac7 0x24aa445c7831115 0x1e0c494492b8f06))) (q (q (w 0x1c5e3c187169253 0x1a3a8c7830ea1 0x1e0c00540078f06 0x3e3c1800e8017) (w 0x1de2377c7830ddd 0x1e0c4be47798f06 0x201e3c1880692fb 0x94a536c78314d9)) (q (w 0x1e0c53442538f06 0x20ce3c1883294d3 0x2923c1c783114d 0x18da052ca07023a) (w 0x154c28d48a78642 0x10041fc894695cf 0x292453084f295d3 0x6f44db4aeb8812))))) (q (q (q (q (w 0x2bb62ad8916936f 0xa8a577c5430a15 0x295a0d4c1a9034a 0xa041964af19256) (w 0x2bce57882a1065b 0x2bd639980cf0db9 0xa3a56acad50db1 0x33c39d4af78b06)) (q (w 0x2bdc2dc4af98dc2 0x2bee039892c95ef 0x1c4257ec55b1115 0x176c1dc4aff8d8e) (w 0x1b5c06a86da8773 0x9d457f48c5918a 0x2c061958a6c95ff 0x882581c10d027d))) (q (q (w 0x82c582c26704d6 0x2aa60de8aa8960f 0x190445e83eb09a9 0x1e0e42287829613) (w 0x170c2bf824d1115 0x2c2e2a28403153a 0x222c582855b0af5 0x17042e183c3060a)) (q (w 0x1192586c5a70a8a 0x6d414744658b46 0x88c19f41b585e6 0x154c13585768447) (w 0x2c4623f8700961f 0x2c4e05e80cd0bf1 0x1ba258ac23b0441 0x1c3258bc6fd0192)))) (q (q (q (w 0x2c6e3b68b198976 0x147258ec6c11251 0x124435d4b1f8aae 0x132425086ba9643) (w 0x23943db4b23899e 0x1c32472c413086a 0x278c3864b259366 0x8b61168898964f)) (q (w 0x1a4244cc5e9030d 0x1bf2594c6e9162e 0x2cae23a847f1056 0x1fc430c889f08c1) (w 0x1c32230c6490c96 0x104c5924b2d823e 0x13aa592cb2d08fa 0x152c1104b2f8bd2))) (q (q (w 0xf9c1d084d88a97 0x2bec20484f306ce 0xd9a1d0c5e914a2 0xe8652883a1093e) (w 0x17745288b0d06cd 0x2974489854a89b3 0x83410882471116 0x244e0de80730a97)) (q (w 0x232c11082811351 0x3ac46582a69353 0x6f4424854a94bb 0x2126089896c8a97) (w 0x2232472c0c911c9 0x25b62fc88490c96 0x22c255acab50285 0x20f4424896d007e)))))) (q (q (q (q (q (w 0xd4c216839b0912 0x10d2244c11306a2 0x50a21ac1410036 0x434386483d91ba) (w 0x19c02e834c9093 0x6f44fd854b1432 0x23764938a529163 0x2c82493c55f1509)) (q (w 0x99c48b496d8942 0xd6428749fb8ab6 0x133c35d4a538a82 0x222c4864a858992) (w 0x15f24fdc5a713f6 0x26a44a8855b04ce 0x26a64c487250052 0x156c107824f0ba9))) (q (q (w 0x2bcc182888b160a 0x21c2fc4af3859e 0xf741a886310736 0x65421784df02ce) (w 0x18ac3f8869d0326 0x1a4c34687a70646 0x2bcc25987990e1a 0x104c05b80c101a6)) (q (w 0x169c5958725140e 0x2c643ec408780e6 0x1dcc2d38b2b010e 0x2a0c1ca40878dfa) (w 0xa43cb882312a2 0xf841c0416783de 0x143a1a8c391072a 0xa420dfc1bf06c2)))) (q (q (q (w 0x23ec1a448238f7a 0x7b612381ec9643 0x1f12598c4bb0b51 0x2cd625d8b338646) (w 0x207a4c5c34f1315 0x14f259bc48508f6 0x1c9c1c04ac39586 0x2cee18c870c9673)) (q (w 0x1aea59ec4030afd 0xc8c3d64b3f8992 0xdb41b58a9e8f5b 0x2d0659a870c953f) (w 0x1f961b4834f0fc9 0xc4e25d83130d8d 0xc4a5a1c6c70e19 0x2d043a54313823e))) (q (q (w 0x2cc6598870c9683 0x2d16251819909e9 0x2d1e247849f0d75 0x1cba5a4cb2d0e95) (w 0x1db2397c1d706da 0x2d1437e4905920a 0x229e18e88a6968b 0x2cbe59785891431)) (q (w 0x2d2e08987ad0e19 0x1c425a6c3070b89 0x1cba3d6c1130f5a 0xfac32041218242) (w 0x1482320c5a70ba2 0x235c0a0472f8aaa 0x2d3e2aa857c8283 0x1d5a5a8c4670d75))))) (q (q (q (q (w 0x7142864b5380be 0xfc442b4b5586c2 0x2d661b9852096af 0xd52552c4091549) (w 0xa521aaca0704f2 0xdcc3974b5b91ae 0x2d760ec820e8e5f 0x2d3a587c547161d)) (q (w 0x2cd43b64b4f87f6 0x1aec53489750e96 0x119c54e85470e1a 0x27b42a988050b8a) (w 0x1c9439f878d0b4e 0x15544a34a9d8b2e 0x2c0c3864b358aa6 0x15da5afc6430c32))) (q (q (w 0x1d2a5b0c5470466 0x1c345b08a690f8a 0x154c53e84b30636 0x1f1639285a713da) (w 0x2a742cb873f0f1a 0x2d4e0348b52953b 0x17945b1c5db0f19 0x15544f44a9d953a)) (q (w 0x2d96281877693d3 0x29a25b3c1090e85 0x2da6183830f0ab6 0x174a2aec55d0ae9) (w 0x29a4422855916a2 0x20142e285470a8a 0x2d462ed85a70e4a 0x1dcc5b5c5230ef5)))) (q (q (q (w 0x2a7654e88c116db 0x2a7a5b7c2310afd 0x10c422d8279076e 0x12b44f088010fb6) (w 0x1dec2878a53069e 0x1f1437e81ad0362 0x2da441f847505da 0x10ac2d38add100a)) (q (w 0x1d543c0853f0826 0x10c658c84db0e4a 0x25445318b6f0a15 0x17242e184970b12) (w 0x10c43c647c58a7e 0x25d45a344318e7e 0x8c428547db95ba 0x103c16d423194c6))) (q (q (w 0xc4413882e11386 0x14bc251823307d6 0x164428084eb121a 0x9343ed82310b12) (w 0x1db455284090aea 0x2da43c642318a7e 0x10c406a86fd0f8a 0x230439f87250462)) (q (w 0x157435d4231953a 0x13ac255849712a2 0xc3c1838a630b12 0xb6e392853f0f8a) (w 0x1bf406a82f51675 0x2a74118874b05b6 0x23045b188c10e7e 0x8c4460872c8463))))))) (q (q (q (q (q (q (w 0xb6e251880c8463 0xc465348561060d 0xc42218c56114d1 0x104c04f430f861e) (w 0x12ae25985a88623 0x184a2b0c27513e9 0x2cfc27a47c594d6 0x2cc238842889eb)) (q (w 0x2ce142889b05d6 0x247a214c4d108b1 0x17744ba445984fe 0x1f6e2f48a8088e3) (w 0x105a41fc5e91549 0x10645484345868a 0x19ae1a1866a882f 0x2c32052c10d0149))) (q (q (w 0xb3c489491f8bb6 0x22c616788b09227 0x1eea4bac5db16d1 0xd0c1b747bb890e) (w 0xcb613f832c86df 0x2a7a4e1c2c315e1 0x20fc38543438686 0x27860398aea8e17)) (q (w 0x12a41508593087d 0x23da531c30d01f2 0x4344d948f78602 0x1a0e18d86829503) (w 0x1c42548c1130d21 0xf5c33549e393c6 0x17843d68742953b 0x1fb62f287ec8f5b)))) (q (q (q (w 0x23043748b310ed9 0x2a96460878c953f 0x211449a84ab0e19 0x102442b87250f1a) (w 0x2a7c2f48b4b0e96 0x230439f86e90462 0x171e2c485c68957 0x104c57d87e514a1)) (q (w 0x1c944ba8b508fcb 0x1e0c5ab84de953f 0x1f643f881010d3e 0x2a7c37e847f115a) (w 0x12ec39f87250826 0x23043a5870d0eda 0x176c11884ab1072 0x1db425d8b33154a))) (q (q (w 0x137e460873f0e1a 0x215c1c0804b0f05 0x1cc2048afb0ea2 0x1d2c39284710bba) (w 0x12cc5a247519072 0x1d4418c8b3305ea 0x1c3455284df0bba 0x111439f82310956)) (q (w 0x17c1c944ab9182 0x10041fc800689bf 0x2d4457e8a6887f3 0x1d464c485db0e4a) (w 0x176c2d38b2b0fb1 0x2a943a8874b023e 0xcd23c1c8c10956 0xac437e817503e2))))) (q (q (q (q (w 0x193431588510fb2 0x1e0c349876d0cba 0xc8c2d384130892 0x1d443a5870d023e) (w 0x5d646084ab154a 0xee43f884751565 0x20d43b98649149e 0x27b43bd81d30a46)) (q (w 0x169c38681750966 0x2a943a8874b0bb6 0x2d220bac8c10956 0x1f943b641f18ea2) (w 0x1c342d487830dd2 0xee646081750e5a 0x27ec03989e115e5 0x122447245a98bb6))) (q (q (w 0x1dcc2d486e91652 0x1db442889fb0dfa 0x12fc26083230976 0x7c41dc84b30e1a) (w 0x1c943aa84130b66 0x1d443a585db0b4e 0x5d439684ab154a 0x20120bac8c10f02)) (q (w 0x87c58a43b9879a 0x2484495829f100a 0x9cc189421f858a 0x2374528429f8e1a) (w 0x91c0f443cd89b2 0x2d1a244c72f169e 0x103c44c80a107da 0x98c369806f033a)))) (q (q (q (w 0x28620485e904b2 0x26aa1f6ca7f09e9 0x24141f68b47099e 0x87a1f6c76d0bba) (w 0x249c5b5421f84fe 0x169c274880d168e 0x294446e83a08957 0xb3c48983cc8743)) (q (w 0xc2448006859f 0x122602b883c879b 0xeaa26cc04f071d 0x7243a582d9053e) (w 0xc344a989890ea2 0x5d405b8231162e 0xb6620989b2853f 0x2a92274ca810e19))) (q (q (w 0x2c5c51a88c1053e 0x2304552823102ea 0x24a408089b2853f 0x1c3437e88d908fe) (w 0x104c162884304fe 0x1c941188175016e 0x7241e68b6a89eb 0x1c341898273054a)) (q (w 0x176c4c4883b0052 0x1d2c3b98175016e 0x13d4118830d0e5a 0x9ce4608aa5053e) (w 0x9cc37e847f164d 0x2a9420984f50e96 0x1752139c29f1182 0x9244a8829f88ce)))))) (q (q (q (q (q (w 0xf362ad85770aea 0x15dc2568249053d 0x28d4275853f1616 0x169c486888b0ab6) (w 0xf34445429f8bb6 0x176c29f890d09d6 0x2c721e6c7250b4e 0xb1413f845911b2)) (q (w 0xf3413944ad8e4a 0x9ce4608aa50462 0x2a9413987e90ed9 0x16ac11d800484e7) (w 0x1601485c90732 0x20aa014ca0104e5 0x17a418684a3000a 0x8c41398175016e))) (q (q (w 0x74c260866a800b 0x20d4224844b03a2 0xcd432a87a90f4e 0x1c34255832305da) (w 0x104c59680a107da 0x1dcc396827309b6 0x1d2c37e80c101a6 0x2c5c3928231043e)) (q (w 0x1e340148175000a 0x1613985e90052 0x28618682db0f19 0x15642bd82490ba9) (w 0x2d1c44584cf07fa 0x14fc3928a4f100a 0xa400282730f1a 0x1613985e90462)))) (q (q (q (w 0x2ad2014ca6b0ca9 0x19643d487a70c2e 0x33c3a140c18caa 0x164047845e81a7) (w 0x17b430e860702d2 0x25c40c980390be2 0x19343158a93106a 0x9ec34986130d3a)) (q (w 0xc8c189844914d6 0x104c2ec8a6515ea 0x12ec462817103de 0x43405e80cd15f2) (w 0x33c002873515aa 0x2a5457a405982ea 0x12ec00286db1666 0x23e0ba8af915aa))) (q (q (w 0x5d4047805901a5 0x29943d68af480b3 0x1642f3800502ea 0x1642f086ec811f) (w 0x1fb40028789011e 0x1841a34059800a 0x26dc37f854b06c2 0x1db454f8b40811f)) (q (w 0x1640ba80d50dfa 0x34e02c873f0f1a 0x8041f3832d0549 0x20144a8872714b6) (w 0x28d42ed84970ca2 0x2c5c186878d0fc2 0x5d405b842b0d72 0x5a602c800503de))))) (q (q (q (q (w 0x1e5c1b3419381a6 0x10ac58b830d02ce 0x59e392891f0bb6 0x1d2c0b389a9010d) (w 0x1db40f885db1386 0x1c943c08193011e 0x2dc00280d300b2 0x2c145ae408782ea)) (q (w 0x23e52b83051116 0x21e02c80870f19 0x66426d83ed0f19 0x1ba404380d50dfa) (w 0x1cfc02c8175019e 0x59e0b480d380b2 0x34c04380590141 0x23c16783a08143))) (q (q (w 0x1114458872500e6 0x21c00280b70856 0x28458b816701a6 0x170a002c17500b2) (w 0x154c422854716c2 0x1662d385db14fa 0x1024445855b0ae9 0x169c2ed829f121a)) (q (w 0x33c09f40878a7e 0x29f45878844811f 0x6ac3a940a18bb6 0x24ec11040a18142) (w 0x188c3c640d39116 0x5a6460872482cf 0x16cc0b4805902cd 0x1d2c16b859a80b3)))) (q (q (q (w 0x2764149405980b2 0x1d72083c279020e 0xb422141679402 0x5d61b288ef02d3) (w 0x64e2d386f50f8d 0x26320e8ca370dad 0x2843c641f1842a 0x1aea02cc0590aa2)) (q (w 0x882050c493094a 0x23043a542018492 0xbe431b405980b2 0x102c1ca421585de) (w 0x8c60728756843f 0x1c32124c7b700b1 0x9e658182739402 0x184c3d486c704e5))) (q (q (w 0xa52139c27504f2 0x2d0a111c2f30446 0x92430987a904ea 0x199c34b427980b2) (w 0x1f4401f848b05fe 0x13841d984e50832 0x280c2598449089a 0x9cc13c8707154a)) (q (w 0x2ac415786c70636 0x20dc3d487a70d4e 0x92430a86130c36 0x44c28880050b66) (w 0x216a01fc05904ea 0x1fa43a142498646 0x1b6201fc03f0e7e 0xfc37442738d8e)))))))) (q (q (q (q (q (q (q (w 0xbb417a81d084f3 0xa4e2548b4c83a3 0xa4431e87a904e5 0x169c36d827503a2) (w 0x1bb400286df0bb2 0xfe01f827900b2 0xeb4005800f068d 0x19aa02cc36506c6)) (q (w 0xeb41a441d18076 0xd7c1ab8421083e 0xe5421f837306f6 0x69c1a542738726) (w 0x163c210851f121e 0x10fc2218027070a 0x11d41f8802784e6 0xd2a139c4e109ca))) (q (q (w 0x163c210838315be 0x110c21f802706be 0x64c218829284f3 0x1fca149c5a70952) (w 0x12e40e8429f84ea 0x2e20e8c4490896 0x13941d9803b07ae 0x1e8420b8a3f0286)) (q (w 0x1d645468711021a 0x284205cc4450f0e 0x1d2c3868a6b05da 0xa4c18d84b30b8a) (w 0x176c53e89ed0952 0x1c943c686fd0b4e 0x143b0803f018e 0x1ca405b82788527)))) (q (q (q (w 0xfc06387010952 0x227c3fa80b884f3 0x192c36340b98c32 0x1d3c13a87110172) (w 0x32c2d9877104f2 0x1fa401f82931402 0x151c42240b98526 0x263c2e284971612)) (q (w 0x11140b384db061e 0x1bdc2ec85a70e32 0xa4c3b1803f018e 0x9220b3c0b9000a) (w 0x1c1213cc2db05da 0xa4e13a80050d8e 0x1e84272803b1539 0x186444f87f50286))) (q (q (w 0x1d7425d82930c96 0x4340b3874504f2 0x2e43b186f70e0a 0x32c0638511000a) (w 0x14b201dc03f0176 0x1c4c39b803f016e 0x2e601d8743000a 0xbb439980290671)) (q (w 0x1c4c0c985c514d2 0x2e439d84bb0b4e 0xc6c2a985db0e06 0x59e01d874314fa) (w 0x6543d0803d0cd5 0x3141ea862b0f4e 0x1354353869d0836 0x124c51f8a810de2))))) (q (q (q (q (w 0xc6c0b384750952 0x12ec2ed8a7d13da 0x1c0c08680b90e76 0x1cdc01f8511088a) (w 0xec3a185a7000a 0x2a01ec8c10dd2 0xb0201fc3c107ca 0x290c4f940b9850e)) (q (w 0x10f2062c53f06ba 0x275a0b3c493083e 0x13720cac13f11ae 0x1e9c4114279818e) (w 0x4fc30a8613106e 0x1ea43d38aca8527 0x151c119857a859f 0x29c50b42db87c6))) (q (q (w 0x31c14942ef84fa 0xbfe2c4890c85e7 0x9e2187cb5b0289 0x221213cc27505ea) (w 0xb6e2ac8a6905b6 0x1dea189c4c913d9 0x6521b1c7a911c6 0x2a407e41958226)) (q (w 0xd9e1d6834a86cb 0xe6619187c51605 0x2a82069c7ff01a5 0x96c19e4215842a) (w 0x28fa10ac2150642 0xf0616783a18d3a 0x1c007834d0a11 0x16629f80590016)))) (q (q (q (w 0xe32134c2690441 0x1bc1ca438d80de 0xf9602a8ac8879b 0xbe617c825f067d) (w 0x2b321f3c5011439 0x2ec2fc41198232 0xd741c7440b8196 0x6940d58878871f)) (q (w 0xe54022838a8833 0x17dc08c89788863 0x46618e88a70c66 0x117e1fd8403000d) (w 0x122e088836d0899 0x1bca251c2050729 0x17dc10a44ab85ea 0x135633e874a842b))) (q (q (w 0x117a26ec4cd08a1 0x4243c044eb932e 0x155449744f58f0e 0x152e23683468a8f) (w 0xe022aac86b0865 0xe9423383a91546 0xe5425780450046 0x15bc4f9843d0716)) (q (w 0x294c28781ab0b1e 0x15de1ae89fd10f2 0x107c2848541095d 0xd744f984430b1e) (w 0x100c2978a988b37 0xb02297c217073a 0x150c4df81eb1146 0x2414380a9042e)))))) (q (q (q (q (q (w 0x15dc01680fd038e 0xd742ef859d05ae 0x27541c045778b36 0xe9423384690e82) (w 0x2a4055843d095e 0x1ac02283490842 0x15bc2a0838b072a 0x10642f5859b06ba)) (q (w 0xe0423384528b53 0xe541f08403001e 0x81400480a90722 0x167428c843d01fa) (w 0x1424287858f037a 0xd742d481bf137e 0xa520dfc5eb0b36 0x1a9c30187430d2a))) (q (q (w 0xfc43b88a8d09c6 0xd341c8839506f2 0x11d42bb80e102a6 0xb42ce843d053a) (w 0x1424287858f035a 0x166c05b835d0bbe 0x191a0dfc1bf0bd6 0x73c563457785a6)) (q (w 0x166e2d28897039f 0x73c2f6811b0561 0x5cc29e82df0d5e 0x166c47385b9077a) (w 0x19543d480bf01a2 0x1bcc0d781b31496 0x9d445b878504ea 0x5ce52586570f5e)))) (q (q (q (w 0x5ca0e7c5eb0edd 0x1c0438887310646 0x281c4c285df11aa 0x15dc34a82cd05aa) (w 0x1f61df807c82e7 0x147428d804d03d1 0xef624789e485bf 0x11421dfc04d0581)) (q (w 0x2b5a29ec4cb06e2 0x3c003834712fa 0x163c228459b8016 0x16ae26383bc8b53) (w 0x3340a2801b0871 0x1a7c3f886a70c36 0x4bc09683468b87 0x50c00b813e8b8b))) (q (q (w 0x25c43148834802f 0x18ca01ac0350072 0xdc1a045c9929a 0xd064d2813f028a) (w 0x1756295804d1305 0x10cc01b801b0689 0xd1609f81450872 0x2d212ec25d0c61)) (q (w 0x17662128287025a 0x147a099c0a90265 0x1c6c1bb81a70356 0xe2c50d854a8357) (w 0x1ca22a5c3771462 0x148c32945e78212 0x179e2f387248bdb 0x17e62d385db1219))))) (q (q (q (q (w 0x240a061c0c3159d 0x23a44e946078932 0x126424683ac8c3b 0x191e13a8a088c53) (w 0x194605e80cd0bed 0x284a265c4cb1425 0x16042254653898e 0x261c453833c8ccf)) (q (w 0x19f607884408cd7 0x1876209861d0f45 0x180c34ac7af15ed 0x2afa34bc6a70d3e) (w 0x1abe41b87af11ea 0x1e3a34ac8370d29 0x1d0a35cc00508fa 0x1f4c3a146d7904a))) (q (q (w 0x85400046db8f1a 0x184c1778447002e 0x12ec53583990caa 0x85608587590f0e) (w 0x421bec37d0a8d 0x1c7410a876914f6 0x1cc436b86ed0ec6 0x1d0c163874f053a)) (q (w 0x1e3436d859d0e22 0x72a10ac78d0f66 0x151e2218a230062 0x72c1ae8a471391) (w 0x1f22a3c547005a 0x6fc30481cb0026 0x14d412d82dd0bea 0xcfc17c83390b66)))) (q (q (q (w 0x165c46a8a2f0fbe 0x195c398828b0f0e 0x5e430186cd106e 0xa54321881d02fa) (w 0x1c0406382f5035a 0x74c405407d8dda 0xb7651f8710837f 0xdc451c8a590395)) (q (w 0x1b5420682dd0ed2 0x1a5432b869f0fbe 0x129c3c7894705ee 0x6b403e84a9092a) (w 0x1e743b887310516 0x5a203ec78d08ea 0xd7452341698062 0xa2c03e854685bb))) (q (q (w 0x224446b814280fb 0xb744f945478226 0xbdc28b889085bb 0x145e39881d311aa) (w 0x165c28b83e70efd 0x6b40e581c70476 0x1674166874f0516 0x12a452587008397)) (q (w 0x1be43d4878f0caa 0x1da4388871d0d8e 0xc40b48441083a 0x1d3c13a81cb01e2) (w 0x1f40d6859d059a 0x1c7437c407d8f1a 0x16d20e5c74f04ea 0x180c3d386cd0cce))))))) (q (q (q (q (q (q (w 0x15440e542cd8c7a 0x2a943c78711035a 0x1d8c10a807d0f1a 0x72e24a870080fb) (w 0x1a10ac12d0f85 0xa521f3c4a7092a 0x23228bc0c70602 0xf7c1b7408d8842)) (q (w 0x13841ec83f686df 0x131c52043df89ce 0x16d61bb8ad6898f 0x10fa304c35f0cf9) (w 0x20bc3c74667892a 0x19f617b82f50e02 0x1b1e21080e7087d 0x1b5e2808775125d))) (q (q (w 0x1b6e01680ab0691 0x256a378c275116d 0x2b9419e46f58bc6 0xb6608682d88def) (w 0x12ba37fc5491679 0x1a381c39d074a 0x22a1b8c97d06e2 0x61445f470784ae)) (q (w 0x61e0ce8186830b 0xe82389c64d1069 0x95411043a194d6 0x1c6e00180fc8e33) (w 0x15fc2be823f0e31 0xdfc4e6471985c2 0xc4623e831086ff 0x26fa38ec4031359)))) (q (q (q (w 0xfbc38347338a82 0x1c1e3dc87a487df 0x1cfa39ac793103d 0xdc422b473796ce) (w 0x1cfe03489b08e77 0x255a26bc39d09ad 0xaf23a1c55909a6 0xe3a3a9c287025a)) (q (w 0xb621c7c06106ea 0x2438d42d988fa 0x1dbe2d684728e37 0xcf419f83251571) (w 0x176c3ad477592ca 0x29b412a88848eb7 0x176c3c1c5a70ba6 0x35443588ac8f0b))) (q (q (w 0x1a7c3f886a70c06 0xd7c2e289688f13 0x147c1c28a288b8b 0x1e4e28081ff040a) (w 0x15f42e785af1609 0xb8411982008f2f 0xc9418f85f48403 0x1e961bd8ade8beb)) (q (w 0x21ea3d6c42710cd 0xad42fd47b9884e 0xb023e1c27f0542 0x9560f288fd04aa) (w 0xb061f4885f001d 0x1f1621385010a3e 0x9fc17082b30541 0xf2c4f4800e85c3))))) (q (q (q (q (w 0xa641e5c50d0a16 0x162c28080b30f2a 0x109c05884250842 0xb843e2851c8163) (w 0x2b628080ad0162 0x16c428f82c10a39 0x140413f80ad0b2a 0x1e5414e83ca8163)) (q (w 0xb9405887c30152 0x165417382e30b62 0x2b613f8501015a 0x14040f287b10441) (w 0x2bba058c0ad001a 0x95415e8221053a 0x2b4006827f0152 0xa92059c5010162))) (q (q (w 0x7960e0850b047e 0x2cc0f28b1f0441 0x140400680ad0162 0x14043d240ad84fe) (w 0x79c5aa83488163 0x140428e851b034e 0x18fc3ab40b3815a 0x2c41a385090aca)) (q (w 0x2d5405980ad0a02 0x18fc39240ad8a02 0x2b40d2850b0aca 0x22aa056c5010166) (w 0xc2c15240b18846 0x1c5c19840b38382 0x1d920f2c27f11b2 0x1c6a0f3c761000a)))) (q (q (q (w 0x107c220843d092a 0x105423d846484ab 0xb0614285628533 0x8c4dc858f0881) (w 0xe44206856900ea 0xd1c1c842e18716 0xed440f42e58692 0xcfc19c85bb048a)) (q (w 0x16da173c225129a 0x8a617d83370452 0xcc624684990d75 0x104c08987f90561) (w 0x6960d286da866f 0x194a1e5c5db12ed 0x176c16d44158846 0x109e100871885b7))) (q (q (w 0x166a232c4d30e0d 0x69c2a5451f875a 0x6a60d481e4834f 0x41a0f2c2630911) (w 0x84c12e41078176 0x97625d83a08427 0xb9a109c21304c1 0x92c04542619296)) (q (w 0x1bd2045c0a30136 0x14d451d409b8812 0xd3c2168a2f0d2a 0x1cca051c2f70f5e) (w 0x1c4c349424b86b2 0x147412382de85cf 0x16b418942df8af2 0xa1c0b543138bc6)))))) (q (q (q (q (q (w 0xe86422893482d7 0x22ea216c34f09b1 0x91c28e448990a6 0x147a123c5890a66) (w 0x16d41be88c306b2 0x168c22e85b889b3 0x14ce1b0850c88bb 0xb7a2a5c0e51449)) (q (w 0x140428d81bd0706 0x112216fc9bf137a 0x1074537436f86de 0x73e0e785968707) (w 0x146e1c583c90df5 0x27222b1c49d13cd 0x1e2a2c4c41f091a 0x2722c5c78f0212))) (q (q (w 0xaac08c425784ae 0x16564c586148233 0x1e2a2cdc2130675 0xb4c3c545b18b3a) (w 0x12343ea45b18b62 0x3cc40945b5883e 0x15b44ae45b78932 0x16e60948a4c8adb)) (q (w 0x248a31fc27f0579 0x512329c125084a 0x23321f2c13f07ca 0x1b6e12f82fb0a72) (w 0x153237dc0ed02bd 0x27921e8c24107a2 0xdec4cd47078bc6 0x1bde06d86f68e27)))) (q (q (q (w 0x60a38cc0db15c9 0x302399c2f104f6 0x23c415640c18226 0x9a23e1c7a90f4e) (w 0xfa445d426984da 0x1f1e32886368f8b 0x21e23e8c1610169 0x1f962c78a47004a)) (q (w 0x1a8e17e84830d45 0x165a3f6c47d1579 0x1fce2ce85778aee 0x139a3fcc543150d) (w 0x150c4e547ff8906 0x202e12d8632900b 0x120c17e826109cd 0x9140c781f0901b))) (q (q (w 0x2534112833f0672 0xc1af8350831f 0x208e4bf863083e3 0x1b3a042c2410109) (w 0xeb41b8424194be 0x20ae2f4884a875b 0x20be06a830113ad 0x105620a84cb0015)) (q (w 0x213a265c5010f61 0xc8c37847b18bd2 0xb8e17182208de3 0x1cda41cc4d311e5) (w 0x11f42194317862e 0x3de07b87cc8867 0x215419980451491 0x11cc41347cd8812))))) (q (q (q (q (w 0x1992239c5ad09a2 0x134452046658776 0xc042438830907b 0x204e24c88129063) (w 0xd02421c3750715 0x13341d0434192d6 0x213e1bb846c9097 0x21461ad80691491)) (q (w 0x214e0218041057d 0xe2a42ac2170a99 0x131c1b84857868e 0x1baa433c12d11c2) (w 0x26142cb45b18b62 0x1ee63dc800e8dd7 0x1f2435c1a30dbd 0x159428586ed1192))) (q (q (w 0x269c2c581a30b2e 0x14044dc80ad0e6e 0x159634b84e0815b 0x2b637588c10159) (w 0x2b428089a70f65 0x1a5e00882d6815b 0x1cda31cc2fb0c71 0x1f740e8487b91b6)) (q (w 0x7d42c28139067e 0x41c41b8abf052a 0x15602a82f70366 0x1dc2083c0110e6d) (w 0x7463ce81398212 0x11434c815305ad 0x7d642a857882a7 0x279c2c789e907cd)))) (q (q (q (w 0x171417040f781ee 0x11141bb837f0356 0xb2c0d1859703a2 0x19ba170c6eb0b3a) (w 0x23844cf858f121e 0x2b41bb82e10ffa 0x165c2ef86eb042a 0x40403b80b8842b)) (q (w 0x4fc1c9866f0636 0x1854206871313de 0x15c02a86d50cae 0x6cc288830f009e) (w 0x23542a8873105ee 0x1bac2ce82c70e6e 0x1ddc0e882150ed2 0x1562cb85df015a))) (q (q (w 0x1abc34f8a8d04e5 0x1ddc0e8843f08ea 0xbdc2a88731015a 0x1bac2ce82c70e6e) (w 0x1de2cb85df11aa 0x163c21087a50cdd 0x1bac02a80b700ee 0x1562cb85df042a)) (q (w 0x1b3409f818f09c1 0x180c32b86150d3e 0x120c06385170d5e 0x1c0203bc1b305ee) (w 0x1544398807701ee 0x744464876300aa 0x1cdc3c380ad0eee 0x177c46a86eb11b6)))))))))) (q (q (q (q (q (w 0x68c37640558b2e 0x177c375805500ef 0x1ae44f140558b2e 0x2b63b4841300aa) (w 0xe4a05cc5190dd9 0x9d445a418f8ad2 0x143e4858a842b 0x18f43d48afe84e7)) (q (w 0x2b605687b285c3 0x1f4c39b88c911a9 0x4ea05cc0b90b2e 0x190c30c87110216) (w 0x1bb402787a3019e 0x1e3c515839305ee 0x1dc44618a0115d2 0x1543e987370172))) (q (q (w 0x1a5a05cc0ad06ee 0xdfe39882a9026e 0x1e3c17684970311 0x1be437989470e02) (w 0xc8c1f1802b0956 0x11b44fc82750366 0x53439b871109ae 0xb4c54481470296)) (q (w 0x1e743b8837f0dda 0x94c2c787fd08a2 0x1ddc05c87310b3a 0xddc22280550552) (w 0x1e4c0c7402b815a 0x1b5c2cb859d1066 0xaa405683770056 0x2abc583402b80aa)))) (q (q (q (w 0xb9417681e31556 0x20a405b88cf116e 0x1c44233846f0646 0xd7c1f18947065e) (w 0xaa44fc8a0f0726 0x1cdc02a82750e52 0x1d8c2eb807d0fa6 0x251a056c3770056)) (q (w 0xfac21f8a0508ce 0x7fc3378521119e 0xddc056806100d6 0x1d8c2ce85d7083a) (w 0x87442d40ad8056 0xf43c782f70dda 0x1cdc28c80ad0ed2 0xb5a01ec0550fa6))) (q (q (w 0xaa4363843f01c2 0xb843b440ad8842 0x6cc33e8a31051e 0xaa439b82d704ea) (w 0x1af205cc4210e62 0x15320a3c05704c6 0x14542bc4189847e 0xe4c1b989470f5a)) (q (w 0x44c0a386d4831f 0x13b43b88011081a 0x251445387c283ff 0x1b6c43086550182) (w 0x44c24a87011106 0xdcc12c8769128e 0xe4c0c7836906ee 0x16f43c7818903fe))))) (q (q (q (q (w 0x1bb41528a0505da 0x2e4412828301ce 0x11d42108787140e 0x1ddc01e8731015a) (w 0x165c2ce807d13fa 0x2e602a802b0ec6 0x63e0fe856b0a41 0x1a9c4ca84b91019)) (q (w 0x186430d87af0cb6 0x44c0a187010c2a 0x2cd400888cb08b6 0x1e742bc87710aae) (w 0xe241c28189031e 0x39c04686ed140a 0x1ca41548a07104a 0x2e402784210012))) (q (q (w 0x1cc405685bd0f1e 0x165c02a859d007a 0xac3b1807d13fa 0x129c39789468023) (w 0x86c18a81e9092a 0x2415485bd0022 0x165c2ce803d015a 0x2602a802b0ec6)) (q (w 0x4614180e70549 0x1b5441b86570fbd 0xb5c33e806f157e 0x27f43bb859d0552) (w 0x2e4210803d0e62 0x24008873704ea 0x154015876300fa 0x19402d866e8013)))) (q (q (w 0x1961bd89a08023 0x194172835f14e1 0x2401587630e52 0x110c07d82d680cb) (w 0x1a8c3b840ad955a 0x1e3c27680b987e2 0xf0c380894702ce 0xdcc17280ad07ce)) (w 0x1ca41ca839106f6 0x62639886d504c6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555023565875363844),(2,16979255381),(3,119860593524869),(4,139654688727187),(5,119860593524871),(7,119860593524883),(8,139647775809673),(11,153933305790469),(14,9887797135016103903245),(19,1040452474497532052),(20,11843233081519421972505),(21,139654688727125),(23,1026937276561793160),(26,28412966742127634680979463),(29,76473081297118850762317849),(30,139654688727209),(31,1076480171736342663),(42,16711999542),(44,9335083945472764264652),(50,1144051210053099656),(59,139654688333848),(62,17047003220),(63,7674638256169058181253),(66,130302598029444),(67,9408979014205906002082),(69,62871743399174749788635270),(70,117111143178387),(71,1261054628464893974),(77,140203236532400),(79,3579091739247865643028),(80,1139547059999383758),(81,126038965866607537734197269),(82,26296055177628833498177540),(86,66498779274587248883204229),(88,1139534965237276850),(89,9335083925129450070164),(92,9371954910668337315869),(96,1445703312832929799),(97,14647097636781151133702),(98,139103590588564),(105,9445872497403442348194),(108,119687567288493311217205314),(109,119996218156275477900419097),(110,1116979029519540358),(116,262463237744553761983627837444),(123,127007888482437),(129,1261054626988498963),(131,8412152194057900466201),(132,2089209),(135,3456759802610970293228846808983953707041439748),(140,421967749342211455522458759613479662010372),(144,3800421137435417001991),(153,963853893275656326),(154,963869838073323654),(156,16711942240),(160,1391626030229389320),(163,270238519308501009),(169,527422607621212879683033669769),(174,7932928714642595979400),(179,139102919499972),(180,120960574595205),(181,8080498149338322731155),(183,1126026365982359730),(185,9482761497894420971673),(186,1031448574247477381),(187,1441203012210237461),(193,279256165937201174),(194,4612172441276031361046),(195,1153045214430175377),(196,349852480869354951663776508414546748244104),(201,1153061709319733421),(202,3210003715043230949396),(209,16711606425),(210,896314743211597958),(211,8523364151436378431641),(212,828762948898046100),(213,15503482966),(218,1387164214124494893),(223,11437445226701668032534),(225,1062975419295572101),(227,810742502202318980),(228,1026915284316102788),(229,1144035816085561372),(231,138555176222816),(232,2039904),(242,279245718563242001),(243,139104865665236),(244,819750800968704134),(245,1035923583082487942),(246,1035927981732978822),(248,1035945576334688389),(249,4612122901679794528278),(250,76171108312835801694470319),(254,833265998501306502),(256,105016045478050),(265,262470492148165809932799000625),(266,1387177408398270484),(271,123708212650120),(272,102266259734690),(273,1441321209106374676),(274,1711543788650594349),(276,14020966716627682312237),(277,15385147558008279416877),(278,37782068178760806374227988),(280,9150544413602230616196),(284,13825794191),(288,633894821798364755262734704836),(291,77078282337941328869294242),(292,3210003715043230998553),(293,15504023757),(296,435579043897361968613270922093486078681105),(298,8080633278769633886343),(299,72240992360238507778736264),(302,29319845718411576177057817),(304,7708107968795103873711117114556476),(308,102266460979345),(313,1531277205459083284),(316,247727118509875222),(326,227799103071384261606796066828),(329,28412966764657727445843988),(331,15436906723),(332,15385147559110341468186),(335,1396146124611641369),(341,1396172513025081391),(352,860288146155643045),(358,93394131737687874263891990),(359,1860039978256883743),(364,4612122915425703157785),(365,9408979002109734609058),(366,8449568151446926557316),(367,8781713155606768435381),(369,1130507421997170850),(370,729663413110751364),(371,1544782504635187231),(372,270246217769074719),(375,3468235600881009205267),(377,28412966764657727714304022),(380,175924880678941),(383,1153060608197550268),(387,1139514621251829917),(391,2213847999418284015624),(392,4612122919274128515092),(393,140203236532443),(395,9408969982263881269300),(396,3210003715043230998548),(403,118211594346631),(406,9445881522747390468275),(408,1117016417478811854),(409,1035950524204638342),(411,26297272838396777641328665),(416,58492928527080002236423596970835386388),(417,262474421489161483201370275844),(418,6896712543703496560642099014475796),(419,887298196832829572),(420,896305396087570564),(421,950348591616016516),(422,124804368744580),(424,1035945575193837702),(426,6896266878942124191754822730432516),(433,1022613434336321741398120587289),(434,6641530511650326749316),(435,65894242622850078675615876),(439,56826647007790112698964401252586405894),(440,981902929958592674),(446,127008962699471),(448,1035945575865442438),(449,123709488275661),(454,936857587298803857),(455,8449568166842706763911),(459,184724061036560),(460,3468379729263627280404),(461,15053020595190753755202),(463,923326993851793540),(464,9445881505702342918306),(465,932334193106534532),(467,1148556458747240655),(468,986377388634980484),(469,846777897163571333),(470,981902930092851399),(473,193520556818509),(476,9445881522749269713084),(478,1153060607929073883),(479,7342659925882862485639),(480,436899747228737567),(485,140204712624301),(486,114362363879569),(488,138554371768461),(495,12988021090698809409552),(498,123622995624126564679229460),(499,995412629462950021),(502,1148557009844699232),(503,16040190086),(508,123709689569413),(517,15089733919008555704326),(519,1153045214564393105),(520,3579091736498750930966),(522,1013428127752880263),(523,1540281106178498585),(524,15369674915),(531,1153035866635477154),(532,1148538315932745878),(534,114362497409033),(536,13960249479),(537,12544348973407935283220),(538,841883854657747412419073966085),(547,1261038134985170951),(556,1031424932129742981),(558,1711436584253612092),(559,14631444613),(560,6308091860250353609142682482032660),(562,9445881514500583710918),(566,13960265861),(568,140204712927439),(569,631415919036265032420110344324),(571,1585320401255964703),(580,9445868003702574022853),(581,12618036868861837647879),(593,936856487049109669),(598,77078171616918101954863252),(609,262472306053458110236139733022),(610,262472003637517751443241058334),(611,123709756727446),(613,127008962420909),(618,74960115822792146969419805),(620,127008962781399),(622,1148541614467727558),(623,114362498097287),(628,9150021960307166560281),(629,1148536116506837125),(632,77681785940469776760602760),(634,107),(635,9408852909568585629841),(641,139653412593705),(651,11363757328497979400217),(653,1026942225304125638),(655,1013429777355882700),(659,201218077605934),(660,227056332455986),(661,140203236565190),(662,9408979012006949699732),(663,1144040762948034725),(664,122060220588167),(665,125909249327237),(670,123709488251087),(675,26296350433634148675690504),(677,120960574529683),(680,16711606441),(682,102770058275970783923052564),(686,1153051260939264175),(688,1387155418165714973),(689,123709353599109),(690,37782510954696407897251876),(694,1040455773166641329),(699,136901614051380),(707,1153045214430208153),(708,125909182669013),(709,2064508),(714,1265619802891370516),(716,17114800312),(717,53171269989668312690467251900895428666),(720,1148554258851471495),(724,124809469681862),(725,1153060607929049303),(728,138550612819992),(730,1013430326977274009),(731,1013427027905519769),(732,968375085693083783),(737,1589821251701121029),(739,1139540463332327612),(740,119697676230352541267116076),(746,140203236565127),(748,968374535534575763),(752,17114800353),(755,163),(758,8412372896833289904169),(759,27808430166937916458303496),(760,1787965337157812228),(761,4612100396326377136148),(762,1751958533391613983),(763,1823994134176776196),(764,140204712960188),(765,7748447747163028619411),(766,1031445275242373253),(767,563000536660877337),(768,175925887311881),(769,3547445),(770,1126024165952250003),(771,1153045213960839328),(772,117112082473093),(773,3318029),(774,2988723844902211919876),(775,7932928713543084351635),(776,936862535100989575),(779,3449113),(780,3514649),(781,3547417),(782,26297272838395678129823769),(783,3416349),(785,2039932),(786,3547421),(788,1013431426489106595),(789,3547423),(790,2629929),(791,1769972931565568044),(792,32039854998555396720312336),(793,1783483730447679532),(794,14499618272979467206722),(795,1819512527466643500),(796,15089999660526044921902),(799,828762948898177174),(800,1153061709319626942),(802,16644710416),(803,562984041973194774),(806,3547447),(807,1261055727171215367),(808,14942245541958624911366),(809,1148541614467260563),(814,3547457),(815,7932928714643804045465),(816,4612172460519632535612),(817,11363649242107258052628),(818,490947339595644932),(819,986405430476644500),(820,3318097),(821,122113314174698170788184105),(822,269902968788186869195566759980),(823,139647775719556),(824,14610298737421724516418),(825,1035908187637710950),(826,127008693756039),(827,9335065928322052685958),(833,187479550820400),(834,1261030437330010129),(835,1531305793096949828),(837,15790975927630359339028),(840,3394583760612538630164),(842,15385147558008749203492),(845,51177427936563469212387987540404125700),(848,2892057),(850,125908377272456),(852,3383655),(853,3481959),(854,2941237),(855,126035128835757662777286697),(856,1878069770868924493),(858,125909182619784),(859,1153045214095073440),(861,136354073264332),(863,125909182128261),(864,1116993323170717828),(866,1396146124611698719),(867,120960574726291),(868,846777897297813668),(871,1153052361860325581),(872,562984041973194790),(877,563005484932898857),(885,16711598134),(887,1148541615004549255),(888,270246217769017364),(890,1148544913673683120),(891,53174799168554637821224831493932834841),(892,562984041838952484),(893,7859141725703172726920),(895,140751247114413),(897,1135030266232430748),(899,140202833854684),(900,126459138351134),(901,1139534415011561648),(903,3579082729298824781846),(906,101166009729078),(907,77075810226508334890238102),(908,5679337158002905140103077129609241),(909,810733705035423879),(910,140752857964720),(911,1396163716932083743),(912,140202833838287),(913,1008928926910300366),(915,140754602811568),(917,101715093651496),(919,15503843494),(921,562984042241646614),(922,3813571725788089097428966604677465285943738412),(923,1474612),(924,76169374120719644240347284),(925,8191336271656999207062),(926,279253416688271382),(927,950348592085876873),(928,122060220833942),(929,140204712845519),(932,562980193548156959),(934,9297978721614351212598),(936,1148557009844887733),(937,968375087236694163),(939,136349240836228),(941,140204712829133),(951,9408839397670124757139),(954,6490680590218210865775342847918111),(956,64382089111547529435299997),(961,9445881522747390787746),(962,1148557008100360354),(964,13023838211936069525533),(968,175925887426591),(970,855785096552554646),(971,77380661366792630117408930),(972,1540282755446382614),(973,114860497212369227316109380),(974,2040033),(975,3468379737509561810952),(976,12618009843414641926169),(979,3383639),(980,3383607),(981,1116922946707988488),(982,1017935026518900883),(983,3416445),(984,1139534415682732237),(985,17047691360),(986,130857387319462),(987,1261055728110739476),(988,8338856175002692501651),(989,4612068857384486019092),(990,1540282755446104086),(991,16711843924),(992,1153060607123431581),(993,15237402456538739040278),(994,77380550641284494938177735),(995,2150145887743171632728846970822662),(997,123709488226454),(998,77379738971042699642724512),(999,117112082702469),(1000,7748434234164989026331),(1001,16711590057),(1002,990909030104211609),(1003,140754199945369),(1004,3468402264857574031380),(1005,139103322087600),(1007,175925887311889),(1008,140204712886460),(1009,4612122919274128515094),(1010,69218862436280206116585609),(1011,140204444491960),(1012,17114833145),(1013,3449141),(1014,12544348973408069525572),(1015,2548021),(1016,3416405),(1017,16711360564),(1018,3514721),(1019,436900847075950640),(1020,1153047412648288401),(1021,1873550777609060432),(1023,1585335794821365789),(1024,227806659927749087301724176396),(1025,120960574963917),(1026,1153047413789163693),(1027,1031448024155627655),(1028,1148541614467235975),(1029,14610298719827592052777),(1031,1585320401323122719),(1032,2287666510257906286612),(1033,123709353992340),(1034,1860020734655873062),(1035,140752589652128),(1036,1265559329550417942),(1037,1116976830227316788),(1038,3514653),(1039,262470492037476332793191841836),(1040,1153061709118496958),(1041,63145226128565795207236617598166122512),(1043,968383332164452484),(1044,120960709206164),(1045,1139541562978214096),(1046,21476401329),(1047,11363757346091440709661),(1048,11400650854581838192669),(1050,1396163716931960863),(1051,3416373),(1052,1148554259388358860),(1053,1153060606586618013),(1054,140202431144086),(1055,139103590686896),(1056,117111746961555),(1057,114363102429319),(1058,1148522920622260386),(1059,3514709),(1060,136345280520215),(1061,77380661308241984993198242),(1062,7932991765588678590617),(1063,127008023117957),(1064,123708816695429),(1065,855785096552194183),(1067,7674737336459633672324),(1068,85838345315539249942134796),(1070,37783433282875301464145940),(1071,15369781453),(1073,16711860310),(1074,140753461944496),(1075,8302003219251651166355),(1076,117111746961556),(1077,1121512867729408024),(1078,9187433413538822389784),(1079,27649359932),(1080,12544348967910376710169),(1081,68725651234847),(1082,563017030140674077),(1083,828750302903738501),(1084,125909249728676),(1085,16711606324),(1086,13758922888),(1087,14295867528),(1088,9150148063843364085785),(1089,175930249445405),(1091,9445872477612233072813),(1092,1711498158918287452),(1093,1139514621721690274),(1094,1396149973036507155),(1095,4612235510914550038588),(1097,29058646064),(1098,828762948898160788),(1099,1396149973036736550),(1101,1126024165750956215),(1102,1396146123605008409),(1103,3514711),(1104,1013418780964036744),(1106,127008962699430),(1108,3579091739247999860806),(1111,436900847075967036),(1113,11363757346091440709657),(1115,279256165802983444),(1116,140753461969069),(1117,9445868003702574022860),(1118,1153061709319880894),(1119,563017030878871612),(1120,2072825),(1121,127008694296791),(1123,114860497212360430753120276),(1124,563003285439946777),(1125,851279847053607069),(1128,1711436584052219964),(1129,15385147558010427047996),(1130,17249017980),(1132,828761849185280148),(1135,154487894016080),(1137,93695551328666361425813529),(1141,3210116313280386637844),(1142,1117010917370028164),(1147,1878069769794920477),(1148,15385147558008749203476),(1149,896317493198864519),(1151,828754151395762311),(1152,6789217068524942598277),(1155,85837127803408787481796628),(1156,16711950520),(1157,279256163923705876),(1159,127008760733831),(1160,959382182505652377),(1162,1022418282630906004),(1163,140753462108336),(1164,1013430327111630998),(1165,1148541614467629206),(1166,1711436586065502237),(1169,1148541614467727510),(1170,626473526762809314453939830934),(1172,77075810226509984157679766),(1174,15101116552),(1176,127008693616775),(1177,1441220602986995729),(1179,27808430076882417189330964),(1180,16643514423),(1182,990909030104211613),(1183,140202162667727),(1184,139102651064525),(1185,990909030104211589),(1187,139652608147660),(1188,1585335794821406800),(1190,208915598639163),(1191,127008023117960),(1192,16644784337),(1194,1153060608197230779),(1196,140204712902846),(1199,140203236540631),(1200,990910129817165981),(1201,108312969494662),(1202,175930249535519),(1203,1148555359436914878),(1204,127008023158934),(1206,1117016417478754461),(1207,140203236311206),(1209,76170591758968490734878868),(1210,9408978992213727133853),(1213,175930249420817),(1215,14021056788617746849869),(1216,4612122897829893218329),(1217,140203236565158),(1219,1819512527466668073),(1224,1585335794821480533),(1225,1585335794821341201),(1227,140202431144134),(1228,118211795656837),(1230,66498779337645340180627590),(1232,13288743047),(1233,12986944727637142265879),(1239,999917328870596761),(1241,3579082729299630088214),(1242,37782510954696409709248534),(1245,1585320400987488287),(1247,129757876101316),(1248,118211795796118),(1250,127008023118020),(1251,125908847091925),(1252,125908847075538),(1253,140753327890608),(1255,563003285842878486),(1256,140752589668512),(1258,1126026915805282482),(1259,1387141674270367764),(1261,120960574963845),(1262,7268863942938726662278),(1263,175925551824927),(1266,140752589668572),(1267,120960574529669),(1268,15503999183),(1269,140203236540623),(1270,1153061709118496990),(1271,175930249560117),(1272,1153061707440578750),(1273,125908377288852),(1274,1387155418031472669),(1275,8449626707038980866180),(1278,127008962683044),(1279,129757741752484),(1283,67),(1285,562980193548099606),(1286,175926021529617),(1289,122060220809351),(1290,270246217567690774),(1292,139103590695076),(1293,118211594215559),(1295,13893140616),(1296,125908376821907),(1299,9445804952206936891567),(1302,130857387614374),(1303,1711436585126035509),(1304,127008022667411),(1305,7563957791726800871560),(1308,125908511531215),(1310,720660063086346375),(1311,1585320401323089951),(1312,122060489285782),(1314,1153061707843354835),(1315,8449559153044570308740),(1316,15101100168),(1319,140204712960220),(1321,15369609380),(1322,136348636086288),(1326,55617266207344130883035289),(1328,125359158239381),(1329,1139527816062607517),(1331,15385147560759206117436),(1333,15237433991081979469849),(1335,123709354033357),(1337,140203236565207),(1338,1261030437329993745),(1339,950360688592978068),(1340,1116994424628510761),(1341,125908511531156),(1342,140204712976574),(1343,1153045214430617760),(1344,3579082729299630088217),(1345,1116972981131706408),(1346,1148554259522642124),(1349,954862087519248519),(1351,1116978477884252253),(1352,27808503967456348474646548),(1353,1261055726500126728),(1355,8781690611767021191318),(1356,130855843766437),(1357,19948751844240868136501252),(1361,122060220588179),(1363,999917329071923353),(1364,1031427681043259561),(1366,120960574496901),(1371,120960709206149),(1373,7859159753297432559769),(1375,11363649245956354228265),(1376,1261038133911388179),(1377,32947139744644019507281964),(1378,262463237744567271133242507268),(1384,10330568516986596392967),(1385,12544240884268099321933),(1387,15101116612),(1388,122113314174700370147098665),(1389,824258248752439446),(1392,119688268305299409180672066),(1393,139103590449316),(1394,1783483730783207455),(1395,140203236540614),(1398,1153061707440324783),(1408,633902378470293655521213210786),(1409,1261055726500126740),(1416,1144000073769394261),(1417,15089819494548301324294),(1419,1116978479696093205),(1420,136345952182359),(1421,136354475008087),(1423,127008761045158),(1424,60150848751903525773131908),(1425,9408956494009484419229),(1426,9150148063845512028215),(1431,1139536614907412644),(1433,3468379745757912539167),(1435,2535563671855448907461402672087084),(1436,77380661330759434448011398),(1443,1139547060267884750),(1449,136349710696585),(1450,125909249466501),(1452,130857387548838),(1455,1391748630138003476),(1458,139653413634089),(1461,136354877710377),(1462,136354878750761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749861,get4 s2749861 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749861 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfec4a380b90395 0x23520c7c4ed0f1e 0x98c0c7c18f0b66 0xe4c1ab87310daa) (w 0x6241af82e506f6 0x165c2ce803d00ca 0x1ca400480550552 0xb5a0e5c02b0ec6)) (q (w 0x1c0421f80ed01f2 0xfec4a380b9083e 0x1b5413188c10f1e 0xdec1c983570e62) (w 0x1940c4835f05ca 0xaa42cb859d007a 0x1d8c394800900aa 0x1963ce81cb0056))) (q (q (w 0x2b42c7890f0695 0x167402a82a9087a 0x2b41e1818e815b 0x1d8c2cb87290712) (w 0x4436a82630056 0xf4398800900ca 0xa941768146815b 0x1bb416b81130173)) (q (w 0x19bc22080690b26 0xe2c3b4837b02a6 0x1ca402a82a9138a 0xac3b1859d00fa) (w 0x4436a803d0e62 0x51e056800900ca 0x1cc403e843b0171 0x167401e82a905ae)))) (q (q (q (w 0x4436a890f0b22 0x1044b487690226 0xd7c337805f0dda 0x240158763028e) (w 0x235205cc05500ca 0x1c0430c865b1106 0x9c05b80f90276 0x25a43b481130172)) (q (w 0x17c02086ed05ae 0x2b40a3835f0cde 0x13c00886d504c6 0xf4398800900ca) (w 0x15415485970b3a 0x1cca004c02b0ec6 0x1f4c39b4011863a 0x148401f8392804f))) (q (q (w 0x424004402b8722 0xf608f8a148013 0x11b201fc41f0ccd 0x1c1b3405587f2) (w 0x104024802a80cb 0x3ec0b48a768057 0x42c0a140499286 0x1960058064815b)) (q (w 0xd0205cc323126d 0xa243dc414788fe 0x5a6168873682a7 0x294a0c4c49d0a95) (w 0x63e20183590946 0x14f20e1c2350385 0x1f5c39b41cb883a 0x86e076886883ff))))) (q (q (q (q (w 0x1f1a10ec3ab0e6d 0x982129c1d503ae 0x3e439b428988ba 0xa3e20287b081f3) (w 0xb462ad8a270ba1 0x1cd2169c1090e61 0xcfc2c28277048a 0xa44111847913de)) (q (w 0x20dc47c87a70cb6 0xbdc30a86130c32 0x3ae075873684ef 0x23e216bc2f70be5) (w 0x9de30a82770902 0x223a141c2830e6d 0x1982170c5a308f2 0x22da18ac53707ea))) (q (q (w 0xcbe17a88750b06 0xd06105829d041d 0xd9e34486cd118d 0x121c1b3862502f9) (w 0xc26184873686ff 0x1cda0dbc1b70e6d 0x1e5439b42a38546 0xa861508736870b)) (q (w 0x1cda163c2c70e6d 0xa9439b40f381e6 0xa9e1538736854b 0x1cda07ec28b01f9) (w 0xa2c07f40f581ea 0x38e071873681ff 0x1cda06fc0df0e6d 0x3bc39b40e781ce)))) (q (q (q (w 0xa6e14d873681df 0x1cda07dc0fb0e6d 0x6ec39b429d853a 0xb0e16187368377) (w 0x1cda162c2c50e6d 0xa0439b427f84fe 0xc0e18187368503 0x1cda182c3050e6d)) (q (w 0x70439b41bd837a 0x7160e287368383 0x1cda0e3c28b038d 0xc2c39b430d861a) (w 0xe263ea87368617 0x1cda1d5c6c90e6d 0x244439b43e39196 0xfd6443873687d7))) (q (q (w 0x1cda1fcc8d90e6d 0x222c39b443b8e72 0x114649487368883 0x1cda22dc9010e6d) (w 0x4d439b445d922a 0x11be3e78736826b 0x1cda251c7790e6d 0x277439b44ab92c2)) (q (w 0x13b62fd873689af 0x1cda28ac28b148d 0x225439b45199332 0x15a64ce87368a9b) (w 0x1cda2b5c60f0e6d 0xa2c54545a38f82 0x116622c87368b8b 0x1cda2ebc9250e6d)))))) (q (q (q (q (q (w 0xcb439b45f395b6 0x17ee5548736865b 0x1cda307ca5d0e6d 0x298c39b46618ea2) (w 0x12b625687368ccf 0xea33ecb550e6d 0x21c39b403b8516 0x34e0698736810f)) (q (w 0xd9234bc28b13ed 0x2aec39b43658516 0x1a8e36387368d33 0x1cda046c08d0e6d) (w 0x2cc39b41a98352 0x95614582548167 0x1cda35cc28b0e35 0xb7c39b45b58b6a))) (q (q (w 0x18fe31f873685bf 0x1cda35ec28b0fc9 0xa2c16e45b18b62 0xb762db87368517) (w 0x1cda265c4cb0e6d 0x24f439b40498092 0xd061a087368b6f 0x1b1e3b080090ebd)) (q (w 0x14ca364c11f1415 0xd641e945338a02 0xc0c15240818102 0x11ac0b643038502) (w 0xf4e26689d082db 0x18e2235c45d0a19 0x279c11842f185e2 0x18e620e893e8463)))) (q (q (q (w 0x1c1a36ac2c50709 0x200c43346d7899a 0x1d5a006c41d001a 0x10741938ab70f3a) (w 0xeb422a400d801a 0x14f420a8131098e 0x1f2c48c800a8263 0x107409843ad86f2)) (q (w 0x3a006c383001a 0xe0c05487cb098e 0x4a41d6400d801a 0x3842f3843d068e) (w 0x341c1841d155a 0x3a006c41d087e 0x3424c848d0396 0x1c1a488568153))) (q (q (w 0x10240e5800b0c52 0x3424684990152 0x123c24f8370801b 0x4c62bb89088153) (w 0x72e2d684d10b9d 0x15521c1c0050b15 0x225a1d6c8370fe2 0xabe13a82af0316)) (q (w 0xe741d284b114fd 0x1adc5a384fa882b 0x9d417a818288ab 0x14f60de850e89f7) (w 0x1d9222fc45f0729 0x299a2aac7690212 0x11f416b82f70146 0xb5e075815e8147))))) (q (q (q (q (w 0x1a922bbc0ed13e5 0x18a651084190e7e 0x23e2352c3c3095d 0x19235bc3010906) (w 0x14241c883c507c2 0x1cfc20f858f06ba 0xf163148a210832 0x1c3435b84bb0ff5)) (q (w 0xf863b686fd0f16 0xe541c5805f0691 0xe4403986968c53 0x288420c8349069a) (w 0xf14304835d07d6 0x165c0b9859c8d2f 0xf0c00584930aee 0x2884304862907f6))) (q (q (w 0xd741e289c90832 0x155405b83e082e7 0xe44249837902e6 0xfac34b805f0016) (w 0xfc423a89f30aee 0xfec20489c90786 0x28841e286090c52 0x12ba0b9c41906ba)) (q (w 0x165c3c6405980b2 0xf162b3856f0b9e 0x1bf43a583010a8d 0x167415e86e90f16) (w 0x27fc0d6820503f6 0xf160278173078a 0x155209cc1390ed9 0xd940558457078a)))) (q (q (q (w 0x27cc01180fd00ea 0x107c233849308d2 0x102420683fb00b2 0xd741c8838b0786) (w 0x59c02c40ab82e6 0xf1651c835d1282 0x26627c80990af9 0x1ac01186bd13e5)) (q (w 0x80c0e343e186ba 0x165c0e5878c87d7 0xe5428785670ade 0xd74011802d08be) (w 0xd94229402394f6 0x107453d81730046 0xcbc0c5813a8047 0x190c310861902f2))) (q (q (w 0x42438685170fd6 0x2dc23a842b00fa 0x12bc52981ad14f6 0x119c3528395009e) (w 0xc041ae800d078a 0x14bc0c781c686cb 0x63e52981090b3a 0x1e2c37e83650ed9)) (q (w 0xe54012818f0dd2 0x119c25786a514a6 0x341bb83c50046 0x8e055817306ba) (w 0x961ce824b0701 0x15e43668535145d 0x71c28b82030c06 0xe1c1f083e91532))))))) (q (q (q (q (q (q (w 0x11d41ae83510702 0x5cc37480230156 0x63e3c581ad0dfa 0x11a44f981a513a9) (w 0xdcc1988059083e 0x8c0558025031e 0x2a641f58578804b 0x254401683e906a2)) (q (w 0x31429f80a10076 0x2ac1ae802502ce 0x8c3b281730dd2 0x15c43cb878c804b) (w 0xee2f1878c805b 0x15f404c802d00e9 0xf8438183e90076 0xd441998381070e))) (q (q (w 0x944fe8ae30a1e 0x2ac0b9835d0832 0x17942ba40258046 0xfa43ce87030a7e) (w 0x241a88381070e 0xd740558023004a 0x217c35a84ae8047 0x314145858f00c2)) (q (w 0xc35c825513e6 0x8e0b9835d0046 0x163c210817501f9 0xd74011843d0886) (w 0x287c005402382e6 0x14541a5885f00c2 0x17f42a5858f083e 0x8c1ae8419087a)))) (q (q (q (w 0xd2c1fd838e804b 0x106421080650a2a 0xfec421402d86ba 0x167c3ab403b8016) (w 0x10342b78075040a 0xe441c588790a12 0x27cc0728349069a 0xec0b98419005a)) (q (w 0x8c01284a7092a 0xf8422f402d86ba 0x8c0128495005a 0x19f41d1402386ba) (w 0xfc2c780650076 0x106407c886913e6 0x961ae8023011a 0xe2c21e840900b1))) (q (q (w 0xd241cf83a30696 0xd74011808d0832 0x100c2184025804a 0x163c237402d8076) (w 0xb4012403b8cfa 0x96011803b06ba 0x11a421585cf00f9 0xd7421e84670a1e)) (q (w 0x144a016c025083e 0x1edc0e986130d52 0x1ba43bd872d0e96 0xb42a781730aaa) (w 0x2dc287829d1642 0x140427e859113e6 0x106401d83a91426 0x8c21e8467011a))))) (q (q (q (q (w 0xda4012841f06ba 0x159c2e7878c805b 0xea42188469005a 0x119c04684190076) (w 0x107c1ae8023087a 0x1a843db402d804a 0x1ba43b6874b09ce 0xa7459081730aaa)) (q (w 0x1624016856f0a1e 0xfc423a89f3016e 0xea450985910862 0x119c04684190076) (w 0x107c1ae8023087a 0xa74287402d804a 0x1662cb859d0ade 0xb429e85730681))) (q (q (w 0x10c402c8045009a 0x23420c803b0752 0x8c012841f13e6 0x237c53a402d86ba) (w 0x1ba43b686d3008b 0x16401683911506 0x27cc05b858902e6 0xfc420f843d08ea)) (q (w 0x941d48431081a 0x8c04684190076 0x114374402d86ba 0x167c3b686d30e5a) (w 0x14240de829d0ade 0xfc4206802d10f2 0x10f405b84750862 0x162420f83a913e6)))) (q (q (q (w 0x8c046803b004a 0x8e0b9835d0832 0x96210841f00c9 0x143a016c04b077d) (w 0x1dea01dc5430382 0x1160e681d31306 0x1662de855d0881 0xa4a032cb190ec9)) (q (w 0x193c20540759092 0x172c580408d87ca 0x178c4f840998b4e 0x3160e082a48157) (w 0x3f6191811f09f5 0x144a0b3c2d30e59 0x13343c141738d5a 0x17a44f241758bba))) (q (q (w 0x6961098774831f 0x80e21c83b10689 0x8161ec82f70511 0x1a5212ac6870549) (w 0xbdc5178a670a0e 0xc1a144c7af08fa 0x100c2a2883b05a2 0xdc42ac84648517)) (q (w 0x25e04b833e85a7 0x121c20980c91521 0x20c44fa43078706 0x211c21b85850b02) (w 0x92438643338d16 0xd162fd81668683 0x1e6a1a8c74d0e89 0x13721aec7f10f5e)))))) (q (q (q (q (q (w 0x354199436586ee 0xe1e46087648667 0xa82108c21102cd 0x6f40b3438b8b22) (w 0x37c14182a2837b 0x6ae0d582e4871f 0xb962dc856b0ead 0xe7e09281290ead)) (q (w 0xe0a175c28105d5 0x163415043a38fda 0x74c4df877a8753 0x1740b341f783ee) (w 0x836106816680bb 0x6ae2228a310355 0xefe4af83770b51 0xf162e8882d10c9))) (q (q (w 0x11421f0c5571459 0x1f9a1f2c12b058a 0x15440b343e9858e 0xfc6204882a87d7) (w 0xe321dcc5a70771 0x9c0b3438d881a 0xd1e2f38346804f 0xe0a201c0090ead)) (q (w 0x26441c1441990e2 0x21e01180868873 0xe0a188c3110705 0x178c42542d985b2) (w 0x11462928ac2887b 0x19b2229c00d0e15 0x33c34844578a4a 0x1662df805888bf)))) (q (q (q (w 0x1c5a199c3010665 0xaa613f82a90e2a 0x16341fc82e30751 0xb5616a816685c7) (w 0x59a135c26b02cd 0x6dc0b341b98372 0xb2e1658166836f 0x59a137c26f02cd)) (q (w 0x1b40b3426784ce 0x1c6038816680db 0x59a039c07302cd 0x18c0b3406780ce) (w 0x186030816680c7 0x59a0ddc1bb02cd 0xb0c0b342c98592 0x7660ec81668587))) (q (q (w 0x59a0edc1db02cd 0x78c0b341dd83ba 0x7860f0816683c7 0x59a035c06b02cd) (w 0x7ec0b341f983f2 0x77e0ef816683f7 0x59a0b4c16902cd 0x81c0b342098412)) (q (w 0x83e1078166840f 0x7a20b3c20b02cd 0x7bc0f541e983de 0x7260f781c883d7) (w 0x9c20e3c1ef038d 0x3240a341ef83de 0x51e17b82768193 0x19c4105c479101d))))) (q (q (q (q (w 0x143411d81c684e3 0xb542ce41c78a12 0xb56039839084ef 0xd262f383470692) (w 0x1a62127c24f03d1 0x17b21c8c27f058a 0x19cc1a4834d038e 0x1fcc3ab8009068e)) (q (w 0x42433741c78eae 0xd521a4c757068f 0xb2432f434d8b0a 0x1bf458b890686ab) (w 0xa342c288008753 0x6600c801b002a 0x6e13582670441 0xe941ce87250e75))) (q (q (w 0xe7623e8a2e851b 0x3741bc81df1099 0xb24039812b02b6 0x11960f0820e874b) (w 0x279a1c9c0730725 0x125423943e787ce 0x119e31c83e7132e 0x11be03580610691)) (q (w 0xa7e31e87a9053d 0x1482239c25902cd 0x68223cc37b03c6 0x1b60ad815900da) (w 0x8420acc4070139 0x1044e044af84de 0xa1400d44dd86f2 0xd561648355041e)))) (q (q (q (w 0xa9a27dc35910f9 0x83227ec0ef0376 0x83a0f6c21103da 0xb0615f82bd0582) (w 0xa1415f81d90441 0x842142c717108a 0x6f42a642bf84d6 0xb06160820c8a0f)) (q (w 0x822284c1df00c2 0x12ba286c2b90402 0x2064568406380c6 0xb42088c11106da) (w 0xee42e084410786 0x1e0a1dcc5a70a8a 0x59a1e1c4d1092e 0x108c4d741b98372))) (q (q (w 0x154c23c442389a2 0x8840db821088f3 0x8220edc1db0086 0xf1c2bd4497836e) (w 0x2c7a121c5490486 0x123c28f43c783ba 0xbfc50c448f893e 0x150c135857e85ff)) (q (w 0x1afc4038348893f 0x29040a581ec895f 0x258c1ad84b10846 0x1cc1bc88271492) (w 0x194c20484cd0726 0x22e4123414b8332 0x108e2a982478dea 0xd220edc1db0411)))))))) (q (q (q (q (q (q (q (w 0x1e007800b000e 0x1324003400b87fa 0x3e30389d1099e 0x174264c0670691) (w 0x8d411d82108a2b 0x145e1438514846b 0x6a228fc1b70755 0x18fa290c12301be)) (q (w 0x4be16181df025e 0xc2e161830b0a3d 0x84228fc3b9000d 0xc0c13381db0992) (w 0x1cac1c780eb0c1e 0x12dc14c41db837a 0x576164815c8533 0x1a147c28f000d))) (q (q (w 0x176c3a183c30516 0x2a40a5428b8b4e 0x178c4f284f90726 0xafa054c4cd0812) (w 0x164412a414b836e 0x956287850b069e 0x128424882d3000d 0x13342f189e50bce)) (q (w 0xb4e0cc82d6857f 0x1fc43d788d10865 0x1cac16942d788fa 0x80410342d380e6) (w 0x1340f64207856e 0x1344003404d841a 0xb541b081aa8787 0x22940f1837700e6)))) (q (q (q (w 0x1094015834a83c7 0xddc1b2891b00aa 0x13ac0d5402b9186 0x28b423c8073034e) (w 0x257c2c783770aa6 0x145400d846480ab 0x2a5c15c81230652 0x154c0f087b50592)) (q (w 0xee40e580068247 0x100a0d5c7430bb6 0x83a0e5c06100d6 0x100a107c26703ba) (w 0xf1c4f5822102a6 0x132c0de824b0a66 0x147a0a9c4790a02 0x54a125c5e308e2))) (q (q (w 0x6c24b41538bce 0x78415c8329108a 0x31216ac27f0586 0x4ac36a40c58612) (w 0x1d0c1dc83c28613 0x11421a5c5db12b2 0x8433243658776 0x1ebc16b8a670b76)) (q (w 0x91c410402188fa 0x91e20485e30aa6 0x93e4c185d5049d 0x178c23883bd051d) (w 0x194c257428f899a 0x299c4a68364877b 0xbdc3d7847d073a 0x6ac2ad844086cb))))) (q (q (q (q (w 0x194456043c38bf2 0x259a1e3ca070bee 0x150400385ad09a2 0x154c1be824f05be) (w 0xc4c3678006849f 0x1a16fc5530bc6 0x1d0c3c2837d8926 0x6f40b344038eb6)) (q (w 0x209c420837088a3 0x179c31c83e708ce 0xae2f3802a87cf 0x28ca078c0f1038d) (w 0x1cc43f41c7832e 0x11c60f0896e88cb 0x2862248cb110ec5 0x180c11144938b8e))) (q (q (w 0xa2c3c642238cba 0x128646084978bce 0x179c3c2875b1071 0x11fc3b0878d096f) (w 0x230425084750dfa 0x12860858a1488ff 0x119c11888690d75 0x179c20e85a1127e)) (q (w 0x2dc378874a8463 0x1aec4e0886911da 0x1e3449f83e708ce 0x279c38685e7083a) (w 0xf9e17b87610dfa 0x11d43c5847d0906 0x9d425044c988fe 0x286c239833e8943)))) (q (q (q (w 0x20dc1a3865709ba 0x1f43a7821501ca 0x42405b82cb0e02 0x107441489db0b3a) (w 0xb2c2cc407d85ee 0xd442508704868f 0x1f43b182f7068e 0xd1e23e84750906)) (q (w 0x1f41a382770dbd 0x11f4264847f08ea 0x1f626486230906 0x1d3c07283270691) (w 0x107417b86f10e02 0x271c0848709016e 0x2420e882913b6 0x11f423a84830f7e))) (q (q (w 0x1f423e848307ce 0x148c3b9407d88ea 0xa2e2f3828a81cb 0x1322193c4970f15) (w 0x1d7203ec07d0c46 0x1f40e843478f3a 0xd46006876083a3 0x1db41f3c2bf0f19)) (q (w 0xd42239c1d100fa 0x5d21a8c78b090e 0x1bf43c683510bce 0x1f40e8876d08e6) (w 0x1254003407d88ea 0x1ac0dc4175894e 0x119c25380068373 0x7462f382310c72)))))) (q (q (q (q (q (w 0x12da05cc0b90e19 0x100a118c7430142 0x1a9c3c584e10966 0x1f430a861b0d6e) (w 0x81427343518bce 0x1ebc32d86a709c2 0x81630a86190c36 0x13c3a0887f1071)) (q (w 0xd4409f81450202 0x1a6a1a8c0c70f1a 0xdc00c86030446 0x23c0a28689048a) (w 0xf641018339067e 0x138427386570c2a 0xd443b08789075a 0xbd43aa878100fa))) (q (q (w 0x7443c64019818e 0xc9a01bc0190dfa 0x1bf401b87611192 0x663b686e90032) (w 0x275a01bc2310f19 0x23e18080c70282 0x5063e584c7000d 0xf8a101c5e70441)) (q (w 0x179c42242218bce 0xc9e2f384408447 0x19da1a8c5e70a59 0x179c25143ad8bce) (w 0xdc62f3837087c7 0x175a201c5e70ad1 0x179c4ba44418bce 0x21e2f3808688cf)))) (q (q (q (w 0x34a16dc5e705b5 0x179c21340d38bce 0x11ce2f3873e884f 0x80223fc5e70f09) (w 0x179c1d042018bce 0x12562f38b208743 0x10f2134c5e704d1 0x179c04c443d8bce)) (q (w 0x1662f380588133 0xb8a24bc5e7104d 0x179c1f242e38bce 0x76e2f381da87cb) (w 0x48a054c5e70151 0x179c1dc41238bce 0xd562f383548773 0x6a103c5e7040d))) (q (q (w 0x179c211401b8bce 0x128e2f3850c8847 0x6aa142c5e70509 0x179c12541ab8bce) (w 0xb562f382d48497 0x91a1a5c5e70695 0x179c1e142478bce 0x23e085808e8787)) (q (w 0x1ac10889631491 0x1fbc0df44a78692 0x1dea0dfc10b105e 0x23c0df804f129e) (w 0x1f6c1b88452811f 0x67a0dfc5e90b56 0x102422a81bf04de 0x8520dfc0190bd2))))) (q (q (q (q (w 0x8563a5870d053e 0x1e342f1849f087a 0x33c0df84090f16 0x1ba400c800d0ec2) (w 0x6fc10a878a853f 0x1ba40068761019e 0xad40dc41bf8032 0x1bfc1a484a70282)) (q (w 0x6fc21e8aa304d6 0x178c36b851b06f2 0x102414f878d099a 0x641f38019001a) (w 0x64147878c8373 0x1d84047870c837f 0x1bf40dc86e9001a 0x640df878b0812))) (q (q (w 0xd241b081c2811f 0x10f42988aa3100a 0x178c266808f0e96 0x2db2047c0190f1a) (w 0x1e34266808f077e 0x641f381b90032 0x23e269828c8033 0x100449184730729)) (q (w 0x2024329834906b6 0x3a20a0c12b0282 0x195c06885a50456 0x21d408d811503aa) (w 0x285417487910de2 0x1e0403e870d0646 0x3a613a82f50eaa 0x1bf407480370f15)))) (q (q (q (w 0x9ac041815881d3 0xb240ae82850342 0x1e413240838256 0x18bc319863b0be2) (w 0x58c0eb8335044e 0xbd4157832302ca 0x5e40be82750556 0x20dc3d4881d0cae)) (q (w 0x3542b0863d0c86 0x1d5403e80e90ec2 0x1e637e82f50f02 0x20f411c80830d75) (w 0x1d2c0958355011e 0x64039870d00f2 0x1e63b6878d0ef6 0x18f43d486c50e19))) (q (q (w 0x74c07487610ac2 0x6cc2b240838dfa 0x8c43b984b30f16 0x6403e8023154e) (w 0x7ba074c6fd05ea 0x17e438e806f046e 0x3942ed84fb14a6 0x169c2ed854505a2)) (q (w 0x5f4305801c82b3 0x20743ef82f90c6e 0x1a2c32b831f064a 0x1e2c19988f7065e) (w 0x3a43b080d502b2 0x1c344a886bb075e 0x1d2c095808f107a 0xbd43c680790106))))))) (q (q (q (q (q (q (w 0x1bf43c0807d0ef6 0x69a00ec76d0032 0x25bc4cb858f12a2 0xddc3c6807995ce) (w 0x7600c801d0107 0x1e3405483bd01c9 0x7400680190ef6 0x19d442787568153)) (q (w 0x7420480a91462 0x156c101401d8032 0x46c08a85f08153 0x1ebc11585c881cb) (w 0x7c0ea865701ca 0x1b4432389ef116e 0xa2c3c582f70df2 0x9d4386878d0646))) (q (q (w 0x1d5403e83a50e96 0x7e00e80190f02 0x71a072c1d30e91 0x1f7c19f86d304b2) (w 0x13ec3b986af0cae 0xfcc22b40e985ee 0x138c14c8a2f035e 0x1ebc35786950fea)) (q (w 0x195c32d84b302c2 0x3743ef8aa30bb2 0x1a402f86d30eae 0x1f41d780e900de) (w 0xbdc00c801d0eaa 0x23c41e86ba80d3 0x1d2c034812b011f 0x1e2c3b0870d01ca)))) (q (q (q (w 0x7c3c6828b03a2 0x1dec00e80190eda 0x1e200ec01d07ce 0x20c00e401f86ee) (w 0x8140a240198032 0x1a624c8006803b 0x1c4203cc071043d 0xd1a041c2f70942)) (q (w 0x23243be40dd8bfe 0x23043c740e98ebe 0x454041874e822b 0x23243b1408387d6) (w 0x8c5b241158f1e 0x230408a80830012 0x37400687708107 0x230403e8083039e))) (q (q (w 0x6408486ed0032 0x1d3c072871080fb 0x23040d1877f0f1e 0x424041c2770012) (w 0x4fa00cc01900fa 0x64032407d828e 0x37617a82f280cb 0xdac3d384c30f31)) (q (w 0xbdc459861d0c7a 0x120c00e40e58706 0x126c0c7401d818e 0x1d9408acb1b03ce) (w 0x18c208dc4b30032 0x21643ff8097076e 0x23e440e87f50cae 0x12e4241801d0d16))))) (q (q (q (q (w 0x7606382f5096a 0x25e38383a70661 0x1fc420c87610046 0x643b281450c2a) (w 0x174a0a3c6e9018e 0x1aec0b385ad0566 0x1bfc1d3823b046a 0x1024135849f1396)) (q (w 0x198a0acc5e30742 0x9b4402877316be 0x13c0ac80570da6 0x6543a583a1028e) (w 0x31c17a80190eca 0x743b685e30dd2 0x1bf43c6811b0f16 0x643b287810eaa))) (q (q (w 0x1e2a00ec4b30dd2 0x31e2598765022a 0x102c1cd84810629 0x1dbc541405180a2) (w 0x1bfc035896d0d76 0x56424f826b074e 0x4562f183a10812 0x1d843bd81110699)) (q (w 0x6c43b980230a56 0x112c1b481150366 0x1c34148810d0b0a 0x184c41b87f10f4e) (w 0x514187874b0c2a 0x12cc3748765032a 0x7406382f70b66 0x1943b6878d0032)))) (q (q (q (w 0x46e24e87068223 0x117c0cd847509ed 0x1c3402b810d0da6 0x654088874b022a) (w 0x33c06382f70b66 0x46c3b084130dd2 0x743c680650eda 0x7600c87650966)) (q (w 0x1bf400e884901b9 0x19637480190eca 0x119c14981130e95 0x1ba43c687e105da) (w 0x79c2548765003a 0x31e03280190f16 0x1d92040c5410101 0x74374801900ea))) (q (q (w 0x14203ac0c705ee 0x1d2a028c41107e6 0x1f8417684670682 0x19400c87650952) (w 0x1ba403a80cf0ec2 0x163c21f40c78f1a 0x154c0f0851d01bb 0xb84028879e8223)) (q (w 0xd0c24089b480a3 0x1e041b484710ef6 0x13fc289411585c2 0xe435581110ef6) (w 0x11d4240863107b6 0x10440288a9b0d1e 0x4543cf844d0e1e 0x32c05b87810eaa)))))) (q (q (q (q (q (w 0x74170878d0176 0x33c3b080230ee6 0x9243a5810d00ea 0x1e2c17b86e90e1a) (w 0xe600c8765018e 0x20dc3d387bd157d 0x1802088c6150c26 0x51e35381158cba)) (q (w 0x1e8208ac1150d25 0x51c272811507ae 0x444549808d0736 0xe40d985650902) (w 0x1d54170870d021a 0x7400c87650f02 0x33c3b080230ee6 0x1e2c17b86e900ea))) (q (q (w 0x2a1408d401d818e 0x1e3400e876d1026 0x1d405b80cf0ec2 0xb0200ec6e900ca) (w 0xb240f082bd0a2e 0x19607080f08073 0x11fc2e785590141 0x80a03ac5db0b4e)) (q (w 0x293c0c982971136 0x22f405080250ab6 0x176c2d38a7d0c82 0xf4386408d8eb6) (w 0x79c25487e105da 0x6cc1b2403d8eca 0x159434f824504be 0x11f421c88af0fee)))) (q (q (q (w 0x31e58c838305ee 0x1b2437e803d0f15 0x1d943c6870d01fa 0xf63a582750032) (w 0x192067cb250705 0x7c4360815b0a12 0x6403981230592 0x19600e878d007a)) (q (w 0x2641e582db0141 0x1d603a808d0446 0x9840c583d7089d 0x20742c086cd02f2) (w 0x198c345885d0c06 0x6cc34a868d0cae 0xd7c1e6408d85ea 0x18940bd4099881a))) (q (q (w 0x224130860d0d9a 0x1b043e840898322 0xd2421082870112 0x17c4019811d0132) (w 0x23405b80bf01a2 0x17d42718679072e 0x1b4c38684bb15ca 0x189c34f89330672)) (q (w 0x120c36d86950cae 0x1e043aa86fd05ea 0x6cc00e80190eca 0x1e2c011877300ca) (w 0xce3c6803d00ea 0xdec35d816b0691 0x374573408986e6 0x2ab43bd86c10112))))) (q (q (q (q (w 0x1dcc35784750a46 0x1e2c17b80650046 0x3b43c6803d00ea 0x22600e80330436) (w 0x103403f86c102ad 0x1b4c12c819700de 0x22432b87df067e 0x1e2c01982f701da)) (q (w 0x1e3400e806500ea 0xeec1ce4033807a 0x35c1a187af11a6 0xb84454869f022e) (w 0x12ec4c889b30622 0x1e04091877b0e1a 0x104c01e878d003a 0x1d841c182f708fa))) (q (q (w 0x31c00c87650066 0x643b280330ec2 0x1962af8b588067 0xa14284826b1671) (w 0x6401c878d0bc6 0x10241c9803d0592 0xe6019876d003a 0xadc3c680ab0701)) (q (w 0x49c018820d03c2 0x29241c980390d82 0xf4164840900e6 0xcc3b6801d0032) (w 0x2a1420786d28063 0xf624d81e68073 0x103a03ac07503cd 0x6742f18607150a)))) (q (q (q (w 0xff421189ec80ff 0x13543b24089899e 0x1a0c2e9408d8032 0x3541a78469086e) (w 0x1d8452484b10826 0x643b2802309f6 0x13cc23a86fd05ea 0x1db4204878d0bc6)) (q (w 0x91c5b540bf8066 0x35440880c78636 0x6cc04b80d18ec2 0x1d417a80bf0ee6) (w 0x1c340188263011a 0x1db43c680190dfa 0x29140f540758066 0x53c14382bd016a))) (q (q (w 0x17c5a981550292 0x85c10c816d00ea 0x178c20483a109e6 0x1c340188263011a) (w 0x1bf4019876d003a 0x29bc07f405f8f1a 0xc6c15d8593050e 0x1d605b81511022)) (q (w 0x6cc03a881301a1 0x2a1442886c105ea 0xc4131808d00be 0xcc3b6878d0e1a) (w 0x90203ac01d0dfa 0x1d43b9835905be 0x6402f8a85099e 0x1db43c685e30812))))))))) (q (q (q (q (q (q (q (q (w 0x1f3456b405f8066 0x178c4e884cf05be 0x98c063833480eb 0x6cc14a88370cae) (w 0xf2406a80750ee6 0x1e2c54287610602 0xfb44e88817001e 0x178c018801900be)) (q (w 0x1bf4019876d0f1a 0x17140258a3c8063 0xf3c1e4808b071a 0x103c1f68415150a) (w 0x1bc0ce807f030e 0x7420480310da6 0xcc3b6878d0bc6 0x161c59189d08063))) (q (q (w 0x178c018804b8332 0x74019876d0f1a 0xc64608766803b 0xc541028a9b0285) (w 0xbdc1b683430902 0x149c0b94033939e 0x17c435981b503ae 0x9d406c8635103e)) (q (w 0x193408c405f89fe 0xb3451781b50d9a 0x1d613a84810a6e 0x1d8a03fc0e90ed5) (w 0x14a4072408b8bc2 0x44c1248a070c7a 0x104c17b82751166 0x2362ff847b090a)))) (q (q (q (w 0x25e00c88630039 0x1fa05ac5970039 0x142158747011a 0x2404b83831192) (w 0x1441fb407f803a 0x18d402f867b0822 0x1c01983d500ea 0xc84434803f0eee)) (q (w 0x2dc06580bb0046 0x273c00881830e02 0x9d4089827900fa 0x1dc43bf878705ee) (w 0x1fc46a87630e9e 0x17ac2ef8009140e 0xfac04b801d016a 0x8c3bb4033803a))) (q (q (w 0x17e203800680a3 0x156403ac8b90445 0x4243bf407d8156 0x148c028407f8012) (w 0x1fc019876300a3 0x12d41704033803a 0x74084803280ff 0x23243d9801c8067)) (q (w 0x42401980970706 0x9dc3768033803a 0x23600e8109003a 0x14400e80090efd) (w 0x1efc00e8109011a 0x1e7400e4051803a 0x1a7c51f86d8811b 0x4e423e80a3012f))))) (q (q (q (q (w 0x1441c186e3011a 0x23600c80330aaa 0xe0c23e8289012d 0xcc2aa8051011a) (w 0x19c204bc1390032 0x30c3f88ae115a6 0xc6425f84c10c92 0x48436c8b330e3e)) (q (w 0x242416586dd04ea 0x1b942098a07012e 0x7417b86e70012 0xcc2aa80510706) (w 0x234291808d0032 0x7401980090dca 0x74084801d0106 0x760ec82b88033))) (q (q (w 0xdf2005c4050015 0x12340344033894a 0x1460118707074e 0x2924498835f0691) (w 0x21040cf406988de 0xe9c003800f04de 0xc4c2f1809b00d2 0x22416f40698046)) (q (w 0x6401340838bc6 0x640de8b2e804f 0x6418289548113 0xa0c07382a2811b) (w 0x1f0c43740978032 0x83410088528147 0x640ef82c30412 0x4243f986ec8157)))) (q (q (q (w 0x12742db40b58032 0x1cac37440bb8032 0x68447f40bf8032 0x13410681ed1342) (w 0x76c0de81e300e6 0x19c0f640c38032 0x136c06140c78692 0x30e2aa80bf0dd2)) (q (w 0xd8413186450729 0x4041cf814d0e7a 0x283431681f68197 0x13c03786d304c6) (w 0x294c27d8359035a 0xc8c065808f0a82 0x160c40a406f8e1a 0xc8c3c888750caa))) (q (q (w 0x74c03740cb85fa 0x1e343a5824f0ef6 0xe7a037c0190186 0x294c235808f06c2) (w 0x5fc27640d18032 0x217c5a9858f0716 0xe7c172808f02b6 0x1bf407580d1038a)) (q (w 0x1dec38681d30196 0x23e3c6801914e6 0x16c4065c3c30f19 0x1bc3a58019011e) (w 0x1be37487650186 0x8c3b080cf0e95 0xc34249406f80de 0x11d423e878b0a7e)))))) (q (q (q (q (q (w 0x640de80230ec2 0x1ebc4448254811f 0x1cf2061c0190fe2 0xe6c1098b1303ae) (w 0xc8c23b8011126e 0x13844a483d90216 0x1e044c9870d01a3 0x1dec04780230ec2)) (q (w 0x35600c878d02a6 0xed41d8835d0c91 0x73438680d1113a 0x1b4c52a826f08a2) (w 0x1e040a9877b01aa 0x1d844a4878d011e 0x10ca06ac0190046 0x1604155810f017a))) (q (q (w 0xbb43bd80c30b06 0x1e04282802102a6 0x1ebc4a687f1037a 0x89400c80230ec2) (w 0x170c32e864d0f5e 0x23c06a86a70d3e 0x863c680230ec2 0xe0c3c580cb0ec9)) (q (w 0x8c3b08021011f 0x11f404740218032 0x23e00c80230ec2 0x1e3402280570f55) (w 0x25fa02bc06f0e96 0x192431887f10f5e 0x30e4a4889d08ee 0x13841ec80570e1a)))) (q (q (q (w 0x23c3c680451292 0x8401187610f02 0x15e3a58a0700de 0xf1c4a682250cd5) (w 0x197430d87af088e 0x356353869f0b86 0x1e04011876100ae 0x1d2c5038021011e)) (q (w 0x64065402180de 0xe0c3c5876500af 0x8601187610042 0x89c0828015021d) (w 0x5143bd8321063a 0x29cc19c8883027e 0x1d9432b86490c2a 0xc1c16b837f0f76))) (q (q (w 0x1d84043878b05fa 0x1e3400c87810046 0x281c01086fd162e 0x8c3b0806f026e) (w 0x1be05a80218e96 0x1efa043c6230041 0x794061408f8046 0x25241ec810b0646)) (q (w 0x1c4423e80d51322 0x243c3877f03a6 0x1bac084808f004e 0x1bc0108a07010e) (w 0xc61c180308043 0x64011886d1211 0x84011875d0ec2 0x21e00c82a280df))))) (q (q (q (q (w 0xa82047c0190709 0x6415240b58032 0x32e00c82a68187 0x37a06ac01901f1) (w 0x6407340d78032 0x37600c80ee81b3 0x3ea06fc0190535 0x6414e40e18032)) (q (w 0x39e00c828281cb 0xa02074c01904fd 0x640e040ed8032 0x3c600c838881df) (w 0xeaa07cc0191035 0x6443640fb8032 0x3fe00c822081fb 0xfe2082c01907e9))) (q (q (w 0x6421d410f8032 0x45600c83268223 0x117208cc01908b5 0x6409a411b8032) (w 0x48e00c83168243 0x41a000c0190001 0x641f141078032 0x4d600c821c824f)) (q (w 0x135a09fc0190955 0x6428c41438032 0x52600c8402828f 0x168a0a6c0190fe5) (w 0x6422c414f8032 0x55600c844082a3 0xcb20abc0190be5 0x64052415d8032)))) (q (q (q (w 0x58600c8660814b 0x7fa0b3c0190959 0x64069416b8032 0x5b600c869881a7) (w 0x6a20b9c0190d45 0x64059417b8032 0x5fe00c887a8167 0xb720c3c0190b61)) (q (w 0x64333418b8032 0x64e00c85b4831f 0xb12071c01901c5 0x6416341958032) (w 0x3ae00c80ea832f 0x122079c01901e5 0x6407a40498032 0x66600c830281eb))) (q (q (w 0x162098c0190261 0x6401d40598032 0x5a600c81688077 0x1caa0cdc0190379) (w 0x64171419d8032 0x69e00c82ea8347 0xfa20d4c0190375 0x6415441ad8032)) (q (w 0x6c600c83e4835f 0x6da0d9c0190585 0x641c741b58032 0x6e600c83b8836f) (w 0x141a0ddc0190689 0x641c841bd8032 0x70600c84fc837f 0x14820e1c01905a5))))))) (q (q (q (q (q (q (w 0x6418541c58032 0x52e00c814a838f 0x92a097c019025d 0x641a541cd8032) (w 0x6ae00c81aa839f 0xb52062c0190189 0x640a941d18032 0x6600c830882a7)) (q (w 0x39c06b80b30405 0xfc4257808d049a 0x23043b685e9107e 0x8403783830aaa) (w 0x1e74374406f830e 0x8403780b38dc2 0x24b413b876c80df 0x6dc063805d009a))) (q (q (w 0x66c2888021033a 0x1db2026c0210166 0x1e3202ec021029a 0x12a0edc131077a) (w 0x1c7401c404b8bc6 0xbf419a825904c6 0x1ea432a804b0dfa 0x178c3868323106a)) (q (w 0x15540e981310f1a 0x1bc026805d03b6 0x1db201cc0210166 0xe4010876b0012) (w 0x1dec041878c809b 0x13602680390262 0x13437280090dd1 0x8409c40398072)))) (q (q (q (w 0x123c1fe8058809b 0x66c2f4808905fe 0x176026879d0f16 0x1bf458b84870171) (w 0x8c3b0878d057e 0x1343ce8039026e 0x934101405d80ba 0x2341f8883f020a)) (q (w 0x1e7453c878b0bd2 0x3d41a4406f826e 0x58c0298ac48113 0x4ec19a801502ca) (w 0x186432a817d02f2 0x192432587a90c3e 0x1c34085832311c6 0x1bf458b847505fa))) (q (q (w 0x136415f89e50ef6 0x1e040118761026e 0x1e3426685e30f3a 0x281c3ce805d00de) (w 0x22a029c039009a 0x162c1c381e7000a 0x10d42f8405d8046 0x9ec114863304a6)) (q (w 0x193444682ad0b06 0x1b0c30986810d26 0x44c53587990caa 0x1be0eb81d50826) (w 0x60c23082fb04a5 0x22e0898011055a 0x7541298b370d21 0x33429d8342811b))))) (q (q (q (q (w 0xbec48588bf0146 0x44c25f84c1011a 0x22c2c1827d0826 0x44c008832300de) (w 0x245c0cc80a880df 0x1cf42308259016e 0x44c282806f0562 0x80a037c3230bc6)) (q (w 0x178c24f801b15da 0x1bc386401b8812 0xc1c24f877b0dfa 0x1d943c685e302a6) (w 0x10243ce87610f02 0x1be0cd805d0046 0x2b843d5842d085d 0x1fc406680bd0be2))) (q (q (w 0xdac1b6864908c2 0x24e419b82b106d2 0x104c02280830ef6 0x1e043b2878d0226) (w 0x17401185050ec2 0x14c3ce840900de 0xe60268039140e 0x843a3879d0e95)) (q (w 0x3b410140218072 0x162c01881e68073 0x160c3d7891c8063 0xdac47540458cae) (w 0x104c1c18253011a 0x11450a404d8226 0x11617e811f0f22 0x8b2029c70d0706)))) (q (q (q (w 0xc409b86fd162e 0x128a02ec7650826 0x3a43c5811503b2 0x840dd81b30336) (w 0x6dc1a4406f804e 0x840d9819b02a2 0x6ec0cd86e90156 0x166403b40838042)) (q (w 0x1de01081b30106 0x20e01180270ec1 0x13140c681650b35 0x5e41ec83b708c6) (w 0x1a7c31287ff1322 0xb5c1bf83670cae 0x1d543b686fd08fa 0x20c0de80b705da))) (q (q (w 0x3fc22284f500de 0x6cc0cd84a303b2 0x167401081bb01d2 0x6a045c0210366) (w 0x9c3c6843d0432 0x13a2045c0210116 0x1d943b6841308fa 0x16ec1178456811b)) (q (w 0x12e44a486cb076e 0xc441bf869f108e 0x1c0416b827300fe 0x1d643b887690922) (w 0x166425181d901fe 0x3a40118505011a 0x2dc0dd82ed0336 0x1bc01081b3037a)))))) (q (q (q (q (q (w 0x1be03b80830116 0x109c54285af0ba5 0x66c2048a530036 0x1e342f180210376) (w 0x6e037879d00de 0x840bf80230ec1 0x15e02b878a80df 0x36c4b2880b0679)) (q (w 0xffc02f40778e32 0xb5c32b405f813a 0x17c36982630676 0x3ec17e8201047a) (w 0x10a402380430dfa 0xd2405b80eb01de 0x59c0d8849502ae 0x6543608019038a))) (q (q (w 0x8400d80e902a2 0x15c3b6878d00de 0x25244bf83de8087 0x186c3f887af0d4e) (w 0x19a406d80478c2a 0x96c23e89870c66 0x11f4439826304be 0x13d400d870d00bf)) (q (w 0x1fe3aa805700de 0x25fc38680db04e1 0x1fd44a484e107b2 0x196c3f887af0c2e) (w 0x1fc19e86570cb2 0x13d400d80430dd2 0x15c3b6847d0eaa 0x1fc3b6404380de)))) (q (q (q (w 0x10c18d80190dd2 0x264c128407f8042 0x186c35389490416 0x1a1203bc97b00ee) (w 0x196c30b87f51346 0xc7c23e80770cb2 0x1bdc33f804680ef 0x11f419f82fb05e2)) (q (w 0x82c1ec8822808f 0x1ebc3fa894909c2 0x11c32b865b0fe2 0x11e23e832500ee) (w 0x64374807f0e1a 0x6c3b680430636 0x1bc02b802109ea 0x1fe40cf40198eaa))) (q (q (w 0x50415f840907a6 0x10e010843d0bc6 0x3a405b80c5162d 0x10c00c40578042) (w 0x66010817f0f1a 0xc443c680b702cd 0x12ec01187610dd2 0x8400c85550272)) (q (w 0xbb408089b48087 0x27c05b80b502f6 0x21ac1c1841308fa 0x4e425d8043032e) (w 0x642aa80e90046 0x8cc40240438042 0x178c0d780ef01f6 0x5440ca86c10f1a))))) (q (q (q (q (w 0x10e02180210dd2 0x10c037c17f0041 0x1c7454283a08087 0x1de2f18021100a) (w 0x1b3c040855b03dd 0x25b400d83a1150a 0x842f1840900fa 0x1654581401b80ee)) (q (w 0x17400d80570076 0x104c3c682d90eda 0x8c3b08765021a 0x1bc02181370032) (w 0x1c4200dc70d0033 0x6c0cb80190b32 0x27a400340198042 0x36407083488037))) (q (q (w 0x3840d480868043 0xee0ce806c8047 0x35c06e8497005d 0xbe00c807302b6) (w 0x84408d856d129d 0xe7c06e81a9018e 0x1cc0178129024a 0x1fd4064402f833a)) (q (w 0x196432d87f10c2e 0x3741a440438cae 0x4ac039815b01ae 0xf8202bc12f0366) (w 0x38c044405d83ba 0x941ba834880db 0x2ab41c980f102e6 0x1f14003406f88ca)))) (q (q (q (w 0x80c076816c80ef 0x1f6107814b022a 0x83c0a58039024d 0x30c10b81c88073) (w 0x16626f805903d2 0x163c20f83570035 0x16200dc0f10886 0x27a41fd859108da)) (q (w 0x6c019872f06e6 0x60402440338032 0x17940b5404990ee 0x72202cc0190dc6) (w 0xe7c0ad407f821e 0x5540f0816e8103 0xd24212812d0ea6 0x6cc09781c7026a))) (q (q (w 0xeb2041c01901d2 0xdcc00340898042 0x22e20483930316 0x23601e840900dd) (w 0x1840cf808504ad 0x205c4e5857d0006 0x53c13384090112 0x17a401e81e701a6)) (q (w 0x6403f8086807b 0x1de03b839280c3 0x3cc03984f100dd 0x64c0c580770812) (w 0x2fa03bc0190812 0x1cc37d407f82d2 0x643b94085833a 0xde01b8554810f)))))))) (q (q (q (q (q (q (w 0x103439380a100dd 0x1cc0af81a104de 0x1e34046818f0bb6 0x1114374819d01f2) (w 0xde2158187006e 0x2c2044c25913bd 0x6e42e6800702ba 0x6ac0e785db0e86)) (q (w 0x2363c68511052e 0xdc3b080310032 0x2343c54037830e 0x5da046c0190eca) (w 0x97416783990caa 0x1db204fc3230976 0x1c3437e809f007a 0x1e3409b85db029e))) (q (q (w 0x201ec44503ce 0xe6430982ef002e 0x44c25d809f059e 0x23401e878a813f) (w 0x20201bc0370e96 0x1cc01780f3028e 0xbe3b286e900fe 0x1eb201ec175027d)) (q (w 0xd2421f897301ce 0xf42d080818042 0x340a3841d0c72 0x2363c687650b66) (w 0x192c35887f501a1 0x612050c47d0c92 0x94c051c53905f6 0x24dc00880a1113a)))) (q (q (q (w 0x1c3423e810b0646 0x2343b08781140e 0x21c01b802f0e96 0x28600c8511052e) (w 0x1e3405082bf0ed9 0xf6430640a18eca 0x13841138091002a 0x1a7c44181450ffe)) (q (w 0xb5c1bf80430c2a 0xbf409b8b170f02 0x563b086fd090e 0x15fc1f783d10139) (w 0x1c403c826f0912 0x10e00c8409033e 0x1b5c28d83d306f2 0x1db400c85e30812))) (q (q (w 0xa5c04680a1002a 0x21c01b85b30a22 0x1d943c6802f026e 0xdd40a1402f8032) (w 0x1bc1c983950302 0x1cc01f800707f6 0x3540ce821b010a 0x1bc54783c080df)) (q (w 0x1c343a5802f006e 0x1bc03b876c80df 0x1ba403f80370b66 0xdc592876c80df) (w 0xbc03787610e96 0x70c02986fc80e3 0xbc037876100e2 0x142029c6e90e96))))) (q (q (q (q (w 0x3541a488130dde 0x10c2037c5630312 0x3c0218a8506ae 0x1bc2f1840900a2) (w 0x122a021c5b30f1a 0x27c25d81d705ce 0x281c037876d0e1a 0x14c3c680370b66)) (q (w 0x146215802f0e96 0x1c344c080430ed9 0xdc02886fd026e 0x1c32021c74b00a6) (w 0x105c1a1405185b2 0x186444f80170206 0xcdc324864b0d62 0x44051804d106a))) (q (q (w 0x281c008c3230226 0xbc02187610f02 0x14c04380370e96 0x48c302402f8e1a) (w 0xcac00e40378692 0xda00ec1b301d2 0x81c07d40378042 0xae40208223036a)) (q (w 0xdc020c1df057a 0x6cc0748023024e 0x4540414023803a 0xbc02b86e8806f) (w 0x6a447682848087 0x1363c681b3036a 0x14e03680ff0195 0x12f41db80950c61)))) (q (q (q (w 0xcec4c884771292 0xb5c1bf86570d3e 0x248c3b6405785fa 0x23c212831b00ae) (w 0x1d543c088ed0692 0x10c09b8b170e1a 0x4bc02680530dfa 0x1d9401b878b0366)) (q (w 0x1e340118761003a 0x642888297005e 0x1db4266815880df 0x1d543c0806b00ae) (w 0x4dc3b08b170e1a 0x13402986fd0086 0x1d9401b878b025e 0x7428882970046))) (q (q (w 0x6cc047831b00de 0x15e00c802f0f1a 0x1a7c09e80931291 0x1db416b837f0c2a) (w 0x18c0a586d3087a 0x4dc3b08b1700d6 0x14c37e82fd0086 0x1e2c0d9812f009a)) (q (w 0xa5c0118765006e 0xbc3c6801d0a22 0x6402b810100de 0x8cc0398210806f) (w 0x6d41a480d70196 0x1b040ab81af03be 0x842021c78d0366 0x704033808f0402)))))) (q (q (q (q (q (w 0x2a12026c1a90366 0x19c3c6815910a2 0x13408089b30eda 0x121c3868413000a) (w 0x10c0e080ff0dfa 0xe0c00e86e90366 0x1e340118761006e 0x642888297005e)) (q (w 0x6d40ef80528087 0x6cc07481af057a 0x3a4020404d803a 0x106017878d0366) (w 0x6d411181a70405 0xd2402981a3015e 0x3fc02680410266 0x1e3409b8445003a))) (q (q (w 0xdc021802f0366 0x12cc02781588083 0x2c5c24387d90bde 0x4343b680410dfa) (w 0x141c1870d05b2 0x1d8402181370826 0xa5c017878d0046 0x1600c80370a22)) (q (w 0xd0c1b6807b1535 0xea40b185ef0896 0x104c3aa8781021a 0x5f40bc86810f4e) (w 0x121c20c86890c4a 0x4dc58b83830dfa 0xe0c17e80130e1a 0xc0d480530dfa)))) (q (q (q (w 0x1d840d9801d000a 0xa5c017878d0046 0x6402180370a22 0x1cbc0ba81488007) (w 0x108404b81fb12de 0x1601c84790396 0x1e3400180550ef5 0xf2009c6e90eca)) (q (w 0x763c687650c72 0x1d2c00e88810df9 0x154c0d5878b0026 0x1e343b2802b0eda) (w 0x30a00ec0030ef6 0x3fc03680b503f2 0x17423c8a2d0b22 0xc3bd855312be))) (q (q (w 0x7400a878d0eca 0x154c3b681ab0f16 0xc3bd87730056 0x6400987650f1a) (w 0x48408889668027 0x48c03e87030e46 0x1cc23c801b0076 0x3cc03f878d000a)) (q (w 0x1114001877b0dd2 0xc2002c01309b6 0xc00286c7164a 0x16009874b088a) (w 0xb3c30980350159 0x5638684bb013e 0x1d2c00980050856 0x144363401b940e))))) (q (q (q (q (w 0x4c00180050036 0x1ba40c9808a800b 0x143b680030ef6 0xc4c0e680688037) (w 0x1db43c680030ef6 0x6e00d8137000a 0x2c24480731491 0x1dec2a985e30626)) (q (w 0xc002876d0f1a 0x4c222801b03ce 0xa200ec0190dd2 0x108c2e783c50966) (w 0xc4c00589391176 0x1e343bd85530bc6 0x11140f380050eda 0xc00d874b003a))) (q (q (w 0xdba002c0190026 0x1e9c3e186b1082e 0x104c32a86570182 0x7443c6400b8226) (w 0x9c00180050ef6 0x13bc30883308007 0x1bb40a6878c800b 0x61c02c87728027)) (q (w 0x148c001401b8032 0x1dec0798032803b 0x6c0c3801d0dd2 0x1fa40c3401b8006) (w 0x166200dc0130036 0x21a011c76101fa 0x7f40fa401d803a 0x164426f806103d2)))) (q (q (q (w 0x3dc4f4806506e6 0x86c2a98951000e 0x16cc00e877b007e 0xc00c802301aa) (w 0xa5c040401d8dd2 0x7c20e85a1028e 0x4c01185b30eca 0x7ca013c6e90032)) (q (w 0x1bf43868323023e 0x6c00e80270eda 0x4243a580130046 0x2640d0401b8026) (w 0x6fc03081190092 0x6c07480f3032a 0x1ba400180130046 0xe9a00dc01b02fe))) (q (w 0x64c0c5800706a2 0x64009801b01e6 0x29e42c98060800f 0xc06a80bb0ac6) (w 0x37 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,25389877308237277976117252),(1,40),(2,614086269717322194304239730823),(3,117108256702488),(4,2040039),(5,436943330464107114681165462020464323059737),(6,15101255893),(7,1153061707440627872),(8,20771337624603474271036840822761054233),(9,2080792),(10,74956979876316659984031769),(11,153933305790469),(12,229),(13,9150598487586299420824),(15,1148554259925229721),(16,14295408774),(17,140201960308760),(18,117112150016204),(22,896320791733747847),(24,117661972267093),(34,4612077878327904559133),(35,20771337609743357321471478823125245977),(37,1148554259522101401),(47,2535563673064374673023489328537625),(58,9445881514500113817783),(68,175933739163679),(71,104465954168982),(77,140203236532400),(82,3209873095808616931332),(93,123709354033309),(97,103366039732372),(103,1116946039740997687),(106,14295474325),(111,12685090965),(114,12416491669),(116,1499315),(131,1026874047126118425),(132,2089209),(145,1148555906038071444),(176,140204713115831),(202,12416639129),(210,53171655395067583523121085750423535647),(214,140204444491959),(261,1585335794821455903),(273,140200551833772),(289,77380034028856642444304548),(291,140203236532414),(308,12483698833),(392,436900846740611092),(408,1117016417478811854),(433,1022613434336321741398120587289),(449,8322211925),(464,1153061707239055532),(465,1531277205459083332),(473,193520556818509),(479,140203236507863),(641,139653412593705),(763,1823994134176776196),(780,3514649),(781,3547417),(789,3547423),(792,32039854998555396720312336),(807,1261055727171215367),(814,3547457),(834,1261030437330010129),(899,140202833854684),(912,140202833838287),(976,12618009843414641926169),(979,3383639),(983,3416445),(991,16711843924),(1009,4612122919274128515094),(1016,3416405),(1033,123709353992340),(1097,29058646064),(1104,1013418780964036744),(1149,896317493198864519),(1176,127008693616775),(1180,16643514423),(1190,208915598639163),(1202,175930249535519),(1242,37782510954696409709248534),(1245,1585320400987488287),(1255,563003285842878486),(1283,67),(1311,1585320401323089951),(1328,125359158239381),(1340,1116994424628510761),(1344,3579082729299630088217),(1346,1148554259522642124),(1388,122113314174700370147098665),(1409,1261055726500126740),(1461,136354877710377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749861 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x4c00381090dd1 0x1c0118762800f 0x1e340048502800f 0x2600c80030eee) (w 0x4e0018019020d 0x4c0848a070029 0x4243a580070012 0x4243b640138012)) (q (w 0x4e0048013002b 0x7608481610f15 0x6444dd83dd0c61 0x1e9c240862b0d3a) (w 0x273c2248a810d26 0xc08384bb021a 0x420d80a70032 0x193c3428b03002e))) (q (q (w 0x4243aa8781003a 0x1c083810d0012 0x692000c0190006 0x26ec10583b307ae) (w 0x196c35387a112ca 0x184c30c861b0f4e 0x1c08384bb0002 0x4243aa8781003a)) (q (w 0x1c3400c80030012 0x6004810902e2 0x1c3408684bb1369 0x437e848305fa) (w 0x7400381070212 0x4c00c80030012 0x1d92000c009002a 0x15642e7400d801a)))) (q (q (q (w 0x48c54287070662 0x4e08485e31026 0x16c309893106c5 0x4c05b80211606) (w 0x1d2c386819f0646 0x3c53c801b001a 0x1c09b85e30212 0x3600180010012)) (q (w 0x2ec40987210049 0x30a009c0d5093a 0x15642bd823b047e 0x1c1c1d0833104da) (w 0x6b40748813150a 0x1c1a00ac4090bc6 0x641ab8a61150a 0x17341348242802f))) (q (q (w 0x88c06f80e5150a 0xb447d87070652 0x16c00b88a1000a 0x4c0cf80150042) (w 0x1c09b85e3001e 0x2400681ad01d2 0x1efc3b040018002 0x41c3b640018002)) (q (w 0x2002c0030032 0x7c3bd40078856 0x1d9400286e90a46 0x64001878d0ee6) (w 0x1d2c3b680cf000b 0x1f8c1c1400d8002 0x2b62007c0010976 0x23c17e85f70636))))) (q (q (q (w 0x40408e80a5022e 0xe8c4a68353001e 0x1a7c32e87f10f5e 0x12ec51f83110d4e) (w 0x1d543c081950e1a 0xc1c1847d0ee6 0x224a007c0190002 0x28fc02f86a7008e)) (q (w 0xc000838308fa 0x1e0400786e90e1a 0x1db4002800d0eaa 0x13341df8b6a800b) (w 0x1400c80030ee6 0x11437e400d8f1a 0xc43b2804b0e1a 0x3e00380010e96))) (q (q (w 0x1dec00580890135 0x1d543b987810022 0x24e438680190002 0xc43b2800f0dd2) (w 0x600080070e96 0x1024123855300e9 0x340008b6b0bc6 0xc002878d0ee6)) (w 0x481090032 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h44 h52 h58 h59 h60 h63 h64 h79 h100 h108 h120 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2749861 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1026,(R u100 Z2048 100),Z3337⟩,⟨Z288,(R u121 Z1268 121),Z2343,Z3707⟩,⟨Z512,Z1519,(R u121 Z2516 121),(R Z3960 u63 63)⟩,⟨Z713,Z1817,(R u57 Z2924 57),(R Z4156 u60 60)⟩⟩,⟨⟨(R u1 Z44 1),(R u85 (R Z1075 u69 69) 85),(R u121 Z2100 121),Z3454⟩,⟨Z404,(R Z1337 u122 122),Z2370,Z3760⟩,⟨Z532,(R u32 Z1558 32),(R (R Z2645 u116 116) u123 123),Z4008⟩,⟨(R (R Z827 u79 79) u96 96),(R u101 Z1891 101),Z3105,(R (R Z827 u79 79) u96 96)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1112 85),(R (R Z2167 u108 108) u122 122),Z3566⟩,⟨Z466,(R Z1393 u123 123),Z2400,Z3868⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 (R u1 Z1666 1) 37),(R u120 Z2791 120),Z4048⟩,⟨Z927,(R u101 Z1932 101),(R Z3205 u122 122),Z927⟩⟩,⟨⟨(R u100 Z177 100),(R u32 Z1196 32),(R u37 Z2287 37),Z3632⟩,⟨Z489,(R u85 Z1475 85),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3931⟩,⟨Z618,(R u100 Z1754 100),Z2850,(R Z4121 u60 60)⟩,⟨Z971,(R u101 Z1985 101),Z3296,Z971⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1037 u116 116),(R u120 (R u100 Z2054 100) 120),Z3372⟩,⟨Z318,(R u121 Z1280 121),Z2353,Z3715⟩,⟨Z517,Z1543,(R (R Z2588 u116 116) u122 122),(R Z3973 u79 79)⟩,⟨Z723,(R u100 Z1857 100),(R u121 Z2939 121),(R Z4161 u63 63)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1080 21),Z2112,Z3465⟩,⟨(R u65 Z434 65),Z1341,Z2374,Z3784⟩,⟨Z547,Z1592,(R u37 (R u21 Z2719 21) 37),(R Z4016 u63 63)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1898 101),(R u121 Z3137 121),(R u85 (R u65 Z873 65) 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1157 85),(R (R Z2193 u44 44) u59 59),Z3574⟩,⟨Z472,Z1428,Z2411,Z3876⟩,⟨Z596,(R u101 (R u65 Z1698 65) 101),(R u120 Z2795 120),Z4060⟩,⟨Z932,(R u101 Z1936 101),(R Z3210 u122 122),Z932⟩⟩,⟨⟨(R u100 Z182 100),(R u120 Z1218 120),(R u101 Z2310 101),Z3647⟩,⟨Z496,(R u85 Z1493 85),Z2465,(R Z3937 u60 60)⟩,⟨(R Z643 u5 5),Z1765,(R u120 Z2893 120),(R Z4132 u63 63)⟩,⟨Z983,(R u101 Z1996 101),(R u120 Z3304 120),Z983⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1041 u116 116),Z2064,Z3417⟩,⟨Z365,(R (R Z1311 u28 28) u58 58),Z2359,Z3722⟩,⟨Z521,(R Z1547 u96 96),Z2594,(R (R Z3980 u63 63) u79 79)⟩,⟨(R Z746 u16 16),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u121 Z2943 121),(R Z746 u16 16)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1103 85),(R Z2139 u44 44),Z3519⟩,⟨(R u65 Z447 65),(R (R Z1366 u28 28) u59 59),Z2380,Z3816⟩,⟨(R Z559 u79 79),(R (R Z1603 u79 79) u96 96),(R u101 (R u85 Z2745 85) 101),(R Z4033 u63 63)⟩,⟨Z897,(R u37 Z1906 37),(R u121 Z3150 121),Z897⟩⟩,⟨⟨Z146,(R u85 Z1167 85),(R (R Z2217 u108 108) u123 123),Z3610⟩,⟨Z476,Z1435,Z2420,Z3902⟩,⟨Z603,Z1729,(R (R Z2830 u56 56) u63 63),Z4088⟩,⟨Z944,(R u101 Z1941 101),(R Z3259 u123 123),Z944⟩⟩,⟨⟨(R u100 Z186 100),(R Z1229 u96 96),(R u101 Z2320 101),Z3665⟩,⟨Z500,(R u32 Z1504 32),Z2477,Z3944⟩,⟨Z671,(R u100 Z1796 100),(R u120 Z2900 120),(R Z4140 u63 63)⟩,⟨(R u52 Z996 52),Z2011,Z3321,(R u52 Z996 52)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1062 85),(R u57 Z2076 57),Z3437⟩,⟨Z396,Z1325,Z2366,Z3752⟩,⟨Z528,(R Z1552 u96 96),Z2639,Z3996⟩,⟨Z816,(R u37 Z1879 37),(R (R (R Z3100 u116 116) u122 122) u123 123),Z816⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1108 85),(R (R Z2143 u44 44) u58 58),Z3525⟩,⟨Z460,(R Z1389 u123 123),Z2387,Z3833⟩,⟨Z567,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2771,Z4040⟩,⟨Z921,(R u37 Z1910 37),(R (R Z3181 u58 58) u64 64),Z921⟩⟩,⟨⟨(R Z164 u36 36),Z1182,(R Z2222 u123 123),Z3616⟩,⟨Z480,(R Z1445 u96 96),(R Z2434 u79 79),(R Z3919 u79 79)⟩,⟨(R Z614 u108 108),(R u100 Z1750 100),(R u120 Z2840 120),(R Z4101 u63 63)⟩,⟨Z967,(R u37 Z1960 37),Z3291,Z967⟩⟩,⟨⟨Z258,(R u57 Z1245 57),Z2332,Z3689⟩,⟨Z504,(R u32 Z1514 32),(R Z2486 u108 108),Z3951⟩,⟨(R Z694 u16 16),(R u100 Z1800 100),(R u120 (R Z2908 u116 116) 120),Z4149⟩,⟨Z1017,(R u100 Z2042 100),Z3327,Z1017⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1027,(R u120 (R u100 Z2049 100) 120),Z3339⟩,⟨Z289,(R u121 Z1271 121),Z2345,Z3708⟩,⟨Z513,Z1532,Z2537,(R Z3964 u79 79)⟩,⟨Z717,(R u100 Z1845 100),(R u57 Z2925 57),(R Z4157 u60 60)⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1077 21),(R u121 Z2102 121),Z3456⟩,⟨Z405,(R Z1338 u122 122),Z2371,Z3762⟩,⟨Z541,(R u32 Z1559 32),(R u52 Z2651 52),(R Z4011 u60 60)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1894 101),(R u57 Z3111 57),(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1128,(R (R Z2169 u108 108) u122 122),Z3569⟩,⟨Z469,Z1422,(R Z2406 u63 63),Z3873⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),(R u120 Z2792 120),(R Z4049 u63 63)⟩,⟨Z928,(R u101 Z1933 101),(R Z3206 u122 122),Z928⟩⟩,⟨⟨Z179,(R u32 Z1199 32),(R u37 Z2291 37),Z3635⟩,⟨Z491,(R u85 Z1482 85),(R (R Z2459 u16 16) u64 64),Z3932⟩,⟨Z619,Z1755,Z2858,(R Z4123 u63 63)⟩,⟨Z972,(R u101 Z1986 101),(R u120 Z3298 120),Z972⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1038 u116 116),(R u100 Z2055 100),Z3378⟩,⟨(R (R Z352 u69 69) u79 79),Z1288,Z2354,Z3716⟩,⟨Z518,Z1544,(R (R Z2589 u116 116) u122 122),(R Z3974 u79 79)⟩,⟨Z736,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u121 Z2940 121),(R Z4165 u60 60)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1083 21),Z2117,Z3467⟩,⟨(R u65 Z440 65),(R (R Z1363 u28 28) u59 59),Z2375,Z3789⟩,⟨Z548,Z1597,(R u37 (R u21 Z2720 21) 37),Z4017⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1901 101),(R u121 Z3138 121),(R u85 (R u65 Z875 65) 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1158 85),(R (R Z2194 u44 44) u59 59),Z3578⟩,⟨Z473,Z1429,Z2413,Z3878⟩,⟨Z597,(R u101 (R u65 Z1703 65) 101),Z2797,(R Z4062 u60 60)⟩,⟨Z933,(R u101 Z1937 101),Z3247,Z933⟩⟩,⟨⟨(R u100 Z183 100),(R u120 Z1221 120),(R u101 Z2311 101),Z3651⟩,⟨Z497,Z1496,Z2471,Z3938⟩,⟨Z651,Z1782,(R u120 Z2894 120),Z4134⟩,⟨Z985,(R u101 Z1998 101),(R u120 Z3307 120),Z985⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1052 21),(R u57 Z2067 57),Z3432⟩,⟨Z366,(R (R Z1312 u28 28) u58 58),Z2361,Z3724⟩,⟨Z522,(R Z1548 u96 96),(R Z2620 u59 59),Z3984⟩,⟨(R Z747 u16 16),(R (R (R u100 Z1869 100) u108 108) u116 116),(R u121 Z2944 121),(R Z747 u16 16)⟩⟩,⟨⟨Z88,(R u85 Z1104 85),(R (R Z2140 u44 44) u58 58),Z3521⟩,⟨(R u65 Z450 65),Z1372,Z2382,Z3820⟩,⟨(R Z560 u79 79),(R (R Z1604 u79 79) u96 96),(R u101 (R u85 Z2746 85) 101),Z4034⟩,⟨Z898,(R u37 Z1907 37),Z3158,Z898⟩⟩,⟨⟨Z149,(R u85 Z1168 85),(R (R Z2219 u108 108) u123 123),Z3613⟩,⟨Z477,Z1436,Z2425,(R Z3915 u60 60)⟩,⟨Z605,Z1732,(R u120 Z2837 120),Z4090⟩,⟨Z945,Z1957,(R Z3260 u123 123),Z945⟩⟩,⟨⟨(R u100 Z187 100),Z1235,Z2325,Z3666⟩,⟨Z501,(R u32 Z1511 32),(R Z2482 u108 108),Z3945⟩,⟨Z678,(R u100 Z1797 100),(R u120 Z2901 120),(R Z4145 u60 60)⟩,⟨(R u52 Z999 52),Z2020,Z3322,(R u52 Z999 52)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1066 85),(R u57 Z2080 57),Z3439⟩,⟨Z401,Z1326,Z2367,Z3756⟩,⟨Z529,Z1553,(R (R Z2641 u116 116) u123 123),Z3998⟩,⟨Z818,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3101 u108 108) u122 122) u123 123),Z818⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1109 85),Z2161,Z3546⟩,⟨Z462,(R Z1390 u123 123),Z2389,Z3854⟩,⟨(R (R Z586 u16 16) u28 28),(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2773,Z4041⟩,⟨Z923,(R u37 Z1911 37),(R (R Z3184 u58 58) u64 64),Z923⟩⟩,⟨⟨(R u100 Z174 100),(R u32 Z1187 32),Z2276,Z3618⟩,⟨Z484,(R Z1446 u96 96),Z2435,Z3923⟩,⟨(R Z615 u108 108),(R u100 Z1751 100),(R u120 Z2841 120),(R Z4102 u63 63)⟩,⟨Z968,(R u37 Z1961 37),(R u120 Z3292 120),Z968⟩⟩,⟨⟨Z262,(R u57 Z1248 57),Z2335,Z3690⟩,⟨Z505,(R u32 Z1515 32),(R Z2487 u108 108),Z3954⟩,⟨(R Z695 u16 16),(R u100 Z1801 100),(R u120 Z2909 120),(R Z4151 u60 60)⟩,⟨Z1018,(R u120 (R u100 Z2043 100) 120),Z3328,Z1018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1029,(R u120 Z2051 120),Z3341⟩,⟨(R Z298 u69 69),(R u121 Z1274 121),Z2346,Z3710⟩,⟨Z515,Z1533,Z2541,(R Z3970 u79 79)⟩,⟨Z718,(R u100 Z1848 100),(R u57 Z2928 57),Z4158⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1078 21),(R u121 Z2106 121),Z3458⟩,⟨(R u1 Z408 1),(R Z1339 u122 122),Z2372,Z3763⟩,⟨Z542,(R u32 Z1561 32),(R u37 (R u21 Z2710 21) 37),(R Z4012 u60 60)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1895 101),(R u57 Z3112 57),(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1131 21),Z2170,Z3570⟩,⟨Z470,Z1423,(R Z2408 u63 63),Z3874⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u37 (R u1 Z1677 1) 37),(R u120 Z2793 120),Z4054⟩,⟨Z929,(R u101 Z1934 101),(R Z3207 u122 122),Z929⟩⟩,⟨⟨(R u100 Z180 100),(R Z1205 u56 56),Z2299,Z3639⟩,⟨Z492,(R u85 Z1488 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3933⟩,⟨Z621,Z1758,(R u120 Z2887 120),(R Z4130 u60 60)⟩,⟨Z980,(R u101 Z1987 101),(R u120 Z3301 120),Z980⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1039 u116 116),(R u120 (R u100 Z2056 100) 120),Z3380⟩,⟨Z353,(R Z1309 u28 28),Z2356,Z3718⟩,⟨Z519,Z1545,(R (R Z2591 u116 116) u122 122),(R (R Z3978 u60 60) u79 79)⟩,⟨Z740,(R (R u100 Z1866 100) u108 108),(R u121 Z2941 121),(R (R Z4166 u60 60) u63 63)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1085 21),Z2135,Z3510⟩,⟨(R u65 Z441 65),(R (R Z1364 u28 28) u59 59),Z2377,Z3792⟩,⟨Z554,(R (R Z1600 u79 79) u96 96),(R u101 (R u85 Z2736 85) 101),(R Z4031 u60 60)⟩,⟨Z883,(R u101 (R Z1904 u69 69) 101),(R u121 Z3143 121),Z883⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1159 85),(R (R Z2195 u44 44) u59 59),Z3579⟩,⟨Z474,Z1430,Z2414,Z3879⟩,⟨Z599,(R u101 (R u65 Z1704 65) 101),Z2804,Z4063⟩,⟨Z936,(R u101 Z1939 101),Z3257,Z936⟩⟩,⟨⟨Z184,(R u120 Z1224 120),(R u101 Z2316 101),Z3661⟩,⟨Z498,Z1500,Z2475,(R Z3939 u63 63)⟩,⟨(R (R Z668 u69 69) u79 79),Z1785,(R u120 Z2895 120),(R Z4138 u60 60)⟩,⟨Z988,(R u101 Z1999 101),Z3317,Z988⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u21 (R Z1059 u5 5) 21),(R u57 Z2070 57),Z3433⟩,⟨Z369,(R (R Z1314 u28 28) u58 58),Z2362,Z3735⟩,⟨Z524,(R Z1549 u96 96),Z2632,Z3986⟩,⟨(R Z749 u16 16),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z749 u16 16)⟩⟩,⟨⟨(R u1 Z89 1),(R u85 Z1106 85),(R (R Z2141 u44 44) u58 58),Z3522⟩,⟨Z455,Z1375,Z2383,Z3823⟩,⟨(R Z564 u79 79),(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2753,Z4036⟩,⟨Z901,(R u37 Z1908 37),(R (R Z3179 u58 58) u64 64),Z901⟩⟩,⟨⟨Z155,(R u85 Z1170 85),(R (R Z2220 u108 108) u123 123),Z3614⟩,⟨Z478,Z1440,(R Z2430 u79 79),(R Z3917 u63 63)⟩,⟨Z608,(R Z1735 u36 36),(R u120 Z2838 120),(R Z4097 u60 60)⟩,⟨Z954,Z1958,(R Z3262 u123 123),Z954⟩⟩,⟨⟨Z188,(R u57 Z1239 57),Z2329,Z3668⟩,⟨Z502,(R u32 Z1512 32),(R Z2484 u108 108),Z3948⟩,⟨Z681,(R u100 Z1798 100),(R u120 (R Z2906 u116 116) 120),Z4146⟩,⟨(R u52 Z1008 52),Z2026,Z3323,(R u52 Z1008 52)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u85 Z1068 85),(R u121 Z2093 121),Z3445⟩,⟨Z402,Z1328,Z2368,Z3758⟩,⟨Z530,(R u32 Z1554 32),(R (R Z2642 u116 116) u123 123),Z4002⟩,⟨Z821,(R u101 Z1889 101),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123),Z821⟩⟩,⟨⟨(R u1 Z101 1),(R u85 Z1110 85),(R (R Z2164 u108 108) u122 122),Z3563⟩,⟨Z463,(R Z1391 u123 123),Z2391,Z3861⟩,⟨(R (R Z587 u16 16) u44 44),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z2776 u56 56),Z4045⟩,⟨Z924,(R u37 Z1913 37),Z3200,Z924⟩⟩,⟨⟨Z175,(R u32 Z1190 32),(R u37 Z2278 37),Z3619⟩,⟨Z486,(R u21 Z1461 21),Z2437,Z3924⟩,⟨(R Z616 u108 108),(R u100 Z1752 100),(R u120 Z2842 120),Z4115⟩,⟨Z969,(R u37 Z1962 37),Z3293,Z969⟩⟩,⟨⟨(R Z270 u5 5),(R u57 Z1251 57),Z2341,Z3694⟩,⟨Z506,(R u32 Z1516 32),Z2488,(R Z3958 u60 60)⟩,⟨(R Z697 u16 16),Z1808,(R u120 (R Z2910 u116 116) 120),Z4152⟩,⟨Z1020,(R u120 Z2045 120),Z3331,Z1020⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1036,(R u120 Z2053 120),Z3351⟩,⟨Z305,(R u121 Z1277 121),Z2348,Z3713⟩,⟨Z516,Z1536,Z2560,(R Z3972 u79 79)⟩,⟨Z722,(R u100 Z1851 100),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4160 u63 63)⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1079 21),(R u121 Z2109 121),Z3462⟩,⟨(R u1 Z411 1),(R Z1340 u122 122),Z2373,Z3764⟩,⟨Z546,(R Z1579 u63 63),(R u37 (R u21 Z2716 21) 37),(R Z4015 u63 63)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1896 101),(R u121 Z3132 121),(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1156 85),(R (R Z2191 u44 44) u59 59),Z3572⟩,⟨Z471,Z1424,Z2409,Z3875⟩,⟨Z594,(R u101 (R u65 Z1692 65) 101),(R u120 Z2794 120),Z4056⟩,⟨Z930,(R u101 Z1935 101),(R Z3209 u122 122),Z930⟩⟩,⟨⟨Z181,(R u120 Z1215 120),(R u101 Z2304 101),Z3645⟩,⟨Z495,(R u85 Z1490 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3934⟩,⟨Z622,Z1763,(R u120 Z2888 120),Z4131⟩,⟨Z982,(R u101 Z1995 101),Z3302,Z982⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1040 u116 116),(R u120 Z2057 120),Z3412⟩,⟨Z360,(R (R Z1310 u28 28) u58 58),Z2358,Z3721⟩,⟨Z520,Z1546,(R (R Z2593 u116 116) u122 122),(R Z3979 u79 79)⟩,⟨Z743,(R (R u100 Z1867 100) u116 116),(R u121 Z2942 121),(R Z4167 u63 63)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1086 21),(R (R Z2138 u44 44) u58 58),Z3517⟩,⟨(R u65 Z443 65),(R (R Z1365 u28 28) u59 59),Z2379,Z3810⟩,⟨Z558,(R (R Z1602 u79 79) u96 96),(R u101 (R u85 Z2742 85) 101),Z4032⟩,⟨Z894,Z1905,(R u121 Z3144 121),Z894⟩⟩,⟨⟨Z141,(R u85 Z1166 85),(R Z2196 u59 59),Z3589⟩,⟨Z475,Z1434,Z2416,Z3881⟩,⟨Z602,Z1712,Z2806,(R Z4064 u63 63)⟩,⟨Z941,(R u101 Z1940 101),(R Z3258 u123 123),Z941⟩⟩,⟨⟨(R u100 Z185 100),(R u120 Z1227 120),(R u101 Z2317 101),Z3663⟩,⟨Z499,(R u32 Z1503 32),Z2476,Z3942⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1788 u36 36),(R u120 Z2899 120),Z4139⟩,⟨Z989,(R u101 Z2000 101),Z3318,Z989⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1060 85),(R u57 Z2074 57),Z3434⟩,⟨Z372,Z1317,Z2365,Z3746⟩,⟨Z525,(R Z1550 u96 96),Z2636,Z3992⟩,⟨Z814,(R u37 Z1875 37),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),Z814⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1107 85),(R Z2142 u58 58),Z3524⟩,⟨Z459,Z1384,Z2386,Z3830⟩,⟨Z565,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2770,Z4039⟩,⟨Z920,(R u37 Z1909 37),(R (R Z3180 u58 58) u64 64),Z920⟩⟩,⟨⟨Z158,(R u85 Z1171 85),(R (R Z2221 u108 108) u123 123),Z3615⟩,⟨Z479,(R Z1441 u96 96),(R Z2432 u79 79),Z3918⟩,⟨(R Z613 u108 108),(R u100 Z1749 100),(R u120 Z2839 120),(R Z4098 u60 60)⟩,⟨Z956,(R u37 Z1959 37),(R Z3263 u123 123),Z956⟩⟩,⟨⟨Z247,(R u57 Z1242 57),Z2330,Z3670⟩,⟨Z503,(R u32 Z1513 32),Z2485,Z3950⟩,⟨Z690,(R u100 Z1799 100),(R u120 (R Z2907 u116 116) 120),(R Z4147 u63 63)⟩,⟨(R Z1010 u28 28),(R (R Z2034 u36 36) u56 56),Z3325,(R Z1010 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1069 85),(R u121 Z2096 121),Z3452⟩,⟨Z403,(R Z1336 u122 122),Z2369,Z3759⟩,⟨Z531,(R u32 Z1556 32),(R (R Z2644 u116 116) u123 123),Z4004⟩,⟨(R (R Z824 u79 79) u96 96),(R u101 Z1890 101),(R (R (R Z3104 u108 108) u116 116) u122 122),(R (R Z824 u79 79) u96 96)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1111 85),(R (R Z2166 u108 108) u122 122),Z3564⟩,⟨Z465,(R Z1392 u123 123),Z2395,Z3866⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u120 Z2790 120),(R Z4047 u60 60)⟩,⟨Z925,(R u37 Z1915 37),Z3204,Z925⟩⟩,⟨⟨(R u100 Z176 100),(R u32 Z1193 32),(R u37 Z2285 37),Z3620⟩,⟨Z488,Z1470,(R (R Z2457 u16 16) u44 44),Z3929⟩,⟨(R Z617 u108 108),(R u100 Z1753 100),Z2849,Z4117⟩,⟨Z970,(R u37 Z1969 37),(R u120 Z3295 120),Z970⟩⟩,⟨⟨Z284,(R u121 Z1265 121),Z2342,Z3696⟩,⟨Z510,Z1518,(R u57 Z2490 57),Z3959⟩,⟨Z700,Z1811,(R u120 (R Z2911 u116 116) 120),(R Z4153 u63 63)⟩,⟨Z1023,(R u120 Z2047 120),Z3333,Z1023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
