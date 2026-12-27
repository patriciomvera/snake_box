import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2752316 : Store4 := (node (node (node (node (node (lf 155653) (lf 3959873587) (lf 8389615707) (lf 155653)) (node (lf 14161207443) (lf 507952) (lf 3211583) (lf 14161207443)) (node (lf 972865490711117960) (lf 8255152219) (lf 125355600674856) (lf 972865490711117960)) (node (lf 26940786663461) (lf 136905372803301) (lf 26940786663461) (lf 26940786663461))) (node (node (lf 13221798021) (lf 99517749035156) (lf 1153060608667254972) (lf 13221798021)) (node (lf 46732801122309) (lf 1630342) (lf 3178833) (lf 46732801122309)) (node (lf 2214830105) (lf 655392) (lf 1884262) (lf 2214830105)) (node (lf 1532077) (lf 16175177957) (lf 1532077) (lf 1532077))) (node (node (lf 22541666164743) (lf 8254906427) (lf 3260675) (lf 22541666164743)) (node (lf 117108525670533) (lf 5436465169) (lf 3187075) (lf 117108525670533)) (node (lf 10773348923201055662084) (lf 1062977070778040484) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 3288719399) (lf 131957436235950) (lf 3288719399) (lf 3288719399))) (node (node (lf 10537279629) (lf 851282596235411612) (lf 3244315) (lf 10537279629)) (node (lf 100615582834823) (lf 50583239688212) (lf 125354526933016) (lf 100615582834823)) (node (lf 56627600613383) (lf 62129454243941) (lf 56627600613383) (lf 56627600613383)) (node (lf 3288702993) (lf 811091) (lf 3288702993) (lf 3288702993)))) (node (node (node (lf 1204359) (lf 12550840499) (lf 2072827) (lf 1204359)) (node (lf 29138736029715) (lf 1613893) (lf 3227973) (lf 29138736029715)) (node (lf 103914386186389) (lf 6241869853) (lf 125356405981236) (lf 103914386186389)) (node (lf 468400752277372936) (lf 1117024664621465828) (lf 468400752277372936) (lf 468400752277372936))) (node (node (lf 2617319431) (lf 34638307581975) (lf 140754267521214) (lf 2617319431)) (node (lf 86321931657363) (lf 1941713) (lf 3277149) (lf 86321931657363)) (node (lf 270353) (lf 15504023779) (lf 131955623329876) (lf 270353)) (node (lf 7315267629) (lf 16980484325) (lf 7315267629) (lf 7315267629))) (node (node (lf 9740061023700435124228) (lf 16845873339) (lf 3350935) (lf 9740061023700435124228)) (node (lf 30238247673875) (lf 1728595) (lf 83572547584016) (lf 30238247673875)) (node (lf 125905692598437) (lf 1892455) (lf 125905692598437) (lf 125905692598437)) (node (lf 7449468967) (lf 508967238012370992) (lf 7449468967) (lf 7449468967))) (node (node (lf 44533509398537) (lf 4228341815) (lf 3162407) (lf 44533509398537)) (node (lf 18143619768341) (lf 972894631594852500) (lf 92369446043676) (lf 18143619768341)) (node (lf 10847144912193109417990) (lf 62129454243881) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7583703057) (lf 2056419) (lf 7583703057) (lf 7583703057)))) (node (node (node (lf 4630585349) (lf 837769598330101906) (lf 68727664902236) (lf 4630585349)) (node (lf 15944596496389) (lf 15369674949) (lf 3227975) (lf 15944596496389)) (node (lf 10805764239) (lf 8389369885) (lf 1490998) (lf 10805764239)) (node (lf 1044931881915957412) (lf 1941613) (lf 1044931881915957412) (lf 1044931881915957412))) (node (node (lf 4765048839) (lf 34088551759894) (lf 141304224751857) (lf 4765048839)) (node (lf 117110136283283) (lf 1941725) (lf 3244397) (lf 117110136283283)) (node (lf 88521223381137) (lf 59930430971973) (lf 131956831289446) (lf 88521223381137)) (node (lf 12685025453) (lf 62129856897103) (lf 12685025453) (lf 12685025453))) (node (node (lf 84122371432581) (lf 9224227824150620029082) (lf 3244301) (lf 84122371432581)) (node (lf 3691192343) (lf 679955) (lf 116557896908816) (lf 3691192343)) (node (lf 125906229502117) (lf 468430992672604198) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819226791) (lf 9445818464107210014896) (lf 12819226791) (lf 12819226791))) (node (node (lf 7674638256168252850316) (lf 12819325111) (lf 3162411) (lf 7674638256168252850316)) (node (lf 17593863929864) (lf 671814) (lf 116558702215196) (lf 17593863929864)) (node (lf 127005875314855) (lf 66527500738601) (lf 127005875314855) (lf 127005875314855)) (node (lf 132503030849681) (lf 1859763) (lf 132503030849681) (lf 132503030849681)))) (node (node (node (lf 11074084997) (lf 29140413874196) (lf 1153060609606910172) (lf 11074084997)) (node (lf 46730922074117) (lf 1630279) (lf 3244363) (lf 46730922074117)) (node (lf 1564827) (lf 139103053717661) (lf 131953610063926) (lf 1564827)) (node (lf 385069) (lf 1639371844329701420) (lf 385069) (lf 385069))) (node (node (lf 13356032135) (lf 100617260679318) (lf 3195139) (lf 13356032135)) (node (lf 99516071190661) (lf 7449747535) (lf 3285391) (lf 99516071190661)) (node (lf 29139809902597) (lf 468429893160960036) (lf 29139809902597) (lf 29139809902597)) (node (lf 15906218149) (lf 16175194343) (lf 15906218149) (lf 15906218149))) (node (node (lf 1206980094371930116) (lf 103915996946589) (lf 3211543) (lf 1206980094371930116)) (node (lf 10268893331) (lf 51132995510293) (lf 98966247473176) (lf 10268893331)) (node (lf 1368103) (lf 1044962122311188646) (lf 1368103) (lf 1368103)) (node (lf 1450033) (lf 9445818463007429755056) (lf 1450033) (lf 1450033))) (node (node (lf 1812127763) (lf 1564855) (lf 3326251) (lf 1812127763)) (node (lf 7969714099905612644488) (lf 136903762026649) (lf 138548935098396) (lf 7969714099905612644488)) (node (lf 819750800968704134) (lf 128108608659625) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1466419) (lf 17181909224) (lf 1466419) (lf 1466419))))) (node (node (node (node (lf 141838207991812) (lf 3691405331) (lf 8389615675) (lf 141838207991812)) (node (lf 7748434236364146507923) (lf 507936) (lf 3326271) (lf 7748434236364146507923)) (node (lf 1270064574820999186) (lf 1810525) (lf 131952670539816) (lf 1270064574820999186)) (node (lf 26940786647049) (lf 132506789388457) (lf 26940786647049) (lf 26940786647049))) (node (node (lf 7231862348606289805445) (lf 846776247694688404) (lf 17249034479) (lf 7231862348606289805445)) (node (lf 83417800140907063963435012) (lf 22146662478) (lf 3211601) (lf 83417800140907063963435012)) (node (lf 270365) (lf 6174670880) (lf 1966192) (lf 270365)) (node (lf 1532079) (lf 132507057823917) (lf 1532079) (lf 1532079))) (node (node (lf 22541666164741) (lf 549473243359494170) (lf 3293443) (lf 22541666164741)) (node (lf 117110136348821) (lf 7583965201) (lf 3219847) (lf 117110136348821)) (node (lf 10773348927599370608644) (lf 1044961022799544484) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 4228259887) (lf 1974385) (lf 4228259887) (lf 4228259887))) (node (node (lf 9731956871) (lf 1135011022429913260) (lf 3227941) (lf 9731956871)) (node (lf 12282159251) (lf 121510599237829) (lf 126454038577176) (lf 12282159251)) (node (lf 56628540203047) (lf 66527500755045) (lf 56628540203047) (lf 56628540203047)) (node (lf 7583703085) (lf 811059) (lf 7583703085) (lf 7583703085)))) (node (node (node (lf 9798992004) (lf 12148170899) (lf 16980598971) (lf 9798992004)) (node (lf 46730922074131) (lf 55531042021381) (lf 3293509) (lf 46730922074131)) (node (lf 8117288054694580748428) (lf 68725718605909) (lf 126455917625396) (lf 8117288054694580748428)) (node (lf 468400752277356552) (lf 1080992019110461608) (lf 468400752277356552) (lf 468400752277356552))) (node (node (lf 4764803079) (lf 34088551858214) (lf 17249050873) (lf 4764803079)) (node (lf 99516071190675) (lf 1810629) (lf 3318163) (lf 99516071190675)) (node (lf 10805813401) (lf 15436906723) (lf 136353669906516) (lf 10805813401)) (node (lf 7315234853) (lf 139104127590573) (lf 7315234853) (lf 7315234853))) (node (node (lf 84122371432583) (lf 16845889723) (lf 3178761) (lf 84122371432583)) (node (lf 1677910035) (lf 696403) (lf 85771570872336) (lf 1677910035)) (node (lf 99517145063557) (lf 56631493189671) (lf 99517145063557) (lf 99517145063557)) (node (lf 7449600047) (lf 508966138500743216) (lf 7449600047) (lf 7449600047))) (node (node (lf 6493974569610265067656) (lf 4228309039) (lf 3211559) (lf 6493974569610265067656)) (node (lf 13745439023113) (lf 990909030104334484) (lf 98966515908636) (lf 13745439023113)) (node (lf 100617059377319) (lf 66527500754985) (lf 100617059377319) (lf 100617059377319)) (node (lf 91882494582086001678942224) (lf 2056403) (lf 91882494582086001678942224) (lf 91882494582086001678942224)))) (node (node (node (lf 2483200005) (lf 1482805) (lf 8389607532) (lf 2483200005)) (node (lf 29139004497941) (lf 14295801989) (lf 3342663) (lf 29139004497941)) (node (lf 1319063) (lf 12839492372788973043740) (lf 116560447045686) (lf 1319063)) (node (lf 1044928033423917192) (lf 68727060930661) (lf 1044928033423917192) (lf 1044928033423917192))) (node (node (lf 10134560903) (lf 105015642742935) (lf 141304157634800) (lf 10134560903)) (node (lf 86321931657349) (lf 1941645) (lf 3260781) (lf 86321931657349)) (node (lf 1351717) (lf 59930162274341) (lf 136354877866086) (lf 1351717)) (node (lf 15906250925) (lf 62129856897071) (lf 15906250925) (lf 15906250925))) (node (node (lf 92918464454789) (lf 103916399665309) (lf 3178773) (lf 92918464454789)) (node (lf 3691175955) (lf 14295916691) (lf 131951059927056) (lf 3691175955)) (node (lf 125906229436549) (lf 128108608413863) (lf 125906229436549) (lf 125906229436549)) (node (lf 16040452263) (lf 8892402629997261095088) (lf 16040452263) (lf 16040452263))) (node (node (lf 7674638256168252850312) (lf 1564859) (lf 3195179) (lf 7674638256168252850312)) (node (lf 119307280507029) (lf 671766) (lf 125354795368476) (lf 119307280507029)) (node (lf 100617059360903) (lf 66528037642281) (lf 100617059360903) (lf 100617059360903)) (node (lf 132503030833321) (lf 1728691) (lf 132503030833321) (lf 132503030833321)))) (node (node (node (lf 13221568645) (lf 3557064724) (lf 1153060609606910140) (lf 13221568645)) (node (lf 46732801155093) (lf 6912860231) (lf 3260747) (lf 46732801155093)) (node (lf 855771900466610318) (lf 16980353181) (lf 138550679928886) (lf 855771900466610318)) (node (lf 483373) (lf 1639378441600868396) (lf 483373) (lf 483373))) (node (node (lf 7305658333200028598407) (lf 104465886920854) (lf 3219847) (lf 7305658333200028598407)) (node (lf 117108257235077) (lf 7449731143) (lf 3309935) (lf 117108257235077)) (node (lf 55528894308389) (lf 486445941139210276) (lf 55528894308389) (lf 55528894308389)) (node (lf 15906349229) (lf 132507192058031) (lf 15906349229) (lf 15906349229))) (node (node (lf 86321394720901) (lf 139100905971885) (lf 3293463) (lf 86321394720901)) (node (lf 100615582834835) (lf 50583239802948) (lf 100065759117336) (lf 100615582834835)) (node (lf 56628003282983) (lf 1071984270166769830) (lf 56628003282983) (lf 56628003282983)) (node (lf 3288719401) (lf 1007715) (lf 3288719401) (lf 3288719401))) (node (node (lf 3422740499) (lf 1564847) (lf 3211569) (lf 3422740499)) (node (lf 972865490711134356) (lf 16644776148) (lf 98967321215016) (lf 972865490711134356)) (node (lf 1035923583082487942) (lf 136905372803303) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 3691421747) (lf 17181909208) (lf 3691421747) (lf 3691421747))))) (node (node (node (node (lf 1106053) (lf 11289668611578937106450) (lf 8255135803) (lf 1106053)) (node (lf 1220629) (lf 4161142816) (lf 3350935) (lf 1220629)) (node (lf 10537361555) (lf 6241869909) (lf 1474612) (lf 10537361555)) (node (lf 468400752277372964) (lf 136904835899561) (lf 468400752277372964) (lf 468400752277372964))) (node (node (lf 1105927) (lf 103366241058964) (lf 17248936127) (lf 1105927)) (node (lf 83418980732527781374738436) (lf 1712325) (lf 3342673) (lf 83418980732527781374738436)) (node (lf 2214797329) (lf 6913040483) (lf 2031736) (lf 2214797329)) (node (lf 12483674284) (lf 16980517101) (lf 12483674284) (lf 12483674284))) (node (node (lf 22541666230281) (lf 12819341499) (lf 3318163) (lf 22541666230281)) (node (lf 117110136283269) (lf 1513271052884099088) (lf 3309947) (lf 117110136283269)) (node (lf 99517413531813) (lf 1062975421309026468) (lf 99517413531813) (lf 99517413531813)) (node (lf 7449485359) (lf 62129856716849) (lf 7449485359) (lf 7449485359))) (node (node (lf 11745239183) (lf 1135011022429847708) (lf 3309861) (lf 11745239183)) (node (lf 12282159239) (lf 990910679573217476) (lf 131951596797976) (lf 12282159239)) (node (lf 56628540137479) (lf 57731273498665) (lf 56628540137479) (lf 56628540137479)) (node (lf 3288670225) (lf 679987) (lf 3288670225) (lf 3288670225)))) (node (node (node (lf 1409359877) (lf 12550856883) (lf 2056379) (lf 1409359877)) (node (lf 29139004465171) (lf 178126521409540) (lf 3342661) (lf 29139004465171)) (node (lf 8117414157133615939732) (lf 8389369941) (lf 131953475846196) (lf 8117414157133615939732)) (node (lf 128104447385737) (lf 1117020816129425576) (lf 128104447385737) (lf 128104447385737))) (node (node (lf 2617434119) (lf 34088551858198) (lf 17249050865) (lf 2617434119)) (node (lf 99516339626131) (lf 1941701) (lf 3342691) (lf 99516339626131)) (node (lf 10805813393) (lf 1876069) (lf 138552693194836) (lf 10805813393)) (node (lf 486415151055273996) (lf 15906676909) (lf 486415151055273996) (lf 486415151055273996))) (node (node (lf 92918464454791) (lf 12550824091) (lf 3227913) (lf 92918464454791)) (node (lf 30238247673863) (lf 6107603027) (lf 92368640737296) (lf 30238247673863)) (node (lf 125906229469349) (lf 495453140528414790) (lf 125906229469349) (lf 125906229469349)) (node (lf 11879702695) (lf 132507192074417) (lf 11879702695) (lf 11879702695))) (node (node (lf 7674566190327676371080) (lf 1432179320012849198) (lf 3309863) (lf 7674566190327676371080)) (node (lf 17593863946260) (lf 990910679573102740) (lf 100066027552796) (lf 17593863946260)) (node (lf 127005338443943) (lf 66528037642341) (lf 127005338443943) (lf 127005338443943)) (node (lf 97318524493969) (lf 2056371) (lf 97318524493969) (lf 97318524493969)))) (node (node (node (lf 4630683653) (lf 3557179428) (lf 8389607516) (lf 4630683653)) (node (lf 46731190542357) (lf 15369543813) (lf 3162443) (lf 46731190542357)) (node (lf 1564833) (lf 16980353237) (lf 125356540198966) (lf 1564833)) (node (lf 1044931881915957384) (lf 62129722662957) (lf 1044931881915957384) (lf 1044931881915957384))) (node (node (lf 11208417415) (lf 104465887019174) (lf 3162371) (lf 11208417415)) (node (lf 99516339658901) (lf 1062970472298741900) (lf 3309933) (lf 99516339658901)) (node (lf 29140078370853) (lf 486445941139456068) (lf 136355548954736) (lf 29140078370853)) (node (lf 12684992677) (lf 1648379043718479918) (lf 12684992677) (lf 12684992677))) (node (node (lf 92919001325701) (lf 139100906021045) (lf 3277077) (lf 92919001325701)) (node (lf 3691175943) (lf 14228807826) (lf 85772107743256) (lf 3691175943)) (node (lf 810742502202318980) (lf 1071984270166999238) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 16040583343) (lf 9445818464107209818288) (lf 16040583343) (lf 16040583343))) (node (node (lf 7674638256168252833928) (lf 12819292335) (lf 3244331) (lf 7674638256168252833928)) (node (lf 119307280507017) (lf 5503500310) (lf 126454307012636) (lf 119307280507017)) (node (lf 127005875364007) (lf 132506789404901) (lf 127005875364007) (lf 127005875364007)) (node (lf 132503030833297) (lf 137454121795762) (lf 132503030833297) (lf 132503030833297)))) (node (node (node (lf 11074117765) (lf 103366241173668) (lf 1153060609606779068) (lf 11074117765)) (node (lf 29139004465157) (lf 6912794631) (lf 3293515) (lf 29139004465157)) (node (lf 1318945) (lf 753744) (lf 1736788) (lf 1318945)) (node (lf 163831125229612) (lf 1639378441399468076) (lf 163831125229612) (lf 163831125229612))) (node (node (lf 1122313) (lf 855784546461073558) (lf 3227907) (lf 1122313)) (node (lf 117110136316053) (lf 1712209) (lf 3342703) (lf 117110136316053)) (node (lf 55528088969221) (lf 130307766132901) (lf 55528088969221) (lf 55528088969221)) (node (lf 15906218125) (lf 16175194287) (lf 15906218125) (lf 15906218125))) (node (node (lf 95117487743109) (lf 139100905971869) (lf 3326231) (lf 95117487743109)) (node (lf 10268893319) (lf 50583239802900) (lf 1245208) (lf 10268893319)) (node (lf 30239321546759) (lf 1071983720075411622) (lf 30239321546759) (lf 30239321546759)) (node (lf 7583703087) (lf 1007699) (lf 7583703087) (lf 7583703087))) (node (node (lf 10134659219) (lf 4228259873) (lf 3309875) (lf 10134659219)) (node (lf 972861642219094152) (lf 14564360344) (lf 100066832859176) (lf 972861642219094152)) (node (lf 1035927981531652230) (lf 132506789404841) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 3959857203) (lf 16712007896) (lf 3959857203) (lf 3959857203))))) (node (node (node (node (lf 1204357) (lf 12282405043) (lf 1702428837122097210) (lf 1204357)) (node (lf 15944596496403) (lf 393248) (lf 3178821) (lf 15944596496403)) (node (lf 12550643867) (lf 8389369947) (lf 116560312827956) (lf 12550643867)) (node (lf 468396903785332744) (lf 136905372803241) (lf 468396903785332744) (lf 468396903785332744))) (node (node (lf 1543577607) (lf 1499191) (lf 2056431) (lf 1543577607)) (node (lf 83418980840616371454885892) (lf 1810641) (lf 3178845) (lf 83418980840616371454885892)) (node (lf 270361) (lf 194620404039779) (lf 2064508) (lf 270361)) (node (lf 3288703013) (lf 139104396091565) (lf 3288703013) (lf 3288703013))) (node (node (lf 9739988966106397196292) (lf 12685107355) (lf 3326211) (lf 9739988966106397196292)) (node (lf 1237015) (lf 16174948497) (lf 3342715) (lf 1237015)) (node (lf 95119098552453) (lf 1062977070777794724) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228243495) (lf 508967238281003056) (lf 4228243495) (lf 4228243495))) (node (node (lf 11745222791) (lf 1564735) (lf 3326245) (lf 11745222791)) (node (lf 1253401) (lf 990910679573217428) (lf 138548666662936) (lf 1253401)) (node (lf 10847144907794660253702) (lf 66528037642343) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7583703081) (lf 67076786634802) (lf 7583703081) (lf 7583703081)))) (node (node (node (lf 2483101701) (lf 12282388627) (lf 2072701) (lf 2483101701)) (node (lf 46732801122323) (lf 178127595151364) (lf 3211591) (lf 46732801122323)) (node (lf 8117414157133615890572) (lf 6241820701) (lf 138550545711156) (lf 8117414157133615890572)) (node (lf 792726454291169416) (lf 1117024664621465768) (lf 792726454291169416) (lf 792726454291169416))) (node (node (lf 4764917767) (lf 30239925518358) (lf 17249018097) (lf 4764917767)) (node (lf 117108525670547) (lf 1613965) (lf 3178861) (lf 117108525670547)) (node (lf 10805780625) (lf 55531981545509) (lf 131956697071716) (lf 10805780625)) (node (lf 11879686309) (lf 1957999) (lf 11879686309) (lf 11879686309))) (node (node (lf 92919001325703) (lf 16845856923) (lf 3326217) (lf 92919001325703)) (node (lf 1677910023) (lf 745555) (lf 1179664) (lf 1677910023)) (node (lf 125905424130181) (lf 495453140528414758) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819243183) (lf 141303419314353) (lf 12819243183) (lf 12819243183))) (node (node (lf 7674638247921714299016) (lf 12819325111) (lf 3326247) (lf 7674638247921714299016)) (node (lf 17593863946248) (lf 5570617367) (lf 1277980) (lf 17593863946248)) (node (lf 100616656707719) (lf 62129454227497) (lf 100616656707719) (lf 100616656707719)) (node (lf 132503030849705) (lf 1859795) (lf 132503030849705) (lf 132503030849705)))) (node (node (node (lf 4630814725) (lf 3557179412) (lf 8389492828) (lf 4630814725)) (node (lf 29138736029701) (lf 125908377182341) (lf 3195211) (lf 29138736029701)) (node (lf 1269911) (lf 14832803997) (lf 126456051843126) (lf 1269911)) (node (lf 1044931881915941000) (lf 68726792429613) (lf 1044931881915941000) (lf 1044931881915941000))) (node (node (lf 13355901063) (lf 104465887019158) (lf 3187075) (lf 13355901063)) (node (lf 117108525703317) (lf 5436465223) (lf 3342701) (lf 117108525703317)) (node (lf 55528357437477) (lf 486445941139456036) (lf 138554572243056) (lf 55528357437477)) (node (lf 11611185293) (lf 1648378493358686254) (lf 11611185293) (lf 11611185293))) (node (node (lf 92919001391241) (lf 139100906021021) (lf 3326229) (lf 92919001391241)) (node (lf 10256632912558071889926) (lf 1744981) (lf 92369177608216) (lf 10256632912558071889926)) (node (lf 1026915284316102788) (lf 1071984270166999206) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8781505959783715618958) (lf 9445818464106941382832) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 1543675923) (lf 12819292335) (lf 3309867) (lf 1543675923)) (node (lf 720660063086346376) (lf 573462) (lf 131951865233436) (lf 720660063086346376)) (node (lf 127005875298439) (lf 136904835916005) (lf 127005875298439) (lf 127005875298439)) (node (lf 1080961229026328744) (lf 2039929) (lf 1080961229026328744) (lf 1080961229026328744)))) (node (node (node (lf 11074183301) (lf 103366241173652) (lf 1139548160517701820) (lf 11074183301)) (node (lf 46732801187861) (lf 1468229558850871302) (lf 3342667) (lf 46732801187861)) (node (lf 2214830105) (lf 753696) (lf 1867876) (lf 2214830105)) (node (lf 1433773) (lf 139104396091621) (lf 1433773) (lf 1433773))) (node (node (lf 13745036271623) (lf 4228341811) (lf 3252619) (lf 13745036271623)) (node (lf 99516339626117) (lf 7583965263) (lf 3252619) (lf 99516339626117)) (node (lf 55528894341157) (lf 1062977070778040516) (lf 55528894341157) (lf 55528894341157)) (node (lf 1433647) (lf 16040911023) (lf 1433647) (lf 1433647))) (node (node (lf 95118293082253) (lf 139100905906333) (lf 3162395) (lf 95118293082253)) (node (lf 12282175639) (lf 46734747664404) (lf 116558433779736) (lf 12282175639)) (node (lf 56628540153895) (lf 1908841) (lf 56628540153895) (lf 56628540153895)) (node (lf 3288703017) (lf 1007667) (lf 3288703017) (lf 3288703017))) (node (node (lf 14161191059) (lf 4161142816) (lf 3162431) (lf 14161191059)) (node (lf 972865490711134344) (lf 16644776088) (lf 1376296) (lf 972865490711134344)) (node (lf 1384489) (lf 136904835915945) (lf 1384489) (lf 1384489)) (node (lf 3557187603) (lf 140754200363224) (lf 3557187603) (lf 3557187603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x146229cc29b05e1 0x8da29dc51706ce 0xb2c179453d840e 0x10441ee82da8a7f) (w 0x150e1f883568a83 0xbca2a2c0d101d9 0xfac173454787ca 0x7ec11645498832)) (q (w 0x153620484188a97 0x2a2a7c2cb05b9 0x16c2a8c0d901ba 0x155604982168aa7) (w 0x10ac2a6455787ca 0x143c1cf85088ab3 0xc941a6455b8a1a 0x157e17c851c8abb))) (q (q (w 0x158e26e85618a4a 0x692259c4b90965 0x9e411d456584f6 0x15a613c82368acf) (w 0x6922b5c4090835 0x116406b456d828a 0x46e095811a88b3 0x15be27580bd09e1)) (q (w 0x14122b8c1fb0431 0x15d628e8573817a 0x116a2bbc39f0841 0xfb420d4445888a) (w 0x11dc255849c88b7 0x87a2bcc19d0546 0x15f6058857b8416 0x11e22bfc0b10015)))) (q (q (q (w 0x8ea23cc19d0892 0xf8c19c458182de 0x161612e841c8b07 0x141a205c40b0349) (w 0x141e2b780b5016e 0x11722b7c31905cd 0xdb4270445d8892 0x5c41ad44e189ca)) (q (w 0x161e12e821e86b7 0x6922c4c16b0475 0x10ac1fc458b84e2 0x163e16582de8b1b) (w 0xb7a2c8c3f30471 0x11dc0ce459387ca 0x161e103858688ef 0x165607080db0015))) (q (q (w 0x10522cbc1fb042d 0x4ec10d45998622 0x1414062857e8b37 0x2cc054800a8aff) (w 0x167e25f843c8b3b 0x6922d0c00308ea 0x12622d1c25504b6 0x167e15180030b3e)) (q (w 0x11622d2c017030d 0x10ee00184390876 0x85222cc0e30015 0x12fc24c45a783f6) (w 0x16ae10382208b53 0xd022d6c2090349 0x7ec11545af8752 0x95c12f81a48b63))))) (q (q (q (q (w 0x16d609d83388b67 0x20a223c449088d 0x6d40d244498416 0x14f4110821f04de) (w 0x2b4005426f840e 0x8341fa45b7817e 0xb6c144833e8b73 0x15ee056857a8b77)) (q (w 0x612056c0ad0b0d 0x6922dec36f0276 0x2fc2c345bf841a 0xc3c04f82dc8b0f) (w 0x170e093831e8b83 0xa0a2e2c30d0829 0x10340d245c7824e 0x172e0f384fe8b93))) (q (q (w 0xc8a2e6c127050e 0x10f400145cf857a 0x49c078443d887e 0x147c1c98522887f) (w 0x174e02280ee8ba3 0x3b2010c02102a9 0x5c427f45d5818e 0x5d42df82368baf)) (q (w 0x1766103821c8b7f 0x6922edc20b0015 0x41c0d245dd82da 0x16862d0819c8bbf) (w 0x26c2f0c3df042d 0x6722f1c30d082a 0xf74208447588ea 0xa8a2f2c30d05ba)))) (q (q (q (w 0x94c0d244998932 0xf7420a425384b2 0x10422f4c2db0bcf 0x79c2de45eb8802) (w 0x17b600f821e8b7b 0x1222f7c1b5043d 0xc21a84370896 0x41e08382508be3)) (q (w 0xa1a128c3ab0681 0x17ce0f383ab824e 0xa2fac43107f1 0x3ba21ac437086a) (w 0xbf41fe4437824e 0x17e6187831e8bef 0xa1a2fdc0d105e9 0x179c16e45fd83ce))) (q (q (w 0x102421445ff861a 0x180e04b80f08c03 0x8ba302c2d30015 0xd0a303c2f507ca) (w 0x79c2914297852e 0x3443034609850e 0x18361ef84148c17 0x130422f460f842e)) (q (w 0x18460cb84fe88bf 0xfd2309c1f9046d 0x20a30ac2d3041e 0x185e0578083820a) (w 0xa8230cc2d3041e 0xc3c2a7461b8072 0x144036461d813e 0x187e17c83fc80db)))))) (q (q (q (q (q (w 0xc7a310c021067d 0x189618886238246 0x936127824d07e9 0x98a036c05b00d9) (w 0x1540054247848e 0xa1a127c0f7020a 0x1674127426383ca 0x189e1ee82f0849f)) (q (w 0x1472127c12b049d 0x37c11b46298c3e 0x18b61c984128c57 0xbb2317c2ad0681) (w 0xf8c19b46318512 0x1ce03280728c67 0x18d61bb832906b1 0x69231bc05f021d))) (q (q (w 0x17b42ec4639877e 0x11426745ed840e 0x18f6192834e8c77 0x68410481570439) (w 0xdc01c82388c7f 0x6de0db810e8c83 0xd5a321c3e106a1 0xddc1fe46458652)) (q (w 0xffe1bd83fe8c8f 0xbd2324c1750469 0xdac29046438c86 0x19361cf841a8c97) (w 0x193e1ae83e90851 0x882328c3f10439 0x111c001465387e2 0xdcc1b8852e888f)))) (q (q (q (w 0x162e13b858a8cab 0x88232bc1a304c9 0x74c11a465982a6 0x196e20482770852) (w 0x81c29e81d10471 0x17be2f7822083a3 0x19760f381e509a5 0xd4232fc58b0a79)) (q (w 0x6bc0fb4661864a 0x7460e8826e83ef 0x9be103865b0b45 0xd5201ac0350469) (w 0x6c174465b8652 0xa8c2d484888037 0xdcc2914489851e 0x198e06f85688b53))) (q (q (w 0x102c20e4665840e 0x1b6098806c8ccf 0xa221c4430005 0x110400144398872) (w 0x1106238819c8007 0x8120cec4730339 0x1254151420588fa 0x11ce24b82a288e3)) (q (w 0xa8a23ec49b0545 0x127c1514495893a 0xc9e25683268547 0x101a24bc4c7080d) (w 0x130423f4407898a 0x11a6260846888ff 0x11c2220c4c10881 0x130c21c44718982))))) (q (q (q (q (w 0x676261819c8873 0x1132239c4c308e5 0x12fc231444d897e 0x124625f849088c7) (w 0x11f2001c4b90005 0x12ac245447d8972 0x110e25584428917 0x120a24ac4ab0929)) (q (w 0x12142334483890a 0x11be242846e88cf 0x115a227c485089d 0x16fc11d4457890a) (w 0x4ec2c18214890b 0x12761b8851e8937 0x4e40ff81fd0b41 0x55a24fc21b042e))) (q (q (w 0x12ae11085ef0032 0x1072256c17106b1 0x99410f44b98376 0x10361f6840d0bde) (w 0xf4225fc58b046d 0x130e1be84c18772 0x852262c36d0a3d 0x18b41ef84c78276)) (q (w 0x7e00f821c8b07 0x85a2dfc63f0412 0x6cc20545938b26 0xf1a205c421083a) (w 0x5640c2462d875e 0x8242df821e8c7f 0x326064843c8b7f 0x40a334c2bf0545)))) (q (q (q (w 0x184087407980f2 0x24604880f08207 0x19ae0ce848104d9 0x1152083c209020d) (w 0xc6427740038006 0xac6158841c88ab 0x3220aec15d045d 0xe4c20b40c9819a)) (q (w 0x100c20a40cd861a 0xb1423984a28cdb 0x128e00a833a88e7 0x1232337c1a90735) (w 0x19c600a828d088e 0x8c2339c1d30b45 0x105a118c1c30382 0xc0534397872e))) (q (q (w 0x7140e0863c8007 0x10c04c80f0814f 0x19d61928336838b 0xc4a251c13d0945) (w 0x10f4254808b010e 0x12da33bc49908fa 0xa0a33cc66f08f2 0x1dc001467b84ce)) (q (w 0x19fe0d484168cfb 0x1a0612d83a70ad5 0x1a0e0ed81df08ed 0xb6a340c42d0d01) (w 0x10bc1fc42cd859a 0xba2343c37b0d0b 0x55a173c2e70556 0x106a174c5d90bda))))))) (q (q (q (q (q (q (w 0x1a260d285a3074e 0x148a345c42b0ad5 0xe4c1e5468d8be6 0x1a461f682208d1f) (w 0xd641aa81d302f1 0x7e00f821e82f3 0x1532349c2b10d15 0x10a234ac3a5062a)) (q (w 0x1a661de869784f6 0x1922174c26f05d1 0x94c10f427584ea 0x6e42ec46498186) (w 0x102413782e90836 0x29c14242e98856 0x7cc0f781a48d37 0xa3c24584b48d3b))) (q (q (w 0x58c115448b8732 0x594117416384d6 0x11dc23a84430192 0xae415b834c8193) (w 0xf9a25ac321069b 0x784143469f83f2 0x1a860b5823483c3 0xd561aa861b06ad)) (q (w 0xe6230dc0370541 0x17e2351c441095e 0xf0421445f98246 0x1a9e0dc856a8d4b) (w 0x140a354c39f0831 0x4021b6c50106da 0xcc080450180a2 0x186c32746ab81f6)))) (q (q (q (w 0x10d4243828e8c9f 0xe8c0a88340890f 0x1ab61bd83f88747 0x10bc357c38107f1) (w 0x2cc02880f68d63 0xddc194833e8d67 0x1ade072800a8d6b 0x5dc31a46b981c6)) (q (w 0x81c01a853c8c6b 0x1abe21886ae806b 0x1aee1bb832906a9 0x196235ec37707f1) (w 0xd8419b40bf817e 0x45c08546bf864a 0xc1c18f41178226 0x1b0e33f82868d83))) (q (q (w 0x992362c32907e9 0x24c07642658376 0x1b2609380ec8d8f 0x552365c14d0449) (w 0xc6420f46cd8372 0x1b4620486988d9f 0x1b4e097805701ed 0xd0a36ac1fb07cd)) (q (w 0x47c07646d78652 0x1b6e0f383c88db3 0x1b76163806100e9 0x1b7e204825d0c99) (w 0xd1a368c42d0da1 0x48c14346e18266 0x1b9609182828dc7 0xa1a373c2790479))))) (q (q (q (q (w 0x10b420c46e98252 0xfea375c409073e 0xbe41fd46ed8856 0x1bc60b882388ddf) (w 0x882379c1f9042d 0xa0237ac14d0156 0x9cc08342418482 0x41e0d285c904a6)) (q (w 0x8720f8c1f503e2 0x820fac14d0412 0xfa41a0833f036a 0x10c41cf85770832) (w 0x12b619484ac8043 0x1bde10380c30441 0x1be604780a1088d 0x112237dc30d0bd1))) (q (q (w 0x1802224c2d30162 0x151c11646fd8b16 0x9140d246ff81a2 0x1c0620e84190376) (w 0xd12381c2fb01f5 0xde42564705875a 0x8540d58416895b 0x8bc01882f48e0f)) (q (w 0xadc14f470981aa 0x19160ba86448e17 0x882386c04501e1 0xee4300470f87e6) (w 0x1ba60f486e88e23 0x104a389c3870d09 0xab41a147158732 0xee41aa47178682)))) (q (q (q (w 0xb8e17186b48e33 0x18c238dc3eb05d5 0x7b40394631810a 0xc8238ec05700e7) (w 0xdec38c471f857a 0x1c4621687108e33 0x18f2330c3630cc1 0x10b436f472186c6)) (q (w 0x1036204840c8dbf 0x1a4a391c3630ce9 0x78c14346938812 0x1bd610586f48e4b) (w 0x82349c42b0d25 0x4ec2b840218702 0x1ca618282a28e4f 0xbaa2dac3250b69))) (q (q (w 0x10841f5872b855a 0xc64061825d0b0a 0x108632584fe87d7 0xfe22fac3870be9) (w 0x199428d472d870e 0x167a397c50f09ce 0xbc406587318536 0x80c11747338a7e)) (q (w 0x7241db420381a6 0x10d422980a28393 0x1cde0d381428e6b 0x148a280c0b90a01) (w 0x108c1fa44c5898a 0x18e631c835c8847 0xe6a39cc2c30a45 0xf8419c83350356)))))) (q (q (q (q (q (w 0xcd6103821e8357 0xbaa39dc493053d 0x11b40b343ef87de 0xd8c28b41678886) (w 0x11f4254446d8a2a 0x150c11c447d8626 0x112e21a844a8e7b 0x1cfe0a0844308c9)) (q (w 0x1d06098805701fd 0x1a0a3a1c2b70b3d 0x1d16141828704d2 0x6423a3c13b0431) (w 0x43a3a4c1950032 0x1cfa0dec1bd0376 0x1cfe10a82170026 0x9860cf81a304c1))) (q (q (w 0x196239ac0770e69 0x34411640b98172 0xdd41ab422d83f6 0x1264248829e8e97) (w 0x1d360af81888923 0x17ea39dc4470e75 0xd022fdc22f07ca 0x34c17946218c42)) (q (w 0x112e22580468e9f 0x190e14e80d50c85 0x10423a8c1270509 0x10ea208c4010616) (w 0x2240644753811e 0x8523aac0970193 0x77c0c5475783fa 0x38c30b4759826e)))) (q (q (q (w 0xce230bc2d3041e 0x198219cc13d0516 0xf2a0b0c161053a 0x3a42a7475b83ce) (w 0xc1c334475d8a7e 0x111a3afc31f0642 0x104a3b0c0cb019e 0xccc10a47638806)) (q (w 0x1d9e144858e8ecb 0x17ea3b4c0d10a7d 0x17ee068802b0052 0x8523b5c2ff0add) (w 0x1c0a3b6c73f034e 0x6042d84703816a 0x3fa3b7c2810b63 0x594321477185f6))) (q (q (w 0x71c0e5834e8c87 0x1dce09d85a68397 0x1c2c14f82bb0791 0x32c0678439091e) (w 0xf26165853f05e2 0x14fc178802f0e69 0x4f40c5448f8596 0x354223413d801a)) (q (w 0x14fc07482868e6b 0xa7417a477583ce 0xa023bbc761088e 0xed2102c205047e) (w 0x60431e86610576 0x12dc25e866f0e46 0xed63bb80a7814e 0x8fc14180e90a7d))))) (q (q (q (q (w 0x110c23b840307ce 0x12f604580990596 0x14fa31ec2cb0e65 0xb7c14583b50196) (w 0xc2c31e43b58596 0xa2c16e8161076a 0xa021dac2cb05be 0xbc20e3c169038e)) (q (w 0xeac1da83210e16 0x3b406787610926 0xb2c16f828b024e 0xf2429c8728876b) (w 0x3b43b083b503ce 0xb7c14582dd024e 0xf2627f83b58596 0x105231ec2790e21))) (q (q (w 0x1262185c30b0802 0xbc418f82b7060a 0x10f424cc2cb0642 0x26429f8127019e) (w 0x5a21e4c3c90116 0x19860c3818b0382 0x121a385c031030d 0x1b9a391c0cf0196)) (q (w 0x1b7c28c4733840e 0x1ccc36fc51509da 0x146e399851a8ef3 0x1c8c0e2c1270389) (w 0x1cce29f82cb05be 0x50c0c4819902d1 0x9fa3bdc6610e6e 0x50c0cd819904da)))) (q (q (q (w 0x12f428d41438e6e 0x56c1a581df0ef2 0x50c0c3818b02b2 0x1204232877b0eea) (w 0x3ac21c844308d6 0x1ccc04a809901d2 0x34406383c90426 0xbc429f80cf0196)) (q (w 0x1e412140958596 0x25604a84fe81d7 0x3c20a1c011090d 0xed4391415b8022) (w 0x71416582df0a7e 0x10f407484988333 0x32c06781990132 0x1bcc2b440e98a7e))) (q (q (w 0x5e00b821a8333 0x31c27d809b0331 0x25429f80d109fa 0x79c053409581d2) (w 0x1ec2218447040a 0x612053c32507ce 0x198402381e5038e 0xf9c237844f065e)) (q (w 0x1cec14f807b0926 0x180203dc02f014e 0x1372053c3bf04f6 0x197c27640e9812a) (w 0x71633285108333 0x35a0e3c4090d51 0x16942434205888a 0x6620a1c14302be)))))))) (q (q (q (q (q (q (q (w 0x66621686810b0a 0x66213fc6650a31 0x666397827f0812 0x904203427f83ce) (w 0x66203dc49500f6 0x1ec15b82bb0db6 0xcda03dc0c704fe 0x90c11583db0302)) (q (w 0x606341827d0402 0x6660c482290501 0x112c3ac839b0302 0x1e424c86db0252) (w 0x1ca423082b70576 0x111c21e8443096e 0xbc181807b01a6 0xc1429f82cb05e2))) (q (q (w 0x1414145830f061a 0x35a03cc09501d2 0x1ca4244845d0002 0x199436f4001860a) (w 0xadc15d86db0e5e 0xc3c186802f0002 0x71c2c284f28003 0x148c2938409085a)) (q (w 0xadc15d86db00f7 0x406981430922 0xc34182802f0606 0x1e426e8505061e) (w 0x14fc16582f1012a 0x616582dd05be 0x1e600680130315 0x10ea06bc2050d05)))) (q (q (q (w 0x2843a94143805e 0x8060ff82168303 0xea102c02f0301 0xee432d403b80c6) (w 0x4e421d406386ea 0x35c0c5422b805e 0x8640fe81430022 0x10ea06bc02f0456)) (q (w 0x121c16f414380ee 0x28409c85708433 0xb2c39382188457 0x80406b422b8456) (w 0xb6429f82cb05e2 0xbc069822a81af 0xb2c178853f01ae 0x112c0cc40d785b2))) (q (q (w 0x10f424c81290876 0xbc401780770142 0x10ea0ccc53f0596 0x7f413e82150b62) (w 0x110c21e86830932 0xbc401780770142 0xb7c29f81990596 0x121a06bc2cb01ae)) (q (w 0xb7416d80770142 0xb2c178802f01ae 0x143206bc0950a7e 0x666284850f0dd6) (w 0x4c0c581e700f6 0xc0c04a848f001a 0x35c000830f061a 0x54091848e80f7))))) (q (q (q (q (w 0x8ae16582db063e 0x403d8241812a 0x169c21d407b81ae 0x14fc16582f1005e) (w 0x4ec2cd80a1011e 0x3aa06bc07b012a 0x117c23481690452 0xbc3378679095e)) (q (w 0xc940f381a90382 0x128c0c383e307b6 0x34009813d0672 0x254182830f091e) (w 0x14fc06b800100f6 0x412082cb05e2 0xc2c3a1409581ae 0xc3416d831d0516))) (q (q (w 0x1dc178802f012a 0x403d82cb0a7e 0xac385400181ae 0xb4013818680f7) (w 0x1d2a016c07b05ea 0xcfa03dc3290772 0x204ac32906ea 0x9ac23b400182fe)) (q (w 0x43c159841e81af 0x892075c40904ba 0x4f62d181a50d4e 0x5a605a812b01d5) (w 0x1c220c3c09b05b9 0xb2c37c81c183f6 0x90602d80228453 0x3bc223802b05e9)))) (q (q (q (w 0xb2c093808b0ec2 0x9f61ef82148487 0x1b5a13fc00109fd 0x1d9420b429f86f2) (w 0xbd613e84148577 0xe7c1a3430b8666 0x4bc265432f8706 0x26412143398256)) (q (w 0xe6e13482828487 0x162c005816f0469 0x2b42c385d9028a 0xa7a056c20704ba) (w 0x162c35043b5829a 0x1ae032806a8793 0x160201fc03f01dd 0x80421e40e181c2))) (q (q (w 0x177a100c2df0516 0x16cc087810d00be 0xa2e0a685d8821b 0x54017875d0875) (w 0x1dc16d82f1063e 0xf6e165853f0a9e 0x2b626d80ad09a9 0x90c3b0815b05bd)) (q (w 0x2b4273415b8596 0x1ca2056c0e909b2 0x3a60ad8321056e 0x14fc17880ad024e) (w 0xb2c1ed830d061e 0xbc0c0854e815b 0x56e29f82cb05e2 0x137409380e9030d)))))) (q (q (q (q (q (w 0xb2c056853f05e2 0xb2c11582dc815b 0x2b43b484dc81d3 0x1a741de83d4815b) (w 0x106c15382550b46 0x60620483a50832 0xe5409f81e30359 0x1641f3840508ea)) (q (w 0x11441628163064a 0x129439d82a303f6 0xadc0ad843d090e 0x4a403b80150df2) (w 0xc7416d80e90246 0xbc4017831f0a9e 0x1c0a02cc53f0596 0x13e428780e98256))) (q (q (w 0x5a427d413f818e 0xfdc074415b89d2 0x2b429f80c70a0a 0x10b40c040e985ae) (w 0x132c02b877082d3 0x5a427b86e90672 0x4fc0ad80e909d6 0x31c00083f705ae)) (q (w 0xc3c18683030a7e 0x605680e700b2 0x159c1f681710d49 0x149a074c2790ad2) (w 0x2b40738059061a 0xb2c10282f0827f 0x4a4100849882b7 0x10b40e384cf0a3e)))) (q (q (q (w 0x56c17d85230e82 0x31c07383f705ae 0x56e16582f1005e 0xbec267805701f1) (w 0x10f424c811d0252 0x34c2cb80850142 0x31c1fb82d702b6 0xbc429f802f0606)) (q (w 0x39c02c80010596 0x613f813f015a 0xb5c17d8741099d 0x2b429f80c707ee) (w 0x13bc00086e904fe 0x2b40738059061e 0x16610386f08003 0x2b613581dd0509))) (q (q (w 0x34e02780dd01ed 0x14242ad838307a1 0x26422340f98a1a 0x5c10c413f8116) (w 0x56e027800a802f 0x6061bf82a106b1 0x14fa0c3c0010a49 0x52412841ad818e)) (q (w 0x71e1dd83568293 0x7d432882510349 0x64c0cb81cd0b46 0x7d62e88416832f) (w 0xcb43898201861a 0x1c5a102c527030e 0x147c1c2814d0ca6 0x8661028187016a))))) (q (q (q (q (w 0x8841a0820904c9 0x5341c286cb0ca6 0xc3416e422b8a3e 0x864165822b010a) (w 0x892102c187040a 0x149a10cc0b504a6 0x17e42774205840a 0x61c102869304ba)) (q (w 0x65e0a68196840b 0x149a115c30d082d 0xbf41fe83870402 0x90e102818705ae) (w 0x1afa09fc13f0545 0xbf437642518266 0x90c102818705ae 0x90c1c285f68487))) (q (q (w 0x816102818705ae 0x87c11282090ad9 0x99614d82f68487 0xf1a102c2050a09) (w 0xfe213fc3cb0572 0x1b442d942a7870a 0x1a741de80f885bf 0xf0c20782570b66)) (q (w 0x95e2f0841281f3 0x14420c0c1710301 0xaec37d42fb8b2e 0x150a15dc1fb061a) (w 0x5c4378823b084a 0x1ce40948322872b 0xe561bf8394874b 0x5f21ddc02906a1)))) (q (q (q (w 0xe94267417d839a 0x183c04286d3074b 0x1374217830d040a 0x61c10285e3035a) (w 0x3940c041ad8a4e 0x61c0d6872c8303 0x37c2c480e8877b 0x6b426e80e984f2)) (q (w 0x178c10243bd877a 0xaec28843bd877a 0xa9c28f42bb840a 0xef40d681870576) (w 0xa7439841ad8a4e 0x9a413585a0854f 0x35e13480d68577 0x86a00bc0170b25))) (q (q (w 0x10ac0d643bd801e 0x3a417e43cb830e 0xb5c28885f507f6 0x3a61e581ad030e) (w 0x10721eac5b30839 0xf6e05385b30636 0xacc0858117049d 0xc6c09580d30832)) (q (w 0x19c08d40d38812 0x1a4c2d9810904f6 0x3cc05980a90016 0x137437684ef01a6) (w 0x61c0d682cb0b82 0x3a43b482050796 0xc9409d833680cf 0x87c19e845a8153))))))) (q (q (q (q (q (q (w 0xa840bc40d3844a 0x3ce09285d281d3 0x8e2084c1250e19 0x19541b6417980fa) (w 0x6b62d484fe830f 0x16ea102c3bf06ad 0x15dc326830307d2 0x7e413a424f873e)) (q (w 0x6942ee8204866f 0xcf61bd8524840b 0xcf619e83f90a49 0xcf619e84310a49) (w 0x2a21abc1cd07a1 0xe4428f852106ca 0x2a6282833d0d16 0xd5a19ec3650ce9))) (q (q (w 0xb7c27741d383a6 0x141405482cb0b82 0x11e09480468153 0x2a635780a90a49) (w 0x10242b586990b65 0x6bc1a042df873e 0x2a429241af8c42 0x41408d40a989fe)) (q (w 0x46e1398564820b 0xcf21abc2df09d9 0xefc2d9436d8722 0xf2e2cd851e86f7) (w 0x180408c81150215 0x107420c82b306f6 0x106208ac0850812 0x4ec290840906da)))) (q (q (q (w 0x147c18d83cb022a 0xb2c2e084ee822b 0xf043004115822a 0x5e06580168233) (w 0x121208ac11509fd 0x10ac08a436d8b16 0x1bf41af862c822b 0x97c1c882fb07f2)) (q (w 0xc3c20e841909de 0x79c204854f0606 0x2a621580a90a46 0x13bc1d4831b0831) (w 0x2a408a8409013e 0x151204fc4ff0856 0x10407740a9824e 0x27e04f8504822b))) (q (q (w 0x15e217dc00501d1 0xaa420c431b83fa 0xf0609880f686f7 0x8521e8c0610569) (w 0x27c29243df826a 0x2e610380b887c7 0x1d321f3c3650b69 0x10b416f43fd86d6)) (q (w 0x3e621680f885bf 0xfb420f83f30e55 0x9740618319043e 0x3e612e80f8880b) (w 0xc0c187858509dd 0x10ac204854f080f 0xd7c033409f813e 0x149404f80678b1a))))) (q (q (q (q (w 0x6161b48184813f 0xda6091812709a9 0x16fa20cc25d0205 0x1b44344425584aa) (w 0x106e12a842b0812 0x106c1c580a70279 0x21421583f904aa 0x101c31184ee827b)) (q (w 0xfe409e80d304ba 0xf8c204809f010a 0xffa04fc5250856 0x19c04f40d38862) (w 0x27e2d1824280cf 0x13fa033c0670a49 0x4f60338001093a 0x41af81af0981))) (q (q (w 0x4f4194839f00ce 0x74c0e341af885a 0xe7c194824f0b46 0xd7c16581af085a) (w 0x108409e80670002 0x40d680670002 0xe9c261413d80ce 0x1b44139869d034a)) (q (w 0x6be09e842d0e22 0x40e3c3630a41 0x6be0d7851f00ce 0x74e16d83030dd5) (w 0xd7c165833f0512 0x90e033839f0002 0x3c40768027002d 0xcb4165809b024e)))) (q (q (q (w 0x198c16f84d4802f 0x187412183f1002e 0xb2c0e94017835e 0x169c1ab409b835e) (w 0xa241978133085a 0x6bc09e861d0136 0x173c1ec4017802e 0x48c04dc28703b2)) (q (w 0x15ac07c830309d6 0x103c00b8199085a 0xcb4033800106be 0x4f41e181af073e) (w 0x5c0b4813c802f 0x3e62d18666802f 0x8120b4c1c70a3d 0x162c11a83f1041a))) (q (q (w 0x1314000419982e2 0x71e00b8067035f 0x74e28683670a15 0x524000835f0331) (w 0x19c000835f0652 0x148a0ccc13d038e 0xd9c2904205802e 0x664102c205041b)) (q (w 0x14420ccc0670002 0x4f414f81330ae2 0x14140e3858f0512 0x66c39f42438332) (w 0xc1414782cc849f 0x1b541278255892e 0x704114848d064e 0x23c050851103f6)))))) (q (q (q (q (q (w 0x4f40bf82cb081e 0xd240cc81c7065a 0xb6a121c5050486 0xb2c29c8729090e) (w 0x165c04780a1065a 0xc9c12a86d484e7 0x8a4127848d04e6 0xcb42cb808f0142)) (q (w 0x14ec16581fb0382 0x103c0cc824303a6 0x4f40bf80670002 0x148a00bc1c7002e) (w 0x1d9c1da4199841a 0x81409e81c7002e 0x16ba0e0c0670002 0xd7c0e080850ca6))) (q (q (w 0x5c0a680670002 0x13fa00bc13d038e 0x20a033c5050796 0xb8c17e408385a6) (w 0x1824069839f0042 0x13fc2928067024e 0xb4c2b7402189ba 0x18f42944067815e)) (q (w 0xa1c0c1821a815f 0x1532069c50501e2 0xc0c09ec4090972 0x31c1b68183863e) (w 0x49c06984fd01da 0x85c2fe850c81a7 0x19ec11b81f9085a 0x34e07680c701a6)))) (q (q (q (w 0xa0c10b82670c25 0x34c27d80ed018e 0x162a069c1270a22 0x13920c1c7110306) (w 0x135c0c181c18bfa 0x60c21681c08307 0xab4367418389ae 0x164417f83ed05ca)) (q (w 0x30400581770472 0xc6412f8619021e 0xdb426a84c900be 0x60c08e81230252) (w 0x17e00b84df07ee 0x43c2d98337042d 0x2c18c805b0182 0x39407184d50992))) (q (q (w 0x60c08e81230252 0x5c26c84df00be 0x60e0ba81a480bf 0x84069805f09b5) (w 0x17e13382808043 0x43a069c0170a39 0x110a0e0c05b0182 0x73c0d241398272)) (q (w 0x73e37986e6838f 0x74e194814f052d 0x5c40e780c70d91 0x137428880210a0a) (w 0xee026803a8043 0x820e7c1fd042d 0xbda010c4dd0152 0xc606a822f0062))))) (q (q (q (q (w 0x13ba054c31907a9 0x33c08a42058126 0xdfc1ca83f8822b 0x8a61b7851e841b) (w 0x2a2121c3190205 0x59a127c409014e 0x9ac0b342558bf6 0x344384822d045e)) (q (w 0x9ec0eb425f83f6 0xefc0b681ed00ca 0x133a0ebc12d021a 0x21418c81d70dd2) (w 0x9d408642738a46 0x15bc31d83f3025a 0x3bc18c82ff09fe 0x9ce0938273010a))) (q (q (w 0x9e411b83f30ed5 0xa5c0638272852f 0x9ce0108205010a 0x14442b782c904bd) (w 0x2140bf834905fe 0x1daa12fc089012e 0x13f214bc2f30592 0xa5c06885190bfa)) (q (w 0x81412f8085024e 0x97e06982730042 0x93c27642738c7a 0x10b43888267045a) (w 0x9cc12f80210126 0x1bfc0578512845b 0xf0c116871104ce 0x812057c01704be)))) (q (q (q (w 0x2bc010842b049e 0x10ac20483da840b 0x24c00b820509e2 0x8628280af0042) (w 0x114c05240af89ba 0x4c10a40a5886a 0xb443a74205814a 0x97e096810c845b)) (q (w 0x50c139c2d105e5 0xc640eb4143814a 0x79c0f484cc83af 0x35606a815c83d3) (w 0x86a0aec633098d 0xa5e09d849b0c62 0xa7e10d81ff0ce1 0x1c02164c0df0acd))) (q (q (w 0xb36388840904f6 0x3e216fc15f0c15 0xb422140a7814e 0x7f40ff80150d06) (w 0x131c24d821b07ca 0x57207cc3710276 0x57609d854d0722 0x14320fec0790285)) (q (w 0x3e60f3852f01f2 0x1b9a0ffc28709fe 0x19433980710226 0x35c27e82070dfa) (w 0x153418484950566 0x168c0f181e9057e 0xfac0ec850309d2 0xc8430482bd04b6))))))))) (q (q (q (q (q (q (q (q (w 0x7fc1438283063e 0x57428641ff8d2a 0x2dc277415d8a5e 0xf1c1d786008437) (w 0x99c2a6815d0722 0x3e60c380f90502 0x13fc07c83eb09dd 0xc5434a81ff0246)) (q (w 0x1024158856a81f3 0x8b405240f981f2 0xc409c8214814b 0x4e606b822d03f6) (w 0x4e40aec1fb07bd 0xc541d4854c8273 0x80c007844a830f 0x3e60c380f883ff))) (q (q (w 0x35a0c3c0bd05d5 0x35e143828303c6 0x80e18c80c301d5 0x4ec263829f0935) (w 0xac602580f6853f 0x1cd2171c0430ec1 0x10433b42e5845a 0x1063b080ed01de)) (q (w 0x180a048c0430121 0xa6c2ae40438086 0x30c20c42eb8762 0xc740928472860b) (w 0xc12092c47d063e 0x80c05743058632 0xcbe21680f8864f 0x48c2fe83378a46)))) (q (q (q (w 0x3ac277435789fe 0xa7c075c5070a0a 0xb3c17882f3005e 0xdc400b840f08fa) (w 0xc741818321023a 0x62c014829e86db 0x79c00b85bd0276 0x1154075c01701d6)) (q (w 0xdc429182c30672 0x13fc1ab832f06da 0xc0c07585228317 0xdc4190831d023a) (w 0x3ac15f852281d7 0x13fc1ab832f0316 0x13fc216860881d7 0x10415140f981f2))) (q (q (w 0x12dc14681aa8083 0xbc417b8761091a 0x3cc162418b856e 0x10425087610646) (w 0x2440c584710546 0xc242fe837109ca 0x5c207831f0642 0x3ac27f832f0246)) (q (w 0xdc400b829e8083 0x4cc32e863e8123 0x81c112812d047a 0x1434061825d0406) (w 0x34428c82790122 0xbc417980c7005e 0x13dc2728125059e 0x3ac1b88017081e))))) (q (q (q (q (w 0xbe19784ff0082 0x9e43a381f90469 0x5840ac84db03fa 0x136427185bd0ee6) (w 0x49c26a8203015e 0xbc0f385fd023a 0x1040758371002e 0xc14057402f89fe)) (q (w 0x15742698531025a 0xc8415b82b90582 0x24627b84e5024e 0x49c26a832709c5) (w 0xafc1758321023a 0x13fc1b8802f0122 0x147c197804101d6 0x1060ef8286805f))) (q (q (w 0x9b2048c309063d 0x12cc09c839d0336 0x129c254850508fe 0xa0420f831304ba) (w 0x103c18e875b0722 0x3ae0f38123002e 0x85c005802503f9 0x15441368619047e)) (q (w 0xa0428281390a22 0x120c1d4841f04ba 0x3ac15e866900da 0x133c12f81bf00ca) (w 0x49c0948123002e 0x2dc196840903ce 0x4cc31f8638804b 0xfbc19f8345071e)))) (q (q (q (w 0xbc414c82910752 0x97c167819f0346 0x13bc05b84cf004a 0xf0c0f381290246) (w 0x3e427f833707ee 0x3e40918455005e 0xbe09384dc804b 0x3e4093802509b9)) (q (w 0x9419781ac804b 0x1b616684f4804b 0x70c0d382690b41 0x85414382830026) (w 0x7ec01881fb0b2e 0x10b434a40eb845a 0x2dc38e810c81f3 0x4960e28504821b))) (q (q (w 0x133c27780b70da5 0x48c094851101be 0x133c08684ee8273 0x15c039809e821b) (w 0x35a039c4cf0a0a 0x35e15f809f892a 0x58619080910a46 0x148c161833900e5)) (q (w 0x5c07581610a0e 0xc8415e80f9004a 0x13bc02b83c080e7 0xb3c17980c7099e) (w 0xafc161821b08fa 0x3ae18f83210a46 0x144426780df0da5 0x21418d821682c3)))))) (q (q (q (q (q (w 0xa0c0e181e302c2 0x15d40b0418b850e 0x148c15f82c30316 0xc8403980eb0122) (w 0x3e40128017081e 0x165c018820480e7 0x90c12e850503f6 0x8b400b84cf09de)) (q (w 0x165c28340eb81ce 0x48c09480eb010a 0x4e4039811d002e 0x165a039c02500e6) (w 0x4c408640eb813a 0x13bc3758739099e 0xc8418f82bd0606 0xc0c04d410d804a))) (q (q (w 0x26e1cf86eb085a 0x1b1a09cc4550dd5 0x224223416181a2 0x190c2d0418b812e) (w 0x2341358269034e 0x165c141821509c6 0x48c14380eb02c2 0x1cc26e40eb83f6)) (q (w 0xbcc16783128347 0x17ec21a84a7063e 0x1b2407780970112 0x5c20781a301a2) (w 0x1cc10980af01d6 0x27a017c073005e 0x1a414340eb8122 0x3411683210be2)))) (q (q (q (w 0x34436480ef0bf6 0x1a6012817f0346 0x48c26c820309a9 0xbc034811d024e) (w 0x1a7c11e402f80e6 0x1cfa034c1590696 0x78c11e872103f2 0x16cc143816b078a)) (q (w 0xf242d141ab82fe 0x17c20d6c20704b6 0x3b407782d1012e 0x6fe17b829d05e6) (w 0x24c07883bd0be1 0xbe01785108127 0x11f20e2c0f90a45 0x77e17882cf0aae))) (q (q (w 0x704005816f0075 0x133c033812d0356 0x9e41fb82ff09de 0x24c23e830100d2) (w 0x103c14c82ef04f2 0x1cc012817f002e 0x31c15f86e90606 0x77c0d180cb019e)) (q (w 0x1ba40df802f057e 0x5fc0d18321063e 0x7142078017004a 0x1cc05785210a0a) (w 0x5142ea84be8077 0x6b419a85d9010a 0x9401d802f040e 0x4419d402f8346))))) (q (q (q (q (w 0x49c0174011801e 0x2bc271402f8346 0xc43b682868077 0x1bac23681fb045a) (w 0xd8c1a4831f0606 0x26c1a4816880cf 0xd240cc802f06be 0x26c0b44069805e)) (q (w 0xf5a039c02f06be 0x99c14281d90e3e 0x10b403983b90e22 0xba039c02f06be) (w 0x3ac08640938332 0x14441908523057e 0xba04dc02f098a 0xa9419f40cb898a))) (q (q (w 0x1cc04d40eb8552 0x19a01dc0690076 0x1414017802502fe 0x8bc12a80ee80cf) (w 0x152c04b808904d6 0x142c06881fb0b2e 0x19c29140698a2e 0x39c010806906ce)) (q (w 0xbc012817f0076 0x1bd40ad81968043 0x18ba01dc35f09ba 0x53404983b50652) (w 0xbc1af80250196 0x4e2010c02101f2 0xbc01081690246 0x93c18a806c80cf)))) (q (q (q (w 0x841a48123085a 0x75c267406780ce 0x4a409184ef016e 0xbc03380210332) (w 0x74c01d4069804a 0x66403480af09c2 0x940108067024e 0x24a010c02f06be)) (q (w 0x3e4065403b81f2 0x2bc2c580e080cf 0x524150803700b2 0xec03384ad0652) (w 0x94017835f0042 0x96072823c8043 0x84292402f82ee 0x1bba02cc61f0077))) (q (q (w 0xe341c580678862 0x1a54346405980b2 0x10ac02c84dd09fe 0x29a02cc0210a4a) (w 0x1640578315027a 0x164377803a80b3 0xfe201dc03b0856 0x1662a1823b084a)) (q (w 0x1a4a034c0c50cb1 0xf84178406d84de 0xdbc1e34073869a 0x8428e40938726) (w 0xca40c1835c8137 0x3bc00680ec814f 0x59414e860a801b 0x1b0c3368474815f))))))) (q (q (q (q (q (q (w 0x18c01c807a8197 0x1ee05281428073 0xa12052c3070545 0xddc1a140e18462) (w 0x43618385ea81cb 0x22e04580990885 0x6f41a281b5036d 0x1124169824c8133)) (q (w 0xc940e5869a8273 0x50e30684c6827b 0x15220a4c12904c5 0xcfa0adc2ed055a) (w 0x6120c1c3810742 0x6a4143418583ce 0x33c01f81ea832f 0x11dc0ce844308f6))) (q (q (w 0xfe14382830386 0x33e0858247021d 0xa82072c32901c9 0x6a01cc0630072) (w 0xe8415a401b8176 0x2d426e40638522 0x1ca05dc50509de 0x6c40e34073856e)) (q (w 0x3c2b8410b848a 0x8f2007c603012e 0x5d4322810f83aa 0x81c122821e833b) (w 0x68c040853c8347 0x1f429e407f80fe 0xfd4124824b066a 0x1f6103832900fe)))) (q (q (q (w 0x5d40d281510e2d 0x5e203fc07d0652 0x88a03fc07f040e 0x2060a883410376) (w 0x2040d280e30339 0x81c194807d00fe 0x1fe0a9871680fb 0xca40bb864106b1)) (q (w 0x1fc03e800b040e 0xdd4291407d8652 0xde42e5407f80fa 0x8f203fc07f00fa) (w 0xd4c103861b00be 0x43a03fc07f00fa 0x81c0d280a702ea 0x81c09c85ef00fe))) (q (q (w 0x1fe07183290162 0xba040c1510e09 0x204017c2070b16 0x2a053c3290522) (w 0x1fc10380a70cb2 0x314017800a814f 0xa44040807f014e 0xd7c000402f8652)) (q (w 0xbe017851d00fa 0x149203fc0010a39 0xbe03e8377005e 0x1ad203ec291067d) (w 0x20614880e50d9a 0x5dc1bb80590c81 0x19741434059806e 0xacc15786b4814f))))) (q (q (q (q (w 0xac01486068163 0xe7c15580948053 0x25606e82b08057 0x8940a985db043d) (w 0x1b6215806c821f 0x1b82070c26b01c1 0xb6420b82f50722 0x53431741398512)) (q (w 0x149a0bbc329076a 0xbc2824179802e 0x67e0cf8656833b 0x4542a2808b0e89) (w 0x11e09380468117 0x18aa022c0450311 0x14042a841a3841e 0xa741a841a981f6))) (q (q (w 0x9e01380288357 0x882014c12f0129 0x3c204ac39304a2 0x19a2078c0ed05c6) (w 0x1d420d6c393021a 0xa4c17641b583ba 0x6942e485b8836f 0x6f613584408377)) (q (w 0x14b2008c011008d 0xc403d4047861e 0x1ee30282e68063 0x14120dfc76f0b4d) (w 0x5c29441c1881a 0xccc24541c58042 0xb6c38382f5082e 0x171430783dd0142)))) (q (q (q (w 0x18320e3c1fb061a 0x14da0e5c5550622 0xc4427841c5838a 0xddc0bb41d3861a) (w 0x75614486fa82ef 0x158a0ebc3290e31 0x16431a41df85ae 0x1af4212823680b3)) (q (w 0xddc194835501b6 0x20417e41eb841e 0xbc02c800b03d6 0x604106402f8c8e) (w 0xbe194802f00b3 0x53c0f483ab09b9 0x6ec16a82f901ca 0x5d414a86b5075a))) (q (q (w 0xddc00282a106b2 0x191c01780070652 0x140c0a484d2800f 0xa54072814f000e) (w 0x8da003c02f03ae 0x1c03a806f0222 0x6ec2c581f707e6 0x64150835902ea)) (q (w 0x1ad407283ad029e 0xca4058829501d6 0xbc00281d706ee 0x66115851c800f) (w 0x162003c0070a21 0x1094017c23507e2 0x1661bf83f902e2 0x76402f8171005d)))))) (q (q (q (q (q (w 0xbc3a48458805f 0x1cf401b837f02e2 0xdfc0b8805906b6 0x160c28f402f8a22) (w 0xa5c1818142806f 0xde01b852680b3 0xdc00b803b0a39 0x13fc003802f0a46)) (q (w 0x1b8c2794037805e 0x3340f3821f04a6 0x17fc042820704ea 0xc4420b403b8a4e) (w 0x192428f839309de 0xec10382750a3a 0xba429384ff05d2 0xbc00380370a0a))) (q (q (w 0x1ab4003c5230a22 0x149a003c007085e 0x79c049402f8bc6 0x5c2ff8526806f) (w 0x17e18b81b68077 0x1d7c23c826b0369 0x1a1c291406f824e 0x206093872500eb)) (q (w 0x1c093839b00dd 0x149c34385230102 0x1372037c37f0b1a 0x147a040c37f0c52) (w 0xc3430785e90272 0x1d418684170726 0x7d2049c08106fe 0x204186868702ee)))) (q (q (q (w 0x2040bc80930a0a 0xefc2d684228103 0x55435e861f05aa 0x1aec1bb83290102) (w 0xb5421386c48127 0xeb40a8821100fa 0x1c11380930342 0x2435d83770652)) (q (w 0x2431780e48013 0x204003822701d2 0xbec1bb832909ba 0x1c113832906ee) (w 0xaea003c51f0102 0x260fd81bf01aa 0x1f608e812f014d 0x14a426881290bf9))) (q (q (w 0xfcc005801b0a02 0x3ec35584ab01b2 0xcb4282807d0202 0x1f62c185228037) (w 0x1c26e80810036 0x24e09781a88037 0xc3403e8505074a 0x6e00384dd0036)) (q (w 0x13742af80cd000d 0x20427f801b0a46 0x2d40e984168037 0x13fc2c18505017a) (w 0x20400d85230726 0x1e343800709ba 0x149a00dc6ed0a4e 0x6c17c807d81a6))))) (q (q (q (q (w 0x22a003c4dd000e 0x1d200dc51d024e 0x1c03780070b9a 0x1be0af8184800f) (w 0x167a03ac2690379 0x1004046809d0e12 0x7ec20a859707ba 0x105415b86268103)) (q (w 0x7c28240818102 0x22e0618504803f 0x1412046c0950a09 0x14f42824095816a) (w 0x29e1058504813b 0x9f2058c5ed0a09 0x65c1438413034e 0x2f612c8504816b))) (q (q (w 0x1412061c1450a09 0x88428240cd843a 0x356111850481a7 0x1412055c0ab0a09) (w 0x52c28240c5818a 0x3a6103850481cb 0x1412075c2090a09 0x5442824111829a)) (q (w 0x50e0a98504825f 0x14120a2c5d90a09 0x94c282414b83a2 0x53e2d58504829b) (w 0x14120a8c6650a09 0x194428241538bde 0x5c6329850482ab 0x14120bac6490a09)))) (q (q (q (w 0x2fc2824035806a 0x5de37b8504817f 0x14120c0c1f10a09 0x84c13040b98172) (w 0x41e0838504830b 0x14120cbc57b0a09 0x86428241a18516 0x6d620285048353)) (q (w 0x33a036c06d0a09 0x61c28240cf8426 0x6de2be8504830f 0x14120ddc3a30a09) (w 0x43c28241bd8b6e 0x1a60348504821f 0x14120dfc6910a09 0x24c28241d18e1e))) (q (q (w 0x2ce05982408127 0x20618880810639 0x75e1c984110af1 0x7a60a68637020d) (w 0x1bea0b8c1710685 0x4e6186860f0272 0xe62041c0a70105 0x66c3ab87630276)) (q (w 0x48609081608337 0x58607881150315 0x40a06ac12f01a9 0xc2c37d4103862e) (w 0x52a097c30d082e 0x61420e41eb8b2a 0x2a08cc4090232 0x13627f8053009a)))))))) (q (q (q (q (q (q (q (w 0x13e2029c1a109fd 0x272023c1d3008e 0x13fa04ec03508b2 0x29c06941118222) (w 0x1bec0bc41858156 0x74e1b980008343 0x13fa027c04f09fd 0xc5c08b41938326)) (q (w 0x49c0a884dc822f 0x7de09886b283e3 0x2ca02fc0c100bd 0x5940d540b380a2) (w 0x45e060811682cb 0x13fa0d5c12d03d1 0x7cc27f41e9870e 0x51e0a384fe83e7))) (q (q (w 0x13fa061c0c309fd 0xe0c27f41fd870a 0x8161bc84fe8407 0x13fa103c37d09fd) (w 0x7b427f41ef83de 0x15e02b84fe83db 0x13fa02ac05509fd 0x5ac27f40e581ca)) (q (w 0x5b60b684fe82d7 0x13fa0c6c18d09fd 0x64427f416f82de 0x63e0c784fe8323) (w 0x5ea0cac19509fd 0x5fc0ab417b82fe 0x5fe0bf838a82af 0x85414f83e50059)))) (q (q (q (w 0x110c0cd8682805b 0x10c25b849f0112 0x2a0b0c161022a 0x7bc0d2419b82de) (w 0x4c0a0420983e6 0xc5c14882ec8417 0x67c0bd8234841b 0x84e0fe861e8423)) (q (w 0x3ec07f804f0b39 0x18440be819281f7 0x5f60f9861081ff 0x15a42b3820f0335) (w 0x53e088814e8337 0x7ce2eb82070329 0x1540c681850015 0xf3c214418d809e))) (q (q (w 0x162c01a420f879a 0x85607280c30016 0x64210bc1e90d09 0xd1a0c8c2350216) (w 0x2a10cc2030222 0x184210dc04f00aa 0x1fa0d9c1b30372 0x30c0d441998332)) (q (w 0x50423184b08353 0x5c09c85268283 0x4440ea81708373 0xa2410c41d58406) (w 0x2142f282e10722 0x149c186813903aa 0x41af8169002e 0x1c520b4c51d0332))))) (q (q (q (q (w 0x6a408341418282 0x5660ac818e8333 0x165c13481e30191 0x2b40fd85c70756) (w 0x95a064c127001e 0x1d5a0d4c1cf0d46 0x25c33584030282 0xeac14181c30352)) (q (w 0xc20a0c127016a 0x165c2d3801303f6 0xc6061817c8027 0x42e119810b031d) (w 0x6bc0b482050371 0xae01586ea82fb 0x9c410d820903e5 0x150c39e823501b6))) (q (q (w 0x13741dc82070bae 0x5e40b485e30a22 0x5f41e18179038e 0x40406c821a81b7) (w 0xe44144854082fb 0xca408883410686 0x5b40ca418f840a 0x8d20cac20703de)) (q (w 0x105a0d4c5d704f2 0x40d0851f0662 0x36c186818f061a 0x36e28e817902d2) (w 0x1d5c0e783930415 0x77423384790ec6 0x49c1d5875f016a 0x4e0408012831f)))) (q (q (q (w 0x36a040c4030b89 0x4e432a41a183a6 0x36c000817906be 0x35605e80d4835f) (w 0x1232087c1bd021d 0x5414782f305ca 0x67428c82db0076 0xdc432a830d0a62)) (q (w 0x40bc82cb06d6 0x147406d81af0342 0x1bc0ff83fc8343 0xdcc0f3815f0c86) (w 0x4d4245406f8dd2 0xb6c17a812f0456 0xc3430780a10bce 0x5e406d81a10786))) (q (q (w 0x14440f88286826b 0xf7c3514135826a 0x6be0fd812f0456 0x12bc1868399082d) (w 0x1dc179407580ea 0xa3c24684570146 0x1bec09183dd002a 0x1b0c20a83ab0bfe)) (q (w 0x6bc000837100ea 0x9a41358179061a 0x4d406d81a10786 0xac29340158502) (w 0xae06d81a1093a 0x1d604086a30455 0x1de06d864b0001 0xc3433f81db00e9)))))) (q (q (q (q (q (w 0x4015807680eb 0xdc40d083c300ea 0x147406d80150002 0xae0ed8160802b) (w 0xb203ac0510db9 0x2d4015402d8276 0x3b2015c1270756 0x18942774077810a)) (q (w 0x28e0a484ce8103 0xd0206dc1310db9 0xf9c28f40ed840a 0x1661b280588263) (w 0x149409ac0070a41 0x1c0bf861e8277 0x1ae0f6806a82c3 0x6860f685b30815))) (q (q (w 0x14720d7c1f50a4d 0xca4076402f805e 0x6e610d80f681db 0x2dc06f812b0c2e) (w 0x51c1498022837b 0x100c2cc402380ba 0xc5408c405d8af2 0x1474090851104f2)) (q (w 0x10ac00384dd09de 0x147208cc525002e 0x158437641218dde 0x46629280170232) (w 0x46608c80810a4d 0x194159837b00e1 0x1ba4267812d0342 0x102421585590152)))) (q (q (q (w 0x1c629281190632 0x30402d8023019d 0x16e03885268047 0x1c6095817d01f5) (w 0x56a02dc5f300b5 0xc6426e80b70856 0x16c08c81790ac6 0x148c03e85270a4a)) (q (w 0x1c605b807080b7 0x8a03ec6b70335 0x4b430b807d009a 0xc0c02d840f0232) (w 0x133c0648511063e 0x148c09386e90276 0x77c011c5230be6 0x13403884dc809b))) (q (q (w 0x147a038c1190046 0x137405b8583041a 0x1c4026802300b6 0xba011c5230232) (w 0xbe02d8023081e 0x147428f81fd0271 0x13602d80230a4a 0x8c02683930031)) (q (w 0x574004401980b6 0xc3430780a1011e 0x2c13c81a28013 0x133c06f802903ee) (w 0x21400485110dd2 0x147426e830d0c1e 0x16c08c802f0032 0x60a004c5230046))))) (q (q (q (q (w 0xfe200cc29107de 0x10bc292800903d2 0x60a011c0090a4a 0x1ac428f402f8522) (w 0xd9408a829e809b 0x4d404280190a3e 0x8c0e584ef062e 0x2429280f90a4e)) (q (w 0x18c0984019824e 0x12341638061051a 0x6421f80f10c76 0x10c0e584ef062e) (w 0x4d401180f90a4e 0x14740048525024e 0x642f181788033 0x1372011c4dd0033))) (q (q (w 0x149400481e90c3e 0x482021c51d0032 0x149400480230862 0xe0428f405b8a4e) (w 0x8c09a80590c3e 0x158c004852500b6 0x6628e80430032 0x4bc004804d0a49)) (q (w 0x8d2004c01902f2 0x7ec3aa401982d6 0xa0c2d381a704d2 0x58c0938597050e) (w 0x26c004402383f6 0x10c16b80148087 0xfa021c5270012 0x3c1348089031e)))) (q (q (q (w 0x49c05a85c70b2e 0x81c15283d2801f 0x3b417685d10772 0x4cc1c8852105fe) (w 0x1d5c3b180850606 0x3c33581cf0cda 0xeac05a81c303b2 0xfdc00a81270b8e)) (q (w 0xc82007c0090086 0xeec077403f80e6 0x62c3bb876107c2 0x25c18380a5054e) (w 0x50201fc03f0112 0x49c0c7803f06c6 0x73c33680090046 0x2d401181c30cd6))) (q (q (w 0x3c09385c70756 0xdc4016400f8086 0xac02140238012 0x137400785f3001e) (w 0x14442eb82c9001f 0x3c07380128057 0x2416b80210a4e 0x22015c02b0027)) (q (w 0x13ba015c02b002a 0x3c3128511037a 0x2401085270026 0x4e004802b02d2) (w 0xae16b809b0a4d 0xf42016c3ef0131 0xc5c16383a10522 0x10e0518012807f))))))) (q (q (q (q (q (q (w 0xfe021803f0a45 0x400980230a3d 0x13bc01f80238012 0x18401680ce807f) (w 0x3c05b83170522 0x17f408e80210086 0x13bc0098009007e 0x1894293400f8046)) (q (w 0x3e004800f0042 0x3e007807f0011 0x3c2d480390c95 0x3c24e80130012) (w 0x1492004c0130012 0x5bc2bf400f8056 0x3a4029814f0322 0x4e00481fd0222))) (q (q (w 0x149c18a83a90ab1 0x5541a0400f801e 0xb600480828047 0x13bc1488317030d) (w 0x15cc08881d10c4a 0x36a01cc009001e 0x1544016800b0096 0x4ac2b9818100ea)) (q (w 0x13bc051803f8012 0x1a5a021c00f0c4a 0xc5c0a6871b077e 0x148400481030522) (w 0x148c0a4806f099e 0x13bc09580430866 0xe42b9840f0c4a 0x13742928009001e)))) (q (q (q (w 0x17ec13980028073 0x189436480ef001a 0xb5c00480d1024e 0x6ea01cc039001e) (w 0x9cc21e404387e2 0x454020847501a2 0x344070839b001a 0x2e40f54041824e)) (q (w 0x2428884dd0ae6 0xbfc10640398072 0x2401c808b01ce 0x3a40b980248073) (w 0x20400740258012 0x22c06a40398072 0xa440b8404d8012 0x10c02640538012))) (q (q (w 0x10e00480390702 0x41c34c83e9005d 0x2401c842f0086 0xe410984dc805f) (w 0xda404580528087 0xe40fe81110426 0x1ac401c404d8012 0x34403b805280b3)) (q (w 0x7f4088804d0086 0x10e28880090072 0x13742b980930145 0xb5c2b180430012) (w 0x170a026c03907ee 0x3c01784ef0622 0x10c026868d009a 0x4e0098038801f))))) (q (q (q (q (w 0x15a407180350015 0xbe00480e904f2 0x7c414282670139 0x1a429181e70012) (w 0x3c009805901d2 0x15407f400f8012 0x5429240138016 0x10e007851c8073)) (q (w 0x136292800f0029 0x18440d881b30045 0x132011c0090222 0x10a029c5230d62) (w 0x2142ff405982f2 0x69407580d300b7 0x18440118193039a 0x1c0c28013009e))) (q (q (w 0x2402681fd0222 0x14c02c85fd09ba 0xa5405940238086 0x412029c0090286) (w 0x194029800b0aa2 0x43c05e814d0236 0x13bc00480950052 0x8c0948123099e)) (q (w 0x3c0fe85f68047 0x8e01184dc8053 0x13401180e70051 0x144400780230036) (w 0x6e00480cc801f 0x22a011c00901a5 0x2405540298012 0x14e00480c4809b)))) (q (q (q (w 0x3a2030c009014d 0x2407540638012 0x1a6004814480cb 0x532038c0090295) (w 0x2405840738012 0x1de004815080eb 0x70203ec00902a5 0x24001407f8012)) (q (w 0x20e004867c8007 0xd2044c00902e9 0x2400f40358012 0x22e00480be803f) (w 0x602047c00902ed 0x2409240938012 0x2660048196812f 0x6d2036c00900d9))) (q (q (w 0x240db409d8012 0x28e00480ba8143 0x672053c0090afd 0x2404640a98012) (w 0x2ae00481be811b 0x15ca04ac0090129 0x240d540b18012 0x2d600480e48167)) (q (w 0x30a05bc00903e1 0x240c640b98012 0x2f6004814e8177 0xc205fc0090331) (w 0x2410a40318012 0x19603281a48013 0x14aa060c0610015 0x16c05e40c3802a)))))) (q (q (q (q (q (w 0x1660218059001e 0x5ea01dc0850075 0x22c108405b833e 0xbc13c800500ea) (w 0x2a40318043002e 0x147c002c059001e 0x28400f800a801f 0x14c05a8022802f)) (q (w 0x8e40b780a6803f 0x194044402f80e2 0xc610381950062 0x1372021c07d02ad) (w 0x14e293852300ce 0x8a02cc1c50a69 0x5a021c0050086 0x1c01a823500b6))) (q (q (w 0x5e4061401780c6 0x15e2015c5250056 0x12d418f830703c2 0xd8c192839b027a) (w 0x154c07b40358252 0xd4267805700d6 0xac26e812b017e 0xd8c00080c30052)) (q (w 0x14440158081001e 0x113405280ca8003 0x3401a8049089e 0x49c25a813d01de) (w 0xd8c05780d1064a 0x3c01580010a22 0x25401681b88003 0x4292402b8256)))) (q (q (q (w 0xc441cb805c8003 0x2c03f8614805b 0x18c0174035814e 0x4031801f0d72) (w 0x18c13b80188003 0x600080148033 0x162c05c810b00d1 0x5bc11c82350066)) (q (w 0x18c00f8089006a 0x4292402f8032 0x83c0ac822e8003 0x4c05581f90712) (w 0x31c02a80b5003e 0x154406e80d904f6 0x1405880bf0056 0x1ec07a802a8027))) (q (q (w 0x2c40188055009e 0x5b4327401f802a 0x2fc015827b077e 0x84009801f0866) (w 0x144426e84ef002a 0x5401085270c4a 0x9c13980028027 0x49c36480ef001a)) (q (w 0x4c00a82d701a2 0x59c2a3822e8007 0x3840068087004e 0xc08f86d901de) (w 0x1444009800101a2 0x35c19040038a4a 0x52006c1270122 0x4e002832b005e))))) (q (q (q (q (w 0x8c0858033014d 0x542c580b90036 0x4c2eb8239046a 0x14ca009c00300c6) (w 0xc03180130352 0xbe407e40018002 0x44c08040038162 0xc00080b105f2)) (q (w 0x802001c51d0002 0x5e40028001042e 0x23429140038006 0x149c002851f0a42) (w 0x2c2c68061009a 0xc02a804f0176 0x13740008217000e 0x27400684ee8007))) (q (q (w 0xc28885230a4e 0x2e28e8001042e 0x3443608265013d 0x14440038521024e) (w 0x410b85230006 0x360bc800b8016 0x4e00082170a45 0x59416e8265027d)) (q (w 0xd8416580d10d82 0x1c0078521064a 0x2c18681270002 0x14440098003001a) (w 0x1a404c80088007 0x26001801900e6 0x1c195802f0a39 0x2e00280010006)))) (q (q (q (w 0x36031803b0119 0x1b40048047035d 0x4c1e1800b05ae 0x600280030002) (w 0x14c29380f900b1 0x2601f84ce8007 0x24005c1490001 0x2629184dd0a3a)) (q (w 0x202009c26b0dc9 0xe28e80030012 0x112004c0410001 0x20a00ac00103ca) (w 0x42407981e500f2 0x9e400b40198002 0x2cc012807a802f 0xa413c831700be))) (q (q (w 0x189408a8019099e 0x242888081016e 0x26c24e82ff0a4e 0x1400180e707ee) (w 0x24c36e40198002 0x34421b401b825a 0x13bc009802c803f 0x1b0400f803d0036)) (q (w 0xa6c26780f90a4e 0x14440af82df002a 0xc093851f06ca 0x148c00c8525026a) (w 0x45a001c0050002 0xa40218071003a 0x5c0008063011e 0x64292800300da)))))))))) (q (q (w 0x10a001c51d0002 0x4028804b0182 0x62401380108027 0x12ec1db81c9015a) (w 0x9fc0d68495089e 0x17443478037021a 0x79c1e1806f0a3e 0x41b980210a4e)) (w 0x460018511000a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,40),(1,917588),(2,229),(3,2040039),(4,450585),(5,17),(6,6752071343060437213269),(7,100),(8,959366784308903960),(9,84122572824713),(13,132501688426632),(28,2031828),(59,1499289),(75,1253430),(81,9999450136),(91,1499169),(176,9187559537976546631721),(188,1015893),(191,1080992019110461481),(235,309519165702374333741468598316),(276,125351909728297),(414,486445391383175204),(761,7583637529),(763,136904768651416),(764,696349),(766,7583637536),(945,8389492795)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2752316,get4 s2752316 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2752316 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (w 0x1426e81610a49 0xc1e180110002 0x1411480008023 0x2dc2fe8002802b) (w 0x4628e80010022 0x400885f30005 0xa008c2d70007 0x4401c40178bf2)) (q (w 0xcf409b81d68033 0x57c1a783b30762 0x400a8393064a 0x561c987630006) (w 0x2c26780130035 0x137400b84ef0146 0x25c17e40098012 0x2400c842f07f6))) (q (q (w 0x1dc28a40098022 0x54291400b800a 0x34288400f801e 0x5e4007800b0a46) (w 0x5fc2fb80030012 0x400c80070012 0x1c29080050022 0x32)) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h30 h32 h36 h44 h58 h59 h64 h79 h92 h100 h111 h122 h123 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u43 := (R (R (R Z4104 u36 36) u100 100) u107 107)
  have u48 := (R (R (R Z4105 u36 36) u100 100) u112 112)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u102 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109) u117 117)
  have u38 := (R u102 Z1905 102)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752316 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z1248 57),(R u57 Z3111 57),(R u1 Z5 1)⟩,⟨(R u65 Z447 65),(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),Z3608,(R u65 Z447 65)⟩,⟨(R Z617 u92 92),(R u37 Z2284 37),Z4026,(R Z617 u92 92)⟩,⟨Z990,Z2684,Z990,Z990⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1338 u92 92) u122 122),(R Z3210 u122 122),(R u65 Z71 65)⟩,⟨Z479,(R (R (R (R Z1813 u97 97) u100 100) u103 103) u107 107),Z3689,Z479⟩,⟨(R u48 Z790 48),(R (R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64) u176 176),(R (R Z4107 u36 36) u100 100),(R u48 Z790 48)⟩,⟨(R u85 Z1062 85),(R u102 Z2791 102),(R u85 Z1062 85),(R u85 Z1062 85)⟩⟩,⟨⟨Z149,(R u21 Z1462 21),Z3323,Z149⟩,⟨Z503,(R u48 Z2020 48),Z3866,Z503⟩,⟨(R Z906 u17 17),(R Z2589 u122 122),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u21 Z1130 21),(R (R Z2855 u103 103) u117 117),(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨(R u102 Z288 102),(R Z1547 u96 96),Z3445,(R u102 Z288 102)⟩,⟨Z546,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3932,Z546⟩,⟨Z946,Z2648,Z946,Z946⟩,⟨(R u32 Z1196 32),(R u57 Z2926 57),(R u32 Z1196 32),(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1268 121),(R u127 (R u121 Z3132 121) 127),(R u65 Z25 65)⟩,⟨Z462,Z1712,Z3635,Z462⟩,⟨Z703,(R u48 Z2333 48),Z4042,Z703⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z2694 u100 100),(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z91 1),Z1358,(R u127 (R Z3259 u123 123) 127),(R u1 Z91 1)⟩,⟨Z486,(R u102 (R u101 Z1934 101) 102),Z3746,Z486⟩,⟨(R u48 (R u32 Z797 32) 48),(R u121 Z2516 121),Z4120,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u21 Z1080 21),(R u102 Z2796 102),(R u21 Z1080 21),(R u21 Z1080 21)⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1482 85),Z3328,(R Z164 u36 36)⟩,⟨Z515,Z2064,Z3895,Z515⟩,⟨Z922,Z2594,Z922,Z922⟩,⟨(R u21 Z1142 21),(R (R Z2884 u64 64) u184 184),(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨Z372,(R u32 Z1554 32),Z3498,Z372⟩,⟨Z566,(R Z2167 u122 122),Z3943,Z566⟩,⟨(R Z962 u17 17),Z2654,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u32 Z1202 32),(R u121 Z2939 121),(R u32 Z1202 32),(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1282 u81 81),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u1 Z39 1)⟩,⟨Z470,(R u102 Z1755 102),Z3645,Z470⟩,⟨(R u79 Z755 79),(R u48 Z2345 48),(R (R Z4053 u36 36) u100 100),(R u79 Z755 79)⟩,⟨(R Z1037 u92 92),Z2753,(R Z1037 u92 92),(R Z1037 u92 92)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z3301,(R u1 Z104 1)⟩,⟨Z495,(R u102 (R u101 Z1939 101) 102),Z3813,Z495⟩,⟨Z814,Z2553,Z4150,Z814⟩,⟨(R u85 Z1104 85),Z2812,(R u85 Z1104 85),(R u85 Z1104 85)⟩⟩,⟨⟨Z178,Z1496,Z3375,Z178⟩,⟨(R u43 Z522 43),(R u57 (R u43 Z2080 43) 57),Z3907,(R u43 Z522 43)⟩,⟨Z927,(R (R Z2618 u59 59) u179 179),Z927,Z927⟩,⟨(R u85 Z1166 85),Z2907,(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨Z403,(R u127 Z1592 127),Z3517,Z403⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59) u171 171),Z3950,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z971,Z2662,Z971,Z971⟩,⟨Z1218,(R u121 Z2943 121),Z1218,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z3205 u122 122),(R u65 Z64 65)⟩,⟨Z474,Z1765,Z3665,Z474⟩,⟨(R u111 (R u79 Z766 79) 111),Z2374,Z4061,(R u111 (R u79 Z766 79) 111)⟩,⟨(R u21 Z1044 21),(R (R Z2776 u38 38) u53 53),(R u21 Z1044 21),(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1391 u92 92) u123 123),Z3319,(R u65 Z130 65)⟩,⟨Z499,(R u37 Z1961 37),Z3823,Z499⟩,⟨Z897,(R (R Z2565 u58 58) u178 178),Z897,Z897⟩,⟨(R u85 Z1109 85),(R u127 Z2837 127),(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨(R (R Z269 u5 5) u38 38),Z1543,Z3424,(R (R Z269 u5 5) u38 38)⟩,⟨(R u79 Z539 79),Z2135,Z3923,(R u79 Z539 79)⟩,⟨Z936,(R Z2644 u123 123),Z936,Z936⟩,⟨Z1182,Z2911,Z1182,Z1182⟩⟩,⟨⟨(R u1 Z417 1),(R u127 (R u79 Z1598 79) 127),Z3525,(R u1 Z417 1)⟩,⟨Z613,Z2265,Z3959,Z613⟩,⟨(R Z983 u81 81),Z2677,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1235,(R (R (R Z3100 u92 92) u122 122) u123 123),Z1235,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u57 Z1251 57),(R u57 Z3112 57),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z455,(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),Z3612,Z455⟩,⟨(R (R Z640 u5 5) u15 15),Z2329,Z4030,(R (R Z640 u5 5) u15 15)⟩,⟨Z1001,Z2686,Z1001,Z1001⟩⟩,⟨⟨Z87,(R Z1339 u122 122),(R u127 Z3239 127),Z87⟩,⟨Z480,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u53 53),Z3690,Z480⟩,⟨(R u48 (R u32 Z793 32) 48),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),(R (R Z4110 u36 36) u100 100),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u85 Z1066 85),Z2792,(R u85 Z1066 85),(R u85 Z1066 85)⟩⟩,⟨⟨Z155,(R (R Z1470 u30 30) u157 157),Z3325,Z155⟩,⟨Z504,(R u48 Z2031 48),Z3868,Z504⟩,⟨(R Z908 u17 17),(R Z2591 u122 122),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u21 Z1131 21),Z2859,(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1548 u96 96),Z3491,(R u79 Z331 79)⟩,⟨(R u79 Z550 79),Z2154,Z3933,(R u79 Z550 79)⟩,⟨Z954,Z2649,Z954,Z954⟩,⟨(R u32 Z1197 32),(R u57 Z2927 57),(R u32 Z1197 32),(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u121 Z1271 121),(R u121 Z3138 121),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z463,Z1732,Z3639,Z463⟩,⟨Z719,Z2335,Z4043,Z719⟩,⟨(R (R Z1015 u28 28) u148 148),(R Z2696 u100 100),(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u127 Z3291 127),(R u1 Z92 1)⟩,⟨Z488,(R u102 (R u101 Z1936 101) 102),Z3756,Z488⟩,⟨(R u79 Z804 79),(R (R (R Z2537 u81 81) u97 97) u117 117),Z4121,(R u79 Z804 79)⟩,⟨(R u21 Z1083 21),Z2797,(R u21 Z1083 21),(R u21 Z1083 21)⟩⟩,⟨⟨Z172,(R u85 Z1488 85),Z3351,Z172⟩,⟨(R u43 Z516 43),(R u57 (R u43 Z2067 43) 57),Z3896,(R u43 Z516 43)⟩,⟨Z923,Z2610,Z923,Z923⟩,⟨(R u21 Z1144 21),(R (R Z2885 u64 64) u184 184),(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨Z400,(R u32 Z1558 32),Z3500,Z400⟩,⟨Z567,(R Z2168 u122 122),Z3944,Z567⟩,⟨Z967,Z2656,Z967,Z967⟩,⟨Z1205,(R u121 Z2940 121),Z1205,Z1205⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1288,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u1 Z43 1)⟩,⟨Z471,(R u102 Z1756 102),Z3651,Z471⟩,⟨(R u111 (R u79 Z757 79) 111),(R Z2354 u38 38),Z4054,(R u111 (R u79 Z757 79) 111)⟩,⟨(R Z1039 u92 92),Z2764,(R Z1039 u92 92),(R Z1039 u92 92)⟩⟩,⟨⟨(R u65 Z116 65),Z1384,(R (R Z3316 u96 96) u112 112),(R u65 Z116 65)⟩,⟨Z496,(R u102 (R u101 Z1941 101) 102),Z3814,Z496⟩,⟨Z883,Z2560,Z4151,Z883⟩,⟨(R u85 Z1106 85),Z2813,(R u85 Z1106 85),(R u85 Z1106 85)⟩⟩,⟨⟨Z179,Z1532,Z3412,Z179⟩,⟨(R u43 Z528 43),(R u121 Z2100 121),Z3914,(R u43 Z528 43)⟩,⟨Z929,Z2630,Z929,Z929⟩,⟨(R u85 Z1168 85),Z2908,(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨Z404,(R u127 (R u79 Z1595 79) 127),Z3519,Z404⟩,⟨Z595,(R (R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59) u171 171),Z3953,Z595⟩,⟨Z979,Z2665,Z979,Z979⟩,⟨Z1221,(R u121 Z2944 121),Z1221,Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z3206 u122 122),(R u65 Z65 65)⟩,⟨Z475,(R u43 Z1782 43),Z3666,Z475⟩,⟨(R u79 Z771 79),(R u102 Z2375 102),Z4063,(R u79 Z771 79)⟩,⟨(R u21 Z1046 21),(R (R Z2777 u38 38) u53 53),(R u21 Z1046 21),(R u21 Z1046 21)⟩⟩,⟨⟨Z139,(R (R Z1392 u92 92) u123 123),Z3320,Z139⟩,⟨Z500,(R u37 Z1970 37),Z3824,Z500⟩,⟨Z898,(R (R Z2567 u58 58) u178 178),Z898,Z898⟩,⟨(R u85 Z1111 85),Z2839,(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨Z284,Z1544,Z3428,Z284⟩,⟨Z541,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3924,Z541⟩,⟨Z943,(R Z2645 u123 123),Z943,Z943⟩,⟨(R u32 Z1187 32),(R u57 Z2923 57),(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨(R u1 Z420 1),(R u127 (R u79 Z1599 79) 127),Z3546,(R u1 Z420 1)⟩,⟨(R Z614 u92 92),(R (R (R Z2270 u100 100) u107 107) u112 112),Z4017,(R Z614 u92 92)⟩,⟨(R Z985 u81 81),Z2678,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u57 Z1239 57),(R (R (R Z3101 u92 92) u122 122) u123 123),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1256 u17 17),(R u57 Z3124 57),(R u65 Z19 65)⟩,⟨Z459,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z3613,Z459⟩,⟨(R u79 Z645 79),(R u48 Z2330 48),(R (R Z4038 u36 36) u100 100),(R u79 Z645 79)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2688,(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z88,(R (R Z1340 u92 92) u122 122),(R u127 Z3246 127),Z88⟩,⟨Z481,(R u102 (R u101 Z1932 101) 102),Z3696,Z481⟩,⟨(R u48 Z795 48),(R u57 Z2490 57),(R (R Z4111 u36 36) u100 100),(R u48 Z795 48)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u102 Z2793 102),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z158,(R u85 Z1475 85),Z3326,Z158⟩,⟨Z505,(R (R Z2034 u36 36) u38 38),Z3871,Z505⟩,⟨Z920,(R Z2592 u122 122),Z920,Z920⟩,⟨(R u21 Z1133 21),Z2869,(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1550 u96 96),Z3495,(R u79 Z334 79)⟩,⟨(R u79 Z555 79),(R Z2164 u122 122),Z3936,(R u79 Z555 79)⟩,⟨Z956,Z2651,Z956,Z956⟩,⟨(R u32 Z1199 32),(R u57 Z2928 57),(R u32 Z1199 32),(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1274 121),(R u127 (R u121 Z3144 121) 127),(R u1 Z37 1)⟩,⟨Z465,(R (R (R Z1734 u33 33) u36 36) u38 38),Z3641,Z465⟩,⟨Z720,(R u48 Z2341 48),Z4046,Z720⟩,⟨Z1031,(R Z2697 u100 100),Z1031,Z1031⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u127 Z3292 127),(R u1 Z102 1)⟩,⟨Z491,(R u102 (R u101 Z1937 101) 102),Z3774,Z491⟩,⟨(R u79 Z805 79),Z2541,Z4122,(R u79 Z805 79)⟩,⟨(R (R Z1102 u30 30) u150 150),(R u102 Z2798 102),(R (R Z1102 u30 30) u150 150),(R (R Z1102 u30 30) u150 150)⟩⟩,⟨⟨Z173,(R u85 Z1490 85),Z3353,Z173⟩,⟨Z520,(R u57 Z2070 57),Z3900,Z520⟩,⟨Z924,(R (R Z2615 u59 59) u179 179),Z924,Z924⟩,⟨(R u85 Z1156 85),Z2892,(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨Z401,(R (R Z1579 u15 15) u63 63),Z3505,Z401⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z2169 u122 122),Z3945,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z969,Z2658,Z969,Z969⟩,⟨Z1214,(R u121 Z2941 121),Z1214,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u1 Z44 1)⟩,⟨Z472,(R u102 Z1757 102),Z3661,Z472⟩,⟨(R u111 (R u79 Z760 79) 111),(R u102 Z2372 102),Z4057,(R u111 (R u79 Z760 79) 111)⟩,⟨(R Z1040 u92 92),Z2766,(R Z1040 u92 92),(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1389 u92 92) u123 123),Z3317,(R u65 Z128 65)⟩,⟨Z497,(R u102 Z1957 102),Z3816,Z497⟩,⟨Z894,(R (R Z2562 u58 58) u178 178),Z4162,Z894⟩,⟨(R u85 Z1107 85),(R (R Z2830 u53 53) u63 63),(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨Z181,Z1533,Z3417,Z181⟩,⟨(R u43 Z532 43),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3918,(R u43 Z532 43)⟩,⟨(R Z930 u81 81),(R Z2641 u123 123),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u85 Z1170 85),Z2909,(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨Z405,(R u79 Z1596 79),Z3521,Z405⟩,⟨Z600,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3954,Z600⟩,⟨Z980,Z2674,Z980,Z980⟩,⟨Z1224,(R (R (R u121 Z2945 121) u122 122) u123 123),Z1224,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z1336 u92 92) u122 122),(R Z3207 u122 122),(R u65 Z67 65)⟩,⟨Z476,(R u43 Z1785 43),Z3668,Z476⟩,⟨Z777,(R (R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64) u176 176),(R (R Z4103 u36 36) u100 100),Z777⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2778 u38 38) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z141,(R Z1393 u123 123),Z3321,Z141⟩,⟨Z501,Z2011,Z3825,Z501⟩,⟨Z899,Z2580,Z899,Z899⟩,⟨(R u85 Z1112 85),(R u127 Z2841 127),(R u85 Z1112 85),(R u85 Z1112 85)⟩⟩,⟨⟨Z285,Z1545,Z3430,Z285⟩,⟨(R u79 Z543 79),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3928 u36 36) u100 100),(R u79 Z543 79)⟩,⟨Z944,(R Z2646 u123 123),Z944,Z944⟩,⟨(R u32 Z1191 32),(R u57 Z2924 57),(R u32 Z1191 32),(R u32 Z1191 32)⟩⟩,⟨⟨(R u65 Z434 65),(R u32 Z1614 32),Z3560,(R u65 Z434 65)⟩,⟨(R Z615 u92 92),(R (R (R Z2271 u100 100) u107 107) u112 112),Z4018,(R Z615 u92 92)⟩,⟨(R Z988 u81 81),Z2680,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u57 Z1242 57),(R (R (R Z3102 u92 92) u122 122) u123 123),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1265 121),(R (R Z3129 u53 53) u63 63),(R u65 Z21 65)⟩,⟨Z460,(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),Z3632,Z460⟩,⟨(R u79 Z647 79),(R u48 Z2332 48),Z4039,(R u79 Z647 79)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2691,(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z90 1),Z1341,(R u127 (R u111 Z3251 111) 127),(R u1 Z90 1)⟩,⟨Z484,(R u102 (R u101 Z1933 101) 102),Z3742,Z484⟩,⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R Z4112 u36 36) u100 100),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u21 Z1077 21),Z2794,(R u21 Z1077 21),(R u21 Z1077 21)⟩⟩,⟨⟨(R Z163 u36 36),(R u85 Z1481 85),Z3327,(R Z163 u36 36)⟩,⟨Z512,(R u102 Z2053 102),Z3872,Z512⟩,⟨Z921,(R Z2593 u122 122),Z921,Z921⟩,⟨(R u21 Z1140 21),(R (R Z2881 u64 64) u184 184),(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩,⟨⟨(R u79 Z343 79),Z1553,Z3496,(R u79 Z343 79)⟩,⟨Z565,(R Z2166 u122 122),Z3938,Z565⟩,⟨(R Z959 u17 17),Z2652,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u32 Z1200 32),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u32 Z1200 32),(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1277 121),Z3158,(R u1 Z38 1)⟩,⟨Z469,(R (R (R Z1735 u33 33) u36 36) u38 38),Z3644,Z469⟩,⟨Z723,(R u48 Z2342 48),Z4048,Z723⟩,⟨(R Z1036 u92 92),(R Z2698 u100 100),(R Z1036 u92 92),(R Z1036 u92 92)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u127 Z3295 127),(R u1 Z103 1)⟩,⟨Z492,(R u102 (R u101 Z1938 101) 102),Z3810,Z492⟩,⟨(R u79 Z808 79),Z2551,Z4144,(R u79 Z808 79)⟩,⟨(R u85 Z1103 85),Z2806,(R u85 Z1103 85),(R u85 Z1103 85)⟩⟩,⟨⟨Z175,(R u85 Z1493 85),Z3359,Z175⟩,⟨(R u43 Z521 43),(R u57 (R u43 Z2076 43) 57),(R (R Z3906 u36 36) u100 100),(R u43 Z521 43)⟩,⟨Z925,(R (R Z2616 u59 59) u179 179),Z925,Z925⟩,⟨(R u85 Z1157 85),Z2903,(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨Z402,(R u79 Z1591 79),Z3506,Z402⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u43 Z2185 43),(R (R Z3949 u36 36) u100 100),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z970,Z2660,Z970,Z970⟩,⟨Z1215,(R u121 Z2942 121),Z1215,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u1 Z45 1)⟩,⟨Z473,Z1758,Z3663,Z473⟩,⟨(R u111 (R u79 Z763 79) 111),(R u102 Z2373 102),Z4058,(R u111 (R u79 Z763 79) 111)⟩,⟨(R Z1041 u92 92),Z2771,(R Z1041 u92 92),(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1390 u92 92) u123 123),Z3318,(R u65 Z129 65)⟩,⟨Z498,(R u37 Z1959 37),Z3817,Z498⟩,⟨Z896,(R (R Z2563 u58 58) u178 178),Z4163,Z896⟩,⟨(R u85 Z1108 85),(R (R Z2832 u53 53) u63 63),(R u85 Z1108 85),(R u85 Z1108 85)⟩⟩,⟨⟨Z184,Z1536,Z3420,Z184⟩,⟨(R Z533 u15 15),Z2117,Z3922,(R Z533 u15 15)⟩,⟨(R Z932 u81 81),(R Z2642 u123 123),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1180,Z2910,Z1180,Z1180⟩⟩,⟨⟨(R u1 Z408 1),(R u127 Z1597 127),Z3524,(R u1 Z408 1)⟩,⟨(R Z612 u92 92),(R (R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59) u171 171),Z3957,(R Z612 u92 92)⟩,⟨Z982,Z2675,Z982,Z982⟩,⟨(R Z1230 u96 96),Z3052,(R Z1230 u96 96),(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z1337 u92 92) u122 122),(R Z3209 u122 122),(R u65 Z69 65)⟩,⟨Z478,(R (R Z1788 u33 33) u36 36),Z3670,Z478⟩,⟨(R u32 Z789 32),(R (R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64) u176 176),(R (R Z4106 u36 36) u100 100),(R u32 Z789 32)⟩,⟨(R u85 Z1060 85),Z2790,(R u85 Z1060 85),(R u85 Z1060 85)⟩⟩,⟨⟨Z146,(R u21 Z1458 21),Z3322,Z146⟩,⟨Z502,(R u48 Z2019 48),Z3854,Z502⟩,⟨Z901,(R Z2588 u122 122),Z901,Z901⟩,⟨Z1129,(R u127 Z2850 127),Z1129,Z1129⟩⟩,⟨⟨Z287,Z1546,Z3441,Z287⟩,⟨(R u79 Z544 79),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3929,(R u79 Z544 79)⟩,⟨Z945,Z2647,Z945,Z945⟩,⟨(R u32 Z1193 32),(R u57 Z2925 57),(R u32 Z1193 32),(R u32 Z1193 32)⟩⟩,⟨⟨(R u65 Z441 65),(R (R u32 (R (R Z1627 u28 28) u30 30) 32) u160 160),Z3606,(R u65 Z441 65)⟩,⟨(R Z616 u92 92),(R (R (R Z2274 u100 100) u107 107) u112 112),(R (R Z4022 u36 36) u100 100),(R Z616 u92 92)⟩,⟨Z989,Z2682,Z989,Z989⟩,⟨(R u57 Z1245 57),(R (R Z3104 u92 92) u122 122),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
