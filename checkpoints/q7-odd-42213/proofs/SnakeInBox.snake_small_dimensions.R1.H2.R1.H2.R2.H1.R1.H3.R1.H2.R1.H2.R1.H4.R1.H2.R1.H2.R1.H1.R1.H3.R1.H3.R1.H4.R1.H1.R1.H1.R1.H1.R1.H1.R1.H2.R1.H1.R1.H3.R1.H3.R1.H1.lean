import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2738070 : Store4 := (node (node (node (node (node (lf 57349) (lf 139101174472877) (lf 2056315) (lf 57349)) (node (lf 1237015) (lf 6241755205) (lf 3383707) (lf 1237015)) (node (lf 1333088032240467976) (lf 14832738461) (lf 3539287) (lf 1333088032240467976)) (node (lf 106114751733905) (lf 139104127590573) (lf 139649252048936) (lf 106114751733905))) (node (node (lf 4764803079) (lf 12953575599) (lf 1711436586065690684) (lf 4764803079)) (node (lf 103914654638235) (lf 14966989007) (lf 3408169) (lf 103914654638235)) (node (lf 4094042157) (lf 59930162274341) (lf 3539301) (lf 4094042157)) (node (lf 1387137825643986964) (lf 132507192058031) (lf 126459138850916) (lf 1387137825643986964))) (node (node (lf 2751602697) (lf 9445602264933327044768) (lf 141304358887647) (lf 2751602697)) (node (lf 1351717) (lf 7583965201) (lf 3506485) (lf 1351717)) (node (lf 7449600047) (lf 131407143297191) (lf 3482023) (lf 7449600047)) (node (lf 12685107379) (lf 1657386792527724592) (lf 12685107379) (lf 12685107379))) (node (node (lf 12013707411) (lf 5436399625) (lf 141304224686273) (lf 12013707411)) (node (lf 125906229436549) (lf 22951903254) (lf 3408201) (lf 125906229436549)) (node (lf 35737416572945) (lf 1941613) (lf 3408255) (lf 35737416572945)) (node (lf 35738221912093) (lf 2023651) (lf 35738221912093) (lf 35738221912093)))) (node (node (node (lf 9798992004) (lf 139100905971869) (lf 8523833435) (lf 9798992004)) (node (lf 18790662164) (lf 15906513101) (lf 3408153) (lf 18790662164)) (node (lf 101716705222823) (lf 17114587343) (lf 3375457) (lf 101716705222823)) (node (lf 8855301943827497320616) (lf 1135037413527748780) (lf 139650057355316) (lf 8855301943827497320616))) (node (node (lf 11208302727) (lf 17114325167) (lf 1153060609606910140) (lf 11208302727)) (node (lf 8117414157133615939724) (lf 13893165199) (lf 3522857) (lf 8117414157133615939724)) (node (lf 12685025453) (lf 130307497435301) (lf 3457383) (lf 12685025453)) (node (lf 846777897163571348) (lf 140203773452495) (lf 139653412798566) (lf 846777897163571348))) (node (node (lf 9887797121270329483268) (lf 6778560517) (lf 9445881521099733975230) (lf 9887797121270329483268)) (node (lf 29139809902597) (lf 745555) (lf 3309887) (lf 29139809902597)) (node (lf 12819226791) (lf 9076843046387410583718) (lf 3252619) (lf 12819226791)) (node (lf 12819325083) (lf 9445818464107210014896) (lf 12819325083) (lf 12819325083))) (node (node (lf 3556941843) (lf 180325276237832) (lf 3187075) (lf 3556941843)) (node (lf 1368103) (lf 14967070875) (lf 3539273) (lf 1368103)) (node (lf 91882494649641645491191824) (lf 68727060930637) (lf 3539327) (lf 91882494649641645491191824)) (node (lf 68723570810925) (lf 2056371) (lf 68723570810925) (lf 68723570810925)))) (node (node (node (lf 4630683653) (lf 9298023808194401632412) (lf 16980598971) (lf 4630683653)) (node (lf 50029725442067) (lf 15906480269) (lf 3522841) (lf 50029725442067)) (node (lf 8560118009301034107016) (lf 2883676) (lf 3490145) (lf 8560118009301034107016)) (node (lf 1378133375302656018) (lf 69826572574799) (lf 1966192) (lf 1378133375302656018))) (node (node (lf 2751537159) (lf 175926223028272) (lf 2089087) (lf 2751537159)) (node (lf 999887088542466190) (lf 663631) (lf 3326251) (lf 999887088542466190)) (node (lf 15906218149) (lf 1062977070777794724) (lf 3342701) (lf 15906218149)) (node (lf 106115288703145) (lf 1144046262788145326) (lf 106115288703145) (lf 106115288703145))) (node (node (lf 918828891648401540) (lf 125358017388676) (lf 17249067261) (lf 918828891648401540)) (node (lf 55528894275589) (lf 14698569875) (lf 3408193) (lf 55528894275589)) (node (lf 8781505959783715618958) (lf 16175145191) (lf 3375485) (lf 8781505959783715618958)) (node (lf 1548349) (lf 1007715) (lf 1548349) (lf 1548349))) (node (node (lf 10182836931262867980292) (lf 1695949) (lf 3260675) (lf 10182836931262867980292)) (node (lf 1324114368627269638) (lf 6241869853) (lf 3293515) (lf 1324114368627269638)) (node (lf 106114751783057) (lf 13429788193594314162220) (lf 105563585773596) (lf 106114751783057)) (node (lf 139101174472891) (lf 1126035161941164210) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 11074183301) (lf 1432179870104240174) (lf 1144052860663316666) (lf 11074183301)) (node (lf 120407060603027) (lf 5302181903) (lf 3227943) (lf 120407060603027)) (node (lf 1532077) (lf 6913040483) (lf 3375461) (lf 1532077)) (node (lf 1482805) (lf 13503521126143398363182) (lf 126456722931776) (lf 1482805))) (node (node (lf 73733) (lf 7121298999747529801888) (lf 210015244730430) (lf 73733)) (node (lf 12953329821) (lf 7583965261) (lf 3375413) (lf 12953329821)) (node (lf 3288719399) (lf 1612349146651181094) (lf 3342703) (lf 3288719399)) (node (lf 105565532881064) (lf 62129856716849) (lf 105565532881064) (lf 105565532881064))) (node (node (lf 7674638247921714299016) (lf 581639) (lf 17249067201) (lf 7674638247921714299016)) (node (lf 99517145063557) (lf 1810581) (lf 3522881) (lf 99517145063557)) (node (lf 62126769446959) (lf 132506789388457) (lf 3506557) (lf 62126769446959)) (node (lf 68723570860085) (lf 811059) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 99516339626117) (lf 1679437) (lf 3416479) (lf 99516339626117)) (node (lf 95668787273862) (lf 12839492372788972978204) (lf 3408215) (lf 95668787273862)) (node (lf 132503030833321) (lf 139104396091597) (lf 105564391079976) (lf 132503030833321)) (node (lf 106115557138605) (lf 2105591) (lf 106115557138605) (lf 106115557138605))))) (node (node (node (node (lf 141838207991812) (lf 139101174472861) (lf 8523849851) (lf 141838207991812)) (node (lf 188435) (lf 7315497029) (lf 3244301) (lf 188435)) (node (lf 1333091880732508168) (lf 16980353181) (lf 3359067) (lf 1333091880732508168)) (node (lf 132504104607913) (lf 130307497500845) (lf 1474612) (lf 132504104607913))) (node (node (lf 2617434119) (lf 140200686117039) (lf 1711436586065559612) (lf 2617434119)) (node (lf 6936696433977169445004) (lf 16040730831) (lf 3424553) (lf 6936696433977169445004)) (node (lf 7315267629) (lf 1603340847750594628) (lf 3359079) (lf 7315267629)) (node (lf 1387141674136010772) (lf 140203907735759) (lf 131956697071716) (lf 1387141674136010772))) (node (node (lf 335881) (lf 9445602263833815416992) (lf 140204578693311) (lf 335881)) (node (lf 29140078370853) (lf 132505178595473) (lf 3522869) (lf 29140078370853)) (node (lf 11879702695) (lf 9076870068535266394310) (lf 3506545) (lf 11879702695)) (node (lf 12685107355) (lf 141303419363565) (lf 12685107355) (lf 12685107355))) (node (node (lf 12013756563) (lf 180325276237892) (lf 17248952513) (lf 12013756563)) (node (lf 810742502202318980) (lf 188021991850006) (lf 3424585) (lf 810742502202318980)) (node (lf 62126769446953) (lf 68727060930661) (lf 3441023) (lf 62126769446953)) (node (lf 68723839311917) (lf 2023603) (lf 68723839311917) (lf 68723839311917)))) (node (node (node (lf 1409359877) (lf 139100905906333) (lf 8523833403) (lf 1409359877)) (node (lf 153933104447496) (lf 15906480325) (lf 3424537) (lf 153933104447496)) (node (lf 8560118009301034123428) (lf 139652943790286) (lf 3408225) (lf 8560118009301034123428)) (node (lf 1466419) (lf 1957999) (lf 1572928) (lf 1466419))) (node (node (lf 13355786375) (lf 1144019871287689390) (lf 1153060609606779068) (lf 13355786375)) (node (lf 8117414157133615890572) (lf 16040845519) (lf 3162411) (lf 8117414157133615890572)) (node (lf 15906250925) (lf 1062977070778040516) (lf 3506535) (lf 15906250925)) (node (lf 828761849185206420) (lf 140203773452463) (lf 139654083887216) (lf 828761849185206420))) (node (node (lf 86321394720901) (lf 1459221259950268420) (lf 9445881521099197104318) (lf 86321394720901)) (node (lf 55528894308389) (lf 679955) (lf 3326271) (lf 55528894308389)) (node (lf 11745419407) (lf 9076870068535266164902) (lf 3449251) (lf 11745419407)) (node (lf 12550824091) (lf 8892402629997261095088) (lf 12550824091) (lf 12550824091))) (node (node (lf 1946329093) (lf 180325276221448) (lf 3195139) (lf 1946329093)) (node (lf 56628003282983) (lf 9224371956933029675162) (lf 3195211) (lf 56628003282983)) (node (lf 106114751783081) (lf 68727060930605) (lf 1179664) (lf 106114751783081)) (node (lf 68723570810909) (lf 1859795) (lf 68723570810909) (lf 68723570810909)))) (node (node (node (lf 11074084997) (lf 1564735) (lf 17114816731) (lf 11074084997)) (node (lf 10537361555) (lf 5436465223) (lf 3490077) (lf 10537361555)) (node (lf 385069) (lf 2883664) (lf 3514795) (lf 385069)) (node (lf 12550840499) (lf 69826572574767) (lf 2064508) (lf 12550840499))) (node (node (lf 73735) (lf 175926223011888) (lf 69827243663423) (lf 73735)) (node (lf 999903581619536014) (lf 7583965263) (lf 3178801) (lf 999903581619536014)) (node (lf 15906349229) (lf 1892455) (lf 3211631) (lf 15906349229)) (node (lf 12953526453) (lf 1974385) (lf 12953526453) (lf 12953526453))) (node (node (lf 918828892453707908) (lf 1630279) (lf 141304359002353) (lf 918828892453707908)) (node (lf 10773348923201055662084) (lf 1728709) (lf 3440961) (lf 10773348923201055662084)) (node (lf 1450033) (lf 132506789404841) (lf 3391869) (lf 1450033)) (node (lf 35738222026805) (lf 1007699) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 99516339626131) (lf 1794253) (lf 3293443) (lf 99516339626131)) (node (lf 96218610196615) (lf 8389369933) (lf 3342667) (lf 96218610196615)) (node (lf 132504104607919) (lf 139104396091621) (lf 126454307012636) (lf 132504104607919)) (node (lf 103916399665309) (lf 2089207) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 13221798021) (lf 1432213954964701230) (lf 2072701) (lf 13221798021)) (node (lf 1286173) (lf 7449731087) (lf 3309863) (lf 1286173)) (node (lf 1532079) (lf 194620404039779) (lf 3391845) (lf 1532079)) (node (lf 33538661720085) (lf 13503584177088541343790) (lf 131954281152576) (lf 33538661720085))) (node (node (lf 2751537157) (lf 9445602264933595545776) (lf 210015244632126) (lf 2751537157)) (node (lf 12953329809) (lf 7583965261) (lf 3391797) (lf 12953329809)) (node (lf 4228259887) (lf 1612345298024710182) (lf 3375473) (lf 4228259887)) (node (lf 4228358203) (lf 1657386792662171728) (lf 4228358203) (lf 4228358203))) (node (node (lf 7674638256168252850316) (lf 6912860231) (lf 141304358904001) (lf 7674638256168252850316)) (node (lf 125906229469349) (lf 1613973) (lf 3547567) (lf 125906229469349)) (node (lf 35737416605737) (lf 15638241449) (lf 3539325) (lf 35737416605737)) (node (lf 35738221977645) (lf 679987) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 10537312389) (lf 5436448837) (lf 3449251) (lf 10537312389)) (node (lf 126455515504774) (lf 16980353243) (lf 3424599) (lf 126455515504774)) (node (lf 106114751766673) (lf 139104396091565) (lf 125355600674856) (lf 106114751766673)) (node (lf 106115557138589) (lf 2105529) (lf 106115557138589) (lf 106115557138589))))) (node (node (node (node (lf 1106053) (lf 103915996946589) (lf 8389615707) (lf 1106053)) (node (lf 188423) (lf 7315496973) (lf 3277077) (lf 188423)) (node (lf 1333091880732491784) (lf 1135028616763637916) (lf 3277149) (lf 1333091880732491784)) (node (lf 132503030800529) (lf 1080994217999302828) (lf 131953475846196) (lf 132503030800529))) (node (node (lf 4764917767) (lf 17114341567) (lf 1711436585126035516) (lf 4764917767)) (node (lf 8117288054694580748428) (lf 14966972615) (lf 3457321) (lf 8117288054694580748428)) (node (lf 7315234829) (lf 1603340847750594596) (lf 3408231) (lf 7315234829)) (node (lf 101716973625493) (lf 140203907735727) (lf 131956831289446) (lf 101716973625493))) (node (node (lf 92918464454791) (lf 1613893) (lf 9445881521099734106334) (lf 92918464454791)) (node (lf 24741763391493) (lf 132505178579089) (lf 3211583) (lf 24741763391493)) (node (lf 12819243183) (lf 9076870068535266394278) (lf 3539313) (lf 12819243183)) (node (lf 16845873339) (lf 132507192074417) (lf 16845873339) (lf 16845873339))) (node (node (lf 1220629) (lf 1477224662940811272) (lf 1157564759124345024) (lf 1220629)) (node (lf 1026915284316102788) (lf 22951804950) (lf 3457353) (lf 1026915284316102788)) (node (lf 62126769446929) (lf 62129722662989) (lf 3473791) (lf 62126769446929)) (node (lf 68723839311901) (lf 2056419) (lf 68723839311901) (lf 68723839311901)))) (node (node (node (lf 4630585349) (lf 7084401006900703232156) (lf 17114833147) (lf 4630585349)) (node (lf 18790662152) (lf 15906611405) (lf 3473689) (lf 18790662152)) (node (lf 8560081976655523119240) (lf 23623073872) (lf 3440993) (lf 8560081976655523119240)) (node (lf 3959857203) (lf 69826572574823) (lf 1867876) (lf 3959857203))) (node (node (lf 13356032135) (lf 1581121) (lf 1139548160517701820) (lf 13356032135)) (node (lf 14966595727) (lf 16040714383) (lf 3244331) (lf 14966595727)) (node (lf 12684992677) (lf 1062977070778040484) (lf 3539303) (lf 12684992677)) (node (lf 846776247694688404) (lf 131407143362735) (lf 139654889193596) (lf 846776247694688404))) (node (node (lf 95118293082253) (lf 15369609413) (lf 9445881518900173848766) (lf 95118293082253)) (node (lf 55528088969221) (lf 1794259) (lf 3350935) (lf 55528088969221)) (node (lf 16040452263) (lf 15638257893) (lf 3187075) (lf 16040452263)) (node (lf 16845856923) (lf 9445818464106941382832) (lf 16845856923) (lf 16845856923))) (node (node (lf 3557007381) (lf 745549) (lf 3227907) (lf 3557007381)) (node (lf 56627600613383) (lf 1810525) (lf 3244363) (lf 56627600613383)) (node (lf 97318524493969) (lf 68726792429645) (lf 139647641436176) (lf 97318524493969)) (node (lf 106115557187765) (lf 1859763) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 13221568645) (lf 69823350956091) (lf 17114816699) (lf 13221568645)) (node (lf 12550643867) (lf 7449747535) (lf 3309861) (lf 12550643867)) (node (lf 163831125229612) (lf 23623073872) (lf 3539297) (lf 163831125229612)) (node (lf 12148170899) (lf 69826438291535) (lf 2080894) (lf 12148170899))) (node (node (lf 2751537159) (lf 106115557171377) (lf 210015244730478) (lf 2751537159)) (node (lf 999903581216882830) (lf 7583965263) (lf 3244337) (lf 999903581216882830)) (node (lf 15906218125) (lf 61029808136231) (lf 3244399) (lf 15906218125)) (node (lf 12416622761) (lf 62129856946257) (lf 12416622761) (lf 12416622761))) (node (node (lf 11745239183) (lf 647239) (lf 141304359002305) (lf 11745239183)) (node (lf 99517413531813) (lf 1728661) (lf 3473729) (lf 99517413531813)) (node (lf 35737416622121) (lf 15638257833) (lf 3416479) (lf 35737416622121)) (node (lf 35738222026781) (lf 1007667) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 10537312403) (lf 1794255) (lf 3326211) (lf 10537312403)) (node (lf 127005338443943) (lf 6241755165) (lf 3359055) (lf 127005338443943)) (node (lf 132503030849681) (lf 132507057823949) (lf 139648446742556) (lf 132503030849681)) (node (lf 139100906021045) (lf 2023655) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 1105927) (lf 12953575611) (lf 68726792364093) (lf 1105927)) (node (lf 10478164998020038557708) (lf 12322920481182758518798) (lf 3326247) (lf 10478164998020038557708)) (node (lf 12483674284) (lf 15504023779) (lf 3457381) (lf 12483674284)) (node (lf 1387141674136125476) (lf 140203907735783) (lf 138551351017536) (lf 1387141674136125476))) (node (node (lf 2751602697) (lf 9445602264933595545760) (lf 141304358985967) (lf 2751602697)) (node (lf 106113677893777) (lf 925777) (lf 3424565) (lf 106113677893777)) (node (lf 7449485359) (lf 128108608413863) (lf 3441009) (lf 7449485359)) (node (lf 4228341811) (lf 13577312605488510795824) (lf 4228341811) (lf 4228341811))) (node (node (lf 7674638256168252850312) (lf 6912794631) (lf 17249050865) (lf 7674638256168252850312)) (node (lf 125905424130181) (lf 120960373522580) (lf 3178821) (lf 125905424130181)) (node (lf 62125695672361) (lf 16175145129) (lf 3359103) (lf 62125695672361)) (node (lf 35738221977629) (lf 1666398938913718322) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 12147990677) (lf 6241787981) (lf 3514795) (lf 12147990677)) (node (lf 1384489) (lf 14832853149) (lf 3473751) (lf 1384489)) (node (lf 132504104607917) (lf 132507057627309) (lf 126455112319016) (lf 132504104607917)) (node (lf 139101174472885) (lf 1908921) (lf 139101174472885) (lf 139101174472885))))) (node (node (node (node (lf 1204359) (lf 139100905971885) (lf 8389615675) (lf 1204359)) (node (lf 1543675913) (lf 14027432133) (lf 3375385) (lf 1543675913)) (node (lf 101716168335525) (lf 17114587355) (lf 3318163) (lf 101716168335525)) (node (lf 132504104607889) (lf 1135039063399170220) (lf 138550545711156) (lf 132504104607889))) (node (node (lf 4765048839) (lf 17114325179) (lf 1153060609606910172) (lf 4765048839)) (node (lf 8117414157133615939732) (lf 16040714439) (lf 3506473) (lf 8117414157133615939732)) (node (lf 11879686309) (lf 1603336999258325028) (lf 3424615) (lf 11879686309)) (node (lf 846777897163571364) (lf 132507191861423) (lf 138553901154406) (lf 846777897163571364))) (node (node (lf 92918464454789) (lf 6778626117) (lf 9445881521099734106302) (lf 92918464454789)) (node (lf 55528357437477) (lf 1728595) (lf 3244351) (lf 55528357437477)) (node (lf 16040468655) (lf 8781695141208057757862) (lf 3391859) (lf 16040468655)) (node (lf 12819325107) (lf 9445818464107210014928) (lf 12819325107) (lf 12819325107))) (node (node (lf 1946329107) (lf 180324605132808) (lf 3162371) (lf 1946329107)) (node (lf 1026919682631049348) (lf 12765696388745191374874) (lf 3490121) (lf 1026919682631049348)) (node (lf 91882494582086001678942224) (lf 62129722662957) (lf 3506559) (lf 91882494582086001678942224)) (node (lf 33538661785629) (lf 2056403) (lf 33538661785629) (lf 33538661785629)))) (node (node (node (lf 2483200005) (lf 9298023808194401697964) (lf 16980599003) (lf 2483200005)) (node (lf 18790645768) (lf 14832738445) (lf 3490073) (lf 18790645768)) (node (lf 8560118009301034123400) (lf 23623073872) (lf 3473761) (lf 8560118009301034123400)) (node (lf 3557187603) (lf 62129856897103) (lf 1884262) (lf 3557187603))) (node (node (lf 1122313) (lf 175926223028284) (lf 1153060608667254972) (lf 1122313)) (node (lf 855771900466610318) (lf 1712209) (lf 3309867) (lf 855771900466610318)) (node (lf 11611185293) (lf 1044961022799544484) (lf 3244397) (lf 11611185293)) (node (lf 846777897163456660) (lf 1080995317645164718) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 112710479126669) (lf 15369543813) (lf 9408965512754617893054) (lf 112710479126669)) (node (lf 55528894341157) (lf 1728659) (lf 3375425) (lf 55528894341157)) (node (lf 16040583343) (lf 128108608659625) (lf 3219847) (lf 16040583343)) (node (lf 9224227824150620029082) (lf 9445818463007429755056) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 3556941829) (lf 181425459019852) (lf 3252619) (lf 3556941829)) (node (lf 1324083581899038726) (lf 8389369947) (lf 3260747) (lf 1324083581899038726)) (node (lf 132503030849705) (lf 68726792429613) (lf 1277980) (lf 132503030849705)) (node (lf 106115557187741) (lf 1728691) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 11074117765) (lf 69823350956079) (lf 16846119099) (lf 11074117765)) (node (lf 14698127515) (lf 7449731143) (lf 3211559) (lf 14698127515)) (node (lf 1433773) (lf 1859683) (lf 3162467) (lf 1433773)) (node (lf 102266662445202) (lf 69826438291503) (lf 125357211287616) (lf 102266662445202))) (node (node (lf 2751537157) (lf 106115557105825) (lf 1720444884832075838) (lf 2751537157)) (node (lf 10805813393) (lf 663629) (lf 3227955) (lf 10805813393)) (node (lf 1433647) (lf 1612349146651181126) (lf 3285391) (lf 1433647)) (node (lf 12953526441) (lf 62129856946225) (lf 12953526441) (lf 12953526441))) (node (node (lf 13892722831) (lf 843847) (lf 17249067249) (lf 13892722831)) (node (lf 125905692598437) (lf 1810629) (lf 3506497) (lf 125905692598437)) (node (lf 62125695688745) (lf 16175145189) (lf 3441021) (lf 62125695688745)) (node (lf 68723839311931) (lf 811091) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 12147925139) (lf 14631420108) (lf 3350935) (lf 12147925139)) (node (lf 127004935774343) (lf 8389369885) (lf 3359063) (lf 127004935774343)) (node (lf 106114751766697) (lf 132507057823917) (lf 1376296) (lf 106114751766697)) (node (lf 139100906021021) (lf 17114783975) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 1543577607) (lf 140200686117051) (lf 1711436586065690716) (lf 1543577607)) (node (lf 88521223397525) (lf 14027448519) (lf 3375401) (lf 88521223397525)) (node (lf 3288703013) (lf 15436906723) (lf 3506533) (lf 3288703013)) (node (lf 1387141674136125460) (lf 132507192058063) (lf 139650862661696) (lf 1387141674136125460))) (node (node (lf 139273) (lf 9445602264933595480224) (lf 141304358953199) (lf 139273)) (node (lf 105563922071696) (lf 663569) (lf 3473717) (lf 105563922071696)) (node (lf 7449468967) (lf 127008828350631) (lf 3457393) (lf 7449468967)) (node (lf 12819341499) (lf 1657386792661942320) (lf 12819341499) (lf 12819341499))) (node (node (lf 7674638256168252833928) (lf 13826056326) (lf 17249050817) (lf 7674638256168252833928)) (node (lf 125906229502117) (lf 22951903302) (lf 3375433) (lf 125906229502117)) (node (lf 62126769446957) (lf 1080992019110461608) (lf 3383707) (lf 62126769446957)) (node (lf 68723839311925) (lf 2056439) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 12147925125) (lf 7315529805) (lf 3547567) (lf 12147925125)) (node (lf 10920688686960707141640) (lf 16980353229) (lf 3490135) (lf 10920688686960707141640)) (node (lf 132503030833297) (lf 139104127590605) (lf 131952670539816) (lf 132503030833297)) (node (lf 106115557073053) (lf 140753999036600) (lf 106115557073053) (lf 106115557073053))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7a2d7c25705bd 0x152c28645b184b6 0x16d618885b38916 0x1e603c80d9035d) (w 0x4722dbc4030871 0x10e210fc21f0446 0x155428d45b987a6 0x120427b82e48a37)) (q (w 0x16f604685bb890e 0x154a2dfc55f09ed 0x170e28585c18aaa 0xbcc18885c5883e) (w 0x16fc24345c786da 0xf6c17045c985c2 0x173620684268b97 0x15442e7c55f0ab9))) (q (q (w 0x774036819e8ba3 0x11442e645d387b6 0x161e2c385890bab 0x4722ebc3df084d) (w 0x10aa10ec21d0442 0x1342110c40d08aa 0x11442ce45d98aaa 0x117c2cf45db88b2)) (q (w 0x13aa2cfc5db0b5a 0x103421545ad8a9e 0x17762af85088bb7 0x178618985df8aba) (w 0x13f225ec54b0979 0x13da27ec5290a82 0x178e16f85dd8bba 0x135c2f2c5130a21)))) (q (q (q (w 0x12ea2f4c3130bcf 0xf4c21a45eb8bb2 0x142a2f7c2df0bdb 0x103421445f18aaa) (w 0x17d62af84ce8be7 0x4722fbc0d50239 0xdcc217417782ee 0x124e23e84928bf3)) (q (w 0x17ee24085090625 0x9bc257850709e1 0x6540d445fd822a 0x1dc00445ff80ee) (w 0xa6414d85ee8c03 0xa6e06a81ae8533 0x12c22f7c1fd0855 0xc9a258c11508ee))) (q (q (w 0x824215460387b2 0x181e10982308c0b 0x1572304c5550975 0x17ac11945f58bea) (w 0xfcc22883fe8c17 0x183e0da83fe8c1b 0x148a308c361085d 0x102421c46138abe)) (q (w 0x12be25781148c2b 0xbaa30bc0f7021d 0x27204cc2d10132 0x4c41e4409d85ee) (w 0x155e25e855685a3 0xbdc0f58423033e 0x155c211461980da 0x186e03f86008aaf))))) (q (q (q (q (w 0x32c0b1860b0345 0x187617b84228c17 0x8ba30fc3890795 0x17642a94621899e) (w 0x128c2a584d28bb3 0xc2a312c2330c47 0x2bc15282e985d2 0x155c0ce430b8166)) (q (w 0x9bc2d685328aaf 0x189e10b85ad8732 0x158c27dc54b09f5 0x152c271462985be) (w 0x9a4316c50d0c57 0x1112318c3130c5f 0x15242364633881a 0xe1a31ac003095a))) (q (q (w 0x18de195832f0262 0x128a31cc2070239 0x7d431c44a38a96 0x11ec28683128c73) (w 0xa04186463b89c6 0x18f62f283128503 0x108a2e2c5c50619 0x190618a863f8b86)) (q (w 0x6aa321c5510841 0x64c08e46458bee 0x7dc105811c8c8f 0x82e065832683ef) (w 0x8aa324c5df0871 0x2c605980b10392 0x13fa115c47708e9 0x17c425d44758a26)))) (q (q (q (w 0x13fe15e831288ef 0x8ba2f8c5c30629 0xc42325c3110bce 0xd8c2c8464d8bc6) (w 0x17ac117464f8b1a 0xc52328c19f0bd7 0xdf413b4653857a 0xdf61e683c9053e)) (q (w 0xf1a31fc63f0621 0x193a095c3cd0256 0x154c2108361065a 0x77c11784d108f2) (w 0x41c2c585830cab 0x52411280f9036a 0x111422684010426 0xecc016825f054a))) (q (q (w 0xcf41a0833f07fe 0x19542c2465787ea 0x41c084837d0b36 0x104c08e83ff036a) (w 0xdf601680f90802 0x111432ac2a504bd 0x524112822706fa 0x3e21bec02d0426)) (q (w 0x113232cc1430212 0xfd4016837d0caa 0x195c19f8341067a 0x195620a811c86fb) (w 0x8cc32bc5d90841 0x10c318465b83be 0x15dc32ec253057a 0xa7c1e685908cbf)))))) (q (q (q (q (q (w 0x197e32f866184be 0x198e01680f90286 0x10d421083b50625 0x11f42ae85530a22) (w 0x134426b848108f2 0x198a1dac403099e 0x139a332c33d0682 0x199e25384e78a26)) (q (w 0x58c15e810304d2 0x10d41db84208cd3 0x120423c855d0aa6 0xc4c11985090a16) (w 0x160c0ef82bd076a 0x19842ca858b0806 0x19940da81b70212 0xed619e8341005a))) (q (q (w 0xed2248c47f0921 0x7fc10e437d86fa 0xed605c82430482 0xffa335c2c10625) (w 0xdf619e83f506fa 0x11b6237846d0005 0xe22237c5b5011d 0xe261e483cd0512)) (q (w 0x14e22dac0430cd1 0xd841e5466d8962 0x11fc254466f855e 0x19c60ca80088953) (w 0x472339c1a900f2 0xaf4134467581ea 0x130a33cc0430cef 0x18d408a447f88fe)))) (q (q (q (w 0x18d631683148987 0x45233dc2bd04c5 0xf4419144ad895a 0x13b6276826e8cfb) (w 0x4720f6c1ed0239 0x19cc33fc20503e6 0x3643384673836a 0x1092338c1af0352)) (q (w 0x71432246818bb2 0xafc2b641c587d2 0x14fe2a0853e8adb 0x191615e86350ced) (w 0x104c183809705d5 0x12ec2aa8488812f 0x1a1628d84e08d07 0xffa343c12d0351))) (q (q (w 0x1392344c45f036e 0x1a2e24684e58a82 0x23a031c063032d 0x16d42bb468d8d16) (w 0x1a3433b45b58b16 0xe04196468d8086 0x1a3e1ea84388703 0x119e23484670005)) (q (w 0x1292234c4d10465 0x1a4624684a58a82 0x122a339c67301f1 0x1a4e269848b8a96) (w 0x103422346958112 0xd0407a86628d2f 0x8543364699867a 0x10d421c81410732))))) (q (q (q (q (w 0x23c34181a08cdb 0x1a7601c808e8d37 0x18ec33b469f80de 0xfc132463b857a) (w 0x2dc16e856b048a 0x2d4181809f813e 0x204109856f0162 0xb942dc85d3058e)) (q (w 0x157425d84e305be 0x120423c847b09ee 0xc4c284850b0a1a 0x16542c58583057a) (w 0x97c15482a50c66 0x6d4084866104a6 0xffc1a0802d0cca 0x42634c833d07ea))) (q (q (w 0x42434486590cbd 0xcf401683f507fe 0xee418941098682 0x11e4268850b0466) (w 0xf4c2e984350976 0x77427b855d05be 0xc2c04f80b484cb 0xb1c2dc80810426)) (q (w 0x157427182df05ca 0x1434240847b09ee 0x164415e83130a12 0xee6181809f84a6) (w 0x164415e85fb04c9 0x162c1dc856f0b06 0x94c12f82a9054a 0x1174228845f005a)))) (q (q (q (w 0x11442ca42658212 0x19c2132c10904ca 0xee607a81b50c72 0x42422e865d0b21) (w 0x94c2da857e88f7 0x186c23d83b901d2 0x42422f845d04ca 0x540044109805a)) (q (w 0x4441f7819505ba 0x19c406a81290356 0xb3c00440158c36 0x186c0d583f101b2) (w 0x19cc18280150c8e 0x71412f827104ea 0xfd407a81b50ce2 0xb430d833f067a))) (q (q (w 0x7160848577002b 0x232127c24f065d 0x28405a42658086 0x8442de80810616) (w 0x19742c8846308ae 0xa942c9837d0086 0x424016825304be 0x52c08d8117038a)) (q (w 0xfec33140a18292 0x187a0a5c341067a 0x113c004846501c2 0x6a40d783e9032a) (w 0xcf41fa814b07fe 0x42400a861b0682 0x2840a18149022e 0x97c152829f04e2))))))) (q (q (q (q (q (q (w 0x2e4182414b805a 0x654004801b05ba 0x8e40d481af07de 0x9c413a814b0366) (w 0x5240a180a104be 0x3e4084802d0c36 0x56084802d002a 0x19ba050c06f011d)) (q (w 0x8cc189842102a6 0x50e26785090aa2 0x97a0a5c0cb0201 0x24c05341c5805a) (w 0x18dc122867a860b 0x137c1d9825304e2 0xcfc19e802d04be 0xaa412f43b98212))) (q (q (w 0x18642b780b90616 0x16dc1ed80810426 0x13dc2ae82df05ca 0xc2e201843104a6) (w 0x71415482a5013d 0x107c0f582ed0ade 0x15441dc864f0842 0xecc232830b0902)) (q (w 0x164c2018431005a 0x18c1f8402d8212 0xa9405a80950832 0x15bc0e282750552) (w 0xf6c04082130c32 0xb7c17285b7058e 0x50c24084f70aba 0x1644231858b03be)))) (q (q (q (w 0x10c42c98403005a 0xd0419e83f504a6 0xb600a8109067e 0x59405980b70ad5) (w 0x135c11782330426 0xb94288808108fa 0x164c0ef82530626 0x16a04fc591057a)) (q (w 0x195405b805b809a 0x54c0b2844f0ad6 0x133c11782330426 0x77c04f84f70902) (w 0x108a04fc5910b26 0x12ec2a9819f07aa 0xc5428580b588f2 0x27c2b7806d05ee))) (q (q (w 0xa9415e85b501ea 0x3a412982a9053e 0x162c0ef85910682 0x116422b81c50b26) (w 0xb408483f50b2a 0xb942ee8312805b 0x50e345808c813f 0x71615e82f70c69)) (q (w 0x193213ac0430295 0xaa617782a58592 0x5600a802d0b05 0x164a016c2bd013d) (w 0x56084801506fa 0xf32084c55f093d 0x17ac0ce430b88ba 0x7340e583f0867b))))) (q (q (q (q (w 0xdac0f48420839b 0x70e0e1820e83d3 0x7b20b0c1610465 0x1a5411941ed83f2) (w 0xcfe1ec8324841f 0xa241e443418342 0x1a44047437d879a 0x40a1dcc0430206)) (q (w 0xf5c19b43cd8086 0x10d223cc2e307b3 0xc741a4447b871a 0x47223ec3f5069a) (w 0x69a0f7c1ef03fe 0x120608c819301ca 0x17f225dc2a70761 0xcea271c395072e))) (q (q (w 0x14ec1df44f787ae 0x14ee0b982408a23 0x8722a9c5130a3d 0x157611e824302fa) (w 0x148a294c5410a51 0x150428e41098212 0x90c0bd821c8a3b 0x2540e74523847a)) (q (w 0x150604a80a6839f 0xd222dac3730851 0xf9422345eb8056 0x18661f681a68bf7) (w 0x6aa30dc24504d5 0x51c223463587da 0x8ae1158002828f 0x842323c04104d5)))) (q (q (q (w 0x17d421d464f8236 0x197e34381aa8cbb 0xcea26cc4db09b1 0x62226dc2570632) (w 0x19542234127824e 0x154e2a9848e8313 0x472293c54b0a4d 0x15ba2a5c20103e2)) (q (w 0x90a330c59303ca 0x11220fcc1f902fa 0x90e32a811d044e 0x112e22583df0899) (w 0x148a031c1cb00c5 0x11cc00141cb8176 0x11ae2358002889b 0x452001c4710005))) (q (q (w 0x12dc0c841158956 0x11c6275826e8323 0x9ba239c4ef04dd 0x13cc13744ab89e2) (w 0xa7627a829c84df 0xc6a173c50305cd 0x151c1ee431b8a2e 0xa762af829c87bb)) (q (w 0xf72173c55f05cd 0x144c24743dd8aaa 0x4562a68114891f 0x11aa18dc54d0635) (w 0x153c238446b8a9e 0x12662a4849888e3 0xa0c8c5490321 0x14dc23940038a6e)))))) (q (q (q (q (q (w 0x1136283844c88e7 0x132a255c5070955 0x133424e44b7899a 0xd060658340893b) (w 0x132e06586030339 0x13360c7818d0985 0x13ae0d1819f0192 0x132e304851b0995)) (q (w 0x832277c33f0339 0x109c1e7841102f2 0x8361ac8373085e 0xe14278c1330855) (w 0xb2c12c846c89e7 0x6aa27ac2e105ca 0x13cc21340d981b2 0x140e12282dc89e7))) (q (q (w 0x12040c98019034d 0x141e15e826a8903 0x130a1c2c1310709 0x1122261c0eb01da) (w 0x4c40724513881a 0xfa40d381a90032 0x6a2072c42f0856 0x472240c1930902)) (q (w 0x9ba0b8c17b02e2 0x10d20bdc2b50576 0x1ac04742b58812 0x73e0c981ce8577) (w 0x15ba28bc5150625 0x1652291c56b017a 0x10442154537844a 0xe00184848a8f)))) (q (q (q (w 0x150a242c2f10621 0xa3421545438c7a 0x1536033844c8a93 0x8fa2a7c5650869) (w 0x4f421b4555844a 0x4f421d455f8276 0x116c2aa46038276 0x5a408a84b28aab)) (q (w 0x12ce091837082d3 0x6460de81910959 0xf720dec14d0c71 0x19f420f463d8632) (w 0x1c213dc36d04f6 0x9419d40038006 0x11b425a40258046 0x12d615884ec80e3))) (q (q (w 0x198e0d683e90855 0x12ce25984b10a61 0x14c610a840b0871 0x9a2332c361084d) (w 0xa5421a466f8086 0x48421046718626 0x854117467386de 0x19ee15882688cef)) (q (w 0x41233ec01b0011 0x19c2343c08f0d22 0x14d41cc468987a2 0x10de20584368d17) (w 0x81e103837b0be5 0x19da348c5390731 0x56c257467783ae 0x114c103469582aa))))) (q (q (q (q (w 0xc4c316826a840f 0x1a6626c86768c5b 0x1a8626785cf0871 0x1a8e11886230205) (w 0x8ba317c62f0629 0x14c42fe46a18d42 0x122c269822e8a63 0x1a4e349808e8d4b)) (q (w 0x8c221dc5cf0875 0x87c0c4465d8cba 0x62622d817d02e6 0xc92353c24904cd) (w 0xe2c21a46a98246 0xd0c0a6811c8d57 0xdec1f284110692 0x10a2356c42f0856))) (q (q (w 0x154c04746af8822 0x1ac61d0834a8aa7 0x18fa133c24504cd 0xf941a246b38806) (w 0xd4422b839d088a 0x11141f283428d6b 0xd4435a839d002a 0x195c11746b588ae)) (q (w 0x10ee21d85088caf 0x17ca35bc5e70621 0xbb418845f388a2 0x1aee17b83108d73) (w 0x5f60be81730239 0x16ce04785b30625 0x107a35ec1fb035d 0x1a0411946bf880a)))) (q (q (q (w 0x17662ec82328d03 0xd241a1814d01f1 0x15262a485f281f3 0x10d22f9c5e50621) (w 0x10d22efc3110bbe 0xbfc2e646c18806 0x8a422346c386f2 0x19fc0d446c5874a)) (q (w 0xa8c1d846c780fa 0x91c1b683228d93 0x1b2e145825086db 0xc4c14a8293066d) (w 0xe6e299839a852b 0xd0c299c0150689 0x1082367c3f30d9b 0xafc18946d183be))) (q (q (w 0x1b5619482dc8da7 0x17aa36bc373084d 0x95c31845eb8052 0xc442ee82e08db3) (w 0x1b6e1e9863e8bbb 0xf0222ac4550d2d 0x87c11e42c18582 0x17c421246dd83f2)) (q (w 0x13de27b85ae8be3 0x1b7e1bb80df0659 0xffa370c3f507fd 0xd5c1ff46e386a2) (w 0xcaa373c4570dcb 0xd84374c34d063a 0x1bb622e86e48dd7 0x1bbe10183030441)))))))) (q (q (q (q (q (q (q (w 0x1b32324c6490621 0x1bc61fa834d063a 0x1bce1fa834d07fd 0x1bd604180850455) (w 0x1bde276826f09ea 0xe4412a82990539 0x1bb214cc5cf0b7e 0x144a14ec3730bae)) (q (w 0x184c23c45d787e6 0x137c13444798b7e 0x1bee18c83248df3 0xda432985c30849) (w 0xc741f8436985e6 0x6a40ca867c884b 0x17ba2e1c2dd035e 0xe9422545ef88be))) (q (q (w 0xfdc1ce84448cfb 0x1bf6101842a888b 0x112e1d183090895 0x6a237fc40d0d89) (w 0x11442eb47018366 0x1c0e07b83488baf 0x1aba382c3730659 0xe741e346af86e6)) (q (w 0x1c1e09a8386878f 0xefa384c133070d 0x77c0ce470b82c6 0xb14027805e8e1b) (w 0x17e0d983fe809f 0x109a162c4530dfd 0x1bfe206837308a6 0xd44387c45d07fd)))) (q (q (q (w 0x126624c80f08e23 0xcba389c12f01c5 0x77c117471585b6 0x19fc11381ce8e2f) (w 0x69a0e7c11d0caa 0x5da0d3c0db0326 0x5bc1e4417782d6 0x1c6621781f70742)) (q (w 0x1c6e07a816f021d 0x4b438ec01b01c5 0xf9438fc32d0656 0x11741b985f9084e) (w 0xcec09f80ee8bf3 0x100c2ef433b866e 0x80c230842e8e43 0x4cc0df811c8e47))) (q (q (w 0x67a392c42b084e 0x7ac30e44cd899a 0x17cc260461d8806 0xbdc0f2863e8be7) (w 0x1a9635280888e4f 0xb8206cc07f01b1 0x37c1c045ed8bda 0xe741fb86968703)) (q (w 0x1cae22b83fe8e53 0xefa396c45900bd 0xbdc18a472f857a 0x1cce15f86308e63) (w 0x14ea358c0f50d61 0x1b740fc81ed043e 0xd14153825e83f3 0x1b761ce86ce8a77))))) (q (q (q (q (w 0x1ba2308c1d10c21 0x9f417c473585ae 0xa4c1e982de85f3 0x115c37147378ce2) (w 0x1b761a886dc8dc7 0x1ca2148c2910e0d 0xfcc396470788a6 0x1b8e1fb86e28e53)) (q (w 0x1b3235ac3f70d69 0xfd421246cd87ea 0xa7622e829c8e5b 0x1ac238dc3530e35) (w 0x10342a446b186a6 0x7e622d81f88a93 0xd2a38cc3530e31 0x1b9a1a3c34707c2))) (q (q (w 0x11442a4434b87e6 0x17e61ab85f88a93 0xa6213dc27d04f5 0xc6410542998566) (w 0x1536035854c8417 0x10bc33183e70da9 0x1f410483030856 0xb7400d86ca8dab)) (q (w 0x1814331842f07ce 0x1816181807d0412 0x1c3a331c0d10341 0x20c17146e786ba) (w 0x59a39cc2570596 0xd8c2f8473b80e2 0x95c19b473d857a 0xb8239fc319066f)))) (q (q (q (w 0x95c17147418106 0x91c1b283228e87 0xeac1a3474587ae 0x10fc21e83f08e8f) (w 0x1d262288632887f 0x1d2e09c813f077d 0xb7223dc5e108f5 0x9f418843eb87d6)) (q (w 0xac42fe474d8626 0x1d461fa858e8e9f 0xbe617c84730a09 0x9641cc846d0a69) (w 0x11ce2d782df052e 0x82c192828306e1 0x1d22141c0cb0632 0x16542c9837187e6))) (q (q (w 0xfcc1fa85a88a0b 0x1d26115826e8a6b 0x68205ec0bd047d 0x4c08547538196) (w 0x4cc0554013821e 0x19d41a3410f826a 0xae015825e826b 0x1d5622c83f3088d)) (q (w 0x98a3abc0430209 0xfdc223475984ae 0x186e021861a8eb7 0x1c76196871d0655) (w 0x11521eec2cb07b9 0xb2416f445587ee 0x1d7e2f384fe8ebb 0x16fc2e785b90b5d)))))) (q (q (q (q (q (w 0x6340c784c28ec3 0x1a8e02186a28987 0x13da3b1c3970959 0x13de2df861304ae) (w 0x2223b2c19b0465 0xcda23cc479090e 0x11ec28483d10c26 0x11ee1c682bd0626)) (q (w 0x1d9e15e8257013d 0x1da619d844d0935 0x1dae2d783d7066d 0x1b042b184fb0a4e) (w 0xc8c34282628a4f 0x1ade35b82328647 0x1db61b383650bf9 0x672349c6930465))) (q (q (w 0x188c082476f8196 0x179432946238466 0x17a62f482328ee3 0x10d23b9c18d0339) (w 0x95c3ae4395872a 0x31c0ad81048eeb 0xadc140826a8eef 0xe401980708503)) (q (w 0x85421b407182ce 0xc4c177817a82cf 0x76421044378622 0x8542574779880e) (w 0xf4419c477b842e 0xc4042808a8673 0xb7c14b86c08117 0xe741fb86328efb)))) (q (q (q (w 0x1e061b784208eff 0x404082813901e1 0x9e01381008f07 0x68a3c2c4070841) (w 0x33c0d1478783ba 0x78c3c040cf83b6 0x1e160eb87848f03 0x41224cc4990959)) (q (w 0x68a3c4c00b001e 0x68a3c5c0c303b6 0x9ba3c6c0c30242 0x6ec21c478f8812) (w 0x80c2c541bb8816 0x7643b9440b8ade 0x9bc24e80f08ee7 0x9a3c8c25504ae))) (q (q (w 0x7c08040218042 0x8601082e30046 0x68a00bc0170e25 0xf02013c0c303ce) (w 0xddc19641e782c6 0x8e2171c35901ae 0x90a0bbc21d02ee 0x8a433e42438d8a)) (q (w 0x96012833a86ef 0x12ba19dc3d50339 0x108a33ec1d303b6 0xdcc198433b8676) (w 0xc2413b433186b2 0x2540bb4713860e 0x1420bbc0a7012b 0x28c11c828f0302))))) (q (q (q (q (w 0x14604a821d02ee 0xd2204ac17d047d 0x1132051c3550a76 0x11442ed4177810a) (w 0x8fe1aa86e08473 0x7ec03c829b00a1 0xa6e1d08344851f 0x14ee14c82550df1)) (q (w 0x176e1aa83ab0d9d 0xe1e196828b070d 0x194a2a2c4d90a89 0x5b408545e38bc6) (w 0x13f439f416d81ea 0xaf41b1832289fb 0xfcc228860e8647 0x6bc0c985f68dc3))) (q (q (w 0x1be633f85f78352 0x117c2f783df07fd 0x24039856e8bdf 0x1e4e272826880e7) (w 0x7bc0ff83a50711 0x47433a829a8f2b 0x1e6612c87488f2f 0x8ca25ec4bd0a79)) (q (w 0x2222f3c3150bce 0x13f42d7479b8d06 0xeec12286ea89fb 0xfc0b286928dd7) (w 0x1e761ad83fe8d27 0x1e7e2c786e30b29 0x28a009c01301cd 0x57c11940a387ea)))) (q (q (q (w 0xb060b282c081cf 0xfdc1d582290d2d 0x1ac40fb86ac8f43 0x21412e84788f47) (w 0x16543bf859088f3 0x7dc215477f8b1e 0x1e9e2a183ba8f4b 0x2c2355c6ab0d99)) (q (w 0x2c61d682ab055a 0xeb62c7834d0b19 0x882323c2bf0c8d 0xf140c447a98406) (w 0x111c15585128313 0x14fc39743c5881a 0x94c074847c888f 0x9e01384ea8e5f))) (q (q (w 0xd02275c1b30b05 0x872308c1a30c22 0x1eae214823b06f6 0xd1222ac3ab08a9) (w 0x87c22a43458756 0x25222ac54b0402 0x1a0c0d14095843a 0x47433a83448d07)) (q (w 0xe8408e434587ee 0xdec1f284110d9a 0x1eb61bd811c8ceb 0x682113c2270239) (w 0x147437d47af8d1e 0x1a3e2fa868e8f63 0xf7c1f0871f0b69 0x1c7e1ab845d06e6))))))) (q (q (q (q (q (q (w 0x10061f284010d55 0x1a5a355c47f0f0d 0xc1c13b43af875e 0xe34378858e8f0f) (w 0xc4046438d8716 0x1ed602185b28f67 0x1ede21587a103ed 0x1ed21d7c3c5075d)) (q (w 0xe4428847b5857a 0x19f21c8c2b30532 0x199c283451182b2 0x1942005c00b0f12) (w 0x6cc2f746518d1e 0x12ce09184b28bdf 0xa3a333c3510ce9 0xea405841b18362))) (q (q (w 0xa3e159853a8163 0x142159c2590f21 0x116c3ca40518172 0xd4e1a987a28a77) (w 0xca42e180050d95 0xfa421683ef05ba 0x1f40d783030352 0x1b5430242098412)) (q (w 0x6c605c81b08653 0x1c421f7c2030a75 0x1c4c121442d87ea 0x10bc20887ac8487) (w 0x23a29dc1f70856 0x1ec425f45c3807e 0x19d630487ae8c0b 0x19d2347c0c90341)))) (q (q (q (w 0x19d626784d10b9e 0x3fa328c651045d 0x7d424040ff8d2a 0xd341d486ce8903) (w 0xe4c32e46cb863a 0x1b5631c85f68d9f 0x151e31c85470239 0xe8438d802b0269)) (q (w 0x74c259402b8236 0x68c1a08281026b 0x182428d84e50a2a 0x1224246849102aa) (w 0x10c065808f0d0e 0x10d433886268683 0x14542b4874d0b72 0x32c34d44b387a6))) (q (q (w 0x184231cc0430c4f 0x184606586090a36 0x8b4216c1b90859 0x17262e480888d37) (w 0x68233ac6750461 0x1c460c780830f36 0x6841ea86710cd9 0x18242e785150f16)) (q (w 0x32c24484870922 0x1a543bd86748e37 0x19d606581d303b6 0x854304869508d1) (w 0x113433a86510346 0x1c6c047808b006e 0x1132045c0cb0e22 0x1a1c33a8031006e))))) (q (q (q (q (w 0x1c4404581630c16 0x1b3c257408b8196 0x20c2e444698ef6 0x76c23445c98596) (w 0x16ec04441d383a6 0x68c06884cc88d3 0x14440e940cf819e 0x10c065868683a7)) (q (w 0xd042d144cd82c6 0x74c3bd822e8a23 0x160c26685908b77 0x133634d85770b1a) (w 0x182e1b987350bf1 0x58c346872f0771 0x99a33ac60b0b22 0x19d4266426784a6))) (q (q (w 0x19d617f8276899b 0x13342bb469b85f6 0xefe2a183be899b 0x145435c45438716) (w 0x23c24484910c22 0x165c021845d0d73 0x10c35c46cf8b36 0x1ed4367845f0b1a)) (q (w 0x1642266c4cd0b06 0x15dc266860b0f6a 0x115622a8220899b 0x13c620684f10b99) (w 0x2aa305c7370625 0x172025c04b00f6 0x1ee02b80b30542 0x33a0a2c1450239)))) (q (q (q (w 0x13642e782330c06 0x145428481dd0b1a 0xb5c188856f0662 0xa8635682ed0606) (w 0x39e2dd81d301cd 0xe426c81d3889a 0xaf418985b30a2a 0xa8417685f28663)) (q (w 0x3442c642a18d5a 0xbb4137820d0456 0xc4424282af0562 0x15bc2c1874d0626) (w 0x47c01c873a841b 0x8cc2e1808f0c06 0x142426c84910b9e 0x164407e820d0a2a))) (q (q (w 0x8362c1858b0662 0x121401c82b10ded 0x1794047874d0626 0x12e426085bf091e) (w 0x7dc2b7820d0346 0xcc42c882a103a2 0x214041858b0b06 0x14141d4827683ef)) (q (w 0x1524215871305f6 0xa862ca840d0836 0x1dfc1ce837d0e25 0x16541aa83330b22) (w 0x56406780d286fb 0x1134119849502be 0x16cc28a803909b2 0x34e0d182bd0626)))))) (q (q (q (q (q (w 0x144c1d4869b0e49 0x10341fa841b0a0a 0x11dc06944958b2a 0x7441be82bd0626) (w 0x196408381f70542 0x3f407a80f7002a 0xd5411f858b0b06 0x56042808307ea)) (q (w 0xaf406984bd0775 0xde434b85910716 0xbfc213872506c2 0x1e840e884950e26) (w 0xfd42ca82a1081a 0x7de333842a81a7 0xabc1768185079e 0x1b4c18983110ad6))) (q (q (w 0x1aac2b742a186aa 0x61408683030182 0x10042b5802f0856 0x12442e785c3011e) (w 0xd5415085150a12 0x4dc067858c821b 0xc0c38c853b06e6 0xcc42c881a3041a)) (q (w 0x1bda106c5830b16 0xe415882610eba 0x1794047874d0626 0x12e426085bf091e) (w 0x164408681d1041a 0x21400a80d30662 0x162c2c180fd0106 0x16443928706802b)))) (q (q (q (w 0xc4c18882bd05da 0x12ca069c595081a 0xb8418982c9057a 0x1e84069410d8a2a) (w 0x16fc28a810d0b2a 0x5404484870922 0xcc200ac58b0666 0x16542e48591010a)) (q (w 0x12442df810c81a7 0x34c044810d890e 0x54228845d0b2a 0x133419985830b16) (w 0x34e15c83ba802b 0x8fa106c7930919 0x54130c1b708be 0x3741274015899a))) (q (q (w 0x78425740dd863a 0xd9406942a183aa 0x13b2069c2b504de 0xb8427a82c90e8a) (w 0xd962df82990663 0x8ca03ac0750609 0x76e0ed81a3023e 0x8fa182c3030f6d)) (q (w 0xc0c3d2423f836e 0x3d429d856e86fb 0x125606584ee884f 0x74a25ec24d04ed) (w 0x1336034806f0062 0x133407381770119 0x1a403784cf090e 0x1bc04281d282ef))))) (q (q (q (q (w 0x91c3cc44ef80d2 0x1a2a135c26b04d2 0xb942f684f5052e 0x16fc28d83308a0b) (w 0x16f2289c4cf09a2 0x1e0a2a4c03304b2 0x85c23945bb8196 0x1bdc16482b50c2a)) (q (w 0xae430d42b58562 0xb1c16484ed05ba 0x1eca15cc2e109ea 0x2142a44473810a) (w 0xb840a085b889eb 0x74a2a4c5050bda 0x16340e9c51304b2 0x162c2c8838d052e))) (q (q (w 0x16fc13082e50bda 0x1d7c27745138b9e 0x144c2c5859109df 0x144e130806900de) (w 0x13fe28484ff0b21 0x15ba289c0150a26 0x1412f45f38606 0xc2c1f5829f04a2)) (q (w 0x5bc14d837906e6 0x14ec38c83530742 0x144c22e84270ade 0x1b41fa80650be6) (w 0x412128c355002a 0x129426b829b8eca 0xd4e046848d091e 0x15e42bf81d30af5)))) (q (q (q (w 0x13340b1835283a7 0x123c24884d70966 0x16fc17082c904ca 0xae4342833084cb) (w 0x15c42cd85970606 0x1b403281d304ca 0x17b414b806900de 0x1bc42df82e50b9e)) (q (w 0x16fc19985ed0716 0xad418941d38b9e 0x99627385e50502 0x15dc0bb84ef03a5) (w 0x94400a858b0b22 0xd920bbc251085a 0x163418182b90d0a 0xb9414b856f0aee))) (q (q (w 0x16fc2f6838b0de2 0x16e40a085050b9e 0x173c19982e10bda 0xeb420041d38b7e) (w 0x102c18185bb0856 0x1454254856f0aee 0x8b419982bd0626 0x11ac24b859108be)) (q (w 0x173c0e98085010e 0x194036806900de 0x7dc39141d389fe 0x74c2b7840b0606) (w 0x1b40bb822d08be 0x15220bbc251002a 0x2320e9c5bf0b9e 0x160a0e9c1d3090e))))))))) (q (q (q (q (q (q (q (q (w 0x85434a417782ee 0xc120fbc233045e 0x26413b4251881a 0x1364254829a8133) (w 0x10c15e81630a2e 0xa6e0bb85948503 0xea415ac30906e1 0xb86036856e8573)) (q (w 0x5414d845104a2 0xc1c1848674802b 0x1c1c22286c50e4a 0x9461fb840d08a6) (w 0xa6e34b838b0f4d 0x106c2c3872506c2 0x1a6c15e8589081a 0xae412887a10b0a))) (q (q (w 0x542c4845107ee 0x121425a401582ee 0x19a20bbc74d0626 0x96401a82e50046) (w 0x2e008800a8047 0x4615e81630bd1 0x184426580650a05 0x9462588690806b)) (q (w 0x10bc208837b0129 0x172c0cf40958856 0x122424386090b7e 0xbc413543058112) (w 0x9a4187824904aa 0xc3e02082bf0c8e 0x1ec05782e90165 0x9243a4407b80aa)))) (q (q (q (w 0xba616683f08167 0x1e1a198c1b70f39 0x103439285d70896 0xd4e1f982c50d86) (w 0xd4c34d83a30569 0x11e43028026856b 0x15bc2c6806d0196 0xebc09b858f0aee)) (q (w 0x17341b086ef08aa 0xe2c1f9822103a2 0x9da013c40d0eaa 0x1840cb435386fe) (w 0x1632030c3f105ba 0x184163858f09fa 0x9c1458261063e 0x8840f8835309e6))) (q (q (w 0xc1c1f983c50b9a 0x8943aa838b0bae 0xfcc1e2869b081a 0xb7a013c583044a) (w 0x16fc3b7806187b6 0x886290851908fe 0x5a2106c20d011d 0x404187818d0272)) (q (w 0x139428a87530f1a 0x12342488609094a 0x10c04786870912 0xecc065806d0e22) (w 0x15dc2b7858d045a 0x2e410180948517 0x80e14580958606 0xf3c1e482a304ed))))) (q (q (q (q (w 0xcac1f285b5046a 0x1bb417d82ff05ae 0x17e41b983570e3e 0x4240a542038406) (w 0x1a0c047410989b6 0x7760ee806d046b 0xcaa145c3030df9 0xa761b9829d05ae)) (q (w 0x1b5a0a1c14304d1 0xe7c16b84bd081e 0x9a61b986f10dd2 0x81c1f9840d0485) (w 0xe1421442078d86 0x1c041f487aa8487 0x1204072817d05b2 0xa72163c1fd0366))) (q (q (w 0xd5c14ec6ed07c2 0xb1e2c581b3058e 0x1c040d783e90485 0x6cc07282ff05b2) (w 0xc241bb40e583fa 0x33412483268487 0xc26112844a85ff 0x151a187c38b0ed5)) (q (w 0x32c0ee431f8f42 0x112c1218226864f 0xadc17a8314844f 0x85c0aa82308487) (w 0x5d60ba811c86a7 0xd424a83e70cc9 0x92428340358a36 0xdc37a403b8076)))) (q (q (q (w 0xaee01b82ba86cb 0x182a1bcc0370141 0x18a21bfc5cf0b7e 0xa4e18986710526) (w 0xe160f0815b0465 0xe6621a81410731 0xc4c18882f102f5 0xeb615b826e82f7)) (q (w 0x136c238813f0735 0x1a4115413f8e7e 0x1f40d8439b80de 0xcde1c583368363) (w 0xa1e14482870655 0x1a9a04bc2cd012d 0xb2c3a042898072 0x95c39c8768859b))) (q (q (w 0x153434e844c875f 0xb7612682dc878b 0x117c2cc847b0b35 0xf8622e841b0b3e) (w 0x15f42bf847b0b01 0xad4013858a87cf 0x80c2c5402787c2 0x164423d85948407)) (q (w 0x9c1f0820307e3 0xeba013c5830b1e 0x1424101c5bf0c26 0x18c418980330072) (w 0xa0434643af84ae 0x8b40dc860c87c3 0xd7e01382b506be 0xa0c28084a90eed)))))) (q (q (q (q (q (w 0x19f4164822105be 0xac415b852f09da 0x3ac318846d089a 0x424034806f01da) (w 0x10c12b858d0682 0x8c409a86fa8443 0x1d842678519045e 0xadc08480eb0196)) (q (w 0x4d602182570c62 0x8861d9841b0441 0x16ec25086090069 0x4dc226849b0cfa) (w 0x74c181853b010a 0x774034806f0ae6 0x16a406583410086 0xecc2bb82210b42))) (q (q (w 0xa0404540358836 0x1684045c5a90b4a 0xd7c01a83e707e2 0x18943bb4035804e) (w 0x8543bd867d0d2a 0x1a40378135089a 0x3ac07685ab0a22 0xf842d180430212)) (q (w 0x95c22e845107ce 0x4d601a80270836 0x15f4228845d0115 0xd401381350b42) (w 0xc412e85bc804f 0xbc43264031810a 0x1ac37a826f0592 0x1ddc24284e2806b)))) (q (q (q (w 0x129428a873f042a 0x123424886130ec2 0xd601a808f090e 0x1652013c0270b05) (w 0xd42b7408b840e 0x18c415b82b10b7a 0xca4045804304ae 0x9c1638577004e)) (q (w 0x18ec2c840278b1a 0x9c2bb80358086 0x4d622e802784ae 0x9c09a845107e1) (w 0x4d61588530804f 0x17f2013c0270b1d 0x43404641d3842a 0x24417882e6811b))) (q (q (w 0x11b4219876d0596 0x8c4011803b03ce 0x16fc315853f095a 0xe4c0f081d509b2) (w 0x1454284850d0a1e 0xaf418983bf0022 0x1d6a008c1630722 0x14c2011c40d0a86)) (q (w 0x173c1a9866d0812 0x91c12a803b89b2 0x18b431885150a12 0xec28440918626) (w 0xa84117403b8a2a 0x55409a410d86a6 0x1ddc1218313090a 0x173c25185e5020a))))) (q (q (q (q (w 0x4d626784d309ae 0x1214255877b0219 0x24415882b70076 0x334132403b870a) (w 0x135c09a85bf0b9e 0xee01d8043099e 0x15ba046c0430119 0x10c041858d0076)) (q (w 0xecc199803b811a 0x9c00a83290aee 0x117400a808b08ba 0xc84082408b804e) (w 0xaf40b1850703ce 0x23629f84e5094a 0x23401184d50c0d 0x16342ca82bd02c6))) (q (q (w 0x1a6a011c0430b22 0x13c418f408d8572 0x540118581011a 0x52011c0270116) (w 0x442b7408b8652 0x15dc008c03b0b1a 0x9c04580230666 0x4600885948047)) (q (w 0x15da01dc3fb0411 0xccc00a803b0022 0x460118451004e 0x8e008845f0b15) (w 0x4400a80e50b15 0x52011c0270046 0x44011845d058e 0x17443684011804e)))) (q (q (q (w 0x9e22e82688047 0x22e17b81eb0c7d 0x1cf2024c2850091 0x15141de408d85ee) (w 0xdec100842e8123 0x52c09c8104819b 0x1c72072c0cb0086 0x25a082c32d025e)) (q (w 0x78c311409785fa 0xd341a1410d82b6 0x93a097c3f5063a 0x9ba070c0e10c6a) (w 0xd34197413585de 0x79e17b864a83bb 0x1d0a103c2570b79 0x121c30485bf0ba6))) (q (q (w 0x88603680890912 0x93e20684530b69 0x198a12ec2ef0d7d 0x344304851b067e) (w 0xd0c0a683b084cb 0x104c17442698692 0x45c11182108503 0x1a42354223837e)) (q (w 0x18242e0833a8507 0xae609d821a850b 0x80e01c80330405 0xc52163c0450c2d) (w 0x1b92173c2b705e6 0xa14285431588c6 0xdd419542858ca6 0x77c19e431f86ae))))))) (q (q (q (q (q (q (w 0x27e158809e8643 0xcee03681eb0345 0x29605281c30155 0x4ba0e1c31d03b9) (w 0x4be18e85350a66 0x9020eec5e50a3d 0x17ec366433d8176 0xaf41dd433f87e6)) (q (w 0x15740b981ee8683 0x5760ae83c086bf 0x11b2031c06305d5 0x17f2019c0390066) (w 0x61c05e42eb8b62 0x61e1cc8438817b 0x8621bac4530d85 0x5040dd85fd03c6))) (q (q (w 0x132420184390d82 0x53c31941bb8956 0x53e20684490e4a 0xa0a10cc03309d9) (w 0x4a40a2428380de 0xa7c30f4129837e 0x5bc358802b04e2 0xd7436683ed0d8e)) (q (w 0x92015c3f5036a 0x16fc17282df07ae 0xa0413b40258c26 0x12f419541458752) (w 0x1062140c383037f 0x11b214fc4bb0236 0xd121bdc2bb08e6 0x4ba1c1c3e5082a)))) (q (q (q (w 0xbbc3a7412f869a 0xe463a683110626 0x5062db81410d81 0x372184c45b0611) (w 0x49402440dd869e 0x496199812e8093 0x25203fc07f01c1 0x95404f409588c2)) (q (w 0x3860348710813f 0x80a097c27d05f1 0x4b405542038086 0x29200bc017014a) (w 0x61a052c291021e 0x193a087c78f0a72 0x118c02f4187822e 0x47e08f832484fb))) (q (q (w 0x121c248851506fd 0x3e612f80f885f3 0xcfa063c0c70d51 0x112212fc457073a) (w 0x11ba183c413060e 0xd9404743258086 0xdbc340433f8112 0x9aa1a7c15b03c6)) (q (w 0x8ac087826d04f6 0x9ae12a867a821f 0x30423e82670385 0x128c081875701d2) (w 0x5d2133c0430c56 0x64431e417582fe 0x20c285829704a2 0xc4432681d7042e))))) (q (q (q (q (w 0xd3c35986490bba 0x14c20bfc4030bbe 0x173c1a987810efa 0x142426c85c10b7e) (w 0x64620185150a16 0x14c42fe86990ad1 0x56c2ec878084a3 0x17d40a0426d83c6)) (q (w 0x17941bf427b86a6 0x43214bc4cf09ae 0x79404640c5818a 0x79417b85e6811b) (w 0x1c2c133853c83cb 0x58c15e86f10716 0x3c07880fe84cf 0x127419f827b0cee))) (q (q (w 0x95431840018002 0x3c6128800f8562 0x8aa07fc2030a11 0x78c271420389ea) (w 0xac4189434f83ae 0xc3413f841e86cb 0xdac0ae427f85e6 0x3ee01480fa82bb)) (q (w 0xc7420b82e30f2d 0x7b60f6858285c7 0x6ba0fec1fd0b05 0xcf20d7c6190e2a) (w 0xd7c1da417182e2 0x4961ce8124861b 0xe22145c3df0515 0x63c1ee433d8716)))) (q (q (q (w 0x5f40f78540831f 0x1cb20b9c0b902e6 0x9a416a86cd053e 0x62c2c5833108b2) (w 0x1940d181a103be 0x9c4139831d07ea 0x36c2c182db0c6e 0x164c18e83550182)) (q (w 0x68616d81c282fb 0x10d42b4847f02fa 0x164c2ca8403071a 0xc5422f84590b22) (w 0xcaa0bec6f307ea 0xc7436683c305b6 0x2dc05442738de6 0x73417b81c10ade))) (q (q (w 0xd14142856b087e 0xb5423286930d9a 0x1ba431b8291051a 0x77c139859105b6) (w 0xd541fa80650b26 0x5f42c586f3063a 0x36c2c180d70182 0x68406d80150342)) (q (w 0x4ec263821a8153 0x1c5c11987850066 0x13442ad86c1011e 0x182423f85cf091e) (w 0x3840d184b90982 0x160c0db858b03be 0x69400c838b01c6 0x1b341b081310182)))))) (q (q (q (q (q (w 0x19416d86e90386 0x70a00cc34d063a 0x4c61a6831d070e 0xab402d417d81c6) (w 0x16e08b86c90762 0x15da0d0c28104ed 0x1620d1c1b504ce 0x69c09380090bd6)) (q (w 0x6bc2ff8053017e 0xa8c15680b1023a 0x9a40a681bd04e2 0xf4c16f82530692) (w 0x173c2f684350102 0x165418985090b7e 0x68c306820900fe 0x1b341c583f5045a))) (q (q (w 0xe040138591057a 0x9e18e834d002a 0x9c2c5845f00bd 0x9e1a683f5002a) (w 0x162c029c2670b21 0x28c0a681ee80b3 0x604163805b00a2 0x1aec2b585230ade)) (q (w 0x1b042b385e50cd6 0x118c2ca80a90b22 0xfd41988459036e 0x1b341c580270b26) (w 0x14606e834d063a 0x10942c1818b0e19 0xb4c06080db05c6 0xcac19681bf08fe)))) (q (q (q (w 0x1b041cf83c30ad2 0x164c1fa859508ca 0xc74366838b004e 0x16e028858b069a) (w 0x262048c0910465 0xb1c00482cf05ba 0x2440a981650ad6 0x17c417682f70ade)) (q (w 0x18c21f409981ba 0xcac0df82d705a6 0x160c0ef809906c2 0x162c1c580270b26) (w 0x110436580a900a2 0xd3418e86cd087a 0x16c3718591057a 0x4cc098406387f6))) (q (q (w 0x18c06d85f7065a 0x2a402d86e30bb6 0x9c1a6831d07f6 0x15ac05b80a480b7) (w 0xbb417b81650ade 0x164415e85f10122 0x164c2c5858303be 0x8c360406386c2)) (q (w 0x18c36e85950806 0x160c2c9858b06c2 0x13ec030819c8047 0x1b042b4856308fe) (w 0x5140e3830680c3 0x9dc0308595068a 0x41c23e8253054e 0xcb412680c101ae))))) (q (q (q (q (w 0x160c0ef80230656 0x16c379860f0032 0x164c1fa80510b16 0xc74366838b004e) (w 0x104c0d04023869a 0x65c17440518caa 0x140be81190342 0xfd402880f9000e)) (q (w 0x10c40928023004e 0xc7436683ab0d96 0x2dc00b4005869a 0x58419682ed0ad6) (w 0x77c1e182730846 0x8c2bb858b08ca 0x15bc2b484d90806 0x1b042b085c10c3a))) (q (q (w 0xd3418e86cd0716 0x164c00285950b06 0x148a003c3fb004e 0xb6c09680ab0da6) (w 0xcac196871d020a 0x108c21082ed06c2 0x10741a040178ade 0x164400b865300a3)) (q (w 0x100c011800708c6 0x159c2f285650a7e 0x1b042b085c10c3a 0xd3418e86cd0716) (w 0x164c00285950b06 0xe2c3904007804e 0x72408e405b8b2a 0x2f405580a7009a)))) (q (q (q (w 0xe84369856b0a46 0x16c17680510b22 0x100c011801703a2 0x159c2f285650a7e) (w 0x15842e0861d0ade 0xc74366838b0d82 0x142ca8583069a 0x164c00386f30032)) (q (w 0x1c37981b9004e 0x177c2ca40058046 0x1b341c580590dba 0x8c2bb834d063a) (w 0x1b043b88566800f 0x1ca423185950b22 0x494029401780be 0x162c00384030b2a))) (q (q (w 0x9c2c983f5002e 0xd3418e86cd0716 0x1e00280230aee 0x10c4394812500b1) (w 0x140118577069a 0xaf43758506802f 0xd3418e86cd0716 0x12ac000826e8033)) (q (w 0xc4c04782b10006 0x740c987010b16 0x1b7c07c867f023a 0x642c8839f0742) (w 0x18ac29f85e5059a 0x136424884a909f6 0x15a42b185650ace 0x10c00b85950d82)))))))) (q (q (q (q (q (q (q (w 0xbbc179856f00fa 0xfd4199800705ee 0x1b341c580270b26 0x8c2bb834d063a) (w 0x7da000c0050332 0xb2001c3530cfa 0x1d1a002c59104a6 0xfb4381400781ea)) (q (w 0x1be4363807900e6 0x1e003809b0cfe 0x1634003808d0add 0x6d42c885930002) (w 0xfd430784590b16 0x6c42b7400786aa 0x100c15e85c505ee 0x14003859508ca))) (q (q (w 0xd8c1aa83f50c1e 0x16442c980010b1a 0x1de40a084ae800b 0x14242e085cf03d2) (w 0x27c18984ab0a16 0x2200bc2bd0806 0x5b200cc04b00ea 0x7fc0f780f50026)) (q (w 0x11940c082c70032 0x5a009c35507f6 0xaf42e282ef05e6 0x1644000858d06c6) (w 0x164c20180050b06 0x77c39e40178b2a 0x7622c823e8033 0x42c680190b16)))) (q (q (q (w 0x56410d40198b06 0x80a011c20f0d4a 0x1e12013c06f00d2 0x22401184890b82) (w 0x27c13784b7004e 0xbcc00e858b03be 0x5c218801905de 0x16341b180050b06)) (q (w 0x162c885930002 0x1bc13284e10a0d 0xae200bc0390492 0x170438b82330f0a) (w 0x10dc28a850b09b2 0x5c23586f5098a 0x77c1b18083010a 0xfaa00bc58b0b06))) (q (q (w 0xc8c38982450602 0x8a41c18317089e 0x1be408b85db0756 0x6d4003825300fa) (w 0xfd4046856f002e 0x1644000858d06aa 0x10c42c580050b26 0x57c2588436800f)) (q (w 0x1c5c32d8677042e 0x15642f2855b09b2 0x162c20185830da2 0x1c2ca84650c1e) (w 0x164c1b1835507ea 0x1e000858d0b22 0xfc14780b30c59 0x6c405c80130ad6))))) (q (q (q (q (w 0xbdc17782f30ade 0x165420185c505da 0x20c04283ff08b2 0x1c0db800506c6) (w 0x16341fa83550b26 0x162c882bd0002 0x3d406c86010da9 0xd0c1a383ed000f)) (q (w 0x15ac1c58153058e 0x4e16083bb0782 0xedc06981670961 0x1a00bc36702b2) (w 0xd0c1a383ed01ee 0x4c00b83bf0716 0x14fc28482990b9e 0x1e15e83130a1e))) (q (q (w 0x191415287450431 0xa64285851b0bc6 0xc4c28485bf059a 0x1bd41724013857a) (w 0x4c12382f104de 0x1c129828904c6 0x14342df82990c56 0x16542b783130a12)) (q (w 0x6d430786e10076 0x16341aa83f5002a 0x162c2c882bd0002 0xdea002c00504c2) (w 0x16fc37b4007859a 0x18c418982550a12 0x972009c043057a 0x91c28580130b82)))) (q (q (q (w 0xd8c31683130492 0xaf402180110b26 0x16342c880050aee 0x78c25840058002) (w 0x171c17780f08027 0x5e20186b304f6 0x6e200cc027067d 0x16543cf825f0a6e)) (q (w 0x3f400283510666 0xbfc087401d8332 0x17040c785cf09ce 0x128424f84a70a36) (w 0x9641a380e90296 0x100c199825304aa 0x31c0b440238086 0x3943ab87730da6))) (q (q (w 0x12a423f851b0a12 0xb7c28084f90b7e 0xecc36683170046 0x1634065800506a2) (w 0x1262011c01d0002 0x52c3b980210ce6 0x170427d80e50eae 0x15842b184a908fe)) (q (w 0x8602180cb0ad2 0x8c0ef810d002d 0x10c01086c10716 0x42c680cb0666) (w 0xa4a00bc01d0806 0x171c17782510322 0x100c0bf827b04da 0x1b1409581ce803b)))))) (q (q (q (q (q (w 0xe22010c631055e 0x19fc0a981ad05a2 0xd1c07481490d46 0x10c03e802104a6) (w 0x79a010c213073a 0x84c010856f0cc2 0x1b7412f844307da 0xecc00e85950d6a)) (q (w 0x162c000841b0b1a 0xd4400b858304fa 0x162a011c3f5000a 0x8c22b8595003a) (w 0xfd400b858304fa 0x163400283510766 0x171c07840178002 0x15ba00ec26d04f6))) (q (q (w 0x110c1f687270042 0x1ad422b86dd04be 0x162c021801d0b2a 0xfd42c1827d0592) (w 0x163420d800506a2 0x7600b83d30002 0x13d4007806f0e91 0xb2402186270b8e)) (q (w 0x5c1e983db0596 0x5e00e80010b1a 0x15dc0028463047d 0x11dc1c8401d802e) (w 0x194410b8215019e 0xa5c38b402183be 0x8ac226826f0ef6 0x171c010806f00d2)))) (q (q (q (w 0x1acc17784f50806 0x19c42d6402183be 0x15642e785e50d82 0x8408987810aa2) (w 0x77c35985c705de 0xaa011c4030043 0x1f437c81170742 0x8c2c187270ade)) (q (w 0xecc199879f0806 0x42c6841b000a 0x742c580170aee 0xc4c15783c68047) (w 0x195c26b83610bca 0x115c12f82130e2e 0xecc19980210b2a 0x42c6800506a2))) (q (q (w 0x8c0da858303be 0x742c580170aee 0x17941b286f68043 0x135c17980d10b7e) (w 0x1c5c3258321099e 0x10142ca825f0426 0xd4401083d50806 0x77c000858d000a)) (q (w 0x15dc01181b50b06 0x5e00e858b002e 0x5200ec7270add 0x1c3c0008011036a) (w 0x164c00283f506a2 0xfc2d94001802e 0x1f40d986bc800b 0x101432040118b06))))) (q (q (q (q (w 0x1f42c1401585de 0x8621d8310802f 0x8e05c84630619 0x160a013c1b50b05) (w 0x6cc0fc402b83f6 0xee17b8640805b 0x63a012c2570049 0x4ec175404b880e)) (q (w 0x1c5c11983db031a 0x135c0cf81db05de 0x123c30480b50b7e 0x1360ef8489090e) (w 0x122402682f30169 0x1460ca8582809b 0x18fa029c6db0c99 0x188202cc40505de))) (q (q (w 0x1184066405b8ec2 0x186102858280bf 0x160a031c0d50b05 0x6a42c140738356) (w 0x1e60d6858280eb 0x160a03bc0770b05 0x7cc2c1407d8326 0x2360fa85828113)) (q (w 0x160a048c0db0b05 0x6640dc409981be 0x2960cc80e28147 0x160a053c67f0b05) (w 0x18d42c140a98cbe 0x2c636385828157 0x160a059c7010b05 0x73c2c140b58652)))) (q (q (q (w 0x2fe2f78582817b 0x160a03fc07f0b05 0x9f42c140c18dbe 0x3360d78582818f) (w 0x1a3a016c02d0b05 0x2ac19740cf80de 0x88c11b815081a3 0x4a069c11b0422)) (q (w 0x122c003401383ae 0x1e26784d30b7e 0x1c11783850ef5 0xbd417884ab09da) (w 0x11b42a685c8800f 0x8543bd84ad08e6 0x8bc1c283530576 0x1e003829705f2))) (q (q (w 0x1c9a033c0670b91 0x48c08f40d587a6 0x1a5c09483c881af 0xd4c1c281d281b3) (w 0xf6416f40db845e 0xe3c12d85bf0c26 0x1e604c807881bb 0x37e2af81390671)) (q (w 0xa024c4830091 0x8d2001c379089a 0x123201bc06f006e 0xee40478335088e) (w 0x38e0b180430d1a 0x1d2072c1110aed 0x2442bb40f183fa 0x3d61f480748123))))))) (q (q (q (q (q (q (w 0x87c08e81470475 0x15dc0db86e681ef 0x37e09e80de81f3 0x34a06cc45301b1) (w 0xd742bb40d3822e 0x41e0bc8576820b 0x15da031c0630aed 0x60c2bb410f82d6)) (q (w 0x44e1ad85768223 0x15da08bc3590aed 0x6142bb4119836e 0x47e0b785768237) (w 0x15da023c0470aed 0x3cc2bb4045808a 0x9e013857681e7 0x292085c10b0aed))) (q (q (w 0x3f405140a581fa 0x1360ef804c8147 0xffa07ec091065d 0x48e23181050232) (w 0x472092c3f30e55 0x1bda083c107023e 0x41438740cf819e 0x4960828124824f)) (q (w 0xa408e806301c9 0x6c052406381e6 0x18e031810a8037 0x16bc1ed82c9019d) (w 0x15e02b8276814b 0x52030c06100f1 0x1d2c24c82b303b2 0x5612c8257057a)))) (q (q (q (w 0x45418d804b08cd 0x55c064824b09ba 0x5413a83cd0202 0x95c15e815d0086) (w 0x77c2ab401584b2 0x10c13580a48097 0x1c601f807080f3 0x172064c2fb04ed)) (q (w 0x15e05b804f00ae 0x13c02b82c304ed 0x11fc0ed404f8236 0x2dc027405789b2) (w 0x170c047856b005e 0x15a43448294805f 0x9da027c5150a5a 0xf241f283a7050e))) (q (q (w 0x44c1ff405d879e 0x30e061810c819f 0xe26c84910005 0xf94382801b0655) (w 0x11741ab83730dae 0x1615f80048037 0x17636b837300b9 0x3ce2ca87a90add)) (q (w 0x40610580430aa5 0xe5202ec40f00b9 0x9da086c2b10bc2 0x40a08ac30105fa) (w 0x33a06fc0eb01be 0x392067c11908b2 0x9d207dc10b01f6 0x48424684c3094a))))) (q (q (q (q (w 0x1a1c04786390492 0x10c0658101046a 0x9bc1cd83048203 0x142204fc4f5013e) (w 0x11340bd849b004a 0x20c10680390dea 0xaf40368221010a 0x1e2081c25707c2)) (q (w 0x16fc272851504fe 0x123424886090b82 0x27208ec489090e 0xf437d837b0092) (w 0xdc28e848f0926 0x7ac25f84c1046a 0x32c070806d0676 0x16fc2e985ae806f))) (q (q (w 0xf624484870c12 0x142402b877b0ec1 0xf1401981770a2a 0x214036803d011e) (w 0x282019c2210106 0x1bd41cd8039009a 0x13d4179826f013e 0x77c20186b3021a)) (q (w 0x9bc1cd83248073 0x140201ec2b7025e 0x20c01e87750006 0x95c27a85bd0c62) (w 0x152a001c043001e 0xf611e8241021e 0x1554184811502e5 0x10415f86d88093)))) (q (q (q (w 0xbdc06a864c8083 0x24e049800880af 0x164204ec0010b1d 0x35604e80a188f6) (w 0x163a087c0330b1d 0x1652090c00108f6 0x80410e412981aa 0xf608c803d0396)) (q (w 0x194c32283d101fd 0xbdc12b82bd0076 0xc3c3aa403b83d6 0x142411285bf0c26) (w 0xaf4206809d0626 0x163c081858a8257 0x4a42c880010256 0xec2c941038ade))) (q (q (w 0x40c00085910b1e 0x18bc07f87308077 0xec2b7410385ee 0xc0c23d80f28077) (w 0x27401d85930136 0x113204dc5910b16 0x16fc07382cd0d3e 0x145428484d90922)) (q (w 0x39e15e84f50626 0x136411782130535 0x7441b083130a2a 0x16a422882390baa) (w 0x415e80e70a6a 0x11ec00085a70606 0xd84114829a81cf 0x103422885d506fa)))))) (q (q (q (q (q (w 0xc0c15e859507e6 0x164c04d803b01ce 0xb2c006846a8077 0x18ac2d784970eb2) (w 0x142428685bf004a 0x95c3188313003e 0xec2c8400d857a 0x2740068766803f)) (q (w 0xda201dc591001b 0x14fc3c180150336 0x142c28784970952 0xc4c31682830a2a) (w 0xaf43da84f50c62 0x29200ac01f0086 0x374287865305e6 0x137c272847f0b7e))) (q (q (w 0x5412b867909d2 0x18ba00ac03b003e 0xeb200fc2f3056e 0x10c36c82a90032) (w 0xee26f866e8033 0xf200ac0150b21 0x142b5403d8176 0xf62c9858b007a)) (q (w 0x3e204dc1190045 0x164c2c5856f0516 0xf600a803d00da 0xf422e84630b39) (w 0xfc399403d802a 0x4640928594807f 0xb141be406d802a 0x1b6036858a814b)))) (q (q (q (w 0x100c045809b0add 0x1b401e858b002a 0xfcc20680a4807b 0x23c0ed807080db) (w 0x133c24384b90462 0x11404940718ec2 0x84c03d80af008e 0x15ac05b805500e2)) (q (w 0x11a400285c90102 0x15bc12b84310766 0xf4000858f0066 0x1600a811f026e) (w 0x133c28c80d70465 0x1b5a022c31909ee 0x1dec022858d00ba 0x125c33e80ef00b6))) (q (q (w 0x1bc0348283089a 0x14ec09b811f000a 0x13d4019856f0606 0x42c78015020a) (w 0xe8c0644005807a 0xdd41f98371029e 0x1652022c7130067 0x542c98005056a)) (q (w 0x163c02c8038800b 0x11e01e81df0002 0x9ba017c04d005d 0xbc1cd8087001e) (w 0xbcc2b7809f012e 0xaa402984f500ae 0x77c023859504ae 0xf400a858f000a))))) (q (w 0xaa401c40058002 0x11742c9802f84ae 0x27401e8015000a 0x5400284570b2a) (w 0x163402f801a800b 0x54192810105da 0x1b800a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,231),(1,38387970029201255569891356),(2,434216),(3,4685891865225726337053),(5,508933148923568133),(6,925736),(7,647176),(8,106113879220276),(9,1842040971433844782),(10,1966133),(11,10537312308),(12,84629419522956116888035369),(13,1139516815509463060),(14,85770296574017),(15,68724644691976),(16,69826371092542),(17,132504104665245),(18,227068881985576),(19,12415565864),(21,106115556941876),(22,1148550409083945012),(23,572025879065534517),(24,6912548871),(25,1153061709319905502),(26,16106700841),(27,4612149944717901373469),(29,226504764604457),(31,573457),(32,6912548881),(34,1153061709319905484),(36,77077913200374230805618836),(37,37783433282878050243330084),(39,237503035269199),(40,12013690932),(43,68724174888989),(48,8449410521610939695156),(49,574460400068223070638363279400),(51,237587),(54,1153061709319905437),(57,828760198978109492),(58,846777896961998900),(59,10000425012),(60,103375260028328463082889257),(62,12550823988),(63,1044961019980455988),(68,103916399468596),(70,139100906020916),(72,125905154768936),(74,139104395731101),(75,17114554525),(76,125905692565556),(78,102),(80,16107167847),(81,105565531840553),(83,103915527053364),(84,828760199582089268),(85,1022418281489924148),(88,828760199649271860),(89,869298094122106932),(90,140754468184116),(94,1148513574035103796),(95,1139538263839088692),(96,8892375604550803234868),(97,4611978781543245357064),(98,4611978777144930140165),(99,1108018015055126580),(102,8560320677882342178868),(103,1148553160279203880),(104,70126147029240944149037108),(105,5172638442649035714316601402818702),(106,1966207),(108,631425893670518148126872502461),(109,6490685537142221997966909744947229),(111,945894399795930544750801002504),(112,3557064723),(113,508963387104108564),(114,8560118009300698333224),(120,9334921797192131969076),(122,1130506872912248884),(123,5192928283521803565767378060378284),(125,70126183868681498664402984),(126,8560320698773867495464),(127,194070715318281),(128,463926290513469460),(129,4612149943070446108701),(130,16175145000),(131,132503634845736),(132,3800484171886341963784),(133,8560118009300832780328),(134,69827176489039),(135,1035897737646088221),(136,132504104607784),(137,15638241320),(138,14832746653),(139,132506789388328),(141,132503030603816),(142,10367633186455311261737),(143,132503030849576),(144,1040497),(145,135256105033768),(146,140203907285032),(147,1139545961829695528),(154,1837537373685661772),(159,886403153424184736450712551500),(161,43985162911752),(184,9445602264933461328017),(185,8892321541560777023636),(186,132503634845841),(195,1135012671898640540),(196,9408947495606993559729),(221,115457101809191245090226237),(226,180878052302877),(229,1153027620096901265),(238,2924897),(242,562993938248892445),(246,106115557081140),(259,6912393224),(270,12953575596),(275,1153061708514320556),(277,224851335888900),(289,23622950941),(295,1148557009375502524),(311,224306412503116),(334,1139543212447015096),(336,1819489987679600669),(340,8389353542),(368,10469416981),(371,23623344205),(383,1603336999258103813),(387,1153061708849963198),(388,140203907473601),(389,9335137999664684073136),(399,1085493419445952708),(402,6174351380),(403,3726535066004918345736),(411,196828621234274),(414,633901471333126026384050061423),(421,140203907653816),(423,314474553005990651594350796861),(434,2883663),(438,1603350193599430733),(442,140204713058509),(443,1153061708514443439),(445,1788082986445676562),(471,56631426154536),(482,1824111782659244038),(503,631422266376491898638158921885),(550,222652312633348),(566,218254266122244),(570,3514711),(573,8523751527),(575,3547445),(578,23623065629),(583,3514649),(584,3547417),(590,3350823),(594,3481897),(597,222657145061452),(598,217707194990636),(599,222105241501740),(606,125908712800453),(609,31131795439656287464644612),(625,38387490413869084560539692),(627,3514697),(629,12953526324),(630,217709342736460),(634,7),(635,27716804646),(638,60480052568146),(653,3416421),(659,69827377872999),(660,3481959),(667,12953575550),(679,233104988913774),(694,139647641436241),(734,4697800712),(739,68727664844877),(743,3383679),(774,140204712984760),(777,3383655),(791,50582904160264),(799,68727664771132),(801,1855551774141546556),(805,50581897461820),(814,572017630178164784),(828,180327490830377),(845,16980353230),(848,572024227247931452),(855,9445872508951535780027),(857,69827377725500),(859,50581897445424),(861,23623344157),(866,9445881521099734130863),(876,6912868360),(890,27447713796),(895,1148557009375502556),(900,1135039063399170237),(927,196819964190821),(936,2023526),(938,1148555359906439358),(945,14610393324560448962604),(957,1819524072808636460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2738070,get4 s2738070 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2738070 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x162c00d809505c1 0x6e00a8593013a 0x95c086811d0031 0x1400d8403013a) (w 0x163c01780028033 0x1400c8001021e 0x661ba85928007 0x1240b983fd07dd)) (q (w 0x1942b780b9022a 0x642c68101006e 0x118c1f9830704ee 0xc2ca83090a6e) (w 0x1e200dc015000a 0x14ac23f84e708ea 0xcdc3aa402f8a5a 0xc7a01cc3e5062e))) (q (q (w 0x15ba01ec277097a 0x6c01b80238046 0xbc01c803d0b1a 0xc1c13b801904f2) (w 0xc2429b846307e6 0x5400280030b2a 0x12a00cc09d0b16 0x130c137840705e6)) (q (w 0x30c00782a9095e 0x8ac226806d0b26 0x1bc2b780eb01da 0x404193810901c2) (w 0x115c1a5858d0196 0x5404e82570b2a 0x8b405180430006 0x5c2001c0050032)))) (q (q (q (w 0x72c0f88201043a 0x12141b284aa800b 0xbcc09a40158486 0x5415080da8033) (w 0x13c06f84850486 0x173c25284d70a2a 0x123424784910c26 0xaf436c4015890e)) (q (w 0x9c14e401b8086 0x1a6a017c0030226 0x1bfc01980d90556 0xfcc1b98357049e) (w 0x2842c7403388a2 0xbe2c98001005e 0xde001808d0d5d 0x15ac1578175079d))) (q (q (w 0x163c02180410db2 0xdcc22e8357006e 0x164c01780d50002 0xce0198594805f) (w 0x9c089860d0b29 0x95c01980350006 0x42c78593005e 0x9bc035822a805f)) (q (w 0x14403b80728067 0xde1f680c0806b 0x2201ac0030069 0x394085807f0052) (w 0x24401a81170222 0x5c03040298006 0xcc19240398006 0xaa400f803100ce))))) (q (q (q (q (w 0x95c02182f7021a 0x173c0dd40318806 0x7c35d85090c7e 0x95c201810d0552) (w 0x1c24196403385ee 0x106c06880ab049a 0xe2023c003005e 0xde0018357006e)) (q (w 0x89c36283e50079 0x115c04b8037017a 0x1f407b40378006 0xac04c80b301ea) (w 0x116427580170022 0x47c03140118006 0xe600180a70112 0x54c08d856d03c9))) (q (q (w 0xe42ba818701f6 0x4017841b024a 0xd4004822d019a 0x9c089807f0122) (w 0xe42b7403d8006 0x95c23d859100ae 0x3f418b81028073 0x5c16d82bd0ade)) (q (w 0xe401e80470b22 0x1fc004858f04ae 0x9c0898035019a 0xc000802f0122) (w 0x1a84062877a8013 0x12ac13786f50026 0xaa400f85bd072e 0x95c0218527021a)))) (q (q (q (w 0x4009c58f0806 0xdc02b856e803f 0x95c00f859507e6 0x42c78009005e) (w 0x50c37a8018803f 0xaf4007862f0016 0x58c021825701c6 0x42c78009005e)) (q (w 0x8a004c01f0b22 0xa41a585950062 0x13ac000858f005e 0x2e00180090b16) (w 0x4433c81c50add 0x11ec2ca83f3019e 0xbc005859104ae 0x242c580010b1e))) (q (q (w 0x2e00180748013 0x5a008c00309d5 0xc03e40178006 0xa600181ec803f) (w 0x2c2017c0030151 0xc05a40318006 0xde00180be806b 0xb201cc003018d)) (q (w 0xc015402d8006 0x9e00180268057 0xb9a001c00301e1 0x153a01ec36d03ba) (w 0x1cfc27e852907a6 0x15ac08d830b0716 0x95c1d7803f055e 0x49c3a8858d0632)))))) (q (q (q (q (q (w 0x2401381050b26 0xcf4293403f8b22 0xc401783f9023e 0x106c01383e30ea2) (w 0xbe0048017020a 0x190a023c0090b19 0x12741e5802506c2 0x149c00c82af0716)) (q (w 0x163c18c810d075e 0x74400cc6b30806 0x5c018800b023e 0xaa41a7400b808e) (w 0x41c12b80190a4e 0x171c005801f0b1e 0x4140138001008e 0x95c02b400b8806))) (q (q (w 0x100c005801c8033 0x2e01f85910b16 0x56c0f080070d6d 0x840ea8762803b) (w 0x55432e401f8c96 0xbc40ea84e3095a 0x7400f82f5000e 0x541e2837b0ef6)) (q (w 0x10c27a8067003a 0x117401a858f0ade 0x2c2c980d50002 0x4c00540078b16) (w 0x1e2c580070002 0x4401b82d90005 0x48c08283e30b26 0x142b540038b22)))) (q (q (q (w 0x42c9858f0082 0xc2c884630022 0x3fc0194003800e 0x163418c856f0d76) (w 0x240918751005e 0xcc01140058b22 0x10c00880010b1e 0x1c0018591000a)) (q (w 0x114c02240038242 0xc2ca400586ea 0x9c0928590800f 0x122005c00d000e) (w 0x3601580170172 0xbfa009c4530069 0x4fc23685250a36 0xaa4041808509da))) (q (q (w 0x95c103800f007a 0x164c2c6858f0632 0x2c00980430002 0xe00380090006) (w 0x164c2b780190b1d 0x1c00180050002 0x13dc15f803a8007 0x3a42c7856b04ae)) (q (w 0xe941bb80ad01a6 0x2ec0c4823b0052 0xe40088225001a 0xfcc22b858b005a) (w 0x1c00580050002 0x163a001c5910006 0x2c00180010036 0x0))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h36 h44 h47 h52 h58 h59 h64 h79 h91 h106 h108 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u124 := (R (R (R Z4062 u27 27) u60 60) u91 91)
  have u107 := (R u124 (R u108 (R u106 Z2252 106) 108) 124)
  have u112 := (R u124 (R u108 (R u106 Z2261 106) 108) 124)
  have u76 := (R u124 (R u108 (R u106 Z2265 106) 108) 124)
  have u12 := (R (R (R Z3924 u27 27) u76 76) u91 91)
  have u43 := (R (R (R Z4055 u27 27) u91 91) u107 107)
  have u48 := (R (R (R Z4056 u27 27) u91 91) u112 112)
  have good : Claims4 f s2738070 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1541,Z3105,(R u1 Z3 1)⟩,⟨Z512,(R u37 Z1910 37),Z3341,Z512⟩,⟨(R (R Z1013 u28 28) u52 52),(R u106 Z2373 106),Z3724,(R (R Z1013 u28 28) u52 52)⟩,⟨Z1225,Z2797,Z4033,Z1225⟩⟩,⟨⟨(R u1 Z92 1),(R u79 Z1587 79),(R (R Z3180 u58 58) u64 64),(R u1 Z92 1)⟩,⟨Z700,(R u101 Z1986 101),Z3509,Z700⟩,⟨(R u21 Z1078 21),Z2560,Z3783,(R u21 Z1078 21)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2839,Z4141,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u36 Z160 36),Z1657,Z3245,(R u36 Z160 36)⟩,⟨Z883,(R u48 Z2031 48),Z3569,Z883⟩,⟨(R u21 Z1144 21),Z2639,Z3830,(R u21 Z1144 21)⟩,⟨(R u85 Z1478 85),(R (R Z2885 u52 52) u64 64),(R u85 Z1478 85),(R u85 Z1478 85)⟩⟩,⟨⟨(R u65 Z440 65),(R u36 Z1825 36),Z3305,(R u65 Z440 65)⟩,⟨Z929,(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59),Z3653,Z929⟩,⟨Z1199,Z2753,Z3882,Z1199⟩,⟨Z1514,(R u121 Z2936 121),Z1514,Z1514⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1545,(R u57 Z3117 57),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R u101 Z1934 101),Z3433,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨Z1020,(R u79 Z2428 79),Z3758,Z1020⟩,⟨Z1230,(R Z2804 u117 117),Z4049,Z1230⟩⟩,⟨⟨(R u65 Z117 65),(R u79 Z1599 79),(R Z3206 u122 122),(R u65 Z117 65)⟩,⟨Z721,(R u101 Z1997 101),Z3515,Z721⟩,⟨(R u85 Z1104 85),Z2586,Z3789,(R u85 Z1104 85)⟩,⟨(R Z1337 u122 122),Z2849,Z4153,(R Z1337 u122 122)⟩⟩,⟨⟨(R Z270 u5 5),(R u36 Z1728 36),Z3260,(R Z270 u5 5)⟩,⟨Z897,(R u57 (R u43 Z2076 43) 57),Z3611,Z897⟩,⟨(R u85 Z1166 85),Z2644,Z3854,(R u85 Z1166 85)⟩,⟨(R u85 Z1487 85),Z2907,(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨(R u12 Z462 12),(R (R (R u36 Z1843 36) u44 44) u52 52),Z3318,(R u12 Z462 12)⟩,⟨Z936,(R u101 Z2317 101),Z3660,Z936⟩,⟨Z1206,Z2767,Z3886,Z1206⟩,⟨Z1518,(R u121 Z2941 121),Z1518,Z1518⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1550,(R u121 Z3138 121),(R u1 Z44 1)⟩,⟨Z625,(R u101 Z1941 101),Z3439,Z625⟩,⟨Z1041,(R (R u48 (R (R (R Z2458 u16 16) u44 44) u47 47) 48) u64 64),Z3762,Z1041⟩,⟨(R (R Z1256 u17 17) u27 27),Z2814,(R (R Z4061 u27 27) u91 91),(R (R Z1256 u17 17) u27 27)⟩⟩,⟨⟨(R u12 Z149 12),(R (R (R Z1631 u16 16) u28 28) u64 64),Z3211,(R u12 Z149 12)⟩,⟨(R u79 Z772 79),(R u48 (R u36 Z2016 36) 48),Z3525,(R u79 Z772 79)⟩,⟨(R u85 Z1109 85),(R Z2593 u122 122),Z3817,(R u85 Z1109 85)⟩,⟨Z1431,(R Z2856 u117 117),Z1431,Z1431⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1761 u97 97) u100 100),(R u124 Z3291 124),(R Z296 u69 69)⟩,⟨Z903,(R u121 Z2109 121),Z3615,Z903⟩,⟨Z1180,(R u124 Z2678 124),Z3873,Z1180⟩,⟨Z1500,(R u57 Z2923 57),Z1500,Z1500⟩⟩,⟨⟨(R Z484 u42 42),(R u101 Z1889 101),Z3323,(R Z484 u42 42)⟩,⟨(R (R Z962 u17 17) u27 27),(R u48 Z2333 48),Z3668,(R (R Z962 u17 17) u27 27)⟩,⟨Z1216,(R Z2777 u53 53),Z3946,Z1216⟩,⟨Z1530,(R (R u121 Z2945 121) u122 122),Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z1574 u15 15) u27 27),(R Z3155 u117 117),(R u65 Z69 65)⟩,⟨Z651,(R u37 Z1971 37),Z3501,Z651⟩,⟨(R u85 Z1062 85),(R u57 Z2490 57),Z3775,(R u85 Z1062 85)⟩,⟨Z1288,(R Z2829 u53 53),Z4072,Z1288⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1653,(R (R (R Z3234 u47 47) u59 59) u64 64),(R u36 (R u12 Z156 12) 36)⟩,⟨(R u79 Z806 79),(R u36 Z2023 36),Z3563,(R u79 Z806 79)⟩,⟨(R u21 Z1130 21),(R (R Z2616 u52 52) u59 59),Z3825,(R u21 Z1130 21)⟩,⟨(R (R Z1441 u76 76) u91 91),Z2869,(R (R Z1441 u76 76) u91 91),(R (R Z1441 u76 76) u91 91)⟩⟩,⟨⟨Z402,(R u43 (R u36 Z1774 36) 43),(R u124 Z3297 124),Z402⟩,⟨Z923,(R u108 (R u106 Z2156 106) 108),Z3619,Z923⟩,⟨Z1191,Z2686,Z3878,Z1191⟩,⟨Z1507,(R u57 Z2927 57),Z1507,Z1507⟩⟩,⟨⟨Z502,Z1905,Z3331,Z502⟩,⟨(R (R Z983 u81 81) u91 91),(R Z2354 u42 42),Z3718,(R (R Z983 u81 81) u91 91)⟩,⟨Z1221,Z2793,Z4019,Z1221⟩,⟨Z1537,(R u124 (R u108 Z3084 108) 124),Z1537,Z1537⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1542,(R u57 Z3106 57),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u43 (R u12 Z516 12) 43),(R u37 Z1911 37),Z3375,(R u43 (R u12 Z516 12) 43)⟩,⟨(R (R Z1014 u28 28) u52 52),(R u106 Z2374 106),Z3733,(R (R Z1014 u28 28) u52 52)⟩,⟨Z1226,Z2798,(R (R Z4034 u27 27) u91 91),Z1226⟩⟩,⟨⟨(R u1 Z102 1),Z1588,(R (R Z3181 u58 58) u64 64),(R u1 Z102 1)⟩,⟨Z718,(R u101 Z1987 101),Z3510,Z718⟩,⟨(R u21 Z1080 21),(R (R Z2562 u52 52) u58 58),Z3784,(R u21 Z1080 21)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2840,Z4144,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1658,Z3253,(R u36 (R u12 Z161 12) 36)⟩,⟨Z894,Z2047,Z3570,Z894⟩,⟨(R u85 Z1156 85),Z2641,Z3831,(R u85 Z1156 85)⟩,⟨(R u85 Z1481 85),Z2887,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u124 Z3308 124),(R u65 Z449 65)⟩,⟨(R Z930 u81 81),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3654,(R Z930 u81 81)⟩,⟨Z1200,Z2764,Z3883,Z1200⟩,⟨Z1515,(R u121 Z2938 121),Z1515,Z1515⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1546,(R u57 Z3118 57),(R u1 Z37 1)⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u101 Z1937 101),Z3434,(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨Z1037,(R (R Z2429 u107 107) u112 112),Z3759,Z1037⟩,⟨Z1235,Z2806,(R (R Z4050 u27 27) u91 91),Z1235⟩⟩,⟨⟨(R u65 Z118 65),(R Z1601 u91 91),(R Z3207 u122 122),(R u65 Z118 65)⟩,⟨Z723,(R u101 Z1998 101),Z3517,Z723⟩,⟨(R u85 Z1106 85),(R Z2588 u122 122),Z3791,(R u85 Z1106 85)⟩,⟨(R Z1338 u122 122),Z2850,Z4164,(R Z1338 u122 122)⟩⟩,⟨⟨Z284,(R (R Z1737 u33 33) u42 42),Z3261,Z284⟩,⟨Z898,(R u57 (R u43 Z2080 43) 57),Z3612,Z898⟩,⟨(R u85 Z1167 85),Z2645,Z3861,(R u85 Z1167 85)⟩,⟨(R u85 Z1490 85),Z2908,(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨(R u12 Z470 12),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3319,(R u12 Z470 12)⟩,⟨Z943,Z2325,Z3663,Z943⟩,⟨Z1213,Z2768,(R (R Z3902 u27 27) u91 91),Z1213⟩,⟨Z1519,(R u121 Z2942 121),Z1519,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1553,(R u121 Z3143 121),(R u65 Z64 65)⟩,⟨(R u79 Z645 79),(R u37 Z1959 37),Z3456,(R u79 Z645 79)⟩,⟨(R u21 Z1044 21),(R (R u48 (R (R (R Z2460 u16 16) u44 44) u47 47) 48) u64 64),Z3763,(R u21 Z1044 21)⟩,⟨(R u121 Z1268 121),Z2815,(R (R Z4063 u27 27) u91 91),(R u121 Z1268 121)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R (R Z1632 u16 16) u28 28) u64 64),Z3226,(R u36 (R u12 Z150 12) 36)⟩,⟨(R u79 Z775 79),(R u36 Z2017 36),Z3545,(R u79 Z775 79)⟩,⟨(R u85 Z1111 85),Z2594,Z3820,(R u85 Z1111 85)⟩,⟨(R u124 Z1433 124),Z2859,(R u124 Z1433 124),(R u124 Z1433 124)⟩⟩,⟨⟨(R Z298 u69 69),Z1765,Z3292,(R Z298 u69 69)⟩,⟨(R Z906 u17 17),(R u108 (R u106 Z2145 106) 108),Z3616,(R Z906 u17 17)⟩,⟨Z1182,Z2680,Z3874,Z1182⟩,⟨Z1501,(R u57 Z2924 57),Z1501,Z1501⟩⟩,⟨⟨Z491,(R u101 Z1891 101),Z3325,Z491⟩,⟨Z968,(R u48 Z2343 48),Z3670,Z968⟩,⟨Z1217,Z2790,Z3954,Z1217⟩,⟨Z1532,(R u124 (R u121 Z3026 121) 124),Z1532,Z1532⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z1579 u15 15) u27 27),Z3158,(R u65 Z71 65)⟩,⟨Z671,(R u37 Z1974 37),Z3505,Z671⟩,⟨(R u85 Z1066 85),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3776,(R u85 Z1066 85)⟩,⟨Z1305,(R Z2830 u53 53),Z4075,Z1305⟩⟩,⟨⟨(R u36 Z157 36),Z1654,(R (R (R Z3236 u47 47) u59 59) u64 64),(R u36 Z157 36)⟩,⟨(R u79 Z811 79),(R u48 Z2025 48),Z3564,(R u79 Z811 79)⟩,⟨(R u21 Z1131 21),(R (R Z2618 u52 52) u59 59),Z3826,(R u21 Z1131 21)⟩,⟨(R u21 Z1449 21),(R (R Z2880 u52 52) u64 64),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨Z403,(R u43 Z1782 43),Z3299,Z403⟩,⟨Z924,(R u108 (R u106 Z2158 106) 108),Z3620,Z924⟩,⟨Z1193,(R u124 Z2688 124),Z3879,Z1193⟩,⟨Z1511,(R u57 Z2928 57),Z1511,Z1511⟩⟩,⟨⟨(R u106 Z503 106),(R u37 Z1906 37),Z3333,(R u106 Z503 106)⟩,⟨(R (R Z988 u81 81) u91 91),(R u106 Z2361 106),Z3719,(R (R Z988 u81 81) u91 91)⟩,⟨Z1222,Z2794,Z4026,Z1222⟩,⟨Z1538,(R u124 (R u108 Z3097 108) 124),Z1538,Z1538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1543,(R u57 Z3111 57),(R u65 Z19 65)⟩,⟨(R u43 (R u12 Z521 12) 43),(R u37 Z1915 37),Z3417,(R u43 (R u12 Z521 12) 43)⟩,⟨(R (R Z1015 u28 28) u52 52),(R Z2379 u112 112),Z3746,(R (R Z1015 u28 28) u52 52)⟩,⟨Z1227,(R Z2802 u117 117),Z4046,Z1227⟩⟩,⟨⟨(R u1 Z103 1),(R u79 Z1589 79),(R (R Z3184 u58 58) u64 64),(R u1 Z103 1)⟩,⟨Z719,(R u101 Z1995 101),Z3512,Z719⟩,⟨(R u21 Z1086 21),(R (R Z2563 u52 52) u58 58),Z3786,(R u21 Z1086 21)⟩,⟨Z1328,Z2841,Z4150,Z1328⟩⟩,⟨⟨Z173,Z1712,Z3258,Z173⟩,⟨Z895,Z2053,Z3608,Z895⟩,⟨(R u85 Z1157 85),Z2642,Z3832,(R u85 Z1157 85)⟩,⟨(R u85 Z1482 85),Z2892,(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨Z459,(R (R u36 Z1840 36) u44 44),(R Z3314 u112 112),Z459⟩,⟨(R Z932 u81 81),(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59),Z3656,(R Z932 u81 81)⟩,⟨Z1202,Z2765,Z3884,Z1202⟩,⟨Z1516,(R u121 Z2939 121),Z1516,Z1516⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1547,(R u121 Z3132 121),(R u1 Z39 1)⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u101 Z1939 101),Z3436,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨Z1038,(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3760,Z1038⟩,⟨(R u57 Z1242 57),Z2811,(R (R Z4057 u27 27) u91 91),(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z130 65),Z1606,(R Z3209 u122 122),(R u65 Z130 65)⟩,⟨(R u79 Z759 79),(R u101 Z2000 101),Z3521,(R u79 Z759 79)⟩,⟨(R u85 Z1107 85),(R Z2589 u122 122),Z3792,(R u85 Z1107 85)⟩,⟨(R Z1339 u122 122),Z2851,Z4167,(R Z1339 u122 122)⟩⟩,⟨⟨Z287,(R u106 Z1755 106),Z3262,Z287⟩,⟨Z899,(R u121 (R u106 Z2096 106) 121),Z3613,Z899⟩,⟨(R u85 Z1168 85),(R u124 Z2675 124),Z3866,(R u85 Z1168 85)⟩,⟨(R u85 Z1493 85),Z2910,(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨(R u12 Z471 12),(R u37 Z1875 37),Z3321,(R u12 Z471 12)⟩,⟨Z946,Z2329,Z3665,Z946⟩,⟨Z1214,Z2770,Z3917,Z1214⟩,⟨Z1527,(R u121 Z2943 121),Z1527,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1557,(R u121 Z3144 121),(R u65 Z65 65)⟩,⟨(R u79 Z647 79),(R u37 Z1961 37),Z3495,(R u79 Z647 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u48 (R (R Z2461 u16 16) u44 44) 48) u64 64),Z3764,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u121 Z1271 121),Z2823,(R (R Z4064 u27 27) u91 91),(R u121 Z1271 121)⟩⟩,⟨⟨(R u36 Z151 36),Z1643,(R (R (R Z3232 u47 47) u59 59) u64 64),(R u36 Z151 36)⟩,⟨(R u79 Z776 79),(R u48 Z2019 48),Z3547,(R u79 Z776 79)⟩,⟨(R u85 Z1112 85),Z2613,Z3821,(R u85 Z1112 85)⟩,⟨(R u124 Z1435 124),Z2862,(R u124 Z1435 124),(R u124 Z1435 124)⟩⟩,⟨⟨(R u79 Z334 79),(R u43 (R u36 Z1770 36) 43),Z3294,(R u79 Z334 79)⟩,⟨Z920,(R u108 (R u106 Z2147 106) 108),Z3617,Z920⟩,⟨Z1187,(R u124 Z2682 124),Z3875,Z1187⟩,⟨Z1503,(R u57 Z2925 57),Z1503,Z1503⟩⟩,⟨⟨(R u106 Z492 106),(R u101 Z1895 101),Z3327,(R u106 Z492 106)⟩,⟨Z969,(R u48 Z2344 48),Z3680,Z969⟩,⟨Z1218,Z2791,Z3960,Z1218⟩,⟨Z1533,(R u124 (R u121 Z3027 121) 124),Z1533,Z1533⟩⟩⟩,⟨⟨⟨Z88,(R u79 Z1582 79),Z3178,Z88⟩,⟨(R Z697 u16 16),(R Z1983 u47 47),Z3506,(R Z697 u16 16)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2516 121),Z3780,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2837,Z4077,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u12 Z158 12),Z1655,Z3239,(R u12 Z158 12)⟩,⟨Z817,(R u48 (R u36 Z2028 36) 48),Z3566,Z817⟩,⟨(R u21 Z1133 21),Z2630,Z3828,(R u21 Z1133 21)⟩,⟨(R u21 Z1458 21),(R Z2883 u64 64),(R u21 Z1458 21),(R u21 Z1458 21)⟩⟩,⟨⟨Z404,(R u43 Z1785 43),(R u124 Z3301 124),Z404⟩,⟨Z925,(R (R u106 Z2168 106) u122 122),Z3632,Z925⟩,⟨Z1195,(R u124 Z2691 124),Z3880,Z1195⟩,⟨Z1512,(R (R (R u57 Z2929 57) u58 58) u59 59),Z1512,Z1512⟩⟩,⟨⟨(R u106 Z504 106),(R u37 Z1907 37),Z3337,(R u106 Z504 106)⟩,⟨Z989,(R u106 Z2362 106),Z3721,Z989⟩,⟨Z1223,Z2795,Z4027,Z1223⟩,⟨Z1539,(R u124 (R u108 Z3098 108) 124),Z1539,Z1539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1544,(R u57 Z3112 57),(R u65 Z25 65)⟩,⟨(R u12 Z567 12),(R u101 Z1932 101),Z3432,(R u12 Z567 12)⟩,⟨Z1017,(R u79 Z2424 79),Z3756,Z1017⟩,⟨Z1228,(R Z2803 u117 117),Z4048,Z1228⟩⟩,⟨⟨(R u1 Z104 1),(R u79 Z1595 79),(R Z3205 u122 122),(R u1 Z104 1)⟩,⟨Z720,(R u101 Z1996 101),Z3514,Z720⟩,⟨(R u85 Z1103 85),(R (R Z2565 u52 52) u58 58),Z3787,(R u85 Z1103 85)⟩,⟨(R Z1336 u122 122),Z2842,Z4152,(R Z1336 u122 122)⟩⟩,⟨⟨Z179,(R u36 Z1724 36),Z3259,Z179⟩,⟨Z896,Z2064,Z3609,Z896⟩,⟨(R u85 Z1159 85),Z2643,Z3835,(R u85 Z1159 85)⟩,⟨(R u85 Z1484 85),Z2906,(R u85 Z1484 85),(R u85 Z1484 85)⟩⟩,⟨⟨(R u12 Z460 12),(R (R (R u36 Z1842 36) u44 44) u52 52),Z3317,(R u12 Z460 12)⟩,⟨(R Z934 u81 81),(R Z2299 u47 47),Z3658,(R Z934 u81 81)⟩,⟨Z1205,Z2766,Z3885,Z1205⟩,⟨Z1517,(R u121 Z2940 121),Z1517,Z1517⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1548,(R u121 Z3137 121),(R u1 Z43 1)⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u101 Z1940 101),Z3437,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨Z1040,(R u48 (R (R (R Z2457 u16 16) u44 44) u47 47) 48),Z3761,Z1040⟩,⟨(R u57 Z1245 57),Z2812,(R (R Z4058 u27 27) u91 91),(R u57 Z1245 57)⟩⟩,⟨⟨Z141,(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z3210 u122 122),Z141⟩,⟨(R u79 Z771 79),Z2011,Z3524,(R u79 Z771 79)⟩,⟨(R u85 Z1108 85),(R Z2591 u122 122),Z3813,(R u85 Z1108 85)⟩,⟨(R Z1340 u122 122),(R Z2855 u117 117),(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩,⟨⟨Z288,(R u106 Z1758 106),Z3263,Z288⟩,⟨Z901,(R u121 (R u106 Z2100 106) 121),Z3614,Z901⟩,⟨(R u85 Z1170 85),Z2677,Z3868,(R u85 Z1170 85)⟩,⟨Z1496,Z2911,Z1496,Z1496⟩⟩,⟨⟨(R u12 Z473 12),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3322,(R u12 Z473 12)⟩,⟨(R (R Z957 u17 17) u27 27),(R u48 Z2332 48),Z3666,(R (R Z957 u17 17) u27 27)⟩,⟨Z1215,Z2771,(R (R Z3945 u27 27) u91 91),Z1215⟩,⟨Z1529,(R u121 Z2944 121),Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1562,(R u121 Z3150 121),(R u65 Z67 65)⟩,⟨(R u79 Z648 79),(R u37 Z1970 37),Z3500,(R u79 Z648 79)⟩,⟨(R u85 Z1060 85),Z2488,Z3765,(R u85 Z1060 85)⟩,⟨(R (R Z1282 u81 81) u91 91),Z2824,Z4071,(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨(R u12 Z155 12),Z1646,(R (R Z3233 u59 59) u64 64),(R u12 Z155 12)⟩,⟨(R u79 Z805 79),(R u48 (R u36 Z2022 36) 48),Z3557,(R u79 Z805 79)⟩,⟨Z1129,(R (R Z2615 u52 52) u59 59),Z3823,Z1129⟩,⟨(R u124 Z1438 124),Z2863,(R u124 Z1438 124),(R u124 Z1438 124)⟩⟩,⟨⟨(R u79 Z335 79),(R u43 (R u36 Z1773 36) 43),(R u124 Z3295 124),(R u79 Z335 79)⟩,⟨Z922,(R u108 (R u106 Z2154 106) 108),Z3618,Z922⟩,⟨Z1189,(R u124 Z2684 124),Z3876,Z1189⟩,⟨Z1504,(R u57 Z2926 57),Z1504,Z1504⟩⟩,⟨⟨(R u106 Z495 106),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3328,(R u106 Z495 106)⟩,⟨Z972,(R u48 Z2345 48),Z3716,Z972⟩,⟨Z1219,Z2792,(R (R Z4018 u27 27) u91 91),Z1219⟩,⟨Z1536,(R u121 Z3036 121),Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1583,(R (R Z3179 u58 58) u64 64),(R u1 Z90 1)⟩,⟨Z698,(R u101 Z1985 101),Z3508,Z698⟩,⟨(R u21 Z1077 21),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3782,(R u21 Z1077 21)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2838,Z4078,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1656,Z3242,(R u36 (R u12 Z159 12) 36)⟩,⟨(R (R Z829 u76 76) u112 112),(R u48 (R u36 Z2029 36) 48),Z3568,(R (R Z829 u76 76) u112 112)⟩,⟨(R u21 Z1142 21),Z2636,Z3829,(R u21 Z1142 21)⟩,⟨(R u85 Z1475 85),(R (R Z2884 u52 52) u64 64),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z405,(R (R (R Z1813 u97 97) u100 100) u107 107),(R u124 Z3303 124),Z405⟩,⟨Z927,(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),Z3652,Z927⟩,⟨Z1197,(R Z2696 u100 100),Z3881,Z1197⟩,⟨Z1513,(R u121 Z2935 121),Z1513,Z1513⟩⟩,⟨⟨(R u106 Z505 106),(R u37 Z1908 37),Z3339,(R u106 Z505 106)⟩,⟨(R Z1010 u28 28),(R u106 Z2372 106),Z3722,(R Z1010 u28 28)⟩,⟨Z1224,Z2796,Z4030,Z1224⟩,⟨Z1540,(R u124 (R Z3100 u122 122) 124),Z1540,Z1540⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
