import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2693708 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195235) (lf 57349) (lf 57349)) (lf 26940786663461) (lf 132506252353743) (lf 9445818463007429755056)) (node (node (lf 9731907717) (lf 126453501706256) (lf 9731907717) (lf 9731907717)) (lf 16040583343) (lf 6241869851) (lf 2072701)) (node (lf 10182981044251920580612) (lf 136351858360472) (lf 12986944728738600452128) (lf 3522835)) (node (lf 14832607373) (lf 127557309087940) (lf 132506789388457) (lf 3522875))) (node (node (node (lf 4630814725) (lf 3195245) (lf 4630814725) (lf 4630814725)) (lf 8560118005452542083208) (lf 5704933395) (lf 2023603)) (node (node (lf 9731956871) (lf 123156577386536) (lf 9731956871) (lf 9731956871)) (lf 97318390276241) (lf 68725987057749) (lf 9445872513899808129212)) (node (lf 14295670933) (lf 1423205656064065580) (lf 15504023779) (lf 3293467)) (node (lf 158336117121040) (lf 6241787981) (lf 68726792429613) (lf 3293511))) (node (node (node (lf 2617368583) (lf 3539313) (lf 2617368583) (lf 2617368583)) (lf 7315234853) (lf 1531274456545771540) (lf 16443547829)) (node (node (lf 82209907429036952849072140) (lf 123159530176596) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 33538661834789) (lf 15101305045) (lf 141304157634800)) (node (lf 118207768879239) (lf 14295867589) (lf 9003056068993060733092) (lf 3375401)) (node (lf 55528894341157) (lf 1695823) (lf 62129856897103) (lf 3277139))) (node (node (node (lf 13745036271623) (lf 3391869) (lf 13745036271623) (lf 13745036271623)) (lf 3288719375) (lf 1540282755446358038) (lf 9445854497302812360888)) (node (node (lf 10134659219) (lf 126459138850916) (lf 10134659219) (lf 10134659219)) (lf 9002857885867424645268) (lf 12913153249393756520526) (lf 3514795)) (node (lf 101715094446217) (lf 1468229558850871302) (lf 9076870068535266394278) (lf 3260721)) (node (lf 3154452519) (lf 16040845519) (lf 62129856946225) (lf 3440987)))) (node (node (node (node (lf 1106053) (lf 3375461) (lf 1106053) (lf 1106053)) (lf 1333091880732508196) (lf 16174948557) (lf 811091)) (node (node (lf 10268844169) (lf 98966247473176) (lf 10268844169) (lf 10268844169)) (lf 26941189333009) (lf 104576584825608357357961242) (lf 1711436586065690716)) (node (lf 117108257235091) (lf 8254890043) (lf 141302345490641) (lf 3326229)) (node (lf 990895282853200012) (lf 127557309087880) (lf 16712081641) (lf 3309885))) (node (node (node (lf 13221568645) (lf 3162479) (lf 13221568645) (lf 13221568645)) (lf 483375) (lf 12470404365078758055954) (lf 1859795)) (node (node (lf 11745222791) (lf 116560312827956) (lf 11745222791) (lf 11745222791)) (lf 1080961229026328744) (lf 12839492374438441861204) (lf 8255299647)) (node (lf 1677910035) (lf 16980091061) (lf 59930162520101) (lf 3293473)) (node (lf 10805780625) (lf 7315628109) (lf 139104396091621) (lf 3244363))) (node (node (node (lf 79187223900077411688054791) (lf 3539315) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 12685025453) (lf 117112149942421) (lf 16577781975)) (node (node (lf 7674638247921714299016) (lf 136353669906516) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1387141674136125476) (lf 139103053717709) (lf 3162371)) (node (lf 1253401) (lf 14295801989) (lf 61029808365607) (lf 3522857)) (node (lf 99517413531813) (lf 6375989319) (lf 7449927759) (lf 3391829))) (node (node (node (lf 22541129293829) (lf 3506557) (lf 22541129293829) (lf 22541129293829)) (lf 7449468967) (lf 122609976631495) (lf 1153058410180968632)) (node (node (lf 12013723795) (lf 138553901154406) (lf 12013723795) (lf 12013723795)) (lf 4228177943) (lf 15101321431) (lf 3178761)) (node (lf 828746454143238280) (lf 15503909063) (lf 132506789404901) (lf 3424565)) (node (lf 56627600613383) (lf 62128917192783) (lf 1657386792662171696) (lf 3342685)))) (node (node (node (node (lf 1089541) (lf 3539301) (lf 1089541) (lf 1089541)) (lf 101716168335525) (lf 132505178579089) (lf 2023669)) (node (node (lf 1207006484530044932) (lf 125354526933016) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 62125695672361) (lf 16846151899) (lf 139105067180253)) (node (lf 10268876933) (lf 12819341499) (lf 1013431976714698912) (lf 3408153)) (node (lf 999887088542466190) (lf 745551) (lf 1941613) (lf 3178821))) (node (node (node (lf 13221798021) (lf 3309935) (lf 13221798021) (lf 13221798021)) (lf 1532079) (lf 14698602707) (lf 16980582645)) (node (node (lf 1187857) (lf 1753174) (lf 1187857) (lf 1187857)) (lf 3557187603) (lf 123709890978005) (lf 210014909087806)) (node (lf 5838675991) (lf 516155) (lf 1603340847750594596) (lf 3227941)) (node (lf 15100813465) (lf 14832771277) (lf 139104396091565) (lf 3490125))) (node (node (node (lf 13355786375) (lf 3424633) (lf 13355786375) (lf 13355786375)) (lf 15906218149) (lf 1098995421161226388) (lf 3080313)) (node (node (lf 1204243) (lf 126458199326806) (lf 1204243) (lf 1204243)) (lf 101716973740181) (lf 1826911) (lf 3252619)) (node (lf 18143619751945) (lf 125907840311429) (lf 1612349146651181094) (lf 3260715)) (node (lf 125905424130181) (lf 6375989263) (lf 132507192058031) (lf 3539285))) (node (node (node (lf 9740061023700435124228) (lf 3408255) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879702695) (lf 1108007568553951382) (lf 8389615675)) (node (lf 29138736029715) (lf 170428463366166) (lf 1008928926708973774) (lf 3260685)) (node (lf 155037179535378) (lf 118211393151111) (lf 136905372803303) (lf 3359031)) (node (lf 10847144907794660253702) (lf 53331750395921) (lf 141303419363505) (lf 3375457)))) (node (node (node (node (lf 1409392645) (lf 3457383) (lf 1409392645) (lf 1409392645)) (lf 101716168319113) (lf 8855446076609906966672) (lf 2007219)) (node (node (lf 11610988677) (lf 98967321215016) (lf 11610988677) (lf 11610988677)) (lf 11216124826914795126800) (lf 53332555817045) (lf 139104127525053)) (node (lf 117108257235077) (lf 68723570860085) (lf 1153045214430625952) (lf 3522841)) (node (lf 1318945) (lf 1794255) (lf 68727060930637) (lf 3293509))) (node (node (node (lf 1543577607) (lf 3441009) (lf 1543577607) (lf 1543577607)) (lf 4094042157) (lf 1744981) (lf 16980549861)) (node (node (lf 44533509529617) (lf 1966192) (lf 44533509529617) (lf 44533509529617)) (lf 12148170899) (lf 14832853205) (lf 141304224751857)) (node (lf 10268893331) (lf 55531042086981) (lf 130307497435301) (lf 3211559)) (node (lf 55528357437477) (lf 13758931085) (lf 1135039063399170220) (lf 3293521))) (node (node (node (lf 13355901063) (lf 3539321) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488437388) (lf 52232641470535) (lf 141303956299961)) (node (node (lf 5570207763) (lf 125359358771296) (lf 5570207763) (lf 5570207763)) (lf 9002857885867424759972) (lf 6510338135) (lf 3350935)) (node (lf 1261025489527668744) (lf 56630687948871) (lf 128108608413863) (lf 3522863)) (node (lf 810742502202318980) (lf 14966989007) (lf 131957436039342) (lf 3473751))) (node (node (node (lf 92919001325703) (lf 3539327) (lf 92919001325703) (lf 92919001325703)) (lf 12819226791) (lf 1794139) (lf 16980599003)) (node (lf 46730922074117) (lf 136901614182553) (lf 53332689952801) (lf 3293455)) (node (lf 1794203) (lf 13356277897) (lf 136904835915945) (lf 3506487)) (node (lf 127005338427527) (lf 12396716465226540220432) (lf 9445818464107210014928) (lf 3490145))))) (node (node (node (node (node (lf 155653) (lf 3228003) (lf 155653) (lf 155653)) (lf 22542605918217) (lf 123709085573265) (lf 1007715)) (node (node (lf 92919001325701) (lf 136349106503696) (lf 92919001325701) (lf 92919001325701)) (lf 16040452239) (lf 6376087635) (lf 68727732019293)) (node (lf 10182981059645083369476) (lf 1531963) (lf 1585320401457250336) (lf 3178773)) (node (lf 846764701211852940) (lf 114362498449544) (lf 16712016101) (lf 3178813))) (node (node (node (lf 9463472261) (lf 3244397) (lf 9463472261) (lf 9463472261)) (lf 8560118009301034123400) (lf 6107619411) (lf 2056419)) (node (node (lf 113809185431687) (lf 125355600674856) (lf 113809185431687) (lf 113809185431687)) (lf 132503030833321) (lf 68725987057741) (lf 9335178535360133824700)) (node (lf 117110136283269) (lf 12685107381) (lf 15436906723) (lf 3326235)) (node (lf 1319065) (lf 7315529805) (lf 13429734148748914294828) (lf 3342663))) (node (node (node (lf 2617434119) (lf 3359091) (lf 2617434119) (lf 2617434119)) (lf 4094009357) (lf 1531270608053633044) (lf 16443416757)) (node (node (lf 114910844690577) (lf 125358553464916) (lf 114910844690577) (lf 114910844690577)) (lf 33538661834773) (lf 139103322218701) (lf 141304157634784)) (node (lf 14429642899) (lf 15369609413) (lf 9003074083391570215076) (lf 3408169)) (node (lf 55528894275589) (lf 5436465223) (lf 62129856897071) (lf 3293523))) (node (node (node (lf 22541129293831) (lf 3416479) (lf 22541129293831) (lf 22541129293831)) (lf 7449485359) (lf 1540278906820018198) (lf 1153058410315284664)) (node (node (lf 10403094675) (lf 131956697071716) (lf 10403094675) (lf 10403094675)) (lf 4228276263) (lf 123710025195735) (lf 3547567)) (node (lf 6789122479188201341064) (lf 14430101703) (lf 8781695141208057757862) (lf 3326257)) (node (lf 56628003282983) (lf 16040714383) (lf 62129856716849) (lf 3490139)))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 1204357) (lf 1204357)) (lf 1333088032240467976) (lf 14027432081) (lf 811059)) (node (node (lf 11342585993) (lf 1245208) (lf 11342585993) (lf 11342585993)) (lf 62125695688745) (lf 14967087323) (lf 1711436586065690684)) (node (lf 12147925139) (lf 4228341811) (lf 141302345490593) (lf 3211543)) (node (lf 990895282853150860) (lf 127557309071496) (lf 136905372803241) (lf 3326269))) (node (node (node (lf 11074117765) (lf 3211631) (lf 11074117765) (lf 11074117765)) (lf 163831125229612) (lf 14430150867) (lf 1859763)) (node (node (lf 13892706439) (lf 123157382692916) (lf 13892706439) (lf 13892706439)) (lf 1466419) (lf 12839492374438441861196) (lf 8255168575)) (node (lf 47830433718291) (lf 16980091053) (lf 55531981545509) (lf 3326241)) (node (lf 15100813465) (lf 6241755149) (lf 132507057823949) (lf 3260747))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (lf 15906250925) (lf 1098999269653364932) (lf 2039929)) (node (node (lf 7674638256168252850316) (lf 138552693194836) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1387141674136125460) (lf 14832804045) (lf 3187075)) (node (lf 18143619768341) (lf 15369543813) (lf 56631493189671) (lf 3162411)) (node (lf 125905692598437) (lf 7449731143) (lf 7449927727) (lf 3424597))) (node (node (node (lf 22541666164741) (lf 3539325) (lf 22541666164741) (lf 22541666164741)) (lf 4228243471) (lf 122609976533143) (lf 2056315)) (node (node (lf 12013756563) (lf 136355548954736) (lf 12013756563) (lf 12013756563)) (lf 170428463464486) (lf 15101321423) (lf 3227913)) (node (lf 828750302635278472) (lf 14430036103) (lf 136904835916005) (lf 3473717)) (node (lf 3154436103) (lf 53331750412305) (lf 1657386792661942320) (lf 3211615)))) (node (node (node (node (lf 1409359877) (lf 3359079) (lf 1409359877) (lf 1409359877)) (lf 101716705222823) (lf 16175079633) (lf 2056437)) (node (node (lf 9731940485) (lf 126454038577176) (lf 9731940485) (lf 9731940485)) (lf 62125695639569) (lf 14967070875) (lf 141304224653533)) (node (lf 12147957909) (lf 12685107355) (lf 1153045214564941984) (lf 3424537)) (node (lf 999903581619568790) (lf 181425459019852) (lf 68727060930661) (lf 3195205))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12483674284) (lf 14430134419) (lf 16712114405)) (node (node (lf 26940249612301) (lf 1835104) (lf 26940249612301) (lf 26940249612301)) (lf 483379) (lf 139103322218715) (lf 210014908956734)) (node (lf 5838659603) (lf 516143) (lf 1603336999258325028) (lf 3309861)) (node (lf 15100813457) (lf 15906513101) (lf 139104127590605) (lf 3490127))) (node (node (node (lf 10134610055) (lf 3449251) (lf 10134610055) (lf 10134610055)) (lf 12684992653) (lf 9003002017000365523092) (lf 3080313)) (node (node (lf 1543675923) (lf 131955757547606) (lf 1543675923) (lf 1543675923)) (lf 103916265447573) (lf 53332690034775) (lf 3260675)) (node (lf 1261025489527685140) (lf 125908377182341) (lf 1612345298024710182) (lf 3309867)) (node (lf 125906229502117) (lf 7449731087) (lf 132507191861423) (lf 3359063))) (node (node (node (lf 9740061028098481635332) (lf 3441023) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 12819243183) (lf 1108003719927611542) (lf 1007707)) (node (lf 46730922074131) (lf 101716973658265) (lf 1843297) (lf 3293453)) (node (lf 155037179789339) (lf 127008023044231) (lf 16175145191) (lf 3408183)) (node (lf 96218610196615) (lf 62127843418129) (lf 141303419347153) (lf 3408225)))) (node (node (node (node (lf 2483134469) (lf 3506535) (lf 2483134469) (lf 2483134469)) (lf 101716705222793) (lf 1728595) (lf 2056439)) (node (node (lf 13758472325) (lf 1376296) (lf 13758472325) (lf 13758472325)) (lf 97318524493969) (lf 68725987057755) (lf 9445872513900345131228)) (node (lf 117110136316053) (lf 68723570810925) (lf 1859683) (lf 3162395)) (node (lf 53328528744465) (lf 14631420108) (lf 68727060930605) (lf 3342661))) (node (node (node (lf 2617319431) (lf 3457393) (lf 2617319431) (lf 2617319431)) (lf 7315267629) (lf 51132995624981) (lf 16980549845)) (node (node (lf 82208726765350394861289480) (lf 2031736) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12550824083) (lf 16980353243) (lf 141304224751841)) (node (lf 118207768879251) (lf 55531042021381) (lf 9003074085041039229124) (lf 3227943)) (node (lf 29139809902597) (lf 15906611405) (lf 1135037413527748780) (lf 3342673))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 52232641470487) (lf 141303956283577)) (node (node (lf 1812127763) (lf 126458870415456) (lf 1812127763) (lf 1812127763)) (lf 9002857885867424759956) (lf 6510338127) (lf 3416479)) (node (lf 101715094462613) (lf 56630687883271) (lf 127008828350631) (lf 3178801)) (node (lf 1026915284316102788) (lf 16040730831) (lf 131407076245678) (lf 3490135))) (node (node (node (lf 10268778631) (lf 1179664) (lf 10268778631) (lf 10268778631)) (lf 11745419407) (lf 6376104027) (lf 16980598971)) (node (lf 46732801155093) (lf 101716906541208) (lf 53332555735073) (lf 3522833)) (node (lf 10403094669) (lf 15638077639) (lf 15638257833) (lf 3522871)) (node (lf 95668787273862) (lf 15101206735) (lf 9445818464107210014896) (lf 3514795))))) (node (node (node (node (node (lf 155655) (lf 3309923) (lf 155655) (lf 155655)) (lf 26940786663433) (lf 132505178595473) (lf 1007699)) (node (node (lf 10268778629) (lf 138548129792016) (lf 10268778629) (lf 10268778629)) (lf 8781505959783715618958) (lf 8255168603) (lf 68727731888189)) (node (lf 10268876947) (lf 4228358203) (lf 1585320401323032608) (lf 3227925)) (node (lf 990879889287708812) (lf 1044949476048404616) (lf 136904835899561) (lf 3244349))) (node (node (node (lf 10000343173) (lf 3309933) (lf 10000343173) (lf 10000343173)) (lf 8560118009301034107016) (lf 5839151123) (lf 2056403)) (node (node (lf 11745239183) (lf 136350717116456) (lf 11745239183) (lf 11745239183)) (lf 132503030833297) (lf 68725718556749) (lf 9445872510601273245884)) (node (lf 7822230218758660702340) (lf 16980091067) (lf 1876069) (lf 3178785)) (node (lf 1319057) (lf 6241755205) (lf 13429788193594314162220) (lf 3162443))) (node (node (node (lf 4764917767) (lf 3391859) (lf 4764917767) (lf 4764917767)) (lf 7315365933) (lf 1531274456545656852) (lf 16712130791)) (node (node (lf 6493974569610265067656) (lf 126458065109076) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 29140480991253) (lf 15101305037) (lf 141304157569248)) (node (lf 14429642887) (lf 13758931077) (lf 9003074085041038983332) (lf 3424553)) (node (lf 10773348923201055662084) (lf 6376005711) (lf 7584211023) (lf 3342675))) (node (node (node (lf 22541666164743) (lf 3441021) (lf 22541666164743) (lf 22541666164743)) (lf 4228243495) (lf 1540282755446259734) (lf 1121531563521933496)) (node (node (lf 12013707411) (lf 138553766936676) (lf 12013707411) (lf 12013707411)) (lf 4228276247) (lf 15101321435) (lf 3383707)) (node (lf 720660063086346376) (lf 15503843527) (lf 9076843046387410583718) (lf 3375413)) (node (lf 2751782919) (lf 8781650092566125265038) (lf 62129722499121) (lf 3178845)))) (node (node (node (node (lf 1204359) (lf 3424613) (lf 1204359) (lf 1204359)) (lf 1333091880732508168) (lf 132506252353741) (lf 679987)) (node (node (lf 11342651529) (lf 116558433779736) (lf 11342651529) (lf 11342651529)) (lf 62125695688721) (lf 16846135515) (lf 1711436586065559612)) (node (lf 14295408787) (lf 4228341787) (lf 141302345474257) (lf 3326231)) (node (lf 10805764239) (lf 647245) (lf 16175145129) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3244399) (lf 11074183301) (lf 11074183301)) (lf 1433773) (lf 14698586323) (lf 1728691)) (node (node (lf 13892968591) (lf 138550545711156) (lf 13892968591) (lf 13892968591)) (lf 434227) (lf 12839492372788973043788) (lf 7449862207)) (node (lf 1677910023) (lf 1135011022429913260) (lf 59930162274341) (lf 3178789)) (node (lf 15100813457) (lf 100344827939109294114897932) (lf 132507057823917) (lf 3293515))) (node (node (node (lf 10134560903) (lf 3375481) (lf 10134560903) (lf 10134560903)) (lf 12684992677) (lf 990909030104334484) (lf 3080313)) (node (node (lf 7674638256168252850312) (lf 123159664394326) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1387137825643986964) (lf 16980353237) (lf 3195139)) (node (lf 13745439023113) (lf 125908377247941) (lf 61029808136231) (lf 3195179)) (node (lf 99517145063557) (lf 5302181903) (lf 13503521126143398363182) (lf 3473749))) (node (node (node (lf 22541666230281) (lf 3359103) (lf 22541666230281) (lf 22541666230281)) (lf 7449600047) (lf 1108007568553951430) (lf 1024123)) (node (node (lf 7748434236364146507923) (lf 138554572243056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 170428463464470) (lf 14967070935) (lf 3178765)) (node (lf 828750302635262088) (lf 15503777927) (lf 15638257893) (lf 3506485)) (node (lf 6912598055) (lf 62127843434513) (lf 1657386792527724592) (lf 3293535)))) (node (node (node (node (lf 2483101701) (lf 3408231) (lf 2483101701) (lf 2483101701)) (lf 101716168335497) (lf 15101206673) (lf 2007267)) (node (node (lf 11611021453) (lf 131951596797976) (lf 11611021453) (lf 11611021453)) (lf 11215841098488869093392) (lf 9224371956933029675162) (lf 141304224653501)) (node (lf 14295441557) (lf 12819325083) (lf 9445746397716005126304) (lf 3473689)) (node (lf 999903581619568782) (lf 1695949) (lf 62129722662989) (lf 3227973))) (node (node (node (lf 1105927) (lf 3375473) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 14698569875) (lf 16712114389)) (node (node (lf 26940249612297) (lf 1867876) (lf 26940249612297) (lf 26940249612297)) (lf 417811) (lf 15101305051) (lf 210014103650366)) (node (lf 5838659591) (lf 12819316910) (lf 1603340847750348836) (lf 3326245)) (node (lf 1351717) (lf 14832738501) (lf 139104127590573) (lf 3211601))) (node (node (node (lf 11208351879) (lf 3473785) (lf 11208351879) (lf 11208351879)) (lf 15906349229) (lf 1098999269653250196) (lf 3080313)) (node (node (lf 1812111379) (lf 136353804124246) (lf 1812111379) (lf 1812111379)) (lf 101716973625493) (lf 6510338139) (lf 3293443)) (node (lf 1261021641035644936) (lf 1026937276964839556) (lf 1612349146650951718) (lf 3326251)) (node (lf 125905692565637) (lf 100949364644900102929432590) (lf 131407143362735) (lf 3408215))) (node (node (node (lf 92918464454791) (lf 3473791) (lf 92918464454791) (lf 92918464454791)) (lf 11879702671) (lf 1108007568553853078) (lf 1007675)) (node (lf 46732801122323) (lf 136901614280873) (lf 53332690051153) (lf 3211535)) (node (lf 1269907) (lf 1035945575865442438) (lf 132506789404841) (lf 3424567)) (node (lf 127005338443943) (lf 62128917192721) (lf 141303419347121) (lf 3440993)))) (node (node (node (node (lf 2483200005) (lf 3539303) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034123428) (lf 5839167571) (lf 2023651)) (node (node (lf 918828891648401540) (lf 116559507521576) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030849705) (lf 68725718605909) (lf 9445872513900345131196)) (node (lf 12147925125) (lf 1423171021246464044) (lf 6913040483) (lf 3244315)) (node (lf 158331889188880) (lf 1679437) (lf 62129722466349) (lf 3211591))) (node (node (node (lf 4764803079) (lf 3482023) (lf 4764803079) (lf 4764803079)) (lf 4094009381) (lf 51132995510293) (lf 16980549813)) (node (node (lf 82209907356971112272592904) (lf 2064508) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 102266662445202) (lf 123709890928845) (lf 141304224686305)) (node (lf 10268893319) (lf 1459212463857246212) (lf 9003074085041039229092) (lf 3260711)) (node (lf 55528894308389) (lf 15906480269) (lf 1957999) (lf 3162451))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719399) (lf 52232641372183) (lf 141303956185273)) (node (node (lf 5570224147) (lf 131956428636256) (lf 5570224147) (lf 5570224147)) (lf 9002839869819446395028) (lf 6376087639) (lf 3449251)) (node (lf 101715631349911) (lf 1468229559387799623) (lf 131407143297191) (lf 3211569)) (node (lf 1026919682631049348) (lf 14966972615) (lf 1974385) (lf 3539287))) (node (node (node (lf 11342520455) (lf 117657408552976) (lf 11342520455) (lf 11342520455)) (lf 16040452263) (lf 6241869907) (lf 16846119099)) (node (lf 46732801122309) (lf 136351858458792) (lf 1585320401457348688) (lf 3358995)) (node (lf 12684894357) (lf 14027382921) (lf 136905372803301) (lf 3359035)) (node (lf 126455515504774) (lf 16174948559) (lf 8892402629997261095088) (lf 3539297))))) (node (node (node (node (node (lf 141838207991812) (lf 3342691) (lf 141838207991812) (lf 141838207991812)) (lf 26940786647049) (lf 15101206733) (lf 1007667)) (node (node (lf 11342520453) (lf 92369177608216) (lf 11342520453) (lf 11342520453)) (lf 1450033) (lf 6376087579) (lf 68726792364093)) (node (lf 99516071190675) (lf 4094124083) (lf 123710025212065) (lf 3277077)) (node (lf 990895282853200020) (lf 127556637982856) (lf 15638241449) (lf 3277117))) (node (node (node (lf 11074084997) (lf 3342701) (lf 11074084997) (lf 11074084997)) (lf 385069) (lf 6107586579) (lf 2056371)) (node (node (lf 13892722831) (lf 1474612) (lf 13892722831) (lf 13892722831)) (lf 132503030800529) (lf 12839366271999406669900) (lf 8255299679)) (node (lf 1237015) (lf 12685058221) (lf 59930162520133) (lf 3244321)) (node (lf 1843361) (lf 7315497029) (lf 13429788191944442740780) (lf 3195211))) (node (node (node (lf 4765048839) (lf 3506547) (lf 4765048839) (lf 4765048839)) (lf 11879686309) (lf 121510330785989) (lf 16712130775)) (node (node (lf 7674566190327676371080) (lf 131955623329876) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 33538661720085) (lf 16980386013) (lf 141303889133792)) (node (lf 963853893275631750) (lf 15369674949) (lf 1892455) (lf 3457321)) (node (lf 10773348927599370608644) (lf 7449747535) (lf 7584210991) (lf 3375445))) (node (node (node (lf 13745036271621) (lf 3473789) (lf 13745036271621) (lf 13745036271621)) (lf 3154436111) (lf 12617996332616565440534) (lf 1153058410315186360)) (node (node (lf 10403111059) (lf 136354877866086) (lf 10403111059) (lf 10403111059)) (lf 3422871575) (lf 123710025162959) (lf 3522823)) (node (lf 828750302635278484) (lf 13893165191) (lf 9076870068535266164902) (lf 3391797)) (node (lf 6912548903) (lf 1712209) (lf 1657386792662171728) (lf 3277149)))) (node (node (node (node (lf 9798992004) (lf 3457381) (lf 9798992004) (lf 9798992004)) (lf 1333091880732491784) (lf 123709085556881) (lf 1666398938913718322)) (node (node (lf 6198790635083801870468) (lf 123155503644696) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 26941055115281) (lf 14967070931) (lf 1711436585126035516)) (node (lf 117110136283283) (lf 94905178124558541550665754) (lf 1153045214564942032) (lf 3375385)) (node (lf 855771900466610318) (lf 745549) (lf 16712016041) (lf 3547567))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (lf 1532077) (lf 14295916691) (lf 9224480056518695862450)) (node (node (lf 927837190414786694) (lf 1736788) (lf 927837190414786694) (lf 927837190414786694)) (lf 3959857203) (lf 12839492374438441812044) (lf 210014909087838)) (node (lf 47830433718279) (lf 1564735) (lf 1603340847750594628) (lf 3195173)) (node (lf 10805780625) (lf 14027432133) (lf 139104396091597) (lf 3342667))) (node (node (node (lf 11208302727) (lf 3408249) (lf 11208302727) (lf 11208302727)) (lf 11611185293) (lf 1098999269653364884) (lf 3080313)) (node (node (lf 7674638256168252833928) (lf 125358687682646) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1387141674136010772) (lf 16980353229) (lf 3227907)) (node (lf 18143619768329) (lf 117111747289221) (lf 1612349146651181126) (lf 3244331)) (node (lf 125906229469349) (lf 7449862223) (lf 132507192058063) (lf 3490133))) (node (node (node (lf 9739988966106397196292) (lf 3383707) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 91277957943850287122137102) (lf 999917328870719638) (lf 8389615707)) (node (node (lf 1220629) (lf 138555109113976) (lf 1220629) (lf 1220629)) (lf 170427658059798) (lf 14967038159) (lf 3244301)) (node (lf 155035032051730) (lf 127008023109831) (lf 128108608659625) (lf 3522869)) (node (lf 6912532487) (lf 62128917192781) (lf 141303419363537) (lf 3318163)))) (node (node (node (node (lf 4630585349) (lf 3424615) (lf 4630585349) (lf 4630585349)) (lf 101716705222821) (lf 16174948497) (lf 2007251)) (node (node (lf 13758505101) (lf 138548666662936) (lf 13758505101) (lf 13758505101)) (lf 11216124826914795126824) (lf 1810525) (lf 141304224522429)) (node (lf 99516071190661) (lf 1548349) (lf 1153045214564843680) (lf 3490073)) (node (lf 999903581619536014) (lf 1794253) (lf 62129722662957) (lf 3260741))) (node (node (node (lf 1006706695) (lf 3408241) (lf 1006706695) (lf 1006706695)) (lf 3288703013) (lf 981902380739747986) (lf 16712114357)) (node (node (lf 44533509398537) (lf 1884262) (lf 44533509398537) (lf 44533509398537)) (lf 12550840499) (lf 139103053766869) (lf 1720442135247568958)) (node (lf 10256777027746147745798) (lf 1613893) (lf 130307766132933) (lf 3162407)) (node (lf 29140078370853) (lf 15906480325) (lf 1080994217999302828) (lf 3244369))) (node (node (node (lf 11208417415) (lf 3506553) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 1761367) (lf 3080313)) (node (node (lf 3422724115) (lf 138552827412566) (lf 3422724115) (lf 3422724115)) (lf 6936804533563976614036) (lf 53332690001999) (lf 3326211)) (node (lf 1261025489527685128) (lf 1630279) (lf 13208364209366475784230) (lf 3457327)) (node (lf 125906229436549) (lf 14027448519) (lf 131957436235982) (lf 3424599))) (node (node (node (lf 9731907719) (lf 3506559) (lf 9731907719) (lf 9731907719)) (lf 16040468655) (lf 9076798001593970114710) (lf 8255135803)) (node (lf 29138736029701) (lf 136901614280857) (lf 53332690051105) (lf 3244303)) (node (lf 1532059) (lf 14027382981) (lf 16712016103) (lf 3473719)) (node (lf 127004935774343) (lf 12396644407632502292496) (lf 141303419314353) (lf 3473761)))) (node (node (node (node (lf 4630683653) (lf 3178861) (lf 4630683653) (lf 4630683653)) (lf 8560081976655523119240) (lf 6107603027) (lf 2023635)) (node (node (lf 1216014783430647814) (lf 117659019165736) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 132503030849681) (lf 53332555767885) (lf 9445872513900345000124)) (node (lf 14295408773) (lf 1423205656064114732) (lf 194620404039779) (lf 3277083)) (node (lf 158336117121048) (lf 5436448837) (lf 68726792429645) (lf 3227975))) (node (node (node (lf 1543626759) (lf 3506545) (lf 1543626759) (lf 1543626759)) (lf 3020201997) (lf 1531274456545771588) (lf 16443547861)) (node (node (lf 82209907429028706310520840) (lf 117661971955796) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 1482805) (lf 139103322218709) (lf 141303956250849)) (node (lf 14429659287) (lf 1459221259950268420) (lf 8707908163813707907236) (lf 3309863)) (node (lf 55528088969221) (lf 8707854109071898083468) (lf 7584211047) (lf 3227987))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 1540282755446358086) (lf 1153058410315284712)) (node (node (lf 82814444134824463330082835) (lf 136354475212896) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 9002857884217955877012) (lf 6376054863) (lf 3482023)) (node (lf 101715094462601) (lf 1468220762757849094) (lf 9076870068535266394310) (lf 3244337)) (node (lf 1368103) (lf 16040714439) (lf 62129856946257) (lf 3359067))) (node (node (node (lf 92918464454789) (lf 125353990062096) (lf 92918464454789) (lf 92918464454789)) (lf 12819226767) (lf 8255152219) (lf 138555311210682)) (node (lf 10182836929063844724740) (lf 136351858458776) (lf 1585320401457348640) (lf 3490067)) (node (lf 14832279693) (lf 14027366537) (lf 16175145189) (lf 3391803)) (node (lf 1384489) (lf 14027448465) (lf 9445818464106941382832) (lf 3162467))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23c61ac84d708bd 0x1fd2479c4cd0d45 0x23de38988f590a6 0x3ec250815309fe) (w 0xb5c30c82e091f3 0xb8608e81cd05af 0x118247dc66d0d65 0x181435948fd883a)) (q (w 0x65c02c83e491ff 0x9ce139827709d6 0x3a480c57b0709 0x202a481c07b010a) (w 0x241e41b890590c6 0x1a8635286130d41 0xab4352c0fb0595 0x242e43787d29213))) (q (q (w 0x1c3c486c86f0ee1 0x24464318860921f 0x245634489138fe6 0x167c251891789fe) (w 0x19403580069233 0x14fc30a85449237 0xccc0f082ea8a7f 0x1cb43a781c50456)) (q (w 0x1b2436786cb0da2 0x4c40a94545800e 0x247e2df86b0923b 0xbb2490c90b0e1d) (w 0x21cc3bc86b30c0e 0x1f5c3ed86dd0dc2 0x249630684609247 0xbc493c10d001d)))) (q (q (q (w 0x1132494c44b089e 0x113a226c4550c2e 0x18ec34d84558c4a 0x24b615682ec9257) (w 0x21b2497c41d0881 0x24ce42f893190de 0x24d616f821905b5 0x24de09c813d001d)) (q (w 0x11be237861f08e9 0x114223ac4e706c6 0x24ee09189398692 0x179c3448911106d) (w 0x1cf6417873c927b 0x22ec49fc2f91135 0x250e35d88b29283 0xbcc44d4945917a))) (q (q (w 0x252628e854e928f 0x1944436886f1099 0x1f4c43787c69297 0x19a43088666929b) (w 0x1e9a4a7c9410cd3 0x21bc3f8495190ba 0x140c4aac86d12a7 0x1b94421860e92af)) (q (w 0x2566318865e9087 0x1da24adc6350cbd 0x6ac459495d90a6 0x1724b0c16b12bf) (w 0x20f43ec496386d6 0x163c33449659032 0x25a643187c892cf 0x161c45a496b8fe6))))) (q (q (q (q (w 0x161c29d496d9136 0x117c4a987d292df 0x25c61b4856492a7 0x14043fcc7fb0ff1) (w 0x25d61b4847292e7 0x1aba4bbc9411115 0x25ee1e989798cda 0xb32434c8690d19)) (q (w 0x214c3e5497d8026 0x1b843b682cc92ff 0x13a423849818f9e 0x261630286ae9307) (w 0x216c3c1498788be 0x262e43187f29313 0x112a4c6c9471115 0x213c329498f8682))) (q (q (w 0x264e3e489918db6 0x259a4cac36b08dd 0x21bc42f499785ea 0x266e0d1818e9333) (w 0xb6a4cec5890cd1 0x1c2c09b499f8c42 0x26464c887668e17 0xbaa4d0c2ad059a)) (q (w 0x1132133c26b04ce 0x68c0c849a38682 0x269e1de86a2934b 0x14624d4c77105d5) (w 0xab416649ab8826 0x26be35c88bc935b 0x1acc2df866d1172 0x21bc41a49b18d6a)))) (q (q (q (w 0x22b24dac8131367 0x1a82456c6370c62 0x18ec46449b78b52 0x251c45349b98c62) (w 0x20de4318836928f 0x1eb24ddc5bf0bd5 0x8ac1c987530fde 0x26fe3238662937b)) (q (w 0x261a4e0c2b905b5 0x19921e6c3cd07a6 0x1b643aa43d38b1e 0x218c42747558456) (w 0x10ac22749878ece 0x271630585329387 0x271e194863d0d3d 0x5924e4c67b0465))) (q (q (w 0x18ec22749cb8346 0xe6a4e7c4cd139b 0x274e25c89d18996 0x27561c383af0711) (w 0x1d9a386c6d90e19 0x185c34f49d790c6 0x133c2d786a093b3 0x26064c0844293b7)) (q (w 0x1f3a4eec36b08e5 0x164435049df8ff6 0x278e429885093c3 0x11ba4f2c969109d) (w 0x21bc40949e789d2 0x1aca4f5c80913d3 0x41400749ed8ce6 0x27c6306844293df)))))) (q (q (q (q (q (w 0x21b23a9c7530455 0x26ce2f5886d9366 0x27ce2bd81f70445 0x20ec32786df10a9) (w 0x271a36fc5bf0bd6 0xf7c2ed49f5898e 0x27e61db85f893ef 0x27ee24583b50735)) (q (w 0x27f628b851907ba 0x153a4ffc5bd0d69 0x2192500c6e51026 0x274c494495d92ba) (w 0x280e42988649253 0x18ba502c95d0d19 0x47c2264a07891a 0xe6c00784cb0682))) (q (q (w 0x24a4216842f1413 0x283626589a29417 0x1132507c42d0736 0x240c1a0838b0762) (w 0x2846216842f0736 0x12dc2dd85fd0d89 0xd041a383770736 0x28465088451089e)) (q (w 0x284e08c8109001d 0x4444f74a119422 0x2260448164942b 0x113a50bc66d0d15) (w 0x27ee509845113f6 0x286611884910cfd 0x286e21589fb08e1 0x16e250ec11102d9)))) (q (q (q (w 0x124c2784a1f876e 0x124e0cb818f07ba 0x156402d83651421 0xd1c2a04a118aba) (w 0x19f633e862e9443 0x24a64948121141d 0x1f4c507c4d908bd 0x18d44944a238dca)) (q (w 0x16c1b28a0a9253 0x25444154a0b8c6a 0x1f5a512c5cd0726 0x28a64398a2790a6) (w 0x214c3ba4a2b88be 0x1acc175877590e6 0x28be42586ce945b 0x14ec2a082510b71))) (q (q (w 0x1c51787a89463 0x16443454a2f8726 0x28d6010820a9467 0x1a3248ac91509f9) (w 0xab416449139226 0x28e642587a8946f 0x1252511ca230f8d 0x1b944d44a3b8976)) (q (w 0x28ee0bc8a3a9353 0xbaa51ec5b30a75 0xab41754a3f8c16 0xc9419582329483) (w 0x290e0de8532864b 0xcd2522c9550d65 0xc560cb8191062a 0x3b219ac6d90dad))))) (q (q (q (q (w 0x17d450f46d78572 0x14f411285410496 0x14ba2fac2f5039e 0x1f24405843f0c12) (w 0x1fe427e46d98db6 0x1f6a50fc8771017 0x29263bc8a478ff6 0x51a525c0810715)) (q (w 0x42c4e04a4d81ce 0x293e170800f1383 0x5ba528c1bd0411 0x1a22529c44101aa) (w 0x18242214a558cda 0x2966322865e94af 0x14d24c5c98b0ecd 0x254c27f4a5b837a))) (q (q (w 0x297620e845e92a7 0x17e2489c91309fd 0x16ec52fc5ff0496 0x84c0fd4a618bf2) (w 0x2924177421384e2 0x4c415684651493 0x29961ab84d914c7 0x299e27981990925)) (q (w 0x1c62531ca63114d 0x18d445747198dc6 0x29ae1b488be94d3 0x22c2536c3f50a05) (w 0x18dc4534a6f86d2 0x29ce17a88a694e3 0x111453ac97f10c9 0x15042c883370d12)))) (q (q (q (w 0x18142204a778a7a 0x1b8443287cf0d1a 0x1da63b4876d0dba 0x1b443a7c74f0455) (w 0x1a3e7c0070d9e 0x242253cc6d10d9e 0x1f2c2204a7b862e 0xb2c432860d0dba)) (q (w 0x14ea3e5c7690d1a 0x288c2204a7d8c66 0xf9c2fc4a23883a 0x17fc1d985ba94ff) (w 0x1b40ab4a818bf6 0x2a163aa88329507 0x1112543c3a70d11 0x23d43a24a8981de))) (q (q (w 0x1d2637187488e8b 0x3a3bdc6e30ef5 0xb6c17088f58572 0x2a360fa82329517) (w 0x1dba547c0fb1359 0x164434446e38dc6 0x181c3b482ca9523 0x1a2453a84408ed3)) (q (w 0x110430286889527 0x2a5e3e3885f152b 0x8ca54cc7a90725 0x2a2c54dc3270646) (w 0x18143464a9d85ea 0x1b6c3e48861087e 0x20ee41e883a953f 0x189c16f4aa18fee))))))) (q (q (q (q (q (q (w 0x218c3884aa3938e 0x93416d47678ece 0x2a9e07d82cc954b 0x14f2075c0eb0579) (w 0x243c0ab4aa98b6a 0x25a4388490f85e2 0x1b2c36480069557 0x1b2e17a8a4e8d93)) (q (w 0x1d1a527c90b0ec9 0x10745074747907a 0x2abe5248462955b 0x2ac625080fb1445) (w 0x2ace2208aab02a5 0x173418e89891051 0xc1413683c70bbe 0x1a2447d86af048a))) (q (q (w 0x217c43984fd0d1a 0x1f5c37286dd0fe2 0x19b426c8a0f0fa6 0x1074250854706ae) (w 0x22f445883571562 0x7ea4c4c88b06d2 0x4b40ab4a9d953a 0x11040778a9c9563)) (q (w 0x118c3e986e50f8e 0x107402d83570262 0x83444d4a9d8c6e 0x13f40a881f50bc6) (w 0x1d0451184ff153a 0x298c3e986e50fe2 0x4c417786070d5e 0x1f6c370877903be)))) (q (q (q (w 0x1f5c36e887309b2 0x2a761ab841d141e 0x6645338a4d030d 0x246c0aa815701de) (w 0x7ec44d86cf04f6 0xca43d486cb0da2 0x125c24f84990726 0xad435785c5153a)) (q (w 0x248c177832f0c0e 0x16c0ef8a630262 0x1ae445c888b0c62 0x1f4c372870f09b2) (w 0x1de43eb86dd10e6 0x107450787db0dc2 0xd5c4c483691162 0x6f42a088b48d97))) (q (q (w 0x214c38946cf836a 0x1b7626c89528da3 0x262431886cb0cbd 0xbba365c5590c8a) (w 0xd9449446e1855a 0xd4c2a046e580b6 0x1ea626c84fe8e27 0x1b9636586e5115d)) (q (w 0x1b6e36d88610d11 0x2992430c0f702b1 0x1b94454888b03be 0x6f410546e58d96) (w 0x1b2c3728a6a9153 0x1b960ba81868d97 0x1c6a365ca0b0d95 0xd4c226471b90b6))))) (q (q (q (q (w 0xf7424884f09237 0x24a60ba80ec8923 0x229a3d4c7f10f51 0x1994365895385ee) (w 0x22b645685590c8a 0x199221bc4370c5d 0x21bc3a049898c6a 0x2936266844e9417)) (q (w 0x124a531c179030d 0x1de417781270346 0xab455687db0ff6 0x9e450888b1115e) (w 0x84c0fd822d04f6 0xda4332865f05f2 0x16c1ab864503be 0x22b436584f30ab2))) (q (q (w 0x2abc093849294cb 0x77c0fd827b04f2 0x235c156805b06ae 0x299c17c866694cf) (w 0x1b2c27985590c8a 0x232c46b841d115a 0x199e53286310c6a 0x199a533c2f90cd1)) (q (w 0x199e1b486cb0346 0x28540b3812705dd 0x68c3ed87fb0ef2 0x196c1b488d7155a) (w 0x18d446582ad0cce 0x77c4568a650c62 0x199e365805b06ae 0x28543edc1a302cd)))) (q (q (q (w 0x3bc0cc8166915b 0x2abc0938a230dba 0x1284156835703be 0x22a2511c65b083a) (w 0x1dc444f886f0e82 0x24dc02f82ef0106 0x68c456816d024e 0x77c51188cf142a)) (q (w 0x18cc33386cb00b6 0xda453482ad0cb6 0x1dc62c986888cb7 0x9ec13c81a3032d) (w 0x16c33282f903f6 0x156432284d11153 0x266a456c65b0d96 0x11a450c862f01d6))) (q (q (w 0x8c413d82791152 0x16c33282f903f6 0x3ae45882bf0d02 0xf1c1368a850b99) (w 0x23ec12285df0632 0x1a2434684fd0d5e 0x214c42f87f110e6 0x2ab43e987d710de)) (q (w 0x3ac234c4a10cda 0xd5c3228547115a 0x196c365855b0ab2 0x286c45740eb8cce) (w 0x123c4fd88ae8fa7 0x13cc02d87d309e2 0xbe44c447d387ba 0x19143e988a88faf)))))) (q (q (q (q (q (w 0x3ac32d86cb0ab2 0x1f4e215847081d7 0x84c0fd822d1421 0x16c322898905f2) (w 0x196c36584f30ab2 0x5e433f84369153 0x4fc09c8195057a 0x7ec118827b04f2)) (q (w 0xafc34082f902ba 0x9e626c846882bb 0x1914454815d0cc9 0x1b2c2ad855900b6) (w 0x576075865b0cce 0xaf417c823103f5 0x123c09c862f0cca 0x11ac1ee849109e2))) (q (q (w 0x1914075815d00b6 0x1b2c279855b0ab2 0x1a2a075c65b057e 0x1faa0aec59b0636) (w 0xcb221bc39312a2 0x9ec05743138626 0x11ae046816c88d3 0x18dc332448f85f2)) (q (w 0x229a278c2f70923 0x156432284f101d6 0x21b42f440eb8d96 0x256c457455b8d5e) (w 0x29bc13c88a68cb7 0x196c1ab854709e2 0x19142ac86cb01d6 0x13a428840eb8cce)))) (q (q (q (w 0x196e53a843e8ab3 0x14c2333c7490411 0x1b2e166867f8c16 0x1e3c429876f101a) (w 0xb323b7c86b10ca 0x14c429a860b087a 0x217c3b288090d12 0x153a454c593037a)) (q (w 0x332456c4630c12 0x16fc3574951814a 0x26ce4d986ae9337 0x198a4fdc85310e5) (w 0x14842b24a118c6a 0x203250cc6450ad6 0x11b250dc68b1406 0x138c2364a2389ce))) (q (q (w 0x10cc2394a658862 0x29ae301868894d3 0x253647e894d0881 0x1a2c4ccc9991025) (w 0x29be28e85930aa2 0xb623c9c85d0f25 0x8be11782b703b6 0x176253ac1b505ad)) (q (w 0x172c4de4a8587be 0x18242a94a9d8b92 0x17a44da854e956b 0x2ade2bb8664936b) (w 0x17a441cc8531071 0x2ae62c98551102e 0x2aee33685bf14dd 0x2ae628e85bf1571))))) (q (q (q (q (w 0x17a255ec5bf0a9d 0x180c2a74abf8b7e 0x2b0e20385189583 0x214c4064ac58986) (w 0x2b1e2c8869c901b 0x26ca4fdc9fb102d 0x20f440c49b38cda 0x2b2627485169033)) (q (w 0x2b2e27184b50a25 0x2872409ca0b1025 0x164c3454a0b810a 0x203e41e880e959b) (w 0x2b3e0b5802502cd 0x15ac568c6330cc9 0x15c43344ad38c8a 0xd5c2b24ad58d7e))) (q (q (w 0x280c4284ad783be 0x19b4501c64d0d1a 0x2ad655a846295b3 0x118456dc90b1099) (w 0x2b7e20e8add8c9a 0x23ea570c4c70d3d 0x27942204ae39296 0x2b9620e89e58c9a)) (q (w 0x1592573c5a90d39 0x2b6c3264ae980a2 0x185431582d895b7 0x15fc20985fe95d7) (w 0xcd619a800695db 0x1542577c0a10199 0x20dc3e44af18a3a 0x20de1b683888f93)))) (q (q (q (w 0x2142552caa505b9 0xc5c53a48399072 0x29d628e855290a3 0x2bce2c8866b0d45) (w 0xe221f2c0a707c9 0x31257ac4130ae6 0x1ad2062c04f00aa 0x214c40b4af793f6)) (q (w 0x214e25f844e902f 0x253257cc5210abd 0xce4517494d883a 0xa4c45c4afb8676) (w 0x2bd257fc87b15fb 0x28e43ca4af586da 0x150a51cc33f0726 0x76a580c69b0c46))) (q (q (w 0x11a2581c02b049e 0x191c4ad405580aa 0x2c1635f899c88d3 0x28824f9c07d13e5) (w 0x18e45544a218c7e 0x1c4e31f87129553 0x253a55bc645156d 0x18e4580494f8c96)) (q (w 0xf3626f83cc9603 0x17d2139c27504e5 0x1b5400345f58c6e 0x1b3636680068dab) (w 0x122003c6d3000d 0x1bf406f40498dce 0x1b9e37f80de8da7 0x8aa06fc70101bd)))))))) (q (q (q (q (q (q (q (w 0x1d3411546fd8e96 0x8ae3a8822a8dff 0x9ba380c75704dd 0x1df4187426f8eb2) (w 0x1d363bf830e8e97 0xe4a187c781061d 0x1e9c1c947518f4a 0x1d663d583928eaf)) (q (w 0xe4a3bec7ad0725 0x1ec41d643938f5e 0xf563d983d4875b 0x10a23bfc7c30851) (w 0x1f0421447818f7e 0x1e9e3e284288f4b 0x1222214c7bd0851 0x1f8c24447ab8fbe))) (q (q (w 0x12263f084888f5b 0x147a3d7c8030a3d 0x200428f47b1900e 0x1ef6402851e8f67) (w 0x183a28fc7ff0a3d 0x212430747bf908a 0x183e423860e8f83 0x1d2a369c86f0da5)) (q (w 0x21bc3d5474b90de 0x1d36431874c8f57 0x1c023dfc8630f7d 0x1fec38b4701907a) (w 0x1b9e3fd86e68e2f 0xf521d6c7fb0759 0x1fec3d643d58ff6 0x1bee3c786fa8f5b)))) (q (q (q (w 0x37a024c78f0091 0x1e3c13740df8f1e 0xc3e3c7830e84df 0x20a239bc85b0e6d) (w 0x216c37e478f90b6 0x1d4642d87508dfb 0x147a214c85b0851 0x2174397451f90b6)) (q (w 0x1f0e42e88208e5f 0x1bfa366c85d0d99 0x21743ab46ff90ba 0x1ece42e87b28eaf) (w 0x1c12375c84b0dd5 0x212c39847059096 0x1cee425873a8e63 0x1e7a3cac84b0f29))) (q (q (w 0x212c3c0479f9096 0x1ebe42587ae8f03 0x1bc23cbc82f0f2d 0x20bc3b046f1905e) (w 0x1e41780068ec3 0x1d62115c82f0455 0x1fbc3794759905e 0x1be63f786f88de7)) (q (w 0x1ca2390c7ef0e41 0x1fbc3cc47298fde 0x1e863f787a08f33 0x1fb23dcc7ef0f71) (w 0x1fbc36a47c58fde 0x1df63f7877c8dab 0x1cd23bfc7ef0efd 0x1e3439147358f1a))))) (q (q (q (q (w 0x1c263c687088e47 0x1caa3c5c78d0f15 0x1e343b1472b8f1a 0x17d62c285f48ec7) (w 0xb22365c1bd0d95 0x2bd23c6c1bd138a 0xd2400747df80f6 0x11343f1c42f0fc3)) (q (w 0x1fb631d84bf089e 0x104c2bf83470715 0x1fee01381da8fdf 0x1e323ffc2dd154a) (w 0xb223c6c9d7120a 0x1b8c406867f8cfe 0x164c345886b10ca 0x1dec1764801837a))) (q (q (w 0x1a7a402c8791007 0x1894403c5b704aa 0x18ec227844d076e 0x772410c4bf1256) (w 0x15ec4f98221048e 0x261c165482983ee 0x20f6156882f8c9e 0x21160e782b905b9)) (q (w 0x211e209858d0711 0x14cc11d83a71379 0x201c34d48498a62 0x212e49188fc900f) (w 0x14c241cc8390bd9 0x21763b5885b901e 0x6f440082c90c06 0xcdc22948638b26)))) (q (q (q (w 0x2004303886290df 0x218e15582ec9003 0xadc4c3c02d05b1 0x1e4419e422f845e) (w 0x2c1e581818a938b 0x24144888a6b0a61 0x108420f8a2e94d7 0x2c2e12885b69613)) (q (w 0x2722586c4d108ed 0x92e350869f0496 0x1f3a3b4c7690f95 0xb6a0f4c1e303d2) (w 0x33a117c2b7045e 0x6d4581820f00be 0x4a453c47cb83fe 0x182c1598848961f))) (q (q (w 0x16fc0f385509623 0x6e43a94b138a3a 0xccc17483310412 0x27b626a89ec962b) (w 0x2c5e1f483ef0725 0x13e458b86730f55 0x1aa43df47ab89f6 0x1eac2f685eb0a52)) (q (w 0x1d4c36a80d501b2 0xaac17683310eaa 0x6fc0f281e105be 0x83c10681b50372) (w 0x35607781510296 0x1eae10682e902a9 0x11f424082b50da5 0x53c27e83930daa)))))) (q (q (q (q (q (w 0x1d543a9806b00ca 0x120619887ab0d5a 0x1aba06dc0db02e1 0x2c6658b86d38ce6) (w 0x1a8a58dc4f90bc6 0x25c16f85b70c4e 0x2c760c58b03012a 0x16542f34b1f8c7a)) (q (w 0x1354356877d1643 0x1d4c58d84fd09b6 0x212258dc3310eaa 0xacc10086b309b6) (w 0xbb417886070c16 0x2c7c24b8b1b13da 0x17740ff80ef0296 0x1ad2591c2910516))) (q (q (w 0xbc22f1c4f90bc6 0x1b4a592c155040a 0x79c57846d389aa 0x55c174820c964f) (w 0x2cae0948a2e9653 0x140a596c2b30f9d 0x1102597c5eb0d5a 0x13ec1f483ef1612)) (q (w 0x16542e284809663 0x2cc42f685eb0b2e 0x3543d5806b00ca 0x1eb206ac9690666) (w 0x2c5c20f867314a6 0x120611587550e3e 0x1ac03281511661 0x1aa43de87be94a7)))) (q (q (q (w 0x3cc2f48b090daa 0x9040f381e505c6 0x83c10687ab003a 0xfa41f7848114a6) (w 0xcc419984fb09f2 0x7e402e4b3192d2 0x2840a283730466 0x1eac007823500be)) (q (w 0x3bc08e810b0eaa 0x1a8c58f83930cf6 0x13f424b849f0932 0x16fc2e286ad11c2) (w 0x2cc42f685eb0b22 0x17740ff80d510fe 0xccc0cd81990c7a 0x1d2441d87f90662))) (q (q (w 0x215c42a877b0e32 0x17642c884f109a 0x6fc0f280f30f9d 0x83c10687ab0372) (w 0x13b42188a3a81ab 0x50c07642358cf2 0x5d415c80ed8866 0x5ec06247ab8216)) (q (w 0x1d2438c8b28818b 0x4a436a8b1482f7 0x5ec0a9806b00ca 0x2104597487f8e32) (w 0xbb20bdc17b0ffa 0x181c51dc4410296 0x13ec27c86b311fe 0x52c43182de962b))))) (q (q (q (q (w 0x1654517486381de 0x20942d34b29837e 0xe9c2224b2f8efa 0x2ca4597849f1663) (w 0x79443181550252 0x83c10681b50482 0x1102431c63d0d02 0x181c30686b309ee)) (q (w 0x218c0a7815105da 0x2c542f685eb0b8a 0x25a4498883b13da 0x21543bd87190e92) (w 0x195c42c884f109a 0x3cc096833490c7 0x2c560ac815701f2 0x2ca609480f302a5))) (q (q (w 0x2cce03580650669 0xe4a59acb29162a 0x1414281849f09b6 0x2ce659a8b37962e) (w 0x1c6449887f913da 0x195c42c884d10ae 0x27b44aa84fe9677 0xe4a59ec49909aa)) (q (w 0x17b42f585950b8a 0x2ce458b87f71076 0x4a417647f7966a 0x7843aa83350566) (w 0x8340df81b903ca 0xad41764b3f841e 0x2cfa5a1c1291683 0x2cdc3a38b431666)))) (q (q (q (w 0x1c54368890d0fea 0x1b4659e87f70e1e 0x2cea3fac74710a9 0x126421f47f790c6) (w 0x126426a84fe90c7 0x17b424b89e09667 0xeec2db4b3b8a0a 0x24c447f8440967b)) (q (w 0x13fc3f987f112d2 0x195c02e87f6967f 0x1714584844280bb 0x17b42f585950a5a) (w 0x54032815114a6 0x22c23fbc209041a 0x2ccc58b405d80ba 0x1b1c02e8b3b166a))) (q (q (w 0x215438c87f91076 0x13cc32b885910ae 0x2cda02ec8af0bba 0x17445d46579666) (w 0x294e003870680bb 0x133459bc121089d 0x2d162158b3b8c7a 0x11c45a3c145001d)) (q (w 0x2d2e31082b91693 0xb7c3e5824703b5 0xd2427f84d11696 0x7fc2278451092e) (w 0x1fe442c87490856 0x6fc19e4b4b90ae 0x12b25a6c52f0a62 0x11ec5a7c7510fca))))))) (q (q (q (q (q (q (w 0x1765a2805c96a3 0x154a5a9c1a510f5 0x22c25aac51d03ce 0xd9c1c1405d80ba) (w 0x2d66264898e96af 0x13bc5adc4ed0735 0x2af628e8abc96bb 0x178a02ec32900b9)) (q (w 0x1aba5afc4fb1636 0xe4c2e285e715e6 0x125c24f849909ee 0x2d7c1988b1b0eaa) (w 0x2c6e30382ea95e7 0xbc417682011621 0x134426d8477024e 0x213c48288590ef6))) (q (q (w 0x19d424f89bc9623 0x1ad435984fd0b8a 0x49c2384b6193da 0xda44408b23164a) (w 0x1dec14582931622 0x213c48288590e32 0x215441d88570ff2 0x27b44f48b130332)) (q (w 0x134432a884d1262 0x11140968afa9623 0x19244408b23164a 0x2d8427b84db1622) (w 0x2d7c5798b4313da 0x1dec148828b0c7a 0x24c448288590e32 0x215441d88570ff2)))) (q (q (q (w 0x664149884f12d2 0x195442689e91626 0x2bee0f283349103 0xcec0a5839305e2) (w 0x136c21f84410672 0x2d0c4f68b6109ee 0x22045af8af30836 0x1dec148828b0c7a)) (q (w 0x215c3fc884d1262 0x213c4b488551076 0x1202440c65510b2 0x13ec2f184f90662) (w 0x169c2e285e68903 0x209c24f84990726 0x2d7e0f282ee9623 0x3cc0a5860d14f2))) (q (q (w 0xe9c222843f01f2 0x136c356877d0bce 0x1d3c58884fd09aa 0x1dec19887550ea6) (w 0x215c3fc884f12d2 0x195442a883b10b2 0x3e40f28b2c9623 0x2d0c59282f105da)) (q (w 0x23843248470964b 0x183420d82eb03ce 0x2c94093814b0882 0x2c445b084d109ee) (w 0xa2c34088810902 0x24c438c877b0522 0x25a442b87f9109a 0x220632a8859109e))))) (q (q (q (q (w 0x2c460498081019d 0x258a577c07715dd 0x2c22596c0770142 0x110422283390676) (w 0x13dc26d8b63825a 0x2bcc5918b61164a 0xa44145863d0902 0x241442c87190ef6)) (q (w 0x215c3fc884d1262 0x213c4b488551076 0x233c43e81990caa 0x22bc02e82931102) (w 0xfbc282405d8652 0x216438c8b388903 0x195442b87f91666 0x2c3a02ec05d115e))) (q (q (w 0x2c3e1778881825a 0xb9415a810302a9 0x1c1410581bf161e 0x1745a288b085cb) (w 0x1c160a2899480bb 0x295202ec05d1175 0x52c5b149958942 0x2d8459284f709b6)) (q (w 0x178e2f182910516 0x2b32591c5930a5d 0x164c4ca4b398cda 0x244445e88b5115e) (w 0xc724cac655109e 0xc245b1c6fd0f06 0x164c2508a6a96cb 0x17602e899496cf)))) (q (q (q (w 0x195e38c8b350cad 0x26563478b650d11 0x2d962158643166d 0x1df43a983050d61) (w 0x27760a289dc96d3 0x1eac2288349001e 0x2dae21586430242 0xe6c5b6c4ef08dd)) (q (w 0xd24007814506d6 0x113c22884b90996 0x190c09087ab0856 0x2dc6338868c96df) (w 0x113a02ecb6f00b9 0x1744584b6f8c5a 0x2bbe577800e80bb 0x17445d4b739622))) (q (q (w 0x2dd625c839a80bb 0x24ea5bbc91114a9 0x164c52a493b8c86 0x2dee18082d696f3) (w 0x2d1a5bec1b501de 0xcc437f4b478286 0x1dec14c8b250eba 0x1ac2592c23b0e32)) (q (w 0x2c925bfc25f04c6 0x1d5c19c84450296 0x25a45bf82990eba 0x28ea5c0c19b0476) (w 0x13f430386050d56 0x136c26a8b809477 0x25a43bd84fd1476 0x97c13186b49477)))))) (q (q (q (q (q (w 0x209c3b182991703 0x28ec1d184f90b4a 0x2134498884f10b2 0x8ec32a88570ff2) (w 0x1eac5774a3b8336 0x21ec577c4171622 0x10c3644b839172 0x3cc29681570416)) (q (w 0x110421f806d01f2 0x1d443dc841f07f2 0xf142d2881f104a 0x28ec28284ff0746) (w 0x21643a487190476 0x215c3fc884f12d2 0x6645c147b98caa 0x2cd41c94a3b8336))) (q (q (w 0x2e1659a87ba9707 0x2e1e42c87191705 0x1940ab80430415 0x1d2a5c4c7490e32) (w 0x82c190875305d2 0x1b4147828902ae 0x1b543c387bb07f2 0x182c5c48007066a)) (q (w 0x3cc5bd81b50a62 0x121c242844101de 0x5241948b87083e 0x1c6442681ff057e) (w 0x24144b488590e92 0x1ee436c833b0672 0x141427f83c5109e 0x1fe402e82871476)))) (q (q (q (w 0x2212242c65510ae 0x121e0cc819b15de 0x13fc1e28b331705 0x121447684870a0a) (w 0x1743dc86d90672 0x1fe442c8719050e 0x121632a884f10ae 0xa642d287c30eb9)) (q (w 0x1ee611d83a30f0f 0x1eee3a8881f0b49 0x22ba3e1c06b0415 0x121c4764885968a) (w 0x8ec3dd4487910a 0x97458d8b7e91db 0x17343574aef84be 0x2e0e301851d1637))) (q (q (w 0xa645c5c6fd0eb5 0x2e3e00f8534971b 0x1214143805d090d 0x2e4619882ea890f) (w 0x2e4e1fc87570f69 0x14d4305820105d5 0x241442c877b0a5e 0xcc45c64b95909e)) (q (w 0x19241b4846c972f 0x169611d85a49733 0x1e6a5c8c2b31721 0x2e6e00f833d066a) (w 0x2e6c29a81bf145d 0x213c482812d0f76 0x5640ab84d501a6 0x2e76036828f07e2))))) (q (q (q (q (w 0x8dc5bf8b971729 0xe8c29785350c06 0x213c4828b93073e 0x2e7432a884d1262) (w 0x195442c871909aa 0x8141774b93878a 0x2e5638c877b02ae 0x2e4a5cbc01f02b1)) (q (w 0x13fc282848500ba 0x195442b87f9090e 0x121e2e686b0890b 0x167c14c87630725) (w 0x136c3448b7f0472 0x1d8e3368ad909aa 0x2e4e12f825d05e1 0xbaa3b1c9110ec5))) (q (q (w 0x66c3b14b9d84be 0x1954427884d1262 0x14141e28b86973f 0x167c26a88570ff2) (w 0x213c488866d0d12 0x14743df4b878caa 0x26f45b482b30b9a 0x1d643d2877d1062)) (q (w 0x1b40ac815701a6 0x8e42cf8b870ec6 0x2b6426a868916fe 0x216438c805d0cda) (w 0x213c488884d1262 0x215c3fc8505078a 0x8e434747638caa 0xce436c4b698b42)))) (q (q (q (w 0x294c0814b878b3e 0x1745cf876294a7 0xc145c64763890a 0x24c456c8ae31702) (w 0x13fc0cd8655109a 0x1fe42428b690ec6 0x195442788571222 0x1142a9448580ba)) (q (w 0x98c12e8af08ec7 0x1ac07c815896d3 0x14c44078854973f 0x2c225d0c51d0ca6) (w 0x2e8e22084450672 0xcd25cbc06b172d 0x6fc0ac815701a6 0x10c3b14ba5840e))) (q (q (w 0x2e9e38c88588ec7 0x81c30587b90a61 0x1dec0ab8b951726 0xe7c19e4ba98e32) (w 0x2eb61d185a49757 0x2e3a5d7c51d0a5d 0x2e943e14b8f837e 0x1f0e40f88270d92)) (q (w 0x2ec61d283a90a69 0x29e43f380f30959 0x10a25d9ca990eb2 0x10ee21d847d01b2) (w 0x2dea3c3c23b0f0d 0x4a43664bb58652 0x55c3ae8bb7825a 0x8dc10381bf0532))))))))) (q (q (q (q (q (q (q (q (w 0x2e5c5958b949773 0x23b429885350c16 0x23b638c8b891762 0x27c05e83ab0121) (w 0x1b3436486f50dda 0x2ee40ab812d0252 0x23b411b8207037e 0x13dc27a847b09b6)) (q (w 0x14ba1d5c6fb0e32 0xb94305843d164a 0x1dec0aa82f105de 0x80410387490e32) (w 0x2edc11b82990ebe 0x8dc0df82990eba 0x20ac3c9833c85cb 0x1e5c19e46ed8b9a))) (q (q (w 0x1bb41c884ad0fce 0x8140aa8b8f087a 0xba410546ed85de 0x1acc35786ed029e) (w 0x14c429a860b0c06 0xb945d887871742 0x24143a487190336 0x21344988aef109e)) (q (w 0xb9632a88590ef6 0x1abc41683c70b99 0x4a43018b9714f2 0x2e8429885351712) (w 0x1c643dc8bb91752 0x24c4577884f120a 0x195442c877b109a 0x2d3421e852e8ddb)))) (q (q (q (w 0x20cc5d68b830ebf 0x8045d287c30f36 0x241442c87490e32 0x19544268931109e) (w 0xba44f647878742 0x4a43c3820b11da 0xfac0ab8159025a 0xb9428186ed00da)) (q (w 0x17415f8aef0756 0x1d2438c877b090a 0x24c4427890510b2 0x195442b87f9109a) (w 0xeae33a86b285cb 0x22ba376c43d1735 0xea4297478796ca 0x1ee65d386548f27))) (q (q (w 0x157a3e1c63d1545 0x14743b148ed86d2 0x10ec06e81549547 0x1a2c29487bf0852) (w 0x1d6c5c6830b060a 0x66c27b829915c6 0x216438c849b0942 0x19b45bf884f1222)) (q (w 0x8dc32a884d1262 0x13d41f58b1a8617 0x1d840488299017a 0x1c0c383878f0de2) (w 0x294c081803f1546 0xc2c0ab815901a6 0x128411b8207037e 0x216437d87190946))))) (q (q (q (q (w 0x24c43368b7f13d2 0x1aba081c655109a 0x81e26d8503078e 0xc2e2d082390d15) (w 0x13dc5c6833115c5 0x10a63368b7f0336 0x55c0f382e9090d 0x20ac14c806d0416)) (q (w 0x81c3a887570eb6 0x128c15f81030852 0x21643a487190936 0x24c45bf88570ff2) (w 0x2444336830b109a 0x3a081c655109e 0x40c17244298062 0x2ac2081c05d090a))) (q (q (w 0x40c45a42e580ca 0x10ee00e820a8207 0x37607980dd0881 0x12160df806b041d) (w 0xbba243c42b12e9 0x1ee40a946f18406 0x83a3c7c0ef0e0f 0x1e1a3dcc6550fea)) (q (w 0x2df410747f5892e 0x1d7c43f4aa382b2 0x1a8c1e385910d6a 0x136c33586030a06) (w 0xca454c8791040e 0x22f431e8a790d92 0x24c44278905092e 0xb9442b87f9109a)))) (q (q (q (w 0x194c42c87490e32 0x216438c8b9f1652 0x128424f84990ca6 0x2dea3afc1030fea) (w 0x17dc1c2487f960e 0x9c404b824b06aa 0x105c4b180c7019a 0x2840a2807706d6)) (q (w 0xca443f811d001e 0x21ec45e87ab0c7a 0x66c0cc81491172 0x1fd421c84a10497) (w 0x1740ff84970ebe 0x1d7e268846e8bef 0x52438c87491545 0xc5c56c47f583fe))) (q (q (w 0xe8c36c47f58fea 0xd5c3af46d9873e 0x2e141fc475f824e 0x13fc36c83c500da) (w 0x213c42b87f90a0a 0x258e32a88590e32 0x2441fc809f0175 0x1bbc37b87b703c2)) (q (w 0x3740dc804314f2 0x2e7c0ab820f041a 0x13fc36c83c512c6 0x1bec4b487f90a0a) (w 0x213c42b87190e92 0x40c02e865510b2 0x3763c380bb8bee 0x55400781271659)))))) (q (q (q (q (q (w 0xfe63d580ef023a 0xc7436cc30505d9 0x1a3453c82450f0a 0x183430284210d12) (w 0x1940a8814f0882 0x1a3a0a7c485057e 0x2dec18b8a9f0a5a 0x8340da81df07f2)) (q (w 0x25a4488814f041e 0x213c3bd87190e92 0x524125865510b2 0x66c43d843903fe) (w 0xbb418280d48497 0x111454f860d0296 0x7844ca852d087e 0x24444b487190ef6))) (q (q (w 0x83c0dc820d109e 0x35632a88590e92 0x17406e824b0f0d 0x2d2a06ec5f70206) (w 0x2b640d28121062e 0x40c457887b0c86 0x215c3fc850507ce 0x92e03685f70caa)) (q (w 0x92c32a87f510b1 0x11ba125c5f70206 0xe6c49d8363168e 0x22f421584c9096e) (w 0x1fe427f84d1115e 0x17dc06e865510ae 0x19d4358424b8496 0x194c40c885487f3)))) (q (q (q (w 0x2ee05d824a890b 0x352125cb1106a9 0xa7c11940d5829e 0x2dec3e58247029f) (w 0x2b642028317045e 0x12e426588bd0736 0x7fc32184cd0242 0x1dec15f80d48ddf)) (q (w 0x24444b488590e92 0x8ca06ac655109e 0xca4152829f045e 0x35445e863d1476) (w 0x1d2418086ef115e 0x7fc0a4865510b2 0x66406e85f70206 0x66c43d805d1172))) (q (q (w 0x168a02ec8b50176 0x22c205dc77d104a 0x164453f405d80ba 0x107c21f40d58b7a) (w 0x40e33d86a281bb 0x2c9a02ec05d1175 0x204c105422f95ee 0xcd41af81bf0aa6)) (q (w 0x79c28e8129025a 0x17de3568b26853f 0x1c3c48689e905e2 0xa7a377c1e702ae) (w 0xa7e54c83930f3e 0x147459383cb0aa5 0x8ec298478783ce 0x1f2e2158b988f6f))))) (q (q (q (q (w 0xd7a3fac5bd0d5d 0x2cd43c385530f46 0x1ff43f8871913d2 0x3224b1c1e70a3a) (w 0xb92064c0cf031a 0x6363fe89630e32 0x26561fe84090735 0x244a51dc3c509fd)) (q (w 0x1dec40e4a7f8cda 0x136c26a877c953f 0x136c26a8a989547 0x218e20f88629563) (w 0x1f0a4d4c9a90e81 0xca44ed4af78652 0x128427f49db8d72 0x127c1f88504960f))) (q (q (w 0x4b414f89631637 0x13fc26d84d50dde 0xd8c1cd429f831a 0xb7c58181828ddf) (w 0x258e59d86c48307 0x24ea592c10f001d 0xd141c54b298856 0x13bc2364b2b8816)) (q (w 0xadc16f4b2d86c6 0x2d2e03b8388966b 0xe6c1b183ff0711 0x47458f84cf169b) (w 0xe1a58fc3290102 0x1dc5b2c9d506aa 0x2df60a1800e96f7 0xe225b5c64716d5)))) (q (q (q (w 0x7ea5c1c4170102 0x2e162b2855f04fa 0xc454d8b350465 0x33c1c580a5054a) (w 0x20408e8093018e 0x2cd643d8b53082e 0x13cc36287ab001e 0x2d4c11a8b1e9713)) (q (w 0x2045954b1f90f6 0x7fc58f800e9657 0x18dc5c486b90f56 0x105c1c44b898cba) (w 0x1dc43d4b8f80ee 0x2e24004836b16ca 0x2e2602e865d16d6 0x2e561c489d50831))) (q (q (w 0x2e565ca83d90711 0xe025cbc08f16c9 0xe025d0c3890052 0x10c42364ba586aa) (w 0xff42048b5d0736 0x7fc0a48b971742 0x128414f40b18162 0x22d445e88af116e)) (q (w 0x18a40278565053f 0x2c400489dd16ca 0xda414f40b180da 0x1b432386b90162) (w 0xfd40bd86d08163 0x1b445a88af1172 0x2e245b580b115fa 0x1142058c05d0cba))))))) (q (q (q (q (q (q (w 0x13cc4b1417b821e 0x191c31b86650b12 0xa7e02e80b10856 0x1b4627f896b0881) (w 0x8224b1c98705b5 0xec4351498783ce 0x195c40e4b898766 0x22e445b8b13031a)) (q (w 0xa7c0c6c8b5115e 0x2c433285890aee 0x2c602e86470c6e 0x2041a2840b0705) (w 0x2c4c4cc8688853f 0x22dc2c984a10cda 0x22d445e88af1172 0x197c2bb858916d6))) (q (q (w 0x17431b86470162 0x266618b8ac68caf 0x15dc32b8b450319 0x18dc058865f0b12) (w 0x17a2058c05d0c8e 0x6362988af10402 0x10cc00746579076 0x25564aa86ae958f)) (q (w 0x2e3c0074b6b89fe 0x2dec0074b839706 0x2e0c3628b45163e 0x1b125a2c7ab10f6) (w 0xdac0078b35163e 0x191c31b865f168a 0x13dc3444b1f8f56 0x2cd633685930d5e)))) (q (q (q (w 0xa2c1488af30bc5 0x22f444283290fee 0x1fe441a8875166a 0x1c643a489691222) (w 0x206c4f488190ef6 0x2c4c0f3881d102a 0x15dc45c88b70b7e 0x13cc45a8b1f0b12)) (q (w 0x2c40cd863703fe 0x294065405d80ba 0x48454d82da8163 0x17602e88b08bc7) (w 0x6323fbc2b905bd 0x17620c6c51d0b7e 0x11c1af488587b6 0xcfc3cc882495e7))) (q (q (w 0x28ec2824b1f8b46 0x2cd60f782ee9477 0x1d4c3a786d51102 0x284049800e968b) (w 0x11125bdc0cd019e 0x215a5c1c33b01f2 0xd1c0ed4b8f8ff2 0x2ea608982da972f)) (q (w 0x13ac5dbc3fb0a2d 0x16fc336893c9773 0x64413f80ae9777 0x19b42ad41918326) (w 0x5fc063455b8b7e 0x2ef61ee837482ff 0x5b25dfc63508a1 0x1a6a08bc085022e))))) (q (q (q (q (w 0x12fc2264bc18d7a 0x2f162d4869a9787 0x2ba25e3c13f1305 0x16ac29f4ae9809e) (w 0x1fc448584609793 0x1ec0074bcb89fe 0x2f3e2c18ad0979b 0x2f460b3804d02d9)) (q (w 0xcfa5cbc349172d 0x13f25e9c6c90f22 0x14f25eac64d171e 0x23f25ebc5ad03a6) (w 0x106c5864bd99216 0x157c0758560961b 0x15ac2908a7c81d7 0x2f765cb844c97b7))) (q (q (w 0x3aa522ca4509fd 0x2f7e322856b0a42 0x1aba5f0c13108c1 0x25942a74be38b8a) (w 0x14745914be588ca 0x25964b285529647 0x179a5f3c3690701 0x21b62df899b10da)) (q (w 0x112a5f4c42b0895 0x27a44564beb868e 0x12fc35048ad9216 0x2fbe209860097db) (w 0x1ac2514ca291335 0x14742984bf193f6 0x134c2118bca97e7 0x252c3584bf58936)))) (q (q (q (w 0x104c28b4bf78cda 0x11ec241844097f3 0x2ff6098846297f7 0x264c21f4adb95b6) (w 0x2ffe486884c9327 0x300e1768c018ca2 0x301631985210c5d 0x113a603c2ad0595)) (q (w 0x18d4604c44b005e 0x1ddc40c85529817 0x28760418a1c981b 0x143a607c5bd17bd) (w 0xd242264c118826 0xd942af4c13823e 0x305e32488ec982b 0x592422c6411089))) (q (q (w 0x19242394c19810a 0x18fc1a384509837 0x307e12881d8983b 0xe1a4bac64912e9) (w 0x18ec4794c2186d2 0x2e965d08ba491e7 0x308e5f784130b5e 0x2882401c8030fb9)) (q (w 0xd1c29f4c258a42 0x30a631d8852984f 0xe1c1eb8b890735 0xbe41e94b898716) (w 0x62c01181649857 0x191c32f40238222 0x30be2018516985b 0x11c2618c6e31021)))))) (q (q (q (q (q (w 0x6a40444c338c8e 0x30de17b82da986b 0x296261cc7bf0ee5 0x1d0c1074c3b8aee) (w 0x214e3188852987b 0x30fe22783b508a1 0x31061b4857713a9 0x1efa61bc637186d)) (q (w 0x15c432f4c43855a 0x15ac52c4c458c8a 0x11b402c847094b3 0x312603d816a988f) (w 0x311a625c3b70b6d 0xe6a623c6470856 0x11cc23783d90862 0x15c323838913aa))) (q (q (w 0x1afc32f4c4d809e 0x16a429e4c4f8c8e 0x3136626856498a3 0x179a629c05708e5) (w 0xe22483c52f120e 0x69c2894c55910a 0x187c29b865e98af 0x17fa495c92b1786)) (q (w 0x18ec5ac4c59854e 0x29b262dc42b16b3 0x181c6014c5d8336 0xdc61b884769807) (w 0x11de31d81151499 0xd5462fc3fd0715 0x276631289d898c3 0x2f12631c4ef0e09)))) (q (q (q (w 0x13a43824bc58c72 0x319e203851098cb 0xb72634c5bf17ed 0x1132635c641039e) (w 0x31be08d8c6d868e 0x113a638c1b10a31 0x95c2dc4c73885e 0x31de2178c1c98eb)) (q (w 0x144263cc5210a81 0x18e45734c7b89d6 0x31f6046838895cf 0x144263fc0970311) (w 0x16e2640c4c5034e 0x12d424a4c8384aa 0x321e2bc8664990b 0x2e12644c43312e9))) (q (q (w 0x15dc1b48647189a 0x255e4ab86b4989b 0x1ffa645c5211899 0x4544e147ff811a) (w 0x25c0674c8d8c6a 0x2aac0aa4c8f8822 0x32461a383809557 0x2fa22fdc5d30bf5)) (q (w 0x10c42384c93868e 0x325e13b85da992b 0x18a42a08c1f0a75 0x104c1c54c1f8c2e) (w 0x326e0848c769933 0x198264ec6bd136d 0xb72330c6310d72 0x1a8a64fc11b0c86))))) (q (q (q (q (w 0x2340b54ca1892e 0x5a63ff81689947 0x882127c24f03b1 0x4c44bb47ff80fa) (w 0x329e49282ee994b 0x11bc2388373158d 0x9dc2ec4ac78c92 0x73c15b82d89953)) (q (w 0x32b61ac8aac9957 0x32be32286310cc9 0x26f2243c649090d 0x229a658c3310666) (w 0x32d607d8cb3938e 0x32de250866d122d 0xf92018c03103b1 0x19b45b543e587fe))) (q (q (w 0xc940814cb98942 0x3f419a41038466 0x101c1cd432581ea 0xbb265ec3fb1977) (w 0x242c4868131124a 0xc461888232997f 0x39607282d10579 0x324a15ec77b0fa1)) (q (w 0x4f44e542d18c7e 0x324e18d868c9397 0x263a660c43d180d 0x2d7c0e24cc3897a) (w 0x1d3c36a8731026a 0x9043474cc58ea6 0x24444eb831b0592 0x8b4118832c998f)))) (q (q (q (w 0xbbc02384628463 0x2164426877b1216 0xf0c1b0432d826a 0x332e40985509993) (w 0x2e9e3288ba702b1 0x14c2666c4d108c1 0x26142304ccf8b22 0x33460368158930b)) (q (w 0x2ffe3298bff05dd 0x3072524ca4908c1 0x14844764cd38856 0x33563ac87a491db) (w 0x26fe31b82f7137d 0x17aa66bc7750d61 0x3bc53b48419082 0x336e268899a99b3))) (q (q (w 0x327e4c48621193d 0x337633684d90d5d 0x14ea497c4a1125d 0x15c44c44cdf8766) (w 0x6c44d54ce18c8a 0x278618b89e099c7 0xef4672c2570b6d 0x33a6046816299cf)) (q (w 0x1202675c05f0415 0x136427e4481893e 0xc5c266869e99db 0x33c6371881c99df) (w 0x5924a8c29b12a1 0xf6428c4cf3811a 0x33de33987be99eb 0x283a256c3a10959)))))))) (q (q (q (q (q (q (q (w 0x33e610383c30c0a 0x33ee1d483a10bd9 0x197a67ec33717b5 0x3bc5264cff8b12) (w 0x34062508768949b 0x2902644c13b1911 0x10343004c019802 0x10ac4e64d038b5e)) (q (w 0x27ec4cd49cd899a 0x293631d8a4c9a0b 0x2eb263ac3bd18e9 0x18d44e145e58bca) (w 0x2eb62158c329387 0x2faa075c64501d5 0x191c4c14beb8c7e 0x30163228c049307))) (q (q (w 0x32aa619c577195d 0xbdc64f4cab8c82 0x2e1e2528b86993f 0x178a414c0091051) (w 0x6945bd45e38c86 0x308e35e8c2296f7 0x158e2b1861d0acd 0x2d922b3c07d1051)) (q (w 0x2682414c387005e 0x127c1c94caf837a 0x14745214d078932 0x48422a89c69487) (w 0x62a684c63b099a 0x1f3a673c6a119ce 0x97c18280d30ec6 0xbbc10482cd0592)))) (q (q (q (w 0x1dec3a486e31482 0xb22685c1e7055a 0x1b8c68582090472 0x342e0f382ad0e92) (w 0x2da413689a90411 0x1b524d4cb2703ce 0xbbc00f876301a6 0x241448682cd0a66)) (q (w 0xab43a1874113ae 0x2da60f381bd0a3a 0xab4371897d1a15 0x19bc21087c092fb) (w 0x17842d286d5067a 0x14c44248017074e 0xf44be88110a66 0x207c5b4820b0412))) (q (q (w 0x1e1c3a986fd0f32 0x26a428e81e70aa6 0x169659381bd055a 0x109e33b84270f81) (w 0x19c419e8b090f81 0xe9c54c87bb0f2a 0x1b2420f89c48f77 0x1eec33b84270f82)) (q (w 0xe9c2f0823b0b4a 0x25f440885330a62 0xf41048b270f0e 0x14740f385530416) (w 0x154e3d88842884f 0x253233bc1c30599 0x1eee44587878262 0x22dc1cd85cf01d5))))) (q (q (q (q (w 0xbbc4e381e70976 0x1ae415586270c56 0x297c3fd47c193b6 0xff41b285cf070a) (w 0x19e425d89c68ff7 0x212635c8958903f 0x162c33049598b12 0x271c30d89588cc3)) (q (w 0x13643dd49598d72 0x26a635c899c8f77 0x125c4d482f70f75 0x131c45984cd115e) (w 0x188c29e47bb92b2 0x1eec02e85a915ce 0xca431880ef05aa 0xbdc44582f51136))) (q (q (w 0x256426388b31352 0x30b445847bb8d72 0x197a52fc6b90c62 0x1ae43188ae70c36) (w 0x2c9c45b4b698652 0x1a442fc87fb0b7a 0xff445a889b0d72 0x76c0138b888d23)) (q (w 0xcdc348869d0b62 0x1f0416f8b69087e 0x1f643bd89691032 0x4c447e87dd0faa) (w 0x1eec52f84d9083a 0xbd444d83290c62 0x125c4d482f71116 0x131c45984cd115e)))) (q (q (q (w 0x207c4ed839b12b2 0x329a348c5890d72 0x14623ddc90d1216 0x30c429947c1882a) (w 0x248447e47fb859a 0xc1c175481f82a6 0x28fc2a84921860a 0x26a6131825f12b3)) (q (w 0x276e46d8b271141 0x2ea251fc13102a9 0x2e3c2824a5f85e6 0x48c5924b698c9a) (w 0xe4c24e843e964b 0xbba5c4c33517a6 0x10fa5c7c133056a 0x24444b484a5150e))) (q (q (w 0x1b2438180fe9753 0xbce1798ce89a17 0x59a674c237038d 0x2132686c13b020e) (w 0x343e098864f0f76 0x342a67accf50a25 0x34460988133026a 0x344e23e848309f9)) (q (w 0x345612e82690bd5 0x1b2a5f1c60517c5 0x8ec5974d17920a 0x1e9268cc5e70bd6) (w 0x94c18847a58906 0x26940c2818704fe 0x10c09b42538326 0x11ba09bc2ed05d6)))))) (q (q (q (q (q (w 0x2b1a13fc05700b6 0xbae00584e90286 0x14c41d385971379 0xda453243118a66) (w 0x137435749a58c92 0x300c3584d1b8ce6 0x34763d183609807 0x347e288849713c9)) (q (w 0x348626e84df1379 0x348e30a862908a5 0x349628183a109fd 0x231a424c6471091) (w 0xe1a463c8cb0d72 0x1cfc0f84d278692 0x1d643f34d298daa 0x309446844ad895a))) (q (q (w 0x15b447648cf919e 0x163c046822491db 0x94412385fc984b 0x34ae36486e8848f) (w 0x207a696c4df0d69 0x182c2a84d2f8262 0x1dec698c9e905de 0x34d642c884d1a67)) (q (w 0x172c1998cd71481 0x6f41664d3783da 0x88c013821c9a73 0x95c12a818a9a77) (w 0x2fdc1348a409a7b 0x129424e8cb1137a 0x179a69fc31b0632 0x17143578d41878a)))) (q (q (q (w 0x215441d884d1262 0x35160698d0a9a87 0x134e26b84d31531 0x1132131c2630b99) (w 0xe0a6a3c3490232 0x35261a4844d004a 0x352e156813105d9 0x144a6a6c57701d5)) (q (w 0x1e7c1b04d4f8982 0x199c42c4d519532 0x3840b646678c9e 0x79c5204d5382d6) (w 0x247e336891e9aab 0x19b42df8cd71a95 0x355e2bf853a99af 0x5526acc0fb02a9))) (q (q (w 0x191c5e74d5b8e32 0x357e2cd89bc9abb 0x20fa6b0c5830cd1 0x79c687480b9016) (w 0x343e1ab8abc907f 0xb2419882450b49 0x24344eb82ad1aaa 0x2414298874113d2)) (q (w 0x358e28e81bd0e86 0x1eec17886ad15e1 0x8343a0890d13d2 0x35960f3813100da) (w 0x8226b3c6ad05e1 0x35a60de81e71ac6 0x11926b5c1310f75 0x1b41064d6d8262))))) (q (q (q (q (w 0x347619a8d1c9adf 0x35c6177860d17f9 0xc629e80310a75 0x1efa6b9c4250f7d) (w 0x1aac3df4d758f5e 0x35e609984609aef 0x3a6bdc05703f5 0x1bfa017c02f01c6)) (q (w 0xbc2071c739047a 0x14c253aca7508ba 0x2d126bec23d048a 0x105c2fc4d7f8cee) (w 0x1c2e366870a9b03 0x2ad2037cd2b00dd 0x1d3a55ac35b026a 0x12743444d2b8e62))) (q (q (w 0x29d441f4d838cde 0x27a442c877b03ce 0x188416c483f909a 0x16c6294a758c22) (w 0x361602d81fc98a7 0x2bc26c3c5c31379 0x1692409ca511026 0xc640de8bf313d6)) (q (w 0x27ae2c988010636 0x2a7223bc61f08ed 0x6d41674d898936 0x2fcc10085509b17) (w 0x195a6c6c905102e 0x219443389e9101a 0x26f232bc51d10be 0x2c4a6c7c5970b2a)))) (q (q (q (w 0x24944024d9193d2 0x28ac4cd48059246 0x4fc5678ac69247 0x6f416449258356) (w 0x3dc0788b449457 0x364e440874e959f 0x1e9a6b6c4d91ad9 0xabc16447a7866a)) (q (w 0x136c2e486ae9b2b 0x366626085589b2f 0x14ca6cdc0f302a9 0xe4a6cec1bf0676) (w 0x22040a94d9f89be 0xf0c5f1845e9b43 0x23b632488ec9b47 0x15526d2c4a50d11))) (q (q (w 0x1b41fb4da783ce 0xf142e285ea87ef 0x1d3c0f28a789b53 0x36b619883f89b57) (w 0x36be337847b0d11 0x36c6095812f0669 0x36ce33883190d15 0x266a6dac2391379)) (q (w 0x8ec2f34db78cda 0x1bac3a74db98bd6 0x36f611e8dbb80e2 0x1d663ac87e70955) (w 0xec6b84dbf89be 0x5ca6b8c131007a 0x1bfc39c430d861a 0x1a241d085e69b83))))))) (q (q (q (q (q (q (w 0x20ec42789110b32 0x37040f84dc390aa 0x2ea620e8ba89b83 0xbca48dc11f1235) (w 0x180c2a842f38226 0x371e2df899b1b8b 0x372637e8783063d 0x1bf26e5c13514f1)) (q (w 0x373618f87830666 0x6f428e897d0415 0x373e0ee821e92fb 0x5526e8c0fd14f1) (w 0x8326e9c065025e 0xd8401e8dd5808e 0x37660228d449baf 0x242c20e8adf08be))) (q (q (w 0x83a6edc653109a 0xcd20dfc013037e 0xd6c2314ddd826a 0x3726efcdb1066a) (w 0xca457040dd88f6 0x1e4c21f4ae18d7a 0x131c57b47938672 0xf2c4bc4af78d7a)) (q (w 0x378e26f845f1bc3 0x37826f2c3910955 0x1946ea4de18792 0x37566d8833508c6) (w 0x98c3c986030d61 0x24144b488330726 0x379e4268931109e 0x20ac30587930ead)))) (q (q (q (w 0xfe433a85cd0e9a 0x379c391875502e2 0x24c4427890512d2 0x1684345474d909a) (w 0x37a619c843e9bcf 0x37ae0f38b8f145d 0xe9419d8d711aa2 0x11042218a3f17f6)) (q (w 0x25a442c87190ef6 0x10745fe83c9109e 0x2134485813111fa 0xf2468e4ded8ca6) (w 0xe6a6f7c0f301f2 0x37ce25a8df1898a 0x5526fac3c90ea1 0x11c1054df780ca))) (q (q (w 0x4bc03284631bf3 0x27a42fb883e9bf7 0x2134485813111fa 0x1e4c69045f78ca6) (w 0xacc10681b904be 0x1946fd82f10c16 0x17dc6f781e5065a 0x25a442c87490ef6)) (q (w 0x2ff46f6884f120a 0x242c09888fd083a 0x1b9a2fbc653109a 0xcd45a182b5061a) (w 0xcec6b883930e46 0x110c51f8bfb074a 0x10745fe83c90882 0x379a186c13111fa))))) (q (q (q (q (w 0x1b9e26e8cb11afa 0x2dea2fbc5f71135 0x2f4a41fc00f00ee 0x4c456f412b8256) (w 0x37be33586ae9bcf 0x1ac51c4dfd8d46 0x4c423181550792 0x11042218bfb074a)) (q (w 0x216438c85f7083a 0x2134485884f12d2 0x37ea6ffcde70ca6 0x1cd46ea833519d2) (w 0x1054139883e8e6b 0x27400782330736 0x74c15b82b902f2 0xb6c0c3818b03ae))) (q (q (w 0x190419481a7176a 0x9ce45a88b3117a 0x125c077839d094a 0x37fc0a4864b0602) (w 0x118c1e483930bee 0x3e407981310e6a 0x1d24426890b1bfe 0xafc2fb865310b2)) (q (w 0x341c6f3847b083a 0x37fc07c80f30e6a 0xafc2fb88590e92 0x242c09884630792) (w 0x379c20e8653109a 0x22f42638272976b 0xe4c1ce83a714aa 0xc04459864b09ba)))) (q (q (q (w 0x3bc48881490c96 0x1cd46f384630792 0x37fc07c80f30262 0x21643a4884d1216) (w 0x2ed421f82bf0bee 0x1074329884f12d2 0x9cc26c8de684e7 0x82c674820c84e7)) (q (w 0x2ed61d28bd28e6b 0x28e2674c01717a5 0x118c0aa83c9002e 0x379c5fd81311bab) (w 0x242c42c87190bee 0x110422183a5109a 0x194c4278969083a 0x23f45fd8dd48bef))) (q (q (w 0x10742208443074a 0x226a6ffc1311bf7 0x8e46e4427384e6 0x242c0958dd49c03) (w 0x110c1d28bfb1ba6 0x1c646f6841d0882 0x2134427896910b2 0x367a095cde70ca6)) (q (w 0x2ea41c94d9f89ba 0x374e26e84df0cda 0x4ac13980fb114d 0x3e40358a3e8257) (w 0x194c42c87190256 0x226407d85f68257 0x3a139c2730256 0x62c03d8b030fee)))))) (q (q (q (q (q (w 0x18f4194802302ca 0x22cc45e81b10226 0x127444588a70047 0x125c56f812704e6) (w 0x1edc33345f78a4a 0xba419987530372 0x1abc69686030cea 0x1b5419a83930796)) (q (w 0x117c02289310266 0x1ede19d841d1216 0x1eda3fbc6bd1355 0x21341d2884f120a) (w 0x11042fb8adf0ca6 0x194c42789690886 0x16fc4ed45f7883a 0x22660998bd28f6f))) (q (q (w 0x276e2d4857f0c01 0x22dc2b689ff0ac5 0xd5c45a82e903ce 0x27fe0ef841d08be) (w 0xd8442187a10f79 0x2f4a23fc39108fe 0x28d667481e7146a 0x11fc6a883cb1a59)) (q (w 0x8410582e905ce 0x28d4674893117a6 0x1d241d280450266 0x2134485845f10b2) (w 0x110c56f841d0ca6 0x194c42789690882 0x82a23fc5f7083a 0xcc417487530372)))) (q (q (q (w 0x341c1e58d2d0666 0x1d2409983350daa 0x117c022893110b2 0x1074329884d1216) (w 0x6e433345f795be 0xccc19882e90e9e 0xf2c2818d2d016a 0xcd453c8d070786)) (q (w 0x24c42fb813300de 0x117c02288570ff2 0x1074329884d1216 0x210a2fbc33b15be) (w 0x9cc2fb46678612 0x82c1748d2c8bef 0x2f4c6a880210796 0x1140998a3519d2))) (q (q (w 0x117c24c83a51262 0x21643a4841d1216 0x17dc56f8653109a 0x25a4220844308fe) (w 0x11fe20e8653109e 0x2b7c09384970045 0x1a0429282731116 0x744ff820a8047)) (q (w 0x21643a48adf0026 0x194c42689311216 0x242c22f80451a8a 0x194c4268adf083a) (w 0x8e139847f0046 0xba421dc0130875 0x4c00e820e8bef 0x2b8c2fb8dda93ff))))) (q (q (q (q (w 0x11fc1398023117a 0x2b7c32988590e92 0xf2c2f34023857e 0xa243a745f78786) (w 0x117c00f8dd88513 0x21344b4890b087e 0x10743298adf109e 0x8c15f847f04e6)) (q (w 0x28d6139888a8047 0xe4a581c023114d 0x1ad435983cb0ce6 0x26b40de8bd299d3) (w 0x11442c86e30266 0x2b7c426890b08be 0x10742208443074a 0x2f4e329884f12d2))) (q (q (w 0x2f4c696c1bb1359 0x2f4e32988590dc6 0xbf4077895f02cd 0x2b7c09380230c96) (w 0x8e51a8b0317a6 0x90c10780c100dd 0x6dc16480c18472 0xccc198874f013e)) (q (w 0xe341cf8d1d1aaa 0x1bdc192879b067e 0xab407a80fd14f2 0x28d619883aa8def) (w 0x6f415681b70a89 0x3516199874e9607 0x98a6eacae30636 0x1d543be82911062)))) (q (q (q (w 0x1acc67483cb0cea 0xba40f3849f0d6a 0x82c21f88631702 0x4c00f801d13fe) (w 0x2b7c139847f1bb6 0x213c4b488590e92 0x24c420e890b08be 0x8e011864d109a)) (q (w 0x11fe33a83050d65 0xba418f82390411 0x37661e58d1c9703 0x37545c08d550d6a) (w 0x1e1451a8b030592 0x4cc5e980fd14f2 0x1d243bd8023055a 0x11449888590dc6))) (q (q (w 0x1934426890b08be 0xcfa011cadf083a 0xe9425587e70f2e 0x1e441ac851e8f2f) (w 0x1a14421833f1472 0x210a28fc3a50f2e 0x1fdc47146858f7a 0x236444881b111b2)) (q (w 0xa44145874e8fcf 0x129424e8a988517 0xa26147828891c7 0x82a147c4c71165) (w 0x1d3c144825d00de 0xc646ca425d94f2 0xe361c68de497a7 0x7a60f4825d0411)))))))))) (q (w 0x2ed62208bb50885 0x27a696c0fd1a59 0x248412e4d9584d6 0x181c344425d8472) (w 0xc86190874a9bab 0x26dc18b8d8b1601 0xb018b52 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(17,6198650996004206845993),(23,108312298430598),(24,604186074354943536044875022504),(36,130868802688602808906743815),(42,113260906021007),(46,8412530502476195242009),(55,885524789128048197636),(68,720660063086346385),(88,7674638264415596716172),(93,33853944789827131569438764),(96,27040813300869197842493540683806728456635651506180),(98,53198897996225465208152199),(100,7674638251220450508936),(106,9445818460800285515857),(109,155037179535383),(110,1531276106215891012),(111,130869245464505973024653331),(113,1328595429071634469),(114,102266997989525),(117,9187550532977523703905),(118,968371786755506323),(129,9335151509363248971948),(139,828761847977156741),(149,6198650992155781570585),(155,93702007797182399720390674),(167,1085469776657350801),(174,14020088513050473570349),(180,604183654732200676538203685012),(189,9002970490152766840979),(191,66800826099900788803485832),(193,4949472500775113761823840770670740),(198,911232080909486138256526188585),(200,67102983767830900373586054),(223,10920927381589449678853),(244,49183525075845407673409557432591499268),(259,14094897806459651350560),(265,101716705206406),(277,220455974060076),(279,4058747622509366460457),(280,138551150149807),(282,16980336855),(291,8892402627796626940069),(293,564564738657337358001124933777),(295,810740302977540228),(297,67103500276664964442407060),(302,421999317655156052921375582946678297116676),(305,13503521126143398363185),(307,170427658133519),(311,130870278536229392593764366),(313,756671263690891289),(316,37782695435645196773670965),(319,122060220457095),(324,1783457341564592145),(325,1783487578738401321),(327,16980353120),(335,112713230590085),(350,2793783),(360,125908847091925),(363,846777897163456660),(368,846777897163497605),(370,1261030437799796743),(373,127008694263955),(377,815244452025278614),(389,14020088513049668231213),(390,71286788699943491351461956934091087892),(391,130870721258093759498174490),(392,7220817623877866079342033702862884),(393,1135011022027194523),(394,999894785526513806),(400,68627804830877040134447567291847901210),(402,1842018980395655174),(406,1697904893777821703),(410,224851335888900),(440,74357129229057803783684231),(454,1567320846489067599),(457,224306412503116),(469,210013029646395),(470,129661279064764051601522700),(486,1720563079982997519),(489,1121531563521540265),(490,129661352860747545828704270),(498,1071978770998018193),(507,831924723608170158328480210953),(508,210014103388219),(531,7261835529744121292993717613133828),(532,108312969494662),(539,192970331111500),(541,1333088032240345093),(550,120960574849172),(554,1130537661654278292),(564,1153058409375523029),(565,828755250907390100),(567,122060220711062),(570,123709488226454),(571,139104798548121),(575,210013029638203),(576,12987016787981436035104),(578,2941049),(579,127008023158934),(580,126941712488478997090025498),(583,1121489226686472340),(584,1121531562716233909),(585,67707742001203571661652110),(598,37480131907821365780660300),(617,1783478785128718412),(632,1121531562716209305),(655,4605240012395964490480145486870860441550471172),(671,1062977070777794724),(674,6287794582671144164476847489335300),(681,124836643967869845626306610),(684,1013430876867526816),(685,4612194984565821653040),(689,1071984270166769830),(691,8523422683936004055175),(722,108202661339683947062591529),(753,959367887847833774),(754,1639378441399312433),(762,636377351706831180215142916232),(763,1657386792527716423),(765,77380144848956864486310063),(775,1927607717301207090),(811,115154353777909426801123369),(813,1715922041267961924),(816,9335174032860353331369),(819,15237452002731642806322),(820,140754200363192),(827,11363649242107861958661),(830,74357940935341590908985522),(831,107605761626495690752827428),(834,124836496393917255949893682),(840,139104932995253),(848,1153060608667254972),(850,11363577188362316300313),(868,213856219611140),(869,107605761626495690282967060),(870,216055242866692),(871,73753035303663852371386405),(872,29319919527918515347783700),(873,210014103674971),(874,222652312633348),(875,7748447747163028619411),(876,1396149423549333526),(877,1878069772278399068),(878,3579082729299630407712),(879,544997684231667760),(880,170427859386390),(881,3547445),(882,990895282853150867),(883,517288350901242181575710993488584278376511),(885,3252489),(886,3431436709216217350150),(887,119861197504711),(888,11437206528223762104329),(889,3318029),(891,231997677084560064273280611513392992988273407156199430),(892,3318031),(893,3547409),(894,213858904293420),(895,216057927548972),(896,128452426897000134244352014),(898,14899929223),(899,544953148775776276),(900,3350805),(901,3172948079714691497988),(902,3350807),(905,8560320698775009263749),(907,3514649),(908,3547417),(909,3186971),(912,3318043),(913,3350811),(916,3318049),(917,3350817),(919,3219749),(920,3252517),(922,732948758531360015135107252228),(923,3186983),(925,3252519),(926,3285287),(930,2892073),(931,3481897),(932,3547433),(933,124826092160020613624643610),(934,282115123693097015360612486743974408918896541490839570),(935,217707194990636),(936,213861052039244),(937,222105241501740),(938,224854020571180),(939,216060075294796),(940,4575224926977527496780),(943,118203875909655),(944,3285297),(945,1612345298024325127),(947,2531609),(948,4612100396326377136148),(951,14056905428455328612372),(952,14020088513050473963612),(954,3137847),(957,3547447),(958,222657145061452),(959,14942268070955837972498),(960,14647120165776485146642),(963,3468402264857574055956),(965,3350845),(966,15385039458423552778281),(967,671102867079372822),(969,107606942186589563183054925),(970,3252549),(971,37480390189264943884836868),(972,3318085),(975,3252551),(976,3318087),(978,14757823148216879308818),(979,27204004159657834113449988),(980,1855536378965319712),(981,14429888659),(982,129661795582611912733114394),(983,218259904036963),(984,224307217989731),(985,216060880781411),(987,886434589627858129893915926624),(988,544961945942654984),(989,1860038328989302806),(990,222108194734179),(991,1878068121400131634),(992,1153045214430232721),(993,77380587498732848476881044),(994,3318111),(996,3023189),(997,127008492937429),(999,2140029502323630850052),(1001,1108007568553975958),(1003,9187586561773334241433),(1005,101165338640532),(1007,1085494518890045575),(1008,117111210000518),(1009,117112149942406),(1011,76472970796776404240039960),(1014,1139534415078260870),(1015,1085493419378909320),(1018,210022760923230),(1019,1139543211977179296),(1020,3514721),(1021,30528992813381748808515604),(1023,8560118005452542083207),(1024,4612194980714644938793),(1025,188570405322774),(1026,1724930340168384534),(1027,633901773896676373164203933900),(1029,1661881595122647120),(1030,3449189),(1031,3481957),(1033,33249260523574189116170278),(1035,3449191),(1036,3481959),(1039,28412966877236173258014740),(1040,77380587588826834210037908),(1044,8560316187477793742984),(1047,544968543817842708),(1051,1044962121102721159),(1052,1697919189174059056),(1053,3481969),(1054,66524480446484),(1055,936845489315389572),(1056,1945617168813654064),(1057,1860053722890649650),(1058,8449437547607555735699),(1059,1085491218543353992),(1060,1139547611097530583),(1061,423386199433396246),(1064,828761847171096613),(1065,9335174021313602404500),(1069,1914089222039158820),(1070,1391671665264181284),(1072,10330415389651463372805),(1073,1531277205727518788),(1076,1927609368179343420),(1078,4501514520123564343376),(1079,9003002017000365129797),(1087,5030602148861385268364493989281940),(1088,218254736023556),(1090,131957436063918),(1100,30226355566146061204504580),(1108,1020100375804530819952653279273),(1110,15237506057473788264470),(1123,9482747966750479745108),(1127,70125593703468927250366550),(1137,1783494178157273166),(1142,130857387729111),(1144,12618036870511105556559),(1145,1139548160517644476),(1146,99517815898244),(1147,2892057),(1148,309514329740841444447195701270),(1149,210015110283326),(1150,1540282755446382614),(1151,210013029818430),(1152,8523332619641111781512),(1153,10268852361),(1154,3416421),(1155,34156213174253781957345348),(1156,1387155418501259289),(1157,3383639),(1158,3383607),(1159,2287567419519688425480),(1160,3416445),(1161,37783433305411993916112928),(1162,37783433354953239219109968),(1163,37783433354953239219109920),(1164,37783433323428041827393568),(1165,125908847075461),(1166,1261055726567235604),(1167,1720443784716410942),(1168,170428396429350),(1169,36876406926329292692013126),(1170,8523409194030191804569),(1171,117107988676740),(1172,945853788350218387),(1173,42540427931314924294277170498675302548),(1174,170428463489046),(1175,12544348973408069525524),(1176,3383679),(1177,3137917),(1178,73751411787513494880026761),(1179,10268893316),(1180,1098995421160833157),(1181,117112082702469),(1182,37783433377478385121067088),(1183,136901614051368),(1184,101715094208552),(1185,141304224751712),(1186,141303955292256),(1187,101715093651496),(1188,1612349146651205702),(1189,3137657),(1190,3468402264857574031380),(1191,1153058409375014952),(1192,7674633757517434462344),(1193,136901614051380),(1194,194071990485086),(1195,4058720597062372016160),(1196,13209264933140576059430),(1197,1153058410315186389),(1198,3121461),(1199,10805780576),(1200,828746454143139936),(1201,9002857885867424759941),(1202,1544791303614152742),(1203,140754199969961),(1204,3416405),(1205,2892117),(1206,15637184552),(1207,9003074083391570215081),(1208,9076843046387410722982),(1209,15827743316089871400992),(1210,127008023134358),(1211,101712878960664),(1212,210015110414430),(1213,1720443783441145871),(1214,1072164283802931245300345806886),(1215,3449173),(1216,25692699239112873404039188),(1217,1121520016703504534),(1218,14094852763866106617878),(1219,1333122117772058660),(1220,1121531562716471480),(1221,2892085),(1222,101716972601368),(1223,1098999269653364941),(1224,2531449),(1225,544986138151632964),(1226,16175022289),(1227,140754199945385),(1228,9445872513900344090685),(1229,1720442135448969310),(1230,140754200436920),(1231,9113790554088039424148),(1232,66524010545172),(1233,120960574922900),(1234,127008694296791),(1235,76473782561661419192287373),(1236,13209264929288661360678),(1237,1153054010859290784),(1238,169328347742228),(1239,141303956250748),(1240,14094470034314442293310),(1241,4612194985664729186352),(1242,34156213174254881468891184),(1243,9445872508951536042172),(1244,139104663568468),(1245,1657386792192180272),(1246,3320765255823988736044),(1247,1153058408234393753),(1248,1098981675520925843),(1249,1121517267924459668),(1250,1747442840008957956),(1251,1153060609606779061),(1252,139105066664108),(1253,84122572750983),(1254,139102651064468),(1255,139102516822164),(1256,121510666346702),(1257,14832804046),(1258,127557107761288),(1259,3416373),(1260,1153060607593439420),(1261,9445872508951535943856),(1262,135254360342663),(1263,3514709),(1264,1153060607592603709),(1265,3449209),(1266,544986138151632916),(1267,123709488152726),(1268,3383655),(1269,4612194981816908029993),(1270,210013231210558),(1271,84122639843460),(1272,1531270607113969684),(1273,1040432680804884615),(1274,1153060609606820021),(1275,131407076188334),(1276,77380144857964063808397509),(1277,3137895),(1278,9445746390018014355616),(1279,1333091880732368901),(1280,1860047126156558406),(1281,563017031751532604),(1282,1391681012522254396),(1283,74357940935342691024781490),(1284,981901830580748422),(1285,101165808427141),(1286,14295867540),(1287,1540284404713799750),(1288,1153058410315030712),(1289,117108257235078),(1290,10268876934),(1291,208915598770236),(1292,1121523316177813670),(1293,1607853794636169276),(1294,828755250907390085),(1295,1724931989905834064),(1296,1044961022799683748),(1297,9076811512392852299974),(1298,33854018585810625662386222),(1299,3449175),(1300,1544801749981519966),(1301,11363649245956354228265),(1302,549490835746865190),(1303,3320765255821304053764),(1304,623995533130310267332200071364),(1305,1711498158918287420),(1306,25636356155),(1307,169328817643556),(1308,3689754181594427990020),(1309,1585320401323024416),(1310,76473561146694288360972484),(1311,1261055726097432584),(1312,170428463489062),(1313,13134545706772720951337),(1314,4501442454832206561312),(1315,3514711),(1316,3468379744108309430294),(1317,1044949475913769093),(1318,139102516822037),(1319,2810165),(1320,10920927384338698674214),(1321,3099287203109908037636),(1322,208915598770268),(1323,1531278304836354068),(1324,1153058410180960485),(1325,13134568224770857803817),(1326,1540282755446382662),(1327,9002857884217955917977),(1328,633901471333153050184327495884),(1329,990912327162527892),(1330,1108009218089869510),(1331,1153058409375146137),(1332,1108003719121911955),(1333,15385147566807594008612),(1334,12987016787982039646225),(1335,309521886228302928163606331430),(1336,16712114228),(1337,136901614182452),(1338,1112492474403037348),(1339,40546159957512829663711936759556907028),(1340,218254266122244),(1341,1387212594783625241),(1342,9187541525778134745284),(1343,4612122919274463854624),(1344,633901471333153050184327233708),(1345,10330361346455935041553),(1346,131957435981998),(1347,14020088513049064480837),(1348,1531305793096949828),(1349,73751411801025943029579910),(1350,1040433780048076967),(1351,1387155418031357977),(1352,1711498158918287452),(1353,37783433354950489835978772),(1354,114860497212369227316109332),(1355,15200680126069894455316),(1356,217709342736460),(1357,12685058222),(1358,4095641104608263618604),(1359,2941239),(1360,3023201),(1361,222657614962764),(1362,9002839869819446468756),(1363,11363577184513824161817),(1364,9335097462319832473764),(1365,1535741218305245192),(1366,1540284404713824326),(1367,3210102802481169088534),(1368,217709812637772),(1369,27808430166941764950343700),(1370,13209409044479287279623),(1371,136905574113464),(1372,4612194981816907989030),(1373,4612194981816908087334),(1374,1612350795918647366),(1375,1657386792527913008),(1376,1612356293946564678),(1377,1153045214430601376),(1378,1153060607928934560),(1379,1040453574142902404),(1380,1153045214095081632),(1381,1153045214363574432),(1382,14020088513050473963580),(1383,6287802010311490584249486452924437),(1384,1121531562716602552),(1385,136904701681848),(1386,1121528813870391480),(1387,9076843046387409543207),(1388,68727597662268),(1389,544983389171138585),(1390,544987237797478422),(1391,544987237797502998),(1392,9335178535360469409973),(1393,68727597678654),(1394,544986138285875220),(1395,9445872513900143747260),(1396,9076843046387410083975),(1397,1022420481855627428),(1398,9445818464106740195504),(1399,210027525054511),(1400,1612349146651205670),(1401,1468220762757849127),(1402,1085494518889906311),(1403,9335137992514435580052),(1404,9076870068535266418886),(1405,1841994790200295428),(1406,131944684003345),(1407,131951059410985),(1408,6247616059698279057990599152410644),(1409,767540355736859722300598042628),(1410,136905372737720),(1411,12987070831177568526368),(1412,3136320334185749331972),(1413,1080994217999302821),(1414,9076766467046702309459),(1415,14648110937900209872900),(1416,936845490254913669),(1417,1612350795918647337),(1418,15090697706921468829704),(1419,1837530776884428881),(1420,123324527422131727460188241),(1421,12986944723789791100945),(1422,344406301646204036991230573809203959464081),(1423,33853944789819434383802372),(1424,13577312605488041033805),(1425,13134644792563942072388),(1426,117110136283270),(1427,1612349146651205673),(1428,118211795656837),(1429,127557107327109),(1430,135254360342735),(1431,37480722248671019093557292),(1432,12544276913065118244884),(1433,1585320401255964704),(1434,1396172512689307655),(1435,1098999269653364917),(1436,1711436585461653564),(1437,139102516822197),(1438,1080994217999442092),(1439,29319919527918514005606420),(1440,170428463235091),(1441,170428463259667),(1442,6287802010311379885769544899379204),(1443,14429642884),(1444,9076798001593969688708),(1445,1044949476047986823),(1446,8560271153131190100104),(1447,4575211414528975290444),(1448,4575220423377497473100),(1449,1318928),(1450,1612345298226036777),(1451,936862535100989575),(1452,139102516822221),(1453,122609976590540),(1454,14967038156),(1455,1396143375027191815),(1456,63477776486713987117138349255876263980),(1457,274751466596843564),(1458,8560316187477793636484),(1459,126035128889805808591347748),(1460,544988887400448032),(1461,4501501003276764282912),(1462,118211393142934),(1463,1098999269653110932),(1464,1711436584052031547),(1465,936845490254921873),(1466,121510330745036),(1467,229256563884124),(1468,1711436585461653596),(1469,936845489315389576),(1470,118207634522244),(1471,210014908588079),(1472,6409974332736209771648329365880855),(1473,12544240884268098854917),(1474,74357498236005667501834374),(1475,1878069770868924493),(1476,56494725369673081613575009960063975428),(1477,167679415926828),(1478,4132331908230449299472),(1479,170430141087763),(1480,20804231206),(1481,170427591024662),(1482,72544109475056877080543368),(1483,959375034069352613),(1484,127008492937426),(1485,3099395315889445421062),(1486,1396143375564267558),(1487,10330559509787811454981),(1488,127557309087877),(1489,841829755485587614731245502468),(1490,8560316187478465282246),(1491,544953148775759880),(1492,15385147574503235821645),(1493,1459212464192790532),(1494,1121518367436087446),(1495,1603340847884836932),(1496,1603336998922854436),(1497,2515249074903823188992562502352900),(1498,841829452995864751357164568580),(1499,1153045214564835488),(1500,140752589545632),(1501,4612194984565821636688),(1502,1035950524204638342),(1503,1121513419298078868),(1504,76473782561672966145056988),(1505,1139534415078654100),(1506,9445872513900143747292),(1507,1108009217821393049),(1508,8892375604549394137252),(1509,29319919527919614859411478),(1510,84122438541444),(1511,136905708314808),(1512,828750302635262087),(1513,1387177408666705956),(1514,544988887534764112),(1515,73753367372096930460377261),(1516,1860038328989687830),(1517,1121526065091354820),(1518,8117526753722108256404),(1519,1121527164602982497),(1520,1540282755446358041),(1521,1720437186371412047),(1522,33249260510085932839911446),(1523,1044962121573073092),(1524,1098999269787607236),(1525,125908847075538),(1526,9445872506202488479932),(1527,9445818463007429894320),(1528,197370525368382),(1529,1603340847884836900),(1530,4612122917624860639254),(1531,68727597809726),(1532,1153054010859307168),(1533,1531276106215890964),(1534,1540278906820018201),(1535,66523809234966),(1536,66524614664230),(1537,1720441585491492886),(1538,9224493560170953719986),(1539,169328817643540),(1540,1098999269653364869),(1541,1121517267790217349),(1542,1400676115538296870),(1543,1121523316177100897),(1544,1153054010859307228),(1545,14765695109),(1546,9076870068535266394319),(1547,1071984270166999255),(1548,720660063086346373),(1549,1040449725517054102),(1550,125908377288852),(1551,70126147096801536703266948),(1552,1044962121572974728),(1553,626470506219350395132292153520),(1554,9187307307807158861977),(1555,1062977070777933988),(1556,1139534415078768788),(1557,1121531563521417369),(1558,1153058410180968663),(1559,9445746397715132317841),(1560,2924853),(1561,139104932913336),(1562,84122707067025),(1563,9187325324955051303060),(1564,1400686560898859058),(1565,140754200461543),(1566,1873523836016951304),(1567,1098995421161300116),(1568,1121523315238346888),(1569,1878068121400131637),(1570,1153058410181042407),(1571,1121518367436087431),(1572,828750302635278471),(1573,1080994217999245484),(1574,1121523315976626344),(1575,9187577559523157352663),(1576,76473561187228334476247204),(1577,1108003719927357575),(1578,8855513643248164126856),(1579,140752589668572),(1580,77380144857964063808102545),(1581,139102651064525),(1582,12987016787982039588881),(1583,1085495067438252168),(1584,596757225045761115539213713540),(1585,14430101639),(1586,15101255815),(1587,1013431976714674336),(1588,563016481458937918),(1589,8449437547608159887508),(1590,125908847075476),(1591,1031445275242569881),(1592,1153045214430625945),(1593,1098999269652856979),(1594,138554573168781),(1595,125908376780947),(1596,9003056070092773687460),(1597,1013430876397756576),(1598,1044949476048183449),(1599,8117490733720645353617),(1600,123709957996749),(1601,1135039063399170237),(1602,9224385468831423414426),(1603,9187586568371612090537),(1604,127008022667411),(1605,1121523316177952936),(1606,1121517267924459673),(1607,8892253978219376681096),(1608,1044961021927227590),(1609,14020088513049064284205),(1610,1108007568822427798),(1611,131407076245681),(1612,1085495068646211720),(1613,125908376821907),(1614,9335137994716412084412),(1615,9187523500931043066009),(1616,9335178535360133562461),(1617,828755250907390102),(1618,833231907600007191),(1619,12618969113984703447062),(1620,131957436039345),(1621,8449455565305607004329),(1622,12618036870511105581135),(1623,544991083806138388),(1624,405366852517617708),(1625,1153060609606778932),(1626,77380587633858423040450581),(1627,4612172460519766794272),(1628,4612181467719021535264),(1629,123709689569486),(1630,15101280465),(1631,1860038328989499417),(1632,11363613230904304435253),(1633,1099002018432434381),(1634,51509613293044953346987095412025999364),(1635,15385147558008279416877),(1636,1468229559052197894),(1637,1337629569381580838),(1638,1540353673946349590),(1639,1603411766250586148),(1640,10330361346455935025169),(1641,125908511531156),(1642,27204004159657838140555282),(1643,37783101291036414604386329),(1644,40546159957512829663820024801894563925),(1645,1720497661390233703),(1646,1720443784515035223),(1647,73753035317191154398240964),(1648,1121528813870293176),(1649,1153054010859290777),(1650,1080994217999302797),(1651,633901773527669423098173849748),(1652,15054263590886797008958),(1653,1333140808999944228),(1654,1585320401323090000),(1655,9445872513900344942653),(1656,2941237),(1657,761196308224721044),(1658,1153045214430617760),(1659,1878054926790836274),(1660,945892588104166460805685567520),(1661,1657386791521067056),(1662,1121526065091354693),(1663,1153058410315284721),(1664,4612122914324513988628),(1665,77380587593332632860598448),(1666,1616859344019447902),(1667,1837521980522930254),(1668,140754468642997),(1669,1918569481602930360324),(1670,7932928713543084351635),(1671,1612398075589746789),(1672,391841756427231236),(1673,1585320401255948368),(1674,1657386790648406055),(1675,126041880375618785197236244),(1676,7464233777429770628539699872514124),(1677,210014103625815),(1678,3763487110841554223108),(1679,557140120735975912753513250836),(1680,3505273228957730586668),(1681,1022438075987951764),(1682,1585320401457225760),(1683,1044952224826982533),(1684,30829305680793252013326340),(1685,161082346160172),(1686,1387155418031398917),(1687,3468379745756368805908),(1688,15238406781248626540566),(1689,15976740414958627766294),(1690,1697917539570728982),(1691,67077121941551),(1692,11363649242107862130708),(1693,8560118009301034123397),(1694,1067474069577007252),(1695,767560607753329674936702705717),(1696,13577312605488510918735),(1697,1697924137312157775),(1698,217707530633260),(1699,120960574496901),(1700,990909029970133125),(1701,1396163717401845785),(1702,1121527164602957921),(1703,1153045214564884640),(1704,3763541157889266212870),(1705,828750302635253896),(1706,1396172513494868009),(1707,9003096605238199337156),(1708,10330559516384411435016),(1709,1950072384023330824),(1710,136904567349432),(1711,309519165997544756920166334510),(1712,140754200338616),(1713,1337625720956297257),(1714,31133566489219149190078481),(1715,1396176913755848726),(1716,463926290513526825),(1717,1860038328989302809),(1718,1540284404713701401),(1719,10920688686960707051537),(1720,12618969110132251762695),(1721,15385134050510213890067),(1722,126045163959114853190877234),(1723,15385025962469554118706),(1724,1540282755446358035),(1725,95668787273879),(1726,1603336999258267693),(1727,3457034750764152295842848561221789414963970066),(1728,9445818464107210014865),(1729,1711436585126027349),(1730,126457193283751),(1731,279808000370424894123485380652),(1732,309518561313305554164793163820),(1734,8539926918379562255679575762018345),(1735,34156176249234388490338350),(1736,1860048775424024617),(1737,2140029502324100751364),(1738,1216014784571498502),(1739,1720442134777831503),(1740,1013428127954239648),(1741,10330559500991047294984),(1742,13134536697925339521029),(1743,224306748121164),(1744,14647975820014911651844),(1745,115465033855101944296251471),(1746,14020088513050138288205),(1747,1612349146650951721),(1748,1657386791655301168),(1749,17531121683047830522052612),(1750,25636487227),(1751,1711436585126060123),(1752,1842020078028251140),(1753,1711436585125765173),(1754,27203708975711765798461486),(1755,1720443784716410974),(1756,1657386792661942317),(1757,143614948827523311392039944196),(1758,1237370600771431831708785809866756),(1759,37480242610808754581200972),(1760,30829748429675369062522886),(1761,13909408048608216727629),(1762,1612356293946564646),(1763,14094924823110016024614),(1764,558479892791279660),(1765,1787976882365546500),(1766,558480992504332332),(1767,4706083583113257583045430704406660),(1768,14647097629632178044934),(1769,15386422094847586000981),(1770,1711436585126035507),(1771,98538375230493961503506473),(1772,4095636590559383044100),(1774,1842020077893992452),(1775,1012738319093439253095324467204),(1776,210015110160455),(1777,14094852772111974023247),(1779,544987237797503001),(1780,12544240884268099321933),(1781,6287802019984151645880814139392004),(1783,210023566131294),(1784,123709890969806),(1785,15101305038),(1786,1751952487889862727),(1787,10330361342607443001351),(1788,10920792269752002215943),(1789,6937425968304082457275573987360788),(1790,945862663575195233759448121438),(1791,846853755896494440585397215252),(1792,558479892791304238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693708,get4 s2693708 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693708 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37e26c5c4c719c5 0xe41054ddb807a 0x376e6ed84630086 0x1d626f2c6bd1165) (w 0xac1274cfb99f6 0x36a423d8cfa8057 0x2fec26c8796849f 0x213c4b484410886)) (q (w 0x194c42c86e31a5a 0x19d43a54cfb883a 0x6dc16385450662 0x1ab42aa4545855a) (w 0x3026f6c1e71aaa 0xc2418f8227013e 0x27e6f687b11086 0xe4c1cf85450592))) (q (q (w 0x1bdc26e84df02e2 0x107415689e9033e 0x1b243c18725064a 0x1b3437a80070e3e) (w 0x1aac2a940c181ea 0x89e17782ed03ce 0xb24113845d013d 0xe840cf81710a8a)) (q (w 0x10fc23d84ab071a 0x1bec3a4877b0182 0x21344f4884f12d2 0x1e0c39283250fd2) (w 0x1bd4003871f0d92 0x8c67d80f50d9a 0xcb442c86e31a5a 0x9cc20e8653055a)))) (q (q (q (w 0x2942003c02309b2 0x12aa04fc1bd04ba 0x367a060cbb108f6 0x1074060843f0672) (w 0x30619287e9037a 0x135c2698d071bd1 0x3d41928a790182 0xcb400381bd135a)) (q (w 0x8c20e82ad1a5a 0x24144b488590dc6 0x374a003c653109e 0x226423140c1864a) (w 0xb2c25084a50a3e 0x242c220844317f6 0x1b8c696884f12d2 0xab4196884d10b2))) (q (q (w 0x8c060841d0ca6 0xab4196884f000e 0x2902060c41d0ca6 0x1d4c0f08a5104be) (w 0x3d418c831b0daa 0x3040de89ad0592 0x1c1568d2d065a 0x21643bd87490dc6)) (q (w 0x8a003c41d0ca6 0x16fc34240c189b2 0x1e64399425d8d4e 0xe40218735067e) (w 0x28e400083c908c6 0x188c29d42738002 0xe945fd8dbe8613 0x213c4b484410886))))) (q (q (q (q (w 0x210a1c6c41d0ca6 0x15a429d44ab8d56 0x135e0998b4089a7 0x22e2255c2b50956) (w 0x18f434d88b50b52 0xd8417384628a3f 0xcd401080170416 0x10743de84ab1086)) (q (w 0x82a2a2c4df1216 0x2e3c19a8021002e 0x147c6f288b88aa7 0x1a1600f8d1c8a3f) (w 0x79437ac03d0e69 0x79437a84628def 0x1bd639786cd026a 0x134a397c5b503b1))) (q (q (w 0x8dc5c644d38a42 0xacc3988b930512 0xcb46ed86f71bae 0x107437a879d0d0a) (w 0x242c42c87490ef6 0xd82399c01f109a 0x12ac3de88998f42 0x10743998a51800a)) (q (w 0x137c42c877b109a 0x1cc4145473388ba 0xcb437b8dd70566 0x1bd43428b418f3a) (w 0x242c42c8749083a 0x17a2342c01f109a 0x1d3c145877d0b3a 0x1ab419887bd0f5e)))) (q (q (q (w 0x2e3c26b84ab03c2 0x137420e87330d0a 0x215441d838d09be 0x194c42688590ef6) (w 0x1e2c19087548b3b 0x210c39087b101b6 0x179c14886a704ba 0x1f9c64e88b88643)) (q (w 0xba417388b30642 0x744ff820b03c2 0xca41d483a10026 0x118c45387591a22) (w 0x213448588590e92 0x1c1c688551076 0x8c26f84dd0256 0x213c4b4843f092e))) (q (q (w 0x10740ff86810ca6 0xc86159884285cf 0x1e843a987b30cea 0xd845c982910f3a) (w 0x3472342c00113fe 0x1dec34286f51682 0x213448588590e92 0x210c1718c028d0b)) (q (w 0x1ecc418866b0b9a 0x2e4c3ce87a10a3e 0x744ff83610416 0x147e49880010026) (w 0x1cc45c982370e9d 0x376c37b8dd70566 0x1bd468e879d065a 0x1d243bd86850a3e)))))) (q (q (q (q (q (w 0x137c426890b10b2 0x213c4b4843f092e 0xb9c22e841d0ca6 0x8c0038681071a) (w 0x1dec4268a5103fe 0x107432984df10b2 0x229c0ff802305ce 0xa22173c1ff000e)) (q (w 0x29e403782051722 0x1674688846280df 0x242c20e82e7003e 0x1c1c68653109a) (w 0x8160ff80230d02 0x2e3c55a843b1a15 0x8c1c6820503ce 0x1d243bd812b000e))) (q (q (w 0x21344f4890b10b2 0x8160ff86810ca6 0xa265c7843b01fd 0x7fc01184d90409) (w 0xb9e1598666840b 0x3021c6c2e31085 0x9040e340c183fe 0x147e1b08462838f)) (q (w 0x374a2cec3c91aa1 0x1ebc2554667866a 0x9cc1c98a99066a 0x1c20e84dd09be) (w 0x1d243bd81ff0046 0x194c426890b10b2 0x295445e4685803e 0x24441028685074e)))) (q (q (q (w 0x1a1621e8653109e 0x3484358829104c5 0x342c15982e313fe 0x78441884ab1086) (w 0xa243be87af03ca 0x19b425288e30e12 0x4ac003841d1ba6 0x21643a4877b109e)) (q (w 0x11ec329884d1262 0x81445e81ff0046 0x213c4b48685087e 0x8c26f841d0ca6) (w 0x19c4190426383fe 0x2ad421d86668513 0x7fc01181e7171e 0x21643a4877b04c6))) (q (q (w 0x21344f4890b109e 0x98e10288bd0ca6 0x154c3cf81e70a89 0x19b46e988e30efa) (w 0x2fec252827309be 0x25a448584410886 0x213c426877b0e92 0x107445e865310b2)) (q (w 0x8140ff80070046 0x2144347420584c6 0x35c421426394d6 0x2954384852701fe) (w 0x10fc19d866d1ba6 0x213c42689691222 0x1c011841d0c9a 0x2b9410281ff0256))))) (q (q (q (q (w 0x9ce26e8d5081af 0x2e3c23181e70b39 0x1dec20e80050266 0x242c4278b8710b2) (w 0x11ec102864f109a 0x199a190c1ff0046 0x1d24011841d1bb6 0x2134485884f10b2)) (q (w 0x35c19081ff0c9e 0x8a255c2050676 0xc840ff884f0cce 0x814327833b01ae) (w 0xbc41e486e68a8b 0xcb40f284630c0e 0x12ac2958545026a 0x241442c877b083a))) (q (q (w 0x242c4278b871222 0x8c102864f109a 0x32c43a644ab83fe 0x193c4278b87083a) (w 0x67c05e4545840a 0x1d4c5c68729017b 0x1c9405e8298833f 0x36c38f871b0ec2)) (q (w 0x118c174819f0e96 0x15141e483c507a2 0x640df843b03c2 0x182c28e8d0b0026) (w 0x1a0c2d085930d0e 0x1c29a85331bb6 0x216437d87490256 0x1284426890b120a)))) (q (q (q (w 0xc840ff802308f6 0x1074255844301ae 0x814327884f12d2 0x118c6fa87028033) (w 0x6400e8d1101fe 0x11ec19084ab0886 0x1c011841d01ae 0x2e1c4b481ff0256)) (q (w 0x193c426890b109e 0x37ac28f4019840a 0x9ca05ec0050266 0x2e3c23181e70792) (w 0x1620e80050266 0x6ac06bcbb90735 0x348206dc4b30986 0xacc17881b90666))) (q (q (w 0x4d419681e51bb6 0x137426f8a9914f2 0x10fc19d8339000a 0x1dec3a489691216) (w 0x193c42c884f109a 0x8140ff8023083a 0x3fe083800e800b 0xa4c03181e50419)) (q (w 0x105405e887b066a 0x1fdc68f879f1172 0xce421e8a990726 0x125c268841d0676) (w 0x1d243bd800508f6 0x193c426890b10b2 0x6445e84df040a 0x4ac44580230356))))))) (q (q (q (q (q (q (w 0x18e06088b303fe 0x1423d80190eb1 0x7fc01184df0182 0x22e4100824e817b) (w 0x182c57b8d1105de 0x2ec43c981b5003a 0x18c22180ef017a 0x30445388bd1166)) (q (w 0x1dec4b489051076 0x193c42c884f10aa 0x1c011841d000a 0x1600c820503fe) (w 0x1a8c1de8d3d0b6d 0x244413140078316 0x8e07d89e48033 0x164c3268019109d))) (q (q (w 0x18e156832c8033 0x16b429e40bd864a 0x267a060c5810396 0x107405e412b8c22) (w 0x67e0498032817b 0x7c20dcc56f18f1 0x6c423541bf8a96 0x81628e85328403)) (q (w 0x1a8c04a80970b6d 0x16345f7424f8316 0x9ce20e8ada84c7 0xa66153858d0445) (w 0x55a190c5930a69 0xa8c11943bd80c2 0xc346ff446b853a 0x8fc11b80be861b)))) (q (q (q (w 0x6fe0df8842847f 0x93a255c3a50885 0xb6c16b8627039e 0xe6a127c63d0652) (w 0xfd443d451f8976 0x6be0cc81af0a06 0x94a179c1a305e5 0x474007425382ea)) (q (w 0x9940f845458216 0x1676002889a8aa7 0x34946d883c30725 0x52c07c85031666) (w 0x189c4d3466789b2 0xb6c12781c9013a 0xb8431e82d70316 0x19c66f3888a849f))) (q (q (w 0x31ac45a468389b2 0xaac30582f10dce 0x3e419a832d008e 0x222c0988bfd01e6) (w 0x167420e80ef1ba6 0x241442c877b09be 0x19b44278ba91222 0x1a16326884d1216)) (q (w 0x215c342830d1115 0x25a442c87190ef6 0x1934426890b109e 0xc5c5194685914e) (w 0x73c29082df0a7a 0x15ec37388b50c82 0x22dc17882ab0c16 0xcd46ef8047065a))))) (q (q (q (q (w 0x2ff407780f301f2 0x10744c6830d0262 0x1dec42b84df000a 0x24144b488590e32) (w 0x242c3368ba91222 0x19344278dd3109a 0x1a162ce8685114e 0x69c3138ae1049d)) (q (w 0x18f4194828f05b6 0x93e07788b3117a 0x1c644b4890b0619 0x213c42688570ef6) (w 0x222c186c65310b2 0x1a14341859d049e 0x100c066424f914e 0x2760e48217013a))) (q (q (w 0xbbc3558333037d 0x24d404e41bf85da 0x2ac0df82ab05be 0xe4c39c839d0736) (w 0x3c01a83350d9a 0xbb41978196813b 0xe6c11982ab015a 0x26c04c814705be)) (q (w 0x5d404e8009039a 0x62c0c3817702f2 0x18f4194828f034e 0x22f407780f301f2) (w 0x4c4139830d1166 0x1420e8457131a 0x213426f84dd09a2 0x229c32988590ef6)))) (q (q (q (w 0x1a0c2ce8685049e 0x4e412940998ce2 0x136410088b2813b 0x144a3859d0226) (w 0xbca055c8a70132 0x2642ce8adf024e 0x1cfa04cc8a70156 0xcd2055c1f11132)) (q (w 0x1ac2056c0f301f2 0x14743c941978b8e 0xb2210bc90512d2 0x1af445e424f8482) (w 0x3d407e87ce84a7 0x16a431c83088557 0x3472179cbc50b02 0x77410e43098bee))) (q (q (w 0x8f40e241dd9a76 0x1efc2a58360861b 0xbb439f86ab0f42 0x137c22e81bf05de) (w 0x100e4af8cf2837f 0x1a16279868381de 0xb341d28021145d 0x49c09986850886)) (q (w 0x137426f81bf08c6 0x107403182ad000a 0x242c42789690dc6 0x193442c877b109a) (w 0x1a0c22146858132 0xccc674468389e6 0x8f419a8a790e9e 0xb34347c47f0042)))))) (q (q (q (q (q (w 0x1a0c21e83a51982 0x297456f81270266 0x107403182ad0d0a 0x242c42789690dc6) (w 0x193442c884d1262 0x9cc445443d8132 0x18c1568005037e 0x213c42c877b083a)) (q (w 0x9ce04c864d109a 0x19c2341c4e50735 0x22ca139c43d04e6 0x19c6139843d89b2) (w 0xb3416583a50d1d 0x2fa342c2ad0886 0xb22121c2430472 0x1d3c0ce8243047e))) (q (q (w 0xf3419983310a06 0x127c6838ce90786 0x22cc3938a5d055a 0x29e436486e900e6) (w 0x4cc34280fd017a 0x19c46f38a5d15be 0x1074031800504e6 0x213c4b486fb0dc6)) (q (w 0x1fe442689311216 0x264326885910ae 0x8fe201888a80e7 0x13640df8463024e) (w 0x213448582ad000a 0x3bc01188590ef6 0x1074039844100c6 0x264326884f12d2)))) (q (q (q (w 0x6fe077823e800b 0xcfc1c9851d19ed 0x13f41e1839f1992 0x297456f8127037e) (w 0x2f43cd87a3000a 0x8c21f844101fa 0x107403182ad00e6 0x2134485884f12d2)) (q (w 0x26432688570ff2 0x44c10040058b3a 0x18e54285608047 0x117a039caa10bd5) (w 0x291c3fc88fd0cce 0x9145b14099883a 0x1a24182826d017b 0x128447d89790d1a))) (q (q (w 0x21dc6e341bf8cda 0x8063ec8a471032 0xa6211fc1cb1551 0x21dc0df42438116) (w 0x23f43ea8a471222 0x17442b041bf89b2 0xa664b28bfc84e7 0x37ea1e1c4eb0735)) (q (w 0x1de44b48717148e 0x1445d43cd8ee6 0x167635e8bc48807 0x14f2333c5bf1581) (w 0x8ca338c5a90b02 0xd5c23346859552 0x32ac575868488cf 0x88411282710652))))) (q (q (q (q (w 0x1a3e35f86688d0b 0x2a6c16b46a78b16 0xd541c546e78226 0xdd41ca8c608deb) (w 0xa745b2822300b6 0xb743628a9b039a 0x234011811314be 0x9c46c288288047)) (q (w 0x163c612822105ba 0x30ac3228621011a 0xf5c37a46f78c6e 0x8a37acb65072a) (w 0x188432286690bea 0x163c615808d0c3a 0x100c31b84570872 0x1a6c1d98c708047))) (q (q (w 0x73c3424709900e 0x16408981688d0b 0x7345b286f506ea 0x30cc31086850dee) (w 0x8c2c78c2b011a 0x100c31b84570872 0x154417186b08047 0x20244f489311086)) (q (w 0x16628e85bf17e6 0x321a0b4cd5b0fb9 0x8dc2f446f58c8a 0x19b42c980588def) (w 0x3c0ef87fe80b3 0xc5c085811d1576 0x1640da8a7505ba 0x163c20e88b9117a)))) (q (q (q (w 0x18dc1e98621160a 0x22dc45a89670d76 0x1662018637156e 0x2402392c0231115) (w 0x32a4442839506aa 0x27cc1b6856304ee 0x22f2399c07d03ee 0x6fe09888b3037e)) (q (w 0x1cca3a5c72500b2 0x1d362c786450cc2 0x85c68d83590725 0x2b445b85bf157a) (w 0x2a2c3ea80350e9a 0x4c445c88fd116a 0xb5c09581cd0cc2 0x26419488771036))) (q (q (w 0x18dc20e843901de 0x1ccc007466189b2 0x1a4445b82e11382 0x163c31b84390652) (w 0x26f437b831085c3 0x19d40f683590b22 0x266c6e38abd1bfa 0x22d445c851d0b7e)) (q (w 0x126417083290d22 0x21dc4a68497093e 0x291c48288191076 0x4c447e87d50fb2) (w 0x22cc31b84d90cc2 0x100c02c87250e96 0x14f41a18c8280b3 0x187453a854105c3)))))))) (q (q (q (q (q (q (q (w 0x163c31b83d3160a 0x163c24843d3839e 0x19862cc8d5e8923 0x222a37bc4a11179) (w 0x100c01183d3037e 0x1aec4b3402380b2 0x3c2a28844837f 0x8c342807d010e)) (q (w 0x229c201858f00b2 0x110c00a8aaa8047 0x1a1613486b080b3 0x22ea392c0170885) (w 0x8e002802305ea 0x243a399c6bf17f1 0x131c62b474b80be 0x8e01188a68e9b))) (q (q (w 0x1d662d583430a7d 0x9ce1198a8d04e5 0x3542162c2c50a65 0x23f423184df007a) (w 0x107438887d502aa 0x287449b816a807b 0xc223b0c08d0362 0x147402380f501fa)) (q (w 0x20ec17782cb08c6 0x1dec371890b1086 0x2b34435885f10ce 0xc261568593083a) (w 0xe1c1c583d706e9 0x1ef62de85628f27 0x1f9e26f835917c9 0x161c0e8834b0a7d)))) (q (q (q (w 0x1c5c4ef8dfa8fef 0x1c5e3b2876d1216 0x15023ffc1311212 0xd2c418c6110c3a) (w 0x2fc4578484583a2 0x219e0d18ca290a3 0x884138c27103f9 0x257c50e4899844a)) (q (w 0x243e65886b09203 0x4f409c8901001d 0x240600281ff1282 0x20c03c89ef02cd) (w 0x240445989610356 0x24060ff80051282 0x3ec48483090e2d 0x129424e89bc8613))) (q (q (w 0x147454987e7126b 0x16fc336841d0b26 0x250665e85108fcf 0x1f9e3368d370fcd) (w 0x110a4b0c58515a1 0x25a43df8a8f0a56 0x129424e803d13ae 0x10742c987e71526)) (q (w 0xc6c18c82ad01f6 0x1f9e33681310612 0x1cb40e2802100b1 0x2a3c02cc3330dfa) (w 0x1f9c1e687171a96 0x4c418483190636 0x22e444580fb0cda 0x7fc20e84030d7e))))) (q (q (q (q (w 0xc2648088b30046 0x14184894511dd 0x3bc0cc848e8613 0x128420e894d1796) (w 0x49c43348ef89b2 0x144bb888b11de 0x3ec3c348ef83fe 0x100c01184d911de)) (q (w 0xc2618488bd0942 0x19b466e85df1525 0x1fcc27e84a1083a 0x11043e389691262) (w 0x1e1a477c4a1083a 0x2406250878789b2 0x1364477496581f6 0x66c1fa850491df))) (q (q (w 0x11044b584fc933f 0x269e206851892d7 0xbb24e0c4090c01 0xc6418d8a8f00b2) (w 0x37c202cc717079a 0x2ee428b851909ca 0x69c18489e58826 0x27ce3b3890893df)) (q (w 0x1450ec97712cd 0xc26201830903fe 0x22e23ffc0fb0ffd 0x8c4f783090fce) (w 0x1f9c02c87fe8fcf 0x7fc20e82ad0262 0x22f4011830901f6 0x1f9e26c894c80b3)))) (q (q (q (w 0x128418480fb0f0d 0x22f402c80231166 0xc2618b8acc80b3 0x1e1e1ad8359145d) (w 0x17aa3dec3570f79 0x8422147ff87ea 0x275c4b482cd176a 0x28be05380cc93df)) (q (w 0x712401c80311f9 0x8f46e64a339a56 0x7bc1ad8aae94a3 0x297e18b818a94bb) (w 0x3722422c5871089 0x2a361828a8b847a 0x2aa6201894300b1 0xbe44334aab89b2))) (q (q (w 0x2aee088848e956b 0x6bc55d89371945 0x1fc44bb888b1172 0x7fc00288fd1216) (w 0x2aa402c84030d72 0x219c44540599556 0x1402c812712ee 0xec6de405983fe)) (q (w 0x24245478443002e 0x1b8c4b482ef02aa 0xcc4199877b0e32 0x212c0cd87dd0faa) (w 0xab40988d2f11fa 0x2aa4555805901f6 0x16601181ff083a 0x86c3388d0306a9)))))) (q (q (q (q (q (w 0x211c5d083810432 0x2a8428141af8826 0x133c28f46718bce 0x192c0ff8a1c8a3f) (w 0x163c110484b80b2 0x2a3c0ef805f036a 0x1c6437182ef02aa 0x107423087dd0ef6)) (q (w 0x136409882ad01f6 0x1a7c54e8dee90cf 0x24245478317047a 0x1f7452386e310ee) (w 0xcc424b8499093e 0x1364401894d08c2 0x200e15680fb083a 0x1f7434f86e314f5))) (q (q (w 0x10744a68461092e 0x1fd40754a1d81f6 0x19ac2bc88770feb 0x287445b8a470c46) (w 0x329426c880308c2 0x18c4325841d10ce 0x1644b3480383fe 0xe6c0cc8bb890cf)) (q (w 0x125c26184b31566 0xc5c4f9891c8987 0x130c289869f0332 0x197c30d8a1d09a2) (w 0x3ec318841d0b1e 0x38e07181f08987 0x212c40184c31165 0x192c0ff8ca500b2)))) (q (q (q (w 0x109a261c02310ce 0x1d9419d880393d2 0x14746b182cd0ff6 0x2c0a425c2ad037a) (w 0x2a7c03748678376 0x35a46b1820b084e 0x24760f382ad037a 0x117a4f9c13514b9)) (q (w 0x15dc32f445f948e 0x77c1ab8aae94bb 0xb2253dc5610abe 0x355419888671702) (w 0xab43bd87490dc6 0x1bc4ef87249543 0xb34104820b0eda 0x1d0c6aa833110ce))) (q (q (w 0x79c15689ef0ee6 0x30ec45b406f9096 0xf8c18a47258c62 0x286218ac5d507c2) (w 0x9f414082830926 0x188449442818bb2 0x21432f800f183e 0xcdc0b2858300f6)) (q (w 0x341c48e843f116a 0x68c3e887dd195a 0x136452481271542 0x3bc0f3888b057e) (w 0x3f43648783064a 0x1074156889b13e6 0x139465d43e381ea 0x144c67a84938a32))))) (q (q (q (q (w 0xf8c459828f12be 0x222c39286310d02 0x4cc03743e38986 0xab44f984d91492) (w 0x110a3a1c1e7083a 0x13744b484410f2e 0x4cc5c78a490ee6 0x1bc156841d0006)) (q (w 0x79c1f1884b0e86 0xab444d872513e6 0xf8e2618681083a 0x204440487491005) (w 0xab428e81bd0a62 0x283c68d87868e4b 0x1d0c09988fc8e87 0x1d0e2df841d09b2))) (q (q (w 0x1d0c45980db0e11 0x85c52388751b3a 0x205440d8819120a 0x186c28e85bf164e) (w 0x358433188b7116a 0x226c318841d1876 0x1a4417b88b90986 0x36e1f1888b114e)) (q (w 0x3f407a8ad7013d 0xb341648a0f1bb6 0x1dec3a486e3144e 0x16f4357887910e6) (w 0x1074311866b01d6 0x27e0de82ad09b2 0xc541ed8ba1126d 0x1a1f1c3650ac6)))) (q (q (q (w 0x18a449440078a3e 0x2142af800f0c56 0x49c0b2831500f6 0xd941f181df1492) (w 0x3a003c00707c7 0x414414870986da 0x83a0b0c1610222 0x30d402f887b15fa)) (q (w 0x1d1c230812702ca 0xb243b2876b1216 0x68c0b08007062e 0x10e445a81bd013e) (w 0x226c35c8631083a 0x19744a184d90986 0x1e06d888b055a 0xe6c1b6809b001d))) (q (q (w 0x9f40bc81751432 0x147c2ec81870316 0xab426c841d07c6 0xc54140409f97be) (w 0xd2c34a8bda82c3 0x5840ad8937013e 0x1aec22b800717be 0x1ae444581a30cba)) (q (w 0x2102003c0db1286 0x1e0c57e83f51542 0x3f461a86c910f6 0x49c099806f01de) (w 0x16fc0f389f31492 0x22e420e8007116e 0x1364261889b0d72 0x1a0444582ad1286))))))) (q (q (q (q (q (q (w 0x29e4145400781b6 0x35a407e80f50662 0xab4425822f13e6 0x160c45a85bf083a) (w 0x18c46198665116e 0x130c44d86b91172 0x1c06d894309b2 0xbdc6194007914e)) (q (w 0x21d46ce8742813f 0x20644828217148e 0x107458988151036 0x19942c188b50a3a) (w 0x1c17b809f116e 0x222c35c88b90c62 0x36c4a184c31136 0x59c077806e800f))) (q (q (w 0x27cc52481270266 0x136444582ad0346 0x3fa037c41d03ce 0x24dc0b5816700f6) (w 0x1cc53640ff822e 0x6a443d8afd07ea 0x1bc45380ff0332 0x191432c88b70b7e)) (q (w 0x222c44d84d9000e 0x36c35c89431172 0x66c54140078986 0x21dc6f7869e80df) (w 0x23f44a68a47092e 0x80c29588a280e7 0x25a40aa8a8f0886 0x291c30787190dc6)))) (q (q (q (w 0x292433587dd0faa 0x4c41568a1d11fa 0x334206dc0fb083a 0x29b447b815b8336) (w 0x1e1c55e41618336 0x3cc43b881b1a36 0x110a0d4c4d90132 0x275c4ef803d0672)) (q (w 0xf60de8a8f0eda 0xf344eb81bd151d 0x4c46a582178ee6 0x107401e422f81f6) (w 0x55201ec13101f6 0x1f7454787190406 0xab447e87171492 0xa0607d841d0262))) (q (q (w 0x1c3a0b4c16911f9 0x80c3aa8155044e 0xccc1778a8f036e 0x8bc1e687170662) (w 0x3ec20e8131055a 0x212c01e422f8502 0x36c26e803d81f6 0x203c36540db845e)) (q (w 0xa063e887cd0dc6 0x4c4156821705dd 0x253424c803c842f 0x4c407d84d9045e) (w 0xf626180071136 0x3aa117c99b116d 0x1c6c0b943cd8b7a 0xb3c4f086ca82e7))))) (q (q (q (q (w 0x18c429280da87c7 0x250c26180071136 0x1f0443d40db807a 0x207c24b806d0332) (w 0x197a307c94d02d2 0x36c45a86598b06 0x36e01e89430c62 0x3c15c81750305)) (q (w 0xd941c2808100ee 0x66419b83e70aee 0x147c5e5843f09fa 0x3bc318841d092e) (w 0x1fc43ea89690652 0x149426c88fd1216 0xca45a98ce68cbb 0xce42df81a88d97))) (q (q (w 0x125c32e843f116e 0x107429286cb0353 0x3e407786911172 0x136447e87d512d2) (w 0xf7c2b2465d90f6 0x292465a81df0a3e 0x16f435786070cd6 0x10742b5852117be)) (q (w 0x79c6e346cb89b2 0x197445a86cb116e 0x206c3ee871900de 0x136404c88fd10ee) (w 0x22e4261889b000e 0x1be06d88a70d22 0xa3c32c81a719cd 0x3bc34886311166)))) (q (q (q (w 0x1bc06d88a70652 0x188c6a688b680df 0x1cc4e385bd0b7e 0x13644a68329092e) (w 0x1ce34888b90c62 0x6b443d8afd1ac9 0x22d452e88b70a26 0x183c268828f0cb2)) (q (w 0x1a4431880731166 0x1abc60788b680e7 0x23f452388771336 0x1bc039428f89b2) (w 0x229c261889b000e 0x1be003813101b6 0x2ccc03283e91765 0x55c5e585030902))) (q (q (w 0x1f7438c80f9083a 0x136447e890b0fe2 0x22d40d48b1c80e7 0x1a4445c8631083a) (w 0x25a419480f901de 0x6a626c88fd0faa 0x125c3498cfd087d 0x8cc2ea839a8c1f)) (q (w 0x25c04a817702f2 0x2f7c307818b030e 0x79c524460f9286 0xa3c3078607116e) (w 0x664194841d0352 0x136447e87d512d2 0x4c4039819b10f6 0x226c34888b901de)))))) (q (q (q (q (q (w 0x622039c9430d02 0x19e40bc86a319ca 0x6261ff840b0736 0x17142e38cb116c1) (w 0xa1c2f685eb0b2e 0x3c0508189019a 0x22d458e811d0216 0x42e34888b90c62)) (q (w 0x19d406f81730f21 0xa3c5da833f0c0e 0x126427d810b0a4a 0x25342218497093e) (w 0x22e40b0887b083a 0x1ac02f87dd0d22 0x1f544b4819900ca 0x242c3f887d91076))) (q (q (w 0x5a447e8a4710ee 0x1cc40f83291136 0x250c00384d90986 0x4c406d88a700de) (w 0x181c514406f800e 0x1a4452488fd1172 0x107401e88a709b2 0x226c32288b703ce)) (q (w 0x1c03781310986 0x1ce07d8216807b 0x22cc03989f5114d 0x22dc0f3803d1286) (w 0x226c037861b0c8a 0x158a003c4c3000e 0x22c4a8403d8b9e 0x1ce12681d880df)))) (q (q (q (w 0x292206dc691114d 0x150206fc13503ca 0x42e31c853b0e5e 0x5861a581d70a81) (w 0x31420b4c0570ac9 0x7440dc41738c72 0x1fcc27e41898696 0x6e643c8dc68353)) (q (w 0x85e4f489311b8d 0x2422147c41313b5 0x1cb4186ca8f061a 0xf61b2803c8987) (w 0x100a2cbc3431479 0x173c60a4007800e 0x183e00481d88807 0x12ee33c84bb0d45))) (q (q (w 0x143a32ec1df0f79 0x1a4e1fd869189d6 0xb22365c3eb0a05 0x17046c3471790ce) (w 0x102c04b83be8e37 0x1cbe2d98343099e 0x1d623a1c1b70591 0x15cc01e47598afe)) (q (w 0x1e463198a58807b 0x340a376c3a50dd9 0x1af46c547978d7a 0x1f060d38d988f7b) (w 0x58232cc6330cb1 0x1af414741618c82 0x100e2b98402851f 0x24920dfc1bf07a5))))) (q (q (q (q (w 0xa3c61143d389d2 0x1f660f689a8851f 0x368a213c1bd084d 0x1af40d74803878a) (w 0x20565848b88835f 0x18f42668b6f05b5 0x16da40fc3290242 0x14dc34f8255133a)) (q (w 0x187c22583b70cd2 0x284430d84bf0d36 0x6fa12ac6bb0c62 0x41404e41bf85ea) (w 0x6be2c681ae813b 0x14de31886bb1875 0x20a631886b91875 0x143a420c2f70cd1))) (q (q (w 0x2ee2451c4e50966 0xf5c2af491d8356 0x33d45628682924b 0x24a626381a70e9a) (w 0x25464f48747084d 0x34724d4c07b0711 0x17a24e3c5c50b7e 0x7946a849db848a)) (q (w 0x27d60dd82cc93df 0x4c414c860b155d 0xdb40fc8a188533 0xd2c2c1838683f3) (w 0x14560d38514941f 0x262037c41700dd 0xfec63d409989b2 0x275c48283e29423)))) (q (q (q (w 0x275c68b43e3837a 0x28a635d895a943b 0x273a51ec679100d 0x54a52cc10d085e) (w 0x33e428148f791ee 0x24c08f818a94bb 0x14842b68a2094db 0x12dc264839a9507)) (q (w 0x32a41168dce9543 0x19142bc8a289553 0x14840e887129453 0x108c33984889557) (w 0x5c299448989ba 0x2aee15782ca8a67 0xccc1988d7101c5 0xbb41778a3f180e))) (q (q (w 0x1dec38c86e31216 0x26843288859109a 0x34a2071c131055a 0x19744c24ac1884a) (w 0x38a32ecd6d0f76 0x4c415689a10de2 0x1dec38c8a3f114e 0x1bc6328854710b2)) (q (w 0x40c0bb8c7f0b6d 0x5de150829b0466 0x22ba2dbc10d0dc9 0x2862372c8bb1452) (w 0x5dc290806380c6 0x15e4322821f0536 0x3c0fb821f054e 0xc5c0da8a6d0b6e))))))))) (q (q (q (q (q (q (q (q (w 0x13342bc82cb059a 0x11841998ac082ef 0x4c44858cbf0f76 0x242c498865c8b6f) (w 0x21ea32ec4d90262 0x17c0cc819b02ee 0x1c3c3b2815502a6 0x1b942bc88b30cba)) (q (w 0x26e409888bb115e 0x5de15680070de2 0x229a372c65d0e1d 0x15dc4c4417782ee) (w 0xbec55b88ba9453 0x5dc00386f11372 0x11c23241779116 0x26e609a82ef0de3))) (q (q (w 0x2faa536ccef0595 0x69c4d54ac18c4a 0x6f433f4ac5897e 0xd361a6839a8cff) (w 0x3762566c41b08c1 0x55c232898500ca 0xcb420d89ce80cb 0xbbc19988af1a52)) (q (w 0x194442c877b1a96 0xcb61568131000e 0x17a40a886ad00c9 0x1d4c1458245041e) (w 0x219c36a8a790592 0xccc19888b903ca 0x24c441d8d4b05de 0x1c643a486e31216)))) (q (q (q (w 0x216442688550ef6 0x4c4077832d0ca2 0x22ec07880f7055a 0x1fb445940658a8e) (w 0x15d4694865d006a 0x1c457854703fe 0xa2e6f28ac4806b 0xf2c6eb432d9166)) (q (w 0xcb426c8465130a 0xb243ce87530472 0x79443386cd0daa 0xcc445780351136) (w 0x24c46a582ef0666 0x1dec3a486e31216 0x1c3288859109a 0x22ec15681310a8e))) (q (q (w 0x3bc07b80f100ca 0x331201ac177114e 0x16da032c1bd036e 0x242c09887bb0de2) (w 0x113c1b687e2865b 0x16de2bb83890716 0x18a42178ae9001d 0x16dc227844d0052)) (q (w 0x22122dbc6450aee 0xd042af839b0baa 0x11341bb8629085a 0x18c426685b7139e) (w 0xd407785770c8a 0x22bc01a882902ee 0xab40324035800e 0x1374211846080cb))))) (q (q (q (q (w 0xe6c0d38a1082ef 0x1b2438181008de3 0x1c0e2128d788203 0x29023f1c0351115) (w 0x1f8a3f6c33303c2 0x2840634ac5822a 0x594014800e8143 0x1ec614842f1786)) (q (w 0x1f8c56281ab02ca 0xebc1ed839a8053 0x4f46a3800e818f 0x1f8c01484bf0272) (w 0x89c13287548053 0x4cc5c784d70e06 0xab46578867084a 0x8f4426890b0ef6))) (q (q (w 0x194442c86e3180e 0x4d45af413d9342 0x1dec156813d026b 0x97209ec65110b2) (w 0x135c0f2845b0daa 0x24841fc847f05da 0x32bc0dd813d0662 0x21643bd82ad1342)) (q (w 0x4f6328884d1262 0xbb4359845b04b9 0x1b54198867507f2 0xab409a893110ce) (w 0xa601488b2844f 0x1a6c46c85910cfd 0x3bc437425d978a 0xebe31d83e30f1a)))) (q (q (q (w 0x22ca17cc2f90de9 0xa4457445b8a6e 0xab45154029800e 0x19fe216844a89af) (w 0x301a34dc63b096e 0x2ffa3b3c1530ece 0x4c43c6c2ad03ce 0x2b1669a865290df)) (q (w 0x1d24371843b1a71 0x6f43928bf31022 0x2b9a392c1e7055a 0x19e41a64ad18c46) (w 0x3032179cbc505e6 0x183455782ef0c12 0x189412e42998532 0x2164371863b075e))) (q (q (w 0x296a12ec84f120a 0x16442298ad7866e 0x1a7c3508adb8c4a 0xf8c077825d062e) (w 0x97631d884f120a 0x18943058ccf1781 0x12fc31d83af1456 0x1a7a1d7c1bd120a)) (q (w 0xebc18b8bed15b6 0x12fc31d83e301de 0x189422543af920a 0x213c37183ae95b7) (w 0x3bc58043af90b2 0x1e3a229c63b08a6 0x12fc4d58c290332 0x2b7e1fe83888f1f)))))) (q (q (q (q (q (w 0x8fc23585fb0465 0x16042d486230cf6 0x17ee39d882c88d7 0x31f2179c46b05e5) (w 0x4c414c446b8af6 0x143a416c1e70533 0x101c2874ae187f6 0x1a46200869095cb)) (q (w 0x12fc31d892b10a5 0xa4c0368c3c90a7 0x25f21f1c3e3037a 0x1d4a495c74903ce) (w 0x38044ff497d8662 0x11fc38189ff8202 0x242c3a484d90fda 0x1dec09a884d1262))) (q (q (w 0x2b9e156865110b2 0x97645084cd04b9 0x2f3257bcd091155 0x2bf62278165085e) (w 0x2b9c0a48035116d 0xab44958caf1456 0x216437180070d02 0xafc326884d13d2)) (q (w 0x2bf66a38afc9457 0x2bf2580c139001d 0x229a581cd47126e 0x226c5158b139a12) (w 0x9743264a2b916a 0x28ac57b8a2b11b2 0x28ae08a8b0284bb 0x4d438183310e2d)))) (q (q (q (w 0xd1c2294717855a 0x2f1431288590dc6 0xca445344538caa 0x114e4db845315ef) (w 0xb2409a83ab10cd 0xeae15687030e2e 0x97612e84cd08a5 0x27a442789050319)) (q (w 0x63642a883b109a 0xeaa124c2490551 0x242c42c86e30ef6 0x136432a884d1262) (w 0xaa657b889b062e 0x4f2229cadb0d3d 0x1b8c3bd83ab15ce 0x2134498890b10b2))) (q (q (w 0x114a09ec4d90caa 0x79c10b43ab8c76 0x1a0409e8b1288a7 0x8ba09ec149000e) (w 0x342434f87e30cd6 0x2134498813d099a 0x22e426c863b0caa 0x4f612e82a91136)) (q (w 0x8be2df81e71589 0x261209ec13d1165 0x2bf212ec5bf0262 0x454266863b0346) (w 0x12b42118461024e 0x349427f850319f2 0x242c34084d9000e 0x215c3fc884d1262))))) (q (q (q (q (w 0x18ec58142a98ca2 0x66438bc115099a 0x108c5f042a98552 0x140c67c8b4f0847) (w 0x13640038d2509fe 0x215c3fc82a91116 0x1944426890b1262 0x48443f49b78d02)) (q (w 0x21fe2668af7114e 0xafc01a892b116d 0x222c4db819910fe 0x216442689e90552) (w 0x226c32588b50ca2 0x26de3818ddc90ff 0x17062e083591291 0x2526498890b14b9))) (q (q (w 0xd1c6378d470215 0x1abc13685cc8217 0xe2a2e6c60511fe 0x4542264a5d8ada) (w 0x2b9e266834715b7 0x1364229487f90fe 0x229c43788b695fb 0x222c180881f0fc6)) (q (w 0x21be325887f1136 0xe2a43fc5bf1a35 0x2c4e1a3808d0b0e 0x165a58ec1331b95) (w 0x68c38b4b418c52 0x3dc078833496bf 0x28be1ff8a2e866b 0x7c2154c2a91115)))) (q (q (q (w 0xf2c2a685cd0bf6 0x118443781ff130a 0x17ee0988465008e 0x17ec5f1899b0155) (w 0x118413280470c0a 0x7fc65f87bb08ca 0x24c4485813110de 0x13641548655109a)) (q (w 0x161c1a383848157 0x182422c854e8553 0x21840e185328bf7 0x21be2c38a208a67) (w 0x326c1a38709070d 0x2d62555caab011a 0xe1c1eb839b1682 0x18ec0468b130d36))) (q (q (w 0x73c3f14b41868e 0x22aa555ca831556 0x236c45088d91256 0x221c1d788909157) (w 0x2b343c743af8d7a 0x242c25f8c1109a2 0x1af4098864f109a 0x1e3c1d788888f1f)) (q (w 0x21344f488ab0f7a 0xebe055864f10b2 0x4f60558de50279 0x4f435e8d09075d) (w 0x12fc5608bc0875f 0x18ec1d785a9027a 0xebe2428da6827b 0x2372242c131045d))))))) (q (q (q (q (q (q (w 0x193c42689e90f6e 0x2ac46c813d0156 0x1e3e055888f15ce 0x1ede32a8d911099) (w 0x9043da83f7041d 0xe8c4018b2f0eae 0x21643a48abf0bd6 0x346c42a883b1216)) (q (w 0x195442689310b7e 0x2ac24288dc841f 0xfde44d813d0f1e 0x226c45c87b71169) (w 0x1441c04485827a 0x2b6c44547578716 0x114a3c7c4bf068e 0x10540d6851109a2))) (q (q (w 0x22e4107829310f6 0x1a043c78655109a 0x121425f85250156 0x22dc09e889b07ee) (w 0x83e05588b2827b 0xa2e10780ab0515 0x1c5a1fbc3f30bcd 0x1216445820f0356)) (q (w 0x24c460186ab0719 0x2bc422e8459071b 0x24c42df825d157a 0x1934426890b13d2) (w 0xa2c45c88b50a3a 0x8dc55f425d890a 0x4bc1ad8464846f 0x12fc179859c825f)))) (q (q (q (w 0x11662c38b4085e7 0x117645682e90aa9 0x4f40558459111d 0x27a422e445984ba) (w 0xbce35e82f288bb 0x1a6c31485970de1 0x18ec1a3858717d6 0x97409e8459097e)) (q (w 0x2fac314886e88b3 0xbcc45c4465839e 0x152c2fd838c85e7 0xbcc2df845d130a) (w 0x4c41568d4b05de 0x27a448588590ef6 0x83c329884d1262 0xbcc23288a685e7))) (q (q (w 0x97422c820f097e 0x8641c5413d827a 0x4f609e88b684bb 0x4f2179c3ff0195) (w 0xb7a014c0ab0052 0x1a8a055c6a31616 0x18b419480ab076e 0x18ec6148bc30c4a)) (q (w 0x83c1458029097e 0xb7a145c0290242 0xd4c2a1438d8a72 0xdb41c0435383ae) (w 0x1a6c087800f197a 0x75c10784bf17ba 0x14ec55585b50052 0x148454183470ada))))) (q (q (q (q (w 0xa631d813d0516 0xc4209ec6b91175 0xedc055420f8cea 0x1134312862d11e6) (w 0x133409083291676 0x15ec2b240ab8c76 0x173c57c428b86d2 0xca64a589788623)) (q (w 0x157a22cc0fb02a5 0x176c123445d8aee 0x91e11683950812 0x2c3c232c1e11b55) (w 0x121615680f101ee 0x14e619981ed10a1 0x15842af805b03f5 0x12ce2598c568b3b))) (q (q (w 0x22c22fdc0071161 0x11b2378c8af0052 0x217469c471786c6 0x1c5e27387168f1f) (w 0x11b23dac4e7176d 0x139c61747b78c52 0x200e27184b28f7b 0x1d32428c13f02d5)) (q (w 0x171435a474d89d2 0x5c222485d89b6 0x1ff438c80f902b2 0xa62443c7f312d2) (w 0x2e8a0f7c1ef06b6 0x2e0c0a981590072 0x1a8636386a08533 0x1914290856b0abd)))) (q (q (q (w 0x21c46c688729113 0x14746db85bf0ab6 0xc6c3a1455b8b26 0xe400b8b088e87) (w 0x54c0ac84450882 0x22ae00288b0911f 0x209c2d348ad8de2 0xfbc59045a78eaa)) (q (w 0x252e2b585409257 0x3112555c41d1565 0x27a46874ab38d7e 0x18e2b580629583) (w 0x1382566c4c10895 0x244450b4437886e 0x319a573c64d109e 0x33cc17e44c5898a))) (q (q (w 0x3d46e84af982ce 0x2c3e21084409617 0x2b0a3c5c78b063d 0x2e2c14a4ac3897a) (w 0x1544579854e9643 0x19545bb884e95e7 0x25a44888a949683 0x216a54ac651109e)) (q (w 0x25443b5485b8c06 0x2ff24a8c2ad0eca 0x19140314a4f949e 0x2d86258851280c7) (w 0xa2a5b7c7d916c5 0x350c69f428b8c92 0x297c3454b778d0e 0x156252fc59118ea)))))) (q (q (q (q (q (w 0x4fc4f34b81882a 0x3cc07c86d493cf 0x2e2e33086889713 0x17625c8c4d509b6) (w 0x2e4e2b2855f04fa 0x1ddc3bd88190371 0x2ec62bb8b848373 0x1f32566c6351599)) (q (w 0x1f362208a9310b6 0x28c242dc6451761 0x9c1c24bb199be 0x14ec12883b303b2) (w 0x1dc05043859462 0x2cac2bb8bbc8143 0x293c484429f853e 0xd945d24a4f883a))) (q (q (w 0x214c4104bb78aee 0x214e3228a289043 0xe22188c36f0621 0x79c3704a2980be) (w 0x30741a38c1e9787 0x2f862768c9497bb 0xf842364bed8286 0x11ba5f8c6490abe)) (q (w 0x2e125fcc3df07c2 0xdbc511416982d2 0x190c0bd4a238c92 0x269e25e89a682f7) (w 0x11920bdc42f02f5 0x1d0c07880f70632 0x1b8c17789ad146e 0x2725c2c2ad0ef6)))) (q (q (q (w 0xc4c0c5409d8346 0x138c64a4313830a 0x100435f850e97ff 0x18cc290894a8803) (w 0x88462988989297 0x300e2f9838a9133 0x1442606c4b9089d 0x43c2274c0f8982)) (q (w 0x212260ac643085e 0x29741ba4c238b12 0x324252ec009010a 0x136453f4c258b06) (w 0x10661ec841894ff 0x2e4c1ca83db176d 0x8d43774c2988ba 0x30660888c189857))) (q (q (w 0x19fa088c11102c9 0x109461c467f8c6a 0x329a212c2b5171e 0x8060f382010372) (w 0x2562563cb47158d 0xbea4acc77b102e 0x129c3444b8f827e 0x107436844a78cc2)) (q (w 0x34cc42f4c2f8942 0xacc2324c3990d6 0x119631a8cfe8567 0x35ba61ec6351875) (w 0xccc5b14c518526 0x18a46264c618662 0x31ae30a8c4c98cf 0x1ac443c895910e5))))) (q (q (q (q (w 0x3ac30a866492b3 0x8b40ee4c798c8a 0x201640288fa83bb 0x84a63dc4d90262) (w 0x15862af856100b6 0x134a188c6490621 0x23dc2824c7d8b56 0x31fe265844a91ef)) (q (w 0x11b21bfc37f0899 0x13645ea4c838856 0x191c09f8c9497ab 0x320e3238c82990f) (w 0x2cd2269c5ad09a5 0x4fc61a45ad8ec6 0x2cd6377846e8ec7 0x182423683570a9d))) (q (q (w 0x9f42b24c358836 0x19241b485210ada 0xf922ebc5d70bb2 0x26c1df4c9197f2) (w 0x163462c409b868a 0x15a41884345882e 0x3e4584843e8623 0x120c06c8cd4877f)) (q (w 0xdce1b98c1a81b3 0xaa603e83670551 0x2d7460dc34118fd 0xdac239846f0c22) (w 0x306a62cc1450856 0x249a60dc6350856 0x306c5ae4c7f823e 0x18d461f86ee9837)))) (q (q (q (w 0x3a40074c9d8856 0x3274246862f0692 0x18d42158451089e 0x311c64185230c8e) (w 0x311c63f8c1b175a 0x316463f40e99836 0x3a291ccd3091b 0x18be6238bad01c2)) (q (w 0x2dd2074c52301d1 0x113c5ae8c8306de 0x18d4074848d187e 0x132c5ae40e98856) (w 0x14d611e8534891b 0x123624689a316b9 0x12525d6c8811531 0x112a017c44b005e))) (q (q (w 0x18bc4e14c1b8c6a 0x8fa317c42b1816 0x252a11fc5210ade 0x85410c856506f2) (w 0x86632285210b06 0x88c16a802d0249 0x13644a44125843e 0x3dc00a89a085ab)) (q (w 0x102c050437990c2 0x12bc1c784a88143 0x12be21a8a068953 0x2f5a33ec4350cf9) (w 0x1c4c00748618c82 0x1c4c0eb800e8e27 0x132626486a28e27 0x227644e8007113d)))))))) (q (q (q (q (q (q (q (w 0x134e31f834709a5 0x100c1c08a5d03b1 0x1484541834709a6 0x2526204838a89a7) (w 0x1e4205ec3050179 0x23d416d4a078d7e 0x23d616b864103ae 0x154e176855305dd)) (q (w 0x25e21dfc3bf0889 0x13c25ebc8fb04da 0x13b46434c598c8e 0x165e31c85969907) (w 0xd4a572c4bd15c9 0x191422e43538c82 0x2e060d68b8088bb 0x1322410c6bb1041))) (q (q (w 0x18d42db44c98c76 0x2fc61b78bf08b6f 0x18a213c2ad084d 0xe545db40638a42) (w 0xe861d084ac976f 0x62a256c6451851 0xae0158313049a 0x31f2189c317142d)) (q (w 0x139428a4c298686 0x8b42ed4515896a 0x27e45304c7d8b76 0x321e0bc839a93f3) (w 0x28da64ec16f0911 0x1b8c18d8a170482 0x328e427891110b2 0x1d443f2866d094d)))) (q (q (q (w 0x1f962508a02894f 0x124632382f50921 0x19be337847b0d19 0x21cc0a58a2708c1) (w 0x13642df899b16d6 0x22ae45588ae88c3 0x2e741044a279176 0x32ae1a58540973b)) (q (w 0x25c2183c3070db1 0x1b6632485210ada 0x1fea050c0970141 0x82c4a880170026) (w 0xab40f38d63146e 0x31ca009c1bd0a3a 0x15f46274951821a 0x31ce17a86f492e3))) (q (q (w 0x32b603580f902a9 0x32d600380291189 0x14622d3c5a70bcd 0xf144bc4cbb834e) (w 0x328c32843c5878e 0xbde17b8662878f 0xe22331c4e516c1 0xf8463e4b61842a)) (q (w 0x309410d8a6104c6 0x330c2098c45108e 0x162c4ad861f0c6a 0x31f62c48c4e988b) (w 0x304265fc4c1166d 0xed45d24cc18982 0x16fc4ac4cc58702 0x20642134ccf83ce))))) (q (q (q (q (w 0xbbc105877700d6 0x109a035c1bd1ac6 0x1dcc4eb8d3901ee 0x109e3bb88190e8e) (w 0x1bba3a3c4c11825 0x5e46424773898a 0x10b42588bea990b 0x33562a6898499a3)) (q (w 0xb52409c1e71025 0xb5638787190ffa 0xcec48589b711f9 0xc9469c89810eca) (w 0x6f4156841d01be 0x4c426c8200864b 0x2a0c1a383848403 0x31221c2c63f0a42))) (q (q (w 0x1c3409b49818282 0x107c21083931962 0x35f450b41378c1a 0x1c3648889050b42) (w 0x27124dbc4d917ad 0xdb45a547518ea2 0x2a0e2bb8be6938b 0x26f43cc8d831755)) (q (w 0x15423ccc39f0ea6 0x11320f1c5c303c6 0x86c131434f869e 0x53e152814e84c7) (w 0xed41dd82631931 0xa96319897084c7 0xed61a580870715 0x197a2e1c7f70766)))) (q (q (q (w 0x191c23986170d8a 0x307c0138a2092e3 0x2f43464b4b8c52 0x19b45d5ca55017b) (w 0x186630c86a297af 0x128c27e83a30d11 0x5c01087b897cf 0xe162b68384802f)) (q (w 0xcfa3dcc1750309 0x77c36c433f8f2a 0x31264fb85fc8f2b 0x11aa3dbc7b7182d) (w 0x20c088446b86d2 0xf4c09f8ac705fa 0x17ac11d8b208223 0x359c6b54b218bce))) (q (q (w 0x4c442c877b109a 0x337e31a844e982f 0x7843bd87491739 0x2a1e1d28a8683c3) (w 0x2b163298c171589 0x1d42529c43b14a5 0x15a44304b9d803e 0xda43db48618a42)) (q (w 0x264448447b78c92 0x264625c8a629213 0x298e47f8be31961 0x266a672c1a50141) (w 0x5041b946678cce 0xace15a82b299cf 0x113c674c42d0735 0x15346b64cef941a)))))) (q (q (q (q (q (w 0x33ce0368b8c8a9b 0x3ec00389011179 0x24e608f893899eb 0x23e459f88811a89) (w 0x340259fc4a101f6 0x79c0354cf781f6 0x1fb44908cf280d7 0x109c009820b0476)) (q (w 0x6f43928d691ac6 0x35fa213c1e7055a 0x21ac210890d0dc6 0xab43448a93152e) (w 0x25746494a9781f6 0x1b8c4fa4c938e86 0x24bc4a687d1163a 0x107406f84a11616))) (q (q (w 0xe8c2d14cf3855a 0x128467cc96b1526 0x2ea41d181a899f7 0x20520d4c4a10b46) (w 0x21941f583f112fe 0x32dc3448915033a 0x33ec07a80fd0352 0x37c67987271046)) (q (w 0x107433684d91926 0x7a20d4c4a1055a 0x28b421280fd0662 0x79c28e884b1ac6) (w 0x33b20f4c2ad037a 0xd8466483cb12aa 0x37c3d181e904f2 0x107415683251926)))) (q (q (q (w 0x7a626c866d0942 0x27f45de80511931 0x3ec4a642798826 0xd8626c8c2e864b) (w 0xc6413680450f9d 0x3d407e8a450636 0x19b453f8cb91796 0x107426c83610dba)) (q (w 0xab403543618942 0x26b40a6820a80d7 0x1dec3a486e310ce 0x21641988129025a) (w 0x79c3298c010f1a 0xfc62728c8487d7 0x5d43e9862101d9 0x274a076c143021a))) (q (q (w 0x24e46098611165a 0x10ac38280ed001e 0x7b43ec870081db 0x168e19982670b96) (w 0x1c0236ec3791101 0x172c0f6870195de 0x2e120f6c33304ce 0x9945454727837a)) (q (w 0x1e3617782ed060e 0x125c3438ad70899 0x842968b1e8d0f 0x25a44d08a95088a) (w 0x592296c651109e 0x268a3d1cc19179a 0x260400747cf897a 0xe0208bc1171a1a))))) (q (q (q (q (w 0x28ec14c47d386ce 0x1f661588d728533 0x2e82411c3bb0b75 0x1462433c57306d2) (w 0x16ea28bc5170916 0x138c6084915845a 0x285c12082ce92ab 0x26449742cf8636)) (q (w 0x27f66928b4e9347 0x1bb250bccb511a1 0xe9c5cd46ed81e2 0x2b5e2518d889477) (w 0x7ea58fc93119b9 0x18c54288851352 0x15ac29086450b3a 0x1f1a031c7910d7e))) (q (q (w 0x2daa497c92f163e 0x19f41cd4b1f89b2 0x2e1621a8c048cfb 0xe6a5cdc5b90061) (w 0x1c466435186a2 0x2f2e02c88b09753 0x19b465b814b1525 0x3bc3434bcd8942)) (q (w 0x6f44828a6b143a 0x304c4a8800e8d0f 0x103e2078518980b 0x11b4239815f1729) (w 0x191462683690c52 0x11bc3148168972b 0x5a61b784e71446 0x2ada511cc6b156d)))) (q (q (q (w 0x5141b94c118c6e 0x31ae26689c286e7 0x32162bb83690959 0x229a65acab70c2a) (w 0x214c65a4cb780ba 0x23f402289c6996b 0x271e26c8aad19ba 0x1f5443880f501fa)) (q (w 0x10742508b670f9a 0x2a1425647cd8b26 0x18a44ba4aad8aee 0x32ee6f98cba96cf) (w 0x7dc1c485ef0ac5 0x24542fe4cc980fa 0x22c248ac21303f6 0x1f9e25080fb0fce))) (q (q (w 0x24be07d892f1161 0x24bc4b580d51799 0x128407d841d0fce 0x221206ac4d908ae) (w 0x13c442c3890bde 0x148450c885b04fa 0x2f3631b8c7284fb 0x158c2f882770491)) (q (w 0x43c16f42498426 0x48c17d45f18572 0xc82639cd47089a 0x30c60de8d391862) (w 0xd3a5f4c63517d1 0xe221a7c39b13a6 0xe1c2b18cf3818e 0xdb403e81f719f7))))))) (q (q (q (q (w 0x7c4e34cfd980a 0x24c44bf8703087e 0x271e42f88651216 0x3a67fc8531119) (w 0x47e6358a59023e 0x31ae0ff864b12ed 0x31ac45787d719fd 0x271a3ebc5790c8a)) (q (w 0x1364477841d0942 0x222c5e58a66938f 0x7723ebc7d70af2 0x7765428ca90aba) (w 0x31e44a785ef08d5 0x25dc2bc87d71116 0x2e4a235c1ff0c96 0x191463c846b03ba))) (q (q (w 0x192c4bb8ad318b2 0x185430b8bf103fe 0x1f5c2bc888b05f2 0x25dc1e988b283bb) (w 0x222c0ee81ff0c96 0x2f4c15541dd8fae 0x1b8c0f081350e86 0x296c61888110ef6)) (q (w 0x7860de82ad0b26 0x9f217ccba91181 0x1484322859d150a 0xbea1e9c7910ad6) (w 0x15c455986690c6e 0xacc178446b8d7e 0x124c28942b385da 0xbb60d5891d1be6)))) (q (w 0x28aa249cc3d115d 0x15760d586350982 0x2c7469084670959 0xcec19c874f0a36) (w 0x78418d890b1086 0x19b429288011152 0x7861568577083a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8120885333),(3,16979255381),(9,463926290983329833),(11,544973491284549637),(12,455616643811156765432519368796),(17,92914571714612),(20,139102516093015),(21,76170444013854373186896020),(23,5071206582755589413970745469608070),(24,604186074354943536044875022504),(26,9335092931777203462169),(30,132506654990502),(36,130868802688602808906743815),(42,113260906021007),(44,141298586280021),(46,8412530502476195242009),(49,75264155698220741342593177),(50,6287762396230233434063541922578436),(53,3800484171886341857302),(55,1085463728806428817),(57,851279296895164548),(68,720660063086346385),(76,15827743312241110491157),(77,1062970472298815621),(78,122060555886739),(79,1139547610426024089),(80,112710680453255),(85,1139542662422634677),(86,1842018978516606982),(88,7674638264415596716172),(93,33853944789827131569438764),(94,940872213290248463011321118766),(96,9003096601389706879145),(98,53198897996225465208152199),(99,131406270963909),(100,7674638251220450508936),(106,5192893615756072842386915543392281),(107,1153045214296375456),(108,28715161434176124608938005),(109,139104932995124),(110,1531276106215891012),(111,3468379744108309454855),(113,36573769570975876607320084),(114,102266997989525),(116,16711868629),(117,9187550532977523703905),(118,14899929301),(127,101167217770649),(128,3099161102320341663748),(129,9335151509363248971948),(133,626467786025566787826424807577),(136,614088083253666111680960266393),(139,968375087102427289),(143,1139547609352544390),(146,4706043967822816349814028070174856),(149,1112492474403037332),(151,12618036868861837647879),(154,1396163716596441095),(155,767548819398377819150462844952),(158,141304224686200),(167,132503634845841),(173,10330613552982870097937),(174,14020088513050473570349),(176,1044961022799421573),(180,74357498236005118887190696),(185,9335137996365948010660),(187,188022595969046),(189,117111143178387),(191,66800826099900788803485832),(193,4949472500775113761823840770670740),(196,1099005318040723589),(198,13909353997715435724841),(200,67102983767830900373586054),(203,1720442135448633391),(207,7231862348606625349765),(212,2535578529251983278750913217765400),(215,5132053817309163456362007521337513),(220,1400681613432176678),(223,1121522216397611177),(227,10773389486384832880644),(238,136904701190168),(240,22747295634842134451738275440054320962430881349673),(241,13208377720165357707305),(244,309515538777350548311477919768),(246,15681453008141989330991),(247,56630687506439),(252,1121523316177625223),(256,4169428084752130580505),(258,1603338098971279396),(259,14094897806459651350560),(263,7220842386305539962291256897683492),(265,101716705206406),(267,1860048775423967270),(268,9187519006127777194121),(275,68627683109178089190448953139625345028),(277,220455974060076),(279,544997684231348246),(280,138551150149807),(282,16980336855),(283,13577312604388663336997),(287,1139537714687090857),(289,1085468676608802961),(291,8892375605099149762725),(292,5213153742139479560082066874105990),(293,564564738657337358001124933777),(295,11363685274753373192237),(297,141303419248764),(298,1139547610023633080),(302,8560226106688281059493),(305,633898146455049163783311663273),(307,170427658133519),(311,130870278536229392593764366),(312,126455716831366),(313,609139345669368582630597296297),(316,5192893615759947235177922301583520),(318,636376444643545101319953498280),(319,122060220457095),(320,12581165902558564524052),(324,1860055372158091323),(325,1040455773166313638),(327,76473450466227646140825776),(332,58492928527078490931552604244706271252),(335,75263860482750570516496517),(338,1121528813736173783),(340,8449568166842706763911),(341,25691813727839492241530886),(345,11437260573068826427396),(350,2793783),(354,107598124629395036313116693),(359,14020912673427523215380),(360,125908847091925),(362,1265564827444174880),(363,846777897163456660),(368,5111771407403501709985382514794660),(370,1261030437799796743),(371,1860040527677202491),(373,127008694263955),(374,17181712537),(377,7637744768020833747084),(379,9445854497302811943065),(380,1139533865390080096),(387,170428396429334),(388,14020376745076497195109),(389,14020088513049668231213),(390,762659319474357767117593583620),(391,130870721258093759498174490),(392,1085494519158989007),(393,208919893876844),(394,1076487318427402390),(400,13134644792563807584292),(402,28413151353713248545480726),(404,68727597809758),(406,124825354434387695450136580),(410,1842001386330562566),(415,1787984032748314628),(418,1153054011731288209),(422,1031444175731146949),(423,981901830580764805),(424,1031444175261311109),(425,8707894651364685815941),(432,4612122915425703338016),(440,74357129229057803783684231),(441,127008023134343),(444,10330721645971466559493),(447,990909030036832393),(450,623994323872435739779399057576),(454,604186376475573839181181763732),(457,224306412503116),(464,4575211414528975315022),(469,9445872497405590012092),(470,129661279064764051601522700),(471,544996034964144169),(474,1044961021591363717),(478,10330320810210796642311),(479,841827035144207538489986850822),(481,123710025187532),(482,210015110176847),(483,68727597342765),(486,9187523510829667180641),(489,9187559539626887987368),(490,129661352860747545828704270),(497,42540427859474804971991535024592814097),(498,1071978770998018193),(501,544992183317766169),(504,137454054760658),(507,13577312605488510771217),(508,210014103388219),(512,9187564039927511089359),(513,1108018014988288207),(519,9445746396615486472337),(524,8855446084306689687696),(529,1540282755714834457),(530,549493036447744019),(531,4132534598801453031449),(532,108312969494662),(539,3542202753600629358668),(541,1333088032240345093),(542,15033163863),(550,120960574849172),(553,1860048775423967273),(554,1130537661654278292),(556,10330559516384881221654),(557,139104932913248),(558,1121527164602958022),(559,1932095923027591238),(560,2474733777227801225469692737691669),(562,1153058410315260117),(564,1153058409375523029),(565,9187564043226246873240),(567,122060220711062),(570,123709488226454),(571,139104798548121),(575,210013029638203),(576,12987016787981436035104),(578,983018085083673099553510465557),(579,127008023158934),(580,1891562427138105370),(582,122609976647828),(583,1121489226686472340),(584,136903627546793),(585,140754200354900),(595,63140865380787426840692800519594786862),(596,1567320846489067604),(597,12544204851622588293140),(598,616566683673625961724894675142),(599,74357940935342691024519315),(601,1153060607929073883),(605,1139544861982810300),(609,960734561463297069618152284164),(610,123709957972128),(612,9335178530960543686844),(617,334877896749667494202868563725466419396761),(619,1387164214594281513),(632,1121531562716209305),(650,140752589643984),(651,1153045214363517088),(655,16980353230),(657,15369691349),(662,2535600815799283397986864773562388),(665,881497936505247464562423439365),(666,13134568224770857869357),(667,139104932913377),(668,549499634591768623),(671,1062977070777794724),(674,12147925126),(678,103367253218159251729735705),(681,93702598165043754723098630),(684,1013430876867526816),(685,4612194981816908365865),(686,136904298897561),(688,74357719601440902302081201),(689,1071984270166769830),(691,8523422683936004055175),(715,1139538264443338957),(718,74357719601440902301991080),(721,15681344921750932439087),(722,108202661339683947062591529),(723,61147003104704680988952183158996320300),(726,13209264929291949719559),(731,9187519001181854236820),(736,13208377720165559361615),(737,1044961021390037125),(742,115465919294318281243648078),(747,1080995317578129614),(753,959367887847833774),(754,1639378441399312433),(760,9002970478057132163219),(762,636377351706831180215142916232),(763,1657386792527716423),(765,16980295765),(775,810742502202318983),(780,9335178530961013309619),(791,1121518367771648213),(811,115154353777909426801123369),(812,140754200477925),(813,1715922041267961924),(814,15238055566997742870553),(816,37783101318059662709833774),(817,1153045214363558048),(819,14094924823110016024646),(820,140754200363192),(823,1711436584253612092),(824,34156213174251582665654304),(827,11363649242107861958661),(830,609140252142259762632718696595),(831,1121517268192895172),(833,123710025089228),(834,1720442132025958439),(835,1032506372676074090985997901865),(839,1121528813937500344),(840,1153054010859290831),(841,140752589652175),(845,139102919499972),(848,76473708756679523212951740),(850,11363577188362316300313),(851,1121528813467402409),(868,213856219611140),(869,12986944728737727643665),(870,216055242866692),(871,73753035303663852371386405),(872,29319919527918515347783700),(873,210014103674971),(874,222652312633348),(875,7748447747163028619411),(876,127008962699430),(877,1878069772278399068),(878,119996218318397917056147479),(879,544997684231667760),(880,170427859386390),(881,3547445),(882,10368115131538421243929),(883,828761848916770969),(885,3252489),(886,3431405175223001194502),(887,119861197504711),(888,139102583201876),(889,3318029),(890,1121530463137497257),(891,138544975421525),(892,3318031),(893,3547409),(894,213858904293420),(895,216057927548972),(896,1052364497245823186497387675662),(897,188022797295635),(898,14899929223),(899,544953148775776276),(900,127006948868228),(901,3172948079714691497988),(902,1878069770869030957),(905,70126147164364877029589126),(907,1108009217821393103),(908,3547417),(909,34156250045217882449068076),(912,3318043),(913,3350811),(914,486445391383273513),(915,130870832114194737724071958),(916,3318049),(917,3350817),(919,139103590523025),(920,3252517),(921,1121528813467713696),(922,732948758531360015135107252228),(923,3186983),(925,3252519),(926,3285287),(929,11363757328498919055401),(930,2892073),(931,15101239429),(932,3547433),(933,5054687120266182729750),(934,140754468741335),(935,217707194990636),(936,3320792278522472734724),(937,222105241501740),(938,224854020571180),(939,127557309071495),(940,132506520756388),(943,118203875909655),(944,123707407540377),(945,118207768854673),(947,2213847997219260776468),(948,4612100396326377136148),(951,14056905428455328612372),(952,14020088513050473963612),(953,8302034752147771941024),(954,3137847),(957,3547447),(958,222657145061452),(959,14942268070955837972498),(960,14647120165776485146642),(963,31133160660864922755940356),(965,1842040421409570860),(966,11437539805592176336918),(967,267425577478387965482737369108),(968,140754200355045),(969,8560325195776425787526),(970,127008962699303),(971,9335137996365679403184),(972,63140865368403492533226020150628941828),(975,3252551),(976,3318087),(977,720660063086346386),(978,14757823148216879308818),(979,27204004159657834113449988),(980,1855536378965319712),(981,14429888659),(982,129661795582611912733114394),(983,218259904036963),(984,224307217989731),(985,216060880781411),(986,1153045214095073440),(987,1071984270166966487),(988,990879888885047436),(989,1860038328989302806),(990,9445746393866841620625),(991,1878068121400131634),(992,123709488275664),(993,77380587498732848476881044),(994,3318111),(996,3023189),(997,127008492937429),(998,309519165702428381886611365924),(999,123709353992340),(1001,1044949476652384391),(1004,15385134050510213914643),(1005,101165338640532),(1007,1085494518890045575),(1008,117111210000518),(1009,1139537711398584407),(1010,4612235524108890841148),(1011,64682143472296984890777622),(1014,170427859460137),(1015,1085493419378909320),(1018,945861454206631246657212915806),(1019,129757741392005),(1020,3514721),(1021,30528992813381748808515604),(1023,13577312605487772336145),(1024,4612194980714644938793),(1025,1153060607929049303),(1026,563001636306796566),(1027,633901773896676373164203933900),(1029,1661881595122647120),(1030,3449189),(1031,3481957),(1033,4058747622506614882345),(1034,6896328780477671077391603794493444),(1035,3449191),(1036,3481959),(1039,139102516609205),(1040,9335174029560744943764),(1041,1135037413527888044),(1044,139104932995303),(1046,463918595072925721),(1047,544968543817842708),(1048,1112516666678870180),(1051,1044962121102721159),(1052,1697919189174059056),(1053,3481969),(1054,66524480446484),(1055,936845489315389572),(1056,1153058409375244441),(1057,1860053722890649650),(1058,135805055344773),(1059,1085491218543353992),(1060,1139547611097530583),(1061,3800484189479333339156),(1064,968375085693083784),(1065,136904701550776),(1069,9187519004479382159494),(1070,1720437186572705854),(1072,1085494519158710445),(1073,1531277205727518788),(1075,1085494518219407493),(1076,1927609368179343420),(1078,4501514520123564343376),(1079,1031448573777354916),(1087,1720437186975457367),(1088,218254736023556),(1090,9482702941754288881800),(1091,13023815693936053395461),(1092,1121527164602982598),(1095,6896712539471997906047565113270292),(1100,4990047236197707014388537823101064),(1102,1139528367697362984),(1105,1153060607929049296),(1108,1020100375804530819952653279273),(1109,14363033721),(1110,16980295801),(1123,9482747966750479745108),(1127,70125593703468927250366550),(1137,1783494178157273166),(1142,130857387729111),(1143,4612194978517433884692),(1144,12618036870511105556559),(1145,1139548160517644476),(1146,8449455563656137965702),(1147,29319845686869884097708052),(1148,309514329740841444447195701270),(1149,210015110283326),(1150,1540282755446382614),(1151,210013029818430),(1152,4612122915425703108628),(1153,10268852361),(1154,3416421),(1155,34156213174253781957345348),(1156,544982288182976537),(1157,3383639),(1158,3383607),(1159,115456917274196513584152620),(1160,3416445),(1161,37783433305411993916112928),(1162,343044673677466950525525291230478518771846),(1163,37783433354953239219109920),(1164,37783433323428041827393568),(1165,125908847075461),(1167,1720443784716410942),(1168,170428396429350),(1169,36876406926329292692013126),(1170,74357719601440902302277839),(1171,117107988676740),(1172,17181941985),(1173,13577312605488041173069),(1174,170428463489046),(1175,64682143530850379264073753),(1176,3383679),(1177,3137917),(1178,37782363340203724858834988),(1179,10268893316),(1180,134154714497157),(1181,117112082702469),(1182,37783433377478385121067088),(1183,136901614051368),(1184,1013431976714780832),(1185,141304224751712),(1186,141303955292256),(1187,101715093651496),(1188,1085495067304034440),(1189,1121523316177797284),(1190,3468402264857574031380),(1192,134155184283795),(1193,136901614051380),(1194,9445818456959310586071),(1195,4058720597062372016160),(1196,549499634591449126),(1197,1153058410315186389),(1198,3121461),(1199,10805780576),(1200,1121531562514907305),(1201,9002857885867424759941),(1202,4612122915425703338009),(1203,140754199969961),(1204,3416405),(1205,29319919527918515348176916),(1206,15637184552),(1207,9003074083391570215081),(1208,623997044287584782869151137942),(1209,15827743316089871400992),(1210,127008023134358),(1211,101712878960664),(1212,210015110414430),(1213,1720443783441145871),(1214,222105577046060),(1215,3449173),(1216,968375085693083783),(1217,1121520016703504534),(1218,14094852763866106617878),(1219,1333122117772058660),(1220,1121531562716471480),(1221,2892085),(1222,101716972601368),(1223,1098999269653364941),(1224,986405429000274068),(1225,544986138151632964),(1226,16175022289),(1227,140754199945385),(1228,9445872513900344090685),(1229,1720442135448969310),(1230,140754200436920),(1231,12987016787981905371153),(1232,66524010545172),(1233,129669838502642387056762905),(1234,127008694296791),(1235,9445818456958840709280),(1236,1044949476048052359),(1237,1153054010859290784),(1238,169328347742228),(1239,141303956250748),(1240,14094470034314442293310),(1241,4612194985664729186352),(1242,34156213174254881468891184),(1243,1720443783642538031),(1244,12618969113984703545351),(1245,1657386792192180272),(1246,3320765255823988736044),(1247,1153058408234393753),(1248,9445818463007429730480),(1249,1121517267924459668),(1250,1044962121102794887),(1251,14056981996249016885333),(1252,139105066664108),(1253,84122572750983),(1254,139102651064468),(1255,139102516822164),(1256,121510666346702),(1257,14832804046),(1258,127557107761288),(1259,3416373),(1260,1153060607593439420),(1261,13577312605485356417069),(1262,135254360342663),(1263,3514709),(1264,1153060607592603709),(1265,3449209),(1266,140753663434912),(1267,123709488152729),(1268,3383655),(1269,4612194981816908029993),(1270,210013231210558),(1271,30830929165428868816117799),(1272,1531270607113969684),(1273,463918595878305799),(1274,11363433067675876753413),(1275,131407076188334),(1276,633901471333153050184327495877),(1277,3137895),(1278,7139715218935050295962471324303392),(1279,402914927172199259859320345741439292030982),(1280,1860047126156558406),(1281,563017031751532604),(1282,1391681012522254396),(1283,1121528813870424289),(1284,981901830580748422),(1285,101165808427141),(1286,14295867540),(1287,1121522214585303173),(1288,123709823770784),(1289,117108257235078),(1290,10268876934),(1291,1139537163924217958),(1292,1121523316177813670),(1293,1607853794636169276),(1294,15385071001762416369684),(1295,1724931989905834064),(1296,1044961022799683748),(1297,1121523315238174888),(1298,33854018585810625662386222),(1299,16644751572),(1300,127557309087753),(1302,549490835746865190),(1303,932341890627543176),(1304,623995533130310267332200071364),(1305,30225285519868054475153412),(1306,25636356155),(1307,169328817643556),(1308,3689754181594427990020),(1309,4021768548371941965830),(1310,633901773675297423283573186764),(1311,1261055726097432584),(1312,170428463489062),(1313,13134545706772720951337),(1314,4501442454832206561312),(1315,3514711),(1316,3468379744108309430294),(1317,1044949475913769093),(1318,139102516822037),(1319,3210116313280722411545),(1320,558480992504332325),(1321,732885892617803082095596290054),(1322,208915598770268),(1323,1531278304836354068),(1324,16980287635),(1326,567041223198826934165619024005),(1327,7707939643711728517207082341998714),(1328,633901471333153050184327495884),(1329,115456585160745593109839916),(1330,1108009218089869510),(1332,1108003719121911955),(1333,15385147566807594008612),(1334,6247616059698611166934062447607828),(1335,309521886228302928163606331430),(1336,16712114228),(1337,136901614182452),(1338,1112492474403037348),(1339,40546159957512829663711936759556907028),(1340,218254266122244),(1341,4990062092083231716573771790172182),(1342,9187541525778134745284),(1343,4612122918174616682528),(1344,633901471333153050184327233708),(1345,1121523315238371524),(1347,1711436586065436741),(1348,1531305793096949828),(1349,558479892791279653),(1350,558480992504234021),(1351,1387155418031357977),(1352,1711498158918287452),(1353,37783433354950489835978772),(1354,4612231013362102345748),(1355,1393962650649888645693389290809693627476181017),(1356,217709342736460),(1357,12685058222),(1358,4095641104608263618604),(1359,2941239),(1360,139103053717710),(1361,222657614962764),(1362,9002839869819446468756),(1363,11363577184513824161817),(1364,326710787636558590257965622374332256813188),(1365,27808503967428858670661652),(1366,616566683931880378756828397742),(1367,3210102802481169088534),(1368,217709812637772),(1369,1121530463808970977),(1370,136900540309654),(1371,136905574113464),(1372,4612194981816907989030),(1373,1387141674538803220),(1374,1612350795918647366),(1375,1657386792527913008),(1376,1860096055095124069),(1377,1153045213960839328),(1378,4464575984430636802070),(1379,127008492937348),(1380,1153045214095081632),(1381,1153045214363574432),(1382,1121520016569286852),(1383,6287802010311490584249486452924437),(1384,9445872508951536099516),(1385,136904701681848),(1386,1121528813870391480),(1387,37783027504065619404734508),(1388,68727597662268),(1389,120960574849177),(1390,544987237797478422),(1391,1085495067438268552),(1392,1153045214564942031),(1393,68727597678654),(1394,1153045214564884685),(1395,68727597793340),(1396,9076843046387410083975),(1397,1022420481855627428),(1398,9445818464106740195504),(1399,210027525054511),(1400,1612349146651205670),(1401,108210888628097960200814670),(1402,1085494518889906311),(1403,16980090932),(1404,9150395796464063398036),(1405,1841994790200295428),(1406,15237519568273341603881),(1407,131951059410985),(1408,84122774061188),(1409,9003002016997009727636),(1410,136905372737720),(1411,12987070831177568526368),(1412,3136320334185749331972),(1413,1787975784867209222),(1414,9076766467046702309459),(1415,1531274456545263635),(1416,936845490254913669),(1417,1031441426616230041),(1418,15090697706921468829704),(1419,1837530776884428881),(1420,123324527422131727460188241),(1421,12986944723789791100945),(1422,218258896773124),(1423,4501501003276630024224),(1424,911158025127088011675156414480),(1425,13134644792563942072388),(1426,117110136283270),(1427,1612349146651205673),(1428,118211795656837),(1429,127557107327109),(1430,135254360342735),(1431,37480722248671019093557292),(1432,12544276913065118244884),(1433,1585320401255964704),(1434,999918978473754774),(1435,1098999269653364917),(1436,1711436585461653564),(1437,139102516822197),(1438,1080994217999442092),(1439,20771155060629283925532438273215111172),(1440,68727597793372),(1441,170428463259667),(1442,6287802010311379885769544899379204),(1443,14429642884),(1444,9076798001593969688708),(1445,574473397090852727759310225545),(1446,8560271153131190100104),(1447,4575211414528975290444),(1448,4575220423377497473100),(1449,1318928),(1450,1612345298226036777),(1451,936862535100989575),(1452,139102516822221),(1453,122609976590540),(1454,14967038156),(1455,16980287641),(1456,8560226107787792687271),(1457,274751466596843564),(1458,8560316187477793636484),(1459,127008828481686),(1460,544988887400448032),(1461,4501501003276764282912),(1462,118211393142934),(1463,886458763679656441239577174060),(1464,1711436584052031547),(1465,936845490254921873),(1466,121510330745036),(1467,62646157157863179051887670006819299381),(1468,1711436585461653596),(1469,936845489315389576),(1470,118207634522244),(1471,210014908588079),(1472,123709823836305),(1473,12544240884268098854917),(1474,75567051244920453478105235),(1475,1878069770868924493),(1476,1824004580007124998),(1477,7707625171273862982956177433247790),(1478,4132331908230449299472),(1479,968375636791197847),(1480,7707625171273863005476925288693806),(1481,74357793388417197140459718),(1482,41377089721584384904641655137432182928),(1483,959375034069352613),(1484,127008492937426),(1485,41875631369449486008200257408884637864),(1486,3320792278522472734741),(1487,10330559509787811454981),(1488,127557309087877),(1489,841829755485587614731245502468),(1490,8560316187478465282246),(1491,544953148775759880),(1493,114852565098897935287353390),(1494,3320765255821773955076),(1495,1603340847884836932),(1496,623995533130310267332200112324),(1497,2515249074903823188992562502352900),(1498,841829452995864751357164568580),(1499,9187519005579833639119),(1500,140752589545632),(1501,4612194984565821636688),(1502,1035950524204638342),(1503,1121513419298078868),(1504,76473782561672966145056988),(1505,1396172512890789910),(1506,9445872513900143747292),(1507,1108009217821393049),(1508,8892375604549394137252),(1510,136904701288617),(1511,136905708314808),(1512,828750302635262087),(1513,1387177408666705956),(1514,544988887400505424),(1515,14020088496554443702318),(1516,1860038328989687830),(1517,1121526065091354820),(1518,70126147105799939059515524),(1519,1121527164602982497),(1520,135254628819094),(1521,1720437186371412047),(1522,33249260510085932839911446),(1523,114860939934234693262360653),(1524,1121517267924459716),(1525,125908847075538),(1526,135254628819091),(1527,9445818463007429894320),(1528,8560329705974398599375),(1529,1603340847884836900),(1530,4612122917624860639254),(1531,68727597809726),(1532,131406069620886),(1533,1531276106215890964),(1534,1540278906820018201),(1535,1108009218089869462),(1536,66524614664230),(1537,9482711951704604573832),(1538,134155184283782),(1539,169328817643540),(1540,1098999269653364869),(1541,1121517267790217349),(1542,1098998719897550996),(1543,1013431976244936864),(1544,136904701313205),(1545,14765695109),(1546,120960574726291),(1547,1697918088252801049),(1548,87971199107205),(1549,1121517267790217412),(1550,125908377288852),(1551,70126147096801536703266948),(1552,1044962121572974728),(1553,139104932995287),(1554,1121522215592526022),(1555,1062977070777933988),(1556,1099010815733571789),(1557,139102650990791),(1558,1153058410180968663),(1559,37782510954693660795731988),(1561,139104932913336),(1562,108207937653510898394652755),(1563,9187325324955051303060),(1564,1715931938080210966),(1565,140754200461543),(1567,1098995421161300116),(1568,1121523315238346888),(1569,1878068121400131637),(1570,42540407648904413800659071941314289833),(1571,1121518367436087431),(1572,596758434119235748100778098862),(1573,1080994217999245484),(1574,1121523315976626344),(1575,9187577559523157352663),(1576,10920981420936486133777),(1577,1108003719927357575),(1578,8855513643248164126856),(1579,140752589668572),(1580,1121523864993964185),(1581,139102651064525),(1582,12987016787982039588881),(1583,1085495067438252168),(1584,34638710341676),(1585,14430101639),(1586,15101255815),(1587,1121523315238396072),(1588,563016481458937918),(1590,125908847075476),(1591,1031445275242569881),(1592,1153045214430625945),(1593,8117526766917388664965),(1594,138554573168781),(1595,125908376780947),(1596,9187550532977523359841),(1597,563003285574238233),(1598,1121530463808921815),(1599,14295408774),(1600,123709957996749),(1601,136903896260761),(1602,75264487748622920126750932),(1603,13826097307),(1604,127008022667411),(1605,1121523316177952936),(1606,1121517267924459673),(1607,8892253978219376681096),(1608,8191322756459667832977),(1609,37783433282871452972195881),(1610,1108007568822427798),(1611,131407076245681),(1612,1085495068646211720),(1613,125908376821907),(1614,126947615437574834867355666),(1615,9187523500931043066009),(1616,9335178535360133562461),(1617,207266330877997),(1618,833231907600007191),(1619,12618969113984703447062),(1620,131957436039345),(1621,9003056068993060470917),(1622,10330559509787341668357),(1623,544991083806138388),(1624,405366852517617708),(1625,1153060609606778932),(1626,9187559539626821214392),(1627,8412152194057900466201),(1628,4612181467719021535264),(1629,140752589553870),(1630,15101280465),(1631,1099002018432434357),(1632,1153054010859307221),(1633,1099002018432434381),(1634,8560316192426536075462),(1635,15385147558008279416877),(1636,77682376285845572910653575),(1637,1337629569381580838),(1638,1540353673946349590),(1639,549501283858890793),(1640,125909182669013),(1641,125908511531156),(1642,945889556972060246200029601814),(1643,37783101291036414604386329),(1644,40546159957512829663820024801894563925),(1645,1720497661390233703),(1646,1720443784515035223),(1647,1121517267790217364),(1648,1121528813870293176),(1649,1153054010859290777),(1650,13758505095),(1651,1040449725516685447),(1652,117112150016204),(1653,1333140808999944228),(1654,1585320401323090000),(1655,1098999269653332116),(1656,2941237),(1657,8818588622206772224136),(1658,436896998315434009),(1659,4612122914324513988633),(1660,4058905787589032694204136238400230934786179092),(1661,8560329701575210877064),(1662,73753035326195055722143913),(1666,1616859344019447902),(1667,1837521980522930254),(1673,1585320401255948368),(1674,1657386790648406055),(1676,7464233777429770628539699872514124),(1677,210014103625815),(1680,3505273228957730586668),(1681,1022438075987951764),(1683,1044952224826982533),(1684,30829305680793252013326340),(1685,161082346160172),(1688,15238406781248626540566),(1691,67077121941551),(1692,11363649242107862130708),(1695,767560607753329674936702705717),(1696,13577312605488510918735),(1697,1697924137312157775),(1699,120960574496901),(1700,990909029970133125),(1701,1396163717401845785),(1703,1153045214564884640),(1705,828750302635253896),(1706,1396172513494868009),(1707,9003096605238199337156),(1708,10330559516384411435016),(1710,136904567349432),(1712,140754200338616),(1713,1337625720956297257),(1716,463926290513526825),(1717,1860038328989302809),(1718,1540284404713701401),(1722,126045163959114853190877234),(1723,15385025962469554118706),(1725,95668787273879),(1726,1603336999258267693),(1728,9445818464107210014865),(1729,1711436585126027349),(1735,34156176249234388490338350),(1737,2140029502324100751364),(1738,1216014784571498502),(1739,1720442134777831503),(1741,10330559500991047294984),(1742,13134536697925339521029),(1744,14647975820014911651844),(1746,14020088513050138288205),(1747,1612349146650951721),(1748,1657386791655301168),(1750,25636487227),(1751,1711436585126060123),(1753,1711436585125765173),(1754,27203708975711765798461486),(1755,1720443784716410974),(1756,1657386792661942317),(1757,143614948827523311392039944196),(1760,30829748429675369062522886),(1761,13909408048608216727629),(1762,1612356293946564646),(1764,558479892791279660),(1770,1711436585126035507),(1776,210015110160455),(1777,14094852772111974023247),(1778,141304224686176),(1779,544987237797503001),(1785,15101305038),(1787,10330361342607443001351),(1790,945862663575195233759448121438)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693708 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x76442d839514b9 0x2e6c20383431296 0x1484031822d03f2 0x229c0f088b50c66) (w 0x226c322857709e2 0x78645788b91162 0xbb617686bf0aba 0x22f4176836913cd)) (q (w 0xcc419988b308b6 0xbde31b82f685db 0xbb644581dd05d9 0x229a233c2f7114d) (w 0x794155455d89e2 0x1a1c45488ae8557 0x20042c988711262 0x15dc3db81e08af3))) (q (q (w 0x200418c85dd0d02 0xfec67741e19136 0x18d426081150a22 0x65c26885bd03c2) (w 0x6c42bc88fb0d62 0x22cc0ee889b05da 0x8b454041e19116 0xaaa2b0c5610b3a)) (q (w 0x290469c874317a6 0xab43bd86e30fda 0x37cc28942ab837a 0x21e435b84d10362) (w 0x15842de85cf0556 0x2acc4ad8615115e 0x22e42b88ad50d7e 0xbb4322852503c2)))) (q (q (q (w 0x22cc0ee889b0d02 0xb401541e19116 0xeec4a581b103b2 0x8b40188b9b076e) (w 0x18cc15f868100c6 0x22d4503856b0a42 0x222c45981dd03c2 0x254c608402b8cda)) (q (w 0x222c0158031914e 0xac29b88bc8057 0x339c007402b9166 0x10ac4e18c0b0212) (w 0x146c49887f480c7 0x34e43fd87650c06 0x306c227833701de 0x26a2084c1bd055a))) (q (q (w 0x3c1b68b9307b6 0x1914314842f01d6 0x784084895283c3 0x15dc26c88531a8e) (w 0x18c401580631162 0x18e0ee889b116a 0x1c45881dd18cd 0x42645e8063115e)) (q (w 0x27c65a8b8f12e9 0x22bc00388b10212 0x18e45e81dd00c6 0x1c1ff8b951161) (w 0x133428f88af176e 0x15dc01584f303ba 0x18e45e80631866 0x42a04fcae91395))))) (q (q (q (q (w 0x22c400388af099a 0x22f429081dd1916 0x25c2031c0630ad6 0x13cc340813f06d2) (w 0x4262bb802b00c6 0x42445887cd0925 0xbdc45a88a7037a 0x13cc32286c50f22)) (q (w 0x18c34081dd1136 0x30a2031c02b1172 0x7a445e41098c66 0x18a404f410b800e) (w 0x2544227834f001e 0x191431a84cb022a 0x27e1cb83950ae2 0x77444d810b0055))) (q (q (w 0x18a40af84728217 0x191462683691882 0x191408588b10cca 0x18c04f88af0ae2) (w 0x7a4458410b83ba 0x185431888bd189a 0x18c04f88af0216 0x27e01581dd1136)) (q (w 0x18c04f81091169 0x12e42db40318062 0x22d43718d3901de 0xe6c66e84d310f2) (w 0x3ac20185bd0bde 0x22c4018889b0056 0x229c1568829117a 0x19144ad81dd09e2)))) (q (q (q (w 0x245204fc0630ae2 0xff41b2803d1352 0x337c25c839b0b9e 0x27c3148521022a) (w 0x15c4414803119c2 0x6a204fc1dd00c6 0x229c04f88af03d2 0x22c441484f1117a)) (q (w 0x77444d802b0c8a 0x27e03185710bba 0xe6a084cb5d08d9 0x4241b7810b9906) (w 0x27c01886450c52 0x3ac2e7810a8213 0x15c4018809f0212 0x2db2015c02b00c6))) (q (q (w 0x271c5bc4031827e 0xac44540638942 0x27e2168c0c8057 0x229a075cae9106d) (w 0x44c4534109986e 0x44e5b38c4c8217 0xe2a0afcb510a05 0x1744a141a98816)) (q (w 0x115c31b8c3b0056 0x2f3444d8bcd1916 0x19e415c8b8483bb 0x7e42ea839b001e) (w 0x2f7c0b083d30b2e 0x15dc4148bcd0a42 0x30ec35d81dd05f2 0x1c45741e18c6e)))))) (q (q (q (q (q (w 0xbe40f0805d03d3 0xac35d81dd113a 0x77631b8c3b179a 0x217c19984a11755) (w 0x136432e8805115e 0x3a0f0c1310cda 0xaa050cb2b0142 0x8ca0f0c57703c2)) (q (w 0x218461485d10cfa 0x216c15c83df0d8a 0x58431b8645001e 0x9f20fcc5770a42) (w 0x1745ef81f906da 0xac27981e1113e 0x18dc2bb8c3b179a 0x78645381dd117a))) (q (q (w 0x7e62bb827d1111 0x331213eccbd1741 0x1ee2155c57703f2 0xe6c14f800f012e) (w 0x6b420a851109ca 0xe2c1dc8184835b 0x26c007808f02ea 0x26e28884e50736)) (q (w 0x2f6c0c383091169 0x26c2038377190e 0x15140d681a714be 0x2ff43ea89111be6) (w 0x5241ab836506da 0x107401588b9179a 0x2f64404409b8aee 0xcdc288852f09a2)))) (q (q (q (w 0xfc465e83810556 0x22bc0988577034e 0x146c0fc88b50056 0x12b42c986230c52) (w 0x22e404d81f9116a 0x19b44588bcd115e 0x30ec2bb86c5117a 0x26e45381dd0c6e)) (q (w 0x6162bb81f91749 0x30ec04d86bf1165 0x26e45381e10c6e 0x1b14007899510cd) (w 0x11b40a2814309da 0x19141b48c4d0c52 0xa0c06541ad8226 0x32a0f0cca90bb2))) (q (q (w 0x158c6bd821304f6 0xee4026808f03c2 0x9f45418389030a 0x26940b485090a16) (w 0x18a423681ad1566 0x26c62683690226 0x2f34015814903ba 0x18dc2bb86651876)) (q (w 0x32fa047c8a70c8a 0x26e453808f0c6e 0x3ac2db8123001d 0x10bc31485770c8a) (w 0x12f41b2839a8247 0x32f4075812310b6 0x191404d8629085a 0x23c2bb88a7179a))))) (q (q (q (q (w 0xdb457483868137 0x216c1b289d08247 0x18a421684470246 0x5a63228577179a) (w 0x2dd20c2c17b001d 0xd941b681850682 0x44a0c2c1691276 0xac02e889f0286)) (q (w 0x6b60bd8347179a 0x60a0eec6e50055 0x17c62a41838332 0x4c42bb81dd02ae) (w 0x19b458f41dd8056 0x60c0ee8829117a 0x8b46bd85630b7a 0x18dc2bb85f1172e))) (q (q (w 0x5ec1a3810f0572 0xe6a073c0e7179a 0x60443d80a505e6 0x6640cd8a9b013e) (w 0x1a5c12488bd14fe 0x30ec01580e7062e 0x191431b85770cca 0x5ec1a0810f092e)) (q (w 0x1ea2006cbcd001a 0x5d436b40a58cba 0x43c45981ad001a 0xaa006c18502d2) (w 0x2962bb8497014a 0x122c2b18cf31841 0x44c3e58c53009a 0x7e402e889f001e)))) (q (q (q (w 0x18dc61d8bcd0056 0x1762bb86451276 0x21ec1cd83ff1389 0x3c090809f0996) (w 0xac02e80a50336 0x5a449d86370aee 0x23c04d800d030a 0x3604d88b3114e)) (q (w 0x136026805719f5 0x157a02bc34918e5 0x1134314842d018e 0x191431b8121089e) (w 0x4842db405d8aee 0x305402b870900ba 0x15dc332808f001a 0x229c5e686370c8a))) (q (q (w 0x18b4224838c801b 0x1760d9840e80af 0x17456587bd0735 0xf3c21b405d8366) (w 0x37cc0d38186811f 0x2962fd88ae8137 0x129419c865b0ee1 0x39e54d88a6818f)) (q (w 0xb945cf80ad1b41 0x84430781fa815b 0xafc1ef85d51432 0xaf42214113801a) (w 0x10ac1b9811e82d3 0x3415f80351162 0x5d6457802b0292 0x77c177833702d1))))))) (q (q (q (q (q (q (w 0x286420d81271296 0xdbc5f88bf90226 0x14840ba80fb055a 0xafc17d823f0ad6) (w 0xac0a48ad3001a 0x22c44148bdf0bae 0x340a482bf006a 0xd445841138056)) (q (w 0xac0a4800d057e 0x2d7404389d4806b 0xdcc2368143001e 0xda431482fb08e6) (w 0x19142bb8c85156e 0x18c400682bf0292 0xac0ba84391052 0xd622d80350226))) (q (q (w 0x1b6410c81f51109 0x15dc1b48c8b11da 0x1b12089c79115a6 0x5d63c88169806a) (w 0x1e442bb8c0317b5 0x3415f82fb0432 0x606569802b0292 0x60e1bb85ef1111)) (q (w 0x9cc0c2c2bb0cf9 0x6040c180eb001e 0x100c17d81890182 0x2b4c3c881751852) (w 0x52432286330a42 0x15dc015800d057e 0x5d6086809e8183 0xe6c00580c106aa)))) (q (q (q (w 0x114407284ae8017 0x15dc32286651836 0x24bc45740e5886a 0x3401a88bd0056) (w 0xa2c10a8c208303 0xf340c041838aee 0xbec0c181899166 0x3415f802b0292)) (q (w 0x61400580e50aee 0x15dc32286650736 0x39621689388017 0x2e920c1c1811165) (w 0x6162bb845d0bde 0x1b140c283690311 0x15dc61d80c1006a 0x3c072839a830b))) (q (q (w 0x3960c2800b06da 0x7dc10a8d27001d 0xbec0c280e50aca 0xafc01581490016) (w 0x15dc3228665001a 0x2c20186c48017 0x2e01a86451876 0xe6c0c184ed08d9)) (q (w 0x11745d285bd07b6 0x30400586350c2e 0x622072c6450aee 0xec6e041838aee) (w 0x24b40aa8d3904ca 0x1f743bd87190dc6 0x118c557831b0632 0x4c407d841d149e))))) (q (q (q (q (w 0xab446688d91182 0x29ac3768320830b 0x1f540f28905143a 0x4c41568463155e) (w 0x22ba0c4c1bd0b26 0x22f40c281ad92ca 0x3041ab8369006a 0x22c42a3802b001a)) (q (w 0x2c31a80e506d2 0x340d688b28017 0x22c401a88bd0056 0x2e941ec8b5a81cb) (w 0x1914072836908da 0x2c31480c10aee 0x6b63228b2c830b 0xdb417d8cc90d89))) (q (q (w 0x15dc3228665006a 0xafc01581491876 0x6ce0058615001a 0x12e46048175001d) (w 0x1854314839b0366 0x30ea0bac00b030a 0x1774005861502d2 0xf41fe8b6082d3)) (q (w 0xbec45c818586ca 0x3415f802b0292 0x15dc32286150cca 0x2e0b481750016) (w 0x2c1a084cb1835 0x2fa41d88a8282d3 0x21c5be41758682 0x185c0c189751882)))) (q (q (q (w 0x1bd44c485670c2a 0x15dc00682bf0c8a 0x3102060c00b0182 0x60c0d9c28b042a) (w 0x30400586150c6a 0x10bc0868c3e83bb 0x48c0ee8087001e 0x3040d981830682)) (q (w 0x48e32285770016 0x48c1c584090d89 0xd40d981830682 0x30ec060800b0aee) (w 0x1f45be40c183ba 0x3946208975010e 0x304005862902d2 0x30604581a88017))) (q (q (w 0x262463c85bd0301 0x2c45982fb1446 0x3415f81490c8a 0x12b2005c5770056) (w 0x22d430a818906ae 0xbec44d8ad30cca 0x3415f81490c8a 0x107401a88bd0aee)) (q (w 0x3962ee802b115e 0x291c690887712f1 0x293c231831b0632 0x2ab42de835704b6) (w 0xab43228a7b095a 0xd445e8577001a 0x48e0158131083a 0xe6c3ea8ccd0989)))))) (q (q (q (q (q (w 0x18a428d83f11886 0x125c50881230c46 0x22d42c980c71526 0x19b42ee813101f6) (w 0x2c45e841d034e 0x3401588af006a 0xd402c8790806b 0x32ea01ac0e5115e)) (q (w 0x2b5435f81850826 0x22c401a88b908d6 0x2c2bb802b0292 0x158c55485d8806b) (w 0x7dc03e839919a2 0x1d1c6028cfd06da 0x214c17d8ab30982 0xac0a4800d057e))) (q (q (w 0xd400585770c6a 0x10ac0d6839a806b 0x31e00589a502ea 0xbec03e82eb001d) (w 0xac0a486450cca 0x31c5b2800d057e 0x2c4d2827d0226 0x362bb803506d2)) (q (w 0x2fc410a86a71725 0x185430b8c4d0aca 0x9f40638b65001a 0xd41b48113134a) (w 0x2e00585770c8a 0x36345895d180d 0xae18d824f0d15 0x301c01ac4850e9d)))) (q (q (q (w 0x2ce2063c2ad0e86 0x1e62072cdb71266 0x2ebc6d985f70386 0x2af45f9853910da) (w 0x205c48285bf0b26 0x57443a883b10e6 0x36dc43889110cda 0xe2c03e83748227)) (q (w 0x32f41cd83430702 0x22d427484eb09ca 0x1344089800b0b1e 0x2c45b88b9117a) (w 0xc5c0da8a748247 0x22d42c980e517e6 0x18dc17a81bf0cca 0x21c44828123114e))) (q (q (w 0x134400588b71b6e 0x3962c788b9117a 0x12fc5f58b59100d 0x191c4588007115e) (w 0x163c32f861b0c3e 0x39607286310d76 0x113c34f817d1355 0x16bc1aa4123897e)) (q (w 0x1f45e08bc51932 0x9e41ba85070012 0x187c09181af07ba 0x212432f861b0c3a) (w 0x2c142c5800b0c62 0x9dc4fb41238d7e 0xd0c1db89f90c02 0x1f464c88470d06))))) (q (q (q (q (w 0x104c35f858b0016 0x1a0a0aec0e50246 0xe0410d8bef076e 0x2c0ae8bbd108e) (w 0x1afc6278b050826 0x2bb20aec0e50b16 0xf845d288470436 0x574209839507ba)) (q (w 0x3942c586bf160a 0x3314377827882bb 0x104c28c851704c6 0x8b42dd8bee82d3) (w 0x29844fb817584ee 0x5a20bec413174a 0x5743198b05034e 0x3942c5800b0d7e))) (q (q (w 0x27e410d8c9882bb 0x176a0b4c4130bfe 0x1f43f7816902ea 0x187c5de83dd1986) (w 0x18d44ad8469188a 0x2c582812302ba 0x39607286bf0b16 0x22c2091c337120d)) (q (w 0x1d82011c4910046 0x7fc325888b12ee 0x5a6258867e82bb 0x143a0bac6bb0965) (w 0x1a9c209817d04c6 0x6062c7800b0d7e 0x60e219814308e1 0x2920c2c1b514ed)))) (q (q (q (w 0x62631886bb185a 0x13145088c870321 0x69c0938c651702 0x247c43c877b125a) (w 0x4940c341919172 0x2bc02a823104ea 0xdf40a18c87032a 0x101c65e8a6517fe)) (q (w 0xafc0a485111422 0x24b202acb8118ca 0x37cc3bd8475024e 0x22e448f819110f2) (w 0x61e5d0800e824b 0x37cc38b83630866 0x49419780550a1a 0x191c32f81a718ca))) (q (q (w 0x22dc2c78189117a 0x137433040558016 0x37cc1928a930782 0x107433680fb092e) (w 0x2bc118809a824b 0x64c029814701c2 0x105465e8179032a 0xcc409285111422)) (q (w 0x22e415f8149065e 0x22c466b88b10262 0x22dc69b8055034e 0x22f445c866d0016) (w 0x492029c58f0312 0x1c5c50888b10262 0xc641f884c50736 0x3ec69b800d034e)))))))) (q (q (q (q (q (q (q (w 0x22d42c988b90cda 0x184430986170c66 0x2c45b88b900a6 0x362c78189117a) (w 0x125c45881311555 0x6040cc850f054a 0x3435f87330826 0x163c07280fb0312)) (q (w 0x8c453400d82ba 0x1aec32f400d801a 0x3445740538c62 0xe2a02ac4c1001b) (w 0x26e1a38cd1197a 0x32f4483833702d1 0x14740d38c0f07ce 0x22e445a85bf0b26))) (q (q (w 0x1f404d800b116e 0x1543a38951001e 0x3942c7800d0c6a 0x15435f8cc080ab) (w 0xe6a02ac0e5001a 0x12fc0ba8ae515c2 0x3402a88bd0d76 0x234445400d81ca)) (q (w 0x14f453a86950bea 0x259c319858f039e 0x2ad202acbcf0c3a 0x26e4b2888b126e) (w 0x10241a1825d0eb1 0x3965ae8b34815f 0x1b145a38be1015e 0x22c43238d5d0cbe)))) (q (q (q (w 0x22cc319858f0136 0x1b1204dc681115e 0x21143fb865f0be6 0x163c340809b076a) (w 0x30ac1c3409b8c66 0x2be043834b0b86 0x1fe40608c5d10f5 0x11c455384d10eda)) (q (w 0x165c29f8629036a 0x2f8407283430b66 0x22e44bb80af168e 0x29461186471aba) (w 0x22bc156809b117a 0x7fc32588a71166 0x22c204dc58f001a 0x22f445988af1202))) (q (q (w 0x14f416e869501de 0x2f3c53a861d0c42 0x265c24881cf00aa 0x34319809b05ea) (w 0xafc01140558b1e 0x25dc65287e68047 0x192c45880590cd2 0x8c453858f03fe)) (q (w 0xd1403785da80b3 0x26e0cc819b10f6 0x2be5838887167d 0xc6c18c88b90136) (w 0x185c67b8113165a 0x192c334865f12ee 0x2c45b858f03fe 0x191c01188a70942))))) (q (q (q (q (w 0x22bc02a88b500b2 0x2ba04dc00d1166 0x33dc18c831b0942 0x1bc6248388815f) (w 0x21ec0458417054e 0x164405781990336 0x34dc18d8319152e 0x7fc325897719ee)) (q (w 0x19b400588b70b1e 0x22bc01188a70942 0x90c03781fc8183 0x27740cc819b10f6) (w 0x310a037c8af015e 0x1fcc19889bd083e 0x24642e485cb0b42 0x32e448b84ff148a))) (q (q (w 0x2be250866d0a3a 0x123c6a9802d001d 0x226405781991302 0x185c037888b011a) (w 0x22dc2c780c10cca 0x191c01188a70016 0x26a016c8af00b2 0x22d4459802d0d8a)) (q (w 0xb600688bd00aa 0x210c187842102e1 0x2a74157831900df 0x1e7c3918af30d5a) (w 0xce40e08ab10726 0x27a44068baf0a62 0x1a24435885f10ca 0x8c453866d0a3a)))) (q (q (q (w 0x16422b84db09aa 0x22cc00588b70942 0x1bc42f409b801a 0xabc18c868d10d6) (w 0x128433686ad153a 0x136c26a83930e46 0x206443a890e80df 0x2ac43cf806f15e6)) (q (w 0x147404d85a10b3e 0x135401188a70cda 0x22dc02c845709b6 0xb400688b30016) (w 0x22bc02a88b5117a 0xe1c56087648047 0xb60da8429154e 0x1b8c165878d0599))) (q (q (w 0x3ec156881d0ef6 0x110c3e485ea80b3 0x87c1f38337050e 0xd5c0ef8389070e) (w 0x16455e8c3515e2 0x50c5a38087005a 0x3ec15685bf024e 0x2ac462e402d8e0a)) (q (w 0x16443d87f91102 0x2af40088b2b1036 0x10cc1ab839d001e 0x3254238846f0dde) (w 0x2942016c705005a 0xb2c16689b11b5a 0x207440c86e310ea 0x3ec156800b116e)))))) (q (q (q (q (q (w 0x3c5a38a6880b3 0xd5c4ea808700fa 0x13445ae8059157a 0x229c2df8977005a) (w 0x124445c86650cbe 0x18c40528c230c8e 0x22bc45a80230d02 0x2c32588b3116e)) (q (w 0x1542c7800d03fe 0x107423088ee801b 0x3242011c66d0942 0x2f72016c6ef09de) (w 0x240c27887930012 0x160c0058bbf0c3e 0x2992004cc9b068e 0x133460940558c8e))) (q (q (w 0x18ec017844e80b3 0x112a017c679096e 0xe5c51e406f869a 0x2be50f8db68137) (w 0x2daa04dc4b70135 0x258c45340c18c0a 0xc61b1803081cb 0x23ea092c98d114d)) (q (w 0xccc25341479962 0x2fdc6d68dc309be 0x24443368d1b12f2 0x19444268931109e) (w 0x5d64d2827c82d3 0x1002090c121114d 0xae4453418189ce 0x6460f38ac48313)))) (q (q (q (w 0x121a0c9c02903d1 0xc9c45341958282 0x6b60e488a68353 0x229a0d7c2d9114d) (w 0xb6c45341b385ba 0x46e08d88a6837f 0x229a0e4c2df114d 0x47445341dd85ae)) (q (w 0x41e08388a6823b 0x229a087c10f114d 0x18f445341e185a6 0x7e632188a683cb) (w 0x229a0fdc641114d 0xadc45341cd839a 0x84619188a683fb 0x229a0e7c1cf114d))) (q (q (w 0x75c45341d383a6 0x84e15f82fa83af 0xbf210ac2bf05fd 0xafc0ec4219857e) (w 0x86e55288a683b3 0x229a10fcaeb114d 0x1eac453422d9676 0x8fe49d88a68463)) (q (w 0x229a121c7c3114d 0x31bc45342498bc6 0x96e4df88a6849f 0x229a12ec2bf183d) (w 0x327c45342639652 0x9d659288a684e7 0x229a13cca75114d 0x4ac45340198032))))) (q (q (q (q (w 0x9ee37388a68257 0x229a07fc0ff114d 0x21044534283903e 0x5860b088a68517) (w 0x1f8a14fc353114d 0x2ac45342ab857e 0xade15f8af88157 0x1ca15ccc59114d)) (q (w 0x5ec4534073857e 0xaee38988a682f7 0x229a15ec545114d 0xafc1c242d391ea) (w 0xb6615f8b4a85af 0x44208bc117114d 0x15c4534111857e 0xafe59b88a680af))) (q (q (w 0xb6e19d89f10ced 0xb76221860d154d 0x231216fc411019d 0x37da175c8c90016) (w 0x16fc57942ed825a 0x2ddc22242f38a3a 0x1ac404788fa85eb 0x22040aa408f8cda)) (q (w 0x3f40dd89a085ef 0xbbc3f68d9285f3 0x18242a842fb855a 0x16fc665820a85fb) (w 0xbf617e844085ff 0x3ec54784a10309 0xc2607b89f4830b 0x6dc520833105f5)))) (q (q (q (w 0x2dfc6da41b78376 0x350c2f48daf060a 0x20ec427891115ce 0x24c44bc8bf710aa) (w 0x19b43278dc3109a 0xbac00388d085f7 0x7f410881c885d7 0x10ac31f806e83fb)) (q (w 0xaec3148c1c80df 0xe041c5805104ea 0x34ac0e3405182f6 0x150a0e3c5930b36) (w 0x1134314811900e6 0x304c49340738896 0x8462c982fa8233 0x3a13ac4e301d9))) (q (q (w 0x184422780e118ca 0xfec38b83631a92 0xe6a070c42b08ea 0x1f02070c0e104ea) (w 0x38626080e1080e 0x21344988cdd02d1 0x29c463e41698ca2 0xaee00388bc84eb)) (q (w 0x442190c5d711d9 0x96a088c00b09d2 0x18840d9425b8d7e 0x2a1c29643238c22) (w 0xc9633684a1088a 0x25a454a8b310a59 0x1bbc56f839a864f 0xd0c2d58d568673))))))) (q (q (q (q (q (q (w 0x1ec0a08164868b 0x11141d381368283 0x26541c541378882 0xc8c233434d8afe) (w 0x20646e2432392a6 0x79c6aa877712b2 0x9a41368c00869f 0xd4e34c85b884d3)) (q (w 0x26b410280f11475 0xab428e8aa70a62 0xd5608a8c1c840b 0x7542a182570065) (w 0x8640d1816c8067 0xe2c2c183671426 0x240c58983470706 0xd4c0e441d59936))) (q (q (w 0xcc0ea81d7053e 0xd9c509800f18da 0x18a4316863f072a 0x240c1c5857f0706) (w 0x10b44e883471936 0x16e2019c34715b6 0x25bc0e589950766 0x18a41a3863f10de)) (q (w 0x22ea0eac033085a 0x75421581150012 0x95e1eb839a83ab 0x25b445b8aff1375) (w 0x193c42a883b1172 0x28c41ff83e70a4a 0xb5c31f83470c52 0xec41cd83fd07ae)))) (q (q (q (w 0x2b6c0ea8033085a 0xecc12b41d5868e 0x18fc2c3896f070e 0x240c2168629068e) (w 0x95a14fc0331936 0x95e31483870b2e 0x2a841d980730991 0x10b4312863f0736)) (q (w 0x18fc03986a285af 0x20e2039c625099a 0x234c43e864f0526 0x20d21a9c029113e) (w 0x220c14985ed15fa 0x229446f88eb11ce 0x1cc2c883531162 0x15fc2b682d707fe))) (q (q (w 0xd1c0ea82570b06 0x32f41f389030856 0xa7c64d842d0066 0x237457f86de80e7) (w 0xf9c5ea88a111b6 0x15b445d88b1092e 0xff41ff83d7070e 0x46c1d880090736)) (q (w 0x32f414f8073049e 0x10b421589030066 0x2d5a004cc9b068e 0x241aa403387fe) (w 0x9416c8c1c8013 0xe6a012c347010e 0x3c1a2807d18be 0x2544314842d04ba))))) (q (q (q (q (w 0xd1c31f844b1236 0xff415440738afe 0x10bc1cd825d001e 0x1f4a0eac57f068e) (w 0x3072127c39b07fa 0x12e412781d5124e 0xd1c2bf80730996 0x754012834c83ab)) (q (w 0x15fc1a380730972 0x93c0b0800e804b 0x283460e809f0c52 0x5ec2bf863f0242) (w 0x155a012c347004a 0x4c43b3407393d2 0x35b466a832c82f7 0x242c26c81311ad6))) (q (q (w 0x93e07b81d59262 0x17f20c8c1310321 0x1b8c51b42578ba6 0x4360868c7684bb) (w 0x3a019c0770065 0x43e6698263021e 0x24c426c85bf1309 0x13644c242639216)) (q (w 0x303a14fc9311216 0x108c51242a98826 0xb660e981c885af 0x2bda162c60b0589) (w 0x37f430383170d4a 0x4740c5434d8d5e 0x6d416e40938126 0x3ec29d853d066e)))) (q (q (q (w 0xbc40f58b628317 0x24b20f5c12d060e 0x28e216eca410086 0x10fc220839f01f2) (w 0x11141cf888e85e3 0xd4e2c182b8860f 0x30d21aaca890391 0xd8e2df860519b6)) (q (w 0xd962c1864700a5 0x14d216dc0fd05b5 0x6dc547436d848a 0xdde1ed892486df) (w 0x2af21bec2dd1a51 0x2cf434f43839a0a 0x1a1452043858d3a 0xe36199890d1262))) (q (q (w 0xe5e094812d0d91 0x1b846ac803b0aa5 0xc343968737072e 0xccc1e3897c861b) (w 0x181436d884e8733 0x2f221d3c9930ca2 0xc321a8c39b06a2 0x304368430d855a)) (q (w 0x896112889a8183 0x6ca0e7c1cf1135 0x226a083c1070312 0x94460418992c2) (w 0x1e603c889a8367 0x16fc6db89fb1b4d 0x36006889a8767 0x5760ae88011135)))))) (q (q (q (q (q (w 0x26b2110c2211135 0x322400743b58dc6 0xc1618283f88773 0x10ac62d802f0ddd) (w 0xccc0cb402f86d6 0x16642518bba8783 0xf4e1f4835e879b 0x22f21ebc58d1135)) (q (w 0x285c17543d98c62 0xafe0fc82be85d7 0xaea04dc63b0135 0x18c15d43dd985e) (w 0x15e0fc805680c7 0x14e2147c0e1051d 0xd8415d43df8b96 0x1960dd806486c3))) (q (q (w 0x2820ddc9a30575 0x162c44d40a1834a 0xa86150889a87c3 0x226a151c2a31135) (w 0x161444d41ad835a 0xfee2c7889a87f3 0x226a200c5811135 0x161c44d44038ade)) (q (w 0x10262ba889a880f 0x226a207c57b1135 0xa7444d42a7854e 0xa6e14d889a853b) (w 0x226a045c08b1135 0x20c44d408d811a 0x1fe03f889a8107 0x226a03ac0751135)))) (q (q (q (w 0x73444d407d80fa 0x7ce0f9889a839b 0x226a0fac1f51135 0x72c44d41f783ee) (w 0x7460e8889a8397 0x226a043c0871135 0x87444d441194e6 0x88e111889a843b)) (q (w 0x7620edc1ff03b5 0x7fc18041d983fe 0x84e0ff82128603 0x5a20ffc1ff0431) (w 0x32f41c04169800a 0x106e43586888433 0x1504128c25103b1 0x14ea211c63314fa))) (q (q (w 0x1992128c54104a2 0x10a63198647127e 0xe1a211c2b90846 0x24457442d811a) (w 0x97442c442f916a 0x10d609f897484bb 0x10fe49f83e10d1d 0xb5a223c4110cc9)) (q (w 0x33746b68be70796 0xb5e33684d9136e 0x3dc0aa80150599 0x11260fc81c88797) (w 0x1b5216fc2a705bd 0x22c2225cb89161e 0x113e45c88bd1846 0x110430686090f1d))))) (q (q (q (q (w 0x22da140c1bd0502 0xa7411944518016 0x206c33342a38546 0x13a445f445b90ee) (w 0x2c614d80b088bb 0x12e067804b0195 0x4c45fe854b0dc1 0x1445740cb8c12)) (q (w 0xaac01482ea88c3 0x740e242eb88ae 0xf6c075818688c7 0x23b42b685210bae) (w 0xb32075c3690c92 0x10a20c3c0f10562 0x334c46042b187f2 0x111a1edc0ef01f6))) (q (q (w 0xd5c1d9442987f6 0x311c0a284d108e6 0x210a223c42b0c8e 0xd8e4f4893106c6) (w 0x25220ecc24703b1 0x3aa123c3430afe 0x1d0410644699912 0x11ae1fd8664841b)) (q (w 0x942214ca710851 0x85c10642518c52 0x11ce1f38c24841b 0x9c611282710441) (w 0x7e010801f1359 0x2684603831900c9 0x194442c86e30ef6 0x123e18c8aba8917)))) (q (q (q (w 0x306a248c3fb1311 0x18d42c1834704a2 0x16840e0853084a3 0x124e18d85a11436) (w 0x13c11981ad0449 0x974329404f83e6 0x7ce1eb89c0835b 0x7cc2fc829d0bb5)) (q (w 0x2b440b941f387ae 0x13e027821c84bb 0xe6a1e1c6630785 0x1ed428b85190776) (w 0x25415082588777 0x20c00741cb8396 0x89203cc07904b3 0x7f414e804f04b2))) (q (q (w 0x41c200810b04f6 0x13e0e7894703f6 0x33404b80a30735 0x29c1cd404b8096) (w 0x8760ef821c8147 0x213c1568cc7064d 0x1b7438342598ca2 0x129e65e8558864f)) (q (w 0x67a0e5c5b50395 0x18ac1aa419f8696 0x7ec29f853d066e 0x9c2256c59106ab) (w 0x12b202dc22100b6 0xc6c51944ad862e 0x12be41e89a1091e 0x103c216834b0771))))))))) (q (q (q (q (q (q (q (q (w 0x7de36c81f706d2 0x12c60b6813900f1 0x15042c88337074d 0x14840e781fb0a7a) (w 0x25415080ce874f 0x100c1d34095834a 0xa740fa8222819f 0x1c6c2d341f58812)) (q (w 0xe9e10189a08447 0x6a60fd81a905b1 0x67a15ec2bd05a5 0x1084421419f8102) (w 0x1cb439a42d3856a 0xb6621d8397029a 0xab409a81010915 0x40632888590ef6))) (q (q (w 0x34e15a80d305dd 0x53601c814d0e15 0xad650182450d11 0x1d3a201c31916e1) (w 0x5141b842f785ee 0x1d403f800e86e3 0x1fe40af8b6880eb 0xb7a03fc65510ae)) (q (w 0x57e43d8b53012e 0xdfa16fc8810dc1 0xe0402683b10232 0xd041b48487070e) (w 0x2684545883c809b 0x323c05180cc8233 0x10141cd40a3834a 0x28e1538c8f0146)))) (q (q (q (w 0x33619982690d69 0xb32182c3051b91 0x21421bfc2cb151a 0x36e411143b18346) (w 0x1b8c498834c8447 0x19c43fe87f10b22 0x16fc26d83e90a06 0x28e0d280a2880b)) (q (w 0x2202204c6270c31 0x1c6437184590cee 0x11c2210c0fb055a 0x14fc31481d116fa) (w 0x191c1a185b30b2e 0x21c50744718e0a 0x15a42d4818a8917 0x12ec1cd418b8a42))) (q (q (w 0x3a259c5a91852 0xada0a0c1411832 0xb41cd44b7827e 0xe0a016c2350e5e) (w 0x84c6ae44b986ae 0x132635f8954897b 0x122a269c6470cb1 0x1c14238800f0dde)) (q (w 0x72e19581ca88e3 0x1dca195ccbd18e1 0x122e27489e71906 0x18cc1fc81d11955) (w 0xfe6046885083a3 0x13a40d382351281 0x1396209855889bb 0x10c45ff861b07e1))))) (q (q (q (q (w 0x191c21589dc89d7 0x18d44a8800f09e3 0x22bc24b842b1816 0x142637b88b28a0f) (w 0x22ba283cc230a0e 0x13c408f450b8a12 0x31744c58a8e823f 0x1cbc29f887b036a)) (q (w 0x13445ae83430b66 0x8d423844f18b06 0x160c27884bd0306 0x11c645c888b0c8e) (w 0xbca278c0fb1095 0x2a643cf8421103a 0x312c08142f3880a 0x102c04a80b10716))) (q (q (w 0x66c43d808b012e 0xfec5ae82f30332 0x22e4318845709e2 0x25645a800b116e) (w 0x1d404bc0a11699 0x66c0c1823510f6 0x25427883fb05e6 0x125c22b8471116a)) (q (w 0x22e444586310c8e 0x127c24c800b116e 0x4a03ac8af1166 0x1d2058c72513c2) (w 0x22d203ac507023e 0x21c44828b2305a2 0x2fa426883371336 0x22dc285866d0c5e)))) (q (q (q (w 0x2c24b88bd1172 0xccc371837e85a3 0xab428189570ffa 0x168c6d6822285e7) (w 0x24344f489311076 0x88e2df87650ed6 0xb42146c28d0bd5 0x19a203ac50700ea)) (q (w 0x1d445d42d187f6 0x138c273806e80eb 0x22f44a2874c80df 0x11c603a88bb09e6) (w 0x10c424a862303a1 0x129c0c18179001e 0x74632381a718ca 0xd8c21b88351a81))) (q (q (w 0x16fc22b82ad0226 0x22d42c9851d0cda 0x22bc24e84a503a2 0x22dc32384f30c5e) (w 0x13a424b88b90016 0x11c603a88bb08e2 0x22bc45a80fb07c5 0x17443d80e106ca)) (q (w 0x222c27988bd128a 0x156c45a405d9172 0x22dc31784d100de 0x84c332406f8016) (w 0x12541bd861306cb 0x15640bc80550862 0x5e632381a7094e 0x15042c8851b1369)))))) (q (q (q (q (q (w 0xe2c1ab80270a7e 0x2802013c34b1742 0x15428d883506ae 0xf9c65e8bb10bd6) (w 0x18cc2c1834b004e 0x146c36782cc804f 0x8641ab854f0c16 0x1b8c40b86330b06)) (q (w 0x21e443988b50686 0x138c6db855b0736 0x3ec0bc84d109ce 0x16fc02e806f115e) (w 0x11c444588b71172 0x125c03a88bb0016 0x1034274850e80ab 0x60435f84c90736))) (q (q (w 0x125c03a88bb00aa 0x142c318846a80ab 0x191c24b893f191a 0x85a02ec0551176) (w 0x1be3b2822309ea 0x27457f84d10419 0x59402f87a30112 0x79c45c849701de)) (q (w 0xdfa03ac13f08a2 0xccc03a884b00de 0x68c15681e7069e 0x1a0422888b90b7e) (w 0x3234457849f0932 0x2c445a406f892e 0x1bc09e88490afa 0x22cc02e8c8d0a16)))) (q (q (q (w 0x15445d8451092e 0x13cc4af848a80bb 0x15602a88bb00ba 0xccc1338d150e01) (w 0x25a45d184c280bb 0x136c09683970dc6 0x23dc3fe87f3110e 0x1be07d850505e6)) (q (w 0x1b8c498837f11fd 0x18143fe87f1071a 0x1d6156896b09fa 0x2202044ca05180d) (w 0x2a8c47c84ff110e 0x1d3a04ec74f0ea6 0x2204058c3190636 0x5962c98280827b))) (q (q (w 0x2ea0bccbe10735 0x1414599839f09b6 0x1ff42228689160e 0x1c4438c89691222) (w 0x8419f41818cda 0x11145bc8a870162 0x25a4488838d151e 0x19b4388870f13ae)) (q (w 0xe6a010c0fb0ed2 0xe2a106c47509d6 0x1bbc14742178a1a 0x86635e88030f2e) (w 0x34e20bac36902e9 0xd5c4f3422399e2 0x1d6404281d884cf 0x1e20ecc57f048e))))) (q (q (q (q (w 0x1e60b58167020a 0xfd44d983cd1545 0x8320b3c5bf0526 0x6c409f84e9098a) (w 0xc6418d809c82d7 0x27633680891a6e 0x1b8c3bd81e706dd 0x1f4440e82fc841b)) (q (w 0x1ba106c20d03ce 0x21ea037c19b07ea 0x21c11a806f012e 0x1a043828183001e) (w 0x22dc2df811f115e 0x1be32383fb0016 0xe2445a86730971 0xf9c045872f012a))) (q (q (w 0x66c03a887b0a3e 0x13bc5ae80c1073a 0x22bc07d806f09a2 0x22dc45985bf023e) (w 0xfec00586811116 0x2de41b1885e80df 0x22d203ac66d0a3a 0x22f436280750cb2)) (q (w 0x1bc156864708a2 0x3c377827c80df 0x13140e88183096a 0x69c45a84e918ca) (w 0x2c45b82ad00ea 0xfec3238053117a 0x22e445d805500de 0x1be1118b2680a7)))) (q (q (q (w 0x230a04ac63106c9 0xab42df806f041a 0x82a04bc8b908a2 0x358c03581e7029a) (w 0x3dc46188c5037a 0x47c04b80f101f6 0x2c22b80950b06 0xab403740958c8e)) (q (w 0x239463f8cd280df 0x10ac4ee85bf00de 0x25e323800b11d2 0x25c07789d31385) (w 0x25e323842b165a 0x232c060c0fb0419 0x25447485bf012e 0x15444588b90016))) (q (q (w 0x238204ac0531176 0x2c2c1809782ca 0x29e416987c6823f 0x107c5c5414d8896) (w 0x1d94371884310d6 0x1d4c3d7814d0612 0x324c2e285c70162 0x53618c82ad0cda)) (q (w 0x2a4c1f483ef1611 0x2fb41cd4165927a 0x14fc1a58343001e 0x2cb44ee81650b22) (w 0xc240c281b50c52 0x18cc1568647151e 0x11145438aa282cb 0x277c43589790ea6))))))) (q (q (q (q (q (q (w 0x1db43718931071a 0x5340b2866d0eca 0xab43368c930a4a 0x841768cf70632) (w 0x2c4628097023e 0x6e461c8b908043 0xb3418481b71102 0xd3c19881e7055a)) (q (w 0x34dc04480b10b7e 0x4b41af40978cda 0x2f0c6d38d97023f 0x1d9448689e91262) (w 0x16fc058879f012e 0x115c33680891a6e 0x8645c80e90042 0x8407d80e9115d))) (q (q (w 0x25402988bb00aa 0x2a8c58b83cc8043 0x1141e9409789aa 0x6e43f88bc30a02) (w 0x67404b84530766 0x1d5439487a102ce 0x324c69b83310ea6 0x79c2df866d069e)) (q (w 0x15422b80211126 0xab445c88bb0016 0x31fa010c09500a6 0x27ac46c8cd3088e) (w 0x53600580e111b6 0x114445785bf0181 0x2242060c8b9029a 0x30444989eb097a)))) (q (q (q (w 0x2c02a80950042 0x8645c80531176 0x9c57f84151495 0x1dba029c5830696) (w 0x5742c982c30582 0x114445a807516f2 0x1b141ec86471172 0x18c416882b10292)) (q (w 0x191c49f83fb0cca 0xe2c2058afe80eb 0xbfc3a4805f0412 0x14fc2a881b5103a) (w 0x16fc2cb85b30a36 0x18a421140958686 0x2543628053178e 0xc4641839b0686))) (q (q (w 0x191c32c858303ce 0x14e22888b90b7e 0x1bc57f80ef0ec5 0x1be45c85bf1026) (w 0x30643d8aff0ffd 0x1144029806f1169 0x15445d802100ea 0x49c5f083388043)) (q (w 0x56422c839d00be 0x3ec2ee8181013a 0x2f82029ccf70636 0x91c19c8b11168e) (w 0x21ec04582a7082e 0x22bc02981990336 0x191c02a8525004a 0x113c00588b70b12))))) (q (q (q (q (w 0x22ec22b80210bba 0x1be07488ba80a7 0x274210859f0835 0x34dc07d80890162) (w 0x92c1c540758cda 0x22c153841702be 0x1d40cc819b10f6 0x14c03788af116a)) (q (w 0x2c45b858900aa 0x115c01085dd089e 0x109c45a40539176 0x2c45b8053097a) (w 0x14e45d80210bba 0x104c0f981a70775 0xa9461186bf02fa 0x1c5c070800b0b12))) (q (q (w 0x84c3238c7d0c2e 0x8402988b3160a 0x84c58240539176 0x14e029888a80df) (w 0x1d649f81a307f1 0x2dc40d8aa312e5 0x82c2d28753016a 0x35a46b18319171a)) (q (w 0x76445a81bd0026 0xc4641839b073a 0xab40f38d371926 0x19b400588b700ea) (w 0x1d622b85dd089e 0x22cc63e8617178d 0x8402980750c8e 0x241a010c0551176)))) (q (q (q (w 0x2d3c1d083a9074a 0x181452388f080a7 0x13641ac838308b6 0x1d615d805280ab) (w 0x2261ac84df1245 0xe0c22d860508bd 0x24aa04ec35909be 0x115205ac3ef1016)) (q (w 0x1f645a240b78c26 0xac1e5854901d3 0x19b415682ef146a 0x26f20a6c9791222) (w 0x2fd448c831b05aa 0x19b4098817b02a6 0x31ec198833309b2 0x1de4523812e82b3))) (q (q (w 0xac3a98b450daa 0x3c40ea885f0eca 0x136433682ad01ee 0x4be63d83310666) (w 0x1fb20aec19b0779 0x2f0a0afc9b70eea 0x89a0b2c5a5153e 0x301c51b80f501fa)) (q (w 0x21ac42f877b0dc6 0x59e33688010d1a 0x266a0bdc937056d 0x17040f1887f041e) (w 0x1dac4f48931101e 0x19820c0c51d0eca 0x21fc6d6868b09be 0x1b8c498886b1b6e)))))) (q (q (q (q (q (w 0xab469b82cb0eca 0x22c20c2c66d0b7e 0xcc1cd419d8042 0x11e402940338d36) (w 0xf9c1ff8ced0736 0x1545f283570712 0xcc1a388b50a3a 0x1fc462e887b0142)) (q (w 0x296415d813104c6 0x14e26c85bf117a 0x25dc44584770921 0x1334602807d00a6) (w 0xfec22888b3117a 0x8445d88b10c6a 0x8445882bb115e 0xcdc672803280a7))) (q (q (w 0x202441a8a430182 0x2d418487868067 0x21fc4cd80750c0e 0xcc4f48931157a) (w 0x136404e8181030e 0x6f428e88bd0b7e 0x2c45b88b31162 0x22d431a8c050042)) (q (w 0x14c45d805904a2 0x222a019c8bd099a 0x22bc45e803316be 0x22e401088b10576) (w 0x14e1ff839a8067 0xe2c60d86291761 0x1e202ac635068e 0x94203ac1a30962)))) (q (q (q (w 0x27f427f409d9826 0x22f435d89288143 0x3a019c8bb0066 0x274a043c08700fa) (w 0x1541c3879306ce 0x2c1a3810d010e 0x10f4458405587f6 0x44c45a40b58042)) (q (w 0xcc340805508a2 0x2d605a80211176 0xecc057835708e5 0x27ac45a809d092e) (w 0x22c405a84d908a2 0x22ec01980211166 0x48c56640b59172 0x303c5088ce907ce))) (q (q (w 0x44c26881a7098a 0x22dc28e85930b7e 0x154260800b116a 0x22ec05a80210d02) (w 0x27ac45a40558066 0x15404e803308a2 0x22e445d80b50982 0x34841ac892280ab)) (q (w 0x19b420e84a5126a 0x2a4c2cc8d20813b 0xc6418d809d129a 0x107433681851a6e) (w 0x2052060c131016b 0xd6c4b4891116f2 0x2bc491887107de 0x22466e80f501fa))))) (q (q (q (q (w 0x19b42df88ef09b2 0x22bc22884a1083a 0xcc01088b100aa 0x24da057c8b31176) (w 0x24fc086c0791416 0x22e2091c1a30227 0x15445740af815e 0x69c086888a80ab)) (q (w 0x304019410d92ee 0x22c407d800b116e 0x43402a80211176 0x25fc24440af815e) (w 0x2a4c220816f0cc2 0x22405a809d0266 0xc6c115871f083a 0xcc43368d37030a))) (q (q (w 0x59a04ec5bf069e 0x22453c88e30162 0x34dc156841d13e6 0x27407a80fd0cda) (w 0x154057819d08a2 0xce45c80331176 0x1eea02ac9a70785 0x1364485829f0a9a)) (q (w 0x29341568a6c813b 0x187c652809d0eca 0x11944ce86310c36 0x22cc45e88af116e) (w 0xcc4d7819d0016 0x228c1cd40af9176 0x187c5ac84130d22 0x22f4457895b097e)))) (q (q (q (w 0xcc1f089af015e 0x21dc0a640af9176 0x291c38787650ef6 0x35b404e87dd0faa) (w 0x19b426c8d370262 0x55433b8dba816b 0x1c3c3b2819b0056 0xcc40ac835b10be)) (q (w 0x4bc05a8d37013a 0x22d4156813118f6 0x22bc45b866d004a 0xcc45d800b1166) (w 0x144a015c0af033a 0x69c02ac4c100aa 0xcc01586bf115e 0x354459402b9176))) (q (q (w 0x67415d803307c2 0x2792057c8bb0056 0x2bc01980b5834e 0x1afc67a88b2815f) (w 0xcc45d802b015e 0x9445a402b833a 0x33d403580af915e 0x22ec00588b70262)) (q (w 0x1ae015819d0066 0x1ac1098b051165 0xac0a480331176 0x222c08a80748057) (w 0x2232035c02b12ee 0xac45d806b0246 0x1ae4109866880d7 0xcc01588970b12)))))))) (q (q (q (q (q (q (w 0x266400940759176 0x162432f87250c36 0x11444d788bd085e 0x22ec31a88bb0066) (w 0x222a03ac06b00ea 0x1a458e40c18056 0xc640588b8d02ca 0x6f4392823b0416)) (q (w 0x35a46b1815f0026 0x22c4228842f03ce 0xcc2ee80c10042 0x22bc03580751176) (w 0x1afc0d5805480d3 0x22cc21f888a80ab 0xae45d80330056 0x15445d806f0065))) (q (q (w 0x22cc01988bb0056 0x33e2015c8af00d2 0x1d3c3aa8b0b104e 0x79c6498a2d0662) (w 0x27cc69b81990226 0xab433684d906c2 0x22ec2ee841d08a2 0x30401988b30942)) (q (w 0xac01088b10576 0x49c077894c80ab 0xd840cc807902da 0x128449f808d09b2) (w 0xac01088b10576 0x2c2034c0c11176 0x37c42580131616 0x15420e82ad02be)))) (q (q (q (w 0xac15d806908a2 0x22c445984d91176 0x2ee46f940138042 0x30435f81b119c6) (w 0x4e00980331176 0x861c0875706e9 0x1944426824f01c5 0x1ab40b4402b8026)) (q (w 0x8a40f889208067 0x1e0c366831f0e72 0x8f43c683970252 0x1d3c6e082de80ab) (w 0xab4134805c80d3 0x213449888590ef6 0x4c32888551076 0x126c6a1877c80bb))) (q (q (w 0x2de42c987530946 0x213c488866d0632 0x5c4440871c80d7 0xcc418784d5125a) (w 0x743bd8675146a 0x1b8c16580f1146e 0x90411b406f855a 0xb2c00e80f1168a)) (q (w 0x276a00ec2ad146e 0x25c6db40758472 0x171426d86ae80f3 0x1dec03780c6812f) (w 0x285c47440c18dc6 0x1c6424782f681ab 0x18e40c540df8dc6 0x1e941c885cc81eb))))) (q (q (q (q (w 0x11ec04740fd8f02 0x100c1988a350b3e 0x1e9c173410d9b66 0x872089cb4313da) (w 0xc0c49081b50546 0x4c08c882f135a 0x100412e4123855a 0x4ce18c806e825f)) (q (w 0x22f20a6c2ad159d 0xfac00941598de2 0x216411e83b482bf 0x596009864f107a) (w 0x124a0b3c3c70025 0x118c41e41698a3a 0x1cc46e48013035a 0x1dfc173416d8e9e))) (q (q (w 0x1cfc27b87b3088a 0xde400f80f70e72 0x300416e8d2903e2 0xcc403784d51686) (w 0x1b8c38c877b146a 0x24c4427896910b2 0x5c60098655109a 0x6060a8814b0091)) (q (w 0x1e920b8c17102d9 0x1f143df84e1083e 0x1ce439f873d0f66 0x2d0c60082dd03e2) (w 0x28d41988dad079e 0x24c442c877b109e 0xabc0098655109a 0x5b60b8816d0cea)))) (q (q (q (w 0x136c2f483ef165d 0x334577805d0ce6 0x24c442c877b071a 0x195442a883b109a) (w 0x3360b685c70026 0x17a46d483a3086d 0x21643bd8aef00ba 0x215441d884d1262)) (q (w 0x1ad42e380130caa 0x1761e083330ce6 0x24c40b685c7019a 0x3360098655109a) (w 0x19dc1bf82dd00a9 0x1b8c3bd89a1107a 0xab4009865510b2 0x1dec1be8c0082db))) (q (q (w 0x5c6009865510b2 0x6166c78b170bd9 0x17b40c3c5290f7d 0x18243d6418b9a26) (w 0x62c2ef84fb0a5e 0xa540c2838f067a 0x171435686a918ba 0x215c3fc884f120a)) (q (w 0x4c32a88551076 0x1bfc3ae87550f36 0x2c845518b18830b 0x55c0c2815d1256) (w 0x6b40b786e10076 0x1a46e487211102 0xcc43aa87530e9e 0x3ec07b80f102e2)))))) (q (q (q (q (w 0x1c643bd82ad02da 0x20ec426893110b2 0x334009865510aa 0x2cc29583ac830b) (w 0x1dfc1f985ed0f7e 0x215c42789bd1b1e 0x2ce3a988551076 0x62e2ef85e1017d)) (q (w 0x24419e86090a5e 0x1aa4059838f0f5a 0x1bec42b85c50d5a 0x1e6c427890510b2) (w 0x2463a986f30eaa 0x2ce4de8d8f07ed 0x2e62f380b90bd1 0x19cc35780d90f7d))) (q (q (w 0x2134498884f0166 0xf52059c8551076 0xe441f6877f1aee 0x2e42ca85290166) (w 0x55c0d08091008e 0x5bc37080410076 0x1ca444081ad0952 0x1a46e487e90e42)) (q (w 0xcc43aa87530e9e 0x3ec07b80f102e2 0x215c42782ad02da 0x20ec42c87190ef6) (w 0x106009865510aa 0x1c640a98039174d 0xb2201cc65510b2 0x2164371884f030e)))) (q (q (q (w 0x3340c28040808f 0x2461fa828c8083 0x181c3c4831f0595 0x21740cb89ed0efa) (w 0x213449888590dc6 0x13e429940b38452 0x19dc303860b0d5e 0x241442c86e30e32)) (q (w 0x19544268931109e 0xe403840b98026 0x2ac427c86eb174e 0xb2c3c58b168073) (w 0xe435786070ce6 0x2cc12f85eb0172 0x213449888590dc6 0x171c048892b0452))) (w 0x4c32a88551076 0x73 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,8120885333),(3,16979255381),(4,15369674905),(5,2040039),(6,16711843880),(9,983093),(11,544973491284549637),(12,455606669324576698553827295284),(14,61150776115688482325904438084044701721),(15,169329421623301),(16,8560325195777231667396),(17,37783101291041913840508953),(18,16175112405),(19,343046002946020126102029393514684104892464),(20,139102516093015),(21,3763572688032916373529),(22,1139536614235750545),(23,1139532765945569479),(24,14430101657),(25,4612231016111082758207),(26,767540355736882244148569251861),(28,20605326097044615011105950948489633812),(30,132506654990502),(32,2515298596132467107381380330618905),(35,933443665880520090178818580530),(36,130868802688602808906743815),(37,65894131807253458274287751),(38,8560329701576352112845),(39,1085493414545752104),(40,8560320691627848400948),(41,119860794851473),(42,51510100108014548859976363918051295236),(43,71637304380335269904613428),(44,16980287621),(45,70126183936239890450153512),(46,115456585232806485883789359),(49,508962289740341333),(50,767549120633573417244084707346),(52,51509653786062127066918407087151169540),(53,7646777939742382178195704547491884),(55,130880313722638075423006745),(57,15237506057474526461990),(58,1657386792661786669),(60,123325377183835665273249889),(62,9195020328),(63,307045703327864347361570029600),(65,84121834528808),(67,9799016488),(68,4501514517373711433807),(69,9731907624),(70,10268778536),(71,115457027891610561595146302),(73,8117414157132810461236),(74,5132043911068876669524910193057830),(75,1720442135448920143),(76,15827743312241110491157),(77,9445872508401713111253),(78,15237474528977861419030),(79,134155117174932),(80,871547267936407505181686218784),(81,1085487366695616552),(82,16980295892),(85,1139542662422634548),(86,123627313031444986157334553),(87,16174055508),(88,1783494176009527342),(90,17181843681),(91,138003474981012),(93,33853944789827131569438764),(94,940872213290248463011321118766),(96,8783229182353698125651761888043033),(98,53198897996225465208152199),(99,6288309585977363359156911147917337),(100,7674638251220450508936),(101,103374595022301687643021337),(102,2515298596132983764838080191987737),(103,571997513765249629089186611240),(105,170426852614163),(106,1035945570361876582),(107,1153045214296375456),(109,139104932995124),(110,1531276106215891012),(111,8782592859410959047158631273398276),(112,15101255893),(113,36573769570975876607320084),(114,9002857885867223064628),(115,12685000756),(116,38093843204517340408025735207070153842292573806596),(117,1080990919531618450),(118,14899929301),(122,6896781912779218200117640310464537),(126,66469452851755254217404015622763470866),(127,101165808427060),(128,20771641821128308599673417917073080324),(129,9335151509363248971948),(131,9002839860471919697972),(132,9187325323304106098740),(133,10268876852),(134,945901042579034854566610296885),(135,1031442526463115316),(136,8523409190178209865781),(137,37729270877903270917671390611405715588330635182084),(139,968375085693083700),(140,4575337497724274982932),(141,117108257234996),(142,10000310324),(143,12027664488512299933719),(144,14295408692),(145,51513832415580638211564334951824687124),(146,101708315557912),(149,1112492474402766900),(151,77380587593330981109792808),(153,130880313848759205954494489),(154,1396163716596441095),(155,56498477637734793647530089639116472340),(158,37781182604450224970850308),(160,7932820611758193541266),(163,115457027882603361803534380),(166,767553956336851875760984760341),(167,132503634845841),(172,117656066662484),(173,10330613552982870097937),(174,10330613544186575724551),(175,56628405936153),(176,1044961022799028276),(178,3557138452),(179,8389042221),(180,4612235514213554364461),(181,15101255833),(185,9335137996365948010660),(186,1044962122244219013),(187,188022595969046),(188,1108003719659225238),(189,9150305720622889599029),(190,5192920853160968417173928217837772),(191,66800826099900788803485832),(192,1072077231625083756208132833287),(193,135254830145683),(196,1121531562514907176),(197,673473537621319068889001328648),(198,13909353997715435724841),(200,544992185599467545),(201,16979533911),(202,1040449725718012039),(203,1720442135448633391),(207,1031414484554621061),(212,1031422182813761588),(214,66524480446500),(215,9002857885867223318580),(217,1085493419310841940),(219,11437220039022711447577),(221,15828837692448254369817),(223,9002857885867223187508),(227,309519165997400627436425879556),(228,9002857882567748780084),(229,1139536611417137192),(230,90718635196456),(231,125905154768936),(233,125905692565556),(235,125905155432500),(237,1026915284114505769),(238,846777896022474804),(240,103916265185332),(242,16980549684),(244,16980279383),(245,93694038691147068549046279),(246,15681453008141989330991),(247,56630687506439),(250,8892371076208741384232),(251,1040457422433624104),(252,16443416628),(253,16443547700),(254,1098981124422664244),(255,136351857418281),(256,4169428084752130580505),(258,881506399059785254060635136006),(259,14094897806459651350560),(264,563016481458995301),(266,136351858229301),(267,9482671412710150275208),(268,9335137996365679485104),(269,9002839868169843277876),(271,1022420481855488052),(272,8560118003803140194344),(274,8560118009300698333224),(277,220455974060076),(278,139102516822068),(279,544997684231348246),(280,14429610036),(282,16980336855),(287,117112082309172),(289,77380587498732847335899188),(291,132506520756360),(292,959367887646474292),(297,141303419248764),(298,1139547610023633080),(299,72846488539933675336630447),(300,37783396479476740926119956),(301,9187564039927040778292),(307,123709487784007),(311,130870278536229392593764366),(312,70126183868674899044253736),(313,9187523500929902125108),(314,1121528813467656244),(316,1112492474402897972),(317,828757999954894900),(318,1044958823239434373),(319,122060220457095),(321,139102516609076),(324,1860055372158091323),(325,1153058409375014964),(332,58492928527078490931552604244706271252),(333,97318524297256),(334,132503030849576),(335,1860047125753815062),(336,97318390079528),(337,132503634845736),(339,132503030603816),(340,1085491220154327200),(341,1139537709519003701),(345,11437260573068826427396),(346,14020088513051010760749),(347,9150305720623023947829),(348,1121523864993734708),(349,8322211925),(350,1031427681109983284),(351,120960574963764),(354,13134536681430517702677),(359,14020912673427523215380),(360,140754199969832),(363,63478344985992275992593129074552659993),(364,732890728321081540612563591189),(365,12545173134338767101957),(368,5111771407403501709985382514794660),(370,1261030437799796743),(373,9334737114967692730421),(374,1261030437329993735),(376,6896266881058039668117837739311129),(378,4204153305452155378449683378708973963014742036),(380,544982287713116165),(381,563016481458995308),(384,136351858229289),(386,14093870979145124921388),(387,6896712539471997919559463507009556),(388,11363433067675876794373),(389,14020088513049668231213),(390,51513832512100668087457876176703528964),(392,1085494519158989007),(393,208919893876844),(394,1076487318427402390),(400,1080990919531618510),(401,9445854452216728027188),(402,63145226128570329490770957093665341460),(403,119996218318397917056147476),(404,68727597809758),(405,1153045214430707865),(406,124825354434387695450136580),(410,1842001386330562566),(412,8892375598502751338632),(418,1099010815599329485),(422,63476884407359070706900329548774809625),(424,72846340952475784269037701),(425,1121522215726293044),(426,6896603643066257636832965005320244),(438,1603336997245001773),(440,9076798001593970188423),(441,127008023134343),(443,9076843046387410673871),(444,10330721645971466559493),(447,93091863186612643359473684),(450,633901773896676373164203671724),(454,227057338851375),(457,224306412503116),(460,1819522977055105077),(467,4464350779160567906313),(469,9445872497405590012092),(471,544996034964144169),(472,118209849270408),(476,1040449721691324548),(479,841827035144207538489986850822),(481,9445746398265291145376),(482,210015110176847),(483,68727597342765),(485,93097618525725993520513029),(491,16175145000),(493,69219268282609242130817045),(494,3579091736499086163988),(495,67077122334767),(496,136905372803112),(498,1071978770998018193),(504,137454054760658),(508,968375085693083688),(512,132506789388328),(514,42041784819369028728603950723048407065),(515,15638241320),(516,1139540462862303411),(519,15638257704),(520,136901613223976),(524,8855446084306689687696),(530,549493036447744019),(532,136905706864680),(534,1044943978355695656),(538,127008023134361),(539,3542202753600629358668),(541,1333088032240345093),(548,7859159749997756579892),(550,120960574849172),(551,136897520074838),(553,1860048775423967273),(558,1013432525932642388),(560,14228070487),(562,1153058410315260117),(563,1153058410314539060),(564,1080990919531618457),(567,122060220711062),(575,210013029638203),(576,12987016787981436035104),(578,983018085083673099553510465557),(579,127008023158934),(582,122609976647828),(583,1387177408666705940),(584,1121531561441165352),(597,12544204851622588293140),(598,6896593738636850556526258238758964),(599,6247291679508231466517824324927492),(601,76473561187227784720269500),(603,9150553422451021348917),(605,1139544861982810300),(610,123709957972128),(617,140754200338647),(619,1387164214594281513),(622,139103322210519),(626,1085491220020125856),(644,138553498247253),(645,138553499222109),(650,140752589643984),(655,16980353230),(657,15369691349),(671,1062977070777794724),(686,1121531562715979828),(721,15681344921750932439087),(726,13209264929291949719559),(754,1639378441399312433),(811,115154353777909426801123369),(812,140754200477925),(820,140754200363192),(823,1711436584253612092),(827,11363649242107861958661),(841,140752589652175),(848,76473708756679523212951740),(869,12986944728737727643665),(870,216055242866692),(873,210014103674971),(874,222652312633348),(876,127008962699430),(880,170427859386390),(881,3547445),(887,119861197504711),(892,3318031),(893,3547409),(894,213858904293420),(895,216057927548972),(897,188022797295635),(898,14899929223),(899,544953148775776276),(902,1878069770869030957),(907,1108009217821393103),(908,3547417),(912,3318043),(915,130870832114194737724071958),(916,3318049),(917,3350817),(920,3252517),(925,3252519),(930,2892073),(932,3547433),(933,5054687120266182729750),(935,217707194990636),(936,3320792278522472734724),(937,222105241501740),(938,224854020571180),(943,118203875909655),(957,3547447),(958,222657145061452),(960,14647120165776485146642),(966,11437539805592176336918),(970,127008962699303),(975,3252551),(976,3318087),(978,14757823148216879308818),(983,218259904036963),(984,224307217989731),(991,1878068121400131634),(997,127008492937429),(999,123709353992340),(1005,101165338640532),(1007,1085494518890045575),(1008,117111210000518),(1010,4612235524108890841148),(1014,170427859460137),(1020,3514721),(1026,563001636306796566),(1040,9335174029560744943764),(1041,1135037413527888044),(1046,463918595072925721),(1048,1112516666678870180),(1053,3481969),(1054,66524480446484),(1055,936845489315389572),(1057,1860053722890649650),(1060,1139547611097530583),(1070,1720437186572705854),(1073,1531277205727518788),(1076,1927609368179343420),(1088,218254736023556),(1109,14363033721),(1110,16980295801),(1123,9482747966750479745108),(1127,70125593703468927250366550),(1137,1783494178157273166),(1145,1139548160517644476),(1150,1540282755446382614),(1154,3416421),(1156,544982288182976537),(1157,3383639),(1158,3383607),(1160,3416445),(1161,37783433305411993916112928),(1168,170428396429350),(1173,13577312605488041173069),(1176,3383679),(1179,10268893316),(1187,101715093651496),(1190,3468402264857574031380),(1193,136901614051380),(1204,3416405),(1212,210015110414430),(1213,1720443783441145871),(1217,1121520016703504534),(1219,1333122117772058660),(1220,1121531562716471480),(1223,1098999269653364941),(1224,986405429000274068),(1226,16175022289),(1231,12987016787981905371153),(1232,66524010545172),(1234,127008694296791),(1238,169328347742228),(1243,1720443783642538031),(1244,12618969113984703545351),(1252,139105066664108),(1254,139102651064468),(1255,139102516822164),(1257,14832804046),(1258,127557107761288),(1260,1153060607593439420),(1262,135254360342663),(1265,3449209),(1267,123709488152729),(1268,3383655),(1270,210013231210558),(1271,30830929165428868816117799),(1276,633901471333153050184327495877),(1279,402914927172199259859320345741439292030982),(1284,981901830580748422),(1286,14295867540),(1288,123709823770784),(1289,117108257235078),(1290,10268876934),(1296,1044961022799683748),(1299,16644751572),(1300,127557309087753),(1303,932341890627543176),(1306,25636356155),(1311,1261055726097432584),(1312,170428463489062),(1316,3468379744108309430294),(1321,732885892617803082095596290054),(1322,208915598770268),(1323,1531278304836354068),(1329,115456585160745593109839916),(1335,309521886228302928163606331430),(1336,16712114228),(1340,218254266122244),(1343,4612122918174616682528),(1349,558479892791279653),(1351,1387155418031357977),(1352,1711498158918287452),(1356,217709342736460),(1368,217709812637772),(1372,4612194981816907989030),(1375,1657386792527913008),(1377,1153045213960839328),(1379,127008492937348),(1380,1153045214095081632),(1387,37783027504065619404734508),(1388,68727597662268),(1390,544987237797478422),(1393,68727597678654),(1395,68727597793340),(1402,1085494518889906311),(1403,16980090932),(1405,1841994790200295428),(1407,131951059410985),(1408,84122774061188),(1409,9003002016997009727636),(1412,3136320334185749331972),(1414,9076766467046702309459),(1416,936845490254913669),(1418,15090697706921468829704),(1421,12986944723789791100945),(1430,135254360342735),(1433,1585320401255964704),(1436,1711436585461653564),(1440,68727597793372),(1441,170428463259667),(1443,14429642884),(1444,9076798001593969688708),(1446,8560271153131190100104),(1449,1318928),(1450,1612345298226036777),(1453,122609976590540),(1454,14967038156),(1455,16980287641),(1457,274751466596843564),(1460,544988887400448032),(1463,886458763679656441239577174060),(1465,936845490254921873),(1468,1711436585461653596),(1469,936845489315389576),(1470,118207634522244),(1473,12544240884268098854917),(1475,1878069770868924493),(1481,74357793388417197140459718),(1484,127008492937426),(1486,3320792278522472734741),(1487,10330559509787811454981),(1488,127557309087877),(1490,8560316187478465282246),(1494,3320765255821773955076),(1496,623995533130310267332200112324),(1497,2515249074903823188992562502352900),(1498,841829452995864751357164568580),(1512,828750302635262087),(1515,14020088496554443702318),(1520,135254628819094),(1521,1720437186371412047),(1523,114860939934234693262360653),(1527,9445818463007429894320),(1531,68727597809726),(1533,1531276106215890964),(1539,169328817643540),(1547,1697918088252801049),(1555,1062977070777933988),(1556,1099010815733571789),(1564,1715931938080210966),(1576,10920981420936486133777),(1579,140752589668572),(1581,139102651064525),(1584,34638710341676),(1585,14430101639),(1586,15101255815),(1588,563016481458937918),(1594,138554573168781),(1597,563003285574238233),(1599,14295408774),(1600,123709957996749),(1611,131407076245681),(1612,1085495068646211720),(1614,126947615437574834867355666),(1616,9335178535360133562461),(1617,207266330877997),(1619,12618969113984703447062),(1622,10330559509787341668357),(1623,544991083806138388),(1625,1153060609606778932),(1627,8412152194057900466201),(1630,15101280465),(1639,549501283858890793),(1640,125909182669013),(1644,40546159957512829663820024801894563925),(1646,1720443784515035223),(1652,117112150016204),(1653,1333140808999944228),(1667,1837521980522930254),(1673,1585320401255948368),(1674,1657386790648406055),(1676,7464233777429770628539699872514124),(1680,3505273228957730586668),(1681,1022438075987951764),(1688,15238406781248626540566),(1691,67077121941551),(1692,11363649242107862130708),(1695,767560607753329674936702705717),(1697,1697924137312157775),(1699,120960574496901),(1701,1396163717401845785),(1703,1153045214564884640),(1710,136904567349432),(1712,140754200338616),(1718,1540284404713701401),(1722,126045163959114853190877234),(1726,1603336999258267693),(1728,9445818464107210014865),(1729,1711436585126027349),(1738,1216014784571498502),(1739,1720442134777831503),(1741,10330559500991047294984),(1742,13134536697925339521029),(1746,14020088513050138288205),(1747,1612349146650951721),(1750,25636487227),(1760,30829748429675369062522886),(1764,558479892791279660),(1770,1711436585126035507),(1776,210015110160455),(1777,14094852772111974023247),(1778,141304224686176),(1779,544987237797503001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693708 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xfe021803f04dd 0x55c01d803704dd 0x1c6403f85e5007e 0x12201bc65510b2) (w 0x13e468a85eb04c2 0xd7401b81510296 0x14bc41283350f3e 0x180c3be83931532)) (q (w 0x65c4f686b5173a 0x213c482885910ba 0x171c495884d1262 0x4c32a88551076) (w 0x604050403781f6 0xc7c1ae80470d56 0xcd43cf8781058a 0xe4c54c8b9d0f12))) (q (q (w 0x213c48288590efa 0x4c32a88570ff2 0xfa436980f101f6 0x9ac12f85e90bd6) (w 0x24ac01c803704ca 0x215441d884d1262 0x171c11480130caa 0x33402085c700ba)) (q (w 0x4c32a884d1262 0xe242198086806f 0x269465e84e908da 0xe61b4840f0c92) (w 0x2d7201fc08b0145 0x22dc020c7cb18b6 0x15416d88b48087 0x2a3c07a878d025a)))) (q (q (q (w 0x1b8c02188af1212 0x22dc156884f12d2 0x4c32a88590ef6 0xdc45c88b1117a) (w 0x127c27b8a62806f 0xde44318443088a 0x1c643bd830d003e 0x213c4b488590dc6)) (q (w 0x4c328884d1262 0x1341cd404381f6 0x11e3e584ef09da 0x4c01b82eb1179) (w 0x268411e8c06806f 0x273446240498026 0x23a40b280ef01f6 0x3ec4e688ae809b))) (q (q (w 0x2164371804901de 0xdc024c0130ca2 0x3ec02388ca80ab 0x13402a840f02ca) (w 0xaac4584037806e 0x4c01b804d81aa 0x77c0db4037917a 0x194442c877b0db2)) (q (w 0x2c345da40558026 0x37240938129146a 0xb2c02a88c30f1a 0x192465789a105da) (w 0x213c4b4871906d2 0x1dec3f6884d1262 0x194442c86e30612 0x15602082ad0026))))) (q (q (q (q (w 0x10402a80fb115d 0x1060248037116e 0x12ca024c40b00a5 0x2822029c6390622) (w 0xdcc596814309da 0x192421584870f96 0x6dc3ca88e480ab 0x232c07d8a8f195e)) (q (w 0x2164371877b00aa 0x10447480130ca2 0xde009804d006e 0x1b8438c83a7147d) (w 0x194442c877b0262 0xdc45e40418026 0x7403a8304806f 0x24c437185bf1b5a))) (q (q (w 0x27a415685a31076 0x215442c877b109a 0x44a00ec0130ca2 0x1dec603811906fe) (w 0x1b8c156884d1262 0x136009865110b2 0x1340a682c700dd 0x16b410281c10386)) (q (w 0x213c48286e30a3a 0x213449881ed13d2 0x21643bd82ad10aa 0x10e445a80130ca2) (w 0xdc00e88b9004a 0x22bc07d8122809b 0x1b8c3bd864b042a 0xf5c009865110b2)))) (q (q (q (w 0x7b4026801d1172 0xab442a884d1262 0xdc32888590ef6 0x57c00981930026) (w 0x164007401d806e 0xbc382846f0286 0x2362017cc5b16ba 0x1fac09786cd05b6)) (q (w 0x13846f283d70432 0x28d445c82a317f6 0x4a42df85c90606 0x1e341828a8b025a) (w 0x5940f68317036a 0x115c1568909151e 0x1b8c3bd885501f6 0x24c4427896910b2))) (q (q (w 0xbc4578651109a 0x57c00988ad0026 0x1361ed88d8805f 0x22f401b801d005d) (w 0x353c56183c2803b 0x3c03b804a805f 0x103c02340379622 0x25e42ef8b40808f)) (q (w 0x1e043d2849b1a26 0x7143d780031086 0x2c4115806b0e62 0x123c42b87f91262) (w 0xab44278911059e 0x21643718c071342 0x1944426866d071a 0xec370404b8026)))))) (q (q (q (q (q (w 0x1dec03480df1102 0x1b8c60380b1091e 0x19dc07e8d7480ab 0x12c41580550006) (w 0x24c405886ff0456 0x213c48882cf091e 0x21643718c07055a 0x1944426866d071a)) (q (w 0x1ac021404b8026 0x213c48882cf0096 0xe3442c86e3180e 0x4c328884d0cda) (w 0xb3c4b4804b064a 0x2164371884f1222 0x10e00e80130ca2 0x22c4025c48d01d9))) (q (q (w 0x3ec457804301de 0x37a015c02b0086 0x147433b85ad00e2 0x17644087068087) (w 0x194442c8719064d 0x1b8c02140698026 0x215415681ed13d2 0x21643bd884d1262)) (q (w 0x2bc00983c70ca2 0x1e40cd88b9064a 0x1d543a986e900d2 0x25a40a686fd0e9e) (w 0xab40f6884f1222 0x4cc1e3877b10aa 0x194442c884d1262 0x101c61340438026)))) (q (q (q (w 0x74021802a80d7 0x216437182ce8057 0x152021c84f1222 0x21643368055871a) (w 0x4c3288043109a 0x1c613e8ac680df 0x2134336837900a9 0x194442c87190086)) (q (w 0x295202ac01d0026 0x11f44bc8d950316 0x29043c087a50722 0x1cec0f887bf0342) (w 0x6c3d886f90e52 0x8ac0018001002a 0x19dc3aa87530e9e 0xab44d0838d00de))) (q (q (w 0x1bec3bd80430cda 0x2134498884f1222 0x194442c86e3091e 0x1bc00f82f50026) (w 0x25a43bd866d180e 0x194442c86e3109e 0x154015801d0026 0x2fc1e8897a803f)) (q (w 0x3f412c8d3f078a 0x1d6c3df81a1052e 0x6c41987b10e52 0x1bf41158003002a) (w 0x19dc3aa87530e9e 0x301c4d0838d00de 0x10c427866d055a 0x213449886fb0ef6))))) (q (q (q (q (w 0x194442c86e3091e 0x7402a801f0026 0x38446240038056 0x11c460401591a2) (w 0x1c200dc8db119a 0x3844d2836908ba 0x33a41f8839a803f 0x13043e78a11016e)) (q (w 0x7c45f8047834e 0xac00d8015081e 0xe00180ef01f6 0xba42aa8de106bd) (w 0xe6400083cb0f42 0x215415681ed095e 0x216437187190ef6 0x193c426893113d2))) (q (q (w 0xbec2c98c690026 0x22ba000c0130b7e 0x6e459801581c2 0x1a40cc84e51165) (w 0x7b412c874f092e 0x1dec0218855055a 0x1b8c247884d1262 0x22c4328801b10b2)) (q (w 0x600088b90026 0x53200dc0e10099 0x1340b483df021a 0x543bd89111262) (w 0x22c442c884f109a 0x407d866d0ca2 0xac00e80130006 0xe360802e8003)))) (q (q (q (w 0xcb200fc0e30025 0x21643bd8d4b0066 0x3dc0098651109a 0xce00e8001003e) (w 0xe6c2cf83131321 0x236c0d9803d11b2 0x55c0cc82a9073a 0x348426881df0076)) (q (w 0x22bc19686e11b82 0x4c41e383310666 0x1c643bd884d1a96 0x1944427891110b2) (w 0x3dc07d80ef0026 0x7401988b9003e 0x3a200fc0010056 0x34dc1e383310796))) (q (q (w 0xab46a581310196 0x1b8c38c877b109e 0x1944426890b10b2 0x400f866d0026) (w 0xe44584001803a 0x54458401f916e 0xce07088b08057 0x77c0f386d91189)) (q (w 0x34e416688c3036e 0x19bc0474039855a 0x1a341d48a350662 0x19b40098ae7018e) (w 0xf624280b08077 0x24c401c803b0632 0xe343bd86e31222 0x2164427884d02ce))))))) (q (q (q (q (q (q (w 0x19b400988bf0ca6 0x80c0db403989e6 0x2a3c01dc77b01be 0x1b8c17c838d009b) (w 0x19440218859109a 0x19b4009803901f6 0xce00e80010066 0x10c17c87ed0099)) (q (w 0x2164371877b01f6 0x135a01cc0130ca2 0xab41848727027a 0x4cc01e40438dc6) (w 0xec4d0403d8182 0xc241e3877b0fda 0x194442c86e3055a 0x6c466403b8026))) (q (q (w 0x24c4021803b007a 0x21643bd87ed109a 0x6e00983c70ca2 0xea01cc0391181) (w 0xe4099874f090a 0x21643bd87ed078e 0x4c328884d1262 0x7401980010036)) (q (w 0xf1c19880348037 0x1dec6a580410fda 0xce009865110b2 0xd626f8be31bc5) (w 0x7400080330035 0x6e02480368003 0x1bbc2378ba116f9 0x69c64084e5096a)))) (q (q (q (w 0xf5c20984e918ca 0x6000888a803b 0x274c1cd8611131d 0x31fc27784ed13ba) (w 0xce215804b01da 0x18a45d083771725 0xda43248b99158e 0x326457a87e0806f)) (q (w 0x1c5a01cc3d7010e 0x192419080eb0866 0xf63af8da68077 0x22c400081b10221) (w 0xada020c8b3116e 0x4c32580390272 0x1f7c50980010356 0x289c45c88b30002))) (q (q (w 0x4c02084570c96 0x177432580028073 0xa400081ab0026 0xe402088b30026) (w 0x10422b864b144e 0xd2410b40038026 0x45400040399a8e 0x10e07782b68083)) (q (w 0xee2001c003116d 0xda40ca842d0692 0x49c15b404b881e 0xf1c6e081a3194e) (w 0x192c45e8041136e 0x1dec4dc80290002 0x28d448582ad10b2 0x1364328884d1262))))) (q (q (q (q (w 0xe2a380130006 0xc000804b1161 0xc45580128007 0x265421884348097) (w 0x7dc04689d5174a 0x12c207800106d2 0x2d7401b40038006 0x103c1b489d50006)) (q (w 0xe000804b011a 0xc609f803102f1 0x327201bc003116d 0x365c56b81470e42) (w 0xf1c3818a350732 0x4c3598cdd006e 0x1fe45f384d90cda 0x278c488890b1262))) (q (q (w 0x1944427884d10ae 0xde009866d09b2 0x24dc36083d70071 0x6ac02082b7005e) (w 0x404680290c96 0xbe01b88b30026 0x4c01bc0291179 0x4c45588b1005e)) (q (w 0x1040d184b6805f 0xbc00080130c96 0x1c14268847e8073 0x3bc50a883d0232) (w 0x24c432581a3056e 0x27a445b82ad0b46 0x215442c877b109a 0xbc09f80030c9e)))) (q (q (q (w 0x4da025c0010026 0x365c09f81a30086 0x12843368ca31682 0x192c45788b70096) (w 0x1dec22b80010292 0x24c4427896910b2 0xc017864f109a 0x22ca001c0390026)) (q (w 0xbc001800102d6 0x192c15b80008007 0xec4000402f8026 0xc009864b03fe) (w 0x4140d1802e8073 0x1ec00780010276 0xbe0008039010a 0xe63ef81750771))) (q (q (w 0x1940d689ff1359 0x4d426c8a350e06 0x1b8c3a480010292 0x4c42689311216) (w 0x1dec00187ed055a 0x2d7c000404390b2 0xbc21c804311ae 0x11a021c0130c9e)) (q (w 0x12e4598001022a 0xbc45840438086 0x404008817a809b 0x136402087030346) (w 0x40a487ed009a 0x213448588590ef6 0xc325864f0872 0x22ac02580130086)))))) (q (q (q (q (q (w 0x23ca000c013005e 0x142001c00115ee 0x7ec1a3856d1762 0xe1a008c0010a42) (w 0x43c203836b00fa 0x1122009c001068e 0x48457b822d0c5a 0x2dc001402f8002)) (q (w 0x10440c44041899a 0x1b1426940438002 0x13632380428097 0x10600081210081) (w 0x273c00180570899 0x4266812115ee 0x42668121016e 0x15610088b88007))) (q (q (w 0x222a001c0031179 0x402740098012 0x15e0fe8232809f 0x1466688cbd00a1) (w 0x1960008347080e 0x1a6012801311a5 0x16fc035859105f5 0x1be00081cf0006)) (q (w 0x1bc0098407119d 0x403481cf0a4a 0x244404e82d68027 0x2134498890b109e) (w 0x4c432888570ff2 0x1a401288dc80d3 0x4e00980090006 0x6a469184cb0b71)))) (q (q (q (w 0x18ac00186810242 0x101c0358a210002 0x17740e7806b868e 0x22ec03280130002) (w 0x19609080468027 0x2ea037c6810021 0x9445c40718746 0xbbc3ce811e80eb)) (q (w 0x166c6f0860b0dfe 0xccc17d85550aa2 0x79c63485bf0662 0x27a442c877b11a2) (w 0x148c329884d1262 0x1ba03cc00300ea 0x1e400180750bba 0x27ba037c0090026))) (q (q (w 0x35b426c8c1717ce 0x213c4888131053e 0x215c3fc884d1216 0x19446d40798cda) (w 0x177434080110002 0x24c403a803500f2 0x2134485813102ee 0x4c00186510322)) (q (w 0x294a001c00900de 0xc45d40118002 0x73c012806a8007 0x148c45840138002) (w 0x426082be806b 0x160c02840658c3e 0x1460008003068e 0x22035c90d1a61))))) (q (q (q (q (w 0x4c012803500aa 0xe001800b116e 0xe00180511165 0x40fd8ca106a9) (w 0x16a40b9862315ee 0x3c04182708013 0x275406184188027 0x88402d827f0712)) (q (w 0x23408b8013044a 0x7ec08381f7080e 0xc2009c001039e 0x40fd86491852) (w 0x4fc08587da804b 0x12b45a040318002 0x22bc28580358fca 0x25a433684f30006))) (q (q (w 0x1460008651109e 0x2dba027c04f1115 0x1d244f482091242 0x213412281b50ef6) (w 0x193c5a0805110b2 0x22dc28587e503ce 0x15fc2798025115e 0x222c000866d0006)) (q (w 0x33ac19c4051917a 0x188c0e48345036a 0x1a8c204810b0976 0x15fc0fd849715ee) (w 0xce202ac0010b52 0x6d4105805f048e 0x7ec57b83550976 0xc45785a90afe)))) (q (q (q (w 0x1d244b480550002 0x79c3278859109e 0x1444458025116e 0x4940094025809e) (w 0x8ba009c00109e6 0x22dc2df8453007a 0x21344f488b908d2 0x22c401280130ca2)) (q (w 0x13d468c40139116 0x962df845309b6 0x1e7421d80d30d99 0x114304835f0882) (w 0x8bc6d3855109b6 0x1dec2df81e708a6 0x213c4b488590e92 0xf6328884d13d2))) (q (q (w 0x1182009c0131175 0x4e45d80130006 0x420081cf0011 0xe6c2778b488013) (w 0x90c30d85b3023a 0x2bdc65986a113b2 0x1160008231046a 0x28bc0bf827700ad)) (q (w 0x1bbc02483e5014e 0x147c26781cb034a 0x22c0e781fb046a 0x135403840498002) (w 0x13e10384ff0a0a 0x22f2028c003115d 0x25a425080098012 0x1560288651109e)))))))) (q (q (q (q (q (q (q (w 0x213c4b4866d0069 0x15400480010ca2 0x213c4b481cf0802 0x2600080510ca2) (w 0xd600184f30a15 0x2e7c1038bad0e0d 0x213449888590e32 0x15632888570ff2)) (q (w 0xcbc14280c5031d 0x13dc1a686b30b7a 0x21ec5a9814f00aa 0x3c081815b0152) (w 0x8c40e980ef168e 0xc040d781bf01ca 0x1024335867b1162 0xd42d48af70d46))) (q (q (w 0x7ec24b8499093e 0x216437187190292 0x25a442689310376 0x1443288857109e) (w 0xd600080090026 0x66c2de8d8110f5 0x16440278bf70afe 0x1f9415a8b4118c2)) (q (w 0x149445e86c30cda 0x213449885dd09e6 0x213c48888570ff2 0xd400080510ca2) (w 0xdc428f404f8026 0x75c3168409001e 0x3bc0ee81bf0256 0x141426884db060e)))) (q (q (q (w 0x411881fb09fe 0x261c143883e80ab 0xd5445b81b503ae 0x16a42bf8053082e) (w 0x66c43d80010462 0x22c41808af700aa 0x21643a487190292 0x213c4b481bb0ff2)) (q (w 0x4c028865110ae 0x13c2d480350012 0x5c06740098002 0x22dc2f083bf14f2) (w 0x31a45fb81eb1532 0x25c6308b4313da 0x2d04336859b0b32 0x142445e88b915b2))) (q (q (w 0x25a442c877b09e6 0x19444268931109e 0x4c00480510002 0x136c58482f0806b) (w 0x2ccc27f8b690902 0x112027cb9f05ca 0x11600180a50d8e 0x40e784f3092e)) (q (w 0x147c277804880a7 0x22e44cf804510f6 0x73c00184f3014a 0x215c3fc80530002) (w 0x2d745a440498ca2 0x16cc0eb82310c36 0x1a84022869f13b2 0xc0fd80a50d8e))))) (q (q (q (q (w 0x2a62022c00115ee 0x112029cd07015a 0xc5202ac4f3092e 0xaf437783e5028a) (w 0x13bc180887b116e 0x11426780010736 0xf4000823515ee 0x267c003814909e6)) (q (w 0x15445c804f0332 0x215c3fc80090092 0x216438c884f12d2 0x149400980510ca2) (w 0xd400388b1006a 0x2a441aa400780a2 0x2600089691222 0x7ec0ee821f19b1))) (q (q (w 0x1c45d40138002 0x2234463828a800f 0xae444a40358002 0xd415d88b11092) (w 0x445e80030b06 0xc5c0844035800e 0x6641ee8a7f01de 0x254c25084d901fe)) (q (w 0x157401ec6210002 0x1442c183531162 0xd60008007006a 0x3c3828c6316b5) (w 0x40fd834502c2 0xd601a888a808b 0x17cc093874b0715 0xd2c1a8853f17c2)))) (q (q (q (w 0x2774596800f03ae 0x12600080450c52 0x1c02882bb089d 0xc5c04c8868809f) (w 0x13640988013129a 0x10446ae88b10cda 0x4250857d039e 0x1ab4039885e8027)) (q (w 0x11b4489868d06ae 0xd440e484ed062e 0x2cb400781d7023a 0x18ac314851b13ba) (w 0x7ec11880450092 0x12625080010cda 0x3c0eb811d033d 0x8c4022862913ba))) (q (q (w 0x134c024819b10f6 0x4c0f3857d0c8e 0x400588b700a2 0x217c05e8dd4808b) (w 0x31ec04e8a490666 0x4098866d09b2 0x114458841d0093 0x128445b801303ce)) (q (w 0x1c01a800b00a2 0x3582009c8b9009e 0xc1a980a50d8a 0x1774279800112a6) (w 0xd644580070026 0x1164cf874518a1 0x3a027c2bb1161 0x1b1202ac0770102)))))) (q (q (q (q (q (w 0x8c458405795ee 0x42088d5d009e 0x4c028800b116e 0x15a011c007006a) (w 0x20ec01240578002 0x14a012c70f0e2a 0x125c202849f0932 0x24c5a3802c80a7)) (q (w 0x14c0cc819b10f6 0x125c24c849f004a 0x1b1402b81fb0a4a 0x14402784d30bba) (w 0x8c2012c00109e6 0x8d45a6402d8002 0x11443d802d00aa 0x134c3628095004a))) (q (q (w 0x1442ee84f3009e 0x22c2012c1e70b06 0x80401286810096 0x2c45b85dd09e6) (w 0xd400980070046 0x4e0008120800f 0xc72011c00103c1 0x453840258002)) (q (w 0x11600081e4806b 0x7ea025c00103f1 0x40eb40538002 0x16e0008af680af) (w 0x39a02fc0010249 0x42ae406f8002 0x1ce000821a80e3 0x32da03ac001047d)))) (q (q (q (w 0x412440778002 0x1ee000827280f3 0x9e203ec00101b5 0x400c407f8002) (w 0x206000812a8033 0x9ea041c00116c5 0x407f40858002 0x24600081608117)) (q (w 0x3182049c0010155 0x45eb40958002 0x26600082be812f 0x119a050c0010505) (w 0x44a940a38002 0x29e000810a814b 0xc8a054c0010235 0x40e340ab8002))) (q (q (w 0x2c60008274815f 0x7aa059c00104b5 0x420840b78002 0x2ee00081ce8173) (w 0x73205ec001128d 0x421440bf8002 0x600082d88183 0x20c2061c0071165)) (q (w 0x31630e807f05c2 0x1102045c1ab0115 0x1bbc5d040c78956 0x1394262800f096a) (w 0x13a42bf841318ca 0x22065c1a7005a 0x263368ad9062e 0x22aa065c0cb0185))))) (q (q (q (q (w 0x145406b40cd8006 0x196430e8345034e 0x14c51386bf0826 0x32e06180cb0006) (w 0x33e45b800b144d 0x22e2069c4c709b9 0x31c21b40cb8196 0x15445fd83c90c12)) (q (w 0x27a42df8453075e 0x60f3822f0002 0x2be10480af157d 0x30c063c0d31179) (w 0x2424b8c5681a7 0x1a0400186c1115e 0x2134498897909a2 0x17742df864f109e))) (q (q (w 0x34c061804d0196 0x22ec45b80bb080e 0x32c2ee803b009a 0x99c1d740098186) (w 0x30c44588b70b7e 0x22da026c0090196 0x21343a489690002 0x22bc3288859109e)) (q (w 0x1c0018525009a 0x600484570196 0x2003c1291b35 0x32c2ee80c30076) (w 0x3244c140019176 0x18a463a841500aa 0x24429f828715fe 0x3c02b834b004e)))) (q (q (q (w 0x160c2748c650306 0x17742df80010c8e 0x32c06986810012 0xec45b40018186) (w 0x30c06585dd0002 0x238c2cd86888003 0x2636a8a790ea6 0xb82007c0010199)) (q (w 0x1874418807f0d76 0x101c05c80430cd2 0x2ec00180531192 0x2e40628042804f) (w 0xee20380bb00a6 0xec021c00f1175 0x3c013804f0d02 0x406180cb0bba))) (q (q (w 0x9e052808a801f 0xa1c068841516e5 0x2bc004887b034e 0x1d0441a8cad18a2) (w 0x1ac0f780890e1e 0x9c44581311872 0x16fc66783310666 0x22c4067841d03ce)) (q (w 0x144027866d0086 0xc00080c3001e 0xcc45840018196 0x29c0a04003915e) (w 0x260d1813f005a 0xa8414d89c90709 0x1b2a007c001008a 0x24146be402789b6))))))) (q (q (q (q (q (q (w 0x26004888a8067 0xfc00d86c7001d 0x6e02d887b16a6 0x1840338bb300b9) (w 0x9c6838a99162a 0x126411a801b0336 0x10e4250850b093e 0x216438c88b3005a)) (q (w 0x22ec32888570ff2 0x2de400788bc804f 0xa6c45c86c700de 0xf9c43d8b7b054e) (w 0x22d427f84fd0336 0x29e2007c0011166 0xad404a8ab1016e 0x1dec3368ad9170e))) (q (q (w 0x25a45c1891110b2 0x29e201dc651109e 0x2c6c558888102ba 0xec45e82350036) (w 0x216438c829901e6 0x3c4b488b51706 0x215c3fc8087004e 0xb4328884f1222)) (q (w 0xfe00088bb1166 0xad401d80951685 0x21643bd866d15b2 0xee328884f1222) (w 0xec45e82350035 0x9c007803f0336 0x22cc01688b5010e 0x215c3fc884f1222)))) (q (q (q (w 0x1dc00088bb0ca2 0x400188b30012 0xa2401240039162 0x37444085270f0a) (w 0x2b8c04782b30906 0x2e0c34482b5012a 0x25a442c877b15b2 0x19b442689311222)) (q (w 0x26327884f170e 0x1b4628800715f5 0x2a6439580ad0342 0x295c6ce40078726) (w 0x445a400f8676 0x9632380c08037 0xc2013c0031162 0x1dc001888b014a))) (q (q (w 0x252001c001004e 0x79c6678ab90522 0x164c32b8b390cda 0xc45940278b7e) (w 0x17c05040039162 0xb40f48002805b 0x2b5c04b402d917a 0x213c19889110e1a)) (q (w 0x1934571832907be 0x147400184d91176 0x6c01680318cda 0xc46f38158805b) (w 0x115c01688b51176 0xb6000800309b2 0x2f440b180bf1601 0x23405381a3010a))))) (q (q (q (q (w 0x22e445b808d03ea 0xb6016805f1116 0x1a415d845702b1 0xb6001802d1176) (w 0xb405c80a11179 0xc22b804f115e 0x208c1fe82568063 0x264039829d13a6)) (q (w 0x1884000801300f2 0xd41f089890c3e 0x1a0401688b90172 0xf4332403b8062) (w 0xd4001888b115e 0x12201fc3e10172 0x1f543df880505c6 0x142c28e841d11fa))) (q (q (w 0x4c400d88b7115e 0x19b4340800309b2 0x10c01f88b88087 0xc4016800b0076) (w 0xbc2d881da805b 0x23ac00080590082 0xb445e80030052 0xbe01b88ba8053)) (q (w 0xc15d8029115d 0xc60d18b028053 0x125c44580a90096 0x193c4278911012e) (w 0x13641948ae304da 0xde01480031176 0xc01b80691175 0xc22b8a270052)))) (q (q (q (w 0xde03e88bc8053 0x262201dc0291172 0x76a01fc0a50102 0x10630f824d00ea) (w 0x2944c4807b007e 0xfe2c480010152 0xe6c0aa83fd1451 0x27c38787410022)) (q (w 0x10941ab8013141a 0x20b40f3809d03de 0x10e401a85890262 0x2c45b851d0cda) (w 0x401f888b116a 0xb4001803b1172 0xf403840118052 0x162402188af1116))) (q (q (w 0x4445c807d117a 0x4600180290016 0xaec457802f0005 0x125c01840298006) (w 0x22ec054804b0032 0x66445801b00be 0x213c30480330129 0x19545718add15ce)) (q (w 0x4c445a88bb0b26 0x4400184d90032 0x1d4200cc0010052 0x2414148836d002e) (w 0x350c04a849b0946 0x2b8c5738b41109e 0x164c33684d90caa 0xc21c801b1176)))))) (q (q (q (q (q (w 0x5e00880190052 0x5c45780630035 0x22f200bc0110006 0x400885dd0126) (w 0xa605c82d08033 0x28c05580410101 0xa444580a50152 0x804014402d8002)) (q (w 0x2c001802d116e 0x6434086c5002e 0x22d200bc0110bba 0x4400188af00c6) (w 0xe4598001002e 0x11a008c5730071 0x6ac1fc40138026 0x22da00bc003017a))) (q (q (w 0x279c1ab8b550022 0x5c327884d13d2 0x22e400188b10036 0x2cc45d40119116) (w 0x22c4008888b1172 0x69c56440118006 0x5e001841304a6 0xa00ac0150005)) (q (w 0x125c2724019803a 0xc27981a70012 0x4400b80150032 0x2645c88b10036) (w 0x4600180b11176 0x2d200ac59f1b49 0x4400488d50d7e 0xa004c8b90006)))) (q (q (q (w 0x1600288af0026 0x1192008c8bb0012 0xc00886bf00ca 0x5e01b80108027) (w 0xedc4fc8c9717dd 0x1a040be83950042 0x115c2098589002e 0x4435f800b0012)) (q (w 0x22e400080130006 0x4600f80028013 0x4e00180c71161 0x242df82111169) (w 0x4600880130002 0x1b0444589a50655 0x242ee8003116e 0x63432580130d02))) (q (q (w 0x6c5bc84970b26 0x44329884f1222 0x3a00bc0090026 0x546c1800701f2) (w 0x1c6400184f30056 0x24144b488590e92 0x164c6a1884f1222 0x2400986530cda)) (q (w 0x1e008801b002e 0x3e00380251175 0x29bc55c830b0105 0x79c1ef86570662) (w 0x2c45b85bf199e 0x6c2c9866d1176 0x9c00440118012 0x1c008800e802b))))) (q (q (q (w 0x14003c8b10026 0x2e40328490800b 0xd04349839a801f 0x1aec011809b0756) (w 0x242ee83011042 0x460008003097e 0xa009c0051175 0x4c0068013001e)) (q (w 0x9540548010801b 0x22f445d88af1042 0x242ee80030576 0xe0068005000e) (w 0x3445a8015116d 0x4009800b0006 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h27 h28 h32 h44 h52 h58 h59 h63 h64 h78 h91 h96 h100 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u79 := (R (R (R Z3966 u15 15) u32 32) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have good : Claims4 f s2693708 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3767,(R u1 Z3 1),(R u1 Z3 1)⟩,Z990,Z2045,Z2911⟩,⟨⟨(R u100 Z180 100),Z3911,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1170 85),(R u37 Z2285 37),Z3158⟩,⟨(R Z481 u14 14),(R (R Z1445 u91 91) u96 96),(R Z2459 u64 64),Z3410⟩,⟨(R u78 Z717 78),(R (R u100 Z1865 100) u108 108),Z2686,Z3596⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3811,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1039,(R u57 Z2074 57),(R u121 Z2938 121)⟩,⟨⟨(R u79 Z331 79),Z4025,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1220,Z2341,Z3208⟩,⟨(R u78 Z504 78),(R (R Z1526 u14 14) u32 32),(R u121 Z2516 121),Z3447⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u37 Z1907 37),Z2771,Z3649⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3832,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1083 21),(R (R Z2140 u44 44) u58 58),(R u121 Z2981 121)⟩,⟨⟨Z377,Z4115,Z377,Z377⟩,Z1293,(R u78 Z2368 78),(R (R Z3312 u96 96) u127 127)⟩,⟨Z547,(R u100 Z1749 100),Z2591,Z3508⟩,⟨Z901,Z1958,Z2812,Z3703⟩⟩,⟨⟨⟨Z146,Z3874,Z146,Z146⟩,(R u21 Z1132 21),(R (R Z2193 u44 44) u59 59),Z3100⟩,⟨⟨(R u65 Z434 65),Z4141,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1340,(R Z2404 u15 15),Z3337⟩,⟨Z605,(R (R Z1788 u33 33) u36 36),Z2642,Z3548⟩,⟨(R u27 Z941 27),(R u101 Z1998 101),Z2863,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3775,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1011 u28 28) u52 52),(R u100 Z2049 100),(R u57 Z2926 57)⟩,⟨⟨(R u100 Z185 100),Z3923,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1188,Z2299,(R (R Z3179 u58 58) u64 64)⟩,⟨Z489,(R u21 Z1456 21),Z2469,Z3420⟩,⟨(R u78 Z721 78),(R (R u100 Z1869 100) u108 108),(R u100 Z2690 100),Z3603⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3818,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1050 21),(R Z2086 u33 33),(R u121 Z2942 121)⟩,⟨⟨(R u79 Z343 79),Z4039,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1230 u96 96),(R Z2352 u14 14),(R u63 Z3226 63)⟩,⟨(R u27 Z515 27),(R u78 Z1545 78),Z2548,Z3473⟩,⟨(R u79 Z808 79),(R u37 Z1913 37),Z2790,Z3665⟩⟩,⟨⟨⟨Z113,Z3841,Z113,Z113⟩,(R u85 Z1104 85),Z2152,(R u121 Z3039 121)⟩,⟨⟨Z402,Z4121,Z402,Z402⟩,(R (R Z1310 u28 28) u58 58),Z2372,Z3317⟩,⟨Z565,(R u100 Z1753 100),Z2607,Z3515⟩,⟨Z920,(R u37 Z1969 37),(R u63 Z2823 63),Z3708⟩⟩,⟨⟨⟨Z153,Z3878,Z153,Z153⟩,(R u21 Z1142 21),Z2207,(R Z3104 u108 108)⟩,⟨⟨(R u65 Z446 65),Z4152,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u27 Z1358 27),(R u79 Z2415 79),Z3351⟩,⟨(R Z615 u108 108),(R u100 Z1799 100),Z2674,Z3566⟩,⟨Z946,Z2019,(R (R Z2881 u52 52) u64 64),Z3749⟩⟩⟩,⟨⟨⟨⟨Z35,Z3783,Z35,Z35⟩,Z1017,Z2053,(R u121 Z2930 121)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z3932,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1195,(R u101 Z2316 101),Z3192⟩,⟨(R u78 Z496 78),(R u85 Z1475 85),(R Z2483 u108 108),Z3433⟩,⟨(R u79 Z772 79),(R u37 Z1879 37),Z2753,Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1066 85),(R u121 Z2102 121),(R u121 Z2973 121)⟩,⟨⟨Z353,(R (R Z4069 u32 32) u96 96),Z353,Z353⟩,(R u57 Z1245 57),Z2356,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨(R u27 Z522 27),(R u63 (R u27 Z1566 27) 63),(R (R Z2563 u52 52) u58 58),Z3491⟩,⟨(R u78 Z816 78),(R u101 Z1933 101),Z2794,Z3677⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1109 85),(R Z2167 u108 108),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z406,Z4126,Z406,Z406⟩,Z1317,Z2382,Z3322⟩,⟨Z576,Z1757,(R (R Z2616 u52 52) u59 59),Z3522⟩,⟨Z925,(R u37 Z1973 37),Z2839,Z3715⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3882,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1156 85),(R Z2219 u108 108),(R u57 Z3112 57)⟩,⟨Z462,(R (R (R u27 Z1366 27) u28 28) u59 59),(R Z2429 u127 127),Z3376⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1809,Z2678,Z3572⟩,⟨(R Z959 u17 17),Z2026,Z2894,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3789,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1029,Z2061,(R u121 Z2934 121)⟩,⟨⟨(R u78 Z290 78),Z4017,(R u78 Z290 78),(R u78 Z290 78)⟩,(R Z1206 u32 32),Z2330,Z3204⟩,⟨Z500,Z1507,(R Z2487 u108 108),Z3439⟩,⟨Z777,(R u101 Z1895 101),Z2767,Z3639⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3828,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1078 21),Z2117,(R u121 Z2977 121)⟩,⟨⟨Z373,(R (R Z4075 u32 32) u96 96),Z373,Z373⟩,(R u121 Z1271 121),(R u78 Z2362 78),Z3301⟩,⟨(R u79 Z539 79),Z1729,Z2586,Z3500⟩,⟨Z896,(R u101 Z1938 101),(R Z2803 u117 117),Z3694⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3864,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1128,Z2181,Z3085⟩,⟨⟨(R u1 Z415 1),Z4133,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1336,(R u63 Z2388 63),Z3328⟩,⟨(R (R Z591 u28 28) u44 44),Z1782,Z2630,Z3543⟩,⟨(R Z930 u81 81),(R u101 Z1986 101),(R (R Z2856 u117 117) u127 127),Z3721⟩⟩,⟨⟨⟨Z175,Z3886,Z175,Z175⟩,(R u85 Z1166 85),Z2276,(R u121 Z3137 121)⟩,⟨Z474,Z1440,Z2444,Z3388⟩,⟨(R u79 (R u78 Z648 78) 79),(R u100 Z1848 100),Z2682,Z3578⟩,⟨Z981,(R Z2034 u36 36),Z2906,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3769,(R u1 Z5 1),(R u1 Z5 1)⟩,Z992,Z2046,(R u57 Z2923 57)⟩,⟨⟨Z181,Z3915,Z181,Z181⟩,(R u85 Z1171 85),(R u37 Z2287 37),Z3166⟩,⟨(R Z484 u14 14),Z1447,(R (R Z2460 u44 44) u64 64),Z3412⟩,⟨(R u78 Z718 78),(R (R u100 Z1866 100) u108 108),(R u100 Z2687 100),Z3598⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3813,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1040,(R u57 Z2076 57),(R u121 Z2939 121)⟩,⟨⟨Z333,Z4026,Z333,Z333⟩,Z1221,Z2343,Z3209⟩,⟨Z505,(R u78 Z1532 78),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3449⟩,⟨(R u79 (R u78 Z804 78) 79),(R u37 Z1908 37),(R Z2776 u53 53),Z3651⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3833,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1084 21),(R (R Z2141 u44 44) u58 58),(R u121 Z2982 121)⟩,⟨⟨Z399,Z4116,Z399,Z399⟩,Z1294,Z2369,(R (R Z3313 u96 96) u127 127)⟩,⟨(R u79 Z551 79),(R u100 Z1750 100),Z2592,Z3509⟩,⟨Z903,(R u37 Z1959 37),Z2813,Z3704⟩⟩,⟨⟨⟨Z147,Z3875,Z147,Z147⟩,(R u21 Z1133 21),(R (R Z2194 u44 44) u59 59),(R Z3101 u108 108)⟩,⟨⟨(R u65 Z437 65),Z4144,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u27 Z1352 27),Z2409,Z3339⟩,⟨Z612,(R u100 Z1796 100),Z2643,Z3551⟩,⟨Z943,(R u101 Z2000 101),Z2869,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1013 u28 28) u52 52),(R u100 Z2050 100),(R u57 Z2927 57)⟩,⟨⟨(R u100 Z186 100),(R (R Z3925 u32 32) u96 96),(R u100 Z186 100),(R u100 Z186 100)⟩,Z1189,(R u101 Z2304 101),(R (R Z3180 u58 58) u64 64)⟩,⟨(R u78 Z491 78),(R u21 Z1458 21),Z2471,Z3424⟩,⟨(R u78 Z723 78),(R (R u100 Z1870 100) u108 108),Z2691,Z3604⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3820,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2093 121),(R u121 Z2943 121)⟩,⟨⟨(R u79 Z344 79),Z4041,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1235,(R Z2353 u14 14),(R u63 Z3227 63)⟩,⟨Z516,(R u78 Z1546 78),Z2551,Z3475⟩,⟨(R u79 Z810 79),(R u37 Z1914 37),Z2791,Z3666⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1106 85),(R Z2164 u108 108),Z3052⟩,⟨⟨Z403,Z4122,Z403,Z403⟩,(R (R Z1311 u28 28) u58 58),(R u78 Z2373 78),Z3318⟩,⟨Z566,(R u100 Z1754 100),Z2610,Z3517⟩,⟨Z922,(R u37 Z1970 37),(R u63 Z2824 63),Z3710⟩⟩,⟨⟨⟨Z155,Z3879,Z155,Z155⟩,(R u21 Z1143 21),Z2214,Z3105⟩,⟨⟨(R u65 Z449 65),Z4162,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u79 Z2417 79),Z3353⟩,⟨(R Z616 u108 108),(R u100 Z1800 100),Z2675,Z3568⟩,⟨(R u27 Z953 27),Z2020,(R (R Z2884 u52 52) u64 64),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3784,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1020,(R u100 Z2054 100),(R u121 Z2931 121)⟩,⟨⟨(R u78 Z284 78),Z3933,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1201,(R u101 Z2317 101),Z3198⟩,⟨(R u78 Z497 78),(R u85 Z1481 85),(R Z2484 u108 108),Z3434⟩,⟨(R u79 Z773 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2764,Z3633⟩⟩,⟨⟨⟨Z87,Z3825,Z87,Z87⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2106 121),(R u121 Z2974 121)⟩,⟨⟨Z367,(R (R Z4070 u32 32) u96 96),Z367,Z367⟩,(R u57 (R u27 Z1248 27) 57),Z2358,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨(R u27 Z528 27),(R u63 (R u27 Z1571 27) 63),(R (R Z2565 u52 52) u58 58),Z3495⟩,⟨(R u78 Z818 78),(R u101 Z1934 101),Z2796,Z3686⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1110 85),Z2168,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u1 Z408 1),Z4129,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1326,Z2383,Z3323⟩,⟨(R (R Z588 u28 28) u44 44),Z1758,(R (R Z2618 u52 52) u59 59),Z3524⟩,⟨Z927,(R u37 Z1974 37),Z2842,Z3716⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3883,(R Z165 u36 36),(R Z165 u36 36)⟩,(R u85 Z1157 85),(R Z2220 u108 108),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z463,Z1434,Z2435,Z3378⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1811,(R u100 Z2679 100),Z3574⟩,⟨Z968,Z2027,Z2899,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3791,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1032,Z2064,(R u121 Z2935 121)⟩,⟨⟨(R u78 Z291 78),(R (R Z4019 u32 32) u96 96),(R u78 Z291 78),(R u78 Z291 78)⟩,Z1214,Z2332,Z3205⟩,⟨Z501,Z1518,Z2488,Z3441⟩,⟨Z795,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2768,Z3641⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3829,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1080 21),Z2124,(R u121 Z2978 121)⟩,⟨⟨Z374,(R (R Z4076 u32 32) u96 96),Z374,Z374⟩,(R u121 Z1280 121),(R u78 Z2365 78),Z3302⟩,⟨Z542,Z1732,Z2588,Z3501⟩,⟨Z897,(R u101 Z1939 101),(R Z2804 u117 117),Z3696⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,Z2183,Z3091⟩,⟨⟨(R u1 Z417 1),Z4134,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1337,(R u63 Z2390 63),Z3331⟩,⟨Z594,Z1785,Z2636,Z3545⟩,⟨(R Z932 u81 81),(R u101 Z1987 101),(R (R Z2858 u117 117) u127 127),Z3722⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z3903 u32 32) u96 96),(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1167 85),(R u37 Z2278 37),(R u121 Z3138 121)⟩,⟨Z475,(R (R Z1441 u91 91) u96 96),Z2450,Z3399⟩,⟨(R u78 Z702 78),(R u100 Z1850 100),(R u100 Z2683 100),Z3579⟩,⟨(R (R Z983 u81 81) u91 91),(R u100 Z2042 100),Z2907,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3773,(R u1 Z9 1),(R u1 Z9 1)⟩,Z995,Z2047,(R u57 Z2924 57)⟩,⟨⟨(R u100 Z182 100),Z3916,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1180,(R u37 Z2290 37),Z3168⟩,⟨(R u78 Z486 78),(R u21 Z1449 21),(R (R Z2461 u44 44) u64 64),Z3415⟩,⟨(R u78 Z719 78),(R u100 Z1867 100),Z2688,Z3601⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3816,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1041,(R u57 Z2080 57),(R u121 Z2940 121)⟩,⟨⟨(R u79 Z334 79),Z4031,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1224,Z2346,Z3210⟩,⟨Z509,(R u78 Z1536 78),Z2541,Z3469⟩,⟨(R u79 (R u78 Z805 78) 79),(R u37 Z1910 37),(R Z2777 u53 53),Z3661⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3835,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1085 21),(R (R Z2143 u44 44) u58 58),(R u121 Z3027 121)⟩,⟨⟨Z400,Z4117,Z400,Z400⟩,Z1296,(R u78 Z2370 78),(R (R Z3314 u96 96) u127 127)⟩,⟨(R u79 Z556 79),(R u100 Z1751 100),Z2593,Z3510⟩,⟨(R Z906 u17 17),(R u37 Z1960 37),(R u63 Z2814 63),Z3706⟩⟩,⟨⟨⟨Z149,Z3876,Z149,Z149⟩,(R u21 Z1140 21),(R (R Z2195 u44 44) u59 59),(R Z3102 u108 108)⟩,⟨⟨(R u65 Z440 65),Z4146,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u27 Z1353 27),(R u79 Z2412 79),Z3341⟩,⟨(R Z613 u108 108),(R u100 Z1797 100),Z2644,Z3563⟩,⟨(R u27 Z944 27),Z2009,Z2875,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3778,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1014 u28 28) u52 52),Z2051,(R u57 Z2928 57)⟩,⟨⟨(R u100 Z187 100),Z3929,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1192,(R u101 Z2310 101),(R (R Z3181 u58 58) u64 64)⟩,⟨(R u78 Z492 78),(R u21 Z1461 21),Z2475,Z3430⟩,⟨(R u79 Z755 79),(R u37 Z1873 37),(R u100 Z2692 100),Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3821,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1060 85),(R u121 Z2096 121),(R u121 Z2944 121)⟩,⟨⟨(R u79 Z346 79),Z4048,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u57 (R u27 Z1239 27) 57),(R Z2354 u14 14),(R u63 Z3231 63)⟩,⟨(R u27 Z520 27),(R Z1548 u96 96),Z2560,Z3488⟩,⟨(R u79 Z812 79),Z1931,Z2792,Z3668⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3858,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1107 85),(R Z2165 u108 108),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z404,Z4124,Z404,Z404⟩,(R (R Z1312 u28 28) u58 58),(R u78 Z2374 78),Z3319⟩,⟨Z567,Z1755,Z2613,Z3519⟩,⟨Z923,(R u37 Z1971 37),(R Z2829 u53 53),Z3712⟩⟩,⟨⟨⟨Z158,Z3880,Z158,Z158⟩,(R u21 Z1144 21),(R Z2217 u108 108),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z455,Z4163,Z455,Z455⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u79 Z2421 79),Z3372⟩,⟨(R Z617 u108 108),(R u100 Z1801 100),(R u100 Z2676 100),Z3569⟩,⟨(R u27 Z954 27),Z2021,(R (R Z2885 u52 52) u64 64),Z3755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3786,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1023,(R u100 Z2055 100),(R u121 Z2932 121)⟩,⟨⟨(R u78 Z287 78),Z3936,(R u78 Z287 78),(R u78 Z287 78)⟩,(R Z1203 u32 32),Z2325,Z3199⟩,⟨(R u78 Z498 78),(R u85 Z1487 85),Z2485,Z3436⟩,⟨(R u79 Z774 79),(R u101 Z1889 101),Z2765,Z3635⟩⟩,⟨⟨⟨Z88,Z3826,Z88,Z88⟩,Z1076,(R u121 Z2109 121),(R u121 Z2975 121)⟩,⟨⟨Z370,(R (R Z4071 u32 32) u96 96),Z370,Z370⟩,(R u57 (R u27 Z1251 27) 57),(R u78 Z2359 78),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R u27 Z532 27),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R Z2567 u52 52) u58 58),Z3496⟩,⟨Z883,(R u101 Z1936 101),Z2797,Z3690⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3862,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1111 85),(R Z2169 u108 108),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4130,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1328,(R u63 Z2385 63),Z3325⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1763 u97 97),(R (R Z2619 u52 52) u59 59),Z3525⟩,⟨Z928,Z1983,Z2851,Z3718⟩⟩,⟨⟨⟨Z173,Z3884,Z173,Z173⟩,(R u85 Z1158 85),(R Z2221 u108 108),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z469,Z1435,Z2437,Z3384⟩,⟨(R u79 (R u78 Z645 78) 79),(R Z1817 u97 97),Z2680,Z3575⟩,⟨Z969,Z2031,Z2900,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3792,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1037,(R u57 Z2067 57),(R u121 Z2936 121)⟩,⟨⟨(R Z296 u69 69),Z4023,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1215,Z2335,Z3206⟩,⟨(R u78 Z502 78),(R (R Z1521 u14 14) u32 32),(R u57 Z2490 57),Z3445⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),Z1905,Z2769,Z3644⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1081 21),Z2135,(R u121 Z2979 121)⟩,⟨⟨Z375,(R (R Z4077 u32 32) u96 96),Z375,Z375⟩,(R (R Z1282 u81 81) u91 91),Z2366,Z3304⟩,⟨(R u79 Z543 79),(R (R Z1734 u33 33) u36 36),Z2589,Z3503⟩,⟨Z898,(R u101 Z1941 101),Z2806,Z3697⟩⟩,⟨⟨⟨Z139,Z3868,Z139,Z139⟩,(R u21 Z1130 21),Z2188,Z3096⟩,⟨⟨(R u1 Z421 1),Z4137,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1338,(R u63 Z2394 63),Z3333⟩,⟨Z597,(R (R Z1786 u33 33) u36 36),Z2639,Z3546⟩,⟨(R Z934 u81 81),(R u101 Z1995 101),Z2859,Z3724⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3908,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1168 85),(R u37 Z2281 37),(R u121 Z3150 121)⟩,⟨Z479,(R (R Z1442 u91 91) u96 96),(R (R Z2456 u44 44) u64 64),Z3401⟩,⟨(R u78 Z709 78),(R u100 Z1851 100),Z2684,Z3589⟩,⟨(R (R Z988 u81 81) u91 91),(R u100 Z2043 100),Z2908,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3774,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1001,(R u100 Z2048 100),(R u57 Z2925 57)⟩,⟨⟨(R u100 Z183 100),Z3922,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1182,(R u37 Z2291 37),Z3178⟩,⟨Z488,(R u21 Z1452 21),Z2465,Z3417⟩,⟨(R u78 Z720 78),(R (R u100 Z1868 100) u108 108),(R u100 Z2689 100),Z3602⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3817,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1044 21),(R u57 Z2083 57),(R u121 Z2941 121)⟩,⟨⟨(R u79 Z335 79),(R (R Z4035 u32 32) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1227,(R Z2351 u14 14),(R u63 Z3225 63)⟩,⟨Z512,(R u78 Z1543 78),Z2547,Z3471⟩,⟨(R u79 (R u78 Z807 78) 79),(R u37 Z1911 37),(R Z2778 u53 53),Z3663⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3840,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1103 85),Z2148,(R u121 Z3028 121)⟩,⟨⟨Z401,Z4120,Z401,Z401⟩,Z1305,(R u78 Z2371 78),(R (R Z3315 u96 96) u127 127)⟩,⟨(R Z562 u91 91),(R u100 Z1752 100),Z2594,Z3512⟩,⟨(R Z908 u17 17),(R u37 Z1961 37),(R u63 Z2815 63),Z3707⟩⟩,⟨⟨⟨Z152,Z3877,Z152,Z152⟩,(R u21 Z1141 21),(R Z2196 u59 59),(R Z3103 u108 108)⟩,⟨⟨(R u65 Z443 65),Z4151,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u27 Z1355 27),Z2413,Z3349⟩,⟨(R Z614 u108 108),(R u100 Z1798 100),Z2645,Z3564⟩,⟨(R u27 Z945 27),Z2011,(R (R Z2880 u52 52) u64 64),Z3746⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3780,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R Z1015 u28 28) u52 52),Z2052,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z188,Z3931,Z188,Z188⟩,Z1194,(R u101 Z2313 101),(R (R Z3184 u58 58) u64 64)⟩,⟨Z495,Z1470,(R Z2482 u108 108),Z3432⟩,⟨(R u79 Z771 79),(R u37 Z1875 37),(R u100 Z2693 100),Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1062 85),(R u121 Z2100 121),(R u121 Z2945 121)⟩,⟨⟨(R Z349 u69 69),(R (R Z4068 u32 32) u96 96),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1242 57),(R Z2355 u14 14),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z521,Z1553,(R (R Z2562 u52 52) u58 58),Z3489⟩,⟨(R u78 Z814 78),(R u101 Z1932 101),Z2793,Z3670⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3859,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1108 85),(R Z2166 u108 108),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z405,Z4125,Z405,Z405⟩,(R (R Z1314 u28 28) u58 58),(R u78 Z2375 78),Z3321⟩,⟨Z570,Z1756,(R (R Z2615 u52 52) u59 59),Z3521⟩,⟨Z924,(R u37 Z1972 37),Z2838,Z3713⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3881,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1154,(R Z2218 u108 108),(R u57 Z3111 57)⟩,⟨⟨Z459,Z4165,Z459,Z459⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u79 Z2426 79),Z3375⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1808,Z2677,Z3570⟩,⟨(R u27 Z956 27),Z2025,Z2893,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3787,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1026,(R u100 Z2056 100),(R u121 Z2933 121)⟩,⟨⟨(R u78 Z288 78),Z3938,(R u78 Z288 78),(R u78 Z288 78)⟩,(R Z1204 u32 32),Z2329,Z3200⟩,⟨Z499,Z1500,(R Z2486 u108 108),Z3437⟩,⟨(R u79 Z775 79),(R u101 Z1891 101),Z2766,Z3637⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3827,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1077 21),(R Z2112 u97 97),(R u121 Z2976 121)⟩,⟨⟨Z372,(R (R Z4072 u32 32) u96 96),Z372,Z372⟩,(R u121 Z1268 121),Z2361,(R u63 (R Z3237 u59 59) 63)⟩,⟨(R Z534 u15 15),Z1712,Z2579,Z3498⟩,⟨Z894,(R u101 Z1937 101),(R Z2802 u117 117),Z3691⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3863,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1112 85),Z2170,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4131,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1335,Z2387,Z3327⟩,⟨(R (R Z590 u28 28) u44 44),Z1765,(R Z2620 u59 59),Z3540⟩,⟨Z929,(R u101 Z1985 101),(R (R Z2853 u117 117) u127 127),Z3719⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3885,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1159 85),Z2222,(R u57 Z3124 57)⟩,⟨Z473,Z1436,Z2439,Z3385⟩,⟨(R u79 (R u78 Z647 78) 79),(R u100 Z1845 100),(R u100 Z2681 100),Z3577⟩,⟨Z972,(R Z2033 u36 36),Z2903,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3810,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1038,(R u57 Z2070 57),(R u121 Z2937 121)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4024,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1218,Z2340,Z3207⟩,⟨(R u78 Z503 78),(R (R Z1524 u14 14) u32 32),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3446⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),(R u37 Z1906 37),Z2770,Z3645⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3831,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1082 21),(R (R Z2138 u44 44) u58 58),(R u121 Z2980 121)⟩,⟨⟨Z376,Z4114,Z376,Z376⟩,Z1288,Z2367,Z3307⟩,⟨(R u79 Z545 79),(R (R Z1735 u33 33) u36 36),Z2590,Z3505⟩,⟨Z899,Z1957,(R u63 Z2811 63),Z3701⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,(R u21 Z1131 21),(R (R Z2191 u44 44) u59 59),(R Z3099 u108 108)⟩,⟨⟨Z429,Z4138,Z429,Z429⟩,Z1339,(R u63 Z2399 63),Z3335⟩,⟨Z599,(R (R Z1787 u33 33) u36 36),Z2641,Z3547⟩,⟨Z936,(R u101 Z1996 101),Z2862,Z3733⟩⟩,⟨⟨⟨Z179,Z3910,Z179,Z179⟩,(R u85 Z1169 85),(R u37 Z2284 37),(R (R Z3155 u117 117) u127 127)⟩,⟨(R Z480 u14 14),(R (R Z1443 u91 91) u96 96),(R (R Z2458 u44 44) u64 64),Z3408⟩,⟨(R u78 Z715 78),(R u100 Z1857 100),(R u100 Z2685 100),Z3591⟩,⟨Z989,(R u100 Z2044 100),Z2910,Z3765⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
