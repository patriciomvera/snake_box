import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2751729 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138548129792016) (lf 57349) (lf 57349)) (lf 11745435815) (lf 1080987069898653840) (lf 13429734148748914294828)) (node (node (lf 112710479093893) (lf 123159664394326) (lf 112710479093893) (lf 112710479093893)) (lf 8781505959783715618958) (lf 1117012018962530456) (lf 1007699)) (node (lf 1237015) (lf 12819341499) (lf 69825498701911) (lf 140203773386943)) (node (lf 12819112091) (lf 745549) (lf 59930162274341) (lf 3227955))) (node (node (node (lf 10000343173) (lf 98966515908636) (lf 10000343173) (lf 10000343173)) (lf 468396903785332744) (lf 51132995510293) (lf 1957999)) (node (node (lf 7674638256168252850316) (lf 138553766936676) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849681) (lf 14967070875) (lf 140754200363224)) (node (lf 14429642887) (lf 851282596235411612) (lf 140202699612375) (lf 1157564759124410608)) (node (lf 999903581619568782) (lf 15906513101) (lf 56631493189671) (lf 3342663))) (node (node (node (lf 4765048839) (lf 125355600674856) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 990910679573102740) (lf 140203907735727)) (node (lf 1220629) (lf 1532083) (lf 68725987057693) (lf 68727664902236)) (node (lf 1270046982634954770) (lf 4228259873) (lf 123710025212121) (lf 3211529)) (node (lf 15100813465) (lf 7449862223) (lf 1908841) (lf 3293533))) (node (node (node (lf 9739988966106397196292) (lf 1753174) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1433647) (lf 999917878962176150) (lf 508967238012370992)) (node (lf 117108257235091) (lf 1564839) (lf 123709890928845) (lf 1139548160517701820)) (node (lf 103914386186389) (lf 116561924366468) (lf 9445746397716005191840) (lf 3195173)) (node (lf 10773348923201055662084) (lf 62128917192781) (lf 136905372803301) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 98966247473176) (lf 1106053) (lf 1106053)) (lf 127004935774343) (lf 5704933395) (lf 132507057823949)) (node (node (lf 96216999387271) (lf 136353804124246) (lf 96216999387271) (lf 96216999387271)) (lf 3288719377) (lf 6376104027) (lf 679987)) (node (lf 1252047976952643590) (lf 12819325083) (lf 12913153249393756520526) (lf 1153061708313116862)) (node (lf 14966595727) (lf 1794253) (lf 486445941139210276) (lf 3277119))) (node (node (node (lf 11074117765) (lf 123155772080156) (lf 11074117765) (lf 11074117765)) (lf 11879653543) (lf 50583239688212) (lf 69826572574799)) (node (node (lf 1543675923) (lf 139653412798566) (lf 1543675923) (lf 1543675923)) (lf 132503030800529) (lf 1810525) (lf 8389615675)) (node (lf 18143619768341) (lf 1135011022027194524) (lf 14967038159) (lf 3162371)) (node (lf 2214830105) (lf 13758931085) (lf 468430992672604198) (lf 3260747))) (node (node (node (lf 11208351879) (lf 139649252048936) (lf 11208351879) (lf 11208351879)) (lf 7315234853) (lf 52232641372183) (lf 131407143362735)) (node (lf 46732801122323) (lf 29140480991253) (lf 68725718491165) (lf 8389492828)) (node (lf 12550643867) (lf 4161142816) (lf 141302345490641) (lf 3195157)) (node (lf 123705863938193) (lf 14966989007) (lf 66528037642343) (lf 3318163))) (node (node (node (lf 84122371432581) (lf 1966192) (lf 84122371432581) (lf 84122371432581)) (lf 4228243495) (lf 123709622509781) (lf 132507192107185)) (node (lf 86321931657349) (lf 1482921) (lf 123709890863261) (lf 69827243532351)) (node (lf 121508719730843) (lf 56630151012359) (lf 1859683) (lf 3162407)) (node (lf 125905692598437) (lf 12396644407632502292496) (lf 1080992019110461608) (lf 3219847)))) (node (node (node (node (lf 1089541) (lf 123155503644696) (lf 1089541) (lf 1089541)) (lf 15503515783) (lf 14430150867) (lf 132507057627309)) (node (node (lf 11745222791) (lf 126458870415456) (lf 11745222791) (lf 11745222791)) (lf 3288702993) (lf 8255168603) (lf 2056371)) (node (lf 14429659287) (lf 9224227824150620029082) (lf 140202833862875) (lf 141304359002337)) (node (lf 12819062927) (lf 5436448837) (lf 1062977070778040516) (lf 3195205))) (node (node (node (lf 13221798021) (lf 136349911810076) (lf 13221798021) (lf 13221798021)) (lf 8560081976655523119240) (lf 121510599237829) (lf 61029808201775)) (node (node (lf 3422740499) (lf 138555109113976) (lf 3422740499) (lf 3422740499)) (lf 1466419) (lf 68725718605909) (lf 16980599003)) (node (lf 13745371906056) (lf 1432213954964701230) (lf 1843297) (lf 3227907)) (node (lf 53328528744465) (lf 8707854109071898083468) (lf 128108608413863) (lf 3211601))) (node (node (node (lf 13356032135) (lf 123157382692916) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 51682885550102) (lf 1144045712428351662)) (node (lf 29138736029701) (lf 3557064724) (lf 105181121517887267174711324) (lf 139105067180253)) (node (lf 12550627475) (lf 55531042086981) (lf 123709890961569) (lf 3293463)) (node (lf 29140078370853) (lf 16040714439) (lf 62129454227497) (lf 3178861))) (node (node (node (lf 756688309946753158) (lf 117661971955796) (lf 756688309946753158) (lf 756688309946753158)) (lf 12819243183) (lf 123709622509721) (lf 132507057856689)) (node (lf 117110136316053) (lf 2039977) (lf 139103053717661) (lf 69827176415294)) (node (lf 6936696433977169445004) (lf 127008023109831) (lf 15436906723) (lf 3326247)) (node (lf 125906229436549) (lf 132505178595473) (lf 68727060930661) (lf 98965710602256)))) (node (node (node (node (lf 2483200005) (lf 136349643374616) (lf 2483200005) (lf 2483200005)) (lf 22542605918217) (lf 14430134419) (lf 139104127393965)) (node (node (lf 44532435656713) (lf 139653010145376) (lf 44532435656713) (lf 44532435656713)) (lf 7583703057) (lf 16846135515) (lf 137454121795762)) (node (lf 1237139) (lf 103915996946589) (lf 15101321431) (lf 141304224751857)) (node (lf 14966513807) (lf 7315497029) (lf 1062977070777794724) (lf 3342661))) (node (node (node (lf 2617319431) (lf 1376296) (lf 2617319431) (lf 2617319431)) (lf 1433773) (lf 990910679573217476) (lf 140203907735783)) (node (lf 12013707411) (lf 1378133375302656018) (lf 68725987057749) (lf 16846119099)) (node (lf 14563877013) (lf 1564847) (lf 53332622934096) (lf 3318163)) (node (lf 10805813401) (lf 7449747535) (lf 1071984270166999206) (lf 3178845))) (node (node (node (lf 22541666164743) (lf 136351522422836) (lf 22541666164743) (lf 22541666164743)) (lf 12684992653) (lf 119311441649815) (lf 62129856716849)) (node (lf 46732801122309) (lf 103915996881045) (lf 123709890977949) (lf 139104127525053)) (node (lf 144131132739452940) (lf 125908377247941) (lf 123709622460577) (lf 3326235)) (node (lf 55528088969221) (lf 8781650092566125265038) (lf 136904835916005) (lf 3309933))) (node (node (node (lf 95117487743109) (lf 131955623329876) (lf 95117487743109) (lf 95117487743109)) (lf 16040452263) (lf 136903762026649) (lf 9445818464107209818288)) (node (lf 117110136283269) (lf 1531963) (lf 1826911) (lf 141304358887647)) (node (lf 8117414155484147122316) (lf 117661570228358) (lf 59930162520101) (lf 3260715)) (node (lf 56628003282983) (lf 132506252353681) (lf 68727060930605) (lf 123154966773776))))) (node (node (node (node (node (lf 155653) (lf 139647641436176) (lf 155653) (lf 155653)) (lf 127005338443943) (lf 1728595) (lf 13429788193594314162220)) (node (node (lf 112711552966797) (lf 125358687682646) (lf 112711552966797) (lf 112711552966797)) (lf 1450033) (lf 1117015867454570648) (lf 1007667)) (node (lf 47830433718291) (lf 12685107355) (lf 69825498701903) (lf 1153061709118554334)) (node (lf 10805764239) (lf 745551) (lf 486445941139456068) (lf 3309875))) (node (node (node (lf 11074084997) (lf 1277980) (lf 11074084997) (lf 11074084997)) (lf 468400752277372936) (lf 50583239802948) (lf 69826572574823)) (node (node (lf 7674638256168252850312) (lf 139653278580836) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318390276241) (lf 14698569883) (lf 2056315)) (node (lf 1761431) (lf 1135011022429913260) (lf 14967070935) (lf 1157564759124345056)) (node (lf 999903581619536014) (lf 14027432077) (lf 61029808136231) (lf 3162443))) (node (node (node (lf 10134560903) (lf 126455112319016) (lf 10134560903) (lf 10134560903)) (lf 3288703013) (lf 1761367) (lf 132507191861423)) (node (lf 15944596496403) (lf 1466515) (lf 68725718556749) (lf 8389607532)) (node (lf 1270064574820999186) (lf 4161142816) (lf 141302345490653) (lf 3293449)) (node (lf 15100813457) (lf 7449731087) (lf 62129454243941) (lf 3342685))) (node (node (node (lf 9740061023700435124228) (lf 1835104) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3288719399) (lf 972895731106496662) (lf 508966138500743216)) (node (lf 99516339626131) (lf 1564823) (lf 139103322218709) (lf 1153060608667254972)) (node (lf 121506572230805) (lf 125358017388676) (lf 9445746397716005126304) (lf 3227941)) (node (lf 10773348927599370608644) (lf 53331750395921) (lf 132506789388457) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 1245208) (lf 1204357) (lf 1204357)) (lf 11745419399) (lf 6107619411) (lf 132507057823917)) (node (node (lf 113809185431687) (lf 138552827412566) (lf 113809185431687) (lf 113809185431687)) (lf 7583703087) (lf 6241869907) (lf 67076786634802)) (node (lf 10268893331) (lf 16845889723) (lf 12913288357932669026382) (lf 1148555359906676926)) (node (lf 14966841505) (lf 1794255) (lf 130307766132933) (lf 3326271))) (node (node (node (lf 13221601413) (lf 125354795368476) (lf 13221601413) (lf 13221601413)) (lf 15637749925) (lf 121510599237843) (lf 69826572574767)) (node (node (lf 3422724115) (lf 136355548954736) (lf 3422724115) (lf 3422724115)) (lf 1080961229026328744) (lf 53332555817045) (lf 8523833435)) (node (lf 13745439023113) (lf 1564735) (lf 17114587351) (lf 3187075)) (node (lf 2214830097) (lf 15906611405) (lf 495453140528185382) (lf 3293515))) (node (node (node (lf 13355835527) (lf 1474612) (lf 13355835527) (lf 13355835527)) (lf 11879686309) (lf 51682885648454) (lf 140203773255855)) (node (lf 15944596496389) (lf 3557179428) (lf 105180088500219139439820828) (lf 141304224768237)) (node (lf 14698127515) (lf 4161142816) (lf 141302345490593) (lf 3277077)) (node (lf 123705863905425) (lf 16040730831) (lf 62129454243881) (lf 3342687))) (node (node (node (lf 92918464454789) (lf 2031736) (lf 92918464454789) (lf 92918464454789)) (lf 7449468967) (lf 136903762043093) (lf 141303419363537)) (node (lf 99516339658901) (lf 1482905) (lf 139103322218653) (lf 69826438225983)) (node (lf 103914654638229) (lf 56630687883271) (lf 6913040483) (lf 3211559)) (node (lf 125905424130181) (lf 12396716465226540220432) (lf 1117024664621465768) (lf 83572547584016)))) (node (node (node (node (lf 1409359877) (lf 125354526933016) (lf 1409359877) (lf 1409359877)) (lf 1035923583082487942) (lf 14698586323) (lf 139104127590605)) (node (node (lf 13892706439) (lf 131956428636256) (lf 13892706439) (lf 13892706439)) (lf 7583703085) (lf 4501428942933745877018) (lf 1859795)) (node (lf 10268893319) (lf 103916399665309) (lf 15101321435) (lf 141304358969585)) (node (lf 14966546575) (lf 6241787981) (lf 1062977070778040484) (lf 3227973))) (node (node (node (lf 7231862348606289805445) (lf 138548935098396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 385069) (lf 121510599237781) (lf 13503521126143398363182)) (node (node (lf 5570224147) (lf 139654620758136) (lf 5570224147) (lf 5570224147)) (lf 3959857203) (lf 51133398294557) (lf 16980598971)) (node (lf 17593863946248) (lf 1564859) (lf 53332690051153) (lf 3252619)) (node (lf 6509830169) (lf 1695823) (lf 127008828350631) (lf 3293521))) (node (node (node (lf 7305658333200028598407) (lf 125356405981236) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992677) (lf 122610110882003) (lf 1974385)) (node (lf 46730922074117) (lf 12685058213) (lf 105181121531399715324264476) (lf 139105067180221)) (node (lf 981886983818403986) (lf 55531042021381) (lf 141302345474257) (lf 3326231)) (node (lf 55528357437477) (lf 13893165199) (lf 66527500738601) (lf 3195245))) (node (node (node (lf 756688309946753156) (lf 123159530176596) (lf 756688309946753156) (lf 756688309946753156)) (lf 11879702671) (lf 136903762043033) (lf 9445818464107210014928)) (node (lf 99516339626117) (lf 2039961) (lf 139103053652125) (lf 69826371108926)) (node (lf 8117288054694580748428) (lf 118211393151111) (lf 1876069) (lf 3162411)) (node (lf 810742502202318980) (lf 132506252353741) (lf 62129722662989) (lf 1179664)))) (node (node (node (node (lf 4630683653) (lf 138548666662936) (lf 4630683653) (lf 4630683653)) (lf 26940786663433) (lf 14698569875) (lf 1135039063399366828)) (node (node (lf 6493974569610265067656) (lf 126459138850916) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 91882494582086001678942224) (lf 14832853147) (lf 2039929)) (node (lf 14429642899) (lf 139100905971885) (lf 140202833862863) (lf 141304224751841)) (node (lf 855771900466610318) (lf 7315628109) (lf 1892455) (lf 3211591))) (node (node (node (lf 4764803079) (lf 116559507521576) (lf 4764803079) (lf 4764803079)) (lf 1532077) (lf 990910679573217428) (lf 132507192058063)) (node (lf 14161191059) (lf 1482931) (lf 53332555767837) (lf 1144052860663316666)) (node (lf 14563942553) (lf 17114325167) (lf 53332622934048) (lf 3326211)) (node (lf 10805813393) (lf 6375989319) (lf 1044962122311188646) (lf 3195229))) (node (node (node (lf 13745036271621) (lf 138550545711156) (lf 13745036271621) (lf 13745036271621)) (lf 15906349229) (lf 118211661586583) (lf 508967238281003088)) (node (lf 83418980732527781374738436) (lf 846776247694688404) (lf 139103053766869) (lf 1153060609606910172)) (node (lf 88521223397525) (lf 117111747289221) (lf 141302345441441) (lf 3293473)) (node (lf 29140078338053) (lf 1712209) (lf 128108608659625) (lf 3342701))) (node (node (node (lf 95118293082253) (lf 136353669906516) (lf 95118293082253) (lf 95118293082253)) (lf 12819226767) (lf 136904298930329) (lf 9445818464106941382832)) (node (lf 6641530511650192507012) (lf 4228341811) (lf 53332690034775) (lf 141304358887615)) (node (lf 8117414157133615890572) (lf 126457663250566) (lf 55531981545509) (lf 3309867)) (node (lf 56627600613383) (lf 1080987069898670284) (lf 62129722466349) (lf 125353990062096))))) (node (node (node (node (node (lf 155655) (lf 85772107743256) (lf 155655) (lf 155655)) (lf 11342766215) (lf 5839167571) (lf 13429788191944442740780)) (node (node (lf 918828892453707908) (lf 126458199326806) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719401) (lf 1117015867454554264) (lf 811091)) (node (lf 47830433718279) (lf 16845873339) (lf 69825364451415) (lf 1153061709118554302)) (node (lf 12819112087) (lf 181425459019852) (lf 486445941139456036) (lf 3162431))) (node (node (node (lf 13221568645) (lf 116558702215196) (lf 13221568645) (lf 13221568645)) (lf 468400752277356552) (lf 50583239802900) (lf 62129856897103)) (node (node (lf 7674638256168252833928) (lf 131956831289446) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833321) (lf 16846119067) (lf 8523849851)) (node (lf 14429642887) (lf 1135011022429913244) (lf 17114587355) (lf 1157564758855909600)) (node (lf 999903581216882830) (lf 14832738501) (lf 495453140528414790) (lf 3195211))) (node (node (node (lf 11208302727) (lf 131952670539816) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 52232641470535) (lf 140203773452495)) (node (lf 29138736029715) (lf 12550824083) (lf 51132995575837) (lf 8389607516)) (node (lf 1270064576834265106) (lf 507952) (lf 141302345490649) (lf 3244301)) (node (lf 88521223381137) (lf 4058707078566841466894) (lf 66527500755045) (lf 3211615))) (node (node (node (lf 84122371432583) (lf 1867876) (lf 84122371432583) (lf 84122371432583)) (lf 4228259887) (lf 999917878962077846) (lf 141303419363565)) (node (lf 117108525670547) (lf 1368215) (lf 123709890928797) (lf 2089087)) (node (lf 103914386186381) (lf 1630279) (lf 9445746397715736690848) (lf 3309861)) (node (lf 99517413531813) (lf 62127843418129) (lf 136904835899561) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 116558433779736) (lf 1204359) (lf 1204359)) (lf 15503581351) (lf 5839151123) (lf 139104396091597)) (node (node (lf 11745239183) (lf 139652339056726) (lf 11745239183) (lf 11745239183)) (lf 3288703017) (lf 8255152219) (lf 2056419)) (node (lf 10268893319) (lf 12550824091) (lf 12913288357382577635406) (lf 141304359002361)) (node (lf 10403111055) (lf 14631420108) (lf 128108474179749) (lf 3350935))) (node (node (node (lf 11074183301) (lf 126454307012636) (lf 11074183301) (lf 11074183301)) (lf 15637815465) (lf 119311307530437) (lf 69826438291535)) (node (node (lf 5570207763) (lf 138554572243056) (lf 5570207763) (lf 5570207763)) (lf 1080961229026295952) (lf 68725987057755) (lf 8523833403)) (node (lf 18143619751945) (lf 8523341883) (lf 17114587343) (lf 3195139)) (node (lf 6509830173) (lf 14832738445) (lf 131407277777095) (lf 3342667))) (node (node (node (lf 11208417415) (lf 116560312827956) (lf 11208417415) (lf 11208417415)) (lf 12685025453) (lf 51682885648406) (lf 1080995317645164718)) (node (lf 29139004497941) (lf 3557179412) (lf 105181121531399715726983196) (lf 141304224768221)) (node (lf 102814874558611) (lf 393248) (lf 123709890961617) (lf 3211543)) (node (lf 1008894837687255184) (lf 14027448463) (lf 66527500754985) (lf 3228003))) (node (node (node (lf 756683911430455428) (lf 2064508) (lf 756683911430455428) (lf 756683911430455428)) (lf 7449600047) (lf 119311441764505) (lf 132507191877809)) (node (lf 117108525703317) (lf 2039989) (lf 139103053717709) (lf 69827176546398)) (node (lf 103914386137229) (lf 1468220762757849094) (lf 194620404039779) (lf 3227943)) (node (lf 99517413499013) (lf 132506252353743) (lf 1117024664621449384) (lf 85771570872336)))) (node (node (node (node (lf 2483101701) (lf 126454038577176) (lf 2483101701) (lf 2483101701)) (lf 1384489) (lf 14295916691) (lf 139104127590573)) (node (node (lf 13892968591) (lf 136354475212896) (lf 13892968591) (lf 13892968591)) (lf 3288670225) (lf 14967087323) (lf 1859763)) (node (lf 118207768879239) (lf 139100906021045) (lf 123710025162959) (lf 141304358969569)) (node (lf 14966841499) (lf 7315529805) (lf 1044961022799544484) (lf 3260741))) (node (node (node (lf 1105927) (lf 139648446742556) (lf 1105927) (lf 1105927)) (lf 483373) (lf 119311307415701) (lf 13503584177088541343790)) (node (node (lf 10134659219) (lf 139654889193596) (lf 10134659219) (lf 10134659219)) (lf 3557187603) (lf 68725718605853) (lf 17114816731)) (node (lf 17593863929864) (lf 17114325179) (lf 53332690051105) (lf 3260675)) (node (lf 6509830161) (lf 5436465223) (lf 131407143297191) (lf 3342673))) (node (node (node (lf 1122313) (lf 126455917625396) (lf 1122313) (lf 1122313)) (lf 11611185293) (lf 119311441748167) (lf 62129856946257)) (node (lf 46732801155093) (lf 12685058197) (lf 123709890978005) (lf 141304224653533)) (node (lf 1286173) (lf 1459212463857246212) (lf 141302345474209) (lf 3162395)) (node (lf 29139809902597) (lf 16040845519) (lf 66528037642281) (lf 3244397))) (node (node (node (lf 9887797121270329483268) (lf 125358553464916) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040468655) (lf 136904298930389) (lf 9445818464107210014896)) (node (lf 117108525670533) (lf 12148088985) (lf 8265136760400524181660) (lf 141304358985967)) (node (lf 8117414157133615939732) (lf 127007486173319) (lf 57731139264581) (lf 3195179)) (node (lf 1026915284316102788) (lf 123709085556881) (lf 62129722662957) (lf 116557896908816)))) (node (node (node (node (lf 4630814725) (lf 139648178307096) (lf 4630814725) (lf 4630814725)) (lf 26940786647049) (lf 981902380739747986) (lf 1080994217999302828)) (node (node (lf 7674566190327676371080) (lf 131956697071716) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318524493969) (lf 14967070931) (lf 17249018089)) (node (lf 14429642899) (lf 139100905971869) (lf 15101321423) (lf 141304224686305)) (node (lf 999887088542466190) (lf 14027432133) (lf 61029942616135) (lf 3227975))) (node (node (node (lf 2617434119) (lf 117659019165736) (lf 2617434119) (lf 2617434119)) (lf 1532079) (lf 972894631594852500) (lf 132507192058031)) (node (lf 14161240211) (lf 12550840499) (lf 68725987057741) (lf 2072701)) (node (lf 14563877001) (lf 2089151) (lf 53332622835744) (lf 3350935)) (node (lf 15100813469) (lf 7449731143) (lf 1071984270166769830) (lf 3244381))) (node (node (node (lf 22541666164741) (lf 139650057355316) (lf 22541666164741) (lf 22541666164741)) (lf 15906218125) (lf 122609976533143) (lf 508967238281003056)) (node (lf 83418980840616371454885892) (lf 1466535) (lf 121510733455517) (lf 1153060609606910140)) (node (lf 103914654638235) (lf 125907840311429) (lf 9445746397716005191888) (lf 3326241)) (node (lf 55528894341157) (lf 62128917192783) (lf 136905372803303) (lf 3211631))) (node (node (node (lf 112710479126669) (lf 138552693194836) (lf 112710479126669) (lf 112710479126669)) (lf 16040583343) (lf 1117015867454570708) (lf 9445818463007429755056)) (node (lf 7822122132367603810436) (lf 8254906427) (lf 69825498701915) (lf 140204578824415)) (node (lf 10805797015) (lf 126458200121478) (lf 59930430971973) (lf 3326251)) (node (lf 1324083581899038726) (lf 1080978823360118928) (lf 68726792429645) (lf 131951059927056))))) (node (node (node (node (node (lf 141838207991812) (lf 92369177608216) (lf 141838207991812) (lf 141838207991812)) (lf 15503532199) (lf 6107603027) (lf 139104396091621)) (node (node (lf 9731956871) (lf 131955757547606) (lf 9731956871) (lf 9731956871)) (lf 26941189333009) (lf 1794139) (lf 811059)) (node (lf 1252013892092182534) (lf 12819325107) (lf 69825364418639) (lf 1153061709118423230)) (node (lf 14966595735) (lf 1695949) (lf 468429893160960036) (lf 3211583))) (node (node (node (lf 10000375941) (lf 117658213859356) (lf 10000375941) (lf 10000375941)) (lf 11342766245) (lf 46734747664404) (lf 62129856897071)) (node (node (lf 1204243) (lf 138553901154406) (lf 1204243) (lf 1204243)) (lf 132503030833297) (lf 9224371956933029675162) (lf 8389615707)) (node (lf 1253401) (lf 1135011022429847708) (lf 140202699579599) (lf 1157563659344281824)) (node (lf 1318945) (lf 15906480325) (lf 495453140528414758) (lf 3244363))) (node (node (node (lf 13355786375) (lf 138549740404776) (lf 13355786375) (lf 13355786375)) (lf 3020201997) (lf 47834326425623) (lf 140203773452463)) (node (lf 46730922074131) (lf 1482805) (lf 68725718556701) (lf 68727664902236)) (node (lf 10537361555) (lf 507936) (lf 123710025179297) (lf 3178773)) (node (lf 123705863938201) (lf 14027448519) (lf 57731273498665) (lf 3244383))) (node (node (node (lf 92918464454791) (lf 1884262) (lf 92918464454791) (lf 92918464454791)) (lf 7449485359) (lf 999917328870719638) (lf 132507192107217)) (node (lf 117110136283283) (lf 104465551376534) (lf 139103322218701) (lf 69827243663423)) (node (lf 121506572230797) (lf 56630687948871) (lf 9445746396616225063072) (lf 3326245)) (node (lf 95119098552453) (lf 62128917192721) (lf 136905372803241) (lf 3187075)))) (node (node (node (node (lf 9798992004) (lf 117657945423896) (lf 9798992004) (lf 9798992004)) (lf 127005338427527) (lf 12470404365078758055954) (lf 139104396091565)) (node (node (lf 13892722831) (lf 125359358771296) (lf 13892722831) (lf 13892722831)) (lf 26941055115281) (lf 6376087635) (lf 2056403)) (node (lf 1253527) (lf 16845856923) (lf 123710025195735) (lf 141304359002353)) (node (lf 14966546583) (lf 1679437) (lf 130307497435301) (lf 3178821))) (node (node (node (lf 13221666949) (lf 131951865233436) (lf 13221666949) (lf 13221666949)) (lf 15637749897) (lf 117112149942421) (lf 69826438291503)) (node (node (lf 1812127763) (lf 139654083887216) (lf 1812127763) (lf 1812127763)) (lf 1080961228892078224) (lf 53332555816989) (lf 17114833147)) (node (lf 17593863946260) (lf 8523341871) (lf 9371954918371161194702) (lf 3219847)) (node (lf 2214797329) (lf 15906480269) (lf 131407277777063) (lf 3178833))) (node (node (node (lf 13355901063) (lf 117659824472116) (lf 13355901063) (lf 13355901063)) (lf 11879686285) (lf 47834259308566) (lf 1144046262788145326)) (node (lf 46731190542357) (lf 29140413874196) (lf 105181121531399715726917660) (lf 141304224768189)) (node (lf 120407060603027) (lf 1613893) (lf 141302345474265) (lf 3277079)) (node (lf 1351717) (lf 14966972615) (lf 66528037642341) (lf 3309923))) (node (node (node (lf 756688309476966532) (lf 2080894) (lf 756688309476966532) (lf 756688309476966532)) (lf 11879702695) (lf 136904298930391) (lf 132507057856721)) (node (lf 117108257235077) (lf 1384601) (lf 121510330736797) (lf 69827176546366)) (node (lf 121506572181645) (lf 1468229558850871302) (lf 15504023779) (lf 3309863)) (node (lf 125906229502117) (lf 123709085573265) (lf 1941613) (lf 92368640737296)))) (node (node (node (node (lf 4630585349) (lf 131951596797976) (lf 4630585349) (lf 4630585349)) (lf 26940786663461) (lf 14698602707) (lf 130307497500845)) (node (node (lf 927837190414786694) (lf 138553498501216) (lf 927837190414786694) (lf 927837190414786694)) (lf 7583703081) (lf 14832853203) (lf 1728691)) (node (lf 14429659287) (lf 139100906021021) (lf 140202833862871) (lf 141304358904033)) (node (lf 12819030159) (lf 6241755205) (lf 1062975421309026468) (lf 3293509))) (node (node (node (lf 1543577607) (lf 98967321215016) (lf 1543577607) (lf 1543577607)) (lf 163831125229612) (lf 121510330671253) (lf 13503584176538181550126)) (node (lf 10403094675) (lf 3959840787) (lf 53332555767885) (lf 17114816699)) (node (lf 10805780629) (lf 17114325179) (lf 53332689952801) (lf 3293443)) (node (lf 10625756950164750401552) (lf 6376005711) (lf 1071984270166999238) (lf 3162451))) (node (node (node (lf 13745036271623) (lf 131953475846196) (lf 13745036271623) (lf 13745036271623)) (lf 15906218149) (lf 122610110881991) (lf 62129856946225)) (node (lf 46732801187861) (lf 12148056213) (lf 139103322218715) (lf 141304224653501)) (node (lf 51129505521685) (lf 1459221259950268420) (lf 141302345441489) (lf 3244315)) (node (lf 55528894308389) (lf 16040714383) (lf 132506789404901) (lf 3260781))) (node (node (node (lf 86321394720901) (lf 126458065109076) (lf 86321394720901) (lf 86321394720901)) (lf 11745419407) (lf 123709622493337) (lf 8892402629997261095088)) (node (lf 117110136348821) (lf 136351522816152) (lf 9298154428528259072156) (lf 141304358985951)) (node (lf 8117414157133615939724) (lf 127008023044231) (lf 59930162520133) (lf 3244331)) (node (lf 1368103) (lf 132505178579089) (lf 68727060930637) (lf 117657408552976)))) (node (node (node (node (lf 9463472261) (lf 92369446043676) (lf 9463472261) (lf 9463472261)) (lf 468400752277372964) (lf 1744981) (lf 1135039063399170220)) (node (node (lf 7674638247921714299016) (lf 136354743648356) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849705) (lf 16846151899) (lf 17249018073)) (node (lf 1237127) (lf 139100905906333) (lf 17114603743) (lf 141303956250849)) (node (lf 999903581619568790) (lf 14832771277) (lf 61029808365639) (lf 3293511))) (node (node (node (lf 4764917767) (lf 123156577386536) (lf 4764917767) (lf 4764917767)) (lf 12483674284) (lf 990909030104334484) (lf 140203907735759)) (node (lf 7748434236364146507923) (lf 12148170899) (lf 53332555702301) (lf 68727732019293)) (node (lf 7969714099905612644488) (lf 17114325167) (lf 53332488618016) (lf 3178761)) (node (lf 10805780625) (lf 5302181903) (lf 1071983720075411622) (lf 3277149))) (node (node (node (lf 22541666230281) (lf 1736788) (lf 22541666230281) (lf 22541666230281)) (lf 8707709976289488437388) (lf 999917878962176198) (lf 508967238280806448)) (node (lf 86321931657363) (lf 1466519) (lf 139103053766813) (lf 1153060609606779068)) (node (lf 121506840682651) (lf 125908377182341) (lf 8302034753247350751392) (lf 3178789)) (node (lf 55528894275589) (lf 53331750412305) (lf 132506789404841) (lf 3244399))) (node (node (node (lf 95118293049477) (lf 139652204838996) (lf 95118293049477) (lf 95118293049477)) (lf 16040452239) (lf 1008925627905638552) (lf 1007715)) (node (lf 7822230220957683957892) (lf 549473243359494170) (lf 53332690001999) (lf 140204578824383)) (node (lf 10805797007) (lf 647245) (lf 57731139018789) (lf 3211569)) (node (lf 1324114368627269638) (lf 1080987069898670224) (lf 68726792429613) (lf 136349106503696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22de1b384ff0895 0x22e60328069001d 0x113245dc6a50de1 0x1a0421148bd880a) (w 0x1a0437848bf8d82 0x230e06a82cc9183 0x1a462c52708bd 0x25a463c05900ba)) (q (w 0x1a542dc48c984fe 0x233631186ee9197 0xd8a467c68f0e05 0x10e421d8607005e) (w 0x234620986b10db6 0x234e28e85130719 0x3a46ac6890899 0x10ec01788d781ca))) (q (q (w 0x1a3c21d48d98872 0x1b6a46ec6db11b7 0x101421248df8d5e 0x238e088846091c3) (w 0x23960a380e302e1 0x42c473c10d001d 0x23ae06682cc91d3 0xb040a948ed8d12)) (q (w 0x181c43a48ef8586 0x1692478c87910fa 0x11e442f48f38ad6 0x218a47ac80b10d6) (w 0x202c435847b88f6 0x23e6078843a91ef 0x1f5a47dc7e90f49 0x1abc36f47d78fc2)))) (q (q (q (w 0x23fe19f823e91fb 0x2406431847710bd 0x1982481c70d0d41 0x11c443049058b92) (w 0xcf40cd490790c6 0x242e28c84609213 0x112c486c6810dd9 0x244635786dc921f)) (q (w 0x41a489c71111f9 0x6e40cd474d8e9a 0x20840788824922b 0x24660dc819c922f) (w 0xcc248dc5ef0dc1 0x247634182b30dda 0x212a48fc70d10dd 0x181c371492181e2))) (q (q (w 0x1ce639c87509247 0xe143bd87c90f55 0x190411f4751846e 0x249e073800e924b) (w 0xefe1df83c3121d 0xf0e11b873d0ef9 0x161a3bec4110875 0xc7436f49298d0e)) (q (w 0x24b6359823e9257 0x4fa497c52b11c5 0x3b442649318372 0x10ea075c91701d6) (w 0x13bc1c6491789e2 0xbbc41b493389ba 0xbbc40f493585d6 0x41c39e8752926f))))) (q (q (q (q (w 0x13cc30686e28ea7 0x21ac23988609273 0x205c2e788129277 0xcd619a823e927b) (w 0x4fa49fc405084d 0x14642324941838e 0x251635586f09287 0xe324a3c6b1094d)) (q (w 0x1a24213494989be 0x1dee3bd82369297 0x25360e0851f0ac9 0xe324a7c4eb1255) (w 0x254e24a8951874a 0x53e20d814f094d 0x255630782a50cf9 0x21824abc8c10899))) (q (q (w 0xb94230495986e2 0x1304362495b8822 0x236649988d892bb 0x1a944afc52b10dd) (w 0x75c168496192ba 0x249e07c892692c7 0x258443649659096 0x208c24a838d09da)) (q (w 0x8fa4b3c41111b2 0x80c114822704be 0x1acc36789631072 0xea4432896110da) (w 0x127c1c68359074e 0x39c05c884b0d32 0x10e4060802f001e 0x236441189670876)))) (q (q (q (w 0x217c20886a112b6 0x16cc2d8805106f2 0x3bc070800e8173 0x8a60d3834c844f) (w 0x254c21d48d98506 0x254e2308227087a 0x20324adc6a50d89 0x37c007496185e6)) (q (w 0x1284297496781d2 0x68c0cd83cf0943 0x1a64366843a92d3 0x25b635c869892d7) (w 0x3a4b7c6890599 0x23ec3ee4971816a 0x25d63198973870a 0x1abc3814977865e))) (q (q (w 0x25ee3f2873092f3 0x187a4bec0070eee 0x25fe2c8859504ae 0x260618a831b047d) (w 0xe14003897b0f4d 0x1bb4197863292f7 0x261635288bb1307 0x1c396872f0e99)) (q (w 0x1d361af897e8e5f 0x1e9a4c3c119001d 0x19fc2c249898fca 0x2636280844a9317) (w 0xc1e18683070349 0x263e0a584df094d 0x264618b831f047d 0x161a4a4c4f31291)))))) (q (q (q (q (q (w 0x1cf439d499383ae 0x1cf615f80be8e77 0x265621186850b05 0x265e07980e3001d) (w 0x1bba4ccc2c10d31 0xd3c2c8499b8c66 0x75c10f499d8846 0x1b024d0c5d1133f)) (q (w 0x1ac434c49a38d4a 0x12ec06b8424934b 0x26a623f86a0934f 0x1b124d5c1b30a75) (w 0x18441c649ad8972 0x184633d8675078e 0x26be33d82510ce5 0x26c638484570d41))) (q (q (w 0xd1a4d9c46b0d41 0x26de19589b58366 0x26dc38449b99362 0x1444dc8379079e) (w 0xde24dcc5b10b6a 0x26f638489bb879e 0x8fa4dcc9b91015 0xa5c11149bf8d6e)) (q (w 0x270e14b88389383 0x17e436149c5869a 0x27260d989c4938f 0x272e33d82830699) (w 0x16d42d883c710d2 0x27240d9805106f2 0x26cc42f49c9840e 0x11824e4c5b11392)))) (q (q (q (w 0x272440549cd8a46 0x273e1f3853c9393 0x14fa4e8c0cf1041 0x17bc36049d387b6) (w 0x1a4ebc59313ab 0x228a4ecc7330e62 0x1a0c0e781d713ae 0x212425c82cd05a2)) (q (w 0x26e410385b30b62 0x26e64e4880b01aa 0xb3c4ebc6890849 0x1a944d689c893b7) (w 0x129405f49b99372 0x27760d981349393 0x67a4efc23b0d75 0x17c443449e18292))) (q (q (w 0xbb442549e390ca 0x4ca4dcc9b913cb 0xe741b049e780be 0x27ae20b896c93d3) (w 0x1f8a4f6c03103e5 0x40409749ef8786 0x27ce35289ac93e3 0x20e24fac3990d81)) (q (w 0x35442549f7840e 0x27ee101823e93f3 0x8fa4fec32b0ddd 0xd4c43249ff8292) (w 0x25f64be82369403 0x21ba501c3a706c1 0x3544ed4a058e26 0x73c1a78594940f))))) (q (q (q (q (w 0x282606a8a070852 0x354505c6830599 0x12e44258a0d8d8a 0x284625c8a0c941f) (w 0x283e40582ed141d 0x1b02509c777046d 0x285625c84250d02 0xe1250bc67f0b05)) (q (w 0xc4c11f4a198f4e 0x1a043624a1b8632 0x21a250fc423143b 0x1c344514a219386) (w 0x1acc4cc4a239142 0x19ec4d7826f047e 0x289e34882da944b 0x1494514c14b094d))) (q (q (w 0xc41b04a2b8d6a 0x28be12981f2945b 0x208a4d0c2971341 0x3541674a31819e) (w 0x28d6011806e9467 0x274251bc21513ed 0xc1c34c49d181aa 0x1ec12f43078d66)) (q (w 0x1cac39f80629473 0x1fca51dc0070e52 0x148c1c64a3d87ce 0x29060a48310947f) (w 0xd32521c6150b25 0x291e14b8a458366 0x28dc41c8a499016 0x292e06a8962946f)))) (q (q (q (w 0xe7c308824d0dc5 0x1acc1c6823f0c1a 0x83416e86990d62 0x1c643508455144a) (w 0x16cc2da85b110d2 0x1a0c378445586e2 0x115651b8454944b 0x1ca63958729000d)) (q (w 0x1156507845510d9 0x1ccc39888c70269 0x14ea395c3850f4e 0x40422847a78976) (w 0x293619e870a946f 0x1092527c2970699 0x283c4364a51943a 0x276c0eb8882941f))) (q (q (w 0x81c41e80d51412 0x35447085b30b62 0x75c2ca8a2293b7 0x1caa504c6bd039e) (w 0x28cc15a844b09fe 0x2124213834f1412 0x1c342d985b1040e 0x10144ed84ab096e)) (q (w 0x26341b280d50366 0xe32395c365080a 0x1cac43049db8296 0x202c22a8a0f13ca) (w 0x282635787048e57 0x11542d8872b1351 0xc8222ac531083e 0xcb44f7472b84b6))))))) (q (q (q (q (q (q (w 0x1bb4378826d0c66 0x283e06881349353 0x1ccc3988007118e 0x6cc42582370eee) (w 0x1acc11f82411072 0x41434c832d065e 0x1144201840d1182 0x16cc1b285010896)) (q (w 0x21bc40582dd05da 0x16d410682e11412 0x1cce1e383788e63 0x2182398c2070e61) (w 0x1154398885f08d6 0x217a398c5b10d42 0x136c1c6477788aa 0x1182511c4ed118f))) (q (q (w 0xb944308a538822 0x295e34f873094ab 0x25ac0ad80b702a5 0x100c0d181a5060e) (w 0xf4c1c58365131a 0xc1e2218379079e 0xc1c52a83cf0171 0x1ddc22a85b300a2)) (q (w 0xb7417082e50e62 0xc1e398891f14ae 0x16522d9c415001d 0xa5c434473186be) (w 0x5740d2496b869a 0x2e623580b894ab 0x3a52bc45506e2 0xc141934a598062)))) (q (q (q (w 0x51c0ba4a5b84b6 0x297e028837894bb 0x1b12530c07b0141 0x29961668a638d06) (w 0x21b23aac7e70ea9 0xa9c0504a67860e 0x29ae1af844094d3 0x14ba52bca570eed)) (q (w 0x1bde1e786f7093e 0xbc00780b70349 0x1b12536c0510876 0x29b421c4a6f8952) (w 0x1a7c17282e114de 0x14c437b86a30d1e 0x299c52b8a5f07a6 0x293439146f78eee))) (q (q (w 0x14044244a578a62 0x14044374a5f907a 0x295a538c95914db 0x1b1435186a5140a) (w 0x299c1e783070b6a 0x10541618698940b 0x1fa43ee898494e7 0x21bc53883850f4a)) (q (w 0x1c4c32983b30b36 0x12f425686f714ae 0xc1c2da8a67140a 0x51c05f46f7879e) (w 0xb0c502c0e5130b 0xcdc3854a57882a 0x1bdc4dc886c94cf 0x26cc1bc4307860e))))) (q (q (q (q (w 0x115405c83788def 0x2e60288777060e 0x26c051807d07f5 0x1a404e4307838a) (w 0x2e617980b888ab 0x5d23bbc9ed0b21 0x35c16649b98296 0x29d64f7863294e3)) (q (w 0x29de26081ad0a75 0xc36187830d0d31 0x1f12187c45d1375 0x143422ec38511f6) (w 0x115603b84548a1b 0x299a191c3030645 0x9dc04b48fb8d6e 0x299e080844e9377))) (q (q (w 0xd321a4c2990691 0xa641a64a79852a 0xc9411d832894f7 0xca64d889bc864b) (w 0x26c60d38a6f0ac5 0xca24dec5f10d85 0x16d42d8805105c2 0xf4c4ed432990de)) (q (w 0x29be46981a3033e 0x164a53ec681084d 0x29fe30f897f13da 0x157a540c34f0881) (w 0x1c544314a83878e 0x2e4194886f150b 0x2a1e0d4834c8653 0x1612544c4c70d89)))) (q (q (q (w 0x2a361678a8b8d0e 0x2a3e22786850b49 0x682548c4c711c1 0x2340514a93812a) (w 0x2a5e31186ec952b 0x16ea54cc4c70849 0x2a762ec8a9b8ade 0x8fa54fc07b02f5)) (q (w 0x145422f4aa18c8e 0x105c287845e9547 0x47420c8462954b 0x2aa608e800e954f) (w 0x1c1a555c05f0fe5 0x15ac2d34aad8a3e 0x1e463f48790955f 0x193a544c6a51511))) (q (q (w 0x9540bd4ab187a2 0x18b431787509567 0x2ade2b785b8956b 0x159255cc6a50dd9) (w 0x14542b24abb87da 0x13a42b34abd87da 0x2b062548440957f 0x294a561c08d0501)) (q (w 0x5240ba4ac588d2 0x2b262e68866958f 0x16ea565c6070db9 0x1a343824acd808e) (w 0x2b461d78084959f 0x165a39dc73b000d 0x174c44e4ad384a2 0x2340d14ad58baa)))))) (q (q (q (q (q (w 0x2b6619d833495af 0x1c2a56dc6230cb9 0xa543fe4add8c42 0xc1434c4adf852e) (w 0x2b8e2b585a895c3 0x10ea572c24b0555 0x35c54c4ae789c6 0x2bae2b785b695d3)) (q (w 0x1bba576c58b0db5 0x19044df4aef8d4a 0x1e4a578c7090e0e 0x26261ab83851312) (w 0x21a2579c5f10bee 0x23fc5784af58baa 0x2bde31c88fb11ff 0x1b6c57cc68d0b2d))) (q (q (w 0x8fc19b870695f7 0x24b436f4afd937e 0xa412a81f495ff 0x23261eb88c883eb) (w 0x296a4ddc0491375 0x71422a4a5b8da6 0x29be0de8a6e88ab 0x1a1dfc507077d)) (q (w 0x1cb400347378e6e 0x1e39a80068e5b 0x8da39ac773046d 0x1de411b47738eea) (w 0x1dd63c082b8846f 0xe1215cc7830571 0x1e941c247798f46 0x1e0e3d483848f03)))) (q (q (q (w 0xe123d1c7ab0709 0x1edc20743858f5a 0x1e963e6856c881f 0x1e122b6c7cf0ad9) (w 0x1f9c3b447858fce 0x1cd63f387348ed3 0x103a3bcc7e70ef1 0x1fa43a4440f8fce)) (q (w 0x1d863f487608e93 0x1f4a3d4c7e90f75 0x1fa439647ab8fd2 0x1dce3f487728e5b) (w 0x1d8a3c0c7e90f01 0x1f943b647638fca 0x1e4e3f287928edb 0x1dd23cec7e50f39))) (q (q (w 0x1f943d247758fca 0x1e563f087948f4b 0x8da003c7e1000d 0x1f843c142378fc2) (w 0x1d0e3e487428f07 0x1e5a3adc7c90eb5 0x1f243cf47978f92 0x1eb63e487b28f3f)) (q (w 0x1cda3d9c7c90f81 0x1f243d147378f92 0x1e2e3c6878a8f47 0x1d623b3c78d0ecd) (w 0x1e343b847598f1a 0x1d763c6875c8ee3 0xb3a3c6c38911a1 0x75c54647b78d0e))))) (q (q (q (q (w 0x1f060eb85888f77 0x1f260eb89290595 0x25f23e6c5d310c9 0x7543e7c2b50566) (w 0x16ea3e9c2d1059a 0x96c36f47e1840e 0x1a3c3f3c61d0fcb 0x10ec22087e9874e)) (q (w 0x1d42468c4e311ba 0x16142c382450732 0x2a3631c86749253 0x2292580c5cf10c9) (w 0x1b6a581c5c50b9e 0x10e41d387e78fce 0x18e42ef88ca960b 0x18e410385b8960f))) (q (q (w 0x2c2e0eb82ca9613 0x10fa586c4f10dc5 0x1a0c5854b0f869e 0x18843774b11937a) (w 0x2c4e34686a30b7e 0x25ea58ac1f502f5 0x14fa58bc409080e 0x252c1664b1987c2)) (q (w 0x1b7c128892c9637 0x7ec4be492d8dc6 0x1abc3834b1d83f2 0x2c86310865c963f) (w 0x2512591c1f7043d 0xf841c2494589fa 0x2bc0a14b2587ba 0x2c9435586ec964f)))) (q (q (q (w 0x187434886e09653 0x7d403d807d05b6 0x17cc32d4b2b82f6 0x2cbe3478462965b) (w 0x422598c0cb0269 0xcc2599c0070e9e 0x290259ac7730f0e 0x105c4c74b37857a)) (q (w 0x2fa4c7c6b10a46 0x2cee20c8b398236 0x2cf60718147057e 0x1812045c08b0719) (w 0xe1259fc7a30fb2 0x14fc29e84b70a06 0x174444f4b41964a 0x13f429d489f8baa))) (q (q (w 0x2c7a5a2c4ab1687 0x15ec3454b478a56 0x2d2e290838c9693 0xb9a5a6c52b0e15) (w 0x12dc58c4b4f84de 0x2d46003874a9633 0x2125a1c4af1685 0x7641aa4b538752)) (q (w 0xd8a5aac5830b0a 0x208a5abc3a70062 0x3dc21d4b5989e2 0xeac36f4b5b89e2) (w 0x28fe2948a3e96bb 0x16925afc0c30e6d 0x198a5b0c56b0c46 0x1ec04d4b638b02)))))))) (q (q (q (q (q (q (q (w 0x1a944de4b65810e 0x16142b581fe96cf 0x2dae060843a96d3 0x10fc1d4802b06c5) (w 0x1b125b6c0f702f6 0x4945544b6f8d52 0x99413386ee9553 0x99413386f296e3)) (q (w 0x88401e872896e7 0x34c06385810266 0xfac212842300be 0x1f643bc87ad080e) (w 0xe541db86030fa2 0x1ec25bac53f0a76 0xaec16d4b778f02 0x4cc01e822096f3))) (q (q (w 0x2ddc1f54b7b80b2 0x2dfe19e8b1e96fb 0x1f443014b818e1e 0x9141ca8b838ef2) (w 0x2dd61228b74970b 0x2ddc5a28b8110dd 0x21a427c829507d6 0x14fc29d83b706a2)) (q (w 0x6cc4368b75132a 0x1741104b75948e 0x2e0e1228b8296ef 0x180a5c3c01b0b11) (w 0x1cec3cc4b89848a 0x2b0a5c5c01b06aa 0x1c3c4bc4ac38672 0x2e3e00d8134971b)))) (q (q (q (w 0x219c35883710719 0x119c2b4856b0d32 0xe3c1c882bb0b06 0x2df45c284110246) (w 0x8344c04b8590be 0x13e45238b849723 0x15c25c2c4fd076e 0x25e415d86990c72)) (q (w 0x21bc20886af0e1e 0x22a22b8c86910be 0x9e44c04b919722 0x13e452385709727) (w 0x14ec5ba8295170a 0x2dd643681b30a7e 0x1b225c2c56b0d15 0xd444ca4b958bfe))) (q (q (w 0x1eb41f54b978bfa 0x1b025cdc77b1733 0x2e762fe8391142e 0x14fc5ce83b71735) (w 0x6cc5ca828516de 0x2d465a880dc972b 0x2dd452382951729 0x2e560e78b7896eb)) (q (w 0x16a25bacb751355 0x98c5574b9b807e 0x34c09a4b9d84ce 0x15ac2c24b9f80ba) (w 0x10a41a88b169743 0xf042d24ba3884a 0x2e3a5d3c3bb174b 0x2a439d4b8f80ba))))) (q (q (q (q (w 0x8740ec81350266 0x2e6e01e8b9a9753 0x1abc19e852b0e0d 0x2eb61c883549757) (w 0x19ea5d7c52b1169 0x15ac2c14bb18c72 0x2e1e0ec8b869767 0x1f6c3948ba916ed)) (q (w 0xe6c2c44b778fa2 0x30c2684ba9872e 0x27643df8bb5818e 0x160a5dbca190f06) (w 0x1b7a5aacb550842 0x2e0a5dcc2db0d22 0x1d2c06e4bbb8736 0x1d4411b84b7097e))) (q (q (w 0x4d40548347065a 0xb1c10e81d90266 0x122414682850366 0x1f744cd4bbd8a06) (w 0x19fc3a88781065a 0x2ef45d485851742 0x291c24485031776 0x266e146828516ea)) (q (w 0x2ef65c483c30fb5 0x2efe25584af01b9 0xee45aa867f0dd9 0x1d2c3cc8bbf0ea2) (w 0xcb45de82370786 0x4cc09a80a9068e 0xa14163821d03b2 0x6cc29e8393051a)))) (q (q (q (w 0x2eec196894496ab 0x19fc4d44bbb977a 0x2eee5dd85851742 0xcb433f8bbd0b09) (w 0x2eec1dc86f30dda 0x266c29e8b550726 0xa140d98b75148e 0x1ab4378499b851a)) (q (w 0x12242864b55865a 0x2f062108b8a9777 0x1c225e1c39b0b05 0x22d44538baf0c72) (w 0x1ef42684bc5915a 0x2f041aa80c30f26 0x1c3c41740c38842 0x21b416d831d106a))) (q (q (w 0x21b23dec0c10976 0x15c615d87bd0ae2 0x2f123dec56b1735 0x1e025e0c8b5067a) (w 0xfac3d88749177e 0x2e445c98b4c8e93 0xd1c19582bb05ce 0x10fa367cb790d9e)) (q (w 0x2e4c5044b4d8822 0xd1c19582e71722 0x1ef45e082bb1772 0x15c25c8c1011666) (w 0x2ccc3de86cf175e 0x2e4405480c10202 0x266c5ba84a9148e 0x2a406081d9039e)))))) (q (q (q (q (q (w 0x6cc10e8133026a 0x1b3e5d48bba8ae3 0x1eac1aa8b890b11 0xfac06387b10f22) (w 0x2ea4367853d0e92 0x1d26099805d025e 0x1f645bb87b31769 0xe0c06185891712)) (q (w 0x4bc02e821b0e92 0x30e5d48b7b0266 0x16245d684ab0f01 0x1ec43c887ab1712) (w 0x2da23a4cba907d6 0x1cb43ed876b1712 0x88409a80a90e76 0x1b3c3a4853c96d3))) (q (q (w 0x1d2638788688d9f 0xd1a5bbc86d10de 0x21bc58f8b918656 0xeec5718b771782) (w 0x2e4c1734baf89f2 0x1b7c1a3832b1412 0x2ddc5e0886f0d5e 0x14f41da8ae30576)) (q (w 0x2da410d86cf175e 0x4045d48b7b0952 0x6cc14a82850186 0x1da40ff40c3858e) (w 0x161c5c4856b0fa2 0x1745c782210b12 0x15c45bd8ba90186 0x6cc4cd8b75148e)))) (q (q (q (w 0x1c3c5a340c3850a 0x15c62f786da8437 0x140c29e83b90dd9 0x1da62ff86c28d9f) (w 0x1d444cdc32d068d 0x12f40d98b478d9e 0x1a943b48b71095a 0x2dde2bc868a96d3)) (q (w 0x285c3614baf8d7e 0x219c1068a1a942f 0xb9c4118b79176b 0xbec5d74bbb8576) (w 0xd5439a8347142e 0x103c3ca84b9097a 0x2a406e87470e96 0x6cc1428133026a))) (q (q (w 0xb1c121821d03b2 0x37625c84c1095a 0x1fd2207c0a916a1 0x7d40bd8b4d0376) (w 0xaec1738bb51776 0x844433474b9046 0x2eec52c874a8f2b 0x1d2e15d82e70f2a)) (q (w 0x1e543a580f3001d 0x208c1a3832b05ce 0xcc41a3474b8576 0x2ebe3b987870f2b) (w 0x2ebc3548b850e95 0x2ccc05380b30162 0x12a425c84c1042a 0x2ed608081b316f6))))) (q (q (q (q (w 0x7fc3b787390211 0x2e3c11085870ad6 0x2dec5da800300ba 0x48c3a54b8f8366) (w 0x1d2e25484b90982 0x2ebc3a586a91709 0x2d4405380ad0156 0x2e3c099812f00ba)) (q (w 0x12e42608215058e 0xa1414681b316f6 0x30c06e8b69052a 0xb9a053c86516ea) (w 0x6411040ab841a 0x30e02e8736815b 0x37606380b30849 0x1c9a3a5c2450d91))) (q (q (w 0x2da6383870b0c72 0x2dd60ec805d0449 0xb9a053c0a70699 0x3dc21f4b7b8422) (w 0x6cc0534b858822 0x2c5658a8b78814f 0xb9a5c7c32b0de1 0x1a5c2304baf8246)) (q (w 0xe441ca8994976b 0x2eee1538678932b 0x25e25dfc6ad0ddd 0x183c4884bc18c7e) (w 0x18845dd4bc58636 0x23c1f880a09777 0x27f631089fc978f 0x2f263f684f11001)))) (q (q (q (w 0x22fa5e5c70f11f9 0x18025e6c391072a 0x1d425e7c7a30fb2 0x1f340534bd1872a) (w 0xa343bd40a790c2 0xc745bc4bd3850a 0xcbc1a54bd581ee 0x18f410685b897af)) (q (w 0x2f6e3878bc497b3 0x1c2a053c0a710d5 0x2b643834bdd8d1a 0x2f16357870f178a) (w 0x8825efc41108cd 0x2d543a84be183ee 0x101e203842297c7 0x1bb25f2c6b10719))) (q (q (w 0x9e411f4be78c42 0x1a3435985bb0b6e 0x2fa637186df0c1e 0x10ec21e83a506c5) (w 0x2fb635986dc97d7 0x2c7c4bc827d15f9 0x2fc631e85bc97df 0x8fc4c0860f0db9)) (q (w 0x10ec4a8843c97e7 0x29e17680a692a3 0x2fd6381868d0b6d 0x1e8a5fbc33f15e1) (w 0x16f25fcc50309fa 0x2ee24acc63b12b2 0x14ac43f4bfb863a 0x1044235843a97fb))))))) (q (q (q (q (q (q (w 0x304254885f17ff 0x2576352895c9803 0x2442601c4b90a75 0x1c3458f4c058e1a) (w 0x30265238868980f 0x5c2605c3e30a7d 0x282606c2db03ea 0x13cc0bd4c0f8542)) (q (w 0x304e13e864c9823 0x301260acb1f12f2 0x10640074c1796ba 0x306e03e817a9833) (w 0x307630684ed11bd 0x307e150808d0141 0x3086320833f0e09 0xb6a611c0870135))) (q (q (w 0xb6a612c1f50d2e 0xf2c3274437886e 0x15f62be8422984f 0x8fa614cb9d0695) (w 0xd8a615c2a5053e 0x2e9c29e4c2d874e 0x30be020836c974f 0x18041ab87970fb1)) (q (w 0x17f41a888be9863 0x30ce02a8230917f 0x30d61dc83b50b49 0xac43454ba7974e) (w 0x28c00f80a0986f 0x30ee148834c9873 0x2c2261ec52108bd 0x34c2144b098bbe)))) (q (q (q (w 0xca42dc4c3f86a6 0xdea620c6e50b6e 0x13541c64c4387a2 0xc3a623c4e1188b) (w 0x1f44300430f809e 0x7c0424c498e6a 0x1e9a625c0a10146 0x9ec04b4c4d835a)) (q (w 0x144c627c19f033a 0x188c55c4c518716 0xeb40b7808498a7 0x274051824f004e) (w 0xeb638e86da82df 0x110262ac4f90895 0x181c36d4c5789c6 0x316e0a3800e98b3))) (q (q (w 0x2b3262ec04706f5 0x8c3984acd808a 0x21042e7884498bf 0x9e42da82128b9f) (w 0x194007484180a2 0x11841e7837a98c3 0x1ca43c7835698c7 0x319e03d80a498cb)) (q (w 0x164a04bc0970345 0x16e2634c60b03de 0x164a635c5b70172 0x15bc2c84c6d8ade) (w 0x47c0074c6f8bb2 0x118a639c11918e3 0x84454e4c758822 0x17642b78c6a98ef))))) (q (q (q (q (w 0x31ee31486ec98f3 0x1df21dfc3bf0789 0x138c37143c588d2 0x31fe0928c7498fb) (w 0x1612640c2990cc1 0x5ca641c56b0b86 0xd320c7c187031e 0x123c2124c858e96)) (q (w 0x15bc34c448f8912 0x10e4017843a990f 0x322e0d9812e9913 0x68a646c6410e11) (w 0x32463848c8f84fe 0x158a47cc47711f1 0x7c416d4c9387f2 0x325e04a81a2992b))) (q (q (w 0x24ba64cc6390e05 0x157a497c41108da 0x14545414c9b87b6 0x18fc28d87089507) (w 0x327e1e681a2993b 0x10fa650c25703e5 0x147464b4ca38b1e 0x329628f8708992f)) (q (w 0x329e31f852d0e11 0x1b82654c4f10dc1 0x7c09f4cab8c26 0x308200fc0e902f6) (w 0xcfc5564c218d5e 0x118a656c71b0d5e 0x1182657c461079e 0x11bc4854cb188d6)))) (q (q (q (w 0x10ec1d2843c9967 0x32de14a834a996b 0x1a8265cc5dd0d41 0x13c2304cbb8bb2) (w 0xe9c30e4cbd88be 0x33061b98464997f 0x11ac65e4cc38242 0x4842334cc58822)) (q (w 0x11bc38f86a0998f 0x332e30385929993 0x164a666c1bd0ac1 0x162c3504ccf85a6) (w 0xd8a668c8dd18ae 0x1c1a669c6070c1a 0xb32609c7031826 0xdcc2334cd58182))) (q (q (w 0x128c24d843a99af 0x336e2f78ca899b3 0xd1a66ec68f1979 0x147c2b14cdf8352) (w 0x338e0e0856699c3 0x2fb2672c4150875 0x9c433c4bed8c0e 0x145408a8cc099cf)) (q (w 0x33a612e861e9983 0x4ba675c56f0b29 0x143c4a34ced8352 0x144435a84a6928f) (w 0xf241e5870899df 0x33ce34786da99e3 0x33d61ce83a10872 0x33de27481bd0abd)))))) (q (q (q (q (q (w 0x32f267cc25b0c3d 0xa5c3304cfb882e 0x33fe0768bfe99fb 0x34061fb807d0149) (w 0x3082681c31d1245 0x73c2cc4c218e1e 0x341e32186749a0b 0xd1a684c1ad0699)) (q (w 0xdec22f4d0b835a 0x33c667886789a1b 0xb9a4e6c4171399 0x105c2304d0f8656) (w 0x165465085909a23 0x345619e82e69a27 0x248a68bc1b50699 0x1c3c36d4d198e3a))) (q (q (w 0xdea68dc6af0c0e 0x138c21c4d1d80a2 0x138c38888de9a3f 0x348e15882cc9a43) (w 0x2f025bdc32b16f5 0x1db40ff4bc18a36 0x349e12a81f29a4b 0x26fc50d8337166d)) (q (w 0xa9c1508b37847e 0x11841bb8c189a53 0x1f40b94c1988ca 0x9d43274d2b89d2) (w 0x18f414f86749a5b 0x113a697c6e31322 0x12241c24d31880a 0x11d43504d338736)))) (q (q (q (w 0x164412989ec9a6b 0x1b6c346859313db 0x34de38c86071246 0x16942d4826b03f9) (w 0x34ee2b787e09a73 0x34f606480d90e75 0x28250fc4b9143d 0x1cf269fc25104ba)) (q (w 0x251a6a0c41501ce 0x54a4a3c4d7082e 0x2b6450443098612 0x3516180823e9a87) (w 0x351e36f86db04b6 0x30f23e7c7cf0599 0x4344984c3d882e 0x3526184819c9263))) (q (q (w 0xb4415a801d0e5d 0x8c26a5c421059a 0x79e03581e70546 0x353608b847108c9) (w 0x34ea6a7c6170b2d 0x9243644d3b8bb6 0x9fc1eb864c9aa3 0x35466a882ca9aa7)) (q (w 0x35326aac3b506dd 0x13e42264d578a2e 0x83455b4d598e16 0x356e2f78584956f) (w 0x4d26aec90d0899 0x7c41b04d5f80be 0x358e0f78a429ac3 0x345a6b2c6391411))))) (q (q (q (q (w 0x1a3c2334d178532 0x1a3c2304d678e16 0x1a9428086ec9ad3 0x35b625c88e09ad7) (w 0x2fc26b7c6010d85 0xf441bc4bf18406 0x35ce3f085b91ae3 0x3102533c36514cd)) (q (w 0x97430e4d758c72 0x10c46374d77875e 0x35ee347843e9af3 0x159a540c0c11501) (w 0xe4c2684d7d8792 0x26ae28089aa9aff 0x26326c0c11f0345 0x360e36783b50d02))) (q (q (w 0x35d2520c2c11481 0x13cc5164d758bba 0x361e30786e29b0b 0x362630683f30cf9) (w 0x362e208846915cd 0x33a26c6c6a30e0d 0x10446584ce9875e 0x35963878d649963)) (q (w 0x2aba571c5c515c5 0x17143de4d8f8b8a 0x33d61cf8cf48f7b 0x2fc2695c1c91a55) (w 0x136c3c64bf18bbe 0x170e2e18b608f1b 0x22fa5b0c5c51741 0x1abc60b48bf8986)))) (q (q (q (w 0x34be2ef8d2e982f 0x1c6038800900e5 0x1ce1568239055d 0xab6200838707fd) (w 0x2e5a157c70d182d 0xe4c4ca43ff8986 0x26562f08d368803 0xe125cbc4c31799)) (q (w 0x264a5e6c4ab096e 0x32c5af49938ad6 0x2d7e2758d028197 0x1b8c5dc868f1945) (w 0x3dc18e84f10dbe 0x1a3c5ab843e982f 0xc744958bb90dc6 0x20e2495c4f101ee))) (q (q (w 0x2aac4054b579592 0x340e2e289929947 0x1b8c69bcd7702f5 0x36460ef82ce9aef) (w 0x364e0fd80590441 0x324a6cac71112f1 0x6f40bd4c938e2e 0xe9c3714d9783ea)) (q (w 0x366e1d28a2c9b33 0x36762068103089d 0xd8a6cfc4810ac1 0x309a6d0c0310b1a) (w 0x1abc34c427584ea 0x183c18d86e29b47 0x135c273838c9b4b 0x36a6175881a9b4f))))))))) (q (q (q (q (q (q (q (q (w 0x3fa6d5c1030899 0x25ea6d6c00d0012 0x112c081897b86ce 0x1f142854daf917a) (w 0x17cc2c14db18f02 0x6940dc81529b67 0x27d42114db58346 0x90c0f14db78986)) (q (w 0x36ee58088689b73 0x1a626dec6470b79 0x191c3854dbf8dea 0x262e4c589bc9b83) (w 0x21a2550caa10b7d 0x9243014dc387ce 0x180e34285870b06 0x25e26becd7d0ac1))) (q (q (w 0x13ac3704dc58e1a 0x372628b84669b8f 0x372e1f984e90ac5 0x9ae131826b0cc1) (w 0x347a63dc68118f5 0x91459f4dcd88d2 0x30ea6e7c65b0cc2 0xcfc5494c3b835e)) (q (w 0x9ec12c8d449527 0x67c48c817302ea 0x10c023846484f7 0xe642fa87509233) (w 0x1bb26a2c5870b0a 0xdba6e8c6ab0a0a 0x141c3a84dd38f42 0xacc4614dd58a0a)))) (q (q (q (w 0xfd41f7838c9187 0x37663888b7e9baf 0x14ea6edc693087d 0x1a826eec53d0726) (w 0xbbc40d4ddf8e32 0x378e3c187be9bc3 0x1dbc0fe4d7f9afe 0xa443a84de58e6e)) (q (w 0x176c2dc429196fa 0x1cfa6f3c56f040e 0x1cdc3b2473f8e52 0x1db40fe4de983c2) (w 0x4742304deb9426 0xe946cc4ded8832 0x37be0eb82ce9b33 0x20926f8c6910db5))) (q (q (w 0x96c0bd4df3819a 0x246409f4df584ba 0x45c5294919822a 0x1de43dc84ca94a7) (w 0xb3400c8de89bef 0x8f41904df98596 0x90c3e74dfb8472 0x4d41688105002a)) (q (w 0x13ec50c4dfd825e 0x99c3194dff89fe 0x131c06b8a649c03 0x381656c870a9c07) (w 0x381e1d583a10abd 0xde2704c0f9087d 0x175c2dc4e0b808e 0x16e402885b69c1b))))) (q (q (q (q (w 0x28643ce836e9c1f 0x331e1bb8cc69c23 0x1d42709c6a51199 0x1cec6e94e158bf2) (w 0xb9c1b28a369ba7 0xd8270bc5bf146f 0x1ddc2c94e19805e 0x1340248db48eef)) (q (w 0x2dc0074e1b801a 0x3876397844e816f 0xde270fc4e50ac5 0x10446e64e2188de) (w 0x138c2088c889b9b 0x389613687509c47 0x389e15982b51639 0xb9a714c1d50449))) (q (q (w 0x182715c32b0202 0x6cc1a5473f8e7e 0x38be3b18a129c5b 0x38c635384b10d81) (w 0x4fa719c33d1559 0x1cba62ec46318ba 0x189c3a84e358192 0x38e635286c29c6f)) (q (w 0xb4271dc4ad1569 0x17cc3a84e3d839e 0x12c1bd4e3f8bea 0x390e01681f29c83) (w 0x1bb2722c2b30595 0x101a723c5030c5a 0xa341124e498962 0x4645024e4b83a6)))) (q (q (q (w 0x4c2502c4150586 0x2b8a726c103018e 0x2c6a727c1fb06d6 0xcb45df4e5181aa) (w 0xed463d844a9ca7 0x30e061813498f7 0xd1272ac2970cc5 0x4a44704e57852e)) (q (w 0x12b45924e59917a 0x1cea72dc53b0a7a 0x1b0a72ec103020a 0x16041654e5f8d52) (w 0x398e1ca86049cc3 0x26a732c04f06f1 0xd3c49f4e678322 0x39ae39387049cd3))) (q (q (w 0x196a736c3930cc5 0xe4e2fb86c10726 0x2b12737c5f10cb5 0xcb43bd4e718246) (w 0xe4c5fc8e73865e 0x39de4dd81a29ceb 0x36da73cc7bd1a61 0xa541a24e7b880a)) (q (w 0x39fe1de83849cfb 0x169a535c0f514d5 0x188c54b8e818cfe 0x302e25e8c0a9d07) (w 0x3a16134826d0b4d 0x32da743c2c31309 0x1a244d34cb7836a 0xef433049a794e2)))))) (q (q (q (q (q (w 0x1cb43cd8d5506de 0x22f42258103020a 0x4140984e89880a 0x1041114e8b80b2) (w 0x3a3e1b7803b1d1b 0xe143cd8e5d089e 0xedc330479b8f02 0x123c3cd8e918782)) (q (w 0x3a560d783489d27 0x3a2274bc0870fdd 0x109421383971d26 0x147c6ec4e89880a) (w 0x22f41dd844e9d27 0x3a6e3888b1e9d33 0xd3274ec1290699 0x108a74fc223025a))) (q (q (w 0x19741ca8d3318ca 0x1cec74f85a3120a 0x22f42278e9106d6 0x31c06984051d3a) (w 0xdac2274905852e 0x198a750ce5d0e76 0x101a751cb970bee 0x1e641c283570912)) (q (w 0x88c01b8d309d4b 0x84a0fdc1fb06d6 0xcf40d1804904ee 0xd12753c1bd1a2a) (w 0x160a754c2b905f6 0x28641a884231a66 0x22f422783bb0922 0x3aa434584051d3a)))) (q (q (q (w 0x1014750873713b2 0x15ac0fd80c701a6 0x3aae38e894e83f7 0x2f0e1a88bc30845) (w 0x225a756cd151069 0x18d2757c899178a 0x85c5578ae3077a 0x1f6c3f18b8916c2)) (q (w 0x14145aa4635973a 0x2abc316877b070a 0x18d45c48b61042e 0xa3475087370fb6) (w 0x2fea31ace4f050a 0x3a62571c71d09d6 0xbec50c83470252 0x1aa45b7868b0962))) (q (q (w 0x101439b89d90ef6 0x1a2a5c4c0c701a6 0x1f0c75484cf091a 0x2e925fdcea10e6e) (w 0x3a841c28daf06ce 0x17fc5b04ba5880a 0x8660fc82190ea2 0x2abc10f81d31569)) (q (w 0x1a9434582b70432 0x113c1dd8db10ad6 0x2e940818e4d117a 0x393c2b584050962) (w 0x3a6628f8ea68433 0x112c753c3bd1571 0x14741c64eb18a0e 0x39e61b58e789d67))))) (q (q (q (q (w 0x123c1dd8b8316c1 0x393445e844f043a 0x10941cb86350206 0x3ad6202842706a6) (w 0x24a435f82b70d15 0x113c10e83bb16c2 0x2e940818e4d117a 0x15ac7278eb50962)) (q (w 0x109c1a98425072e 0x2fea10ec285080a 0xade2028ba50966 0x12ce3c187bf099d) (w 0x4bc748848f0352 0x1afe15b8103117a 0x397424787c3099d 0x109c1cb844f0896))) (q (q (w 0xd125d2c405084a 0x1cb43b581ff04d2 0x39340988223020a 0xe0c1b74bfb86a6) (w 0x16043614eb5899e 0x1dec0ff86a90442 0x41439687370ed6 0xa341a98e4d0262)) (q (w 0x3ad45d24eb7850a 0x39740d487a10f86 0xe5c0988135020a 0x3ad62028425084e) (w 0xe5c1638e4d056d 0xade2028425084e 0x2aac1fc81c30acd 0x21b438e82b71c9b)))) (q (q (q (w 0x12a4329821d0432 0x12041a98425072e 0x107c093869b0886 0x15ac202842710c6) (w 0x86435f42b79c9e 0x393c15b8869052e 0x10941cb82c70ad6 0x866202842706a6)) (q (w 0x21b475a871d1c99 0x218c20284250952 0x112c753886e856f 0xfe42af84f90a3e) (w 0x10143cd8bfb1556 0x12c41a983970952 0x147403e838c8d7f 0x157c052879b8a26))) (q (q (w 0x3adc3f9805507f2 0x6f435f8283052a 0x12a415b8a911046 0x110c2408353084a) (w 0x218c20f81270d36 0x3a2215bc405084e 0x86415b8869052e 0x866202842706a6)) (q (w 0x37fc29e8d550895 0x10941cb8a45043a 0x40c72e87a113b2 0xd4c0d9812f020a) (w 0x2f3210ec405084e 0x87414b8e89116e 0x10940d9812f1cba 0x864202842706a6))))))) (q (q (q (q (q (q (w 0x87628f8c928433 0x18d210cc2191071 0xa5c14682851712 0x15ac7278bc303f6) (w 0x34c16381fb880a 0x3a3215bc219018e 0x397439d844f00b2 0x7fc13483428c6b)) (q (w 0x9a6094812b0446 0x1afe22783bb06dd 0x22f422783bb1d1d 0x18d43d08e9d080a) (w 0x2a4606380d3080a 0x2fee4168ae3114d 0x324e19e87170e11 0x393645a86390a3e))) (q (q (w 0x20d4744c33d1ac9 0x2b8e5fd8e4d15c6 0x225c44c8e891121 0x73c5098b5515c6) (w 0x30445e812b0442 0x38045df4bfb819e 0x3a3673985071c9b 0x284a571cae31d5d)) (q (w 0x73c5714ea79d1a 0x1afc060812b0442 0x7fc5fd84f91d4e 0x1cdc3d087e30ed6) (w 0x101439d89d90e5a 0x194c06380d3019e 0x284a35fc285051a 0x1bba3efc7df1c9a)))) (q (q (q (w 0xe147008bc30cfe 0x2f0c3c04bfb8fc6 0x18cc17f87dd0d0e 0xf0c0a18bbf0d5a) (w 0x14140a1cbfb0eb2 0xd0411081cf15c6 0x4cc27c83bb0082 0x41402c88bd089e)) (q (w 0x33c06084050d7e 0xa141468653018e 0x15e436146bf9522 0x7fc5c482210cfe) (w 0x4ac082872d0ed6 0xa1414680c701a6 0x284c2588b6e8eb3 0x1a9c36247dd9432))) (q (q (w 0x50c6d84ae38962 0x164099834115c6 0x113c1dd8dd30287 0x1afc1ff8759117a) (w 0x31c06980cf080a 0x2a44142828d0ca6 0x22b41ff87588d7f 0x224c457851f1bb2)) (q (w 0x3a745e9829716aa 0x34c45e81050e6e 0x37644574bc3818e 0xa5c7468893115a) (w 0x1f8c3b5826917a6 0x3974725872d0e6e 0x9a627c812b020a 0x22b4110831d1729))))) (q (q (q (q (w 0xa5c02c8041105e 0x113c1dd8a911ba6 0x34c060840504d2 0x1afc0678bc3018e) (w 0x3a72134c219056e 0x27623acc3ff0eb2 0xa3414287dd0286 0x113c1dd8a91052e)) (q (w 0x101413483ff0eb2 0x33c5e180c701a6 0x50e10c82b70d7e 0x7ee06380d303f5) (w 0x14ec1da84ab1431 0x101429e844b1bba 0x2f34200853e84d3 0x276413484ff1bfe))) (q (q (w 0xade0d981051cba 0x4cc27f80591ba5 0x101415b88bd089e 0xb1c0a181fb0366) (w 0x20e410c80c701a6 0x7ee1a884228287 0x7fa10cc3bb1ba5 0xade110822504c6)) (q (w 0x1de2200c05f0449 0x133c5d287b90776 0x10942138397091e 0x39745e646bf880a) (w 0x14d427f812f0eb3 0x8823eec405084a 0x1642278a918082 0x1ee42674b95820a)))) (q (q (q (w 0x2f0e0818c64974b 0x37661cb8bfb820a 0x393637086a30dd9 0x2264457871d16bd) (w 0xaec7568d151146 0xa5c1a086f316bf 0x6cc0d481f70b46 0x745cf8221044a)) (q (w 0x133a746cc65002e 0x1e7c1b783830352 0x6cc3b5876f0f52 0x5c00e8b9f056e) (w 0x112c35e8e8d1bb2 0x4140818101080a 0x1aa46b74e8d872e 0x1de43a887d11adf))) (q (q (w 0xaec68a4ea78962 0x1bcc7538eaf916a 0x168c14b828d0682 0x88411281f703f2) (w 0x319400b801d173e 0x133a75ac39706ce 0xdbc3b983831cbe 0x1ea43d5879f0c02)) (q (w 0x1dac3b78297051a 0x8940d981a904c6 0x745cf8221056e 0x3a3475a8dd9002e) (w 0x112c2128427072e 0x4140818101080a 0x8cc0ff476f917a 0xadc6dc81e30446)))))) (q (q (q (q (q (w 0x2d545e98e9c8f53 0x376608181050e6e 0x8d411983310685 0x1b121a1cdb903c6) (w 0x3abc5c486a90986 0x16841468bd316be 0x88411281f703f2 0x9a44828dd90686)) (q (w 0x1dac3c387650f52 0x4ac396873713b2 0x1dbc06780d30252 0x40c0808143058e) (w 0x101422588bd020a 0x2d7c283877884d3 0x1af426787b9052e 0x3a9c5d243438a6a))) (q (q (w 0x2c9c17f476f8ef2 0x18043e887550e6a 0x3abc343867f0d86 0x1dbc1e085070b4a) (w 0xd0c14b828d0682 0x7dc29a84490202 0x89411081a904c6 0x2f0c5cf8017003a)) (q (w 0x109c2478e8b072e 0x9a420284250286 0x6a45af8eae85ff 0xa3430087731cbe) (w 0x1eac3c08507052e 0x40417f82b70ed6 0x98c0fb8b9f0a6a 0x5c00e82250442)))) (q (q (q (w 0x3a2c21283971786 0x109c0a18269091e 0x1744c442b7880a 0xadc22781310776) (w 0x1094213848f072e 0xade1348143080a 0x3a745e9828d1add 0x33c6ff84cf120a)) (q (w 0x1ca43dc87d913b2 0x1dac39b87650f52 0x41406980c70e5a 0x4ae0958489058e) (w 0x3a7417fc99b17a5 0xdfc25b83438a16 0x4a413484890256 0x31c39687370f8a))) (q (q (w 0x50c08282b701a6 0x1f1409483428257 0x14fc082872d0e6e 0x2fec1bf83810722) (w 0x50c202812b0846 0x4a406380d304d2 0x36e45ca412b856e 0xd0e3b386350e76)) (q (w 0x88435685a30ddd 0x1d946dc8bd30682 0x1a2c37483448c6b 0x18d41118ea90b42) (w 0x18d61dd87371ba6 0xd0414b87630fbd 0x3a3c12182851b72 0x4cc31a836b172a))))) (q (q (q (q (w 0xd0c3d0844f0776 0x1ab673983468c6b 0x3aa437485a10d15 0x374c17f834b1d3e) (w 0x18d402c812d0e6e 0xd0c3e5850b025b 0xb1c0a180d3018e 0x1014095844f0776)) (q (w 0x2f3415b82690912 0xd0c134844f0776 0xadc06980c70256 0x18d620282c70286) (w 0x1d5628583811d49 0x31c22783bb0259 0xeec3aa840501a6 0x31c1a187cb089e))) (q (q (w 0x4ac134840501a6 0x4ae1638143056e 0x6cc29f839106ad 0x31c1a187990256) (w 0xb1c0a182b701a6 0x4ae20286350846 0x4b61108db90445 0x20e20a1c39718c9)) (q (w 0x3254007412b8256 0xade00b8c6484d3 0x14d41a1c0170269 0x101421384250fba) (w 0x1d565e9834c8c6b 0x216c4288e9310b9 0x49c09582f68ecb 0x258c425412b8d36)))) (q (q (q (w 0xae639b82b88edf 0x14fa3c3c12705ed 0x77416847a98366 0x1bcc2468e7e8f57) (w 0x397439b8e730de2 0xe5c06a83530f56 0xb423eec1050206 0xbac42547df803a)) (q (w 0x191c19f8a0890b7 0x2c9e38b8d9e920b 0x21ba5afc12b1015 0x216c5af4b959d26) (w 0x2f0e288838c974b 0x1d425fdc739020d 0x284a0fcc36703f2 0x216c4054c959a4a))) (q (q (w 0x35be10885ba9a4b 0x892056c0130159 0x2f4a009c0130032 0x1940294bfb97f6) (w 0xfc3974db9810e 0xa1e1438a129bb3 0x38d273fc1d105a1 0x18ac3794e3581b2)) (q (w 0x3a3615a82cc9d17 0x14a747c03f1c69 0xef46e94e9d810e 0x175c31c8aea9d3f) (w 0x223c74988a29d4b 0xfc0ea872e9d53 0x5c5fd82249d5f 0x3abc16782b31bb2)))))))) (q (q (q (q (q (q (q (w 0x10142258427007e 0x1e8c2b64bfb917a 0x2e947468bfa9bb3 0xe6c3024bfb8256) (w 0x130c2588a189d5f 0xa1e14782869d6b 0xa3e43184eb1045 0xa1c131873f0441)) (q (w 0x2c7410f89d91426 0x2fec0958e8e850f 0x2fee45e84050896 0x109a75bc0a90e5d) (w 0x165a0a1c4250286 0x13ac41a46d98db2 0x3aee1cc86c89d73 0x38a663282b71c51))) (q (q (w 0x2e92747ce8f0895 0x18545f74bfb97f6 0x224a5f7c6af0db6 0x2fbc75ec7110e1e) (w 0x21b425484f91d52 0x3b061598bd29d7f 0x3afe2028ebf0849 0x32aa761cb811139)) (q (w 0x354c323838d1322 0x68c385814b07ae 0x20bc19e81b9033e 0x3b0c5f7870f102e) (w 0x1241094cab8d5e 0x1c3c08788169d8b 0x2fbe7618cab17de 0x7547148ec1059d)))) (q (q (q (w 0x1e8c4c480030002 0x123c75f8cab89fe 0x10142138425072e 0x3afe71e8afa9c53) (w 0x3afa761c6070e3a 0x32ac44c4ebf8c0e 0x22d445188af1d86 0x12a41cb834f1c52)) (q (w 0x10142128427091e 0x2e0627c8b809957 0x38a60d183d70e15 0x43c19e81b9071a) (w 0x20bc26f8ec389e6 0x1abc5f78b81102e 0xe325f7c0d709f2 0x2fbc4364ec7811e))) (q (q (w 0x2fbe0958bfb1956 0x21ba655c3ed17c9 0xec5484bef97de 0x13cc041817a9523) (w 0xf5c4c8823f071a 0x52c0a48d530c8e 0x6e40cf81a30e16 0x205c417810f067a)) (q (w 0x30427c86af1702 0xdc1104b8181ae 0x258c5c0886c8443 0x8825c0c12b17f6) (w 0x886548844f007a 0x2a465f78b8110dd 0x133c5388ec10689 0x1e8c3c18e730f7e))))) (q (q (q (q (w 0x109c73f83970f07 0x3644c44b81884a 0xd1c14a81b697df 0x3b060e88e73068a) (w 0xa3c62c8cab0ac5 0x218c0e0871d10ca 0x2fbc1c78cab9016 0x4ac6554bef81ae)) (q (w 0x12cc1c78bfb09f2 0x35c27c8bef0846 0x140428285071702 0x10140958a9117f6) (w 0x7ea5c0c86d10d2 0x32439d83851752 0x75c4b1822101b2 0x2a4428285071702))) (q (q (w 0x142a0fdcbfb080a 0x198c3e285330f06 0x39fc1cb8b3f0f02 0x3a442128427091e) (w 0xe643314783852e 0x39b25c0c3911523 0x20725f7c4b30736 0x2dfc44c4cab9d26)) (q (w 0x349a764cb951cdb 0x264448d4d278052 0x18846a986470cba 0x43c0dc870b0346) (w 0x226441486af067a 0x35c3298b951022 0x3ae63888eb89237 0x204444c8ec31051)))) (q (q (q (w 0x3b2448d86cd1d72 0x35c14b84f9090e 0x1f145c087809237 0xa5c748891b0a16) (w 0x3a442448bee9237 0x108c48d886c9703 0x35c14b84051702 0x2c9454883849237)) (q (w 0x198c1cc8b3e9523 0x8840e8834d0a6e 0xa5c7488a911a7a 0x2a4627d84050f06) (w 0x2a4421185350699 0xd12548c405052e 0x2fbe14b8cfd0dd6 0x1d7469e8ec10441))) (q (q (w 0x2fbc1c883850f46 0x2e0448d84230a0a 0x3a443c180d71522 0x2fec0958405052e) (w 0xad439d475d83f6 0x1eec16783531a66 0x1e0e0eb8425084e 0xad43ddc3bb1c39)) (q (w 0x109c167878306a6 0xa1a3c1c1d7080a 0x1a2c2fa82878566 0xe142b58b610922) (w 0x1cbc22783bb1ba6 0x34f406480d906a2 0x10140eb82210f06 0x12246ff84ce9237)))))) (q (q (q (q (q (w 0x1f0c48d84231752 0x3640648d3d13b2 0x75c110878301ae 0x4ac20281fb0eba) (w 0x3a4430041fb97f6 0xa143e8875d870a 0x39fc3e987290e76 0xb3415a82d103aa)) (q (w 0x1f4414287349237 0xdc01e86010446 0xedc1e0844f19fa 0x246c39ac9890776) (w 0x75434182b30d86 0x130c73f82d1059a 0x10142128427091e 0x1b1c1cc8c649237))) (q (q (w 0xb2411086830842 0x1b1e06480d9080a 0x8844ec87bb1d69 0x1eee06480d9080a) (w 0x101416486c70846 0xe643ae46c79236 0x2f4c5718d510d92 0x38323aec7db16de)) (q (w 0x1d72548c56f0c72 0x32406c8d3d0e6e 0x1d7648d84210d8e 0x2b8c36483990e69) (w 0x8840e8840516de 0x36420284210eba 0x4ac5fd81fb1236 0xeec083844e8e6b)))) (q (q (q (w 0x34f400383850e9e 0x41e06480d9080a 0x130c14282971d4d 0xd14739850a8e9f) (w 0x1e8c3c087c50e9e 0x142e26184890972 0x1d6c3c481b70f29 0x1f520dbc77b046e)) (q (w 0x397c34586010f4a 0xa5414281b70d52 0xdc01e82230b56 0xf04283844f19fa) (w 0x101428583bb076e 0x74408384c30972 0x108c24484c30f76 0x4ac48d86c70e6a))) (q (q (w 0x10140fd8ae917f6 0x1a2c2ff8286807b 0x113c6e9856b16c2 0x41c39783830922) (w 0x8843c180d90192 0x101401e81d707fe 0xf60fd8bfb0256 0xd32095cd9f1021)) (q (w 0x2b720dbc2950356 0xbac40841fb867a 0xa1e00d8988846f 0x202a1ffc68d0b21) (w 0xf45d2450b85d6 0x1b1e3238d94807b 0x7ca39ac5d70b21 0x15bc39a474f8c2a))))) (q (q (q (q (w 0xf610a803c8e6b 0x108a11bc23710a1 0x1b0a143c425050e 0x4aa3adc5850cfe) (w 0x4ae40e88170e2e 0x1b841d78df50c39 0x1abc18e817b1796 0x1e0e31e8ac28ebb)) (q (w 0x208a3cac20d0542 0x35421247a5929e 0x1f1642e881d0f77 0x178c0f4860b0b31) (w 0x2ba619f8c8c9237 0x35240d14ba59302 0x2052086c10d0126 0x2fee4098bef9cf2))) (q (q (w 0x2da442580d51a7a 0x31c7504c8d8d36 0x34ce202880910aa 0x2d7a706c7a91015) (w 0x2fec0834e1d85d2 0x1a345848d3301aa 0x1c9c00d84f9191a 0x15cc4c44b098d36)) (q (w 0x13fc1c883851612 0x1014211801b09f6 0x3874470833d16be 0x34e2584ce0d0a62) (w 0x16040f04bfb9736 0x37fc1658d510ec6 0x1b2436283990d06 0xbbc646c847106e)))) (q (q (q (w 0x108c470801b05d6 0x2c26584803d080a 0x4cc39d803b089d 0x10140d980c71cba) (w 0x354634182ca9a67 0x3872706c6c51035 0xe441c24e1d85d6 0x108c00d87a91a66)) (q (w 0x36323d4c8e1080a 0x2074706833d1612 0x13fc27d87a909f2 0x6c70e8c8d05de) (w 0xf420288e10846 0x323601e88389613 0x176c6754d8d85ea 0x204406a885099d7))) (q (q (w 0x1a0c73086c89cf3 0xb9a730ce0d1012 0x215419e8207160e 0x39bc479810110ae) (w 0xeec1db83c1089e 0xd4473080d51b62 0x2d7c47084231612 0x2c1e2028e1d0f8a)) (q (w 0x16942cc85db1029 0xb2c1dd83c1039e 0x19fc3648db10bde 0x383440488130d06) (w 0x1014211834f1612 0x39865838b5f1c3a 0xeec227810518c9 0x2c2473080c71b62))))))) (q (q (q (q (q (q (w 0x238420284230036 0x10142118ebb160e 0x12444fc8e0c960f 0x124670e88e1160e) (w 0x16044fccd510d89 0x2c261778c8c960f 0x1ea2248c86d0922 0x1e923d4c4ff09f6)) (q (w 0x124435788630e22 0x1ea42028425019e 0x1fb23d2c86f1016 0x181c2cc4e61835e) (w 0x184c1c64ea78bc6 0x1e966c687a49d6b 0x1b72648c33f1921 0x35442b4eb98c2a))) (q (q (w 0x35c4044ebb902e 0x158a760c9d1100a 0x1f430e4ec3837a 0x3b260bd86e100f6) (w 0x26426e0c33f1b81 0x3b2e357870b067e 0x20a2766c9a71045 0xe32767c1b90382)) (q (w 0x52c11f8ed18106 0x25240bd81750292 0x1abc6e086451322 0x1c3c17788449da7) (w 0x13e401e8ed596fe 0x1fb276bc7a91016 0xf9c76cc1b9037e 0x304276dc1a70a7e)))) (q (q (q (w 0x3c4c8838d00ee 0x23261eb827f1192 0xd41c6838f020d 0x3040a3814b1192) (w 0x68c385893707ae 0x13e4087833d033e 0x3b6c06b84fb0d5e 0x202c76b893501ae)) (q (w 0x41e01e87a911c2 0x1c44275899111f9 0x1c4458f833b0f53 0x23f64708ec11cf2) (w 0x3a4c01e82ef107d 0x124427c810711fa 0xbbc3e241078f4a 0x10143d281071092))) (q (q (w 0x34c6994107807a 0x1e960dc881e8923 0x2f2a3e2c011001d 0x212a47ec70f174a) (w 0xa7404d4ba59c3a 0x5cc0bd818d1322 0x15c0994c1180ee 0x41c25c886280af)) (q (w 0x205c3108c809a67 0x1abc38787eb0e16 0x206c5bf833d0376 0x320276bc0d51903) (w 0x14cc27c8ed70c6a 0x373a640cba5020e 0x205c3108ed317de 0xcf4357870f0e16))))) (q (q (q (q (w 0x35469e881b16fe 0x2f3429984f90182 0x41c24484b709fe 0x35125f7cc81174a) (w 0x15dc14582cf0566 0x373c32d86610b02 0x1c2c3878621102e 0x206c3578b7f067a)) (q (w 0x13e420284270c6a 0x2fbc760457789fe 0x122429984b70aee 0x15de5d282c7020e) (w 0x18d621387df0d7d 0xa2c6fe46bf880a 0x39b475e81a9069a 0x39e435f889709f2))) (q (q (w 0x2e9416385771022 0x378442345779a66 0x1ec4ff46bf824e 0x211e4c8817b02ea) (w 0x51c0a58e971191 0x9ec0d1870b14f6 0x1e94087833d1daa 0x14d425482ef0d5e)) (q (w 0x15dc08384bb0d7e 0x232601e84f91a66 0x21140438a7b0fdd 0x2dfc19e870f0346) (w 0xbbc3d2800f11d2 0x1afc46480df01d2 0x41c25d803d0a6a 0x24dc27c8d330aee)))) (q (q (q (w 0x15dc083803d0976 0x20fc17785768f4b 0x2922bbc7a5007a 0xe34041806b1bae) (w 0x21c046823f001e 0x1fac0a481470296 0xa640d1819f0506 0x13e4095833d1d22)) (q (w 0x782095c3b30a62 0x1ca42c082490ebe 0xb44341801d0d86 0x4140818e51059a) (w 0x4aa3afc03d01aa 0x4043af8805037a 0x107c6d883bb1a62 0x1224254869b0886))) (q (q (w 0x2d7c2bb8531174a 0x206a095c1070986 0x35431a47a59956 0x2e94202812b0f4a) (w 0xd32095c5770a62 0x91c3e780750512 0x1d143ab814502b2 0x230c168801d13b2)) (q (w 0x113c08281030352 0x1e942138db10776 0x15dc2988489080a 0x13142638ba501ae) (w 0x20e203ac1070256 0x2c2403a410785de 0xce4199823e80eb 0x1d603a886e8257)))))) (q (q (q (q (q (w 0x6c01f8e590e5d 0x2a4211844b0a76 0x2a620288bd11c2 0x124472e8343084d) (w 0x38744044145880a 0x14f41da8bcc82b3 0x5640d98145828a 0x101405488bd0896)) (q (w 0x5143dd40a980ea 0x22f4225880b0366 0x2a603a84050152 0x212a0a2c52d0719) (w 0x37d4370415985ea 0xa2604387f0848f 0x273a0a2c5250289 0xbbc05442f5836a))) (q (q (w 0x94c37140a9991a 0x12463488aac8687 0x1b7a13dc14704f5 0xa2c5c444c59302) (w 0x196c330856d0bf2 0xe141da83bd1cde 0x34c72e87371b5e 0x40c202844b007e)) (q (w 0xef4737456d917a 0x36bc3d083851aaa 0x22f401f83531cba 0x20122bbc4050896) (w 0x1a9c2494635932e 0xa2c751856c8e8b 0x1d1472c8c851426 0x34c4ec87570282)))) (q (q (q (w 0x33c5b7844b007e 0x101445e8103084a 0x1a2c2b588548283 0x246c351863910a6) (w 0x1c5c5788aad0e12 0x34c1a782b910ae 0x10942118b6f0282 0x40c202844b007e)) (q (w 0xa220a0c8bd0a3e 0x4409a800f035e 0x109c2bb8143056e 0x2c9c0a388570ada) (w 0x20840de81a3033e 0x12a426384c30962 0x1d9428f833d0282 0x387440488510206))) (q (q (w 0x22f4080844b007e 0x1a6c2028443083e 0x5065af80a900ea 0x22b2144c2c3001d) (w 0x5022b6c7110e2e 0x218a0a0c84b1b1a 0x16040a140a98152 0x1a0c15a801d0d86)) (q (w 0x101416682d1084e 0x1d160ee82ca8aef 0xfc3af8e350aed 0x15dc749886c8aef) (w 0x2a445e84050896 0x19d203ac0750282 0x2a62ef8639054a 0x21ba0a0c4bb1069))))) (q (q (q (q (w 0x2b1c11f407580ea 0xed41c245779322 0x14f45a28ddd1cba 0x1d5e280812901a6) (w 0x9ea3afc311047d 0x34c39d410b8216 0x18ac377427b818e 0x34ec5588de68f4b)) (q (w 0x215612482ca90a7 0x39cc37786570689 0x232635286c3138e 0x24de3778e010689) (w 0x109c4ffc0d51015 0xbbc5d2840514f7 0x2c261f68562958f 0x2b1c41c4b278e3a))) (q (q (w 0x278411f4ac7807a 0x2dc41a24b5f8256 0x1eac7398dd51713 0x1604124860097df) (w 0x108446486c305a2 0x39ec3d187d9174a 0x1d428285070d4a 0x18ac32e47d9958e)) (q (w 0x1f643dd8e0c9903 0x1d435286bd05de 0xd5a3ecc405174a 0x1a0c159801d17de) (w 0x10845d28a7105a2 0xe5c3bc878f0f46 0x12cc03a85050a0e 0x141c2828501072e)))) (q (q (q (w 0x1e3e3ec8ac700ea 0xce40958991048d 0x91e346869505ce 0x16e45588339191d) (w 0x1eec40547d98fc2 0x2e94177878f080a 0xffa01ec03d1072 0xffe62c85e30c0e)) (q (w 0x40c0a1c7df0285 0xfc21084050fba 0x2e9403a803f1a96 0xf445e84050896) (w 0x282c3764075958e 0xf474788bc8f1f 0x1d420284250f76 0x40445e403d974a))) (q (q (w 0x22f43ab844a80eb 0xe5c2594757880a 0x1eee6a981a08967 0x16e23eec1e91485) (w 0x147459347df8c7a 0x1ac4306838d158f 0x1b6c1d08562974b 0x1abc388851f0fce)) (q (w 0x3236292838c97df 0x31625b2c06716c9 0x185411f4c8f8e3a 0x34ce1d283609957) (w 0x164a6a2c7111411 0x338a6a5c5951406 0x338e3f386db0742 0x1fca6c6c5010a75)))))))))) (q (q (q (q (w 0x12e43644daf835e 0x164c0178a029b63 0xcbc45d4a038b2a 0x2d961518b649b9f) (w 0xe326f0c5f71c29 0x19726fec4d909d2 0xb6a700c6630772 0x192c3854e0d8632)) (q (w 0x387638a86a09c2b 0x2bf271ac36112fd 0x32b630a851f195a 0x2bf272cc4eb1999) (w 0x19146ca4bf797ee 0x2e261978b889cdb 0x39be36484210599 0x3202505ca0b0d85))) (q (q (w 0x18842de4c818516 0x3a3e32283789cf3 0x3a5e0d18d530e15 0x16a2751c01d1635) (w 0x744c44ebd8072 0x15ee2bd8426803b 0x27824c4c3f306c1 0xf4470549e1866e)) (q (w 0x3b5619c82e69da7 0x159a76bc20710a6 0xd9462a4edb87e6 0x333628f8ccc98ab) (w 0x25ea76ec14b02e5 0xd9473c497b86d6 0x3b7e1f386609cf3 0x7821a4c1b50691)))) (q (q (q (w 0x12cc2124e2f9c5e 0x1cdc73944b3884e 0x10941a987589dc3 0x16fa3acc405084e) (w 0x18544884ee386f2 0x32444f08991047e 0x32462408e5893c3 0x8fa72cc4810acd)) (q (w 0xb9c34a82c10fbe 0xfcc1c64ee58256 0x2c6a774c3ed1dcf 0x5416841438286) (w 0x3bb638d88629dd7 0x2fa65f8899117d1 0x1b7a5f8c2931bd5 0x19146e24eef9322))) (q (q (w 0x264436f89490a5a 0x13cc1c64ef1920a 0x3bd65f38c6a9de7 0x3bde1e783c70ac5) (w 0x2c7a77cc04b06f1 0x3bee357870507aa 0x357a4f3c1b113cd 0x39fc3e94d5f8362)) (q (w 0x3bf628283848fa7 0x25a2513c1f5144d 0x1d3c2ca4eff84fe 0x174c447474f8b22) (w 0x2b542e74f01907e 0x3c0e57a88388b9f 0x782c6470b71 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(9,468400752277233669),(14,3689754181594427990053),(15,544758906216522944908151144581),(30,66527433515093),(43,144128933447737351),(56,92369178460297),(57,131953274978448),(58,83019436843093),(69,981896878684758151),(75,549707644132965457773498335366),(83,8412530502476195242009),(84,77380661380311127124451497),(85,1040435979474034838),(86,468396903785209861),(91,85222151471236),(92,1121523314164293729),(97,122405252013124181435760646),(101,1823973793681547270),(110,414377896640176147),(117,689132662241525788),(131,1253416),(133,67103500276666613709832339),(134,549711271537550547573542109319),(149,1564844),(150,722988418703555085364703068164),(160,9371648620262064889941),(161,30226281806182567836270598),(162,17114587340),(167,9224371956933029240979),(172,11342651444),(183,66800826099900788803485832),(199,8228238735114278961292),(219,2751701009),(243,8560068465856640852101),(250,125355601207437),(252,2089311044680134223620899460161575),(253,140204511576175),(268,3763563672035219521540),(269,1148557009375387838),(270,9408924968811890999441),(272,3837314625581896466439),(275,117108257235078),(276,1318960),(283,123151745187864),(291,626466274535980627246435188884),(308,69217939963958634065576070),(309,508963937866604583),(314,1144046262788169905),(317,1842018978516606982),(323,30226540096645993136242764),(324,12013584516),(327,139103052759068),(328,277325772619590373231051546670),(342,131956429430928),(343,1148557009912176828),(347,3689691126247949672454),(348,2140056527769685770244),(378,62128917299217),(383,1819524071734714400),(387,4868332964280174423327107244474504),(388,981889732597473426),(390,124258908332187),(391,14966907031),(401,1135011022027194523),(402,138551150149788),(404,1121523314164293758),(410,140200551760044),(417,9445872506202152607909),(420,62128917037073),(450,224306412503116),(457,4612235519711716900941),(470,9335178533710866424028),(479,38387453479846891496267846),(481,224854020571180),(482,1013430876867567764),(511,77380587593330983257538729),(512,3837138962656105013265),(515,50583642480708),(519,25389360799404313821626372),(539,66801010733996155004666020),(554,7674552683927042113669),(558,192970331111500),(573,136903761535072),(583,52232909922324),(584,1153061707440439475),(592,9371954918370892693659),(601,307038147283241843596432998420),(610,9445872513898734067886),(645,1482776),(646,4649007398023202455628),(694,1157565307067269232),(696,1153060609606778989),(699,76472675441738631404036244),(701,3726688205987186515988),(702,4021863141561068068946),(729,117112149426308),(737,572019281996062790),(743,1080989266169765993),(769,901257829432703996034072281156),(776,633898146676441616215547707565),(794,6678405983748827086872),(854,222109871996960),(863,138548733771816),(867,9408979015306290380975),(871,572024229395554336),(876,76473007717346079250292900),(891,77380439978837199902269574),(916,213856219611140),(917,1067457028019355804),(918,216055242866692),(919,108099036648620036),(920,8560320698775009263749),(921,117661771554950),(922,1085497268072390852),(923,222652312633348),(924,3318039),(925,224851335888900),(926,7748447747163028619411),(927,885524789128048197636),(929,3318025),(930,55528894382125),(932,141304359002224),(933,68725651152941),(934,623994323909329235074650570885),(935,626467786025566774630070681732),(936,3320765255823988736044),(937,1841985443277717510),(938,222105241460768),(939,38386973864500975383027733),(940,250093207596888787963529584660),(941,563009334029361188),(942,631425893006340754539971584148),(943,75564874335436931207626906),(944,3219749),(945,3252517),(946,810717210481524788),(947,3350821),(948,68727664844845),(950,3252519),(951,98962824830996),(952,3350823),(953,216057927548972),(954,1787960941393371154),(955,71335183677961894102401192),(956,213861052039244),(957,222105241501740),(958,990910679707459732),(960,216060075294796),(961,8892371071810695118993),(962,3187007),(963,136351522816025),(965,3350847),(966,9445872508950864920789),(967,572017632124248084),(968,3219781),(969,3252549),(970,132506654728337),(971,3318085),(973,1013432522242138253),(974,3252551),(975,3318087),(977,222657145061452),(978,572024230469156911),(979,436900846605959197),(980,1148557008301310109),(981,55528894341140),(982,3318097),(985,3318109),(987,54429382639636),(989,72544367756494956485935258),(990,544992186538844167),(992,3984965149812410720297),(994,9798991877),(996,468429891147571241),(998,125352446599209),(999,1955562061586669551620),(1001,238716071769702406),(1003,3285357),(1004,42207857218949957399025027246110015638),(1006,9335097462319832473769),(1007,8892375605650314879142),(1008,1044962122311188649),(1010,9445872513899875238061),(1011,77380587633869427754893516),(1012,633901773527709959895014596805),(1056,131404995559591),(1059,76472675441732034132869265),(1065,9372026980363983503529),(1066,59926940893229),(1069,1253428),(1103,1117018059497611305),(1115,463924093772251215),(1116,84122438606985),(1117,69827377741886),(1118,51682885672982),(1119,68726255427661),(1120,69825297276990),(1121,46733204037657),(1122,9408812373322977894598),(1123,1139532216055480524),(1124,222109872660593),(1125,1071984270166614182),(1126,572024230469492798),(1127,1153061708313116883),(1128,633901773527669425848832401556),(1129,15101321420),(1130,51682885394454),(1131,959353042293014660),(1132,1450145),(1133,1130524467246309524),(1134,77380587570808037050065044),(1135,1153061709319864540),(1136,50583374045204),(1137,999917878962176153),(1138,6936791011218812985484),(1139,84122774159492),(1140,10268893316),(1141,29140413816857),(1142,45633289560089),(1143,119858781192347),(1144,8744711522236567945300),(1145,495453140528439366),(1146,119305065365528),(1147,119305065463832),(1148,8302025742199402438809),(1149,140203706269883),(1150,9408979020803647176885),(1151,9445881516150320742572),(1152,119307280056404),(1153,1148557009912398040),(1154,1153061709319823535),(1155,119307280056406),(1156,1148505876245692558),(1157,1013428677844287638),(1158,69826371108947),(1159,572017632124526662),(1160,1153061709319864508),(1161,1148557008301686972),(1162,7010469897823791005838),(1163,9335025395928627650708),(1164,67103352950413652806238343),(1165,1085493417432424617),(1166,96113661366432238636785710),(1167,141304224751742),(1168,117108257234996),(1169,9445872508951536042172),(1170,1148550412171165868),(1171,117110136283270),(1172,2109620692289712716710386317246500),(1173,9445872501803636400285),(1174,9445872497403912134830),(1175,140202162692249),(1176,7969700589106596216967),(1177,121510330744989),(1178,10268082216),(1179,110621398517234025747824702),(1180,9445872508949925167261),(1181,119307280253014),(1182,8855464059666629992472),(1183,47834460618772),(1184,68010047053911997807755400),(1185,1013428677844189334),(1186,69825498669118),(1187,1139534415481462938),(1188,139103053660317),(1189,46733808001044),(1190,9445881507353825247385),(1191,9445872513899069612189),(1192,8043753310768959438996),(1193,534855084593347409656545460358),(1194,77380587593332631719485609),(1195,572008835561537558),(1196,8892375605649039736918),(1197,8523849820),(1198,69827377766429),(1199,14967038078),(1200,136903425425432),(1201,55528894308372),(1202,117107988676660),(1203,86321931657350),(1204,628941247698974383220416757902),(1205,16106463264),(1206,1017933926403367090),(1207,5570469908),(1208,83023128215684),(1209,201766424133708),(1210,33854018585810625662386222),(1211,314470623997072400450039939135),(1212,1153061709319880926),(1213,31133160660864922755940356),(1214,2140029502323630850052),(1215,76171182117838041390874820),(1216,139100905971886),(1217,906210496653181138927253831743),(1218,7748434238013413949587),(1219,10134536324),(1220,8892344070006422151300),(1221,4612194984565888819236),(1222,572010484829143110),(1223,139102919516317),(1224,139100905914525),(1225,3837386693623106936873),(1226,76473745654667421699965096),(1227,99516339626118),(1228,137454121795771),(1229,8523309088),(1230,71335183677961888196108370),(1231,3837377660034230853670),(1232,508962286787174438),(1233,69827377856604),(1234,1139534965237235890),(1235,53332018634781),(1236,38387896282777701094899756),(1237,572010485164728345),(1238,68727664812117),(1239,9445818464106941382829),(1240,77379554490082911354568737),(1241,1153058409375523029),(1242,6510067737),(1243,12818587673),(1244,8117553784115428565140),(1245,113260906021007),(1246,68727664943205),(1247,140204578291884),(1248,508963935249285128),(1249,11275214897),(1250,11275214880),(1251,68727664943149),(1252,75868175800576053846638739),(1253,9445818464106941382688),(1254,120411020517526),(1255,508960090515308561),(1256,810733700538114069),(1257,114905475416096),(1258,130300517498972),(1259,50583239548948),(1260,218254266122244),(1261,113263389155483),(1262,53327991832584),(1263,1144052860663316653),(1264,633902378470199081026469470358),(1265,131956697178221),(1266,2039860),(1267,436871705521209361),(1268,116562259910788),(1269,1017933926738911410),(1270,584377824689863841435209760933),(1271,201764276387884),(1272,83015275585556),(1273,69827377766485),(1274,563017029805252677),(1275,15503515688),(1276,68725651185700),(1277,1040433780048076967),(1278,131404458352762),(1279,83568588398613),(1280,125350030385157),(1281,8560320698774942154901),(1282,14295474323),(1283,414377898519330841),(1284,1153061709319880894),(1285,68726724927508),(1286,563000536660877337),(1287,238708374114467845),(1288,563003285439946777),(1289,217707194990636),(1290,563009333559468052),(1291,563009334029361220),(1292,217709342736460),(1293,103915996954781),(1294,8389361747),(1295,68725986992196),(1296,16107503665),(1297,139103053717710),(1298,69825297104947),(1299,75868507742891839291818125),(1300,9224371956933029675165),(1301,1148538865957093533),(1302,116561924366501),(1303,851279296895164548),(1304,85767611424789),(1305,382835108740366361),(1306,756695457309204614),(1307,7342659923133277651031),(1308,71333560125763489279221905),(1309,1475820599486753849348),(1310,79172421296209),(1311,14967038156),(1312,1126004373065261213),(1313,9335097462319832473764),(1314,6509953049),(1315,62128916865049),(1316,83570467807273),(1317,454910295165706265),(1318,140204511707358),(1319,7583637536),(1320,68725651447828),(1321,999917878962200729),(1322,67102393602628779622187150),(1323,117108525678739),(1324,108312969494662),(1325,138004615635100),(1326,8117414157133615890579),(1327,9371909852130196578344),(1328,62870636653085369849487502),(1329,8389361715),(1330,68725651185684),(1331,109411541114962),(1332,72845455256526777146785932),(1333,8449599696438547423365),(1334,139644487065687),(1335,8301953676907440742550),(1336,46732801359901),(1337,137454121820307),(1338,33854018585804027250196524),(1339,68725987065885),(1340,2751725585),(1341,684593878107979829),(1342,67625669918740),(1343,5111761501465225093726588064071848),(1344,990910679572062229),(1345,68010194893611054185111712),(1346,141304358969440),(1347,3221463065),(1348,69827377668125),(1349,486445941139071012),(1350,77380661380311127192035504),(1351,4058752127208035762198),(1352,1148550411634647206),(1353,9408839390520346411162),(1354,7674638264415596716168),(1355,572024230469492830),(1356,562996688168656916),(1357,1044962122512515238),(1358,1121523316177813670),(1359,66497856833787026402869393),(1360,77077544414117043620905126),(1361,8302007728900404797638),(1362,1013430327178879174),(1363,118761685827731),(1364,14429642884),(1365,79167588868105),(1366,1153061709118447806),(1367,495453140528439334),(1368,1144046262788087982),(1369,66497856833789775383339156),(1370,38387490413869084560539692),(1371,1071984270167023791),(1372,69827377872990),(1373,77380144799411771631329440),(1374,77380144799408473029337248),(1375,77379554463061318959366301),(1376,972894630654935133),(1377,1071953480082833553),(1378,1013431976379195542),(1379,9335137992517053178016),(1380,126451958226985),(1381,9445872513900143747260),(1382,1044962122310688903),(1383,1153061708313157822),(1384,1067447680156934276),(1385,8449626707038779580580),(1386,1080989263015518249),(1387,8191210148874247389329),(1388,17114325164),(1389,4685981960860727042096),(1390,1148555358832672879),(1391,131951059410985),(1392,1017928977191755954),(1393,8389353557),(1394,1080961229026295973),(1395,9335065929974743187604),(1396,1153061708514443439),(1397,1071984270167023814),(1398,77380587633865579531305157),(1399,69827377872958),(1400,9445881516150320775340),(1401,37783101318059662709923844),(1402,131949516365865),(1403,9445881516150925017260),(1404,1130533264211607716),(1405,77380587570812985120686244),(1406,1153061707238981804),(1407,9445872497403912110252),(1408,125352446664809),(1409,1080990362527146085),(1410,42540427933789595742189732397735125202),(1411,4612176966318283071541),(1412,77380144799411771899764896),(1413,55528894382121),(1414,9445872506201682968733),(1415,990909030103941189),(1416,563012082606710825),(1417,9261305965378909757502),(1418,564567155771003225575670390932),(1419,3136320334185749331972),(1420,508960089911697440),(1421,46733808017428),(1422,31131979875570177766735876),(1423,1153061709319749822),(1424,1076422440597127216),(1425,752158315597078564),(1426,1837530776884428881),(1427,76473450434700800018735264),(1428,123315119582654135588864081),(1429,344405636788797412577180640848649682845841),(1430,4169459613798752714829),(1431,1130522268155822230),(1432,144131132672245765),(1433,387322213545590788),(1434,567488191557648428),(1435,1148517422460141725),(1436,7933045805483725848723),(1437,968371786755506323),(1438,118209647976595),(1439,37480722248671019093557292),(1440,123315119582646988293447712),(1441,572010485097168925),(1442,572010485097603104),(1443,314473645795058552064851673120),(1444,4501460462632102674469),(1445,1148540514956067020),(1446,990910129817288852),(1447,855781797614968982),(1448,25389360799403214108672004),(1449,887303695062114436),(1450,8523595835),(1451,126455112474729),(1452,139103053717532),(1453,9335025395928627847325),(1454,9445872513899875115196),(1455,8191138089630942077078),(1456,544994935452770340),(1457,34155991781788153232621605),(1458,6383334645811997974663),(1459,69827377897573),(1460,631425591586668718407550746814),(1461,990910679573217301),(1462,564567156693471044646867304605),(1463,8389361723),(1464,69827176046639),(1465,69825296998447),(1466,3837377657284981891077),(1467,4501496501875354517541),(1468,103366241058964),(1469,1040429380524892223),(1470,4132476041012858945552),(1471,140754603188446),(1472,307043285734533586578026397724),(1473,37480832969667857997201457),(1474,8117535783463230546077),(1475,3984965149810598518789),(1476,8523825199),(1477,3099395315889445421062),(1478,1148557009375576286),(1479,105011884277854),(1480,1564704),(1481,1139542110049312935),(1482,16980385918),(1483,68725181653069),(1484,14942367147398458343440),(1485,468430992672219143),(1486,468430992873758767),(1487,382828510462550021),(1488,486445941273698340),(1489,30528771529027799841030148),(1490,76473819441648114920554656),(1491,3837386691975785865248),(1492,468429892825489444),(1493,140754603188439),(1494,1459212464192790532),(1495,118210252128422),(1496,77380661380308928101482672),(1497,486445941273698372),(1498,999917878961922198),(1499,2515249074903823188992562502352900),(1500,77380587498732848476881044),(1501,77380144848943668064821359),(1502,307042983687456031321362907180),(1503,69826370846779),(1504,9445881522748665897167),(1505,1148541615004565708),(1506,1148557009375445173),(1507,8892262985418631422092),(1508,8154420226473410658320),(1509,1148557009375428796),(1510,1837521980522930254),(1511,33853944789827131569438764),(1512,32946549363266367393218604),(1513,222105241526313),(1514,1139527815861141661),(1515,69822209974304),(1516,1085495069049110703),(1517,1148557009375109293),(1518,1148548762098712766),(1519,999917329072046230),(1520,752158315127275528),(1521,38386863166017186210103340),(1522,139105066926284),(1523,131400163344478),(1524,5192923329041046992433677784653981),(1525,8412688192243149996164),(1526,9445872508951535780027),(1527,77078356133923176916418720),(1528,34154294447127497686704134),(1529,77380587633869974691815598),(1530,77380661366798129219485894),(1531,1153061708514443436),(1532,1824027674583752780),(1533,88859885128367218314510359),(1534,1004420928631717972),(1535,1121517267924459668),(1536,1121514510957051925),(1537,563003286044188704),(1538,1148557009912430780),(1539,1148557009912316094),(1540,131947905228825),(1541,563003284902903825),(1542,4624854909797813294788254985568404),(1543,72845455265533976401526924),(1544,42041297915282863952277048821665562757),(1545,77380661420845722727334094),(1546,77380661434356521609445582),(1547,9445872502353392214173),(1548,8523395679932774531204),(1549,66498484090639526938181777),(1550,9445881522748665798861),(1551,8892267488468502978700),(1552,140204713058479),(1553,6493974569610130817159),(1554,68916557090809215412502669),(1555,1144046262788169902),(1556,3837386693622704234528),(1557,132503634845865),(1558,130307430326404),(1559,1468220762757849127),(1560,33853944789819434383802372),(1561,8560081976655523119113),(1562,468430992672694351),(1563,98414478770258),(1564,7674638256168252850309),(1565,3020103697),(1566,1148538315999994054),(1567,454914145603756037),(1568,9408961004756541432034),(1569,131407076188294),(1570,1013431426489106636),(1571,123709890928846),(1572,33853944789819433645621292),(1573,515044718053547161499015979150),(1574,53332622876701),(1575,67102983767830900373586054),(1576,68010157747887788702957702),(1577,572025879736934494),(1578,122608901873746),(1579,9335065929974743072916),(1580,9445872513900143747292),(1581,86322065752196),(1582,4665489063924366846413394807013524),(1583,8560320698775009042565),(1584,689131017068421252),(1585,69521204589670402033369222),(1586,3689691126247949647876),(1587,62870636653085369849487496),(1588,8892375604550803300525),(1589,9187550532977523703905),(1590,1062977070912282788),(1591,1121526065091354820),(1592,10134634628),(1593,1237124),(1594,972895731307823254),(1595,1121523316177813639),(1596,1121527164602982497),(1597,4685981953163004616783),(1598,9445872506202488479932),(1599,972895731307823239),(1600,572019282331631663),(1601,508966138433806372),(1602,68725651120160),(1603,1126026915805282482),(1604,990910679573217413),(1605,53327991848980),(1606,140202699505868),(1607,9335178533710396661980),(1608,5192923331156408881806552664875160),(1609,1148550412104376542),(1610,3763397025106856566790),(1611,8301967182757513920662),(1612,9445881521099398504670),(1613,8302034753247350358097),(1614,9445881516150522241214),(1615,8191295734861366821014),(1616,1067452079008948356),(1617,83572547723273),(1618,1153061708313141438),(1619,1153061708514320574),(1620,9335178530960543547549),(1621,1139541013222080686),(1622,77380661434361469881589985),(1623,972895731106570390),(1624,1121518367436087446),(1625,1121520016703504534),(1626,972894631594926228),(1627,53330475032593),(1628,1153058409979633880),(1629,1153058409308528856),(1630,999917878962176135),(1631,1080994217999245484),(1632,8302007728900203028615),(1633,999917878962151559),(1634,1121518367436087431),(1635,1040453574143393927),(1636,1121528813937500375),(1637,9335137996365948010660),(1638,9445881507354093748381),(1639,8707908163813707849909),(1640,5192923331458787924176897320853652),(1641,1139543212782297220),(1642,9999654962),(1643,8191322758109539254407),(1644,986407079945396372),(1645,9335178518314481852525),(1646,1130525566757953671),(1647,4160987161),(1648,9445881507354093682848),(1649,5192923331761425220963724154306713),(1650,990910679572709523),(1651,77380144857966262831538351),(1652,138554573168781),(1653,1040457421158686884),(1654,15944596504596),(1655,9408852908469007302810),(1656,633902378027517763353822347440),(1657,1153060608667254995),(1658,9445872495206566863053),(1659,8302034751047790600349),(1660,1135039063399170237),(1661,999919528296767623),(1662,508967238012370985),(1663,9187469458837173674137),(1664,72845344589573134576918664),(1665,4464575992129231691817),(1666,1062977070777794597),(1667,77380144848956864486310063),(1668,6509953053),(1669,6510067741),(1670,69521425955105635693084806),(1671,97867676172351),(1672,999919528296767638),(1673,70126147164355531113824388),(1674,140199679279254),(1675,7584096273),(1676,9335137994716412084412),(1677,1148557009375502556),(1678,126457663250599),(1679,9335065929974743187652),(1680,1148557009039925461),(1681,12012920852),(1682,426008),(1683,98967322140813),(1684,9408924944619749482641),(1685,8301958157414907936913),(1686,1144046262788145329),(1687,633901773564598946092073427101),(1688,47834460635158),(1689,121510263562372),(1690,1153058409375604949),(1691,594282856124500891624589729940),(1692,88859885128367218314510342),(1693,127008962560169),(1694,1842018980395655174),(1695,8744693534779314937998),(1696,959366236768223379),(1697,1153061709319880876),(1698,1148557009174143166),(1699,9445872513898734149806),(1700,549711270947254737214635131022),(1701,8560320698774942154884),(1702,1013431976379072665),(1703,8449626711987856973988),(1704,8254824484),(1705,131957436235919),(1706,1468229559052197894),(1707,1148541614467629209),(1708,77078245444430635421286422),(1709,1067410293070250020),(1710,572017632124526614),(1711,436871705521192977),(1712,8449563661043385147557),(1713,9335097462319832539309),(1714,1148557009375518910),(1715,77077802650529023699435670),(1716,1130525566757953686),(1717,572025879535558743),(1718,563003285574426644),(1719,1044962122311188615),(1720,131406002446470),(1721,70126220951341720818466950),(1722,1148554810352263394),(1723,5192923328738667914020240177209492),(1724,75264340174670879870623957),(1725,1130524467044843668),(1726,9445746396616225054880),(1727,307037240588872628475169177628),(1728,999903581619470471),(1729,4685909891720273322016),(1730,9335047913376136339613),(1731,9445872508950931800237),(1732,77380587593332632860598448),(1733,1139534415213011092),(1734,572010485164728352),(1735,544996034964398118),(1736,454892702778163205),(1737,3837386660635610390535),(1738,1148557009174143198),(1739,564568668108900889777277214868),(1740,1153060606586691772),(1741,121510263562405),(1742,47833453633555),(1743,5192910944804581875748044407046296),(1744,128106796458149),(1745,1148557008368713906),(1746,9445872508950931742893),(1747,139103322218702),(1748,138550612819992),(1749,423386199231766547),(1750,954862087519248519),(1751,9663946777),(1752,68726725288021),(1753,4169432590551519699012),(1754,549711270910478341008260219022),(1755,563017029335531597),(1756,7305658334849832984711),(1757,131956697145449),(1758,9408884439712303276198),(1759,9482775003198496850098),(1760,1148555359436914863),(1761,131947905556497),(1762,1148557009912447198),(1763,9335178530961348853917),(1764,9408852905719624155286),(1765,77380144799411770892746909),(1766,1139534415213011140),(1767,69827377741871),(1768,69826371084375),(1769,3763487110841554223108),(1770,38386900045993434027507756),(1771,123709689569425),(1772,3763586205431351590988),(1773,1022438075987951764),(1774,53332622811168),(1775,1139547611097530584),(1776,37783101318059662709833774),(1777,191870819483724),(1778,1697280620208058318852),(1779,130857387729065),(1780,30224768984008543076139012),(1781,2140029502325107515398),(1782,122060287959187),(1783,454892702778335252),(1784,1153060608667254963),(1785,7822122094977765023765),(1786,8744747577974843482260),(1787,29017651170518961356374044),(1788,30225101070441715888963590),(1789,103915929854108),(1790,123709890871453),(1791,1783478785128718412),(1792,508966138500735024),(1793,68725181423645),(1794,1148555359906676908),(1795,8744770122914773704864),(1796,8117526774614708363397),(1797,117661570228361),(1798,6678523090535292575892),(1799,1071984270166999175),(1800,3763541157889266212870),(1801,572025879736934462),(1802,9408965499558397722799),(1803,589329282504707858800415850583),(1804,116561924366485),(1805,67103426624814251550908551),(1806,1148554809748234456),(1807,77379554490085665703985309),(1808,9187491977934352736390),(1809,9335065929974877429893),(1810,33551012259561783922475052),(1811,31131795439656287464644612),(1812,77078245372382394145046678),(1813,97867675459607),(1814,53330475089945),(1815,30225285519868054475153412),(1816,68726725238869),(1817,140754603163873),(1818,623994323909329235074583462020),(1819,279808000370424894123485380652),(1820,8523849836),(1821,2576175538225075449395465706487852),(1822,11073396756),(1823,34156176249234388490338350),(1824,126457663250575),(1825,810742502202318997),(1826,3959857188),(1827,572024229798355023),(1828,68725584339012),(1829,468429889603969032),(1830,76473265944723366846775390),(1831,4464575992130506661895),(1832,46733808017433),(1833,8523726907),(1834,508966138500743209),(1835,7583809577),(1836,5192910944804508061749052024553624),(1837,15053106176229332729888),(1838,1842020078028251140),(1839,8389492795),(1840,702640708921819161),(1841,13429788191944442781740),(1842,117661570228375),(1843,57732701861173651116753032),(1844,108307734503444),(1845,631425591586668723356292612286),(1846,9408979015306290381007),(1847,4612172453921019043890),(1848,123709958054101),(1849,222109872152620),(1850,21104030036377521739939954747970674732),(1851,67102983902946036691419280),(1852,1044962118283944007),(1853,563017029469773901),(1854,4161085457),(1855,29140078370836),(1856,554003234286264358),(1857,4685981958661636603942),(1858,468430992672546863),(1859,945842243478126739),(1860,140204713058535),(1861,572019281391763503),(1862,3556933651),(1863,9408915964910768808070),(1864,508963938873499696),(1865,17114833121),(1866,62126567923729),(1867,631424986754742959875395158166),(1868,77077507516114300250071190),(1869,1148557008301703358),(1870,7305658333200229924999),(1871,4095636590559383044100),(1872,123616465476733266517180420),(1873,382835107867820037),(1874,1148550411634647238),(1875,9335137994714465509540),(1876,1139536058506838112),(1877,9335178533710127866013),(1878,6567788573550718205980),(1879,13429788191944442880044),(1880,572025877991931983),(1881,123710025187532),(1882,1139541013222342862),(1883,108099036849946628),(1884,9445872513899338105005),(1885,8855247886883912065045),(1886,3837386691973973352455),(1887,633901773564567414845756317716),(1888,810733705034899477),(1889,9445746397716005126301),(1890,1035923583082487951),(1891,119860458823823),(1892,42041906563379013144303608042341171345),(1893,9408979019154379481245),(1894,85768417222709),(1895,88520954478620),(1896,981897980075548813),(1897,131406002446473),(1898,97868280283286),(1899,76775645023141753129345174),(1900,88520953921552),(1901,77380144799410672119685280),(1902,8117553768722064375948),(1903,4169459613798484017169),(1904,4685756745689214271492),(1905,71939609680763667063554182),(1906,8892375605646690926742),(1907,1085491219885859022),(1908,132506252427473),(1909,29138400387077),(1910,141304224751712),(1911,9445872513898734010525),(1912,77380661434362020442726557),(1913,1139532216391024797),(1914,616564265785070670788671840350),(1915,9445746396615621009568),(1916,117661570228367),(1917,1153061709319626942),(1918,15053115173532311601228),(1919,5152323842374044700657576276394134),(1920,8412724196295184293984),(1921,131952670613609),(1922,9408884439714182324390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751729,get4 s2751729 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751729 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2292783c5d31025 0x2672784c8430baa 0x248c56584a90d1a 0x3bfc2dd499d8c0e) (w 0xb0416e88cb047e 0x3c2e33f8a969dff 0x3c3644e85c91135 0x3c12054c60f0151)) (q (w 0x8fa782c23f13f6 0x2f643718f0f8c1e 0x3c4636f868d0d66 0x2a52789c0d505a1) (w 0x39947724a958542 0x6f41068ac70b7a 0x3c4c4054f159322 0x21940eb884b05e6))) (q (q (w 0x19d278bc86b1096 0x290411f467584de 0x3c66179880a9483 0x11fa78dc6411a85) (w 0x3c7e3508f1d85e6 0x3c6e4c8831f1e35 0x1cba5d0c5c71741 0x9e433a4f218442)) (q (w 0x3c8e15882ca8ceb 0x2dfa525ca4b1015 0x92c33e4f25828a 0x3ca60d488289e4f) (w 0x3c5c4ca84a911c1 0x3c5e42582f313fe 0x3c9e3bb8f270b25 0x3cae3bb824b0b25)))) (q (q (q (w 0x3cb635884df0dc1 0x3c5e41c8f1710d5 0x1a343598bd9047d 0xc7c31e8f149e5f) (w 0x36645164f159322 0x2b2c34685910b26 0x3cc62f086070e32 0x4fa799c12b0345)) (q (w 0x175c6364f35821e 0x2ae09580aa98db 0x3bd634686a31de9 0x350a79bc96310c9) (w 0x35478c4f398c8e 0x3cf641c8f371e77 0x29404e82730555 0x4ac34a8efe84e7))) (q (q (w 0x17c0d781349dff 0x32ae3598caa80bf 0x3c7c6a185c11641 0x1b6c411831f0bde) (w 0x238425484bb0dbe 0x110c20f886f0d5e 0x2c864348531052e 0x23842548cad0db5)) (q (w 0x2c84431886f0d5e 0x2902470cf3d1e2e 0x290637086150256 0x1b6a470c91f11c1) (w 0x2782590c61309e6 0x6e4590814500ea 0x35c06a880b1046 0x3ae457e40758d5e))))) (q (q (q (q (w 0x301c13e88231322 0x1abc03a84f91b8a 0x158203ac0d710de 0x1d479e49e19786) (w 0x1d641c891f11c2 0x40c08284050285 0x1dda470c1b3025e 0x238248fc6db0d1a)) (q (w 0x22f2470cf190ae6 0x6a425948bd820a 0x3a340a144b3869a 0x22f62b98405117a) (w 0x22f428385050965 0x1af42028869052e 0x3cf403a8f1911c2 0x263203ac8391e2e))) (q (q (w 0x247416544b3807e 0x1d679d8074917b 0x4ca470c395167d 0x14043ab4afd80b2) (w 0x1d603a884a9787 0x1f9a656c2b30ea1 0x32ac3714f178742 0xc82655c9910dbe)) (q (w 0x3c5c36d4f1f8602 0x8fc30c86e29e2f 0x83476a4f3d9322 0x1d3e1b0874e9e7f) (w 0xd0e30a83431485 0x19827a0c2530b2d 0x191c55b4f438dd6 0x38de3128e369e8b)))) (q (q (q (w 0x3d1e19e810f1d2d 0xb2a7a4c07d0761 0x3bfc0554f4b83a2 0x2ae2b783431956) (w 0x2f605e84a30839 0x128e16089990622 0x3b8a77fc4f903f5 0x24604a809104fe)) (q (w 0x294a5a9c02b16a5 0x11a47114a5388da 0x2f063888bc09c47 0x2a4a4c9c5c71325) (w 0x1c746c44a938a5a 0x8760e1821c9b13 0x2ef2771c52b1789 0x172456d4bbd848a))) (q (q (w 0x3c6e3878f1a9e9b 0x242086c00d0219 0x171c4cf409184ee 0x31ee1db8c7a9e9f) (w 0x24aa5f4c5df17d1 0xec15b492b982e 0x2d960dd8b64856f 0x42a086c38b0219)) (q (w 0x2644520410b81be 0x30460dd8c109483 0x1b1e58f86c71a8d 0x2fca03ac2ed00e9) (w 0x7bc0954bf3866e 0x3d461e385b6982f 0x1d27a9c8e10cc1 0x1acc787407585e2)))))) (q (q (q (q (q (w 0x3c3e4c886df0dc6 0xb9a3ecc2070fb1 0x1d44354f558d22 0x3d5e1e88e6480eb) (w 0x3d6631486231ba5 0x2b5e0958ad716bd 0x244247ec51f11f9 0x27bc31b4b5d96ba)) (q (w 0x27be0a5819e8c6f 0x3d6e0d681b31009 0x202a595c31d1655 0xcfc70a4a319462) (w 0x1a409f4e158a5a 0x17643228c409ebb 0x365c5dc4f5f8ade 0x158a5dcc4eb063a))) (q (q (w 0x289c6e34d9787de 0xc742758d3702f6 0x32e2513cbb90e3a 0x19241bc4bb98e32) (w 0x3d8e3e688389ec3 0x3d9641f85cd1121 0x2112783cf07100d 0xf27b3c5c90b9a)) (q (w 0x26a27b4c0751ec6 0x14044c68e4d077a 0x3dae37086a3080a 0x181c37084a90845) (w 0x3cb6796838c9edb 0x17047958a8d10dd 0x15bc3038075007a 0x3cbc7b64a8d9ed2)))) (q (q (q (w 0x16441a78d631302 0x3db62b78bd90c0e 0x2a36437870f1519 0x26047b7c6750fbd) (w 0x3dc6303856f133a 0x3dc47b9c70f10dd 0xf42e08405151a 0xf45ab8f6900ea)) (q (w 0x3dac4314a8d80ea 0x166c329824104a6 0xd3c21184a918da 0x3da4303856f0b22) (w 0x2a34202803d0b82 0x3db47b44a8d80ea 0x101403a803d0b82 0x17042b78a8d0eee))) (q (q (w 0x3da43038075007a 0x2a3603a803d16ae 0x27b62b789ed18d9 0x3dae30385c116ae) (w 0x26747b58f7116ad 0x10147b48a8d0e3a 0x3c0c03a803d0b82 0x21ba4cec075007a)) (q (w 0x2a456c4a8d9d12 0x219a054c70f1aca 0xcac3794d658b8a 0x16f434a862105ce) (w 0x11341b281010b76 0xb427b4c501131a 0x1d401e893f0afe 0x3dae177880a8aff))))) (q (q (q (q (w 0x26742bf8f6d81aa 0x34ba2bfc8651096 0x3dc638e860709d6 0xd3c16881cf1d4d) (w 0x3a9e4ce8405084e 0xe322cec59d0895 0x139e26b84e71782 0x15fc4ce8f6d1d4d)) (q (w 0xed43ac457f9096 0x4d44c6853d056e 0x4bc29d8103096e 0x140420281b3127e) (w 0x15fc174899c8eb3 0x2bfe4c08afe8aff 0x3c32753cd6510c9 0x1a3436f4b039606))) (q (q (w 0x1d46dd803c9e1b 0x9f44294f6d8afe 0x3dde177899c9eeb 0x219a2bfc57f10d1) (w 0x15fe2bf8f798b92 0x33aa7bdc2351bf1 0x267449f834f1c7a 0x212c7bb89ff1eda)) (q (w 0x1d603a803d0afe 0x1d22bfcf7910d1 0x20e203ac99d05d2 0x27fe425899d9e6e) (w 0x230437686cf12ed 0x217c69a886292ef 0x3c547884f3790d6 0x13c43ca8f0e9edb)))) (q (q (q (w 0xb3a3cac7f91052 0x39fc7394f77856a 0x3ddc71687371ef3 0xd2a7bec05d00b2) (w 0x40c0974f7f9ce6 0x74439b8f7e9f03 0xa5c02c805d1efa 0x26127bfc1b31f02)) (q (w 0x77c3e74985882a 0x112a7c1c7ab05a2 0x1e7c3d18d550916 0x3e16082844c9aab) (w 0x122e3d18d550916 0x3cda7c3c71b1a69 0x1f9a79bc8630e36 0x159c6be8cf517ca))) (q (q (w 0xe40ff4be589c6 0x3dfe7bf813483ff 0x181c4ca8d7908fd 0x6cc7bf4d799772) (w 0x6cc6bc896a9eff 0x1d479b84430a62 0x157a4ffc9ff0bb2 0x27fc4354d7987de)) (q (w 0x245a4ffc80b1072 0x19ea79bc0e5082a 0xb42204f898c7a 0x21fa7c5c35f0e62) (w 0x237a744c8791d12 0x1ab23f2c6af0fca 0x3d646ae4f8d8e6e 0x38927acc50108a2))))))) (q (q (q (q (q (q (w 0x357420588c1077a 0x2d546ee844d08a2 0x83411f43bd8a02 0x17bc32a8e4c9c4b) (w 0x2f5e1428bd68cab 0x22627c7cc811f05 0xd127c8c71d0e1e 0x1d442f4f938656)) (q (w 0x1dc07a817a9f2b 0x113a7ccc00f1f2f 0x1a2415a88d50432 0x6346eb809c8433) (w 0x1a6c17b4f9b8296 0x23c0d149ff93fe 0x3e627cfc51d1f3b 0xf240514f9994ae))) (q (q (w 0x165a7d0c08f0346 0xb9a7d1c61306b2 0x34b41184fa59722 0x9c6138823e9f4f) (w 0x3e0a7d4c9f11a29 0x3cfc5584fab8516 0x3c3434885b90fc2 0x21aa7d6c2070dbe)) (q (w 0x81c6b94faf85e2 0x309e61385b89ae7 0x5ec370802b1af5 0x138c0de80f51a6e) (w 0x3ece07a8c109f63 0x3da27d7cfaf13fd 0x348c68a4fb592de 0x4047da887f1f6f)))) (q (q (q (w 0x213443981b3025e 0x26ac41a4fb980ea 0x3eee25484f11052 0x6a46768e2b068d) (w 0x4d41418c329c57 0x6bc3ca4c33869a 0x73c7158c330366 0x81c16682d10562)) (q (w 0x25544f88ee48f2b 0x6cc280853d07b6 0x81c3ca885110ba 0x1e561038fb90152) (w 0x1abc3f08a671f59 0x20a427886df1e1a 0x73c7158c330366 0xb3416882b10d12))) (q (q (w 0x31ca4aac2071f72 0xa7479f823100d6 0x6bc41487f91322 0x73c7158c330366) (w 0x255416682d10562 0xa4c7394955840e 0xd341a3848b14cf 0x26ac29e8ddd07ba)) (q (w 0x166c7dec5010917 0xb047d44fbf8366 0xe3427687e5047e 0x2dfc482852d0a4a) (w 0x215c0d98fbf10ba 0x81c7dc895510a2 0x3ed474447958f2a 0x16124aac07510e6))))) (q (q (q (q (w 0x3ed44374585977a 0x38f46194e89840e 0x3d544fe85b89f53 0x183c370868d0d46) (w 0x30443fc49fd9dca 0x4c407a81af00aa 0x27f40808c73025e 0x194c4aa8fbb1052)) (q (w 0x38aa4aace89040e 0x25547c849fd9a46 0x81c4fe870f1d12 0x2644154878292ab) (w 0x6cc0d788290ff2 0x255416881cf1866 0x25da3c1c20713fa 0x37747b486810816))) (q (q (w 0x214442e81b30a02 0x166c329870f0f06 0x288c3704783840e 0x19140e7823104a2) (w 0xb0446582cf1e0a 0x1abc10382b10d2a 0x3ea24aac2071a2a 0x25524bbc2070366)) (q (w 0x4bc09a810100aa 0x3e6434a8acc9867 0x13c41038d1512aa 0x1ac60849559052) (w 0x255463980f51d13 0x30cc0d381af0ff2 0x31524aac82909e2 0xb346e08dbd0d12)))) (q (q (q (w 0x21cc41489551322 0x81c03a89fd12ee 0x136c37049558d5e 0x8c412b848312a2) (w 0x1fc40f382a301f6 0x191409a8d1700aa 0xb0416188cb1e0a 0x1a6c22186950d2e)) (q (w 0x1d442686af040e 0x25de42881b310ae 0x30ce2b781eb0e61 0x8c45b2825312ed) (w 0x1fc40f382a3001e 0x3c1409a8d1700aa 0x345434a82c10586 0x214442b81b313e2))) (q (q (w 0x1a6c3c1872512aa 0x27fc7d78795040e 0x16f44658a368f07 0x2304376832b0c42) (w 0x1a062808f690d02 0x1e5627184eb1049 0x1b840ca868d0fb1 0xf447d3419582ee)) (q (w 0x232c16787e1039e 0x230610382b10d2a 0x367a4aac2071f51 0x351a4bbc38d0a26) (w 0x3b4c3f049f18d1a 0xa0c11889f10b72 0xb9c79f832b068a 0x19b413a4a37840e)))))) (q (q (q (q (q (w 0xd9411885630b7a 0x2354227805509f2 0x28da13ac6890262 0xac40e782750202) (w 0x1e5422182cd05a2 0x9d603a820713fa 0x19b60828fab0689 0x2d940bd80b702ed)) (q (w 0xb9c095807b03ce 0x2de10389fd104a 0x2304566806b001d 0x1fd405b86950586) (w 0x1fec33687fc816f 0x2943468c26946f 0x8c412b82550dc2 0x20aa5b2c2a3040e))) (q (q (w 0x295c336c82f0cda 0x79c5b28067001e 0x28dc095820713fa 0xb9c76b832b1e7e) (w 0x2de1038075016e 0x656128824f0329 0x1fb40ca8e3d0461 0x154095820716ca)) (q (w 0xb9c79f80b70262 0x1d410389fd0f2a 0x23045668d72816f 0x264433641958d2a) (w 0xa0c11880550262 0xcac1688345039e 0xb9c79f8ed7016e 0x110c0ca820713fa)))) (q (q (q (w 0xeec01d8dd2816f 0x1a2415a88d5089e 0x4c40078011059a 0x2dc080811f0232) (w 0x3dd46f340118b36 0x9d438e8010816f 0x3a4c4aa81a7035e 0xe9c0b0843e8023)) (q (w 0x1f8413f8a6f0336 0x1a5434b88cb1be2 0xc7c4c8812b1e7e 0x6562718207037a) (w 0x3ce2008c0111095 0x138c38887a90fca 0x1e0c00889fe83cf 0x34bc30689768023))) (q (q (w 0x93e0de8da70e3a 0xd8c79e89b51051 0x351c34784391912 0xb9c79f832b0666) (w 0x1a5c5828df084eb 0x3eec39282750d22 0x3eca13acfb70d36 0x20a400787f909e2)) (q (w 0x4c40d981af00aa 0x40408f8119025e 0x212c4fe820704ea 0x1d4221848310be) (w 0x5da13ac2070d36 0x8bc4c8807b1cce 0xb9c79f812b045a 0x6f47cd422f840e))))) (q (q (q (q (w 0x3a54434466d80ee 0x1e0e1ba838c8d2b 0x1b7c79e86b11626 0xdd476847a99322) (w 0x1ac43658b1304be 0x371c2f78f8e8fc3 0x200c01a87a90fc2 0x3ec43fe87fb001e)) (q (w 0x6f452b8991045e 0x1d44fe87950bb6 0x8ac1998f3f1d26 0xcac34a812b045a) (w 0x17042ef820705ce 0x348c10389fd1046 0x8b61978f828457 0x3c07a8c110fe5))) (q (q (w 0x1540d78119023e 0x40409781311046 0x27f43ca885f0456 0x8ae03a89ff040e) (w 0x8be1a38a670699 0x177c13a822b1095 0x3ebc00889ff0bb6 0x1c4428f86c68023)) (q (w 0x1cdc117422b8d5e 0x46008880a84eb 0xb9a199c0671d39 0xb3234acad90582) (w 0x1e5411546c78566 0x1ea60728a5c8457 0xd323f0ce791ab9 0x3bba460c2d10486)))) (q (q (q (w 0x375c1fe495589e2 0x36224bbc39d078e 0x16e431d838d1856 0x177c34686b30d62) (w 0xe341e585be93ff 0xc7c1ce897713f6 0x1ac421f8d770ac6 0x3c5c18b868d0d1e)) (q (w 0x6f427185631aee 0x3c5436f43179046 0x177c10389ff1046 0x3042218573062e) (w 0x25de27184f9019a 0x1f624ffcdfb10a5 0x15bc69d8d73009e 0xf441c647d98bb6))) (q (q (w 0x27ec1ac85bb0b72 0x1a3c35986b1087e 0x20aa51bc5db0ade 0x6f43ec4a5d9eda) (w 0x208a18bc3171046 0xc5c2ef8a5d1ee2 0x30422184e312ee 0x13e400880cd0dca)) (q (w 0x11043f488dc92ef 0x110c24184f1122e 0x19ec08f87328fd3 0xc7c14f863d1dca) (w 0x177c7888be91e1e 0x2aa399c4f1040e 0x31cc13f8fad14aa 0x30cc6f38853016e)))))))) (q (q (q (q (q (q (q (w 0x13c439987e90bb6 0x110c27c89771052 0x4406686e50182 0x1a8c5f38e168157) (w 0x385a05bc68d0d22 0xc843278ddb0582 0x96c6fd8387074e 0x2dc36f86db0fce)) (q (w 0x1a8c6a348538dca 0x214c19583390de2 0x2e3c05b4853840e 0x1a5c17340b78d46) (w 0xe9c1d7843f031e 0xc7c05b812b0db6 0x14742898d77071a 0x110c18b89f70a8e))) (q (q (w 0x138c10a80cd0dca 0x214c2a3c0c111a2 0x214e27180c10ae6 0x151e06685471055) (w 0xd0c4ff8a370dbd 0x23762ed84e30ade 0x379c1b28621121d 0x138c51b490f9a76)) (q (w 0x34ec1878194922f 0x33446e83170bb6 0xd0c48b86df0dca 0x151c22185db0ade) (w 0x4406084e310a6 0x4043f08450832b 0x2dc36d860f1dca 0x138c0ca85df040e)))) (q (q (q (w 0x1ccc48787e8832b 0x30422181951052 0x2ae0558011019a 0xe320cac0cd1045) (w 0x2ac17b431786b2 0x37c40c78f3e8157 0x264472c83a10746 0x2dc1c68b211aee)) (q (w 0x324427c851d0a26 0x2de10381bd0886 0x110c05b8ac7049d 0x20943ca82f7037a) (w 0x30403a80ab10e6 0x20ba055c011019a 0x2de28081b30916 0x81c34085db0fd1))) (q (q (w 0x2de2cd80b70a62 0x177c103c2070d01 0x33406080b7049f 0x3ef205bc0ab0022) (w 0x2dc17b43a38366 0x21e412782f6816f 0x1d405580b70746 0x4a413a40ab8b36)) (q (w 0x2de06280d1020a 0x20c6e383631af5 0x15dc7d88d3702f6 0x3a13ac1bd1322) (w 0x2b5c08f81191d12 0x6f43f982750472 0x1e5406081af04eb 0x13e43ec8075019a))))) (q (q (q (q (w 0xe8e22186e5037a 0x8bc05b80570e6d 0x31406880c104ea 0x13e403a80cd0f2a) (w 0x13e43ec83a310d2 0x65422186e5037a 0x34ec2a2827480af 0x1144201836515ce)) (q (w 0x1e5409481af089a 0x9d60608075019a 0x1cdc099803b08a1 0x8bc06280d1016e) (w 0x65402b827510d2 0x4405586e50e4a 0x9d67b085ba80af 0x15e7ca805705ed))) (q (q (w 0x2ac02b871d10c5 0x14c4127872480af 0x2ac02b82f70dca 0x16474f40579096) (w 0x2ae09984511aba 0x28a21d1c10515f9 0x122e27886b10826 0x23422a3c2f100ad)) (q (w 0x1cce38d84751976 0x15c00880c110c6 0x1f6623a88628f2b 0x1e5602b87951772) (w 0x31406881b30155 0x1f862cd88390a02 0x443f080b710d1 0x208a05bc7950a8e)))) (q (q (q (w 0x1a0477a820d12aa 0x1c642ee8501019a 0x4402b8795016e 0x2ee439940579f2a) (w 0xbfc1a640b788ea 0x15e02b884a85ff 0x1a060f3854790de 0x1cce357890512a9)) (q (w 0x218a0a7c14f0719 0x4406688230d02 0x21fc11588728d03 0x33402b80750d02) (w 0x3c6c49c422b8022 0x23419f82808d03 0x211c3238203053a 0x191418b47958376))) (q (q (w 0x1fa668b87f28fc3 0x21a406084f10f2a 0x44115819505ee 0x15c5468f950a8e) (w 0x1e562968dc48457 0x151c38687330329 0x3bc20cac22b0022 0x21fc412870d0d5e)) (q (w 0x33402b8075032a 0x46425822b0022 0x15e01580250139 0x656282840b0899) (w 0x36a008c0111015 0x3d6206dc7290e8e 0x6ec423422b9d6e 0x3adc206844c8a8f)))))) (q (q (q (q (q (w 0xa5c68440db81b6 0x17bc1ed8e548e53 0xd12399c6db0ace 0x844173832b1442) (w 0xb34158800f0226 0x30407080ef05de 0x9479a40e18022 0xa5c14c87ee8e8f)) (q (w 0x1fbc56f88448fdf 0x72e0d381cb069a 0x32ac423c3391ea9 0x14ba429cd770dbe) (w 0x68c2df814b07aa 0x4ac0488969122a 0x91c429831f1322 0x1b6c160872a848f))) (q (q (w 0x14be7aa82e70dbe 0xb9c19589c30689 0x105434b800f0422 0x940e5813e8e57) (w 0x72c39588688397 0x315c008810f05de 0xf5c02941cb95ce 0x240407081ca80a7)) (q (w 0x386431801100ea 0x14e1ba80530b7d 0x272070c0e11095 0x1e3477341cb810e) (w 0x11dc27185671afa 0x384395c1c10e3a 0x2a2c58548538022 0x2c3a487c1d711bb)))) (q (q (q (w 0x24564b187c90182 0x245e00880751201 0x75c3e48a8105a1 0x20fc4478f011273) (w 0xb443478b6a92ab 0x31b44f681cf0dc2 0x25564aa86070bae 0x6c110872f0431)) (q (w 0x1f241688689056a 0x3c0410cc1d71616 0x19da397c83f111e 0x181c2eb8f2b1ea2) (w 0xe3431d872f0ade 0x245c4aa84db09da 0x44093859b05de 0x1cbe0708853112a))) (q (q (w 0x1cbc428872b0021 0xd8c68f40e181c2 0x338c67a868f0e57 0x3bc09b85d90ace) (w 0x2dc7c384e30e36 0x38443184791772 0xb0c17340b78022 0x2de05b8f9481c3)) (q (w 0x35da09bc5d30431 0x91a10cc0ed09e2 0x91e655810f041a 0xad400980390455) (w 0xb2c1688225043e 0x2e2a115c2970baa 0x10e2397c2d1056a 0x27b241fc4db0826))))) (q (q (q (q (w 0x1f4a429c6070bae 0x33409780cd020a 0x66c25081a2922f 0x165a250c08d1f42) (w 0x104c34c4437886e 0x183c126867892ab 0x32324f6c3c912ef 0x1abc6a38c07194e)) (q (w 0x1e524ffcc21183a 0x1e564ff8a230c7e 0x4d24ffcf2305cd 0x10c42c84a21819a) (w 0xffc35883169453 0x1ac462c43ff98b2 0x31bc31d8431062e 0x10c65dc860718f2))) (q (q (w 0x1a3c3438d5b0759 0x75c27189151616 0x29563478438946f 0x297621f80c11d7d) (w 0x10fa533c3d50cf1 0x25e2540c5971c86 0x27b631f8d4313da 0x21ba545c5111931)) (q (w 0x14b45744a8d9a36 0x21bc27188fc95cf 0x30ac683823e91fb 0x181c34686b30fba) (w 0xc0c47f4ae98bc6 0x244c209851119de 0x30741c684e30fca 0x2f0443748ff90de)))) (q (q (q (w 0x138c644872a95fb 0xc0c30783208e57 0x104c25383ad0dbe 0xffa587c4e30d62) (w 0xdd42df43ff95d2 0x1c22107c649041e 0x2ba66fd8f1f0c9a 0x3c12589c0b501f5)) (q (w 0x6a45104b658bb6 0x26543468cce9443 0x17843038c591246 0x1cae347872a932b) (w 0x30b45b5c68f1a3d 0x20e25c7cc7d0dbe 0x328c1124bc1946e 0x33d43954be795be))) (q (q (w 0x33425f4c4e31e2e 0x20fa603c47509c6 0x2daa41fc6b115da 0x138c63e86df0b16) (w 0x3ad46798d1e8b17 0x3e1a576c4e3062e 0x39b22c5c4750b16 0x369457f4b6b8a36)) (q (w 0x30864d78ad89823 0xcd66538ae70669 0x1cda613cc1d1e49 0xad400d8bd30442) (w 0x1f2416886890566 0x30ce2e981d71616 0x1a2462ac7451bd5 0x6b4619834c98f3))))))) (q (q (q (q (q (q (w 0x6c06280da9923 0xe6464889631716 0x75c6818e4f16c2 0x1d443785011072) (w 0x4409381369717 0x309c5c5883910ce 0x4de4328863058e 0x2e2e11c82a11895)) (q (w 0x1d5225fc4bf0a7d 0x360c648cb430f46 0x6b46ee8ccf8a7a 0x24ac2808b551046) (w 0x309c41c884b10de 0x237209bc863026e 0x23760eb88df0bde 0x20d42968b7f1069))) (q (q (w 0x2fca613c4f11446 0x288c3578ca715ce 0x85e10b8d8e95cf 0xb245b04ba19742) (w 0xb261a68f83177a 0x1d4206dc01301b5 0x360c5decb7d1876 0x2d5429e8ddd1686)) (q (w 0x3e040614bf38a02 0x41405540c38196 0x30c00280011c9e 0x24a2055cb550eaa) (w 0xd1c19686eb042e 0x1414283856b069a 0x96462540ab8156 0xc0c0cd40c38142)))) (q (q (q (w 0x8fc5dd86ec842f 0xc0e5658bed0d46 0xd341ed82830cf1 0x23a40d147558a7a) (w 0xf341e483f10fd6 0x1fac47482e68793 0xc84655826f0542 0x6d41e489770cf2)) (q (w 0x18843aa81a70366 0x140437886ed0656 0x29741af831710de 0x181c6f88d1b058e) (w 0x1ac435986a30d1e 0x10fa1e4c92318b2 0x212a16ccafb05b2 0xbac40243c98792))) (q (q (w 0x1d540d981ad12ef 0x24ac28086ed0c42 0x31643518a8d0792 0x2e4465343c98c0e) (w 0x2124511881f035a 0x6fc40e475589e2 0x20d440180c3122e 0x19e41c6863f07ae)) (q (w 0xa0c142829507b6 0x309c0d6834d0a7e 0x136c27886070eaa 0x1d561e484a909da) (w 0x1d5448bc91110dd 0x43c10b47558c0e 0x30c15383211e3e 0x23c5c58303058e))))) (q (q (q (q (w 0x6d451188051792 0x14ec1ed81a7035a 0x1d5428089ab0a72 0x13c425486070d7a) (w 0x33c210bc3c909da 0xd341a382830656 0x181c42e838d0c7e 0xc8632189808607)) (q (w 0xd3414189d30cf1 0x181c181838d0642 0x85c27684db0952 0x2b9c41043038792) (w 0xc8627881ad106a 0x181c1908303122d 0x30a181c2170792 0x260404a83f10542))) (q (q (w 0x6d44108a231792 0x1af46c681a7035a 0x30e27684f10952 0x23c0f78b8b047d) (w 0x288c5e4843707e2 0x69c0d681b51042 0x2fb434686911b1a 0x85c18180c31596)) (q (w 0xf2425484f109da 0x30e09b86070d7a 0x218a09bc2a1047d 0x31cc17340c38186) (w 0x212448a885c842f 0x188c5d043039146 0x192c38443219e9a 0x4a400d8f208793)))) (q (q (q (w 0xb4434482b511aa 0x10de3e481d71616 0x215a3aac219103d 0x245e14b889d1866) (w 0x34524e9c34d1072 0x2345c980a1030e 0xebc15d8d4316fe 0x1fbc35788df0fce)) (q (w 0xa0c42288491302 0x14f44b583db0636 0x61e06189d3069a 0x229252ecb7f1091) (w 0x24142f786211742 0x22bc4c088df0e12 0x13e452e8297113a 0xd1c19589d3030e))) (q (q (w 0x22ba0c3c0c3069a 0x237644e885711ba 0x2824451890f10b9 0x23742f7865d0c42) (w 0x1b6c347830291bb 0xd1419588dd11be 0x208a181c5cf122e 0x6b441c83031256)) (q (w 0x26020c3c0c3030e 0x245c457838d0792 0xcac27c8a5d052e 0xc0e1a683470a76) (w 0xa5c1a2832b1df5 0x288c40f8835105e 0x136c2768303035a 0x30c0c384a909e2)))))) (q (q (q (q (q (w 0x19646e887a2830f 0x20ba181c34d045e 0x211448b8c911256 0x14f46ee8d830606) (w 0xc0e2808b55069a 0x1404425843710c9 0x173c41c83030793 0x2416495897691bb)) (q (w 0xc0c0d981ad11ba 0x2dfa0c3c0c3030e 0x1abc36f8a230a5a 0x355420584b291bb) (w 0x9041de8e730ea2 0x210c70b820d047e 0x1bb454b832b0c42 0x1a4435186b30de2))) (q (q (w 0x360c36f8f0d1902 0x14f46ee84a90caa 0x201a1decb550a76 0x69c0d981ad0eaa) (w 0x23744248a5f077a 0xef62e78443108a 0x14ec27c8b910e0d 0x22bc35786df0952)) (q (w 0x20ba259c3bd149e 0x207232ac8170432 0x34fa10cc8350432 0x395430e808f07b6) (w 0x17bc1d58bc91446 0x86435789110dbe 0x6cc0d681b50caa 0x173c35e84b3034e)))) (q (q (q (w 0xc0e1818219877a 0x6b40d989050791 0x61c1de82190606 0xaaa0c3c0c30b9e) (w 0x1a8c2b84219849a 0xef652a86de8607 0x2e621e4c0c310d1 0x14f46ee8e731b06)) (q (w 0xd341468295068e 0x27141e444b38a02 0x18840a287088b9f 0x237c2f786130cba) (w 0xcac613829710de 0x6b414b85d5068a 0x3d3473186608c3b 0x91c43346558c46))) (q (q (w 0x208c27880ed0886 0x7441e187db0caa 0x1b942b986bd0456 0x1874197850116aa) (w 0xa5c2ea8345030e 0x69c0d981ad1072 0x212c1e480c30b9e 0x24ac17b40c385d6)) (q (w 0x6cc0d680c3100a 0x2cd2061c69b0b9e 0x30c431418784da 0x2a5c1818f4c8187) (w 0x17bc2f5891e8457 0x91e34d859b1e9a 0x2454487868f0ae1 0xcbc5b98e2c84db))))) (q (q (q (q (w 0x1c3c4248a5f17e6 0xc0e0d684430ca6 0x12821e4c3e1097d 0x3dc3ae44bf9172) (w 0x30940bd457189e2 0x378c26845cf96da 0x1f2232acba90c3b 0x1a460eb8b0b0e5e)) (q (w 0x32a2397c2b31615 0x39723aac4f11a6e 0x1645db484380ba 0x212672e812f0266) (w 0x283a457c05d1661 0xd9c47948dd80ba 0x2caa312c62511bf 0x6c45be490581ee))) (q (q (w 0x6c630e853b0a72 0x2412487cd830a79 0x15c4008490589e2 0x245e0438d80922b) (w 0x6b46ee8b55199d 0x14c47b980c2923f 0x21a441c891f12ef 0x274e41c81ad149e)) (q (w 0x267c112803901b5 0x2df24cfc1d712c6 0x187429d8539036a 0x274c507c0750d7a) (w 0xfc41c64a558ca6 0x87c3b881fe94bb 0x18cc0e98e4b0fc6 0x76415c41ff9352)))) (q (q (q (w 0x168c345821f0162 0xd0421b81ff0ad6 0xcbc226844b007e 0x25146e884b303ff) (w 0x102c7b98b550d56 0x174c29880c314aa 0x26a215cc6531072 0x10de0e9867f0ad6)) (q (w 0xe6c5d483970b06 0x160c21b85888c67 0x18cc29c83950722 0x20e42e982b91ee6) (w 0xae629880c30ca6 0x208c425831d0b9d 0x1ecc5e9899f01d6 0x1af429c84a909a2))) (q (q (w 0x49c41c85d300ea 0x69c5aa838306fe 0x30c387886f121e 0x10de15c89d30a62) (w 0xed41dc890d1319 0x1c3c15c886f086e 0x208a15cc5310186 0x3ae075884b0eba)) (q (w 0x112c226803f0d22 0x1d435e861d0816 0x12a429e81a70ba6 0x15c442b44378a72) (w 0x39543e0882f0b07 0x10dc0d3839b072e 0x10de2e9853d0a72 0x75c11280390d21))))))))) (q (q (q (q (q (q (q (q (w 0x3ac14b80751342 0x3b645ac80eb80ea 0x10dc2e9886907ce 0x14c4061869b0e4a) (w 0x173e41c89d30572 0x20bc0d387c10b05 0xf846ee83950722 0x20e42e984370b9e)) (q (w 0x1a6c15c872513a6 0x21a221bc5310186 0x14e40d384a901d6 0x3ae1bf85d30a7a) (w 0x10dc07583dd10d1 0x1a6c4e982b90e4a 0x3ae41c85310186 0x25ac075850112ed))) (q (q (w 0x3dca15cc839035a 0x1cbc71f44378a02 0x9ae72a89a104d6 0x212a2c1c2eb1041) (w 0x21a413585830ae2 0x1af430e853f034e 0x1c9427d84ff00ea 0x3ac15c84370d36)) (q (w 0x20e429880c30ba6 0x160e2f98e548573 0x3ac21b82b910d2 0x14c406188390ba6) (w 0x173e56e865c8573 0x30c41c843712d5 0x3ac15c85370a62 0xae6424838481d7)))) (q (q (q (w 0x1e643ed8bad0c05 0xed422584511cba 0x12bc45782b90c07 0x377429d853d103a) (w 0x1cbe0d685d3123e 0x397429f89e707d5 0x1de41c282b90f5e 0x1c3c536872e8573)) (q (w 0x30c03a86bd0ca6 0x1cbe07588390a62 0x205c45786030571 0x12bc5278ddd0ba6) (w 0x1d435e853b0a7a 0x22bc15c4603835a 0x6b435e8729102e 0x180e30184fb09fe))) (q (q (w 0x1cbc30183c910d1 0x180e0758839035a 0x202a397c653141e 0x1d4348475d81d6) (w 0x200c14a84008f5f 0x73c0fa817b0376 0x217418e80f716f2 0x12cc0fac8350f5e)) (q (w 0x174c29d84a90eba 0x112c226803f0c06 0x30c387872f0816 0x100641c86530a62) (w 0x1aac4a281ff1ba1 0x10040d9881d16aa 0x20e42e9872f0816 0x30c387865301d6))))) (q (q (q (q (w 0x4140fa41ff8a62 0x12a41da881d08a2 0x174c29d853d1b06 0x1c3c30180eb1072) (w 0x7d60ff85310186 0x13c407b831d1629 0x205431688de8803 0x207440284010022)) (q (w 0x7fc0fa81a70366 0x180c07588390ba6 0x7d629880c30e1e 0x20241ca83910f81) (w 0x201431984010a72 0x37740d381b3103a 0x20e42e981f506fe 0x1c3c329860301d6))) (q (q (w 0x2e1a0fac5310186 0x1745ba81351706 0x21720ffc5d30572 0xae60e781d717aa) (w 0x14fc1ca83910b11 0x7fc15c86550803 0x13ec40e88350366 0x1c3c0fa850109fe)) (q (w 0x30c03a86bd0ca6 0x3ac41c85d30a62 0x174c3d741f58c06 0x73c56f8b228573) (w 0xaec5bc81bb05ce 0x215c07b831d0ae2 0x40401f833d0572 0x6c4205844b089a)))) (q (q (q (w 0x1d435e882f102e 0x20e430180eb0ba6 0x30c34d81f50e4a 0x15c417b41b18a62) (w 0x293c0d381b3100a 0x20e430180eb0362 0x30c34d81f50e4a 0x241400841b18a62)) (q (w 0x23cc3fe88a50376 0x14f41da83b907be 0xae641788170366 0x6cc40289151029) (w 0xf74312853d034e 0x30c34d87250572 0xf842c142b98a62 0x37740d988170b07))) (q (q (w 0x20e42e982b90362 0x6c60fa860301d6 0x7fe40b81b303fd 0x7d427f80eb149e) (w 0x1af40d884fb1072 0x9ac2b888088573 0x69c0d98537100a 0x174c35e81ff0572)) (q (w 0x1c9441c860301d6 0x14c4061869b03ea 0x6c60d884fb09fe 0x73c0eb8bd510ad) (w 0x7fc5d4840083ff 0x160c41788170366 0x3ac30181f50362 0x12ca075c8390ba6)))))) (q (q (q (q (q (w 0x3ac43241b1835a 0xcb41978bbc81d7 0x14f45be82950696 0x7d60d985011686) (w 0x7d40ffc501121d 0x9ae146834c83eb 0xae628081ad1bb9 0x112c226803f1c21)) (q (w 0x15c6058868a8803 0x160e27d84af0a75 0x162629887490185 0x162441c84b310dd) (w 0x239c0d144b3938a 0x2d6c3478ca88b13 0x4ac25f4603863a 0x8e4150810f14ae))) (q (q (w 0x1fcc27880ed0a8e 0x6b40d384431046 0x30c38784b3036a 0xcc225fc8690a62) (w 0x1e143eb8eaf046a 0xd1426887b90f7e 0x1af429c8e550736 0x8d614b81ad00ea)) (q (w 0x184c3d481450b11 0xd406d44d18dae 0x295c17d82cd001e 0xd1442588e90662) (w 0x1e2c26886e1063a 0x8d41ed8b2508aa 0x151c130808d067e 0x6b40d380750fe6)))) (q (q (q (w 0x1abc14b81b3036a 0x14c432987250dca 0x36e07685730d36 0x17ac0e78b231541) (w 0x184c6ed85910b2e 0x68c2968145062e 0x1134225810106ca 0x8e411e808d067e)) (q (w 0x36c2a384870816 0x69c41180ed0fe6 0x1c9414b81b5035a 0x14c4061869b0ca6) (w 0x3ac2598839097e 0x36e25981ad16b2 0x202a11ac1b31015 0x36e25981b301b6))) (q (q (w 0x18842f78ecb1951 0x20e44348cfd1caa 0x10dc39286af1046 0x6b429880c30d36) (w 0x12cc06d853709f2 0x208c0d8886e81b7 0x14c4061870f0ca6 0x1a8c4d441b19072)) (q (w 0x214c3bb8ca90482 0x194c2e081ff05d6 0x2d5c2b7859b0c0e 0x30c38780db10de) (w 0x10de07581b10a62 0x19dc18e83f11e59 0x8e4150863d0eee 0x10dc0da87f30a8e))))) (q (q (q (q (w 0x2d5c2b7859106b2 0x181c0d884f101da 0x3c0c06d85c101d6 0xc0c40f41b181b6) (w 0x14c406181b1100e 0x21bc15c81f48607 0xc0c7ad880b1046 0x30c38786530362)) (q (w 0x180c00841f58a62 0x1a6c2218b570906 0x3ac298860703ea 0x36c78181b101b6) (w 0x14047b98f0281d7 0x14c406180db01d6 0x14ec2578b248187 0x99414840db8a7a))) (q (q (w 0xb32075c34d068e 0x329c1c641b1995a 0xa4617780c283eb 0xae632d839b0c39) (w 0xc0e06880c50e75 0x14fa21bc2911015 0x30dc17342b98572 0x37e2243c1f70b42)) (q (w 0xa4c1738d8f0562 0x26441a682010cb2 0x11142d244af842a 0x34451d44458d0a) (w 0x11340978133081a 0x28ea259c45106d6 0x12fe06681351dd6 0x4bc20580d1176d)))) (q (q (q (w 0x13466ee853b089a 0xcac58f8efb1919 0x10dc3878c1d136a 0xf7c01d84d08a6f) (w 0x14f4259813308a2 0x2df402d897a89a3 0xd9c0668583026a 0x23b45d38d7e8b13)) (q (w 0x21a22d0c6850816 0x23b46bf45378a6e 0xcca301c44b0816 0x12bc7cb800f040a) (w 0x208c3f98f370376 0xcf4298869b0906 0x12fc6bf848d090e 0x1af41b28447067a))) (q (q (w 0x30c10a80750886 0xf7468b84a90522 0x10dc08181050202 0x12cc1ee8ddd0c06) (w 0x10dc29e853b1a2e 0x1af403a80c3042a 0x19da102c84b0a6e 0xb2443285e30c0e)) (q (w 0x167c1a6868b0506 0x25146e8832f0c42 0x4141ed886f16aa 0x16246bf848d088e) (w 0x377410a84d10206 0x1af403a83670a7a 0x21a421b80c30a76 0xb343c5891c8667))))))) (q (q (q (q (q (q (w 0x36c32c828b136a 0x36e29e834d019a 0x35fc2468a9710dd 0x22dc225833301b6) (w 0x377403a86bd0b42 0x212c21b853b0a7a 0xa440088867040a 0x543db8bfa81b7)) (q (w 0x4bc09a84491cba 0x18743b680cd040b 0x13ec27f8dff070a 0x13fc29f82b90792) (w 0x1dc410242b989f6 0x3440628ea0840b 0x2c9415c4205840a 0x816222820509f6))) (q (q (w 0xae629b8a6d01b5 0x188435784f91499 0x10dc06d82b9040a 0x1af403a80c3042a) (w 0xae61008ac2840b 0x212c06d820514d9 0xba4148801110ce 0x36e21b81b30186)) (q (w 0xe742c842058afe 0xf261fd83338742 0x10de205859d1ba1 0x1126608829f1f11) (w 0x36a243c0cd13f9 0x27b41c6448d9d4e 0x1c3c4888c1d0f1a 0x188445e44af8c0e)))) (q (q (q (w 0x39cc3c586770486 0x1e8c1ed828316e6 0x37741a68347070a 0x6b42c181ff0a7a) (w 0x10dc43344b38a02 0x14ec29e8ddd1afe 0x12cc11a850103fe 0xa4424184af10de)) (q (w 0x1d422186bd1096 0x36c2e085310d36 0x30c174848d0c0e 0x1704103886e83ff) (w 0x30c0ff80a901b6 0xad40828de88153 0xb3409788c105a2 0x3bac09a40db819a))) (q (q (w 0x36e06680db03ff 0x42054c0a90409 0x30c05482e905de 0x20e451b88648153) (w 0x2a443140c39096 0x81e0d38346840b 0x2f4c0658f810e6d 0x6a41a3834d065a)) (q (w 0x10de1968b1c8523 0x30e1028b570185 0xd34246c2950fe5 0xc5c56381a70386) (w 0x12be2718c8f0d62 0x20e42578f411501 0x3464647868d0d1e 0x81427180c30c0e))))) (q (q (q (q (w 0x2aa257c50b0187 0x208c60881a904c2 0x12bc47e886710ca 0x1c7449584e31072) (w 0x2ae5ab82050186 0x3d54321826f0cf1 0x36946398c110256 0xb641af831707da)) (q (w 0x3464647868f0d62 0x138c06180ab0c0e 0x158a055c2050e3a 0x9b443240c38386) (w 0x3c0c41c84e31096 0x2342136c2050156 0x2a1a16cc0f108ee 0x12ce41184af852e))) (q (q (w 0xb6440584bf90d2 0x2ac136892b1072 0x8a4399426d840a 0x2382114c2970d5e) (w 0x33f46e885070482 0x188c11582471e9a 0xa5c23b822910de 0x1af441c88691016)) (q (w 0x1e1c2b984e31e06 0x9b410280ab0d36 0xc5c0e08d7c8453 0x11dc47c8c570826) (w 0x202a115c4e301e2 0x208c14b822b150e 0x8a4495883910d2 0x8a610280ab04da)))) (q (q (q (w 0x169c6e88e5303f1 0xc842fa85f30b86 0x2194437856b0c46 0x2ac781883910d2) (w 0x7e610282290e22 0xfa41a680990449 0x1e0459f87b10492 0x3d3467e839518f6)) (q (w 0x21bc31182971ba2 0x7e42b9883910d2 0x2a435e82290e22 0x219c10280ab1e06) (w 0x1ec474a83e88133 0x17cc3d187811ce6 0x2ae32e86610bea 0x28aa0fcc6871d09))) (q (q (w 0x47c17342298826 0x1dac15a872c8457 0x3a1437481fd0d16 0x6f41c38ae8848f) (w 0x1f945f7851f0fce 0x138c35787111226 0x1c742458b0e84db 0x38fc1498f4c85b3)) (q (w 0x2abc6e8836b1bd6 0xcb431185c30c4a 0x3dac04c4321865e 0xdac3418c548917) (w 0xcb455788f30dda 0x1ef463c44d1865e 0x142e2d184510896 0x91c6f580d10f55)))))) (q (q (q (q (q (w 0x2abc479844506d6 0xcbc196856b0dd6 0x1ef4081897c848f 0x28944ab862f0e8a) (w 0x3642222c6f316aa 0x1116512844501a2 0x81438e8afd11fd 0x10343a28ee08a6f)) (q (w 0xb222c1c44d11aa 0x4a42c38b610732 0x1a2c7398f8303ba 0x160c08184470e6e) (w 0x1b9c28585a906d6 0xcbc196856b09a2 0x4068822c83bb 0x194c0eec24703ba))) (q (q (w 0xfcc16c838c845b 0xd1c0d38b270ac6 0x1c74271844509f2 0x8b635e822d058e) (w 0x8b4123c2e91095 0x122c1028537042a 0x8b675388650132 0xb2620681031ab1)) (q (w 0x2abc479836b1bc9 0xbf417d868a85b3 0x1e2450c83310816 0x1142003c00713b2) (w 0x1a17dc10506d6 0x1494164838d071e 0x226419586f90a5a 0xb262068daa800f)))) (q (q (q (w 0x1c0fdc1fb05b1 0x1e2b58e851132 0x1c17ec0d11f05 0x3a1431282fb0592) (w 0x31416640078ad6 0xbf416c4331856a 0x3a14479836b0662 0x13e400344478ad6)) (q (w 0x111c3108a090e16 0x1e19588990d5e 0x1c223c2e910a1 0x2642003c0a9042a) (w 0xa0c0d38ec90572 0x3e0c1a283470182 0x85416482d90c42 0x20a44498e950ff2))) (q (q (w 0xcc40fd42b999be 0x1abc10a82b909f2 0xb620fdc2fd1132 0x1400082fb1dfe) (w 0x2264357821503f6 0x264466d865c83f7 0x7ec130828b0c4e 0x1abc66f882909e2)) (q (w 0x111c05488931132 0x1e0548893000e 0x21bc163822d04d9 0x2641168b03000e) (w 0xba442b40078916 0x1af4174876483f7 0x1e04c80070152 0x1e00380a91d51))))) (q (q (q (q (w 0x37aa0eec32103b9 0x1a0c3a280ab173a 0x23345578bbf06d6 0x141443486230b86) (w 0x1af40ee84450a0e 0x21a20eec2150152 0x2fc2136c2150642 0x2efc1b580ab173a)) (q (w 0x18942e18dd1155e 0x77413681fb0c46 0x36a055c2150152 0x2ac43240db8352) (w 0x122c1168b03000e 0xdac54740078132 0xffc64740ab820a 0x3d320eec71d09c6))) (q (q (w 0x1dac14987810bf6 0x3dea0fdc1fd1bd6 0x2e5410241fd8566 0xa4c42a8f4c845b) (w 0x7ec2d386871bf2 0x3202136c62303fa 0x9b4119828b1ea6 0x2a3c1b383310467)) (q (w 0x374405582150ae6 0xd9c119426d8c46 0x7ea119c6231ba2 0x3c2c4668507065e) (w 0x8cc2d585a50cfe 0x3744136810303fa 0x8b443486230156 0x7742b982150d7a)))) (q (q (q (w 0x122c04c8007040a 0x7742bf8099048e 0x219c04c8007040a 0x1c05480b6800f) (w 0x208a054c2eb0133 0x2a440540ab8352 0x19ec46c8562816f 0x241bc83ed079e)) (q (w 0x16f41d68ddb185a 0x138c2218f2f17b2 0x776106863d0e3a 0x3cfc19c81990501) (w 0x60c1404199841a 0x69c1a3832b05ce 0x60c0cc85628307 0x1c741d6866f0ce2))) (q (q (w 0xa020c1c20d0c7a 0xce4048834d0506 0x1a3410688230352 0x18f405b81dd0306) (w 0x1c6d284431822 0x138c38e892b0576 0x3a048c099040a 0x1ac430685bf0f06)) (q (w 0xb5436f86e31e1a 0x3e4608863d041a 0x1c38e809101ce 0x246102809909c6) (w 0x289a0c1c31d097d 0x73c5f384bf0392 0x2dc41c818316f2 0x24410280a90132)))))))) (q (q (q (q (q (q (q (w 0xaec1088e2a8123 0x3dc4058823001e 0x24406080e701f2 0x2460548099000e) (w 0x3042054c2110455 0xb4c11840b7847a 0x18f41f685bd1c16 0x1b7c60884491856)) (q (w 0x369405b89fb0bbe 0x2bfa0c1c71d09c6 0x177c0c1868d0fbe 0x138c6d280b713f6) (w 0x81400384430e3a 0xba404c40b78132 0x36ea048c0910307 0x2460488f63016e))) (q (q (w 0x2de370858f05b5 0x26020ccc35f0b2d 0xc5c05b800f041e 0x1a5c20a841306be) (w 0x3c447c8c570d1e 0x2de271856f08ee 0x15bc2eb86071edd 0x7c40cc40f18e3a)) (q (w 0x260407884be8333 0x85a078c31d1072 0x7c410f812b03ee 0x77615d81cf03de) (w 0x3c1a5810116f5 0x39c07c81a919da 0x2f545bc88230182 0x3c0c434829703ba)))) (q (q (q (w 0x202c15d80f11a32 0x1c04c80b71072 0x60c10284e30122 0xbcc048c86b000f) (w 0x4045f089fe8133 0x171c0eb83390266 0x208c2788f0f0366 0x1dc00740b79442)) (q (w 0x26c08c80f1823e 0xce40dd808d0942 0x208c2788f0f0542 0xa347c64183819a) (w 0x328c0c18f7d1eee 0x110c05b805500ba 0x21bc40581b303ae 0x21ac3ca83a310c6))) (q (q (w 0x218c40581b3000e 0x3442fa8436816f 0x320c1a58f4f018a 0x2dc60441839efe) (w 0x202c432883910ce 0x60a05bc8630132 0x1c644378869052e 0x75c0d980b70e1a)) (q (w 0x218c43288391016 0x264003886b10ce 0x2f042f440999096 0x219441c85c71f0e) (w 0x264003886b10ce 0x1c43582ed1096 0x24417980108133 0x26604882ed0132))))) (q (q (q (q (w 0x9e42da83d10c99 0x1c243478f5508ce 0xa5c32e40b78e0e 0x7763888d468307) (w 0x117a0fdc5cd0b49 0x2baa0fec41108d2 0xdec23342058c76 0x85e4b78424841f)) (q (w 0x1b0a116c7190861 0x13542af42338bde 0x14746bc426d8a26 0x147464f855e8543) (w 0xb6608b82e68573 0x30d41db86850895 0x17c42e8865c85fb 0xcc63888c148643))) (q (q (w 0xe2c1fe866f1bbd 0x1ac426b86db0712 0x15840e1855d10d6 0x1c42f436b89ae) (w 0x21821ffc075075b 0xdac1ff817d1a22 0x21820bec4d70ac2 0xdac1ff817d128e)) (q (w 0x1a2415a814282fb 0xdae02882e68287 0x1dda1ffc3d10cf1 0x158a12ac59304aa) (w 0x38942df44318a32 0x328c41c44378ade 0x111e1e3838c888b 0x8a20bec50f02f9)))) (q (q (q (w 0x11641be422989ba 0x19141b885b686fb 0x2ae473c844a8893 0x32145b78a1288b3) (w 0x128628b8e9a8917 0x4bc09a80371745 0x1abc39244bf987e 0x16da268c6e30dc2)) (q (w 0x2a4226bc56f0bb2 0x32d2285cea500a2 0x12b41c245378d2e 0xdc00b8b168b07) (w 0x4bc09a8429084a 0xe401d85a8802f 0xf122c3c7bd0266 0xb0c59c43c581ee))) (q (q (w 0x1f6c30245898832 0xf84596458f8786 0x167e2ec85948b3b 0x16622d0c1af14f1) (w 0xb340e786830466 0x1c439423385a2 0x149c5a5459980ea 0x16ae38f8cb88b47)) (q (w 0x31b22e8c5e11a25 0xfd467b45f38c0e 0x180e1cd8df68bf7 0x365222ec45d0a11) (w 0x184c2cb46058a2e 0x1abc3878aca8c3b 0x189e1dd87508c4b 0x68c1e983d71acd)))))) (q (q (q (q (q (w 0x18f620484248c67 0x119462783d30339 0x1a3c31f820e8c87 0xdea107c7070e12) (w 0x30bc2d2464d878e 0x139422046558b4e 0x19be28b8ac48cb3 0x2a742dc8e1d1561)) (q (w 0x5ac5c746718bb2 0x23445f480fb0ace 0x13542b046e989c6 0x2a62396c50f09ab) (w 0x3452397c4c7143a 0x6bc1a647338246 0x13941e2473b8532 0x102c2828f84878b))) (q (q (w 0x33406284cb0e6e 0x1d163d980d101aa 0x4c23a4cef706f1 0x11a4374475d8072) (w 0x1d960918ad68dd3 0x1db623881111285 0x1cda3b8c70d1365 0x193a3c0c0c701a6)) (q (w 0x1e0e2dd85b704f2 0x2b023c2c07b02e1 0x1c5466647878182 0x165c1298ab28f13) (w 0x92c569478b9bea 0x1e560e782ca8f1b 0x43232cc4770cb1 0x32f2086c51d0382)))) (q (q (q (w 0x12941c647af8a1e 0x1ec62b783710d32 0x2de42ca85d719f1 0x15bc1af81f10332) (w 0xb4c52d85968f6f 0x350420a830c8f73 0x1efe35a89548f7b 0x1f0674886291571)) (q (w 0x1f5e2b58e851851 0x1f6e65a8da10879 0x29e23f2ca631615 0x301c46847e7836a) (w 0x12f429f480588ea 0x21261b882049013 0xf3605283cd0135 0x1784428c6090b21))) (q (q (w 0x217634189bc90ab 0x117a45bc5290719 0x119245ec5b707aa 0x2a8a468c3d107aa) (w 0x138476d48d986e2 0x237e122834c89c3 0x14fc29d83b707d5 0x42e0dc810a87d7)) (q (w 0xc8e0b9832302f5 0x3442470c4111215 0x1c7c2ae450f8a1e 0x15bc2cf48e787da) (w 0x23b626e843a8b3f 0x10ea32cc0ed0cb1 0x2ec247cc41501ce 0x2e5c29f48fd8e2e))))) (q (q (q (q (w 0x6ac3f848ff8972 0x1fc613e823e8357 0x3ea482c3f7183d 0x394589490b8012) (w 0x388c47088050dd2 0x1582374c46f0e36 0x96c3f848e18a32 0x19ee180867d0cf6)) (q (w 0x17d47a682431905 0x1fc61bb8c7e8beb 0xc32486cacf18d5 0xfdc1c6490f817a) (w 0x16e402887489227 0x1462ec856f09ae 0xc3434c84a50d75 0x2456304873489af))) (q (q (w 0x33ec1bd491d862e 0x48c233491f987a 0x213c01e884c9287 0xde24a2c47108ee) (w 0x1c2a285cea50a16 0x233c46247bb8f76 0x1b7a462c3cb078e 0xcc2467c6e10cca)) (q (w 0x149c5c643318a2e 0x175c42449478c7e 0x25564c186f09093 0x1d924abc0650395) (w 0xddc23147658376 0x2506076894092df 0x32c246bc0f511ad 0x28fa4b8ccc512e2)))) (q (q (q (w 0x54459d497786b2 0x25f602381ca82a3 0x3b72485c00d1215 0x21c050498389ba) (w 0x271635a8c12933f 0xec24e9c35f1699 0x18241d849ed855a 0x1c3c60e49fb862e)) (q (w 0x351c13e897893fb 0x2ffa4ffc6af0e0e 0x10442358c8912e2 0x282638789fe92e3) (w 0x335a492c9251c09 0x9f43274a0f8242 0x15bc2ed87dc9457 0xac1d483608fbb))) (q (q (w 0xbf61da82fc946f 0x9c6180824d04e1 0xc064e386831e95 0x202a1dac4450261) (w 0xe04266444588ee 0x106c4b6438189a6 0x1336172873c8837 0x2adc269c27d05cd)) (q (w 0x35c42dd496d841a 0x295620c800d0ade 0x15bc25182d31a95 0x106420a868f0016) (w 0xb8452a85b894af 0xde252ac56f14ae 0x16e417383d1023a 0x1a64185800d0b76))))))) (q (q (q (w 0x295e2b782bb14aa 0x133407382d71405 0x15bc52a830d14ae 0xb6c0738a02899b) (w 0x8fc0f7859304b6 0x133415d856f041a 0x164c3058a2a94ab 0x1a6411f82d70dfe)) (q (w 0x2d405d896d05ce 0x16ec1e884cd0576 0x2d62b78a550b72 0x7bc2c9825b05b5) (w 0x8fc08c896c8177 0x15bc26680b50176 0x107457040b58576 0x182c1c582db047e))) (q (w 0x7c42c983791406 0x34cc2c844cd8012 0x26043038f2f119e 0x13c1ba896d0c9e) (w 0xaec10885bb0b72 0x2d4007856f1ac6 0x119f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,139102516093015),(8,1139537711398584407),(9,468400752277233669),(11,27808430148951556166459412),(14,3689754181594427990053),(15,544758906216522944908151144581),(30,66527433515093),(40,5192913424614001442187910292619424),(41,69823804943402543954854023),(43,7674732831760427630725),(47,22541666254865),(56,92369178460297),(57,131953274978448),(58,16979255381),(69,981896878684758151),(72,139104865656919),(75,549707644132965457773498335366),(76,1139536064345866327),(83,8412530502476195242009),(84,127006345150599),(85,10469253145),(86,468396903785209861),(90,1044962122512375955),(91,77380661375799829842083990),(92,1121523314164293729),(93,70126147164347284642439316),(94,117661972979867),(97,9445746397716005126289),(101,1823973793681547270),(109,3689740657049234284569),(110,414377896640176147),(112,104464745939091),(117,33853243727977340482306080),(120,707148164424147085),(131,1253416),(133,999920074092650643),(134,1013423726082072711),(149,1564844),(150,722988418703555085364703068164),(155,1085469776657350801),(160,9371648620262064889941),(161,3689731649850717667334),(162,17114587340),(167,75566055071188231870718099),(168,968376736168444051),(172,11342651444),(183,66800826099900788803485832),(190,9445872500154771898583),(193,508967238281003049),(195,567514580172357676),(199,8228238735114278961292),(202,69825095983126),(204,8707894651364685815941),(213,810727101253820445),(216,27203708975707366946603028),(219,2751701009),(229,7674566190327542120583),(238,77078356178957523586900142),(243,9408979015306290307229),(250,9445881516150052454590),(252,468430990323638319),(253,4464607518428148318249),(254,1013431976379195590),(255,238708374114566149),(258,8892375605650516467910),(259,1318974),(263,5192928280801130306443336580513926),(267,50583239565332),(268,1080967826297438376),(269,1148557009375387838),(270,1148550411231920273),(272,3837314625581896466439),(275,117108257235078),(276,140202431127709),(277,104465551376519),(278,76473745654668521815842913),(279,222109872562208),(281,8560320682276428357652),(282,10201341985),(283,123151745187864),(291,1384500),(295,8892371067959182630999),(298,71335183677961894102368397),(308,69217939963958634065576070),(309,3020234784),(310,8302021240249244057760),(312,12819341489),(313,594274089346039146732810502280),(314,591805464999363113123002499206),(317,1842018978516606982),(323,30226540096645993136242764),(324,12013584516),(327,139103052759068),(328,38386604690896831077466116),(336,8302025743848468381841),(342,131956429430928),(343,1148557009912176828),(347,3689691127350883926025),(348,68010194893606654997430422),(356,51682885181459),(364,968378385436033177),(378,62128917299217),(381,463922444504342535),(382,468430991934496847),(383,222109871972384),(384,563012079385419817),(385,1842001386330562566),(387,4868332964280174423327107244474504),(388,981889732597473426),(390,124258908332187),(391,14966907031),(395,1031444175731146949),(400,4612194985665198686249),(401,623988277361513036796581281932),(402,138551150149788),(404,1121523314164293758),(408,77078356133924276428005582),(409,1044961022799651021),(410,1153061708514320556),(417,77380587552798587014054061),(420,62128917037073),(437,896320791397974151),(446,1035947224662728838),(448,12839492374438441811996),(450,224306412503116),(457,4612235519711716900941),(465,391835709717291015),(470,139096341798996),(474,6198790635076284760084),(478,77380587498748243787415740),(479,38387453479846891496267846),(481,224854020571180),(482,1013428127954018461),(484,72544109497576526230200526),(486,7637744768020833730696),(501,101553901355201108105232400),(511,77380144848943670346965168),(512,30831076793430702073430092),(515,50583642480708),(519,25389360799404313821626372),(525,1017933924859789459),(536,9445746396616157954208),(539,8781690636507039613100),(546,123709622493208),(547,119860794851527),(548,9408884439714182652111),(554,7674552683927042113669),(556,574473999819390250738065793106),(558,3542202753600629358668),(573,136903761535072),(579,91263022112793),(581,1783494178089844768),(582,9664077865),(583,52232909922324),(584,1153061707440439475),(592,1148557008301646014),(593,75566202618122521378521275),(599,62125158670361),(601,85769490604057),(607,30528771529027800646492180),(610,9445872513898734067886),(614,2687555616513178453265207428078837161939583109),(616,76473708756679523212951740),(617,1076458179221831830),(618,77379554490088964776173728),(619,9372081020809457844379),(624,77380144799408472895103136),(627,1148557009375469789),(645,9408924972111030304974),(646,4649007398023202455628),(647,1013430327178879126),(663,633901772789628501372242722966),(667,972894631259168916),(675,9335043388883103547537),(694,1157565307067269232),(696,549493036112076819),(699,76472675441738631404036244),(701,3726688205987186515988),(702,4021863141561068068946),(703,131956831363177),(705,15053106167432971141196),(706,20605305822063862181305002000046735396),(707,299612925378856203508879925255),(708,118207835963539),(709,77380587629359780612186300),(711,37480722248663321169739820),(716,1139533859148005463),(718,4169459613798752854093),(719,1121523316177797284),(720,2751668241),(721,140202699579596),(725,1121528813870391512),(729,117112149426308),(737,572019281996062790),(743,631424986090479969307869380656),(744,616566985794377865346520776836),(761,1139543212379906212),(762,4686017992406457950253),(765,8302034751047588880529),(769,32946770778245046251143196),(770,1148557009174143191),(776,633898146676441616215547707565),(782,9335083949870273822884),(786,1148557009375502524),(787,28715308972093318854197292),(793,77077212323189069018562710),(794,6678405983748827086872),(795,38085258954455229361668140),(798,50583239294995),(801,549710667369788644338594611334),(806,126457864577158),(810,98531513050719486512644174),(812,1013427027301343385),(822,68007870329103000978653317),(823,1148541614467752086),(824,5050914272352038627562636304564390),(826,9445818463007429484711),(829,77380144830929270763659440),(832,9445881522748665733277),(840,31435797930627401569869830),(842,1148520720860758166),(854,222109871996960),(863,138548733771816),(867,3959857172),(871,572024229395554336),(876,76473007717346079250292900),(884,5132066196407398642239044331143320),(891,77380439978837199902269574),(916,62128916865053),(917,76473819383094722090934476),(918,77379554476576516559511712),(919,68725181227028),(920,8560320698775009263749),(921,140202162405542),(922,1085497268072390852),(923,222652312633348),(924,3318039),(925,7583506449),(926,7748447747163028619411),(927,885524789128048197636),(929,3318025),(930,8214690355266556165292223898001429),(931,7969880736940317376645),(932,77379554481079015601078406),(933,68725651152941),(934,623994323909329235074650570885),(935,5132024103121443089840328007811204),(936,3320765255823988736044),(937,1841985443277717510),(938,5132068672287477158941551637012628),(939,38386973864500975383027733),(940,4685909891720541315092),(941,563009334029361188),(942,175654130839355399),(943,75564874335436931207626906),(944,3219749),(945,3252517),(946,999917326320246929),(947,3350821),(948,68727664844845),(950,123709488152729),(951,98962824830996),(952,9408979025202364735701),(953,216057927548972),(954,1787960941393371154),(955,71335183677961894102401192),(956,213861052039244),(957,222105241501740),(958,990910679707459732),(960,1824004580007124998),(961,76775645027646455489872070),(962,56825896815999337094086801),(963,972894630654484501),(964,9408960997608910422173),(965,567044850418962585529831628948),(966,1031448572636569773),(967,572017632124248084),(968,3219781),(969,3252549),(970,11073396786),(971,3318085),(973,1013432522242138253),(974,3252551),(975,3318087),(977,222657145061452),(978,572024230469156911),(979,436900846605959197),(980,8117526762517664342163),(981,55528894341140),(982,3318097),(983,8302021240249378291847),(984,571997517086064444304044474523),(985,3318109),(987,623991603715482568025936396421),(988,75868544807525020297765020),(989,631424986754742959875395158170),(990,8338887690853832376467),(991,1148542164492001458),(992,4686036006805034360880),(994,9798991877),(996,468429891147571241),(998,125352446599209),(999,1955562061586669551620),(1001,238716071769702406),(1003,468430992873742368),(1004,136903762026592),(1005,8597155632980245651604),(1006,1139537714687090857),(1007,8892375605650314879142),(1008,77077839584557265688633541),(1010,563005484932964393),(1011,6509895697),(1012,9664602209),(1015,92368641335345),(1016,1040450275608535175),(1026,77380587629365827926139028),(1028,563003285104599072),(1055,633901773269419509667948331221),(1056,131404995559591),(1057,15089828488003660734473),(1059,138000454697110),(1060,1085494519158989007),(1064,8892375604550803497156),(1065,76473450461726243993059496),(1066,9187564042126802657476),(1069,1253428),(1070,68727060865075),(1103,1117018059497611305),(1111,184665178854596613),(1115,122610177990860),(1116,84122438606985),(1117,69827377741886),(1118,574474002033400409435856822470),(1119,68726255427661),(1120,29140078297108),(1121,46733204037657),(1122,77380661294731738014687439),(1123,1139532216055480524),(1124,222109872660593),(1125,1071984270166614182),(1126,572024230469492798),(1127,628950013075393512567519748228),(1128,1076479072627450006),(1129,15101321420),(1130,51682885394454),(1131,117108525670534),(1132,8523409190731657134287),(1133,1130524467246309524),(1134,238713322386694149),(1135,7315234848),(1136,9445746396616225120416),(1137,999917878962176153),(1138,6936791011218812985484),(1139,75264524615086170844102863),(1140,10268893316),(1141,29140413816857),(1142,8080646798916378140820),(1143,119858781192347),(1144,8744711522236567945300),(1145,495453140528439366),(1146,119305065365528),(1147,119305065463832),(1148,990910679572979859),(1149,140203706269883),(1150,77077913376038260135559344),(1151,563003285440143392),(1152,119307280056404),(1153,1148557009912398040),(1154,8892253977669620867212),(1155,119307280056406),(1156,1148505876245692558),(1157,810733705035423879),(1158,633902378322665666335762530401),(1159,1017931177758515355),(1160,1153061709319864508),(1161,1085487370991157393),(1162,1085494519158907076),(1163,999903581619495047),(1164,67103352950413652806238343),(1165,1085493417432424617),(1166,72846304058987637320040653),(1167,77077507502626044578029774),(1168,117108257234996),(1169,9445872508951536042172),(1170,9408965510004764786860),(1171,117110136283270),(1172,2109620692289712716710386317246500),(1173,1153060607123431581),(1174,9445872497403912134830),(1175,140202162692249),(1176,7969700589106596216967),(1177,121510330744989),(1178,10268082216),(1179,110621398517234025747824702),(1180,66498890031568349148127273),(1181,119307280253014),(1182,8855464059666629992472),(1183,47834460618772),(1184,68010047306115776165101704),(1185,122060220809414),(1186,68010084050982934709862452),(1187,1148557009375387855),(1188,139103053660317),(1189,46733808001044),(1190,9445881507353825247385),(1191,9445872513899069612189),(1192,8043753310768959438996),(1193,534855084593347409656545460358),(1194,110621398517234025747955790),(1195,7674566194725924208775),(1196,8892375605649039736918),(1197,8523849820),(1198,69827377766429),(1199,14967038078),(1200,136903425425432),(1201,55528894308372),(1202,117107988676660),(1203,86321931657350),(1204,628941247698974383220416757902),(1205,16106463264),(1206,8560329707621182726294),(1207,8523368657784918950023),(1208,1121518367771648213),(1209,201766424133708),(1210,33854018585810625662386222),(1211,1031446924644491461),(1212,1153061709319880926),(1213,31133160660864922755940356),(1214,7674741838959682355335),(1215,76171182117838041390874820),(1216,139100905971886),(1217,8080633258976881049740),(1218,7859114702455671259283),(1219,10134536324),(1220,8892344070006422151300),(1221,4612194984565888819236),(1222,572010484829143110),(1223,139102919516317),(1224,139100905914525),(1225,463926291520200745),(1226,77380587629366377950445736),(1227,99516339626118),(1228,137454121795771),(1229,8523309088),(1230,125355600289812),(1231,7674638256168252833927),(1232,508962286787174438),(1233,69827377856604),(1234,1139534965237235890),(1235,53332018634781),(1236,38387896282777701094899756),(1237,572010485164728345),(1238,68727664812117),(1239,9445818464106941382829),(1240,77379554490082911354568737),(1241,1153058409375523029),(1242,6510067737),(1243,12818587673),(1244,8117553784115428565140),(1245,113260906021007),(1246,68727664943205),(1247,140204578291884),(1248,508963935249285128),(1249,11275214897),(1250,77380661375804228358594766),(1251,68727664943149),(1252,75868175800576053846638739),(1253,9445818464106941382688),(1254,120411020517526),(1255,508960090515308561),(1256,810733700538114069),(1257,8449599695888791535749),(1258,130300517498972),(1259,50583239548948),(1260,218254266122244),(1261,113263389155483),(1262,53327991832584),(1263,1144052860663316653),(1264,633902377437140877206640754848),(1265,131956697178221),(1266,2039860),(1267,436871705521209361),(1268,116562259910788),(1269,1017933926738911410),(1270,594282553745472044725884289164),(1271,8191340761509778399382),(1272,9445872501254350430382),(1273,69827377766485),(1274,563017029805252677),(1275,15503515688),(1276,68725651185700),(1277,4888627757517009094939016997478540),(1278,1148557009375371469),(1279,1153061709319749852),(1280,125350030385157),(1281,8560320698774942154901),(1282,14295474323),(1283,414377898519330841),(1284,1148557009375445212),(1285,68726724927508),(1286,563000536660877337),(1287,999917328870793351),(1288,563003285439946777),(1289,217707194990636),(1290,563009333559468052),(1291,563009334029361220),(1292,217709342736460),(1293,103915996954781),(1294,8389361747),(1295,68725986992196),(1296,29139004497928),(1297,139103053717710),(1298,69825297104947),(1299,626466576951970530033482834068),(1300,71335183677961896854233301),(1301,1144046262788145343),(1302,116561924366501),(1303,851279296895164548),(1304,85772108210197),(1305,382835108740366361),(1306,756695457309204614),(1307,14228693133),(1308,71333560125763489279221905),(1309,1475820599486753849348),(1310,79172421296209),(1311,14967038156),(1312,9335178527112722497693),(1313,9335097462319832473764),(1314,6509953049),(1315,62128916865049),(1316,83570467807273),(1317,684602674402205737),(1318,140204511707358),(1319,7583637536),(1320,68725651447828),(1321,122060220833945),(1324,108312969494662),(1326,1085487370991141009),(1328,62870636653085369849487502),(1329,8389361715),(1330,68725651185684),(1331,77380144848951916751347888),(1332,72845455256526777146785932),(1333,8449599696438547423365),(1335,8301953676907440742550),(1336,46732801359901),(1337,137454121820307),(1338,33854018585804027250196524),(1339,68725987065885),(1341,684593878107979829),(1342,67625669918740),(1343,5111761501465225093726588064071848),(1344,39216871107069651019518920144064970920),(1345,68010194893611054185111712),(1346,141304358969440),(1347,3221463065),(1348,69827377668125),(1349,77380661420846272550281435),(1352,1148550411634647206),(1353,1148531716178313370),(1354,8892267488468502978696),(1355,572024230469492830),(1357,1044962122512515238),(1358,1121523316177813670),(1359,66497856833787026402869393),(1360,77077544414117043620905126),(1362,1013430327178879174),(1363,118761685827731),(1364,14429642884),(1365,79167588868105),(1366,1153061709118447806),(1367,495453140528439334),(1368,1144046262788087982),(1370,38387490413869084560539692),(1371,1071984270167023791),(1372,69827377872990),(1373,77380144799411771631329440),(1374,77380144799408473029337248),(1375,77379554463061318959366301),(1377,1071953480082833553),(1380,126451958226985),(1381,9445872513900143747260),(1382,1044962122310688903),(1384,1067447680156934276),(1386,1080989263015518249),(1387,8191129075834416185489),(1388,17114325164),(1389,4685981960860727042096),(1391,131951059410985),(1393,8389353557),(1394,1080961229026295973),(1398,633901773121827541580049457358),(1399,69827377872958),(1400,9445881516150320775340),(1401,37783101318059662709923844),(1402,131949516365865),(1403,9445881516150925017260),(1404,1130533264211607716),(1408,125352446664809),(1410,42540427933789595742189732397735125202),(1411,4612176966318283071541),(1412,77380144799411771899764896),(1413,55528894382121),(1414,9445872506201682968733),(1416,563012082606710825),(1417,6641530511650326749316),(1420,508960089911697440),(1421,46733808017428),(1424,9445872513899338244253),(1426,1837530776884428881),(1427,76473450434700800018735264),(1428,123315119582654135588864081),(1431,1130522268155822230),(1433,387322213545590788),(1434,567488191557648428),(1435,1148517422460141725),(1438,118209647976595),(1440,123315119582646988293447712),(1442,572010485097603104),(1443,314473645795058552064851673120),(1444,4501460462632102674469),(1446,990910129817288852),(1447,855781797614968982),(1448,25389360799403214108672004),(1449,108313439338637),(1450,8523595835),(1451,126455112474729),(1454,9445881522749269713084),(1455,8191138089630942077078),(1457,34155991781788153232621605),(1458,77077544427643235665805481),(1459,69827377897573),(1460,631425591586668718407550746814),(1461,1148557008704381135),(1462,564567156693471044646867304605),(1463,8389361723),(1464,69827176046639),(1466,3837377657284981891077),(1467,4501496501875354517541),(1468,103366241058964),(1471,140754603188446),(1472,307043285734533586578026397724),(1474,8117535783463230546077),(1476,8523825199),(1480,1564704),(1485,468430992672219143),(1487,382828510462550021),(1490,76473819441648114920554656),(1493,140754603188439),(1495,118210252128422),(1497,486445941273698372),(1498,999917878961922198),(1500,1139547611097522392),(1505,4685909891720541315093),(1506,1148557009375445173),(1507,8892262985418631422092),(1509,1148557009375428796),(1510,1837521980522930254),(1511,33853944789827131569438764),(1512,32946549363266367393218604),(1513,222105241526313),(1515,69822142816288),(1516,1085495069049110703),(1517,1148557009375109293),(1518,1148548762098712766),(1519,999917329072046230),(1521,38386863166017186210103340),(1522,633901773527669425848832401568),(1523,8855121781695761948708),(1525,8412688192243149996164),(1530,77380661366798129219485894),(1531,1153061708514443436),(1532,1824027674583752780),(1534,1004420928631717972),(1535,1121517267924459668),(1536,1121514510957051925),(1537,563003286044188704),(1538,1148557009912430780),(1540,131947905228825),(1541,563003284902903825),(1542,4624854909797813294788254985568404),(1543,72845455265533976401526924),(1547,125906900656293),(1548,8523395679932774531204),(1549,66498484090639526938181777),(1551,8892267488468502978700),(1552,77380661380312226703474879),(1553,6493974569610130817159),(1560,33853944789819434383802372),(1564,7674638256168252850309),(1565,3020103697),(1568,9408961004756541432034),(1569,131407076188294),(1570,1013431426489106636),(1571,123709890928846),(1572,33853944789819433645621292),(1574,53332622876701),(1576,68010157747887788702957702),(1577,572025879736934494),(1580,9445872513900143747292),(1581,86322065752196),(1582,4665489063924366846413394807013524),(1583,8560320698775009042565),(1584,689131017068421252),(1585,69521204589670402033369222),(1586,3689691126247949647876),(1587,62870636653085369849487496),(1588,8892375604550803300525),(1589,9187550532977523703905),(1591,1121526065091354820),(1592,10134634628),(1593,1237124),(1594,972895731307823254),(1595,1121523316177813639),(1598,9445872506202488479932),(1599,972895731307823239),(1600,572019282331631663),(1602,68725651120160),(1603,1126026915805282482),(1604,990910679573217413),(1605,53327991848980),(1609,1148550412104376542),(1610,3763397025106856566790),(1611,8301967182757513920662),(1612,9445881521099398504670),(1613,8302034753247350358097),(1614,9445881516150522241214),(1616,1067452079008948356),(1617,83572547723273),(1618,1153061708313141438),(1619,1153061708514320574),(1620,9335178530960543547549),(1621,9445872502353861918877),(1623,972895731106570390),(1624,1121518367436087446),(1625,1121520016703504534),(1626,972894631594926228),(1627,53330475032593),(1628,1153058409979633880),(1629,1153058409308528856),(1630,999917878962176135),(1631,1080994217999245484),(1632,8302007728900203028615),(1633,999917878962151559),(1635,1040453574143393927),(1636,1121528813937500375),(1637,9335137996365948010660),(1641,1139543212782297220),(1642,9999654962),(1644,986407079945396372),(1646,1130525566757953671),(1647,4160987161),(1648,9445881507354093682848),(1650,990910679572709523),(1651,77380144857966262831538351),(1652,138554573168781),(1653,1040457421158686884),(1659,8302034751047790600349),(1660,1135039063399170237),(1662,508967238012370985),(1663,9187469458837173674137),(1664,72845344589573134576918664),(1666,1062977070777794597),(1668,6509953053),(1669,6510067741),(1670,69521425955105635693084806),(1671,97867676172351),(1674,140199679279254),(1675,7584096273),(1676,9335137994716412084412),(1677,1148557009375502556),(1678,126457663250599),(1680,1148557009039925461),(1681,12012920852),(1682,426008),(1683,98967322140813),(1684,9408924944619749482641),(1685,8301958157414907936913),(1686,1144046262788145329),(1688,47834460635158),(1690,1153058409375604949),(1692,88859885128367218314510342),(1693,127008962560169),(1694,1842018980395655174),(1696,959366236768223379),(1698,1148557009174143166),(1699,9445872513898734149806),(1700,549711270947254737214635131022),(1702,1013431976379072665),(1703,8449626711987856973988),(1704,8254824484),(1705,131957436235919),(1707,1148541614467629209),(1711,436871705521192977),(1712,8449563661043385147557),(1713,9335097462319832539309),(1714,126451958227045),(1716,1130525566757953686),(1717,572025879535558743),(1718,563003285574426644),(1719,1044962122311188615),(1721,8560329705974331154566),(1722,1148554810352263394),(1725,1130524467044843668),(1726,9445746396616225054880),(1730,9335047913376136339613),(1731,9445872508950931800237),(1732,9335137996365679403184),(1733,1139534415213011092),(1734,572010485164728352),(1736,454892702778163205),(1737,3837386660635610390535),(1738,1148557009174143198),(1739,77379554490089513927573649),(1740,1153060606586691772),(1741,121510263562405),(1742,47833453633555),(1743,5192910944804581875748044407046296),(1745,1148557008368713906),(1747,139103322218702),(1748,138550612819992),(1750,954862087519248519),(1751,9663946777),(1752,68726725288021),(1753,4169432590551519699012),(1754,549711270910478341008260219022),(1755,563017029335531597),(1756,7305658334849832984711),(1757,131956697145449),(1759,9482775003198496850098),(1760,1148555359436914863),(1761,131947905556497),(1763,9335178530961348853917),(1764,9408852905719624155286),(1765,77380144799411770892746909),(1766,1139534415213011140),(1767,69827377741871),(1770,38386900045993434027507756),(1771,123709689569425),(1772,3763586205431351590988),(1773,1022438075987951764),(1774,53332622811168),(1775,1139547611097530584),(1776,37783101318059662709833774),(1779,130857387729065),(1781,2140029502325107515398),(1782,122060287959187),(1783,454892702778335252),(1784,1153060608667254963),(1785,7822122094977765023765),(1786,8744747577974843482260),(1789,103915929854108),(1790,123709890871453),(1792,508966138500735024),(1793,68725181423645),(1794,1148555359906676908),(1795,8744770122914773704864),(1796,8117526774614708363397),(1798,6678523090535292575892),(1799,1071984270166999175),(1800,3763541157889266212870),(1801,572025879736934462),(1802,140204511453359),(1804,116561924366485),(1805,67103426624814251550908551),(1806,1148554809748234456),(1807,77379554490085665703985309),(1808,9187491977934352736390),(1809,1139534415213011077),(1811,31131795439656287464644612),(1812,77078245372382394145046678),(1813,801731995083415572),(1814,53330475089945),(1815,30225285519868054475153412),(1816,68726725238869),(1817,140754603163873),(1818,623994323909329235074583462020),(1819,34156250045217882449068076),(1820,8523849836),(1821,2576175538225075449395465706487852),(1824,126457663250575),(1826,3959857188),(1827,572024229798355023),(1828,68725584339012),(1830,76473265944723366846775390),(1832,46733808017433),(1833,8523726907),(1834,508966138500743209),(1835,7583809577),(1837,15053106176229332729888),(1838,1842020078028251140),(1839,8389492795),(1840,702640708921819161),(1842,117661570228375),(1844,108307734503444),(1845,631425591586668723356292612286),(1847,4612172453921019043890),(1848,123709958054101),(1849,222109872152620),(1850,21104030036377521739939954747970674732),(1851,67102983902946036691419280),(1853,563017029469773901),(1854,4161085457),(1855,29140078370836),(1856,554003234286264358),(1857,4685981958661636603942),(1858,468430992672546863),(1859,945842243478126739),(1861,572019281391763503),(1862,3556933651),(1863,9408915964910768808070),(1864,508963938873499696),(1865,17114833121),(1866,62126567923729),(1867,631424986754742959875395158166),(1868,77077507516114300250071190),(1870,7305658333200229924999),(1872,123616465476733266517180420),(1873,382835107867820037),(1874,1148550411634647238),(1875,126459139006569),(1877,9335178533710127866013),(1878,6567788573550718205980),(1880,572025877991931983),(1881,123710025187532),(1882,1139541013222342862),(1884,9445872513899338105005),(1885,8855247886883912065045),(1886,3837386691973973352455),(1888,810733705034899477),(1889,9445746397716005126301),(1890,1035923583082487951),(1891,119860458823823),(1894,85768417222709),(1895,88520954478620),(1898,97868280283286),(1899,76775645023141753129345174),(1903,4169459613798484017169),(1905,1148557009375387829),(1906,8892375605646690926742),(1907,1085491219885859022),(1908,132506252427473),(1910,141304224751712),(1913,1139532216391024797),(1916,117661570228367),(1917,1153061709319626942),(1918,15053115173532311601228),(1920,8412724196295184293984),(1921,131952670613609),(1922,77077581330138582339649705),(1923,8412471985919958523928),(1924,8855473075661977755750),(1927,9445872508950931685533),(1929,46732801245209),(1932,2039832),(1933,1148557009375174813),(1934,1121519467081941204),(1939,5192893616968946859784893688610984),(1940,1008892084880678937),(1941,71335183677961894102442152),(1944,9335174030110769184956),(1945,999893686014886030),(1947,1139529467276009619),(1949,136894902345749),(1951,127005539819670),(1953,38387564205351728073662512),(1954,1148545463832322223),(1955,77078245453459833968918681),(1956,71334740861516989099909265),(1957,29140413947945),(1962,138001461330070),(1963,131406002446487),(1965,85772108308513),(1966,65287897906426778783719557),(1967,1148554809681158351),(1969,125355600846953),(1970,8486511172590022500448),(1971,1080956277666685031),(1979,29139474219027),(1980,14905541203348167139348),(1984,391830761445163027),(1987,1139547610493493461),(1989,70126147164368727669645445),(1993,1564720),(1994,16980279383),(1995,66498779238544706290983045),(1998,8191286718314249896081),(1999,8301967182756507205777),(2001,9335083949870810767524),(2002,97867676172320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751729 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x220252acd6b10c5 0x1a9452a8871135a 0x9d455b4a5590de 0x280c16d8981041a) (w 0x15bc467800903e2 0x1d5c3ac42758576 0x222c44b85011b52 0x295413a88b510fa)) (q (w 0x187c18a823e8eaf 0x280c1ae80bb05b6 0x7c426685950b26 0x16dc55b8211001e) (w 0x2d415d856f0b72 0x2f44c0875e899b 0x368c357864715b2 0xaec2b78d6304ea))) (q (q (w 0x35842c94275899a 0x10741c4861f12fe 0xaec2b789bf0d32 0x133431c8275016a) (w 0x7bc50180ba8ebf 0x1572467c2bb0ade 0xd842c886650cce 0x107424e84970712)) (q (w 0x12043ab830b0d32 0x2ac417682eb05ce 0x15bc10885bb009e 0x133431080b50576) (w 0x1d7c11f80b5001e 0x125c2ae4a55919e 0x199c34c838d093a 0x187c182863b0cca)))) (q (q (q (w 0xd7416d87570902 0x16542c98a0305da 0x1d7c52a82eb03e2 0x188415d856f047e) (w 0x9d64678275099a 0x19244b68e650b75 0xaec2b78275041a 0x21441c64275899a)) (q (w 0xc2c34c8413062e 0x16d41bc804f05ce 0x2f64634823f0576 0x127631d82750ade) (w 0x3a266c731001d 0x1336266875783e2 0x12742dd875f8422 0x127613a856f016a))) (q (q (w 0x2d42b7875f0b71 0x10bc2ca475f84ea 0x2b6434c81ef0176 0x25b41738ab10dfe) (w 0x133410885bb009e 0x9d405a82bb0ade 0x2ee3af849d0ebe 0x9d62b780b50999)) (q (w 0x187a217c3771add 0x164c1c683150c76 0xbc52c835d05b6 0x165224ec56f001e) (w 0x8fc4f5849d0eae 0x16ec2db820d119e 0x10bc13a80b50576 0x187a24ec56f0176))))) (q (q (q (q (w 0x1a6410687df0da6 0xe344f58417047e 0x164c501835d05b6 0x233c00781f10b2a) (w 0x10bc13a80b50576 0x2ec24e83710ade 0x184c56c86ba816b 0x2ee1c4830b0c2e)) (q (w 0x162213acc170b2d 0x175c434449d85ae 0x105c4d246d3816a 0xe341ae861c8eaf) (w 0x2e04203461d83e2 0x38b4748845d0352 0x21bc14b86f10696 0x9d41a7880b1072))) (q (q (w 0xe3c309832b0d46 0xbac17386991b46 0x3c08e8419071a 0x15bc35e87570c3a) (w 0x16c42ed85c10576 0x110c1b88377016a 0x7bc70642758da6 0x1a640a686bb15b2)) (q (w 0x1064071873d05ce 0x53615d856f023a 0xc64203c12b175d 0x3c0f880f305b6) (w 0x2d42d882bb029a 0x206a0a6c38906ee 0x17bc0d3812f0d86 0xed4405473d8182)))) (q (q (q (w 0x304010873d04e6 0x33a430b83a105b6 0xd7435185970f72 0x116c007869903e2) (w 0x15bc1738101023a 0x16c42eb85db0576 0x9d40a68377016a 0x53430b812a829b)) (q (w 0x7c41ae8596876b 0xaec1718d148e7b 0x106434c830b0d76 0x15bc1da873d001e) (w 0xddc05a85b10576 0x5360a682750712 0x38aa1daccf90b2d 0xc6440588231462))) (q (q (w 0xb6c5d7812b0576 0x15bc0f88597005e 0x1cf605a85b10576 0x10643d8849d0b2d) (w 0x15bc39e800f06c2 0x12760a683770576 0x1a6435186c310d9 0x12742f7838d082e)) (q (w 0xdc415d856f029a 0x536175885f04ea 0x21ac13ac03d10c1 0xb4c18e83b4893b) (w 0x17642e0849c876b 0x53642f814d016a 0x127605a85d910d5 0x4ac173804f130d)))))) (q (q (q (q (q (w 0x1cf615d81f103de 0x11040d081c30905 0x1edc1da86d902a6 0x1cc08c800f06be) (w 0xe1c1c583d30502 0xb4c187804f06f2 0x8f419c82e705aa 0x176c2ec82bb0ade)) (q (w 0x16c4175814d0b5a 0x261a187c0b50bae 0x13c1bc83870f6e 0x53415d82e705aa) (w 0x2d418789810b62 0x201c66f881e85ab 0xb541958345052e 0xbac2ed830f1436))) (q (q (w 0x270a16ac6d3016a 0xc3e36980b50bb6 0x13942a8808504e5 0x28d42418be7087e) (w 0x1edc0e7858d03de 0xe1c1e382db0fb6 0x113c1bc89270806 0x176415d8101009e)) (q (w 0x170441c800706ca 0x175c0a682d505d6 0xb9a042c0b50bb6 0x16c415d80851f26) (w 0x1764435830f016a 0xe32042c861016a 0x66424c82738756 0x1cf42cb42d593a6)))) (q (q (q (w 0xb9c3d883590176 0xb54007811d1a82 0xdc420889270d32 0x16c40a6808506ee) (w 0x21605a82bb0ade 0x10fc276852b0d75 0x22dc252841106b2 0x35043de8467094a)) (q (w 0x104434c8085023a 0x33e205dc56f0576 0x66416d86d10756 0x28aa0a6c9d303e2) (w 0x16fc17383d50dfa 0xb56092821108ce 0x2ea0a6c0f90299 0xb540a6800f01ce))) (q (q (w 0xaec2b784110d32 0x2ee04280b50bae 0x5360f7831b05b5 0x8fc21b820d09a5) (w 0x1fb216ac0850576 0x202c1a6873b0352 0x1b14456430f8fde 0x154c2aa80a5061e)) (q (w 0x1ff21dac7270952 0x111418788450b42 0x23e42ab855b014a 0x14b43848727076a) (w 0x165c18b833d0c8a 0xc64126825900de 0xb6c17586bb04b6 0x129416a81ef029a))))) (q (q (q (q (w 0x175c15d8d410f7a 0x2c05a85db0bb2 0x29cc35180e7001a 0x2a8212cc1190ade) (w 0xe2c327430f8d6e 0x1ad43f043b58d76 0x3c10885bf076a 0xc6412d87b90332)) (q (w 0x8e411d81ef05b6 0x2d42eb82bb0ade 0x31c212dc259010a 0xb5435d83890f6e) (w 0x15bc15d869904b2 0x11160f88c708807 0xc1418582db05ce 0x964042830f0806))) (q (q (w 0xc2e2b782bb0d32 0x84421b830504d1 0x2d412d830b0b5e 0xaec34c8259010a) (w 0x13b421f425b8ade 0x8fc3248317071a 0x1ac4359814d086e 0xaec34c808504b6)) (q (w 0x6f470f425b8ade 0xe842208483031e 0x1c8467c8ce909de 0x3e8c1c64269864e) (w 0xc5c169859704d2 0x13b437042698826 0x9a422282da8617 0x8fc323864905d6)))) (q (q (q (w 0xaec2b7843705aa 0x21405a85d70bb2 0x96e12d82590176 0xd1c13582851669) (w 0x9a641181a9150e 0xd1c14582931669 0x211440f81a9150e 0x17bc4368e3904d2)) (q (w 0x15bc16d85970626 0x9a6003835905f2 0xbe641e89c1110d 0x9a440389c1102d) (w 0x15417381f705f2 0x176c0f883af0066 0x2a400781990176 0x15bc2eb82590576))) (q (q (w 0xbe605a85c106b2 0x2a2187c1ef1a9d 0x16fc193c64f15b2 0x2d42eb82bb0422) (w 0x96c11e8387010a 0x100e2b78359061e 0x60e4038183102d 0x9a409981a9104d)) (q (w 0xb942df86210306 0xcc17c80550202 0xebc24e812b0626 0x7c40cc82db0bde) (w 0x96c201800f05d6 0x175c2ed85c10576 0x96405d8085016a 0x60e2b78359061e))))))) (q (q (q (q (q (q (w 0x9a615d823d064d 0x16fc134811f05a9 0x60c07c800f0422 0x96404280b50bae) (w 0x15bc1ac830f070e 0x9a656c8a2a8307 0xbe61c687bf1455 0xc9e4378aef10d9)) (q (w 0xc9c201c00710c1 0xcac17c8645093a 0x18840c185d70576 0x2142b782110b7e) (w 0xaec05480b50176 0x185418a825a8177 0x7c40cc87b705b6 0x60c05d800f01f2))) (q (q (w 0x2ee12c82bb0ade 0xc342528dc90d75 0x2a9c2c48699090a 0x9a417341838832) (w 0x1540fb80530b7e 0x7bc112821f001e 0xaec2b781cf03e2 0x21405a85d70b82)) (q (w 0xc4c18c82d480a7 0x48c15d805305b6 0xbac4058a871046 0x170401e8861052e) (w 0xbac0c14053816a 0x15bc4308053023a 0x2ec04285d90576 0x2d42e0803d0da6)))) (q (q (q (w 0x217c05a85db1072 0x345443740538176 0xb9c310832b15de 0x3cc00782110b7e) (w 0x202c543882301c6 0x20e414b82bb10da 0x176c36980850ade 0x14e02982eb016a)) (q (w 0xf408ec12310c1 0x2d42e0805310be 0x2d42ec886b0176 0x4767ca811c80a7) (w 0x60e42f807510c1 0x66641d80751079 0x47602980bb0239 0xe3418d8d99061d))) (q (q (w 0x1acc2a2851505aa 0x2a9c34c8467090a 0xbac0c187570832 0x176404280bb023a) (w 0x15bc15d8053016a 0x16fc51582e684b3 0x1d5c30e800f0422 0x21405d811d0306)) (q (w 0xaec02980b50bae 0x1b8212dc2590ade 0x4aa134c6dd0a9e 0xb9c4c082690c2a) (w 0x1a3c15d85af0c92 0x96c28a846508ce 0x2ec029811d0306 0x88a16ac0b5010a))))) (q (q (q (q (w 0x27a17ccca315be 0x20e2186c08f07de 0x9c010830d05f2 0x7c430a82db0556) (w 0x8444c0800f04d2 0xb542df81f7041a 0x145423384650d1e 0x2ec08e82eb0306)) (q (w 0x17042eb85db010a 0x15bc15d8053016a 0xb6a013c25b04b2 0x3c27a81f1132e) (w 0x8341088981098a 0x121459788d10b7e 0x96c1c380270e4a 0x47417581830eae))) (q (q (w 0x175c2ec80850176 0x15bc15d8053016a 0x1c04173402784b2 0x187400782110b7e) (w 0x4740c187570a4e 0xaec02980850176 0x96e01382590ade 0x2b6430e80fd0299)) (q (w 0x12845b58711129e 0x1abc12d8465090a 0x60c3ab8259004e 0x2ec029811d05d6) (w 0xaec05a85d9010a 0x28bc36c40278ade 0x1bec4ff86dd074a 0x14e30986af0e02)))) (q (q (q (w 0x10747d18a2f0615 0x1f7402985bf06ee 0x15bc6d182e715b2 0x184c3578211004e) (w 0x9a4185847c810b 0x11f41d281dc816b 0x2d45178fa30b2e 0x1f7402985b90bb2)) (q (w 0x9c2b7833b15b2 0x11f205dc6130d5e 0x3e8c2ec85ad1a8a 0x3f6309856f0b26) (w 0x47635782af0169 0x474517825316c9 0x15bc1bb80bb01fa 0x2ee3098211004e))) (q (q (w 0x1b7405a86f908cd 0x1be40cf40b58d5e 0x165c0a983a50db6 0x4ec05a8a2f063e) (w 0x16fc550805305ee 0xb0405d8d3b153a 0x9c2b780850d2e 0xe3430986af0422)) (q (w 0x1204690848280a7 0x13c0898125153a 0xe34108861300a6 0x21619e849080a7) (w 0x9c1088a9d05ed 0x293c41b40b59a76 0xb9a05dc2cb10ae 0x208207ec6990dfe)))))) (q (q (q (q (q (w 0x4f474e82cb0356 0x3f415882110176 0x16fc1c6842b09de 0x36e4156411d8422) (w 0x2d423b811d0762 0xc5c2cb81cf1a4e 0x15bc69d838d004e 0x2d6007811f0422)) (q (w 0x4761088a9d10d5 0x294400d80c918c9 0xf448384b9143e 0x21b4425838f006a) (w 0x16ec17b85c10ae6 0x84469d8a9d0ade 0x47442f8027001e 0x3c029838d016a))) (q (q (w 0xb9c08982f68037 0x185c11f8ad90582 0x2a742df86470036 0x844013856f1a76) (w 0x164200dc00f071a 0x1a5411f40b5862e 0x33ac7a281e90227 0xc5c17b811d8bb6)) (q (w 0xddc02780270902 0x21407e413d8422 0x1c542ec8c41083a 0x8442b7813d08ea) (w 0x3c00d804f06ee 0x167c6508c6e810b 0xbc40d5c317027b 0x9c042848308fe)))) (q (q (q (w 0x216007801b06ee 0x7760a9813b1211 0x774277830713d9 0x7cc125823b0c2e) (w 0x11c1c680271a4e 0x3c00d804b009e 0x7760428477062e 0x16b456c8f551cd5)) (q (w 0x7742cb85950c2e 0x15bc18b847908ee 0x13c029838d0422 0x14e042800f0036) (w 0x20c20eecf0310d5 0x96643d885914e2 0x5ec12c82cb1289 0x9541d281cf145e))) (q (q (w 0x8fc30b85910b26 0x9c2b782b10582 0x221c72b883c84ab 0x4e412a8d1484b3) (w 0xe341088f450276 0xddc029847d009e 0x6c04282f303ba 0x395c43c4139801e)) (q (w 0x1514382413b9076 0x96212acf550e16 0x774435813b007a 0x4e42d682550656) (w 0xddc108805308fa 0x6c04282f3009e 0x6e04282ef001e 0x213442c803d109d))))) (q (q (q (q (w 0xcf428f8db480a7 0x24240d380ba8273 0x24c406082ce8177 0x345415880bb11de) (w 0x14c108804b008e 0x73c1bb82f303ba 0x2d402782ef004e 0xe3400d86170ade)) (q (w 0xe3430b8593001e 0x8447a281130ade 0x3fa029c00f009e 0x1f41d783a91502) (w 0x15242a1813f013a 0x27a404e40b58a96 0x3e8c0df8597146e 0x1cc05a87270c26))) (q (q (w 0x1a5c160823f0502 0x3d54173870b0e0a 0x9c2b781f315b2 0x12c023801b071a) (w 0x84402782ef05e6 0x27602985ad001e 0x2d643d80751111 0x4fc0d38adf0699)) (q (w 0x93405dc0ff013e 0xea40cc84d11482 0x8e41ac839d074a 0xe7c05d41138c2e) (w 0xc2c370819909e6 0x165c3c68a2f1a4e 0x9c2b787110226 0x12c02383770036)))) (q (q (q (w 0x27430b82f305de 0x8447aa8705071a 0x14c2d6800f009e 0x2ec09c87268177) (w 0xbcc0258f550e0a 0x14c2d68211009e 0xcf4007809d0476 0x9c09e82f680a7)) (q (w 0x101453d884a813b 0x284444040bb90be 0x21c4427880f1116 0x176470e870d0176) (w 0xd3c01382f71976 0x3c1bb801b013a 0x13bc485409d80a6 0x2ee34b85370872))) (q (q (w 0x2b6417b861718dd 0x27418b80bb05ce 0x6c1c68211004e 0x6e029800f009e) (w 0x3c12029c3170239 0xe9c160859303d2 0x176c2b7811d01fa 0x6c029841d1bce)) (q (w 0xe341088377009e 0xea4637401b801e 0x12244ba4053875e 0x1bbc13386570782) (w 0x1b0c1cd83450de2 0x2f4204ec95b0d4a 0xd341a386c904ca 0x17ca089cc8516de)))))))) (q (q (q (q (q (q (q (w 0x47630387351b36 0x1b0c49b839b12e5 0x1b1424486a512b6 0x2bbc45d83c10d4a) (w 0x4ee2878dd68273 0x3c2209ec1490341 0x13c1be41499ece 0x93628c8e708333)) (q (w 0x3e7a0a8c2c502a1 0x1c6c2c542558386 0x8162eb820484b3 0x201212dc4170f5d) (w 0x149c46242698e36 0xb1623b8940855f 0x18ca16ac4db107d 0xdc445e42eb8a5a))) (q (q (w 0x9c6138867a85f3 0x19c2183c1bb15ad 0x3147bb430d8ade 0xc566578c5c8627) (w 0x161a193c02f0e8d 0xadc698437d8b8a 0x101421283970262 0x39a411942b7927e)) (q (w 0xf42e080d50467 0xf42e082328753 0x27e42f78d048467 0xebe1a784210d92) (w 0xf0638b86b51515 0x109626c85131d85 0x27436185ff1ce5 0x15f44d1442b8d4a)))) (q (q (q (w 0xd4c49f4437850e 0x11160828e5d04f6 0x1a344df826f0b71 0xf0477489ae88fb) (w 0x124638b85c10c72 0x144411882e10e0d 0xd841c680250d6a 0x7a433e83ed07e6)) (q (w 0x3a9c152860b1236 0x1c5c2e0849116ae 0xf420f8ad90923 0x124428f871715e2) (w 0x6a248c03d083e 0x34ec6b9800d0012 0x15fc1c483870ade 0x124434d81dd1b76))) (q (q (w 0x1266221803d0b82 0x15bc6b980091c69 0x7746dd857f0932 0x1d420f84430922) (w 0x124601e85c10d36 0x35ca24ccdd90d15 0x15bc0ee85c10886 0xf434d857f1b76)) (q (w 0xac408f8ed6893b 0x82422c85050932 0x1a9473d8eb1093a 0x21b443785730b36) (w 0x1d40ee8dbb0afe 0xf42e084050d36 0x127603a886c83bb 0x21b2252c0271095))))) (q (q (q (q (w 0x131625280750466 0x34f43f18efd12a9 0x39ec75884a5098a 0x77432984050d4a) (w 0x21b401a859b0922 0x1316248886f00ea 0x3d8c01a8d3d02b1 0x15d42b889d882b3)) (q (w 0x202c0ac893f1402 0x28641c28d31088a 0x3ac428288651c22 0x8243528e7b08b2) (w 0x13147b1886d10de 0x17042028075006a 0x5662cd8491007a 0x38444ec80b11a61))) (q (q (w 0x10ac43244459432 0x1a9473d859b0f46 0x1d44368eb115c6 0x10ae248886f080a) (w 0x2d7a085c10b0f89 0x18040878bd90482 0x1f444118ecf1c72 0x10043bc84c709f2)) (q (w 0x1a947588e7b050e 0x14c44378ae31016 0x194c01e85c1080a 0x15cc2cd849103ba) (w 0x12920eec42b0ade 0x77408282b701aa 0x162158573000a 0xe1413d82330949)))) (q (q (q (w 0x2b8c3528eb11cf6 0x10ac248840510de 0x42c41141dd800a 0x12a426384f9088a) (w 0x39ec21b84010932 0x2b8c40586a51d62 0xf400281dd10de 0x5642cd8491080a)) (q (w 0x1d4436842b0ae6 0xba41d4884a800b 0x1d44368ea716ae 0x2d5a085c03d000a) (w 0x202c01e800505de 0x264c44840058216 0x1224362410b911e 0x1d443a41598d4e))) (q (q (w 0xc740bd41dd9106 0x11d43c4423389d6 0x145c65e427b89ca 0xade38e8c7c850f) (w 0x3322072c0e519c9 0x1ad40fa42e98bc2 0x6f4719833d1b96 0xbbe1fc8c0e83eb)) (q (w 0xea603a800710ed 0x1172215c58f0cb5 0x1dc1194437891e 0x72459e800f132e) (w 0x13ac0de88e0888b 0x1226237871b08b3 0xee61dc83b71571 0x27ba248c9911951)))))) (q (q (q (q (q (w 0x135224cc5250372 0xe7c2b244c58a26 0xde43c144d38ac2 0x13d62e58ada89ab) (w 0x150e0a584d9094d 0x151635a814b0f75 0x152638986391219 0x152e35a85250e0d)) (q (w 0x4d22a7c4f11709 0x20222a9c12f1086 0x13fc27d8385164a 0x17fc71c44fb9cb6) (w 0x156e2808dce8aab 0x4da2b8c35b0881 0x6f455f4137854e 0x15f646f8e388aeb))) (q (q (w 0x35322c3c07b14d1 0x1c2a2c4c3710a2a 0x26fc4cc458b9eaa 0x1abc393458d847e) (w 0x16860748f5c8b2f 0x162a089c1130a7d 0x16942d4862103ee 0x14e41ca86c08b17)) (q (w 0x9745684539897a 0x16b61c589c484bb 0x2c222d7c3d31c81 0xe5c4fa45b18a36) (w 0x2b60568b50872f 0x1c1a2dfc4690e59 0x59460f45ff8d6a 0x187604681bb0342)))) (q (q (q (w 0x26e2319c6391925 0x16cc5f544dd89ba 0x100675884008b67 0x19261fb860d0761) (w 0x1002338c96f001d 0x14842d644018a02 0x1a561a789928cf7 0x300a334c6691e55)) (q (w 0x144c2a146a78a02 0x1c03a88788a87 0x1b461cc8c308d63 0x1b4e47584c114c5) (w 0x22b20a4c1490079 0x14a44a146d98d62 0x1c0628b8bf68dff 0x1cb642589d11be5))) (q (q (w 0x1cd6446800510fd 0x1cf641380051049 0x1d1e442800510ed 0x22123afc24905a1) (w 0x166444043a98752 0x1de625e8e3a8b33 0x167c2c983590c3d 0x187e0f985d90ade)) (q (w 0x26223c6c11d1329 0x8b43c647af8062 0x10b44e48a72845b 0x4641b0838d086a) (w 0x19f40188a59073a 0xbc4334863b0b26 0x17642b78c6b004e 0x106e20d838c8cd3))))) (q (q (q (q (w 0xd7c1c689eb08fd 0x182411f841b001e 0x2f6429886690c16 0x17642b78c6b0c76) (w 0x13c7d2441b824e 0x6cc20d821118ee 0x38e4437441b8d3e 0x106c63785ef0cd3)) (q (w 0x164a20dc56f1aea 0xb0411f860b0f2a 0x15bc5ec841b0562 0x106e013884b0bb2) (w 0x18841798d6b1039 0x15bc6ba85d918d6 0x21b420d880a8f1b 0x1a6c20d878d1276))) (q (q (w 0x304168441b90da 0x118424f86ba8f1b 0x29641618419190e 0x35ac430842f1552) (w 0x1ddc018823b10de 0x32ec33285910b26 0x35d4436841b05e2 0x15bc6358621004e)) (q (w 0xeac637441b8bb2 0x15bc7c5874d06be 0x106c42f83ab8bb2 0x127e013884b1422) (w 0x212c332ca1110bd 0x242c66c4795804e 0x13c00d8229034a 0x29cc0078c770096)))) (q (q (q (w 0x9c179849f0f2a 0x31ac37a86fb0df2 0x1c8c7af85d90ade 0x127e298841b1976) (w 0x15bc53983ab001d 0x202c24f886c8df7 0x107c47a449f85e6 0x14c478e849f0d36)) (q (w 0x3d7c0d54795893e 0x15bc53983b50d6a 0x9c30f823b0472 0x149434f85fe8357) (w 0x2ac404287b1867a 0x6ac0078c7706ea 0x49c23f861f0472 0x14c401382f10f2a))) (q (q (w 0x106c2ec856f18d6 0x2e42334085893e 0xe1c32780fd0dfa 0x10644b686991c6a) (w 0x10bc554800f0586 0x15bc635808508d6 0x21624f841b0bb2 0x114c07ec69f0e0d)) (q (w 0x3d142c689bf15b2 0x21e20d5c5d90ade 0x29121bac8ad1422 0x27c40583750fde) (w 0x6ac3278d2d04fe 0x127c635847308d6 0x14c41c383c900a6 0x185c20d856f0bb2))))))) (q (q (q (q (q (q (w 0x167c0f5802318de 0x9c425808506ba 0x1fbc522880a86eb 0x107423c859f03d6) (w 0x31bc30b87830b1a 0xde42dd820d06ba 0x15bc2ec8009070e 0x2c1ba83890836)) (q (w 0x1ff2229c49f010a 0x7ac22988450fce 0x21420d835d0b3e 0x27c0c480fc88a7) (w 0x2b645728453014a 0x16ec3c1820d137e 0x7ac011837506f2 0xf24637859f0c2e))) (q (q (w 0x15bc1c3805306ba 0x127c20d85310bb2 0x193a029c0850012 0x31ac1eb838d0f62) (w 0xfea07ec5d90ade 0x3f404f41898796 0x17642b78c6b0312 0x36c442f40fd8a62)) (q (w 0x29642c985ef10da 0x15bc029897f0e9a 0x24005841b0bb2 0x3d142c64053810a) (w 0x1fbc51e865e810b 0x8c57280fd81fa 0x31bc2cf85ef1a4e 0x9c3a78c6b0c42)))) (q (q (q (w 0x15bc2ec805305e2 0x17bc15580fc8313 0x9401585931486 0x1d3c20c818914b2) (w 0xe1c46883d508ce 0x16ec3c1820d05ca 0xbc40298c6b0c42 0x17642b7842f004e)) (q (w 0x263c24d852e81fb 0x273434f8457034a 0x184c1c6875705be 0x28ac11c827f0eee) (w 0x3f41b888411562 0x14c2ec856f18d6 0x301207ec02705e2 0x6ac521861504a6))) (q (q (w 0x15bc43080fd1206 0x9c02980110bb2 0x62617288d081fb 0x3f617980fd10d1) (w 0x1b545398f8b001d 0x193c11c87770d96 0x26cc217841105f2 0x176401382f108d6)) (q (w 0x4443042538ade 0xaae013805304ff 0xbcc155877104a5 0x17642b78c6b01fa) (w 0xbc411640fd80a6 0x14e02980fd0e32 0x9c17888531e61 0xb0c20c8c8681fb))))) (q (q (q (q (w 0x17642b7842f14b2 0x94e1728462845b 0x27ba155c0d51ad9 0x2426a42df8a4a) (w 0x25fc12b81f3070e 0x17642b78c6f0b3e 0xdd6237886285f3 0x31bc2f7866910d9)) (q (w 0x1c6c237817c8837 0x31bc309838d10c6 0x116c173417d86e2 0x163456c83290d2e) (w 0x5f420d86e51e8a 0x167c12b85d90ade 0xb94232417d98de 0x16ec0d58cbb0df2))) (q (q (w 0x6ae2b785d90b6e 0x6ac3c183750311 0x95c0be85bb0b6e 0x17642b78c6f0b3e) (w 0x1d5c287872282fb 0x6ae1ae838c8313 0x1ddc11d8eed0d75 0xd8420c83a70d32)) (q (w 0x62418b81ab001e 0x9c2178cbb05ba 0x31042dc812302fa 0x15bc2ec85b706e2) (w 0x1bd4558418986ea 0x1ddc1168239165e 0x9c2ec856f0b26 0x27341c6422d9976)))) (q (q (q (w 0xdd4468822d074e 0x14c0be81230312 0x1a6405e81a482fb 0xb841ea83d70df6) (w 0x193c1da8c7705ba 0x8e411d8ab1061a 0x15bc38d8a7f017b 0x62665d80270bb2)) (q (w 0x8b644080110e45 0x1dda0c4c3a70311 0x8b438d8189017a 0x17641798cbb0ade) (w 0x35449f40bd804e 0x32ec54280bc8313 0xb947ab8a9c817b 0x21417c40bd817a))) (q (q (w 0x25fc1d58389083a 0x7cc00585d90ade 0x167c0138c6f04ae 0x4438d8880810b) (w 0x10740058e34845b 0x8ec35d86990df6 0xde41c3838b14fe 0x16dc620821105ba)) (q (w 0x8b404280bd0b72 0x17642b782f31976 0xb7434c4085804e 0x2c11d841d0d76) (w 0xe1c1c5836114fe 0x9c23a8e2105f2 0x17642dc82110b6e 0x277c64340bd8ade)))))) (q (q (q (q (q (w 0xe1c1c5842d14fe 0x17642b786f705f2 0x2f439182dd08fe 0x8442db8027010a) (w 0x2f62b785d90b72 0x321a108c3d11c41 0x2c1da841d05ba 0xe2c53f8e350476)) (q (w 0x16ec3c1820d070e 0x11d401385d90ade 0x1ddc1d38a7e845b 0xbe41168ab10472) (w 0x8b601385d90ade 0x1ddc53f83a705f1 0x17642b78ab10472 0x21cc216869885f3))) (q (q (w 0xd3c11d8189076a 0xb741c3897f14fe 0xbe42dd8783041a 0x15bc05e822d1022) (w 0x9c42580850bb2 0x38d41c4801a817b 0x3d7c108800d0012 0x11d42ec856f1882)) (q (w 0x84628885fe8037 0x23dc425818910bd 0x26fc30b8591069e 0x1c5423a869b0e0e) (w 0xb84108838d0a3e 0x218c38a801b0b76 0x15bc05e8f5f1e8a 0x14c0be80850bb2)))) (q (q (q (w 0x11ec0be8861004e 0x6e029817d010a 0x5f400d82f304fd 0x28a407e401b804e) (w 0x1c643038bb9132a 0x2262042c5d90ade 0xf4c10240bd9c72 0x3f626c813d071a)) (q (w 0x13dc0bec6b90945 0x15442a080fd064a 0x20d207ec0270ade 0x6f419141899c72) (w 0x212c7018188840b 0x4ac07e820510be 0xb411f80bd08de 0x21542f7860b1a4e))) (q (q (w 0x9c637859f0ba2 0x15bc2ec8bd91aea 0x2f63ec808510da 0x3f62c987af1e4d) (w 0x15342ac866700a1 0x5f20c4c71f08de 0xf542dd838d05c2 0x158c0288749064a)) (q (w 0x9c2ec856f0646 0x6f419240518012 0x6ac31d89ca82fb 0x2a72108c5d90d72) (w 0x1074170838b1c42 0x5f41088c870622 0x28dc0428051034e 0x2400582c11c32))))) (q (q (q (q (w 0x243c0c4860906c2 0x1c7c07e860b047e 0x11bc2ec8bd9004e 0x125c64340518ade) (w 0xc140b8417d8d72 0x5f420e84f71332 0x2c48780510aa2 0x8fc70c83610582)) (q (w 0x28dc07e860b0c12 0x2f64013846f0e3e 0x218c042856f0bb2 0x218a005c7d9017a) (w 0x14c00d800b0b56 0x1ea4007400b85e2 0x2fe4117401b9f2e 0x1461fa8566804f))) (q (q (w 0x20e2029cb111071 0x4ec2af408585e2 0x219205ec5190246 0x2794178800b00a6) (w 0x3f6588886480a7 0x258c09dc0d510bd 0x11bc22c417d9096 0x1c6c0be882b1106)) (q (w 0x202c41c82f30022 0x21b417982f10016 0x1d4413401180a6 0xbb4008417d904a) (w 0x554396899c8023 0x3b044b141899096 0x624403881310be 0x44176884b02aa)))) (q (q (q (w 0x4617982f10016 0x218417682f30dd1 0x14c43680110132 0x1f92008c2f10016) (w 0x21a2029c9390952 0x2aa433840118022 0x3f607e886c8133 0xbcc434884b04fe)) (q (w 0xbc441c800b05da 0x8462788bfe8313 0x2c43282ed0edd 0x212c09d82f11072) (w 0x3a09dcf1905da 0xd1c644832b01c2 0x32bc4b780b91446 0x1044235812308c6))) (q (q (w 0x3c640c4813b0366 0x38407e883881c3 0xbc443482ed1096 0x29c42540e18016) (w 0x3f62f8898a814f 0x46070801110c5 0x20e44b1800b10c9 0x212c69a885f01aa)) (q (w 0x1774431871f05da 0xbcc40582f10022 0x4ee50d817a81c3 0x2e607080b904a5) (w 0x217c4328a4b1071 0xbcc1788cb908d6 0x2c00882ed1096 0x8b613f886c8313))))))))) (q (q (q (q (q (q (q (q (w 0x8b211dc33d0a91 0x62617982ed0312 0x384430846b0cc9 0xbb442581891972) (w 0x94e179880b0022 0x38400885dd0475 0x23d425c89f88477 0x1a6c403881303ae)) (q (w 0xbb442580e10016 0x441798cb905e2 0x1b3c53a427f8312 0x75c6b587691c8a) (w 0x212c35281b317ae 0x2c2cd886505bb 0x624129827f0ca6 0x21400880e105da))) (q (q (w 0x16f20c4c23b10de 0x29a11dc63b06e2 0x202c41c82539422 0x38400582f305e2) (w 0x27343c6895084ff 0x20e44ac81d70246 0xbb417880b91096 0x218442f841108d6)) (q (w 0x442ee800b10ca 0x1c6443640b984fe 0x2e413fc0110312 0x38412780108173) (w 0xb7441c424f8172 0xb1c4328f19049e 0x384329800b0b36 0x279413f80b90022)))) (q (q (q (w 0x440c4871310de 0x4614b83208017 0x2e615f80e705b5 0x38609f85a118c1) (w 0x626208846b0871 0x93e1c689330ae1 0x20c0bd818102f1 0x8a41c6417989de)) (q (w 0x3cdc07a800e8303 0x32d462242118422 0xb7620988ec84ff 0x21a2176c1bf12ad) (w 0x1c344ff42f19622 0xc367ca886c85f3 0xc46046833f0341 0x370459b8a1b0f09))) (q (q (w 0x2cda190c6b50296 0x5c6188817100f6 0x21bc192c95b10d9 0x1460e480508653) (w 0x276c0b9807707f9 0xd86355845c86bb 0xde6322852712f1 0x37821c4cdc30ff9)) (q (w 0x9ec43743ab8c52 0xf567378a16876b 0x15742b281c709ed 0x3921ebc38b070e) (w 0x21741ea40e589ca 0x6a473043d58be2 0x8646fe817a87fb 0x15c052808d011e))))) (q (q (q (q (w 0x1dc0dd802f004a 0x15e09b8c38805f 0x16b209bcee31095 0x275210cc00b0a22) (w 0x106e38186790d46 0x32d220ec52d1c51 0x14b47ce442d8906 0x159c28d8c4688a7)) (q (w 0x311c4f044578aca 0x115e270845707da 0x1a1c342857b1465 0x11c326445b81aa) (w 0x16bc03d8a610136 0x118e2be8e7288bb 0x2d341ad89830719 0x11e60dd893300ee))) (q (q (w 0x212a1e2c3c51095 0x1454473447b81ee 0x115e0e0845688ff 0x125e3208ce70e09) (w 0x68a24dc52b17ed 0xe320adc1a502b6 0x247a24fcca70a96 0x212a251c38b0a42)) (q (w 0x23040d842bf857e 0x6c61a3834d04ca 0x329a26ac4ad0a75 0x17ec4ed44f78e26) (w 0x4ea288c255033e 0x1a3c37040f781ee 0x120419e87211286 0x145619e854a8277)))) (q (q (q (w 0x230228dcf430695 0x3542293c1a9019a 0x237c1a686c30486 0xc6618c884a8487) (w 0x212a0f6c1ed1095 0xb6c42541e583ca 0x14be472884a85b7 0x212a07dc2c701f5)) (q (w 0xb1c07f40f381e6 0x38e071884a81ff 0x212a073c0e71095 0xb5c42540f981f2) (w 0xaee15d884a85af 0x212a15ec2bd1095 0x7c442541ef83de 0xbde16382f683e3))) (q (q (w 0x212a0f9c2c703e5 0xc7442542d385a6 0xc6e18d884a863b 0x212a2a0ca1b1095) (w 0x2cf442545499302 0x15465e2884a8a9b 0x212a2accbdb1095 0x2de44254567970a)) (q (w 0x15ee5b6884a8ae3 0x212a2bec94f1095 0x34a4425458d981a 0x1686495884a8b3f) (w 0x212a2d5c2c71b59 0xb1c6fd45ad9c12 0x1746755884a8b7b 0x212a2ecc6351095)))))) (q (q (q (q (q (w 0xb1c75d45dd966e 0x17fe513884a8bf7 0xc8a30bc2c71625 0xb1c05d4323858e) (w 0x1336266884a8177 0x212a187c30f1095 0x265c425414d829a 0x18d6163890a8c3f)) (q (w 0x212a119c2331095 0x1114425454f8a9e 0x2e605c884a888b 0x8b2102c2c70409) (w 0xc84425422d858e 0x5c60b8884a858f 0x364207bc0f71095 0x28ca190c3531296))) (q (q (w 0x128a1a9c4270d12 0x3a8c168463b88e2 0x165c384464f81b2 0xaf434c45978e16) (w 0x2a7c2ee42bd8d6e 0xc442a0465f8a82 0x32c7c0417182e2 0x39cc50983a313b2)) (q (w 0x9ac5eb88af065a 0x372a065c1ad1a16 0x14843814311837a 0x334c6e646658d6a) (w 0x222a15bc2b71c46 0x199e43e8897049a 0x3734657850f062d 0x119a334c41108d2)))) (q (q (q (w 0x1a3c2bd46718222 0xc7423d84f10eaa 0x1b0c1cd86008af7 0x16411246018d8a) (w 0x29941d78a1e8cf3 0xafc4c243af8972 0x104e209838c857f 0x127a027c04f06d5)) (q (w 0x6f428f87171b96 0x15040f6857086d7 0x10b417b847a8d33 0x1de44d5442d8d1e) (w 0x118e23183468d3f 0x327235cc4e10719 0x7b416d46bb8e2e 0x1b560f782da8d97))) (q (q (w 0x1ba62cf8077178d 0x12f42568245168d 0x1b0c0d98b89069a 0x1352122c6a512b6) (w 0x1046f546f789fa 0x30e1fc80c28083 0xa4c56c86a30b9d 0xa4e12089c70bf2)) (q (w 0x150e35a84170a85 0x5ea2e7c32f1d15 0x37c22fcc07701e6 0xc1c79f852b0e4a) (w 0x2c268831f1322 0x1bee23888e28df3 0x164c1a781cf06a5 0xdea1a9c0d50b22))))) (q (q (q (q (w 0x11bc12dcaa504b6 0x35e06b82168dfb 0x98e5b882631d01 0x1bf6005838b0df9) (w 0xe462148391002d 0x12e43648b07143d 0x2d1406a81b08d93 0x36419041b18366)) (q (w 0x1c7418e86e28643 0x1c0e28e8d968dc7 0x1caa391cda713fd 0x138c1de86df1b32) (w 0x237439b82fe877b 0x1ac033800e85ff 0x3d423c44e39072 0x394c1978dd488f3))) (q (q (w 0x188c7098c530726 0xefa1c9c6a5138e 0xee61dc862d0a0e 0x496092820b1da9) (w 0x22321dfc4a90835 0x16ea20dc87f00ea 0x4d22ddc5b91d1e 0x364c17f405d80ba)) (q (w 0x1e8c7bc834a8dbf 0x12dc2558cfd07ba 0x188c0d982970b96 0x1240ad434b81aa) (w 0x424001806282b7 0x37625480dc80c7 0x302c37b87a308c5 0x28f41c44463836a)))) (q (q (q (w 0x217c25d88228713 0x167c63385dc8e57 0x140445d472d952a 0x1d362ea803c8e93) (w 0xf23a7c5cd0079 0x2c1436d47558b92 0x1dc6680838c8edf 0xf0a3adc1d70eb5)) (q (w 0xd1c1a6832d051a 0x21c62d477797ae 0xd823bcc1a3033e 0x9943e74361872a) (w 0xd3401b83470a4e 0x149e0668135025e 0x1cba139c49504e5 0x1d5443540cf819e))) (q (q (w 0x84a24ac86110ce 0x1d940d18239010e 0x1c9a397c33d0a56 0x9bc050870507ee) (w 0x10b407b808d04f2 0x120c127427989de 0x14b4499818e885b 0x1c160468ec48a5b)) (q (w 0x147c19e81a3048e 0x69c15d83fd1d5a 0x1e0e69281a90dca 0x3a623c2c61f02f5) (w 0x1e0e12387830576 0x1f401e827910e5 0xe3444085991eca 0x114c123872f112a))))))) (q (q (q (q (q (q (w 0xcf468a82df13ca 0xaec3c188290ff2 0x6cc0d78127034e 0x1b2a13ccd250352) (w 0x1202397c5dd0a82 0x134c2b1839d0b5a 0x1cba3c1c38d1bfa 0x329434787830c96)) (q (w 0x1cbe079851f155a 0x254140866d00e5 0x8c0f885dd0b1a 0x8e07982db03da) (w 0x375c150819907b1 0xa04549807302d2 0x1bd40118541012a 0x52443540238a3e))) (q (q (w 0x5ec272885f10c2 0x38542ee854100fe 0x151439780f30046 0x69c093851f06d6) (w 0xec4266861a8047 0x33dc240835b1bb6 0xca039c08101e6 0x1cc1fa839d00e2)) (q (w 0xb4c04080f30bd6 0x37f4040817b0632 0x27941728023071a 0x3cc1238e930576) (w 0x464007836b0a8a 0x218c28f8123023e 0x349409381b304f2 0x6a4411833d034e)))) (q (q (q (w 0x61c00840239a4a 0x3f40e983451cbe 0x21b440b85f1052e 0x2ac40c8813127a) (w 0x147c31984a50dca 0x91c41c800b1d26 0x1a6411f40338046 0x188431b88fb04c2)) (q (w 0x17c40088e5f1c02 0xa4c41c82970dca 0x17b410685ba8023 0xbc27280f71bb6) (w 0x21d416380771bae 0x166c00280110ff6 0x187c123800b094a 0xcf4054851f0c66))) (q (q (w 0x1c6005886b0576 0x139407b8d7b1b81 0x1dc6eb802f10f2 0x22ac3fe8005058e) (w 0x1c4017c51f0016 0x91c15d80a90c3e 0x227c28f8633067a 0x20e4252800b005e)) (q (w 0xaec054861f10da 0x147c319833d048e 0x202c0d788611d26 0x48c08c800f0066) (w 0xaec087833d0152 0x15a017c023034e 0x1adc0c686e91226 0x445b481711126))))) (q (q (q (q (w 0xf443982290a5a 0x166478080f3112e 0x223c4408c7300ee 0x6bc0d987f9112a) (w 0x12942cd800b034e 0xbc19e82470246 0x1ba421640718046 0x14b44368011102e)) (q (w 0x203403b80070452 0x3c1c0da803d0fd6 0x203c00785d9046e 0x91c03888191026) (w 0xaec19e80a90232 0x12942cd800b034e 0x55401781230046 0x3ca4408401190b6))) (q (q (w 0x4442d80719eb6 0xcc0384011805e 0xce365800e805f 0x2d7c2a0861f028e) (w 0x2a479f851f033e 0x440d382bb067a 0xca038c02f0046 0x6d43f5807b0a5e)) (q (w 0x69c0aa88110bb2 0x1b2a019c5410bba 0x1ec297800f01e6 0xcc0d781b30ff2) (w 0x2a479f85dd0a82 0xaec0178071067a 0x216c0118011034e 0x1ffc00287f48023)))) (q (q (q (w 0x1140e5402f8fee 0x36bc6924033801e 0xb9c38281a280e3 0x2ac69240738246) (w 0x13ac30786e280ef 0x24c1b983d880ff 0xe3430f83db0c42 0x18646fa8e550cba)) (q (w 0x2064c782970bde 0x219c2dc84a50bd9 0xcac4f28247119a 0x24e351868d05c2) (w 0x375c222807b12f9 0x2ac4049898f1006 0x6bc0d3868f1286 0x1fc28c82391a4a))) (q (q (w 0x371a049c01100ee 0x69c2ea80930102 0x13ac18e82471072 0x4ea040c0770a32) (w 0x21c0238a6104a2 0x1ec2b1855f0396 0x2043ff8dd7088a 0x69c28c83c5131e)) (q (w 0x34940d789e510b6 0x1dc03f84eb063a 0x2d423d85468103 0x5342bd40938ffe) (w 0x14430409588f6 0x24c07ec85f0157 0x6bc4f280810127 0x25411c84eb1a4a)))))) (q (q (q (q (q (w 0xaec0d3807700fe 0x20603b807f10d2 0x221c3fe851900e5 0xb9a039c8ab0d62) (w 0x24c08f851902b6 0x13ac15d85ff0c3e 0x17ac52140938472 0x290425281ef0d1a)) (q (w 0x1fc04a80810126 0x91c0d382bb0472 0x13ac69281af13ca 0x184c726407f80ee) (w 0x188c27c8513071a 0xbc20d8255060e 0xc2a017c12b09d6 0x82c1c68f550c26))) (q (q (w 0x11ec26e8577192e 0x47c275831d005e 0xaec09580a910ce 0x15ec07e80b4805f) (w 0xaec0548073005e 0xa462d402f8256 0x187c119857102ea 0x2d7a014c4eb063a)) (q (w 0x47c0178519024a 0x1b8a014c2bb0052 0x1fc01485d1174a 0x27941238011034e) (w 0x1dc2758d25035e 0x1d9403d81728053 0x52c0078c5101e6 0x14642a6812309b2)))) (q (q (q (w 0x1bc6fe85f8805f 0x161c0528bc7010e 0x1ec1fc82a70632 0x216c3f985190eca) (w 0x91c0d38077035e 0xc642fc40739a4a 0xca03fc779060e 0x1f460f85410bf2)) (q (w 0x9546fe807f11a6 0xce1fc82bb05ce 0x2f1c0c88dfd02ed 0x150403d82a70b0e) (w 0x1fe1fc83390256 0x1fc2fc8c730065 0x2343cd82ee8067 0xfe42a080818c3a))) (q (q (w 0x31cc09e80568127 0x37f44698255011e 0x5d202bc3f909d2 0xce019814701c6) (w 0x1ffc03f809300ae 0x1504095808080af 0x67203fc3f90632 0x1cd2040c1a105c6)) (q (w 0x12a4272886d12b6 0x15c014807f0066 0x279403b8d25035e 0xce0088073034e) (w 0xce4095808301ed 0xce019807080af 0x63c0c98b4f0141 0x1f4695805701ee))))) (q (q (q (q (w 0xaec2b18425071a 0x69c272870308f6 0x44014872100ee 0x20202bc03313ca) (w 0x3c0a58513010e 0x15c1fa835d071a 0x139423d8a050e06 0xcc3908077034e)) (q (w 0x15e008802913ca 0x367c0408087005d 0xbe4f2814b0a26 0x1441fa84310901) (w 0x27946fe802f071a 0x1d941258570805f 0x59c0b184810142 0xfbc040856502d2))) (q (q (w 0xbc28e808f0e06 0x1c8403b885b034e 0x279401480330022 0x34940d787f300ae) (w 0x4669281b310c6 0x15444888efb04e5 0x156456c8bcb0e1e 0xbe3578b5c8053)) (q (w 0x14fa019caf90dc1 0x1bdc5f140518736 0x13c407d40578d9e 0x862038c43d0872) (w 0x14a466140738e2a 0x1fe38b85b080ef 0x1272040c1191d0d 0x1a9c24e40838556)))) (q (q (q (w 0x25607a824e8127 0xa8205ac3871239 0x70c38140e38386 0x3de601849c81e7) (w 0x2da207dc7170e01 0x2b8c24e40fd8016 0x6e0dd801a8233 0x165a09dc26704c5)) (q (w 0x18ac1d5413d8016 0x52e3528b888293 0x5c2070c1c501c1 0x6ec32f415b8376) (w 0x59e1b383b882c7 0x20e20b8c56b06f9 0xa8c41c41738bce 0x5ee152883882eb))) (q (q (w 0x20e20c6c1e51071 0x178c41c418f8bca 0x64e2ed88388323 0x20e20ccc5df1071) (w 0xa7c41c419f8552 0x74e14e88388343 0x20e2035c06b1071 0x91c41c406780ce)) (q (w 0x7be100883883cb 0x20e20f8c2031071 0x7a441c42018412 0x7ae0f5883883d3) (w 0x84a101c2311071 0x8540f94209842a 0x84e10a85ea83e7 0x1b210cc2150bd1)))))))) (q (q (q (q (q (q (w 0x854037406d842a 0x85610a82f680df 0x16442ca825703e5 0x3c4c2c08e508463) (w 0x8de61d86ac8467 0x1a241104247835e 0x44a110c2cb0d22 0x44e29f83b702b2)) (q (w 0x5c43eb89d90915 0x4c400a82ce82b3 0x664101401581a2 0x39da101c19f13ee) (w 0x48c68a833d05d6 0x5d403580a48497 0x7fc293424f80f2 0x95e0d481ff819a))) (q (q (w 0x3f438585b51a99 0xcfc323813c84c7 0x1e0431e873684cf 0x5ec0d0823e84e7) (w 0x9e638786808343 0x10441ad80f5087d 0xa760b98cc88527 0x21c214fc46f08fd)) (q (w 0x21c10442a18a32 0xa8e25a8de0810f 0xb34152c01903c1 0x1d843b982b31c8a) (w 0xec01f81308553 0xaae2e980528077 0x1102125c52b0495 0x31d2163c4ef06b2)))) (q (q (q (w 0x7ac39842d398c6 0xb860c9856f05b7 0xe1c65a863506f5 0x3c3c6f8812485c7) (w 0xd8c1d283a70c6a 0x34004807117d6 0x1c646ef85e10822 0x3620882d28013)) (q (w 0x10e021804718e9 0x2fa038c5cb1d05 0x113205fc41509ae 0x3812169c44f0776) (w 0xe6c62442e5937e 0x27dc0c98a9a85df 0xc2e0088a4e85ef 0x2bba18ec0671845))) (q (q (w 0x189a1aec32f0c5e 0x1bbc4798ab91d0a 0xd8e352856b156a 0x119a1b3c3c707fd) (w 0xe7c24b436b94ce 0x183401786db0a92 0x1214232402f8d5e 0x2d321b9c37b17be)) (q (w 0xdaa1bdc31709de 0x3624516436786ce 0x1a340d085911996 0x181c4918c59060a) (w 0xde439143058322 0x361c5fb436b8a2e 0xc601881f286f3 0x644305817b0cf9))))) (q (q (q (q (w 0xe1e06b883286fb 0x34321d2c3ed07ad 0x11f21d3c517050e 0xeae31c88fd135e) (w 0x7f438483d1074d 0x7f628b841108d2 0x9fe4b2827f0875 0x1ae2043c08d010d)) (q (w 0xe9e2348abd0b7e 0x3d1a1d8c4c51d65 0x7a42c943b98a56 0x14ac19e8e9683d3) (w 0xf440278372878f 0x118452684650d2e 0x1abc1ebc52b067a 0x1c9c091869b090a))) (q (q (w 0x1c9c0c181070d36 0x9d442f41838d36 0x48c05b42758afe 0x60c1fac52b067a) (w 0xffe01e885e8307 0x2b620c1c18304e9 0x310c22f427588ba 0x1c1c384868f19ba)) (q (w 0x7843b187d4882b 0xe3413c882283c3 0x10b64a384a30837 0x5f413c833d093d) (w 0x60c4d3870f085a 0x5f6083869b090a 0x251c251802f0719 0x60c0be88610e1e)))) (q (q (q (w 0x41c01e869b090a 0x14ac6b483d682fb 0x56436843d78246 0x392471880c701a6) (w 0x219c405850d002e 0x321429f853b076e 0x12e401e865311fe 0x5f4372886d046a)) (q (w 0x2bc200bc1070306 0xdf41388c4d09f2 0xe34590839f1046 0x1c3c68d8625128e) (w 0x128c75385c10d5e 0xebc436849d10c2 0x5c0f28ea70b82 0x60c34d8107090a))) (q (q (w 0x253200bc86310be 0x1afc3888331055e 0xf2c2b140c788e2 0x1c44198860509d6) (w 0x31c43040d38a2e 0x72406940c7800a 0x337c74a88230fe6 0xcac43480c71016)) (q (w 0x14430886d0942 0x38dc1b485a4818f 0x92457986870286 0x282c16682d10986) (w 0x3544618a0d1ca2 0xf5432781071016 0x219c2bf8ae310d2 0x972063c017018e)))))) (q (q (q (q (q (w 0xa0c36e80a11872 0xd142a481a707fa 0x354c13e83cb068e 0x1284302857d0656) (w 0x28638886af0662 0x267c051807d0115 0x16bc6e4408b9bae 0x145c74b81a30d1e)) (q (w 0x1ec044823e81a7 0x96c2ab899f0146 0x19c045838b0cf6 0x56c035866c8113) (w 0x153428b8121001e 0x6f409080d28117 0x22c06941438c3e 0x93a045c1bd0286))) (q (q (w 0x1e140078dfd07de 0x5d404440d380f6 0x22c56c833701a6 0x2b62044c1bd0a9a) (w 0x208c044808b0632 0x2843f9886d019e 0x31c49a880b0e76 0x5c002886110d2)) (q (w 0x139c4ff408990be 0x1c5c28b886d0117 0x1443080170112 0x78430040a1802e) (w 0x282c11986d0818f 0x202c06a8e510c9e 0x194c07d81070482 0x218405080170112)))) (q (q (q (w 0x21b2050c017000a 0x28404480d3826e 0xe3410384d28143 0x18ec20a83a50656) (w 0x145c044871708e2 0x3ee05086bd002e 0xfb431f83bf00fd 0x6f41888543071a)) (q (w 0x208a03fc5170e2e 0x126c0bd807f019e 0x5c04487171016 0x1443080fb0142) (w 0x1c5c0454017802e 0x5c42f40898a2e 0x22e14c8ede802f 0x2904268864b1d69))) (q (q (w 0x29344c7815f02ba 0xde2050c6af0a56 0x3c6c1c6852109be 0x3ee387894704f2) (w 0x282a09bc72707e9 0x39120a1c6c71892 0x34459a86a9018e 0x1dfc14d8c0b0286)) (q (w 0x29141a382650552 0xe320acc1b30486 0x56e0df849908a6 0x1b1c16681f91669) (w 0x57e1a88db282bb 0x5ee44887551101 0xf3412f83a107f5 0x202a0bec07b014a))))) (q (q (w 0x2ed45d74183820e 0x27dc372895f067a 0x1a6c0938485002e 0x3540d9812f0202) (w 0x8b2080c18310c6 0x60c43181271422 0xdaa080c0170202 0xac439941bf8e22)) (w 0x27dc0c180d5059a 0x4040028861002e 0x2f 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,123703179010133),(3,139102516093015),(4,5132066196709187330247832716238901),(5,2040039),(6,8486475169637701173382),(8,426017),(9,468400752277233669),(10,238718269719232517),(11,9408794307239032037416),(13,8117526762517462917254),(14,3689754181594427990053),(15,544758906216522944908151144581),(17,140203168006177),(19,4685981954812808888352),(20,1148557009375166516),(23,9445881522748665733172),(24,887303695665373225),(25,76473265985273360310304932),(29,39034340671495),(30,66527433515093),(32,2619698892536864374823),(33,972895731307323527),(39,109414159106183),(40,490945691066671136),(41,65289853135172510507507753),(43,2576175541549400078886664677982240),(46,184665178586120197),(47,22541666254865),(49,688374454119786135678038908934),(51,79723788034088),(53,79723788017704),(54,648593671881523241),(55,684622468900487209),(56,4685981958111276376102),(57,1148554810285105371),(58,16979255381),(59,118761685901447),(63,77077913344504263362191485),(64,115459258220691),(65,436896998315434009),(66,2039848),(67,1035919733248090153),(68,1148557009375469783),(69,508967238012510225),(72,139104865656919),(73,572010484829167648),(74,8043753310768690602117),(75,549707644132965457773498335366),(76,8523368657784918917252),(78,69827377807422),(80,42374274429364720805769313085270761627),(83,8412152194057900466201),(84,127006345150599),(85,123709420413013),(86,2109578588423922127133101053329414),(90,8892371100950639321293),(91,77380661375799829842083990),(92,959370085729984564),(93,534854479835226631924347887669),(94,8302025743849005252753),(95,628949710622496587190711255187),(97,9445818456959444811921),(99,309521886191364371580226674692),(101,4685909891717588557849),(103,68725181227033),(105,1148550410560045108),(107,50583239565341),(109,3689740657049234284569),(110,995342248570970131),(112,65287787225962336526418065),(113,1013430876934627473),(114,1013428677709635731),(115,117107988783156),(117,33853243727977340482306080),(120,707148164424147085),(121,1153045214430617745),(123,436900846740611104),(124,117107988668468),(125,1148557009375387805),(126,77078319285472674971369662),(127,7822122130718134927413),(131,1253416),(133,69521647351997886754103337),(134,1013423726082072711),(137,563003286111354912),(140,6107619413),(142,9335137995816192155860),(146,118209446797447),(149,1564844),(150,722988418703555085364703068164),(155,9408974521053518495959),(156,572025879669817406),(157,572014334193311791),(158,77077876509571710413684926),(160,9371648620262064889941),(161,309518863433985395795408814100),(162,17114587340),(164,38388006967750691788636218),(165,8523849775),(166,9335083923479846879284),(167,75566055071188231870718099),(168,118210050556051),(172,311998672964299872239836528665),(173,77076548127784934516637841),(174,38085000704533550382546964),(175,4169432590551519764557),(177,77077138351537698848776244),(179,572025879065714767),(183,66800826099900788803485832),(184,4464575992126815543303),(185,136905372803112),(186,97318390079528),(188,64382863919840119001161876),(189,69521499733023047719583829),(190,39881383598817348051967330852317307016),(192,1148535016793931933),(193,327704),(195,567514580172357676),(196,1121517267924459716),(198,95118829191208),(199,136904835899432),(200,132506789388328),(201,128108608659496),(202,69825095983126),(204,132506789404712),(207,132503030603816),(208,132503634845736),(213,1031444175261311109),(216,38386973823963630330617881),(219,2751701009),(223,1148557008704381143),(229,7674566190327542120583),(233,97318524297256),(238,1139536064413335652),(242,426024),(243,9408979015306290307229),(244,8707908163813707718696),(245,125905155432488),(246,95118829854772),(247,11745419304),(248,127005338427432),(249,774709854475821097),(250,9445881516150522364061),(253,4464607518428148318249),(254,77380661330765482836009150),(255,29139205857305),(256,127004801294376),(257,8892371065211611840552),(258,623989789994527079329942306869),(260,1035923583015108649),(263,5192928280801130306443336580513926),(264,76473745542069733964357766),(265,1117024664621465641),(266,136349642825769),(267,50583239565332),(268,1080992019110461481),(269,1148557009375387838),(270,1148550411231920273),(272,257522056758416179544839233572),(275,117108257235078),(276,140202431127709),(277,104465551376519),(278,1040449171868319797),(279,222109872562208),(280,70126147164355527891656745),(281,490947890425274393),(283,1819524070593732625),(285,8892375605649576943782),(289,68723033874464),(290,69827377766425),(291,222109871841297),(293,1148536114426151056),(294,15101255893),(295,7674624745369370665000),(297,68913383840948738905677849),(298,1013423728363749521),(299,3557007385),(300,9335174023513430991036),(305,5172638446277362911358802996813977),(307,9408920468511067455663),(308,9335174029560744943764),(309,3020234784),(310,8302021240249244057760),(313,14942277077601376845828),(314,631418940612836207009090216081),(316,1148557009375305885),(317,1148554809278374045),(319,68010047306144916779876404),(323,9408852906269715611783),(324,12013584516),(327,139103052759068),(328,38386604690896831077466116),(329,8117535783463834329221),(334,1121528813467656232),(335,9187564039927376830671),(336,1013432525932642388),(337,309519165997558267717840388125),(338,10773348923201055662101),(341,65289853135181856356343849),(342,131956429430928),(347,9335137992516717682876),(348,68010194893606654997430422),(349,1466420),(350,1148542163887808564),(351,7859020123015071555636),(354,8301994186211859808392),(355,8449581680390233628820),(356,51682885181459),(361,47834259382294),(362,77380587557302186171629781),(363,11074183220),(364,968378385436033177),(365,8560320698775009009704),(366,986407079945412756),(367,9408825870374608806038),(368,1040457422299242536),(369,4665489063319903932123921270374453),(370,1148548761762775212),(372,1121528813736173783),(373,9408807865323961450646),(374,936832844864520327),(375,33853944789828779494457388),(376,1080932636824084521),(378,62128917299217),(379,127008962560040),(380,1148557009912316124),(381,463922444504342535),(382,468430991934496847),(383,38385350312301468095496198),(384,563012079385419817),(385,1842001386330562566),(386,633901773564567417596147302440),(387,999893685813559441),(388,981889732597473426),(389,7583727657),(390,14228095063),(391,8449626711987856973876),(392,9445818456959444689053),(393,29139474259987),(394,569517707998579912017085382804),(395,1031444175731146949),(396,103915459944500),(397,139100905906228),(398,6493974569610130808872),(400,55531041890309),(401,623988277066311086771828523061),(402,16912474204),(403,972885832146034821),(404,17047715932),(408,77078356133924276428005582),(409,1044961022799651021),(410,1153061708514320556),(417,77380587552798587014054061),(420,62128917037073),(421,2576145825246059582091927163838489),(425,71335183677961887726084121),(430,69827377815599),(432,314473948469262345536983933006),(433,2576175536109455283082613892792364),(435,5192893616968319584908098972024982),(441,5030607101831722761240512524632198),(442,136903762042976),(445,567042432382932494873013756052),(448,12839492374438441811996),(450,224306412503116),(451,9297861642867379445813),(452,131951059804241),(456,27808430162463454560198676),(457,4686036006805034557527),(459,68727664648261),(465,391835709717291015),(467,9445818456958974992544),(468,1139537163924217958),(469,633902378396466153429483135184),(470,139096341798996),(471,8560320643241886785589),(472,77379554494590914934702240),(474,1121520016568852606),(476,77078245453459833499156633),(478,77380587534781988810170556),(480,1148550411634614491),(481,224854020571180),(482,1013428127953821748),(483,77078245453459833499156630),(484,72544109497576526230200526),(491,77078171621444243919921304),(501,101553901355201108105232400),(506,140754603081943),(511,116556353568855),(512,314474552673922236670552981580),(513,139102583955577),(515,118209446772902),(519,25389360799404313821626372),(521,117112150016204),(525,9408979020803378626588),(526,9408965491310919418006),(530,1153045214363517085),(533,20605326119329653072569700807524859948),(535,1044962122311327879),(539,29017724939481407440912404),(547,119860794851527),(548,9408884439714182652111),(553,9408771827179080302737),(554,7674552683927042113669),(555,77380661380305078804193433),(556,9445872500154570563741),(557,454917993894682649),(558,69520577224711166858862737),(561,572025878662987793),(572,7933059331675972051077),(573,117108525670452),(579,91263022112793),(580,1139547610023649437),(582,9664077865),(583,52232909922324),(584,9335178530960543432861),(586,1117019165787299925),(590,8322211925),(592,1148557008301646014),(594,15504023604),(599,62125158670361),(601,85769490604057),(607,30528771529027800646492180),(610,9445746396066469290144),(616,76473708756679523212951740),(618,563003286044237856),(624,77380144799408472895103136),(625,80274080735272),(634,4685981960860659482665),(635,1148554810352066750),(637,15053106176229332672544),(645,9408924972111030304974),(647,1013430327178879126),(648,557140121031258947366996328593),(650,17181958363),(653,38387564205351728073539616),(667,972894631259168916),(668,563017030140936269),(672,103915527053364),(675,9335043388883103547537),(676,139100905914420),(677,140754602909886),(678,118208037281844),(679,9335020892328060756020),(680,1148557009375445044),(681,15089828488004130512916),(682,69827377799213),(684,1148557009375043636),(685,572025878663061551),(691,8117535783463230349364),(694,1157565307067269232),(698,9445746394416664912029),(703,131956831363177),(705,15053106167432971141196),(706,20605305822063862181305002000046735396),(707,72845455256526777952116878),(708,1040455223410811033),(709,631416522428970897253002395718),(711,37480722248663321169739820),(716,1139533865389334624),(718,4169459613798752854093),(719,9408924942419383951412),(720,1153060607123234868),(721,140202699579596),(725,954848892909838389),(726,8117526774614707970100),(727,15436669071),(729,8412688192238989131908),(734,103915594154037),(737,572019281996062790),(743,69826572435503),(750,1148513574035103796),(761,1139543212379906212),(762,4686017992406457950253),(765,8855121764102300934165),(769,32946770778245046251143196),(776,633898146676441616215547707565),(779,5756068781163868618805),(786,1148557009375502524),(794,702645114753835061),(798,50583239294995),(801,549710667369788644338594611334),(804,76473450412173454421926028),(806,126457864577158),(807,5704687621),(810,98531513050719486512644174),(812,1013427027301343385),(818,1153061708313092311),(819,1134975282261442644),(820,9335083949321189236886),(823,1148541614467752086),(824,999917328870719641),(826,9445818463007429484711),(828,3837138962656105013255),(840,31435797930627401569869830),(842,887265758219247657),(847,2576175538225075449392165963530265),(861,1148550411231813822),(867,3959857172),(868,563005485268770869),(871,572024229395554336),(872,4132561619850535206916),(873,563003283292266521),(874,8449455560357066211380),(876,1080932088410931287),(879,2576123542323728897554372471496722),(884,631422265453848430383857705012),(892,42041703729380363155399135356838396049),(893,1013431976379170969),(894,136904298946775),(895,118211594543302),(916,62128916865053),(917,116558702321757),(918,631422265490741918531276832820),(921,140202162405542),(923,222652312633348),(924,3318039),(925,7583506449),(926,8301998720048258031644),(927,885524789128048197636),(929,3318025),(930,8214690355266556165292223898001429),(931,8486515701484524347494),(932,572025878663061566),(933,68725651152941),(934,544997683157966889),(935,544992185599828009),(936,3320765255823988736044),(937,1841985443277717510),(938,544997684231725141),(939,1139534965237276850),(940,4685909891720541315092),(941,4612172464368526991401),(942,175654130839355399),(943,59926940852244),(945,3252517),(946,999917326320246929),(947,3350821),(948,68727664844845),(950,123709488152729),(951,5192923331761425220960975106777298),(952,596752992993573569665619337352),(953,216057927548972),(954,1787960941393371154),(955,224858651041824),(957,222105241501740),(958,990910679707459732),(960,1824004580007124998),(963,972894630654484501),(964,9408960997608910422173),(965,567044850418962585529831628948),(967,572017632124248084),(968,3219781),(969,3252549),(971,3318085),(974,3252551),(975,3318087),(977,222657145061452),(978,572024230469156911),(979,436900846605959197),(981,55528894341140),(982,3318097),(985,3318109),(992,4686036006805034360880),(996,468429891147571241),(998,125352446599209),(999,1955562061586669551620),(1001,238716071769702406),(1010,563005484932964393),(1011,6509895697),(1012,9664602209),(1016,1040450275608535175),(1059,138000454697110),(1060,1085494519158989007),(1066,9187564042126802657476),(1069,1253428),(1111,184665178854596613),(1116,84122438606985),(1117,69827377741886),(1119,68726255427661),(1120,29140078297108),(1121,46733204037657),(1123,1139532216055480524),(1124,222109872660593),(1125,1071984270166614182),(1128,1076479072627450006),(1130,51682885394454),(1131,117108525670534),(1132,8523409190731657134287),(1133,1130524467246309524),(1134,238713322386694149),(1137,999917878962176153),(1140,10268893316),(1144,8744711522236567945300),(1145,495453140528439366),(1149,140203706269883),(1152,119307280056404),(1154,8892253977669620867212),(1155,119307280056406),(1162,1085494519158907076),(1163,999903581619495047),(1164,67103352950413652806238343),(1168,117108257234996),(1170,9408965510004764786860),(1172,2109620692289712716710386317246500),(1174,9445872497403912134830),(1175,140202162692249),(1177,121510330744989),(1185,122060220809414),(1187,1148557009375387855),(1188,139103053660317),(1192,8043753310768959438996),(1193,534855084593347409656545460358),(1197,8523849820),(1198,69827377766429),(1200,136903425425432),(1201,55528894308372),(1203,86321931657350),(1204,628941247698974383220416757902),(1205,16106463264),(1208,1121518367771648213),(1211,1031446924644491461),(1213,31133160660864922755940356),(1222,572010484829143110),(1223,139102919516317),(1224,139100905914525),(1225,463926291520200745),(1229,8523309088),(1232,508962286787174438),(1233,69827377856604),(1235,53332018634781),(1236,38387896282777701094899756),(1238,68727664812117),(1240,77379554490082911354568737),(1242,6510067737),(1243,12818587673),(1245,113260906021007),(1246,68727664943205),(1247,140204578291884),(1251,68727664943149),(1254,120411020517526),(1255,508960090515308561),(1257,8449599695888791535749),(1259,50583239548948),(1260,218254266122244),(1262,53327991832584),(1265,131956697178221),(1266,2039860),(1267,436871705521209361),(1272,9445872501254350430382),(1273,69827377766485),(1275,15503515688),(1276,68725651185700),(1277,4888627757517009094939016997478540),(1278,1148557009375371469),(1282,14295474323),(1283,414377898519330841),(1284,1148557009375445212),(1285,68726724927508),(1286,563000536660877337),(1287,999917328870793351),(1288,563003285439946777),(1289,217707194990636),(1290,563009333559468052),(1294,8389361747),(1295,68725986992196),(1296,29139004497928),(1297,139103053717710),(1298,69825297104947),(1304,85772108210197),(1308,71333560125763489279221905),(1309,1475820599486753849348),(1311,14967038156),(1314,6509953049),(1315,62128916865049),(1316,83570467807273),(1317,684602674402205737),(1318,140204511707358),(1319,7583637536),(1321,122060220833945),(1324,108312969494662),(1326,1085487370991141009),(1330,68725651185684),(1333,8449599696438547423365),(1335,8301953676907440742550),(1337,137454121820307),(1339,68725987065885),(1342,67625669918740),(1345,68010194893611054185111712),(1348,69827377668125),(1352,1148550411634647206),(1355,572024230469492830),(1364,14429642884),(1365,79167588868105),(1367,495453140528439334),(1373,77380144799411771631329440),(1377,1071953480082833553),(1380,126451958226985),(1381,9445872513900143747260),(1382,1044962122310688903),(1386,1080989263015518249),(1388,17114325164),(1393,8389353557),(1398,633901773121827541580049457358),(1402,131949516365865),(1403,9445881516150925017260),(1408,125352446664809),(1413,55528894382121),(1414,9445872506201682968733),(1416,563012082606710825),(1420,508960089911697440),(1421,46733808017428),(1424,9445872513899338244253),(1426,1837530776884428881),(1427,76473450434700800018735264),(1428,123315119582654135588864081),(1433,387322213545590788),(1434,567488191557648428),(1440,123315119582646988293447712),(1442,572010485097603104),(1444,4501460462632102674469),(1446,990910129817288852),(1449,108313439338637),(1450,8523595835),(1455,8191138089630942077078),(1457,34155991781788153232621605),(1459,69827377897573),(1463,8389361723),(1466,3837377657284981891077),(1467,4501496501875354517541),(1471,140754603188446),(1480,1564704),(1485,468430992672219143),(1487,382828510462550021),(1493,140754603188439),(1495,118210252128422),(1497,486445941273698372),(1505,4685909891720541315093),(1510,1837521980522930254),(1511,33853944789827131569438764),(1513,222105241526313),(1515,69822142816288),(1518,1148548762098712766),(1522,633901773527669425848832401568),(1530,77380661366798129219485894),(1531,1153061708514443436),(1534,1004420928631717972),(1535,1121517267924459668),(1536,1121514510957051925),(1537,563003286044188704),(1540,131947905228825),(1548,8523395679932774531204),(1549,66498484090639526938181777),(1551,8892267488468502978700),(1552,77380661380312226703474879),(1565,3020103697),(1571,123709890928846),(1572,33853944789819433645621292),(1574,53332622876701),(1577,572025879736934494),(1580,9445872513900143747292),(1583,8560320698775009042565),(1592,10134634628),(1593,1237124),(1594,972895731307823254),(1599,972895731307823239),(1600,572019282331631663),(1604,990910679573217413),(1605,53327991848980),(1610,3763397025106856566790),(1612,9445881521099398504670),(1613,8302034753247350358097),(1621,9445872502353861918877),(1623,972895731106570390),(1624,1121518367436087446),(1625,1121520016703504534),(1627,53330475032593),(1630,999917878962176135),(1631,1080994217999245484),(1632,8302007728900203028615),(1635,1040453574143393927),(1636,1121528813937500375),(1637,9335137996365948010660),(1642,9999654962),(1646,1130525566757953671),(1647,4160987161),(1648,9445881507354093682848),(1662,508967238012370985),(1663,9187469458837173674137),(1664,72845344589573134576918664),(1668,6509953053),(1671,97867676172351),(1675,7584096273),(1676,9335137994716412084412),(1677,1148557009375502556),(1678,126457663250599),(1681,12012920852),(1682,426008),(1690,1153058409375604949),(1692,88859885128367218314510342),(1699,9445872513898734149806),(1700,549711270947254737214635131022),(1702,1013431976379072665),(1707,1148541614467629209),(1711,436871705521192977),(1714,126451958227045),(1717,572025879535558743),(1726,9445746396616225054880),(1730,9335047913376136339613),(1733,1139534415213011092),(1734,572010485164728352),(1738,1148557009174143198),(1742,47833453633555),(1747,139103322218702),(1752,68726725288021),(1755,563017029335531597),(1759,9482775003198496850098),(1763,9335178530961348853917),(1770,38386900045993434027507756),(1771,123709689569425),(1773,1022438075987951764),(1774,53332622811168),(1775,1139547611097530584),(1782,122060287959187),(1783,454892702778335252),(1793,68725181423645),(1795,8744770122914773704864),(1799,1071984270166999175),(1801,572025879736934462),(1802,140204511453359),(1805,67103426624814251550908551),(1809,1139534415213011077),(1811,31131795439656287464644612),(1814,53330475089945),(1815,30225285519868054475153412),(1820,8523849836),(1826,3959857188),(1827,572024229798355023),(1832,46733808017433),(1833,8523726907),(1835,7583809577),(1838,1842020078028251140),(1839,8389492795),(1849,222109872152620),(1850,21104030036377521739939954747970674732),(1854,4161085457),(1855,29140078370836),(1858,468430992672546863),(1862,3556933651),(1864,508963938873499696),(1865,17114833121),(1866,62126567923729),(1867,631424986754742959875395158166),(1870,7305658333200229924999),(1872,123616465476733266517180420),(1874,1148550411634647238),(1875,126459139006569),(1880,572025877991931983),(1882,1139541013222342862),(1884,9445872513899338105005),(1886,3837386691973973352455),(1891,119860458823823),(1894,85768417222709),(1906,8892375605646690926742),(1907,1085491219885859022),(1913,1139532216391024797),(1916,117661570228367),(1927,9445872508950931685533),(1932,2039832),(1933,1148557009375174813),(1944,9335174030110769184956),(1945,999893686014886030),(1947,1139529467276009619),(1949,136894902345749),(1951,127005539819670),(1955,77078245453459833968918681),(1956,71334740861516989099909265),(1957,29140413947945),(1962,138001461330070),(1987,1139547610493493461)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751729 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cca080c11d1a35 0x66431c89f71196 0xeac2248ee6823b 0x1c5c28b8c990d1a) (w 0x5c0f241e18782 0xbc332838c83f3 0x292017c9470e1e 0x2960dd807b02ea)) (q (w 0x3a72103c02f10d9 0xddc10080670242 0x7e60fc885e80cf 0x391436385f10549) (w 0xa2c3b383c31cbe 0x6cc52284fb0486 0x2fd40d086108403 0x18e428f88fb15ee))) (q (q (w 0x68638b83c10332 0xcfc04681d30501 0xee20f8c64703e2 0x92641782358372) (w 0x1abc4d382351045 0x12141eb423590c6 0x221a11ac69b046a 0x8d434d8075092a)) (q (w 0x8d634d813680eb 0x395c4428e851669 0x221a12dc5d50e9a 0x1aa412d88a50e9e) (w 0x27e436281d10cfe 0x1b9411a886d0972 0x5ea11ac07503f2 0x1c9c11a889307ea)))) (q (q (q (w 0x26ea03ac69b00ea 0xbac0d18f55010e 0x18f2043c123078e 0x23441b9417b8192) (w 0x1a3c34b804f0e16 0x355a11ac46108ca 0x145c6ca833107a2 0xcac0d3808684b7)) (q (w 0x7e428b8e57149e 0x380c124408780ea 0x96c37d88ad0d1e 0x15b45bf42498a2e) (w 0x169a12dc517115a 0x1a1c71381430c62 0xb342618233179e 0x2834505864f15c6))) (q (q (w 0x205c2e68e7f04b6 0x7e404382490bf6 0x822043c86700ea 0x68c70d823384ee) (w 0x43c16f86b71eaa 0x293c0d3832b1e8e 0x147c002888703f2 0x21b47018e570e7a)) (q (w 0x1d400288871d26 0x395a124c1f9010e 0x203c06a8e7f02ba 0x1d1c2e686e50492) (w 0x21c03a8005110e 0x17bc268407583f2 0x1a6c09e86210cba 0x99c17589911292))))) (q (q (q (q (w 0x269c411833d0372 0x175403a829710c6 0x306a043c11703f2 0x14ac0434249838a) (w 0xcac05b408790da 0x1a6c35e8e570e4e 0x7e4043852b022e 0x2de35489ac810f)) (q (w 0x7e412dc69b0429 0x21e434808704bb 0x1a5c19e826305b1 0x6fc28b86fb0d1e) (w 0x1d612e808700ea 0x1d40fc874d10c1 0x17041d78ad4810f 0x1401e849d1126))) (q (q (w 0x7e403a8087110e 0x21e15e823e80eb 0x7e20dfc3190da9 0x1d643480750616) (w 0x217a11ac4850469 0x124119407580ea 0x8ce180830a8093 0x109c6f784b706ad)) (q (w 0x324204817b056a 0xd5c21340c98006 0x86e10d886c82f7 0x6e420e85150719) (w 0x1abc3878279021e 0x86c436880f104e 0x97668488628437 0x86a12fc70f1755)))) (q (q (q (w 0x1d4431825d148a 0x1b4210dc49d0656 0x27e43648db103a2 0x299406c8a1d0846) (w 0x7e403a86530972 0xd3206cc8630436 0x223a06cc0d90022 0x17342e98891094a)) (q (w 0x9761cc8c488437 0x12e450a86d10851 0xfcc4d8834c84c7 0x1a8c35a838d10da) (w 0x1c5c25085170e0e 0xcac43080750d76 0x3661a280d9000a 0x1d43e6810110d9))) (q (q (w 0x97450f410183f2 0x21b205bc0b71b62 0x218a12ec07504be 0xa142b98653016e) (w 0x36403a825d051a 0x14ac11a425d83f2 0x2e4434d885b0246 0x3ec41540238046)) (q (w 0xd442c240fb9142 0x2c2c3e486870566 0x1d4329823583ae 0x3ec06c81f9050a) (w 0x218c0698075134e 0xfaa069c25d00ea 0x22fc5e987ad0022 0x12e405b8b6f0d92)))))) (q (q (q (q (q (w 0x3ee1468285052a 0x75c3f2842105a1 0x3ec011888f0216 0x1d432981f901a6) (w 0x1542011c25d01b2 0x1d44d38c4d09f2 0xa4142823481a7 0x209c78d862503ba)) (q (w 0x194c06c886d01a6 0xa60fc803d00ea 0x15cc36482531a49 0xa141468029016e) (w 0x7e401e80231102 0x2b2406c80750ca6 0x19042a4402383f2 0x2da014c625005e))) (q (q (w 0xbe25c874b050a 0x1c3c4a386650835 0x269c43680750c72 0x8c31c82070046) (w 0x218c01e886100ea 0x194c07d81f8816f 0x218c05b80d900ea 0x2dc0808022816f)) (q (w 0x174c03a8653005e 0x218c0fc80d9016e 0x8c04480748047 0x8c002886110da) (w 0xa0c03f8822805f 0x8c017807501b2 0x2260178e0300ff 0xbc03f80cf1015)))) (q (q (q (w 0x8c055808910b6 0x43c0ad402390be 0x1ba40348770805f 0x1fe0eb822080d3) (w 0x202a044c92f0045 0x14ac055c02314a6 0x1fcc0dd8822816f 0x3a5c1e88d1d090e)) (q (w 0xcf40918943149a 0x8c35784111a2e 0x28444e40d383ca 0x16bc31081a511e6) (w 0x250c5268e9706ca 0x7fc417833d0246 0x1abc0f280d3114a 0x15fc01184110d36))) (q (q (w 0x1a6c09b80b70366 0x2822050c8630a56 0x2de4fe8947118e 0x34e53b84c10225) (w 0xe34007807d0639 0x13423340d988f2 0x6ec06c404d9a3a 0x406126802281f7)) (q (w 0x6b406940a18142 0xb9c1bb828881a7 0x42e4fb8aa908ce 0x8c0508411136e) (w 0x2d341ad81808227 0x2ac089818181ea 0x121c41180231446 0x44e05080ab13ee))))) (q (q (q (q (w 0x12440078619029d 0x119c19d8ad906ee 0x1abc2088aa90216 0x121c41481811446) (w 0x2844fb8a230226 0x1a6c09b80230156 0x2ac1b889428157 0x93401180a10822)) (q (w 0x63411f40ab8046 0x2e607381510172 0x42e127817f013d 0x42c43487e910c5) (w 0xe341fd8251094e 0xd6c0158025197e 0x2e400782e10b5a 0x99c663854909a2))) (q (q (w 0x2ac05084110d36 0x960118a230d5e 0x159c007835b0719 0xae2a682291266) (w 0x21b405cc0d31045 0x1044663802b10c6 0x9401180ab0142 0x1e40ba809a804b)) (q (w 0xf6400782ad00d6 0x6140cb8ad90236 0xdc42338645141e 0x2840128645027a) (w 0x9fa012c0230822 0x1044234828711b2 0x8c05080ab004a 0x208c0698862804b)))) (q (q (q (w 0x3d5416d8aa88057 0x19040f7892517ba 0x1692035c191047a 0xb043108dbf0ad2) (w 0x1ac4df823f0e16 0x942088ad917ee 0x182c0f4406b8046 0x15ac450819100d6)) (q (w 0x2dc453858b0ad2 0x250c1b2833d004a 0x1ae01184110246 0x31c2bc858b10cd) (w 0x1b1c3548e5f0032 0x9941218b351c8a 0xcf4372834d068e 0xd940128653034e))) (q (q (w 0x10444a185af0346 0x1ac091833d0046 0x202a00cc025023a 0x21b44318d6502b2) (w 0x9405b86530dca 0x1ae00c802314a6 0x2f7419589b510c5 0x18e44fb85b91016)) (q (w 0x9400c85c100d6 0x660f2802314a6 0x782035c18503f9 0x19bc1d3806b0332) (w 0x8c01280190e2e 0x640448a488033 0x11744a1402590d2 0x8c529825a80d7))))))) (q (q (q (q (q (q (w 0x444b540798032 0x1e400c886d0aa2 0x15bc18780868137 0x16bc0468317071a) (w 0x104423381a305d6 0x6ec3748478810f 0x119c13a80868143 0x2840078cc70242)) (q (w 0x1534208859f0376 0x1f9c3f940878452 0x34c41180870143 0x202c05380250046) (w 0x26c03c80890886 0x14ac08088630032 0x960e28d008033 0x1e656480b50f99))) (q (q (w 0x21ba043c14110fd 0x2264348019004e 0x14ec25c898f10d9 0x21a458c838d0112) (w 0x26e3d1822e8113 0x21a458c80890766 0x22600c886f168a 0x22441180270f4d)) (q (w 0x217c43788691632 0xe3c01340898032 0x2ae00c886f10d2 0x2ac29e83dd0135) (w 0x217c4378869168a 0x226044838f0032 0x6ec6808ec70145 0x106406f80808137)))) (q (q (q (w 0x26e0cf809a8147 0x2d5429e8ddd01d5 0x14fc25b81b08157 0xe4205ac86f0a06) (w 0x21bc28180b50a66 0x26c3f940b581aa 0x194c05583df131e 0x64437853d07b6)) (q (w 0x15405a8c0310da 0x2d140c180d5026a 0x22400c885f10de 0x154766885e80ab) (w 0x1540d9818280ab 0x22600c886e80ab 0x26e59980b10599 0x115205ac5290ec9))) (q (q (w 0x7cc04685290792 0x36141a18cab0eca 0x17bc1c485930b22 0xa5c31184f519fa) (w 0x84c405886910ce 0x1a6c00c872500aa 0x5a475c40b78a62 0x67419c89f10256)) (q (w 0x14a44a185af0346 0x45c0dc898f071a 0x1a345908693102e 0x14a41b28942818f) (w 0x263c311838d03f6 0x15a459080c710ce 0x15405b868d0d26 0x14c434d80190e4a))))) (q (q (q (q (w 0x1ddc5a08868816f 0x15405b81b3168a 0x2d41c640b78112 0x2d63098615131e) (w 0x2244f980b710d9 0x2abc71382ca816f 0x188c0eb85f50642 0x21bc434886710ca)) (q (w 0x2de00c8055016e 0x2dc411872b01ad 0x33f40c38e56816f 0xac46878a24818f) (w 0x1a3c18f86dc81d7 0x32dc375808a8203 0x404233408b85ea 0x252429483710eca))) (q (q (w 0x22c3f980b50df2 0x14c400c869b0e4a 0x2d602a812310d2 0x2dc05a89f310d9) (w 0x1e4406440b58112 0x186030873f0e82 0x18418981b305fd 0x268404582250072)) (q (w 0x219419081d7052e 0x15404480b510d2 0x24141c640399d9a 0x1d940cd852902ca) (w 0x264418f8339011a 0x1864c781bb0246 0x23c2c385291e65 0x22e0dd812307e2)))) (q (q (q (w 0x140c29a87771799 0xb9c34b8670811b 0xce40d182770b5e 0xbb44b340b5822e) (w 0xe3403e83f70492 0x2de4c7808b00c2 0x6d429e83df0155 0x1b3c1a78a7c8193)) (q (w 0x3540d986490156 0x2dc1c6880b00fa 0x263c06487f30116 0x12e4255886d011a) (w 0x6443786530952 0x14fc1f18384811b 0x13f428181b50eee 0x22c77980b68157))) (q (q (w 0x2ac29d40b7931e 0x21b405b87f3036a 0x23400c886f13e6 0x1922055c0550072) (w 0x21b41c684f300fa 0x48c4e682630116 0x75c0ea87f3069e 0x281c6af842903a2)) (q (w 0x2ac405848501aa 0x154298869b011a 0xe676680390ca6 0x2367a58b0b1891) (w 0x21aa055c08510d5 0x14ac17c40b79e32 0xb443d5801c8193 0x27f42d1401d9636)))))) (q (q (q (q (q (w 0x22c07d41019412 0xbe207dca05033e 0x377a085c87f17fa 0x18d4006411382e6) (w 0x64c2c9411b8c2e 0x4864c98864823b 0x219c43285c700a5 0x11ac2948523062e)) (q (w 0x4de00589710312 0x83c347804d1ea9 0xcf409184f70e0e 0x217a026c7130016) (w 0x2ac25c886b026e 0x2c842d141378952 0x4f635782f90e1a 0x21ac0a0c00b10cd))) (q (q (w 0x1c3409e876e829f 0x21bc23584110d5e 0x170c432410b8216 0x25dc2358c7f06ca) (w 0x6245ff88d710d2 0x12a4436810b12e2 0xbcc08d410b90be 0x10442358bff1912)) (q (w 0x20920a8c4a90016 0x42c0a888790e52 0x53c43581370156 0x32606488a28217) (w 0x326064813d10dd 0x21b209ecf3b12c5 0x326254813d0192 0xbcc064834b1015)))) (q (q (q (w 0x42c25d882310d2 0x53c43581370156 0x332c01885908193 0x622018cc590d1a) (w 0x30044b1410b8d2a 0x84209ec0ab10d6 0x25dc0c441518012 0x12a443e88a112e2)) (q (w 0x546235815082cb 0x316433a8123108d 0x54443a88f10bc2 0x194c0b287191e1e) (w 0x12a409b886b0192 0x17846ef4151827a 0x11cc67f887d10ea 0x4dc254813d02a2))) (q (q (w 0x46a09ec0c910d6 0x10442358bff1912 0x8fa0a8c00b0237 0x16f434686b30686) (w 0x21d479885e118b2 0x21f20b2c71902a2 0xbcc00581650236 0x12a40a8872a8237)) (q (w 0x49c085896082cb 0x12a409e811b02ca 0x53c43581370156 0x181c018410b8192) (w 0x2194018c7190bc2 0x12a438c8f0f0472 0x14ac026411b90da 0xbcc525811a809b))))) (q (q (q (q (w 0x324085841f0e56 0x326055813710d6 0x1bf41c683f30ae9 0x5f2085c29f0e3e) (w 0x51c271800f005a 0x6ec2a38177063a 0x1ec0ba831f0472 0x1ee0648862805b)) (q (w 0x1944339411b8912 0xfdc03e8609183e 0x1ac3b241378376 0x1ae0dd84170a46) (w 0x42e23784a90215 0x1a4c223869d0665 0x48c659850f08ca 0x1464237855f0ac2))) (q (q (w 0x172c3118cfc827b 0x2c09e889d1136 0x1464237855f07b6 0x1e240de82f110de) (w 0x21b4254810b08de 0x1ee042807b0236 0xe341f982a10ab9 0x110c14f871f0dfa)) (q (w 0x293c43c410b88de 0x203404281a90216 0x42e0a88873104a 0x193402781251a8d) (w 0x1184232868f0d2e 0x2c28c81230aba 0x12a4436871b08de 0x131c411411b90c6)))) (q (q (q (w 0x324254810b0236 0xe9a03dc2f300f6 0x362c15b871d02d6 0x1ee03d886a8193) (w 0x6f41888b270719 0x2d2085c71d0a32 0x1c8437089911e7e 0x238c34786970496)) (q (w 0x2b3403640b58222 0x235c4e9800e80db 0x46e0c9856f085e 0x24b209ec0cd042d) (w 0x3640a3c1d31322 0x263c01687650a52 0x402016c1bb09e2 0x3ea06cc9471446))) (q (q (w 0x275c6f740fb931e 0x5461b88eb48203 0xb9a0b2c37b0719 0x16bc4a186970092) (w 0x5a628c87648093 0x13ac064871d0609 0x5d602481a28193 0x45c28781c11a92)) (q (w 0x35342d784711bda 0x5f62388cc082ef 0x5fe405813d1045 0x202a0bac12302e9) (w 0x63c35041819812 0x616091800c8307 0x61e0c484ef05c5 0x218a0c0c1810155)))))))) (q (q (q (q (q (q (q (w 0x12244114189849a 0x218c434880b095e 0x63643580ab0302 0x3540c68a6510d9) (w 0x1ec405818910be 0x60643582f30302 0xca20c4c3251131 0x61a0c6c46b0226)) (q (w 0x32c463a8a3f12ee 0x2c208846b0246 0x17c03087f2830f 0x284406a886d1e62) (w 0x61c042885f02fe 0x184174886280c3 0x1ac153830680c3 0x184405406b8a46))) (q (q (w 0x14ec28184be80c3 0x6cc432885f01aa 0x5fe4378061031a 0x11ac0898cc90311) (w 0xdd4089417382e6 0xa74439411382fe 0x5cc089886d141a 0x612089c80b02fe)) (q (w 0x11ac0c0800b0012 0x21bc03d832510d6 0x217c06a81008013 0x604089806110ca) (w 0x202c004807b10d6 0xbcc4358181009a 0x141c54b400990d6 0x384c00e8e72809b)))) (q (q (q (w 0x47200ec7a301aa 0x64c2dc40618ade 0x7d203dc56f13ee 0x180c36141018e2e) (w 0x3b92089c6a512b6 0x171c36f411d93ee 0x5ce0d980c503ae 0x5fe4b483d31df1)) (q (w 0x10ea0c0c4f10a8d 0x39407041858826 0x11dc0e3832711d2 0x4020c3c0ed0cb2) (w 0x2443041018a3e 0x6a452780848313 0x208c05b886910d6 0x218c52380aa810b))) (q (q (w 0xc3443040b7816e 0x2de05b8868831b 0x60c1de816b17c9 0x60e13484750e36) (w 0xb540b58d7d15d9 0x11d438d84eb04b2 0x9a40c18f870432 0x2dc42f886d0016)) (q (w 0x21ac0048861093a 0x2ec1734009810a 0x1c41c6831703ee 0x1fca038c4f90a26) (w 0x1c428840bb8e76 0x6f4272811f0572 0x49c709832b0176 0x3c1da8b1110ca))))) (q (q (q (q (w 0x2c440a7886514d6 0x11d407284e50012 0x21ac05580b7010a 0x1c6434886b1e32) (w 0x283425884c30039 0x219c42f86a5009a 0x2c00480710312 0x375c670401d90d6)) (q (w 0x1fcc38a80730392 0x354254805f10de 0x21400e885f141a 0x2ac00480b700e2) (w 0x21a44358f1910d6 0xc5c6ed88548013 0x145419e84f7071a 0x25ec228401d8e26))) (q (q (w 0x135464580d1018a 0x1362808d8d097a 0x13141d88abb0719 0xc2038c47509c2) (w 0x1c642788b0d063e 0x208c004860710d6 0x35aa018c0ab10ca 0x12f472e83850c5a)) (q (w 0x1346c684d511ba 0x13628081b310da 0x53c018817312c5 0x1340c480ab0196) (w 0xc60c4814f0156 0x1784431871f1a69 0xc4c36f404d90ca 0x218c38f807080e7)))) (q (q (q (w 0x171c0eb8073034e 0x53c004804d0156 0x217a018c86b0062 0x62428081b301ee) (w 0x10941c6404d8062 0xc442f4073826e 0xfe42f080728063 0x1fcc432871f01e6)) (q (w 0x258c00588631046 0x134372800910d6 0x2994254805f1512 0xc424e80ab01aa) (w 0x27ec1c6400b8312 0x136263813c8063 0x1ce35d863f1841 0x1a42042c00b10dd))) (q (q (w 0x7443285c70746 0x24cc1c781410182 0x21b405586d31046 0xcf427b838d13fa) (w 0x21ac04287130a2a 0x760c481b30012 0x1f41aa80310241 0x154c555879907ee)) (q (w 0x208c499801d13ba 0x27f443688dd0da6 0x145427b838d071e 0x5040558189067a) (w 0x21ac04287130366 0x288200ec85f0012 0x9ec0e188231556 0x21ac38980ab00e2)))))) (q (q (q (q (q (w 0x2c43788630012 0x208a005c85f003a 0x244318101009a 0x2c0c4849d1422) (w 0x21ac179880b010a 0x2e502802c8013 0x76004803910fd 0x2dba016c3a9114d)) (q (w 0xd4a018c6c70f0e 0x15bc0c982f702a2 0x1c60e588d6809b 0x2164618e2f05a1) (w 0x1062d280410b4d 0x5741a2828b0cae 0x36c41640ab8d0e 0x18406d882a816f))) (q (q (w 0x26f436185ef016e 0xb341688683039e 0xcf448b801a816f 0x6e0e484e50a3e) (w 0x10447118f370131 0x3c45af409988d2 0x138c6eb80a50646 0x2ee28f81bd03e2)) (q (w 0x3ce7118aa90cd1 0x221207bc98f0215 0x2232085c8a90032 0x8c43f88990072) (w 0x5e47aa41218012 0x263c18f8491071a 0x222a09bc2390246 0x31ca09ec8b50032)))) (q (q (q (w 0x1da4772888f05c2 0x39cc0cc89f70482 0x9143a2889110e6 0x1b0c4ad839b013a) (w 0x138c10141418d4a 0x4ec1978e2c829f 0x5463af8a0a8277 0x3a0aec51902e9)) (q (w 0x124407a868d085e 0x3d611c8a05026e 0x142c2eb83ed00e5 0xdc09a40738e2e) (w 0x5ae5bb82ce826f 0x146a09bc137025d 0x5ce14c89cf07ce 0x4bc09a813700c5))) (q (q (w 0x1ee03d886480c7 0x1fca0bcc62110ce 0x208c436885f0016 0x60e3558b248017) (w 0x163c0138b290cb5 0x196a0c4ce530786 0x5e40c483e100a2 0x6040a38ac280a3)) (q (w 0x222c41387f709e2 0x219c4fb800b10e2 0x60c29e41478c42 0x16741e180270dda) (w 0x35402881471ca6 0x1ce40b980630182 0x6cc392822f0e86 0x1b94329869b0a62))))) (q (q (q (q (w 0x1e8a013c00904ae 0x198c1c083e50926 0x1b9c345816b08b6 0xad405980af0dd6) (w 0x18c08482991d2a 0x18a439c874304ae 0x219c03d8137025e 0x26443140518c42)) (q (w 0x218404cc82310be 0x2d8c16840af8cce 0x10dc35586f10682 0x116c0af87a307d2) (w 0x6bc03d80af1ca2 0x219c310862900a2 0x3a34084405184ae 0xedc215407b8e72))) (q (q (w 0x2bc247850906fe 0x123c26782168167 0x2cc057845b02be 0x1f0c3e580510f1e) (w 0x1b1c1e1877b0f6a 0x14612b802710ce 0x95c01380af10cd 0x151a013c05101aa)) (q (w 0x345c27887f703e2 0x2cd41a4806280a3 0x6cc3bd87390e86 0x121c05740638d8e) (w 0x5c43740b393ee 0x18c0598017883e 0x18e00480270216 0x209c0f380511101)))) (q (q (q (w 0x30443780750032 0x4f44fb848700c6 0x2432980270216 0x1e947168360804f) (w 0x173c19786611d22 0x1461458c810c56 0x2ba031c28b1489 0x27dc2438063002e)) (q (w 0x9c028810b0012 0x183c07a40178012 0x208c11d8123023a 0x24436805513ee) (w 0x219c43080278332 0x3da028c25710d2 0x21b44318823051e 0x144430886904ae))) (q (q (w 0x281408d4017802e 0x13c443480091602 0x21b402a8823004e 0x219c00b82570012) (w 0x1346918756804f 0x2c042b7809901aa 0x21a2026c00904ae 0xa3c411804d01ee)) (q (w 0x9c436886304ae 0x5e430801710ce 0x110c013c22d0059 0x3a00bc009002e) (w 0xb0c02a84ed0526 0x14a41738863071a 0x48c0958169131e 0x208c3f980670eca))))))) (q (q (q (q (q (q (w 0x2412082571876 0x21b400b886713ee 0x217a00bc009004e 0x96c00b40278072) (w 0x96c00440178012 0x9e0138008805b 0x1c940b982570015 0x14c434d86530b92)) (q (w 0x2400b80190366 0x1ec3bd400b883e 0x1b1c460812f026e 0x283c00740398366) (w 0x104418b89d312ee 0x5c439b8236809b 0x2d343f9804d10ca 0x13c404080fb131e))) (q (q (w 0x95c20888691046 0x31406880c10012 0x110c0d9813b0072 0x1fcc02d809a8073) (w 0x110c434882301f6 0xde0978135006e 0xdc060804d1699 0x3a9c278898f140a)) (q (w 0x166c12b80391046 0x5c00581b30012 0x64437800900aa 0x100c004400b8012) (w 0x2412d800b031a 0x34e4316836c8017 0x42400a86870082 0x1e7c39c80030002)))) (q (q (q (w 0x1b1c3b9876b0ef6 0x2e6c3ae85a88003 0xad439b80038076 0x1dec00082cd0d0e) (w 0x28ec09840018d8e 0xad40ed80031666 0x6bc16682d10d0e 0x110c000c0011182)) (q (w 0x218c6c5885e8007 0x5c00580030182 0x14243ce87c68007 0x1aac2d283bb0caa) (w 0xcbc37786f30cfe 0x35400040158c5e 0x2c22180150006 0xeb44304003802e))) (q (q (w 0x201cc009006f 0xe400280d5002a 0x2c00480030b32 0x3244344001802e) (w 0x95c431882310ca 0x42e485c50016 0x632000c0170012 0x44308003800e)) (q (w 0x3cc43240018012 0x854000400b90be 0xda000c0090d36 0x21ba00ac0090112) (w 0x400a841f0046 0x914000c86d0012 0x5e0448860802b 0xe641a8019104d))))) (q (q (q (q (w 0xee0048015002d 0x512020c02310fd 0x18e40cc8677073a 0x110446d89e301fa) (w 0x219c241886f00c2 0x12a40e785ef0d7a 0x2dbc7228e5f0182 0x9941418b350d8e)) (q (w 0x26d452282430656 0x110c04180410366 0x14c434d80150076 0x160a00ac0090002) (w 0xbf429e404d897a 0x3af4099405189fe 0xc0c7508e5d0d0a 0x12f4256804d12f6))) (q (q (w 0x14602880c501a2 0x80402885c502b1 0x1b1c5b780090366 0x29141218265166a) (w 0xec12281b3136a 0x2eca00ac001002a 0xdba01dc3970bfa 0x102c0ca844b020a)) (q (w 0x212028c3830a0a 0x14426580d50c9e 0x36c2fb879f0f66 0x2d9c71c88c9138e) (w 0x156352814b12b6 0x375c05d816d00e1 0x2814272801b09c6 0x208c3f98229037a)))) (q (q (q (w 0x1cec35e886710de 0x6e00480050082 0x6c0aa80cd016d 0xe4a00dc05510c6) (w 0xb3202ac0090b92 0x282c36381510156 0xc1a02dc0090b92 0x375c052820501e2)) (q (w 0x8a450284e509c6 0x21bc41187f30a3e 0x218c06680c10d7a 0x1d5402a804100b6) (w 0x6e004873b0036 0x47443281eb18e1 0x1fcc1208555029e 0x1d1450282471ce6))) (q (q (w 0x208c42f8199013a 0xe6c00d886710d2 0x24002895b1c72 0x1f0c02884ca80ab) (w 0x1b1c0a883c30f42 0xe6c0a5800500aa 0x146004895b1c72 0x26a202ac0d50281)) (q (w 0xb346ea86891d62 0x274196805502a2 0xe6c0a586a51126 0x14202ac95b1c72) (w 0x14600d805504ae 0x219c43781a110d1 0x5400d805110c6 0x90c73940518002)))))) (q (q (q (q (q (w 0x14140ca88bb0252 0x59c06681130e8a 0x144ad8e390736 0xbec3e740558012) (w 0x31240ef87510a0a 0xd74363815105a2 0x256c71c839b02ce 0x16c02a886280b7)) (q (w 0x40441140558036 0x218c12b886f10d2 0x5400d805100aa 0x13943be401b8002) (w 0x2184411885f08d2 0x6c06a80cd0182 0x212028c01510c6 0x2c6c16885810296))) (q (q (w 0x15632781511416 0x218402dc24d10bd 0x4028801b00aa 0x6c00b801510c6) (w 0x5440a140018012 0x1f941cd807e802b 0x200dc5d30eb6 0x6c0044001805a)) (q (w 0x6000880a8037 0xb638b847708ad 0x13a028c1070001 0x294c18a85370316) (w 0x27341c6800d18ea 0x335408b8411195e 0x32bc63a8d1d01d6 0x294c27c81170822)))) (q (q (q (w 0x254007400d8002 0x1fc44a94055940a 0x45c2088caf001a 0x152006c0270002) (w 0x27342088043195e 0x3600688628087 0x15643f808701ad 0x18643f8087042d)) (q (w 0x6e409f80430241 0x342218001022e 0x104465789508087 0xe402a8001022e) (w 0x273400c88990086 0x45c00680090886 0x3b400e40438002 0x7600080090032))) (q (q (w 0xd1c1a682650fa5 0x40288227006a 0xe40d680610182 0x226402180c1003a) (w 0x2400c8443001a 0x42368026801b 0x40068907001a 0xfcc390400d8886)) (q (w 0x2a0c2b0855f071a 0x11c400480190d36 0x7628c80010eda 0x29bc400832b1cf9) (w 0x7425484e912b6 0x45c28781c700a2 0x9e000876d08e2 0x116400f86d70169))))) (q (q (q (q (w 0x38401384eb01ee 0x14640238ded001e 0x4fc004869b0eda 0x340e38471022e) (w 0x2422180170002 0x5846e3801c803f 0xe340ce84e91c0e 0x1464287804b19ba)) (q (w 0x3c0be81150eda 0x71c00f80df01d2 0x7e000800d08e2 0x21f2013c1b700a1) (w 0x74254895b070e 0x7c238824d0a1e 0x400681c10222 0x162479f8096803b))) (q (q (w 0x22e432181770612 0x704028813f1232 0x11c4088850f1bda 0x428c86fb0d2e) (w 0x2ebc1e989ba806b 0x37b432183090346 0x5bc0478da68087 0x8402180bd1bae)) (q (w 0x1a5c01a85ab01fe 0x9346f686fb0a1e 0x1db400f8471003a 0x146400081c10222) (w 0x380c09e401d801a 0x375c0b7808f1b4e 0x3fc0218021017a 0x143c43f86970b56)))) (q (q (q (w 0x9346f686fb006a 0x70428c801d0072 0x110c00f876d0222 0x3423880090032) (w 0x28c411400d8002 0x17cc48a89a714b2 0x2bd400083af10da 0x17043e6856f085e)) (q (w 0x24028885f1592 0x30640d58914803b 0x1e400e88630a32 0x1f3442489cd071a) (w 0x1440068af51592 0x7e00081170012 0xe344d3898f1045 0x21241d7801d10da))) (q (q (w 0x217c57a8ac90f9a 0x400f846d120e 0x14400685c10886 0xdc436400d8012) (w 0x24006801d883e 0xfc3a9804c803f 0xad446a898d1d62 0x12b40a4808d0d12)) (q (w 0x256c71c8539065a 0x1a943a48d6b0a02 0x14400081270ab6 0xd6407181848043) (w 0x2dbc01880c10952 0xc600084770d8e 0x1e2a01ac00d10c1 0xd647a440399bb6))))))))) (q (q (q (q (q (q (q (w 0xbc27783f70c12 0xfe16e8316805f 0x10e02880a110c5 0x21a4437833d005d) (w 0xbe00080350042 0xf3c1e9858705c9 0x2a4475283f1041a 0x7a023c6390a16)) (q (w 0xbe0218863005e 0xf4028801b10c9 0xbc00dc009006a 0xc8a017c823003e) (w 0x24cc18b807d0072 0x152c087845302b6 0x8400080ed10de 0x1a6c32987270086))) (q (q (w 0x69c72b832b000e 0xd4431802f149e 0x208c00f80510012 0xd1200dc01f0036) (w 0x114173832b091a 0x3c0c38697058a 0x3941af843b11d2 0x144076865909ca)) (q (w 0x208c000801b08ee 0x423b82ab10ca 0x6c00f80510012 0x1c069886c8037) (w 0x218c00480350036 0x9ac4cd8c48800f 0x52c264801502ae 0x560288e3912b6)))) (q (q (q (w 0x14c00a802d10dd 0x6c00f800708ee 0x56434800100a2 0x52c3e0832d0545) (w 0xa5c72b8e3912b6 0x311c64d402180a2 0x1fcc0188255018e 0x84437851f10ca)) (q (w 0x293c19581a7021e 0x11dc02980271cae 0x541808001000e 0x1e028801b003e) (w 0xd200ac00d006d 0x1e003800907fe 0x5620f80150011 0x6e4087817f0b6d))) (q (q (w 0x22ec31088230656 0x1b942808d6b12ba 0xd429885c1001a 0x2b242b7801510da) (w 0x1c02880090002 0x1fcc0e280468037 0x21bc06987e71046 0x3457a8ac90036)) (q (w 0x24003801510da 0x1c3e6800100a2 0x1b200dc0510012 0xb1401f832701c6) (w 0x1704076865909ca 0x2b242b7841f1202 0x2400381c1021e 0x400d886300a2))))) (q (q (q (q (w 0x3c16180be803f 0x170409f8acd18be 0x1cc20f8901002a 0x43c564856f15ea) (w 0x14400480070382 0x4006801b10c6 0x9b433584c4802b 0x8c40868e0f062e)) (q (w 0x7c00a80ef044e 0x2bd4564856f0382 0x6c48088630b82 0x240038001083e) (w 0x2400387cd00a2 0x1004431400180a2 0x1408c86a51b6e 0x218442f886f080a))) (q (q (w 0x14400385cd031a 0x3400480010046 0x2792003c85b0003 0x1ac0b240098002) (w 0x409184a50116 0x56003880a801b 0x73200dc00103c9 0x15341378b53013e)) (q (w 0x1934007806f0412 0x250c0ba8049009e 0x48c208835f12ee 0x415d84070256) (w 0xd9c3668a72803f 0x8f4137856902a6 0x16bc10485a9034a 0x14a450783db06ca)))) (q (q (q (w 0x136c511853f0dfe 0x7c2a78b4d0952 0x534095840703ee 0x181c56482bb0822) (w 0x32f200fc0010246 0x3c208843512ee 0x8600080e701f2 0x3c511843300ed)) (q (w 0x9e00080e701f2 0x8401382d70065 0x3e400781250a92 0x181c008801f01ce) (w 0x2c15d886710c6 0x1c252841f0ae6 0x2e000886d0036 0x21a400fc0010615))) (q (q (w 0x21ac00e801b0016 0x415f400b8012 0x1cb40128a5c803b 0x23a400e800f00ca) (w 0x6e4490859f00d2 0x218200ec0010452 0x44118863078a 0x961ca8bce8043)) (q (w 0x1fca013c0010159 0x1a940068e4708c6 0x218443380170042 0x11ec0aa84a50016) (w 0x8cc73a400d8002 0x84709862318a6 0x129400586a510ce 0x21a400b800102aa)))))) (q (q (q (q (q (w 0x2182006c01b001a 0x208c0698863049a 0x1a7a006c00d0016 0x3122010cd6b1336) (w 0x2dbc29f86c1072a 0x385435188db0952 0x8443785dd04c2 0x120c16382dd071a)) (q (w 0x49c2b9865310ce 0xaec0df8443094a 0x2c008826b08f6 0x14c400a801b001a) (w 0x82c11540218002 0x3022017c0010576 0x8600a801b0042 0x266c4ad82ef1c71))) (q (q (w 0xc6135857317ae 0xce000800b0022 0x218c019810110dd 0x44010896b0ca6) (w 0x2a010c0010036 0x311c10e400b8172 0x1fcc148886f0d76 0x337c0db88af0656)) (q (w 0x2c1d1882310c6 0x6c00884b310d2 0x3400a80210002 0x4252801b1592) (w 0x2e00089e510d6 0x217a006c02310d5 0x2f0c3ac40218016 0x14fc27e80248047)))) (q (q (q (w 0x7b2012c6cf0a76 0x423d40338002 0xe600082ba806b 0xc6a01fc00103c5) (w 0x42a040438002 0x11e000854c808b 0x1562024c0010ee9 0x4207404b8002)) (q (w 0x13e00080a6809b 0x4b2028c0010b41 0x425240538002 0x18600086e880ab) (w 0x42031c00102c5 0x401440118002 0x6000821a8053 0x6a020c04110f5))) (q (q (w 0x10240bd401f803e 0x1e041398737096e 0x16402940658f2e 0x2f4c50980650ec6) (w 0x8400d8573051a 0xcb45d781f7069a 0x2e7c5eb80390656 0x6c2e680110042)) (q (w 0x14c008834680a7 0x1544338863002a 0x196044805390d6 0x22ac45880291165) (w 0xd9a014c05300ca 0x2b2c6d3868f07da 0x14e303871d1a32 0x4ac0ae81c30fe5))))) (q (q (q (q (w 0xa0c14a80530086 0xd34091801b00aa 0xa4434801110da 0x944d14029803e) (w 0xc2012c6a50972 0x5ea018c01b0022 0x1cdc13984090986 0x175433c85730f02)) (q (w 0x1e4c01f8031052e 0x2e7c509877b0ec6 0x54135899b17ae 0x6c01080110ae6) (w 0x2443580290112 0x22a43a788b28053 0x2c020801b00aa 0xa601488608063))) (q (q (w 0x15440a874f1031 0xa401080070036 0x9ac0128000800f 0x6c0088573007a) (w 0x60148021093a 0x1c00080231129 0x21aa000c0290042 0x840148001000a)) (q (w 0x400680308003 0x7c004800b0052 0x6a003c8650003 0x6a005c015009e) (w 0x40054021949e 0x2c45a484268017 0x1e044ec812f0812 0x8e111821f00b2)))) (q (q (q (w 0xa005c00b10c5 0x21b2001c86d0886 0x2c186800b0122 0x156c1358056804b) (w 0x4428086a50a72 0x94014c01b0016 0x208a018cf19004b 0x21a438c80510196)) (q (w 0x6c005803110da 0x24a012c029004a 0x94005885f0022 0x9636c88aa8017) (w 0x2e431801f0015 0x2dd4345840b1251 0x7e39b804903b2 0x10346ce82d306dd))) (q (q (w 0xea014c3a30206 0x13ac07b40318b8a 0x2ccc06e80c28077 0x17c09781370fe6) (w 0xec5cf81271462 0x1c7402d80110a32 0x54005801b10da 0xd8c25882728077)) (q (w 0x2a01ec8bf02e2 0xcc51c403f80b6 0x3cfc0b4800f008a 0x219c3f980470152) (w 0xa5471c85ef1046 0x2ebc0fb80230506 0xf409181390656 0x2f5c5cf877b1426))))))) (q (q (q (q (w 0x33c01c80111336 0x2c3b4801b007e 0xec3528007002a 0x3c2e9801a801f) (w 0x3e4348861000e 0x3c011c00910d5 0x7a001c003001f 0xc40b38dd50592)) (q (w 0x1a9400385d30ad6 0x7e3bd8a13001e 0xc61d188af0521 0xa44ec802700b9) (w 0xf0c5098c950f42 0x266c018801f0746 0x1400883a317ae 0x174c35287690016))) (q (q (w 0xc00a800f000e 0x84004886b0036 0x36445940038022 0x1600188611156) (w 0x288c1c685251411 0x27f4387804b066a 0x2e001886e800f 0x1622180190009)) (q (w 0x92007c007110d 0x21b4002800f000e 0x1fca002cf190016 0x1f9c00d4007803a) (w 0x21a4405885f000e 0x2c42f80050056 0xb4434400590c6 0x217c405800b000a)))) (q (q (q (w 0xa54009804c800b 0x1e00d8d5f13ce 0x254031802f0b65 0xd416e833d1266) (w 0x47c2d9400f8002 0x6ec007806108a6 0xd41d180070fe6 0xcf405c801101a6)) (q (w 0x5c3e6848310da 0x49c34d8019006e 0x218c434800b000a 0x8c001801b0002) (w 0x311c10e87f28003 0xcf441186bb036e 0x2c00088690202 0x44527885f0036))) (q (w 0x2a000c41f0036 0x48001001a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h32 h36 h44 h58 h59 h64 h79 h92 h100 h122 h123 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u91 := (R (R (R Z4053 u27 27) u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751729 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3916,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u91 Z967 91),(R Z2063 u100 100),(R Z2776 u53 53)⟩,⟨⟨Z291,Z4124,Z291,Z291⟩,Z1180,(R Z2273 u100 100),(R u57 Z2924 57)⟩,⟨Z512,(R u85 Z1475 85),Z2388,Z3257⟩,⟨(R u79 Z753 79),(R u37 Z1875 37),Z2560,Z3557⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3944,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1013 u28 28) u148 148),Z2135,Z2806⟩,⟨⟨Z403,Z4146,Z403,Z403⟩,Z1218,(R u101 Z2317 101),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u79 Z556 79),(R Z1547 u96 96),Z2420,(R Z3312 u96 96)⟩,⟨(R u79 Z774 79),(R u101 Z1934 101),Z2610,Z3651⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4026,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,(R Z2169 u122 122),Z2841⟩,⟨Z459,(R u121 (R u91 Z1274 91) 121),Z2345,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R Z639 u5 5) u15 15),(R u32 Z1614 32),Z2462,Z3352⟩,⟨(R u79 Z810 79),(R u37 Z1972 37),Z2647,Z3747⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4104 u36 36) u100 100),(R Z163 u36 36),(R Z163 u36 36)⟩,Z1129,(R Z2219 u123 123),(R (R Z2884 u64 64) u184 184)⟩,⟨Z489,(R u92 (R u91 Z1372 91) 92),Z2366,(R Z3209 u122 122)⟩,⟨Z703,(R (R Z1760 u97 97) u100 100),Z2484,Z3489⟩,⟨(R Z906 u17 17),Z2025,Z2684,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3923,(R u65 Z19 65),(R u65 Z19 65)⟩,Z972,(R u57 Z2074 57),Z2791⟩,⟨⟨Z332,Z4130,Z332,Z332⟩,(R u32 Z1190 32),(R u37 Z2278 37),(R u57 Z2928 57)⟩,⟨(R (R Z538 u15 15) u27 27),(R u85 Z1487 85),(R Z2404 u15 15),(R Z3262 u123 123)⟩,⟨(R u79 Z759 79),(R u101 Z1891 101),(R (R Z2567 u58 58) u178 178),Z3610⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3952,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u92 Z1020 92),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2814⟩,⟨⟨(R u1 Z408 1),Z4153,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1227,Z2329,(R u57 Z3112 57)⟩,⟨Z566,(R Z1552 u96 96),(R u79 Z2426 79),Z3317⟩,⟨(R u32 Z789 32),(R u101 Z1938 101),(R (R Z2618 u59 59) u179 179),Z3666⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4033,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1083 21),Z2188,Z2851⟩,⟨Z469,Z1296,Z2349,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u79 Z647 79),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),Z2469,Z3413⟩,⟨Z818,(R u101 Z1986 101),Z2652,Z3756⟩⟩,⟨⟨⟨Z178,(R (R Z4110 u36 36) u100 100),Z178,Z178⟩,(R u21 Z1140 21),Z2250,Z2889⟩,⟨Z496,(R u92 (R u91 Z1422 91) 92),Z2370,Z3227⟩,⟨Z707,Z1784,Z2488,Z3498⟩,⟨Z922,(R Z2033 u36 36),(R Z2696 u100 100),Z3868⟩⟩⟩,⟨⟨⟨⟨Z35,Z3931,Z35,Z35⟩,(R u91 Z982 91),(R u121 Z2093 121),Z2795⟩,⟨⟨(R u79 Z343 79),Z4134,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u32 Z1196 32),(R u37 Z2290 37),(R u121 Z2941 121)⟩,⟨(R u79 Z545 79),Z1496,Z2411,Z3293⟩,⟨(R u79 Z764 79),(R u37 Z1906 37),(R Z2588 u122 122),Z3633⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3958,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1038,Z2154,Z2825⟩,⟨⟨(R u1 Z420 1),Z4165,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1235,Z2335,(R u121 Z3137 121)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z1579 u15 15) u27 27),Z2435,Z3321⟩,⟨Z795,Z1957,Z2630,Z3690⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4041,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1106 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z2858 u117 117)⟩,⟨Z473,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2354,Z3192⟩,⟨(R u79 Z656 79),Z1729,Z2474,Z3428⟩,⟨Z894,(R u101 Z1996 101),Z2660,Z3810⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4114,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1157 85),Z2256,Z2898⟩,⟨Z501,(R u92 (R u91 Z1429 91) 92),Z2374,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z718,Z1808,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3506⟩,⟨Z929,Z2047,Z2764,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3937,(R u1 Z43 1),(R u1 Z43 1)⟩,Z992,(R u121 Z2106 121),Z2799⟩,⟨⟨Z371,Z4140,Z371,Z371⟩,(R u32 Z1202 32),(R u101 Z2310 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u91 (R u79 Z550 79) 91),Z1543,(R u79 Z2415 79),Z3301⟩,⟨(R u79 Z768 79),(R u37 Z1911 37),(R Z2593 u122 122),Z3641⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4022 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1060 85),(R Z2164 u122 122),Z2837⟩,⟨(R u65 Z440 65),(R (R Z1256 u17 17) u27 27),Z2341,(R u121 Z3150 121)⟩,⟨(R u92 Z607 92),(R u91 (R u79 Z1596 79) 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3326⟩,⟨(R u79 Z804 79),(R u37 Z1961 37),(R Z2642 u123 123),Z3742⟩⟩,⟨⟨⟨Z149,Z4047,Z149,Z149⟩,(R u85 Z1110 85),Z2205,Z2869⟩,⟨Z479,Z1331,Z2359,Z3204⟩,⟨(R (R Z692 u30 30) u142 142),Z1755,Z2479,Z3449⟩,⟨Z899,Z2009,Z2675,Z3816⟩⟩,⟨⟨⟨Z285,Z4120,Z285,Z285⟩,(R u85 Z1168 85),Z2265,Z2909⟩,⟨Z505,Z1447,Z2382,Z3245⟩,⟨Z722,(R (R Z1813 u97 97) u100 100),Z2548,Z3522⟩,⟨Z943,Z2057,Z2768,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3917,(R u1 Z5 1),(R u1 Z5 1)⟩,Z969,Z2064,(R Z2777 u53 53)⟩,⟨⟨Z293,Z4125,Z293,Z293⟩,Z1182,(R Z2274 u100 100),(R u57 Z2925 57)⟩,⟨Z516,(R u85 Z1481 85),Z2390,(R Z3258 u123 123)⟩,⟨(R u79 Z755 79),(R u37 Z1879 37),(R (R Z2562 u58 58) u178 178),Z3560⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3949 u36 36) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1014 u28 28) u148 148),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2811⟩,⟨⟨Z404,Z4147,Z404,Z404⟩,Z1220,(R u101 Z2320 101),Z3105⟩,⟨(R u91 (R u79 Z557 79) 91),(R Z1548 u96 96),(R u79 Z2421 79),(R Z3314 u96 96)⟩,⟨(R u79 Z775 79),(R u101 Z1935 101),Z2613,Z3661⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4027,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1077 21),Z2170,Z2842⟩,⟨Z460,(R u121 (R u91 Z1277 91) 121),Z2346,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R Z640 u5 5) u15 15),(R (R u32 (R (R Z1627 u28 28) u30 30) 32) u160 160),Z2464,Z3357⟩,⟨(R u79 Z812 79),(R u37 Z1974 37),Z2648,Z3749⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4105 u36 36) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1130 21),(R Z2220 u123 123),(R (R Z2885 u64 64) u184 184)⟩,⟨Z491,(R u92 (R u91 Z1373 91) 92),Z2367,(R Z3210 u122 122)⟩,⟨Z704,(R (R Z1761 u97 97) u100 100),Z2485,Z3491⟩,⟨(R Z908 u17 17),Z2026,Z2686,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3928 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z979 91),(R u57 Z2076 57),Z2792⟩,⟨⟨Z333,Z4131,Z333,Z333⟩,(R u32 Z1191 32),(R u37 Z2281 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u79 Z539 79),(R u85 Z1488 85),(R Z2406 u15 15),(R Z3263 u123 123)⟩,⟨(R u79 Z760 79),(R u101 Z1895 101),Z2579,Z3612⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3953,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u92 Z1030 92),Z2144,Z2815⟩,⟨⟨(R u1 Z414 1),Z4162,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1230 u96 96),Z2330,(R u57 Z3117 57)⟩,⟨Z567,Z1553,(R u79 Z2427 79),Z3318⟩,⟨(R u32 Z791 32),(R u101 Z1939 101),(R (R Z2619 u59 59) u179 179),Z3668⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4038 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1103 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2852⟩,⟨Z470,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2351,Z3186⟩,⟨(R u79 Z648 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2471,Z3417⟩,⟨Z821,(R u101 Z1987 101),Z2654,Z3757⟩⟩,⟨⟨⟨Z179,(R (R Z4111 u36 36) u100 100),Z179,Z179⟩,(R u21 Z1142 21),Z2252,Z2893⟩,⟨Z497,(R u92 (R u91 Z1423 91) 92),Z2371,Z3231⟩,⟨Z709,Z1785,(R u57 Z2490 57),Z3500⟩,⟨Z925,(R Z2034 u36 36),(R Z2698 u100 100),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3932,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z985 u81 81),(R u121 Z2096 121),Z2796⟩,⟨⟨(R u79 Z344 79),Z4137,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u32 Z1197 32),(R Z2299 u173 173),(R u121 Z2942 121)⟩,⟨(R u91 Z546 91),Z1532,(R u79 Z2412 79),Z3295⟩,⟨(R u79 Z765 79),(R u37 Z1907 37),(R Z2589 u122 122),Z3635⟩⟩,⟨⟨⟨Z87,Z3959,Z87,Z87⟩,(R u21 Z1044 21),Z2156,(R Z2829 u53 53)⟩,⟨⟨(R u1 Z421 1),Z4166,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u57 Z1242 57),Z2336,(R u121 Z3138 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u91 (R u79 Z1591 79) 91),Z2437,Z3322⟩,⟨(R u32 Z796 32),Z1958,Z2636,Z3694⟩⟩,⟨⟨⟨Z139,Z4042,Z139,Z139⟩,(R u85 Z1107 85),Z2197,Z2859⟩,⟨Z474,(R u92 Z1325 92),Z2355,Z3193⟩,⟨(R Z669 u69 69),Z1732,Z2475,Z3430⟩,⟨Z896,(R u101 Z1997 101),Z2662,Z3811⟩⟩,⟨⟨⟨(R Z193 u100 100),Z4115,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 Z1158 85),Z2259,Z2906⟩,⟨Z502,(R u92 (R u91 Z1430 91) 92),Z2375,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z719,Z1809,Z2541,Z3517⟩,⟨(R Z930 u81 81),Z2051,Z2765,(R (R Z3906 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3938,(R u1 Z44 1),(R u1 Z44 1)⟩,Z995,(R u121 Z2109 121),(R Z2801 u117 117)⟩,⟨⟨Z400,Z4141,Z400,Z400⟩,Z1205,(R u101 Z2311 101),Z3052⟩,⟨(R u79 Z551 79),Z1544,Z2416,Z3302⟩,⟨(R u79 Z771 79),(R u37 Z1913 37),Z2594,Z3644⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4023,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1062 85),(R Z2166 u122 122),Z2838⟩,⟨(R u65 Z441 65),(R u121 (R u91 Z1265 91) 121),Z2342,(R Z3155 u117 117)⟩,⟨(R u92 Z610 92),(R u91 Z1597 91),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3327⟩,⟨(R u79 Z805 79),(R u37 Z1969 37),(R Z2644 u123 123),Z3743⟩⟩,⟨⟨⟨Z152,Z4048,Z152,Z152⟩,(R u85 Z1111 85),Z2211,(R (R Z2880 u64 64) u184 184)⟩,⟨Z481,(R Z1339 u122 122),Z2361,(R Z3205 u122 122)⟩,⟨Z698,Z1756,Z2480,Z3473⟩,⟨Z900,Z2011,Z2677,Z3817⟩⟩,⟨⟨⟨Z287,Z4121,Z287,Z287⟩,(R u85 Z1169 85),Z2268,Z2910⟩,⟨Z506,(R u21 Z1458 21),Z2383,Z3246⟩,⟨Z723,(R (R Z1814 u97 97) u100 100),Z2551,Z3524⟩,⟨Z946,(R Z2058 u100 100),Z2769,Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3918,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u91 Z970 91),(R u57 Z2067 57),(R Z2778 u53 53)⟩,⟨⟨(R Z298 u69 69),Z4126,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1187 32),(R Z2275 u100 100),(R u57 Z2926 57)⟩,⟨Z521,(R u85 Z1482 85),Z2394,(R Z3259 u123 123)⟩,⟨(R u79 Z756 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2563 u58 58) u178 178),Z3606⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3950,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1015 u28 28) u148 148),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2812⟩,⟨⟨Z405,Z4150,Z405,Z405⟩,Z1221,(R u101 Z2322 101),(R u57 Z3106 57)⟩,⟨(R u91 Z558 91),(R Z1549 u96 96),(R u79 Z2424 79),(R Z3315 u96 96)⟩,⟨(R u79 Z776 79),(R u101 Z1936 101),(R (R Z2615 u59 59) u179 179),Z3663⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4030,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1080 21),Z2181,Z2849⟩,⟨Z462,(R u121 Z1280 121),Z2347,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R Z644 u5 5) u15 15),(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),Z2467,Z3375⟩,⟨Z814,(R Z1983 u167 167),Z2649,Z3752⟩⟩,⟨⟨⟨Z172,(R (R Z4106 u36 36) u100 100),Z172,Z172⟩,(R u21 Z1131 21),(R Z2221 u123 123),Z2887⟩,⟨Z492,(R u92 (R u91 Z1375 91) 92),Z2368,Z3211⟩,⟨Z705,Z1765,Z2486,Z3495⟩,⟨Z920,Z2027,Z2688,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3929,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z980 91),(R u57 Z2080 57),Z2793⟩,⟨⟨(R u79 Z334 79),Z4132,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u32 Z1193 32),(R u37 Z2284 37),(R u121 Z2939 121)⟩,⟨(R u79 Z543 79),(R u85 Z1490 85),(R Z2408 u15 15),Z3291⟩,⟨(R u79 Z761 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2583,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3954,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u92 Z1033 92),Z2145,Z2823⟩,⟨⟨(R u1 Z415 1),Z4163,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1233 u96 96),Z2332,(R u57 Z3118 57)⟩,⟨Z576,(R u32 Z1557 32),(R u79 Z2428 79),Z3319⟩,⟨(R u32 Z793 32),(R u101 Z1940 101),Z2626,Z3670⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4039,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1104 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z2855 u117 117)⟩,⟨Z471,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2352,Z3187⟩,⟨Z650,(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),Z2472,Z3424⟩,⟨(R Z829 u96 96),(R u101 Z1988 101),Z2656,Z3769⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4112 u36 36) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1144 21),Z2253,Z2895⟩,⟨Z498,(R u92 (R u91 Z1424 91) 92),Z2372,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z714,(R (R Z1787 u33 33) u36 36),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3501⟩,⟨Z926,Z2045,(R Z2699 u100 100),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3933,(R u1 Z38 1),(R u1 Z38 1)⟩,Z989,(R u121 Z2100 121),Z2797⟩,⟨⟨(R u79 Z346 79),Z4138,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u32 Z1199 32),(R u101 Z2304 101),(R u121 Z2943 121)⟩,⟨Z547,Z1533,Z2413,Z3296⟩,⟨(R u79 Z766 79),(R u37 Z1908 37),(R Z2591 u122 122),Z3637⟩⟩,⟨⟨⟨Z88,Z3960,Z88,Z88⟩,(R u21 Z1046 21),Z2158,(R Z2830 u53 53)⟩,⟨⟨(R u65 Z434 65),Z4167,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1245 57),Z2339,(R u121 Z3143 121)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u91 Z1592 91),Z2439,Z3323⟩,⟨(R u32 Z797 32),(R u37 Z1959 37),Z2639,Z3696⟩⟩,⟨⟨⟨Z141,Z4043,Z141,Z141⟩,(R u85 Z1108 85),Z2198,Z2862⟩,⟨Z475,(R u92 Z1326 92),Z2356,Z3198⟩,⟨Z671,(R (R Z1734 u33 33) u36 36),Z2477,Z3441⟩,⟨Z897,(R u101 Z1998 101),Z2665,Z3813⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4116,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1159 85),Z2261,Z2907⟩,⟨Z503,(R u92 Z1434 92),Z2377,Z3239⟩,⟨Z720,Z1810,Z2544,Z3519⟩,⟨(R Z932 u81 81),Z2052,Z2766,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3939,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1001,(R Z2112 u97 97),(R Z2802 u117 117)⟩,⟨⟨Z401,Z4144,Z401,Z401⟩,Z1214,(R u101 Z2313 101),(R u92 Z3096 92)⟩,⟨(R u91 Z554 91),Z1545,(R u79 Z2417 79),Z3304⟩,⟨(R u79 Z772 79),(R u101 Z1932 101),Z2600,Z3645⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4024,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1066 85),(R Z2167 u122 122),Z2839⟩,⟨(R u65 Z450 65),(R u121 Z1268 121),Z2343,Z3158⟩,⟨(R u92 Z611 92),(R u91 (R u79 Z1598 79) 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3328⟩,⟨(R u79 Z807 79),(R u37 Z1970 37),(R Z2645 u123 123),Z3745⟩⟩,⟨⟨⟨Z155,Z4049,Z155,Z155⟩,(R u85 Z1112 85),Z2214,(R (R Z2881 u64 64) u184 184)⟩,⟨Z484,(R u92 (R u91 Z1369 91) 92),Z2362,(R Z3206 u122 122)⟩,⟨Z700,Z1757,Z2482,Z3475⟩,⟨Z901,Z2019,Z2678,Z3820⟩⟩,⟨⟨⟨Z288,Z4122,Z288,Z288⟩,(R u85 Z1170 85),(R Z2270 u100 100),Z2911⟩,⟨Z507,(R u21 Z1462 21),Z2385,Z3251⟩,⟨(R u79 Z751 79),(R (R Z1815 u97 97) u100 100),Z2553,Z3525⟩,⟨(R (R Z957 u17 17) u27 27),(R Z2060 u100 100),Z2770,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3922,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u91 Z971 91),(R u57 Z2070 57),Z2790⟩,⟨⟨(R u79 Z331 79),Z4129,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1188,Z2276,(R u57 Z2927 57)⟩,⟨(R (R Z533 u15 15) u27 27),(R u85 Z1484 85),Z2399,(R Z3260 u123 123)⟩,⟨(R u79 Z757 79),(R u101 Z1889 101),(R (R Z2565 u58 58) u178 178),Z3608⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3951,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u92 Z1017 92),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2813⟩,⟨⟨Z406,Z4152,Z406,Z406⟩,Z1224,Z2325,(R u57 Z3111 57)⟩,⟨Z565,(R Z1550 u96 96),Z2425,(R Z3316 u96 96)⟩,⟨Z777,(R u101 Z1937 101),(R (R Z2616 u59 59) u179 179),Z3665⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4032,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1082 21),Z2185,Z2850⟩,⟨Z463,Z1288,Z2348,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u79 Z645 79),(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),Z2468,Z3412⟩,⟨Z816,(R u101 Z1985 101),Z2651,Z3753⟩⟩,⟨⟨⟨Z173,(R (R Z4107 u36 36) u100 100),Z173,Z173⟩,(R u21 Z1133 21),(R Z2222 u123 123),Z2888⟩,⟨Z495,(R (R u91 Z1393 91) u123 123),Z2369,Z3226⟩,⟨Z706,Z1782,Z2487,Z3496⟩,⟨Z921,Z2031,Z2691,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3930,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z981,(R Z2086 u33 33),Z2794⟩,⟨⟨(R u79 Z335 79),Z4133,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1194,(R u37 Z2287 37),(R u121 Z2940 121)⟩,⟨(R u91 (R u79 Z544 79) 91),(R u85 Z1493 85),Z2409,Z3292⟩,⟨(R u79 Z763 79),Z1905,Z2586,Z3632⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3957,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u92 Z1035 92),Z2152,Z2824⟩,⟨⟨(R u1 Z417 1),Z4164,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1234 u96 96),Z2333,(R u121 Z3132 121)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u32 Z1562 32),Z2429,Z3320⟩,⟨(R u32 Z794 32),(R u101 Z1941 101),Z2627,Z3689⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4040,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1105 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z2856 u117 117)⟩,⟨Z472,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2353,Z3188⟩,⟨Z651,Z1712,Z2473,Z3427⟩,⟨Z883,(R u101 Z1995 101),Z2658,Z3773⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z4113 u36 36) u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1156 85),Z2255,Z2897⟩,⟨Z500,(R u92 (R u91 Z1428 91) 92),Z2373,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z715,(R (R Z1788 u33 33) u36 36),(R u121 Z2516 121),Z3505⟩,⟨Z927,Z2046,Z2753,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3936,(R u1 Z39 1),(R u1 Z39 1)⟩,Z990,(R u121 Z2102 121),Z2798⟩,⟨⟨(R Z349 u69 69),Z4139,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u32 Z1200 32),(R u101 Z2307 101),(R u121 Z2944 121)⟩,⟨(R u91 Z548 91),Z1536,Z2414,Z3298⟩,⟨(R u79 Z767 79),(R u37 Z1910 37),(R Z2592 u122 122),Z3639⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4017,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2161,(R Z2832 u53 53)⟩,⟨(R u65 Z437 65),(R u57 Z1254 57),Z2340,(R u121 Z3144 121)⟩,⟨(R u92 Z603 92),(R u79 Z1595 79),Z2444,Z3325⟩,⟨(R Z799 u15 15),(R u37 Z1960 37),(R Z2641 u123 123),Z3697⟩⟩,⟨⟨⟨Z146,Z4046,Z146,Z146⟩,(R u85 Z1109 85),Z2201,Z2863⟩,⟨Z478,(R u92 Z1328 92),Z2358,Z3199⟩,⟨Z684,(R (R Z1735 u33 33) u36 36),Z2478,Z3445⟩,⟨Z898,(R u101 Z2000 101),Z2674,Z3814⟩⟩,⟨⟨⟨Z284,Z4117,Z284,Z284⟩,(R u85 Z1167 85),Z2262,Z2908⟩,⟨Z504,(R (R u92 Z1446 92) u96 96),Z2380,Z3240⟩,⟨Z721,Z1811,Z2547,Z3521⟩,⟨Z936,Z2053,Z2767,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3943,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1011 u28 28) u148 148),Z2117,(R Z2803 u117 117)⟩,⟨⟨Z402,Z4145,Z402,Z402⟩,Z1215,(R u101 Z2316 101),(R u92 Z3097 92)⟩,⟨(R u91 (R u79 Z555 79) 91),Z1546,(R u79 Z2418 79),Z3307⟩,⟨(R u79 Z773 79),(R u101 Z1933 101),Z2606,Z3649⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4025,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2168 u122 122),Z2840⟩,⟨Z455,(R u121 Z1271 121),Z2344,Z3166⟩,⟨Z613,(R u79 Z1599 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3351⟩,⟨(R u79 Z808 79),(R u37 Z1971 37),(R Z2646 u123 123),Z3746⟩⟩,⟨⟨⟨Z158,(R (R Z4103 u36 36) u100 100),Z158,Z158⟩,Z1128,(R Z2217 u123 123),(R (R Z2883 u64 64) u184 184)⟩,⟨Z486,(R u92 (R u91 Z1370 91) 92),Z2365,(R Z3207 u122 122)⟩,⟨Z701,Z1758,Z2483,Z3488⟩,⟨Z903,Z2020,Z2680,Z3821⟩⟩,⟨⟨⟨Z290,Z4123,Z290,Z290⟩,(R u85 Z1171 85),(R Z2271 u100 100),(R u57 Z2923 57)⟩,⟨Z510,(R (R Z1470 u30 30) u157 157),Z2387,Z3252⟩,⟨(R u79 Z752 79),(R u37 Z1873 37),Z2557,Z3546⟩,⟨(R (R Z962 u17 17) u27 27),(R Z2062 u100 100),Z2771,Z3915⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
