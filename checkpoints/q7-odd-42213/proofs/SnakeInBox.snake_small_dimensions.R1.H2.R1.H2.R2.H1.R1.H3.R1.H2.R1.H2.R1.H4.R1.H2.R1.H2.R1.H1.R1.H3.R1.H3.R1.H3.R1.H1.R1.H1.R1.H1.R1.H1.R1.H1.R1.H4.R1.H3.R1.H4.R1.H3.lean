import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s2719865 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1925155) (lf 57349) (lf 57349)) (lf 97318121824393) (lf 4698177544) (lf 1958123)) (node (node (lf 756683911430455428) (lf 1925315) (lf 756683911430455428) (lf 756683911430455428)) (lf 62126769446959) (lf 5436448785) (lf 811059)) (node (lf 3691175943) (lf 855784546461073558) (lf 6376087635) (lf 141304358904001)) (node (lf 4362346513) (lf 140200686117047) (lf 123710025212065) (lf 3309923))) (node (node (node (lf 873787397950718084) (lf 1376363) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925293) (lf 1053962173398220994) (lf 1067481769849749676)) (node (node (lf 113811198713999) (lf 131956428636256) (lf 113811198713999) (lf 113811198713999)) (lf 106114751766673) (lf 1728595) (lf 1859763)) (node (lf 14563860617) (lf 1548349) (lf 53332555702301) (lf 3211529)) (node (lf 123708011454609) (lf 106115691323553) (lf 8634112179769926238370) (lf 100065222246416))) (node (node (node (lf 13221601413) (lf 105565330604086) (lf 13221601413) (lf 13221601413)) (lf 11879686285) (lf 15906611405) (lf 140203907735727)) (node (lf 5570207763) (lf 12550840499) (lf 990910679371776148) (lf 1007675)) (node (lf 119857237680274) (lf 4094009373) (lf 53332690001999) (lf 3162411)) (node (lf 10773348923200854310916) (lf 680003) (lf 61029808365639) (lf 100066027552796))) (node (node (node (lf 13355835527) (lf 126456722931776) (lf 13355835527) (lf 13355835527)) (lf 4228243471) (lf 16040730831) (lf 62129789599792)) (node (lf 10537312403) (lf 99517816152213) (lf 122609976631495) (lf 69827176546398)) (node (lf 8117414157133615939732) (lf 35738356211759) (lf 123710025162959) (lf 3162443)) (node (lf 10846928735012479320070) (lf 5839118407) (lf 9076843046387410583718) (lf 12214255651)))) (node (node (node (node (lf 548871) (lf 16107462768) (lf 548871) (lf 548871)) (lf 128104447385737) (lf 745549) (lf 7584194661)) (node (node (lf 86321394720901) (lf 17047249022) (lf 86321394720901) (lf 86321394720901)) (lf 62125695672337) (lf 6510223377) (lf 2056437)) (node (lf 12282159251) (lf 1107989974220062870) (lf 14832853203) (lf 141304291786944)) (node (lf 53328528777233) (lf 864796144299327662) (lf 141302345490593) (lf 3211631))) (node (node (node (lf 4630585349) (lf 100067638165556) (lf 4630585349) (lf 4630585349)) (lf 1532067) (lf 7315529805) (lf 62129856897071)) (node (node (lf 44533509398543) (lf 131956697071716) (lf 44533509398543) (lf 44533509398543)) (lf 132503030800529) (lf 1761491) (lf 16443547829)) (node (lf 972865490509791368) (lf 33539064504349) (lf 15101305051) (lf 3326229)) (node (lf 319523) (lf 141300197728433) (lf 59380406698052) (lf 117657408552976))) (node (node (node (lf 7231862348606289805445) (lf 123157516910646) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906218149) (lf 1695823) (lf 131407143362735)) (node (lf 10403111059) (lf 12550824083) (lf 1098999269854576788) (lf 17114816699)) (node (lf 33537319477275) (lf 103916399665309) (lf 6510338127) (lf 3326251)) (node (lf 99517145063557) (lf 1728707) (lf 60480052543526) (lf 117658213859356))) (node (node (node (lf 7305658333200028598407) (lf 139650862661696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819243183) (lf 13893165199) (lf 141303419314353)) (node (lf 1286293) (lf 1098977826827436180) (lf 8191327264458147414166) (lf 141304358985967)) (node (lf 6375612443) (lf 69823350956079) (lf 140202699579599) (lf 3293515)) (node (lf 127005338443943) (lf 5839052807) (lf 128108608659625) (lf 548899)))) (node (node (node (node (lf 1204357) (lf 12215189558) (lf 1204357) (lf 1204357)) (lf 8560081976655523119240) (lf 1679555) (lf 7584194605)) (node (node (lf 918828891648401540) (lf 14362173526) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751783081) (lf 123709085573265) (lf 2056439)) (node (lf 14429905047) (lf 4501284810151336230938) (lf 14967070875) (lf 3187075)) (node (lf 12953329821) (lf 35738289143856) (lf 8302034753247350751392) (lf 3252619))) (node (node (node (lf 4630814725) (lf 117659824472116) (lf 4630814725) (lf 4630814725)) (lf 3288703013) (lf 3984911095072614285324) (lf 69826438291503)) (node (node (lf 6493974569610265067656) (lf 131956831289446) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8855301943827497320592) (lf 14430134419) (lf 17114783927)) (node (lf 118757994430600) (lf 35738221977629) (lf 15101304989) (lf 3227941)) (node (lf 1368227) (lf 1153027620231151792) (lf 128108474179749) (lf 9664552976))) (node (node (node (lf 2617434119) (lf 15772074038) (lf 2617434119) (lf 2617434119)) (lf 1433647) (lf 6375989319) (lf 9372022478413690945710)) (node (lf 1220629) (lf 33538661834773) (lf 47834326425623) (lf 8255152189)) (node (lf 51131384602653) (lf 103915996946589) (lf 8523604059) (lf 3309873)) (node (lf 125905692565637) (lf 5167947781) (lf 135805726957799) (lf 10469859356))) (node (node (node (lf 1188959098322862084) (lf 15033983072) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11745419407) (lf 1712209) (lf 8892402629997261095088)) (node (lf 99516339626117) (lf 34638307680279) (lf 9076798001593970114710) (lf 140203773386943)) (node (lf 4228079639) (lf 8523341883) (lf 53332690051153) (lf 3277139)) (node (lf 127005875364007) (lf 56630687883271) (lf 128108541542568) (lf 14362001443)))) (node (node (node (node (lf 1335431) (lf 14362673238) (lf 1335431) (lf 1335431)) (lf 10994736881380318609442) (lf 1794255) (lf 132507057823949)) (node (node (lf 1140973575) (lf 125359358771296) (lf 1140973575) (lf 1140973575)) (lf 132504104607919) (lf 132506252353681) (lf 2056419)) (node (lf 10805764245) (lf 16845873339) (lf 1810525) (lf 3260675)) (node (lf 123708011454621) (lf 35738154827808) (lf 9445746396616225063072) (lf 9663963152))) (node (node (node (lf 11074084997) (lf 12080472116) (lf 11074084997) (lf 11074084997)) (lf 7315234853) (lf 14027432077) (lf 140203907735783)) (node (node (lf 7674638256168252850312) (lf 17046683755) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3557187603) (lf 16443482329) (lf 1144050110474928310)) (node (lf 10404369013426366930962) (lf 4362575901) (lf 1826911) (lf 3211559)) (node (lf 29140078338053) (lf 1153027620096835744) (lf 9003056068993060733092) (lf 10469269532))) (node (node (node (lf 11208302727) (lf 13087801408) (lf 11208302727) (lf 11208302727)) (lf 7449485359) (lf 7449731087) (lf 62129856716849)) (node (lf 10537312403) (lf 29140413874196) (lf 51682885550102) (lf 8188035132)) (node (lf 121508719730843) (lf 1564735) (lf 8523604047) (lf 3227973)) (node (lf 8412526040113556504708) (lf 13758931077) (lf 131407143297191) (lf 1376291))) (node (node (node (lf 9731907717) (lf 15436636262) (lf 9731907717) (lf 9731907717)) (lf 16040452239) (lf 62128917192783) (lf 1007715)) (node (lf 1237015) (lf 30239925518358) (lf 1843417) (lf 9445881521099197104318)) (node (lf 423372451980951566) (lf 8523341871) (lf 53332622934048) (lf 3342685)) (node (lf 8486322024707295297670) (lf 963883583311200390) (lf 909419) (lf 15301640227))))) (node (node (node (node (node (lf 155653) (lf 1335403) (lf 155653) (lf 155653)) (lf 128104984289447) (lf 5369282568) (lf 1925347)) (node (node (lf 1155085) (lf 16107044931) (lf 1155085) (lf 1155085)) (lf 62125695688721) (lf 62128917192781) (lf 679987)) (node (lf 5838659591) (lf 1107989974220161190) (lf 6376087579) (lf 141304358772929)) (node (lf 6509830161) (lf 140200686117039) (lf 123710025179297) (lf 3178861))) (node (node (node (lf 1089541) (lf 1925288) (lf 1089541) (lf 1089541)) (lf 1433763) (lf 1679437) (lf 1957999)) (node (node (lf 113811198697607) (lf 139653010145376) (lf 113811198697607) (lf 113811198697607)) (lf 132504104607917) (lf 6107619411) (lf 1728691)) (node (lf 10805747849) (lf 35738222026805) (lf 6510321693) (lf 3211535)) (node (lf 1008911880453062800) (lf 141300197744817) (lf 1876069) (lf 105562780467216))) (node (node (node (lf 11074183301) (lf 12214362166) (lf 11074183301) (lf 11074183301)) (lf 15906250925) (lf 14832738445) (lf 132507191861423)) (node (lf 10134659219) (lf 12148170899) (lf 1098999269854691476) (lf 8523833435)) (node (lf 119859250954395) (lf 95507501207548606221221916) (lf 69825498701911) (lf 3195179)) (node (lf 99517413531813) (lf 811075) (lf 61029808365607) (lf 105563585773596))) (node (node (node (lf 11208417415) (lf 12885778496) (lf 11208417415) (lf 11208417415)) (lf 7449600047) (lf 14027448463) (lf 62129655382064)) (node (lf 12147925139) (lf 846776247694688404) (lf 118211661586583) (lf 69827176546366)) (node (lf 8117414157133615890572) (lf 4362592311) (lf 140202833862871) (lf 3195211)) (node (lf 10847144907794593103878) (lf 6912860231) (lf 9076870068535266164902) (lf 12215148598)))) (node (node (node (node (lf 548883) (lf 17046683683) (lf 548883) (lf 548883)) (lf 128104984289417) (lf 647235) (lf 62129722662989)) (node (node (lf 95117487743109) (lf 123159664394326) (lf 95117487743109) (lf 95117487743109)) (lf 62126769446929) (lf 7583965201) (lf 2007267)) (node (lf 14429642899) (lf 9076653868811560468630) (lf 16846135515) (lf 141304291655872)) (node (lf 53330676293661) (lf 1144019871287689390) (lf 141302345474257) (lf 3285391))) (node (node (node (lf 2483134469) (lf 105565196386356) (lf 2483134469) (lf 2483134469)) (lf 1925307) (lf 6241755205) (lf 69826572574799)) (node (node (lf 26940249612297) (lf 139653278580836) (lf 26940249612297) (lf 26940249612297)) (lf 132504104607889) (lf 1794259) (lf 2007221)) (node (lf 118757994446996) (lf 4094124085) (lf 123709890977949) (lf 3293467)) (node (lf 417827) (lf 141300197728417) (lf 59380406698020) (lf 123154966773776))) (node (node (node (lf 1105927) (lf 125356540198966) (lf 1105927) (lf 1105927)) (lf 12684992653) (lf 5436465223) (lf 140203773255855)) (node (lf 12013723795) (lf 6863008549520194945170) (lf 1761367) (lf 16846119099)) (node (lf 51129505521691) (lf 106115557138605) (lf 8523620447) (lf 3178801)) (node (lf 125906229469349) (lf 1859779) (lf 56631426072614) (lf 123155772080156))) (node (node (node (lf 1122313) (lf 14362001475) (lf 1122313) (lf 1122313)) (lf 11879702671) (lf 16040845519) (lf 132506789224625)) (node (lf 12147925125) (lf 9002857884217955877012) (lf 9076798002144061571222) (lf 141304358953199)) (node (lf 4228128791) (lf 8523358271) (lf 1008928926708973774) (lf 3342667)) (node (lf 100616656707719) (lf 6912794631) (lf 132506789404841) (lf 1597475)))) (node (node (node (node (lf 1335429) (lf 12886278208) (lf 1335429) (lf 1335429)) (lf 1044928033423917192) (lf 1794253) (lf 7315693645)) (node (node (lf 918828892453732493) (lf 15772336214) (lf 918828892453732493) (lf 918828892453732493)) (lf 97318524493969) (lf 132506252353741) (lf 2023651)) (node (lf 118209782145171) (lf 12819341499) (lf 14698569883) (lf 3195139)) (node (lf 15100813469) (lf 35738289143840) (lf 9445746397716005191840) (lf 3187075))) (node (node (node (lf 2508919334607006007301) (lf 123157382692916) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 4094042157) (lf 14027432133) (lf 110620845065368920025317422)) (node (node (lf 7674566190327676371080) (lf 139653412798566) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1466419) (lf 14698569875) (lf 16577781975)) (node (lf 1269787) (lf 4362575925) (lf 123709890863261) (lf 3260709)) (node (lf 1466531) (lf 1153027620231151776) (lf 9003074085041039229124) (lf 15771762704))) (node (node (node (lf 4764917767) (lf 131953610063926) (lf 4764917767) (lf 4764917767)) (lf 3288719399) (lf 7449731143) (lf 1974385)) (node (lf 29139004465171) (lf 29140480991253) (lf 51682885648454) (lf 7315628093)) (node (lf 51131384569877) (lf 864795044787683500) (lf 69825364418639) (lf 3178813)) (node (lf 125906229436549) (lf 6778560517) (lf 131407277777095) (lf 15771861020))) (node (node (node (lf 9731907719) (lf 15301640259) (lf 9731907719) (lf 9731907719)) (lf 16040452263) (lf 6510223439) (lf 9445818464107209818288)) (node (lf 10537312389) (lf 34638307581975) (lf 15101272279) (lf 9445881521099734106334)) (node (lf 6375858199) (lf 4228309039) (lf 53332690051105) (lf 3293523)) (node (lf 127005875298439) (lf 127008023109831) (lf 131957033566376) (lf 14362632278)))) (node (node (node (node (lf 1597575) (lf 15033761888) (lf 1597575) (lf 1597575)) (lf 1433773) (lf 1925327) (lf 132507057823917)) (node (node (lf 5301739535) (lf 126458870415456) (lf 5301739535) (lf 5301739535)) (lf 106114751766697) (lf 1080987069898670284) (lf 2056403)) (node (lf 10134659209) (lf 12819325083) (lf 6510321755) (lf 3293443)) (node (lf 12953329809) (lf 106115691421873) (lf 6913040483) (lf 10939924496))) (node (node (node (lf 13221568645) (lf 15772057652) (lf 13221568645) (lf 13221568645)) (lf 7315365933) (lf 14832738501) (lf 132507192058063)) (node (node (lf 7674638256168252833928) (lf 17047576702) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959873587) (lf 14564237461) (lf 2056315)) (node (lf 102814874558611) (lf 33538661785629) (lf 53332690034775) (lf 3227943)) (node (lf 55528894341157) (lf 1597507) (lf 9003074083391570215076) (lf 10940022812))) (node (node (node (lf 13355786375) (lf 117660629778496) (lf 13355786375) (lf 13355786375)) (lf 4228243495) (lf 4058707078566841466894) (lf 62129722499121)) (node (lf 12147925139) (lf 270245118056103956) (lf 122610110881991) (lf 7248511036)) (node (lf 121508719763613) (lf 35738356244535) (lf 105785658228184424664186958) (lf 3260741)) (node (lf 1368103) (lf 15369543813) (lf 9076870068535266394310) (lf 1376419))) (node (node (node (lf 92918464454789) (lf 876611) (lf 92918464454789) (lf 92918464454789)) (lf 8781505959783715618958) (lf 53331750412305) (lf 1007699)) (node (lf 3691175955) (lf 34088551759894) (lf 1794139) (lf 9445881518900173848766)) (node (lf 1318945) (lf 106115691405495) (lf 436900847076114464) (lf 3318163)) (node (lf 97318121824421) (lf 1035941177349128326) (lf 876643) (lf 15302156388))))) (node (node (node (node (node (lf 548869) (lf 1925283) (lf 548869) (lf 548869)) (lf 97318121808009) (lf 5369266184) (lf 2056427)) (node (node (lf 15944059559941) (lf 16107724912) (lf 15944059559941) (lf 15944059559941)) (lf 35737416605713) (lf 53331750395921) (lf 67076786634802)) (node (lf 5838921751) (lf 1107989974220161174) (lf 4501428942933745877018) (lf 141303419248833)) (node (lf 6510092321) (lf 140200551866551) (lf 141302345490641) (lf 3309933))) (node (node (node (lf 1409359877) (lf 16107503728) (lf 1409359877) (lf 1409359877)) (lf 1532079) (lf 5436448837) (lf 69826572574823)) (node (node (lf 113261375774854) (lf 126459138850916) (lf 113261375774854) (lf 113261375774854)) (lf 106114751733905) (lf 5839151123) (lf 9224480056518695862450)) (node (lf 14563942537) (lf 35738222026781) (lf 6241755165) (lf 3178773)) (node (lf 1335331) (lf 141300197744801) (lf 59930162520101) (lf 9664225296))) (node (node (node (lf 13221666949) (lf 13087719478) (lf 13221666949) (lf 13221666949)) (lf 12684992677) (lf 15906480269) (lf 140203773452495)) (node (lf 10403094675) (lf 12550856883) (lf 1098997070428668052) (lf 8523833403)) (node (lf 119859250946194) (lf 106115557187765) (lf 6510338135) (lf 3244331)) (node (lf 95119098552453) (lf 1614019) (lf 61029808136231) (lf 10469531676))) (node (node (node (lf 13355901063) (lf 15772155968) (lf 13355901063) (lf 13355901063)) (lf 4058562945784431820814) (lf 14966972615) (lf 132507192107217)) (node (lf 10537312389) (lf 1098981675319574692) (lf 122609976533143) (lf 69827176415294)) (node (lf 2214813719) (lf 69823350956087) (lf 140202833862863) (lf 3244363)) (node (lf 100617059377319) (lf 5302181895) (lf 9076870067985174806694) (lf 12885426211)))) (node (node (node (node (lf 9518817198302440767492) (lf 17046986878) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 792726454291169416) (lf 12175328519692063703106) (lf 62129722662957)) (node (node (lf 95118293082253) (lf 125358687682646) (lf 95118293082253) (lf 95118293082253)) (lf 11215908654132681342992) (lf 62128917192721) (lf 2007251)) (node (lf 12282159239) (lf 1531963) (lf 14832853147) (lf 141303352131776)) (node (lf 53330676293649) (lf 1144019321196298414) (lf 123709890896033) (lf 3309935))) (node (node (node (lf 2483200005) (lf 12080144436) (lf 2483200005) (lf 2483200005)) (lf 1053944579064430754) (lf 7315497029) (lf 69826572574767)) (node (node (lf 44533509398537) (lf 15435915366) (lf 44533509398537) (lf 44533509398537)) (lf 8855301943827497320616) (lf 1728659) (lf 17114783975)) (node (lf 118757323341960) (lf 4094124061) (lf 14832853149) (lf 3178789)) (node (lf 811043) (lf 141300197630113) (lf 55531914428452) (lf 125353990062096))) (node (node (node (lf 1543577607) (lf 126456051843126) (lf 1543577607) (lf 1543577607)) (lf 15906349229) (lf 6376005711) (lf 8855513644349823500462)) (node (lf 12013756563) (lf 1482805) (lf 52232641470535) (lf 1144052309766652090)) (node (lf 33537319477269) (lf 106115557138589) (lf 69825364451415) (lf 3211569)) (node (lf 125905424130181) (lf 1613893) (lf 60480052314150) (lf 125354795368476))) (node (node (node (lf 1140924423) (lf 14362894422) (lf 1140924423) (lf 1140924423)) (lf 16040468655) (lf 14966972559) (lf 9445818464107210014928)) (node (lf 1220741) (lf 1098981675319459988) (lf 9076770979996205891734) (lf 141304358756543)) (node (lf 6375612439) (lf 4228341815) (lf 1144037465621479630) (lf 3162451)) (node (lf 127005875314855) (lf 56630687948871) (lf 132506789388457) (lf 1335363)))) (node (node (node (node (lf 1597573) (lf 1376323) (lf 1597573) (lf 1597573)) (lf 1044931881915957384) (lf 1925325) (lf 7315693613)) (node (node (lf 918828892453707908) (lf 131955757547606) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030849705) (lf 123709085556881) (lf 2023635)) (node (lf 118209782145159) (lf 12685107379) (lf 16846119067) (lf 3227907)) (node (lf 106113677893777) (lf 292768064666468384) (lf 9445746397716005126304) (lf 3219847))) (node (node (node (lf 9463472261) (lf 125356405981236) (lf 9463472261) (lf 9463472261)) (lf 7315267629) (lf 14832771277) (lf 110621361578709332567638062)) (node (node (lf 7674638247921714299016) (lf 16107044971) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3691421747) (lf 14832836819) (lf 16577781943)) (node (lf 3959660571) (lf 35738221912093) (lf 14832738461) (lf 3309861)) (node (lf 1859747) (lf 9445602264933595480224) (lf 9003074085041039229092) (lf 131951059927056))) (node (node (node (lf 4765048839) (lf 139650191573046) (lf 4765048839) (lf 4765048839)) (lf 4228259887) (lf 5302181903) (lf 62129856946257)) (node (lf 29139004465157) (lf 32988906012708) (lf 51682885648406) (lf 8188166236)) (node (lf 2213753419977885646860) (lf 864795044787617948) (lf 6376054863) (lf 3350935)) (node (lf 6641602578041397330052) (lf 11953940561512599404548) (lf 131407277777063) (lf 131951865233436))) (node (node (node (lf 92918464454791) (lf 15302418532) (lf 92918464454791) (lf 92918464454791)) (lf 12819226767) (lf 7583965263) (lf 9445818464106941382832)) (node (lf 12147990677) (lf 34088551858214) (lf 1777879) (lf 9445881521099734106302)) (node (lf 279240770828025870) (lf 69823216672815) (lf 53332555735073) (lf 3178845)) (node (lf 8486322024707362447522) (lf 127008023044231) (lf 1925227) (lf 15033172003)))) (node (node (node (node (lf 1335443) (lf 15302197348) (lf 1335443) (lf 1335443)) (lf 1417379) (lf 1794243) (lf 132507057627309)) (node (node (lf 9961593105863934074886) (lf 15033262176) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 97318390276241) (lf 1008921229322190992) (lf 2056371)) (node (lf 10805764233) (lf 12550824091) (lf 6241869853) (lf 3326211)) (node (lf 15100813457) (lf 106115691421857) (lf 106993846205060452603936802) (lf 11275468816))) (node (node (node (lf 10000375941) (lf 131953475846196) (lf 10000375941) (lf 10000375941)) (lf 11879686309) (lf 15906480325) (lf 132507192058031)) (node (node (lf 1204243) (lf 139654083887216) (lf 1204243) (lf 1204243)) (lf 3691405331) (lf 16443482309) (lf 1040507)) (node (lf 120409073885339) (lf 4094074925) (lf 69825498701915) (lf 3309863)) (node (lf 55528894275589) (lf 565315) (lf 9003074085041038983332) (lf 11275567132))) (node (node (node (lf 10134610055) (lf 123158187999296) (lf 10134610055) (lf 10134610055)) (lf 3154436111) (lf 14027448519) (lf 62129789829200)) (node (lf 1220755) (lf 32988905898004) (lf 135804250415303) (lf 2089087)) (node (lf 6936696433977169445004) (lf 4362592315) (lf 123710025195735) (lf 3293509)) (node (lf 56628540203047) (lf 1026932878448541828) (lf 9076870068535266394278) (lf 12080021539))) (node (node (node (lf 11342520453) (lf 1925187) (lf 11342520453) (lf 11342520453)) (lf 1450033) (lf 6510223437) (lf 1007667)) (node (lf 5838659603) (lf 100617327796375) (lf 6376104027) (lf 9408965512754617893054)) (node (lf 4362346525) (lf 140200686117051) (lf 53332622835744) (lf 3342687)) (node (lf 92919941079177) (lf 1035945575395639430) (lf 1007723) (lf 15435874339))))) (node (node (node (node (node (lf 155655) (lf 16107044899) (lf 155655) (lf 155655)) (lf 128104984289445) (lf 647245) (lf 1941613)) (node (node (lf 42333143965709) (lf 17046683715) (lf 42333143965709) (lf 42333143965709)) (lf 62126769446957) (lf 7584096337) (lf 2023669)) (node (lf 47832446984199) (lf 1107986125593821334) (lf 14967087323) (lf 141304291786976)) (node (lf 35736342732817) (lf 140200551833775) (lf 123710025113761) (lf 3342701))) (node (node (node (lf 2483101701) (lf 17047027838) (lf 2483101701) (lf 2483101701)) (lf 1925295) (lf 6241787981) (lf 62129856897103)) (node (node (lf 1187857) (lf 15772450916) (lf 1187857) (lf 1187857)) (lf 132504104607913) (lf 12470404365078690807826) (lf 2007269)) (node (lf 87970997764232) (lf 4362575931) (lf 12839366271999406604316) (lf 3277077)) (node (lf 303139) (lf 106115557105825) (lf 59930162274341) (lf 13087408144))) (node (node (node (lf 13221798021) (lf 117659958689846) (lf 13221798021) (lf 13221798021)) (lf 11611185293) (lf 8707854109071898083468) (lf 140203773452463)) (node (lf 12013707411) (lf 12282388627) (lf 1098999269451923604) (lf 17114816731)) (node (lf 1286173) (lf 106115557187741) (lf 69825498701903) (lf 3309867)) (node (lf 125905692598437) (lf 1630403) (lf 60480052543558) (lf 13087506460))) (node (node (node (lf 13356032135) (lf 131954281152576) (lf 13356032135) (lf 13356032135)) (lf 11879702695) (lf 16040714439) (lf 141303419314385)) (node (lf 12147990677) (lf 1098981675319574676) (lf 9076798002144061571270) (lf 69826371108926)) (node (lf 4228128795) (lf 4362592303) (lf 140202699612375) (lf 3260747)) (node (lf 96218610196615) (lf 6912925767) (lf 132506789404901) (lf 12886237248)))) (node (node (node (node (lf 1106053) (lf 12080971828) (lf 1106053) (lf 1106053)) (lf 1044931881915957412) (lf 1695949) (lf 7584194637)) (node (node (lf 112710479126669) (lf 126458199326806) (lf 112710479126669) (lf 112710479126669)) (lf 11216124826914795126800) (lf 132506252353743) (lf 2007219)) (node (lf 14429642887) (lf 4228358203) (lf 16846151899) (lf 3162371)) (node (lf 10805813393) (lf 1581121) (lf 9445746397716005191888) (lf 3342703))) (node (node (node (lf 4630683653) (lf 13087703092) (lf 4630683653) (lf 4630683653)) (lf 1417261) (lf 7315628109) (lf 69826438291535)) (node (node (lf 2951623176328392572936) (lf 15772467302) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 8855234388183685070992) (lf 14698602707) (lf 17114783959)) (node (lf 118757994446984) (lf 35738221977645) (lf 15101305037) (lf 3195173)) (node (lf 1351843) (lf 869299194305052832) (lf 59380406452260) (lf 126453501706256))) (node (node (node (lf 2617319431) (lf 12214689846) (lf 2617319431) (lf 2617319431)) (lf 15906218125) (lf 7449747535) (lf 9372026984762365821102)) (node (lf 7748434236364146507923) (lf 33538661834789) (lf 52232641470487) (lf 8255283293)) (node (lf 51129505521685) (lf 106115557073053) (lf 6376087639) (lf 3244337)) (node (lf 125906229502117) (lf 6778626117) (lf 495452590436827174) (lf 126454307012636))) (node (node (node (lf 1140924421) (lf 15033172035) (lf 1140924421) (lf 1140924421)) (lf 12819226791) (lf 16040714383) (lf 9445818464107210014896)) (node (lf 1482901) (lf 1499191) (lf 9076798002144061472918) (lf 140204310388927)) (node (lf 6375858209) (lf 69823216705591) (lf 1843297) (lf 3227987)) (node (lf 127004935774343) (lf 56630151012359) (lf 131957033582820) (lf 1597603)))) (node (node (node (node (lf 1204359) (lf 1597608) (lf 1204359) (lf 1204359)) (lf 1044931881915941000) (lf 1695939) (lf 110016382146554406048989228)) (node (node (lf 1171471) (lf 139652339056726) (lf 1171471) (lf 1171471)) (lf 106114751783057) (lf 132505178579089) (lf 2023603)) (node (lf 963870385950048390) (lf 12685107355) (lf 9224371956933029675162) (lf 3252619)) (node (lf 123705863938193) (lf 35738289045536) (lf 9445746397715736690848) (lf 85771570872336))) (node (node (node (lf 10000343173) (lf 126455917625396) (lf 10000343173) (lf 10000343173)) (lf 4094009381) (lf 15906513101) (lf 110621361574202983892762670)) (node (node (lf 7674638256168252850316) (lf 16108052592) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3959857203) (lf 14832836805) (lf 16577650871)) (node (lf 6107144219) (lf 4362575917) (lf 1008927827197264028) (lf 3326245)) (node (lf 1351717) (lf 1153027620231053472) (lf 8707908163813707907236) (lf 139647641436176))) (node (node (node (lf 10134560903) (lf 12885450816) (lf 10134560903) (lf 10134560903)) (lf 3288719375) (lf 7449862223) (lf 62129856946225)) (node (lf 1243008891726479364) (lf 32988906012692) (lf 47834259308566) (lf 8188166204)) (node (lf 88521223397517) (lf 851282596235411612) (lf 8523604055) (lf 3178821)) (node (lf 8412490009117514285188) (lf 15369609413) (lf 128108608413863) (lf 139648446742556))) (node (node (node (lf 11342520455) (lf 15435874371) (lf 11342520455) (lf 11342520455)) (lf 16040583343) (lf 5436465169) (lf 9445818463007429755056)) (node (lf 12147925125) (lf 34088551858198) (lf 15101272279) (lf 9445881521099733975230)) (node (lf 423372451980984334) (lf 8523341879) (lf 53332622934096) (lf 3277149)) (node (lf 8486285992611741450374) (lf 1035945575865442498) (lf 893035) (lf 15033720928)))) (node (node (node (node (lf 1597587) (lf 15436415078) (lf 1597587) (lf 1597587)) (lf 1532077) (lf 1925339) (lf 1080994218401956012)) (node (node (lf 113809185431687) (lf 15772418144) (lf 113809185431687) (lf 113809185431687)) (lf 132503030833321) (lf 1080978823360118928) (lf 1859795)) (node (lf 14563942551) (lf 16845856923) (lf 6510321741) (lf 3350935)) (node (lf 15101075617) (lf 141300197744829) (lf 15504023779) (lf 98965710602256))) (node (node (node (lf 11074117765) (lf 139650057355316) (lf 11074117765) (lf 11074117765)) (lf 12685025453) (lf 13758931085) (lf 140203907735759)) (node (lf 1543675923) (lf 12282405043) (lf 1098999269854691524) (lf 1007707)) (node (lf 102265051635858) (lf 4094074909) (lf 6510338139) (lf 3326247)) (node (lf 10773132750418740527108) (lf 581699) (lf 1892455) (lf 98966515908636))) (node (node (node (lf 11208351879) (lf 125357211287616) (lf 11208351879) (lf 11208351879)) (lf 7449468967) (lf 14966989007) (lf 62129789829168)) (node (lf 99516339626131) (lf 103915996995749) (lf 119311441649815) (lf 69826438225983)) (node (lf 8117288054694580748428) (lf 69823350956091) (lf 140202833862875) (lf 3342661)) (node (lf 56628540137479) (lf 1630279) (lf 8781695141208057757862) (lf 12080930868))) (node (node (node (lf 11342585993) (lf 1597547) (lf 11342585993) (lf 11342585993)) (lf 35737416622097) (lf 7583965261) (lf 811091)) (node (lf 47832446984211) (lf 105015642742935) (lf 6241869907) (lf 141304358904033)) (node (lf 6509830173) (lf 106115691372719) (lf 53332488618016) (lf 3228003)) (node (lf 128104447402149) (lf 5369282628) (lf 1941739) (lf 15436374118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5f445fc3630725 0x230e1f384d29183 0xc0618086970611 0xb8e171868f05d9) (w 0xb8a176c2bf0609 0x1b92184c0f10392 0x231e1bb88c58d7a 0x23261be83830459)) (q (w 0x1662465c67b0dc9 0x10fc04848cd8e06 0x23462a284d8919f 0x139a469c34d05cd) (w 0xbe246ac6af0ad2 0x231a46bc5cb0d02 0x147c2bc48d98a96 0x16dc34585bc91b7))) (q (q (w 0x1c4439681c08b6f 0xeba2dec00d0e1e 0x1a842ee42018402 0x189437148dd8d2e) (w 0x1a5434d86f291bf 0x58c18b814491c3 0x19f417b48e382be 0x239e34184d491cb)) (q (w 0x1306264868d0981 0xbda264c69b0985 0x23ae08288e9856a 0x1b62476c6af09d5) (w 0x41426b48ef8d7a 0x13a434a84ee91e3 0x13be2cd85c689d3 0x1d8a479c0ef0985)))) (q (q (q (w 0x13e440d48f58f2a 0x23e6381859291ef 0x1b8247dc67f09a5 0x19ec37048fd8d7a) (w 0x1b8a480c4d311ff 0x1aac47949038d7a 0x72c453822c91e7 0x1b92482c1af0386)) (q (w 0x242635e890786ca 0x1efa485c1c30459 0xa6c116490d81de 0x244615a82d8921f) (w 0x976130825d05e9 0xe5a130c2a70771 0x3bc407491386b2 0x245e0778828922b))) (q (q (w 0x1da248cc0ef107d 0x86420687470ef6 0x24760f583069237 0x247e07182c305cd) (w 0x115622a84591201 0x1d2222cc2a70761 0x20aa3a4c2190e3e 0x12a426149018322)) (q (w 0x248e35883049243 0x7ac18049258702 0x24a61638304924f 0x2432495c6810b59) (w 0x1894373490d81d2 0x24be15f82e6925b 0x8f411649318d56 0x24d60f283009267))))) (q (q (q (q (w 0x15f249bc3850459 0x67c41549398a72 0x67c42d493b9066 0x64442e493d9116) (w 0x6c4109493f8326 0x64c0944941835e 0x251636186e49287 0x251e34a86a3060d)) (q (w 0x8624a4c6b1060d 0x9bc1c647478e8e 0x10ec210494b8626 0x165c2cc84650a0e) (w 0xa6c0e18216929b 0x254615383b6929f 0x8b403182910429 0x250406582c1022e))) (q (q (w 0x39c0984941929e 0x1adc183494f8322 0x6c40d987e312a7 0x434084802092ab) (w 0x1b624abc88910aa 0x1b624acc523067e 0x1ac098495b8a46 0x257e28c86d892bb)) (q (w 0xbd24b0c3db0989 0x99c1d7496386ca 0x394098496584de 0x1c943c9874092cf) (w 0x1a924b4c0d70432 0x151426946cb8d96 0x103447a878892d7 0x5824b6c63311eb)))) (q (q (q (w 0xf341ff496f828a 0x25ce1b5839692e3 0x343a287910e29 0x16e4124861e92eb) (w 0x242c17449778b66 0x25e615a82d49217 0x16aa4bdc7910ec9 0xc8436b497d8cf2)) (q (w 0x260634082f492ff 0x2924c1c2b505e9 0x1c7c38e427184e2 0x1c7e16180ce8e3b) (w 0x8b24c2c2c50d49 0x1af436a4987858a 0x262e1b289829313 0xfe24c6c37b0765))) (q (q (w 0x182442943f9878e 0x1874210498f9096 0xf1c33a866f08ba 0x19d4121866c9323) (w 0x265633686211327 0x1b5a4cbc6c90459 0x195c36b49998c22 0x2676246857c9337)) (q (w 0x1c5638b87150019 0x1c5e13782670761 0x1b524cfc7490f1d 0x261c18249a1885a) (w 0xb924d1c1b103e2 0x7a411649a5857e 0x25d64ba8218934f 0x8624d4c48707fd)))))) (q (q (q (q (q (w 0x19e42d447458e8a 0x1d963b2840c9357 0x8b24d6c3450459 0x242a1a8c3510692) (w 0xc66302869d0632 0xe22485c4890f6d 0x91417349af843e 0x33606682ca9363)) (q (w 0x1b924d9c67d120d 0x1c3c00649b58cfa 0xe0437a470f8e22 0x265e30289968e23) (w 0xbe24dbc36305f5 0x146426149b9856a 0x151444b49bb81a2 0x26fe1ed85b8937b))) (q (q (w 0xfe24e0c68309ad 0x15142be49c380ce 0xb5c33e86d8938b 0x272615982d6938f) (w 0x13024e5c2b30609 0x34426349cd87b6 0x12b416386a4939f 0x274e33e82d693a3)) (q (w 0x260a4eac0790165 0x1fc41349d786c6 0x276e09887b713b3 0x15e24eec4870aed) (w 0x182436a49df82fe 0x278e25484ea93c3 0x2796308833d0dad 0xd4a4eac08913a9)))) (q (q (q (w 0xa2c3d049e7862e 0x27ae19f87c293d3 0x15e24f6c67b09a5 0xd2c4d649ef830a) (w 0x27c61228354935b 0x277a4f9c54b0af1 0x10f42da49f58a46 0x11742c849f78b72)) (q (w 0x27ee199839893f3 0x1b924fec4a90989 0x28062ab89ff86d6 0x280e16c86810b55) (w 0x281633a84370cdd 0x1362503c17b0175 0x171a504c3e70aae 0x283626b8a0b8cfe))) (q (q (w 0x246a507c6250dc1 0xe2a09ac135026e 0x58a508c21b043e 0x191c1164a13811a) (w 0x9b411f82ae942b 0x139a50bc3b70766 0x6641ab4a198ac2 0x12c42764a1b876e)) (q (w 0x58a50ec6b70226 0xd3c1164a1f8332 0x14ac0a24a21868e 0xee4120815d02c6) (w 0x19c1834a238332 0x119c3274a2580ca 0x18bc318891a944f 0x28ae33f85ca9453))))) (q (q (q (q (w 0x4ba516c26f03ed 0x28945164a2f80b2 0x4442768307060a 0x4c401c82e8945b) (w 0x155c4634a3181d6 0x28d614c83b69467 0xedc1dc837f1441 0x8b4510898c946f)) (q (w 0x263651b82a30532 0x165a51cc6790b8d 0x123c2cb4a3b8a72 0x25560888954947b) (w 0x15842cb4a2d945a 0x14ac2c94a3f891e 0x4340fb4a418aba 0xc0c18281b104ce))) (q (q (w 0x291630486d69487 0x188c523c3df0bc9 0x292e1ac88c49493 0xe0437a85d50605) (w 0x13b42eb83068bab 0x4bc01b812a8baf 0xb9c18989f0949b 0x1942f249f185d2)) (q (w 0x294613383b6949f 0xdec1bf82a30459 0x135a529c3b30772 0xf9c26c4a559456) (w 0x29661bd822c94af 0x296e35883810605 0x16b252ec4f313c5 0x155c4624a5f879a)))) (q (q (q (w 0x298e1f3889494c3 0x1782499c2691265 0x3bc2624a6580b6 0x29a61c683ae94cf) (w 0x1ab42f286990de9 0x29b6245840494d7 0x29be34586a105d1 0x299a538c6b30bc9)) (q (w 0x1bd2539c6ab0952 0x29d646483b704da 0x177238ec71d0019 0x1acc2f04a778d5a) (w 0x16ea53cc59f0bce 0xd641d942438486 0xa644d64a7b8642 0xdfc528830294fb))) (q (q (w 0x29fe0f9830694a3 0xee41db837f1359 0x2a0e08288529503 0xe2a542c3e70b99) (w 0xe1c49b4a878626 0x1aa40e982e8926f 0xbb4137830683a7 0x18943304a89857e)) (q (w 0x166c2e44a8b8916 0xbb45448a86951b 0x26c64d882e8950f 0x45a547c56311d9) (w 0xc02548c011001e 0x197a549c1db06b2 0x188c37e4a958c4a 0x2a662458662952f))))))) (q (q (q (q (q (q (w 0x172a54dc93705d9 0x2a7e1f38a9d8b36 0x2a1e15f8a8705cd 0x1bd254dc6b11535) (w 0xbbc4aa4aa1932e 0x86c112835692ab 0x2a9634e86f49547 0x1312553c59f0bb5)) (q (w 0x3b40988aa98076 0x2802555c6950d0e 0xce43e04aad8d7a 0x1bdc3208996955f) (w 0x25ec3ac4ab18df6 0x29f4529497b881a 0xa8c1dc4a7d9502 0x1a642dd4ab38696))) (q (q (w 0x1be434886fa956b 0xafc16181168df3 0x233e02088ce8df7 0x7d2138c05f04e1) (w 0x6cc16541f58362 0x1b3630286cc8597 0x1932328c6010ca1 0xf1c1fb464d8c02)) (q (w 0xfee1e383fa87ef 0xf722d0c3cb0b41 0x6c40fc43dd878a 0x7de0d881f683f3) (w 0x193a1fec3c707f9 0x17fc30f464f8c02 0x18862ff86208c3f 0x7520ebc1af03ad)))) (q (q (q (w 0x6bc0ec41d5835e 0x33618e80cc83b3 0x24ca18ec4f514e5 0x18045134933835e) (w 0x234e07388d2944f 0x78230bc5f70c2d 0x6a40f141e18352 0x129e1e084a683c7)) (q (w 0x6fa1eac3bd07a9 0x17e431a41bf834e 0x18de2fc86368c6b 0x1672319c5f90c65) (w 0x69c0e0459d8bf6 0x255e40689568383 0x26fa4eac18f13a9 0x1aac53349bf8d4e))) (q (q (w 0x26de08289b694cf 0x268a4a6c3c51299 0x8844c849a38d6a 0xc6634483189323) (w 0x175222ac55308a9 0x17e451445d58d62 0x288e10f8a229453 0x16f2516c2ef1459)) (q (w 0x1c6c00645bd834e 0x1c4e389800c8e37 0x862006c7190019 0x1d0c10c47198e82) (w 0x1d063b0840c8433 0x10323a1c7630819 0x1da420647618ece 0x10363b5840c8ec7))))) (q (q (q (q (w 0x129a3b3c773094d 0x1dc425347698ede 0x129e3b684a68ed7 0x16723b6c77f0b39) (w 0x1e4c38c459d8f02 0x1d063c987408e33 0x1cba253c793094d 0x1e54389472f8f2a)) (q (w 0x8663ca82188e27 0x1cc23a1c7950e85 0x1e4439d47318f22 0x1d663c887588e77) (w 0x1db23b4c7910ed1 0x1e2c399476d8f22 0x1d6e3c5875a8e67 0x1d82006c78b0019))) (q (q (w 0x1dec39547618f16 0x1d763bd875c8e57 0x1d8a38dc77b0e35 0x1dec3b347638ef6) (w 0x1cde3aa87368ecf 0x1ca239fc7550e7d 0x220401047298eaa 0x105e20b80208eab)) (q (w 0x821e4c3c90041 0x1fac01043c5878a 0x1dc643f80208edf 0x821ddc3bb0041) (w 0xf2c01043c7878e 0x104620880208797 0x8220ec41d0041 0x21d40104773902e)))) (q (q (q (w 0x1dfe42c80208ef7 0x823c0c8890041 0x21b4010478b910a 0x1e4e42280208f23) (w 0x823cac8790041 0x20bc01047eb90e2 0x1e9e3d38020902f 0x1082010c7c70041)) (q (w 0x1fbc210401f803e 0x5600a84208f8f 0x1f1a00dc01b0841 0x20143aa4421900a) (w 0x16860da85a08eab 0x1dba066c1b30199 0x200c3b8476f834a 0xeee3f683ba8ee3))) (q (q (w 0x16721e5c1b50795 0x6b43b6459d835a 0x1dce3ed87728edb 0x1dfa3bdc7fb0ef5) (w 0x20343c0477f8fce 0x1e2e404878a8f03 0x1e4a3c8c7f30f21 0x1ffc3ca47938fc6)) (q (w 0x1f1e3fb87ea8f2b 0x1e9a3f1c7df102d 0x1eec010479b8f36 0x1e9e4d183008043) (w 0x28b23f5c34f1445 0xafc4a047ef8d6e 0x434084877e902f 0x1b6c30385ba905f)))))) (q (q (q (q (q (w 0x130426285190d3e 0xadc4ba48458d4e 0xe40eb48598572 0xf12436c2e91362) (w 0xbda438c10d0212 0x178243ac363020a 0x21fe0f688798d6a 0x220630c84930cd9)) (q (w 0x22162af85650035 0x23aa444c2690561 0xd54173494186ee 0x25d634e86c91362) (w 0xba24d1c2b505ad 0x248a511c1cb0586 0xf342624a2d926e 0x2ade1b5839294e7))) (q (q (w 0x1dca55cc3310731 0x2a6255dc0dd01da 0x2afe1458abd8c12 0x20da560c331156d) (w 0x18e43374ac387ce 0xfa438a4ac58bd6 0x2b1e26a84d9094a 0xf3c04384810861)) (q (w 0x1d8a043c6130a4a 0x20da218c5550a9e 0x2152564c83d0c4a 0x21d2565c36b06c6) (w 0xa2c1cb4acd856a 0x2b460e482e8959f 0x1a244ba4ad3857e 0xccc19c87be92eb)))) (q (q (q (w 0x251c0f583c895ab 0x1594247858e95af 0x2b6e25683c495b3 0x24ca56ec4c111e6) (w 0x8541098303070a 0x1ac431c85eb11ba 0x17ac46e4adf83da 0x4243b94ae18c72)) (q (w 0xce44604ae3821a 0x43408487e295cb 0x2ba619888c095cf 0x18e4575c1ed0bb9) (w 0x2bbe1c183b695db 0xecc14b82a114b1 0xf342634a598772 0x2bce02182e495e3))) (q (q (w 0x2bd62d586790da9 0x8b257bc4870809 0xeba57cc2a1052e 0x14f44a24afb86b2) (w 0x2bf629f8578928b 0x2bfe31185390de5 0x2c062fb85f90cbd 0xbda581c2bd05ed)) (q (w 0x10fc04a4b058d06 0x2c2607b84c2960f 0x2c2e2cd86250b8d 0x1e02586c67d05e9) (w 0x2c3e45d80150036 0x15fa588c6070cb9 0xdc43724b138906 0x6b42d587f8962b))))) (q (q (q (q (w 0x18242d44b17834e 0xef41e188731633 0x17dc2fe86d69637 0x2c7e35e8a44963b) (w 0x1c1a1a1c7530685 0x1d4e1dc83af0702 0xf72590c3810df9 0x1b52591c43f0082)) (q (w 0xaec3424b258bfa 0x2ca636086d8964f 0x1abc37e4b2b865a 0x95412c86e2965b) (w 0x95412c86e6965f 0x94c5868b2e9663 0x94c17d4b0d84aa 0x17dc5924b3384aa))) (q (q (w 0x2cd611986da964b 0x172a59bc3271651 0x94c546405380a6 0x166c2d54b3984b2) (w 0x114422b85c69677 0x14e0288052967b 0x16a259fc6390ce9 0x3042534b418b36)) (q (w 0x17e437044a789fe 0x1b143724b438bfa 0x18e437c4b4586be 0x185411986d6968f) (w 0x2d2e1af83929693 0x1b3c2d2c5a50d09 0x2d3e4d586d6969b 0xf125a8c4730805)))) (q (q (q (w 0xd741c94b53808e 0x12242024b55864e 0x18544be8b4896af 0x7c00d877a9693) (w 0x8d459a4b59802a 0x1bf431c870c966b 0x152c4624b5b8dee 0x2d7e29c88c496bb)) (q (w 0x2d4a5b0c3590dc9 0xaac45e4b53835e 0xd9c1cb4b638f6e 0x2d9e36286e296cb) (w 0x2da6262843b0a6d 0x17725b5c78f0c65 0xc9c5a54b6d8c72 0x18f40f885dc9697))) (q (q (w 0x5400d879096df 0x1bf25b8c893003e 0x2d1448d4b738d32 0x26ce4d982f696eb) (w 0x2dde38088c91561 0xa8c14c88c91541 0x3d44974b798e02 0x13a25bdc6ab069a)) (q (w 0x10ec1ee4b7d87be 0x38c5bfc4c3098a 0x541ee4b818022 0x130c262843b1707) (w 0x148c19c86d8970b 0x22ec00f8b0e970f 0x2e263048662961f 0x126a5c5c4670df9)))))))) (q (q (q (q (q (q (q (w 0x12142bf4b8d88ba 0x2e3e2918578890b 0x2e4615182990459 0x22ea5c9c4890af9) (w 0xb925cac6050de6 0x2e525cbc1b3035e 0x1a741744b958c02 0x232432386f89733)) (q (w 0x1a125cdc34b135a 0x1aec37a42f185e2 0x3d407b8020973b 0x2e8607183c6973f) (w 0x2e7a5d1c6bf0da9 0xd944d94b9f81c6 0x168630185a09367 0xb9a5d2c0e30989))) (q (q (w 0x9dc3264af395e6 0x2ea625883c8974f 0xb9a5d5c63f1329 0x1bf25d6c0f506a2) (w 0x1cdc0df4baf8712 0x1cde13f8b64837f 0x267e0ee899f0c69 0xe5a5b2c3370725)) (q (w 0x184c2d44bb19672 0xd8c17b4bb3879e 0x2ede1ef84e6976b 0x15f25dcc43d07b9) (w 0x1ac1084bbb967a 0xd840ee82f48423 0x2efe0ef82f8977b 0x2f06227844b0b8d)))) (q (q (q (w 0xf7c1ff4bbb9776 0x2f163c486349787 0xffa5d8c3671761 0x2da5e3c3bf077a) (w 0x15f25e4c0b9006a 0x7941814bcb8a92 0xfbc0ef85ca979b 0x2f3e2b384e687df)) (q (w 0x1b62576c5eb15d9 0xccc36b4bd18cf6 0x2f5623383fa97a7 0x541e34bd78ba6) (w 0x131429785290186 0xfe25ecc065097e 0x1396032846509ca 0x2525edc0c90289))) (q (q (w 0x2f7605b80b9006a 0xb9a5efc0f90601 0x189432e4be181ce 0x11b402e80a497c7) (w 0x2f9e02c877297cb 0x7da5f4c53909a5 0x1ad453f4beb80b2 0x2fb63048b4e94ff)) (q (w 0x2de25f7c1110255 0x257a5bcc6ad0c72 0x16c1fd495f8642 0x13ac276856117e3) (w 0x2f9e1638be697e7 0x2fb2532c05914c9 0x4442754bf58666 0x2fe62a589f497ef))))) (q (q (q (q (w 0x19c13985d903ed 0x2fee243857c8bb3 0x13b25fec0790261 0x28825ffc111128e) (w 0x295a53ac34f14ea 0x11941fd4c018a8a 0x301627684eb1807 0x171a603c0790ee5)) (q (w 0xeca604c62707c6 0x4ba605cab31192 0x15c0984c0d821e 0xeac1714c0f8256) (w 0x304601d80470262 0x15da609c9b103ad 0x1aac1734c158a8a 0x306651588c2982f))) (q (q (w 0xd6407c830103b6 0x306e1f388c514ae 0x73e30d81cf0b69 0x16d24e2c1851389) (w 0x1e40934c1d8b3e 0x12a42764c1f81ca 0x3dc07187729843 0x3096235864c9847)) (q (w 0x191c613caa514b5 0x18c0fb4c2983e2 0x115622a845a9857 0x2c6222dc62b07c2) (w 0x13cc4904c2d8b36 0x30c608a8c20985f 0x30ce19b8b350731 0x30d60d481ab05e9)))) (q (q (q (w 0x1c0c61bc6bd110d 0x130a61dc5931873 0x259a61ec4bf008a 0xb0c5a94c3f80fa) (w 0x131c620c2e305ce 0x31161b183969887 0x1b8a062c0c50775 0x3b4062499b9336)) (q (w 0x26760c1899c818b 0x220c3428701186d 0x1a9c1e183c11636 0x1aac4164c47856a) (w 0x171c43b4c47988e 0x221c37986230c72 0x2c6c44186850d7a 0x2c6e1e183c1077e))) (q (q (w 0x1aac41682b50d4e 0x21aa623c687188e 0x31426184f511e2 0x143462383c1077e) (w 0x145628a85130a22 0x210a623c54513bd 0x13e447945158a2a 0x13ac34384c29893)) (q (w 0xef41df89a89897 0xf0c1de85a8989b 0xf041df88f0989f 0x31462388bc691e3) (w 0x143428980c50985 0x3e427b84ea98a7 0xd8c43a82f710d6 0x313e3048c4e98ab)))))) (q (q (q (q (q (w 0x13ac07c836311d1 0x314c4798687105a 0x1434288851309ea 0x315e478886a98a7) (w 0x210c28a885718a6 0x314e0e582e28a2b 0x316635686390de5 0x15cc59a825312d1)) (q (w 0xe4416b86c10316 0xccc4c186850726 0x21ec3f483c1056a 0x161e1800b000a) (w 0x1f12005c8f11085 0x2e410c8157064a 0x27403f8723016a 0x15f423880a90f4a))) (q (q (w 0x2443d87e90816 0x25c1c9823304fa 0xe5c099817704ae 0x2640a818506c6) (w 0x18fc1ec83db1705 0x1bdc37e831d0e1a 0xeec18f831b105a 0x23b40648bdb0666)) (q (w 0x1abc43e84a909ea 0x21bc0c283630726 0x14e42a5888710ae 0x21ac42b886f0012) (w 0x25e28a88430016 0x315435e8563110d 0x20b434382b50d0a 0x12a40628c490986)))) (q (q (q (w 0x27627b83c30782 0x27e2054c4710b21 0x2b943e240b58ac2 0x5de0c9814082af) (w 0x95e1e083bf09ad 0x215c04b809d18ad 0x7ec2ee409d9086 0x1c8e2b286f8863f)) (q (w 0x541dd48f18c7e 0x27e62478969803e 0x55a5c1c06b0801 0x25c04e8c558a62) (w 0x205204bc84310ae 0x1e940cd812700fe 0x50204ecbc70912 0x1acc2764c5b8322))) (q (q (w 0x317e35e868498bb 0x316a630c4f518ad 0x1ac09681310192 0x3141de83bf0802) (w 0x158c61d40c598c2 0x145406288429877 0x124c4fc4097812e 0x145619f89a2818b)) (q (w 0x220a4fcc7310381 0xcfc16b4c63989a 0x319e18d814498cb 0x31a6275846509d9) (w 0x49a635c19f0255 0x10ec2624c6d80fe 0x2da42614c6f8986 0x130401d813096d3))))) (q (q (q (q (w 0x31ce1f988d498e3 0x31d634282b51059 0x171a63bc3330725 0x21f40624c798c46) (w 0x31ee29784c0818b 0x31f6273806509d5 0xd8c63fc185072d 0x320e03184ec9903)) (q (w 0x1bda642c1930261 0x24225d3c6f3174e 0x1af45074c878a86 0x6dc06888449913) (w 0xb5a645c2d505ae 0x1dc10a4c8d81a2 0x324619882d6991f 0x26443854b0011))) (q (q (w 0xf0c1e082b50d09 0x4ac2868c5a9927 0x12a427a80ef11e6 0x215c35e8c93105a) (w 0x21ac08780170012 0x3a40964009910e 0x23b402d85110282 0x5c25484f509da)) (q (w 0x21ac00486af021e 0x2642180970016 0x1e92005c0771029 0x2fa42c941418912) (w 0x2fa61e083bf18c2 0x316e348869b18f9 0x221c35e88f318e9 0xf0427b810f11da)))) (q (q (q (w 0x14442898c570786 0x95c43545118a1a 0x268a289c0f9021e 0x3bc074882d15aa) (w 0x144c005812901a2 0x13e400b817718eb 0x21bc42180970a22 0xcfc3e241778012)) (q (w 0x13e4289812e8a23 0x231a005c19f0016 0x189448145138a72 0x325e1a68c52992b) (w 0x21bc0bb800b10ad 0x221a004c0970012 0x1c1437f88571212 0x2e2c885990a72))) (q (q (w 0x205204bc01b0189 0x12c406740c58bda 0x5de08580db0586 0x215a64cc4ad0985) (w 0x67c0c9815782ae 0x210c5e384710016 0x2b9442b4c9b89f2 0x326a64fc19f193b)) (q (w 0x215a650c84318aa 0x25a2650cca1033e 0x61c1cc49698036 0x123c43e80969947) (w 0x23244778886812f 0x98455983b70642 0x205443e87ed054e 0x328462a88570e0a))))))) (q (q (q (q (q (q (w 0x315664d85191086 0x187a4b4c87d12d1 0x167c2dc4c9b849e 0x32960ce81309943) (w 0x1004245806b0f4a 0x13e41de83bf178e 0x100262acc551106 0x1ac653c3bd077e)) (q (w 0x31560778c549953 0x32ae24985330015 0x21ac2ae856112d1 0x31442c8853909a6) (w 0xe42656c3c1077e 0x10fc6564caf86ca 0x2407484c102be 0x3112656c4f90a62))) (q (q (w 0x6643d288570516 0x210c656817b032e 0x1574269886a995b 0x324c35d85170a72) (w 0x12ac00483c1077e 0x32ac298800b012e 0x13e462a882d0326 0x2e65688831086)) (q (w 0x25e22f84610df1 0x67c5f48c3b10d5 0x2ba442b4be9986e 0x2fa66498be9186f) (w 0x13e45f48c39186d 0x20b4649800b0f8a 0x32725f4c84318aa 0x327c62885971872)))) (q (q (q (w 0x25a435e88870aca 0x324c5f485290a5e 0x210c27c800b0f8a 0x317a005cc55105a) (w 0xbda5f4c3c30782 0x67c2cb4c3786ee 0x266619b89989873 0xad461dc36505ed)) (q (w 0x3156245866098a3 0x93430f4c5f8516 0x327e2578c7c993b 0xbda655c33305a9) (w 0x23c05d4cad81f2 0xc841c94497892e 0x32ce0c583929963 0x32d6087810b0775))) (q (q (w 0x2a742e381bb133d 0x2fa434285ad0d82 0x1fa41e0840b077e 0x313c1e183bd10f6) (w 0x215a205c843056a 0x1bf43808359000a 0x2c43785391636 0x1ab42d186bb056a)) (q (w 0x220c20588770c72 0x324c35e8887189e 0x14d44ca40059086 0x5fc42b87c50e02) (w 0x15e42bb847113de 0x20542f58639000a 0x313c205888310ee 0x2c437887d0b46))))) (q (q (q (q (w 0x324c35e88870a32 0x18fc33a40059086 0x14b429a82ab12d2 0x215c3e287a50e02) (w 0x11c44f7817f0306 0x2c43785790aee 0x3b44b0440b8a32 0x12a435784eb196a)) (q (w 0x14e462b86a709ea 0x1af444380c50816 0x1443988431926 0x16005886f18c6) (w 0xeec04e8c7510ad 0x21bc42183db196a 0x5dc27a80ef0016 0xf72004c31d0012))) (q (q (w 0xc7400481310076 0x3bc35584a918de 0x63c0cd81568013 0x15fc0a0809d9086) (w 0x2c437800902f6 0x20b4630884318ae 0x1628c8843000a 0x2603b807d0775)) (q (w 0x141c0a0c3fb09cd 0x55e63785370832 0x1aa410b8a230011 0x1e9440a82a90396) (w 0x220c06283ff0912 0xef41df80ef189a 0x23ca004c00b10de 0x1417486a318c2)))) (q (q (q (w 0x16b40db86ab01de 0x2443983bd0786 0x14444d140099086 0x2441680d101d2) (w 0xaac42b40c59086 0x32d402083630176 0x3e417b825710d6 0x12243d2809d0252)) (q (w 0xffc441806b08e2 0xefc2608c4d194e 0x21bc15a8005077a 0x210c004882d0016) (w 0x164218c61018a 0x2482004c1850725 0x13aa005c0ef09ea 0x1a9c25f409d895e))) (q (q (w 0x95e1638306818b 0x21ac1e083bf12d5 0x44426b886a877b 0x102e1e083bf01f2) (w 0xc2a288c3590721 0x97c31a47c58d6e 0x13d41de886e8fd3 0x76c2e543bd89f2)) (q (w 0x21ce1c083009087 0xba243bc6a30609 0x7b4183487b8d56 0x21ee077887a9107) (w 0x4b2490c51911dd 0x2ffa4b0c03b008a 0x25a635b805900b6 0x4ba4b5c4130ad9)))))) (q (q (q (q (q (w 0x9f41c8499f9952 0x1adc4f14b1b86b2 0x25a40cd808093c7 0x25864b0812d0256) (w 0xce4416890d1261 0x24c619080050666 0xd6441689c90609 0x4b41c980d101de)) (q (w 0x5ec0028ca700d6 0x24c649883bd133e 0x1adc4438aad10d5 0x24c600289310d62) (w 0x21bc3d28489178d 0x215c4cf819f0336 0x2b021dec3bd1262 0x102c1de47a582fa))) (q (q (w 0x1aa417443bd800a 0x36c174440b857e 0x1bca42bc6a90396 0x91c0ea49318ac6) (w 0x2b060e5840a933f 0x1bfc207848f1755 0x2f1e47382f89757 0x13a427583f51751)) (q (w 0x9b43274ba98d66 0x72c16082e484db 0x243e148890e97d3 0x31360f482950429) (w 0x176a627c6b50605 0x1acc1fc4c578d5a 0x1032630c5dd0bbe 0x2612631c42f09fa)))) (q (q (q (w 0x1ab42f149858d6a 0xdd448d4c758c72 0x11c0ea4c9386de 0x172c12f81e083ab) (w 0x167c43f4ca78b8e 0x1b5421583fe9953 0x1c7a65ac60f08fe 0xbda38fc4ad01c6)) (q (w 0xc4c1164cb791ce 0xb438e8c629973 0xb5436c82d70dae 0x10c01b820c98c7) (w 0x216642c82d69977 0x12be35784af179d 0x1b625e7c6bd12b1 0x60c2be4cbd867a))) (q (q (w 0x13dc2744cbf8912 0x32a2661c1111983 0x27e43a24ca98bd2 0x331e11c86da998b) (w 0x11be13c846f0c99 0x331e19e8cc705a9 0x29d4528c69d14a1 0xe0438183b31442)) (q (w 0x8941a94a758d62 0x15426b43538436 0x32aa664c10705f2 0x1f74665c1a70356) (w 0x1f4511876e999b 0x1e243194a2380ee 0x74e07581d2999f 0x172a5e6c37f1799))))) (q (q (q (q (w 0x33460d681a907ce 0x1722669c11109d9 0x201c3fe8cd58c4a 0x16b41e68a6699af) (w 0x335a66cc1ad034e 0x6a43ec85e90bda 0x3dc5684cd7835a 0xc641734ad18d56)) (q (w 0xafc08980e31512 0x2472071c6b70d56 0x38c3b78319822a 0x1fc435b86a515a2) (w 0x17ac3fe85a119a2 0x128430487d9100e 0x335c34287f9162e 0x6940d586bd0d56))) (q (q (w 0xc0a071c2bf035a 0xba44d881ff126e 0x1ac415f8801034a 0x1aac071880b01de) (w 0x24760be839281c7 0x38c3ec4cd78672 0x336e2b18cc281c7 0x337608681090edd)) (q (w 0xc0466fc35914c1 0x1adc66887f099c3 0x3372671c6b50ffa 0x32e2672c2bf15a2) (w 0x1f41718217047e 0x32e640081a50392 0x33a673c2bf10f5 0xdec18d8a870d1a)))) (q (q (q (w 0x339c0e18a9b045a 0x20040d28cb90ede 0x7ac1768a8901c6 0x338c15f8ce5060e) (w 0x36c075876e81c7 0xc1c0f580e30637 0x38e15f8ce319ca 0x2bd265cc3390725)) (q (w 0x14e426a4ce38c12 0x1f62674c6fd19cb 0x23fc26a40e381c6 0x33ae4b4812e91ff) (w 0xbe2676c6a305d1 0x1dba677c1ab0352 0x33c600a801b003e 0xffa679c3631869))) (q (q (w 0x14642bb4cf5885a 0x33e61bb8c3499ef 0x33ee31185390df1 0x335267ec19f076d) (w 0x1b8266ac1ad0352 0xf7267fc6bd0a86 0x148c2bf4d018396 0x38c67987e09a07)) (q (w 0x42c03e876e99e7 0x13dc0cf812b0262 0xe9c0f4820c9a0b 0x72409882e3135a) (w 0x42c26f876f00fa 0x33cc3f28801034a 0x1e6226fc3f50636 0x14e40bd819b1726))))))))) (q (q (q (q (q (q (q (q (w 0x34143fa84eb0256 0x13d467987e50636 0x1f641fa86b309be 0x14dc64b87f889bf) (w 0x2c6378cd90a0e 0x1f9435580ef09ea 0x1e662b787d919e6 0x1e6464bc4f509cd)) (q (w 0x202a3ccc6b309be 0x139c29c8563118e 0x336607187e109ee 0x1acc66c87990fe9) (w 0xc6c51144df89be 0x137e25484de8f33 0x6a4511c10505f1 0x38c3f08d058356))) (q (q (w 0x2c5a071c4df0fe2 0x2fa226fc7f90c12 0x15da58bc6a9068a 0x14e45f4c4870a46) (w 0xf7c66c86fd0fea 0x33542e587f11016 0x1ff40d681a919a2 0x1a7435187b901c6)) (q (w 0x314c174834d0d2e 0x1aa40f382730636 0xc6e0e58cf30fca 0x1e6635480770f31) (w 0x1e64106826f0635 0x1f9458b890f0396 0xc6e40081a519e6 0xc6c4d680ef18a5)))) (q (q (q (w 0x20040d28cf30fca 0x17b43cc82168637 0x2c5c487831b100e 0x1f9440081a50396) (w 0x28d218dc7d919e6 0x302c55989ad1192 0x16b41e6831c8f33 0xc6c3fc81ad034e)) (q (w 0xc6c1f387f08637 0x6a407187fd0b96 0xcfc3dc40e3835a 0x6ac06880e905b6) (w 0xc6e07187dd034e 0xfe251ac38112a1 0x49a559c5dd08ce 0x1dba605c10d00ee))) (q (q (w 0x49c183807d058e 0x335635a81ed1816 0xff466a80f911a1 0xff660584cb07be) (w 0x234615385eb0429 0x1fe42d58609100e 0x295c3fe8ca903da 0x3e466e807d0a8a)) (q (w 0x1fd41fe81ad034e 0x337403e813109f2 0x1f6466887fd19aa 0xff666a87d8835b) (w 0x1f843f281910359 0xb5419f87b91a0a 0x1f740d3831b1996 0x33320d6c1ab01c6))))) (q (q (q (q (w 0x2fe43dc47f981c6 0x1ff60cf81910fea 0x3052665c2c50605 0x66c1db4ccd890e) (w 0x335622f859899a3 0x1a8426c8a4911fd 0x1ad4180830301f2 0x66c1dc4a498a86)) (q (w 0x337603e813099b3 0x1f82400c80119e1 0x6a407c811105f2 0x6a60d687f10356) (w 0x2b5a43bc87709d5 0x13dc0954cf18962 0x6640d687f10352 0x38c3ee833f0f72))) (q (q (w 0x13043538b2299e7 0x341e2618d0582c6 0x1f643fc82610fc9 0x69c0d582d50642) (w 0xb52684c0e30fba 0x34240c887b9067e 0x38c3ee81a70356 0x1012684c7f90fca)) (q (w 0xf340948d0b80d6 0x1a9c3dc84c50322 0x137c24387e5067e 0x6a43fc82d50636) (w 0x38c3ee81a70356 0x13d42548d09100e 0x1f9226fc1ad0fe2 0x1fe416a831b19e6)))) (q (q (q (w 0x38c3ee81a70356 0x1f9226fc4df0fea 0x8045f547b98ff2 0xff4093830104ce) (w 0xb5419083810ea6 0x1f740d582d901a2 0x1f9438081a701c6 0x30d2071c4df0ff2)) (q (w 0x38c3f08cef02d6 0x38e405817b0352 0x69e0d684f50fe1 0x4bc4b480dd0edd) (w 0x69c3fe812b149a 0x6a60d687f10222 0x1ee40d48cf90fc1 0x1f418d812c8353))) (q (q (w 0x6b425487f08357 0x7ac0d584108403 0x248c1808801058e 0x23b437685670ad2) (w 0x1fc40d282010222 0x202c0d384df035a 0x1c0c3dc41a58352 0x14e45fd41ab89be)) (q (w 0x3e407188ed0403 0x1f94380880719de 0x69c26f87f50ff2 0x6943f081a91016) (w 0x6ac0d687f10952 0x38e3ec81a91016 0x1db20d2c3c30b39 0x111464d41a78786)))))) (q (q (q (q (q (w 0x2e355800a8353 0x2bb20d5c6ff15b1 0x1adc61841ad8d5a 0xff63558b088637) (w 0x313218cc6b70631 0x1aac5c044458bd6 0x167635b8bfe89bf 0x2eaa376c1810e6d)) (q (w 0x3bc56e47378836 0x1db63558bac8ea7 0x1e623b7c0451821 0x1aac62147998e02) (w 0x1f6635a8c288f73 0x175a3eec19114e9 0x8c45a445d78d6a 0x116e2a9845a8fc3))) (q (q (w 0x178a3f2c6ad16b5 0x215a2efc5df0d26 0x12b426f45e38586 0x1f661c387d889bf) (w 0x258222dc47508b5 0x6f416c47f18222 0x9544c085c88feb 0x16c41ee47f984b2)) (q (w 0x1aac5338c6f008e 0x182436d47fd81de 0x21b403b83c89003 0x201e0d786a30072) (w 0x166c405c3e70b8d 0xffc2508af090af 0x229c5ac486d89a6 0x260602781e092c3)))) (q (q (q (w 0x29d603b81eb0425 0x2b66087810b0f01 0x17bc2a287051145 0x225c2f288b314ae) (w 0x49c07c810f00ca 0x1dc0f38277042a 0x70c1708781045a 0x203445d81cb0392)) (q (w 0xb0416186a10d2e 0xb8407782e285c3 0xf9c26b42e1875e 0xf3c30585a895bb) (w 0x3dc5d0460b8cfe 0x3fc15e82f881ef 0x2bc60758bfc95db 0x2c2608580db0255))) (q (q (w 0x3bc3558c1310f5 0x2d6654f888a9693 0x1aac00584f502ad 0x7a444d8b5901de) (w 0x26b4487820d03b6 0x1f4009889f1132 0xb8c1a682c10d2e 0x2b4435180ef0392)) (q (w 0x13e40cf813096b3 0x26b40f4815696b7 0xe9c20f8a91041a 0x4c461e812d16d2) (w 0x1f400780130d56 0xb8c1a682bf0d2e 0x2b4435180ef0392 0x124221809282af))))) (q (q (q (q (w 0x148c4f94093896e 0x12de3e488970887 0x22ca5c0c3e707fd 0x12dc5c087cf0886) (w 0x1bd42f7867308e2 0x15fa221c1e904e6 0x1ecc2918ba18912 0x188422189ad0fa6)) (q (w 0x131c1e683db07b2 0xeac10682170126 0x5ec0cd839d074e 0x1a5c03e80130d56) (w 0xb8c1a6834b0d3a 0x2b4435180ef0392 0x6242bf409389ea 0x8320c4c5230912))) (q (q (w 0x18044d6890f04e6 0x2b4415f8a908887 0x1242f681a89757 0x2eb61ed89bf0b76) (w 0x2d640498bab024d 0x29bc0ab84f5175a 0x1aac007807d0392 0x14dc263409381de)) (q (w 0x104420e83c502af 0x84c15385ee96b3 0x18c03285e5041a 0x1a8c161844316b2) (w 0xba453786970366 0x2eae1a683450d56 0x1f5a5d6c3dd098d 0x2fae46288bd17d2)))) (q (q (q (w 0x2fea4dec54b1379 0x148c36d4bfd8a8a 0x2234400889497ff 0x5fc29185790a8a) (w 0x16ac33f84d49823 0x1f243ea85450c12 0x1e62608cc110f9a 0x304e4de85451126)) (q (w 0x26b452b84450f9d 0x30a61a687d30f92 0x30440d78c1313ea 0x3e41a6832109ea) (w 0x4845d581b7023e 0x295a5d5c0ef0126 0x1bd444988af137a 0x17941d4839b121e))) (q (q (w 0x2d640318065041a 0x1a740d986a30886 0x72c1748a6f0d2e 0x3e40908bab0bc6) (w 0x13d404980ef0d56 0x1f4a1d4c34d068a 0x26f40f389ad171e 0xe9c1d586f5041a)) (q (w 0x49c221817b073a 0x6cc3518b5900ee 0x72c17486970d3a 0x24c07786ab0bc6) (w 0xea41a6834509ea 0x17fc24e86729757 0x17bc4d684150836 0x83410b81ef03ce))))))) (q (q (q (q (q (q (w 0x110c0cd83a70756 0xb0c5ac8077024e 0x1aac17481b30d46 0xd341a2809301de) (w 0xe741d586f48887 0x12b445d8807024e 0x148c26388ef0d2a 0x107c3e983dd0a6e)) (q (w 0x1aac3028601082a 0x304e1a6832101de 0x148c3e081051851 0x30a64de834d0af2) (w 0x12dc03085e50bde 0x79c1a686f504f6 0x174c23383f69863 0x323c618827900d2))) (q (q (w 0x1a7c1e48ad703ce 0x1a2618c6950d36 0x9e613c864307ee 0x15ac20985071759) (w 0x1be461484b68c87 0x9e413d80a30c86 0xc041a686ab0bde 0x2fec54140a383ce)) (q (w 0x190a25bc9bd096e 0x191c37c8a6b08ca 0x28c2228c11096e 0x2d640f38301191e) (w 0xc8427a86ab1862 0x243c4d681b7069a 0x6bc1a280931826 0xe740bd8bab0886)))) (q (q (q (w 0x3bc1d481270756 0x104c2868bac8147 0x12de256871f0286 0x24c07786ab0146) (w 0x2eac1d4834d068a 0x12de35584b68147 0x3bc355880716b1 0xf740ab4807835e)) (q (w 0x1bac37486a482af 0x121c24487b48dd3 0x2cea535c57f0dd7 0x148c3cb4bad8c12) (w 0x1dc25b88069823 0xea45d584430146 0x24c0778345069a 0x1e6c0c18a6a8147))) (q (q (w 0x8543dc807f0a32 0xb9c16186a3191e 0xea614880ef0d56 0x66c3dc851914d5) (w 0x1a8c4b281e702f6 0x1ee635580ef05ce 0x26f44b2c6470df9 0x15e44de88c90a72)) (q (w 0x9dc5274a6b844e 0x293e09383af022e 0x103c32189650e0d 0x29ac28c84c707ba) (w 0x17bc527817b074a 0xa443dc83a90412 0x2e5c62984f50126 0x1a8434e8697125e))))) (q (q (q (q (w 0x1aac17382c30d46 0x3bc05182e30386 0x1ee628c8c148753 0x22dc1ee8487098e) (w 0xea411684151126 0x1a8c5cb8c530126 0xb8c0e182e70582 0x13d435580ef0146)) (q (w 0x259655e88b68753 0xa9448789050f66 0xb8c1dc827d0522 0x105420f8156949f) (w 0x23244de8bea94d7 0x29ac48783b106b2 0x314c0498a4f0322 0xb9c16086a3172e))) (q (q (w 0x3bc05182e30386 0xea61d484f50d56 0x24c130819114d5 0x3bc17386a318a6) (w 0x2d841d74a4f8d56 0x644535c6bd0a86 0x293c38085371176 0x107c44983dd098e)) (q (w 0x1a8c6298093082a 0x1aac07780a305ce 0x293e1d482a709ea 0x3bc17388c505c1) (w 0x13d438089bd0d56 0xb8615383af06b2 0x66c2bc8b931821 0x26f4170817b0322)))) (q (q (q (w 0x28c1d484f50e02 0x103c20c815685c3 0x2d6403483f702af 0xfde4de857880d3) (w 0x49413a844500d1 0xec438b8191023e 0x293c11682e104c2 0xb040e183a9054e)) (q (w 0x2e5c17186a30586 0x1aac0518c5305ce 0x1a627a809301de 0x191c13d80610bc9) (w 0x28cc45187010bde 0x298445140a38762 0x323c05183591192 0x1f1c487822d03ce))) (q (q (w 0xb0c16088490386 0x24bc17186970d42 0x3bc3558c5305ce 0x222c3fb889f0126) (w 0x15aa051c06909ea 0x1bd437b84ab0c96 0x2ac42f742618d4a 0x190a13ac34b1736)) (q (w 0x1a7c130415782ae 0x1aac13a81570d36 0x1be2130c9ad069a 0x1ab40ab85ef04f2) (w 0x28cc45182610d2a 0xb7c3e381e7191e 0x3bc3558443096e 0xd3427a888b0126)))))) (q (q (q (q (q (w 0x227c1a2890f135a 0x28c1ce80690fee 0x8320abc125023e 0x72c3e3826183ce) (w 0x24c09281570bc6 0x28c1a2890f135a 0x55e03487f7113e 0x232413aca331145)) (q (w 0x13d44458157076e 0x28c1a2890f0696 0x55e03487f7113e 0xdfc0f2811f0601) (w 0x26b40ab88491502 0x227c0518345121e 0x1f1a0abc0690fee 0x302c18082798212))) (q (q (w 0x18244be8a4485bf 0x228c3cc88a105c3 0x6dc0e588991466 0xea63fb889f041a) (w 0x1dc3e385e3096d 0x2122221c0ef0242 0x226216fc2df0752 0x226c2f183e7153a)) (q (w 0x76c0f381e90f8e 0xe7c1d5844305be 0x222c04980ef02ae 0x26b41a6832109ea) (w 0x1fdc44f8345121e 0x137a034c0690146 0x303c3e380a38bc6 0x1a4051415781de)))) (q (q (q (w 0x226c5d6889885bf 0x191c0db81cb1142 0xe9c13d820d0c82 0x1fdc44f89ad073a) (w 0x1a8c3fe88168753 0x1aac1d482e705c6 0x18c02e8157113e 0x3bc03b812d021e)) (q (w 0x24c16f87c700d2 0x2124087888b04ea 0x3bc03b812d021a 0x24c16f87c700d2) (w 0x55e3518b7e80bb 0x24c10a8c8f100d 0x4c213ac1cb069a 0x9d216fc3a7040a))) (q (q (w 0x1a416f81cb09be 0x984116427581de 0x2d6420f8077121e 0x6cc35182c316d2) (w 0xba41a58345069a 0x24c07786ab05c6 0xf245ac426180d2 0x24c35582df89be)) (q (w 0x18c4a781cb035e 0x3bc13081fd025a 0x31bc68043a780d2 0xb9c03486a3098a) (w 0x1aac07782610126 0x14e437b89bc8753 0x1f22221c69b0d2a 0x110c26a84b7971e))))) (q (q (q (q (w 0x17408787fd0942 0xeac1ce817b069a 0x82409680f90262 0x9841d383a904ea) (w 0xd3416f806901de 0x9840d781cb0752 0x3bc355809300d2 0x5fc0c1879680bb)) (q (w 0x17943008a148127 0x1a1c44142618d5a 0x7c3cd42758d1e 0xb7e3d9801b002a) (w 0x15da1ceccd50b25 0x19821d3c4ff0a02 0x1b621d4c25304be 0x19c27443ab866e))) (q (q (w 0x16c274444380c6 0x183448d450180ae 0x38c2d685ab085a 0x15342a9891a8c1b) (w 0x1a7c263464381c6 0x38c09a464b8d16 0x1ff60718a28826b 0x32387c0e30e1d)) (q (w 0x38c389400d81c6 0x1c76071871c8e27 0x1c6a38ac0e30e29 0x38c3a3471b81c6) (w 0x1d2607187488e8f 0x1c623a2c0e30e89 0x38c10c471981c6 0x201e0718ac68433)))) (q (q (q (w 0x246a40bc0e316e9 0x38c649491b81c6 0x21660718858925f 0x33124a7c0e318c5) (w 0x11cc48d40e381c6 0x246c1e785a892fb 0x1c6c39e81e28b53 0x28a6283856c942b)) (q (w 0x1d1a527c36b16b9 0x1cf40f04a818e36 0x2ac605f80530e36 0x1352563c72d0381) (w 0xdac4624b598206 0x2dd646e830696c3 0x167c0f685e90bb9 0x2e5e03f820c9727))) (q (q (w 0x4ba5cdc1db0419 0x7825d5c18f00fe 0x19820f0c7450e76 0x6c3e34bad890e) (w 0x2fae44f801f002a 0xffa605c71d0819 0x2e3a609c47307c2 0x6541da4c298316)) (q (w 0x1adc08984ea9863 0x13dc2cc4c358962 0x6c44d34c43833e 0x43c2808128934f) (w 0x1a540888304989b 0x4444f14c638d46 0x1d043ba852693c7 0x2ea41fd84e88eeb)))))))) (q (q (q (q (q (q (q (w 0xb5c01685bc991f 0x22c05845bd85aa 0x20fa57cc07915f2 0x1b6433e86bd05ae) (w 0x1b84226865c9927 0xf842694c9b8c56 0x33560dd82d4998b 0x1acc0f783f50bc1)) (q (w 0x150429d876499df 0x18ce12c863299e7 0xc0451681e5130d 0x33e649b86fc930f) (w 0x5458786af1729 0x220e35a88829a03 0xb7a684c1ed0bc9 0x259615282a712ca))) (q (q (w 0x22ea686c2a71045 0x1ad45c94d0f8702 0x22ec4de88c49a23 0x344e26583590702) (w 0xd6468988eb10a1 0x345619f87d29a27 0x2f0a68bc05b07f1 0x76c2d985df079a)) (q (w 0x182445382f50d4e 0x17fc30082b51532 0x2baa5e1c48b0c06 0x2f0c4288aeb8d6a) (w 0x25825e1c6030c02 0x9f45e185e9157a 0x106c15282df06b2 0xa9c45b8415083e)))) (q (q (q (w 0x34662f385dc9787 0x16d25e1cbc31045 0x229c4828d1b8bd2 0x121c33188230c12) (w 0x17fc115822704fa 0x13e45f586ab0c06 0x20ec20f84150836 0x347668688b71786)) (q (w 0x299a034c0691045 0x303c1738c410d46 0xc7a68fc6ab01de 0xc7e3018601040e) (w 0x34862ee80670bb5 0xe6c68e83a11a3d 0x17925e1cbc31076 0x180c30081f3144a))) (q (q (w 0x105413e89649a3b 0x208a4b2c41f0836 0x348e07582e30392 0xb9a692c111060d) (w 0x13e40344d2781de 0x106c2b58b9480d3 0x8140eb4b95883e 0x88407782e30262)) (q (w 0xe841cd80691a46 0xb9c065875483af 0x1aa40778c0f0256 0xe6c0348d2303ae) (w 0x23a442840698742 0x4bc07c810d03af 0xe841ac882300ee 0xb5a691c0691076))))) (q (q (q (q (w 0x4ac06880d91a2a 0x34a615a82f701f2 0x21441c08a8b1175 0xa9c16f88b71a52) (w 0x106c20a827d054a 0x22bc1d08359083e 0x1d54034883b1786 0x30c0984a8b9a46)) (q (w 0x2a2c4114bc3825e 0x42408687549517 0x34a607681309a47 0xe84545882300fa) (w 0x224c6898bea8743 0x106c20a84f509f2 0x1a441d83a1083e 0x23142a887fc80d3))) (q (q (w 0xc0c42843a18dc6 0x4bc08787549517 0x2df42e64d2b9786 0x34b6308891a96fb) (w 0x34aa697c0dd0ea9 0xc12695c13101da 0x2d6a615c3031856 0x25944114d3181da)) (q (w 0x34d60828a569a67 0x1ac429c889310a2 0x180437a86f90d5e 0x16f441d4d378c0a) (w 0x1b4c48d805d0576 0x15dc07f81070a36 0x2fac43e85f514ae 0x151420f84150836)))) (q (q (q (w 0x183c30886290c4e 0x2fac24686630cc2 0x106c16f8d370e06 0x2672369c415083e) (w 0x181435786fd0a72 0x15ac37e499d8c02 0x1b4c42886b11a73 0x1814300899d1126)) (q (w 0xb7c69b870317d6 0x9f420a841f0836 0x208c15388b7054a 0x3152034cd3300d2) (w 0x106c15282df04fa 0x22dc3128415083e 0x1a445d8823054e 0x1b4e35686f480d3))) (q (q (w 0x208c2f4896512c1 0x16cc343831e92cb 0x16de30185ff0b6e 0x16ca4cec6870b69) (w 0x26720eac5b503aa 0xf7c2ef85db03f6 0x16dc1e6848b07fe 0x22bc30185ff0c02)) (q (w 0x106c15282df00d2 0xb7a2dbc415083e 0x258413e82a5157a 0x107c68688b70b6e) (w 0x288a16fc41b082a 0xb7c41145b7856a 0x267606889a285bf 0x24a63aa8d231251)))))) (q (q (q (q (q (w 0x15fa511c0ff09a9 0x259416f4c558a32 0x22bc20d8415083e 0x4341fc406980d2) (w 0x36c075875485bf 0x28be0318a2e92cb 0x4b2686c17d12e5 0x1a92699c10b01ba)) (q (w 0x180c30284a10d56 0x34ee088812e9a6f 0x4a407280d9078d 0x14c42ca4d3d831e) (w 0x35060c288649a7f 0x229c45b84871711 0x208c13e85e90bd6 0x24142da4d43913e))) (q (q (w 0x17fc1158227114e 0x180457549058c06 0xd9463f4aeb8c06 0x350c45d8aeb10a2) (w 0x1a4432889f04fa 0x26d417a4d459046 0xb8c07387d29a8f 0xc840c58d499076)) (q (w 0x76c1c883971306 0x1bf418f85dd06b2 0x2bac4288d450d5a 0x1804302889f1a86) (w 0x1a4432827d0c06 0x37c3aa4d439046 0xce417187d301e2 0x1bf41ac83910642)))) (q (q (q (w 0x9f430086050d5a 0x7ec0f7806910ca 0x5b417d40df9046 0xd946a3839701e3) (w 0x9f40ed80df1176 0x224a06fc06910ca 0x1ab435988bb1466 0x180c30080df0bba)) (q (w 0x3516199839081bf 0x352e034886504fa 0xd9445d86ad0df9 0x3536300860506b2) (w 0x353406f8d4b1075 0x1f4a06fc06910ca 0x20ec17180e702fa 0xc841cb831f0666))) (q (q (w 0x353413e88230722 0x20ea18fc06910ca 0x1a5c1728d4b8666 0xc8418f82070d0e) (w 0x208c13e80df0722 0x37e03488651a9a 0x214218fc94709d5 0xc7a6a6c0df0222)) (q (w 0x7b46a18d4d09e6 0x208c06f88510d6a 0xd646a2883a9a87 0x34746a6c301057e) (w 0x17946a183f900ca 0x37c42886b503da 0x9f4301841b0c02 0x37e411806910ca))))) (q (q (q (q (w 0x219413e8d4d1105 0x214268ec82300d2 0x134c3418d1d10ea 0xf7c29c806910ca) (w 0x224c03380df09ca 0x8dc10c4d1d87ea 0x1b0c0f1860d0e72 0x144315862d0cf2)) (q (w 0x32bc5a286e7120e 0x17d41b28d471366 0x14e42df827d10fa 0x22dc2f488a701be) (w 0x208c03488650bd6 0x227c0c28bfa8c1b 0x22dc30688bb0ac6 0x208c03488650bd6))) (q (q (w 0x227a6a1c0df0a72 0x37c13e85631902 0x351a6a7c06910ca 0x353c6a3c8bb06ca) (w 0x37c29c806910ca 0x180430185dd03b6 0x175a6a1cd430d66 0x21440f68aeb1a9a)) (q (w 0xfe426d84e11a86 0x9f420d84e51a3a 0x37c411806910ca 0x180435a8d0889c3) (w 0x183445d45d78c06 0x180411085df04c2 0x2144301822b100a 0x351a306c8230bae)))) (q (q (q (w 0x18340ed820318ae 0x180c30085d710a2 0x14e4411806910ca 0x3b469740df81be) (w 0x37e27080de8baf 0x8ec5e08bbd1235 0x19f433c86c30852 0x237c54a866116ce)) (q (w 0x9f443e85f50c4a 0x21941b280df115e 0x2f846a544e180d2 0x1ecc306c1870fa6) (w 0xc8427088b70552 0x9f41b28caf072e 0x1a5c343806910ca 0x1a5c343860c952b))) (q (q (w 0x19e4405460d8642 0xaa445b862511be 0x237e06f88af0f66 0x219413e860d072d) (w 0x9f446f839100d2 0x1adc449806910ca 0x2832306ca9510a2 0x22bc3128aeb87ce)) (q (w 0xdac3064b6781be 0x1f4a306c06910ca 0xc845f08d098672 0x297e52f84c697c3) (w 0x1ac468ec36310a1 0x219430688bb1a87 0x2f841c84d4780d2 0x1a1c34b827d1a8e))))))) (q (q (q (q (q (q (w 0x21926a3c06910ca 0x351c41d8069159a 0x1abc358889310a2 0x2a2a306c60d1176) (w 0x6dc16a82b3056a 0x351e35385b49517 0xccc1c883591516 0x183413e86030bfe)) (q (w 0x2192545c06910ca 0x1bf26a6c0690666 0x353e30086050ac6 0x227c6a7836b1175) (w 0xe441cc8359030a 0x2194306827d1a9a 0xdac4324d4d80d2 0x5ac26a4d5180d2))) (q (q (w 0xccc52283990cf6 0x1bfc37e88b70a72 0xd646a888bb0dea 0x219413e86010c0a) (w 0x219413e8d4500d2 0x9f463f4d5380d2 0x354c44f806910ca 0x354469c88ba9aab)) (q (w 0x224c6a98d5506b2 0x181454588a71a9a 0x183420f841b0c02 0x35360e487549517) (w 0x2d6420680fd0e39 0xc4215844f19d2 0x198c32f867b0d7e 0x2c645228b3b0db6)))) (q (q (q (w 0x15ac37f88b70c12 0x181437a86fd0a72 0x17d420f841b0c02 0x224c306827d10fa) (w 0x144406f88af0b36 0x3546034886504fa 0x2c6e0348b1b10c9 0x32bc42882bf0605)) (q (w 0x9f46a888bb1636 0x20ec306806910ca 0x1aa44824b1b9516 0x2ab44324905914e) (w 0x33a26a9c0691aa3 0x18144288389020a 0x1a411582270c02 0xc246914ce99176))) (q (q (w 0x1f4c6a98ce9060e 0x21943478d370672 0xc26190883b00d2 0x34dc674c0f915b9) (w 0x37c45782bf060e 0x2f844324d539126 0xacc43a4be180d2 0x354c4288be11aaf)) (q (w 0x21944498b1b0612 0x20ec482860d00d2 0x8ec2d549059516 0x353c44f4b1b846e) (w 0x89c45d8389030a 0xd8c1cb82ef0456 0x2f86034886504fa 0x22dc15481810f65))))) (q (q (q (q (w 0xd8c1cb8be109c2 0x2f86034886504fa 0xafc18c8d4d0425 0xd8c5f083909a9b) (w 0x2f86034886504fa 0xafc18381131a99 0x20ec3068be110a2 0x34925f0c9051516)) (q (w 0x1fc3d94d4d857e 0xb8c07387d3030e 0xd8c1c883970642 0x2f841028d4d10a2) (w 0x1834545883b120a 0x1836034886504fa 0x241603b8b090ea9 0x24c2545c1110601))) (q (q (w 0x24c630086050d5e 0xc0a5f0c8cb1185 0x39c1aa4d4d8716 0x8ac11082e505d2) (w 0x356634783029aa7 0x27fe4f1853913fd 0x219413e835918fd 0xf9c60c4c7f80d2)) (q (w 0xfc40838a549833 0x183630688229ab7 0x1bd437c86af0ad5 0x106c300860518fe) (w 0xe5a63fc56f083e 0x3576034886504fa 0x181435882010df9 0x35741ac88b70c02)))) (q (q (q (w 0x183463f86691a82 0x35744328d1d00d2 0x303a100c0691a82 0x31fe3aa80ef09f2) (w 0x11427b86fb024d 0x354c63f800f15e2 0x1aa42dd819d0bc6 0x11603486030bfe)) (q (w 0xc0a578c4f90261 0xb5c42882b30d62 0xd6457880d11346 0xccc1cc839102f6) (w 0x81c2f780451076 0x19a415882ad0416 0x219413e82270442 0x227c30680df00d2))) (q (q (w 0x350c37a40458402 0x806300860506b2 0xc8419983391a91 0x2194100827d0722) (w 0x1834411820700d2 0xaa44114045808a 0x13840c088b70f66 0xd9413e8caf072e)) (q (w 0x1a443280451176 0x13b45f88128840f 0x219415f8d4a8417 0xdac1c88d4d00d2) (w 0x219413e822b044e 0x1adc02288bb00d2 0x349a103c20710a2 0x219413e83910642)))))) (q (q (q (q (q (w 0x1a1c1b584e180d2 0x11445d806910ca 0x1a411582271a9a 0xdac1c84669808a) (w 0x1a4432827d0666 0x19a441d80451176 0x2fc61ac8bde8cd3 0xab410388df1125)) (q (w 0x88411382b1014e 0x29e02288bb00d2 0x22ec334885106ca 0xac60348865008a) (w 0x20ec2708309195d 0x9f42f688a71aaa 0x81c35c88930c1a 0x19a4428836501be))) (q (q (w 0x1a443280451176 0xe62158c8230562 0x219413e83098302 0x208c15487b300d2) (w 0x2144321890889c3 0x20ec15f83271766 0x18c427083331636 0x17b4453859b10ae)) (q (w 0x37c457887d0bea 0x208c15882071126 0x22ec03488650c1a 0x2f7c42842b1808a) (w 0x29c1ac836516ce 0x1a443282b1116e 0x81c44980451176 0x353c4f18388808b)))) (q (q (q (w 0x1abc11582270ac6 0x7d4033831a814f 0x19c64141f783ee 0x110c17f81f8840f) (w 0x158c6a784f3151e 0x1abc02280df044e 0x27ec41d42b18952 0x1d5417e8ad1030a)) (q (w 0x7e41fd8a1d09da 0x106c11381f7040e 0x114034886504fa 0x227c25486af01be) (w 0x16d2158c4f50562 0x306217ec20303f6 0x22bc02281db0a8a 0x17fc17e444381be))) (q (q (w 0x1bca17ec0450c06 0xab40fa86ff0d62 0x1a9c269853905fa 0x2a7c2e588a70cfe) (w 0x89c30086050442 0xf9c02281db00d2 0x110c44f80df115e 0x208a0fac2b11126)) (q (w 0x2a7c45386a705fa 0x37c457804503b6 0x139c29c8b60855b 0x106c35b81eb07f6) (w 0x7dc254806910ca 0x89c06f804509e6 0x7e454a82068563 0x13cc0fb82b110a2))))) (q (q (q (q (w 0x7d445d8045044e 0xab444984a901be 0xab635382fc83ef 0xaa424e870b0cd9) (w 0x229c5468625116e 0x10543008203055a 0x1140ed85ff0836 0x37c457806903ee)) (q (w 0x11641181f51176 0x18d4034c7490f1d 0x7d603383fa81bf 0x246a0fbc1b705a9) (w 0x1af436b42038c52 0xac60c887d2855b 0xec217ec3dd097d 0x11411582211436))) (q (q (w 0x13862a185768887 0x1b9a2ffc6bf1235 0x3a4095460d86d6 0x1ae623f86628cd3) (w 0x4bc52689690ea9 0x286e039812e91bf 0x1c42030c06107f5 0x1c4630086050d62)) (q (w 0x16ea54ac35916b9 0x150c60d4b67836e 0x306e15b82d497bf 0x31fe2a3862f0dc1) (w 0xf9c251854d09a5 0x347638c87829907 0x349e48d832d0ee9 0x350635f84fd0da9)))) (q (q (q (w 0x1b5a2ffc6c10bfd 0xc126a1c6c10656 0x8cc48d4d498d0e 0x1c4638187109a97) (w 0x2e526a6c2870721 0x246a5cac8bb0d62 0x152c45d4d4f8502 0x355610c87389aa7)) (q (w 0x183c36a84270cb9 0x113422883fe9abb 0x35566aa81e29abf 0x35861b4835f0e8d) (w 0x180430286b11641 0xf9c31285cc9643 0xc0435a81db115e 0x28cc4284d6385da))) (q (q (w 0x4bc52689049acb 0x354444984f71046 0x1d5466e8822920b 0x2414087810b12ca) (w 0x24166a8889309ee 0x5ec0c98d09156d 0x22da482c865120a 0x1141db8d630e0a)) (w 0x965833e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,53330676531260),(5,14765711541),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(34,1925297),(41,56631425687559),(46,123158255804585),(48,126457663250575),(52,1652879341253935148),(67,55530504822801),(73,85771571437601),(75,1153061706366836926),(78,9076798003793396162710),(81,118759403888787),(83,9408897947213858791616),(84,8302034753247350358097),(90,68010194893611054185111712),(98,1031445275444134084),(102,100067639189659),(111,311994743918519647700338982956),(113,32040223829836485148057604),(120,427876053151957025),(123,896315842521899142),(154,262466865186185465618499870747),(160,609136020754362200886062203014),(171,9003038047444571160708),(187,118209647952019),(196,6509797393),(210,222108194734179),(211,218259904036963),(212,16108069005),(213,9408924968811891458255),(214,9408924972110828724393),(223,1842000837849948164),(224,1315106069726666756),(231,73753367372096930460377261),(233,125906229543045),(234,604186074354943536044875022504),(235,1058445972151377942),(236,1026919682631049348),(240,32038674285319895036256262),(241,1324114368627269638),(250,126457663250599),(251,90713736257586),(252,1035927981531652230),(256,1153061708110503999),(257,18777597050402363529304283675741339692),(259,9076770979996205637767),(261,4990042280206309504228330138943636),(264,8560081976655523119113),(268,1769972931565568044),(289,73752924623199418436657316),(299,1107986124788383891),(302,30239925592079),(304,631419243840446821342454792354),(310,1144046262788145329),(312,13825794191),(314,1103508914581086358),(316,8264965586775809491040),(342,8523710524),(344,129205569593372),(357,837769598330101906),(367,963883583311110295),(368,62129185456164),(369,103366241058964),(374,1107989974220185750),(376,4501446951832817950743),(382,73752887702700670584455300),(384,104465886920854),(388,35738154827793),(396,968374537145360519),(397,972895730301067399),(398,14430011573),(399,74357129233564150579642518),(417,117268165960611931365933084),(424,8633927506343123763357),(425,105565801316527),(462,9445746396616225054880),(464,314473646016356425058098823212),(467,53332421533776),(468,62127776063527),(469,67076383842349),(477,80273342496835),(478,67),(482,887298196832829572),(483,896305396087570564),(484,950348591616016516),(485,124804368744580),(490,1459221259950268420),(494,125358017388676),(503,463924642990972935),(507,1144031959606591520),(508,117661570228358),(509,126457663250566),(510,990910679371653253),(517,1031424932129833108),(518,15053020595190753755202),(520,923326993851793540),(523,932334193106534532),(526,986377388634980484),(528,119860593524899),(536,14942340133497879494722),(545,9445791435359734186164),(546,1085494515534733448),(554,38387453479846891496267846),(556,9445818439365111021737),(557,69826572378191),(567,131957436235919),(578,436899746557460497),(587,72845344589573134576918664),(595,1751951388109856789),(599,1148538315999994054),(603,7895909078422180773920),(608,120960776175764),(612,1130537661654302868),(623,125358822563987),(624,572010485164728400),(626,14966907031),(628,999917878962077846),(631,60480052568134),(640,999917878961578119),(648,105007723020336),(649,14966317111),(650,30240126771220),(718,972895730301067430),(720,15436906723),(722,4501496501875354517541),(724,17946728128607861300258957993254961196),(731,47832447229990),(734,247607957346947703477347958790),(746,633902378359536635932738773170),(747,15771803782),(748,131404995559591),(751,1071984270166769830),(753,125906229469331),(767,37178380014216030353473580),(773,62129185644621),(774,69826371108929),(779,13429734148748914294828),(783,131957301805228),(784,130307430383788),(793,13503521126143398363185),(794,13503584177088541343790),(795,13503584176538181550126),(801,2576128491667288936085707345477676),(805,124809335308436),(806,1080995317645164718),(807,1144046262788145326),(808,1144045712428351662),(820,118757994504342),(860,62129655357488),(869,74357940935341590908985522),(870,139654822838458),(873,9445881521099197178046),(884,77682892848727232232439986),(885,131951059804241),(886,4362461201),(892,1153061708313116862),(893,963869838073323654),(903,1751936540138848260),(904,1148547112696815799),(905,1769950938648330244),(906,1787965337157812228),(907,1153027620096827559),(908,1751958533056086060),(909,1823994134176776196),(910,1842008532686258180),(911,99516138307731),(913,9445881514501254799550),(916,3350805),(917,3318043),(919,3219749),(920,3252517),(921,3285285),(923,9408924972660719100111),(925,3252519),(927,3350823),(928,14352044320389790793794),(929,14499618272979467206722),(930,1783483730447679532),(931,1819512527466643500),(932,1842030525603495980),(937,8117540269468389785732),(938,129202415255684),(940,3252549),(941,3285317),(942,3318085),(944,14794766178158820032578),(945,14942340130748496445506),(946,14610298737421724516418),(947,1824007332880343058),(948,1787978535861379090),(949,1801489334743490578),(950,8633891475896837357725),(951,9482599339721070387333),(952,80273342496875),(953,92368775725188),(954,262472305979671133941301526556),(957,1026900988382969956),(959,864771401797632064),(960,1143994578694602878),(965,1080944183911415920),(968,963850593599782998),(969,819735405523927094),(970,1035908187637710950),(972,77077913385024565716205728),(973,657604719426961424),(978,69823350874141),(979,8634116662475879710870),(988,121502545141840),(994,7932955736241568268438),(995,1008886589873487968),(1004,9445881510650816422063),(1006,77077655090075137270366365),(1008,6778396717),(1009,810728206269186100),(1010,77078245412924138787963070),(1012,13503584177088541343783),(1013,77379554359459282855035026),(1015,69521204589670400959856808),(1016,65289927246456912287694996),(1018,454892702778163205),(1020,463901001477644326),(1022,314470321470415540720478142508),(1024,62129185718332),(1027,14647138180723541983236),(1029,60480052543575),(1035,21103644601263457654040081686669410348),(1047,864791743903596608),(1057,91816133935174),(1058,8449581671041633255484),(1067,60480052568151),(1068,2150098844208105591415719610859524),(1078,73752592230469239596253254),(1080,887309742778802308),(1081,1148524020133838998),(1082,47833118335026),(1083,74357129233564151049543830),(1084,8560329705973257527462),(1085,12148162724),(1087,8560329705973257527465),(1088,77380144857964065217847501),(1089,1040432131183288470),(1090,9408893443614701092999),(1092,8855301951524280041616),(1119,35738154885152),(1120,35738154885149),(1121,56631157776466),(1122,8523595838),(1123,8523595831),(1124,9408893426020367302818),(1125,69825297276990),(1126,77077323026176458423279776),(1127,108313439240333),(1128,8892371081156141301896),(1129,1098984424098644125),(1130,9408812373322977894598),(1131,463909248217432086),(1132,8523620407),(1133,53332622811168),(1134,1071984270166614182),(1135,71032361864173842477531282),(1136,1153061708313116883),(1137,66498963579883003948712076),(1138,67624126308374),(1139,51682885394454),(1140,34088551882774),(1141,47832917008437),(1142,9408839395470833500310),(1143,8523579452),(1144,9445881516150522241214),(1145,120960776290485),(1146,13540387581146570522690),(1147,14563999840),(1148,77077323035185857238147232),(1149,54432134520902),(1150,8523726942),(1151,572017632124526614),(1152,810736454149341236),(1153,8523726910),(1154,1058469620376576127),(1155,572024229194113079),(1156,69825297129527),(1157,1143993478645817425),(1158,9999646748),(1159,8633945523490613698722),(1160,30240126828564),(1161,105007722922016),(1162,11275509812),(1163,100065557790772),(1164,139647976980532),(1165,262470492037476332793191841836),(1166,35738289143837),(1167,134153036538003),(1168,14832099388),(1169,1148522370866495638),(1170,1148524020133937302),(1171,855784545856962695),(1172,9076856534643418120324),(1173,55529901023268),(1174,572019281996005438),(1175,2576128490155799620174094440783916),(1176,1153061708111814871),(1177,1053947328648847525),(1178,855784546259771542),(1179,9408893424920318804130),(1180,122602056712224),(1181,810736450055700532),(1182,963858837386477632),(1183,88521222914112),(1184,69824827285557),(1185,8302007697010540576904),(1186,69825498669118),(1187,116010759012502),(1188,1148518522240155798),(1189,1144019321397624999),(1190,633896030576569881606447734944),(1191,20272877106370138091793196425368715270),(1192,9445818439365110866080),(1193,968374537145335958),(1194,14429905059),(1195,1143997327339405366),(1196,67076719288349),(1197,67076719345693),(1198,118757994430473),(1199,14832607354),(1200,1026940575633997924),(1201,571992890495352870),(1202,4766923388213502354163423645786199),(1203,972865490979455109),(1204,972895729294057607),(1205,1144037465621381325),(1206,2271904730338006202848682145497134),(1207,544759510679549847462585991314),(1208,13221101638),(1209,69823350833184),(1210,9408969986663605567636),(1211,604187283354563639420124758212),(1212,32989040255012),(1213,11990861078954968186946),(1214,2150175605558518084890695901233196),(1215,12684574828),(1216,1324087980348203017),(1217,34088551882790),(1218,75566866777478066511241399),(1219,631420149206578397316054794390),(1220,8523710556),(1221,571992890495377446),(1222,633898146528692003996467200157),(1223,1080989267109191734),(1224,633898146676441616215547707565),(1225,9445818464106941382829),(1226,633898146676450631113330262220),(1227,1148555905367113890),(1228,67077793128493),(1229,4686022496003333521457),(1230,81917643251765),(1231,810740302977540228),(1232,67076383940677),(1233,32989040254996),(1234,1098981675453816996),(1235,8634116660276118233255),(1236,62128917102660),(1237,67627213692996),(1238,8633945525140149616802),(1239,864796144030826669),(1240,1098977826827509908),(1241,572008834085085206),(1242,69825297104947),(1243,47833118335014),(1244,30240126844950),(1245,1098997070427824149),(1246,139652338819167),(1247,1044961022799282309),(1248,47833453846550),(1249,117661570228391),(1250,53332153073729),(1251,50581561843732),(1252,98410317651988),(1253,1107989974219931699),(1254,1031445275443626117),(1255,1098999269451923477),(1256,9224480056518695641235),(1257,67623992074260),(1258,936835043887792261),(1259,35737819324454),(1260,139647708635262),(1261,9371918854934827614224),(1262,62128917299292),(1263,53332622934045),(1264,67077793423452),(1265,122060287959223),(1266,67077793030189),(1267,864795044384964763),(1268,6715263423303387627569),(1269,864776894657568821),(1270,67626274054214),(1271,53332622934081),(1272,73751559406503730701631636),(1273,69825498677280),(1274,6510329885),(1275,9003056068993060806820),(1276,1787984030600568836),(1277,35737685065760),(1278,1098997070764212372),(1279,7969961814376248721473),(1280,69827176357953),(1281,486444288650280980),(1282,9445818464106941358256),(1283,7674638247921580048417),(1284,69825901289494),(1285,60480052420678),(1286,495452589698629654),(1287,572024230469492830),(1288,139650863194285),(1289,66497856833787026402869393),(1290,30830043577577798159613956),(1291,633897844481704544924962390160),(1292,74357239914028594649227462),(1293,972865490509766791),(1294,972895730301067411),(1295,68010194790013415992754316),(1296,8633945525139679756445),(1297,423386199232012307),(1298,1107994922022486151),(1299,1144046262788087982),(1300,1144037465621504206),(1301,56630419439654),(1302,77077654900915705845399702),(1303,118758464290951),(1304,9002983985007522218117),(1305,8523538487),(1306,77380661380287484403196064),(1307,633896029395829624506663829661),(1308,67627347927110),(1309,9445746394416664543327),(1310,77380144799411771631329440),(1311,77380144799408473029337248),(1312,77379554476576516559077533),(1313,74357424264358147099336872),(1314,67077793423420),(1315,9076870067985174544455),(1316,69822476669742844266422359),(1317,12818833502),(1318,118757994446981),(1319,8523620417),(1320,77380513828852892863684768),(1321,633898146528692006746655572128),(1322,463918595072901142),(1323,56631157776406),(1324,633896029395852146353091379345),(1325,1148524020133937318),(1326,1108009218291196054),(1327,73752592509722104246845476),(1328,8523538494),(1329,1080981565830127687),(1330,9076843046387410083975),(1331,118761350267061),(1332,628931877564583126819287711904),(1333,58337607564899076342030423),(1334,62126970511368),(1335,124806717800596),(1336,8781690634858913120422),(1337,1098997070428274757),(1338,1044935730206638215),(1339,9408911461862038323366),(1340,8892371100950437871782),(1341,1153027618216861757),(1342,633898146528692003997742284960),(1343,1040432131183132807),(1344,262463237744553761983627837444),(1345,1080963973643952151),(1346,60480052453414),(1347,628947897897755379059177734292),(1348,1107986125795221654),(1349,118210252169382),(1350,60480052568102),(1351,9408852906269715611798),(1352,117659959222405),(1353,100615380787239),(1354,12818833505),(1355,9408965512753543889007),(1356,62129655119889),(1357,77077654900917355112841366),(1358,56631627399206),(1359,56631627538470),(1360,633902378211985178799935684770),(1361,103915929854108),(1362,9445881518900173586611),(1363,9076870068535266418886),(1364,9002984000948427366533),(1365,135804182855813),(1366,8523538497),(1367,819740898450972726),(1368,2089330845373090467388814004494340),(1369,609136625549358436973200851078),(1370,9261364533069014925476),(1371,69823350931488),(1372,292763116058705949),(1373,11275509894),(1374,62129185357841),(1375,62129185497105),(1376,1031424932129874068),(1377,1035926876180766772),(1378,77380661380311127124476073),(1379,1747451633954234372),(1380,8855473082259450224692),(1381,139650191073343),(1382,47833118335029),(1383,508942496181780497),(1384,99517749076101),(1385,9002835366219214913669),(1386,98966516015165),(1387,63777589254200074196631684),(1388,1144032512986611838),(1389,950367834143244420),(1390,56630687973398),(1391,77077913385045456571408520),(1392,9408924972107674493094),(1393,100616589467780),(1394,4362526749),(1395,824257697989820468),(1396,35737819324445),(1397,60480052453398),(1398,47832447107091),(1399,9445881489758954578080),(1400,123705796755592),(1401,1098981675319574661),(1402,59380406648868),(1403,62128917086216),(1404,4746561748331088951190638287765637),(1405,869298093987987519),(1406,53332488708128),(1407,9445881521099733065823),(1408,7584178224),(1409,34088551628819),(1410,45633893752854),(1411,887303695062114436),(1412,972895729160028307),(1413,572019281996062790),(1414,69822679752751),(1415,1144034165945630846),(1416,130299712094288),(1417,508960090381459488),(1418,69827176415291),(1419,1031430430090764457),(1420,62129185767492),(1421,55531914371117),(1422,876604),(1423,69826572492860),(1424,1148547112495489207),(1425,15302434957),(1426,876636),(1427,549493036112371767),(1428,6174507067),(1429,6174498845),(1430,9408965508355497582782),(1431,69827176046639),(1432,69825296998447),(1433,30239858483222),(1434,6174416941),(1435,6174548027),(1436,56631627227183),(1437,59380540940324),(1438,56631426277455),(1439,77380661380308928101482672),(1440,59380540940356),(1441,8523702366),(1442,69825297129531),(1443,9445881516150925017278),(1444,1026920232789540996),(1445,69823350923296),(1446,4021845122763840700453),(1447,59380406452284),(1448,53331616120840),(1449,108312969494662),(1450,4362559520),(1451,53330877489160),(1452,51682885648391),(1453,123708011348104),(1454,8523620414),(1455,14966317118),(1456,8523595841),(1457,9371815281487770419216),(1458,35738289020960),(1459,9003074083391570214949),(1460,73752740119740881652908180),(1461,15053047628335000698926),(1462,77078097884011944036024486),(1463,74357830281905344559374511),(1464,981902380337037398),(1465,9408947493957323702462),(1466,74357719601440899416244374),(1467,631423777865834847792350462114),(1468,77077913385045457242562722),(1469,106115154485405),(1470,67103352950408152362049574),(1471,9003038047446651535492),(1472,56630687957060),(1473,9194487876),(1474,604185469744410231049165586580),(1475,67076719386653),(1476,62129185620016),(1477,77078245480477032680317118),(1478,1080987069898653895),(1479,53332622442525),(1480,8892384591956164354210),(1481,9076870067985376010409),(1482,9445791434811387601022),(1483,792726454291169425),(1484,1130537659036631188),(1485,792726454156722215),(1486,9445881518900173586555),(1487,99515802632220),(1488,53332488224785),(1489,7248511067),(1490,9002984000951648952467),(1491,633902378359595187678180262094),(1492,69823657410009289765077124),(1493,972870438781894801),(1494,62129789739056),(1495,5172633493308538204627461507301550),(1496,463926291318824992),(1497,6778798157),(1498,35737819299862),(1499,9076798002144061571143),(1500,130307430326404),(1501,463924644199129120),(1502,463906499438460975),(1503,463901001544548359),(1504,56631426162767),(1505,118757994422408),(1506,14462814868921438027822),(1507,423386197419933718),(1508,7674638256168252850309),(1509,53331683303456),(1510,9076667379610442653865),(1511,69825498357789),(1512,6174695484),(1513,67077457584181),(1514,131407076188294),(1515,131407277514886),(1516,40546200512425496035685994571203100823),(1517,119859250946199),(1518,515044718053547161499015979150),(1519,824228557710172247),(1520,572013783833829438),(1521,572019282331623504),(1522,122607224676495),(1523,6752314567681180246148),(1524,62128917299229),(1525,1008926177124515936),(1526,62129185521724),(1527,972895729294246036),(1528,100616454529047),(1529,609136020865042665328319053961),(1530,508962287794004021),(1531,9076798002144061571255),(1532,8523620381),(1533,62128917299232),(1534,62128917241888),(1535,59380137951261),(1536,56631359102998),(1537,126458804101254),(1538,74357424381469331744276614),(1539,756685011478978694),(1540,62129319985231),(1541,262470492037476332790507159556),(1542,972895727750545543),(1543,118757994430599),(1544,702640713217318928),(1545,53332153065540),(1546,53332488675408),(1547,103366241173652),(1548,56631157776422),(1549,32989308690468),(1550,9003074085041173471396),(1551,720662262109577349),(1552,1108004270018969750),(1553,99517077823622),(1554,1080995317645303982),(1555,633902378211985180450276958374),(1556,53332622712861),(1557,74357424264358147099312296),(1558,62129320009796),(1559,1099002018902237332),(1560,77378373754336014173970577),(1561,50581897322528),(1562,999917878961954963),(1563,69822679760918),(1564,9445746397715736690881),(1565,571992890495352854),(1566,1098999269854691461),(1567,972870438983278725),(1568,9002898420463094104198),(1569,9445746396616157954241),(1570,35737819283488),(1571,53332488675357),(1572,123709823795381),(1573,67103500528900082505007252),(1574,8191327264454791561351),(1575,1040435979809603750),(1576,571992890495377430),(1577,1031427680908943508),(1578,121502545084448),(1579,9408911461862038323398),(1580,9445881521099398504670),(1581,1130525566757953671),(1582,8523368657784919343254),(1583,62129789476881),(1584,71939646596776409689276550),(1585,118211661512887),(1586,29140413816852),(1587,119859586490514),(1588,9076770979996205965462),(1589,1013428676367401108),(1590,761196308023378065),(1591,1098997070428741780),(1592,990910676015939717),(1593,9408879927867479834831),(1594,9408924972660920205478),(1595,35738289086496),(1596,131398552535110),(1597,1013428677173084308),(1598,9076798002144061571207),(1599,572024229798355023),(1600,53330676473904),(1601,69825901322327),(1602,1013428673951465608),(1603,572010484829003831),(1604,69826572509278),(1605,8449581671034653155378),(1606,81917643235378),(1607,549710667369995814319500083332),(1608,292763116192899092),(1609,1144013267573112852),(1610,69826572509246),(1611,1108007568553951430),(1612,1098999269854183571),(1613,572024230469533775),(1614,131957301805245),(1615,9076798003793396162695),(1616,9003056070092773687460),(1617,292766964349378577),(1618,1013428673347461256),(1619,10847149439983603335174),(1620,1040457421293019305),(1621,35737685082148),(1622,83017289097266),(1623,571992890830938160),(1624,103908211408928),(1625,436884902144081949),(1626,67077793226822),(1627,423386197889835030),(1628,35738288914461),(1629,792726454291046533),(1630,67076383744045),(1631,6510329873),(1632,1013431976379072662),(1633,1013431976379072695),(1634,51682885648463),(1635,50581092057133),(1636,391858251249369095),(1637,1107989974488637606),(1638,62128917282903),(1639,14462751817976295047214),(1640,1153027620231053457),(1641,9076770979996205891767),(1642,454896551270432813),(1643,4362584093),(1644,1153027620096835729),(1645,1148541614467629239),(1646,972870438983204997),(1647,12818833495),(1648,824250001341276247),(1649,62129185718308),(1650,122601385639958),(1651,12282405028),(1652,83020040822866),(1653,7969961814378463543431),(1654,1098994319703179412),(1655,8560329705974398263431),(1656,64987548154537074985451652),(1657,119687567288493311217205314),(1658,59928753053766),(1659,121502545199184),(1660,5172633493308538258687149508755618),(1661,1153061705090981983),(1662,1153045212618539184),(1663,69826371133527),(1664,633892403540852115988185915518),(1665,53331682918429),(1666,74054823991669353497206932),(1667,66498890018103733714657428),(1669,9194569796),(1670,69823350833181),(1671,1058452028123439230),(1672,1071983720276615337),(1673,8670839014381442490421),(1674,129203085746229),(1675,117661570228361),(1676,74357830308926942525276326),(1677,73753182900152593737392292),(1678,1643872141999194156),(1679,118759873749152),(1680,9076870068535266394247),(1681,129204898422916),(1682,1108003718115508390),(1683,17614218285756136892392588130853961772),(1684,118757994332293),(1685,1058464674117582984),(1686,2292182188181057955849465059819566),(1687,129202616582276),(1688,123708011249797),(1689,118761685409928),(1690,56631157776439),(1691,1108014713097568339),(1692,5172633493308538213648956292448446),(1693,972895729294246024),(1694,534850247008262334054359171206),(1695,9445746397715199426717),(1696,7248535643),(1697,7248240693),(1698,35738289086512),(1699,1062977070778040484),(1700,1103486374592790678),(1701,2150158270771006118243477641109550),(1702,508942496182009901),(1703,18777495598732707710884520403124232236),(1704,129205502206039),(1705,139653748105311),(1706,32040297616812779986280454),(1707,98412129689655),(1708,1108020211259728038),(1709,463918594066268167),(1710,67077793497165),(1711,6375989316),(1712,14905541226988472623148),(1714,129204831117399)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2719865,get4 s2719865 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2719865 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22dc52281d3114d 0x259438283211a46 0x11466f83b7075e 0x259615f819f0d7a) (w 0x13dc0888b0911bd 0x237e0cf89651126 0x1d524b2c9051aca 0x34260978a4d0a02)) (q (w 0x1d541db876f0639 0x144c684810f071a 0x259444984f71612 0x24140cf88df10a2) (w 0x1b74022822b044e 0x100c1f388ae8edf 0x24160768c7091bf 0x13024b2c0730251))) (q (q (w 0x13dc4ff4b098076 0x227c35e8d511126 0x53c3ba49ff90ca 0x1b8c1c9845709fa) (w 0x21441b289091346 0x1b5c477842f13fe 0x17d443286bd0666 0x227c3b7883b10fa)) (q (w 0x4ac5178d2e8beb 0x273243ec301149a 0x13e443e8d2301e6 0x1b645228519114e) (w 0x1c141908357116e 0x88466f8443075e 0x1af40cf80450456 0x25a469744438ede)))) (q (q (q (w 0x4440978a4d0256 0x67c221889309ee 0x30da484cd650887 0x1e464749cd81f2) (w 0x31343828129093e 0x146406885930b22 0x105440286d91346 0x27fe27b819f0836)) (q (w 0x1f4c09580d91a11 0x144c4e689ff067e 0xad4484889309ee 0x67c35e844310a2) (w 0x227c3b7883b0bea 0xafc5688d228887 0x1dbe0c983548beb 0x220c0ed8a9f115d))) (q (q (w 0x1dbc1714909860e 0x348c03e81c90262 0x208c56088a71212 0x8ac11082bf0d62) (w 0x2b943e9476f81de 0x28c3aa48a78326 0x208c607813100fa 0x3bc3b78851114e)) (q (w 0x110c45d889f09f2 0x239436c476f90ca 0x20143a98519114f 0xee419083b706b2) (w 0x4ac548819f008a 0x41427c80ef181e 0x67c388870310a2 0x110c45d889f0ede))))) (q (q (q (q (w 0x5b41c9476f8996 0x27fe02081629213 0x227a61bc35911d5 0x6041c94c4d89f2) (w 0x2eac1ac87b318e3 0x64c61f8d2310fa 0x2f243d94bab8666 0x21f41458d2317ca)) (q (w 0x1bfc2c48585116e 0xe641ac82010dfa 0x2eac3e9817d0726 0x181435883331046) (w 0x219402282270c02 0x2b3442842019076 0x22ec44f88650402 0x31343b7883b0886))) (q (q (w 0x214461b83b68403 0x8040cf87110e06 0x227c022876f1076 0x29a100c4431176) (w 0x224c27b89310e06 0x227c22188bb0402 0x150c1b58be0814f 0x17d444188af014e)) (q (w 0x359441188bb057e 0x17443242019176 0x29c2b788230402 0x110e33c85c88403) (w 0x246a2c2c625141e 0x293c45d4589889e 0x22447145f5814e 0x29240f989290022)))) (q (q (q (w 0x146445780e90d6a 0xc841ab88ef17be 0x32fc3d9819b075e 0x11420f822b0442) (w 0x29c4a088510a86 0x2194100883b1176 0x17d44328d130bea 0x80605382011076)) (q (w 0x180430283591a71 0x132c358841f0836 0x17d6053856f0402 0x1c340d688c3115d) (w 0x1ac430182bf1a6e 0x1b742658b950a8a 0x208c053856f0402 0x20ec1998008835b))) (q (q (w 0x29c43285f5035a 0x6b42b58b20835b 0x132c2b7841f0836 0x21d20d6c201014e) (w 0x15142fac10511ce 0x121628f84848e23 0x2144053871110c9 0x174411476f835a)) (q (w 0x29c2b7883b0ede 0x1f4e08387148edf 0x29c0d6871110a1 0x227e0828bc690fb) (w 0x1ecc130848d11bd 0x834035807f1a2e 0x2014110889f03b6 0x114301841b0456)))))) (q (q (q (q (q (w 0x6dc41182010996 0x214415a80a705aa 0x1be2110c76f035a 0x107c20d86010ad6) (w 0xeba301c0a70ade 0x884190833f0562 0x30dc3018701116e 0x132c022887d10ca)) (q (w 0x1dbc0d688510402 0x8060ef8d5a835b 0x88612d82630b91 0x6b605385450359) (w 0xac61c98185014d 0x1adc08882ed06b2 0x4b2176c1ad1126 0x13d4096460381da))) (q (q (w 0x1d54068807d0edf 0xacc16381eb05ae 0x208c43ec3050602 0x6b444986b70222) (w 0x21941ac82ed1076 0xac2176c8650562 0x2194176885106c6 0x29c2b7805c8563)) (q (w 0x21f2176c2b11046 0x224c1ac81110d6e 0xbb441d8823035a 0x1fc65f87b290fb) (w 0x29c0bd8127115f 0x66c63648b781a2 0x15f424488df8f66 0x22de06880a7116e)))) (q (q (q (w 0x1d540ed807d0419 0x3e4087810b05f2 0xb540db88b7008a 0x21f442882b51346) (w 0xac441181ad1126 0xc1243ec2ed1076 0x24c615989b51a1e 0x24a246fccbf11bd)) (q (w 0x1adc18081eb01da 0x13c401e8cf09253 0x7b413881f50162 0x1ecc0cd807f041a) (w 0x24a41c0856d197e 0x11420f841b100a 0x237c35b80a70ade 0x29c45b82db036e))) (q (q (w 0x83201ec6b71262 0xb540ed81b7115e 0xf442882b51306 0x6b444980a7008a) (w 0x208c176883b10fa 0x4440eb403d8562 0x6b4449803d01f2 0xf6176883b10fa)) (q (w 0x224c20a83dd0639 0x314c17181c9035a 0x208c01e832101de 0x246a0ebc83b008b) (w 0xccc01e427188f6 0x198a0ebc86503ae 0x64433442b18476 0x224c27a8d1505db))))) (q (q (q (q (w 0x11441d803d035a 0x64468a47b383ae 0x1d5403e84f51a56 0x208c3d9810f0216) (w 0xf40eb80451076 0x2cb201ec1ad1126 0x6b444986010c0a 0x354c022c03d0a72)) (q (w 0x29c11582270712 0x23b46a941d7807a 0x224c05384a909ea 0x89e01e8539035a) (w 0xd4260815d0a6d 0x13d42eb8d2b0076 0x3404022839f074a 0x75c3aa854b1176))) (q (q (w 0x444087810b17b6 0x224c01e8539044e 0x106c20a822b035a 0xd6053856f083e) (w 0x23f201ec1070e39 0x185436b404588a6 0x6b636086d6814f 0xed20ebc65d1169)) (q (w 0xd94371422784fa 0x105611986628457 0x106e20683e90e39 0xc1c35a86b11165) (w 0xcbc0dd82dc883f 0x29e19b80a68baf 0x6b22e0c5c10d09 0xe041824601864e)))) (q (q (q (w 0x1614549892c8c0b 0x7ce0f985e08b0b 0xdec1bf81b10459 0x1c7601a8305060e) (w 0x26223aac2bf1291 0x1b1458a47b38bee 0x1b1418786e4900b 0x18e42cf8c569047)) (q (w 0x1d8c0d2483b8bce 0x24da0d2c3e107ce 0x214601a83810fce 0x1d12432c32b1835) (w 0xc4243ec35d06ce 0x1b6a449c16b02ca 0x19f436a442d885a 0x16ec01f899e915f))) (q (q (w 0x181634e8604916f 0x22ee0d981b10605 0x135a302c6050df9 0x18e436948df81fe) (w 0x167c31c8d189253 0xe0437b49318d5a 0x179c2d949498d62 0x26d607f8b02933f)) (q (w 0x54e0a9814f0725 0x23224cfc59f133d 0xd411648c9806a 0x253601a894c845b) (w 0xd423d3c0350f4d 0xd44bb4351806a 0x26b601a89ac92ef 0x2652510c0351441))))))) (q (q (q (q (q (q (w 0xd451b4995806a 0x293e01a8a7c946f 0x24da499c0351265 0xd45294937806a) (w 0x29f601a8a9a94a7 0x2b7a516c0351459 0xd400a4a93806a 0x296601a8a58802b)) (q (w 0x7a00dc0350035 0xd4442401f806a 0x2a6e01a8b84910b 0x1db256fc03516ed) (w 0xd45c8476d806a 0x2c5601a8bd89607 0x2de23ccc0350f31 0xd44c64b21806a))) (q (q (w 0x1f7601a87dc931b 0x33e2487c035121d 0xd457c4b77806a 0x269e01a89a695f3) (w 0x2c9a01ac035130d 0x67c3e549878d82 0x1c145274b278322 0x2de600a87e2949f)) (q (w 0x1d1a469c6a911a5 0x18e462b4b8586c2 0x2e5652d87929723 0xd0a5d5c1910fad) (w 0xdb448d43438e32 0x1c0c38088a09793 0x2f6e15a8cc897b3 0x2de260dc6411441)))) (q (q (q (w 0x232261bc01f0036 0x30fe1d983b90536 0x17b40e3861b0b69 0x313603684028c37) (w 0x2e52636c04d0805 0x6cc00980190362 0x7c3b94b95803a 0x243c1db4c8f802a)) (q (w 0xdec4874cf19192 0x329a67cc3b90766 0x2240244ca780a6 0x342619986da9a03) (w 0x3282687c67d05a9 0x8c41c84ca18bd2 0x1ef2689c2d50b7a 0x343c36c4d158672))) (q (q (w 0x6cc0d782e89a33 0x34ae2cd85ac9a47 0x16ba697c3270725 0xd3c6784d378c12) (w 0x249a1a3cc3f068e 0x3943e34927821a 0xa7c11640d981b2 0x64c3e14cf1852a)) (q (w 0x119c3794d39833e 0xd649b80349aa3 0x5400f801b0041 0x356e35f85049aa7) (w 0x3352489c27d1225 0xb1c4414cd5865e 0x323e00d8c8e9ac7 0x220a1bdc37b0459))))) (q (q (q (q (w 0xa041cb4883857e 0xccc16b4d6586c2 0x96c0f14d67856a 0x35ae0f68c4e9ad3) (w 0x20a21bdc37f06f5 0x18b4371437f820a 0x32a45138b929adb 0x8e416a4b938d6a)) (q (w 0x1b8c31983909adf 0x2636382898c8c67 0x1d926b8c62d0cbd 0x109c1ff4d738e76) (w 0x28dc1488a20884f 0x35d60c88cf999f2 0x1772559cab30bc1 0xbc57b4a27944e))) (q (q (w 0x2a1a6bcc0251aef 0x35ee15f89b10e3a 0x35f6131823b0685 0x2f3615f8bcd1359) (w 0xffa6bfc63d0bb9 0x189451c4d818852 0x36160ca83ae9b07 0x1e024d5c9ab13c1)) (q (w 0xd441714d8780ee 0x189467f40e781ce 0x35c65978d709b13 0x34b26c5c3ed0819) (w 0x14cc00f4d2d8c1e 0x97c3714d8d8a56 0x36460cc8cf89b1f 0x2c2a169c2d30b59)))) (q (q (q (w 0x19141fc45ad87ce 0x1cd639a81c09617 0xf1a6c9c54513dd 0x76c17c4d95944a) (w 0x3666315891a9b2f 0x185a57dc32115f5 0xe8c6654d1d9a3a 0x27e443e43a3921e)) (q (w 0x366e249859893f3 0x36760c88a210771 0x1cee653873b19e5 0x367e0d781b1041d) (w 0x302a1a3c191068d 0x2a021f8c3f107da 0xa4c1164a8183be 0xd6c5c24da1853a))) (q (q (w 0x368e2448402970b 0x3696232845d0b29 0x369e26a80f90b09 0x30aa6d4ccbf0f45) (w 0x177238bc3030e2e 0x289c2f04dab8c8e 0x367e1538d9e944f 0x1ab411689a71b55)) (q (w 0x2dd635a8b74934f 0x1a34344813d0a2d 0x30762f38c1c827b 0x4ba6d5c7631ac1) (w 0x63c0934dad95ce 0x80e31382029b5f 0x2b42583c041160d 0x13d44f14ad1857e)))))) (q (q (q (q (q (w 0x74e15f81d293c7 0x2dba699c4f51a65 0x1ac45bb4b6f8d6a 0xc7e35b831e96ef) (w 0x28d24c6c1991319 0x4c57c4a358e02 0x6961e181a495f3 0xfc21e1c5f71a59)) (q (w 0x17e410143f1877e 0x1fe60ee87f88407 0x69257cc19b15f1 0x11742ed41a58bf6) (w 0x1a4434e830a9a5b 0x1a603486368d23 0x157c442801f16f1 0x1d225bcc5650c6f))) (q (q (w 0x58a6d8c2870502 0x76c4db4db3919e 0x1a4c35083049b6b 0x33c44c889a69b6f) (w 0x203431c8a7699e3 0x269a53bc1b1036a 0x24dc62786a1058a 0x6f442c49a783da)) (q (w 0x13022ebc5d705ba 0x6c41834db98086 0xd644e54dbb8366 0x22407981629397) (w 0x8e411886629b7b 0x3706134822c9b7f 0x26fa68dc59f1a35 0x21fa6e1c59f039a)))) (q (q (q (w 0x141243fc3cb078e 0x1b0e2a684a30d86 0xcee194833b0e8d 0x6f43fa83d31255) (w 0x128c30587649257 0xf72305c4d5100e 0xadc16b4dc58866 0x17943508c4e9b8f)) (q (w 0x232c1ef862306b2 0x1ad426a84d911fe 0x188c52384d29b93 0x1362465c6e71196) (w 0x291e08382f900aa 0xf126e5c4610bc9 0x3736210801b003e 0x106a6e7c3db07ae))) (q (q (w 0x106e2028403079e 0xefe1df83c109a5 0x365a1e0c75707a9 0x122c6264d97856a) (w 0x374625184d4989b 0x1c9406b4dd38a9a 0x1c3e1de870f1bab 0x375e38a8103100d)) (q (w 0x3766387802d05a9 0x358a511c4a51445 0x3b43e34d638212 0x28444444ddb81ba) (w 0x155c08289b29113 0x2dae3a48b6a9367 0x1c6a6eec37b0f4d 0xcee19d80d301aa))))) (q (q (q (q (w 0x35523fac0d50fe9 0x41426c4ddf86e6 0x128433f8a5e9bc3 0x9be137838894bf) (w 0x378e10d821f0719 0x6d421084ab0d49 0x1a0c4614de58366 0x26be10d89ae9bcf)) (q (w 0x230a6f4c55f18b1 0x33ec5064deb8946 0x37b60cf88cc99f7 0x67c1ce4def89f2) (w 0x10841e44df189f2 0x339667286f69be7 0x41443a868315b9 0x37d61b7874690eb))) (q (q (w 0x2f72290c5210afd 0x1c3a05bc0b70496 0x5fc3eb4bdd9446 0x283c33d8da69bef) (w 0x283c33d88c29b4f 0x37ee07784c69bf3 0x14826fec51913bd 0x191440f44838906)) (q (w 0x201c07e8dd68a43 0xefc511803c81fb 0x189c1f684ee807b 0x37fe5a188b89baf) (w 0x5460a8814f1345 0x268a700c0d51255 0x21c40964dd99bb2 0xf843054e038982)))) (q (q (q (w 0x35e66bc870e8c17 0x45a702c27d0731 0x2e5c3cd4e078192 0x4c00c81af0362) (w 0x2fec4334b97803a 0x382e07c84d49c13 0x22b23e9c0ff0fa5 0x3552706c5f910ae)) (q (w 0x23a417c836106b6 0x17dc2fc81d69c1f 0x1d0c12f8bc483af 0x383442b8a9f1c23) (w 0xffc01483d49c1b 0x1d646794e138806 0x129446f4e159c26 0xf9c100870f11bf))) (q (q (w 0x1c8446f87129c2f 0xffc201802900e2 0x1c61de83e70402 0x1792390c0d31345) (w 0xad46ec48df8d32 0x19fc26685c69bb3 0x9c01485ae899b 0x5ac0b78a568b5f)) (q (w 0x2b7270cc3990722 0x19640384b05960a 0x2476198891c9c37 0x2efa70ec53914ad) (w 0x2e143a2871b0fa6 0x3746c34e1f86b6 0x37826c3ca4d025e 0x188c2e286f90a72)))))))) (q (q (q (q (q (q (q (w 0x283417985cc8b8b 0x388e29c88c29c43 0x270e2ed89c30bb9 0x1642305c60b09b1) (w 0x2fc3874e2582f6 0x38a648681309c4f 0x38ae362836f0dc9 0x6f410c832305a9)) (q (w 0x33540f18a150e72 0x260c4da82f7020e 0x26441164e2d856a 0x1b1c3648b6f0bb6) (w 0x18e459086d30d32 0x2c724c8c3810e02 0x1c0c0d083b50642 0x121c245889d0f62))) (q (q (w 0x2c040eb827d0702 0x1ec642788b9116a 0x2c062fe85f717a5 0x220e45688831041) (w 0x75e45a848703ad 0x200c3d885eb1321 0x213c44888b90d6e 0x2f4c43147b1915a)) (q (w 0x17f42fb88210f62 0x20e408888828f63 0x1ec6448884f0f62 0x138c18f81db0b9d) (w 0x158c2fd85f907be 0x17ee58088628b9f 0x12a4441c4f309cd 0x336c2e78a8e9603)))) (q (q (q (w 0x20e22e7c11109ee 0x15e428c800b17a6 0x2dbe2fe85f7030a 0x1dc43e881911499) (w 0x318c163820713ea 0x218c1c089250602 0x1adc4f1853916de 0x13d42e7889d0222)) (q (w 0x224442788b90f62 0xd6429c86e68b9f 0x2fca18fc301063e 0x18ec55347b18962) (w 0x2dbe34684e6954f 0x3cc0cc89ff0981 0xff441c833f0fa2 0x1dc41b588630642))) (q (q (w 0x21dc28c811509c6 0x1b5c3d986e306b2 0x1adc2fc85fd0bee 0x13cc35b8b01186a) (w 0xff642788910b9e 0x173c1fe85391685 0x1b742a58dfe87fb 0xff61fe889d0b9e)) (q (w 0x1c3a271ca331061 0xef438a87650a3a 0xc2e088830a8b9f 0x1ece5e0844d11f5) (w 0x200243bc18d0af9 0x77454648fb8a46 0x100c1f0841a93ff 0x2d0e63e83fa8837))))) (q (q (q (q (w 0x336e0d981b50d49 0x38be43488bf10a9 0x25226acc6871ab1 0x119c33949498abe) (w 0x334e35b8cd29c63 0x38ce22e801b07f5 0x23a25b7c68716dd 0xfcc62b4e3586ee)) (q (w 0x18242de4e378c8a 0x2cdc3a24e398c22 0x382442e4e3b9866 0xb14487838a9c13) (w 0x9a6180830704d2 0x130426285090a6d 0x19c49845098d56 0x14bc25f40679076))) (q (q (w 0x31ba71ecdcf1263 0xd5271fc68f0d46 0x5660ac8e41862e 0x13fc0d382f109a9) (w 0x18ac13183c30e8a 0x23f44628a0f1c56 0xbda178c6110d7a 0x1d1c15d8987099e)) (q (w 0x1d8c6b68c95034e 0x154c27e892f0eca 0x184421786bd05e2 0x24be28d840c85e3) (w 0x30be35580f5185d 0x35b61e383c909cd 0x154c188814b0ee9 0x23143218c870a9a)))) (q (q (q (w 0x265c18a85d48297 0xedc1d9823f045a 0x2dd218ac3810fb2 0x86c0f887a704ee) (w 0x1e9e1628b028bab 0x1f6636086bf0785 0x2bfe5068aff09b1 0x38ae0cc8a210765)) (q (w 0x21fa721cbb31235 0x7b41098a7500fa 0x159c61b487f9ac6 0x6c45384a758ad2) (w 0x1afc1014a71836a 0x4c00e87729c8b 0x13dc2cb4e478032 0xc2c1b187929c93))) (q (q (w 0x6cc00e8e4b86b2 0x6c435980190026 0x31bc2948dcc9c9b 0x3bc4798a670d56) (w 0x1e4c17b82b50fbe 0x158c52e89e301f2 0x12a400c8013003a 0x8443ed4dcd89ea)) (q (w 0x2eb4201827d0423 0x393e0d881af090e 0x20247278dcd0fed 0x3934481878114ee) (w 0x17741ef83f30c46 0x6d40d886b30bc2 0x1ffc00e80190026 0x6c400c8ab29b9b)))))) (q (q (q (q (q (w 0x26cc3c94ab3836a 0x2acc35686b5101a 0x1ffc3bf8dcd0fe6 0x26ce00e80190026) (w 0x74559c5e90ee5 0x1dfa6e6c0190026 0x64009801d155a 0x243435582ea9c9b)) (q (w 0xc8419983390fbe 0x2422727c1af0366 0x135c35d86fd06b2 0xf7c5e886d909a6) (w 0x743c086ad0bca 0x6d43ff80130032 0x13f42694e518362 0x10ac2134e538946))) (q (q (w 0x20243f08d4e884f 0x1f6c2f485eb0ef6 0x1fb400c8013003a 0x196c7094d4f9006) (w 0x17ac3b9465b8c12 0x353c0d6865b0f16 0x1d943ac8e4f0722 0xf7c72987ed084e)) (q (w 0x1ffc3c086ad0bca 0x7400c81b1036a 0x136272ac8030026 0x353c1cc816f02d6) (w 0x394c2138e5506ba 0x17941ef84651ca2 0x6d40d887810d5a 0x7400c8e4f0ffe)))) (q (q (q (w 0x26cc72684490026 0x64009801d0efe 0x353c15d814a9c9b 0xe4c5868235085e) (w 0x32bc36b85530a9a 0x1af4477890706ca 0x1ab435a880d0f26 0x393c72683f90bca)) (q (w 0x1fb40da81b10fe6 0x4c3ff877f1006 0x52e4d9801d0032 0x1544586c42f0ee9) (w 0x23bc36b88c111b2 0x14e422b89e30f26 0x393c35e8903118a 0x7400988030fda))) (q (q (w 0x158c4f14e4d8032 0x2e1c3c987f71ca3 0x3a43f180211346 0x108463780d101de) (w 0x7434486bb0d8e 0x13d425480190026 0x158c4f18bae970f 0x393c5c380090fee)) (q (w 0x8a41118e4d0f02 0x6400e80130efe 0x1dfc0d881b31c96 0xfcc00c8013003a) (w 0x1ffc0a586b314e2 0x29c62b18b008297 0xd641b2830b0f25 0x4c0d9801d1206))))) (q (q (q (q (w 0x1fea185c1b10032 0x19743ed86090bd2 0x20243fb8487170f 0xc2c3c0863914e2) (w 0x188c00c8013003a 0x74009877f0ba2 0x26cc0a5801917ae 0x1b1c6f2430b8ffe)) (q (w 0x6b435f8d4e8ba3 0x1dec3048a450cbe 0x2e1c23f84751b9a 0x4c00e86391012) (w 0x203223ac6230032 0x1fcc7278475155a 0x1dfc4d9814b0616 0x1ffc00c8013003a))) (q (q (w 0x130428c86da8297 0x6bc0d9887a8617 0x6d40d78d4688eb 0xe440c3828e9367) (w 0x1b7c69787510eea 0x205c3fe87630a86 0x16b430a86310c5e 0x181c4d9877b10ae)) (q (w 0x23bc36b8e53085e 0xf9c40187ed0d7a 0x4c00e80191c9e 0x11c410884028b5b) (w 0x6c40d7827d0ce2 0x181c304878b1c32 0x215c3118e4f07ce 0x846009801d0032)))) (q (q (q (w 0x1d9439e87d3194d 0x2b7426984570ec6 0x1b5c1e9867b0d7e 0x215c5d982111682) (w 0xf9c40187ed0b36 0x38442e542119c9e 0x109c5e086531016 0xffc30f86790d7e)) (q (w 0xf341eb86d70db6 0x1a9c4d985b90c0e 0x8742d682110ff6 0x200c3f681b5035e) (w 0x3862108ce4f07ce 0x1d5c31a8e130cb2 0x115c3b187410f1a 0x202c2e584d304be))) (q (q (w 0x19ec35e86bf084e 0x1fb436b86db0cf2 0x1dca2d6c3e71006 0x196632a878b0bda) (w 0x16440bd81731971 0x14e43ba87f709f2 0x134c28c8e530ae2 0x283433c867f0db2)) (q (w 0x11c440187ed0b8e 0xf341ff87b30852 0x393c2d686070b76 0x1fec35381b5035e) (w 0xf341ff865907ce 0x1a9c2d686070b76 0xf9c0da81af0ff6 0x1dfc0a582111c9e))))))) (q (q (q (q (q (q (w 0x16b600c8013003a 0x358427c8e251a5d 0x1d8c70687f70ffa 0x146472985710c2a) (w 0x200c3f686d90dae 0x2ecc42b8e4f0b7e 0xf9c3d984710b36 0x1afc70646598a72)) (q (w 0x38323a8c5bf0d7a 0x19647298615102e 0x1ecc3a886d90dae 0xf9c2df88030fda) (w 0x97c2cd8bb31c9e 0x1d1a32cc857153e 0x169c0dd871b035a 0xa470b897901a6))) (q (q (w 0x11d43f185d707fe 0x194c32c8403009e 0x8442df85a30bde 0x1fb4727880307ce) (w 0x16b442b8a9f04be 0x4c00e877f0296 0x129438941ad8032 0x2604558873909ae)) (q (w 0x11d43f185d7035a 0x100c1ff8029009e 0x17bc12f86530cb2 0x168c2cd8857153e) (w 0xf9c72782110b5a 0x743bf88030fda 0x52c2df80190026 0x278c60184ec835b)))) (q (q (q (w 0x13d425486b70222 0xf342d3830a8423 0x341f787608617 0x2d3427f80c10ed6) (w 0x362cd88030fda 0xf8e5e083e307fd 0x2cdc36c86bf1236 0xc2c0de8b41001a)) (q (w 0x25e44d181bb01a2 0x200c3f68e4f1766 0xad45de859b09ea 0x16fc3c882110f26) (w 0x1dfc00e80190026 0x52c00c801d0026 0x1aec3578cda801b 0x146447786d90f02))) (q (q (w 0x393c4d180d10986 0x7400984f50952 0x4c10887930032 0x1fec3538019003a) (w 0x1e440a585bf001a 0x64009801d0efe 0x52e23a87de801b 0x82006c1ad001a)) (q (w 0xcfc01041ad98ca 0x34407481ac87df 0x6b600c8013003a 0x1ac03f8a6d0f35) (w 0x13fe00c8013003a 0xbe41ac85c515d5 0x28cc08288eb0f02 0x7400982b50fe6))))) (q (q (q (q (w 0x121c68145ad8032 0x1fdc40480210b8b 0x2d6c153817b0322 0x4c00e820d0262) (w 0x340d881af0032 0x158c65f87f68cb3 0x13141ef8b6f0a72 0x13fc24583cd0806)) (q (w 0x1e6c03584f50952 0x64009801d00fe 0x28fc1fd8b0089ff 0x1abc27a819f0ac6) (w 0x100c29c8bb68e27 0x1c4c3fb8489197e 0x1fc3cd84ff0f16 0x4c00e865900d6))) (q (q (w 0x12a42df800d0032 0x743b986af09ea 0xad40d680190026 0x117461c47138b5a) (w 0x152c27487f707f6 0x3400c88c70a72 0x20341bb82f701f2 0x16fc2d684f50e26)) (q (w 0x13fc32c44e9856a 0x20240d6877309ea 0x13a415a800d0e02 0x13fe00c801d0026) (w 0x1fdc3828c951011 0x20341bb88c70a96 0x13fe274800d09fe 0x1e043818c010fed)))) (q (q (q (w 0x13fc3f98a33020a 0x74009800d09d2 0x5bc2bf44e98032 0x11741fd416f8aee) (w 0x32545f88a0c89ff 0x3e450445ad8c4a 0x1fcc66f83010cb3 0x1e4c5ca880d12aa)) (q (w 0x64009801d09d2 0x2f42274c00d0362 0x21ec3ef47138642 0x13a60d981af09d2) (w 0x1d4638185631c91 0x187c0da81af13ed 0xe3c00647578b6a 0x22ee35b88ba8ed7))) (q (q (w 0x20324c0cb110b75 0x313c52d87951b12 0x6400981b3003a 0x1fcc3b587e70362) (w 0x2a5440648bb9176 0x1dac45d821d10a2 0x64009801d0f26 0x200c3f6860a9177)) (q (w 0x19fc1e98b189367 0x1d5a4d9c4d51366 0x2acc0da81af043a 0x1a9c3298a570ffe) (w 0x1fec00c801d0026 0x24ac20d47579366 0x1745cb87e30156 0x1824331827d1c8e)))))) (q (q (q (q (q (w 0x4c40187ed0ef6 0x1a1220dc019003a 0x6944d182b50da2 0x234c43687e309a2) (w 0x3a420d85a30d4e 0x147c28d87bb1af2 0x2fec2bb85190a46 0x743ab810701fe)) (q (w 0x15bc00c80130366 0x22ec3b587e7090e 0x3a40a88020834b 0x146400584c30fc6) (w 0x121c27a8bfb0aee 0x6943c884a91176 0x54600c801d0026 0x25c42dd41a58d4e))) (q (q (w 0x2ac146441b87be 0x864229874d0806 0x1f8412c8d431236 0x146c30486630cba) (w 0x1fb435587e30a3e 0x1dec3b584871006 0x54400c8013003a 0x121c0d28bfb0aee)) (q (w 0x1e420d2c54502a3 0x4c00e81a509ea 0xc743ef44d18032 0xf341e7891b1a86) (w 0x1abc27383df07fe 0x20340d287910952 0x115c12c84d10a96 0x3504331865d0fc2)))) (q (q (q (w 0x4c00e877b0c12 0x121c40187ed0032 0xbaa0d2c1510a72 0x246c6a187df173e) (w 0x1b5419085230a3e 0x6bc00c81b30dae 0x325a1e7c8030fda 0x16ec1e683ff07be)) (q (w 0x14e40da81af0c0e 0x4c3c884a90d4e 0xf3a268c019003a 0x121c26886d7082a) (w 0x12a466d86bb02a2 0x6400e80130f22 0x26021e7c1a50d4e 0x6bc22484571b9e))) (q (q (w 0xf3a20ac6a7036a 0x336c36384150a7e 0x4c3c886af0952 0x6943538019003a) (w 0x19721e7c48702a2 0xf3c268866304b2 0x1e443578151090e 0x69400c801d0026)) (q (w 0x181c6e785ba879f 0x174220ac65d0c8a 0x1052268c4190826 0x1a9c0da81af0c46) (w 0x5442a283ce882b 0xdd41e1865c879f 0x1e54312890306de 0x1fb400c8013003a))))) (q (q (q (q (w 0x106c2f245d1901a 0x1064209864f0c3e 0x17443598cdb0d9a 0x150c2a387910952) (w 0x1a9c1e7880d0a7a 0x7410e8653034a 0x6c40d780190026 0x121c1148223036a)) (q (w 0x2e8a0a8c1511176 0x14c426041a58a36 0xf3e2b18a5c8453 0x106e2ae85290b25) (w 0x7400984e90f29 0x14c4617453d8032 0xd944cd8cae8ba3 0x2e4c3b946cd8d7a))) (q (q (w 0x4c3c982230ca6 0x16b2111c019003a 0x1e4c111879507ce 0x1b6436b87fb05e2) (w 0x200c3f681b1148a 0x74009880d0d7a 0x337c62742238032 0x6ce40681b10366)) (q (w 0x58c260807f119d 0x8740d684f916b6 0xad43ed85310332 0x1eec19081b30f26) (w 0x11d43f18223067e 0x34009801d0032 0x6b63ff81510fee 0x3574321825b1509)))) (q (q (q (w 0x6b43128c951912 0x1af4111833d0656 0x1f8c40187ed101a 0x6400e801308ea) (w 0x6ce6d283f8835b 0x1fec35384d10829 0x1794311865d0c12 0x1c0c29881b3043b)) (q (w 0x13a43ff86ad0996 0x5443fb800d0332 0x6c40da81ad0032 0x11c427c85988367) (w 0x1c0c0cc85310366 0x5443fb800d035a 0x14bc29484208367 0x12d435d8cda8447))) (q (q (w 0x15942cb86d90972 0x1c0c6f785190446 0x372a178c19f067e 0x10560da81b108ba) (w 0x11c420a83f90439 0x13a43ff86ad05e2 0x6d40d881b30042 0x11d43f181510fee)) (q (w 0x6400e80130996 0x88a0d6c1ad001a 0x1d443ff8593082a 0x3438184e9033e) (w 0x1fdc357856309e6 0x4c0d6879102a2 0x1e4a0d9c019003a 0x29744f180f91c6a))))))))) (q (q (q (q (q (q (q (q (w 0x1e4440686b30a26 0x1e4c00e80130032 0x1fdc27487ff12aa 0x1e4423a87e302a2) (w 0x7400981b3035a 0x152c5f541518032 0x105c20e8d6d09ee 0x13dc2b641ad8822)) (q (w 0x1b740a8841d082e 0x6d61bb87928367 0x1adc0da421d8222 0xf241e384ed036b) (w 0x6ce0d9821d02a2 0x8740d981b509e1 0x6ce0a883c9078e 0x6d627986a70989))) (q (q (w 0x17842ed82730c9d 0x88e35584be843b 0x32543ca86b30359 0x6cc0a888c50a72) (w 0x13040748d528367 0x15dc2be851902fe 0x2fac2438539078a 0x105c0d987810ac6)) (q (w 0x13d40a8841d0822 0x5441e483c7192e 0x6ce0d987810d5e 0x147c28d85411235) (w 0x198c2bf857d04b2 0x6ec68742738cba 0x131a178c9e5067a 0x1aac28c8523173e)))) (q (q (q (w 0x90e11e8242882b 0xcb41a08d711235 0x78a210c5250a3a 0x17ca0f1c3e11ae6) (w 0x11d62f285db03da 0x12d62518d4109a5 0x354c27c80e90981 0x146428d851d17d6)) (q (w 0x14c41f787e28973 0x134627c84bf14ce 0x144e243853b0aed 0x258435384d117d6) (w 0x1afc25c89e10db2 0x6cc5b883c9078a 0x54420e8411082e 0xf9c559879489a3))) (q (q (w 0x1a9c4bb87591c26 0x15dc4b0860f19e6 0xf2c32989e10daa 0x2dc41e283bb0ee2) (w 0x107420884170366 0x1e4a3a6c48702a2 0x11d426c83d30fa6 0x1e542b983e11826)) (q (w 0x80c13987451236 0x198c6a1862304b2 0x1a9c3bd86090cba 0x279407484c70d0e) (w 0x105429187e31aa6 0x121c3a685190a3e 0xeec3b883cb0ca6 0x2dc41e483c7078a))))) (q (q (q (q (w 0x107420884170366 0x29123a6c4d102a2 0x3a43bd8021067e 0x1f8c25f84c10d4e) (w 0x1d345f584f914ce 0x107420884170792 0x1b623abc151078a 0x1d5c28c853107de)) (q (w 0x2fac27c8a670fc6 0x105c1e483c50e9a 0x1d360a8841d0822 0x258435381f70b75) (w 0xcfc36d86070c12 0x105c1e283cb0042 0x19f40a8841d0822 0x33345b841f78e9a))) (q (q (w 0x107420884170366 0x13e4114475782a2 0x3a43ab8beb0453 0x104420b83c503ee) (w 0x2faa0fbc151083a 0x1f8c53384f9199a 0x2dc41e483c503ee 0x107420884170366)) (q (w 0x1aac6fd41f782a2 0x246c2b98cc48eaf 0x198c0dd825904e6 0x121c28f85ab0cba) (w 0x13e43538beb0ef6 0xeec3b884c1098e 0x1b0433d867909a2 0x1d5c3f1874d0d9e)))) (q (q (q (w 0x6cc5b881f70a32 0xf2420e8411082e 0x1f8c6468151078a 0x7dc28c86d10eae) (w 0xf141e4874d0cfa 0x157463e41b382a2 0x9ce0cf88f883ef 0x1b1c3648cf118ad)) (q (w 0x316431c85eb0d32 0x19ec26b44d18dfe 0xf0c1a086d689af 0x108452246cf8e92) (w 0x182435e89891936 0x42408687908843 0x1d360778c168da3 0x1dae03b807d0f21))) (q (q (w 0x5ec29184cb07ed 0x16f40298adc8f77 0x1f9e45988870b46 0x184c1f889bd09a5) (w 0x22e445987e71156 0x19ec33c867d0996 0x1b6c11c86d90d7e 0xb3464980d501a6)) (q (w 0xfc6291833f1a32 0x332438a8c130ec9 0x22f42f5887f10aa 0x203430485a70c26) (w 0x169e0db88871172 0x169c45586a71a35 0x354069882707e2 0x19ec35f81b70c0e)))))) (q (q (q (q (q (w 0x346436d8c930cfa 0xb34291833f0db2 0x11f428f857e87e3 0x1f9e1f98aa68b4f) (w 0x2c23f6c0471b71 0x1fee0ca80bb08c6 0x32aa401c2971441 0x234e42a88bb856a)) (q (w 0x86c10f824514d1 0x1fb428c8d1891f3 0xb72495c4f9036e 0x25861998d191376) (w 0x15746e78931161d 0x24c635384a90ac2 0x209a4b8c1cb104d 0x6dc48888550632))) (q (q (w 0x10c3c0883f01a2 0x34441f82d90566 0x71c38e4981836e 0x1f5c1988869104e) (w 0xacc4c080c301c2 0x215435b82d905ba 0x6dc4b8883f1222 0x2b943eb497181a2)) (q (w 0x130c4f188550a62 0x1a9c4b884f51262 0x31ac43449318952 0x13140238ad91262) (w 0x1a9c4b884a909ea 0x1edc2448d0a9263 0xf34095819b025a 0x13d4262804715b2)))) (q (q (q (w 0x246a4c0c6a70952 0xcd429f83970ff2 0x22cc3eb8363064a 0x2ea40c788551c5e) (w 0x11f429c87b713c6 0x15fc2bc844d0912 0x22e4406812902f6 0x2b642618519110e)) (q (w 0x12a427a84c5008e 0x25c44c088690d4e 0x1eda192c9311146 0xf34413807f16ae) (w 0x1a9c25484f5098a 0x1ac49888a312e2 0x11946e74325864a 0x12a45d484ed0a0e))) (q (q (w 0x11ac27343358d66 0x52498c6b30bb6 0x1fee29a852d0ff6 0x25c629a852d0029) (w 0x260635983f31431 0x1fb429785290029 0x15742948c4a9337 0x7b43e249b38952)) (q (w 0x664434838b11a6 0xfec067814302c6 0x34ac45947c58f02 0x91c3e283f511a7) (w 0x119410d821f048a 0x13b4275883f03b2 0x1a1c34786ab097a 0x11c1e688ab036e))))) (q (q (q (q (w 0x12a45bf89b30952 0x15b427544bd808e 0xf74343840f0826 0x11c25484bd16fe) (w 0x12f627a804715b2 0x13b41fa80dd0f01 0x12ec02384a90d66 0x22ac0db88d3097a)) (q (w 0x2b641928827079a 0x1aac5d244bb808e 0x130428c8ce2897b 0x5fc2bf47c5917a) (w 0x146467188bc91a7 0x26ce25481b7097e 0x18243e280d11405 0x22f44d986ab107e))) (q (q (w 0xc643c047c5836e 0x215415987d701c2 0xb7448882d9067e 0x6dc021891901a2) (w 0x242c2bf42d9904e 0x4c2485c17b032a 0x117c23586710412 0x13bc12f80de8413)) (q (w 0x22cc06fc59b0b96 0x112445c83df07e6 0x26cc1048b6e9367 0xa9c4518b0f1216) (w 0x21a429885350a5a 0xcfc199832b0fae 0x20fc30386151a32 0x131428c86ab15ea)))) (q (q (q (w 0x12a40db82d90982 0x209c25d87c50ca6 0x366a104c3251156 0x8d41cc42d98a5e) (w 0x13d410443258476 0x12ee1ac88e88413 0x21e23e2cd870255 0x3240ae48798b3e)) (q (w 0x36cc263490b8186 0xe8c38386950a62 0xebc15281fb054e 0x5121d1c37b19f2) (w 0x1a9c1d141458a1a 0x58c01f824703b2 0x12f625684bc8747 0x26ce1a086110db5))) (q (q (w 0x1c7a4fbc9bd0af9 0xfb42694a039c82 0x14743a3891b0862 0x1b644598235085e) (w 0x19f43418d6b0dae 0x221e44388b90566 0x1d344ab8a030f01 0x20fc15f81c30392)) (q (w 0x249c5aa88871956 0x51c1c781b710aa 0xe641c9825506b2 0x221e10488970672) (w 0xce41c782ef1c5d 0x91c5834887910e 0x221e4438826924f 0xe4c42a83591ab1))))))) (q (q (q (q (q (q (w 0x20fc19988bb12c2 0x27da4b0c4ad0146 0x258427c88a30912 0x209c0fe80770f02) (w 0x6dc01c89d90f6e 0x3a427c8c8492c3 0x228c4de8cbe93b3 0x1f5c104896113b2)) (q (w 0x26f45ac49d9910e 0x1a0c15c82dd0e1e 0xccc49588a31956 0x6dc01181c9107e) (w 0x24ae4438209112e 0x228a4fbc957024d 0x27dc09884f90e22 0x1edc0c7892b1407))) (q (q (w 0x2584074889713b2 0x209c10488870fae 0x24ae0be87d6910f 0x24ac074817b1405) (w 0x57c4f3816292c3 0xfc0e481c502bf 0x3a40bd838f12c2 0x61445149619256)) (q (w 0x24ae49589610a62 0x24ac03f81810f6d 0x82444b8887104e 0x5ec03f80ba910f) (w 0x32fc2bc84710f6e 0x76411e82470aee 0x22cc0ed8c18847b 0x71c1bd8ddd0602)))) (q (q (q (w 0x21544068957047a 0x281c3db423d8a8a 0x32fc2bc8b6308e2 0x22ac57a86090aee) (w 0x8f401c803f039a 0x22ca01fc545036e 0x3e40908a57088a 0xe8c510839f126a)) (q (w 0x3a46ba81910e0e 0xfc28c85230fae 0x151442a805d101a 0x1eec3eb403f9146) (w 0x2eaa11ec2ed0f8a 0x255c0218cdd0f76 0xfe451803f047a 0x1f1211ec04319b9))) (q (q (w 0xcfc4bc43a392ae 0x1a9c26185310fae 0x28c41f88f903b2 0x303c1028117095a) (w 0xe8c17781b716b6 0x4ac27c819f047a 0x2462102c19f09f2 0xe8c10280d11222)) (q (w 0x6dc27c819f047a 0x81644388690412 0x1fc4de8cbf0f6d 0x6440748131047b) (w 0xcf41958dde8747 0x23ac52b8bc7148e 0x27dc4de82b512f2 0x111607c88971172))))) (q (q (q (q (w 0x225c54882ef007d 0x3a40db8121088a 0xfc43eb83a30322 0x228c44b805d107e) (w 0x8f4093403f90d2 0x1f5c0748191007e 0x228c02e883f07e2 0x21a41048897040a)) (q (w 0xf5201fc827110e 0xce46514205884a 0x8f6153820e8413 0x130a1d1c0e90fad) (w 0x3a426143d58a5a 0x10961ed8d0087e3 0xf1a114c0e90451 0x2b6a222c043018e))) (q (q (w 0x303c09884c30076 0x1eee0c985310452 0x14da3e2c6ff167d 0x311a406c40f0832) (w 0x10d461b48878a46 0x130a22fc50708be 0x146429188f9921a 0x24ae1eb8c7a9233)) (q (w 0x30da49ac529186d 0xe324abc4950922 0x285c37a49618626 0x279e03b880e93b3) (w 0x27de087810b0fc5 0x30da501c2770459 0x1574503c48f0926 0xed2504c5930b32)))) (q (q (q (w 0x188c481835912fe 0x1af433b86750c0e 0x1f8a1dac80f054e 0x2f0c10a80ed145e) (w 0x100c0358b5b09f2 0xa9c1da84711586 0x93450143b5901e 0x25fe18986770cea)) (q (w 0x280e564855711f9 0x7621dac19f076a 0x76c2d64a178536 0x1c1450145ad8b9a) (w 0x149c36a43b5876a 0xde41b886cf0786 0x1af420687610eee 0x28fc16c89348d9f))) (q (q (w 0xc6a3b0c4f31412 0x25c2cb477787ea 0x28263d383b09407 0x28660c88aef1b39) (w 0x141c2978565186d 0xdbc1ba834294d3 0x29c60bf87be8687 0x200e51b880314b1)) (q (w 0x29663df8ad51945 0x30da54ac2c9019d 0x1a92553c6a71c7a 0x30c06384eb0a1e) (w 0xcd406586a48187 0x30c26184c50a16 0x167c35986a70952 0x31e35987e68187)))))) (q (q (q (q (q (w 0x30a065c619133d 0x89416543358022 0x179418d86a50c9e 0x31f41fa850f14ea) (w 0x104c35984a9040e 0x10c650880e8597 0xb2c3f183db098a 0x1a9c25487df066a)) (q (w 0x17a440740438b3e 0x12fc22085b30597 0x12a40218c371b9e 0x24c2021c59f0d4e) (w 0x12a402183f30596 0x1312021c4f50b3e 0x13d406e80c31b9e 0x370c3f186a70952))) (q (q (w 0x31c2cf87df19de 0x10e40780430bce 0xfea061ca7511d9 0x1e7a165c4af193e) (w 0x12a464b431b8312 0x1a9635b8bf68a1f 0x19e41d806707f1 0x24d23f3cc151065)) (q (w 0xa247214931886a 0x19e435f86c10506 0x24d630489e10cc6 0x315c35984e3107d) (w 0x34442f488290bb6 0x20b449a88350b3e 0x118422484711072 0x203c248879f08ba)))) (q (q (q (w 0x24c641e85191262 0x146449ac4711829 0x143a4cfc9311066 0x267c4188ab18d66) (w 0x10d422f8931171a 0x267e2948a069263 0x1c044154a079262 0x15fc41f818518b2)) (q (w 0x2ace352882911b2 0x2aca56dc70118b1 0x12a428c850b09ea 0x117c22e850e9567) (w 0x2acc61b4aef8d66 0x10d422f847115de 0x24c650388331262 0x11c44988c151061))) (q (q (w 0x24c650388330a32 0x240a503cad51181 0x1c0450c4ab386ee 0x1f7c2a5883f15df) (w 0x6144154b078556 0x15fc2bb8a71160e 0x1e7a583c51908e2 0x11c42bf8b070306)) (q (w 0x16343b04b078a32 0x1d8658388330b16 0x20aa470c8e111a9 0x317c3308359044e) (w 0x23bc5648c950642 0x11843cf88e1107e 0x14a461b89571c66 0x1464238858b0b1a))))) (q (q (q (q (w 0x1d8441e843508be 0xd0a113c931106e 0x3254414823b06ca 0x20fc35b88ef17c6) (w 0x51c25488d509ce 0x89c24d8b8d101a 0x117c28c84711072 0x20dc3b0883d086a)) (q (w 0x30da113c4f51262 0x20cc2c58529012e 0x10d423883810f72 0xd0e41582271062) (w 0x203c56e8713187d 0x1f7c2c5858d020a 0x20dc11388310a32 0x20a43f3882b1262))) (q (q (w 0x20c428c84710686 0x24d44184343844e 0x296222fc519044e 0x14a44ab879f0516) (w 0xd0c22f88330a62 0x20f44cf87e68687 0x20c428c84710686 0xa0c3214343844e)) (q (w 0x1e7c507860f0cc2 0x255c41e8ac91656 0x14c4294899f0f7e 0x262411d84e11066) (w 0xd0c41f86bd11de 0x24c441b82271062 0x14642388839105a 0x118422e88e0844f)))) (q (q (q (w 0x2b0c25788308687 0xf34114445f87be 0x180410144af95aa 0x103414381be8b17) (w 0x2ecc60486630062 0x166c3048b3b1682 0x20e44168835037f 0x36b22c6c4fb08e2)) (q (w 0x117c1ff471389f2 0x1c4c41486cd107e 0x37419c841d00e6 0x13e40ce84c3121a) (w 0x12ac11384710fbe 0x127c1ed83cd0d4e 0x163420986530832 0x13e425f445f8b7e))) (q (q (w 0x89c2c686a708be 0x104c20c849b0956 0x36f456a445f8ca6 0x2d3c56a81970642) (w 0x107407684c1079a 0x13cc52e81f70192 0x145c304849b093e 0x1f7c0218a75106a)) (q (w 0x12ac2098419044e 0x10e36386ad0ca6 0x8fc05280790161 0x36f4079815f06a6) (w 0x7de1c7800f0112 0x8a41ee86a711f1 0x51c0cb81f709f2 0x127c24d84ab044e)))))))) (q (q (q (q (q (q (w 0x7de32984130832 0x87c5738035101d 0x1f7c572813f1052 0x145c00780170f7e) (w 0x5e11386c70956 0x167c65480cd0dd1 0x197430488350d4e 0x203c37b86fd0c46)) (q (w 0x5f43568cb906b2 0x7dc3df801707f2 0x20dc021841908e2 0x1b1c255851708be) (w 0x14c5df4017844e 0x3362a5860c8087 0x15e209fc05503c1 0x103c4b541f794e2))) (q (q (w 0x117e1558c3086a7 0xffa063c5e7018d 0x151c23986e108a6 0x151e1b180088a2f) (w 0xc3c36a8d7d11f9 0x163635e88c511de 0x20cc49d84f9145d 0x11c4038460d871e)) (q (w 0x6243cf82a50172 0x20dc02f84f51062 0x18340f5882903de 0x49a02fca2f00ee) (w 0x1dc3df8191121a 0x66c18d46cd80c6 0x17e30686cd00be 0x13d407c8c011061)))) (q (q (q (w 0x1dc4868131024e 0x18363df88370322 0x1b3610a8a170425 0x1ba62cf85e919dd) (w 0x20c4389c18317f9 0x1b3415286e90f3e 0x234441e800f042a 0x182a366c07700be)) (q (w 0x135433f8b1907a6 0x17a441888350a8a 0x49c07c86cd09ea 0x234441e890d0262) (w 0x1dc41c882d0c1a 0x17e3df819100be 0x17c41984f91c51 0x17e03b87bf0322))) (q (q (w 0x183602f88871061 0x1b3608784f5025d 0x1ba62cb82270b25 0x12845228aa71069) (w 0xb6441e84d50cf6 0x14e42af88850aca 0x1c0c61f83210dd2 0x2b9c4148a33107e)) (q (w 0x20cc27c812f01f2 0x1f7c36688310c1a 0x17a306c077001e 0x1e7c1c7893b0312) (w 0x194202fc60d0336 0x183633886770e02 0x20fa328c6af15bd 0x19de43983011496))))) (q (q (q (q (w 0xc1a366c3f518b9 0x1d8635b82c70226 0x1efc503893b0255 0x1f8c06e84c30a62) (w 0x3b455447b98ade 0x13ac34387b90fcf 0x278c41484f50952 0x2036503882a8f73)) (q (w 0x20d4210883d0e0a 0x1ba411481b50f7e 0x27dc08e811b0076 0x20b44f188290f72) (w 0x1ee627a84a91072 0x13d44fb811b1611 0x23860768b0891a3 0x9d43f88b611055))) (q (q (w 0x1a1c5f988c71052 0x1f8c06e8b7f0982 0x30dc29788d111c2 0x14e42b0855d154e) (w 0x279c27a84a90f72 0x1c0c40687be84eb 0x234437488290a62 0x2a3c2b1811d0222)) (q (w 0x13d42548275107e 0x27dc03e880e84eb 0x14e429a81f68f73 0x236441f88ed0186) (w 0x1ee427a85190952 0x27bc41541f79052 0x14e4283856d124a 0x278c1638a1d07e6)))) (q (q (q (w 0x13d428c81f70422 0xf7c20041f78ade 0x130434383cd09da 0x1f8c06e81f70986) (w 0x7de03584f50952 0x14043cf8539197d 0x13aa3f8c4f500e6 0x1a1c24481831272)) (q (w 0x7dc03c87e70f3e 0x7de27a84a90fe2 0x1ee40fb82751065 0x2ec113816283ef) (w 0x2b5413e8089031e 0x61400483970642 0x1ee650387be84eb 0x3b413a8ca51065))) (q (q (w 0x4e213ac82906c6 0x2640bc81750a06 0xcdc3a3872b0e36 0x1e7c0c086ed0726) (w 0xaf43dc814704ea 0x20b41b182f70576 0x26641480231072 0x4e607681910261)) (q (w 0x27dc08880991056 0x5d627a81f701f2 0x20ac0cd831b1275 0x9d638186e882f3) (w 0x4c215ec53f1235 0x3b40ba87bf02f2 0x3e44fb81110132 0x278204cc4f503ee)))))) (q (q (q (q (q (w 0x130458d85190bfe 0x24320bac3cd0616 0x14e4547883317d2 0x26425484f511da) (w 0x2d040ba8b3a8637 0x20b4313831b0c12 0x12a406184231072 0x5d62cd84f50132)) (q (w 0x2cac59b89010f7d 0x1b6436a823b0432 0x1e243a186bf0a36 0x2eec41c882d0c6a) (w 0x8ee211812902f6 0x5d411d89f51219 0x166c2778a9d04be 0x20cc36e80c303ee))) (q (q (w 0xf7c4768539151e 0x26427a86af09da 0x27d43df40c38952 0xfd465f879f1a7a) (w 0x7dc3ef80c3106e 0x2a3c41986af09da 0x12a427a88ed0a72 0x37f448640c38132)) (q (w 0x1a9c6e784c5097e 0x1abc63480c3106a 0x159c29c8a8f1066 0x26425484f511da) (w 0x203c02f882a8187 0x5d6074894280bf 0x4b409781791219 0x5e604c84f503ee)))) (q (q (q (w 0x1ee44148b5f13c5 0x2640fb84f502ea 0x266061883f06d6 0xdac04c8b5d1065) (w 0x13aa04cc0c3107e 0x2640bc40c38d66 0x5e62978c368133 0xb620fbc2210dc5)) (q (w 0x28841d742218e0a 0xc6e3638ba68477 0x1642281c701168d 0x11cc5e54197832e) (w 0x5e629481788bff 0x136e26d84dd0df9 0xc0a13bc2770c9d 0x137635886fd0d3a))) (q (q (w 0x1b6c33c80431c71 0xad44d180d30db2 0x112c3d9464f867e 0xc4c11f8dc08e57) (w 0x111e45b84468f67 0x262415684b51a4d 0x20362df8e0c8fe3 0x1364269867f194d)) (q (w 0xfe42328b8a916f 0xd9c1ae871887f3 0x12ce25986ca91a3 0x1e2a0e7c6a9039d) (w 0xfd40f946cb8366 0x54440441f38d6a 0x23860868a7e8f17 0x2a1a480c11514fd))))) (q (q (q (q (w 0x24c615f89b1145a 0x1eaa49ac33313d5 0x24dc66549438302 0x1a9c6e785b292d7) (w 0x115c27e896c933f 0x1b9437182590cae 0x2f4c2178b1d0722 0x1b8e19988ef0d7a)) (q (w 0x1b9606e80ed082d 0x279e294852f191d 0x24ca4f5c333169d 0x10a448d49f7858a) (w 0xe641c986db04aa 0x23d250bcc33166e 0x23bc36b8633085e 0x1af436c84fd0d7a))) (q (q (w 0x18ce48188c508ae 0x1ffc53b85eb0fb5 0x54440486dd09d2 0x1fa427741519192) (w 0x1abc1e744e9953a 0x15f428d897c879f 0xbe23f4c8db0af2 0x1bf23ffc2f71ad2)) (q (w 0x202635d867918f2 0x1c6c4c483d11b01 0x18c43fe8747084e 0xe4411a86d691eb) (w 0x170c17a4235866e 0x23d426782bb130e 0x23144da8b050a9a 0xf9c17780050bf2)))) (q (w 0x128c47a42f58402 0xdbc36f8a231186 0x17e41f3820105ea 0xffa17ac2ef000a) (w 0x116c227861707a6 0x33d2267c5f90ec6 0x153621389890852 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(4,53330676531260),(5,14765711541),(6,1573027),(10,119860593524869),(11,631416523499147807688283922484),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(26,9408663730893022838934),(30,15089860038491833032708),(31,17047003262),(33,463924641380319239),(34,69825297244231),(41,56631425687559),(46,123158255804585),(47,98965106720820),(48,126457663250575),(51,9408924972111030304974),(52,311994441502579288907440308268),(56,463918595744129040),(67,55530504822801),(73,85771571437601),(75,1153061706366836926),(76,14429880372),(78,9076798003793396162710),(81,118759403888787),(83,67076987822125),(84,8302034753247350358097),(90,68010194893611054185111712),(91,515044718533180521813973803150),(97,8523395679932775022742),(98,1031445275444134084),(99,1085494519158989007),(101,9003096602489420095684),(102,69826371133505),(108,1008892638194090080),(111,2555860940669245102572236379209772),(113,32040223829836485148057604),(115,815247201072857245),(120,427876053151957025),(123,896315842521899142),(126,1787980734951604228),(154,262466865186185465618499870747),(156,972883632921313413),(158,9039904516195933970589),(159,32039153918684608174850087),(160,609136020754362200886062203014),(162,121508518387858),(165,1335348),(168,140200686117036),(169,418870503634346005),(171,9003038047444571160708),(172,995401083450130587),(175,544751652366511396798814388364),(183,53332488618047),(186,1013428673951481992),(187,118209647952019),(188,1013431426019131444),(196,6509797393),(203,68010268698602297355378833),(210,7248552027),(211,218259904036963),(212,16108069005),(213,9408924968811891458255),(214,4990022472861493840098500797259871),(217,80273342496881),(218,8449622213886727454868),(223,2292174759634533761271859945938996),(224,1315106069726666756),(231,8892375604550803300525),(233,125906363785349),(234,604186074354943536044875022504),(235,16107004001),(236,1026919682631049348),(240,32038674285319895036256262),(241,17614339972785211798528644899104153606),(249,8560329705974398378119),(250,126457663250599),(251,4686022494356817854511),(252,1035927981531652230),(256,56630687752199),(257,279808000370424893023302664236),(258,1459221260285812740),(259,9076770979996205637767),(260,35737349365777),(261,4990042280206309504228330138943636),(264,126458267099270),(268,1769972931565568044),(270,628947897750361596845895565510),(272,8892344072205176938656),(273,990910679371776181),(275,121510062096436),(276,15101100189),(277,572024230267854903),(278,102266259734690),(282,67074571878445),(285,58337681351883070110957725),(286,8892375584755768672420),(289,9003042556542897758381),(299,1107986124788383891),(302,30239925592079),(304,631419243840446821342454792354),(308,628947895647185040374613950614),(310,1144046262788145329),(311,864796144299327655),(312,17614238560735380151424580822902341649),(313,9408852909568586088641),(314,631417430304224515451136507956),(315,1144046262788145343),(316,8264965586775809491040),(342,8523710524),(344,508950742452011053),(350,2150175607069564678944540112306220),(357,631423777459952433327488295118),(361,3726683693039764267029),(364,9445818456959042035872),(367,963883583311110295),(368,62129185456164),(369,103366241058964),(374,118760209096854),(376,62129185398829),(378,4685972950911551987756),(382,73752887702700670584455300),(384,104465886920854),(388,35738154827793),(389,7969660028117345337381),(394,633902377732338309335967088800),(396,968374537145360519),(397,633902378211994207992644591822),(398,14430011573),(399,65289927183391671882604654),(402,59927746158624),(410,69823915677937673893593235),(413,262463237855265752723526688774),(417,77380661294731738014687439),(419,9445881489758484709533),(424,851279847053607069),(425,139653010940109),(445,869299743725289634),(447,819754094066827287),(462,9445746396616225054880),(464,314473646016356425058098823212),(465,139647976980508),(467,53332421533776),(468,62127776063527),(469,67076383842349),(474,574473699764948415592690016308),(477,80273342496835),(478,67),(479,6308945987),(480,1747451636101980164),(481,34156176199688194714189870),(482,887298196832829572),(483,896305396087570564),(484,950348591616016516),(485,124804368744580),(487,140202833797270),(490,9002997515050005274772),(494,125358017388676),(497,56631426146372),(503,5756041750219114127413),(504,1098999269854691485),(507,1144031959606591520),(508,77078245480472634096861318),(509,126457663250566),(510,7181353014),(517,1031424932129833108),(518,15053020595190753755202),(520,923326993851793540),(522,7748515315999771992157),(523,932334193106534532),(525,9445746396066469306528),(526,986377388634980484),(527,6752310062980900307046),(528,4685981959761013784605),(530,69217054412140212074381445),(531,6241755206),(534,50582702825532),(536,14942340133497879494722),(545,67627347927078),(546,7342610376390283010182),(547,40546241087151246336802813209816236200),(554,38387453479846891496267846),(556,9445818439365111021737),(557,69826572378191),(559,77380144655278989489971345),(567,131957436235919),(570,609139043659274608960014434487),(577,508960089374457885),(578,53331481591825),(587,72845344589573134576918664),(595,1751951388109856789),(599,1013408876835905597),(601,74357940935341589365407891),(602,59379735519302),(603,7895909078422180773920),(604,8043708269823942959195),(605,105007051874326),(606,118760410620051),(608,120960776175764),(612,1130537661654302868),(614,495452590235639891),(615,4516396374932434123013463046634719055238758405),(616,77077913371531361771659426),(619,67625804152854),(621,77078245444445487419154622),(622,9408911456361728368806),(623,125358822563987),(624,572010485164728400),(625,963869284827062324),(626,14966907031),(628,110621361578704934185582662),(631,60480052568134),(639,126457864577158),(640,999917878961578119),(641,9408924972110560370878),(644,67707815810701164580929684),(647,135254830145734),(648,105007723020336),(649,508960090381574231),(650,30240126771220),(651,572024229395554372),(656,1148549310511906918),(670,1884323),(675,53330676514871),(678,8523456582),(706,6752183940748373975134),(708,2251609936497483573855380341899308),(709,2292187140546157676566991220514860),(710,38387305905897049524961308),(718,972895730301067430),(720,15436906723),(722,4501496501875354517541),(723,6510190624),(724,17946728128607861300258957993254961196),(726,55313042229331244914237510),(727,59380405968901),(731,47832447229990),(734,247607957346947703477347958790),(736,4501505510174121058354),(738,62128916791325),(743,262471398731841019023376564228),(744,123709488013469),(746,1044962119425319062),(747,2150185501824687082370019671310342),(748,131404995559591),(751,1071984270166769830),(753,125906229469331),(762,51682885509175),(765,12885778485),(767,6510207008),(768,7248289851),(769,118757323243653),(770,631423777755100324211444867222),(773,279806489139381418887819214852),(774,4888645092304779248445423617441966),(779,13429734148748914294828),(781,9003096601389706879145),(783,131957301805228),(784,130307430383788),(793,314470623812604946517932359740),(794,13503584177088541343790),(795,77077323039681759478710324),(801,2576128491667288936085707345477676),(805,124809335308436),(806,1080995317645164718),(807,34155954847759911646306333),(808,77077913330993465621053602),(812,83021651566679),(813,11953999126450166874161),(820,118757994504342),(827,58337423115476037834358836),(840,1130507972356915350),(850,999917878962176183),(860,62129655357488),(865,572007736318550042),(869,131951194325124),(870,8523368657784918950023),(871,2576145826152717039800105996664895),(872,963870935705747542),(873,9445881521099197178046),(881,4685932398172464201781),(882,113810326331526),(884,77379554490087313092378676),(885,131951059804241),(886,4362461201),(892,1153061708313116862),(893,963869838073323654),(903,126112335646474244),(904,53332152950839),(905,62128917241873),(906,1787965337157812228),(907,5192905994554511962466671706652840),(908,1751958533056086060),(909,1823994134176776196),(910,9076667379610442629270),(911,99516138307731),(912,270246217769000979),(913,9445881514501254799550),(916,3350805),(917,56630687965263),(919,3219749),(920,3252517),(921,3285285),(922,1819509227992162308),(923,9408924972660719100111),(925,144296839372839969541017827015459265232919),(927,3350823),(928,14352044320389790793794),(929,14499618272979467206722),(930,1783483730447679532),(931,1819512527466643500),(932,1842030525603495980),(934,12617949362),(936,9408852905719489896608),(937,8117540269468389785732),(938,1148518522441482390),(939,120960373522613),(940,3252549),(941,3285317),(942,3318085),(944,118209782268051),(945,14942340130748496445506),(946,14610298737421724516418),(947,1824007332880343058),(948,1787978535861379090),(949,963863238788849750),(950,815249400767201437),(951,118207567528072),(952,80273342496875),(953,92368775725188),(954,262472305979671133941301526556),(955,1040450275608289415),(957,1026900988382969956),(959,864771401797632064),(960,1143994578694602878),(965,1966243),(968,963850593599782998),(969,819735405523927094),(970,1035908187637710950),(972,9408924951217087725728),(973,657604719426961424),(978,69823350874141),(979,8892199938873414262946),(984,609136020865042665324292497545),(985,105016045478050),(988,810733699196182580),(989,9003024536644548272276),(994,77077913376038260135559344),(995,1008886589873487968),(1001,14647106643980540108804),(1004,4538408008819061309486),(1006,9408852893623184015517),(1008,6778396717),(1009,810728206269186100),(1010,77078245412924138787963070),(1011,1098997070428184709),(1012,262472608247911428357827690528),(1013,77379554359459282855035026),(1014,120960775921797),(1015,69521204589670400959856808),(1016,172881389123952964575312970927583560843308),(1018,454892702778236933),(1020,56628540219439),(1021,547227834528895546174341185669),(1022,314470321470415540720478142508),(1023,10847144912743133528070),(1024,62129185718332),(1025,77378373722796522057474193),(1026,8523595835),(1027,14647138180723541983236),(1028,77078097798420454123036742),(1029,60480052543575),(1030,2555860939762476901350322098241602),(1035,21103644601263457654040081686669410348),(1041,69825297096763),(1047,864791743903596608),(1053,1148550411634647238),(1057,91816133935174),(1058,8449581671041633255484),(1064,1148522920622260288),(1067,60480052568151),(1068,2150098844208105591415719610859524),(1074,3959857188),(1078,73752592230469239596253254),(1080,887309742778802308),(1081,1148524020133838998),(1082,56630687834167),(1083,436900846270685201),(1084,8560329707622524969126),(1085,12148162724),(1086,1783483730917580844),(1087,8560329682331811217570),(1088,77380144857964065217847501),(1089,9076811516241478566086),(1090,1148541615004549255),(1091,6510272541),(1092,9372026958920956649616),(1097,4501275802401721557015),(1103,51682885427238),(1107,414365254605529110),(1111,7248511027),(1115,10847149437785721061430),(1117,35737819324452),(1119,35738154885152),(1120,35738154885149),(1121,56631157776466),(1122,8523595838),(1123,8523595831),(1124,1148524020670759074),(1125,609136323133165828765366542398),(1126,77077323026176458423279776),(1127,108313439240333),(1128,1751958533525987372),(1129,53332488618013),(1130,9408812373322977894598),(1131,463909248217432086),(1132,8523620407),(1133,53332622811168),(1134,1071984270166614182),(1135,9261373541367915528358),(1136,127005875388551),(1137,66498963579883003948712076),(1138,67624126308374),(1139,51682885394454),(1140,34088551882774),(1141,47832917008437),(1142,9408839395470833500310),(1143,8523579452),(1144,9445881516150522241214),(1145,120960776290485),(1147,14563999840),(1148,9003002018649631784988),(1149,508962289740120093),(1150,8523726942),(1151,572017632124526614),(1152,1040449723704950919),(1153,8523726910),(1154,120960775880837),(1155,572024229194113079),(1156,427877702889340951),(1157,6936696433976968110220),(1158,9999646748),(1159,869296994543542434),(1160,30240126828564),(1161,105015239254048),(1162,11275509812),(1163,100065557790772),(1164,9002984000945004453940),(1165,262470492037476332793191841836),(1166,35738289086493),(1167,134153036538003),(1168,14832099388),(1169,1148522370866495638),(1170,1148524020133937302),(1171,108312969576589),(1172,9445881521099398504638),(1173,1031448024223162516),(1174,572019281996005438),(1175,123314344747336098625716290),(1176,609140250887777570182977994900),(1177,105015844151461),(1178,105563585749045),(1179,1148522920622260386),(1180,122602056712224),(1181,810736450055700532),(1182,963858837386477632),(1183,88521222914112),(1184,69824827285557),(1185,1008885487811174433),(1186,69825498669118),(1187,116010759012502),(1188,77380661420837475651690679),(1189,1144019321397624999),(1190,77379554463061318557016224),(1191,20272877106370138091793196425368715270),(1192,9445818439365110866080),(1193,968374537145335958),(1194,14429905059),(1195,8302016732799110881332),(1196,67076719288349),(1197,67076719345693),(1198,118757994430473),(1199,14832607354),(1200,1144019321397625006),(1201,571992890495352870),(1202,7969714098256210960519),(1203,972865490979455109),(1204,972895729294057607),(1205,77078097640790622163222690),(1206,2271904730338006202848682145497134),(1207,544759510679549847462585991314),(1208,121509860581509),(1209,69823350833184),(1210,9408969986663605567636),(1211,73753330478608783041462468),(1212,32989040255012),(1213,11990861078954968186946),(1215,633898146454972586095898132642),(1216,8523409190731657134287),(1217,34088551882790),(1218,75566866777478066511241399),(1219,53881573171255),(1220,8523710556),(1221,571992890495377446),(1222,8892344059559316570269),(1223,1080989267109191734),(1224,631423777865825845540898136226),(1225,9445818464106941382829),(1226,77380144857964065150599372),(1227,1148555905367113890),(1228,67077793128493),(1229,1013428677239939205),(1230,81917643251765),(1231,8707908163813708087502),(1232,67076383940677),(1233,32989040254996),(1234,1098981675453816996),(1235,77077581330114941900103842),(1236,62128917102660),(1237,508966138299514948),(1238,869298644079460514),(1239,105565935550637),(1240,1098977826827509908),(1241,62128581353501),(1242,47832917008403),(1243,47833118335014),(1244,30240126844950),(1245,1098997070427824149),(1246,139652338819167),(1247,1044961022799282309),(1248,47833453846550),(1249,74357719601440902302318798),(1250,53332153073729),(1251,50581561843732),(1252,98410317651988),(1253,1107986123713929267),(1254,83021651173426),(1255,1098999269451923477),(1256,9224480056518695641235),(1257,67623992074260),(1258,936835043887792261),(1259,35737819324454),(1260,42540468498610616544782824195403022480),(1261,9371918854934827614224),(1262,62128917299292),(1263,53332622934045),(1264,67077793423452),(1265,14899929271),(1266,67077793030189),(1267,123709890871464),(1268,6715263423303387627569),(1269,486444289657151541),(1270,67626274054214),(1271,53332622934081),(1272,73751559406503730701631636),(1273,69825498677280),(1274,6510329885),(1275,860288146155643045),(1276,32040223861371028388487172),(1277,35737685065760),(1278,1098997070764212372),(1279,495452590638030895),(1280,69827176357953),(1281,633902377437149884405962490016),(1282,9445818464106941358256),(1283,810733699196182557),(1284,633898145016045481903590367394),(1285,60480052420678),(1286,495452589698629654),(1287,572024230469492830),(1288,139650863194285),(1289,66497856833787026402869393),(1290,30830043577577798159613956),(1291,2150163226158125240095146634608672),(1292,9445881489758954471581),(1293,972865490509766791),(1294,972895730301067411),(1295,68010194790013415992754316),(1296,869298643609600157),(1297,51682885427219),(1298,1107994922022486151),(1299,628947897750361596845895303334),(1300,1144037465621504206),(1301,56630419439654),(1302,9408663734191759048854),(1303,118758464290951),(1304,9002983985007522218117),(1305,8523538487),(1306,9408924951217222000800),(1307,77378373722804218773110941),(1308,67627347927110),(1309,9445746394416664543327),(1310,77380144799411771631329440),(1311,77380144799408473029337248),(1312,77379554476576516559077533),(1313,74357424264358147099336872),(1314,67077793423420),(1315,423386197420032007),(1316,69822476669742844266422359),(1317,12818833502),(1318,118757994446981),(1319,72846082535909922618753184),(1320,77380513828852892863684768),(1321,77380144655277889642840224),(1322,463918595072901142),(1323,56631157776406),(1325,1148524020133937318),(1327,9003001981258921828388),(1328,8523538494),(1329,1080981565830127687),(1330,9076843046387410083975),(1331,118761350267061),(1332,9408852910118408716340),(1333,58337607564899076342030423),(1334,62126970511368),(1335,124806717800596),(1337,1098997070428274757),(1339,1085495069048594558),(1340,8892371100950437871782),(1341,1153027618216861757),(1342,9408663735841026490518),(1343,1040432131183132807),(1344,17614360195764928077432756408097587204),(1345,1080963973643952151),(1346,60480052453414),(1348,1107986125795221654),(1349,118210252169382),(1350,60480052568102),(1351,9408852906269715611798),(1352,117659959222405),(1353,9408924972107942928520),(1354,7748474768760792842387),(1355,9408965512753543889007),(1356,62129655119889),(1357,73752887693693471329730708),(1358,56631627399206),(1359,56631627538470),(1360,633902378211985178799935684770),(1361,103915929854108),(1362,9445881518900173586611),(1363,567044548113810797914299465780),(1365,135804182855813),(1366,8523538497),(1367,819740898450972726),(1368,127008492937414),(1369,8523726903),(1370,9261364533069014925476),(1371,69823350931488),(1372,292763116058705949),(1373,11275509894),(1374,62129185357841),(1375,62129185497105),(1376,1031424932129874068),(1377,1035926876180766772),(1378,77380661380311127124476073),(1379,1747451633954234372),(1380,8855473082259450224692),(1381,139650191073343),(1382,47833118335029),(1383,508942496181780497),(1384,100617462030469),(1385,9002835366219214913669),(1386,98966516015165),(1387,63777589254200074196631684),(1388,1144032512986611838),(1389,9408965510005369061569),(1390,56630687973398),(1391,77078097884006443927306402),(1392,9408924972107674493094),(1393,100616589467780),(1394,4362526749),(1395,824257697989820468),(1396,35737819324445),(1397,60480052453398),(1398,47832447107091),(1399,9408924951216752181405),(1400,123705796755592),(1401,1098981675319574661),(1402,59380406648868),(1403,62128917086216),(1404,7121280977100065587333),(1405,869291495843684413),(1406,53332488708128),(1407,633902378359595112352035946518),(1408,1108009218291196102),(1409,1085473625552068770),(1410,463918594536169494),(1413,9408915964910768808070),(1414,269902968640626434001976442908),(1417,508960090381459488),(1418,4949465081598428824118705165451415),(1419,1031430430090764457),(1421,55531914371117),(1422,876604),(1423,69826572492860),(1424,9408924972108614082722),(1425,15302434957),(1426,876636),(1427,106113677393948),(1428,6174507067),(1429,6174498845),(1430,9408965508355497582782),(1431,69827176046639),(1432,69825296998447),(1433,30239858483222),(1434,6174416941),(1435,6174548027),(1436,56631627227183),(1438,56631426277455),(1439,77380661380308928101482672),(1440,59380540940356),(1441,609136020754362200886062203079),(1442,69825297129531),(1444,1026920232789540996),(1445,69823350923296),(1446,4021845122763840700453),(1447,59380406452284),(1448,53331616120840),(1449,108312969494662),(1450,4362559520),(1453,123708011348104),(1454,8523620414),(1455,14966317118),(1458,35738289020960),(1459,9003074083391570214949),(1460,73752740119740881652908180),(1461,277332120402588641210264829996),(1462,77078097884011944036024486),(1463,1103503968993730758),(1464,981902380337037398),(1465,9408947493957323702462),(1466,8781695141205171814550),(1467,77078245444448234050519202),(1468,9408852910117267865652),(1469,106115154485405),(1470,67103352950408152362049574),(1471,9003038047446651535492),(1472,56630687957060),(1473,9194487876),(1474,14905446628856175190060),(1476,62129185620016),(1479,53332622442525),(1480,9408924972660920434886),(1484,1130537659036631188),(1485,792726454156722215),(1486,9445881518900173586555),(1487,99515802632220),(1488,53332488224785),(1492,69823657410009289765077124),(1494,62129789739056),(1496,463926291318824992),(1497,6778798157),(1498,35737819299862),(1500,130307430326404),(1501,463924644199129120),(1502,463906499438460975),(1505,118757994422408),(1506,14462814868921438027822),(1507,423386197419933718),(1508,2150158270771006118244576951386156),(1510,74356059200793093166407842),(1511,69825498357789),(1512,6174695484),(1513,67077457584181),(1514,131407076188294),(1516,1157565304919687264),(1517,391858251249393671),(1518,28412966742125985145077764),(1519,824228557710172247),(1520,572013783833829438),(1522,122607224676495),(1523,6752314567681180246148),(1525,1008926177124515936),(1526,62129185521724),(1527,972895729294246036),(1530,508962287794004021),(1532,8523620381),(1533,62128917299232),(1534,62128917241888),(1535,59380137951261),(1538,74357424381469331744276614),(1539,756685011478978694),(1540,62129319985231),(1541,262470492037476332790507159556),(1542,972895727750545543),(1543,118757994430599),(1544,702640713217318928),(1548,56631157776422),(1549,77077913407542564389929117),(1550,9003096605238333579428),(1551,720662262109577349),(1552,1108004270018969750),(1553,99517077823622),(1554,1080995317645303982),(1555,633902378211985180450276958374),(1556,53332622712861),(1557,74357424264358147099312296),(1558,62129320009796),(1561,50581897322528),(1562,999917878961954963),(1563,981897982156111924),(1564,9445746397715736690881),(1565,571992890495352854),(1566,1098999269854691461),(1567,77380661164111952570761376),(1568,9002898420463094104198),(1569,9445746396616157954241),(1570,35737819283488),(1571,53332488675357),(1572,123709823795381),(1574,62127104729095),(1575,1040435979809603750),(1576,571992890495377430),(1577,1031427680908943508),(1578,121502545084448),(1580,9445881521099398504670),(1581,1130525566757953671),(1584,71939646596776409689276550),(1585,118211661512887),(1586,29140413816852),(1587,119859586490514),(1588,9076770979996205965462),(1590,43985162919943),(1591,1098997070428741780),(1592,35738289143825),(1593,9408879927867479834831),(1594,9408924972660920205478),(1595,35738289086496),(1598,9076798002144061571207),(1599,572024229798355023),(1600,53330676473904),(1601,69825901322327),(1603,572010484829003831),(1604,69826572509278),(1605,8449581671034653155378),(1607,119860593524904),(1608,292763116192899092),(1610,69826572509246),(1612,1098999269854183571),(1613,572024230469533775),(1614,131957301805245),(1615,9076798003793396162695),(1617,292766964349378577),(1619,10847149439983603335191),(1621,35737685082148),(1622,83017289097266),(1623,571992890830938160),(1624,103908211408928),(1625,436884902144081949),(1626,67077793226822),(1627,423386197889835030),(1628,35738288914461),(1629,792726454291046533),(1630,67076383744045),(1631,6510329873),(1632,1013431976379072662),(1633,1013431976379072695),(1635,50581092057133),(1636,391858251249369095),(1638,62128917282903),(1639,14462751817976295047214),(1640,1153027620231053457),(1641,972895731106496695),(1642,454899300049502253),(1643,4362584093),(1644,1153027620096835729),(1648,824250001341276247),(1650,633902378359595160180791853078),(1651,12282405028),(1652,83020040822866),(1653,7969961814378463543431),(1654,1098994319703179412),(1659,121502545199184),(1661,633902376145341804362129260566),(1662,1153045212618539184),(1663,69826371133527),(1666,74054823991669353497206932),(1667,66498890018103733714657428),(1668,59379802447925),(1670,69823350833181),(1671,67623992074276),(1672,1071983720276615337),(1673,2028404388097684947838993942331398),(1674,92369446248509),(1675,117661570228361),(1676,50581561843748),(1678,277331515939669825596911108140),(1679,118759873749152),(1680,9076870068535266394247),(1681,134152566628500),(1682,1108003718115508390),(1684,118757994332293),(1685,56631627382820),(1686,74357719601440902302277839),(1687,35738289135648),(1688,123708011249797),(1689,14429610120),(1690,56631157776439),(1691,62129185521700),(1692,123705863176220),(1693,972895729294246024),(1695,9445746397715199426717),(1696,7248535643),(1697,7248240693),(1698,35738289086512),(1700,1103486374592790678),(1701,2150158270771006118243477641109550),(1702,508942496182009901),(1704,77380661420849020725223623),(1706,32040297616812779986280454),(1707,98412129689655),(1708,134702926586022),(1709,423388948615282714),(1710,67077793497165),(1711,6375989316),(1712,14905541226988472623148),(1713,127005875314835),(1714,508942495712141344),(1715,35737819324436),(1717,1040435979809603753),(1718,609133602681357510002217107588),(1719,490925348289396781),(1721,10884056434532395089986),(1723,508960085616164869),(1725,76775866442592144233513108),(1727,74357830281905344559308966),(1729,572024780225306694),(1730,7121298999746992775313),(1733,1010191112391524742975302721602),(1734,1013431426018943123),(1735,572024227046481959),(1736,77379554359464781218594973),(1737,53332488675393),(1738,74356280534697629862477956),(1739,91812912341014),(1740,21103786620225480697436294949256937516),(1742,9445602257236074447005),(1743,1085495066498506915),(1744,837766848812695697),(1745,53331011706888),(1747,6752080350259691896919),(1748,864770299802665024),(1749,2576128490155799620174094575067180),(1751,707147614802550920),(1752,15089945617330784911409),(1754,91815059922999),(1755,124807321936022),(1757,135252212474006),(1758,8117414157133615865989),(1759,62127776047141),(1762,125358352932996),(1763,32989308690452),(1764,69822218338743175975985174),(1767,125908712800453),(1768,51683154124822),(1769,69825095983126),(1770,1747412049991974916),(1771,508963389520404559),(1772,2213857015963588902918),(1773,123155302629472),(1774,8523265057398753345686),(1775,262474118261451783627883208710),(1776,51682885550135),(1777,139650796011693),(1779,56631157776435),(1780,77380661420846272550281435),(1781,56631157809239),(1782,9408852908468805959873),(1784,1153045214430617793),(1785,65894242622850078675615876),(1786,122106193731488467680346156),(1787,1144000075715584033),(1788,572019281996005463),(1791,17046528094),(1792,55528894210053),(1793,66498889896492249319014532),(1794,97311141625888),(1795,963870386218524806),(1796,8855446067256540790816),(1797,83019436843090),(1799,2150187977402165231818591191613446),(1801,1459221260218761286),(1802,2150183035314890539879303909785666),(1805,34156250045216231772266512),(1806,122602459422742),(1807,1182079706313987707294388824990926874981056516),(1808,4058747614811174461495),(1809,122602459422802),(1811,126113435359428612),(1813,77379554359468629844836509),(1814,17614340000019892293845105676510470190),(1816,77380144848943670346965168),(1818,69822679785494),(1819,9408884439714182652111),(1821,14610298738520363483168),(1823,118761014583444),(1826,304567405914248757810381144108),(1832,140202833797303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2719865 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133c2278c6d0e29 0x134c25184a51236 0x190c3c388fd09b2 0x133e3a387490e8a) (w 0x190e462826311f9 0x1e2a36fca770f15 0x44436848f59b3e 0x247e355891e8da3)) (q (w 0x2be2222c1af0889 0x67c3a8497d843e 0x252636389488ea3 0xd0a0dac4a90369) (w 0x13e40ba43438ad2 0x2646358899082eb 0x25fa212c0f30849 0x434675497f8f66))) (q (q (w 0x29762fc8b6a94b3 0x201a498cd231261 0xefc07e4807877e 0x9a66dd826881fb) (w 0x6b223ac6b508e9 0x31a410541ad8a72 0x29c65928e3a8417 0x285a1dfc3bf0c15)) (q (w 0x9ac052460b964a 0x57a135c0bb0166 0x1b1c6f4415f919e 0x2ab440948cf8dfe) (w 0x5440068936942f 0x265c13385dc94eb 0x1b2a133c6ad0d32 0x8e44bc4a77802a)))) (q (q (q (w 0x1e4a543c33d055a 0x2aa61e383c919a6 0x2be635f84fd0db1 0x2972583c2310b55) (w 0x1ff41318655089e 0x2c2646288fd0aee 0x2c3e085810f0f8d 0x2c46357856318f9)) (q (w 0x112070c0e11931 0x53c477404588a2 0x113447e414d829a 0xccc638414f889e) (w 0x96c13185cc889f 0x100c102840088a3 0xbdc53d82d6840b 0x2d0c5b74a7b856a))) (q (q (w 0x6d61ed81b49633 0x387a52fc51914bd 0x29441574b3b977a 0xedc1d9823f13b2) (w 0x1a8c51842af8702 0xcec48849d98fce 0x1c0459f433b92f2 0x12ac2948c489463)) (q (w 0x1f9c01c8cec94a3 0x1d1259fc6ab01de 0x1a245cc4807900e 0x2d1e3468cec9687) (w 0x254a5abc48711a5 0x12c45474953857e 0x136a258c4f70216 0x2c6c15644db8bb2))))) (q (q (q (q (w 0x5242c645d98c2a 0x146c361857911de 0x150c32141498a86 0x2a3e0c1857e8b1b) (w 0x148c4864b59891a 0x20a25b0c57710da 0x18d45f082f317be 0x121c23e87630f1a)) (q (w 0x202c12f8b610e56 0x136460c867f0946 0xf9c41688391186 0x41433b88288f1b) (w 0x1ba233bc0f91056 0x2d8637f82d916f2 0x19b42f8829f0069 0x171c30386230ce6))) (q (q (w 0x128433f86d7154e 0x295c46180f90cf6 0x1bfc3ef85bf07ce 0x19b670286728be3) (w 0x187436b89371739 0x20dc31c866d0c0e 0x5ec37f87df0be2 0x30dc2c185870a72)) (q (w 0x2b5441885650abe 0x1efc50388290d62 0x24ec41985630326 0x183c101880a8b07) (w 0x1b6436d86790d7e 0x20ac49d82748407 0x144437e42759066 0x20dc14086ad0c8a)))) (q (q (q (w 0x1b6c10186bb0fb2 0x20b44d98b2b0db2 0x20c428c81790892 0x1ba437f883d0132) (w 0x822101c83309f2 0xf845a845118516 0x17c64e082f68b0f 0x25ba336c3d90981)) (q (w 0x238c0af821f0496 0x1a3458c415f8982 0x25be0c289f28497 0x307247dc33911f5) (w 0x26441849c18d4e 0x150c5258a4893e7 0x20fc40781ed13e6 0x1f465d812c9633))) (q (q (w 0x167413483f50fc6 0x7b46b186b50222 0x2c6441984f9101e 0x203c0f68ce084d3) (w 0x2d4641f82691062 0x3b45ad8aad1055 0x20c45a88ae700fa 0x20fc58c883304d2)) (q (w 0x71c43f4269901e 0xce4486487f8bd2 0x19e41e68a45098e 0x2bd428c85ab1a6e) (w 0x21cc41581b70c12 0x20d441e826903da 0x83258cc7df10fe 0x2afc3cf807f1b42)))))) (q (q (q (q (q (w 0xd443f88351632 0x21cc41589470fbe 0x2b8441e82c50d1e 0x9a42df86dd083e) (w 0x21fc4d3441f83da 0x2af43cf487f8bd2 0x83441e827d053a 0x21fc41a81ed1526)) (q (w 0x2b9a43fc7df04d2 0x21fe20f887f00fa 0x107c43f81c515cd 0x191c27286fc90ff) (w 0x1a84162822d04c2 0x21fc49b8d6b0d3a 0x7b413486b50fbe 0x1a4437e4269883e))) (q (q (w 0x8b44cb8984883f 0x9a6134880e89cb 0x1b52348c4730af9 0x185c12982590886) (w 0x246c1b38bb1072e 0x1d8c3c28b551866 0x26455688308887 0x21fe27c88f88f0b)) (q (w 0x1e3447cc6a71069 0x20b42398571101a 0x146c28f85191062 0x2fec6c989c50132) (w 0x61404c88310a8a 0x1e363c28269106e 0x15fa395c72b0819 0x182e29183390c16)))) (q (q (q (w 0x215a3c6c78d1065 0x32e441a8359152e 0x12fc3df86890d4e 0x26441885190452) (w 0x2b43cf498589f2 0x164419c819d0732 0x357c20084710eea 0x13e44c283cd07fe)) (q (w 0x20fc358882d1072 0x14e43c6856f0f0a 0xf9c21384fd0a32 0x9a441b80991062) (w 0x20d41e680c4815b 0x20f423881bf07fe 0x20b441c8b610b22 0x2b40bd84f9018b))) (q (q (w 0x26427e883107ce 0x1e343c2883f0a32 0x2b613488370a72 0x3141ff84af15f1) (w 0x20c42c883e708e2 0x1e1441f809909f2 0x9a441b85390f1a 0x2b5410140c582f6)) (q (w 0x20fc06285310f7e 0x14e43c6856f0f0a 0x30243ec40c582f6 0x1b6436d82810cf2) (w 0x2c0441841bf8732 0x21fa101c3df1586 0x31441681bf0672 0x9a43c680ad106e))))) (q (q (q (q (w 0x94c12c85cc837f 0x166c59e84e8895f 0x3504226844289d3 0x13a43c386171c26) (w 0x2cdc61987490f1e 0x21fa221ca710eb2 0x156c50681731972 0x110c20384090c6a)) (q (w 0x20e43a4877d0f1e 0x30cc59b856f105a 0x11442578396880f 0x101c27488f88813) (w 0x20e420487490f1e 0x3912203cb371866 0x166c27789e11766 0x101c0df86a7106a))) (q (q (w 0x3146198b37105a 0x14e410180ad106e 0x1e1441f86b10f1a 0xd6440441bf84d2) (w 0x1efc56a8cb90db2 0x31410181bf0a62 0x14e41348837015a 0x1e1441f86b10f1a)) (q (w 0x188c0ed841e815b 0x31635885c70b96 0x26441882691585 0x15bc2c18b60837f) (w 0x18242c5420389f2 0x128c0538203107a 0x6fc26984ef0cf6 0x30dc5538423106a)))) (q (q (q (w 0x20dc416855f0aca 0x2b43c2883f04d2 0x264418878d09f2 0xc9c4498b54814f) (w 0x202c2e5862903c2 0x19ec33f80531332 0xf9c4618a570d06 0x2b41778839107a)) (q (w 0x26413488371062 0x32e41ac80c480a7 0x295c3df867f01f2 0x5ec0c983e71186) (w 0x20dc053805316c2 0x2b43c2883f04d2 0x264418878d09f2 0x3b403e812c80a7))) (q (q (w 0x12b43ef880f15ae 0x20dc67484f900a6 0x12a441884a104d2 0x1b52029c78d00a6) (w 0x29e28f85770852 0x3e40ed8873107d 0x20dc52b8c1917be 0x1514029882b04d2)) (q (w 0x1a9434e84da815b 0x318c492887309e2 0x3161c086b70222 0x19da056c0ad13e5) (w 0x230c52b867f1086 0x2b0c358883f0aae 0x1adc4188269106e 0x133c3f841bf80a6))))))) (q (q (q (q (q (q (w 0x29842ec862f06e2 0x166c405825f1766 0xe046134203953e 0x76c101883f080f) (w 0x166c4058a9f0c46 0x20e42f68ac3106a 0x1c141348837105a 0x20ac0568833037e)) (q (w 0x67c51a41bf80a6 0x9a40df83b5107e 0x2b441980531056 0x2a820dfc9f3101e) (w 0x1594551823f0c9a 0x1f7413a83b3076e 0x1f7c35883810e06 0x20ac0df883304d2))) (q (q (w 0x14e05680531276 0x14c41f8ac90b59 0x13e404c88311586 0x20f40568833106e) (w 0x1c62029c269037e 0x236441440ad86c2 0x25420dfc83300a6 0x112c2bb42038e02)) (q (w 0x4143df84d90a46 0x1f7c15387011432 0x6fc41f80531052 0x9a640788330a82) (w 0x20f423c85410aed 0x1ac2c343b59066 0xf8426c80f9024e 0x1efc4868191083f)))) (q (q (q (w 0x150413483b50a46 0x1c4441542699066 0x14c4148269076b 0x1c041a342699066) (w 0x20a43ef83b5068f 0x6fc41f880f00a6 0x10a641985230f7e 0x20cc2148bfd1079)) (q (w 0x1cf447387fe8853 0x15cc02988290ec6 0x20cc28d851f0852 0x110e41682691072) (w 0xf9c221805306fd 0xa401e437f87d2 0xdfc26c83ff0806 0x147c20680531052))) (q (q (w 0x9a441688390a36 0x20cc21485750ae6 0xd1c62387be807b 0x6fc41f880f0fbe) (w 0x20a41da803d1066 0x182a0dfc83300a6 0x333441942698316 0xf60df883d007a)) (q (w 0x6fe15385eb1461 0x2d8201ec03d13e5 0x1ee21bfc03d09f2 0x14c414837f0326) (w 0x26427143b5807a 0xed441f80531052 0x13e401e43b59056 0x14c46388288853))))) (q (q (q (q (w 0x1c1421486e90a72 0xe3c49d837f107e 0xdfe01e856f076a 0x1c0c1398df10c6d) (w 0x2de401e43b5807a 0xdfc00b883c8853 0x89c26084330852 0x3840c9815e802f)) (q (w 0x20d428886a70f7e 0x1e7c1458a990c12 0xed4415801712ae 0x20f401e84c10866) (w 0x20a200bc22706fe 0xed441580530f72 0x57e00b80e9044e 0x12543cf851100bd))) (q (q (w 0x3b448687e302be 0x20f401e801701ba 0x14c40cb401786fe 0x14c41487b900bf) (w 0x17d20afc017007a 0x14c414815f0a72 0x29a4466415f9062 0xf438181a10dd2)) (q (w 0x65c0af882a832f 0x604567415f802e 0x14c414819786c6 0x57c3cf837f107a) (w 0x20ac00b8dec82bf 0x9d200bc03d02be 0x57c00b81790aca 0xf427c803d0ade)))) (q (q (q (w 0x106418d4017907e 0x5e04c8016807b 0x5c0298a331051 0x18200bc0991062) (w 0x27643a9405388d2 0x15f4119858880c3 0x2cc44a2880511b6 0x6141cb8ab7019a)) (q (w 0x159451e409986d6 0xedc3d38a42819b 0x5e62af827282bf 0x5a113c9ad002d) (w 0x10ac4d04275962e 0x157c2b28b708637 0x14a42478b7086ff 0xe5e16c85930b2e))) (q (q (w 0x1bda1dac4f30835 0xc4220dc6ad0d8e 0xdbe36282bb06de 0x10a634686951261) (w 0x283a221c6cd0d95 0x14bc33644af9b06 0x136e08786cc899f 0x2762271c975002d)) (q (w 0x13a63558121023a 0x18c40ee87f904c9 0x164a277c37504ba 0x1bf22adc1990a62) (w 0x96c540457591be 0x160e15a88e905f2 0x161e2778c7f1235 0x27635785670139)))))) (q (q (q (q (q (w 0x16263558c4113f9 0x1b2a2c5c5230fa9 0x1c5a2d6c1150226 0x110431045f59412) (w 0x18de19f82ac8883 0x364440c464d8f7a 0x16402b83008cef 0x2aac0ea82fc8d2b)) (q (w 0x18da0eac6870d26 0xc544c842fd8c0e 0x1b165bd8016862b 0xcf4156823905b9) (w 0x26240538b088d9b 0x23bc1a0832d0292 0x23ba0a4c5230d7a 0xec2196c8c515f6))) (q (q (w 0x12cc00f42998532 0x12ce230849a8683 0x106a374c67d17a5 0x10e425947178abe) (w 0x12ce19b87488873 0x110a39ec6e905ad 0x1e40d944438b5a 0x4ac0988c0f0212)) (q (w 0x5160a2815c8efb 0x1b4e31c86990da5 0xafc4988a7f173d 0x182e57c860a8f0b) (w 0x3742310c24d0c41 0x260454d47878a76 0x1e7e30489aa8f1b 0x19b600a89710cd9)))) (q (q (q (w 0x1e9e08383e909b1 0x1c6a3dcc2531c59 0x33545c28107005a 0xbe457682d505ae) (w 0xad417780051306 0x1c6e08786ca820f 0x16a2391c6450e45 0x1c6c5d445a99636)) (q (w 0x1efe4f385928e37 0x2ea22c4c589002d 0x277a38dc71b0216 0x4141df47dd8a96) (w 0x12ac1ea47df8a8a 0x2d3c18582e087ab 0xccc2a347e38c12 0x1ffe291870e8fe3))) (q (q (w 0x37ca407c69f16fd 0x34544094829802a 0x216c19c87c89057 0x2cc1208094905b) (w 0x6c53b40958172 0x14cc6c6852b0167 0x2ce00f80b28a57 0x20a207ac0f5002d)) (q (w 0xc8c6aa48298036 0xb2616483409063 0x2ca1a0c7410781 0x16642c984950abe) (w 0x35bc36b43c18342 0x35441254833867a 0x38241ac68916de 0xd6c05640e18a62))))) (q (q (q (q (w 0xd361a68016815b 0x279c1adcdcf097d 0x18243078e12906f 0x20f668f80169073) (w 0x20fe40e83cd1859 0x303c08587e70ee5 0x64407482ed0262 0x14e44ef487f8952)) (q (w 0x31bc28448938a46 0x2092284c6ab1846 0x1a9c62c881d1002 0x2aec4fe83fb0d12) (w 0x15bc2848017067e 0x139c63e8523028e 0x5a46fc6af0952 0x1aac37b88f98976))) (q (q (w 0xd64453490d8d12 0x2da4261850b0dee 0x51c2b7833f1576 0x13ac07c890d18fa) (w 0x229e29186af0952 0x1bdc464834b1881 0x308c5b484c30a16 0x237c48688a7002e)) (q (w 0x31f40a3856f0fb6 0x12a435784eb01f2 0x229e1cf8c408697 0x31044d6864707f5) (w 0x130c28588a70dfa 0x1f6c611850916d2 0x139c63e81470ade 0x14261a584a90d5e)))) (q (q (q (w 0x27f41ed88011039 0x193c40f8abb0e36 0x20542848017067e 0x12a463e85230fb6) (w 0xd2c38088250d5e 0x207419f88008a13 0x142435586a7002e 0x224c1a58701104a)) (q (w 0x1bf21a5c8270a46 0x142634486ab11f2 0x119c2848abb16d1 0x31a446a8c7d01f2) (w 0x12a41a584190ad2 0x209c0a3856f0d5e 0x16f430987648697 0x34c06a8cc90e2a))) (q (q (w 0x268c36d867b0d7e 0xad419f8cc70db2 0x1b6422589ec8a13 0x2062285c33f0a12) (w 0xd2e1a5864f910e 0xd2e1a584f50c9d 0x2bba327c489151d 0x20943ed86510546)) (q (w 0xf345c148018f7a 0x3084260812907be 0x323c29a84f501d2 0x1bd2449c0f90322) (w 0x31bc3448d071836 0x14d427a84a901d2 0xd640c887010d5e 0x1e6400b889311d2)))))))) (q (q (q (q (q (q (q (w 0x323c35787db0322 0x209440085690ace 0x105400b47998f7a 0x5bc0b688e8882b) (w 0x5c24385770afe 0xf342608a670a32 0x143c1ef848707fe 0x1abc27a84a901d2)) (q (w 0xc843f1881c9003 0x14d46378d070d4e 0x323c27a84a901d2 0x64440085690ace) (w 0x209c1a587bd0f32 0x205469a81e28697 0x19ec1b980a71042 0x1e1c26c8bc705ee))) (q (q (w 0x4144738a4709aa 0x78e1a588190a8a 0x14e42a280c51031 0x2f9c093434b9022) (w 0x8c5718873124a 0x206420f876501fa 0x2094074877d09ea 0x200c380851b0a3e)) (q (w 0x20540bd817f0f7a 0xd2c3ed88111042 0x181c35d86d6883f 0x288432086730dea) (w 0x148c3de845f0642 0x11c415587010fb6 0x107c5fd857d104a 0xe043588cbf0f3a)))) (q (q (q (w 0x24921a5c8110696 0x2aec71f441f858e 0x13d44398925040e 0x117e25486b10222) (w 0x3142b38569191d 0x5a062c81108be 0xd2c623445f95e6 0x1d923bec0c51032)) (q (w 0x19ec22580a701fa 0x15142bb84d509b2 0x3e457187870046 0x1bf2225c821102a) (w 0x100c29c83e70a42 0x131c24489710aee 0x1dcc60f803b0f3a 0x1a8c163806b00b2))) (q (q (w 0x21cc093869d0d1e 0x644074844b124a 0xd2c40883810d62 0x3143be87bd1032) (w 0x1a2434d84c4818b 0x209c0f180c48697 0x209c3818d3e818b 0x78e062881b0332)) (q (w 0x159429588f71199 0x664329882703c6 0x8a20f1c0c51036 0x157c2b28c8f0866) (w 0x112e062881b104e 0x14861f483a91aa9 0x209c38188f70ab5 0x78c22580c51036))))) (q (q (q (q (w 0x16642b289e683c7 0x1c0c27c844b8b2e 0x14ae41380c51036 0x1efa2adc0c511ed) (w 0xaba2cbc5630686 0x245428a88110d62 0x127c21984c101a2 0x78c3de89e70782)) (q (w 0x206c32988270e06 0x1df6295855b018a 0x17c4582852105f5 0x2cac4d98811020a) (w 0x25c28c83590702 0x165c40c877d1be2 0x208429584710ab6 0x209c062881b0e06))) (q (q (w 0x206c0cf81e30f7a 0x157c2c941e3818a 0x112c24789e7191e 0x156c0cf82fb85b2) (w 0x209c062881b0e06 0x207a062c1e3104a 0x78e41280c5192a 0x22da04cc54b0131)) (q (w 0x2d7c275444b87ce 0x148615a82f701f2 0x279c4798377002e 0x13d425486b31302) (w 0x204c50387bc8a57 0x2dbc05a819f0326 0x13d425488f30986 0x20ac46040b58ac2)))) (q (q (q (w 0x28fa2adc7bd1026 0x67c1bb81e30e0a 0x2d4298855b018a 0x231c41340b589ea) (w 0x130c5b785390ac6 0x2aec05a83fb13ce 0x92a0f1c4f50952 0x130c1bb868716be)) (q (w 0x2d458889e7104e 0x2d625484f703c6 0x3a415a8c650f79 0x2d4068824b922a) (w 0x164e2e88016816b 0x204c415833301e9 0x303c0858c068b2f 0x17460cd812b0262))) (q (q (w 0x1a423bec615160d 0x159c16546918a82 0xb0c00b42cb8832 0x1e1e28d85788587) (w 0x286a3ccc6891569 0x204455d84f9021a 0x13e407684ce8f7f 0x2f4c1188d0e899f)) (q (w 0x200619783250732 0x11fe18d847f0809 0xd0a449c33f1079 0x5a453c7510e06) (w 0xb9400b41c38386 0xba6174801685cb 0x5a173c2e7002d 0x3bc00b4345868a)))))) (q (q (q (q (q (w 0xbae175801681df 0x5a171c2e3002d 0x3ac00b40db81b6 0x1aae355801681d7) (w 0x5a354c6a9002d 0xafc00b41c98392 0xd5e1668356857f 0x5a160c2c1002d)) (q (w 0x72c00b43498692 0x76616681d88397 0x5a466c8f3002d 0xd4400b48df934a) (w 0x23ce533801686a3 0x5a18ec31d002d 0x27c400b48f99362 0x245653e8016921b))) (q (q (w 0x5a49dca89002d 0xb34551494594de 0x1d4e3a9801692af 0x5a37dc6fb002d) (w 0x1db400b44df89be 0x25c662980168edb 0x5a4bacc41002d 0x21ec00b417782ee)) (q (w 0x1c7e38f801690f7 0x5a4c2cac1002d 0x2c00b440b8816 0x178e2f180168017) (w 0x5a02ec05d002d 0x2d2400b40a38146 0x3de07b80169343 0x5a4d2cad1002d)))) (q (q (q (w 0x1d5400b41d383a6 0x269e6bd80168eab 0x5a4d5cbcd002d 0x39c00b49ad949e) (w 0x1d363a6801681cf 0x5a111c223002d 0x12f400b47578eae 0x247e48f8016897b)) (q (w 0x5a498c931002d 0xb3422341cf839e 0x26c65288016888f 0x5a4a9c953002d) (w 0x2d1c00b49b39686 0x277e569801693b3 0x5a4f6cb3f002d 0x1e1400b49f199ce))) (q (q (w 0x10a621480168f0b 0x5a274c4e9002d 0xb340ea401780c2 0x129c0608dd480c3) (w 0xb3627b82ca83ab 0x19da253c7630e69 0x19de44a87050fe6 0x23141ac89511031)) (q (w 0x67c27c83970a72 0x123c5b88949112e 0x23bc44b47358e0a 0xe5c2cc837f0a32) (w 0x1cd4382819f09f2 0x8821cbc7c9067e 0x19dc1cb819f09f2 0x67c4d64397912a))))) (q (q (q (q (w 0xe5e44a87f3072e 0x19de29685350165 0x15941c087031405 0xc0451786e48e6b) (w 0x3a43e449518256 0x22343b5842116b6 0x21ac4488d111ac6 0xe5c312888f0c46)) (q (w 0x352a4f9c88b1032 0x197c6a0830f165e 0x23f448182ad1936 0x1b3a187c6bd1aba) (w 0x23f46ae85510ab2 0x224435e89f31206 0x1b3e445839710d6 0xf043688035055d))) (q (q (w 0x8fc059852f099e 0x1cd41d983b71292 0x13e435883810e06 0xd43678896806b) (w 0xe3c49e83970ca6 0x130a01ac7f31116 0x13e425589b1133a 0x12b46078790855f)) (q (w 0x24f426084c307b6 0x1a9c27c856f071e 0x1afc30784a6872f 0x146466386d90db6) (w 0x24ac0598449072e 0x13e443588910b46 0xb5401680d10ca6 0xd442389a3056a)))) (q (q (q (w 0x1f8c44643978ade 0x211c4d180d109f2 0xe5c1e0c56f006a 0x28414b80b6872f) (w 0x14bc0408dcf0922 0x5c26f85e3097a 0x303c3dd84e90f22 0x20f41138b5b0256)) (q (w 0x1fcc1cb86ab01de 0x13e42b7838f127a 0xabc35383c0802f 0x211c00b85291362) (w 0x142200bc56f006a 0x142c2bb40818a46 0x1b642fe80810a82 0xcfc17780050a46))) (q (q (w 0xb041a482ea8103 0x2de28681428143 0x13cc25486a706b5 0xabe27c87ba852f) (w 0xe82175c3270965 0x20cc52e43278d7a 0x136447388ff008a 0xe9437e40458d7a)) (q (w 0x159c37943498de6 0xba21adc6af0d8e 0x1fba1cbc6870d2e 0x25943a943a1857e) (w 0x190c6cc43a581de 0xf062ab88fd100a 0x87c1a7814502c5 0x5940b382f6828b))))))) (q (q (q (q (q (q (w 0x1d4421a827282cb 0x11c17141678ac6 0x3d4254831d16fe 0x10bc30b44358d56) (w 0x129e19986d917a6 0x178c02e876b16b5 0x1c0414c44b381de 0x12ce25988188533)) (q (w 0x64449e81890f91 0x12cc42d44bd90b6 0x15fc24487a88967 0x2b1a284c17b0336) (w 0x126c135450b815a 0x22447184190826 0x63c008800f01ca 0xb8c0e188188023))) (q (q (w 0xcfc68c426b82a2 0x35dc387449b8a46 0x24444c188e900a2 0x2f4485812700d6) (w 0x225424d87c9028a 0xee438187011116 0xd640db8933048e 0x516135837d02a2)) (q (w 0x83403f8b590f51 0xd1c44a898303b6 0xd643f988190536 0x1b04188434782a2) (w 0x1d8c1d487470656 0x22445fd89830a92 0x225424682b510d6 0x1ea41dc81830e02)))) (q (q (q (w 0x58404682410266 0x146428d851f02c6 0x5441178359068e 0xbb2099c14504d6) (w 0x1fac27c81610192 0x3260a887030a62 0x32606481331115 0x222a099c17f0b89)) (q (w 0x1c0444a81330e06 0x3243e48819187e 0x14543e440c98fe6 0x32406880ef01d2) (w 0x1ea40c4888a8193 0x834095807f09f2 0x260c47481db01f2 0x9143e48819133a))) (q (q (w 0xc84113834f0736 0xd640a883830192 0x4cc44540c98fe6 0xc8451087c9002e) (w 0x98c4c141338fe6 0xe9c2e0414584be 0x114c3b180690fb2 0x20e430887470c1e)) (q (w 0xad40a287470eba 0x1844446866104ea 0x21ac4488a990c12 0x222c3d4848d061a) (w 0x1c0c13e82a5121e 0x225409983b3075e 0x225c3f980c90406 0x1b0430480e28267))))) (q (q (q (q (w 0x89e36c8cc70db6 0x2fc3b58b9b1371 0x29140e04241817a 0x384a135c7190d82) (w 0x1d6c1f2826b0376 0x1c9439387410e66 0x147c1208dd901ae 0x6dc01682270a36)) (q (w 0xd5c4d182d5028e 0xc844358891056a 0x1c0c02e888b090e 0x94414883b7075e) (w 0x2254099821b044a 0x206444b80c90406 0x13e4004888a8193 0xc843b583630262))) (q (q (w 0x26144b885e3108e 0x4ce40c84b301de 0x25c44238321117d 0x5ec25980ef130a) (w 0xb9a099c8190266 0x64425b42038586 0x140c18a853902f6 0xe0401a87010fe6)) (q (w 0x66c25e87a8844f 0x11642fa424190b6 0x90451a815e84d7 0x1fcc1c086b1044e) (w 0x57e44a885b0e02 0x89e42386dd0191 0x89a13ac32112f1 0x57e42d815f0482)))) (q (q (q (w 0x7442dd824f0091 0x15e42a0860a83a3 0x206440d882b0f7a 0x90619f87c0844f) (w 0x93e19f8523138d 0xc5625684ab1051 0xad45438d430b0d 0x147c35e82ef000a)) (q (w 0x2dca1a3c9890a36 0x24dc37a437d8d26 0x1b6432a8a388737 0x282c26943a78db6) (w 0xf962a0862707da 0xae0aa802b05b9 0x1ef40c58815044d 0x51c291881b1026))) (q (q (w 0x16fc02241558ade 0x18438e8c2b01f2 0x37c42cc83150cd6 0x1b6416286070a32) (w 0x255c1518b03055a 0x26b452983b7067e 0x88451988051022 0x1f6c27c819f0e0a)) (q (w 0x1af432187bd0ca6 0x204c06288c506b2 0x206c5e78148808b 0x208440980c5008a) (w 0x2ba022c7bd102a 0x1012030c09b08ee 0x26e03783d10902 0x128c35f851d0a09)))))) (q (q (q (q (q (w 0x18404d891b026a 0x1d1407e806f010a 0x1e7412a828516aa 0x5ec0ce83990726) (w 0x2ab441386ff05f6 0xce4614881b11ee 0x1ef440a8821008a 0x28fc16c8c8e808b)) (q (w 0x156c408406189e6 0x209c06283cf0222 0x1c142ae8060810b 0x204440989e3033e) (w 0x18646288c706d6 0x1a94408852b0169 0x12a404280610a72 0x15442ac8774810b))) (q (q (w 0x208435e86d900c2 0x184c0a3856f102a 0x130c353881d169e 0x14c40c98d070642) (w 0x8a41e684a901d2 0xbea030c4f3010a 0x64c03088270dfe 0x3032030c4f3010a)) (q (w 0x21627981e30a02 0x260438d89e71209 0x13cc25487db010a 0x14ac496881e810b) (w 0x14e42b1882706ee 0x2160308825010a 0x207c3bb8abb0255 0x308441383df095e)))) (q (q (q (w 0x1adc08885390ac6 0x13cc042881113c6 0x209a042c061104a 0x65c68688111ca2) (w 0x1ef43ce88130516 0x2140c9819d033e 0x20fa030c061104a 0x21626184c10d4e)) (q (w 0x3b4039809f0129 0x1f6c372819d01d2 0x4c4039c491081e 0x3142ad409b833a) (w 0x27e57188111466 0x206404d80790256 0x1ce0ce807300c2 0xd644088ae312a1))) (q (q (w 0x209c4ea8a611466 0x1cc02f856508da 0x18440c87db033a 0x1bfc478405f8922) (w 0x149428e8daa80e7 0xd64039882711de 0x8241c98825050a 0x204c4158511030e)) (q (w 0x1ef422488151042 0x1c1451d804480e7 0x26e0308819091e 0xf02057c3211125) (w 0xab4292851d0c22 0x26c41280af11de 0x1ef403980c5033e 0x18440c88151042))))) (q (q (q (q (w 0x2d6a039c05f0f3a 0x8a41e68a6d00d6 0x1c14412809b81d2 0x17c3ce8199073a) (w 0x29b205ac0730a62 0x8a40c983cd12ba 0x209c0d5882501d2 0x1cc29880b5142e)) (q (w 0x18440c805f0f3a 0x1144c6881080bf 0x1f6c06285571466 0x204a039c0611032) (w 0x206435e80731402 0x200442c40b580c2 0x130411180d10b2e 0x10241e6802900da))) (q (q (w 0x207c1f383ff0806 0x323c18a879d119e 0x208423884930932 0x204c02f89e7102a) (w 0x1bfc17d817b00e6 0x18440c80b5104e 0x14e40c9804480db 0x18440c806d0b1e)) (q (w 0x1bfc17d805f13ce 0x302a022c0b5104e 0xffc20283e1004e 0x1a9c18a84bf079a) (w 0xae43ce881d092a 0x1444292851d0c12 0x271c39e82dd05ae 0x2aec07787bd0096)))) (q (q (q (w 0x2084068859701d2 0x204c23889e7102a 0x2fd4353881c8097 0x2cc18a89b10986) (w 0x12c26083cd0866 0x17c409882513ce 0x12e0308819008a 0x127c0d0824b0f7d)) (q (w 0x344025804500be 0x2074304864c80db 0x88c25f86a70136 0x114412805f13ce) (w 0x1e74219804b018a 0x2072039c06d092a 0x2bc21082dd16ce 0x67c04d80ef0f7a))) (q (q (w 0x11441288151042 0x10cc068804b018a 0x1b424a879d086e 0x1b6039869f0d1a) (w 0x1a2c35385f30439 0xf7c40f84c30d0e 0x10cc1ff8b81062a 0x1b7403684c1079a)) (q (w 0x279c238804b018a 0x18440c804500be 0x270c311830e8097 0x1a9c40e85f30c12) (w 0x130c40f86870d16 0x209440a8821010a 0xc8450f87bc80db 0x10fc40e87e30842))))))))) (q (q (q (q (q (q (q (q (w 0x1b425583151b9e 0x279c40a88210982 0x184022882500be 0x3a43de406d818a) (w 0x2054410842100e7 0x1b40228825018a 0x3bc17e8446810b 0x20dc34f80e90f7a)) (q (w 0x21440e86a707ae 0x12c02f89e70826 0xf02042c06d018a 0x3bc4f286370c1e) (w 0x1af441288151042 0x1b40308819018a 0x17c04280b309f6 0x1b60368073008a))) (q (q (w 0x58c039c3210fc5 0x2cc6e7843f103a 0x16642c887090abe 0x279c07482290326) (w 0x12c022882500be 0x5c4473408580da 0x380406a802b0b7a 0x1d1407e80030002)) (q (w 0xe641d28255050e 0x5f404f8b551972 0x14e42af80b3099e 0x6742cc85910e12) (w 0x279c40a87db1042 0x1e74415804b00be 0x204c04287bd0a22 0x2094030881900da)))) (q (q (q (w 0x209a001c4f9008a 0x20544108a2d0132 0x206c07786ab11f2 0x204415f87db0006) (w 0x27bc52f84d48057 0x2b8c0e9881d0a8a 0x1aac0db802b01f2 0x206c40889f101de)) (q (w 0x256c3de402b8006 0x204c06286c50d7a 0xafc3a683210056 0xae001881b1022) (w 0x206c40988d90189 0x21da022c02b0006 0x1c44022404b8912 0xae001881b0056))) (q (q (w 0x246c23d8479051d 0x2d5446882550e96 0x27ec1c988db0f0e 0xccc0c289c51002) (w 0x7c411d40458a8a 0x207c3838a490556 0xd643ce8bdf1006 0x23645308cbf1022)) (q (w 0x204c06281910dba 0x20843de8545008a 0xc40d88150fb6 0x2f3c06240458056) (w 0x132c015804502aa 0xa3a015c0031036 0x1824309857b04e2 0x1d2c4f181c10a72))))) (q (q (q (q (w 0x21f446888110e62 0x32cc1cc88c106ce 0xac40c88151042 0xc40d818b0a46) (w 0x93c68c8cc701aa 0xc40d85230666 0x2cac36c867d0d7e 0xc40d85231a12)) (q (w 0x11606288130666 0x1a9c40e87e10fd1 0x15a42b38c8f18de 0xd8c40886a50a72) (w 0x2d541cc839304aa 0x208427a80e9030a 0x12a4001881b102a 0x1143de802b1032))) (q (q (w 0x209c06288130666 0x1142a58804808b 0x2d3202fc0031036 0x18616a81bd03aa) (w 0xf34030868105a5 0x130c353881d0982 0x1ef407484a90a32 0x186015881909ea)) (q (w 0x1ff4131851712d9 0x1a9429c88fd118a 0x185403089a31022 0x205441082ad163e) (w 0x146c28f805f0d7a 0x1a9c40e84c1079a 0x3a425485190986 0x206c0228bcf0f7a)))) (q (q (q (w 0xac40c84f50006 0x204c0c88d0680bf 0x146402f83210666 0xac40c84f50952) (w 0x1145e787bd01d2 0x204202fc0031036 0x204c0c88bef11b2 0x3a402f86d90666)) (q (w 0x1af4015881909ea 0x206c0228bcf0f7a 0x4443c240458006 0x1aac25486b70742) (w 0x2364413405f89ea 0x32c421a40618d5e 0x1dcc1ed818506c6 0xc40d810f0216))) (q (q (w 0xac40c831d09ea 0x1b40308c6880db 0xf54647805f1022 0x31bc001881b028e) (w 0x206425480ef09ea 0x204c02286ab0056 0x204407c8bb480bf 0x19f441389e311da)) (q (w 0x2da436c88ef0a0e 0x2c409805f1056 0x1aac27a891901de 0x12a4001881b008a) (w 0x2e8202fc02b1032 0x21fc2e8879d0126 0x13d4077891900be 0x206425480031036)))))) (q (q (q (q (q (w 0xe02286ab0056 0x15fc134844d1851 0xae29186d90d7e 0x25e2022c9b51a25) (w 0x3446b3405f8462 0x15442ac840c80c3 0x260c02888e880db 0x26e33e8cc6810b)) (q (w 0xb8a04fc3651965 0xa4400140af8642 0x3162308d2c816b 0x355209ac1c905c5) (w 0x21450a4149810a 0x1c05f8e0e82ab 0x129456e4007856a 0xbbc0028b3b05e6))) (q (q (w 0x61c70d828e832f 0x26d43e9870f0e9e 0x65c2f883930722 0x2ef410083e710ae) (w 0x23aa0cbc2ef000a 0x363c4c141a186da 0x261400141d386ea 0x18bc2a9845483ab)) (q (w 0x71c00141e3829e 0xde01b89fc838f 0x167c353861b0005 0x8262f6800283e3) (w 0xaf210ec9bb0db1 0xa110c7e90bfe 0x134400141ed83da 0xd9437142238ac6)))) (q (q (q (w 0xdd45438df4844f 0x93e6a187468497 0x9a62ee8b0b0bc1 0xa138c6470711) (w 0x3444001407f80fe 0xa460c187a8850f 0x211a151c5eb0005 0x17400142ab8192)) (q (w 0x268215cc56f00bb 0x27b437d81170146 0x13e45ad812b181e 0x222c49e803501de) (w 0xae61c781330572 0xd341a280b702ed 0x1aac0a58975078a 0x2de077831d0016))) (q (q (w 0x67c28085070a6d 0x43c607812d05da 0xc7421d84f501de 0x2d6c02e42bd8016) (w 0x12a415e80b70fce 0xae435580ef09ea 0x7260e48002816f 0xa10bc2170005)) (q (w 0x106c01e4135826a 0xa01ec6af0ca2 0x1dc00141c38386 0x7be0f7800280ef) (w 0xb9a0e5c1cb0005 0x1f5a15cc68b0d42 0xba215ec7b70312 0x33da169c0db0586))))) (q (q (q (q (w 0x36c10142f38a72 0xbee088893a8407 0xa17ecbd50df9 0x7a4001430f841a) (w 0xd160cd8a1a83d3 0x231209ac0eb0269 0xafc3a6434d8a86 0xe7651988488713)) (q (w 0x45a1d0c2c10e99 0x4ac05b84cb0146 0x13e4001819f181e 0x155426a40a380ba) (w 0x154c0a7886c816f 0x53e4d58002822f 0x43436584e916b5 0x67c0a589ad0212))) (q (q (w 0x13e4095805d0146 0x238202ec05d033e 0x3bc02e40a3857e 0x2ec23180a480bb) (w 0x66c10d82a112fa 0x124c62140a580f2 0x8744d1414b8a66 0xa8607482ae843b)) (q (w 0x228a157c33f17fd 0xbb43eb87b70312 0x1e821d2c10f068a 0xf0642487c10312) (w 0x43c357820710e6 0xc021e8c53d1552 0xd1417683c11496 0x81c29c812f033e)))) (q (q (q (w 0xd141e883a518fa 0x43c097819f05da 0xf06699853d1552 0x21243d0854b197d) (w 0xf441d283c10d6e 0xbb40978345033e 0x34cc29e8aa9021e 0x1e4c4aa8aa8874b)) (q (w 0xf0426d83a48783 0x231c15e43a59a66 0xc153820c87a3 0x101665f8796841b) (w 0x10ce02e89a3067e 0xa21ac515164d 0x152c15e42138426 0x174068843507a2))) (q (q (w 0x4b41a282ed11da 0xf461d2810f025e 0xe9221accbf0f5d 0x3441a282ed0866) (w 0xf4429c810f025a 0x4b40688514868b 0x43c0978b2700ba 0x2b6a1a2c3a5068a)) (q (w 0xf462b48e370d32 0x6fc2f5843717d6 0xd6c3fb8b21158a 0x6fe00186390e02) (w 0x222c1ac88eb00b9 0x6fe1c08849037e 0x2814518809717d5 0x1bd436387f71642))))))) (q (q (q (q (q (q (w 0x1c0431c86ad037e 0x94c50a40978546 0x10ce3dc8982837f 0x10de37a89131409) (w 0x229a223c1111229 0xb4713444d89ee 0x1156474808508a7 0x8a222cc3db1089)) (q (w 0x424086802110e2 0x8403c879688c3 0x4c4084817d0302 0x3bc0bd812b181e) (w 0x13e4095407989f2 0x118e0bd807901ea 0x3423184e908c1 0x2bc403c8147071e))) (q (q (w 0x1e603c80f502f6 0x250a230c1850f8d 0x269440d4463830a 0x4340848461030a) (w 0xc64001446180f2 0x11b603f81268633 0x61423187cb01ea 0x5ec03c846102fa)) (q (w 0xc6615f831880f3 0xa230c9df0005 0x15a405941eb83d6 0x5e46f144778ace) (w 0x27020bcc52909f2 0x29e42ee894d0cca 0x13dc382819f0d66 0xf2c365800d0a7a)))) (q (q (q (w 0x8241e281b116a6 0x1c1462144798d96 0xf14006852f0d96 0x11e623c8dc507ba) (w 0x3429e85eb0479 0xf145a980030362 0x188c506423d8d96 0x11ee10486ca878b)) (q (w 0x14f400685eb11e9 0x158c1bf44818006 0x10a602e842886ff 0xb2a079c0f30cd9) (w 0x13dc0b342cb8d5e 0xa661c1829882cf 0xb32246c1951005 0x1e2c38d42cd8d5e))) (q (q (w 0x1a62fc80688923 0x34721cdc6b10735 0x3c05244958bee 0x126e31889fe814b) (w 0x1fea252c5f912d9 0x1a1c41a44ab8112 0x12ce199873c895f 0xf2134c6ad04d1)) (q (w 0x13ec25c403d9192 0x78e1f681e2896f 0xa1f6c60f0cb5 0xa74001429b8536) (w 0xa7e14f8002853b 0xa0e2c1c50005 0xa9c00142a5854a 0x12e62f48002854f))))) (q (q (q (q (w 0xa154c2a90005 0xa5400141fb83f6 0xa4e1498002852b 0xa03ec07d0005) (w 0x1d4001407b80f6 0x7960f2800280eb 0xa0f3c1e70005 0x7f400141cd839a)) (q (w 0x7fe0ff800283fb 0xa107c20f0005 0x146c57e4003842a 0x1aa40e585b8842b) (w 0x14644e78910897b 0x1abc1bf888289a3 0x2acc3c944d38996 0x176c3c081ed0c46))) (q (q (w 0x1e5441d86b30bc2 0x11ec1e386cb0796 0xddc108879289ab 0x330a26ac4d50b7e) (w 0x3e466044e9878e 0x14e4274879311d2 0x13545ae88c50f8e 0x8f423d84bd078e)) (q (w 0xa9c00144d58796 0x13ee1e3850e89d3 0x3e44dc81db0005 0xaa403f84f509da) (w 0x13ec29c8cbf0f36 0xf2c11e84bd0d5e 0x11ec2698beb0f26 0x104420b841d0792)))) (q (q (q (w 0x1b442b686cb078e 0xf241e384ed1ada 0x13d42658417083a 0xd1c3c944ed8ade) (w 0x1acc35b87810f2a 0x16cc30384ed0d5e 0xf2c11e84bd0ee2 0x1e021a3c6a708f6)) (q (w 0xf241e384d509a6 0x178223dc7c70822 0xd1c23d44d383da 0x1bbc3788d6c868f) (w 0x1884189866f071a 0x67c1db83b912ae 0x2ba43bf82a70e0a 0x8f418e82290042))) (q (q (w 0xbbc1a384110d96 0x2dba1c6c4f71552 0x3a454d84c105e6 0x2fac24481890042) (w 0xf241e3823d071a 0xd1c20b841d0822 0x18c40fb42f389ea 0xd1e358803e83ef)) (q (w 0xe3642081eb0efd 0x1304263811f1a91 0x32ac68c82b30a32 0xccc0bd839306b2) (w 0x2a7c104877a88f7 0x13d40928791042e 0x1afc6c544d58d96 0x1b6c54e86130e92)))))) (q (q (q (q (q (w 0x14643bd8b370db2 0x2aa426088450f22 0x95423d81b709aa 0x27ec1c9880104fa) (w 0x1dc40ed83bd02f6 0xccc11e81b10792 0x6c60f581ed0f2a 0x11ee10486a70b71)) (q (w 0x8ee0c8837b0475 0x6bc0ec82bf0ed9 0x6c40b144d583ca 0xccc0748d190a32) (w 0x135412281c3048e 0x1f1a0d8c793036e 0x148c06884c109f2 0x8468c82dd0a32))) (q (q (w 0x6dc11e81b10666 0x86c0fc82ef0386 0x1c0401f41b18b7e 0x12743e38bdf19b2) (w 0x1b2c27a84f90f22 0x91e0d784170822 0x2aa426aca9f0f21 0x6c43bf860d048e)) (q (w 0x92412281f905de 0x105c3bd86cb0436 0x7ec0ff81db035e 0xc7426a41b18b7e) (w 0x1dec11e81b103b2 0x1db429b41b183b6 0x13e445d87570582 0x7e445d88f283f3)))) (q (q (q (w 0x10441e481b7047a 0x7e60d7822d083a 0x181c3c084d11311 0x764353899f1076) (w 0x1b2c0fc877f00ba 0xf240db83cb047a 0x6bc20b841d078e 0x25e40c883ee83f3)) (q (w 0x91e4c18359075e 0x7b43c988bb0efe 0x9140e181b10f2a 0x7ec0ed81b7038e) (w 0x7fc0f481f88493 0x9d412341f98492 0x6c2123c8bb0efe 0x7e43ca82470396))) (q (q (w 0x7e60fd81db036e 0xe6a123c6e91955 0xfc3118701132e 0xcfc0d782ad0b9a) (w 0x91c3bf823b0042 0x267c25e83e70c0e 0x1e5410881b10f22 0x7e43c981ed03ca)) (q (w 0x6dc1e586cb0492 0x7ec0ed8417083a 0x6c611e81af03fe 0x1dfc1c0870104d5) (w 0x1ac436583210666 0x1ac4380840683f3 0x1ac4552830283f7 0x8ee1ac800883ff))))) (q (q (q (q (w 0x1dfc11d856b09b9 0x188c0ed81f903f6 0x8443c88857153e 0x16fc20b841d0d96) (w 0x2cac3a241f98f8e 0x114c05f85230e2a 0x25e44d181bd0376 0x1c041538a1883f7)) (q (w 0xcfc3bf80210477 0xf8a124c6cb0666 0x1afc27a891b0616 0x2b7434289870f22) (w 0x166c5d987710776 0x3043ff8bd084d7 0xeec0fd826a8183 0x30406881bb0ee2))) (q (q (w 0x10c4d18979037a 0x1722021c59b056a 0x924021814503ba 0x166c3e381f90f26) (w 0x1dfc6c987908183 0x30420a805d063a 0x3063e383c9047a 0xedc0fcc31306ad)) (q (w 0x8a40cf87050772 0xebc633815c83f7 0x131c28c86db0642 0xabc01080e90322) (w 0x1fc04881fb0f8e 0x91c3bf82a70006 0x181c30c83c9083a 0x6bc0db81b1038e)))) (q (q (q (w 0x1a9c104847b0b66 0x2461e5823d0d96 0xa9c0c8854b0659 0x9243bf80210f02) (w 0x5763658333067e 0x1b2c0608b910f29 0x13820d7c3c70796 0x1acc26387910a32)) (q (w 0x1e420d8c23d0d0e 0x188c67f86e1035a 0xf241e581b10bb6 0x1e420d6c6bd078e) (w 0x1dec311885705e6 0x16a415641b18f2a 0x19c430381a51a86 0x6c44ca870b054e))) (q (q (w 0x1e542cd8c7f03ee 0x62401080e9035a 0xeec0d787810d7a 0x2443bd86cb0ee2) (w 0x105c2b78411093a 0x246a0d8c79b0912 0xeec195815d096e 0x105c208823d0ee2)) (q (w 0x166c5d981f70bb2 0x3043c086bd18fe 0x5762b780910ef6 0x1e4c5ef82110f21) (w 0x1af40fb815d0086 0x1e542cd80c10f02 0x10e048877b0ade 0x2ec04681d9042d)))))))) (q (q (q (q (q (q (w 0x3a40c781ad08e2 0xaa403f8bcf0042 0xa8c0d781b10f02 0x2443bd86cb0086) (w 0x328c3cd40438ade 0x9f415382a90efe 0x1f1c1148021067e 0x8f436584810086)) (q (w 0x3065748aa8811b 0x1d2c2188087051d 0x1d1c3a2871901fa 0xd9c1ae83991002) (w 0x3043c88cd702fa 0x6cc3b883bb1c02 0x8419f80910ef6 0x10c3e384f90452))) (q (q (w 0x863658481047a 0x1e4c1c08a610f01 0x2c02048c35911d6 0xbbc6f1837f0d5e) (w 0xedc04887911552 0x1dfc0cf870503f6 0x1f1c27c808d0042 0x12041e384110086)) (q (w 0x1f1a010c23d0d96 0x1d5c27c85191b26 0x343c883c9098a 0x174077831d0efe) (w 0x3611e80210d56 0x2db2021c6b509a5 0x176a046c1ed0546 0x1b2c31c86df078e)))) (q (q (q (w 0xc02048c7810796 0xa8c04840c183da 0x1a9c2dd40918d96 0x6b63b0800c82bb) (w 0x1f40d640398072 0x6be35b8d24835b 0x8b20d8c1eb0019 0xa0d9c29f052a)) (q (w 0x7ac0ff41f783da 0x7fe0f68a5a83f7 0x131a11ec4310e8d 0x183c35c424993b2) (w 0x1de43a58527051a 0x5a135c7490e32 0x1c1444a8275867e 0x184454c89da851b))) (q (q (w 0x13e43f180e30462 0xdb41b989791172 0x268c47580d101aa 0xa3451988bd067e) (w 0x1c0c382805d033e 0xa3635382a081ab 0x22f43c587e31156 0x3a427c87030e0a)) (q (w 0x341c34682a0851f 0x14c4074828f0642 0x67c3c587d709f2 0xa3e06a87030e0a) (w 0xf7434285a3034d 0x1d1421f80410942 0xc8419581631a0e 0x167c25c85b48083))))) (q (q (q (q (w 0x2a1c02041a78d4e 0x240c00b86250c5a 0xddc114853101d2 0x22543e486bd09f2) (w 0x3541478a331122 0x1c140cf805d056a 0xcc0358174802f 0xb44167808301f2)) (q (w 0xc84020816311ce 0xf34074853109f2 0xa344c740338452 0x213c3c58033055a) (w 0x1af44f28df9033e 0x1c14429870310aa 0x14741e1403380ba 0x20e31b88ef0083))) (q (q (w 0x90415680410db1 0x1d1407e80330f82 0xde41b8862b13ca 0x1742ab88c511fa) (w 0x213c42a88530d7a 0x1c140028017108e 0x37409540178e06 0x10603e8d308067)) (q (w 0x2f0c097810d0019 0xce084803281ab 0x5d606a80770019 0xa3606a86950019) (w 0x1d14146802301f9 0x155c530880506b2 0xa3e0cf84f90066 0xce019804102e9)))) (q (q (q (w 0x232a0bac3e714a9 0xc0418383590d42 0x1ad40f68dc901f2 0x9ae037826a859f) (w 0xbb2168c557059d 0x147442487c109f2 0x5c40b586c317f6 0x5c62ab8dd301f2)) (q (w 0x18dc053826b08fd 0x5c41e187630daa 0x1d1c420874501fa 0x190c35e8aad13ca) (w 0x25044028dff14c2 0xef422d82d10aae 0xcfc04141718dba 0x1c1c24684348107))) (q (q (w 0x20c14787cf1136 0x22b41de878b0dba 0x27941b8837908b6 0x23141b588610d7a) (w 0x28cc42686530aae 0x155c644408382e2 0xb40e040838106 0xadc432817185ae)) (q (w 0x9ae39782190656 0x3012147c1cd041d 0x1adc1808c63040e 0x71418742078222) (w 0xde603e860285e7 0x29321ddc5290165 0x1b8a1e3c8e901f2 0x1dc1a243c986d6)))))) (q (q (q (q (q (w 0x7ac08a83008797 0xfbe1978d4c87c7 0x32203c07f025d 0x38d4424441181ba) (w 0x58220ac0f90222 0x5861908333127e 0x107644c8bed1141 0x3221ac93f0261)) (q (w 0x2a5221fc10d0212 0x4f4137413b8276 0xf5404b81110fca 0x14b404e85670d8e) (w 0x212204ec0e90596 0xf7c07c889b11ae 0x23546348c730d4a 0x76c04e8beb0ad2))) (q (q (w 0xc3a04ec6af0952 0x1b243f380470366 0x1fdc59686890696 0x72405740478952) (w 0x10d42318c770726 0x2754023835900fa 0x18fc22e8469161e 0x12a42b488d518d2)) (q (w 0x11e44580e90d5e 0x18e434582a30bb9 0x11c5f582cb07aa 0x222c07486af013a) (w 0x4ec0d98670808f 0x18e426d80910546 0x22fa048c6af0dba 0x5ec49f88490666)))) (q (q (q (w 0x2440fa820b035e 0x2c3c5dc8dc51842 0x3cc35386ab0982 0x104c63785351c7e) (w 0x12a43fb8047081e 0x11e44580e90d5e 0x24629a83d70981 0x1b1c492811916d1)) (q (w 0x276344869b0d3a 0x291406889d301dd 0x4246ca40af8fc6 0x4f60e489f08277) (w 0x4b4095807f0345 0x365419f89c88417 0x82c06880dd01de 0x1fdc0888c2106f2))) (q (q (w 0x2262105c38f0f96 0xaa410b426f8d4e 0x4340f588728827 0x268c06887e2886b) (w 0x167c0e689be88b7 0x116c44c447b8972 0x1f1c088884908f6 0xcfc6ed8d33025a)) (q (w 0x257c173447f9142 0x2df2173c6ab0986 0x161418f853903b6 0x25a41a2431f8c4a) (w 0xf2a1a2c4a9001e 0x6ca1e5c00f0952 0x12260d78003058a 0xc7224ecc910f95))))) (q (q (q (w 0x36424e44a187b6 0x72c174449d81a2 0x35669480d4896f 0x30120fac46503e9) (w 0x16c61044658952 0xde01d803680b7 0x6b201dc05700b5 0x1aac4d3405b83da)) (q (w 0x137c16184b6897b 0x1dc06c44b78d56 0xa262c12b025e 0x131e180830713ee) (w 0xb1418081e50459 0x85a268ca2d126e 0x155c22544d3853e 0x320c2a6840d0e7e))) (q (q (w 0x78c44e886f07ce 0x226a26ac39d05de 0xb461ce84d505a2 0xb8c0e183a10459) (w 0x11b21cec2510fee 0x61c59987ab01f2 0xe861c9839102f6 0x226c151807f03ed)) (q (w 0x9fc54688a10f56 0x9f412c82530502 0xc840ea8899072a 0xd9c03c80ef073a) (w 0x3ef 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,127555161342088),(2,1491011),(3,262474118335225248024327528467),(4,53330676531260),(5,14765711412),(6,9798992004),(8,72543814309101011777683589),(10,119860593524869),(11,1157548813655220406),(13,119860593524871),(15,119860593524883),(16,80273342496821),(21,3578965623613214162973),(25,1013428676367671456),(26,963876435411075158),(27,1098997070763729029),(28,7932924201697455186054),(29,1108004270018470023),(30,633902377326455908614127583394),(31,17047003262),(32,15101075589),(33,1044962122311188663),(34,16617114680374698624529917032893136902),(35,77077913340001212215066710),(37,53332622712849),(41,15436669071),(45,1040449723704615046),(46,1581108),(47,270246217769164845),(48,81917978796085),(51,9408924972111030304974),(52,38085258954455229361668140),(54,15053115179580162408514),(56,463918595744129040),(57,972881433293889637),(58,9731907719),(59,1122439),(60,100609676443681),(61,9731907717),(62,1122437),(63,1187977),(64,436896996302168093),(65,69826572378165),(66,34088551882759),(67,55530504822801),(70,9408947495606859612343),(72,1031443075682246804),(73,85771571437601),(74,515044717463179285298995593348),(75,9408924972110694588512),(76,572015433302425665),(77,67626139557933),(78,631425288395838986835811639452),(79,4685909879624235933725),(80,9002853371271070253108),(81,127005875036212),(82,869289845570240645),(83,67076719624269),(84,8302034753247350358097),(86,14352044306644888641580),(87,118754839928892),(89,131956026753228),(90,12953460911),(91,47834259382294),(96,127006345191574),(97,8523395679932775022742),(98,9076843046387410673871),(99,1085494519158989007),(100,7896075746245157240887),(101,9003096602489420095684),(102,77380661380305078804144288),(106,118759538032776),(108,1008892638194090080),(109,10000425012),(111,2555860940669245102572236379209772),(112,1099002018633326739),(113,32040223829836485148057604),(115,783716505988866100),(117,10000310324),(119,1220660),(120,427876053151957025),(121,981903479848280197),(122,10537312308),(123,896305396288897076),(126,218259367059460),(131,262473816915472123455556984870),(139,73752592230487381538103366),(153,125908443381812),(154,12617556020),(156,972883632921313413),(157,74356280534697629862518916),(158,12282011700),(159,32039153918684608174850087),(160,609136020754362200886062203014),(162,61026586763311),(164,2150187976495581556580910224474151),(165,77380144799407922602320029),(166,69821203193877),(167,9076667382909312974900),(168,140200686117036),(169,418870503634346005),(170,2068969206398035638029838209662980),(171,9003038047444571160708),(172,995401083450130587),(174,1062975421309026468),(175,1148535560240545856),(176,66496713050079462326509621),(178,30239925477403),(179,1148541614467686593),(183,53332488618047),(184,88255274450927789720043557),(186,56630687612950),(187,118207835955252),(188,8302021227603383730349),(196,6509797393),(203,1182079708640562630518761593286780051020488708),(208,47832715681845),(210,7248552027),(211,129757876101284),(212,16108069005),(213,9408924968811891458255),(214,968374536339792006),(215,118209782366374),(216,100616522317956),(217,132503634845858),(218,1031448024155586693),(223,30830043591088597041725444),(224,1315106069726666756),(225,11611185204),(226,11611185285),(227,15369347237),(228,11074052148),(229,15369281588),(230,15369281669),(231,8892375604550803234868),(232,604183958513249633632395526277),(233,572024226576769071),(234,125906363514932),(235,16107004001),(236,1026915284114505781),(240,32038674285319895036256262),(241,69825901289551),(242,12282355879),(243,11745419399),(244,15503581351),(245,12282290311),(246,15503646887),(247,15503515783),(248,132506655170733),(249,8560329705974398378119),(250,126458804101287),(251,8264965556534608560175),(252,860291444220592181),(253,9445881514498905792647),(254,11208532105),(255,1148544911525994674),(256,56630687752199),(257,134153036259380),(258,1459221259547115524),(259,1035946675980976311),(260,16175145189),(261,609134207144267328862347329601),(262,1085473624209784968),(263,127555161342116),(264,126458267099270),(265,127554490237064),(266,6510305312),(267,127555161325704),(268,1769972931565568044),(270,73752444935755218167455797),(272,262472607583828641704283832352),(273,9408924972110761877666),(275,4685932398172464144437),(276,15101100189),(277,572024230267854903),(278,102266259734690),(282,67074571878445),(285,1148550409083961501),(286,262472003526792244406432153644),(288,819740898182479925),(289,9003042556542897758381),(291,59377990410276),(292,9003002007651429285940),(293,14905541226988338339893),(295,14905455658594747138092),(299,1107986124788383891),(302,30239925592079),(304,631419243840446821342454792354),(307,631425288912419899384035377314),(308,77077581330138584218648710),(309,14499618278475347378220),(310,1144046262788145329),(311,134705207607392),(312,77077839584536922911359158),(313,9408852909568586088641),(314,68009973429043295026585629),(315,1144046262788145343),(316,8264965586775809491040),(323,130857387729079),(326,7969849224387779248260),(327,1044961019443855493),(328,963849491604750369),(329,11879702673),(330,16174686383),(331,8449622216636043550926),(332,1148550409084174511),(333,12953460909),(334,11879686289),(335,16174686381),(336,134155519410333),(337,16175145191),(338,12953460881),(339,16174817457),(340,16174686353),(341,7896075758342067175510),(342,8523710524),(343,59380137893917),(344,508950742452011053),(348,124807187431476),(350,1144000076923781217),(351,12282388532),(352,12550823988),(353,12013690932),(356,74357940935334443680751763),(357,1148544363515281623),(358,1148544363917959383),(359,1040432127760121943),(360,123153825923159),(361,134151425646644),(364,9445818456959042035872),(367,963883583311110295),(368,62129185456164),(369,103365100077108),(370,1098981675118133300),(371,7969939293630742085684),(372,1098976176620339252),(373,1842030526073380910),(374,118760209096854),(376,62129185398829),(377,792728653314195589),(378,4685972950911551987756),(381,1108003718115483700),(382,631424986976103888760514003078),(384,104465886920854),(388,35738154827793),(389,7969660028117345337381),(391,96768164659336),(394,14161658060),(396,118209782014004),(397,8187912261),(398,14430011444),(399,65289927183382874245963879),(402,59927746158624),(403,38387195144353520189653036),(406,7121235933955757949020),(410,69823915677937673893593235),(413,262463237633904823839481896966),(416,262473514794756239832709087236),(417,9445881502405955821775),(418,972895729965523079),(419,135801968304254),(420,77078245480485829779923105),(421,138003206406292),(422,69825498636350),(424,851275997957562420),(425,139653010940109),(427,851282595698409525),(429,1153061708313092311),(439,571990141984759834),(444,14496743557),(445,869299743725289634),(446,1148548762098712766),(447,1148541615004549206),(452,12617965620),(454,7084301905715446415414),(459,135800693096500),(461,77380661420844620061180066),(462,8264988103122128109615),(464,4543626210486220674262402800672797),(465,139647976980508),(466,65289927305003704289099830),(467,4169428082002949095484),(468,62127776063527),(469,67076383842349),(474,1153045214363574432),(477,1080987620459790540),(478,67),(479,34156065568772145859969028),(480,7969961794035753451574),(481,34156176199688194714189870),(482,1076416941629423638),(483,7969714088904590024757),(484,572013232198787125),(485,118761685786759),(487,140202833797270),(488,77077913376038259464462529),(490,1098998720098443412),(494,125358017388676),(497,118210252169351),(498,508963389251969103),(502,1459228408990449713),(503,508942496181952557),(504,1098999269854691485),(507,1144031959606591520),(508,77078245480472634096861318),(509,126457663250566),(510,7181353014),(514,702640713217327132),(515,118757994446993),(516,463909248888594464),(517,1031424930988851252),(518,15053020595190753755202),(520,10000318596),(521,1085495064552153224),(522,8265109701963415289909),(523,932334193106534532),(525,9445881510652762874046),(526,8855464099247370567740),(527,1148524020133707923),(528,4685981959761013784605),(530,8449347462419258081413),(531,6241755206),(532,950360136756658228),(534,50582702825532),(536,14942340133497879494722),(537,17614340000019892293845105676510470193),(538,140200686051463),(539,42540468498610616581878997418280230944),(540,1080995317242536077),(543,12282159236),(544,130307430523052),(545,594281042293027106009832898692),(546,896314743211597958),(547,9408807852128613974068),(549,1324114921604702262),(550,1148541614467702977),(551,35738289086481),(552,56629546967087),(553,166648580919173126),(554,2287643992259031171093),(556,8449581653448373346364),(557,7969502402129783349301),(559,1098981675117879348),(560,1098978924325543988),(561,123154966519841),(562,9076834030941080043654),(566,87970997764241),(567,131957436235919),(570,72544330867513709645316279),(571,1148549861341847756),(572,8302003215400877211780),(573,15504023685),(575,39881525664828347249804211671850721309),(576,1974435),(577,508960089374457885),(578,53331481591825),(580,72846340889406145347993736),(582,9445602261083559796881),(584,8855477608954795319428),(586,33853944789819433645621292),(587,72845344589573134576918664),(589,572013784303329327),(590,67705343631688330218217522),(592,125908510875700),(594,277332120254960645426268094510),(595,110016751094943378238251052),(597,66800272769640569601327237),(599,77380661398322226495422679),(600,140202833797267),(601,59377990410260),(602,59379735519302),(603,118757189115956),(604,15638257893),(605,105007051874326),(606,9372053975568166846516),(608,120960776175764),(610,8265114210512858693728),(611,74357498019799897824477320),(612,1130537661654302868),(614,495452590235639891),(615,15101173893),(616,1148518521837469846),(617,1085495065156288648),(619,67625804152854),(621,1040450275608510599),(622,9408911456361728368806),(625,9408969986661927780404),(626,5172618633494152180603390147264674),(628,1085495066498482312),(631,572013781216280623),(639,126457864577158),(644,7896075746792966946902),(645,262473513872351470606270898180),(647,135254830145734),(649,508960090381574231),(650,30240126771220),(656,609131789255712062665807814709),(670,1884323),(675,53330676514871),(678,8523456582),(698,631423777755140872551546732710),(705,17614360195764928077464281604348329988),(708,7969961817126437175348),(709,1080949679992873053),(710,69825498636335),(713,123709487816756),(718,972895730301067430),(720,15436906723),(722,4501496501875354517541),(723,6510190624),(724,17946728128607861300258957993456386094),(726,1080982120351064196),(727,59380405968901),(731,47832447229990),(734,247607957346947703477347958790),(743,262471398731841019023376564228),(746,1044962119425319062),(747,2150185501824687082370019671310342),(748,69825767161901),(751,1071984270166769830),(765,12885778485),(767,6510207008),(768,7248289851),(770,631423777755100324211444867222),(783,131957301805228),(793,314470623812604946517932359740),(794,13503584177088541343790),(795,69826236555293),(805,124809335308436),(807,6510313489),(812,83021651566679),(820,118757994504342),(827,131956228079773),(840,53332153065504),(852,16443547700),(853,2007092),(869,131951194325124),(870,69822545502228),(872,100615448461398),(873,9445881516150925058238),(881,4685932398172464201781),(882,113810326331526),(885,131951059804241),(886,4362461201),(892,1153061708313116862),(904,53332152950839),(905,62128917241873),(906,1787965337157812228),(907,9445881510652964200638),(911,84672462872628),(912,270246217769000979),(913,9445881510652964102334),(916,3350805),(917,1010191112391524742975638306882),(920,3252517),(923,9408924972660719100111),(925,144296839372839969541017827015459265232919),(927,3350823),(929,14499618272979467206722),(930,1783483730447679532),(931,1819512527466643500),(932,1842030525603495980),(934,12617924660),(936,1148541614467711169),(938,1148518521434718260),(939,120960373522484),(940,3252549),(944,118209782268051),(945,14942340130748496445506),(946,14610298737421724516418),(947,1824007332880343058),(948,1787978535861379090),(950,801736402056486964),(951,118207567528072),(954,262472305979671133941301526556),(955,1040450275608289415),(958,55531914272813),(959,864771401797632064),(965,1966243),(966,4949479940506231163900645418352788),(968,963850593599782998),(969,819735405523927094),(972,1130533264211607716),(975,62129185718340),(978,69823350874141),(979,51682885427207),(984,609136020865042665324292497545),(985,105016045478050),(994,77077913376038260135559344),(995,1008886589873487968),(1001,14647106643980540108804),(1006,69825498677277),(1007,34156065568773795127681028),(1008,6778396717),(1009,972858890956611644),(1010,77078245412924138787963070),(1014,120960775921797),(1016,53330676473909),(1018,454892702778236933),(1020,56628540219439),(1022,314470321470415540720478142508),(1024,35737685041184),(1026,8523595835),(1027,262471701295256264959789809668),(1028,77078097798420454123036742),(1029,60480052543575),(1030,2555860939762476901350322098241602),(1031,9003038053494368141444),(1035,21103644601263457654040081686669410348),(1041,69825297096763),(1046,963875883843239997),(1047,864791743903596608),(1048,2150187977402386592745276683116550),(1049,67073766473773),(1052,1459228408990531654),(1057,91816133935174),(1064,1148522920622260288),(1067,60480052568151),(1074,3959857188),(1080,887309742778802308),(1081,1148524020133838998),(1082,56630687834167),(1084,8560329707622524969126),(1085,11946721332),(1086,1783483730917580844),(1088,77380144857964065217847501),(1090,1148541615004549255),(1091,6510272541),(1092,9372026958920956649616),(1103,51682885427238),(1111,7248511027),(1115,10847149437785721061430),(1117,35737819324452),(1121,56631157776466),(1122,8523595838),(1123,8523595831),(1126,120960776290356),(1127,1148550411634614491),(1128,1751958533525987372),(1129,53332488618013),(1131,463909248217432086),(1132,8523620407),(1133,53332622811168),(1134,1071984270166614182),(1135,1098981675453677620),(1137,66498963579883003948712076),(1138,67624126308374),(1139,51682885394454),(1140,34088551882774),(1141,47832917008437),(1143,8523579452),(1145,118761350266932),(1149,508962289740161053),(1150,8523726942),(1152,1040449723704950919),(1153,8523726910),(1155,572024229194113079),(1156,427877702889340951),(1158,73751559406502079957729332),(1160,30240126828564),(1163,100065557790772),(1165,262470492037476332793191841836),(1166,35738289086493),(1167,12617670708),(1168,14832099388),(1169,1148522370866495638),(1170,1148524020133937302),(1171,108312969576589),(1172,9445881521099398504638),(1173,1031448024223162516),(1175,123314344747336098625716290),(1176,74357940782199408342237236),(1178,105563585749045),(1180,122602056712224),(1182,963858837386477632),(1183,88521222914112),(1184,69824827285557),(1186,124805576818740),(1187,116010759012502),(1189,1144019321397624999),(1191,20272877106370138091793196425368715270),(1193,968374536339898420),(1195,103915594154037),(1196,67076719288349),(1200,1144019321397625006),(1201,571992890495352870),(1203,972865490979455109),(1205,77078097640790622163222690),(1207,69825498677313),(1209,69823350833184),(1211,73753330478608783041462468),(1212,32989040255012),(1213,11990861078954968186946),(1215,77380144830929270763659426),(1216,8523409190731657134287),(1217,34088551882790),(1220,8523710556),(1221,571992890495377446),(1223,1080989267109191734),(1224,77077913376038257987870882),(1225,9445818464106941382829),(1228,67077793128493),(1229,1013428677239939205),(1233,32989040254996),(1236,62128917102660),(1239,105565935550637),(1240,15101288500),(1241,137999716352052),(1242,47832917008403),(1243,47833118335014),(1244,30240126844950),(1246,139652338819167),(1249,74357719601440902302318798),(1251,50581561843732),(1253,1107986123713929267),(1254,83021651173426),(1256,9224480056518695641235),(1259,35737819324454),(1260,116009483796532),(1262,62128917299292),(1264,67077793423452),(1265,14899929271),(1268,6715263423303387627569),(1269,486444289657151541),(1270,118756450803764),(1272,12282265652),(1274,6510329885),(1276,32040223861371028388487172),(1277,35737685065760),(1278,1098997070764212372),(1282,9445818464106941358256),(1286,495452589698629654),(1288,139650863194285),(1289,66497856833787026402869393),(1290,30830043577577798159613956),(1292,9445881489758954471581),(1294,972895730301067411),(1296,869298643609600157),(1297,51682885427219),(1298,1107994922022486151),(1299,628947897750361596845895303334),(1300,1144037465621504206),(1301,56630419439654),(1303,118758464290951),(1304,77077913376038258994585776),(1305,8523538487),(1307,77378373722804218773110941),(1311,77380144799408473029337248),(1312,77379554476576516559077533),(1314,67077793423420),(1315,423386197420032007),(1323,56631157776406),(1324,972895729294246023),(1329,1080981565830127687),(1330,9076843046387410083975),(1333,58337607564899076342030423),(1334,62126970511368),(1337,1098997070428274757),(1338,140200551833772),(1341,77378373619154899574112276),(1345,1080963973643952151),(1346,60480052453414),(1347,69822679785517),(1349,118210252169382),(1350,60480052568102),(1352,117659959222405),(1356,62129655119889),(1357,73752887693693471329730708),(1359,56631627538470),(1366,8523538497),(1367,819740898450972726),(1368,127008492937414),(1371,69823350931488),(1372,292763116058705949),(1381,139650191073343),(1382,47833118335029),(1383,508942496181780497),(1388,1144032512986611838),(1390,56630687973398),(1391,77078097884006443927306402),(1394,4362526749),(1396,35737819324445),(1397,60480052453398),(1402,59380406648868),(1403,62128917086216),(1407,633902378359595112352035946518),(1408,1108009218291196102),(1414,269902968640626434001976442908),(1415,1008924524165496928),(1416,9408852906269715611783),(1417,508960090381459488),(1418,4949465081598428824118705165451415),(1422,876604),(1423,69826572492860),(1425,15302434957),(1426,876636),(1427,106113677393948),(1428,6174507067),(1430,9408965508355497582782),(1434,6174416941),(1435,6174548027),(1436,56631627227183),(1440,59380540940356),(1442,69825297129531),(1445,69823350923296),(1449,108312969494662),(1450,4362559520),(1451,62128917282845),(1453,123708011348104),(1454,8523620414),(1458,35738289020960),(1460,73752740119740881652908180),(1466,8781695141205171814550),(1467,77078245444448234050519202),(1471,9003038047446651535492),(1472,56630687957060),(1473,9194487876),(1476,62129185620016),(1479,53332622442525),(1494,62129789739056),(1496,463926291318824992),(1497,6778798157),(1500,130307430326404),(1501,463924644199129120),(1502,463906499438460975),(1506,14462814868921438027822),(1508,2150158270771006118244576951386156),(1511,69825498357789),(1512,6174695484),(1513,67077457584181),(1514,131407076188294),(1516,1157565304919687264),(1517,391858251249393671),(1518,28412966742125985145077764),(1519,824228557710172247),(1522,122607224676495),(1530,508962287794004021),(1532,8523620381),(1533,62128917299232),(1535,59380137951261),(1540,62129319985231),(1543,118757994430599),(1544,702640713217318928),(1552,1108004270018969750),(1554,1080995317645303982),(1556,53332622712861),(1558,62129320009796),(1562,999917878961954963),(1564,9445746397715736690881),(1565,571992890495352854),(1566,1098999269854691461),(1570,35737819283488),(1574,62127104729095),(1575,1040435979809603750),(1576,571992890495377430),(1578,121502545084448),(1580,9445881521099398504670),(1581,1130525566757953671),(1584,71939646596776409689276550),(1588,9076770979996205965462),(1591,1098997070428741780),(1593,9408879927867479834831),(1594,9408924972660920205478),(1595,35738289086496),(1598,9076798002144061571207),(1599,572024229798355023),(1600,53330676473904),(1601,69825901322327),(1603,572010484829003831),(1604,69826572509278),(1605,8449581671034653155378),(1613,572024230469533775),(1614,131957301805245),(1615,9076798003793396162695),(1619,10847149439983603335191),(1621,35737685082148),(1622,83017289097266),(1623,571992890830938160),(1625,436884902144081949),(1626,67077793226822),(1627,423386197889835030),(1630,67076383744045),(1631,6510329873),(1635,50581092057133),(1636,391858251249369095),(1639,14462751817976295047214),(1640,1153027620231053457),(1642,454899300049502253),(1643,4362584093),(1650,633902378359595160180791853078),(1652,83020040822866),(1661,633902376145341804362129260566),(1662,1153045212618539184),(1663,69826371133527),(1666,74054823991669353497206932),(1667,66498890018103733714657428),(1668,59379802447925),(1673,2028404388097684947838993942331398),(1675,117661570228361),(1676,50581561843748),(1680,9076870068535266394247),(1685,56631627382820),(1687,35738289135648),(1689,14429610120),(1690,56631157776439),(1691,62129185521700),(1692,123705863176220),(1693,972895729294246024),(1696,7248535643),(1697,7248240693),(1698,35738289086512),(1706,32040297616812779986280454),(1707,98412129689655),(1708,134702926586022),(1709,423388948615282714),(1712,14905541226988472623148),(1714,508942495712141344),(1715,35737819324436),(1721,10884056434532395089986),(1727,74357830281905344559308966),(1730,7121298999746992775313),(1739,91812912341014),(1742,9445602257236074447005),(1745,53331011706888),(1747,6752080350259691896919),(1748,864770299802665024),(1751,707147614802550920),(1752,15089945617330784911409),(1754,91815059922999),(1755,124807321936022),(1758,8117414157133615865989),(1759,62127776047141),(1762,125358352932996),(1763,32989308690452),(1771,508963389520404559),(1773,123155302629472),(1774,8523265057398753345686),(1775,262474118261451783627883208710),(1776,51682885550135),(1777,139650796011693),(1779,56631157776435),(1781,56631157809239),(1787,1144000075715584033),(1792,55528894210053),(1793,66498889896492249319014532),(1795,963870386218524806),(1796,8855446067256540790816),(1797,83019436843090),(1801,1459221260218761286),(1802,2150183035314890539879303909785666),(1806,122602459422742),(1808,4058747614811174461495),(1809,122602459422802),(1813,77379554359468629844836509),(1816,77380144848943670346965168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2719865 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7dc42483610741 0xe7419083510f96 0x7de12887f701de 0x26d45de84331a25) (w 0xd8415a80850722 0x7b4151800286a3 0x7ac13c84d086c3 0x85c00181c7039a)) (q (w 0x226c54688990412 0x22843d5807f06c2 0x964129828104fe 0xe4212cc7f704fa) (w 0x2124199825906ce 0x21740fb833306a2 0xb44451889d10de 0x182425c889883ef))) (q (q (w 0x228c04b88a10cbe 0x98c12a81f705a2 0x9e6542889a84b3 0x966131825b04b2) (w 0x96e131825b04f1 0x16cc1d78a21124d 0xa9403f80bb0b6a 0x1eac2cf86a70336)) (q (w 0x1824238848b1132 0x1fdc32f86610c0e 0x96c13cc0971142 0xd6412a826304b2) (w 0x7dc12882d11146 0x29604580a484b3 0x1a7404e811f1249 0xa9c37a8d9d076e)))) (q (q (q (w 0x188c31488a117b2 0x27635882510fee 0x76c43980f915d5 0xb44451809d150a) (w 0x260a04ec89b03ee 0x47e44d805d03ba 0x47c42483810139 0x9640fb82d11146)) (q (w 0xa6c03e82f2813b 0x1a8c16384e5001a 0x10d40f6868f0d42 0x23ac424411f83fe) (w 0x17412c809d023e 0x228c3fb825103ee 0xbc488409d85a2 0x28542db402f8062))) (q (q (w 0x2f420183e9005e 0x1f1c3d5848b14da 0x1ac03b807d00fe 0x22842df809d10de) (w 0x17416888a3012e 0x2d4311827883ef 0x167c00185dd04fa 0xb4445186ad0972)) (q (w 0x29142aa85a884a3 0x19ec33f84a309b2 0xbc46aa8bdb00aa 0x68412888990c12) (w 0x4144dc82f706b2 0x16fc04e889d10de 0x228c15a80971142 0x7de0fb805d05a2))))) (q (q (q (q (w 0x1740fb81db0b6d 0x9461958dc683ef 0x1a7435083f904c1 0x10d40f6821b044a) (w 0xe04356811f03fe 0x1fdc0fb8849023f 0x7de16888a30996 0xf140ffce1d09b9)) (q (w 0xe0443980f907ce 0x7dc44d82d11146 0x20cc65a8bc8844b 0x14e422b86f917b2) (w 0x136426b84a30c46 0xbdc1ac8add1c42 0xb44451889d10de 0xf9c02e82b5013a))) (q (q (w 0x96608281f71136 0x8960ed82251092 0x181212dc109083d 0x96442486b10702) (w 0x230c56e853901f2 0x2a142e586230cfe 0xf9c11282d11146 0x2f120fbc1f71136)) (q (w 0x2a7c461826b08ae 0x274168889d150a 0x894046889a844b 0x1ac432986a1057e) (w 0x2262046c2d11146 0x376c54f822503aa 0xc1c0f681eb1136 0x8bc3588653011a)))) (q (q (q (w 0x1fdc16888a309a2 0x18e40f68b74811b 0x40c22941d58546 0xacc66b82d505ae) (w 0xc04183833306b2 0xb4445186b10eaa 0x40e07c81f710ba 0x40c0ed8a2b0119)) (q (w 0x3e40ea889b07ce 0x226a046c2d11146 0x5d60ed81ed02ea 0x1d0c10c8427166d) (w 0x18d453a8789045e 0x188c251845703fe 0xf9c5068add14ae 0x237403e813a83ff))) (q (q (w 0x18e41b081d518ea 0x5d40ff889b0546 0x22743fb886f011a 0x194c0fb885d013a) (w 0x23616888a30d62 0x212415188751135 0x4ee0fb885d011a 0x2ee46e286410ce1)) (q (w 0x56418b8757045a 0x72c0e18121019e 0x12b425b82c3123e 0x6dc6ed800d1176) (w 0xc107807700fa 0xb4445187f70276 0x23442481f710ba 0x217404688491b6a)))))) (q (q (q (q (q (w 0x26dc42e408d83ee 0x4f2067c1db03ee 0x424006846313f6 0x33c42484d103d6) (w 0x217416888a30fee 0x25aa067c27d03ee 0x118c622413b8d62 0xb44451813b1092)) (q (w 0x33c13e81f710ba 0xa7c3fb81b30552 0x5cc484408d811a 0x239a067cadd1186) (w 0x35144fd823d02d6 0x184430788651956 0x12e443c413b848e 0xf7c44d815983da))) (q (q (w 0x228432b83ed1016 0x1d243af813b011a 0x219442486810c22 0x21bc45d8cab048e) (w 0x234450809d113a 0x1b5a09dc1f710ba 0x2a1465386570cf2 0x76c44d817507ce)) (q (w 0x212410b830f0972 0xa2c3d5807f04fa 0x7dc42e808d1142 0x2b4042804482d7) (w 0x359c01681c10e5a 0x9ac39c816b056a 0x27444e886f0462 0x6dc0fb885d0666)))) (q (q (q (w 0x2172022c8990276 0x3392056c1f7159a 0x134435d867b01f2 0x5ae358822f1332) (w 0x4243e3802313f1 0x1bd2086c89d021a 0x1a740f686f7184a 0x134449183010436)) (q (w 0x2124358816b021a 0x1146a28359015a 0xb4445187f70276 0x23438688a110ba) (w 0x2122022c89903ee 0x72c20582e91aae 0x1aa40fb885d01de 0x922022c899008a))) (q (q (w 0x1b6c0db83cd0a32 0x18242d182e1083a 0x11407786ab1142 0x65c6aa40ad811a) (w 0x2b42eb810705e2 0x19f433d80311992 0x21bc52282e1083a 0x18042d1809d113a)) (q (w 0x23445080450c12 0xefa018c1f710ba 0x149c6a083d30fa6 0x6dc69b8af50856) (w 0x3bc3a2877905c6 0xccc19c833705d6 0x227443780310642 0x1143048601013a))))) (q (q (q (q (w 0x7dc42e808d1142 0x2b419083888063 0x40a056c0311092 0x375c05b889b03da) (w 0x10ac33d86bf1236 0x2fd46848bd305e2 0x27444e886f015a 0x228402286090c02)) (q (w 0x21240fb885d011a 0x131c10940318062 0x23603d8412808b 0x2761b486311205) (w 0x2b630a81bb0b55 0x83205bc45d1c61 0x2c3c17c807d03b6 0x40e02e82b501f2))) (q (q (w 0x43627a83cb08c9 0x6dc08186af012e 0x17419082b505aa 0x212421a82108207) (w 0x432081c0970206 0x25e357809701f2 0xd64086c2a70761 0x25e02e809711d2)) (q (w 0x25c42483810219 0x6dc18740978206 0x4361c083e28207 0x16411681c3042d) (w 0x9140ec405983ce 0x18fc1a186748277 0x5ce4ab829882d7 0x3450e81f51869)))) (q (q (q (w 0x1dc03e8125035a 0xde407c89b8824b 0x34cc187800d03b6 0x7a46bf417589ea) (w 0x80c3bf41978546 0x2c440a041ad826a 0x22020a0c6af0ac6 0x264c13341c18bce)) (q (w 0xf20eac6390f8a 0x1244059849f014a 0x113427b875102ce 0x50201ec5630f16) (w 0x13cc58086f908ce 0xa320fac5630952 0x13e40cf804104b6 0x67c1dc41f78702))) (q (q (w 0x130c63783ba83ff 0x1c5c05940f781ee 0x6c00642038e46 0xb3400ac015003e) (w 0x5200dc167089a 0xc4c1ab8179019a 0x28640ff8cfd05b2 0x13e402e819f0902)) (q (w 0x164107401f854e 0x14a42af859480b3 0x5e6247801482cf 0xa8c1538a31140a) (w 0x19ca106c639119e 0x30e210dc4930c3a 0xb6400a422589f2 0x13e40cf80328463))))))) (q (q (q (q (q (q (w 0x28fc1da82308067 0x52c00a423189e6 0x52e0cf8a3f1482 0xcc107894b19f9) (w 0x91e15182a703fe 0x9f405c84390161 0x2c6311846f0cc2 0x92616b89cb0725)) (q (w 0x1dc12cc07d0019 0x24c2133c2c704c3 0x6c213cc10901b6 0x9e4498875501d6) (w 0x1d418741b18d62 0xc4445407583d6 0x4d411f821684ff 0x50c0bb800d00fa))) (q (q (w 0x70c35480e70bde 0xbec18c81b1043e 0x1abc3c58111088e 0x5de6d8840c8287) (w 0x1bca0d8c2330561 0x2eec48d421f9366 0x316c5ea84e68467 0x1abc37b86f90d36)) (q (w 0xa3603f82168503 0xe4c12a8b550441 0x85a158c5a70533 0x28414a805904b2) (w 0xb4c10480f501ce 0x1f2a02cc1cb0d52 0x30241e140a195ca 0x19ec33f84a317a6)))) (q (q (q (w 0xf9c22880cf06ba 0x2f4c32b880a81cf 0x39c33d867f1a8a 0x155440640e7819e) (w 0x77c46b40f58a9e 0x2442080c3eb0202 0xbc57b8027004a 0x2d40a88e2a804b)) (q (w 0x9e3818a190536 0x1f32017c1c309a5 0x42c00641df95ca 0xbfc3d9830e84b3) (w 0xb861528d84859b 0x6641db80b51c55 0xca439087148333 0xaba178c91b0eca))) (q (q (w 0x2d9441842f38c12 0x32042a38253010a 0x94e4eb818506c6 0x7b4088805b0089) (w 0xbe625c859f03e6 0x9a453280650089 0x1ab42cf84b910f2 0x2142de42fb83da)) (q (w 0x6cc1b042ff8a16 0x313c084838504c2 0xa8c0f688dd16ea 0xa7c10d43138c72) (w 0x1a64379839b06fe 0x18e435681ed0bba 0xeba10dc6ff0546 0xf4400a429f8322))))) (q (q (q (q (w 0xca631c870106b6 0xf6381820d0079 0xa8c14a81e90005 0xa8c5028328841b) (w 0xa5615387010c72 0x13f42a4851f02ed 0x2fec2bf839906ba 0x260c284870012)) (q (w 0xe040f68a8b023d 0x1e9c5118a1482ef 0x23ac2a2889f06e6 0xd0e1f48c4c8653) (w 0x8821adc0250651 0x35945aa85a7066e 0x327219bc1850a8e 0x5f455c4367887a))) (q (q (w 0x15dc0b780f086d3 0xaec1e188ae81e3 0x15240b683a905ee 0x15dc078816f0a7e) (w 0x1f9413886f281e3 0x520b7c69d0582 0x9c634d86c71302 0x210215dc51f1625)) (q (w 0x1c0404b437f80ba 0xe261958b28812f 0x521cac05d10bd 0x18e437f88cf0382) (w 0x30f408580208383 0x143c63e82fc8043 0xbf627a84a90d5e 0x821cdc0f90975)))) (q (q (q (w 0x14e425784eb18fa 0x1abc2bf8bfb0a32 0x8624384f50952 0x6140108c550015) (w 0x214c4248841090e 0xe6c27540218e1a 0xa0625486af0502 0x359c45d845311d1)) (q (w 0xe6e1b1891d0202 0x22ea1cec7f11136 0x42c47143a188aa 0x23e074808f0252) (w 0x1e8c3e1807f0cee 0x217465f817b02fe 0x11dc2b4839d1c12 0x13d416582810a72))) (q (q (w 0x87a010c0210e1a 0x143c63e846716a6 0x10ec25b84770166 0x8418e800b01de) (w 0x12a435782cb0e1a 0xe846b3402189ea 0x81e27a82068253 0x4bc1ac817b18ed)) (q (w 0x44410381430076 0xb2c357821109ea 0x820a1c02109ea 0x5ec704421f93c6) (w 0x13d4088803b025e 0x87c29c86af0422 0xac201dc0210286 0x140a1c9fb1002)))))) (q (q (q (q (q (w 0x87e2fd81850666 0x340ad80370261 0x12dc21d85370b12 0x2c07782cb18fa) (w 0x12a435784f5063a 0xce401540378d56 0x87e10f80368057 0x20cc1ed80df10bd)) (q (w 0xdb417e88090696 0x23a422486e506b2 0x3e408583fb001a 0x13ac63e83df056a) (w 0x210427a850f006e 0x1abc36e886310c2 0xec29e86530952 0x11c57487ca8563))) (q (q (w 0x87c42484f5006e 0x87e01d84cb0562 0x7400980190019 0x340da884a8027) (w 0x214c05784b10dca 0x4c27984a91622 0x1a2435d821c8033 0x644748359165a)) (q (w 0x3e427984a90666 0x1abc5808467079e 0x30b442f401993c6 0x2cb41a583cd07b6) (w 0x3442088e906b2 0x218410884b10dca 0x3e4588801910ce 0x12a40a08467079e)))) (q (q (q (w 0x4c3578b0109e6 0x2abc1d383fe8033 0x11e200ec853109a 0x1aac4fe83db0962) (w 0x12a42798b1101de 0x34ac11c80de836b 0x77a06fcc2d1682 0x164c36e80df036a)) (q (w 0x2c9459b89fd079a 0x3bc35584c30a32 0x1f3a06fc4a909e6 0x50422480df15ca) (w 0x742c984f30952 0xf3426185190b26 0x12a407786ab13fa 0x11842d6401d89e6))) (q (q (w 0x34250885e81bf 0x74433879f0962 0x27f428c83cd01be 0x6435580ef0986) (w 0x13cc5888b0107be 0x12a4357803b079e 0x143c1e583fa8033 0x64357801d89ea)) (q (w 0x4c41a58348836b 0x42c4d48261079a 0x13ac1ef84670dca 0x212427a850f0796) (w 0x4c25486af10a6 0xbf43448b688473 0x98436583590272 0x1b9407c810b11d2))))) (q (q (q (q (w 0x1abc27a83cb09d6 0x8e400984190952 0x6400d8019036a 0x6600c805d13c6) (w 0x2200dc1cd0849 0xff442081b58666 0xd2c3f24239800a 0x23a44d48359079a)) (q (w 0x94c42942398472 0x16fc11c88b510ce 0x2264199845a8473 0x8e4450885d1092) (w 0xf7c076847b01f2 0x13d4287849109d6 0x6425486af0996 0xae0c5802a8473))) (q (q (w 0x263c3e0824117fd 0xeb420d80b28563 0x23a40ba83d906b2 0x15fc28c87ed0982) (w 0x31cc26d86eb0562 0x1abc25484eb01f2 0x66c0bd813908f6 0x1244076807d0262)) (q (w 0x1f2a0bac4f50032 0x1f409c817508fe 0x12a427a84db0922 0x15d20bac2390032) (w 0x23a44dc835903b6 0x19141f984f101f2 0x124211cc4a90d5e 0x27ac42542b189ea)))) (q (q (q (w 0x84a165c841131e 0xd640ed86fd0ba6 0xf3416588e91372 0x9c405985290982) (w 0x133c076847b1336 0xf4258849104c2 0x13cc4c086af1602 0xf3c07c80190952)) (q (w 0x344259403d82ea 0xf64f1803c8167 0x12440b781c910f5 0x6438686af09ea) (w 0x5be01e805d007a 0x254c00680eb01bd 0x1aac0f683190ec2 0x2c044c080f681bf))) (q (q (w 0x12a435784f31622 0x37c0b780130d56 0x8ec00cc019007a 0x29404a403d8026) (w 0x13fc207807f0336 0xf2c00e87a100a6 0x1f040c484f50a1e 0x6401e86af15be)) (q (w 0x13d4140401d8026 0x25c00c8701003a 0x50a00ec019043e 0x2104199803d830a) (w 0x3182029c00507fa 0x26e41ac81db06fa 0x136c27580f905ee 0xad425486af09ea)))))))) (q (q (q (q (q (q (q (w 0x132c02980958472 0x6414a82a30c72 0x29404a8848814b 0x6400e82a30c72) (w 0x4c201bc037003b 0xf5403e808d0346 0x12dc00a800d16a6 0xc740778c7318de)) (q (w 0x1aac25484f509b6 0x6400e82950546 0xa641cc401d806e 0x7201bc3331002) (w 0x7fc4d7401d93c6 0x2dc1048441049a 0x1bcc36481b302d6 0x5040fa863f0356))) (q (q (w 0x1abc58084f30952 0x88a046c0130dfe 0x278c04640958026 0x6600c801d012a) (w 0x3200ec7290ebd 0x34cc098808d81da 0x4440608206812b 0x14e0298848814b)) (q (w 0xae01583630251 0x116c6ed80911131 0x8457284db0f96 0x12a4199802b1142) (w 0x142b48567002a 0x158c27a84cb00a6 0x1fc04740218032 0x5fc28c87a30f86)))) (q (q (q (w 0x2fec078817b0306 0x8442e8867090e 0x159c00a853909ea 0x158c02980050ad2) (w 0xaa010c4cb0032 0x11c050402b800a 0x642b180530056 0x125a015c4f50996)) (q (w 0x27d43e14053831e 0x1e8c154807f00a6 0x14e4015885d197e 0x159c2b480150042) (w 0x2122010c0190ac6 0xae00c85631272 0x1f0403f80f30749 0xac0c1817f0f42))) (q (q (w 0x2124429848709ea 0x159c2b485630952 0x962015c0210032 0x14e27a82ed01e6) (w 0x5ec049807f0129 0x2fec2c5408f89ea 0x6429c808f0af2 0x31bc22d826e8123)) (q (w 0x22843e58ddb067e 0x13d41e580530122 0x159c00a85630952 0x8401580190ad2) (w 0x14e009823a8057 0x11940b98be50171 0x13d41e5807f0336 0x15f42bc84711822))))) (q (q (q (q (w 0xa5415385390d5e 0x13d41e5808e8123 0x14e40298cbf0122 0x23e010802b0032) (w 0x23c00c8563012d 0x110a010c0210056 0x4440f683790ec2 0x158c254803b09ea)) (q (w 0xe04052402b8032 0xfc2015c0210056 0x1abc183868f09ea 0x159c00a85350952) (w 0x4540f580190ad2 0xc4c108403b8042 0x8401d808f8026 0x2e3c3e1403b8056))) (q (q (w 0x13d452c4091806e 0x108c29c809102f6 0x642b48567002a 0x132c01082ef07fa) (w 0x84047803b077a 0x11c105403b8056 0x158c35784cb09ea 0x158c01d885d0032)) (q (w 0xee01580210032 0xac01d810d011d 0x3bc63740218042 0xae35584a909ea) (w 0x15a42b380150042 0x5fc3e140198032 0x11ac2f24021830a 0x6bc4a386a109e2)))) (q (q (q (w 0xfcc359811103da 0x12243b082608077 0x1002023c2a303da 0x8240ec404f809e) (w 0x17e411583fc811f 0x51437340918bfa 0xff404c409386ea 0x25e0488098812b)) (q (w 0x1f3a023c013008d 0x67420340a181d2 0x79433384e8814b 0x22403d8a210176) (w 0xa9c0ca848d1b7a 0x158414b407b8026 0x9b414740898aba 0x1d842ee83f3001a))) (q (q (w 0x167c0f6804303e6 0xdea021c4b90d6e 0x2de0098a370536 0x13dc1e580410821) (w 0x13dc382814a8173 0x14d429680148177 0xcac19e87448183 0x3c6009822c81bf)) (q (w 0x28da079c0131441 0x4c43840f78026 0x4560098416821b 0x2c52094c0130ed9) (w 0x4c5bb41418026 0x52e0098ddc8287 0x26420b5c0131c05 0x4c246416f8026)))))) (q (q (q (q (q (w 0x5d6009897e82e7 0xa820cac0130669 0x4c08f41ab8026 0x9e0098026823f) (w 0xc4a02cc01300b1 0x4c0cc41f58026 0x82e00982cc8333 0x7520d9c0130365)) (q (w 0x4c0a741d58026 0x86e009821a829f 0x5da10fc01309a1 0x37413040138026) (w 0x4b4222830e82ef 0x88e130888907ea 0x7e2115c3450421 0xa9c1db81ff1bc6))) (q (q (w 0x8c2116c705033e 0x52118c19f0e0a 0x2262b080890a5e 0x45608a810f18d1) (w 0x132204fc331013d 0x2c3436b42398d12 0x201a11dc6bd11de 0x25ea126c1bb037a)) (q (w 0x198c33088390c4e 0x9b6509815084b3 0xc3c00184b903b1 0xb84079834f03d2) (w 0x2dc1d941d9854a 0x99c02240b78e0e 0x1ad415181ed060e 0x23606e808c84cf)))) (q (q (q (w 0x1240f683db0bdd 0x714045830f042e 0x22e14e807f01da 0x2341308a2f061d) (w 0x9140a840ed81ba 0x67c67e81ff01da 0xa6c0a840ed89f2 0x153c09b8d5a82a3)) (q (w 0x5760d4815c826f 0x3540d4c10904c1 0x352122c1930cd2 0x2102137c19d00fe) (w 0x15c470a42719282 0x14ec2a0880c8503 0x5143fc8bac851f 0xf9c67d8a56852b))) (q (q (w 0xa661de835a852f 0x93a14ec51b0a25 0x1d6459c83ed0fc2 0x1d943b182590682) (w 0x782127c4030052 0x2ac2e5805100e2 0x19e426b8629166a 0x32d41c4865d0cc6)) (q (w 0x93c28f860f0576 0xc42028cb810806 0xadc402837102d2 0x1722055c6bd0656) (w 0xc0a09fc5c7027e 0x69c425416983ca 0x18240db81e1909a 0xccc25982dd0c0e))))) (q (q (q (q (w 0x114448142599082 0x153436687fd1236 0x9441f381e31906 0x12a4353821c84a3) (w 0x35940b680928543 0xdbc0b283928127 0x2140498d550646 0x258c1b28c3b07de)) (q (w 0x57c44b4093856a 0x211c00c885482cb 0x7cc350890082db 0xa9c274820f0072) (w 0x223a01cc1ed0546 0xffa0f9c8b30032 0x33fc44e420f88e2 0x6442d42b78bf2))) (q (q (w 0xe444b42bb90d2 0x228a01cc2a302de 0x1b4a0b7c88b0032 0x124c0bc42cb86b2) (w 0x224400c88b882f3 0x268c11b8910859b 0xb761de83c8846f 0xd946288909120d)) (q (w 0xcbc02f8cae85fb 0xccc35e82fc80bf 0x246c2b98b4a85fb 0x1af463f851b102e) (w 0x202c22b88c28623 0x109c33c867b0b9e 0x3fc66388330372 0xad4100823712f2)))) (q (q (q (w 0x8ea07fc33d07ce 0x1d8c1888d6102a6 0x320c477809d04a2 0xccc1f381e30a9a) (w 0x2f44213828082a7 0x6e61f38a5715ba 0xb5c100c2811bcd 0x346211bc3e7138e)) (q (w 0xf9c22985bd0402 0xef40dc8237017e 0x147c21683fe8503 0x53411d431188fa) (w 0xccc0f18c8304a2 0x3fc26b8832829b 0x1caa07fc3e7056a 0xf9c24a8e13096a))) (q (q (w 0x1be2128c7490ebe 0x172c311867f1c46 0x260a189c3e7150a 0x169416a415582aa) (w 0xd940a4898a863b 0x22ac00c888c8293 0x225400c88bc865f 0x1f5c00c87c8866b)) (q (w 0xd2628f892e868b 0x2d0204dc09b1979 0x18da18dc31b0c26 0xef404c434b8c12) (w 0x182405987e2869f 0xb7c13340b38666 0x56417c8467112a 0x89a1adc6b5050e))))))) (q (q (q (q (q (q (w 0x7e40ff436f877a 0xa9c38281ab19fa 0xdc60ea8c5883f3 0x234006892b0591) (w 0x7c425480f109b6 0x31c27b86a708f6 0x31e359859f032e 0x7fa164cacb0dc5)) (q (w 0xa9c3828cfd12c2 0x9ac2ac8cce86eb 0xddc1bdc8c71206 0xdbc4318a8703a6) (w 0x1acc0cb83750d7a 0x157404441978032 0x32044c47b0562 0x42c08782610272))) (q (q (w 0xdac31941398cd2 0x22441de821b112e 0x86e1998895111e 0x270c267868b101d) (w 0x18e439b84f9002a 0x89c44b88cf0d5a 0x86c42389a301a2 0x223c15183bd0666)) (q (w 0x4ec123421b912a 0xa9c382804103fe 0x86c0af885b0277 0x57e13f888f112a) (w 0x11c00c83bd0591 0x2140df83908437 0x1c0de8acb13ae 0xef41998d6712f2)))) (q (q (q (w 0x6fe15a8cd50032 0x86c166832f02da 0x2ec116421b808e 0x148205dc0470032) (w 0x12a4116c4f706ee 0x1acc05d8841048f 0x2ec15d42b1808e 0xcd210dc21b0562)) (q (w 0x16c69d42b185ba 0xf1c24842c994b2 0x214c1bb88c70a72 0xac4433819f0592) (w 0x57c27b821b066a 0xac616e81f28437 0x22c4158823110c1 0x86e0af821b0463))) (q (q (w 0x11c424836f02dd 0x1d9c125436f9136 0x23bc18e81550a3a 0xcfc3fa863701a6) (w 0xad444e83bd0a2a 0x5560b786bd03a6 0x2c9c27a84150989 0x5bc0aa824b8f96)) (q (w 0x217444d80471092 0x86c44c88a106de 0x3a4682404782be 0x146419084f90356) (w 0x2c7c5e987c91a72 0x1af4304834b13c2 0x1b4403e896682ab 0x55413f415f8cd2))))) (q (q (q (q (w 0x13e40594155911a 0xaaa10dc27f111a 0x86c42d893d03ee 0x11c13f8155112e) (w 0x1674111830082ab 0x4443b080a5035e 0x86e27b801903da 0x13dc10d819f0591)) (q (w 0x12a405c8d068437 0x2c7c3e085190642 0x212c0cf834b13c2 0x194c10d84f71082) (w 0xb7435982470d7a 0x32111c04702aa 0x19a4085810f0082 0x67c27b834b0f9e))) (q (q (w 0xb7411188a510c2 0x6fa087c155008e 0x7cc10d816d059a 0x2b6409541bf8ca6) (w 0x67c27b80b90082 0xcbc0df82bb0173 0x55400c8047021e 0xfd424e876e821f)) (q (w 0x1a84130827708ea 0x6bc3b083010566 0x194c0f681110076 0x24c42441bf8032) (w 0x22740aa8047037e 0x6fe087816f1136 0x22741de84210495 0xfd40e2800c8437)))) (q (q (q (w 0x98414d8475061e 0x1d840a586a104ee 0x44401d81af1516 0x217201dc01903da) (w 0x5bc44c81bf0436 0x11e0238155021e 0x216c35381f103f1 0x123c2b28370821f)) (q (w 0x225c03386ff0297 0xd6c423810f044e 0xef444788950972 0x65c4204067808e) (w 0x43e2cf85a310ce 0x2a1c35e81d306f5 0x22d4429815586ee 0xd6c16e810f0176))) (q (q (w 0x2ee03380470b46 0xcd2087c23100cd 0x19c08780bb018e 0xb7c2ea4067808e) (w 0xa1c0ac8a270c92 0x167c25c86b503da 0x211c44880928177 0x194c44786dd0176)) (q (w 0x1f22049c04700ce 0x216c35381ab04ea 0x8bc00382fe818f 0x6dc01681a70c3e) (w 0x268c068892b12f2 0x13e42d183bd0666 0xbec423810f856a 0x223c0638093112e)))))) (q (q (q (q (q (w 0x19c32980471122 0x194c04480468127 0x2132063c09300ce 0x1f3c19f82a10066) (w 0x21840cf81390d7a 0x13dc02380c70562 0x2240f940c78126 0x19c3298093018e)) (q (w 0xbf40b74067808e 0x226c35982f91092 0x226033804704fe 0x22740b785a302a9) (w 0x226c35982f91092 0x24e033804704fe 0x3463481950ad9 0x13d425483cb0922))) (q (q (w 0x24c32986b308f6 0x6420a808910ba 0x19c13f816f1136 0x4341334047808e) (w 0x226556804680cf 0x24fc3f689351241 0x20bc03e80d50426 0x13e40f682670066)) (q (w 0x210203ec2a30062 0x1b74018807d0276 0x214c019886680fb 0x11c044803100fa) (w 0x11a03ec0471466 0x20c02340899466 0x984109407d80fa 0x7d4133803f0212)))) (q (q (q (w 0x10da049c2a303da 0x124c16c81d502f6 0x1ab431c8737002a 0x24c42a88cf0dfe) (w 0x40a063c4f90546 0xacc16382d504c2 0xe4c13e83590606 0x9bc3da81810732)) (q (w 0x214c356833303da 0x2b3427c80c7117a 0x31e023803100fa 0xc22084c0b31095) (w 0xccc05987ad0516 0x422059c4f904de 0x13e406380b3159a 0x7a059c0470062))) (q (q (w 0x210442a801f8e06 0x7dc45e40c78126 0x3f2084c86710a6 0xf842aa83ff07a6) (w 0x350c32e874500d2 0x122c54c82830512 0x217c43187a30c12 0x42427c803304de)) (q (w 0xc403e80b3018e 0x2a643d04069808e 0x1f8c076827d054a 0x9c381898f0482) (w 0x1a442088551096 0x1f427c80c70212 0x1a605980470062 0x23aa063c13b10d1))))) (q (q (q (q (w 0x18e439b89c30596 0xa8c06386ff0d5a 0x381c0b040c78996 0xe8c29882ed181e) (w 0x116c0cf833f0fae 0x132c45588bd10d2 0x3b601882ef09f2 0x1d1c12684230861)) (q (w 0xd641b981bb0406 0xcfc0d088eb12f2 0x9c38187d51506 0xef443388b51152) (w 0x2c8c0b1410985de 0x34e4298822901d2 0x116c190833f126a 0xeca086c4f910be))) (q (q (w 0x1c0c0cf81ff02a2 0x28541a187ac8277 0x23ac06989b906e6 0x1f8c1de87cd020a) (w 0x3440168b5b00fe 0x4ec19089a312f2 0x3b4084810d004e 0x13e40598069018e)) (q (w 0x1a6023803100fa 0x18ec06583150281 0xa1c0ac826700ce 0x19e27c847b0d4e) (w 0x210203ec08310a5 0x7c403381f91466 0x11c01880690d4e 0x22403e406785ba)))) (q (q (q (w 0x132c36e80670176 0x702033c04700d2 0x2152044c6ff0296 0x12e40498089159a) (w 0x2ee17d80ba8167 0x5ec0ce89e90731 0x1fc53687a0818f 0x6044fd40cb80d6)) (q (w 0x32c09840d38516 0x24ac4bb83cd018e 0x214c199825901a2 0x13e4353859f0972) (w 0x19c05980bb071e 0x11c26580690062 0xe3c2fd810e818f 0x1a403380c70166))) (q (q (w 0x21a2059c0470062 0x12e40f8808903f2 0x5dc09740898d4e 0x1942f040c78256) (w 0x32740f0406583de 0x9a44958b5b03fa 0x1ab40638065011a 0x210442a819f0276)) (q (w 0x13e42cf84b90b46 0x19c05980890176 0x11c26580690062 0xb46df80e28197) (w 0x25e44d1836d06e6 0x219c19f848b11d6 0x67c69c87a310c6 0x14543e140e3833a))))))))) (q (q (q (q (q (q (q (q (w 0x9a2076c0d101d2 0x3e403289b903b6 0x21a435680ed0256 0x42627c859f0972) (w 0x19410986ad007d 0x196046811b03de 0x1ab42b280c50449 0x22f453687b6818b)) (q (w 0x130c2948015018a 0x98403f83cd095a 0x24ac5ad897700d6 0x424063801700ca) (w 0x22405d80cb01c6 0x1a9c27c80670166 0x168c02380310996 0x196034859f0972))) (q (q (w 0x21c033c23d01f9 0x1f3a034c3bd1c02 0x200443e8069048a 0x60422786ed16aa) (w 0x22b4426826f0f5e 0x2294023803109f2 0x154027406980ca 0x6f41858007142a)) (q (w 0x268c083835119aa 0x1a415a806112f2 0x13e445683bd114a 0x11c03283330062) (w 0x19f40b88caa800f 0x23443988783094e 0x34c227880110fa 0x22b413787af0302)))) (q (q (q (w 0x1c2d1833309f2 0x1e02380650062 0x1940038acd1099 0x29b43d74007808e) (w 0x322c035807f079a 0x116c06888a516b6 0x4ec45883211346 0xad451988b3003e)) (q (w 0x1c4308033109a 0x11c018806509f2 0x7e1fe834e800f 0x13e088805b0259) (w 0x24c19a83bd0369 0x1ddc046804e80ab 0x1540b6405b89ea 0x16fc00383fd003e))) (q (q (w 0x6141de8036803f 0x17ec0c2854511b6 0x7c2df8007006f 0x1fc4003401f871e) (w 0x16fc388800680ab 0x94c0034061803e 0x7c2df8061059a 0xb5422982d680c3)) (q (w 0x13d425480c280cb 0x97c3738539137a 0x24403283230292 0x27c02f8963010a) (w 0x16fc00388e901f2 0x7c1b286dd056a 0x1c0308c8700c2 0xaf200fc01f0b7e))))) (q (q (q (q (w 0x6415182a7051a 0xcbc3048165066a 0x346430381b7034e 0x51c291833f055e) (w 0x16fc003801f0576 0x32427a813880bf 0x17c1a240618322 0x17e00f82bb00c2)) (q (w 0x1a603f82a5042d 0x49c18780f91b2d 0x1a044c07f054a 0xef4194409f8532) (w 0x291c5ee40b3800e 0xad416b82d5005a 0x2ee00380810a8a 0x2ce2df80b300bd))) (q (q (w 0x4144758ddf1371 0x218c05980010187 0x17c05d832b067a 0x1012059c5bf003e) (w 0x3160c8819b0a8a 0xad42a28a470185 0x2ec195833d000e 0x75a05dc5bf00be)) (q (w 0x2ec45c87d100a6 0x1c02f80810166 0x44417405f8b7e 0x15dc0748519024e) (w 0x1e8c0bd802100fe 0x121c2a2871317f6 0x21a442081f510ce 0x1c00f805f0ade)))) (q (q (q (w 0x14c42a40218b7e 0x9b417040b38126 0x32fc4ee87a10a32 0x644265811f10a6) (w 0x2ee2df80070a8a 0x2ec05bc0b710a9 0x15bc07481910166 0x842df800700be)) (q (w 0x1f0408f87d68177 0x76454881268187 0x151465f87a100fe 0x1c265811f0706) (w 0x32e0c880e90b7e 0x32c42a870701ed 0x2cc05d80f3016a 0x16fc003856f0322))) (q (q (w 0x234a059c02100be 0xa9c42a8a3108e2 0x16fc00380930546 0x148c5ab88528127) (w 0xfda05ac5bf000e 0x24c05a811f1bee 0x8405980c30a46 0x16fc00384cb00be)) (q (w 0x225c021803a8043 0x5b415d80130072 0x4e00f805f0042 0xb3c42040219466) (w 0x16fc00380130a86 0x4a01cc01f0042 0xa9c2df800714d6 0x19d201dc0390322)))))) (q (q (q (q (q (w 0x11a422e827b073e 0x18f40f485df1a2e 0x1f0401d80f3041a 0xa9c15180210996) (w 0x6a41b0403b8072 0xe4153803b04ce 0xe4167807c8073 0x16fc00380130a86)) (q (w 0x1c0098bf90042 0x236400340218b7e 0x4e201cc0130b7e 0x16c420403b8322) (w 0x484274404390b6 0x16e0f682a304ce 0x1c1c5fd81730521 0x6440af805b112a))) (q (q (w 0x211c4de8bf90f92 0x1b742df80070ade 0x8401c80430026 0xec3e0405b803e) (w 0x234027803b97f2 0x1c02d84f50796 0xe402180130b7e 0x2182009c01f0042)) (q (w 0x1e8a00fc01300aa 0x86035807f1b46 0x7c01cc5451a69 0x5142288264803f) (w 0xad40ee825d0ff2 0x1e3c65a86348087 0x1d2450684d71792 0x41447585550a9e)))) (q (q (q (w 0x17ec07f83bd0342 0xf9c6f083e70086 0x22c200fc01f000e 0x20404f87cf00a6) (w 0x7c01c80131166 0xb407f85828073 0x2c744bc830d017a 0xa6c190835704c2)) (q (w 0x66467e83b316b6 0x23a453d835901a2 0x13e406380f9077a 0x1c13f8017033e) (w 0x5e177801f0072 0x5c0f9839b10b5 0x36fc19d401f8026 0x120c2a4810105e2))) (q (q (w 0x121c012853f052a 0x1f240bd893d17f6 0xe3c03081650192 0x5c44881f3003e) (w 0x1e8a00bc013077a 0x295c65f80f91b5e 0x4c43080e90a8a 0x2b7433c873a803f)) (q (w 0xc445e886d91186 0x7c3e189350a46 0xf9c43183bd0042 0x31a00fc01310c2) (w 0xc3a010c0d50352 0x3440db830b1706 0x95a012c2d705aa 0xb6a016c261023a))))) (q (q (q (q (w 0x3442f781b30206 0xc040968045070a 0x3d201cc6b10026 0x3e408c8a570fc6) (w 0x10e2cd8bb3077a 0x10c18382b30071 0x168c54f81db005a 0x29ca016c0210d62)) (q (w 0x9840918401095a 0x122c5c0403980d6 0x8241218867079a 0xc1c022830f0d42) (w 0xde40e380dd071a 0x2104358821f025a 0x73422c40438d4e 0xe4021882f0232))) (q (q (w 0x24d4016885f0d4e 0x9bc3d18021127e 0xf9c00f827f09f2 0x4c43088691082) (w 0xf4003401f802e 0xccc00983bd115a 0x81400e80d6805b 0x605f8001009a)) (q (w 0xa0403282010135 0x6e418882370002 0x7a000c3bd07ce 0x83c2cc401d806e) (w 0x8a40c98531079a 0xd74033403789f2 0x1f04700891d10fa 0x215442986ff006e)))) (q (q (q (w 0x1a0c6744037877a 0x9f41ac80250602 0x840bd89fb0726 0x2ecc0ed825f006e) (w 0x2b40578857153e 0xf9c27c83330b36 0x1e4c44280a8804b 0xf341ed83d707fe)) (q (w 0x8a40c9853101c2 0x94201bc6a709f2 0x9545e888010a4a 0x39c067817d16aa) (w 0xccc1de8369123a 0x215442580370f82 0xde2fd802507ce 0x33c2aa86350999))) (q (q (w 0x112c19983bd01ce 0x102413587390f12 0xdc010817b1002 0x17ec27c83e7004a) (w 0x7ec0468238804b 0x129a01bc6b10dea 0x188c09f86790b36 0x74012827e8073)) (q (w 0x7600b801f005a 0x7e02988870f81 0xa7424383e500a1 0x213c1de801f10a6) (w 0x7e009884d07ce 0x14e45e8851904e5 0x90407c8a5715ba 0x67c27c8027018e))))))) (q (q (q (q (q (q (w 0x213442a801f04fe 0x7e00e80170026 0x963e781890f5d 0xe0443981db0625) (w 0x3e414b40278e02 0x1c046688025004e 0xa9c009838100a6 0x3e423687b6804f)) (q (w 0x3a44de8a57197e 0x22cc00e803304fe 0xa3c45540438026 0xc445e882091186) (w 0xaf4291833f00d2 0xf9c32983bd0fae 0x10a026c0131166 0x9c01f804d0322))) (q (q (w 0x7400f803304fe 0x229400d87ce804f 0x2fec1df87af02fe 0x4c07c85450e26) (w 0x644012401b8046 0x6c10f81270116 0x2340eb80131162 0x10d412d800d04c2)) (q (w 0x188c42184dc8037 0x2b7450685390cfe 0x42011c3e714ae 0x3e401140118956) (w 0x74200dc01b0702 0x71410b85ef07b6 0x87c6db868f0536 0x984006801b124a)))) (q (q (q (w 0x10d412d8381011a 0x2dc3eb401b8026 0xc440bd82af0642 0x26a412785a70c1e) (w 0xf9c14e848707ca 0x75c00d88b3117a 0x5c00983bd004e 0x7400f803304fe)) (q (w 0x22441de803c8037 0xda00ec3330036 0xe427c86f90b02 0xcd446886ff0f06) (w 0xe641ac828b050a 0x5ec3768b550726 0x13e413780210f52 0x225c199801d1116))) (q (q (w 0x7cc00b88471122 0x6c42d80130036 0x461528010803b 0xf6c024864b02b9) (w 0x2b4110401f839a 0x2e243048b391a86 0x146400f832f0b36 0x1ea40c1864f090a)) (q (w 0x7dc44883bd0022 0x98421a8791011a 0x121c329889704b6 0x59400b8847006a) (w 0x6c0f9801d071e 0x14e40a140118026 0x2c40e683db0f32 0x181c28489dd0116))))) (q (q (q (q (w 0xabc29187a9065e 0x443e4818905e6 0x98421a879103ee 0x121c329889704b6) (w 0x59400b8847006a 0x4c00d801d071e 0x210454382f48023 0x246a00bccff10c2)) (q (w 0x40f186151906 0xccc0168bd3168a 0x17ec2c680a7002e 0x4c1de854312b2) (w 0xc92000c0110d7a 0x213c1568153029a 0x1c13883331466 0x600883bd0002))) (q (q (w 0x22dc39c8c830e85 0x23f41f3862f0a9a 0x150c519884d109e 0x31a00bc013077a) (w 0x9fc0cf84f90cb2 0x40088017000e 0x4c01688608003 0x78c6b9844a800f)) (q (w 0x155c2a688ef0a3a 0xef44318d3907ce 0x840c9893505de 0x2f7c13f8aad09f2) (w 0x1e0008011000e 0x7941f08d59022d 0x146428d80f3094a 0x22c4153832d075e)))) (q (q (q (w 0x31405087cf0106 0xd641318bcf014e 0x1af41de834d11fa 0x3ca00bc0130a86) (w 0x6e14f830103ca 0xcc13f8bdf002d 0x60008011000e 0x40088891069d)) (q (w 0x840bd8ab6800f 0xccc003888b09f2 0x44447839b108e 0x42003c0010026) (w 0x2734063401791b2 0x5c445893d09f2 0xad400080070022 0x1b4428c807a802f))) (q (q (w 0x2254152801b065a 0x2d7464487a906b2 0x1f240c889bd197e 0x223c00886dd179e) (w 0x5c42380350026 0x6000800710b6 0x1b405582350e91 0x1af41de836b156e)) (q (w 0xe6c45940078666 0x64265816d0576 0x2364008c0130002 0x132c1de80971082) (w 0x24d200bc0110002 0x1a1c261821d0a62 0x13d411686bd01da 0x6e420885d0952)))))) (q (q (q (q (q (w 0x10bc1b580071189 0x2741998bd311de 0x132c04880470d7a 0x400b801b0002) (w 0x66c04440078022 0x18401f808d057a 0x6426584f50796 0x4646c80070002)) (q (w 0x1a144a7876901bd 0x15442fc85c301f6 0x260c17b80850ab2 0xef41bb88c71206) (w 0x1af415a84ef0996 0x426580470002 0x5c05c816e802f 0x400c84cb0022))) (q (q (w 0x13d401d4011800e 0x640088855000e 0x42c1e040178002 0x67c1e58041018e) (w 0x5c42484f7000e 0x1d2003c0010022 0xf740d182930b62 0xd4c25f80e90716)) (q (w 0x5ac022868f058a 0x4940f58a251452 0x278c610837918d2 0x12a40638211040e) (w 0x64009856f09ea 0x400381110d6e 0x114508808e8023 0xf8c4508017861e)))) (q (q (q (w 0x364567827d03d6 0x25cc1b587ab01ca 0x24fc0c9818f025a 0x132c0af817b024a) (w 0x44435b80130032 0x6e0088001000e 0x3c0f5801707c5 0x1c08886b70032)) (q (w 0x13d400d400f8002 0x1e943e540178002 0xb140d9401b90ba 0x40f5800f035e) (w 0x40098211000e 0x1ec4130400f800e 0x1c08886b70026 0x6c007801d8002))) (q (q (w 0x1f52007c011002e 0x1e944b987970516 0x7c18f8866803f 0x7469d817b001e) (w 0x11c0038111014a 0x5c00d80010996 0x5c00d84f70022 0x922007c0110002)) (q (w 0x34ec096817b01a2 0x400381110d6e 0x13dc0c9815e802f 0x4265801102de) (w 0x13d400b4011800e 0x400382c704c2 0x13dc05240178662 0x32cc0c3816f0f6e))))) (q (q (q (q (w 0x5c18283590726 0xaec00883450662 0x1adc00c84cb001e 0x3e00080070222) (w 0x1c00080130455 0x600084f5001e 0x33416c81670029 0x13e40ce84990dfe)) (q (w 0x215c64187fc800f 0x12dc1cb8114801f 0x12a427a80ef0396 0x12f2008c0010942) (w 0x141c64f40138222 0xe5c1698015001a 0x4427a800b0942 0x4099401181de))) (q (q (w 0x72c3548010802b 0x46000802b0002 0x73c1aa4017802a 0x6e000820900b2) (w 0x1dc18780630259 0xd541ed823f001a 0x6ac16988f30582 0x13e417189d905d2)) (q (w 0x40e586a901de 0x5e5198016803b 0x12e40d383670b71 0x7e00081cb0d52) (w 0x22c45318a8315fd 0x7c4d98397117a 0xb8c43d82c10036 0x4cc07781cb128a)))) (q (q (q (w 0x86000801100ba 0xc44201806f0681 0xf9c1f28b8100e2 0x8e24382ef000a) (w 0xa74011800910c1 0x142d18b1d0042 0x9fc190813305de 0x6c00f8011003a)) (q (w 0xb8c02e887b0582 0x407781cb128a 0xb8c160801b0e1a 0x72c00e887b128a) (w 0x402e80ef002e 0x128c28e81368013 0x8600082d2802f 0x146c39f844b0949))) (q (q (w 0x1a442c682b70692 0x150c67f80a70af2 0xd02011c6bd0ade 0x100c5c083110052) (w 0x121c1f2829d07ce 0x213c00f8853109a 0x9fc16083210036 0x27c443d82e3128a)) (q (w 0x168c077805d003a 0x541de80010396 0x2abc49040118022 0x41bf816d119a) (w 0x1adc0778012802b 0x2400840138002 0x402e885a8013 0x6e00082e48023)))))))) (q (q (q (q (q (q (w 0xb8a00ec00105d1 0x406d401f8002 0x9e00080ea804b 0x1aaa014c0010585) (w 0x415f402b8002 0xce00082c0805b 0x237a01ac001122d 0x448640378002)) (q (w 0xee00084e28073 0x117a01ec0010251 0x443d40418002 0x116000871e8087) (w 0x164a005c0010015 0x43a640478002 0x136000891e8093 0x3ba027c0011261))) (q (q (w 0x44f640518002 0x15600089f080a7 0x26c202cc0010851 0x402e405b8002) (w 0x17e00082b880bb 0x722030c0010145 0x403c40638002 0x19e00081c280cb)) (q (w 0x9e2034c0010269 0x4017406b8002 0x1be00082e6805f 0xc6203ac0010359) (w 0x40a740778002 0x1ee000813c80f3 0xdfa03ec0010729 0xcc07840018002)))) (q (q (q (w 0xc6018816e8103 0x14c034815b0261 0x144254802b16fe 0x14e004800b09ea) (w 0x20e005851912dd 0x14c04187dd0f85 0x262041c00b0a32 0x14041885b1122)) (q (w 0x226c1f98ab08107 0x184c3e583270182 0x2b9459b83ab0a72 0xd9435e88c51312) (w 0x2444c800b0a32 0x20c424888b10ba 0x104006400b800a 0x252020c02b009a))) (q (q (w 0x72041c3bd05de 0x76015802700c6 0x13a013c0830015 0x7400680250226) (w 0x1adc015802d00ee 0x2c013888b004b 0x9c012885a804f 0x18c00f400b8016)) (q (w 0x7e0268051001a 0x1adc03b80790081 0x1740054027805a 0xbc040803c8017) (w 0x2a020c2a3041a 0x2f7c425404d9466 0x29c00740778012 0x166c462835f0bb2))))) (q (q (q (q (w 0xef403b86bd0a86 0x1ec035800c801f 0x212c030c0610d6a 0x1ae004802b114a) (w 0x1fc3d0818d0045 0x8a03bc84d0082 0x313a011c07700ca 0x1f3c01681ed0072)) (q (w 0x18442940778f82 0x14403b80231162 0x3c2a18c290056 0xb3c430400f877a) (w 0x150c007884117be 0x3e02e804d0016 0x150c0358da71095 0x121c0d840238012))) (q (q (w 0x69441180a71236 0x23f413185f9163e 0x1af42a18c9b118a 0x2c0118609077a) (w 0xa007c04d001e 0x17400740238526 0x3c168800a801f 0x11c66b87cc8017)) (q (w 0x2c44683650012 0x1e32007c00900fa 0xac254805100b6 0x2232023c00909ee) (w 0x241c7884b004a 0x9c42f404d801e 0x2234007884b009a 0x2ab403e400f8012)))) (q (q (q (w 0x8ea007c00f0012 0x335c2a8806d05d6 0x17e4462800b0ade 0x240c317831b1206) (w 0x1af41b283bd0936 0x13601581aa804f 0x2b943e780470f91 0x3c005804d004e)) (q (w 0x12a42798014801f 0x20b455b4015908e 0xe3c00a802500ca 0x3e007800b009a) (w 0x1a5c1598cad18d1 0x14402d806f1536 0x13dc1bb802b0952 0x4400486bd0016))) (q (q (w 0x4c4204015801e 0x4436e805d002a 0x46556800f801e 0x1ec037882f00b1) (w 0x1af45198001005a 0x2c02e84f900a2 0x1f0a000c00f0022 0x1e400f400b80ba)) (q (w 0x22640d581de801f 0x24197802b0e22 0x46004884b0002 0x24024806902ad) (w 0x2d943fc82328027 0x32040c282151a5e 0x166c0028bb306c6 0x4008816d059a)))))) (w 0x2b 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,127),(1,127555161342088),(2,1491011),(3,140203907621009),(4,229),(5,10469507100),(6,9798992004),(7,135252883726470),(8,12214632513),(9,134154915643540),(10,819711763540525121),(11,6107619357),(12,2089175),(13,134153036513444),(14,1458309),(15,1540230),(16,16375906451),(17,1044931331958644872),(20,1466515),(21,245),(22,1499315),(23,132506721820808),(24,15033417824),(25,1532083),(26,12215033910),(27,134153036554404),(28,9002875904114023432340),(29,1148555906574942356),(30,11946803357),(31,17047003262),(32,132506654580872),(33,1458340),(34,10335994003),(37,53332622712849),(38,1843357),(39,9076897068139576213652),(40,149),(41,1761437),(42,1499300),(45,1843419),(46,193),(47,15235252372),(49,1351813),(51,1417381),(56,463918595744129040),(57,972881433293889637),(58,1098983874812231744),(63,1187977),(67,55530504822801),(70,1220742),(120,12483674284),(178,963839597006733376),(180,1107989974220161199),(182,100064014549046),(183,123153758814294),(186,9445818460806795747517),(188,132506252427473),(196,6509797393),(213,16376406173),(243,11745419399),(245,12282290311),(246,15503646887),(247,15503515783),(249,126452293746774),(261,7047507517102942773384),(262,132506654728328),(266,6510305312),(267,127555161325704),(268,1769972931565568044),(327,2555860939762476932879918140325954),(337,16175145191),(340,16174686353),(358,8456593494),(410,131949851967574),(411,4169441595549603602487),(418,85770363387932),(419,135801968304254),(536,14942340133497879494722),(538,140200686051463),(543,12282159236),(675,53330676514871),(720,15436906723),(727,59380405968901),(767,6510207008),(904,53332152950839),(931,1819512527466643500),(954,262472305979671133941301526556),(958,55531914272813),(1007,34156065568773795127681028),(1009,972858890956611644),(1030,2555860939762476901350322098241602),(1064,1148522920622260288),(1082,56630687834167),(1115,10847149437785721061430),(1138,67624126308374),(1149,508962289740161053),(1172,9445881521099398504638),(1256,9224480056518695641235),(1323,56631157776406),(1338,140200551833772),(1367,819740898450972726),(1394,4362526749),(1403,62128917086216),(1450,4362559520),(1496,463926291318824992),(1497,6778798157),(1512,6174695484),(1533,62128917299232),(1575,1040435979809603750),(1627,423386197889835030),(1680,9076870068535266394247),(1690,56631157776439),(1707,98412129689655),(1748,864770299802665024),(1781,56631157809239),(1797,83019436843090)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2719865 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x6ac012cae50689 0x5bc013c0010056 0x56000816d002a 0x11e406828f1bd5) (w 0x2032024c8750029 0x6142ff821517f6 0xc45d980010a8a 0xac2cd80050356)) (q (w 0x1660008011002a 0x2ecc39c8431116d 0x1df410c874707ce 0x5f45d8839916aa) (w 0x213c02c87c1155e 0x442cd80050092 0xec4e84011802a 0xd1c0274015801a))) (q (q (w 0x740288055087e 0xe3c000802d0056 0x5a2008c0110093 0x13e358802d070e) (w 0x1ac4015808d0029 0x19c1058036802b 0xc1c181805714ea 0x7401e801503d6)) (q (w 0x13c358802d0056 0x40298024802b 0x960008855112e 0x401f8d570085) (w 0x960008855004a 0x18e400f805f1a41 0x151c19a83210546 0x14435682cd066e)))) (q (q (q (w 0x7cc01380310002 0x640028011108e 0x1c4400fc001004a 0x1b5c3098774804f) (w 0x23942aa854f0db2 0xc840828363196e 0x13400987cd0fa2 0x144013803109f2)) (q (w 0x2400f802b000a 0x1fc02040278002 0x12c5fd87a110a6 0x1340188545030a) (w 0x44013884d0f82 0x2b9400fc001003e 0x18e41548670804f 0x214c23886070546))) (q (q (w 0x23ec2bf86db0f42 0xce4291818b0312 0x24a201bc0091096 0x1bfc151817902ea) (w 0x16c00987e310a6 0xec01b803109f2 0x9c425884d006a 0xe3c00f81470672)) (q (w 0x4012802b0022 0x5d400940118012 0x18e437f81790dea 0x14401586ad0546) (w 0x4200fc05b09f2 0x15c10540118092 0xac010801b001a 0x79c011401b805a))))) (q (q (q (q (w 0x19c03180f1001a 0x21a2010c0330052 0x8e000801100ba 0x10403f85451b51) (w 0xa3c69a40258022 0x94430859b1766 0x217c433801902ca 0x1400480010022)) (q (w 0x9601180111082 0x1c45d98473008d 0x382a013c0010b36 0x1bf45e880450a72) (w 0x3401c8321062e 0x7bc031802100ea 0xbc001821701e2 0x83415186ad0c72))) (q (q (w 0x1fc01d802710c2 0x640b2802b00a2 0xaa43e1852310be 0x2400888670f46) (w 0x943e181890002 0x4401180051082 0x16bc57b400380ba 0x218c30487df07a6)) (q (w 0x6442d884110be 0x8c00180090022 0x155452b400380ba 0x41400b8861101a) (w 0xec3d1801f010e 0x144003804d0016 0x2174433884110be 0x8c00c8165000a)))) (q (q (w 0x17400480010022 0x1cc00940018006 0x217c015805109f2 0x4001801110ba) (w 0x6a000c05d0012 0x313c183885100ce 0x74358801103da 0x10d40074003805a)) (w 0x1ac400185a1002a 0x480230002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h15 h20 h28 h36 h44 h52 h58 h59 h60 h62 h64 h76 h79 h92 h106
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u126 := (R u62 Z3158 62)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2719865 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4006,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1021,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z190 u100 100),Z4094,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1191,(R u36 Z2024 36),(R u57 Z2927 57)⟩,⟨(R u15 Z529 15),(R Z1388 u92 92),(R u37 Z2287 37),Z3299⟩,⟨(R u15 Z785 15),Z1586,Z2465,Z3773⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4028 u20 20),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1064 85),(R u101 (R Z1904 u69 69) 101),(R Z2804 u126 126)⟩,⟨⟨Z336,Z4137,Z336,Z336⟩,Z1222,Z2064,(R u121 Z2943 121)⟩,⟨(R u76 Z600 76),Z1500,Z2344,Z3352⟩,⟨Z823,Z1640,Z2537,Z3902⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4050,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1105 85),(R u101 Z1939 101),Z2841⟩,⟨(R u1 Z415 1),(R u121 Z1268 121),(R u106 Z2165 106),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R (R Z666 u69 69) u79 79),(R u62 Z1520 62),Z2387,Z3517⟩,⟨(R Z906 u20 20),(R u37 (R u1 Z1677 1) 37),Z2606,Z3945⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4072,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1143 21),(R u101 Z1987 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u106 Z492 106),Z1322,Z2207,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z720,Z1558,Z2413,Z3661⟩,⟨(R Z957 u20 20),(R u36 Z1770 36),Z2644,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4010,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1031,(R u37 Z1875 37),(R u62 Z2764 62)⟩,⟨⟨Z284,Z4102,Z284,Z284⟩,Z1198,(R u36 Z2029 36),(R u121 Z2931 121)⟩,⟨(R u76 Z541 76),(R Z1392 u92 92),(R u101 Z2307 101),(R (R Z3312 u124 124) u126 126)⟩,⟨Z792,(R Z1600 u79 79),Z2471,Z3820⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4034,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1069 85),(R u37 Z1908 37),Z2813⟩,⟨⟨Z363,Z4144,Z363,Z363⟩,Z1227,(R u121 (R u106 Z2093 106) 121),(R u121 Z2981 121)⟩,⟨(R u76 Z613 76),Z1506,(R u106 Z2356 106),Z3420⟩,⟨(R u21 (R u1 Z842 1) 21),Z1647,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3908⟩⟩,⟨⟨⟨Z87,Z4056,Z87,Z87⟩,(R u85 Z1109 85),Z1958,Z2851⟩,⟨(R u65 Z443 65),(R u121 Z1280 121),(R u106 Z2169 106),(R u121 Z3144 121)⟩,⟨Z674,Z1532,(R u15 Z2391 15),Z3525⟩,⟨Z923,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3951⟩⟩,⟨⟨⟨Z139,Z4078,Z139,Z139⟩,(R u85 Z1157 85),(R u101 Z1997 101),Z2903⟩,⟨(R u106 (R u76 Z498 76) 106),(R Z1338 u92 92),Z2218,Z3239⟩,⟨(R u15 Z728 15),Z1562,Z2425,Z3668⟩,⟨Z969,(R u36 Z1774 36),Z2677,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4018 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1038,(R u101 Z1890 101),(R u62 Z2768 62)⟩,⟨⟨(R Z296 u69 69),Z4127,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1213,Z2046,(R u121 Z2935 121)⟩,⟨(R u76 Z548 76),(R Z1470 u157 157),(R u101 Z2317 101),Z3318⟩,⟨(R u76 Z815 76),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2483,Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4040,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1077 21),(R Z1931 u166 166),Z2824⟩,⟨⟨Z400,Z4150,Z400,Z400⟩,Z1232,(R u121 Z2106 121),(R u121 Z3038 121)⟩,⟨(R (R u76 Z617 76) u92 92),Z1512,(R u106 Z2368 106),Z3491⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1654 u92 92),Z2583,Z3912⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4060,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1129,(R u37 Z1969 37),Z2858⟩,⟨Z459,Z1294,Z2185,(R u62 Z3168 62)⟩,⟨Z687,Z1543,(R u15 Z2398 15),Z3550⟩,⟨Z928,(R u36 Z1725 36),Z2625,Z3955⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4086,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u85 Z1167 85),Z2011,Z2908⟩,⟨Z502,Z1353,Z2222,Z3257⟩,⟨(R u15 Z736 15),(R u15 Z1569 15),Z2437,Z3703⟩,⟨Z980,Z1785,(R (R Z2697 u100 100) u124 124),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4024 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1895 101),Z2791⟩,⟨⟨(R u15 Z305 15),Z4133,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1217,Z2057,(R u121 Z2939 121)⟩,⟨(R u76 Z592 76),(R u85 Z1482 85),Z2329,Z3323⟩,⟨Z819,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2487,Z3898⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4044,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1083 21),(R u101 Z1935 101),Z2837⟩,⟨⟨Z404,Z4160,Z404,Z404⟩,(R u57 Z1245 57),(R u106 Z2155 106),(R Z3050 u124 124)⟩,⟨(R Z643 u5 5),(R u62 Z1516 62),Z2382,Z3500⟩,⟨Z900,(R Z1658 u92 92),Z2591,Z3941⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4066,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1133 21),(R u37 Z1974 37),Z2869⟩,⟨(R u76 Z486 76),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z707,Z1553,(R u15 Z2402 15),Z3635⟩,⟨Z934,(R u106 Z1756 106),Z2639,(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4090,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1171 85),Z2019,(R u57 Z2923 57)⟩,⟨Z512,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u106 (R u76 Z2262 76) 106),Z3261⟩,⟨(R (R u15 Z749 15) u143 143),(R u15 Z1573 15),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3749⟩,⟨Z988,(R Z1813 u100 100),(R u37 (R u21 Z2716 21) 37),Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4007,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1022,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z247,Z4095,Z247,Z247⟩,Z1192,Z2025,(R u57 Z2928 57)⟩,⟨(R u15 Z530 15),(R Z1389 u92 92),(R u37 Z2291 37),Z3300⟩,⟨(R u15 Z786 15),Z1588,Z2468,Z3810⟩⟩,⟨⟨⟨Z35,(R Z4029 u20 20),Z35,Z35⟩,(R u85 Z1065 85),Z1905,Z2806⟩,⟨⟨Z345,Z4140,Z345,Z345⟩,Z1223,(R u57 Z2076 57),(R u121 Z2944 121)⟩,⟨(R u76 Z602 76),Z1501,(R u62 Z2345 62),Z3384⟩,⟨(R Z827 u79 79),Z1641,Z2541,Z3903⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4051,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1106 85),(R u101 Z1940 101),Z2842⟩,⟨(R u65 Z434 65),(R u121 Z1271 121),(R u106 Z2166 106),(R u57 Z3117 57)⟩,⟨(R (R Z668 u69 69) u79 79),Z1521,Z2388,Z3519⟩,⟨Z920,(R u37 (R u1 Z1678 1) 37),Z2607,Z3946⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4073,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1144 21),(R u101 Z1988 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u106 Z495 106),(R Z1335 u92 92),Z2211,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z723,(R u15 Z1559 15),Z2414,Z3663⟩,⟨(R Z959 u20 20),(R u36 Z1771 36),Z2645,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4015,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1034,(R u37 Z1878 37),Z2765⟩,⟨⟨Z285,Z4124,Z285,Z285⟩,Z1202,(R u36 Z2030 36),(R u121 Z2932 121)⟩,⟨(R u76 Z542 76),Z1393,(R u101 Z2310 101),(R (R Z3313 u124 124) u126 126)⟩,⟨Z793,(R Z1603 u79 79),Z2475,Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4035,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1073 85),(R u37 Z1910 37),Z2814⟩,⟨⟨Z370,Z4147,Z370,Z370⟩,Z1228,(R u121 (R u106 Z2096 106) 121),(R u121 (R u106 Z2982 106) 121)⟩,⟨(R (R u76 Z614 76) u92 92),(R u62 Z1507 62),Z2359,Z3447⟩,⟨(R u21 (R u1 Z847 1) 21),Z1648,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3909⟩⟩,⟨⟨⟨Z88,Z4057,Z88,Z88⟩,(R u85 Z1110 85),(R u37 Z1959 37),Z2852⟩,⟨(R u65 Z446 65),Z1282,Z2170,(R u121 Z3150 121)⟩,⟨Z675,Z1537,(R u15 Z2392 15),Z3545⟩,⟨Z924,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3952⟩⟩,⟨⟨⟨Z141,Z4083,Z141,Z141⟩,(R u85 Z1158 85),(R u101 Z1998 101),Z2904⟩,⟨(R u76 Z499 76),Z1339,Z2219,Z3242⟩,⟨(R u15 Z730 15),(R u15 Z1563 15),(R Z2430 u79 79),Z3670⟩,⟨Z970,(R u36 Z1775 36),Z2680,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4019 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1039 u92 92),(R u101 Z1891 101),(R u62 Z2770 62)⟩,⟨⟨(R Z297 u69 69),Z4128,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1214,Z2051,(R u121 Z2936 121)⟩,⟨Z554,(R u85 Z1475 85),(R u101 Z2320 101),Z3319⟩,⟨(R u76 Z816 76),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2484,Z3866⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4041,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u21 Z1078 21),(R u101 Z1932 101),Z2829⟩,⟨⟨Z401,Z4153,Z401,Z401⟩,Z1235,(R u121 Z2109 121),(R u121 Z3039 121)⟩,⟨Z618,(R u62 Z1513 62),Z2370,Z3493⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1655 u92 92),Z2588,Z3913⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4061,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1130 21),(R u37 Z1970 37),Z2859⟩,⟨Z465,Z1296,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u62 Z3178 62)⟩,⟨Z690,(R Z1548 u126 126),Z2399,Z3598⟩,⟨Z929,(R u36 Z1728 36),Z2626,Z3956⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4087,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1168 85),(R u36 Z2016 36),Z2909⟩,⟨(R u106 Z503 106),Z1358,(R u106 Z2250 106),Z3258⟩,⟨(R u15 Z743 15),(R u15 Z1570 15),Z2439,Z3704⟩,⟨Z982,Z1808,(R (R Z2699 u100 100) u124 124),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4025 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1060 85),(R u101 Z1896 101),Z2792⟩,⟨⟨(R u15 Z309 15),Z4134,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1219,(R Z2058 u100 100),(R u121 Z2940 121)⟩,⟨(R u76 Z593 76),(R u85 Z1487 85),(R u62 Z2332 62),Z3325⟩,⟨(R u76 Z820 76),Z1634,(R u57 Z2490 57),Z3899⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4045,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1085 21),(R u101 Z1936 101),Z2838⟩,⟨⟨Z405,Z4161,Z405,Z405⟩,(R u57 Z1248 57),(R u106 Z2158 106),Z3105⟩,⟨Z650,Z1517,Z2383,Z3501⟩,⟨Z901,Z1659,Z2592,Z3942⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4069,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1140 21),(R Z1983 u167 167),Z2875⟩,⟨(R u76 Z488 76),(R (R Z1313 u58 58) u154 154),Z2201,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z713,Z1554,Z2403,Z3637⟩,⟨Z936,(R u106 Z1758 106),Z2641,(R Z3982 u20 20)⟩⟩,⟨⟨⟨Z179,Z4091,Z179,Z179⟩,Z1180,Z2020,(R u57 Z2924 57)⟩,⟨(R u15 Z524 15),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2276,Z3262⟩,⟨Z777,Z1580,(R (R Z2459 u64 64) u176 176),Z3756⟩,⟨Z1016,(R Z1814 u100 100),(R u37 (R u21 Z2719 21) 37),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4008,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1027,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z258,Z4096,Z258,Z258⟩,Z1196,Z2026,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u15 Z531 15),(R Z1390 u92 92),(R Z2299 u173 173),Z3310⟩,⟨(R u15 Z787 15),Z1592,Z2469,Z3816⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4030 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1066 85),(R u37 Z1906 37),Z2811⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4141,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1225,(R u57 Z2080 57),(R u121 Z2945 121)⟩,⟨(R u76 Z609 76),Z1503,(R u62 Z2349 62),Z3412⟩,⟨Z830,Z1642,Z2548,Z3904⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4052,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1107 85),(R u101 Z1941 101),Z2849⟩,⟨(R u65 Z437 65),(R u121 Z1274 121),(R u106 Z2167 106),(R u57 Z3118 57)⟩,⟨(R (R Z670 u69 69) u79 79),Z1527,(R u15 Z2389 15),Z3521⟩,⟨Z921,(R u101 (R u65 Z1692 65) 101),Z2613,Z3947⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4074,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1154 u151 151),(R u101 Z1995 101),Z2888⟩,⟨(R u76 Z496 76),(R Z1336 u92 92),Z2214,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z725 15),Z1560,Z2416,Z3665⟩,⟨Z967,(R u36 Z1772 36),Z2646,Z3987⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4016,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1036 u92 92),(R u37 (R Z1888 u5 5) 37),Z2766⟩,⟨⟨Z287,Z4125,Z287,Z287⟩,(R Z1203 u20 20),Z2031,(R u121 Z2933 121)⟩,⟨(R u76 Z546 76),Z1447,(R u101 Z2311 101),(R (R Z3316 u124 124) u126 126)⟩,⟨Z797,(R Z1605 u79 79),Z2476,Z3824⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4036,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1911 37),Z2815⟩,⟨⟨Z372,Z4148,Z372,Z372⟩,Z1230,(R u121 (R u106 Z2100 106) 121),(R u121 Z3036 121)⟩,⟨(R (R u76 Z615 76) u92 92),(R u62 Z1510 62),(R u106 Z2362 106),Z3488⟩,⟨(R u21 (R u1 Z849 1) 21),Z1652,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3910⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4058,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1111 85),(R u37 Z1960 37),Z2855⟩,⟨(R u65 Z449 65),Z1288,Z2181,(R Z3155 u126 126)⟩,⟨Z683,Z1538,Z2394,Z3546⟩,⟨Z925,Z1712,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3953⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4084,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1159 85),(R u101 Z1999 101),Z2906⟩,⟨(R u106 (R u76 Z500 76) 106),(R Z1340 u92 92),Z2220,Z3247⟩,⟨(R u15 Z731 15),(R u15 Z1565 15),(R Z2432 u79 79),Z3697⟩,⟨Z971,Z1782,Z2686,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4020 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1040 u92 92),(R u101 Z1892 101),(R u62 Z2771 62)⟩,⟨⟨(R Z298 u69 69),Z4129,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1215,Z2052,(R u121 Z2937 121)⟩,⟨Z558,(R u85 Z1478 85),(R u101 Z2322 101),Z3321⟩,⟨Z817,(R (R Z1630 u64 64) u160 160),Z2485,Z3868⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4042,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1080 21),(R u101 Z1933 101),Z2830⟩,⟨⟨Z402,Z4154,Z402,Z402⟩,(R u57 Z1239 57),(R u106 Z2144 106),(R u121 Z3040 121)⟩,⟨(R u15 Z621 15),Z1514,(R u106 Z2373 106),Z3495⟩,⟨(R u85 (R u65 Z875 65) 85),Z1656,Z2589,Z3914⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4064,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1131 21),(R u37 Z1971 37),Z2862⟩,⟨Z476,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z692 u142 142),(R Z1550 u126 126),(R u15 Z2400 15),Z3613⟩,⟨Z930,(R Z1737 u42 42),Z2627,Z3957⟩⟩,⟨⟨⟨Z173,Z4088,Z173,Z173⟩,(R u85 Z1169 85),(R u36 Z2017 36),Z2910⟩,⟨(R u106 Z504 106),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u106 (R u76 Z2253 76) 106),Z3259⟩,⟨(R (R u15 Z745 15) u143 143),Z1571,Z2450,Z3742⟩,⟨Z984,Z1811,Z2700,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4026 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1061 85),(R u101 Z1898 101),Z2795⟩,⟨⟨(R Z323 u5 5),Z4135,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1220,(R Z2059 u100 100),(R u121 Z2941 121)⟩,⟨(R u76 Z596 76),(R u85 Z1490 85),(R u62 Z2339 62),Z3327⟩,⟨(R u76 Z821 76),Z1635,Z2511,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4046,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1103 85),(R u101 Z1937 101),Z2839⟩,⟨⟨Z406,Z4164,Z406,Z406⟩,(R u57 Z1251 57),(R u106 Z2160 106),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z654,(R u62 Z1518 62),Z2385,Z3505⟩,⟨Z903,(R u37 (R u1 Z1666 1) 37),Z2593,(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4070,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1141 21),(R u101 Z1985 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u106 (R u76 Z489 76) 106),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2204,Z3211⟩,⟨Z718,(R u15 Z1556 15),Z2409,Z3639⟩,⟨Z954,(R Z1761 u100 100),Z2642,Z3983⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4092,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1182,(R u36 Z2022 36),(R u57 Z2925 57)⟩,⟨(R u15 Z525 15),Z1381,(R u37 Z2278 37),Z3263⟩,⟨(R u15 Z780 15),Z1583,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3757⟩,⟨Z1018,(R Z1815 u100 100),(R u37 (R u21 Z2720 21) 37),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4009,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1028,(R u37 Z1873 37),Z2753⟩,⟨⟨Z262,Z4101,Z262,Z262⟩,Z1197,(R u36 Z2028 36),(R u121 Z2930 121)⟩,⟨Z532,(R Z1391 u92 92),(R u101 Z2304 101),(R (R Z3311 u124 124) u126 126)⟩,⟨Z791,Z1597,Z2470,Z3817⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4033 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1068 85),(R u37 Z1907 37),Z2812⟩,⟨⟨Z353,Z4143,Z353,Z353⟩,Z1226,(R Z2086 u42 42),(R u121 (R u106 Z2980 106) 121)⟩,⟨(R (R u76 Z612 76) u92 92),(R u62 Z1504 62),(R Z2351 u42 42),Z3417⟩,⟨(R u21 (R u1 Z836 1) 21),Z1646,Z2560,Z3905⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4055,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1108 85),Z1957,Z2850⟩,⟨(R u65 Z440 65),(R u121 Z1277 121),(R u106 Z2168 106),(R u121 Z3143 121)⟩,⟨Z671,Z1529,Z2390,Z3524⟩,⟨Z922,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3948⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4075,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1156 85),(R u101 Z1996 101),Z2902⟩,⟨(R u76 Z497 76),(R Z1337 u92 92),Z2217,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z727 15),(R u15 Z1561 15),Z2420,Z3666⟩,⟨Z968,(R u36 Z1773 36),Z2674,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4017 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1037 u92 92),(R u101 Z1889 101),(R u62 Z2767 62)⟩,⟨⟨Z288,Z4126,Z288,Z288⟩,(R Z1205 u20 20),Z2045,(R u121 Z2934 121)⟩,⟨(R u76 Z547 76),(R u21 Z1449 21),(R u101 Z2316 101),Z3317⟩,⟨(R u76 Z814 76),Z1606,Z2482,Z3825⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4037,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1076,(R u37 Z1913 37),Z2823⟩,⟨⟨(R Z375 u136 136),Z4149,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1231,(R u121 Z2102 121),(R u121 Z3037 121)⟩,⟨(R (R u76 Z616 76) u92 92),Z1511,(R u106 Z2366 106),Z3489⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1653 u92 92),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3911⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4059,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1112 85),(R u37 Z1961 37),Z2856⟩,⟨Z455,Z1293,Z2183,(R u62 Z3166 62)⟩,⟨Z684,Z1540,(R u15 Z2395 15),Z3547⟩,⟨Z927,(R u36 Z1724 36),(R (R Z2620 u59 59) u179 179),Z3954⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4085,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u85 Z1166 85),(R u101 Z2000 101),Z2907⟩,⟨(R u106 (R u76 Z501 76) 106),Z1341,Z2221,Z3255⟩,⟨(R u15 Z734 15),Z1566,Z2435,Z3701⟩,⟨Z972,Z1784,(R (R Z2694 u100 100) u124 124),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4021 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1041 u92 92),(R u101 Z1894 101),Z2776⟩,⟨⟨Z300,Z4132,Z300,Z300⟩,Z1216,Z2053,(R u121 Z2938 121)⟩,⟨(R Z564 u79 79),(R u85 Z1481 85),Z2325,Z3322⟩,⟨Z818,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2486,Z3896⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4043,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1081 21),(R u101 Z1934 101),Z2832⟩,⟨⟨Z403,Z4155,Z403,Z403⟩,(R u57 Z1242 57),(R u106 Z2154 106),(R u121 Z3041 121)⟩,⟨(R u15 Z622 15),(R u62 Z1515 62),(R Z2379 u126 126),Z3496⟩,⟨Z883,(R Z1657 u92 92),Z2590,Z3917⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4065,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1132 21),(R u37 Z1972 37),Z2863⟩,⟨(R (R Z481 u12 12) u42 42),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z699,(R Z1551 u126 126),(R u15 Z2401 15),Z3632⟩,⟨Z932,(R u106 Z1755 106),Z2630,Z3960⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4089,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1170 85),(R u36 Z2018 36),Z2911⟩,⟨(R u106 Z505 106),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u76 Z2256 76),Z3260⟩,⟨(R (R u15 Z748 15) u143 143),(R u15 Z1572 15),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3746⟩,⟨Z985,(R Z1812 u100 100),(R u37 (R u21 Z2710 21) 37),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4027 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1062 85),(R u101 Z1901 101),(R Z2803 u126 126)⟩,⟨⟨Z333,Z4136,Z333,Z333⟩,Z1221,(R Z2060 u100 100),(R u121 Z2942 121)⟩,⟨(R u76 Z598 76),(R u85 Z1493 85),(R u62 Z2343 62),Z3328⟩,⟨(R u76 Z822 76),Z1636,(R u121 Z2516 121),Z3901⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4049,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1104 85),(R u101 Z1938 101),Z2840⟩,⟨(R u1 Z408 1),(R u121 Z1265 121),(R u106 Z2164 106),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R (R Z665 u69 69) u79 79),(R u62 Z1519 62),(R u15 Z2386 15),Z3506⟩,⟨(R Z904 u20 20),(R u37 (R u1 Z1672 1) 37),Z2594,Z3944⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4071,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1142 21),(R u101 Z1986 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z491,Z1319,Z2205,Z3231⟩,⟨Z719,Z1557,Z2411,Z3641⟩,⟨Z956,Z1765,Z2643,Z3984⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4093,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1190,(R u36 Z2023 36),(R u57 Z2926 57)⟩,⟨Z528,Z1384,(R u37 Z2281 37),Z3298⟩,⟨(R u15 Z781 15),Z1584,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3769⟩,⟨Z1019,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u101 (R u85 Z2736 85) 101),Z4004⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
