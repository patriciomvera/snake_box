import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s2510434 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080930868) (lf 57349) (lf 57349)) (lf 16040468655) (lf 16174948559) (lf 140203907735727)) (node (node (lf 112161729937549) (lf 15301640259) (lf 112161729937549) (lf 112161729937549)) (lf 12953493673) (lf 15101272279) (lf 16443547829)) (node (node (lf 1476558856) (lf 139654083887216) (lf 1476558856) (lf 1476558856)) (lf 17114325167) (lf 12913288357932669026382) (lf 141304359002361)) (node (lf 8412526040113556504708) (lf 118761216049288) (lf 61029808136231) (lf 3211569))) (node (node (node (lf 1409359877) (lf 12080971828) (lf 1409359877) (lf 1409359877)) (lf 132503030849705) (lf 6107603027) (lf 508967238281003088)) (node (node (lf 7674638256168252850316) (lf 123159530176596) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 9224227824150620029082) (lf 14967087323) (lf 1153058410315284696)) (node (lf 12819112087) (lf 680003) (lf 17114587351) (lf 141303956250849)) (node (lf 11879653543) (lf 1679437) (lf 66528037642341) (lf 3211591))) (node (node (node (lf 1105927) (lf 12080144436) (lf 1105927) (lf 1105927)) (lf 12148170899) (lf 50583239688212) (lf 1153054011597390000)) (node (node (lf 172051) (lf 139652339056726) (lf 172051) (lf 172051)) (lf 8389107765) (lf 68725987057749) (lf 68727731888189)) (node (lf 6509830161) (lf 15369543813) (lf 8302034753247350751392) (lf 3326211)) (node (lf 1532079) (lf 8707854109071898083468) (lf 62129722466349) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 117660629778496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 103915996881045) (lf 51682885648406) (lf 2023603)) (node (node (lf 116560313360530) (lf 15435915366) (lf 116560313360530) (lf 116560313360530)) (lf 1432213954964701230) (lf 139103053717709) (lf 69827243532351)) (node (lf 1351717) (lf 15503777927) (lf 486445941139456068) (lf 3195173)) (node (lf 12684992677) (lf 16040714439) (lf 9298240007368015970476) (lf 98965710602256)))) (node (node (node (node (lf 1106053) (lf 1597603) (lf 1106053) (lf 1106053)) (lf 16040452239) (lf 15101206733) (lf 131407143362735)) (node (node (lf 13892722831) (lf 876611) (lf 13892722831) (lf 13892722831)) (lf 136352328220840) (lf 136904298930389) (lf 16712130791)) (node (lf 14698111123) (lf 35738356162593) (lf 15101321435) (lf 141304358969585)) (node (lf 96218610196615) (lf 745551) (lf 495453140528185382) (lf 3309875))) (node (node (node (lf 4630683653) (lf 14228455508) (lf 4630683653) (lf 4630683653)) (lf 132503030833321) (lf 14430150867) (lf 141303419363565)) (node (node (lf 3422724115) (lf 131955623329876) (lf 3422724115) (lf 3422724115)) (lf 68723839311931) (lf 14967070875) (lf 8389615675)) (node (lf 999887088542466190) (lf 1728707) (lf 53332690051105) (lf 9482770506747171569856)) (node (lf 11342749833) (lf 6241755205) (lf 876643) (lf 3162443))) (node (node (node (lf 2617434119) (lf 123157382692916) (lf 2617434119) (lf 2617434119)) (lf 1482805) (lf 9003002018649834406084) (lf 811091)) (node (node (lf 172037) (lf 15772418144) (lf 172037) (lf 172037)) (lf 139101174472885) (lf 8389402717) (lf 68727664771132)) (node (lf 15100813457) (lf 8412670172895966150788) (lf 9445746396616225063072) (lf 3326217)) (node (lf 1417261) (lf 7449747535) (lf 110016824881924623630434348) (lf 3309933))) (node (node (node (lf 1188959098322862084) (lf 12885778496) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1564839) (lf 119311441748167) (lf 1859795)) (node (node (lf 5838659591) (lf 138553901154406) (lf 5838659591) (lf 5838659591)) (lf 12953575599) (lf 1135030266232520908) (lf 69827176415294)) (node (lf 10773348923200854310916) (lf 8486466157489704943750) (lf 486445941139210276) (lf 3211559)) (node (lf 15906349229) (lf 8781650092566125265038) (lf 62129856897103) (lf 117657408552976)))) (node (node (node (node (lf 1204359) (lf 15302156388) (lf 1204359) (lf 1204359)) (lf 62125695688721) (lf 123709085556881) (lf 9372026984762365821102)) (node (node (lf 927837190414786694) (lf 16107044931) (lf 927837190414786694) (lf 927837190414786694)) (lf 4228341811) (lf 1794139) (lf 17114783959)) (node (lf 6241624097) (lf 35738289045536) (lf 140202833862863) (lf 141304358904001)) (node (lf 127004935774343) (lf 1695949) (lf 1108016365720846534) (lf 3326271))) (node (node (node (lf 11074084997) (lf 15436415078) (lf 11074084997) (lf 11074084997)) (lf 132504104607913) (lf 14430134419) (lf 141303419347153)) (node (node (lf 10403094675) (lf 123159664394326) (lf 10403094675) (lf 10403094675)) (lf 35738221977645) (lf 1810525) (lf 17114833147)) (node (lf 1318945) (lf 55531042021381) (lf 53332622934048) (lf 3162371)) (node (lf 483375) (lf 14027432133) (lf 1925347) (lf 3293515))) (node (node (node (lf 10134560903) (lf 15772057652) (lf 10134560903) (lf 10134560903)) (lf 32988906012708) (lf 9003002017000365523092) (lf 2023669)) (node (node (lf 5704425477) (lf 139653010145376) (lf 5704425477) (lf 5704425477)) (lf 1135012671898730676) (lf 8389369933) (lf 9445872513900345131228)) (node (lf 303139) (lf 56630687883271) (lf 15504023779) (lf 3326221)) (node (lf 4094009381) (lf 7449862223) (lf 132507057823917) (lf 3342703))) (node (node (node (lf 9731907717) (lf 138551351017536) (lf 9731907717) (lf 9731907717)) (lf 12013854871) (lf 8191327264458147414166) (lf 16980582645)) (node (node (lf 14429642899) (lf 16643981419) (lf 14429642899) (lf 14429642899)) (lf 140200686117039) (lf 53332690034775) (lf 141304358887647)) (node (lf 99517145063557) (lf 14564253833) (lf 1099008066820260004) (lf 3326247)) (node (lf 3288719399) (lf 62127843434513) (lf 69826438291535) (lf 9664552976)))) (node (node (node (node (lf 1597587) (lf 16107462768) (lf 1597587) (lf 1597587)) (lf 62126769446929) (lf 132506252353681) (lf 62129856946257)) (node (node (lf 44533509398537) (lf 16912449603) (lf 44533509398537) (lf 44533509398537)) (lf 12685107379) (lf 6241869851) (lf 2023639)) (node (lf 414364152811913228) (lf 9445602264933595480224) (lf 14967070935) (lf 141304224751809)) (node (lf 15503515783) (lf 1794255) (lf 9076870067985174806694) (lf 3227973))) (node (node (node (lf 11074183301) (lf 16644374648) (lf 11074183301) (lf 11074183301)) (lf 3959857203) (lf 51132995510293) (lf 1153054011731837104)) (node (node (lf 12013756563) (lf 15772336214) (lf 12013756563) (lf 12013756563)) (lf 68723839311917) (lf 68725718605909) (lf 17114816699)) (node (lf 4362346513) (lf 15369609413) (lf 123709890961617) (lf 3252619)) (node (lf 1433773) (lf 15906480325) (lf 62129722662989) (lf 3342673))) (node (node (node (lf 13355835527) (lf 139650057355316) (lf 13355835527) (lf 13355835527)) (lf 99517816152213) (lf 52232641470487) (lf 2007219)) (node (node (lf 46732801122309) (lf 131956697071716) (lf 46732801122309) (lf 46732801122309)) (lf 69823350956079) (lf 139103053766869) (lf 9335178535360133824700)) (node (lf 1351843) (lf 15503843527) (lf 59930162520101) (lf 3326231)) (node (lf 11879686309) (lf 14966989007) (lf 139104127590605) (lf 3277179))) (node (node (node (lf 1140957189) (lf 14362001475) (lf 1140957189) (lf 1140957189)) (lf 2039989) (lf 9076798001593970114710) (lf 16980549861)) (node (node (lf 14429642887) (lf 17046683755) (lf 14429642887) (lf 14429642887)) (lf 17114325179) (lf 69825498701903) (lf 9445881521099733975230)) (node (lf 125906229436549) (lf 972891882010476680) (lf 1099008066820014244) (lf 3260715)) (node (lf 7449468967) (lf 62128917192721) (lf 140203907735783) (lf 139647641436176))))) (node (node (node (node (node (lf 155653) (lf 12886237248) (lf 155653) (lf 155653)) (lf 11745419407) (lf 14027448465) (lf 132507191861423)) (node (node (lf 112161729912964) (lf 15302418532) (lf 112161729912964) (lf 112161729912964)) (lf 16711688373) (lf 136904298930391) (lf 16443416757)) (node (node (lf 2147663880) (lf 138555109113976) (lf 2147663880) (lf 2147663880)) (lf 1581121) (lf 12913288357382577635406) (lf 141304359002353)) (node (lf 1368103) (lf 647245) (lf 495453140528414790) (lf 3244337))) (node (node (node (lf 2483101701) (lf 12886278208) (lf 2483101701) (lf 2483101701)) (lf 106114751783057) (lf 5704933395) (lf 508967238281003056)) (node (node (lf 7674638256168252850312) (lf 126458065109076) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1548349) (lf 16846135515) (lf 2056315)) (node (lf 14966595735) (lf 811075) (lf 17114587343) (lf 141303956250817)) (node (lf 11342766217) (lf 5436448837) (lf 1925227) (lf 3227975))) (node (node (node (lf 1543577607) (lf 13087703092) (lf 1543577607) (lf 1543577607)) (lf 1532083) (lf 121510599237843) (lf 1007715)) (node (node (lf 3556941843) (lf 125359358771296) (lf 3556941843) (lf 3556941843)) (lf 8389107757) (lf 6510321749) (lf 68726792364093)) (node (lf 6510092321) (lf 125908377247941) (lf 9445746397716005191840) (lf 3350935)) (node (lf 1925295) (lf 1695823) (lf 68726792429645) (lf 3342687))) (node (node (node (lf 1122313) (lf 123158187999296) (lf 1122313) (lf 1122313)) (lf 9002857884217955877012) (lf 47834259308566) (lf 2056419)) (node (node (lf 116560313360516) (lf 15772467302) (lf 116560313360516) (lf 116560313360516)) (lf 12953575611) (lf 9298167940976811344076) (lf 69826438225983)) (node (lf 55528894341157) (lf 127008023109831) (lf 486445941139456036) (lf 3227941)) (node (lf 11611185293) (lf 13893165199) (lf 9298226494919463764140) (lf 105562780467216)))) (node (node (node (node (lf 1204357) (lf 14228414548) (lf 1204357) (lf 1204357)) (lf 1450033) (lf 16174948557) (lf 140203773255855)) (node (node (lf 113811198713999) (lf 1925187) (lf 113811198713999) (lf 113811198713999)) (lf 1531963) (lf 16711885013) (lf 16712130775)) (node (lf 14698373275) (lf 292768064666468384) (lf 123710025162959) (lf 141304358969569)) (node (lf 127005338443943) (lf 876623) (lf 495452590436827174) (lf 3211583))) (node (node (node (lf 4630814725) (lf 14362673238) (lf 4630814725) (lf 4630814725)) (lf 106114751766673) (lf 14698586323) (lf 132507192107217)) (node (node (lf 1812127763) (lf 136353669906516) (lf 1812127763) (lf 1812127763)) (lf 4094124085) (lf 14698569883) (lf 8523833435)) (node (lf 999903581619568782) (lf 1859779) (lf 53332689952801) (lf 9482770506746634698944)) (node (lf 792726454291169416) (lf 7315497029) (lf 1007723) (lf 3195211))) (node (node (node (lf 4764917767) (lf 125356405981236) (lf 4764917767) (lf 4764917767)) (lf 33538661834789) (lf 8117540287063797563540) (lf 811059)) (node (node (lf 434197) (lf 131956428636256) (lf 434197) (lf 434197)) (lf 139101174472877) (lf 68725718556749) (lf 68726725247036)) (node (lf 15101075617) (lf 1630279) (lf 1859683) (lf 3178765)) (node (lf 3288703013) (lf 6375989319) (lf 110016824868412175078228012) (lf 3342701))) (node (node (node (lf 9731907719) (lf 15772155968) (lf 9731907719) (lf 9731907719)) (lf 1564823) (lf 118211661586583) (lf 1859763)) (node (node (lf 1252047976952643590) (lf 139653412798566) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 1581247) (lf 1135028616763703500) (lf 69826371108926)) (node (lf 99517413531813) (lf 14027382981) (lf 130307497681061) (lf 3227943)) (node (lf 15906218125) (lf 1712209) (lf 62129856897071) (lf 123154966773776)))) (node (node (node (node (lf 1335431) (lf 15436374118) (lf 1335431) (lf 1335431)) (lf 35737416605713) (lf 16175079633) (lf 9372022478413690945710)) (node (node (lf 1187857) (lf 16107724912) (lf 1187857) (lf 1187857)) (lf 4228341787) (lf 6376104027) (lf 2089207)) (node (lf 270233571573268492) (lf 35738154827808) (lf 15101321423) (lf 141304358772929)) (node (lf 11745419399) (lf 1679555) (lf 1108016365720846502) (lf 3350935))) (node (node (node (lf 13221568645) (lf 1376363) (lf 13221568645) (lf 13221568645)) (lf 132503030800529) (lf 14698569875) (lf 132507057660081)) (node (node (lf 12013707411) (lf 125358687682646) (lf 12013707411) (lf 12013707411)) (lf 4362575925) (lf 53332555817045) (lf 16980599003)) (node (lf 270353) (lf 11953868503918561476612) (lf 53332622835744) (lf 3187075)) (node (lf 876591) (lf 14832771277) (lf 2056427) (lf 3342667))) (node (node (node (lf 11208302727) (lf 131953475846196) (lf 11208302727) (lf 11208302727)) (lf 32988906012692) (lf 9003002018649834291348) (lf 2056437)) (node (node (lf 5704687637) (lf 126459138850916) (lf 5704687637) (lf 5704687637)) (lf 1135012671898681516) (lf 105181121531399715726983244) (lf 9445872513900345131196)) (node (lf 319523) (lf 12027664488512300269574) (lf 8634112179769926238370) (lf 3162391)) (node (lf 3020201997) (lf 7449731087) (lf 139104396091597) (lf 3252619))) (node (node (node (lf 11342520453) (lf 139650862661696) (lf 11342520453) (lf 11342520453)) (lf 1107989973884518550) (lf 9076798002144061571222) (lf 16712114405)) (node (node (lf 1237127) (lf 16644923512) (lf 1237127) (lf 1237127)) (lf 17114341567) (lf 69825498701915) (lf 140204578824383)) (node (lf 125906229469349) (lf 14564335813) (lf 1062975421309026468) (lf 3162411)) (node (lf 4228259887) (lf 62128917192781) (lf 69826438291503) (lf 15771762704)))) (node (node (node (node (lf 873787397950718084) (lf 16644333688) (lf 873787397950718084) (lf 873787397950718084)) (lf 11215908654132681342992) (lf 8855446076609906966672) (lf 62129856946225)) (node (node (lf 6493974569610265067656) (lf 16913031292) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12685107355) (lf 6376087635) (lf 2039929)) (node (lf 414364153214566412) (lf 1597507) (lf 17114587355) (lf 141304224686305)) (node (lf 8486285992611741450374) (lf 1925327) (lf 62129454243941) (lf 3293509))) (node (node (node (lf 13221666949) (lf 16912810108) (lf 13221666949) (lf 13221666949)) (lf 3557187603) (lf 50583239802948) (lf 1085498367919390896)) (node (node (lf 14161240211) (lf 131955757547606) (lf 14161240211) (lf 14161240211)) (lf 8389140541) (lf 6241869909) (lf 16846119099)) (node (lf 6509830161) (lf 13758931077) (lf 141302345474209) (lf 3260675)) (node (lf 1417379) (lf 15906611405) (lf 62129722662957) (lf 3277149))) (node (node (node (lf 11208417415) (lf 12885450816) (lf 11208417415) (lf 11208417415)) (lf 12685058213) (lf 47834326425623) (lf 2056439)) (node (node (lf 117110136283283) (lf 136354743648356) (lf 117110136283283) (lf 117110136283283)) (lf 1432179870104240174) (lf 123709890928845) (lf 9445872510601273245884)) (node (lf 1368227) (lf 13893165191) (lf 55531981545509) (lf 3244315)) (node (lf 12685025453) (lf 16040730831) (lf 139104127590573) (lf 3342715))) (node (node (node (lf 5167521805) (lf 14362894422) (lf 5167521805) (lf 5167521805)) (lf 1581225) (lf 123709622509781) (lf 16980549845)) (node (node (lf 2214780949) (lf 17047576702) (lf 2214780949) (lf 2214780949)) (lf 1564847) (lf 69825364451415) (lf 9445881521099197104318)) (node (lf 6641602578041397330052) (lf 114362498449544) (lf 1892455) (lf 3309867)) (node (lf 7449600047) (lf 12396644407632502292496) (lf 132507192058063) (lf 1376291))))) (node (node (node (node (node (lf 548871) (lf 548899) (lf 548871) (lf 548871)) (lf 16040452263) (lf 132506252353743) (lf 140203773452495)) (node (node (lf 9731956871) (lf 15435874371) (lf 9731956871) (lf 9731956871)) (lf 16711590057) (lf 16711885015) (lf 9298276040562678857908)) (node (node (lf 2147647496) (lf 139654620758136) (lf 2147647496) (lf 2147647496)) (lf 35738356260913) (lf 123710025195735) (lf 141304359002337)) (node (lf 1324083581831888902) (lf 745549) (lf 495453140528414758) (lf 3326257))) (node (node (node (lf 4630585349) (lf 1376323) (lf 4630585349) (lf 4630585349)) (lf 132504104607919) (lf 6107619411) (lf 508967238012370992)) (node (node (lf 7674638256168252833928) (lf 14227955796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35738222026805) (lf 14832853147) (lf 8523849851)) (node (lf 10403111055) (lf 1614019) (lf 1843297) (lf 141303419248833)) (node (lf 11879653541) (lf 6241787981) (lf 893035) (lf 3293511))) (node (node (node (lf 2617319431) (lf 116560312827956) (lf 2617319431) (lf 2617319431)) (lf 1466515) (lf 121510599237781) (lf 1007699)) (node (node (lf 5704425491) (lf 126458870415456) (lf 5704425491) (lf 5704425491)) (lf 139101174472891) (lf 68725987057741) (lf 68727664902236)) (node (lf 53330676293649) (lf 125907840311429) (lf 9445746397716005126304) (lf 3178761)) (node (lf 1925307) (lf 5436465223) (lf 68726792429613) (lf 3228003))) (node (node (node (lf 1140924423) (lf 125357211287616) (lf 1140924423) (lf 1140924423)) (lf 1466535) (lf 51682885550102) (lf 2056403)) (node (node (lf 1237015) (lf 131956831289446) (lf 1237015) (lf 1237015)) (lf 12953575611) (lf 1008927827197329612) (lf 69827176546398)) (node (lf 55528894275589) (lf 127007486173319) (lf 468429893160960036) (lf 3309861)) (node (lf 15906218149) (lf 16040845519) (lf 1957999) (lf 13087408144)))) (node (node (node (node (lf 1335429) (lf 14362632278) (lf 1335429) (lf 1335429)) (lf 35737416622097) (lf 14027432081) (lf 9372026984762366017742)) (node (node (lf 11745222791) (lf 1597547) (lf 11745222791) (lf 11745222791)) (lf 4228358203) (lf 16711950553) (lf 2040055)) (node (lf 119859250946194) (lf 35738289143856) (lf 140202833862871) (lf 141304358969537)) (node (lf 11342766215) (lf 745539) (lf 127008828350631) (lf 3277119))) (node (node (node (lf 9463472261) (lf 15033761888) (lf 9463472261) (lf 9463472261)) (lf 132504104607917) (lf 14295916691) (lf 141303419363537)) (node (node (lf 5570224147) (lf 138552693194836) (lf 5570224147) (lf 5570224147)) (lf 68723570860085) (lf 16846119067) (lf 8523833403)) (node (lf 999903581619536014) (lf 1613893) (lf 53332555735073) (lf 9482770504547611443392)) (node (lf 385069) (lf 5167947789) (lf 1941739) (lf 3244363))) (node (node (node (lf 4765048839) (lf 126455917625396) (lf 4765048839) (lf 4765048839)) (lf 29140480991253) (lf 9003002018649834406036) (lf 679987)) (node (node (lf 696341) (lf 136354475212896) (lf 696341) (lf 696341)) (lf 139100905971885) (lf 6241820749) (lf 141304224768221)) (node (lf 123708011454609) (lf 56630687948871) (lf 6913040483) (lf 3244301)) (node (lf 4094042157) (lf 7449731143) (lf 139104396091621) (lf 3211631))) (node (node (node (lf 11342520455) (lf 131954281152576) (lf 11342520455) (lf 11342520455)) (lf 1368215) (lf 122609976533143) (lf 1728691)) (node (node (lf 1237139) (lf 16107044971) (lf 1237139) (lf 1237139)) (lf 17114341567) (lf 1135030266232471756) (lf 141304358985967)) (node (lf 95119098552453) (lf 14564253893) (lf 130307497435301) (lf 3260711)) (node (lf 8707709976289488437388) (lf 62128917192783) (lf 69826572574799) (lf 125353990062096)))) (node (node (node (node (lf 1597575) (lf 1335403) (lf 1597575) (lf 1597575)) (lf 62126769446957) (lf 15101206673) (lf 1974385)) (node (node (lf 26939175837705) (lf 16643981379) (lf 26939175837705) (lf 26939175837705)) (lf 8254906427) (lf 6241869907) (lf 16577781975)) (node (lf 414348759649124364) (lf 17248559293) (lf 17114603743) (lf 141304224751857)) (node (lf 15503581351) (lf 1794253) (lf 1108012517094375590) (lf 3178821))) (node (node (node (lf 10000375941) (lf 1925288) (lf 10000375941) (lf 10000375941)) (lf 132504104607889) (lf 8043744303020015894674) (lf 141303419117745)) (node (node (lf 14161191059) (lf 126458199326806) (lf 14161191059) (lf 14161191059)) (lf 68723839311925) (lf 68725987057755) (lf 16980598971)) (node (lf 532513) (lf 11953940561512599404548) (lf 53332488618016) (lf 3195139)) (node (lf 876603) (lf 15906513101) (lf 1941613) (lf 3178833))) (node (node (node (lf 13355786375) (lf 136351522422836) (lf 13355786375) (lf 13355786375)) (lf 29140413874196) (lf 1761367) (lf 2007267)) (node (node (lf 5704425477) (lf 15301697636) (lf 5704425477) (lf 5704425477)) (lf 1564735) (lf 123709890978005) (lf 9445872513900345000124)) (node (lf 417827) (lf 12027736546106338197510) (lf 1876069) (lf 3277079)) (node (lf 7315234853) (lf 4058707078566841466894) (lf 139104396091565) (lf 3187075))) (node (node (node (lf 11342585993) (lf 14227767363) (lf 11342585993) (lf 11342585993)) (lf 1581237) (lf 9076770979996205891734) (lf 16712114389)) (node (node (lf 14429642887) (lf 16912449643) (lf 14429642887) (lf 14429642887)) (lf 1564859) (lf 53332690001999) (lf 9445881521099734106334)) (node (lf 125905424130181) (lf 14027366537) (lf 1099004218327990436) (lf 3195179)) (node (lf 7449485359) (lf 53331750395921) (lf 110620845065368920025317422) (lf 136349106503696)))) (node (node (node (node (lf 1089541) (lf 16912769148) (lf 1089541) (lf 1089541)) (lf 11216124826914795126800) (lf 1728595) (lf 62129856716849)) (node (node (lf 7674566190327676371080) (lf 17046683715) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550824091) (lf 8255168603) (lf 17249018101)) (node (lf 10805797015) (lf 565315) (lf 140202699579599) (lf 141304224686273)) (node (lf 11342766245) (lf 1794243) (lf 66527500755045) (lf 3342661))) (node (node (node (lf 13221798021) (lf 17047027838) (lf 13221798021) (lf 13221798021)) (lf 11289668610479358230546) (lf 50583239802900) (lf 9445818464107209818288)) (node (node (lf 7748434236364146507923) (lf 136353804124246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094074925) (lf 8389369947) (lf 9372081034554964132026)) (node (lf 6510092321) (lf 15369674949) (lf 141302345441441) (lf 3293443)) (node (lf 1532077) (lf 14832738445) (lf 68727060930637) (lf 3342685))) (node (node (node (lf 13355901063) (lf 13087801408) (lf 13355901063) (lf 13355901063)) (lf 12685058197) (lf 52232641372183) (lf 2023651)) (node (node (lf 117110136283269) (lf 138553766936676) (lf 117110136283269) (lf 117110136283269)) (lf 1432213955031851066) (lf 139103322218709) (lf 2089087)) (node (lf 1466531) (lf 15503909063) (lf 57731139018789) (lf 3293467)) (node (lf 11879686285) (lf 14027448463) (lf 130307497500845) (lf 10939924496))) (node (node (node (lf 9887797121270329483268) (lf 15033172035) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 2040001) (lf 14564384981) (lf 16980549813)) (node (node (lf 17593662603272) (lf 136355548954736) (lf 17593662603272) (lf 17593662603272)) (lf 17114325167) (lf 69825364418639) (lf 9445881518900173848766)) (node (lf 8412490009117514285188) (lf 118760544960648) (lf 61029942616135) (lf 3326251)) (node (lf 11879702695) (lf 12396716465226540220432) (lf 132507192058031) (lf 1376419))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1335363) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040583343) (lf 123709085573265) (lf 140203773452463)) (node (node (lf 11745239183) (lf 15436636262) (lf 11745239183) (lf 11745239183)) (lf 16711688361) (lf 15101272277) (lf 17114800375)) (node (node (lf 1270064576834265106) (lf 139654889193596) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 35738356260897) (lf 140202833862875) (lf 141304359002305)) (node (lf 11745435815) (lf 647235) (lf 468430992672604198) (lf 3277107))) (node (node (node (lf 2483200005) (lf 1597608) (lf 2483200005) (lf 2483200005)) (lf 97318390276241) (lf 5839151123) (lf 508966138500743216)) (node (node (lf 1543675923) (lf 15772319828) (lf 1543675923) (lf 1543675923)) (lf 4362575931) (lf 16846151899) (lf 8389615707)) (node (lf 855771900466610318) (lf 1630403) (lf 53332690051153) (lf 9482770506747171700928)) (node (lf 97318121808009) (lf 7315529805) (lf 909419) (lf 3342663))) (node (node (node (lf 4764803079) (lf 117659824472116) (lf 4764803079) (lf 4764803079)) (lf 12550824083) (lf 134705007206597) (lf 1007667)) (node (node (lf 46732801122323) (lf 15033262176) (lf 46732801122323) (lf 46732801122323)) (lf 139100906021045) (lf 6510321741) (lf 68727664902204)) (node (lf 12953329809) (lf 125908377182341) (lf 9445746397715736690848) (lf 3211529)) (node (lf 1053944579064430754) (lf 6376005711) (lf 110016382146554406048989228) (lf 3178861))) (node (node (node (lf 1140924421) (lf 126456722931776) (lf 1140924421) (lf 1140924421)) (lf 1466519) (lf 122610110882003) (lf 2056371)) (node (node (lf 5838659603) (lf 136354877866086) (lf 5838659603) (lf 5838659603)) (lf 140200686117051) (lf 1135030266232520916) (lf 69827176546366)) (node (lf 10773132750418740527108) (lf 127008023044231) (lf 486444291670442020) (lf 3326245)) (node (lf 12684992653) (lf 16040714383) (lf 69826572574823) (lf 116557896908816)))) (node (node (node (node (lf 1597573) (lf 15033720928) (lf 1597573) (lf 1597573)) (lf 62126769446959) (lf 132506252353741) (lf 8855513644349823500462)) (node (node (lf 13892968591) (lf 1925315) (lf 13892968591) (lf 13892968591)) (lf 8254890043) (lf 1117015867454570708) (lf 17114783975)) (node (lf 4093911061) (lf 35738289143840) (lf 15101321431) (lf 141304358904033)) (node (lf 15503532199) (lf 12175328519692063703106) (lf 131407143297191) (lf 3309887))) (node (node (node (lf 10000343173) (lf 15302197348) (lf 10000343173) (lf 10000343173)) (lf 106114751733905) (lf 14698602707) (lf 132507191877809)) (node (node (lf 10134659219) (lf 139652204838996) (lf 10134659219) (lf 10134659219)) (lf 8389107771) (lf 9224371956933029675162) (lf 114248139091603012690067514)) (node (lf 999903581216882830) (lf 55531042086981) (lf 53332622934096) (lf 9482761497348356702400)) (node (lf 876589) (lf 7315628109) (lf 1958123) (lf 3260747))) (node (node (node (lf 9597689991) (lf 12080472116) (lf 9597689991) (lf 9597689991)) (lf 33538661720085) (lf 9002984002601856041108) (lf 67076786634802)) (node (node (lf 3556941829) (lf 138553498501216) (lf 3556941829) (lf 3556941829)) (lf 864795044787683500) (lf 8389369941) (lf 141304224653533)) (node (lf 123158188531856) (lf 56630151012359) (lf 106993846205060452603936802) (lf 3293453)) (node (lf 7315267629) (lf 5302181903) (lf 132507057823949) (lf 3285391))) (node (node (node (lf 92918464454789) (lf 136352327729216) (lf 92918464454789) (lf 92918464454789)) (lf 12819259543) (lf 9076798002144061571270) (lf 9224480056518695862450)) (node (node (lf 14429642899) (lf 16108052592) (lf 14429642899) (lf 14429642899)) (lf 12953575599) (lf 1826911) (lf 141304358953199)) (node (lf 125905692598437) (lf 14027382921) (lf 1099008066820260036) (lf 3309863)) (node (lf 1433647) (lf 53331750412305) (lf 69826572574767) (lf 126453501706256)))) (node (node (node (node (lf 1335443) (lf 1925283) (lf 1335443) (lf 1335443)) (lf 62125695672337) (lf 16174948497) (lf 62129856946281)) (node (node (lf 44531361882121) (lf 16644595832) (lf 44531361882121) (lf 44531361882121)) (lf 12819341499) (lf 8255152219) (lf 2023655)) (node (lf 414364153214615564) (lf 12953460897) (lf 140202699612375) (lf 141304224751841)) (node (lf 127005338427527) (lf 1695939) (lf 1108016365720617126) (lf 3195205))) (node (node (node (lf 11074117765) (lf 16107503728) (lf 11074117765) (lf 11074117765)) (lf 1466419) (lf 1744981) (lf 1153054011731837136)) (node (node (lf 14161207443) (lf 14362173526) (lf 14161207443) (lf 14161207443)) (lf 4362575917) (lf 6510321755) (lf 17114816731)) (node (lf 794657) (lf 14295867589) (lf 141302345490593) (lf 3227907)) (node (lf 10994736881380318609442) (lf 14832738501) (lf 68727060930661) (lf 3211601))) (node (node (node (lf 11208351879) (lf 138550545711156) (lf 11208351879) (lf 11208351879)) (lf 32988905898004) (lf 52232641470535) (lf 2007251)) (node (node (lf 5704687637) (lf 15772450916) (lf 5704687637) (lf 5704687637)) (lf 69823350956091) (lf 139103322218715) (lf 9445872513899808129212)) (node (lf 811043) (lf 14430101703) (lf 59930162520133) (lf 3293463)) (node (lf 7315365933) (lf 14027448519) (lf 132507057627309) (lf 3219847))) (node (node (node (lf 756683911430455428) (lf 14228676692) (lf 756683911430455428) (lf 756683911430455428)) (lf 1482921) (lf 9076798002144061472918) (lf 16712114357)) (node (node (lf 1761431) (lf 16913358972) (lf 1761431) (lf 1761431)) (lf 17114325179) (lf 69825498701911) (lf 9445881521099734106302)) (node (lf 125906229502117) (lf 118761216065732) (lf 9003074083391570215076) (lf 3244331)) (node (lf 4228243495) (lf 62127843418129) (lf 110621361578709332567638062) (lf 138548129792016)))) (node (node (node (node (lf 872488965) (lf 17046986878) (lf 872488965) (lf 872488965)) (lf 97318524493969) (lf 5839167571) (lf 62129722499121)) (node (node (lf 7674638247921714299016) (lf 17047249022) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16845856923) (lf 6376087579) (lf 17249018073)) (node (lf 10805764239) (lf 581699) (lf 14967038159) (lf 141304224555201)) (node (lf 92919941079177) (lf 1053962173398220994) (lf 66528037642343) (lf 3162439))) (node (node (node (lf 7231862348606289805445) (lf 105565196386356) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1482931) (lf 46734747664404) (lf 1153054011731607728)) (node (node (lf 1220629) (lf 138552827412566) (lf 1220629) (lf 1220629)) (lf 68723570810925) (lf 53332555767885) (lf 2072701)) (node (lf 4362346513) (lf 14295801989) (lf 9445746397716005191888) (lf 3318163)) (node (lf 1433763) (lf 15906480269) (lf 68727060930605) (lf 3211615))) (node (node (node (lf 13356032135) (lf 116561118134336) (lf 13356032135) (lf 13356032135)) (lf 12148056213) (lf 51682885648454) (lf 2023635)) (node (node (lf 98966046916740) (lf 139653278580836) (lf 98966046916740) (lf 98966046916740)) (lf 1432213955031851054) (lf 139103322218701) (lf 69827243663423)) (node (lf 1859747) (lf 14430036103) (lf 59930162274341) (lf 3178789)) (node (lf 15906250925) (lf 14966972615) (lf 8855504637150434525356) (lf 11275468816))) (node (node (node (lf 112159850864772) (lf 15033983072) (lf 112159850864772) (lf 112159850864772)) (lf 2039977) (lf 136903762043093) (lf 16443547861)) (node (node (lf 2147663892) (lf 138554572243056) (lf 2147663892) (lf 2147663892)) (lf 2089151) (lf 12913153249393756520526) (lf 9408965512754617893054)) (node (lf 8412526037914533249156) (lf 118761216065672) (lf 56631493189671) (lf 3178801)) (node (lf 12819243183) (lf 15101206735) (lf 140203907735759) (lf 12080021539))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x117a357c5ab0d5d 0x1ba2484c34d09ea 0x107c230490b8d4a 0xb9c17881c6921b) (w 0x243e32286e885cf 0x244634086830691 0x1b5e36d86530dad 0x11ba36dc0d304a5)) (q (w 0x3fa489c6910a3a 0x19542bc491581a6 0x1d7c0b445738ae6 0x15e600387310e66) (w 0x245e330866b0b25 0x1bd248cc5e70dcd 0xe7a48dc65f0cca 0x118248ec5130a12))) (q (q (w 0x195c225491f8c9a 0x1994226444b88a6 0x1b42229c67b0da2 0x10f2490c67b0d62) (w 0x1a442394923883e 0x11c432f8476924b 0x11de285835708e3 0x249e06e833f089d)) (q (w 0xacc494c0cb04a5 0x90c086492b8c9a 0x1f3c3b6492d848a 0x215c2e6884a8edb) (w 0xbbc0e3492f90a6 0x15342c142e585ca 0x21bc245885e85df 0x1ac438386d49263)))) (q (q (q (w 0x23340a5886e9267 0x1c343808870926b 0x241c38c88728e1b 0x1734490470d8e1a) (w 0x21c4439886d10ca 0x1f5c3d5493790be 0x24ee35886d49273 0x1a8249ec41f08bd)) (q (w 0x19d4350493f8ce2 0x145438985429283 0x1c0435049438296 0x251e2cf8624928b) (w 0x21ba4a4c35f00c1 0x1c3448189050e0e 0x252e2e6856e8e1b 0xd7434a818f0b29))) (q (q (w 0x2536430882310ce 0x11d24a7c35d0b29 0x1a94372495186ba 0x2556287847292a7) (w 0x117c4abc6450dc9 0x256e19b844892b3 0x1b9a4aec41f087d 0x1ac4369495f8d4a)) (q (w 0x5cc46b81c692c3 0x11c20b5c15902d6 0x2596286896386be 0x230a4b3c7051275) (w 0xcdc22549698b3a 0x25b616a831092d7 0x25be25885b50db1 0x191c11c86e505c1))))) (q (q (q (q (w 0x25ce2e686d692e3 0x22aa39fc73f0ead 0x21123abc6710cf6 0x1ec24bac67d0cf6) (w 0x6dc1c7877b0f82 0x25e630081c692ef 0xb14165897b8b5e 0xf3c1e9895892fb)) (q (w 0x12c415186d4879f 0x6dc3a1877c87a7 0x256635a81c68efb 0x1d624bfc5e70dd5) (w 0x225c00d47598e86 0xd7c23a48979036 0x260e34b85969303 0xbdc0e34985831e))) (q (q (w 0x261e336847485ef 0x14fa4c4c6b3095d 0x193421f498b89be 0x1dee3bd81b6931b) (w 0x150a4c7c5150a8d 0xf843094991894a 0x26561dc86369327 0x19024cbc6590da1)) (q (w 0x11824ccc5d50452 0xb04364499b921e 0x16dc365499d8992 0x26860c7882a933f) (w 0x268e1f580630701 0x20a24d2c6a50d91 0xcf42ba49a7831e 0x26ae35d866e9353)))) (q (q (q (w 0x4ba4d6c64d04a5 0x24e43e649af84d2 0x26c616c85f5071e 0x1cda4d9c6b10de9) (w 0x1c3bb89b58fa6 0x15d40f285e0936f 0xb340e349b98ade 0x26d43d649bb858e)) (q (w 0x14ba4dac38f000e 0xd1c4dc49bd898a 0x27063e987ac937f 0x117a4e1c6430ac5) (w 0x17642b749c589ee 0x91c35a866e938f 0x1d063a187409393 0x15823a1c2410179))) (q (q (w 0x19ba4e5c43b0c92 0xcb42b749cd8486 0x1b124e8c43b139f 0x1acc33749d38d4a) (w 0x275e06b843c93ab 0x50c29849d98986 0x2184143882a93b7 0x277e15a86c893bb)) (q (w 0x18da4f0c2b504a5 0x1a824f1c63f03be 0xc3a4f2c67508fe 0x27a615a89e78286) (w 0x19d44f5c48b0d41 0x18dc4f185e293db 0x27c635c81c693df 0x20a24f9c2b50625)))))) (q (q (q (q (q (w 0x16fc36349f58916 0x27d64fa86a093ef 0xfe429949f98d12 0x27f61f5853493f7) (w 0x1cde39c8737000d 0x10f239cc6730add 0x20aa4ffc2550c9a 0x10bc4d54a0186ba)) (q (w 0x28163be87d09407 0x1b12503c0e501fd 0x62c0e34a098756 0x283616a86e69417) (w 0x6da507c5b70d89 0x191c12949b7936e 0x277c15a80d31423 0x284e411882113bf))) (q (q (w 0x1b123bbc777036d 0x20f250ac43d0c8a 0x190c2b04a17831e 0x1eb63d6838e9433) (w 0x272250dc6450d91 0x34c12a49c98862 0x287e2ed8570943b 0x1a510c6470dd1)) (q (w 0x20ea398c7330e62 0x130c21e4733831e 0x289626185309447 0x130c513c1370a61) (w 0x28ae17686f69453 0x1304516c0d31245 0x28c627b893c945f 0x283a519c0e508c9)))) (q (q (q (w 0x16cc4f84a358d4a 0x28de13c882093e3 0x2772517ca2f031e 0xd7451784c113be) (w 0x28e6277853093bb 0x28bc4ee8285108d 0x28bc415835d0e66 0x208a399c35d0e66)) (q (w 0x90c15049dd831e 0x28ee05f80fe945f 0xd2c20f89c5142d 0x288a51ec7330e02) (w 0x28f44d04a3f819a 0x1ac437b49a186ba 0x20ac518883c947b 0x63c1348a3d0696))) (q (q (w 0x1a2439989a10b1e 0x107c231473386ba 0x17d416b8a049343 0x281637286e903f6) (w 0x63c399867113f1 0x1cce39989a693f3 0x1cca4d3c0630205 0x256c1cf4a318916)) (q (w 0x1b3633786b30d9a 0x20d4366841d1389 0xd64415834b064e 0x63c518826506ba) (w 0x1ccc338858d0d12 0x27e43808a1713f2 0x27e61a385748d9b 0x412518c2ff0dfd))))) (q (q (q (q (w 0x191c3644a41819e 0x94a522c2531487 0x10ac35b866f046e 0x290c06589e0948f) (w 0x208a4f0c2b50992 0x292e0c78a4984fa 0x1b360c786cd1075 0x293641584f71079)) (q (w 0x293e21682450cdd 0x2082528c2f90dfd 0x9fc51b4a5384fe 0xe7c5238a4c946f) (w 0x18c1f58381066e 0x132408285350a62 0xd742c683270196 0x292c15a814304fe))) (q (q (w 0x19d4344848b06b2 0x9fc41a8a370e66 0x130c491458d8d9a 0x4a2399c0d70d9b) (w 0x10a42394a478162 0xa7c14e866e9497 0x16fc15f86c6853b 0xe3c49c87be853f)) (q (w 0x2942281c5031273 0x80c0484a518d72 0x80e07284628123 0xb4616881bd05a5) (w 0x1a84169c48d1059 0x295e37b865314ab 0x295a52cc2b50d8d 0x163c344818f04d2)))) (q (q (q (w 0x150252bca170b1a 0xee42b84a5b8a1e 0xcb42254a5d8aea 0x29862da862294bf) (w 0xc4a531c429089d 0x20b2532c2bb026a 0x285c385858d031e 0x133c3644a1794ae)) (q (w 0x160a533c2c114af 0x29ae2318a698c92 0x334536c4cf1245 0x29c62f386e494df) (w 0x1652539c4cf0879 0x11ba53ac6890aa2 0x14142374a778a16 0x10c423a4a79885e))) (q (q (w 0x29f634c80f114f7 0x161253fc5150df1 0x1f5c3cb4a818a9a 0x295e3528a568f2f) (w 0x1842541c4eb0a7d 0x17cc4bb4a8587c2 0x15442c94a878be2 0x2a2e32185829513)) (q (w 0x137c546c4090a91 0x210c428891c951f 0x2a461308576923b 0x1b1a549c50f0a8d) (w 0x11ec5254a958b6e 0x2a5e19685649497 0x1b4a54cc07706fd 0x1542ca4a9b8b9a))))))) (q (q (q (q (q (q (w 0x2a7e3478594953b 0x1a550c4130c7d 0x1a3c2c947418e82 0x2a9628684709547) (w 0xbda553c6950b29 0x104c32042f785fa 0x2aae2f286f69553 0x2492556c36106fd)) (q (w 0x179c3114aaf8a1a 0x2ace2f286fe9563 0xfa255ac54d0b0d 0x27c437b4ab78112) (w 0x2aee209837e9573 0x15ba55ec4dd0899 0x71a55fc5cf0672 0x29ca560c2cb058a))) (q (q (w 0x15442c84ac381ae 0x1be430089f0958b 0x27043cc4ac78dfa 0x2b2619a89c1871e) (w 0x2b2e36886630aed 0x27c40e382f90df1 0x1bec32d86fc85f3 0x15e02b80908df7)) (q (w 0x184a048c5b30d79 0x16bc30646138b5e 0xda619383688c1b 0x154a307c5af0c1d) (w 0xca421a45538656 0xd261928348886b 0x11da35ec3251221 0x56c0cd44778902)))) (q (q (q (w 0x18462d786108337 0x17822efc5ad0bbd 0x16b42f145e18b5a 0x5f60ac817c8bc7) (w 0x5fa0bdc15902f5 0x5640c0417f82b2 0x1bf62d789928303 0x2a12488c68b13c9)) (q (w 0x16942e549938b5e 0x17262d285c88b97 0x6122e3c5a50b8d 0x55411e415382a6) (w 0x8f618e8334830b 0xd5219ac31f06a5 0x5440b34353863e 0xd562d385f682cf))) (q (q (w 0x17d2199c31d0665 0x16a42a745f58b4e 0x5a60a881688a9f 0x26a22fbc48112c9) (w 0x19e450f49658cfe 0x279633f89f89353 0xf3a4fcc6791595 0x19fc4df43cf89fa)) (q (w 0x287e2d38a86937f 0x1a2bcc1510af1 0x1cd4003473d8e7a 0x1e39d80068e6b) (w 0x6da39dc773036d 0x1de40db47738eea 0x1dd63c38184836f 0xe3a0c2c7890309))))) (q (q (q (q (w 0x1eac1c747798f52 0x1e263d7838e8f0f 0xe3a3d4c7b1071d 0x1f142a7438f8f66) (w 0x1eae3ec86ae8a9f 0x1d4a357c7db0d5d 0x1f543cf47538faa 0x1cee3ea873a8f3f)) (q (w 0x1d823bcc7d50ef1 0x1f5c39a47618fae 0x1dce3eb87728e6b 0x1d8a3c3c7d70f0d) (w 0x1f4c3b547638fa6 0x1e663e987988ed7 0x153a3d1c7d30f45 0x1f3c003454f8fa6))) (q (q (w 0x6de3e781b6800f 0x1d3a3c4c7cf0f11 0x1f043ae474f8f82 0x1e6e3e0879a8ebb) (w 0x1cf23d2c7c10f49 0x1f043d4473d8f82 0x1e463c987908f53 0x1dc23b3c7930ecd)) (q (w 0x1e4c3a447718f26 0x1d463c987508e93 0x6a3c2c7930f09 0xe5c00d4793911e) (w 0xca6194801a872f 0x6a192c3250035 0xc6c00d47af911a 0xc9e193801a8637)))) (q (q (q (w 0x6a195c32b0035 0xe7400d43938726 0x1ec6413801a873b 0x6a3d9c8830035) (w 0x217400d47c190ee 0x1f3e44d801a8f8b 0x6a3e9c89f0035 0x21ec00d47d59126)) (q (w 0x1f66443801a8faf 0x6a3edc87f0035 0x1f9400d48279086 0x6600c839e8037) (w 0xe7a3f2c809073d 0x541cf400f801e 0xe7e40b87e4802b 0x154a3c9c8170f25))) (q (q (w 0x20543d7455382be 0xc6e403831a8f5f 0x153a195c15f0655 0x1ff43d8415782ae) (w 0x1ec640887b28a9f 0x1f123d9c80b0f81 0x20743e747c19006 0x1f3e40f87d28f8b)) (q (w 0x1f5a3e9c8190fa9 0x204c3ec47d5901a 0x1f6640787da8faf 0x6a3edc801104d) (w 0x192c12a401b8fba 0x5400783288fbb 0x10b448d85ff0fcb 0x202428887e49013)))))) (q (q (q (q (q (w 0x10b421585ad0ba6 0x19ec26e844d08a6 0x10b419f83288fcb 0x19ec26e844d0896) (w 0x8ec11c89b69013 0x104c19e8380904f 0x5400c88969087 0xc4a42ec8f3001e)) (q (w 0x1a5c2ca48778566 0x1b5243fc18f10f7 0x221e2ef888383d2 0x113422583b90cca) (w 0x114e26e84530cf6 0x16940e783ab12ed 0x2132446c5630aca 0xc42447c8530bce))) (q (q (w 0x168442548938432 0x1684480489b90a6 0x1684472489f91be 0x221c36849b78b3a) (w 0x2a16202853e910f 0x63c2c94a878a22 0x1b9a566c5f91597 0x198c35185990bca)) (q (w 0x2b4623e844e959f 0x2b4e2b186430d89 0x2b5621184211369 0x2b5e26180cd0881) (w 0x94a56cc1e50bbd 0x77c4ac4adb931a 0x1be24acc6d70daa 0x88c0e34add8d62)))) (q (q (q (w 0xfcc1c7422b8456 0x16e43104adf87da 0x2b8e332847495c3 0x25be29a896f0c4d) (w 0x1d5607580070ea9 0x2b963d487c90b95 0x12cc573c4f30a61 0x1a442908adc95d3)) (q (w 0x2bb63488adc95d7 0x6c616e81b105bd 0x28216ec6b50da9 0xbcc57642df8112) (w 0x2b9a577c7070a42 0x11f42264ae7896e 0x2bce1dd86d495e3 0x256a57ac3571225))) (q (q (w 0x146442e4af789c2 0x3dc2398af98a3e 0x10a423e8af70d32 0x2bf62f3858295f7) (w 0x643e04aff8a9a 0x1f3a580c00f002a 0x2c0e47d800f002a 0x10f2582c70715b9)) (q (w 0xbcc18c4b078962 0x1e4435682da9613 0x2c361f985349617 0x258a587c0f90f9d) (w 0x16dc2b0496381ea 0x2c4e26085349623 0x1bfa58ac6a51529 0x16ac3624b1785da))))) (q (q (q (q (w 0x260607a89809633 0x1b2258dc51f08e1 0x2c7e1578b1d8d52 0x225a493c683124d) (w 0x1b9a590c0ef01ea 0x10ea591c1f303ea 0x1baa592c321063a 0x412593c1f303ea)) (q (w 0x8fc1314b29817e 0x1c0c17f8aec9657 0x1de43e385c8965b 0x1cec3bf4b2f8b4a) (w 0xff43bc87b48eff 0x1a541ae846e87fb 0x2cc60e785c88f6b 0xa419987410f39))) (q (q (w 0x11f42394b33863a 0x1c0c4d94b358852 0x2ce617f8adc966f 0x2bb259dc5a90ac5) (w 0x8144dd4b3d8e06 0x2c6259fc15b0b5e 0x7343654b198b4a 0x2c761548b1c9683)) (q (w 0x161a5a1c52110e5 0x7c45404b458096 0x15342b14b4783ea 0x11041978ad49693) (w 0x160a592cb25087a 0x2d361e58b4b87a2 0x1be2024c0491689 0x1ac417f86910a42)))) (q (q (q (w 0x1e0a5a2c87110e6 0xe8c19947838e6e 0x2a9e1ae8aa6969f 0x15825a8c5f90c7d) (w 0x30439b4b538a9a 0xb6c3734b558f5a 0x2bc62148af096af 0x1b525acc5d505c9)) (q (w 0x1f2a5adc2630cce 0x2cc62d28b310efa 0x2d762d585a70dc9 0x2d7e16b86ad0dd1) (w 0x2d86381870710d9 0x2d84439871d1201 0x2d9621c8b3296c7 0x23fc4388711120d))) (q (q (w 0xebc2b048ff96c6 0x2d6e33e8b5a96c7 0x17e45b3c35d0b21 0x2dae2a6804896d3) (w 0x1b925b6c5b50da1 0x2dbe27c85330792 0x1b1a59dc5a51675 0xc3a5b8c5c5039a)) (q (w 0x15643274b7385ae 0x2dd650c86c68ab3 0x2dc25bbc03d0649 0x1ec25b8c5c51386) (w 0x2de60078019002a 0x25425a0c1cf1681 0x165a5bdc42908fa 0x2dda5bec6910bf2)))))))) (q (q (q (q (q (q (q (w 0x3dc1394b7782b2 0x394277847096ff 0x2c064358b009703 0x272a5c1c66d08e5) (w 0x15824e5c3a3074e 0x1b9a5c2c5a50b52 0xedc2744b878d5a 0x17544b04b89889e)) (q (w 0x113a5c5c67d059a 0x17945064b8d864a 0x24ee381893a941b 0x171a5c7c019064d) (w 0x17d25c8c7a90f92 0x2d6432045f58fa2 0x17e42c94b598632 0x2dce1548b729727))) (q (q (w 0x164a5cac2d90621 0x2e2a5cbc5fd032a 0x543ea4b998e06 0x2e6e45c8019001e) (w 0x1bfa5cec78d05c1 0x2c842394b9f8cc6 0x1a644c04ba18d32 0x2e2c17b86f89747)) (q (w 0x25da5c5c6b10e06 0x108421d4ba596be 0x2c8457c8470974f 0x1c441738ac69753) (w 0x8941738ab89757 0xc6255cc711045a 0x2ebe11a8bad828e 0x8d420b814716b1)))) (q (q (q (w 0x10a43da42358e3a 0x179437247b588fa 0x29408f809e96b3 0x47e1ae837e813f) (w 0x2ec6200840b10b9 0x1b4a5d9c39909d1 0xf1c2984bb58d6a 0x2ee62fe8596976f)) (q (w 0x2b1a5ddc01516ed 0x13cc3d44bbd8602 0x13cc3d64bbf89f2 0x645814bc189f2) (w 0x19a423c4b0391f6 0x10a423f844c9787 0x2f1e3808960978b 0x14d25e4c4c10a61))) (q (q (w 0x13242984bcb87ea 0x8b411281c6979b 0x11e43348594979f 0xd5c1af8b8e97a3) (w 0x6400a87d2971f 0xcec1c04bd391de 0x2f5e35386c497ab 0xc9c0ae89d5073d)) (q (w 0x16c42a94bd98656 0xdfc01983768aa7 0x2f761a4837697b7 0x1b2a5efc0db089d) (w 0x81c3074be18546 0x2f9657689b317c7 0xde2579caf3178d 0x2f1e038833b081a))))) (q (q (q (q (w 0x24825f3c5ff13dd 0x2825f4c5d309c2 0xc0437b4beb810e 0x1c243504bed8c02) (w 0xf6c3084bef8d0e 0x2fce13b882e97e3 0x1bfa5facb470621 0x2d342994bf78a42)) (q (w 0x2fe60268334969b 0x171c11e879b0f91 0x2ede5db85348f93 0x6aa3bfc77f0439) (w 0xf142c14bfb80c6 0x2d365a68bfd8792 0x2825ffc2370c9d 0xc4a600c0a3005a))) (q (q (w 0x63c5be4c038426 0x1a445b44b7d86ba 0xcc4068844096d3 0x164450b8592980b) (w 0x139a50bc6870dba 0x5f2273c4ed072a 0xb4041417d867a 0x2892016c0a10146)) (q (w 0xffc2a344ed827a 0x20a604c513180f 0x28c0ee8035077a 0xf7c1b44035813a) (w 0x302e33a844e877b 0x28f2606c35d14f9 0x1c6c3684c0f8d26 0x304e26e844a9823)))) (q (q (q (w 0x2ae260ac5cd0da1 0x15ca55cc68f0bf2 0x14c54e4c178b6a 0x30662e78640953b) (w 0x20da60dc4c91075 0x66a60ec82f0b42 0x307e02f82050b1e 0x189a610c7071479)) (q (w 0xfe429a4c2387f2 0x309e2778962984b 0xdea0bec33f02f9 0x1e5411e4c2987d6) (w 0x167c41b4c2b8e62 0x164a617c831185b 0x14c2618c5910b1a 0x15442b84c338962))) (q (q (w 0x30de2a88738986b 0x30e607680f30a9d 0x112a61dc42908e9 0x30f6245817d82fa) (w 0x30fe06e80db0a9d 0x188a620c19914e9 0xf3c1ea4c438416 0xf561c884e4879f)) (q (w 0x3116242835d06ed 0x2b72623c4290891 0xdc04d4c498d0e 0x121c19e84488137) (w 0x5f6243817c9897 0x30ea626c1fd0335 0x166c2b14c3b81f2 0x13c42984c4f8a9a)))))) (q (q (q (q (q (w 0x2d041894c51896a 0x104c2a34b418572 0x126c21e4c538902 0x34c21f4c558926) (w 0x10fa62bc31d0642 0xc741908c59819a 0x31762a8866e98b7 0x4d407f4c5f8ce6)) (q (w 0x1132631c0cb18c3 0x19d4632c4490076 0x31a609b853498cf 0x4dc635c0cb01fd) (w 0x31be0a180fe98db 0x1bea638c4f709d9 0x120429f4c738c02 0x6dc3d54c758826))) (q (q (w 0x31de0a485408f57 0x31e638d84190a89 0x181463dc3590b21 0x17e437a4c7d8d1e) (w 0xc7c4e24c7f8d1e 0x1a545b34c818642 0x17fc28886fa9907 0x35c1598252990b)) (q (w 0x322619e844e990f 0x5ea645c69508e9 0x1a544a84c8d83ca 0x15b62b6845092a3) (w 0xdf2647c5150df5 0x148c37d4c9186ba 0x2f7264ac5ff1927 0x12042e98bdd97b6)))) (q (q (q (w 0x1b4a64bcaa90826 0x176c33c86b10596 0x326e3b181689933 0x327606582c104a5) (w 0x15ca64fc55112c9 0x19ec55e4ca1867a 0x32962438c649947 0x11d2653cc5b10e9)) (q (w 0x11ca654c47307be 0x21d2655c68b08fe 0x1a1c4a24cad98ae 0x31263808c48928b) (w 0x2af2657c6890d41 0x113a658c6710912 0x1132659c44d076e 0x5242a34b899712))) (q (q (w 0x11bc02e8472996b 0x1a2c214847f196f 0x120c39086a09973 0x17342b84cbb8d16) (w 0x32fe12d8570997b 0x14fa660c4ef0a7d 0x197c3504cc38a26 0x1bd45f186f8998b)) (q (w 0x332619e856e998f 0x3222568c42915a1 0x19ec57b4c898cfe 0x332e214847d15ef) (w 0x333625584a50899 0x3052667c51f12c5 0x64454f4c158cf2 0xc3a54fc3610aa2))))) (q (q (q (q (w 0x334e15d8cd1826a 0x3356287848112c5 0x257a254c4a91321 0x8c432049918bce) (w 0x336619e844a99af 0xc4a66dc50d0a7d 0x17345da4cdd8272 0x337e0f585e0976b)) (q (w 0x15d2670c42d1911 0x144c2a04ce38aa2 0x339e282898899cb 0x1bea54dc6791535) (w 0x1b42674c3d907b6 0xd742cb4ceb8cca 0xae44fb45978d2a 0x32d628a8cb493ef))) (q (q (w 0x14d2676c2b504a1 0x13044ef4cef8962 0x33ce200863e99e3 0xf6c31c4cf58c06) (w 0x20143bf4cf78c82 0xa8c187477f9112 0x4144d1853499f3 0x33ee19e83769347)) (q (w 0x15ca67ec3570802 0x180c31c4cff82c2 0xc742ce85608c07 0xcf46234d018646) (w 0x10bc28c8472988f 0x341621784729a07 0x15ba683c6690add 0x195c3348575191a)))) (q (q (q (w 0x34262098380991b 0x9ca685c2b3061d 0x1c0c3684d0d8d32 0x343e33c86b10b9a) (w 0x28c21aac1f906a9 0x19ec2244d118d26 0x1c144904d1389ba 0x143437a4d1589ba)) (q (w 0xc8c18f8afc9a2f 0x34660f1817a95fb 0x9cc1b082450635 0xa240ce887f02ea) (w 0x346e34985510aea 0xad415881ef0f55 0x193c12881c7051e 0x222c40382370486))) (q (q (w 0xc8c44488050642 0x67414447ab871a 0x5840f287ab04e6 0x92418185750ade) (w 0x162a3d5c89d0d26 0x1bfc13985e50306 0xc8c18f86630cd6 0x346c44287ab0d26)) (q (w 0x271444e833d05fe 0x13bc07282490606 0xc7c190846308be 0x21f23d5c67f10f2) (w 0x21d434d87ab090e 0x82c43b47ab98ae 0x71c18d816d0356 0x1654303836106e2))))))) (q (q (q (q (q (q (w 0x19ac1218245122e 0x271444e82ff04e6 0x63c243887d0286 0x21d444588070d2e) (w 0xc8423180e518ae 0xc3a68dc825063e 0x94c32780fb052a 0x1da43b982a50472)) (q (w 0x15940fc816302a6 0x22142ce8ab50b06 0x118c3d588811a36 0x22244028321063e) (w 0x21e4191831d000a 0x210413b88248f57 0xbfc13947ab8f56 0x11f43d548058d26))) (q (q (w 0x9ec41247ab994e 0xde23d5c7ab10b6 0x10145f34ca780e2 0x1eca5f3c70f0722) (w 0x229c00a800f0032 0x347610086109a37 0xe041f0805506d1 0x1a3c2c84d1f86ee)) (q (w 0xebc249838e9a43 0x2dee34a8b7a9a47 0x25024e6c6971399 0xf40bd49418912) (w 0x15c439c81e11a4b 0x17344b986d10cc6 0x7e40a94d278e2a 0x21fa694c5830b0e)))) (q (q (q (w 0x100c55b4d2b8aa2 0x31c06c8740956f 0x291e0578a469a5b 0x339e26b842f19cd) (w 0x199432f870514fd 0xffc20480149a5f 0x199454886d89a63 0x303a548c6690cae)) (q (w 0xa5c0e34c0f85ee 0x34ce36a86d103d2 0x2f4e477800f17a5 0x311a413c82704a5) (w 0x1a944ce4c478cfe 0x5b411381aa933b 0x136c4ad406f80de 0x34d664d877692b7))) (q (q (w 0x34de10483e70c1d 0x269269cc3c506a5 0x27045a74d3b8962 0x34fe2db8ad29a7b) (w 0x350637f84ef08c1 0x1fea544c1951511 0x255c23047fb84ee 0x350e0bb89a892af)) (q (w 0x3516214847d1911 0x28f26a3c66912c9 0x1b626a4c5f90d1e 0xc4c25885b50546) (w 0xfe40a285350c4e 0x15445b34d4b8432 0x3536258852e96cf 0x353e35284f70dc9))))) (q (q (q (q (w 0x11ca6a8c4c11245 0x62c5dc4d538902 0x2ee609981048317 0x355633f833d08a1) (w 0x1652679c5ff19e5 0xe026abc19106c2 0xed42b74d59876a 0x35762fc8a169ab7)) (q (w 0x2c326afc48d0d41 0x55412a4b0d897e 0x5463fd87ff02a2 0x95a0aac3eb06ed) (w 0x358e1518d61817e 0x276a52fc0bf14bd 0x32c0a84d6589ee 0x15220a8c7fb0ffe))) (q (q (w 0x27123fdc413090e 0x1ffe5b783c50c8a 0x14ca544c6971511 0x95a6b3c4ef07d6) (w 0xf6c3094d698566 0x19026b5c6390c82 0x2af26b6c5d3081e 0x2af6214867b08f6)) (q (w 0x55a6b7c35d1a55 0xefc66f41578646 0x2f1633a8bc499bf 0x3262655c4291955) (w 0x1c0c6a44c998e0e 0x311e23e8c469a93 0x2a1a421c4871085 0x167455a4a878e1e)))) (q (q (q (w 0x35c62ce8a80956b 0x30c25b5c59d16d5 0x1a3c5664c318d12 0x312e33f8c4a959b) (w 0x317a5dac6791769 0x1a6461d4c5f8d12 0x33f623e8cfc9877 0x2022691c5a51a45)) (q (w 0x166c57f4809890e 0x2d262ce8b4895ff 0x2f9a579c6b115e5 0x23fc49b439b8736) (w 0x2bee33d8afa926f 0x2b923f2c70f0fc9 0x1a4c5c54ae58b4a 0x2f963488be49717))) (q (q (w 0x349a588c5a11621 0x196c5674be78ce6 0x2dc60e58b70959f 0x325a5d9c3911765) (w 0x2c0714c978e36 0x1c0457940e181c2 0x272e1d289ca81c7 0x2bce41c80750fe9)) (q (w 0x349e41c806d112d 0xe3a53dc0af14f5 0x15b26b9c4b3097e 0x1b5436b8b5b0cca) (w 0x2d6e00c8bba8adb 0x30aa5ddc16504a9 0x1c144d94c2b82a2 0x35de58386d09aeb)))))) (q (q (q (q (q (w 0x15226bcc3b90dad 0x104c2a24d7b882a 0x2ce63498b389afb 0x191c41385ef0dc9) (w 0x54412b825302c6 0x1cf42f7877a9aff 0x191c11d82390dca 0x5442dd855f04aa)) (q (w 0x8743bf87829b03 0x8045f8477f82a2 0x2de646b8b788f07 0x360e35886930cdd) (w 0x36162ea82cd0dad 0x361e20984870a7d 0x10946c4c0e708c1 0x1e543bc873109e2))) (q (q (w 0x26d23cac1510666 0x243422f80e7069a 0x1efc28049b582a2 0x227447c85018f0e) (w 0x1a4421784789b17 0x132c504843a9b1b 0x364630389829b1f 0x1bbe37786ed0cdd)) (q (w 0x2a526c9c5b7189d 0x6400d49c39386 0x36563f98015001e 0x365e0f881f90c49) (w 0x29fa6ccc47b1a25 0x73c5724a7f85e6 0x1b226cdc6210c4a 0x4fc6014d9d8572)))) (q (q (q (w 0x1a541ae8a789807 0x329e19f8ca694f3 0x367e35584fb0dc9 0x25da6d0c7a706a5) (w 0x368e0a884fb09fa 0x3a36dc2390db5 0x2ce2208c411080e 0x176c3684da58e0a)) (q (w 0x19a42284da7910e 0xe942984da98caa 0x1c5449f4dab8a66 0x544502493f8d16) (w 0x287e0a88a1e940b 0x1cc2446c1511119 0x544003473182a2 0x1cd60a88734800f))) (q (q (w 0x1d0256ac15115a9 0x54439b474182a2 0x1cf60a8873c8e6f 0x1df23bdc1510ef5) (w 0x5443bb477d82a2 0x1cee0a8873a8eef 0x6da3b9c1510ee5 0x54459241b782a2)) (q (w 0x1d560a88754964b 0x25da5d2c1511749 0x5445b2497782a2 0x2d560a88b5496cb) (w 0x2cc2599c1511665 0x5444134b3182a2 0x34b60a88d2c904f 0x1eea0a8c1511a69))))) (q (q (q (q (w 0x1cf43bd47bb8f12 0x1cf43b781529a6b 0x36be3af81689b5b 0x36c61fe821312ed) (w 0x260a6d9c5511595 0x36d65bd835d04da 0x36de0f281d90c75 0x36e603487310e89)) (q (w 0x36ee3bb876b02a5 0x36f627884b30a61 0x6400780150fb1 0x102c31b4dbf9192) (w 0x1d041c74dc18ba6 0x371609e8bcc9b87 0x10c434c80f108e5 0x104c2e686409b8f))) (q (q (w 0x35e61db8d789b93 0x282a4cbc667132d 0x9c2bc4a0b82b6 0x1882013c25104a6) (w 0x372e2f686e5078e 0x37360dc81c1059d 0x3a401181cb104d 0x373e07f810504ae)) (q (w 0x1a540c883670b29 0x13d427887ac9ba3 0x133c06b8a449ba7 0x375e17b86fe9bab) (w 0xde2040c1eb0101 0x376619f844b005e 0x376e34180dd08a1 0x36ca6eec18f0b31)))) (q (q (q (w 0x1b5c47b4ddf8d2e 0x37862d684b10982 0x16c42d6867f1991 0x2b2a6f2c8d71bc7) (w 0x63c41a4de78d2e 0x1eb43d183529bd3 0x37b626185349bd7 0xcb42204def8276)) (q (w 0x16bc6474df18ae6 0x37d62df89769be7 0x2572599c0c31665 0x229c45c8df781a6) (w 0x9ec41a4df9865a 0x37f63488bf69bf7 0x19ba6ffc1410a69 0x16c42d984290d32))) (q (q (w 0x1522700c683047e 0x37a42c94e03829a 0x37a62d785b10d2e 0x28ca6d0c7411b41) (w 0x1664519c2730696 0x16c45654e058d2e 0x34942b74acb8b5e 0x1a3c6104d258ae2)) (q (w 0x16cc2778a309c0f 0x2c41934e098b5e 0x19ec3684e0b8076 0x15c2706c5ad0b66) (w 0x7140e188d702d6 0x379a0b5c5b10b5a 0x36620e1c5b10b5e 0x10a463241c58852))))))))) (q (q (q (q (q (q (q (q (w 0x37726ccc4dd0cf6 0x379e2d885af0d2e 0x383e6fd813510d5 0x37ec435820b0626) (w 0x384e13b88509c23 0x21ac7088e158566 0x2a5c2284e119bf6 0x16cc28686fe952f)) (q (w 0x19b46a94e178b5e 0x386628a86fe9aa7 0x5aa70dc1430625 0x158a0b5c8d70d02) (w 0x379270ec1d103ae 0x1a4468b4de58b3a 0xc3268bc5af0b66 0x7ec4bb4e1f856a))) (q (q (w 0x388e3a087a69c43 0xb54712c0e504e5 0x384670888349c4f 0x1b12714c1430621) (w 0x38ae5a786a70972 0x323e2d782d5191d 0x25da716c6930de9 0x9fc41a45eb8bd6)) (q (w 0x38c635286c69c5f 0x10f23cac02b0f29 0x58412b4e33883a 0x16ec2dc89769c6b) (w 0x16cc3498a2a9c6f 0x16bc31c4a2b8b5e 0x38e64778e110b5a 0x14d271dc03902f5)))) (q (q (q (w 0x1fcc0a08e3d8992 0x384431d83eb082e 0x2cd271fc5ad0b5e 0x2322720c69901ee) (w 0x1c7447b87251c7e 0x2eea71fc8ef10d6 0x17c43724e43819e 0x38fc71c4e4589f2)) (q (w 0x143c23d85409c73 0x2e9e25c8ba69c7f 0x38f2723c73b0f8d 0xfac20988c90286) (w 0x38442d685af0c76 0x392606982569c7b 0x23ba725c4fd071d 0x5aa71ece391c7a))) (q (q (w 0x3444288b5516d6 0x23cc44585a301a6 0x19ec5784e4d9c5e 0x229c25f8e4c95e3) (w 0x40c08280bf15e2 0x320c47184b111ee 0x229a726c5af0b62 0x1a6411e8b35087e)) (q (w 0x2b40728d290a9a 0x1e8c39b80ff066a 0x2f045aa876b0f32 0x13bc249888b0b46) (w 0x393e27b88b909f2 0x229c6f18b5311ad 0x393c25f83a9075e 0x238c726806700ca))))) (q (q (q (q (w 0x13e427b88b91906 0x14d429987f30926 0x16bc31d83eb082e 0x23ec70885b10b5a) (w 0x1c6c46481430e06 0x10fa727c8ef11ee 0x35cc56a8d2d1592 0x5ac4538851097e)) (q (w 0x194471859d1bca 0x393464187f300ce 0x222c2d885a3082e 0x384431d8e2f11e6) (w 0x13dc45c85ad0b5e 0x14d4299849309f2 0x50c727863b07d6 0x1c0c38d88fb1192))) (q (q (w 0x23bc70885ad0b5e 0x38f441a863911ee 0x16b42d788ef1c72 0x34c56d48ef9c22) (w 0x384616b8b869bcb 0x296a71cc1f90ef9 0x1df456f4a5b8902 0x16cc17f8e189c7b)) (q (w 0x1b12726c6930b5e 0x248a727c6a70926 0x22e2728c90d01f6 0x13045e48e511bfa) (w 0x2b7a6fec5af0b66 0x394e2988533096a 0x395607380e90e81 0x395e35482ad0d8d)))) (q (q (q (w 0x179c72cc1c311c5 0x238c1a58de69cb7 0x10945388de788be 0x397641a88ef0d56) (w 0x323a72fc59f1cb1 0x393447d4c8f8e0a 0x383626e8e0c9c9b 0xc4a730c27b10d5)) (q (w 0x398e41a81351c2a 0x23bc7178e5f11e5 0x37ec4354e5f906a 0x1b5a731ce631bf7) (w 0x36ec2c24e658546 0x29c44ab864301d2 0xb5c72c8e678bce 0x397c41a88ef0b46))) (q (q (w 0x39ae64788fb1cd3 0x2d7c4878e671bcd 0x20d472f88ef0b46 0x8541078e6b1c9a) (w 0x23dc41a8e6111de 0x10c6bf8c9a9bcf 0x3fc0828257004a 0x222c2d180d31bca)) (q (w 0x214452588a711de 0x1ddc07b850f04ee 0x323c47d869905ae 0x20d42d18309060a) (w 0x323e477820f042a 0x23bc41a8e5b0dd5 0x345e3828d169937 0x345c47d8c8f1935)))))) (q (q (q (q (q (w 0x326e0e68976991f 0x379c45c8c8f1bf5 0x323e47b88c91cc6 0x1a9416c89f71cd1) (w 0x1a4c70c4d7f91de 0x23ec16a85af0b66 0x35fe4648c8f1afe 0x35fc6f3c90b1c99)) (q (w 0x29c26bfcc8f1192 0x1c4c5154e198d4a 0x70c4718e1911f6 0x23bc64788c9106a) (w 0x39626bfcd7f10d6 0x1a94477883514e2 0x1a6416a8e1711f6 0x323c6bf88b91192))) (q (q (w 0x323c6f388c89aff 0x1a545654c8f9afe 0x20d26f3c8e31aff 0x320c4714e179596) (w 0x23cc2d885af0b3e 0x2b7c2994e599c5e 0x54c43587710286 0x161407481f704f6)) (q (w 0x29c42f3864312ae 0x168c72e8de911c6 0x323c72f88351116 0x73c3104e5b91de) (w 0x1dc456f86251cbb 0x7dc0268dbb02a6 0x1aac35685850b06 0x238c53885e70c86)))) (q (q (q (w 0x396c45c86991c2e 0x323c72f888b0b46 0xcb44ae4e5b91de 0x1cdc1a580d106f2) (w 0x1eb422f80e701d2 0x12cc20f890d091e 0x149444585a3086e 0x399e45c8e2f191e)) (q (w 0x15842c1804d0f29 0x168c5a4854d1502 0x235c71788f31116 0xc4c30e861f1bc6) (w 0x229c33d86d90546 0x16b42d988b91cce 0xfac29884b11b56 0xfe43f9807507da))) (q (q (w 0x23bc0a18533106a 0x19f44284795991e 0xa8c15886d90fe7 0x16b42d982150626) (w 0x238c29087949ccf 0x1bfc610886b1596 0x16cc72d88fb0d26 0x397c16a88350b5e)) (q (w 0x1c1c37b4c2191ee 0x39a62d785b30d22 0x25fc47d87071455 0x37a4471879510d6) (w 0x1e564778c2111ee 0x25dc36c82a50fe5 0x12c425983ed0546 0x36ac1878215041e))))) (q (q (q (q (w 0x50c71485310a66 0x222c2d685a30b66 0x308447b8c8f11de 0xa8c33d86d88fe7) (w 0x14c418788a70962 0x16b42d981430fe6 0x1fce61088f7191e 0x23bc41a897f1bcd)) (q (w 0x23ec1798e689457 0x1e543f9886b1456 0x1e5672f8c2111ee 0x1fce4718d7f1171) (w 0xac5a789bd0665 0x16dc2a68c4f1622 0x1e2c3cb8de311ae 0x23cc0e188e30362))) (q (q (w 0x1bdc3978303114e 0x16cc47d869305aa 0x23bc30a8e2f0b5e 0x1e5435f8c8f0a4a) (w 0x396c47d8dfd106a 0x6c6647879505aa 0x70e2608e511791 0x34f23cbc137191d)) (q (w 0x14cc6d58b4d096a 0x2c4401587970a62 0x235c2db854d189e 0x238c0e188a71bc6) (w 0x222c2d188b91bd2 0x23cc3ca88ef191e 0xbb443541c39c5e 0x1e5e5e48dfd0286)))) (q (q (q (w 0x27a443582ed17ed 0x1e5c4538e0110a2 0x242c47d86930386 0x1e542d785b30362) (w 0x132451341b1991e 0x6c672f81b08387 0x39c07480250e81 0xe3c70780ff020a)) (q (w 0x222c2d184fd09f6 0x37ca3cac3a90362 0x3343ca88fb0e0a 0x368a3cac8f71192) (w 0xc4415b82a7041e 0xbac4358135061e 0x6c4477888b0b46 0x1c14716479785aa))) (q (q (w 0x1e524dec5af0b66 0x257449183a90f2e 0x23244de88fb019a 0x1e560d884ef11ee) (w 0x368c1d283af0c41 0xb5c09a8313042a 0x222c2d186e305b2 0x15023cbc1b111de)) (q (w 0xc2431283eb090e 0x6c427788ef0262 0x383438f886b09ba 0x1cdc02088089457) (w 0x373c05f80cf0186 0xa8c44585a3102e 0x13742d6867b0db2 0x121c65148178b66))))))) (q (q (q (q (q (q (w 0x1ddc40b8e1297ef 0xb5c5158313042a 0x23bc2d186e305b2 0x13bc4de88fb106a) (w 0x19ec36c82a30362 0x21ac2d984dd0b5a 0x21ac6688e0d0e3e 0x383436c871f0546)) (q (w 0x1e5445384dd0cf6 0x232447b85ad0b66 0x95c01588268f2b 0xc1410a885115b6) (w 0x168c73182d904ee 0x23ec41a88ef1116 0x205e47b80cd1a2e 0x20d440b8e15061d))) (q (q (w 0x33407f81050086 0x1e5445c8e0f1bf6 0x32dc3c948179192 0x10a46cc86991b8e) (w 0x22e440b88a708f6 0x23dc0d884ef0f2a 0x1a4c70447939192 0x28fa3cac4f711f6)) (q (w 0x8fc3378817883a 0x1a642d885b30cfa 0x26f60d887951172 0xa8c10786db0ef5) (w 0x37847338625177e 0x168c2588527097e 0x1cb40a181b11116 0x23bc30a8e2f0dba)))) (q (q (q (w 0x2b52515c5250606 0x11044ff83f30056 0x179c5158535087a 0x238c44585a309f2) (w 0x1e5445c86991c2e 0x3fc08280430362 0x50c4de885101a6 0x1a6451845a391de)) (q (w 0x1e542d188b911f6 0x6c427785af0b66 0x168e3c988f71bf6 0x1e560d887951171) (w 0x1e540d884ef1c81 0x168e3c985a3114e 0x15bc4288e591bf1 0x235c0b586791bc6))) (q (q (w 0x16b447b85a30b42 0x23bc71788f30b62 0x10542a245a3906a 0x1e5613b88348f27) (w 0xb54187488b90a2 0x26f6601806891ef 0x16f436283a50c41 0x168c3cb89a4874b)) (q (w 0x23ec34986fe8f2f 0xc3c16a87971457 0x13bc2d785b3056a 0x222c2d188b90362) (w 0x1e5e41a8e611c1e 0x2142445c0f71495 0x168c352879514ce 0x222e34c888a9463))))) (q (q (q (q (w 0x229c46481b109de 0x232472687971462 0xb6416b877a8f2f 0x28ac4ce85a29193) (w 0x13bc2d785b305aa 0x1e5442887970362 0x13dc4c887f29457 0x168c51581b1106a)) (q (w 0x2c5a3f9c79711de 0x23ec2d785b30d26 0x28ac4f4886b0fe6 0x13bc3cb879510a2) (w 0x273a0d8c5a30362 0x34c565895d0ca2 0x39646f188b9114e 0x238c46b816b10a2))) (q (q (w 0x16b40d8859f0b42 0x23cc47788350b62 0x2a2c48c416b9c5e 0x168e20f8d8e8363) (w 0x54a2d6c3cd071d 0x60c2c445af8ee2 0x16ce32185848b63 0x2f2a3cac5e714e2)) (q (w 0x7ec2c24797898a 0xfac1bc47f383ee 0x321c32689d8906b 0x16602c812890a3) (w 0x34e41a983cd0c49 0x39c07487350f42 0xd4e20f890d08be 0x21ae1e883c70c49)))) (q (q (q (w 0x2322449c13f1125 0xc7c1a948a7856e 0x36921a9c41f08be 0x21ac1a948b98a2a) (w 0xe3c3a380690432 0x12ec26687410e6a 0x10fc07380e9004a 0x33407f8105087a)) (q (w 0x107c4128833026a 0x235e7118d3886a7 0x118a471c70515b9 0x23be72a874106a2) (w 0x23ce1978b630875 0x16ac0da87750c9d 0x26d41a68b4a836b 0x23ee1e689528eeb))) (q (q (w 0x1a24e7c4fd08be 0x1dd43d64a2b827e 0x107c0038737036a 0xdec209848e836b) (w 0x4d4082477586fa 0x1dd4525c0631463 0x117a565c4550696 0x3a40da4b179a72)) (q (w 0x4d425d80ff01ce 0x10f421f83a9063a 0x20f20dac54d083e 0x31541c78b8b09fa) (w 0x118c22f8e5509de 0xcb421b883b1596 0x10f421f83a9063a 0x5ac3fe8833083e)))))) (q (q (q (q (q (w 0x2d8e387883c9697 0xcc434d8a6d1695 0x6d25a5c41f087e 0xd4c20f843f0662) (w 0x6d61248b4b106e 0x1b1a1a9c2ff1a91 0x3340da4b4b8b8a 0x218c45c8872836b)) (q (w 0x3fc72a8d729717 0x107c21e852909ea 0x308627e8b8a9797 0x6d4647c2751045) (w 0x345e536883a836b 0x34f636c86a30dc9 0x23b26bfc6a90d8d 0xea46154d8f8c42))) (q (q (w 0x37860128c2a9b4b 0x243407380e91462 0x10fc1d48825036a 0x2b226f1c41f087a) (w 0x118c08083cb004a 0x37a601281049bcf 0x10fc21e8bcb0a52 0x392c41e4bcb883e)) (q (w 0x20ec01288b91caa 0x20b409a8a73020a 0x378c62a8de71796 0xea44198825036a) (w 0x6d620f843d087e 0xea44868c551bcd 0x29ce20f843d087e 0x14d20dac1b5191d)))) (q (q (q (w 0x5e42a74de38746 0x6d606681b49be7 0x21626fcc6c304ad 0x37ee42b88491172) (w 0xb6a6fec11104ad 0x392c6fd4e0183f6 0x30aa704c84f1caa 0x383618f80e901ce)) (q (w 0x95a707c1430a69 0x16b2709c2b102c6 0x232437486eb092e 0x384c72a85ad8e7a) (w 0x39c1d480d30662 0xea47064e1581d2 0x1a6c0da82889c1b 0x34c25d843c9c2f))) (q (q (w 0x388e0da841f1042 0x7bc41b8ac10469 0x58c2af877b0c42 0x4443ef82570db6) (w 0x34c3fe88330266 0x36043104e2d82d6 0x4140318775106e 0xf344a9883b1c5a)) (q (w 0x388c4da838f1a72 0xcb44198455086e 0x117c1a5843d0752 0x3a4073873d1c2e) (w 0x10fc1988e550f4e 0x243420f882101a6 0x388e412869b036a 0x388c41e88b91a2d))))) (q (q (q (q (w 0x6d4416882101a6 0x38340158dfc9c47 0x3a47118de1020a 0x2094486845f01ce) (w 0x34c21e843f0752 0x38360da841f1042 0x40407f80471455 0x28ae3a48e5508c6)) (q (w 0x3fc023813300d1 0x1d2472a84630202 0x10f41d484fd071e 0x34c21f833118aa) (w 0x2c1468b4e23883e 0x388c41e869305da 0x20840698833104a 0x385c70684ef036a))) (q (q (w 0xac6fe8a409a2f 0x20946fece55004a 0x10244dc4e2d81a6 0x15146be86530cc6) (w 0x1c4c34988b90df2 0x38b41c784fd107a 0x29cc417814b05d6 0x13bc62a8e171a2e)) (q (w 0x20cc412882d1c1a 0x10fc1d4832d0962 0x107c41080d3087a 0x2084399816b036a) (w 0xae45a541b5836a 0x345e20983769697 0x1a3c2fc85151365 0x35fe1548d7e9c1b)))) (q (q (q (w 0x16522d6c7410b59 0x16a43274e178332 0xf343104e2d8b56 0x2140304e2f878a) (w 0x1ab414686e8810b 0x39361e285329c83 0x396646188b911bd 0x200a72dc69304e5)) (q (w 0x1a4c51e8c0f05da 0x200c17b4e5f82d6 0x1eb2730c16b05da 0x396a731c4cb0972) (w 0x17342b94e619cc2 0x10f46d2843e9ccf 0x125c14786ae9b4b 0x215c6878852851f))) (q (q (w 0x232a24bc8591096 0x2ce2357c7050e06 0x38d44fc4e698e06 0xa8c71a4e6b8546) (w 0x173473589729cdb 0x26cc14b89789cd7 0x5640f0865d158e 0x173433c8e670ade)) (q (w 0x25e60b586b11536 0x2b1e38d871d10c5 0x3462737cb3911a1 0xbb45824d19806e) (w 0x39c64328b058d26 0x218a739c71f11a1 0x21ca73ac7070e0a 0x392a739ce751ce6)))))))) (q (q (q (q (q (q (q (w 0x15445c94e4b89f6 0xbb437c4b938d1e 0x39cc73742ed8d26 0x13bc27a84fd119e) (w 0x212438d88529ceb 0x8f43cd87649cef 0x20fc35882ec8ecb 0x198c2b74e7990b2)) (q (w 0x39f632e856e9cf7 0x216441f87071cf1 0x39fe2ed817a9cf3 0x19e4740c5510add) (w 0x24be425884d125e 0x71a173c16b05cd 0x5ac17241c782d6 0x26fe0b589be85cb))) (q (q (w 0x27ba4dcc16b1371 0x5ac17b49ef82d6 0x2b060b58ac085ef 0xbe24ddc16b1375) (w 0x5ac00742f982d6 0x25660b58958801f 0x52115c16b0455 0x5ac00c401582d6)) (q (w 0x8d60b582348033 0x2f3a5d5c16b1755 0x5ac55c4bcf82d6 0x2e3e0b58b8e9573) (w 0x303a699c16b1a65 0x5ac6984c0f82d6 0x10460b584109a63 0x375a5adc16b16b5)))) (q (q (q (w 0x5ac5054dd782d6 0x282e58c88f482d7 0x207c40c8b931025 0x1f6a5c9c15b1022) (w 0x39e442b4e83801e 0x3a1600c87c49cf3 0x3c00c80150fad 0x3a261a584629d0f)) (q (w 0x3a0e00c80151d05 0x3a2e0b785d10ae1 0x3a360b785d10ae5 0x153a747c0d710b1) (w 0xbe2748c00f0032 0x1246944bed97da 0x3a4e15a86ca8093 0x40c3a0804708c5))) (q (q (w 0x107c0a180c51caa 0x3a563238250818b 0xdea74bc2770369 0x547424e9980ea) (w 0xac43bd4e85801e 0x34c4244e9b854a 0x3a7e74a86c89d3b 0x1592750c76502d1)) (q (w 0x1c0c4bc4ea38a9a 0x3a96069884a92f3 0x107c753c0cd0879 0x3aae2f286fa9d53) (w 0x312756c2b112ed 0x5cc67140c581a2 0x3ac607289a09d5f 0x1402759c4c31091))))) (q (q (q (q (w 0x3145e54eb58926 0x3ae62618ea89d6f 0x3aa275dc0650205 0x29bc6fd4eb59d6a) (w 0x3afe74b8eb91d7b 0x3b061108229038d 0x8540b44ec38356 0x33462b8bca9d8b)) (q (w 0x83c6e74bcb9d7e 0x1abc09a82b310ee 0x13bc2808e6f1cea 0x10fc1d488cf10fa) (w 0x124c20f8bcb1d3a 0x29bc75f82491d52 0x157c0ea8dae9797 0x191c01586c70e62))) (q (q (w 0x39c6f2825304ae 0x21c26d7c0d301d2 0x2c145c54dcf84f6 0x21da737c5251b9e) (w 0x209c03e8e75841a 0x1d6c083811303a6 0x95c01587370e9a 0x39bc15981350db6)) (q (w 0xf2c23180e901ce 0x107c62b843f0a02 0x2f2c292849309de 0x133c75f80d7036a) (w 0x208a280cea9099a 0x71a5e5c83b160a 0x21ca17ac2fb05ea 0x3b1e41e8ebf84f6)))) (q (q (q (w 0x3adc6b94ec98a02 0x25403e4eb789ea 0xb54089830b03a6 0x1d343ad8273020e) (w 0x23ac39b8697031e 0x41412b8583004a 0xacc11b864b0472 0x3a40738c87026a)) (q (w 0xf2c1e8846301ca 0x34c21f83a91d6a 0x3b2475b8e9710b2 0x20f47548493083e) (w 0x14c20e9c501113a 0x20fa185c4c31ca2 0x1d3674b850184f6 0x31472a8de9087d))) (q (q (w 0x74c18540c5883e 0x1d6e01589b48617 0x41429980631069 0x26d61fc87e2906b) (w 0x1d042ad828f0c9d 0x190410089ba851f 0x174c2058dc10da6 0x148c5804e518cfa)) (q (w 0x2eec1474eb58a36 0xa3e21f825504a6 0x2360c4808d00c1 0x6d20c4c2771091) (w 0x5842b1474d8e9a 0x3b2620a8e989d6f 0x3af61858e971d79 0x36fa765c2450fb5)))))) (q (q (q (q (q (w 0x218a766c51b0a46 0x3b464168ecf84f6 0x36926d7c2b51b5d 0x9541478ed38056) (w 0x41409f87ea851f 0xcb41be806300ea 0x117c1a58ed1087e 0x115421b848f1d3a)) (q (w 0x9240e9869b083e 0xc2e185882d1d7a 0xa3e21f828f0879 0x123e158816304a1) (w 0x3af476ac41f1585 0x3b5c28a8e6e9daf 0x3af2185c30b036a 0x39d40344e6f81a6))) (q (q (w 0x1cf470987470ef6 0x4140158de10e6a 0xacc09a823904ae 0x10fc1d480e7190e) (w 0x12c62b8e6f087a 0xc2c486841f08be 0x18e2185c1d31d7a 0x3a42737c5f90452)) (q (w 0xac42bc4e75802a 0x9ec41e45798056 0x3b5e1858ec69d23 0x35ca76cc3311b85) (w 0x3160a18531018a 0xacc25d875b04ad 0x74c48680e9113a 0x34c21f89d70752)))) (q (q (q (w 0x3b5c185841f1d7a 0x2b2c1e186108eb7 0x260c17d83311b42 0x34ac0c7827311be) (w 0x8dc3ad88eb0d2e 0x36bc21f832d051e 0x117c1a58ebd01a6 0x243407280e901ce)) (q (w 0x74c34d841f086e 0x3b5c185889d107a 0x39541e2838e83a7 0x3442998ae91b56) (w 0xa3e18f84f701f6 0xc2e0b085b50ac5 0x2a823adc87f0fad 0x28aa68fc2311a3e))) (q (q (w 0x379c20f84390662 0x193c05481849457 0x2b2458e89d30aae 0x1ea435280290872) (w 0x616195875a8153 0x248c1d48a2b071d 0xc7c27e84fb087e 0x155e20f81d308c6)) (q (w 0x1b1a3adc1351bd1 0x17bc3734a2b982e 0x168c20f80a8982f 0x26f451840a98d4a) (w 0x1cd42d68747056e 0x107c22f804b063e 0x16b620f8c588b47 0x1a5c69589931b65))))) (q (q (q (q (w 0x21040548a6c937b 0x1d3427d84fd0b5a 0x1f82054ce9703a6 0x3822518c13f1d92) (w 0x248c2ab83a90eb6 0x13ec2d680a9019a 0x21040e9874d09ee 0x28c408240a99d2e)) (q (w 0xd2c42485a3004a 0x208420f845f065a 0x155e1d4843901ce 0x117c06281431c99) (w 0x155c75340c5883e 0x2a448685ad018a 0x21040e9874d083e 0x75412840a99d2e))) (q (q (w 0x155e6fb80a8818b 0x168e38d84050a89 0x188a186cb230619 0x37f453945ad8bde) (w 0xe3c21c80a91c46 0x74c27e84fb0752 0x1d367548557063a 0x30542e686791cf5)) (q (w 0xac18382568eb7 0x39c6f08da5020a 0x10e418e841f1c2a 0x321c510804b0752) (w 0x107c22f80a903a6 0x3682491c74d121a 0x21941988d811c5e 0x74c07388671a56)))) (q (q (q (w 0x12c1a5831d0152 0x28c6486841f08be 0x414536c1330fc5 0x1dd46b9c06300ea) (w 0x1a6c22a843710da 0x107c22f834b065a 0x7dc585477584f6 0xd343ca8a71071e)) (q (w 0xc740e98a3112fe 0x117c2ab83a90872 0xb6a0e9c74d083e 0x74a518c7730f16) (w 0x248c25d877504f6 0x74e2ab84390e9a 0x1eb221cc16904a9 0x1d360a985578ed6))) (q (q (w 0x6d405481d31459 0x63c2c288e08153 0x6d62d485a70306 0x74e0548e97109d) (w 0x9cc2c1869711c1 0xb5463080e508ba 0x231c45c88f90dce 0x34c0da82370b4e)) (q (w 0x9ec4348a5911ea 0x20cc2d4841f0c9e 0x2a42d285ab03a6 0x248e07288048eeb) (w 0x14a447c8b0b81fe 0x6d411b877509ee 0x193c069883313ae 0x74c2d4841f0b56))))))) (q (q (q (q (q (q (w 0x201447c41d38152 0x74c48686e501ca 0x107c3278237036a 0x20cc2d485a70b56) (w 0x3b444b40a98152 0x264c2c941d381e6 0x3606074873c8eeb 0x107c486828f08bd)) (q (w 0x133403d811a851f 0x4ae69b812a9b5f 0x21520b7c16f1351 0x26a6054827f04ee) (w 0x21726d9c5fd0b25 0x144c2d14de78a26 0x37f628d885c9bef 0x2a2a704c71b1829))) (q (q (w 0x1cdc6e94a8b8bce 0x388e59185ac9c2b 0x189a6fac5bd1be9 0x17402c4e4d8432) (w 0x3a5e2ff885c80b3 0x3aa6343870b0d41 0x15ca17ccbbd05f1 0x21725dec5cf0672)) (q (w 0x37f275ec5070a22 0x137c7414dfd8a46 0xb641864ec989ae 0x3b5676a89a8861b) (w 0x3b5e15a8a1114b1 0x3b544814edb81a6 0x83c2d64ed58152 0xe041eb83689dbb)))) (q (q (q (w 0x34dc37f4edf86fa 0xd042b94d37825a 0x19a44dc4ee182ea 0x3b960158ada9dc7) (w 0x19742ba4ee79b86 0x12e44bb4ee98ca2 0x156c21f4eeb8996 0x3bb6015843e8ab7)) (q (w 0x3092723ce470b8d 0x2c5c2974c258282 0x3bbe17d8272962f 0x4aa778c18f137a) (w 0x103c2a4412b8d1e 0x3bd620586409de7 0x1adc254812b14fd 0x151c1d98ce910ba))) (q (q (w 0x145437d814b0a86 0x13bc48f412b85e6 0x3b5613f8ed48953 0x25da77bc13101fd) (w 0xd346e14ef982c6 0x264c43f4dc386a2 0x9547768da49df7 0x3bb625f8ac89b4b)) (q (w 0x369421f843d0006 0xcbe1978ed89dfb 0x71a76cc0011dd9 0x13dc4664eed810e) (w 0x1afc437870d0e3e 0x8ec197843e8e1b 0x34c20f832f990e 0x3a46304eff9352))))) (q (q (q (q (w 0x1c3406988951dfe 0x241427d84fd1352 0x2a476a88cd0e0a 0x8ec2668ee69dff) (w 0xacc6438ea704ae 0x1c3420f80d3112a 0x241427d84fd1352 0x2a476a88cd0e0a)) (q (w 0x3c0639e88c89dcf 0x34c12985791439 0x3bc634b8ef08af3 0x1d9c12b8ec50625) (w 0xea41c782b3026a 0x3b9c000843f087a 0x23f427e84fb1dfe 0x2334382871b120a))) (q (q (w 0x1c340698895083e 0x3ae44d480a91daa 0x321e64389a88e1b 0x17b464386470dc9) (w 0x26a4069841f065e 0x1ba2197c90d01d2 0xcc439e8e131192 0x39c069841f087e)) (q (w 0x243419786ab01d2 0x15e421f432f9352 0xcbc4d480d3083e 0x1c7c437871b11fa) (w 0x3b544668705120a 0x3a407388950e1a 0x29c44734c878152 0x321c11b86471de2)))) (q (q (q (w 0xcbc46d890d01ca 0x1c7c437871b11fa 0x3b544668705120a 0x276405488950e1a) (w 0x2172386c9a9083e 0x2332643c4d709be 0x8646114eb99172 0x181c1808a3c9847)) (q (w 0x1ccc4d44ec58d1e 0x4140338e549dcf 0x36bc1c78eff81fe 0x13f409a82b301a6) (w 0x12c47534f0389f6 0x1fd40a487931d4f 0x225420f84ef1e06 0x1a5c0c782729e07))) (q (q (w 0x266430982f51e0b 0x1b5c4cb8dcd1b82 0x142442e840f0ba6 0x22e440d8d7d1bee) (w 0x2902783c41f160e 0x36bc1c78e5500ce 0x36be06981350566 0x4bc32f805704e5)) (q (w 0xb3c121829b095e 0x61c08581c680af 0x195c32c8273095e 0x1acc02b86d50ca2) (w 0x3c14309405785ea 0x37046b689970442 0x142402b41878ba6 0xbd445c818710ba)))))) (q (q (q (q (q (w 0x15e40d84131332 0x12ec02b83c31b5d 0x5243fa89d70962 0xcbc07288fd1e0e) (w 0x22e44828f0301fe 0x225476a8249083e 0x233418180d30e1a 0x15e05481351352)) (q (w 0x19ac1218db3038d 0x61e34b82f504e6 0x245202bcee700ad 0x3b4c12b432f826a) (w 0x864189470d95b6 0x1b42769c7f5132f 0x19e42ec83391cf6 0x3b9e01182569dab))) (q (q (w 0xacc44a841f0e19 0x4d407f80e901ce 0x2a44d4805701a6 0x26a613d886e80af) (w 0x12ba782c0a900ae 0x2f2784c6d50cae 0x12346574f0b8cc2 0x3a41a88a6a9e1b)) (q (w 0x3c4610a8dba9e1f 0x94a789c0e70e19 0x32f440c43d387a6 0x2d646184f1582b2) (w 0x3c5e3238a7096b3 0x2b7264ccc9905cd 0x3c6635886f707ca 0x9fc39982831041)))) (q (q (q (w 0x1c643388a548507 0xa0e346827f0506 0x1c6644386b31601 0xa0e13f82831045) (w 0xb9a52ac5fb1305 0x6540c34f1b8baa 0x3c7e2ae843e9e3b 0x18fa790c27f1045)) (q (w 0x39fc2ba4f238bf6 0x18e273fc6790ade 0x2ae42fc8d491e36 0xd040bc85749573) (w 0x2c5c69687a69e37 0x2d6a58bc41f087a 0x1acc5e7833919ee 0x20b25adc5710ade))) (q (q (w 0x32f267bc63f0826 0x38d42ba4cbd8cf2 0x198c5ad4d2d865a 0x173433c8a9b176a) (w 0x2ae655c883c96b7 0xc9473f4e358ffa 0x128400a8019001e 0x1ff464c8add1e32)) (q (w 0x1a3c49989610776 0x307433c8551107a 0x181c7034f259c6a 0x1ff464c8ac11c0f) (w 0x3c9471a8c1d107a 0x3c9630385929c6b 0x29c06a804b11ad 0x10f44e2890d0a5e))))) (q (q (q (q (w 0x29e26184f7083e 0x3561a0817519c5 0x1ff441b8b5b105d 0x20bc6e4882c91af) (w 0x3ca61008a889e4f 0xa0c795c27b1071 0x215414088389e5b 0x49c284892c9e5f)) (q (w 0xb9c7034127825a 0x29c2496cac10596 0xc7c49e4e078c86 0x2f3c2fe8cf6927b) (w 0x38d671a883099ef 0x2d6c425859d014d 0x2a462d873310a6 0x3cc620f8b0698b7))) (q (q (w 0x1b5c6fb85d31ce9 0x90c150810b1e62 0xbac18c8bcf0d6a 0x9ec069882d0296) (w 0x3cce13d88369bef 0x9ec4104df79bee 0x9d462d8df71e6b 0x37de13d87fc98b7)) (q (w 0x746154c5b98b6 0x39fc1d480e901ce 0x2574196843d121a 0x20bc41880d30aa2) (w 0x3cde20f88251042 0x37a64ae8de91855 0x133421e4f3981ce 0x3cda79dc41f1bd2)))) (q (q (q (w 0x2a42d0859f04f6 0x20c279ecc5b04ea 0x235c55c8f3f8b3a 0x3ccc054827b0ffa) (w 0x167c13d8e3491af 0x3cf413a80a911ae 0x2ae6209899891af 0xc647948b0712b1)) (q (w 0x20b433c814b05d6 0x3cea71ac82f1062 0xc7407f80e901ce 0x9ec71a4f2992ba) (w 0x235c27b841f019a 0x316c05485a10b3e 0x2c1441e4c5b9bee 0x3cb462d88d709de))) (q (q (w 0x276467b48d784f6 0x15544108c1d1062 0x157412b4c5b8b3a 0x107c13d8c5a99ef) (w 0x2f3c7934c5b8152 0x34b62a88d2c9c6b 0x20dc2cf883112ba 0x20bc33c89d91c6a)) (q (w 0x38d6054841f1042 0x25741968b070eb5 0x9ec71a4b07883e 0xb141518ac118b6) (w 0x235c6fb82c9019a 0x13dc79b48d79e5a 0x20dc41685550b3e 0x3cb413d80a9183a)))))))))) (q (q (q (q (q (w 0x316e46b871f0e3a 0x236646c859f11a5 0x29ca62dc27518b5 0x1c1c7484e3581ca) (w 0x2f3a46bcc5b11ae 0x389c5104c5b976a 0x157450e890d046e 0x34c05484f712ba)) (q (w 0x61c072890c9d23 0x167443388d71006 0xa0c46b886f0152 0x29561ac8a549e4f) (w 0x3cb626b84df1601 0x47458086b31e11 0x3cb436b8d7d0ba6 0x3c9c277818714aa))) (q (q (w 0x3a4443184131332 0x167443389dd0d2e 0x2a4411883f1006 0x3c2646b828310de) (w 0x34c7848b0710c9 0x3892784c8d7107e 0xc9c1038a73048a 0x26f406a869706c2)) (q (w 0x19e44ee8d2b1bbe 0x16842cf886510ce 0x216c0698f0910da 0x208c41f880310d2) (w 0x235c141886f0152 0x3940c34e258dba 0x12bc5804f099006 0x71c368829b0ba6)))) (q (q (q (w 0x62c33186550cd2 0x24341a584ef10fe 0x3cb44cc8f0908c6 0x295474888630826) (w 0x21b443389dd0d2e 0x200c20f85a10b3a 0x21bc0548823107e 0x243646b8e250506)) (q (w 0x167c4ae8d2d10cd 0x19e40698b0710da 0x2a441f890d10ca 0xa8c46b828310de) (w 0x1754737490d9c4a 0x219c2fc8e5f160f 0x243443988230b3a 0x235c141886f0152))) (q (q (w 0x19e42e68d769a5b 0x107c0698d2d10ca 0x243443986b1107e 0x5ac7924d2d91ae) (w 0x271a712c68f038e 0x10cc58089c78672 0x3894123c2470cde 0x3543e0816f18fa)) (q (w 0x19e454f868f0aa2 0x16842cf886510ce 0x21cc3588d2d10da 0x2a44018823121a) (w 0x243614188d710de 0x1902696c4011e45 0x34b4580840b0ba6 0x200c35986b51d82))))) (q (q (q (q (w 0x33479886d49cdf 0x16744338e6f0cfa 0x21bc054890d1046 0x218a784c8d70506) (w 0x17f41108aa1014e 0x200c42d8f091376 0x16744338823121a 0x235c141886f0152)) (q (w 0x21cc75a8c7e814f 0x219c7378e51014e 0x2a4401859d1046 0x243414188d710de) (w 0x2cfc1ba8ec2814f 0xb1c11086390c82 0x15c43318a9b1376 0x173441181731cce))) (q (q (w 0x235c40180a710ca 0x3162053c90d0cfa 0x21944338eaf065a 0x21b42d0859f1046) (w 0x107c486867d014e 0xa0c46b886f0152 0x277434b8e90814f 0x2b1c054859d10ce)) (q (w 0x1afc2d0886d11fe 0x29c141886f0152 0x20fa1bac8d7107e 0x235c0538ac70e66) (w 0x24367588272814f 0xd8410387c1048a 0x377c4de86970696 0x35436e89dd1a56)))) (q (q (q (w 0x21b4411859f10ce 0x1f0262cc86f0152 0x2a7c63e8e25048e 0x316443986b10d1e) (w 0x219c2a880d502de 0x29c436859f1046 0x200c1ba88650cf2 0xa0c46b886f0152)) (q (w 0x29c13b8822814f 0x17540e340a791ae 0x198c35a8b970dae 0x76c31c42478daa) (w 0x17ec63d42838baa 0x8140fe863886eb 0x31666fe8b3891af 0x15c41b981d90c81))) (q (w 0x15c21b9c7391a4a 0x20f263dcd2503b2 0x1ccc4104e6f98e2 0x3abe34686a09d23) (w 0x1c543388f09891a 0x1e47 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(19,247607957346947703477347958790),(22,62871669684270893737582734),(26,66800826099900788803485832),(36,10847153946333888954391),(43,74959636293042663605313601),(44,999908529421893767),(55,779215655408902277),(64,130305819279501),(66,7305658333200229924999),(70,7305698876042572267655),(72,1144052860663316666),(77,53198824209243672341971077),(79,7674638251220450508936),(83,139094060081216),(84,66527433515093),(98,490925348289396781),(106,1099005318040723589),(112,14228553877),(113,9408979025203169960124),(143,1040450275608494216),(147,8301890615515527954574),(149,633902378285781181538300862584),(168,32040223829836485148057604),(169,161631296610310),(170,118760544960593),(171,218259904036963),(179,1315079681447600132),(180,1315106069726666756),(181,1040433780048076967),(183,1139536614974136489),(189,810742502202318980),(190,68010194880076613185478804),(191,1026919682362613892),(192,1026919682631049348),(194,7305671841799350550630),(195,8892371069611067850902),(196,123156644495412),(197,9076883578782177681577),(205,1035923583082487942),(216,38387564232378275183771710),(218,92919940604008),(219,1806001728584532012),(225,8389402718),(226,1139534415213011140),(227,102266259734690),(233,136349576364152),(257,83018967040070),(277,869296994543485073),(282,9335137974922719281297),(286,1459221259950268420),(291,5192923330552647033851778346483874),(321,9445872508952139767981),(327,38387305919408949462474773),(334,9076897086833086128283),(335,563017031214342189),(360,138551351550132),(361,136903761657952),(366,9445872510600199241915),(367,7674777876553801015436),(370,106115691282594),(371,1148524020670759074),(374,1153061709118423233),(375,495453140528439366),(378,12819202210),(379,140200551743650),(380,77380661402831873436385442),(389,1067443828376248418),(390,572024227247915055),(397,80273342496835),(402,887298196832829572),(403,896305396087570564),(404,950348591616016516),(405,124804368744580),(407,46733606690838),(409,1459212463857246212),(410,1468220762757849094),(420,1026937276964839556),(425,140204713058535),(426,13503584177088541343783),(436,1035945575865442438),(441,42540346789296202858649395718044156072),(442,1108018014988288207),(455,15053020595190753755202),(457,923326993851793540),(459,932334193106534532),(461,9408974517204422500559),(462,986377388634980484),(463,119860593524899),(466,4612235519711716900941),(478,1035950524204638342),(487,38387453479846891496267846),(489,633901773896676292338353848340),(490,1008927827197329615),(510,277330608654923736974124138512),(520,1013429776952729733),(538,981902380739747986),(540,88255274419400942658158596),(549,990910679573102740),(553,633901773527669425848832401556),(568,999917878962077846),(571,123709488226454),(583,454899300049502253),(587,66497561474192870334038068),(596,122601385386006),(627,138553499295956),(630,53332622876737),(640,98967388422196),(641,311992929939422362203222278210),(679,92368775725188),(681,15436906723),(683,10884056434532395089986),(684,4501496501875354517541),(685,3726688205987186515988),(694,5192923329947630627136762545610900),(697,129757741613220),(700,2028451431028251208374657097023494),(710,1121523314164293729),(715,130857387614374),(721,76473450434700800018735264),(726,4685981960860726591535),(727,224853215207430),(728,752161617890566214),(729,554003234286264358),(739,13429734148748914294828),(740,13429788193594314162220),(741,13429788191944442740780),(751,1080994217999302828),(752,1135039063399170220),(753,1135037413527748780),(757,18777597050402363529304283675741339692),(762,15053047628335000698926),(763,1148541614467235975),(769,9445818463005751771311),(774,1144046262788341966),(775,1080995317645164718),(776,1144046262788145326),(777,1144045712428351662),(855,1157565308946219104),(862,1103494072113733764),(870,53332153114644),(875,1153060608667254972),(877,46733271195701),(887,77682892848727232232439986),(893,1153061708313116862),(894,1144045712428294318),(902,2028451434957260099604201764700166),(908,42540427918934314938687739277767868480),(920,1751936540138848260),(921,53332153114677),(922,1769950938648330244),(923,1787965337157812228),(924,1121526064957112516),(925,1751958533056086060),(926,1823994134176776196),(927,3318039),(928,1842008532686258180),(929,7748447747163028619411),(932,3350793),(934,262470492037476332792386478086),(935,3318029),(936,3350797),(937,3186967),(938,3173137230899041058820),(939,139104663568468),(940,3350807),(941,9445872508951536042180),(942,3318043),(944,3219749),(945,3252517),(946,1319609671501783044),(947,3350821),(949,3252519),(950,3285287),(952,3350823),(953,1769972931565568044),(954,628947897750357090495676924070),(955,1783483730447679532),(956,14352044320389790793794),(957,1819512527466643500),(958,1842030525603495980),(959,2271773491464582780496249394085892),(961,1144046262788169905),(962,3350833),(963,14499618272979467206722),(964,14794766178158820032578),(968,3350847),(969,9445746397716004733073),(970,4685981958661636603942),(971,563003284902903825),(972,3252549),(973,3318085),(975,3187015),(977,3252551),(978,3318087),(980,14942340130748496445506),(981,14563614787),(982,14610298737421724516418),(983,80273342496875),(984,1026900988382969956),(985,954843394345042004),(986,127008492937429),(989,12876304794493026664514),(992,864771401797632064),(994,1134987379439861884),(996,33853944789819434383802372),(999,1143994578694602878),(1001,1080944183911415920),(1002,963850593599782998),(1003,1035908187637710950),(1004,1008886589873487968),(1005,810728206269186100),(1006,54429382639636),(1010,631425893485978637699567075476),(1017,468430992672546863),(1021,9445818456959310536864),(1023,4685909891720273322016),(1026,140199679279254),(1028,9335065928322052685958),(1035,14160765013),(1043,2150098844208105591415719610859524),(1050,65289300052602024003633172),(1057,1085493419378909320),(1064,53332018733109),(1070,1117012568181407864),(1077,508963938873499696),(1083,35737685065760),(1085,127008761233574),(1087,127008761233577),(1089,77380587633871627382128813),(1091,633901773896676373164203933900),(1093,123709958054101),(1094,17282012711237326575327518455906025508),(1095,8855473082259450224692),(1097,62126769553425),(1099,1116972980930379896),(1101,8855464075059792781364),(1103,9372026978707803414633),(1107,14905541226988472623165),(1116,17114833121),(1124,14905541226988472623148),(1131,1153054011597119655),(1132,8855473108647326589028),(1137,9408979023552627589310),(1143,123616465476733269268643844),(1145,3837377684775725842509),(1147,105007723020320),(1149,572025878461669447),(1151,1157494381789184064),(1156,463924093772251215),(1157,69827377741886),(1158,74355948470779702850265158),(1159,69825297276990),(1160,140754200223957),(1161,9408812373322977894598),(1162,46732801212438),(1163,130857387319462),(1164,572024230469492798),(1165,1153061708313116883),(1166,1013432525396541492),(1167,51682885394454),(1168,9445881522748330311893),(1169,140199679279127),(1170,9408839395470833500310),(1171,972894631594729605),(1172,4026966066),(1173,5570568245),(1174,9408979015304142626978),(1175,626456903884949910397247062068),(1176,977386680309416000),(1177,9408979022452780179644),(1178,1116981226327769152),(1179,544751650374046837663964233792),(1180,12950091770787864870978),(1181,9408979022454189686972),(1182,51682885673027),(1183,1139547611097399511),(1184,1153058410315129045),(1185,1148541614803321025),(1186,1148557009912496344),(1187,4464621033075656753200),(1188,7932847631706153353351),(1189,9335151512112632447172),(1190,1017919075747807296),(1191,1108012517094514854),(1192,1040450275608510614),(1193,69827377872990),(1194,9076811512942943682710),(1195,572017632124526614),(1196,633901773675207329297907171490),(1197,9003024536647971258573),(1198,47834460618772),(1199,69827377872958),(1200,9445881522748867313852),(1201,122060287959175),(1202,125909249728676),(1203,9408979022453115945148),(1204,8412724170455587283040),(1205,990910679573176468),(1206,105007722922016),(1207,42041906573270440252408935167459459104),(1208,96113661366432238636785710),(1209,9445872508951536042172),(1210,139104663273524),(1211,262470492037476332793191841836),(1212,9408979020804116955332),(1213,9408924976506190790818),(1214,77078356138432821710004386),(1215,572019281996005438),(1216,1108004270019068039),(1217,130857387475110),(1218,130857387475113),(1219,9076770979995400429718),(1220,9335052421375286984858),(1221,77380587521269540660576461),(1222,46733808001044),(1223,9445881507353825247392),(1224,572025879736934462),(1225,1144046262788087982),(1226,9445818464105330745541),(1227,508942496047562769),(1228,9445872508950126370985),(1229,572008835561537558),(1230,69827377766453),(1231,563012082607030332),(1232,47834460635158),(1233,7969876198701979140116),(1234,69827377725500),(1235,9194176534),(1236,136350784225344),(1237,74357940935341590908985522),(1238,45633759518740),(1239,999890936833163406),(1240,172882053839387668386208036979474164097087),(1241,9445881522749001547998),(1242,7084198304779726364736),(1243,1080990362527146085),(1244,76171329727819428086251716),(1245,1139514621721690274),(1246,9372026980363983503529),(1247,76171182104325592368906373),(1248,11990861078954968186946),(1249,37783101313563761207377956),(1250,572010484829143110),(1251,1139544861513105613),(1252,76473634987712128721838227),(1253,468429892288651341),(1254,9224471042172615540923),(1255,572025877991931983),(1256,73753182891143736221933650),(1257,69827377856604),(1258,76473634987712128990462130),(1259,50583239802933),(1260,53332018872373),(1261,53332622934081),(1262,127006479278144),(1263,563000536660975669),(1264,68725986828341),(1265,1153054011731607725),(1266,1031448573777313925),(1267,53330676531260),(1268,563003284097843253),(1269,1153058410315284693),(1270,140754200477909),(1271,77380550699847784177729740),(1272,1148555905367113890),(1273,562985691106377760),(1274,9445854497302811836500),(1275,563017031214440493),(1276,77380587570812985120686244),(1277,508960090515308561),(1278,114905475416096),(1279,414377898519330836),(1280,127006949048406),(1281,74357940935341591244529842),(1282,2576168110887181895000463889670188),(1283,10133700628),(1284,563017029805252677),(1285,16912310364),(1286,131404458352762),(1287,563017031214735452),(1288,67623992074260),(1289,7084360464604760604757),(1290,563009333223923732),(1291,1148554810150936802),(1292,554002134774620228),(1293,68725651431484),(1294,46732801359908),(1295,314470321470415540720478142508),(1296,69825297104947),(1297,53332018872340),(1298,53332622876704),(1299,6510329948),(1300,6510329941),(1301,8449491581454282342460),(1302,50583374045237),(1303,1126004373065261210),(1304,3910998008641085620268),(1305,74356280566222827522080855),(1306,572025879736918108),(1307,2039860),(1308,122602056810528),(1309,9999482902),(1310,9445881522749001547966),(1311,6510256210),(1312,29139205685253),(1313,68725651243059),(1314,563000534983155732),(1315,999887088206897294),(1316,16711483456),(1317,9194446868),(1318,1144031964371361887),(1319,9224480056518695886995),(1320,1148553160883421371),(1321,16711581748),(1322,132506654990502),(1323,69827377668156),(1324,563017030878896181),(1325,1013430876867526816),(1326,1099004218328064164),(1327,990910679572062229),(1328,1067415241476603952),(1329,9002984003701568995476),(1330,8389140528),(1331,68727664713781),(1332,495453140528291910),(1333,4058752127208035762198),(1334,105562780467233),(1335,8389320789),(1336,572024230469492830),(1337,32040223960462316294815764),(1338,1121523316177813670),(1339,74357239914028594649227462),(1340,1040455223679320279),(1341,9076770979995400183955),(1342,118761685827731),(1343,9445881521099733999809),(1344,495453140528439334),(1345,5192920848324896149784143857320140),(1346,77380144799411771899838671),(1347,9408924968811891458255),(1348,130857387729071),(1349,4686026999605779816518),(1350,9445746396616225038496),(1351,9445872500154570481824),(1352,626468994951359375908892221589),(1353,9445746394417134698656),(1354,563017031214735420),(1355,4949452701291341344343972727504932),(1356,65289668996529733468471428),(1357,9445872513900143747260),(1358,1108012517093875847),(1359,1148544913941799047),(1360,1153054011731746992),(1361,1148548762367180966),(1362,9408852906269715513494),(1363,127008761372838),(1364,1153054011597529264),(1365,9445881521099733713007),(1366,1040450275138142343),(1367,9408852906269715611798),(1368,4685981960860727042096),(1369,9408965512753543889007),(1370,544992186539229222),(1371,1071978770998018193),(1372,9445872508951267221673),(1373,1085491219751551112),(1374,1139534415213011092),(1375,1099010815599329485),(1376,1139516821281816738),(1377,68725181661237),(1378,1108016365720871110),(1379,1157564208629153856),(1380,262473514794756239832709087236),(1381,614091105088482638371077234708),(1382,1148550411634622633),(1383,9261305965378909757502),(1384,1098996520874180756),(1385,4612172464368527310884),(1386,262468981064678267941168398340),(1387,6510256196),(1388,1080994217999302821),(1389,382843355748802580),(1390,9445881522749001416894),(1391,123314603042287727034376258),(1392,4169459613798752714829),(1393,9261373529272213880982),(1394,307042076661112988414421516332),(1395,69825498669088),(1396,572010485097603104),(1397,1153061709319692478),(1398,9445881522747390746814),(1399,140204712845505),(1400,1139531666433941652),(1401,136348636741648),(1402,1148536666665402575),(1403,1139529467276443853),(1404,1117015317564457080),(1405,1139547059596730488),(1406,572019282063188035),(1407,572019281996062790),(1408,981897982156210240),(1409,1144034165945630846),(1410,140204712902849),(1411,77380661434357071431966889),(1412,9445881489759759892640),(1413,1148515772654682132),(1414,508960089911697440),(1415,9371914346387263750270),(1416,4612231016111485501508),(1417,563003285440167968),(1418,572025879736918076),(1419,2069045968353243100729199479398406),(1420,8389484636),(1421,972895730905170070),(1422,68725651284027),(1423,8389361723),(1424,1117010915222388856),(1425,69827176046639),(1426,262473817100029646078455365636),(1427,69825296998447),(1428,9999482888),(1429,1098981675319459988),(1430,1148557009375445207),(1431,307042983687519092713074475052),(1432,307042983687456031321362907180),(1433,3099395315891592929286),(1434,1108007568553975958),(1435,9408979023553701462238),(1436,140754603188446),(1437,58830852235300),(1438,9408979020803647135934),(1439,1139542110049312935),(1440,563000535318634528),(1441,1004420927289540672),(1442,9445701345220748083264),(1443,468430992873758767),(1444,544994935452770340),(1445,563017030409134125),(1446,3837386691975785865248),(1447,1459212464192790532),(1448,9445881516150924902576),(1449,486445941273698372),(1450,262470492037476332790708486148),(1451,96114288681857373589422126),(1452,75264155684656062900478046),(1453,77380587593330981445533858),(1454,8523702366),(1455,69825297129531),(1456,1157565308946219072),(1457,1157557610486235262),(1458,3431436709216217350150),(1459,1108016365720871127),(1460,1148550411634622679),(1461,544992186538844167),(1462,9445872513900345000045),(1463,572024229395554336),(1464,563007134804353069),(1465,572025876515348512),(1466,4612172464368527114300),(1467,108312969494662),(1468,1026940575633997924),(1469,127008023158934),(1470,1148550411634532521),(1471,1108003718585270438),(1472,972895730300346391),(1473,9076798002144061317270),(1474,58830852235332),(1475,69826370846779),(1476,623995532539951399431013286036),(1477,1139516267297505344),(1478,4949442797771027124376360593703044),(1479,8043748802220791185540),(1480,2271899778577775274351287710793772),(1481,734156016010969188),(1482,571992890025566240),(1483,1108018014988288175),(1484,1148557009375109293),(1485,981902380337037398),(1486,1801509124409081902),(1487,9408947493957323702462),(1488,74961592143371466978656376),(1489,118761685926023),(1490,21103644601263457654040081686669410348),(1491,68725584339012),(1492,74961370777932934717407352),(1493,77078097884006443927306402),(1494,9445602264933595480209),(1495,9445818439365111021713),(1496,1117025213370474616),(1497,138553499295951),(1498,9445872508951535780027),(1499,53332488609824),(1500,1342316552),(1501,454892702778163205),(1502,132506520756388),(1503,122408425186410819356295234),(1504,119688342092277903713206338),(1505,9076820523440733208726),(1506,1121517267924459668),(1507,972890232742617221),(1508,563003286044188704),(1509,1148539962045464640),(1510,68725987065888),(1511,1085473625552068770),(1512,74357461301979076122427542),(1513,1080983771162443888),(1514,972891882479747205),(1515,68726725247067),(1516,42041825443638678169279933591151755396),(1517,118761216065669),(1518,8412688191693260423366),(1519,73752444949314404689027219),(1520,103912238317660),(1521,1080995317645164735),(1522,633902378470248625024578281678),(1523,76473745654667421699965096),(1524,9445881522748665798861),(1525,7674638264415596716172),(1526,633902378359595188227398795426),(1527,1148554810553671896),(1528,1144046262788169902),(1529,15302303844),(1530,31435871794158843363450912),(1531,1139534415078768788),(1532,1468220762757849127),(1533,792726454291169289),(1534,468430992672694351),(1535,98414478770258),(1536,7674638256168252850309),(1537,35738154803217),(1538,55531511914501),(1539,9445746397715736682656),(1540,1153045214162182304),(1541,9187451443338951557268),(1542,127008090284179),(1543,9445881522748464136354),(1544,76473782561672966145056988),(1545,9335065929974743072916),(1546,9445872513900143747292),(1547,572024230469156911),(1548,9445818459157528420528),(1549,138549740183645),(1550,1080989266169765993),(1551,131404995559591),(1552,76471642072747396636991552),(1553,4169450606599229415441),(1554,62128917282833),(1555,118761685311583),(1556,108864805601361),(1557,30225949706249592599789572),(1558,1080956277666685031),(1559,1080990365681393769),(1560,1121527164602957921),(1561,121502545199136),(1562,1099008066954502308),(1563,1121526065091354820),(1564,11275526276),(1565,972895731307823239),(1566,75263749797764388233715860),(1567,959366237707739270),(1568,1121523316177813639),(1569,797199263834407016),(1570,1121523315238371524),(1571,125908847091925),(1572,1148557009912316094),(1573,1031448024491663570),(1574,1035925232349929606),(1575,508966138433806372),(1576,563003285842878496),(1577,9445818456959444770976),(1578,52232909922324),(1579,5704802357),(1580,9445881522749135487096),(1581,633901773564567400001813487778),(1582,75566940623003906559590578),(1583,9224493560170953719986),(1584,4362256404),(1585,4362510358),(1586,9003002018649834406021),(1587,9187469459386929922181),(1588,6510313552),(1589,3557031958),(1590,6509994006),(1591,53330676203540),(1592,572010484829167681),(1593,9445881516150320775343),(1594,9445818456959444811991),(1595,8302034753247350751377),(1596,76473450434700800018350225),(1597,73753182891143742128267432),(1598,140203236540623),(1599,9445881521099398504670),(1600,69825498636355),(1601,130857387704535),(1602,9445881516150522241214),(1603,9335169517714511872120),(1604,1031443076219551892),(1605,8523368657784919343254),(1606,8449559153044570308740),(1607,12148080704),(1608,1040450275608395912),(1609,1153061708312993982),(1610,1153061708514320574),(1611,626470506071762926246175490224),(1612,9408979014204631015586),(1613,2150158270771006118243477641109550),(1614,8389042226),(1615,127008962683044),(1616,129757741752484),(1617,9335065929974743187604),(1618,9003024538846994514053),(1619,7969952820925654245509),(1620,9076770979996205965462),(1621,1121518367436087446),(1622,14227628085),(1623,1153058410180960472),(1624,9335174021313602404500),(1625,9002984002601856114836),(1626,9445881507353825247377),(1627,9076798002144061571207),(1628,1121518367436087431),(1629,1121530463808921815),(1630,1139543212245663908),(1631,9003074083391570157749),(1632,9445746396616225063007),(1633,9445746396616225063119),(1634,1153058410180837587),(1635,633902378359595187678180262094),(1636,1099008066820260053),(1637,139102651064525),(1638,9002997515050206584980),(1639,118761685901447),(1640,4362584124),(1641,8389140542),(1642,15101255815),(1643,9445818463005819019433),(1644,1031445275444158612),(1645,77380661308244735987212496),(1646,35738154827793),(1647,138554573168781),(1648,1031443076219043987),(1649,1099005318040944804),(1650,8302025743848535875744),(1651,1139534415481462938),(1652,1153061706366836926),(1653,9445872510601273245907),(1654,562985691106394148),(1655,121502545084448),(1656,563003285440045109),(1657,1153061708514320560),(1658,1153054009650970799),(1659,3874271156978548383764),(1660,103908211408928),(1661,1031443076219535558),(1662,1085493418707820751),(1663,129757741613093),(1664,544994935452770371),(1665,1108005919353659542),(1666,9076798003793396162710),(1667,1099008066820137156),(1668,1085491219751534728),(1669,35738289086496),(1670,968378385436033174),(1671,1148557009375502556),(1672,140204511707358),(1673,9335065929974743187652),(1674,1148557009039925461),(1675,1085491219751551172),(1676,98967322140813),(1677,981901280825409620),(1678,1144046262788145329),(1679,42540184495352216104079571086353113257),(1680,1148548762367180998),(1681,15053034108739421585474),(1682,73753182891143742128226472),(1683,1116972981131706488),(1684,10847153946333888954374),(1685,127008962560169),(1686,1153054011261837488),(1687,1148557008301613246),(1688,123709689569415),(1689,633901773896676362166604251298),(1690,262463237744553761983627837444),(1691,5172633493308612027649046307143830),(1692,1468229559052197894),(1693,121504558719036),(1694,626471413061253009550160543838),(1695,4612194982366664163364),(1696,631424986976139899957829845014),(1697,1139536614974202029),(1698,125908511531156),(1699,125908377297060),(1700,1148557009375518910),(1701,626473226744648405331644784657),(1702,121502545199184),(1703,572025879535558743),(1704,563003285574426644),(1705,9076811516241478312086),(1706,1031445275242807444),(1707,1108012517094137991),(1708,1067471872701530248),(1709,9003042556543770403012),(1710,1148554810352263394),(1711,1153058410315284705),(1712,81917643235364),(1713,103913848479780),(1714,572010485164728385),(1715,122609573044256),(1716,35737684967444),(1717,77380624486822979638263982),(1718,9445872508951267483824),(1719,127008962699433),(1720,544996034964398118),(1721,864784046382120980),(1722,9408979023553500029150),(1723,633901773896676370955582980116),(1724,1153060606586691772),(1725,9445746396616224669841),(1726,9445818456959444811936),(1727,68726725025851),(1728,14942254549157745410052),(1729,9408979022453182972082),(1730,9445872508950931742893),(1731,9445818456959444811989),(1732,51682885648403),(1733,76771438557433324471173196),(1734,9408839397120100843670),(1735,8854932610720404930640),(1736,1148544911861473446),(1737,563012082741321764),(1738,981897982155816976),(1739,508963937866604583),(1740,9335065929974877429893),(1741,20605326119329653072614739004164243522),(1742,563017029805154349),(1743,69826371084375),(1744,30830486412040401280090116),(1745,2576128491667288936085707345477676),(1746,2028451434957260068077355105665030),(1747,633901773896676373163666931885),(1748,1022438075987951764),(1749,53332622811168),(1750,2435177404754204606468),(1751,17614096576441723353625926315521794065),(1752,152464114477142015958780054190553332850734),(1753,9076883578784056729766),(1754,130857387614421),(1755,1085498366040055973),(1756,2435051291319650533380),(1757,3910970977696532979718),(1758,436899197473169440),(1759,1008926177124515936),(1760,1153060609002946765),(1761,2150190460839210870385628521054212),(1762,68725987065921),(1763,122060287959187),(1764,9445872508951536083120),(1765,4686022496006420889679),(1766,105565801316527),(1767,138549807513664),(1768,1040455773166313607),(1769,119687567288493311217205314),(1770,68725181481013),(1771,77078245480485829779751074),(1772,8117540287063663362181),(1773,8117526774614708363397),(1774,9076870067985174806697),(1775,130857387729065),(1776,30225949706249592599814150),(1777,436899746557763616),(1778,46733808074805),(1779,9150598493086273863800),(1780,2028456387624480567727800325390342),(1781,262474119257666047147430658054),(1782,53332018855968),(1783,53332018855953),(1784,8707894617271704395796),(1785,8449424029661579591814),(1786,2535581007852476998544656895000622),(1787,1581219),(1788,4612176961917619044372),(1789,810717210481524788),(1790,1148554259388268664),(1791,53332488618001),(1792,1432205708694642746),(1793,77379554481080115716956305),(1794,589329282504707858800415850583),(1795,572019281996046430),(1796,9335178533710396661980),(1797,7342691439533838475398),(1798,9445881522748665946337),(1799,53332488618049),(1800,69826370871355),(1801,454899300049461268),(1802,2150175607069896720337864199553028),(1803,1108012517094375559),(1804,572025879736934494),(1805,53330676514864),(1806,468429893160902701),(1807,562985691710398512),(1808,2251609936497372893390938420232236),(1809,4686022496006420889647),(1810,77077544414110445611589794),(1811,1107983376008601623),(1812,53330676531248),(1813,97927603561242183510564868),(1814,7181320242),(1815,508966138500735047),(1816,69827377856572),(1817,116004651442196),(1818,45640860850603674967752724),(1819,2292182188181463838263381710028846),(1820,15089936610131060293671),(1821,810742502202318997),(1822,2292174757820739162940200808988716),(1823,8302025743299115614368),(1824,69825297096763),(1825,55528894382085),(1826,572024229798355023),(1827,277331515939669825596911108140),(1828,46733271146532),(1829,123315119551120691188826178),(1830,4169450606598088564753),(1831,68726725271643),(1832,77380587633869975966884002),(1833,1010196855158174857030877593632),(1834,1842020080779714564),(1835,68726724976693),(1836,1139536058506838112),(1837,1148522370530853014),(1838,4169459613797343174701),(1839,9445881522748464136256),(1840,9408641212894684561472),(1841,119688268305299409180672066),(1842,1153060608667254845),(1843,1139543212245418148),(1844,140204713058526),(1845,633901773564567414845756317716),(1846,103914922221588),(1847,9371702647514003578945),(1848,9408979013656820613184),(1849,1157564200911634496),(1850,119860593524904),(1851,9482765963555997745204),(1852,8191165085937522180148),(1853,1130537662728151236),(1854,1112523264218669252),(1855,76473007717332334281031812),(1856,1099008066954502340),(1857,981897982156111924),(1858,1135026966690889852),(1859,1035947774888738918),(1860,109407246106646),(1861,9003096601389706879145),(1862,1085493417432424617),(1863,1144013269855019029),(1864,810740298413695061),(1865,563009333223759925),(1866,67623992074276),(1867,77078171670992086292332664),(1868,936857587298934929),(1869,14905446628856040955950),(1870,1008905279020638229),(1871,563000534983155748),(1872,3689691126249694732292),(1873,468430992873914404),(1874,1026919677798555669),(1875,14831755346),(1876,1148554810553540824),(1877,1153061707239112815),(1878,17614096554156082120668584884350394414),(1879,140754200461528),(1880,83018967064646),(1881,1008905278819311668),(1882,1148540514217754688),(1883,743153319124181090),(1884,1148557009844371552),(1885,17593662578695),(1886,9408956494009484279928),(1887,139649319157824),(1888,1085469776657326242),(1889,72844643581776435227148424),(1890,1153061709319823535),(1891,17046683712),(1892,9335065932723052249140),(1893,810746348211044404),(1894,1148541065248735328),(1895,123156644495424),(1896,15033172032),(1897,74958714018894319236644896),(1898,1153060608197492941),(1899,563009331411722260),(1900,17614299425298978950484433854215503879),(1901,563009332753997877),(1902,4685981960860726730799),(1903,8486475169086804394118),(1904,129757741392005),(1905,76171329727819427079618756),(1906,3136216737647807332357),(1907,270245116042616837),(1908,135805055565988),(1909,2535563671855448907461402672087084),(1910,837764099563724943),(1911,1107983376613425302),(1912,76775645023141753129345174),(1913,77380144799410672119685280),(1914,1153054011597365424),(1915,10804707348),(1916,17614319690372888063741565640496234533),(1917,76775645059171652881203369),(1918,1182075624587606478117804563396240571059306502),(1919,15089828501748025819153),(1920,2576128482901765028581510140182532),(1921,348490354358766952841845674079255983038517),(1922,9150346227178059522133),(1923,191585055368496876405128578193570941497849747650289684),(1924,140754200461537),(1925,9113637413006729183379),(1926,1153058410180960481),(1927,495453140528324615),(1928,279806487811053695102083194886),(1929,16617114727421558199681681141203632134),(1930,9335151505515360837744),(1931,572019281996005427),(1932,9445881522749001294014),(1933,1099004218327867525),(1934,8892371071260737945750),(1935,3874271165776117669908),(1936,16711680064),(1937,139104932995297),(1940,450407797197373460),(1941,16644579448),(1943,136352394838068),(1944,121501874036756),(1945,16107708528),(1946,12953485364),(1948,2028456387624480567727800526733318),(1951,1035920281392980069)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2510434,get4 s2510434 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2510434 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20e47918e911059 0x1b9416b8a1e9d23 0x2e5c0e34f238dd2 0x23da792c6630d6a) (w 0x1a8c5ac4f278262 0x27644614b598cc6 0x3cde3078a3c9e5b 0x39d279dc4ef1671)) (q (w 0x60c2c24f3d8a12 0x14fc091829904e6 0xed45478d33059e 0x1b444438dcd03d2) (w 0x15343fe83030daa 0x3d0641b882f0b36 0x3c5a7a1c3ff1985 0x39d4204853f09de))) (q (q (w 0x1a8c359864f1e86 0x107c3468f311e82 0x179c053854d091a 0x20dc41788b9107a) (w 0x19c44168f0d1062 0x3c5e74880d70e66 0x1c5c3808e6f1059 0x35da737c0a71e2e)) (q (w 0x7bc4bb4d778bb2 0x2ce278bc1c70786 0x3b6421f4ecd9d9a 0x39d276ccefd087a) (w 0x312478c8efd8a36 0x19c42588da705ee 0x1a1c38086b10ffa 0x3cc479d89da9e63)))) (q (q (q (w 0x357c41680d31aee 0x20f435887010d0e 0x29c3388e91083e 0x1ea44644e919cde) (w 0x176c78b8e749e63 0x1b5436b86b30d6a 0x20cc15182b1054a 0x39c76a870d0ffa)) (q (w 0x36f425884bf01d2 0x107c0a189db01fe 0x315c05384f70aaa 0xfb45724dbd8ce2) (w 0x3d0611d82529e2f 0x19c46de8f091059 0x9426dece911cde 0x35c6de4e6f92e2))) (q (q (w 0x3c2663880a69b7b 0x20b27a2c3a715c9 0x36f438b8f099e12 0x25da6dec8211d22) (w 0xed44434e918472 0x3cde78c8f369e8f 0x1b427a4c297059d 0x6547774f479e8e)) (q (w 0x3d2e1078e9a9ddf 0x17aa7a6c6071511 0x36f441c45eb8bd2 0x3bbe34b8eee9e9f) (w 0xa8405d84ab0869 0x202255c243139a 0x19c40714081877e 0x29e62408a7881c7))))) (q (q (q (q (w 0x2d9a6c6c5171b19 0x11ec6cc4b678d2a 0x3d463398cae9b33 0x29fa5b2c3a916c9) (w 0x1c6c6b64a7f8e26 0x357e3398d5e9adb 0x3c6a78ac15f1e29 0x1c6c6e44f1b8d02)) (q (w 0x2e5e34b8b969b93 0x2cc256ac32115a9 0x167c5584b31839e 0x30ae18e8c2a9563) (w 0x2f426ebc6931bad 0x1afc4974bd18d2a 0x368618f8da0925f 0x30826f0c31f1bc1))) (q (q (w 0x22e47664c2189ea 0x3d4e2678a429d9b 0x37aa564c31d1591 0x16946fa4deb863e) (w 0x38de2d28e369beb 0x4aa6e1c31f1b85 0x169c2f5412b8e26 0x325e6e48c968bd7)) (q (w 0x28121b9c67306e5 0x19e478a4a0596ba 0x37860238de09e2b 0x3c326eac2c11ba9) (w 0x14fa786c6710e2e 0x36f27aac50909ae 0x4442204dbd84f2 0x3d167a286248223)))) (q (q (q (w 0x20f26dec27f1b79 0xacc0534f579d52 0x36f439988cc9eb3 0x3d760728c609eb7) (w 0x104c4cc881b030e 0x3d6c053871b031e 0x12ec6d74f5f9b7a 0x3c1c0a487f513ae)) (q (w 0x3fc22f80e5069a 0xc0c44a841f1e06 0x1c6c09a88e711e2 0x36f442a80a71e9e) (w 0x36be6de88551eb6 0x3d7c6d78eb91209 0x21547a78f5b0a4a 0x3d6442a4daf9b7a))) (q (q (w 0xb543754f039b7a 0x260c33585e504e6 0x3c0c67b843e9e0f 0x3d3c4788057083e) (w 0x33de6de8855014e 0x74c7778245064d 0x34ac06a89bd06c2 0x3d3c40d8cf711b6)) (q (w 0x149475c8daf1b7a 0x74e6de88551eb6 0x33de32d866704e5 0x1c326f3c5091bcd) (w 0x36f444a841f01d2 0x166c7ac8f41065e 0x23f447880a700ae 0x3d3c0e988e71b7a)))))) (q (q (q (q (q (w 0x74e6de8daf10aa 0xd2c4c982031ddd 0x3ae40c7887f0b26 0x15c2cd88e7083e) (w 0x36f447e88f1014e 0x195432c867911b6 0x14946d781d30ca2 0x36f47a788551eb6)) (q (w 0x260c1ee861080af 0x644030808d06fe 0x39ec36c406186c2 0x20e2046c4b1065a) (w 0x15e02b82771b7a 0x2a6c0e386631a85 0x18dc10089bb176a 0x71c35a84aa8323))) (q (q (w 0x3bbc6a189bb05ea 0x74e11f867d0aa2 0x3a197c1d70c45 0x37221eec40907fe) (w 0xd041be41918322 0x12ac7a681c6976b 0x1bea6d7c2f70aa2 0x18e427281ff0942)) (q (w 0x180460a85cd1ca2 0x1c0c3588a9b1376 0x15443028a168c73 0x36f638a8cae942f) (w 0x15a4a2c6711289 0x3cfc4174057819a 0x2574046843c9ca3 0x18e4728408d883e)))) (q (q (q (w 0x1ff45cc82f71a92 0x18e4784883c8c73 0x29c18182890152 0x18e621b80570d36) (w 0x1ff47a689bb1b5d 0x350c33e883d0d62 0x307461688310aa2 0x13dc5ae828e9733)) (q (w 0x12c25f8f38851f 0x50c147893d01fe 0x20b427b89c51aca 0x18e460e85551732) (w 0x2a420f843708aa 0x1a6c05383030512 0x7fc486428f80ae 0x17f44c1863f0696))) (q (q (w 0x104c31cc697032a 0x1a5c75382471376 0x8fc33e841f1ca2 0x1c6c02b80a90ffa) (w 0x17342098190921b 0xa243fe871b121a 0x15c34d80a70606 0xc9c2ca4191851e)) (q (w 0x74c13680ed01e6 0x20c42a88f1b0d2e 0xa240c88c1d185a 0xc0c34d843708aa) (w 0x15c05487fd014e 0x164c32a86d28323 0xbdc13485d50506 0x1ac43818d490bf2))))) (q (q (q (q (w 0xc1c50841d38d2e 0x14cc37286eb01a6 0x13dc4e283c5079a 0x12cc6f5428f883e) (w 0x11840258b17097e 0x13dc4e2828f083e 0x3d545bc46d3883e 0x191c0698ed8921b)) (q (w 0xa3c2be8d9f0dca 0x2a420f84f7138a 0x13dc5ae86d2851f 0x12c436789d0927b) (w 0xffc6724b178cf2 0x33961d18c2a9733 0xc9a49ecc571279 0x1ccc42c4daf86c2))) (q (q (w 0xd4e1a988d106a6 0x1c0c6a48b0705ed 0x3941a589a0960f 0x35260c7818710fe) (w 0x35241518655048d 0x157425882570d2e 0x2664747895d087a 0x237c40f88590826)) (q (w 0x15c0c880a9083e 0x1c6c70683530e36 0x57c566435386a6 0x16744754acd960e) (w 0x174c7324b0791be 0x16742ae8e8704ae 0x257421e84b11e5a 0xbfc78c80a901a6)))) (q (q (q (w 0x1c0c59c851b0d26 0x21326f5c057083e 0x2c1a706c84b0b3a 0x2a41a98e0d1bd6) (w 0x25a44624deb80ae 0x37ac45c8b0692d3 0xd4e02b80a906a6 0x268422f8e551c95)) (q (w 0xcb41d483311596 0x10dc069895d087a 0x37ae62b869b083e 0x24f62bd893d118e) (w 0xd2c0728f070b29 0x13dc34b89c508c2 0x63c20f88491c97 0x24f472588c29cf7))) (q (q (w 0x64420f818f1cf6 0x24f602b80a706a6 0xcb40c38acb1d61 0x34c6f5895d102a) (w 0x104c4cc869b086e 0x29c0c8818f0e36 0xa6c2574acb80ae 0x174c0e3891d001e)) (q (w 0x1f6c1238c110c72 0x3cc32a866b0cd2 0x61c6a48f2501da 0x104c52a89991d92) (w 0x1a5c0c78acb1002 0x24f438d83530322 0x3a9471a81868c73 0x24f438d84131332))))))) (q (q (q (q (q (q (w 0x18e440888d51102 0x231231cc191031e 0x315c2ce88e10da6 0xd4c05486391c1a) (w 0x230a369c057014e 0x315c46988d5051e 0x2a431c8e0d0da6 0xa3e02b80a706a6)) (q (w 0xd4c2ce88e11bd5 0x2a431c8e0d014e 0x13bc51046d380ae 0x1c3409883071afa) (w 0x3a40738de90af2 0x10f453983a90962 0x1b4c46a8ea512ba 0x18e47068c57083e))) (q (q (w 0x15c05383530152 0x3c4a147c28f0e36 0x41407f82a30086 0x107c0698143011a) (w 0x29c62b86790aaa 0x35da2bcc5cd06a7 0x1ac43818ecd019a 0x19e420f857911a2)) (q (w 0x3347944579851e 0x82c4fe86408c73 0xa8c09e86d38626 0x212438189610962) (w 0x1afc2bc8859092e 0x173433c8555014e 0x1c3224bc615051e 0x23407480e70546)))) (q (q (q (w 0x155420f80d314e6 0x399a2bccc570cf2 0xa8c196825702c2 0x19e420f808d087e) (w 0x231c2bc408d8b9a 0xd4e14785cd06a6 0x29c24b8c711091 0x34c046435386a6)) (q (w 0x4e431c408d851e 0x2346e482330fc2 0x29c147855506a6 0x9dc0c8408d8322) (w 0x71a046c08d051f 0xb7633e89bb05ba 0xd4e408859d1025 0x57c40f85f91545))) (q (q (w 0x3c195449782b6 0x236231cc0150032 0x195436a4813936e 0xacc38648818cc6) (w 0x235453980e901ce 0x1c3620f843f063a 0x10fc386855d1ad1 0x15c20f80a70152)) (q (w 0x157413b889a8abb 0x15c054808d0322 0x90c712455d819a 0x81c4de470d8cd6) (w 0x8dc17a827291b3 0x3946d28697031e 0x3a407388c50bb6 0x231c2cf857914e6))))) (q (q (q (q (w 0x1b3442488cb101e 0x2a420f895d063a 0x15742aa808d0322 0x213218ec0cd00ae) (w 0x9ca2bcc8530b3e 0xa8c11b896711b2 0x338c0b0825704aa 0x257421e832d0962)) (q (w 0x377c33c808d083e 0x2684072818f0d2e 0x15740c88d2b0696 0x3bc2366c31d019a) (w 0x3541b086dd1d96 0x268407286cd1bf6 0x64435f8d2b0696 0x14942ae8679011a))) (q (q (w 0x4d46f44191863a 0x155453980e901ce 0x10f41d48c570aba 0x29e053895d083e) (w 0x6442bc808d11da 0xc7602b80a9011a 0x2a42cf88e1014d 0x6442bc831d00ae)) (q (w 0x35c02b80a9011a 0x15c05481910af2 0x20e202bc28f011a 0x15c34b875713ea) (w 0x1b945b789b0811b 0x15c41440a7921e 0xa3e11d82548323 0x3fa18ec0e701fd)))) (q (q (q (w 0x594413455d81d2 0xb64366ce1304ae 0x157446cc2b3061e 0x20f441988250286) (w 0x34e424a845e927b 0x11823d2c7a50f52 0x1ea43d2849501d2 0x2576464830e892b)) (q (w 0x20e4380893d105d 0x26c61f68494927b 0x236046893d1041 0x20a441687171281) (w 0x1a5c02b808d1072 0x3cc07687da811b 0x26f635986d0927b 0x36f438a85cd06e5))) (q (q (w 0xe461e49f58aa2 0x1ce473f81e50d9e 0x29ce19e896513d6 0x39d2551c4070a81) (w 0x29ca565c4d909c2 0x1d5c41c88290d12 0x236046855100ae 0x2932042c06b0109)) (q (w 0x292261ec4ef160a 0x24b4499408d811a 0x31c601c844a9493 0x150a69cc34713ca) (w 0x1c7c49a8a8f1bce 0x256249ac86f119a 0x352615183190446 0x233426e84871269)))))) (q (q (q (q (q (w 0x2360468838926b 0x91c1ba85d3073d 0x1acc36b88810d2e 0x220c4904d778daa) (w 0xa22441c67b0d62 0x23434d8d7d8606 0x10943a08ade9b4b 0xfb46d089c50642)) (q (w 0x36f627b8b5d0a66 0x35dc1658f1d1581 0x51c6a482569aef 0xfe46de87df0046) (w 0x292441e8d77106e 0x14cc02180e50962 0xc7408280ff0a62 0x208c33d8c3d05d6))) (q (q (w 0x11543fe88291042 0x4dc6d2857b00ae 0x21cc68588589a93 0xa226bbc2d505fe) (w 0x14ca046c08d0d36 0x38043724da58ffe 0x95472086471442 0x1e94011878f04ae)) (q (w 0x14cc02183ed1b7a 0x41407f85311b56 0x30f441b883d063a 0x1c1c41288331042) (w 0x115404683030e3a 0x2123c7cd490af6 0x9ca042c19906c2 0x4dc3c74c3d846e)))) (q (q (q (w 0x243c1e68e208f1f 0x11842328957084a 0xf3627b8b5f1b56 0x94c17281951879) (w 0x1a5c15182cb1582 0x16d430c8d3c9a93 0x1c6c38188d08c33 0xc3c7a583109a7b)) (q (w 0x121c6bd4dbd9192 0x17641a185769af7 0x37c2264de98cf6 0x1acc2158a4f18ca) (w 0x65467b4deb8cf6 0x256618c86d512b2 0x33da3c7c78f1059 0x256636a895902b6))) (q (q (w 0x35240ae815b04e5 0xbac4acc69712b2 0x19946524d4981ca 0x1c7c26e867b0daa) (w 0x36860238da0994b 0x8ec48f84630796 0x329415182530c9a 0xbac4ac8c39003a)) (q (w 0x137438f8d490af6 0x20846a481010cf6 0x52c38f84dd0cf6 0x23604681910f1e) (w 0x94c18782d51879 0x1a5c13f886f0566 0x3fc09b80e5031e 0x6dc5ce4191826e))))) (q (q (q (q (w 0x2323c7c20f036f 0x138442e41918322 0x34740d5495989b2 0x7fe0ff81c6973b) (w 0x2340c8827f1199 0x64413f88548323 0x59412b4191811a 0x63c55c8186987b)) (q (w 0x21fc77789929573 0x1b5444086670b26 0x361a652c18f0d2e 0x36ba68ec7fb0246) (w 0x19b4122887f18ca 0xb546684d498cd6 0x1a5c07282b304e6 0x13742438d49031e))) (q (q (w 0x1d5c13f881b1156 0x9fc42a8c6100ae 0x38065f885929b5f 0x64413f8daf10dd) (w 0x646046827b011a 0x94c5b782d91d59 0x19343228425121e 0x13dc7258b5f1b56)) (q (w 0x8dc1e985309b5f 0x1ac459c880509de 0x3fc0728daf115e 0x2114450885f0286) (w 0xf4e02b8875114a 0x91c0a184f71865 0x1a5c400884910b2 0x3184713830e9c43)))) (q (q (q (w 0x94c11b8e35826a 0x388473fc2b31cf7 0x3886566818f0d2e 0x13dc513c4b1144d) (w 0x218c43982471d0f 0x2b3434b8e211006 0x4141058bfa9c43 0x1a5c73d4e8f8626)) (q (w 0x281c0c34e7b831e 0x13dc29983eb1332 0x200442488590286 0x2666566818f1cf6) (w 0x218c43989ad1c95 0xa8c4cc8e7b907e 0x26660c78acd1c42 0x38860c786971cfd))) (q (q (w 0x35942588a071949 0x3a0a752c14310b2 0x1b541dd85230a36 0x3a9435889611672) (w 0x3ab610a88c89d4b 0xfb4189830f092a 0x13dc6b285331b56 0x2c2a24ac1430af6)) (q (w 0x138444181c70486 0x3b14291851b1d06 0xa8c24a88591672 0x212442981431d4a) (w 0x388442788411002 0x12564cc818f07a6 0x164c56f8d4d1101 0x7442f285ef0efa)))))))) (q (q (q (q (q (q (q (w 0x191421282550dca 0x13dc7258e410c9a 0x216c34b88731cf6 0x353641f886310d2) (w 0x2c0409b8d771e31 0x1b541dd84d91aef 0x353436e86b112c2 0x353643183d30d2e)) (q (w 0x1b7426c84e11aed 0x1be407284a89aef 0x35dc44182f71cc2 0x39ec12986b1046e) (w 0x218c4368d4d0546 0x266424a883f1006 0xf4e0c7869707a6 0x2d7472583211b5d))) (q (q (w 0x1094053449589ee 0x13dc6d58e4b0c8a 0x210442488590286 0x18543818e21109e) (w 0x1f6a053c18f0af6 0x352c3f0806f06c2 0x21fc712816f1136 0x63c3358243048a)) (q (w 0x212442988010d62 0x26660ba89e48953 0x12a440249e58aa2 0x38844248143140e) (w 0x63c34d80a70e5a 0x29e046819107a6 0x17944c189171465 0x191448786e505aa)))) (q (q (q (w 0x12a634b84f71c96 0x82c11389b512dd 0x5bc73881ab0b42 0x95471286f102c2) (w 0x8dc3358243122e 0x4140728063100a 0x1afc47f880301fe 0x63c25488730d62)) (q (w 0x4dc585490f826e 0x243c1518253046e 0x20fc43184a910e6 0x63c0c883d3014e) (w 0x248c45740a7811a 0x217c0a1849501fe 0x196433d89751142 0x2340c78057014e))) (q (q (w 0x5841f08b9c814f 0x19ac48b825510fe 0x1e0a1e9c18f046e 0x6ac2a289830c5e) (w 0x118c03184ef0696 0x12563268101123e 0x15942b183ab1b45 0x192c1258a21182e)) (q (w 0x198c700462f8c8e 0x7940f186d9014a 0x89c0c786970356 0x89e77d8592814b) (w 0x21fc54e8073064d 0x574335824507a6 0xc9c43f43d38d2e 0xefc04e47838656))))) (q (q (q (q (w 0x42c09285df0822 0x49635a82a10db2 0x87c043809b0355 0x89a04dc125038e) (w 0x63c34b815f037e 0x1c6c4008ab8824b 0x87e26e871b1a3a 0x3a3c12181e1038d)) (q (w 0xa8c6e681351c6a 0x20040c78697194a 0x2920f0c8b909ba 0xbd444987e10292) (w 0x1a5c1398eef05aa 0x214c45c8801031e 0x4bc6f5810c814b 0x82409385370a7a))) (q (q (w 0x245c43f899305f6 0x1a5c3358243048a 0x43645c84dd031e 0x43471a82a30149) (w 0x78409a810500c6 0x63c34b821f1eba 0x15c710884509ba 0x9cc5068282814b)) (q (w 0x1252086c697030e 0x43407280ff0262 0x95c11b864702c2 0x1c6c12382a304a6) (w 0x43645c818f0d2e 0x18ba093c775159d 0x78612b82550472 0x6aa093c663024d)))) (q (q (q (w 0x63c36c81df1ae6 0x87e02b885f09ba 0x305c08080e9104d 0x94c0d5864700c6) (w 0x49c10f82a303b6 0x7240f0816102ca 0x219416a82f50b42 0x1a5c77882731dde)) (q (w 0x21b4434885b031e 0x217c26e810d07a6 0x49e45c880300ae 0x200c099809b0fc5) (w 0x29b204dc13109ba 0x368204dc09b00de 0x8ec48f84631842 0x26c15182530c9a))) (q (q (w 0x18c00e826b13ca 0x3b407f81010f82 0xf4c09380e501e6 0x15ec45c8b8b021a) (w 0x13744018525031e 0x29441f805710be 0x26e053808d0322 0x19ec4ba8e7f10bd)) (q (w 0x63c34b80570136 0x3a6c366409b811a 0x29e18386cc814b 0x39c6c0410d85b2) (w 0x94c5dd830701fe 0xa9c15b877a824f 0xc3c75683128323 0xaac15e877a83c3)))))) (q (q (q (q (q (w 0x95c0b18826843f 0x23413d809a844f 0x26e0128564811b 0x174c57b86651821) (w 0x7840d68e9a8507 0x1b403042a79b7a 0x63c254406181e6 0xc1e11c825285f7)) (q (w 0x37a1e9c4150701 0x1374625844b085a 0xc4a208c33d090e 0x125615882570396) (w 0x114a29bc68913d5 0x121c66c4453890e 0x114e26e84530a7b 0x18be43f836d08a1))) (q (q (w 0x2323bac66517ed 0x64192490f8196 0xd1c1a1839f002a 0x2d744d882a68687) (w 0x14cc27b81431b56 0x248e0a184f71aca 0x49424380611011 0xc7c190845e80c3)) (q (w 0x1b7405f8060824b 0x1864108057108a 0x61a190c90f011a 0x91c60881e91a3a) (w 0x1a5c400818f0eea 0x2fc190882109ba 0x243c4228975011a 0xbec410418780ae)))) (q (q (q (w 0x243c0c38849048f 0x234030872c830f 0x1860c3890f0dba 0x18430a82471ced) (w 0x243c79a890f030e 0x207a030c90f14a6 0xb5467c41879172 0x1dd60fd8a608643)) (q (w 0x19ac336862f1a91 0x3442317c18f100a 0x21fa4d8c6050a46 0x11446d4841d1d12) (w 0x3b407987db067e 0x18be400862f01ca 0x20824dac5e51a21 0x25d404680bf0c5e))) (q (q (w 0x18442c8057108a 0x26c4741462f921e 0x211431784d909c2 0x243c42c86b100ae) (w 0x1384741462f80c2 0x109423049b189b2 0x86404287de941b 0x28ce10c87de810b)) (q (w 0x52530c2b30d99 0x17d2536c3b107b6 0x91413945f58efa 0x2b3e33c8c349573) (w 0x173419e8d071911 0x13644434b0b8cf6 0x13642158448973b 0x3ccc4364bf78cf6))))) (q (q (q (q (w 0x329678a83529843 0x146c499897d0df5 0x2fa433d8e751596 0xb3a4bec2f3192a) (w 0x12bc44186d50216 0x1be4580865f09b2 0x2fa475a867b192a 0x37c5c64cd98d62)) (q (w 0x1ff44be4b8d8652 0x192454b4cf984f6 0x10ac3374a97883a 0x341e0ae815f073e) (w 0xf642ea81db0c79 0xca406f84509a3b 0xe7c00c800f002a 0x352633d85d90686))) (q (q (w 0xc0635883011a65 0x4126a6c64d1389 0x32c6374d738196 0x1d6c35983429b03) (w 0x1acc60a475b982a 0x3c00c80de9b43 0x36f633284489b5f 0x19ec22880bf1cd5)) (q (w 0x15dc71d84509bd7 0x38865f48ecc9c03 0x1a4c6078d1d1365 0x4c451d4d1d8bfe) (w 0x13642708dbe9477 0x3b0430181c69c6b 0x173433186b502de 0x1f942838dae8c07)))) (q (q (q (w 0x3d5458147e597d2 0x2a846b686011b5f 0xb7411084870826 0x3d0a550c4dd1b0a) (w 0xb3a6b6c4dd090e 0x304436a829b0baa 0x19ec359842b095e 0x180c3ad429b89ba)) (q (w 0x65c1b285988c07 0x1e7419941978c12 0x166636e8b8a86cb 0x121c304c3ff0a7d) (w 0x3d2430786fa8eb7 0x2bc06f4b8b9b9a 0x121c204853e9823 0x2f9c3318cbe9c77))) (q (q (w 0x2f9e2e68c1512e6 0x330a65fc6130c79 0x33146584cc3880a 0x344a658c4890cf6) (w 0x19ec1a18d4919d6 0xe7c1944cc589ba 0x344e6e68f3699d7 0x352620285130a8d)) (q (w 0x3bf26c2cd8505b9 0x123c6dd4e418a46 0x2082730c64d1c97 0x131c29a4e6b991e) (w 0x1ff44be883c9ce3 0x19c3a0497d9046 0x157473dc38f07fa 0x2b9c0658105063a))))))) (q (q (q (q (q (q (w 0x157627b85331b56 0x3944418854d169a 0x20cc41286150c5e 0x323c09b897d1042) (w 0x3a3e04480349d13 0x3a264168e89105d 0xbfc59c8c951df9 0x3be2752c83d17d2)) (q (w 0x20c42a68b49169a 0xb64598862f1ca2 0xacc573830f0626 0x2d7c5ae8c810d7e) (w 0x13dc6d586150492 0x2cc41268b489d5b 0x3ab2126c3130d9a 0xadc6014b31827a))) (q (q (w 0x3ab63ff83fd12ee 0x36ac2588d8503de 0x4f457385330a62 0x320430a87fd1042) (w 0x2cc427b8b5f16ba 0x3ab2598ce891d4a 0x2d7c2998dab15ce 0x2cc44174d8589ee)) (q (w 0xcf47004b31905a 0x198c33282cb0592 0x173433d8c1512e6 0x208c4be84f7144e) (w 0x79c016497d9662 0xcf46f54e018142 0x11426f5cc150cca 0xcf433d89f904c2)))) (q (q (q (w 0x305433285cd1042 0x3252130cdeb12e6 0x20f4565813d11ee 0x20f247bc2610546) (w 0x173433d88f712c2 0x25f413084b11aca 0x2702130c82d1662 0x14c42998b4f096e)) (q (w 0x15840b28bcb09de 0x20c42a68b49169a 0x208c41e88211492 0x209441787fd1066) (w 0x307433d80570d7e 0x7a42ef83a10b6a 0x1f7c1158bea91ef 0x208c1628ac10276))) (q (q (w 0x23dc4b9c1310ffa 0x7a42ef83bf076a 0x21c0a380a091ef 0xb1456087df0456) (w 0x1ff441b882313f6 0x177c1df83b509ee 0xefc4b988f703d2 0x23de0f485df076a)) (q (w 0x20dc538862f1061 0x1b44351883d09ee 0x23de33d88f71242 0x98447b82c91045) (w 0xbc43058c9291ef 0x8ac045802c85e3 0x4ec1f587df0117 0x2934298852f0262))))) (q (q (q (q (w 0xb141658ac105e2 0x11543fe88231596 0x2b02178c4e10962 0x22e16582c50116) (w 0x2c22162c2f111ed 0x51c16f48f78262 0x14d41f583f90fbe 0x177c0ef81eb11ee)) (q (w 0x24cc1dd84b11596 0x7ae41b867b12c2 0xb7e41882750c5d 0x19ec36a86a314e2) (w 0x7ac526883d106e 0x7ac5268a2708aa 0x98416284551046 0x1b34599856083d7))) (q (q (w 0x20c417783510a9a 0x208430f861d0c5e 0x20944178833106e 0xc3c18981f300ae) (w 0xb1660e85331b56 0x1ac427786930df1 0xc3c16a883d058a 0x2840918804858b)) (q (w 0x303c59c8087167e 0x248444383bf047e 0x20f44dd8a330d62 0x82c33d87fd106e) (w 0xc4c29983eb059a 0x9840f582a3058a 0x13bc59c883c8247 0x7ac09e8123058b)))) (q (q (q (w 0x4f416285308247 0x48e0f581230962 0x78430e8d9f0f51 0x1ffc41b82c58626) (w 0x2d7464085331b56 0xa8c091813d09ee 0x2ce2091c26103d6 0x1ac436a8acb0a46)) (q (w 0x27121dfc67b059b 0x25dc3d284250096 0x71c0e483cd1192 0x17944188e05032a) (w 0x1ba43728a7105aa 0x3b7433386a30d6a 0x18643ff86d51102 0x14c42998dab0962))) (q (q (w 0x2d7c41987fd104a 0x20f4526813d079b 0x19ec22a8837077e 0x7ec31143bf983a) (w 0x7ac09183be8bbf 0x3584228412384c2 0x39d410d842b0396 0x397c2f2860b0c46)) (q (w 0xfe456f833d0f0a 0x19ec2988533096e 0x16d40f78833104a 0x2f2a0f5c9210bb2) (w 0x30b417881eb09de 0xb2449688211062 0x208c41e8ac10596 0xa8c35f87fd106e)))))) (q (q (q (q (q (w 0x7ae09b812304c2 0x51c2f28c430631 0xfe427787df0df6 0x3aaa18cc5350a62) (w 0x23dc10586230a46 0x1a3c4188c2d0632 0x16d42588acb1e32 0x20f464c89611266)) (q (w 0x19ec3fe88371046 0x7ae091826103d6 0x30042ec817b13f1 0x88c04381471c02) (w 0x27ec1f587df067a 0x1ff456084f70a66 0x208c16482f10596 0xb6a178c837026e))) (q (q (w 0xb6e4bf8a71052a 0xbc218cc6a316d9 0xbc60f5812304c2 0x29c405f808d1061) (w 0x1b5433286a31aaa 0x19ec12485310962 0x9d4410408d89ee 0x98441b808d077f)) (q (w 0x7ae17881eb0246 0x1b52178c5b50add 0x52228c67b1b7a 0x4dc0f5460b832e) (w 0x98441b41eb9046 0xb543498d128c33 0xa8c181862f061e 0x36a46f48e748f0b)))) (q (q (q (w 0x97412d851b0962 0x1a4c2988f1915ba 0xcf43c2830f05aa 0x98441e8f3b0546) (w 0x36ea12ec1eb0246 0x83c10a879505ae 0x30b42f3830f1e1e 0x209441089230626)) (q (w 0x38f23c2c4f71066 0x2d7c2998ae7042a 0x1e144dd81ef0626 0x1ff4419825d09ee) (w 0xa8c0f58261104a 0x9760f5813d0c32 0xb3633d82cd1079 0xb322b6c67b0ad9))) (q (q (w 0x19ec1e642cd84ba 0x39d21e6c13d09ee 0x196c3598c3f032e 0x19ec36a856d05ba) (w 0x208461985510ffa 0x7944e384f7011a 0x19ec2a8856f193e 0x30b4418813d067a)) (q (w 0x97430c82cd079a 0x236130812303d6 0x48e53883191561 0x2eea046c08d1059) (w 0x29c40228db90c8e 0x41418e85e71ae2 0x4dc065883113f6 0x924410882500c2))))) (q (q (q (q (w 0x1c1c526883d105e 0x208c38e883708aa 0x208c1df8525011a 0x54c3b6878c80c3) (w 0x25fc1a881f705b6 0x65e2f38aff1ae2 0x4f418988a71c51 0xb645938e2883d7)) (q (w 0x1c0c41e8a4d1b0a 0x20cc41284550c2a 0x1dd436c425d827a 0xc4c71482a30322) (w 0x7c0894261827a 0x15a200fc0c9020a 0x24a400f8167169e 0x1dec18782910526))) (q (q (w 0x83c10a861f0322 0x1eb43b3879904c2 0x12dc1f68adf0f52 0x15c6d585310a66) (w 0x20dc09e8833104a 0x1ea41f9896e8193 0x4f418982610546 0xc661248288859b)) (q (w 0x118a1e6c3030d36 0x2fc5aa8047152e 0x39540b38c610206 0x25dc3b18293003e) (w 0x4f42638dd3071e 0x1f22b6c4f109ea 0x45e1498117003e 0xfcc56f89770ea2)))) (q (q (q (w 0xc3c1e6856d0a6a 0x20dc09e8833104a 0x39c21e6c4f109ea 0x12c4064461987e6) (w 0xf32064c13d0a62 0xb3410782150322 0x209427a87a91a96 0x13c409e88370c32)) (q (w 0xc0c39686b10192 0x1494046825d0d36 0x20c21e6c8330cf6 0x7dc5408d110c0a) (w 0xc4c714819103f6 0xc3a30fc13d1066 0x8544bb8191022e 0x12c4565861f041e))) (q (q (w 0x1ea41c78751079a 0x32427784f509e2 0x20dc3588d4b0c32 0x4f412e872d183a) (w 0x1494046869b0cf6 0xc0c4178833104a 0x6546c8406180c2 0x17a41a682ee8193)) (q (w 0x187e5ae88f8879b 0xb323a8c4f71b49 0xb6a166c4b1096e 0xb6e3ca897f03ee) (w 0x2b9c3c4878d05be 0x20f441988251b4a 0x20dc22a8707149a 0x149404688230e3a))))))))) (q (q (q (q (q (q (q (q (w 0x1db461682de8edb 0x149404688230e3a 0x208c3838a4d1b56 0xb7e292808d08aa) (w 0x15da3b6c5e50c75 0x4dc16f47758cd2 0x13c425b853085bf 0x64457285de8f0b)) (q (w 0x97441b45df856e 0x1e2616f8525011a 0x40c232804716a9 0xa4c00f8e5518c2) (w 0x8540c8897713ce 0x2b7c3d48261041e 0x49430c87851066 0x14cc1f685310962))) (q (q (w 0x1afc4da8d9a84c3 0xa4e30c88250d62 0x6444bb811713cd 0x1d2c3d4820f042a) (w 0x38a208bc6190ef2 0x149c08b83130bbe 0x209441987a90526 0x1ac46a586190d7e)) (q (w 0x1ac413084f509de 0x1e143c486150e5a 0x1494046869b0cf6 0xb7c18180610aaa) (w 0xb7a130c2df027a 0x976292808d04ba 0x96633782591aa9 0x10ac149c0150651)))) (q (q (q (w 0x3c6c3678259085a 0x18bc4e3856f18fa 0x1ac42a8868f193e 0x30b43968831067a) (w 0x23434d867b04ba 0xb7c18180610a4a 0x33e2030c2610ffa 0x12dc56f408d8e3a)) (q (w 0x367a12cc5330a62 0x1c7466b425d8bce 0x1c0c1808cd884c3 0x363a16fc8030cf6) (w 0x1b4a2efc5a50b4e 0x1c0c54d84b10546 0x1b4e2e686b11a1e 0x1d02046c08d05bd))) (q (q (w 0x2d5216fc0cf0186 0x36ac23283c5096e 0x39c21e2c5330a62 0xf146e983f587ea) (w 0x1cdc39a874700d2 0x1821e2c0210182 0x2ffc72d47479d7e 0xdea2bfc1830afe)) (q (w 0x115c2c1474b867a 0x23461047898c92 0x1e960678db8811b 0x118407f8103084e) (w 0x1ffe2328351024a 0xaf42bf85eb0b09 0x95c323864b0472 0x4146dc802304aa))))) (q (q (q (q (w 0x116c15ec0cb096e 0xbfc07380e901ca 0x1242d385568aff 0x117c32484250b06) (w 0xfb41fc87ff0afe 0x14c46d584b1011a 0x18428081250a66 0x10940678b54811b)) (q (w 0x36ac092846101fe 0x229e6d2855c8aff 0x234092861f0e8e 0x1e2c6cf87868e8f) (w 0xfb475f82db0bce 0x187c2998dab0e8e 0x14040468061024a 0x9ec030408d80c2))) (q (q (w 0x219a280c86705b7 0x18bc030808d04f6 0x19bc0078292811b 0x341c0e382990a36) (w 0x2b7437b8f190c02 0x154c4f38a4f05aa 0x24ec68788830546 0x18bc33d870317d2)) (q (w 0x15fa149c6930d62 0x40c23283ef008e 0x370a14cc5330ffe 0x1e1408283fd00ce) (w 0x1f4a1f7c34d0196 0xfba2bfc06d00e6 0x117a300c0e711da 0xa6430087479256)))) (q (q (q (w 0x36ac092829311da 0x23429985310962 0x116c17f82bc8c03 0x39433d86b11a96) (w 0x4943a380e701d2 0x19ec6a587ff1b56 0x23430086b10a62 0x119402383c4857b)) (q (w 0xf16092810301fe 0x83c3b881531ae1 0x14c416682590c3a 0x494425853307da) (w 0xf1407488530d62 0x155c02442cd909e 0xd2c22f8649084a 0x1d41e282cd0e96))) (q (q (w 0x214c6a583ed0fc2 0x1ac415e884f0526 0x36ac09280610cf6 0x14c4258853307d6) (w 0x59404d42bd811a 0x39c1f7409b9482 0x14cc6d5861f0532 0x1e444b84299824a)) (q (w 0x187410789e704a6 0x21dc15980cb04b2 0x117c14c82cd8a66 0xa6630f81251256) (w 0x36143d48b2703d5 0x1d446d581250f0a 0x1cb4182812283d7 0x7ac30a82c512fe)))))) (q (q (q (q (q (w 0x187c14c88590ea2 0x149434d867b057a 0x36ac29981250606 0x48e04685310962) (w 0x49414982cd11c9 0x238404685310962 0x7ae3178123109a 0x23ac3a889230ab9)) (q (w 0x48c470884d03d6 0x236317808d024a 0x122091cb611e75 0x117472a80230fba) (w 0x32c024c0ff020a 0x13d46e9838f0ed6 0x1ac468841eb89e2 0xa6630c81ea8527))) (q (q (w 0x23ba024c7710091 0x12602480cf0186 0x160a15ecb0510d1 0xaf414c831f0646) (w 0x13bc09182930bca 0x18435f8e791d7e 0x48e04684f709de 0x7ae04684c703d5)) (q (w 0x3a404c80230efd 0x12540f982910476 0x95c12980ff020a 0x21dc15980cb13ce) (w 0x1e241aa85868133 0x1f34024864908ae 0x14d2024c787071e 0x7ae09181eb0132)))) (q (q (q (w 0x2242149ce6911d9 0x13bc14981eb1cd2 0x26473841eb811a 0x7ac47c889d0092) (w 0x23427884f509ee 0x23414c80498246 0x40c3d280fe8133 0x38b422e83510476)) (q (w 0x169c2d487890b06 0x19ec3588d4b0132 0x2660248123011a 0x13dc04c88f90531) (w 0x2aca024c049011a 0x1a4c17f85830d62 0x26618f8323113a 0x366c0c8856d13cd))) (q (q (w 0x186410a820f0f52 0x13d429a89470962 0x15343f941eb89e2 0x188c0c882b70b96) (w 0x1ea408b8e290626 0x149c1f987790f8e 0x17944298d4b03d6 0x2ce435886ff0e06)) (q (w 0x2164427869305fe 0x1afc09180990092 0x13d427b84ef0cf6 0x94a024c08d09e2) (w 0x85410780999d22 0x189415980cb0c32 0x149c08b88768247 0x17944728d4b0246))))) (q (q (q (q (w 0x1ac428086ff0e06 0x23ac34982ff1672 0x124470884d110a 0x13bc27b84f509e2) (w 0x12633d862f011a 0x23601180250ad1 0x4dc03082770091 0xed41d8856e8093)) (q (w 0x219c2ce8864822f 0x124030827b0247 0x1c0c6bb8d0e83d7 0xa6627b88a68527) (w 0x20fc1498873026e 0x197413d885b10d2 0x173419e82770ade 0x1854030867b03d6))) (q (q (w 0xa4e13b862e83d7 0xca20f5c06103d6 0x33cc21582b7801e 0x63413281a11b06) (w 0x19ec34986b1149e 0x39fa162c70317d2 0x1a4c16282cd8196 0x38341a9855300c2)) (q (w 0xa62162c1eb0092 0x2c1c27b8b5d1902 0x50c30a8e0d058a 0x18413b81eb0092) (w 0x72c2f28e6e8533 0x2c9c46487910c76 0xe3c3d483eb0416 0x14cc6d58313061e)))) (q (q (q (w 0x4f415987850ea2 0xb1627b8b5d1902 0x347400c80150655 0x343c4b08be909b2) (w 0xc8e2e6867b0e06 0x21641d8c0cb1ad1 0x19740ce8272878b 0xbd449e83ef8cd6)) (q (w 0xb160b083c5058a 0x19ec6d48d630db1 0xc8c16243c58cc6 0x3b847468e670ade) (w 0x17340f5867b067a 0x18430a82991e2a 0x9dc317806104ee 0x167c43341eb80c2))) (q (q (w 0x57c4b2429990da 0x222439d42c582b2 0x3a40b4875f0e62 0x95c0f982390476) (w 0xc3c12980ff092a 0xc8e15980cb0626 0xc8c280cee70209 0x50c191c2b30196)) (q (w 0x9dc2bc82db0532 0x7ac0248061136e 0x21b42d088648093 0x184149804883d7) (w 0x327c0b9862e8093 0xa4e024882c80c3 0xa6616c85f30dcd 0xa0a16dc14b1045))))))) (q (q (q (q (q (q (w 0xa0e24384dd0cf6 0x1c6c6618f551ce9 0x137424384130506 0x2bfc41e45578526) (w 0x150a2aec837105e 0x20f40cb84ef05b6 0x137441b88b9105e 0x12441688230e3e)) (q (w 0xb247a18cc48adb 0x15b419e8bf708a2 0x121c26e88230e3e 0xfea228c049105a) (w 0x1e1c46487b71126 0x18942dd85b90f52 0xcdc79e456d8c46 0x5241bb85411732))) (q (q (w 0x367c2b68a33082a 0x20f42ae85e70696 0x209441783cd1172 0x121c26e88371066) (w 0x11446168049105a 0xc04697455d8aae 0x39b441043018e0a 0x199454885770db2)) (q (w 0x2e62300c0bf0cd2 0x2ac473a8a330292 0x20f430085b50bb2 0x312c29e8bf70602) (w 0x121c228855d067a 0x20b43fe883709ba 0xc062ab80490cf6 0xdda228c64b0fe5)))) (q (q (q (w 0x9ca2aec38100aa 0xc04418460181e6 0x1d1e0a587fa8603 0x1dae0248ecf0601) (w 0x13740248ac70e8d 0x3d0c58047718ed6 0xa0c20984871eaa 0x1dc40248ac709ba)) (q (w 0x9ec180476b8ed6 0x1da411d87348ee3 0x1fcc37081530c9e 0x1cd609987ea8dc3) (w 0x1c622ccc0490b31 0x65c277875b1c76 0x21b433d859910e6 0x2194024886309ba))) (q (q (w 0x365c2dc874c8b33 0x9dc41f47198c42 0xfac2a0813118d6 0x11741a884870e32) (w 0x2bfc5408d9f09de 0x166473985e7032e 0x21b443284dd079a 0x1dc4431885b10d2)) (q (w 0xc04024876b1026 0x1c6c6b68aa0832f 0x221c1c88b8a8b33 0x1c144b388830a2a) (w 0x1c6626e867b0d62 0x2ac214dc71b0535 0x36ec71b874d842a 0xf345408d9f06a2))))) (q (q (q (q (w 0xb6416b85e715fe 0x34f471088d08eb7 0x191c725476b8092 0x2a0417786e506a2) (w 0x39823bcc2d905ae 0x1604232845f16d6 0x36ec0678e128b03 0xbbc3c483510dc2)) (q (w 0xb5c2a686e31502 0x4fc082477f85b2 0xd440658a608f0b 0x1dfc3bc85810b0e) (w 0xb5c16c82771092 0x1242a688c710fa 0x2dac0738d348f13 0x28844cd85f3091e))) (q (q (w 0x3a3c8c6eb16be 0x342a3d2c4010816 0x390c3c847b7826a 0x1e243db47919442) (w 0x230c3b582771092 0x1f946d7476b8092 0x121c14184131b0e 0x1c6c6b684dd0492)) (q (w 0x121c3f28d868f13 0x61c3c4859910b2 0x1dac38d8d6d09ba 0x3c022ccc301032e) (w 0x118448f8427091e 0x2d241d5824c891f 0x2940b180fb0aca 0x1cf432788c91d36)))) (q (q (q (w 0xd4424780e708b6 0x1de436f85810b0e 0xb6416b854d16ba 0x26c067810c849b) (w 0x1eac6608124821b 0x26c126445b8826 0x1fec2778131024a 0x4962a686151b0e)) (q (w 0x3fa247cb5d0f21 0x92c127864f08b2 0xa9436a888d0d46 0xc441878b470546) (w 0xa6c6ca44598a9a 0x31e42d18545081e 0x13ec22c8131027e 0x19ec24784ef09fa))) (q (q (w 0x92438d84dd0606 0x1c6c22d86bf024a 0x9dc48e412589ba 0x1c6c26e82831b0e) (w 0x1664180876b024a 0x3d0c4864125832e 0x137424382830826 0x1dac092829b8e36)) (q (w 0xa6a092c1970602 0x12409289690b3a 0x109c0738d40824b 0xbbc1a88dac8537) (w 0xa4432744599502 0x1eb41708425052a 0x1e00387370f1a 0xa46074835108c9)))))) (q (q (q (q (q (w 0xa6c6df83a1000d 0x21f437885230a36 0x234434982d5118e 0xa6e2138d88852b) (w 0x21f414a89b508b1 0xa562a687f311a2 0x29e04d80cf014d 0xf34148829b052a)) (q (w 0x21f4463854d0fe6 0x8ec0618126852b 0x49c0538458824f 0xbbc1a881530ede) (w 0x109e2a687f31502 0x28f437f84ef0529 0x21f434984270bca 0xb5446886b1118e))) (q (q (w 0x62214ac0490312 0x12446582950f6e 0x1a4c3578aaa852b 0xb544768901084e) (w 0x65c1818718884f 0x2d4a22cc249024a 0x1cf42dc80a514be 0x292003c54d000e)) (q (w 0x121c00380c3024e 0x23e41e6854d0fe6 0x40405f8808800f 0x3a41a88ab5008a) (w 0x29c00340418082 0x137422c88f90082 0xa540c3854d0fe6 0xc040cb81251026)))) (q (q (q (w 0x24043588426800f 0x4944098049000e 0x16d468a4007832e 0x214a020c89d1a02) (w 0x9dc6fd40a584ee 0x2162053c0490d7e 0x1c053412784ee 0x204c18082950082)) (q (w 0x65a003c197024a 0x3342020c0070f6e 0x137433d89670546 0xa540038041024e) (w 0x49440981970602 0x1c0248e58800f 0x934148810c800f 0x1062a688ed0efe))) (q (q (w 0xd440b284570dc1 0x2bfc5408b3b16ba 0x153402085e70eb6 0x29e57e88908083) (w 0x29c35f80410f6d 0x1d6c13b884e8083 0x3c42086c0a7014a 0xd442d5856d168e)) (q (w 0x24646cf8a81170e 0x2942f383cd15fe 0x29c0248041021a 0x43609a83228083) (w 0x65c00383010082 0x212a0c3c1251026 0x1c020818717e6 0xc040cb81251026))))) (q (q (q (q (w 0x13743018e08800f 0x10638d86151e2a 0x8543c385c11561 0x4960a98dbb0ed2) (w 0x5cc0a9cd471895 0x65e0248ece830f 0x65c126c5550219 0x54a0cbc0490312)) (q (w 0x137414ac41102ea 0x20fa191c1970492 0xa0414a43cd830e 0x65c26e8323079a) (w 0xe0214ac301000e 0x31455843238352 0x3b72062c2150562 0x6b60d6820f1e8a))) (q (q (w 0x1a158c2d90249 0x37ea1e6c295049a 0x137402486bf030e 0x10543a54411832e) (w 0x18c09f81870fc2 0x29ac08080ff0696 0x2d7c0924427817e 0x11740d6879516ba)) (q (w 0x4962f38d9f069a 0x246427e82d70561 0x160c32185a91c0e 0x14f421381250b12) (w 0x2942f38f0f1b3e 0x1afc1e68411014e 0x65c02084dd0aaa 0x29614a8301000e)))) (q (q (q (w 0x15fc3e98d310701 0x54c5fb842d02ea 0x167c243833d1896 0x65c26e8041014a) (w 0x23aa003c301000e 0x12400388c51172 0x29613b884c8083 0x31ac16c80e90d99)) (q (w 0x4d43db80cb0566 0x10446988e1110a 0x294003877110ce 0x934020c0070602) (w 0x296003877110ce 0x10405281871099 0x1c46284dd0602 0x10631780078092))) (q (q (w 0x12602082770525 0x296334865f1aad 0x49636c8ad904c5 0x54e404860b1375) (w 0x4920c3c3b90db1 0x323c020412582a6 0x10ac19b812482a7 0x197c332866d0cd2)) (q (w 0x137433d8ca31826 0x6643004125890e 0x4963fe8124832f 0x30e4139808512d9) (w 0x66409a8697047e 0x49406e8c3f106e 0x12402080070aae 0xa04401408582a6)))))))) (q (q (q (q (q (q (w 0x54e12f81aa824b 0x21602082770109 0xca4698836106ed 0x5f46258bf701b6) (w 0x5e402484dd090e 0x15bc03085db0082 0x154464f833d02b2 0x1e33d8007010a)) (q (w 0x8142c783e10c1d 0x1bec3328cf708f2 0x22da020c6930df2 0x23e447088ed16fa) (w 0x120423740499066 0x9ec41940618a1a 0x31fc3318b68810b 0x23e428688e10e1e))) (q (q (w 0x93613b883282fb 0x20ca149c27f1065 0x22dc47088d51ade 0xd742408376852b) (w 0x23840be85df07d6 0x3a620becb85065a 0xfac1fc87f106ba 0x23d456688ed0bbe)) (q (w 0x21a40be88c714b2 0x20cc5c2832d010a 0x22dc47c85ab0b4a 0x1220bec8e1052a) (w 0xa5414988f10b42 0xa56126884e8093 0x14da024c04902fa 0x19d43da8db50de2)))) (q (q (q (w 0xac626086c882fb 0x16ac52c808510d1 0xa5614a88f50b4a 0x13419a85af0f4d) (w 0xe2c180c5830b0a 0x1242d485a70366 0x9ec3698868879b 0xf342ce883311aa)) (q (w 0x23e414988f1052a 0x167c18043cd8092 0x6cc1c583cd11da 0xa4c47885a90b4e) (w 0x148415e40498092 0x23e414a80490286 0x3c3d74049916e 0x195c69984df002a))) (q (q (w 0x20546e38aaf1a0a 0x143457686b10d32 0xaf624088c6852b 0x2bb41f082fd0529) (w 0x143434c8d750e0a 0x29644274295954a 0xa5447a82fd849a 0x21a42d585a5057a)) (q (w 0xbf214ac8c7010a 0x21443485ab0b4a 0x10a423d846e810b 0x23d43828aec857b) (w 0x143414a826b010a 0x23e445b8049118e 0x213c52c88688093 0x9ae2fd8ac4810b))))) (q (q (q (q (w 0x11ba14ac0f708e1 0x3dc6a942fd8cae 0x2aea180c8b70d32 0x162c476834b0902) (w 0x63c0da88e10b3e 0xc0413981a30306 0x3dc37382d51066 0x1a642d485a70b56)) (q (w 0x23c20d1c8b70092 0x143c0d182938526 0x2f0c65e41a3916e 0x162c47688d50696) (w 0x674470859f0b3a 0x169c0c1818f036a 0x1d520dac6990b52 0x95432780230846))) (q (q (w 0x10c0da8d0d046e 0x296407f810511ea 0x169413d88690286 0x1b9c16a88890b52) (w 0x229406985a70b56 0x3dc2778699166a 0x20cc42786dd0c3e 0x1240d188c7049a)) (q (w 0x26b421e4049916e 0x12602482928347 0xe4420586131b6d 0xd7442641b58372) (w 0xa4e2da8a58849b 0xc0628484d50a81 0x2f921c5c5131545 0x3c6c44b43cd8e0a)))) (q (q (q (w 0x10462098cd51e8e 0x1acc2098c4b1e8d 0x1044167442789ae 0x194432e86d51b4e) (w 0x474084810b1a0a 0x52c359839519ce 0x135c29f84130a86 0x1d5c21584268823)) (q (w 0x104445e44279156 0x135c29f842700ae 0x3d1c3468d5e8823 0x1acc26b86710826) (w 0x104626b853f0822 0x1b54213c2a30625 0x115c43b897488af 0x1f9c20988a90432))) (q (q (w 0x1acc02b800710be 0x265c45d445789ae 0x5640bc839c88b3 0x11c41b58d051dd2) (w 0x11643f4445b99aa 0x104c7a3845b10c2 0x524098841108ae 0x47408482a30a7e)) (q (w 0x150c0a5810b059e 0x135c36a86d103d2 0x104c22c445b8d66 0x339c43087e908b3) (w 0x1acc36a82a308b6 0x4c40a5841108ae 0x135c29f85430292 0x211c159845888b7)))))) (q (q (q (q (w 0x47423988610fd2 0x194432b867d095e 0x524208845708b6 0x4c429f86b30296) (w 0x164a08ec4d70a86 0x1c430441184da 0x1a4453f445790be 0x116e0a4879288b3)) (q (w 0x123e0ae815f0cdd 0x4722a2c05f04e5 0x155e282871f0902 0x15b64228057108d) (w 0x15c2bfc0071051 0x1c02b87b28b03 0x34009880d0b17 0x1604415458f802e))) (q (q (w 0x168e13d882a8b33 0x9ec41445a98aae 0x180613e8f2a8b5f 0x16a4300827b0b01) (w 0x16bc00386008b03 0x16be1ab846e8b53 0x11ec6cc80df1945 0x203440586018852)) (q (w 0x29f41924603802e 0x36646658ba3171e 0x1604214847b038a 0x9d430188291056) (w 0x142c30445a98b52 0x16a613d85a88c07 0x78e2b881e31a49 0x16a4304c0571055)))) (q (q (w 0x12042d745a984f6 0x2f6c19445af8a16 0xd5c2d789631b8e 0x142c34c848107fe) (w 0x187e07b84788c17 0x1abe13d830305b5 0x1b7e240850b180d 0x1c7c3578a8f1cea)) (w 0x1606240827b0b02 0x5a98b52 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,139102516093015),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,32987496529925),(19,247607957346947703477347958790),(22,62871669684270893737582734),(26,66800826099900788803485832),(32,77380661375799829842083990),(36,876630),(43,16979255381),(44,999908529421893767),(48,9408947486809692717254),(55,779215655408902277),(64,15905980557),(66,7084360440965059412075),(69,5131964675349653641390788703420561),(70,486445941138726917),(72,1144052860663316666),(76,17614096554156082120646062487361650708),(77,3837377684773577949189),(79,7674638251220450508936),(82,127007754363015),(83,1080933736537448515),(84,66527433515093),(98,314473344153957999514575323181),(100,140203236311215),(106,1099005318040723589),(112,14228553877),(113,1148557009912176828),(134,54981420392501),(136,382843355815747604),(139,1099004218328096973),(142,9445872500154973249752),(143,1040450275608494216),(145,8486529200182671515712),(146,99517145047104),(147,139649319157812),(149,77078171666480789949259896),(168,32040223829836485148057604),(169,6678514081137148731528),(170,118760544960593),(171,218259904036963),(179,1315079681447600132),(180,1315106069726666756),(181,1040433780048076967),(183,1139536614974136489),(189,810742502202318980),(190,1148554809681043669),(191,1026919682362613892),(192,1026919682631049348),(194,7305671841799350550630),(195,76473782561661419192361148),(196,123156644495412),(197,9076883578782177681577),(200,1819512527936528430),(203,1108012514678292615),(205,1035923583082487942),(209,414377898989232148),(214,172884047721956069092466915313242098638895),(216,38387564232378275183771710),(218,9372031483412244439205),(219,4649056922773817245740),(225,8389402718),(226,1139534415213011140),(227,102266259734690),(233,1148557009375518882),(240,122106193763037305243140128),(241,73753182891143742128193677),(245,8855464081656862548032),(255,860289795288826018),(257,83018967040070),(271,1819512527668027438),(275,2150185501824502583400235148558340),(277,869296994543485073),(282,9335137974922719281297),(286,1459221259950268420),(291,8523206479812238172212),(294,968383333372051508),(300,123314603042287727302688800),(302,572019281995980887),(304,9335137998563561709737),(309,9076883578784258318534),(321,1139543211977121997),(327,29139474219027),(328,56631157776391),(329,1067421839351357493),(330,122060287959238),(332,572024229798092847),(333,6308945939),(334,9076897086833086128283),(335,563017031214342189),(339,122106193763037305243082784),(344,563017030140862524),(347,65894242622850079749456006),(350,9076811516241478590662),(354,15369674915),(358,135251070820405),(360,138551351550132),(361,136903761657952),(365,123706333732928),(366,77380587498728999716487330),(367,1842008535035191302),(370,106115691282594),(371,1148524020670759074),(374,1153061709118423233),(375,495453140528439366),(376,1099004218327990381),(378,12819202210),(379,140200551743650),(380,77380661402831873436385442),(381,1040424431178752087),(382,9076901588234093125830),(384,8302021240249244057760),(387,32989308690452),(389,1067443828376248418),(390,572024227247915055),(396,136352328122421),(397,80273342496835),(398,47830903455763),(400,105016044560416),(401,972891881876037797),(402,887298196832829572),(403,896305396087570564),(404,950348591616016516),(405,124804368744580),(407,4169459613796068098093),(409,1459212463857246212),(410,1468220762757849094),(417,1031444175731146949),(420,1026937276964839556),(425,1035953269560516713),(426,13503584177088541343783),(434,1837514832556367876),(436,1035945575865442438),(441,5192913425520880274340168823373992),(442,1108018014988288207),(453,8302025743848468381841),(455,15053020595190753755202),(457,923326993851793540),(459,932334193106534532),(461,9408974517204422500559),(462,986377388634980484),(463,119860593524899),(466,4612235519711716900941),(472,4362510372),(478,1035950524204638342),(479,12953387060),(482,626468994877572400713564594212),(486,631425893449107672498691563726),(487,38387453479846891496267846),(489,1013428676568686728),(490,1008927827197329615),(494,123709689569413),(503,1022421580360491158),(506,53331481591825),(510,277330608654923736974124138512),(520,1108016365720846487),(531,103908211294240),(538,981902380739747986),(540,88255274419400942658158596),(549,990910679573102740),(552,468430990323638319),(553,9445872508401511735444),(555,9335016377178527531072),(556,1148555359034204353),(557,1153045214564941969),(568,999917878962077846),(571,123709488226454),(583,1126035163149123747),(586,292763115857379348),(587,132506654630014),(596,1040422781911310423),(597,5071206585475893846513996392792251),(627,138553499295956),(630,53332622876737),(640,270245116848013317),(641,311992929939422362203222278210),(667,1153058410180960469),(670,1031448024491663508),(674,9076694405056497369223),(679,92368775725188),(681,15436906723),(683,1139534415481462977),(684,4501496501875354517541),(685,3726688205987186515988),(686,118761216049287),(694,1139528367697461300),(697,129757741613220),(700,8855473082259047522356),(703,1139503072822354004),(704,139103322169537),(709,9334710100518767632471),(710,1121523314164293729),(711,139102583545977),(715,130857387614374),(716,139102583586937),(721,14362878038),(724,16980385985),(726,4685981960860726591535),(727,1108009217821393103),(728,752161617890566214),(729,554003234286264358),(739,13429734148748914294828),(740,13429788193594314162220),(741,13429788191944442740780),(751,131948576833616),(752,1135039063399170220),(753,1135037413527748780),(757,279808000370424893023302664236),(762,277332120402588641210264829996),(763,1148541614467235975),(768,9335065929424987127954),(769,9445746396616225120463),(772,139102583586901),(773,123709488226466),(774,1144046262788341966),(775,1080995317645164718),(776,1144046262788145326),(777,1144045712428351662),(780,62128917159968),(783,1108007568553951430),(791,139103724535895),(796,124809201172684),(862,1103494072113733764),(870,2150185501824687082370019671310342),(873,77078356138427317708398624),(875,1153060608667254972),(877,46733271195701),(879,1153045214095073440),(887,77682892848727232232439986),(893,1153061708313116862),(894,1144045712428294318),(902,9408879907523628703906),(920,1751936540138848260),(921,53332153114677),(922,123154966773793),(923,1787965337157812228),(924,1121526064957112516),(925,1751958533056086060),(926,1823994134176776196),(927,3318039),(928,1842008532686258180),(929,7748447747163028619411),(931,9445818456959310536897),(932,3350793),(933,1031441426616467592),(934,38387859393796452441923629),(935,3318029),(936,572010484829118496),(937,3186967),(938,3173137230899041058820),(939,139104663568468),(940,3350807),(942,3318043),(944,3219749),(945,3252517),(946,1319609671501783044),(947,3350821),(950,1085497266528452719),(953,1769972931565568044),(954,9003074083390563582116),(955,1783483730447679532),(957,1819512527466643500),(958,1842030525603495980),(961,8523156959461079302276),(962,35735470219272),(963,14499618272979467206722),(967,311995045965322454789477769260),(970,4685981958661636603942),(971,563003284902903825),(972,3252549),(973,3318085),(975,3187015),(977,3252551),(978,132505782591621),(980,14942340130748496445506),(981,14563614787),(982,14610298737421724516418),(983,80273342496875),(984,1026900988382969956),(985,954843394345042004),(986,127008492937429),(989,12876304794493026664514),(992,864771401797632064),(994,1134987379439861884),(996,33853944789819434383802372),(999,1143994578694602878),(1001,1080944183911415920),(1002,963850593599782998),(1003,1035908187637710950),(1004,1008886589873487968),(1005,810728206269186100),(1017,468430992672546863),(1026,140199679279254),(1033,1080990369707925609),(1035,14160765013),(1043,2150098844208105591415719610859524),(1050,65289300052602024003633172),(1057,1085493419378909320),(1064,53332018733109),(1070,1117012568181407864),(1077,508963938873499696),(1085,127008761233574),(1087,127008761233577),(1088,1153060608063275196),(1093,123709958054101),(1095,8855473082259450224692),(1099,1116972980930379896),(1101,8855464075059792781364),(1103,9372026978707803414633),(1116,17114833121),(1124,14905541226988472623148),(1131,1153054011597119655),(1132,2576128493479902852709810834669574),(1137,9408979023552627589310),(1143,123616465476733269268643844),(1145,3837377684775725842509),(1149,572025878461669447),(1151,1157494381789184064),(1156,463924093772251215),(1157,69827377741886),(1159,1139537711398051893),(1160,140754200223957),(1161,9408812373322977894598),(1162,46732801212438),(1163,130857387319462),(1165,1153061708313116883),(1167,51682885394454),(1170,9408839395470833500310),(1171,972894631594729605),(1175,76471790025011701868167220),(1176,977386680309416000),(1177,9408979022452780179644),(1178,9335169511110663209024),(1179,544751650374046837663964233792),(1180,12950091770787864870978),(1183,1139547611097399511),(1184,1153058410315129045),(1185,1148541614803321025),(1186,140204713124056),(1187,4464621033075656753200),(1188,7932847631706153353351),(1189,9335151512112632447172),(1190,1017919075747807296),(1191,1108012517094514854),(1192,1040450275608510614),(1193,69827377872990),(1194,9076811512942943682710),(1195,572017632124526614),(1196,9335169515514951745656),(1197,9003024536647971258573),(1198,122106193731489567527501856),(1199,69827377872958),(1201,122060287959175),(1202,125909249728676),(1204,8486529217774857560160),(1205,990910679573176468),(1210,139104663273524),(1211,262470492037476332793191841836),(1212,9408979020804116955332),(1213,9408924976506190790818),(1215,572019281996005438),(1216,1108004270019068039),(1217,130857387475110),(1218,130857387475113),(1219,9076770979995400429718),(1220,9335052421375286984858),(1221,77380587521269540660576461),(1222,46733808001044),(1223,9445881507353825247392),(1224,572025879736934462),(1225,1144046262788087982),(1226,9445818464105330745541),(1228,1031448573777354885),(1230,69827377766453),(1231,563012082607030332),(1232,47834460635158),(1233,7969876198701979140116),(1234,69827377725500),(1235,9194176534),(1236,136350784225344),(1237,74357940935341590908985522),(1239,999890936833163406),(1240,9335047913926496256052),(1241,9445881522749001547998),(1242,140204511576175),(1244,76171329727819428086251716),(1246,9445872510601273245915),(1247,76171182104325592368906373),(1249,37783101313563761207377956),(1250,572010484829143110),(1251,1139544861513105613),(1252,76473634987712128721838227),(1253,468429892288651341),(1254,9224471042172615540923),(1255,572025877991931983),(1256,73753182891143736221933650),(1257,69827377856604),(1258,76473634987712128990462130),(1259,50583239802933),(1260,53332018872373),(1261,53332622934081),(1262,127006479278144),(1263,563000536660975669),(1264,68725986828341),(1265,1153054011731607725),(1266,1040457422299537541),(1267,53330676531260),(1268,563003284097843253),(1269,1153058410315284693),(1270,140754200477909),(1271,77380550699847784177729740),(1272,1148555905367113890),(1273,562985691106377760),(1274,626472924513770032254502207656),(1275,563017031214440493),(1278,114905475416096),(1279,414377898519330836),(1280,127006949048406),(1281,74357940935341591244529842),(1282,314473646348514927369418973228),(1283,10133700628),(1284,563017029805252677),(1285,16912310364),(1286,51683154124822),(1287,563017031214735452),(1288,67623992074260),(1289,7084360464604760604757),(1290,563009333223923732),(1291,1148554809681158351),(1292,554002134774620228),(1293,68725651431484),(1294,46732801359908),(1295,314470321470415540720478142508),(1297,53332018872340),(1298,53332622876704),(1299,14831853662),(1300,6510329941),(1301,8449491581454282342460),(1302,50583374045237),(1303,1126004373065261210),(1304,3910998008641085620268),(1305,756683909819277361),(1306,572025879736918108),(1307,2039860),(1308,122602056810528),(1309,10805747734),(1311,6510256210),(1313,68725651243059),(1314,563000534983155732),(1315,999887088206897294),(1317,9194446868),(1318,1144031964371361887),(1319,9224480056518695886995),(1320,1148553160883421371),(1321,16711581748),(1322,132506654990502),(1323,69827377668156),(1324,563017030878896181),(1325,1013430876867526816),(1326,1099004218328064164),(1329,9002984003701568995476),(1330,8389140528),(1331,68727664713781),(1332,495453140528291910),(1334,1076480171736342663),(1335,8389320789),(1336,572024230469492830),(1337,5132066198221377685491792622289064),(1338,1121523316177813670),(1339,74357239914028594649227462),(1340,127008694296791),(1341,9076770979995400183955),(1342,118761685827731),(1343,1148555360443572417),(1344,495453140528439334),(1345,5192920848324896149784143857320140),(1346,77380144799411771899838671),(1347,9408924968811891458255),(1348,130857387729071),(1349,4686026999605779816518),(1350,9445746396616225038496),(1351,9445872500154570481824),(1353,9445746394417134698656),(1354,563017031214735420),(1356,65289668996529733468471428),(1357,9445872513900143747260),(1358,1108012517093875847),(1359,1148544913941799047),(1362,9408852906269715513494),(1363,127008761372838),(1364,1153054011597529264),(1366,1040450275138142343),(1367,9408852906269715611798),(1368,4686017992406793510960),(1370,544992186539229222),(1371,1071978770998018193),(1372,1107989973079081107),(1374,1139534415213011092),(1375,1099010815599329485),(1376,1139516821281816738),(1377,68725181661237),(1379,1157564208629153856),(1380,32040223973969267557703684),(1381,1139532216055480488),(1383,1139540463600836772),(1384,1098996520874180756),(1385,4612172464368527310884),(1386,32039670540121858879045636),(1387,6510256196),(1389,382843355748802580),(1391,123314603042287727034376258),(1392,4169459613798752714829),(1393,9261373529272213880982),(1394,307042076661112988414421516332),(1395,69825498669088),(1396,572010485097603104),(1397,1153061709319692478),(1399,140204712845505),(1400,1139531666433941652),(1401,136348636741648),(1402,1148536666665402575),(1403,1139529467276443853),(1404,1117015317564457080),(1405,1139547059596730488),(1406,572019282063188035),(1407,572019281996062790),(1408,981897982156210240),(1409,1144034165945630846),(1410,140204712902849),(1411,9371981942711529709673),(1413,9335137994715808047252),(1414,508960089911697440),(1415,9371914346387263750270),(1416,4612231016111485501508),(1417,563003285440167968),(1418,572025879736918076),(1419,77682818994189795821527122),(1420,8389484636),(1421,972895730905170070),(1422,68725651284027),(1423,8389361723),(1424,1117010915222388856),(1425,69827176046639),(1426,262473817100029646078455365636),(1428,9999482888),(1429,1098981675319459988),(1430,1148557009375445207),(1431,307042983687519092713074475052),(1434,1108007568553975958),(1435,9408979023553701462238),(1438,9408979020803647135934),(1439,1139542110049312935),(1440,563000535318634528),(1441,1004420927289540672),(1442,9445701345220748083264),(1445,563017030409134125),(1446,3837386691975785865248),(1448,9445881516150924902576),(1449,486445941273698372),(1451,96114288681857373589422126),(1452,9261387048311526793310),(1453,77380587593330981445533858),(1454,8523702366),(1455,69825297129531),(1457,1157557610486235262),(1458,418872699906048006),(1459,130857387729111),(1460,1148550411634622679),(1461,544992186538844167),(1463,572024229395554336),(1464,563007134804353069),(1465,572025876515348512),(1466,4612172464368527114300),(1467,108312969494662),(1468,1026940575633997924),(1469,127008023158934),(1471,1108003718585270438),(1472,972895730300346391),(1473,9076798002144061317270),(1475,69826370846779),(1476,623995532539951399431013286036),(1478,604180029024648476529643274372),(1479,8043748802220791185540),(1480,2271899778577775274351287710793772),(1481,734156016010969188),(1482,571992890025566240),(1483,132506655146159),(1484,1013430876934627488),(1485,981902380337037398),(1486,5192923331761572848961158559473868),(1487,9408947493957323702462),(1488,74961592143371466978656376),(1489,118761685926023),(1490,21103644601263457654040081686669410348),(1491,68725584339012),(1492,74961370777932934717407352),(1493,77078097884006443927306402),(1494,9445602264933595480209),(1495,9445818439365111021713),(1496,1117025213370474616),(1497,138553499295951),(1498,1031443075212312709),(1499,53332488609824),(1500,1342316552),(1501,454892702778163205),(1502,132506520756388),(1503,122408425186410819356295234),(1504,119688342092277903713206338),(1506,1121517267924459668),(1507,972890232742617221),(1508,563003286044188704),(1510,68725987065888),(1511,1085473625552068770),(1512,8523395679381877997718),(1513,1080983771162443888),(1514,972891882479747205),(1515,68726725247067),(1516,42041825443638678169279933591151755396),(1517,118761216065669),(1518,8412688191693260423366),(1519,73752444949314404689027219),(1520,103912238317660),(1521,1080995317645164735),(1522,633902378470248625024578281678),(1523,633901773859782885566607753384),(1524,9445881522748665798861),(1526,633902378359595188227398795426),(1527,1148554810553671896),(1528,1144046262788169902),(1530,31435871794158843363450912),(1531,1139531116745236676),(1532,1468220762757849127),(1533,792726454291169289),(1534,468430992672694351),(1536,7674638256168252850309),(1537,35738154803217),(1538,55531511914501),(1540,1153045214162182304),(1541,9187451443338951557268),(1542,127008090284179),(1544,98966181159044),(1546,9445872513900143747292),(1547,572024230469156911),(1548,9445818459157528420528),(1549,138549740183645),(1550,1080989266169765993),(1551,131404995559591),(1552,16107044928),(1553,4169450606599229415441),(1554,62128917282833),(1555,118761685311583),(1556,108864805601361),(1557,3689691126247949647876),(1559,1080990365681393769),(1560,1121527164602957921),(1562,1099008066954502308),(1563,1121526065091354820),(1565,972895731307823239),(1566,454896551270187013),(1568,1121523316177813639),(1570,1121523315238371524),(1571,125908847091925),(1572,1148557009912316094),(1573,1031448024491663570),(1574,1035925232349929606),(1575,508966138433806372),(1576,563003285842878496),(1577,9445818456959444770976),(1578,52232909922324),(1579,5704802357),(1580,9445881522749135487096),(1581,633901773564567400001813487778),(1582,75566940623003906559590578),(1583,9224493560170953719986),(1584,4362256404),(1585,4362510358),(1586,9003002018649834406021),(1587,9187469459386929922181),(1588,6510313552),(1589,3557031958),(1590,6509994006),(1591,53330676203540),(1592,8117540287062857785477),(1593,9445881516150320775343),(1594,9445818456959444811991),(1595,8302034753247350751377),(1597,73753182891143742128267432),(1598,140203236540623),(1599,9445881521099398504670),(1601,130857387704535),(1602,9445881516150522241214),(1603,9335169517714511872120),(1604,1031443076219551892),(1605,8523368657784919343254),(1606,8449559153044570308740),(1608,1040450275608395912),(1610,1153061708514320574),(1611,76473450434696951191093424),(1612,9408979014204631015586),(1613,2150158270771006118243477641109550),(1614,8389042226),(1615,127008962683044),(1616,129757741752484),(1618,9335088418829647085673),(1619,7969952820925654245509),(1620,9076770979996205965462),(1621,1121518367436087446),(1622,14227628085),(1623,1153058410180960472),(1624,9445872513349314060436),(1625,9002984002601856114836),(1626,9445881507353825247377),(1627,9076798002144061571207),(1628,1121518367436087431),(1629,1121530463808921815),(1630,1139543212245663908),(1631,5192925804921273132636621099106478),(1635,633902378359595187678180262094),(1636,1099008066820260053),(1637,139102651064525),(1638,9002997515050206584980),(1639,118761685901447),(1641,8389140542),(1642,15101255815),(1645,77380661308244735987212496),(1646,35738154827793),(1647,138554573168781),(1648,1031443076219043987),(1649,1099005318040944804),(1650,3689713644246086500356),(1652,1153061706366836926),(1653,65894242622850078675615876),(1654,562985691106394148),(1655,121502545084448),(1656,563003285440045109),(1657,1153061708514320560),(1658,1153054009650970799),(1659,138001461330070),(1661,1031443076219535558),(1662,1085493418707820751),(1663,129757741613093),(1665,1108005919353659542),(1666,9076798003793396162710),(1668,1085491219751534728),(1669,35738289086496),(1670,968378385436033174),(1671,1148557009375502556),(1672,140204511707358),(1675,1085491219751551172),(1676,98967322140813),(1677,981901280825409620),(1679,42540184495352216104079571086353113257),(1680,1148548762367180998),(1681,15053034108739421585474),(1682,73753182891143742128226472),(1683,1116972981131706488),(1684,10847153946333888954374),(1685,127008962560169),(1686,1153054011261837488),(1688,123709689569415),(1689,633901773896676362166604251298),(1691,5172633493308612027649046307143830),(1692,8449626720235536687237),(1693,121504558719036),(1695,4612194982366664163364),(1697,1139536614974202029),(1698,125908511531156),(1700,9445818456959042052256),(1701,626473226744648405331644784657),(1702,572010484829044787),(1703,572025879535558743),(1704,563003285574426644),(1706,1031445275242807444),(1708,1067471872701530248),(1709,9003042556543770403012),(1710,1148554810352263394),(1711,1153058410315161825),(1714,572010485164728385),(1715,122609573044256),(1717,77380624486822979638263982),(1719,127008962699433),(1720,544996034964398118),(1721,3557031944),(1722,9408979023553500029150),(1724,1153060606586691772),(1725,9445746396616023343249),(1726,136351522816065),(1727,68726725025851),(1728,53330676457494),(1729,9408979022453182972082),(1731,9445818456959444811989),(1733,76771438557433324471173196),(1734,1148538315932745878),(1737,563012082741321764),(1738,981897982155816976),(1739,508963937866604583),(1741,20605326119329653072614739004164243522),(1742,563017029805154349),(1743,69826371084375),(1744,9445872508951536042203),(1745,2576128491667288936085707345477676),(1748,1022438075987951764),(1749,53332622811168),(1752,152464114477142015958780054190553332850734),(1753,9076883578784056729766),(1755,1085498366040055973),(1756,2435051291319650533380),(1757,3910970977696532979718),(1759,1008926177124515936),(1760,1153060609002946765),(1761,262474421489161483201370275844),(1762,68725987065921),(1763,122060287959187),(1764,1139543212245655728),(1765,4686022496006420889679),(1766,105565801316527),(1767,138549807513664),(1768,1040455773166313607),(1769,119687567288493311217205314),(1770,8389304373),(1771,9408965508355497230498),(1772,8117540287063663362181),(1773,8117526774614708363397),(1774,9076870067985174806697),(1775,130857387729065),(1776,3689691127350883926025),(1777,436899746557763616),(1778,46733808074805),(1779,1117016417612955768),(1782,53332018855968),(1783,53332018855953),(1784,8707894617271704395796),(1785,8449424029661579591814),(1786,309519165997544756919495245870),(1787,1581219),(1788,4612176961917619044372),(1790,1148554259388268664),(1791,53332488618001),(1792,62871669742819887916654734),(1793,77379554481080115716956305),(1797,7342691439533838475398),(1798,8486529193585601749044),(1799,53332488618049),(1800,69826370871355),(1801,454899300049461268),(1802,2150175607069896720337864199553028),(1803,1108012517094375559),(1804,572025879736934494),(1805,53330676514864),(1806,468429893160902701),(1807,562985691710398512),(1809,4686022496006420889647),(1810,77077544414110445611589794),(1811,1107983376008601623),(1812,53330676531248),(1813,97927603561242183510564868),(1815,508966138500735047),(1816,69827377856572),(1817,116004651442196),(1818,9335061429123894853728),(1819,279807395833728110513388732462),(1820,15089936610131060293671),(1821,9445746397716005167309),(1823,8302025743299115614368),(1824,140202699489448),(1825,55528894382085),(1826,572024229798355023),(1827,277331515939669825596911108140),(1828,46733271146532),(1830,4169450606598088564753),(1831,68726725271643),(1832,1035953269896061033),(1833,1010196855158174857030877593632),(1834,1842020080779714564),(1835,68726724976693),(1837,1148522370530853014),(1838,4169459613797343174701),(1841,119688268305299409180672066),(1842,1153060608667254845),(1843,1139543212245418148),(1844,140204713058526),(1845,11274813492),(1846,103914922221588),(1850,119860593524904),(1851,9482765963555997745204),(1853,18611342099260499994968268330653261830),(1854,1112523264218669252),(1856,1099008066954502340),(1857,981897982156111924),(1858,1135026966690889852),(1859,121504558489687),(1861,9003096601389706879145),(1862,1085493417432424617),(1863,66800826311576018872311944),(1865,563009333223759925),(1866,67623992074276),(1867,77078171670992086292332664),(1869,14905446628856040955950),(1870,1008905279020638229),(1871,563000534983155748),(1872,3689691126249694732292),(1873,468430992873914404),(1875,14831755346),(1876,1148554810553540824),(1879,140754200461528),(1881,1008905278819311668),(1883,743153319124181090),(1884,1148557009844371552),(1885,17593662578695),(1886,9408956494009484279928),(1888,1085469776657326242),(1889,72844643581776435227148424),(1891,17046683712),(1892,9335065932723052249140),(1894,1153061709319602272),(1895,123156644495424),(1896,15033172032),(1897,74958714018894319236644896),(1898,1153060608197492941),(1899,563009331411722260),(1901,563009332753997877),(1902,4685981960860726730799),(1903,8486475169086804394118),(1904,129757741392005),(1905,76171329727819427079618756),(1906,3136216737647807332357),(1908,135805055565988),(1909,2535563671855448907461402672087084),(1910,837764099563724943),(1911,127005539819670),(1913,77380144799410672119685280),(1914,1153054011597365424),(1915,10804707348),(1919,15089828501748025819153),(1922,9150346227178059522133),(1925,9113637413006729183379),(1926,139104932913377),(1927,495453140528324615),(1930,139103590178928),(1931,20605326116852563957543899932555493420),(1932,9445881522749001294014),(1933,125909249466501),(1935,3874271165776117669908),(1936,16711680064),(1937,2576168108166656024956687278940204),(1939,105014165512252),(1941,16644579448),(1943,136352394838068),(1944,2576128490155799620174094575067180),(1945,16107708528),(1946,12953485364),(1947,633902378470275652120437309614),(1955,633901773896676373164203933905),(1956,864796144500637868),(1958,140203236565167),(1960,1153058409308528856),(1961,68725181481011),(1963,9187577550725990121598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2510434 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f4c1928b8f1a2d 0x120400a8019001e 0x182630488288d5f 0x1b865cd80571a35) (w 0x15d4774866908dd 0x1a446ba47198cf2 0x1dae282811c8eb7 0x18217ec65105f9)) (q (w 0x4cc63540618d22 0x11c420a80e51b2a 0x1dac287814b1526 0x39d23b7c71f0902) (w 0x1dac3b787db0502 0x2e3c1cb871f0902 0x335438f84810ed6 0x1dc60a586de8edf))) (q (q (w 0x12043b5876f073e 0x196c571476f8e3e 0x1dbc0a58a8e8ef3 0x6400784810e3e) (w 0x1dbe240871f0ed6 0x1dbe3b7871f0ee1 0x1dc627c85ed0dd5 0x29ec59a84a1171d)) (q (w 0x18141b18d208eff 0x3e407883248f13 0x40c01080fe8f1b 0x3dc0d08d0c8043) (w 0x143447141a185ea 0x10c59247918d22 0x1e4e60280ff020a 0x1b5c36c86b10e59)))) (q (q (q (w 0x15d401981aa8f6f 0x136c224403382ea 0x12d41c747cd8686 0x2dbc27b8d651b56) (w 0x1dcc3c582e10d4a 0x2b52170c1430efa 0x110421e8043004a 0x161a3eec0ff020a)) (q (w 0x2dac0818045008e 0x83410783fc808b 0xc9c194846e841b 0x1f9e05488608fcb) (w 0x172e3be87cb0b95 0x20a23f8c3f315c1 0x1a9c6fa47fb84fe 0x13bc4a947ff8d52))) (q (q (w 0x191c14985729013 0xad412b825302c2 0x15c00388a08527 0x56c0af859490db) (w 0x203434a835d10ef 0x147428b8e829107 0x211c003856c910f 0x22363908cae9113)) (q (w 0x224634387011e6d 0x153a449c5cd159d 0x229e009800d002e 0x123e214867b091d) (w 0x24e427f48d38d62 0x1d6e286875a91c7 0x157c22584b10d95 0x147c1cf48e5865a))))) (q (q (q (q (w 0x234e34888d291db 0x23de28b851d073d 0x10f2486c3cb12ed 0x23b2063c0c70846) (w 0x136c54648ed8a32 0x247650d843c9233 0x17840af815914b9 0x9fc2a749218ae2)) (q (w 0x56c0ae8b7e9247 0x6ec490492985aa 0x86a490c15f02b2 0x7d4495c7730f02) (w 0x16dc15686270c42 0x23b434c846e925b 0x10a423e8ccb06ae 0x5c006858b0faa))) (q (q (w 0x1a6424748ed8026 0x332c476839f0d66 0x3444b858b0faa 0x1f72247c013002e) (w 0x18645128535078e 0x205409b80cd0986 0x16145fc858291db 0x123c476880a9273)) (q (w 0x23b613b87fc891f 0x374c230493b9002 0x1e644068e55127b 0x112c199847d0f3a) (w 0x12c4262832d0c92 0x201c56985690ac6 0x5c00687b3102a 0x3a449e45698026)))) (q (q (q (w 0x11f4199880d0f32 0x239432284c516ca 0x93c5ba8a950d96 0x33c06187b30ad2) (w 0x16842db893b01a6 0x123c40e8815100e 0x4c00b800d112e 0x12d45eb4569817e)) (q (w 0x107448488ef071e 0x17841d083bb1aaa 0x20343eb85770b6a 0x351464f867f067a) (w 0x34c06780c30f66 0x4c00680170376 0x2054403815f02b2 0x24820afc0bf103a))) (q (q (w 0x20440af88010d02 0x57e24786150ad2 0x15a632386c104a5 0x28542da81591be1) (w 0x2044162880b0982 0x15de247881d02be 0x34343ed82d513d1 0x36e407387d504ee)) (q (w 0x394021808d1846 0x5740a180ff020a 0x16842db880702b6 0x123c40e815f0aee) (w 0x4c00b800d112e 0x9ec401408d914e 0x248a046c8a7011a 0x57e009800d002e)))))) (q (q (q (q (q (w 0x52c549408d811a 0x164c7548992891f 0x15de344867314ea 0x2012360c4d50a85) (w 0x56c0ae880781ee 0x205610c8cdc9023 0x1f040ad86930599 0x5c00688ed0fb6)) (q (w 0x1c9c6bd48a78026 0x203c0a484b10c2a 0x207c4d288150036 0x1f0415a808d114e) (w 0x23b43ed858b103a 0x5c006815f112e 0x185c4a948ef8026 0x202c22d80a909de))) (q (q (w 0x269436384b111de 0x229c40f87270d4a 0x1f0415a88150036 0x1f6c046880f0c2a) (w 0x225c2c5881d11da 0x4c00b800d02be 0x136c26a839e811b 0x2366fb808c82bf)) (q (w 0x9ca22dc8110fa9 0x57434c80f705d6 0x3404687d502b6 0x1f02408c013002e) (w 0x204447687db1a16 0x229e0098017001a 0x229a476c6991251 0x20443e088ed026a)))) (q (q (q (w 0x34009808d0faa 0x105452d408d802e 0x229e29084789023 0x234194832700c1) (w 0x11bc6b3837891db 0xc9c23e847491df 0x1eca490c08d0652 0x11e449084ef1792)) (q (w 0x1a4409a8329064e 0xe5c4768dbf0f8a 0x3dc046839d0726 0x8fc33e8d8291db) (w 0x234195832911da 0x1a4423e87e48cfb 0x24543d947e5811a 0x19f43ed81350fca))) (q (q (w 0x153a33ec0e50a42 0x19f445347e5830a 0x2343488329064e 0x3dc24284748cfb) (w 0x1a2c0468329064e 0x1f5c2f28ddc914f 0xc9c195897f0dd6 0x187a476c54f011a)) (q (w 0x234194832709de 0x3bbc3eb461f8d32 0x75c11f82dd1562 0x85415381e10fb6) (w 0x12c44bb87a90392 0x14c457487c507da 0x1ecc5e48b0d0a66 0x143c6df872d1242))))) (q (q (q (q (w 0xb6416b80f708f2 0x1ebc30a861f11da 0xe5c193839d0636 0xc0c04683290726) (w 0x225c33e87cf026a 0x10ea16ec699114e 0x187e1d589390c92 0x19f6193832506f9)) (q (w 0x16542c882050c21 0x23b623f8c0a914f 0x1eb4490c7a31271 0x2c0413d854e9253) (w 0xe4c1ce839705ba 0xa1c580493b811a 0x25863418448927b 0x18542d089b916f1))) (q (q (w 0x25b645387d692cf 0x23ba4b7c0f716f5 0x11d4072810300c6 0x25c633989b891df) (w 0x26e4245858b112d 0x25ce195867f0892 0x5041bd80630209 0x27a220dc01b0836)) (q (w 0x1dcc3c0821b05c2 0x18843138b7103ea 0x24c03a837b07d6 0xc6c3d786150836) (w 0x36fc2a78327064a 0x1f142db85a11cae 0xe5c49d8b9b0b16 0x225c046839d0726)))) (q (q (q (w 0x106e27a897685c3 0x14cc25a8211042e 0xfe461287970c4e 0x12d420d497d8282) (w 0x14d429981f5098a 0x30a220dc6210c4e 0x6c03a8327064a 0x1f142db8e5712fa)) (q (w 0x24ec5cd85a10b16 0xe5c1ce87af0636 0x265e2a7808d0726 0x265c3138b710835) (w 0x168472b831b0f5e 0x2e6c2c587c50b6e 0xe741c983971276 0x58c74a441b811a))) (q (q (w 0x9424cbc29f057e 0x158c296864b125a 0x14b64cb85b715a6 0x15a429480fb08c1) (w 0x16dc54a86cb0c8a 0x14a412782e08a53 0x25f420d81430a5a 0x16843e285b71cae)) (q (w 0x121c44b8dbf0b16 0x2e6c18d87af0916 0xe4c1cb839d1276 0xc940aa424f811a) (w 0x25b20aac08d064e 0x1f3c0aa86210bce 0xe5c195861514fe 0x2c04170808d064e))))))) (q (q (q (q (q (q (w 0xe4c1cb85b7056a 0x225c2d0808d073a 0x5545088a9482ab 0x19d433d87c5017e) (w 0x112422586510ca6 0x18544b987b1049e 0x24ec5cd8329064a 0x2341c98397073a)) (q (w 0x12c416086ca82ab 0x1ec43e285b705c3 0x5560aa867f0cf6 0x2340aa82491719) (w 0x2de42c589b88837 0x106c245824f112e 0xc94195861502aa 0xe5c1ce893b1736))) (q (q (w 0x6120aac08d0726 0x225c78281858b3e 0xcac30a8b7912e2 0x153c19383250f5e) (w 0x5543708b9b0f66 0xe5c1c9839d1276 0x1a144b3424f811a 0x1ebc19588971e0a)) (q (w 0x1b843d98b9b064a 0xe5c1c9839d1276 0x33c449e441b811a 0x155420d848d1b7e) (w 0x1ecc2a78249049e 0x24ec0aa86e10f8a 0x2341cb8393073a 0xc9c0c280a8849f)))) (q (q (q (w 0xe5c1ce893b1736 0x1ecc2a7808d0726 0xad440a418582aa 0xa1c00d87c10837) (w 0x61442e837d00ea 0x55437087c5049e 0x24ec19383250a9e 0x2341c98397073a)) (q (w 0x55413b87da82ab 0x32c52241558a9e 0x25da127c2c1030b 0x12f415782c31c46) (w 0x1c1408e42af89a2 0xddc6ad89b88a53 0x1c9420c8e028a5b 0x198c1db81868ad3))) (q (q (w 0xabc54a41878caa 0x16dc35289d31b96 0x15343f98bf4855f 0x2f4c0078154925b) (w 0x10246988019127b 0x25b61ac8bdc92cf 0x21624b9c67f1869 0x14d2142c905050a)) (q (w 0xd8c13544c5898a 0x7640f28d6a84d7 0xa1441e497d8372 0x265e0a58c08850b) (w 0x32324cdc03d18e1 0x21ca4d6cc89067a 0x26de482883d050e 0x23b24ddc0ef161d))))) (q (q (q (q (w 0x23b6214803d0072 0xa144db81610761 0xec626d89b8850b 0x135458189bb08ed) (w 0x26de23e842912b6 0x4dc41a8b8101fd 0x13841608906906b 0x2e8c3e780af0efe)) (q (w 0x10a440f82570d32 0x20d2270c0bf08fa 0x216406d87cf06be 0x5844db88d109c2) (w 0x311c19e847d0cfe 0x22bc6a28039017e 0xf841f2847089c3 0x1a541b18a768eff))) (q (q (w 0x25563288954936f 0xd7c33080bd0f9d 0x1284252847108e6 0x23ac5838ea28cc3) (w 0x237c214816112a2 0x11f401e89bb065a 0x270614288af09c2 0x253c25080af1b51)) (q (w 0x1440cf8b030f9e 0xdf4200840b0062 0x2dec1ae87b506ee 0x227c583847d0d2a) (w 0x2fc330844a833f 0x504081810501ca 0x104c2058b0311a2 0x198621483770802)))) (q (q (q (w 0x27a60dc86fd1b6d 0x604341c68317bd 0x19841ae836f13d2 0x1d403687f90f9e) (w 0x198621480630062 0x6044be827b0e51 0x25f634d87cf0d06 0x12c43cd821f1d3d)) (q (w 0x5c44cd833310b2 0xeac0fc897d003a 0x15942b1858705de 0x2c0c2a68bf7120e) (w 0xd741af840b11d6 0xe04684834b06ae 0x58447c866106fa 0x27040cf88df0852))) (q (q (w 0x22bc14284e1107a 0x19ec69f890682e3 0x266c0fcc44f0962 0x240421481610072) (w 0x195453d844e843f 0xf6403688a70f9e 0xd743da837706fa 0x112a330c4290d2a)) (q (w 0x241a0fcc90103f2 0x20d2480c9011b26 0x2fdc57b88d1171e 0x7e405f8901038a) (w 0x5c410f866111d6 0x237c2148161103e 0x138441e89c1033e 0x3bca0b8c8af050a)))))) (q (q (q (q (q (w 0x11f40b8419f89b6 0x73c1894171915e 0x154443d41f983ae 0x32c1608256843f) (w 0x241c330c16109c3 0x9d442c88c1000e 0x20d60b88285115e 0x1b2a341c42d0d05)) (q (w 0x348a161c2c30b7e 0x3aec10e49018efa 0x1dcc39e878101d2 0xc4c18781f30ef6) (w 0xf2c2498d8a92fb 0x50c07d891f08c6 0x3a7c067897d01f7 0xad411d823904ae))) (q (q (w 0x227447c883d024e 0x2304003890702c2 0x17142e1864d10e6 0x22bc00389070b6e) (w 0xa1441a81711182 0x3ee32680fa824f 0xc4c18781f3036d 0xebc07d81f90b8b)) (q (w 0xad411c82571d3e 0x237c41e817310b2 0x241c0b088f9024e 0x5c446088af000e) (w 0x3ee142883510e6 0x191c07d82bb0d8d 0x23044578007120e 0xa1441a887302e2)))) (q (q (q (w 0x216413b883c81f7 0x20d443980fb19da 0x2304003890702c2 0x3ee14288af02e2) (w 0x3412093c2bb19b9 0x19cc67141718a0a 0x20d61ae8d16850b 0x95a44ec485127d)) (q (w 0x2d424cdc1cd0396 0x175c77a49c18e1e 0x27e627b853093d3 0x211a4fdc0750fc1) (w 0x3a508c35d0c5e 0x5aa50dcb8f06ae 0x5bc4a787db1392 0x154406a8dd10d2a))) (q (q (w 0x226c41085790cf2 0xe441ed896c82d7 0x21524a7c591114e 0x15b40b5896d94a6) (w 0x1ed42bc456d8c2a 0xecc74149c98c2a 0x3a0a510c4a107b2 0x28cc0934a3d89aa)) (q (w 0x292610381c69483 0x4863bf81210a8d 0x1e1c5e086ab14e1 0x9ca3d1c7a10f46) (w 0x160c0c1834b130e 0x2d3449449878b0a 0x24843bb4929961a 0x1a8638b86a09243))))) (q (q (q (q (w 0x2cd428c8a1b08e9 0x27aa52ec4291996 0x3dc52e49eb8e2a 0x297e00480de94bb) (w 0x1016202840f1d05 0x2922530cbdb0fb5 0xa5c320863f03d2 0x18dc11286129493)) (q (w 0x29de3018e8294d7 0x16ec55881cb189d 0x29ee1b38c3a8397 0xd2c1ae8aff1099) (w 0x14de33a853694ff 0x24e2535ca6b0c81 0x5043f04a8d8f46 0x2a4e2f289529523))) (q (q (w 0x316a54bc40b1831 0x3a0a112c2251582 0x26dc41a8a79066e 0x256c51e4aa18852) (w 0x383433f8c4719fa 0x28f623d84291542 0x1f3633f87cd1d05 0x2cc23984a70cdd)) (q (w 0x1a5413540b3815e 0x2a862e78e8084d7 0x1ed41ae8a2106ed 0x4ec6778c469443) (w 0x2a8e1f584170fc2 0x1f84555c1410209 0x2a8c1c0806300ea 0x208419e8d45017e)))) (q (q (q (w 0xcf46238a210af2 0x1f840a081029443 0x39408f806300ea 0x3a0a551c42912a2) (w 0x2a8c20583d90a32 0x226c70688210f6a 0x1f32510c47d1442 0x226c4e489b70a0a)) (q (w 0x11ec51e88530af2 0x11ee2148a211092 0x11e24dbc8871249 0x15e24e4c0f70d32) (w 0x5046774a218826 0xffc20188490fc2 0x37fc3f04a3d87d6 0x31a44244aa3882e))) (q (q (w 0xfac51e8ec91567 0x139e2738a3d8962 0x28f442b8a6f108d 0x29e47414abb908a) (w 0x288455d8ac587fe 0x3a0a55dc3b309ce 0x2aec1d984d507fe 0x19fc2a889b8959b)) (q (w 0xecc551889b067a 0x212451e83eb0962 0x2eaa55dcabb159a 0x2a8c2bc4acf8d26) (w 0x212425883eb1576 0xffc2744aa3959a 0x2aee51e83b31d06 0xfac55d84d51565)))))))) (q (q (q (q (q (q (q (w 0x2b142734ab38962 0x2acc42280a9108e 0x20fa273c3b31546 0xfac6344ab39c1e) (w 0x37840824abb8962 0x283c2de85eb0b06 0x191432484230d8a 0xb0c099843d0882)) (q (w 0x135442280cd163e 0x105474187e10922 0x214c55d884907fe 0x215c1d984b11082) (w 0x139c4268aa3147a 0x1f846ff88488587 0xfac16184170826 0x246c48942c38962))) (q (q (w 0x244e1f58e0e89cf 0x139a161c2c312d9 0x11ba1ebc3db07ae 0x139e345847f0852) (w 0x393248dc5d11d01 0x105442587e10b6e 0x167c16183eb1896 0x6c62f381b092db)) (q (w 0x133c48ec0cd1239 0x1f7251ec2bb141f 0x2a8e42780cd026a 0xd5c7418ec91da9) (w 0x20d41bb876b1c1a 0x5ac20984810e36 0x2aee52988551112 0x2d6a566c88718fd)))) (q (q (q (w 0x2b5a569c71d1582 0x15544978ad9865a 0x11ec422856d0af6 0x21544448a791092) (w 0x13e43c9492f94a6 0x325c42484c3144a 0x212c42783130416 0x11ec42280cd0546)) (q (w 0x5ac706835d026a 0x2b7652988551112 0x1c0c2fc8dc11599 0x2154444816b0d62) (w 0x2b7442c4acd94a6 0x294c42a8e0d159a 0x21141f58dec959b 0x294c42a888908f6))) (q (q (w 0x21544e4888895bb 0x18a436a4ae194a6 0xedc1bd4ae38db2 0x1f6c7418ae300e6) (w 0x10bc05283751906 0x199432b86690862 0xd7434a882102d6 0x294c42a88891c1a)) (q (w 0x14c42778ae095db 0x2b8c4c14ae18286 0x21fc32a818f0cc6 0x2b745768ae10962) (w 0xd74410816b0286 0x21547068889159a 0x35e45ee4ae194a6 0x39dc20984811576))))) (q (q (q (q (w 0x15b45668ae11092 0x38341ae816b08f6 0x15b652988551112 0x2aee0668137140d) (w 0x174c741851908f2 0x2004560826115da 0x1c7469686950316 0x8c464b8849108a)) (q (w 0x5ac410856d107e 0x3834444835d08f6 0x2b720c5ca5310aa 0x21240c584171522) (w 0x15b441f8231192e 0xd74410847b02d6 0x294c42a8e0d1112 0x15b66d08e828317))) (q (q (w 0x2a5c3208cf50586 0x200438e822515a6 0x22240b5818b0b9a 0x15b2112ca5310aa) (w 0x2a5c32082c30802 0x22240b5818b0b9a 0x37b22b6ca5310aa 0xfac20b87e1028a)) (q (w 0x37244248225107e 0x11ec422818b02d6 0x89652988551112 0x2724084835f17b1) (w 0xe6428c80f7025e 0x20847708699085e 0x24bc3098209040e 0x15b438186790732)))) (q (q (q (w 0x62c2e682250c76 0x294c42a888902d6 0x6740d48948825f 0x19a42188cbd0fb6) (w 0x173477080f71392 0x294c42a888902d6 0xf941f388210316 0x20040978a1b1d06)) (q (w 0x62c2e682250c76 0x294c42a888902d6 0x8141038b7e825f 0x197433585510c26) (w 0x18ec0978391138e 0x19e42b68703044a 0x22240b5818b0b9a 0x3a0a097ca5310aa))) (q (q (w 0x1daa0c5c5190a3e 0x22244248e770902 0x1f6a104ca5310aa 0x90c0d0422581de) (w 0x20841148ec10343 0x2224400816b025e 0x26c2097ca5310aa 0x21544448c4719fa)) (q (w 0x684444416b94a6 0x3b041148a5310aa 0x2c5a0d0c8211002 0x21222b6c6490a96) (w 0x24be0d08dc9027a 0x6846e48849144a 0x27224a4c16b108a 0xa45644acd883a)))))) (q (q (q (q (q (w 0x10ec21e83a315bb 0x13bc4278527159a 0x2ba44448ded09f2 0x3aca566ca5310aa) (w 0x5ac42281a11b92 0x19242a589d095c3 0xfac31d85e50b06 0x28444268ae10a6a)) (q (w 0x21644a48acd0696 0x1554097892f0da6 0x372442485cd0cf2 0x5ae0b588450342) (w 0x33d474182c31379 0x1c745698a970c82 0x17340d0816b107e 0x31a20b5c6791002))) (q (q (w 0x1c7c42481a18986 0xfac41f86b30da2 0x37bc42446d18586 0x100c1ff86d38fc2) (w 0x311c42283eb1d06 0x294c42a88890586 0x102420686d2925f 0xfac33c86d1125e)) (q (w 0x22241618c47108a 0x223a368ca5310aa 0x2112369c5e516ce 0x21544448c470342) (w 0x155c42441a194a6 0x1b441da892f0342 0x215444483eb0586 0x29da0d0c83f14a6)))) (q (q (q (w 0x120438f876b1daa 0xed652988551112 0x155e3488c991e31 0x1b9c11582d51759) (w 0x200436a86a30d6a 0x8ac0a3808a8457 0x2b92115c83f1002 0x18845868ae9042e)) (q (w 0x85e1fc81410c4a 0x2164369822b0fc2 0x155440088410aae 0x21240b588530342) (w 0x311c0978845076a 0x1afc52988551112 0x8ae1e18679107e 0x15540978841042d))) (q (q (w 0x22240b586d310a6 0x85e35f8a5310aa 0x15c407780f516ed 0x198c33284790ade) (w 0x155e33c86d90cb6 0x4b405180e5134d 0x176c31182e50416 0x22404585570b6a)) (q (w 0x2224400818b028e 0x1f843698a5310aa 0x8ac3838859042e 0x4bc0b588530786) (w 0x211441f83b51092 0x294c42a8889188e 0x3d449d46d18342 0x82c0968c0101de))))) (q (q (q (q (w 0x16d42ed862305ca 0x22c0c580890aae 0x85c3f086d10262 0x8ac38388590da6) (w 0x20047418a1b0786 0x21240b588530342 0x311c0978845076a 0x20fc52988551112)) (q (w 0x198c18a86d88117 0x19e42ec89c71daa 0x51c0438e00825b 0x20fc4008ac10446) (w 0xb40858eec810f 0x82c0c581471312 0x16d42ed86d30c46 0x21c49986d910b2))) (q (q (w 0x4bc0b588531002 0x22242178679107e 0xb63598a5310aa 0xb43f083f91bdd) (w 0xed4424812d0116 0x21544448c47108a 0x20fc0b5885314a6 0x12c4634402d8342)) (q (w 0x2b7421d4087805a 0x1544453408b9446 0x24e4426869506ba 0x115457785030da6) (w 0x4bc52988551112 0x1e1c3d0839902d6 0x2894420884f0922 0xfb404581370c92)))) (q (q (q (w 0x1364422808707e6 0x20fc2aa884f0922 0x5ac429802d0962 0x1544546884c810f) (w 0x10dc27289c70a96 0x4bc22a884f1082 0x222436985250cf2 0xfb41f98a5310aa)) (q (w 0xdda045c16b10a6 0x11f4665833d1436 0x12c40458c68825b 0x2004444812d108a) (w 0x552045ca5310aa 0x2f6c238806b01de 0x294c42a888906fe 0x10ec56e843c828f))) (q (q (w 0x88e5778858842f 0x215444480870116 0xb40d0883f14a6 0x120438f848e805b) (w 0x22240d0802d1092 0xb641f8a5310aa 0x311a043c4ef0529 0x294c42a88891362)) (q (w 0x192429382168117 0x68658689291b36 0x24a43218b6f0dca 0x6440f0421795d2) (w 0x229c1e181ad0f52 0x213434a835d0aa2 0x210436e8ae9042e 0x2c342aa8455109e))))))) (q (q (q (q (q (q (w 0x214c0168143025e 0x212423e884502d6 0x294c42a88890902 0x9c433741918d7e) (w 0x6b6741842f1b1a 0x15442ca8605138e 0x1a4433c835d16ce 0x1ac452988551112)) (q (w 0x1a4433c81ac8457 0x294c42a88890d62 0x9c62618aa2835b 0x16241a581ad0786) (w 0x21140a18b0d0306 0x4bc240884908fa 0x21340b58853005a 0x222433c89c70456))) (q (q (w 0x64442c8a5310aa 0x215407b8888835b 0x5bc17b431594a6 0x11e43368d0d0512) (w 0xb41818801062a 0x19e44e388870d22 0x216452988551112 0x20820b7c1ad0322)) (q (w 0x2e41058bd90066 0x15b42da84af0c46 0x160c663856f0cde 0xd7c1b684691436) (w 0x6b40b7834b06ae 0x19e440089c7110e 0x214c097847d108a 0x1ac4444869102d6)))) (q (q (q (w 0x64442c822b109a 0x2722019ca5310aa 0x152c2c1834b0a42 0x213409788890cd2) (w 0x21540c888590456 0x140a019c03314a6 0x17a413840b98966 0xcc2f28b67109a)) (q (w 0x21244228143161a 0xb4444848108fa 0x294c42a816b10a6 0x14d458680b88067) (w 0x311c30e88450a66 0x26cc16a86cf0622 0x21042ec88870dfe 0x17a43488455109e))) (q (q (w 0x2164358875b1092 0x17945b3884d0da6 0x5ac429802d1112 0x1b6205cca5310aa) (w 0x13bc25886ff0642 0x5be35885330a6a 0x1edc37f84b11471 0xc4c18882a305aa)) (q (w 0x19e405c816f0c3a 0x212435886910606 0x179436988590eb6 0x5ac429802d1112) (w 0x212409e8a5310aa 0x179436988590eb6 0x21540b5802d1112 0x2bd44d840b994a6))))) (q (q (q (q (w 0x21544448429188e 0x6820b7c03314a6 0x4f4512853507da 0x115442788410922) (w 0x211405c85551112 0x5ac429802d02de 0x294c42a822b109a 0x646258812f0d7e)) (q (w 0x4f429a83ed1545 0x12c40c88e830742 0x214c016816f108a 0x21544448af502d6) (w 0x1bfa0c8c03314a6 0x28940f384ef1e92 0x103436c83c1027a 0xc0c33c85d90672))) (q (q (w 0x211435888890d22 0x294c42a802d02de 0x152c137866e8343 0x1bfc237834b0b06) (w 0x6440d08887136e 0x222434880b90066 0x1ac433c8d4b0fc2 0x21340b58853005a)) (q (w 0x4bc52988550456 0x286c20181468343 0xcc40088871d06 0x1ac433c8d4b0fc2) (w 0x4bc0b58853005a 0x215444481a1085e 0x68433489c714a6 0x33442241478cf2)))) (q (q (q (w 0x64420e843d02de 0x6460b788450962 0x352c3f080751041 0x214c01686b10cf2) (w 0xe020d0c12f02d6 0xcb448981a10066 0xb40b788450876 0x11bc1a585828343)) (q (w 0x6820d6c41d0c92 0x213444381ad0986 0xcc05c86910456 0x294c42a8889025e) (w 0x1b620d0c16f108a 0xe442ec860f1b9a 0x19e40a381910342 0x5ac01686b10606))) (q (q (w 0x6b475341478456 0x1c142868be30c06 0x51c424875b0f22 0x222434880b90066) (w 0x21340b5816f108a 0x4bc52988550456 0x15441028594828f 0x1834308869506ba)) (q (w 0x190c2958a7082df 0x160c10b83090c4a 0x22c42688450362 0x21041a5835706ba) (w 0x4bc4448455109e 0x5ac429802d0aaa 0x21540a388590172 0x366a045c6bf14a6)))))) (q (q (q (q (q (w 0x188427984f9075e 0x6464208ab30a66 0x294c42a80871111 0x1ea415181e08343) (w 0x12c435186ab0daa 0xfb40d085310dca 0x22c0a1819107e6 0x213c42088490e5a)) (q (w 0xc0c33c8555025e 0xcc0b58853005a 0x294c0a388590172 0x934238402d8d7e) (w 0x143c34c80f7130e 0x1bac37282d50c86 0x3dc5c18b7e8117 0x162416a81830d32))) (q (q (w 0xd2c1ae884d0362 0xb404584ef052a 0xcc05c814710b2 0x2154444816b10a6) (w 0x2222016c12f14a6 0xce5298855052a 0x13e40a18b0d04e1 0x120423e8849108a)) (q (w 0x294c42a88890066 0x212c4448a7f09de 0x22e5298855005a 0xb44258a7f1111) (w 0x51e52988550173 0x11d428f8669114d 0x51c07b86990066 0x215444486150dba)))) (q (q (q (w 0x38740f0403394a6 0x2b7c1f6877d0f52 0x120442481430a66 0x2dec42288f30066) (w 0x2d7c425884f1082 0x1aac322864305b2 0x4bc37580f70dca 0x2154444808b005a)) (q (w 0x1346dd403394a6 0x35c42c181cb028f 0xb643218033109a 0x213c37586e516be) (w 0x2154016884b025e 0x320a019c08b14a6 0x2204641416b8cd2 0x1ea425881e10546))) (q (q (w 0x50c586853115d2 0x213c42088490e5a 0x22c2f685e50606 0x223c5bd88450dba) (w 0x215444486150066 0x5ac23a408b94a6 0x1a542f2808b0902 0x1854019888f06ba)) (q (w 0x3dc52988551112 0xce52988551112 0x1c14045c4151969 0x4fc3f088490902) (w 0x294c42a88890286 0x1794641884c82d7 0x3874311854b0a9a 0x21ac13841918b76))))) (q (q (q (q (w 0x213c420877d04b2 0xfb413841a1961a 0x2c340d081fb0c4a 0x6441468b7b108a) (w 0xc4416a87911092 0xcc42c83150626 0x2224097802d1096 0x2cd20d6ca5310aa)) (q (w 0x68412c884509de 0x6b4426892d0efa 0xa343c888490322 0x2104188831305aa) (w 0x2224348884b109e 0xb40198859062a 0x6465298855025e 0x10a423e8ccb136d))) (q (q (w 0x68652988551112 0x60c30d8eb70355 0x21342a6858705de 0x221c23c834b06ba) (w 0x1a44016884b025e 0x2154444803310b2 0x1d4105831514a6 0x6b610c87e11042)) (q (w 0x212c2a68b4d04e1 0x216418a81a1108a 0x79e097802d0066 0x61c6bc86f11905) (w 0x1a441ae837b08f2 0x85e28683cc830f 0x2134115c1e71092 0xe441d0840d030e)))) (q (q (q (w 0x216418a8889035a 0x294c42a86150066 0x8643f0882100ea 0x8aa0c3c2a30322) (w 0x294c42a88890af6 0xe4401988590c2a 0xcec19441ad8742 0x21341ae80a506f6)) (q (w 0x1d4400840d035a 0x64410c87e11042 0x215444481870862 0x1e2442640a594a6) (w 0x11dc4248b0d03ce 0x19a421780a51d06 0x6844228889030e 0x21540198859062a))) (q (q (w 0x205c42440a594a6 0x1794177884c830f 0x11e437f834b06ba 0xb543c881870a42) (w 0x212c09780a5061e 0x21544448691005a 0x68442286b114a6 0x2960198859062a)) (q (w 0x2920c3c2c31e8d 0xce019885902d6 0x222421488171089 0x123a052ca5310aa) (w 0x2124240871f030e 0x22243328657014a 0x18545298855005a 0x123a052c033107e))))))))) (q (q (q (q (q (q (q (q (w 0x2224240871f0812 0x22243b78a5310aa 0xcc41f8a5310aa 0x61e574892882d7) (w 0x37640c8ca251089 0x5541ec85310962 0x2e8c53e808708de 0x286c0b588490d32)) (q (w 0x2944448e831002 0x2122043ca5310aa 0x21c0d0c16b026e 0x21144ba8b9c810f) (w 0x221c66341ad8d66 0xd7453f88590d22 0x2aec23841e78c2a 0x294c42a88890316))) (q (q (w 0x21c0d6816b1092 0x1acc0f3802d0c2a 0x215444480870732 0x21e016884b14a6) (w 0xb44258a7f0445 0x21544448033107e 0x130c29741ad94a6 0x223c54683ed09f2)) (q (w 0x21342a68aef10b2 0x185422a884f1082 0x4bc1d08033107e 0x332c422802d1096) (w 0x5ac4248889010e 0x23ba0f3ca5310aa 0x55419d8bc71522 0x21c0d6898101de)))) (q (q (q (w 0x254434a816b1092 0x215444480a503ce 0x2e442c408794a6 0xcc41f80870e0e) (w 0x28fa05cca5310aa 0x13bc4268a710c8a 0x294444847112a2 0x21640b588490172)) (q (w 0xcc41f80870e0e 0x222407b8a5310aa 0x31920d6ca5310aa 0x5541e181e79362) (w 0x3bc2a687f1151a 0x11c44b1884d111e 0x25d4665818b0f6a 0x216405c81ad108a))) (q (q (w 0x213c42080870e0e 0x212c097888908aa 0xcc41f8615005a 0x21540b58849014a) (w 0x1ab4495408794a6 0x39140a086251b2e 0x1fc4546818707da 0x216444781cb0b0a)) (q (w 0x1154427884115de 0x2114019883f0c2a 0x21342a6888908fa 0x212c097816b1092) (w 0x21c5298855005a 0x13bc23e81908067 0x22240b58849010e 0x212409b8a5310aa))))) (q (q (q (q (w 0x33407f40b982d6 0x2e423c80e50342 0x21c23e8845014a 0x215444480330d2a) (w 0x2224019835d14a6 0x2cda019ca5310aa 0x3b2429f40878d22 0x212473b84130902)) (q (w 0x214c52988551112 0x382c4c440a58066 0x29409d83f48173 0x294c42a888906ae) (w 0x112405c8a1a82d7 0x21144ba84291996 0x2154444835f1002 0x10dc07040b994a6))) (q (q (w 0x3343ee41878172 0x68642284c30323 0x294427818715e2 0x294c42a888906ae) (w 0x26c40c88844830f 0x6820c8c84f0962 0x5ac0c8818708fa 0x13bc052813b109e)) (q (w 0xd7442685f106ae 0x5ae52988551112 0x17940b5808710b1 0x214c52988551112) (w 0x4bc17784ef0066 0x21341a5802d1096 0x294c42a888906ba 0x11f405c8af082d7)))) (q (q (q (w 0x289429888450962 0x22241ab80a50276 0x289205cca5310aa 0x332c42488450276) (w 0x5ac05c818b0a1e 0x1f8452988551112 0x18ec18581aa8173 0x60c410823300ea)) (q (w 0x4bc17785870bca 0xd74426854d0696 0x212c52988551112 0x214c05c8417005a) (w 0x143c05240b98066 0x215444488490722 0x13745ee40a594a6 0xb40528e830c06))) (q (q (w 0x39dc20982090172 0x2124240803310a6 0x29652988551112 0xbbc6b8804d15a9) (w 0x272c51f8c05169a 0x12c44d8884519de 0x1794052812f109e 0x294c42a8889010e)) (q (w 0x1ac463f884d0a9a 0x212c01988530e06 0x4f41878e65005a 0x2bbc5f6883f0baa) (w 0x2944008b3d05aa 0x294c42a88890d22 0x214c42c87030d62 0x222442c85210066)))))) (q (q (q (q (q (w 0x89209dca5310aa 0x13bc0b5c47112c6 0x64628c816a830f 0x2920d0ca190dd1) (w 0x10a40f341ad9452 0x22240d6884512ea 0x21120d6ca5310aa 0x6447418ccb1452)) (q (w 0x29405c8889035a 0x2920c8ca5310aa 0x211451281ad826e 0x294444819108fa) (w 0x37a0c8ca5310aa 0x42423e8af118ca 0x130c4c4884512ea 0x222421784ef0962))) (q (q (w 0x2940c88a5310aa 0x61e5ed818683cf 0x11f442280cd0f25 0x79c29a83eb030e) (w 0x13e4016884b109e 0x29409d8191035a 0x294c42a88890172 0x826261879283cf)) (q (w 0x3a0c6658845019a 0x64427c81ad03ce 0x212c444884f0276 0x2945298855005a) (w 0x33409b82088277 0x11f44228191909e 0x2e44258889030e 0x214c09d84010786)))) (q (q (q (w 0x215401680a50066 0x17fc043418794a6 0x11f46ec816a835b 0x14c42588191108a) (w 0x212c55b87e10282 0xb420083c30172 0x222401988530276 0xb60528a5310aa)) (q (w 0x1e843c381371b55 0x213432186ab1272 0xb42f285fb0dca 0x4bc22a884f1082) (w 0x4ec0d688590786 0x2154444803310a6 0x147c0c380a514a6 0x4ec52988551112))) (q (q (w 0x17fc28e8086805b 0x151c16185428067 0x34456a843a810f 0x2e61b38c8a814b) (w 0x4be036835b0e95 0x19440c580df1965 0x24008847508e2 0x3d4214847d06be)) (q (w 0x61e01688568277 0x32e465580af064d 0x13bc513419189ce 0x79e26d8e82835b) (w 0x12840d688490a16 0x3d607a8224835b 0x6b60d6896b0315 0x286c23984a51e15))))) (q (q (q (q (w 0xcfc3ed816b01ea 0x6b421488010276 0x11cc19f80f48277 0x10a409d844d0ca2) (w 0x3dc23940f5835a 0x113c0b5c6510277 0x3d60d6842901ea 0x6b407a816b1965)) (q (w 0x1a6423940f58852 0x14c427780f702d7 0x12c426d8849026e 0x13bc0e141ad8852) (w 0x2124214869908e6 0x25544ad4209830e 0x67a104c4290412 0x103c71f419f8e4a))) (q (q (w 0x213c42082af10a6 0x215c42581ad08f6 0x10a41c887cd0c02 0x3d410480af072a) (w 0x2fc77b8a5310aa 0x6b607a820901ca 0x2124111c13701fd 0x2fc10480e5035a)) (q (w 0x4452f41ad81ea 0x394214816a8023 0x4dc07a80bf01fe 0x112470584ae81eb) (w 0x6b40c580f482d7 0x14142858e8281eb 0x3d442481ad1116 0x62e32984ae81eb)))) (q (q (q (w 0x61a07ac47d01e9 0x1adc66341ad8992 0x8963818be88413 0x1be469982071365) (w 0x6445e2422b8d62 0x8ce214847f18ce 0x79a126c97b1bad 0x81c30841e789aa)) (q (w 0xcfc3c68b7a84df 0xa5c0ed81fe84e3 0xd2c2d88b7e83b7 0x3dc23984710cda) (w 0x10fc326825483ff 0x226400388748613 0x1a5c1b08e168617 0xc8613b883a862b))) (q (q (w 0x164a1dac4331355 0x12ac13482f704de 0x9b43a143c18d2e 0x2a241038272879b) (w 0xf02103c697032a 0xf8414b8019157e 0x154434b887b04e6 0x6f400b8681047e)) (q (w 0x2dc218842d0cca 0xdd400c42978866 0x15d42b883b90bc2 0x12ac163825b0783) (w 0x6f434085510d2e 0x10cc218842d0cca 0x9a414b859284b7 0x96e2a8869704b6))))))) (q (q (q (q (q (q (w 0xf844c98abf0031 0x27c435d887b0b26 0x154411f825b0cde 0x70400b86810d2e) (w 0x97c1e04297837a 0x1ad435d8297079a 0x6f412d866f053a 0x1a0411f85510d2e)) (q (w 0xe6463e809084b7 0x20b426489d2852f 0xdb41b5853f107a 0x129c35b8727114e) (w 0x19bc14b80190946 0x9d413c80b50642 0x16d40f485d104c6 0x350c2ba85710772))) (q (q (w 0x63c0ca81c702ee 0x1a0411f85510d2e 0x9ba14bc25b002e 0x97c37985710ba2) (w 0x81c139866f038e 0x1a0411f80af016a 0x21ec1f0825b002e 0x1a5c2a882970b26)) (q (w 0x15c40f4826284df 0x81a0f4c68102ee 0x9bc0f481c701da 0x8fc2a8801704b6) (w 0x9be2a8831484b7 0x56404688931031 0x3c6c1934297903a 0x164c2c8815b0332)))) (q (q (q (w 0xa7612d85510d2e 0x15d401d83150649 0x8fc2a8817703d2 0x153a0f4c25b0d02) (w 0x96c13783218f06 0x2682137c5511e36 0xa5c1a5895f1c4e 0x2e4c406880b10ee)) (q (w 0x1794137815b011a 0x1a5c2bd8555053a 0x5543e9426f847e 0xc5478d8320852f) (w 0x96c2a8826f058a 0x1a5c1b38e1684df 0xb1c2fd85e0853b 0xd141318571001e))) (q (q (w 0x1544192803b16ee 0x37cc2ba403b8d02 0x7a40e38a030076 0x34ac2c88877032a) (w 0x1a0411f86970b2a 0x1544137829d04b6 0x206201dc26f06ba 0x10bc4ea41e9811a)) (q (w 0x20ec26786c484b7 0x2441cc861084df 0x65e34b8196858f 0x21c2190c0071055) (w 0xd0c2b743678582 0x20ac05488288687 0x215405488468783 0x19fc1a143cd908a))))) (q (q (q (q (w 0x22ac02b88bc8687 0x215c537884487b3 0x10ac008844e87eb 0x264c0e0809088d3) (w 0x9cc11f828888f7 0x135426d8e748957 0x30c43348c0a89cb 0x105c3168077005e)) (q (w 0x139e245837706fa 0x140e33f833d1235 0x14be19b840b0701 0x25da2abc9a51079) (w 0xc3c36581f3074e 0x15b65a08b1d0626 0x212c4298b1110ad 0x17560658bb88b63))) (q (q (w 0x176e33186b91c49 0x125e04684971031 0x104c387815f0a7d 0x2bd404688190a1a) (w 0x279a300c47d0852 0x1804407860d8576 0x263a300c8d3103a 0x200c16a830f0262)) (q (w 0xaec04688190e1e 0x18344078413090e 0x1804406858b103a 0x4c006801705aa) (w 0x162e401808d1032 0x180640182d519a5 0x3c5230ec08d1949 0x15c22d408d811a)))) (q (q (q (w 0x162c4058601103a 0x116e009800d002e 0xd5655a835505dd 0x8aa2c5c67f18b9) (w 0x29422046018e0a 0x242c0fd8952814b 0x135426d885c8ca3 0x1ab626e8e348d03)) (q (w 0x14a235ac50f1115 0x19e44e345298a0e 0x1aee26d8e3a8d73 0x2042301c4810c05) (w 0x1c5c65846cf8292 0x1b4e24088348da3 0xf5a36ac67113d5 0x1a645bf43d78a3a))) (q (q (w 0x1bce38e8b5a8a3b 0x172a383c67317cd 0x76c52445cb8b4a 0x1cb62048ac483b7) (w 0x27d22d3c5a70be9 0x15442bb45f58ce2 0x1abe1cf86ae8aef 0x832147c0c3051d)) (q (w 0x19cc53941b38366 0xabe2d082ae841b 0x253a0d9c1b31b61 0x167402247438d12) (w 0x15b658c856c808b 0x1dbe474859d11b9 0x1e0e02b8a6f1075 0x2c6456e478984f6)))))) (q (q (q (q (q (w 0x2123e6c43b087a 0xce455040858b4a 0x203602b8dce8fa7 0x3a41d480251855) (w 0x10f421f810501ce 0x107c066813518c2 0x15c537883b101a 0xae4601480d8aaa)) (q (w 0xbe634982f89023 0x205e2e882291551 0x15c0548a6f0edd 0x26544f7476f901a) (w 0xb3413b83f4901b 0x63c34b8057086e 0x1dbc02b8a6f10e2 0x164a1fac7830f12))) (q (q (w 0x1a3c33189f103fa 0x29e419c86ae83fb 0x9ae30a86d304d6 0x1dbe35384930d91) (w 0x143438282fd0455 0x217c1fa88608f07 0xd042ba481990de 0x15c00388a2906b)) (q (w 0x21ee62a88e290ef 0x254a440c3cb11f5 0x71a443c3c9078e 0x222e33582431d16) (w 0x16222bfc57f1075 0x1b022c4c1f703f6 0xf5c2a345098a12 0x223e13f883a8d83)))) (q (q (q (w 0x224e1bb83b717b9 0x22e246870b0115 0x25c400583950869 0x312a005c669191a) (w 0x1fda21ac42b09aa 0xfd448148dd8282 0x146c37c48ef911e 0x14644e4451b8d6e)) (q (w 0x4c418948f3885e 0x244e708892091f7 0x131248dc59d16a5 0x13d4278838f15be) (w 0xaec2b644c59ca6 0x1f4671c87d09243 0x361a043c515010d 0x86409349298e1e))) (q (q (w 0x24ce20a8c76925f 0x24ee243892f0fc2 0x134415d87a903c1 0x50c58941e1897a) (w 0x21e09880869293 0x1dec4bb879b1c55 0x3bac052479b8746 0x253e3398cba814b)) (q (w 0x138a4aac07317a9 0x2592271c3910732 0x256e3348c8d0062 0x38c24b8c4f71b89) (w 0x91c42c497b83f2 0x1d1e3928746848f 0x63c4c0c91704e5 0x179423280e51042))))) (q (q (q (q (w 0x242c4a9888105aa 0x13f431788570d2e 0x170c15d8e30930f 0x9ec41f88c90f52) (w 0x367c37381c91096 0x36cc2f281c71116 0x19643358243122e 0x1a5c420884f1002)) (q (w 0x215c0c789870d4a 0x107422446598c5e 0x1f6c2318487067e 0x9cc0cb80e501da) (w 0xd2c2f286e705aa 0x211434b887f0b26 0x63c529885507ea 0x59c1d485669117))) (q (q (w 0x1d8c2e1801d0d8a 0x1ddc6d180ed0fb6 0xb5c16c8273032e 0x1a5c420884f05aa) (w 0x20fa0b3c6a51696 0x152c0b3819799a6 0x281432c818f1116 0x214c4c3884b1696)) (q (w 0x215c352857b107e 0x192410145678c5e 0x1b9c16a816704e6 0x21fc2c9834b0bca) (w 0x2d2c50285670caa 0x1a9434b857b1096 0x18bc42b818f130e 0x59e41f88530cb2)))) (q (q (q (w 0x59c33f85511115 0x215c1fa88450d4a 0x196452988550c5e 0x2124410827b10a6) (w 0xd644c2882082cf 0x214c0b381e70bf6 0x215442483f5108a 0x293c3ed416794a6)) (q (w 0x34ac21a831508f6 0x19fc2a88ddf13ca 0xabc42541e78d2e 0x59c30a882103ce) (w 0x91c42483f5108a 0x2104427862f10ae 0x59e529885510b2 0x2f420f3c35d1309))) (q (q (w 0xb41ae88571012 0x63c0f385e501ee 0x59e42c8167108e 0x12043968a7d14c1) (w 0x59e0b3882083cf 0x59c12280ed1009 0x19ac40240ed831e 0x3cc0b3818f062a)) (q (w 0xf2405288448407 0xcfc03281fb07ee 0x35fc3118627065a 0x2fc01f83110206) (w 0x215c420884f01fe 0x2602052c13f005a 0xc4431182d50bca 0x226c2db80a501ca)))))))) (q (q (q (q (q (w 0x214c09f8ee11096 0x1f8410581dd03be 0x1cc03781ab1d86 0x3b410187db02da) (w 0x1a5c40081bd0392 0x20fc0168857031e 0x1be529885504f6 0x13bc052c465108d)) (q (w 0x3246eb834b06ba 0x3260b388010c0e 0x13bc236834b0149 0x3942ed8dd7130a) (w 0xbdc0c7870d1cb6 0x2960b3880100de 0x6ac3f08037013d 0x1884105821907d6))) (q (q (w 0x279442585b70c46 0x1e6a01bca53079a 0x15841f68215041e 0x16dc42486230c42) (w 0xd742a5884b03ce 0x214c01b8aa71ade 0xa2c05285e50bf2 0x210442780c9038e)) (q (w 0x9ec41f802d10ae 0x1c3472d80e50bb6 0x200403782f7031e 0x1cc00e800902ce) (w 0x211c4d08844806f 0x34ac6b789e50696 0x63c3868e5b01ca 0x59c400806f05ee)))) (q (q (q (w 0x59c2fc80a4813f 0x2dc2c588448193 0x27c1a587db1342 0x176c34b8d2b153e) (w 0x63c3868e5b01ca 0x59c400806f05ee 0x8644fd81aa813f 0xdc31181810416)) (q (w 0x27c425889b0b6e 0x215c0c780a50bca 0x215413d883f005a 0x324429806f14a6) (w 0xb7444d8036813f 0x211c07c80f11ade 0x396c0648853013e 0x200403782f70e1a))) (q (q (w 0x63c0b38a5310aa 0x1bfa01bc27b107e 0x27c44e6406f99ee 0xdc410409f838e) (w 0x145440b82f8806f 0x28f40c340a58e1e 0x222466988568193 0x3b607a8a5310aa)) (q (w 0x222442b8971108d 0x2154064884501ea 0x368c791413f94a6 0x299416b82d9039e) (w 0xc0c420884f032e 0x38c425e84d10d4a 0xdc42682bb134a 0x3d44448857108e))))) (q (q (q (q (w 0x294c42a80c9108a 0x3dc2908b3481eb 0x248455941678d26 0xb442b81431082) (w 0x211c27884f50606 0x324422885902ce 0x212407a81ad1092 0x212401688571b8a)) (q (w 0xaec2b6853482db 0x210427a81818992 0xb442b814318a2 0x25d426e8600805b) (w 0x2c745a085c4830f 0x213c25882bb026a 0x5b4277818710ae 0x211407a88590d26))) (q (q (w 0x34420d6c8010192 0x179419684490ca6 0x214c2a682ef1622 0x312c494884b1c1a) (w 0x61c42b8487035a 0x2164349816d09de 0x2004064884501ea 0x294c42a8037109a)) (q (w 0x150451d844a835b 0x1534588896d065a 0x312c494884b10a6 0x77e2438a5310aa) (w 0x1be43ff870f10a5 0xc4c18782d503e6 0x4d40f3c6a31082 0x12c415d86c90d96)))) (q (q (w 0xaf4423845d03be 0x21340d6834b0796 0x13bc0c38857006e 0x3d442c869302da) (w 0x61e40080c9108a 0x5b406486b51089 0x17940c1806e835b 0x1be34985830b0e)) (q (w 0x15e470680a51041 0x39417f864900de 0x2134400846508be 0x2965298855006e) (w 0x21547068a2119f5 0xefc48714a6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,139102516093015),(5,41875732781496597018722297416554807464),(7,119860593524869),(8,12080816263),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,32987496529925),(16,2147663877),(19,247607957346947703477347958790),(22,6641264767931934842932),(25,1148557009375387855),(26,66800826099900788803485832),(27,15503622196),(29,15504023733),(32,77380661375799829842083990),(34,4464575992131244785671),(36,876630),(43,16979255381),(44,999908529421893767),(48,1148541614467727558),(55,631416522428970897253002395718),(64,15905980557),(66,864790092891242603),(67,77380661308242534546702369),(69,140204444491921),(70,16980418723),(72,1144052860663316666),(76,17614096554156082120646062487361650708),(77,3837377684773577949189),(79,631423173033954123608208277666),(82,631417430304062331432483733556),(83,1080933736537448515),(84,66527433515093),(89,4990076945549871644891738849583251),(92,8523368657784918950023),(98,314473344153957999514575323181),(99,50583239565331),(100,98961751285812),(106,1099005318040723589),(112,14228553877),(113,1148557009912176828),(118,7859123693156546625588),(122,98964569858100),(125,139649050722388),(134,54981420392501),(136,382843355815747604),(139,1099004218328096973),(142,9445872500154973249752),(143,1040450275608494216),(144,5192888661883874720889247201091775),(145,8486529200182671515712),(146,99517145047104),(147,68723839205393),(149,77078171666480789949259896),(150,76473007681313984837451938),(151,8449568166842706763911),(157,1108007568621101266),(159,810717758425145396),(163,3911029531088892821543),(168,32040223829836485148057604),(169,6678514081137148731528),(170,80273342496881),(171,218259904036963),(175,1013431426489106595),(179,17114521813),(180,1315106069726666756),(181,2787925302296982284059550938786404027631575174),(182,123157382438964),(183,9372026984762030350542),(184,9076811514592278274198),(189,810742502202318980),(190,1148554809681043669),(191,1026919682362613892),(192,37782510936674313209126944),(194,68725651243061),(195,945854884170178612),(196,123156644495412),(197,9039904516195934159002),(200,75263823593770421912248452),(203,864790092890751028),(205,1035923583082487942),(207,72846082639509208333557920),(208,38387379737914290452594750),(209,414377898989232148),(214,118209580113972),(216,4685981958661636407358),(217,18611342099260499994968268333807779889),(218,9372031483412244439205),(219,4649056922773817245740),(225,8389402718),(226,1139534415213011140),(227,102266259734690),(229,4686017992406457950253),(233,1148557009375518882),(237,9445818447611515347106),(239,69521536622049931205353524),(240,2576175538829649021644577033429024),(241,73753182891143742128193677),(243,23295425642911704482388535292886239762400737132576),(244,1966243),(245,8855464081656862548032),(252,59927746158624),(254,77078282337941328869294242),(255,609133602681357525392963731559),(259,1040457419950776470),(260,633902378211994207992644591822),(262,626472924587502962603959156904),(267,77078356133924276428005582),(271,127008962560166),(273,6509740052),(274,1148557009375371469),(275,2150185501824502583400235148558340),(277,633902378470275654318923940002),(281,9187478468785342161058),(282,9335137974922719281297),(286,1459221259950268420),(294,77078245457959033133957282),(295,8389361717),(300,123314603042287727302688800),(301,76473634987712128990503090),(302,572019281995980887),(304,9335137998563561709737),(309,1085494519159070935),(311,1134999473262264405),(312,1040449725718372514),(321,1139543211977121997),(322,1121523316177797284),(327,3557064723),(328,56631157776391),(329,8449491560009778503700),(330,122060287959238),(331,131951194325124),(332,572024229798092847),(333,6308945939),(334,127008761372807),(335,563017031214342189),(339,122106193763037305243082784),(343,38388007003780588117991490),(344,563017030140862524),(347,65894242622850079749456006),(353,121510062096436),(354,15369674915),(355,76776087835077566113726638),(358,135251070820405),(360,138551351550132),(361,136903761657952),(365,123706333732928),(366,7932757550916841644097),(367,1842008535035191302),(368,121504424362037),(370,106115691282594),(371,1148524020670759074),(374,1153061709118423233),(375,495453140528439366),(376,1099004218327990381),(378,12819202210),(379,140200551743650),(380,9445881516150320627874),(381,1040424431178752087),(382,1103503968993730758),(384,8302021240249244057760),(387,32989308690452),(388,382843355278901268),(389,558512880086581315),(390,572024227247915055),(394,15503999111),(396,136352328122421),(397,80273342496835),(398,47830903455763),(400,1139528367764471929),(401,972891881876037797),(402,887298196832829572),(403,896305396087570564),(404,950348591616016516),(405,124804368744580),(407,4169459613796068098093),(409,1459212463857246212),(410,1468220762757849094),(417,8707894651365021622478),(420,1026937276964839556),(425,1035953269560516713),(426,7423673912400549873440004898406470),(434,1837514832556367876),(435,1135012663509098549),(436,1035945575865442438),(441,5192913425520880274340168823373992),(442,1108018014988288207),(453,8302025743848468381841),(455,15053020595190753755202),(457,923326993851793540),(459,932334193106534532),(461,9408974517204422500559),(462,986377388634980484),(463,119860593524899),(466,4612235519711716900941),(472,5111771407403391016009593230368964),(474,74357940935341589365407891),(478,1035950524204638342),(479,12953387060),(480,963886879765110888),(482,626468994877572400713564594212),(487,38387453479846891496267846),(489,1013428676568686728),(490,1008927827197329615),(491,9445881502405955821775),(492,1139547059529613432),(494,123709689569413),(503,1022421580360491158),(506,8120885333),(510,277330608654923736974124138512),(514,8892344073304956895284),(520,1108016365720846487),(525,563012080190791697),(531,103908211294240),(538,125909182669013),(540,88255274419400942658158596),(549,990910679573102740),(552,468430990323638319),(553,9445872508401511735444),(555,9335016377178527531072),(556,1148555359034204353),(557,1148523470914871417),(564,73752555643291295095881863),(568,999917878962077846),(571,123709488226454),(573,76776087835077566113988807),(583,9445746394417134698689),(586,292763115857379348),(587,15503483006),(596,1040422781911310423),(597,74962477478986867266601110),(610,1010196855158174857030407831584),(624,8389042212),(625,1135030266232471759),(626,1013431426489106600),(627,42706500281338653943811197903196700769),(630,53332622876737),(640,270245116848013317),(641,1085494519158972589),(644,9445746396066469290144),(653,1153061708849963198),(654,118210252128422),(660,1148557008301678808),(662,623995533130296754883379380420),(663,1085486271747956872),(667,140754200355029),(670,1031448024491663508),(674,9076694405056497369223),(679,92368775725188),(681,15436906723),(683,1144006672718200892),(684,4501496501875354517541),(685,3726688205987186515988),(686,118761216049287),(692,8892344074404938391697),(697,129757741613220),(699,616566683636723464728281989286),(703,756672915240050772),(704,139103322169537),(708,468430990793498671),(709,75566940564456010818404530),(710,1121523314164293729),(711,139102583545977),(715,130857387614374),(716,139102583586937),(721,14362878038),(723,33854018585804027250196524),(724,16980385985),(726,4685981960860726591535),(727,1108009217821393103),(728,623994323761534548371153911860),(729,554003234286264358),(739,13429734148748914294828),(740,13429788193594314162220),(741,37480722248663321169739820),(746,3556909064),(751,131948576833616),(752,1135039063399170220),(753,1135037413527748780),(757,279808000370424893023302664236),(762,76473745654668521815572648),(763,1148541614467235975),(769,1153045214430683343),(772,139102583947432),(773,123709488226466),(774,68725986828350),(775,1080995317645164718),(776,1144046262788145326),(777,1144045712428351662),(780,62128917159968),(782,1139537160501665897),(783,54168272163194087940543309825207550029),(791,139103724535895),(796,124809201172684),(808,69827377741871),(816,11073986613),(830,7969723103255637049476),(832,9150598491986426708088),(833,972894630655205523),(848,9335174032860554993880),(854,1139532216055480416),(855,8302016736099391078512),(858,15101255893),(860,139103590695117),(861,1153045214564884685),(862,1103494072113733764),(864,633902377437149884406499500192),(870,2150185501824687082370019671310342),(871,123709823836305),(872,1139547610023633044),(873,1085494518890553540),(874,1139547611433148629),(875,1153060608667254972),(877,46733271195701),(879,1153045214095073440),(880,9335034403677772824780),(887,77682892848727232232439986),(889,9335137994714264338594),(893,1153061708313116862),(894,1144045712428294318),(899,77380587629366377950445736),(908,626466879072902621076550877348),(920,1751936540138848260),(921,53332153114677),(922,123154966773793),(923,1787965337157812228),(924,1121526064957112516),(925,1751958533056086060),(926,1823994134176776196),(927,3318039),(928,1842008532686258180),(929,5152348606011161006644280237392070),(931,1085491220020109505),(932,3350793),(933,1031441426616467592),(934,38387859393796452441923629),(935,3318029),(936,572010484829118496),(937,3186967),(938,3173137230899041058820),(939,139104663568468),(940,3350807),(941,1148557009174143191),(942,3318043),(944,3219749),(945,3252517),(946,1319609671501783044),(947,3350821),(949,9445872500154771898583),(950,1085497266528452719),(951,68725852823612),(952,572019281593229374),(953,1769972931565568044),(954,9003074083390563582116),(955,1783483730447679532),(956,1130522268155822230),(957,1819512527466643500),(958,1842030525603495980),(959,1076479072627450006),(961,5172640920948294292569191284785314),(962,35735470219272),(963,14499618272979467206722),(964,12952723541),(966,968382232652865668),(967,311995045965322454789477769260),(968,1148557008301646014),(969,32040260876468462656159764),(970,4685981958661636603942),(971,563003284902903825),(972,3252549),(975,3187015),(977,6632662411320140293001569326694466),(978,132505782591621),(980,14942340130748496445506),(981,14563614787),(982,14610298737421724516418),(983,80273342496875),(984,1026900988382969956),(985,954843394345042004),(986,127008492937429),(987,5132063721736688662495436910100668),(989,12876304794493026664514),(992,864771401797632064),(994,1134987379439861884),(996,33853944789819434383802372),(998,309515236361441714717917298764),(999,1143994578694602878),(1000,13540410107939457957927),(1001,1099010815733571789),(1002,963850593599782998),(1003,1035908187637710950),(1004,1008886589873487968),(1005,810728206269186100),(1006,32039928803546090067722260),(1010,891792999561855078),(1011,7896071221203576725568),(1016,4169459613798752854093),(1017,468430992672546863),(1021,16711843924),(1026,140199679279254),(1027,140202162405542),(1030,77380550699847784177729733),(1032,68723839180817),(1033,1080990369707925609),(1034,62126769537041),(1036,1117010369560707136),(1043,2150098844208105591415719610859524),(1050,1099004218327728261),(1057,1085493419378909320),(1064,53332018733109),(1070,1117012568181407864),(1077,508963938873499696),(1078,1139533859148005463),(1083,1139537157682937943),(1085,2150173131189781296628164591108116),(1088,69827377619015),(1089,15503482966),(1091,69827377635407),(1092,1139528365549494324),(1094,9187577559523090243800),(1095,16913473660),(1096,77078356174462170967818414),(1097,8412710711890688999622),(1099,1116972980930379896),(1102,139104932995287),(1103,9372026978707803414633),(1107,76775866424604137023455430),(1116,17114833121),(1124,14905541226988472623148),(1129,1148557007630540963),(1131,1153054011597119655),(1132,2576128493479902852709810834669574),(1134,1134986279256858657),(1137,262472306053458114634320543810),(1138,534854477731978009061391564837),(1142,1121514519010779269),(1143,138546787311701),(1145,14698602694),(1147,1148540514956050595),(1149,88515048603696),(1151,1157494381789184064),(1152,2211045118801780238390740591689772),(1156,463924093772251215),(1157,69827377741886),(1158,2150170653798176453410861072367660),(1159,1139537711398051893),(1160,140754200223957),(1161,172881721430971722681350956225606350913580),(1162,46732801212438),(1164,9445746394417000456352),(1165,544994935452770372),(1166,68725651447868),(1167,51682885394454),(1169,136898996650116),(1170,9408839395470833500310),(1171,972894631594729605),(1172,9408924968812025708757),(1173,32038895664264827462058000),(1174,3837386693622905561120),(1175,68727060570129),(1176,977386680309416000),(1177,1013431976714764433),(1178,9335169511110663209024),(1179,544751650374046837663964233792),(1180,98531513050719486512644174),(1181,4564091872697847756726851615596596),(1182,8855419053362740609158),(1183,1139547611097399511),(1184,1153058410315129045),(1185,1148541614803321025),(1186,140204713124056),(1187,4464621033075656753200),(1188,563003285440168001),(1189,9335151512112632447172),(1190,1017919075747807296),(1191,1121528813736173783),(1192,1040450275608510614),(1193,69827377872990),(1194,972891882480017541),(1195,572017632124526614),(1196,9335169515514951745656),(1197,69218862436280206116585609),(1198,122106193731489567527501856),(1199,69827377872958),(1200,8117540287063797563573),(1201,122060287959175),(1202,125909249728676),(1203,1080987620258488526),(1204,8486529217774857560160),(1205,990910679573176468),(1206,306289525184055920611699402209826439700532),(1207,15503909077),(1209,1062976521022120100),(1211,262470492037476332793191841836),(1212,9408979020804116955332),(1213,4686035980413802225696),(1214,152464114416257645017047235912217445679108),(1215,572019281996005438),(1217,130857387475110),(1221,77380587521269540660576461),(1222,46733808001044),(1224,572025879736934462),(1225,1144046262788087982),(1227,1153045214162182337),(1228,1031448573777354885),(1229,29140346839060),(1230,69827377766453),(1231,563012082607030332),(1233,7969876198701979140116),(1234,69827377725500),(1236,136350784225344),(1238,69218973125743050730143876),(1239,999890936833163406),(1242,140204511576175),(1244,76171329727819428086251716),(1245,1144032512986611838),(1247,76171182104325592368906373),(1248,9408924972110761820336),(1249,37783101313563761207377956),(1250,572010484829143110),(1252,122060220809414),(1255,572025877991931983),(1257,69827377856604),(1259,50583239802933),(1260,53332018872373),(1261,53332622934081),(1262,127006479278144),(1263,563000536660975669),(1264,68725986828341),(1265,1153054011731607725),(1268,1153054009516753069),(1270,140754200477909),(1272,1148555905367113890),(1273,562985691106377760),(1275,563017031214440493),(1276,572010485164728352),(1278,114905475416096),(1279,414377898519330836),(1280,127006949048406),(1283,10133700628),(1284,563017029805252677),(1285,16912310364),(1286,51683154124822),(1287,8389304380),(1289,7084360464604760604757),(1290,563009333223923732),(1291,1148554809681158351),(1293,981902929958592674),(1294,46732801359908),(1295,314470321470415540720478142508),(1298,53332622876704),(1300,6510329941),(1301,8449491581454282342460),(1302,50583374045237),(1303,1126004373065261210),(1304,3910998008641085620268),(1305,756683909819277361),(1306,572025879736918108),(1307,2039860),(1308,122602056810528),(1312,6198754595839811264529),(1313,68725651243059),(1314,563000534983155732),(1315,999887088206897294),(1317,9194446868),(1318,1144031964371361887),(1319,9224480056518695886995),(1320,1148553160883421371),(1321,16711581748),(1322,132506654990502),(1323,69827377668156),(1324,563017030878896181),(1325,1013430876867526816),(1326,9335160505567052210338),(1329,9002984003701568995476),(1330,8389140528),(1331,68727664713781),(1332,495453140528291910),(1333,633902075796053849198806286529),(1334,1076480171736342663),(1335,8389320789),(1336,572024230469492830),(1338,1121523316177813670),(1340,127008694296791),(1341,1040450275608535175),(1342,118761685827731),(1344,495453140528439334),(1345,5192920848324896149784143857320140),(1346,77380144799411771899838671),(1347,9408924968811891458255),(1349,4686026999605779816518),(1350,1416251146015577968656245512340924377781076034),(1351,9445872500154570481824),(1353,131400163369054),(1354,563017031214735420),(1355,1153054011127603376),(1356,65289668996529733468471428),(1357,9445872513900143747260),(1358,1108012517093875847),(1362,9408852906269715513494),(1364,1153054011597529264),(1365,53327656263688),(1366,1040450275138142343),(1367,9408852906269715611798),(1368,4686017992406793510960),(1370,544992186539229222),(1372,1107989973079081107),(1374,1139534415213011092),(1375,1099010815599329485),(1376,1139516821281816738),(1377,68725181661237),(1379,1157564208629153856),(1380,32040223973969267557703684),(1381,1139532216055480488),(1383,9408924967160811716770),(1384,1098996520874180756),(1387,6510256196),(1388,13221240917),(1389,382843355748802580),(1391,123314603042287727034376258),(1394,307042076661112988414421516332),(1395,69825498669088),(1396,572010485097603104),(1397,1153061709319692478),(1399,140204712845505),(1400,1139531666433941652),(1401,136348636741648),(1404,1117015317564457080),(1405,1139547059596730488),(1406,572019282063188035),(1407,572019281996062790),(1408,981897982156210240),(1410,140204712902849),(1413,9335137994715808047252),(1414,508960089911697440),(1418,572025879736918076),(1420,8389484636),(1421,972895730905170070),(1422,68725651284027),(1424,1117010915222388856),(1425,69827176046639),(1428,9999482888),(1429,1098981675319459988),(1430,1148557009375445207),(1431,307042983687519092713074475052),(1434,1108007568553975958),(1439,1139542110049312935),(1440,563000535318634528),(1441,1004420927289540672),(1442,9445701345220748083264),(1445,563017030409134125),(1446,3837386691975785865248),(1449,486445941273698372),(1451,96114288681857373589422126),(1452,9261387048311526793310),(1454,8523702366),(1455,69825297129531),(1457,1157557610486235262),(1459,130857387729111),(1460,1148550411634622679),(1463,572024229395554336),(1465,572025876515348512),(1466,4612172464368527114300),(1467,108312969494662),(1469,127008023158934),(1475,69826370846779),(1476,623995532539951399431013286036),(1480,2271899778577775274351287710793772),(1482,571992890025566240),(1483,132506655146159),(1484,1013430876934627488),(1487,9408947493957323702462),(1488,74961592143371466978656376),(1489,118761685926023),(1490,21103644601263457654040081686669410348),(1491,68725584339012),(1492,74961370777932934717407352),(1493,77078097884006443927306402),(1495,9445818439365111021713),(1496,1117025213370474616),(1497,138553499295951),(1498,1031443075212312709),(1499,53332488609824),(1501,454892702778163205),(1502,132506520756388),(1503,122408425186410819356295234),(1504,119688342092277903713206338),(1506,1121517267924459668),(1510,68725987065888),(1511,1085473625552068770),(1517,118761216065669),(1518,8412688191693260423366),(1520,103912238317660),(1522,633902378470248625024578281678),(1527,1148554810553671896),(1528,1144046262788169902),(1531,1139531116745236676),(1532,1468220762757849127),(1533,792726454291169289),(1534,468430992672694351),(1536,7674638256168252850309),(1540,1153045214162182304),(1541,9187451443338951557268),(1542,127008090284179),(1544,98966181159044),(1546,9445872513900143747292),(1547,572024230469156911),(1549,138549740183645),(1550,1080989266169765993),(1551,131404995559591),(1552,16107044928),(1555,118761685311583),(1559,1080990365681393769),(1560,1121527164602957921),(1563,1121526065091354820),(1566,454896551270187013),(1568,1121523316177813639),(1570,1121523315238371524),(1571,125908847091925),(1572,1148557009912316094),(1573,1031448024491663570),(1574,1035925232349929606),(1575,508966138433806372),(1577,9445818456959444770976),(1578,52232909922324),(1579,5704802357),(1580,9445881522749135487096),(1583,9224493560170953719986),(1584,4362256404),(1585,4362510358),(1586,9003002018649834406021),(1587,9187469459386929922181),(1589,3557031958),(1590,6509994006),(1591,53330676203540),(1593,9445881516150320775343),(1594,9445818456959444811991),(1595,8302034753247350751377),(1597,73753182891143742128267432),(1602,9445881516150522241214),(1603,9335169517714511872120),(1604,1031443076219551892),(1606,8449559153044570308740),(1608,1040450275608395912),(1610,1153061708514320574),(1613,2150158270771006118243477641109550),(1614,8389042226),(1615,127008962683044),(1616,129757741752484),(1619,7969952820925654245509),(1620,9076770979996205965462),(1622,14227628085),(1623,1153058410180960472),(1627,9076798002144061571207),(1629,1121530463808921815),(1631,5192925804921273132636621099106478),(1635,633902378359595187678180262094),(1636,1099008066820260053),(1637,139102651064525),(1638,9002997515050206584980),(1639,118761685901447),(1641,8389140542),(1642,15101255815),(1645,77380661308244735987212496),(1647,138554573168781),(1648,1031443076219043987),(1649,1099005318040944804),(1650,3689713644246086500356),(1652,1153061706366836926),(1653,65894242622850078675615876),(1656,563003285440045109),(1657,1153061708514320560),(1662,1085493418707820751),(1663,129757741613093),(1665,1108005919353659542),(1666,9076798003793396162710),(1668,1085491219751534728),(1670,968378385436033174),(1671,1148557009375502556),(1672,140204511707358),(1675,1085491219751551172),(1676,98967322140813),(1677,981901280825409620),(1679,42540184495352216104079571086353113257),(1681,15053034108739421585474),(1682,73753182891143742128226472),(1683,1116972981131706488),(1684,10847153946333888954374),(1688,123709689569415),(1691,5172633493308612027649046307143830),(1692,8449626720235536687237),(1693,121504558719036),(1698,125908511531156),(1700,9445818456959042052256),(1702,572010484829044787),(1703,572025879535558743),(1704,563003285574426644),(1706,1031445275242807444),(1708,1067471872701530248),(1710,1148554810352263394),(1711,1153058410315161825),(1714,572010485164728385),(1717,77380624486822979638263982),(1721,3557031944),(1726,136351522816065),(1728,53330676457494),(1731,9445818456959444811989),(1737,563012082741321764),(1739,508963937866604583),(1742,563017029805154349),(1745,2576128491667288936085707345477676),(1748,1022438075987951764),(1749,53332622811168),(1755,1085498366040055973),(1757,3910970977696532979718),(1759,1008926177124515936),(1761,262474421489161483201370275844),(1762,68725987065921),(1763,122060287959187),(1765,4686022496006420889679),(1770,8389304373),(1771,9408965508355497230498),(1773,8117526774614708363397),(1775,130857387729065),(1777,436899746557763616),(1778,46733808074805),(1779,1117016417612955768),(1782,53332018855968),(1786,309519165997544756919495245870),(1787,1581219),(1788,4612176961917619044372),(1790,1148554259388268664),(1798,8486529193585601749044),(1800,69826370871355),(1801,454899300049461268),(1802,2150175607069896720337864199553028),(1804,572025879736934494),(1805,53330676514864),(1807,562985691710398512),(1812,53330676531248),(1815,508966138500735047),(1816,69827377856572),(1817,116004651442196),(1819,279807395833728110513388732462),(1824,140202699489448),(1825,55528894382085),(1826,572024229798355023),(1827,277331515939669825596911108140),(1828,46733271146532),(1831,68726725271643),(1832,1035953269896061033),(1834,1842020080779714564),(1837,1148522370530853014),(1838,4169459613797343174701),(1841,119688268305299409180672066),(1843,1139543212245418148),(1844,140204713058526),(1845,11274813492),(1846,103914922221588),(1850,119860593524904),(1853,18611342099260499994968268330653261830),(1854,1112523264218669252),(1856,1099008066954502340),(1857,981897982156111924),(1858,1135026966690889852),(1859,121504558489687),(1862,1085493417432424617),(1863,66800826311576018872311944),(1865,563009333223759925),(1867,77078171670992086292332664),(1869,14905446628856040955950),(1870,1008905279020638229),(1871,563000534983155748),(1872,3689691126249694732292),(1873,468430992873914404),(1876,1148554810553540824),(1879,140754200461528),(1884,1148557009844371552),(1886,9408956494009484279928),(1891,17046683712),(1894,1153061709319602272),(1895,123156644495424),(1896,15033172032),(1897,74958714018894319236644896),(1899,563009331411722260),(1901,563009332753997877),(1902,4685981960860726730799),(1903,8486475169086804394118),(1905,76171329727819427079618756),(1906,3136216737647807332357),(1908,135805055565988),(1909,2535563671855448907461402672087084),(1919,15089828501748025819153),(1926,139104932913377),(1927,495453140528324615),(1931,20605326116852563957543899932555493420),(1933,125909249466501),(1935,3874271165776117669908),(1936,16711680064),(1937,2576168108166656024956687278940204),(1939,105014165512252),(1941,16644579448),(1943,136352394838068),(1944,2576128490155799620174094575067180),(1945,16107708528),(1946,12953485364),(1958,140203236565167),(1960,1153058409308528856),(1961,68725181481011),(1963,9187577550725990121598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2510434 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb0c1bc80bf1495 0x121c625833d1912 0x2d040db819683f7 0x2fc22584b1163a) (w 0x18c09a8105125a 0x121c181884f06f2 0xd2c0fd884b03be 0x21640c38847014a)) (q (w 0x6b4444885701ea 0x294c42a8037109a 0x65e064884502da 0x12c415d81e70d91) (w 0x246c3878929010e 0x294c42a88570b62 0x21e425854d090e 0x65c209896d10a5))) (q (q (w 0xd340fd8087065a 0x32442280a50696 0x5b407a88590d26 0x222442b8847030e) (w 0x215401b884d035a 0x3d442c851514a6 0x10141bf408782da 0x24ea052c4870856)) (q (w 0x1f6c19f83790586 0x10b4052885301e6 0xd2c243846109de 0x222442b80e508c6) (w 0x21c20e8429108e 0x3244228a5310aa 0x18c09a8102814b 0xa22052c0e5014a)))) (q (q (q (w 0x1b414440f580e6 0xc0c52980f50fb6 0x3244228087085a 0x5b65298d7c81eb) (w 0xb5407682ff10b1 0x1f6c0b6818d04e6 0x21c216866d0cbe 0x2960648845014a)) (q (w 0x294004833f1dbd 0x10a401b848701ea 0x2960648845010e 0x1cbc1bd840b1d05) (w 0xbfc68886f70a46 0x10ac332865f0606 0x294c42a84291112 0x6343ed8073067e))) (q (q (w 0x3244228087085a 0x294424813f10b2 0x2ad4540834b0bca 0x1f6c4cc884b1c1a) (w 0xdc4268183031a 0x2114043842d0cd2 0xde52988550192 0x1074072802d08c1)) (q (w 0x21140438429108e 0xb605288490192 0xb409f880510b1 0x29442480870cda) (w 0x20fa016c821006e 0x8f2016c02d1e6a 0x4f40c040298052 0x21e35b8458806f))))) (q (q (q (q (w 0x24aa052c3990411 0x3263108625039e 0x347a076c2810059 0xb2401640f58826) (w 0x5b61d48a08827f 0x262a0c3c4c31159 0x305c5c8418d8e36 0x242c37383d112ee)) (q (w 0x25dc1078b90832f 0x77e3d58894835b 0x29c20f3c27106f9 0x23bc45641fb9516) (w 0x145c0524203917e 0x8f630482028413 0x25aa123c3ab0f91 0xd6c1bb428189b6))) (q (q (w 0xa2e1e385348513 0x290a15ecbb70f25 0xb0e64e82c10992 0x2972164cc2f0151) (w 0x9d4016431188fa 0x17c029837886b7 0x3e407882968793 0xfb628682f8879b)) (q (w 0x12042098725091d 0x10161608e3087ef 0x27a222cc0cb0059 0xfd4414422d845a) (w 0x118e13d882b08c3 0x136c3a3446587ee 0x3422232c46508db 0x3c26a844b005e)))) (q (q (q (w 0x121c4cb833f090e 0x34c4ff454b8e4a 0x11942a584628acf 0x33fa232cf3307ee) (w 0x345a2a5c5b5065a 0x5400c8325064e 0x30222b6c487073e 0x15b40a584870e4a)) (q (w 0x307c54c456d88c6 0x13543a345798332 0x119479984630ada 0x1e3419383768adb) (w 0xdda2c3c0f901e2 0x286c00a8019064a 0x1204305858702e2 0x9ec3fe85878d32))) (q (q (w 0x5c41cf45b18826 0x29f40b88a1a8b8b 0x176e34c848101e2 0x15b22c3c4130b0d) (w 0x15b62328f330b62 0x2e8c2b480771a11 0x120421484db066e 0x152418b863c8ad3)) (q (w 0xf2430983b70772 0x104c3928d0d0326 0x19b407c85f70722 0x32fa0c9c4811746) (w 0xb941748bcf0bae 0x17dc0c982e385c6 0xe44209872501f2 0xb8e1c882e28327)))))) (q (q (q (q (q (w 0x154c33785690d09 0x31340e08a970122 0x34341ca85a90336 0x120455782e304ea) (w 0x3c439284130862 0x15ec0c98393048a 0x64e13d86991bee 0x29ac171c5b50809)) (q (w 0x104c2d488e911d6 0x8b41f6802d0722 0xba66fb82750e4a 0x19b419280531a19) (w 0x2544369811f14fa 0x8b417282e906ba 0x37dc24084130e4a 0x3e40788392845b))) (q (q (w 0x3c66fb8193045a 0x118a07cc4870501 0x11942b680f108da 0x95a078cf3304fa) (w 0xafc718819383aa 0xa062588d54845b 0x22d2172ca1b08f1 0x21b445842e990ee)) (q (w 0xf260758100862f 0xaf2188c6990621 0x1f7c0a083ed8986 0x12441480d3105e) (w 0x166422a882d0622 0x9ec1ad80f1175e 0x3ccc379871d05d6 0x11404d822688c7)))) (q (q (q (w 0x20c42a681370196 0x20bc4168833104a 0x2b040f782a31ca2 0x18bc5008982808b) (w 0x92402285fd032a 0x3ccc23180f11582 0x14742cc404586b6 0x173469288d70cd6)) (q (w 0xd6c12480450cf2 0x2b0416582eb0e3a 0x37dc13d8f3308c6 0x26e3528a58808b) (w 0xdca113c4851819 0xb2e2a8803b04fe 0xc921dac3b50031 0x173c0e383b50682))) (q (q (w 0x19cc34482cb0ba2 0x154461885fb172e 0xb2e34f8551062a 0xa142da809b01f5) (w 0x15446ae82cb186e 0x26e01d802d19e2 0x90c0e385d106e5 0x9fc5cb869f0136)) (q (w 0x202a04dc03b0aa2 0xb4678809b058a 0x3a7a04dc88f0076 0x129c0484243856a) (w 0x9142188c5f08e6 0x20ac14e878d16ee 0x6f467880fb1a9e 0x15c46928159007a))))) (q (q (q (q (w 0x9fc7a886290e72 0x1a246ae888f0136 0x179401d802d0ce6 0x30da04dc5511862) (w 0x34e44df83470776 0x9fc41482cb8aa2 0xec0168cf10136 0xdce6788828868f)) (q (w 0xeee01d83b5805a 0x9e12980c3004d 0xeec5278315052d 0x9fc3398689068e) (w 0x1cac2a88c310dda 0xc0c292809b1ea2 0x293c1658296868f 0xb2e2a886730d12))) (q (q (w 0xd1e13f83471075 0xeee35b843318bd 0xa142ee827f02f5 0xeec00c8339186e) (w 0xeee122803b142e 0x26ba231c5e11a49 0x18442ca83e507ce 0x2ec005820706da)) (q (w 0x15446188689016e 0x9fc1a3848b048a 0x118a005c03b0136 0x11ec0de88a70722) (w 0x1a24005866f0122 0x9142a88c310076 0x2e339809b04fe 0xe54453836d1371)))) (q (q (q (w 0xa5c1dd800b0732 0x15443398689062a 0xd1c24283470136 0x119c34f86f88017) (w 0x3d3404f89f105ee 0x2462a886730d12 0x35424283b50405 0x19cc1a3800b0916)) (q (w 0x1214648400b8076 0xd0441a80310c12 0x26e2a8800b0ce6 0x26c14b82270c11) (w 0x9fc2a883150016 0x27e136877e8137 0x1a2404d827f0419 0x26e00585510076))) (q (q (w 0x2c04d827f0be9 0x10c462f400b8076 0x154414e8b77048a 0x9f40058f208137) (w 0x2de241882c8017 0x208c41482b51c91 0x584016827d111e 0x30dc0f2817b11da)) (q (w 0x1daa05dc2850076 0x20b406ac7170906 0x7940bd85d9001e 0xd8c142803b186e) (w 0x9b423840bb8176 0x16540488f510de2 0x2462a886890b22 0x24445380b7013d))))))) (q (q (q (q (q (q (w 0x79405d85950b22 0x15443448c37050a 0x6e4231409183d2 0x3c377825b1326) (w 0x9b453a836308d6 0x19cc3448f5104ce 0x10441e6803b0aa2 0x1a241e68345016e)) (q (w 0x264a04fc0910aa2 0x26c0dc87790dda 0x154433985711a4a 0x264a04dcf510076) (w 0x3aa423188a70372 0x26c1dc882d0e2e 0x2d9c05b8f510efe 0x19cc3448091013e))) (q (q (w 0x246005803b0aa2 0x10740168ac31051 0x310413282cb0cde 0x6f44c98577058e) (w 0x1c5c44784630372 0xec2a886730d12 0x18bc395409b9ea2 0xee404d409f9162)) (q (w 0x4c422c81048137 0xdfc2bc80630142 0x15dc3088bf107ce 0x78c01e81b91326) (w 0x26c63d85711a4a 0x3d442a88673013e 0x20b201ec03b04fa 0xf67a8803d0e16)))) (q (q (q (w 0x15443398d591371 0x30dc0f2817b0062 0x22c204dc2850076 0x2f204fc62f0e2e) (w 0x10cc62f84ad01c2 0xd041ac83270032 0x9940f4833d0672 0x164c2c8819904da)) (q (w 0x3d4404f809b007a 0xb4c01d85510d12 0x20b201ec00b0122 0x19cc01e82d3111a) (w 0x1df2005c27f0016 0x2c5441e403d8572 0x19d441782c11d52 0xb413f800b0912))) (q (q (w 0x3754414409184f2 0x9fc13c802d0122 0x244786888e8123 0x20da048c27f106e) (w 0x1e3c4f9409b84fe 0x94c7098239061e 0x1cac36e80cb056a 0x20ec67888290a6e)) (q (w 0x208c4158143121e 0x9fc0058833105e 0xb413e809b0122 0x1d04262409b84f2) (w 0x12141ae8742813f 0x121407b89508143 0x1c042428cae816f 0x28205dc6710136))))) (q (q (q (q (w 0x2c05d80b70cd2 0x2ae42a740a18136 0x2b2c1878c6705aa 0x11d465480b90b1a) (w 0x9fc34482b301ee 0x10a423f8279005a 0x208c04d80a1026e 0x20a2050c27d04fe)) (q (w 0x208c41d8cf102fa 0x26c13c802d04fe 0x20a204dc27d0142 0x20ec67880b78a6e) (w 0x28404d872b1046 0x9fc13c827d005a 0x16dc4e1409b8122 0x24404d882c8143))) (q (q (w 0x9fc416409184fe 0x94c7a988288137 0x208c01682b508b2 0x3c3444786891282) (w 0x26c13c80910e42 0x1e9204dc27f04fa 0x2e65ed8c650942 0x33c40698d5110c1)) (q (w 0x1fec26085568177 0xb413e8823056a 0x357433a827f04f2 0x20ec048809b0caa) (w 0x8f20bec27f0ce2 0x9fc34489ed090a 0x20aa0dec17d195e 0xdcc41141e384fe)))) (q (q (q (w 0x9fc04d81e308fe 0x6f40be827d195e 0x2ea0bec279005a 0x9fc05b40bb88aa) (w 0x9f40de817d0176 0x2de04d8279005a 0x311205dc27f1079 0x1c8c790417d8676)) (q (w 0x1fea0dec091016e 0x80c35282b50562 0x6f4678809a840f 0x24405b87151076) (w 0x83613c802d04fe 0x346c316817d0651 0x19a428f8c31053a 0x3dc4a88d0308e2))) (q (q (w 0xd744418a7d041a 0x1a241038455090a 0x24405b87150136 0x5f613c802d037a) (w 0x29ec441827109cd 0x2dc04d845506ba 0x78c048827f0916 0x66425441e382fa)) (q (w 0x78a0ccc09b03c6 0x71a103c09b0952 0xb4403f82a103da 0x333405e407f8162) (w 0x18d4318801900fe 0x1fe2168401082e 0x149405e8ccd1711 0x139c19f8325085a)))))) (q (q (q (q (q (w 0x9b4132819904fe 0x163405b871502b6 0x122c048809b040e 0xdfc0318b2902fa) (w 0x5fc1928b5900fe 0x994273833f066e 0x6542c6826904da 0x50c0cc820702b6)) (q (w 0x2dc39187150016 0x9fc2458279037a 0x26c27b809102fa 0x2ec05b869d03c6) (w 0x2e04880b70e12 0x98a03fc76f0301 0x2832048c24101b6 0x11fc224409b89e2))) (q (q (w 0x6b205bc6750852 0x1b2c58e85b70b7a 0x29b41bf40bb842a 0x1b8205ec37d1306) (w 0x3c00a801905ba 0x2820bec4df09ba 0x2862db8b7511ca 0x8aa0bfca9d1559)) (q (w 0x28a441441818e02 0xf745ed4195905a 0x10241ff8b008333 0xffc69882b6835b) (w 0x3c67541bd8812 0x7b615d883a83c7 0x16e028805b0179 0x20a05ec1ed1045)))) (q (q (q (w 0x20e051809d03ba 0x28e00c80151279 0x77642f805710c1 0x20aa103c01503c5) (w 0x17b46fa420d890a 0x8f609b83ec844f 0xc92120c5191b7d 0x112463284af0162)) (q (w 0x1d6c1eb8120848b 0x2a0a090c50d042e 0x331c37a839107b6 0x1c5c08e425b814a) (w 0x99e33886a0823b 0xe04136c42d0379 0x9c619e84351896 0x102c19c83231779))) (q (q (w 0x16ec0b18c4e84f3 0xa167ab882c82c7 0x104c3ef892f106d 0x141473a42a1882a) (w 0x12042a485430812 0x1a4405242b18dbe 0x19ec0b5844c856f 0x1f7a0b5c6b309b2)) (q (w 0x352473a42b98832 0xc0c16d8509033e 0x16602c8368833f 0x2c34385070149) (w 0x20e45778598814b 0xb0c1ad42c784fa 0x113a163c2c71076 0x20f2165c6530cca))))) (q (q (q (q (w 0x12042a342c7858e 0xb1c41687130a1a 0x145441e42d3907a 0x151a16ec2c7105a) (w 0x20f438982dd090e 0xb4c41583f51052 0x9f441c82c7105a 0xf5c0438e7485a7)) (q (w 0xb4c38985390766 0xb1c41683f51056 0xac441e827d1072 0x9f441c83f51056) (w 0x20f4163882d0e26 0xb1c243882c810f 0x250a158c0871052 0x1c4c1798ce909ca))) (q (q (w 0xac416982c7105a 0xb6c41e80871052 0x21e163882d0606 0x1e244148487033d) (w 0xac61fb87251056 0x2b5c2618de30fb9 0x20b2163c833019a 0x153a158c2b10586)) (q (w 0xefa169c47101de 0x11441d42b18562 0x185413e88390562 0x14644b182448563) (w 0x332c5788e750d66 0x19ec415842908fa 0x1ff441d857f1596 0xbac0ff42459052)))) (q (q (q (w 0x30bc53885e709de 0x20dc34c896f1062 0x9f441c80870562 0xbae52681c285bb) (w 0x21c35286dd05ba 0xb7423e82ea85bb 0x20ba16ec0870dba 0x13841578161193e)) (q (w 0x20cc4128275005a 0x20dc13e8839010e 0x9b42a042758562 0x9b621a84871896) (w 0x12c436482c106b5 0x13bc157882f04da 0xb6c13a883114e2 0xc0c3fe8833104a))) (q (q (w 0x9f441c82b1106e 0xb7441680870d4a 0x180c3b58e7484eb 0x332c23e84dd0e3e) (w 0x9f441c857f1056 0xb7613a883b086e 0x20e421b82750489 0x11f4667424584fa)) (q (w 0x20e413a857f1056 0x153a175c43704fa 0x9141ab82eb14fa 0x10a441d867b18ca) (w 0x9d42bf882b08fa 0x91621b827d1072 0x14c465384ef05a5 0x14d41f583f90fbe)))))))) (q (q (q (q (q (q (q (w 0x11f41588837026e 0xd5c25882dd105a 0x20e42bf882b1596 0x20ec122843704fa) (w 0x91456582eb04ea 0x153a122c2751076 0x1ff41e682e50862 0x1f7c0698aaa84eb)) (q (w 0x20b41bd806300e2 0xb413a860b0682 0xe441cc829d0076 0x15440b783e507b6) (w 0x30bc1ae869516ce 0xac436e87fd183a 0x20e41228829010e 0x33408242d384fa))) (q (q (w 0x18c03887df0282 0xdea16ec2451052 0x9d441682dd15b2 0xe6430583e507b6) (w 0x229c2c8829d0722 0x91441486dd0ffa 0xd7434c80870562 0x914066882884eb)) (q (w 0x20a4419829d847a 0x66216ec82f048a 0xb74416848114f2 0xb7613a855106ba) (w 0x11d4240829d1059 0xac441982dd079a 0x20bc12288290d32 0xd7413a86690aa2)))) (q (q (q (w 0x19242ad8a1c84eb 0x1f3214ec0d30c96 0x232216ec4c1074a 0x2c41c42e592f6) (w 0x118441c42eb9062 0x208a179c48d090e 0xbba18ac2450286 0xc8e1a5836b0eda)) (q (w 0x20bc33f85511991 0x295a19dc5b50b6e 0xd1e35f8345817a 0x6321b1c6bf0179) (w 0x13240c2436b881e 0x9f44f08822830b 0xdce2648a4486db 0xdb641d836d146d))) (q (q (w 0x2c6a1cac2b51489 0x1ff46818e751436 0x325428d8e74876b 0x7cc24a80988777) (w 0x14c204cc30f0626 0x1c244f643bf896a 0x1c844f643cd8d0e 0x2c8c31243d78d1a)) (q (w 0x2c5401343dd8bde 0x1a9414f82ad0472 0x23d400388a4804f 0xfb60ea8ab087cf) (w 0x102609a80cb0929 0x37a131c2630059 0x1af401640df8492 0x36e06d802c881f))))) (q (q (q (q (w 0xb206ec0dd0059 0x19dc016425f84be 0x9de13b802c8823 0xb3a11fc23f0059) (w 0x5cc01642cf8492 0x5de0bb802c82e7 0x5ea0bcc1790059 0x924168417b8492)) (q (w 0x10661248a1285a3 0xb2219cb2b0059 0x2cfc0164459924e 0x118e1248c8c88c3) (w 0xb2070c24901c1 0x92474e44659bb6 0x11ae78d802c88cf 0xb2236c249121d))) (q (q (w 0x9246084125824a 0x11e64b0802c88eb 0x346223dc6830059 0x92404244958492) (w 0x11a61248468810b 0xb2008c2490021 0x9244ad403b8076 0x246048802c894f)) (q (w 0xb2124c2491359 0x26345dd402d82a6 0x8c18441538662 0x2c4514331804a) (w 0xf4447144ad9156 0x12d635286e71216 0x139e06c8ee504ad 0x393c1468b231935)))) (q (q (q (w 0x257c7188dcb0c46 0x146635283a512a6 0x1354084818b0899 0x15c45a4109885a) (w 0x9fc304418b895a 0x1e42226c88f0da2 0x1234447844d0242 0x1e0a226c00b0e16)) (q (w 0x1204302835d190e 0x1204090875b0d22 0x1c140f483d90f22 0x1134481870508a6) (w 0x19fc7718c888243 0x121c09086bf067a 0xaec050444d81f2 0x42442e40a190de))) (q (q (w 0xcfc1ac83610cfa 0x166c1c0837f11ce 0x3e475e84870142 0x113446d88fd03d2) (w 0x24c57940a18242 0x42449787f48213 0x1054769410990de 0xaec09a81090142)) (q (w 0x4ac437812111fa 0x290416d40a1890e 0x151c13f88370fbe 0x28c288848707fe) (w 0x22c38580f9014a 0x2912045c1210142 0x259a050c6bf017a 0x18c07e410987fe)))))) (q (q (q (q (q (w 0x394079836906f2 0x183c102851d100a 0xe441db82ff0df6 0x14fc2a384eb0262) (w 0x2c35f825b0cce 0x32c05281090d0e 0x1454385848d146e 0x3ce1518262814b)) (q (w 0xada08fc481023d 0x151c629810914f2 0x337c3ba41218a1a 0x37401f844f0257) (w 0x5e623d889702f2 0x217201ec2a90079 0xc720f4c4a10766 0x3a407e40c18182))) (q (q (w 0x1e603c80950e6e 0x44c08d8499020d 0x1ddc11d875d00f2 0x299440882530ef6) (w 0x1e606581350576 0xddc008802f064d 0x9c429e842d037a 0x3f621a8c4b067a)) (q (w 0x28e35786150145 0x44e39282311551 0x6f626b84df1435 0x1bd2102c4111975) (w 0x96e34886b70a2e 0x115443685a908ad 0x233c35a88be84c7 0x1ad422b4271915a)))) (q (q (q (w 0x2282154c5a910be 0xaa440788b10622 0x9ec2bf827184e2 0x98e138826310e2) (w 0x23ba138c27b1075 0x9c443842a980ae 0x9ec2d4882c84e3 0x25540cd42b784e2)) (q (w 0x78c1ae866d1a1a 0x11c42398329035a 0x335423b8dc71a0a 0x143c34c80f70902) (w 0xadc40181dd10c6 0xb64131843704e2 0x2c020cdc2d503de 0x1b020d6c4db09aa))) (q (q (w 0xacc43041e38a1a 0xe40f2817a84c7 0x197c77487391816 0x238c79142b78cba) (w 0xd660b98572863b 0x21821b0c7a50701 0x13d403f43ff8b46 0x20ac41680bd0a62)) (q (w 0x104632386c680ff 0xdca226c3b309d1 0x4c402c43738582 0xd0a02cc82d0a6a) (w 0xd0e27486390b9a 0x1fda227c2c3117d 0x17543f544538baa 0x18c161845288e7))))) (q (q (q (q (w 0x10041a184d908e6 0x18c1d98413082e 0xece19e837d06ee 0xcf46658bf70685) (w 0x4dc4d1445399fa 0x11ce258833d0196 0x327a246c4dd062d 0x233c5d983690cc2)) (q (w 0x1236239848d0766 0x18fc256c53b0251 0x69c1ef83e307c2 0x11d40bd80b10032) (w 0x322401881e501be 0x197432f8ee90ade 0x10d4209833d0cfe 0x3d2275c84309b6))) (q (q (w 0xbc03b40f58e4a 0x151c253814d1912 0x104c19e83bd01ea 0xc9a03bc7251086) (w 0x327c1ba80310032 0x41207ac2c50aa2 0x12b42a3814d8262 0x2bc05f80630826)) (q (w 0xb141938ce10162 0x3d41b483e3077a 0x210c21a84db09d6 0x322207ac3b3091a) (w 0xcf4039802f094e 0x123442180f5094f 0x2344171856e81eb 0x19fc59a89250cba)))) (q (q (q (w 0xb8e35a8429067a 0x2ef2246c1a702f5 0x13ae25084e90cc2 0x3514253847505c6) (w 0x3d435a8453119e 0x2bc171451b88e6 0x101446840af9a8a 0x16d4315863104b6)) (q (w 0x2bc1ce80390ae6 0x146c1c0844d0942 0x351435a8453119e 0xcf4162847301ea) (w 0x240c2028904815f 0x18ac318891104b6 0xd841c085730b6a 0x351419e802f0072))) (q (q (w 0x23344ce8904805f 0x11d40c889251206 0x1ad46a282c5005e 0x114c275402f8852) (w 0x9e40bd40f58d6a 0x6465de8bef036a 0xc40c880f51205 0x13a42268bbd0702)) (q (w 0xd74229802f0942 0xecc19e867f0d6a 0x1f4c1b4402f815e 0x198448140f58722) (w 0x123431d4191815e 0xe41f08edf1b6e 0x17344ac846d1762 0xcf40c88bf71616))))))) (q (q (q (q (q (q (w 0xbc05788bd0766 0x18fc10589f28323 0x2c44378135095a 0x3224193807708ea) (w 0x129c1f18bb307c2 0xda4481866906de 0x399c4b28edf077a 0xcf41628191193e)) (q (w 0x1de01780af0766 0x9fc39082b713d9 0x1c5431b40af867a 0xf840578bb30b9a) (w 0x2c76f836906de 0xcf41d9802f00ee 0x2afc42184e8805f 0x2c2c124866900da))) (q (q (w 0x2400884691912 0x4619e867f005e 0x19a42168d3901bd 0x19fc00884490896) (w 0x10040974011867a 0x10b410384630652 0xa22017c33d058a 0xd0a03bc0150802)) (q (w 0xca41bb84790826 0xb141938393072e 0x2be19e801108f6 0x1de03b840b0ab9) (w 0x2c6235866908b1 0x2c419e8077015d 0xfac02c40778022 0x129425884350732)))) (q (q (q (w 0x197465b85510aba 0x11ec16280b1073a 0xcf400884790942 0xb202cc0770856) (w 0x17c02c83590c66 0x2c41ce855d00aa 0x10ac644847b058a 0x15619e801100ee)) (q (w 0x13c08281310251 0x1541be806300a2 0x12942508c89017e 0x1dc1ce842b08f2) (w 0x4423d82c50162 0x97c4b2404f867a 0x1dc2158c89009e 0xc5429a40118022))) (q (q (w 0x11f419083eb1836 0x18ac73e404f8022 0x15638886fb1756 0x16674f80bf0501) (w 0x1de027866102e5 0xdca02cc05904ad 0x9dc1708d55017e 0x13c03b85730b6a)) (q (w 0x13641a14077867a 0x1c0a087e8815f 0x5841e240b191ba 0x173473383590ade) (w 0xd62094c33d0cfe 0x71c0868c730c62 0x12bc02a810b10e2 0x13dc48386b705ee))))) (q (q (q (q (w 0x13bc09488bf1d0a 0x155429a85330962 0x102c1f5867f058a 0xcf40278e8d0802) (w 0x11f420b80770162 0x10ac103404f8022 0xa4c7674055885a 0xc5c467833d0196)) (q (w 0x102c2008055009e 0x624008848708fa 0x102c2008055009e 0x20b203bc011090e) (w 0x102c2008055009e 0x13e03b8011090e 0x138432381611455 0x233c19e82c1193a))) (q (q (w 0x44243847d062e 0xb41058a6480ef 0xdec076805f10c6 0x119406d87d900da) (w 0x44243833d1aaa 0x111407986ca805b 0x13c33f802d0962 0x121c23e8317119e)) (q (w 0xcf41ac85b50022 0x1dc0b989650cd6 0xdec1ef8dd6805b 0x1c4454b405f8bfe) (w 0xbc0b940778462 0x10ac4b28abf1332 0xb633f802d0cd2 0xdec029805104e5)))) (q (q (q (w 0x121c016882c80a3 0x23c0e3402d8022 0x17fc29183e914a2 0x17602e854480a7) (w 0x23e2e881770ae5 0x2c645f826104c5 0x343c31b83e5015d 0x173411289790e06)) (q (w 0x2be0088487067a 0xba079c65d173d 0xb44517402f8856 0x12842528acf049a) (w 0x95a085c2f70d6e 0x1c0b080b10196 0xcf435f85cd1cce 0x2c6027801108fa))) (q (q (w 0x69c11086fd06f5 0x4a639486410c6e 0xf1c1fe80651c29 0x14d408180210a62) (w 0x113c09b809b051e 0x3942ff86390742 0x42c0d283ef0c76 0x584505812905ee)) (q (w 0xb142b78e810ae6 0x121c23e86150cfe 0xcf474684b1009e 0x9ec01680b103be) (w 0x13a204dc0110916 0x32c12a41298946 0x15ac33f866f046e 0x173c22181610252)))))) (q (q (q (q (q (w 0x4424380b10136 0x22fc6b288708253 0x4a434980fb13a6 0x44258847d086e) (w 0x16d413d802d0162 0xdc402941298136 0x198c085863900be 0x13dc161890680a7)) (q (w 0x14c22781370a62 0x3ba44b284b108fa 0x2c404d85cf0252 0x4419e82c51d1a) (w 0x375a029c02d009e 0x42c31c85ff0a46 0x274c41e866300bf 0x17c483409b8962))) (q (q (w 0x11f404d88bf1d0e 0x15cc2da85d10cc6 0xb145de8e6712ca 0x44029802d067a) (w 0x442438bb280bf 0x1a5c132858a8137 0xda4251844f0952 0x10dc07d809b001e)) (q (w 0xdec07a8443005a 0x11f4027833d0062 0x17c0bd80090022 0x20ea04dc67f00a6) (w 0x1a8c2b785b50d8a 0xf841ef86ff01e6 0xbdc349810b001e 0xc41bd80f50136)))) (q (q (q (w 0x19fc162817b0012 0x12c4027847d067a 0x26e029805f0022 0x184a058c7110631) (w 0x190405880f39766 0x140c2e881d91b6e 0x13c243809b0372 0x14c02f80110916)) (q (w 0x14c008847d0642 0x18dc10080f280a7 0x12c44e985b50c82 0x16d45f0405f9076) (w 0x3ec48385730866 0xc8439484b100be 0x10dc01d835b04ee 0x121c245847d0cfe))) (q (q (w 0x14c0088445009e 0xd8c365405f867a 0x13c45c8409b8962 0x14c45a083c7074e) (w 0x12c458c81430a6a 0x20ec30a809b1046 0x9dc23e85551056 0xb4029835b03be)) (q (w 0x122c027805f015e 0xb0c01640538022 0x13c057883a80bf 0x9ec08689368137) (w 0x185421b85550136 0x17e02f86dd00a6 0x17c1ff8293117d 0x2fc008847d067a))))) (q (q (q (q (w 0x14202fc04f015e 0x2aac00d405180ba 0xd2c6a6825480bb 0x6a41bd409b889e) (w 0x11f405f804f0136 0x3ec2e681610022 0x5ec016843700be 0xe419e856f0ba2)) (q (w 0x113a04dc67f12ca 0x4423e802d078a 0x15ac029833d02c2 0xfbc0bd40b18136) (w 0x179416a80e51b6e 0x13dc37286e9123e 0x13c12a86470162 0xe40b0809b017e))) (q (q (w 0xb421b805f01f6 0x36ac73d85328073 0x4dc57381050ea2 0x142058c4f70536) (w 0x3ce195805185ea 0x23a427b82910161 0x2fc45f88f5120e 0xe473381df0586)) (q (w 0xcf402f809b0aa2 0x44245847d0c2a 0x27144154039805a 0xef41f08dd701f6) (w 0x24018837b0696 0xbc0ba85d106ea 0x197c332841d00aa 0x35544b2856f157e)))) (q (q (q (w 0xb1421b80391b52 0x4423e833d0cfe 0xb6029802d009e 0x197c21680510651) (w 0xb146d48d5508d6 0xcf40478053009e 0x97c017c02d047e 0x3cc4b24039805a)) (q (w 0x36c06e80391dd2 0xb4047823f005e 0xb619e82c5009e 0xb4017c2771071) (w 0x241201cc0110916 0x1004057813713f2 0x22f424388cd12b2 0x4423e848b005a))) (q (q (w 0x16d4749404f8962 0x1bdc2508e9680a3 0x14e17387111756 0x15648284f70385) (w 0x1744028886f00a6 0x2ef44b285730cc6 0x233419e82c51dd2 0x12c423e88bd090e)) (q (w 0x122c016804f1206 0xbb2028c0390022 0x1904679866303d2 0x19fc2e881d90ade) (w 0x14402a8711067a 0x11f445e804f1206 0x122c0168487119a 0x1dc41c40538022))))))))) (q (q (q (q (q (q (q (q (w 0x154029810b09d2 0x22f424388cd058a 0x13c481803908fa 0x14e008848b005a) (w 0x58402982431261 0x12c4027890300a2 0x44245802d086e 0xbc4363404f8072)) (q (w 0x94402c86470cd2 0xad401c833d0cfe 0xb421b89310072 0xf142b740518022) (w 0x19fc02889030b9a 0x44245802d067a 0x9ec0b0804f0072 0x44245802d1072))) (q (q (w 0x122c016883880a3 0x3b5c49840538022 0x399c4818039086e 0x16d4008848b005a) (w 0x25946d480bf0ae6 0x46027833d00a2 0x46008827b00a5 0x3cba016c13510dd)) (q (w 0x19a42168d3901be 0xcf433f84490896 0xe601688cd090e 0x8bc64484950255) (w 0x30040bc8035013a 0xcf433f800900e2 0xb418189350262 0x4421a8109090e)))) (q (q (q (w 0x233401c86810112 0x3382004c1330fea 0x20c0358297148e 0x1a046f380890012) (w 0x4cc3fa803909b6 0x233424384350212 0x2609b81310022 0x242016c0631ae6)) (q (w 0x5cc10c8d27084e 0x19fc41c8af300e6 0x21bc004801111fa 0x3b41224035805a) (w 0xe02016c02d006a 0x233424384350212 0xd60168011067a 0x240c01a8185005d))) (q (q (w 0xf841ed874a8073 0x240c1608038809f 0xd5c1be4039805e 0xd34534845e80a3) (w 0x27a029c4f50bd2 0x26a2010c2910042 0x41401182570566 0x240178839019e)) (q (w 0x11f4028895880ab 0xe4016833d188e 0x39400480fe80a3 0x96202cc02f0196) (w 0x3954582890509ee 0x255a02fc8f1112a 0x2412035c4f70bce 0x2402f806b160a))))) (q (q (q (q (w 0x4447e803500aa 0xe4017846d11ce 0x21ba02fc051117a 0x1ae017805f18c6) (w 0x53c04980690209 0x2592038c525017e 0x19b44028319033a 0x1de19e8d551b52)) (q (w 0x1c403b804f12b1 0x1a4c68882ff1a6e 0xb400480110d62 0xe4017846d006a) (w 0x1cc43a2805f00b2 0x3a444a805501ce 0xb602888bd00d6 0x1cf401682a71209))) (q (q (w 0x21bc03580e901ce 0x24478889500be 0x22f400888fd00aa 0x962016c02f00a2) (w 0x2254148829b0e82 0xd402a800911e2 0x11b4473801111fa 0x14445e8039005e)) (q (w 0x20ea004c02d09de 0x208c09e882500fe 0xb3c51b402d905a 0x39040dc81c101c6) (w 0x15fc41c8c491122 0x21c17f86bf00ae 0xb2017c82b0dba 0xb6292883b0992)))) (q (q (q (w 0x312401782251c81 0x18242bf88390016 0x20ac17f86bf00ae 0x1c3c3498940805f) (w 0xd45338828806b 0x1be4351883b146e 0x20b428a86930e1e 0x1b74043802f005a)) (q (w 0x1aec414403585fe 0xeec01a883907ea 0x20ac34982ff0e1e 0xbc016882d0a2a) (w 0x20ba017c6dd010e 0x1aa42588a9504da 0x52418781b7163a 0xc4c10a820f1466))) (q (q (w 0xaec3fe8833026a 0x20dc36e80871046 0xbc45c883b0a2a 0x914411402f8d6a) (w 0x3c8c0e78a64806b 0x1b2471883af104a 0xaa42bf404f8d4a 0x13a02accd300a3)) (q (w 0x4d400f86c90932 0x14435286bf03da 0x20bc5a588c90e7a 0x20dc14d83c10022) (w 0x20cc2f386e30afa 0x1443528455104a 0x240202ac05506a2 0x4d43648e3103f2)))))) (q (q (q (q (q (w 0x1afc412883303da 0x13f416b82d90d4a 0x13a02cc05112a6 0x15422f842506c6) (w 0x14418180590dc6 0xc3a027c05119a6 0x1c940cf405585ca 0x1b2435380ba80b3)) (q (w 0x20cc41180bd14ca 0x20da02fc83b104a 0x2f402f89a516c6 0xe2c2a384b1048a) (w 0x1c20381490a26 0x1ad441580510786 0x1ae3878c8480bf 0x269426884bd1e61))) (q (q (w 0x84c16a806b107a 0x4e4093830f106e 0x20cc41180bd125e 0x1c12283c3104a) (w 0x1f7c35a882b00a2 0x41c00f405f80be 0x1d741098b7312fa 0x1f7c06080550626)) (q (w 0x20cc24883010292 0x2f430a8051104a 0x208c35a882b000e 0x94c23c401f80b2) (w 0x1ea44e7864d083a 0x1a943648055097a 0xe8407c8337017e 0x2094419801f1cea)))) (q (q (q (w 0x2f402f84e500a2 0x208c35a882b000e 0x208a00fc41300b2 0x7e00f8059026a) (w 0x20f402cc5151251 0x7e02f84e5003e 0xcec2778e191061 0x20f43938e310a7e)) (q (w 0x1394003869b005e 0x17c00f883706c6 0x1ad44158051048a 0x14412288230542) (w 0x7e24386b51056 0x115401a83030059 0xb600f882d000e 0x371201ac4f3077d))) (q (q (w 0x1a9c29a8037078e 0x50c05e84c90d92 0x20b441282451046 0xc4200fc6bf003e) (w 0x7c41d80378ffa 0x20b200fc02d1056 0x20e401b836d0d6a 0x9f4050402d803e)) (q (w 0x29c201bc01f1072 0xdc0f086a509fa 0x20cc09a8a370196 0x20ac13e8823104a) (w 0x20e40058831005a 0x1c846c34037803e 0x34ec028c01f1072 0x9f405e8037106e))))) (q (q (q (q (w 0xde35f801f1072 0x20e424486751ead 0x14fa01bc037003e 0x474028805f8212) (w 0xdc447871709ba 0xde00f88390912 0xdc416894506d9 0x20e4245801f1072)) (q (w 0x1ea41534051803e 0x29c43228909146e 0x20dc4ed84c7096e 0x2094419868d0daa) (w 0xb4415800b1062 0x9f4411813d06da 0x2934038c01f1072 0x20b40168051107a))) (q (q (w 0x1a1c0c0402d806e 0x99c038882c806f 0x20f401684ef0d1a 0x7c41c848b128a) (w 0xdb4017882c80a3 0xbe028801f1072 0x20f470c83d7106d 0x13bc0058831005e)) (q (w 0xdb4416883b005a 0x7e00f883900a2 0x38bc1f987a30669 0xb62cf85e70c42) (w 0x16d436c89d9027d 0x1342d4882d005a 0x29c40fd86a30c8a 0x9f441c859f0f2a)))) (q (q (q (w 0x7c41488251066 0x36ec062823e805b 0x191c16a804d0a3a 0x1bac0fd818303ee) (w 0x167c3ca8b5f14e2 0xc1a017c5e71066 0x39b436c404d854a 0x176419c86630ae6)) (q (w 0x34c07b83b50d72 0x20e43458485146e 0x19e40168823005e 0x3864154882b1076) (w 0x1c1a016c01f1052 0x13b441440518e2a 0xdb44164071803e 0xae431b4077929e))) (q (q (w 0x296477585b51022 0x20b43908a370832 0xb5c1b685e50be2 0x242c41c86a512a6) (w 0x182402782a90ca2 0x20a441288331056 0x2692027c303003e 0x20944198eeb017a)) (q (w 0x20ec00f88290606 0x1fc2678d9c80ff 0xb5c16c883b0d4a 0x254c2f8801f1052) (w 0x31d203fc83b1216 0x1c4416871b0a1e 0xb441b804f00fe 0x1fe1588822809f))))))) (q (q (q (q (q (q (w 0xb60168837009e 0xb404380711045 0x1a44286822a809f 0x1ff430486790e0a) (w 0x2f45074071803e 0x23e41d801f1052 0x21c027882d00e2 0x357a016c02d107a)) (q (w 0x20aa027c6870e16 0x9d430440918a1e 0x2a4c5b34093803e 0x24e049883b010e) (w 0x24c04dc3f51055 0x7c414800b1072 0x2c04d88388127 0x20b204ec01f1052))) (q (q (w 0x208c00f882909da 0x27e01688310126 0xddc2a783390bb5 0x9ac084819902fe) (w 0x15443fe8a790902 0x27c050c35d0d2a 0xb60168831013a 0xb1a04ec35d11e5)) (q (w 0x20a4416809f8286 0x9d441140af803e 0x1ae473a83c3015e 0x27604e80a10aa2) (w 0x130413a84190075 0x284416809d1076 0x159a01dc01f1052 0xc2204ec0d31bf2)))) (q (q (q (w 0x15bc2b8832d02c2 0xb540ff40af81a6 0x16ca058c5e70362 0x2ee2f383dd1b2e) (w 0x20a2028c05100ed 0xd6a03bc01f099e 0x1fcc411864913ae 0x2f600f882905b2)) (q (w 0xb54277869903fd 0x1dec5df882d0902 0xe944c8828d017a 0x75c41288330bce) (w 0x2f64e986a50d92 0xe9c3df894909fd 0x391c3b98383070a 0x208c58e84551066))) (q (q (w 0x7c41488370562 0x20dc15888230532 0x1b244e981d7017a 0xb42aa86a500ee) (w 0x272203bc03b1062 0x19943598abf1436 0x1ff42e686d90cc6 0x20ec33c802d09de)) (q (w 0xd2c05840bd80ee 0x196c332848108de 0xc0c41b86d90f6e 0x1e845fc85b28163) (w 0xf1c3b986e70362 0x188476e874d060a 0x384405885b51562 0x1a6c22a84ef1066))))) (q (q (q (q (w 0x2c641b85e70546 0x1dcc32187a11271 0x28c2060cb870dce 0x16ca062c0c1051a) (w 0x31406dcb2303e2 0x2ac431081cd078e 0x3162f384551066 0x12fc1d5810f0881)) (q (w 0x13cc27c8ae5161a 0x75c36b871f105a 0x2c441180c50b6a 0x209415180bd106e) (w 0x7c414802d0aaa 0x20ec33c803b1062 0x348c30f40b180ee 0x1dcc3be85cb0f42))) (q (q (w 0x20a436d835a818b 0xb6c52d40dd803e 0xfac1fc882d01c7 0x1e0455886210436) (w 0x208c06e8773018a 0x7c41485e7104a 0x2efa076c83308aa 0x1884240882d07e6)) (q (w 0x2324062869903fe 0x30416a80ed1c22 0x115427788251066 0x3062f3801f1052) (w 0x172c51980dd1045 0x21ac41686210d9e 0x3041c184f9078e 0x397443540c18bce)))) (q (q (q (w 0xa421e40c5878e 0x2a343cc86490876 0xa62f385271782 0x20b452d88fb01c5) (w 0x73c4a383eb0052 0x115441288330b82 0x7c41485e7018a 0x20b41f9802881bb)) (q (w 0x18843a683eb01c6 0x209441980c501ba 0x179c00f882908aa 0x12740cd86e6818b) (w 0x2ac41d38ae50052 0x30405d80db078e 0x209441985e7018a 0xa600f882908aa))) (q (q (w 0x1182060c71b18e9 0x6cc1d184ab1bca 0xb5c31d869901ee 0xc4c187820b05aa) (w 0x20cc1f583c70a56 0xac4411869b104a 0x7c41484f3106e 0x31409e8dec818b)) (q (w 0x2f441180c1105a 0xa441b82b10b9a 0xb427785550162 0x7c414803b1062) (w 0x20ea014c0771076 0x7c41480c1068a 0x20b427c809e80ef 0x208c01684ef00ee)))))) (q (q (q (q (q (w 0x30bc00f882905a6 0x4ea014c03b0052 0xb427786690d16 0xa441c8455041a) (w 0xb4277813a8077 0x20e43458455041a 0xc438c40778052 0xd043398bb50a5a)) (q (w 0x286c0188d58813f 0xd0439c809f0aea 0x10c42178c270652 0x144106803b00ee) (w 0x1ff401488390ce6 0xa622a802d09de 0xdf41c081171435 0x19a432b85750062))) (q (q (w 0xc63fe8341085e 0x10c401889630651 0xc601684ef0ffa 0xee0148087011d) (w 0x1c441680cd18dd 0x20a407288230076 0xc40438925003e 0xa441e802d09de)) (q (w 0xb1c261828a8063 0x50c01dc01f1052 0x20b401480871046 0xa601680310902) (w 0xb600f88290136 0x20e41b6804f1059 0x7c0148609005a 0xc41a2883c8063)))) (q (q (q (w 0xaa4016883904fa 0x20a4014882b0c12 0xec5124029803e 0x7c414802d8286) (w 0x24e201dce6b0063 0x1d7c2f38e450f3e 0xcb467181691062 0x74401586450c92)) (q (w 0x10f422081a302c2 0x155401d80d30ace 0xac441b80290962 0xb4c00f8829010e) (w 0x19e401888231056 0x13cc32482dc8077 0x179c70c8e45151a 0x5bc2de8b671062))) (q (q (w 0x20ec27186a513a6 0x20cc41582d30076 0xa42588555104a 0x1b7415888370a4a) (w 0x20a40188823010e 0x24c164403b803e 0x21c41c803b09ee 0xc4411827d0562)) (q (w 0xa1201dc01f1052 0x20e413e8673068e 0x20a415483f505e6 0x13e01d882d003e) (w 0xc0c38f82db0dbd 0x135c73a804f1056 0xa401d882d09be 0x20a40f6891c80a3))))) (q (q (q (q (w 0x9ba038c6bf003e 0x144471883b0b7a 0x179c53885830796 0xac404382d3106e) (w 0x192432288251066 0x284418843d0842 0xec416804f1056 0x7c41480290962)) (q (w 0x135c23b8e7480a3 0x318441d80e509be 0x334028882300e2 0x7c41480290962) (w 0xec416804f1056 0xee44e836c8053 0xe44014801f17b9 0x166c175404f86ae))) (q (q (w 0x20dc014882f183a 0x1c606c815280a3 0xaa203bc6c30881 0x7c414809394de) (w 0x28d4052883c8137 0x20a4014882f099e 0x24204fc837003e 0x6f414a40918136)) (q (w 0x35408480910a7e 0x1ff404f883b0e2e 0x24604d882b090a 0x19c45f283d5006d) (w 0x1a2c00587010412 0x26c41587fd0a42 0x27e416801f06da 0x20a2050c01f0329)))) (q (q (q (w 0x208c09e801f058e 0x20b405084f904fa 0x246048809f107a 0x20b441d8dd50409) (w 0x20a4048803b113a 0xee04d882b003e 0x1dac73a850f0319 0x3fc0728477011e)) (q (w 0x7c41480cd026a 0x104c04d882b0902 0x20b2047c2b11046 0x23e03f808f0062) (w 0x20ec0f68a571079 0x7c414871b0e1e 0x20b2047c07f011e 0x7c414808f005a))) (q (q (w 0xf2c489402d80fe 0x72c4968aff0bce 0x20bc419854d005e 0x20dc04d882b0052) (w 0xec41c802d00a2 0x10744a88830805f 0x318421e802f01ca 0x7c41480cd026a)) (q (w 0x20ac018882d0902 0x7b44cf40518136 0x20dc014882f1076 0xf6c027407f805a) (w 0x14fa027c09b1056 0x14a4027810902fa 0x143403f875b0e0a 0x120441b8051107a)))))))) (q (q (q (q (q (w 0x26c4158031105a 0x14a402f404f805a 0x146240850d0e0a 0x29e409c802f1061) (w 0x20f420a81090fbe 0x20a4267883b00a2 0x20b402784b1003e 0x26c415802d0062)) (q (w 0x3940668c6080bf 0xbc418835d08e2 0x20f424085410262 0x20a4267883b00a2) (w 0x20b402784b1003e 0x26c415802d0062 0x26c415850f00be 0x123a017c031105a))) (q (q (w 0x1c7c240876b0212 0x20ec066823d105a 0xbc4118087055e 0xec41c802d106e) (w 0xa4417809b1056 0x20cc412801f1052 0x1c13e8904803f 0x16044608057115e)) (q (w 0xb607888bc8053 0x942dc874106c9 0x368a012c5650ac6 0x38641d28e1105b2) (w 0x1a944fb85e71322 0xc613b801e805f 0x221c2f884fd079d 0x13e0c7801e8077)))) (q (q (q (w 0x61a02bc4c11429 0xd74030405f8992 0x21e13f801e80ff 0x23e075800300d1) (w 0x2e52048cddf003d 0xe3c02a803d1646 0x5143cb80350f52 0x2446d403d8d4a)) (q (w 0x26e2cf80a880ab 0x286a04fc51f0481 0xd7c2148ccb02d6 0x2961e885a68143) (w 0x184a054c19b182d 0x2c631b86410442 0xc3c20481f3104d 0x41407f83130086))) (q (q (w 0x252a05ec0cb0566 0x53454740c58cf2 0x1c6c66587b3019a 0x142c1cf40d5852e) (w 0x11dc2e240d98a0a 0x143405840dd8902 0x2c61c8871b031a 0xc7450f888105dd)) (q (w 0x4c43e786a516e6 0x143c63a85410e1e 0x75405887c5174e 0x44c4018ea30ac2) (w 0x1494196831b0f5e 0x1ec42a684130902 0xd241dc83b70742 0xd4c35a87b30fae))))) (q (q (q (q (w 0xc9422a82971106 0x143430940b1803e 0x1c8444e880d0a7e 0xe441db80b11036) (w 0x115444181bf0692 0x104c24086b5064a 0x33450340b1852e 0x1c3c09080dd0262)) (q (w 0xbf206ec4810d22 0x16d42b886370dfa 0x38e29f84b113a6 0x277c2da840f0ae1) (w 0x1c9440184cf13a6 0x36406e87cf01c6 0x2c404683390f8a 0x1ad424084130f66))) (q (q (w 0x2ddc19582971106 0x23622a8325037e 0x7a058c70f19b5 0xb1419240d98356) (w 0x178c089801e81bb 0x6ec14b85a901ba 0x9da06ec337064a 0x5245b9801b00f2)) (q (w 0x1f5418d87af0262 0xc9406e8803011a 0xc045cc839e80f3 0x12c41868079090e) (w 0x104c352801f134a 0x37440182bb052e 0x225a03cc337064a 0x57c5f7806b08b6)))) (q (q (w 0x3741928297088e 0x141c1cf406b890e 0xa5c0358929150e 0x1ae2438337064a) (w 0x1c33d8eaf1035 0x1f3c03c881d0e36 0x1f5414b848700d6 0x206a035c325011a)) (w 0x1ac3d983f5010e 0x1ae192808d0faa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(3,139102516093015),(4,136354811519096),(5,2040039),(7,119860593524869),(8,16175112405),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,168),(16,170159960956100156623481428655716916445202),(18,18777455061154226196068000936025464838),(19,38388006967725949421264902),(20,1144053408674095230),(22,9150598488136793063510),(23,2576175538829649071197918239146049),(24,52),(25,1148557009375387855),(26,572025878663094304),(27,77078356174464369454448802),(28,1135043460908884088),(29,4686036001306335371334),(30,314474552821496182661750202385),(32,77380661375799829842083990),(34,139101173915760),(36,876630),(38,35738087759892),(39,1892519),(40,9408979020254092689623),(41,4169432591650964299855),(42,136353737015396),(43,563009333559468052),(44,1148550411231920341),(45,8523377665533124206727),(46,44131105681782117572444168),(47,138552692973661),(48,1148541614467727558),(53,1013418227852689540),(55,631416522428970897253002395718),(56,55531041890309),(59,4612176957520579371028),(63,1148544913673740498),(64,15905980557),(65,62871669612198455084646532),(66,864759856120029237),(67,249),(69,9408920465211793768568),(71,84030084731409859696730118),(72,15973802213),(73,712789),(76,17614096554156082120668584334258864148),(77,544997684231725141),(78,563009882509713444),(79,1008928926507565152),(80,76472749417889753648914594),(81,1013429777355882700),(82,33854018585813373099032620),(83,1080933736537448515),(84,38387970114800438842490927),(87,9003074083391569305653),(88,77077913344507014826090704),(89,4990076945549871644891738849583251),(91,1121517267924459716),(92,604187585180118107064603558021),(93,4685981958661636489263),(94,3911007016939516329988),(96,9335137992517187502295),(98,1139543212245663940),(99,50583239565331),(100,2292184664061653044444680373518352),(106,5132006768031478320842226676039688),(108,96768164659336),(109,4685968447862754123823),(111,81923415244853),(112,14228299829),(120,123708011126896),(126,69219305198681369122979893),(132,131956496613585),(134,54981420392501),(136,382843355815747604),(143,1040455223410819208),(145,8486529200182671515712),(146,92919671816244),(150,76473007681313984837451938),(163,3911029531088892821543),(168,32040223829836485148057604),(170,80273342496881),(171,218259904036963),(177,508963389520125997),(179,17114521813),(180,1315106069726666756),(182,68727664648261),(184,9076811514592278274198),(197,9335088446873300566118),(201,490925348289355796),(203,1416267481563093019559529686223381894827294764),(204,1013429777422925957),(205,4686031507602916499503),(208,38387379737914290452594750),(209,414377898989232148),(214,8302030245798761463872),(219,4649056922773817245740),(222,9335065932723656384674),(226,1139534415213011140),(233,1148557009375518882),(237,9445818447611515347106),(238,1139528367697559616),(239,16644776003),(241,77380661308242536896782496),(243,69823436044575708527476872),(245,8855464081656862548032),(254,77078282337941328869294242),(257,138552828133500),(267,77078356133924276428005582),(271,127008962560166),(273,6509740052),(274,1148557009375371469),(275,2576175538829833561149505236582446),(277,633902378470275654318923940002),(278,572025875709927444),(281,9187478468785342161058),(282,9335137974922719281297),(286,477437092348731412),(291,4132561619850535206916),(295,8389361717),(300,123314603042287727302688800),(302,572019281995980887),(307,1139547611433017560),(310,69219305207690767400976544),(312,16912449600),(321,1139543211977121997),(327,3557064723),(328,56631157776391),(331,131951194325124),(334,55531981676597),(335,563017031214342189),(340,8322211925),(343,38388007003780588117991490),(350,32040260898990309553471508),(353,8389402677),(354,15369674915),(357,1130522268021588116),(358,135251070820405),(367,1842008535035191302),(372,1139537163924217958),(374,1153061709118423233),(375,495453140528439366),(378,12819202210),(379,140200551743650),(380,9445881516150320627874),(381,1040424431178752087),(387,32989308690452),(389,558512880086581315),(390,572024227247915055),(392,139102651064482),(395,1139533865389334624),(397,80273342496835),(401,596758432901602002849682481253),(402,887298196832829572),(403,896305396087570564),(404,950348591616016516),(405,124804368744580),(407,4169459613796068098093),(408,382835106726879237),(409,1459212463857246212),(410,1468220762757849094),(425,1035953269560516713),(426,7423673912400549873440004898406470),(429,1581108),(435,1135012663509098549),(437,9335137992517187469517),(455,15053020595190753755202),(457,923326993851793540),(458,563000535318700052),(459,932334193106534532),(461,9408974517204422500559),(462,986377388634980484),(463,119860593524899),(466,4612235519711716900941),(472,5111771407403391016009593230368964),(479,563003286044237856),(484,10256777025546788864006),(486,140204444623061),(489,1013428676568686728),(492,1139547059529613432),(499,558512881428783188),(502,38387859393793699971702821),(506,8120885333),(507,132506252402881),(511,14362001472),(514,69827377856565),(516,4362510381),(520,68726724984883),(525,563012080190791697),(540,88255274419400942658158596),(549,990910679573102740),(552,468430990323638319),(555,9335016377178527531072),(563,1008859098793811989),(566,139103723774005),(568,999917878962077846),(570,83023128199221),(571,123709488226454),(572,8117540287063797563444),(587,15503483006),(602,2576175536713659888931101622157374),(610,1010196855158174857030407831584),(624,8389042212),(627,46733271146501),(640,270245116848013317),(644,9445746396066469290144),(652,314474553079809162984198832194),(654,118210252128422),(663,1085486271747956872),(677,125901396811813),(681,15436906723),(684,4501496501875354517541),(691,50583239565348),(697,129757741613220),(707,8892344071655353761924),(708,468430990793498671),(711,139102583545977),(715,130857387614374),(724,16980385985),(726,4685981960860726591535),(727,1108009217821393103),(739,13429734148748914294828),(740,13429788193594314162220),(741,37480722248663321169739820),(746,3556909064),(751,131948576833616),(757,279808000370424893023302664236),(774,68725986828350),(776,1144046262788145326),(780,62128917159968),(782,1139537160501665897),(808,69827377741871),(832,9150598491986426708088),(854,1139532216055480416),(858,15101255893),(860,139103590695117),(870,2150185501824687082370019671310342),(875,1153060608667254972),(877,46733271195701),(880,9335034403677772824780),(921,53332153114677),(922,123154966773793),(923,1787965337157812228),(925,1751958533056086060),(927,3318039),(932,3350793),(935,3318029),(937,3186967),(938,3173137230899041058820),(939,139104663568468),(940,3350807),(944,3219749),(945,3252517),(946,1319609671501783044),(947,3350821),(949,9445872500154771898583),(951,68725852823612),(952,572019281593229374),(953,1769972931565568044),(955,1783483730447679532),(957,1819512527466643500),(958,1842030525603495980),(962,35735470219272),(963,14499618272979467206722),(968,1148557008301646014),(980,14942340130748496445506),(982,14610298737421724516418),(983,80273342496875),(984,1026900988382969956),(985,954843394345042004),(986,127008492937429),(989,12876304794493026664514),(992,864771401797632064),(994,1134987379439861884),(999,1143994578694602878),(1000,13540410107939457957927),(1002,963850593599782998),(1003,1035908187637710950),(1004,1008886589873487968),(1006,32039928803546090067722260),(1010,891792999561855078),(1011,7896071221203576725568),(1016,4169459613798752854093),(1017,468430992672546863),(1027,140202162405542),(1033,1080990369707925609),(1034,62126769537041),(1036,1117010369560707136),(1043,2150098844208105591415719610859524),(1064,53332018733109),(1070,1117012568181407864),(1077,508963938873499696),(1085,2150173131189781296628164591108116),(1088,69827377619015),(1089,15503482966),(1095,16913473660),(1097,8412710711890688999622),(1099,1116972980930379896),(1102,139104932995287),(1103,9372026978707803414633),(1116,17114833121),(1124,14905541226988472623148),(1129,1148557007630540963),(1132,2576128493479902852709810834669574),(1137,262472306053458114634320543810),(1147,1148540514956050595),(1151,1157494381789184064),(1157,69827377741886),(1158,2150170653798176453410861072367660),(1160,140754200223957),(1162,46732801212438),(1164,9445746394417000456352),(1165,544994935452770372),(1169,136898996650116),(1172,9408924968812025708757),(1174,3837386693622905561120),(1177,1013431976714764433),(1183,1139547611097399511),(1190,1017919075747807296),(1193,69827377872990),(1198,122106193731489567527501856),(1199,69827377872958),(1201,122060287959175),(1204,8486529217774857560160),(1207,15503909077),(1209,1062976521022120100),(1211,262470492037476332793191841836),(1215,572019281996005438),(1224,572025879736934462),(1229,29140346839060),(1234,69827377725500),(1242,140204511576175),(1245,1144032512986611838),(1248,9408924972110761820336),(1260,53332018872373),(1262,127006479278144),(1263,563000536660975669),(1264,68725986828341),(1265,1153054011731607725),(1268,1153054009516753069),(1278,114905475416096),(1279,414377898519330836),(1290,563009333223923732),(1294,46732801359908),(1295,314470321470415540720478142508),(1298,53332622876704),(1302,50583374045237),(1304,3910998008641085620268),(1308,122602056810528),(1314,563000534983155732),(1322,132506654990502),(1324,563017030878896181),(1325,1013430876867526816),(1329,9002984003701568995476),(1330,8389140528),(1340,127008694296791),(1342,118761685827731),(1344,495453140528439334),(1346,77380144799411771899838671),(1354,563017031214735420),(1357,9445872513900143747260),(1362,9408852906269715513494),(1364,1153054011597529264),(1370,544992186539229222),(1374,1139534415213011092),(1379,1157564208629153856),(1380,32040223973969267557703684),(1384,1098996520874180756),(1387,6510256196),(1388,13221240917),(1389,382843355748802580),(1391,123314603042287727034376258),(1394,307042076661112988414421516332),(1395,69825498669088),(1396,572010485097603104),(1397,1153061709319692478),(1401,136348636741648),(1404,1117015317564457080),(1405,1139547059596730488),(1406,572019282063188035),(1407,572019281996062790),(1418,572025879736918076),(1420,8389484636),(1424,1117010915222388856),(1425,69827176046639),(1430,1148557009375445207),(1431,307042983687519092713074475052),(1434,1108007568553975958),(1441,1004420927289540672),(1442,9445701345220748083264),(1446,3837386691975785865248),(1449,486445941273698372),(1451,96114288681857373589422126),(1454,8523702366),(1455,69825297129531),(1459,130857387729111),(1460,1148550411634622679),(1463,572024229395554336),(1466,4612172464368527114300),(1467,108312969494662),(1469,127008023158934),(1488,74961592143371466978656376),(1490,21103644601263457654040081686669410348),(1492,74961370777932934717407352),(1501,454892702778163205),(1503,122408425186410819356295234),(1506,1121517267924459668),(1510,68725987065888),(1531,1139531116745236676),(1533,792726454291169289),(1534,468430992672694351),(1546,9445872513900143747292),(1547,572024230469156911),(1552,16107044928),(1566,454896551270187013),(1571,125908847091925),(1577,9445818456959444770976),(1578,52232909922324),(1579,5704802357),(1580,9445881522749135487096),(1584,4362256404),(1586,9003002018649834406021),(1587,9187469459386929922181),(1589,3557031958),(1590,6509994006),(1594,9445818456959444811991),(1595,8302034753247350751377),(1603,9335169517714511872120),(1614,8389042226),(1616,129757741752484),(1620,9076770979996205965462),(1622,14227628085),(1637,139102651064525),(1650,3689713644246086500356),(1656,563003285440045109),(1668,1085491219751534728),(1670,968378385436033174),(1681,15053034108739421585474),(1684,10847153946333888954374),(1691,5172633493308612027649046307143830),(1717,77380624486822979638263982),(1721,3557031944),(1728,53330676457494),(1731,9445818456959444811989),(1737,563012082741321764),(1757,3910970977696532979718),(1759,1008926177124515936),(1761,262474421489161483201370275844),(1762,68725987065921),(1763,122060287959187),(1770,8389304373),(1778,46733808074805),(1779,1117016417612955768),(1786,309519165997544756919495245870),(1790,1148554259388268664),(1801,454899300049461268),(1804,572025879736934494),(1805,53330676514864),(1807,562985691710398512),(1812,53330676531248),(1816,69827377856572),(1817,116004651442196),(1819,279807395833728110513388732462),(1825,55528894382085),(1827,277331515939669825596911108140),(1834,1842020080779714564),(1837,1148522370530853014),(1841,119688268305299409180672066),(1844,140204713058526),(1863,66800826311576018872311944),(1869,14905446628856040955950),(1872,3689691126249694732292),(1873,468430992873914404),(1879,140754200461528),(1884,1148557009844371552),(1891,17046683712),(1894,1153061709319602272),(1896,15033172032),(1899,563009331411722260),(1901,563009332753997877),(1919,15089828501748025819153),(1927,495453140528324615),(1931,20605326116852563957543899932555493420),(1935,3874271165776117669908),(1939,105014165512252),(1941,16644579448)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2510434 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1ecc0358ad90fb1 0x200c0a180bc80f3 0xc6c3d782970462 0x35ac192806b0fb2) (w 0x246c2da81bf052e 0xc943eb8ea302ca 0x1cea046c7b1065a 0x2cbc3e384f316be)) (q (w 0xebc29a40dd8b92 0x24b45a680dd074e 0x1c7440180dd8286 0x1ebc0aa8297011a) (w 0x3a8c0ea854d0636 0x207419687d71236 0x1f643e787b1064a 0x374092408d80d6))) (q (q (w 0x3a8c0ea801f011a 0x5543eb854d1236 0x1ec4196831b0f5e 0x1f5403c88d30f9e) (w 0xc9440e806b0fb2 0x1872046c3251106 0xc9440e808d1106 0x3764418352811b)) (q (w 0xefa071c8830649 0x8743c087870ede 0x50c49682bb0626 0x1a4447b846e81db) (w 0x82c01e8323103e 0xaec5a6831301da 0x11f413d88030286 0x7c2da85c3066e)))) (q (q (q (w 0x15347518b5303aa 0x23406e80e30fae 0xc6c3d78155052e 0x1ac3ec8325065a) (w 0x1e43ea84290f62 0x236491881a807b 0x2e9201ec325007a 0x1a9427b8b6f006a)) (q (w 0x37613d801e806b 0x56c0ae80e51cb5 0x38c5fd810281c7 0x7cc2e18035103e) (w 0x2dd416a820b039e 0x50c15d860d1c36 0x1c3e280dd1006 0x2ddc196831b0f5e))) (q (q (w 0x1e43d8832502b6 0x7c01e806b0fb2 0x206a01ac325011a 0x207c24b8353079a) (w 0xbec00f408d852e 0x234491889706a6 0xc9403c803d006a 0x1e201ac06b0fb2)) (q (w 0xd61928035058a 0x82c71482d51a19 0x41407280630356 0x2b4201ec14301fe) (w 0x2fc066880b0cf6 0xd5c06a839e80d7 0x34243b5837700c6 0x1f6438d84810826))))) (q (q (q (q (w 0x57414b806b007a 0x1f1401a815b02b2 0x206a01ec01f1006 0x7c01e858f04fe) (w 0x1d402e403d8f8a 0xd40d5806300d6 0x163c118815b02b2 0x1f6414b8287112e)) (q (w 0x7c3e2803d0b52 0x17606f8ad0807b 0x1f5433d835b006a 0x2172035c7c5000e) (w 0xe741cb806b04fa 0x3aba035c03d0726 0x217438a867b0916 0xe741cb8297000e))) (q (q (w 0x1e63e2803d0726 0x88c0728a3908e1 0x298c23c80bf0962 0xca40a1867b064e) (w 0x1f040e287d9007a 0x1f543e2803500d6 0x1e43ea847d00f2 0x19ec03c87d500ba)) (q (w 0x6a02ec7c5006a 0x1ebc15e8141046a 0xcac01a80c50f62 0x17414b87b301a6) (w 0x1f0200dc7c5007a 0xa8c15e801b0286 0x3143d887af0346 0x1ecc069832b006a)))) (q (q (q (w 0x6e3e2805d052e 0x1ae3d48e9b0131 0x2ba45a6892d097e 0x161c3ec81430036) (w 0x34c18d87af0b3a 0xd406287b1053a 0x227444b87b30656 0xe7402e86e1052e)) (q (w 0x1f1401e83970726 0x55402287c10fca 0xa5c44e8897064e 0xe4c1ce805d0dc2) (w 0x1e63e2803d072e 0xca4030801b0fb1 0x1b8403c87cf064e 0xf41cb8393073a))) (q (q (w 0x1aa00dc05d0f8a 0x1f040a18b4d125a 0x12fc259801f04f6 0x1f642a6859d0036) (w 0x1f3c5b480610fae 0x1ec444b80d300f2 0x1ebc14b80c5113a 0xc9c01a831b0656)) (q (w 0x1f141ce86e10652 0x1ecc01e83970726 0xaa4185401b80ba 0x17615483e6807b) (w 0x62a030c4130211 0x143c04f406b85d2 0x2162d5808480f3 0xda046c4871231)))))) (q (q (q (q (q (w 0xb1413640378ce2 0x27e2d28e468133 0x4b2059c0b50165 0x7d406d40b5858a) (w 0x3562f78226818b 0xc3206dc59d06a9 0xd3401d40e38d4a 0x34606883308077)) (q (w 0x7a076c48701f9 0x1d400f40f38452 0x1b6036801e80eb 0x7a07ac175003d) (w 0x33411e401f80e6 0x3362d2819680e7 0x375400dc01b0061 0x1a5c027859481f3))) (q (q (w 0x157c03b8de481f7 0x6a03bc0d3013a 0x1ad43ec409d8586 0x3e607c87b3013a) (w 0xb044d285150f9d 0x37c22584b10036 0xbb43e740fd806a 0xb2c16084b1134a)) (q (w 0x1c9407e80df0896 0x3f601a82970036 0x112c06584b10729 0x1f0401a801b01be) (w 0x1f6200dc48701fa 0x28c200dc01b013a 0xfd43ea4035845a 0x6e00d87b301f2)))) (q (q (q (w 0xc400d8923112d 0x40401182548037 0x13c06c409d819e 0xacc28080bc819f) (w 0x3f609a80bd8196 0x2182081c89911ea 0x308413e8871113a 0x11b4003806a820f)) (q (w 0x12c080406b88aa 0xd740f34047808e 0x40615683068097 0x257a084c04f043d) (w 0x2432085c2d90be6 0x1b9c17789530fe6 0x43e352854d143e 0x25a42cf80111195))) (q (q (w 0x145c6df4113918a 0x19ec11286ad0456 0x45e3488033101e 0x102c36b81db15d5) (w 0x68c2588ecd0ba6 0x228440782b301ae 0x218c4678317022e 0x137c26b80a281af)) (q (w 0x45e2858a848147 0x190208ec5a910bd 0x36a090c5d101e6 0x36e55a82ef0fa2) (w 0x17e44e089e303f9 0x54007801a824b 0x1424289800f8032 0xa8c25881a2802b))))) (q (q (q (q (w 0x150c26a80608033 0x3a093c4870a8e 0x23409385110a0e 0x148417f8d368253) (w 0x1f9c42f412b8d26 0xbfc07b8040825b 0x152c22040418a42 0x1304069856700ae)) (q (w 0x233c38180d680af 0x4be1a7858281af 0x85c3c88f2703c5 0x108c4ec41398e0a) (w 0x41406880430eaa 0x4ac098813b922a 0x10407b872f0d62 0x315c22a869b01a6))) (q (q (w 0x4ac09880bc827f 0x10407b872f0d62 0x12434d813f10c6 0x40a020cc5708aa) (w 0x4ae2908cf1165a 0x185436e88ff1689 0x15c03b8864827f 0x34c09f84c1142a)) (q (w 0x754123412b8256 0x139c6f2825700ee 0x119c06b82b51dae 0x10430a812b10c6) (w 0x12c40698e328083 0x1a4410b80510b5e 0x7542af8ea080a3 0x139c12b8adb0996)))) (q (q (q (w 0x34c15a89df1dae 0x14406bc10300ef 0x4fe0308a5a8257 0x35c019c0330145) (w 0x4ac286870f18ea 0x375443840a38082 0xd9c0d1405180a2 0x1c3c63a84b10066)) (q (w 0x143405180d300a2 0x50c05e40418082 0x228442f8875114a 0x4bc6fa40518082) (w 0x12f4268864b0bd6 0x32740808ed7104e 0x7cc10a80cb049e 0x7409a830f0626))) (q (q (w 0x22944b18dc701f2 0x22b42cf848110ea 0x22a4240850d0272 0x10442f88a300a2) (w 0x76020885f0566 0xcc45684b1049d 0x120400e84130162 0x233a00ec04100a2)) (q (w 0x2144019c31700ee 0x80a028c01d0083 0x14403bc0771172 0x37541014051803a) (w 0x7600e805103ba 0x14643a88a50179 0x4041298451036d 0x217c09a80508147))))))) (q (q (q (q (q (q (w 0x6a00ec031003a 0x3600b800d0026 0x72009c1370c31 0x19ac403401781ba) (w 0x5c1ae804f01f6 0x21c2020c041003b 0x4b40ee81eb00ae 0x7600e804110c6)) (q (w 0x664218805b0651 0x29e41ae807f154a 0x5c03b80418902 0x10440c801d001a) (w 0x5c006869b003a 0x17e40278596803b 0x80a020c017003a 0x14600b800d03a6))) (q (q (w 0x740288cf10065 0x1ccc43040338082 0xce020803310c6 0x4944f182f70ded) (w 0x1c3c2fc868f0826 0x5c00e80330083 0x7601880dd001a 0x5c027868f0599)) (q (w 0xce06e885e802f 0x5e018801d002e 0xac564401d82ce 0x14656d82571c26) (w 0x319457c80a11751 0x15e214847d1996 0x16e4558757001a 0x156473859b00a9)))) (q (q (q (w 0x21c25884c300b5 0x3c2a980b280b7 0x32a46658c4700ef 0x319c214847501be) (w 0x1fe214847f178a 0x16c058c4c91205 0x2c03f405b810e 0x1da03fc6710d16)) (q (w 0x37c6548c47066e 0x2f14633867508ea 0x2c21480b708fe 0x99c447400b8d16) (w 0x2ce35a88aa80ef 0xdac3b58117001d 0x133c05940b78e36 0x143c05b80b39206))) (q (q (w 0x12c4043805b119a 0x21c02d88cd0902 0x52440a87f4816f 0x1a6407b8171027e) (w 0x16c46680bd8566 0x21c05b88fd0962 0x21c02d88cd0902 0x2c02f88a080b7)) (q (w 0x21c205bc93f0962 0x9f406bc8630982 0x2de02d893f016e 0x185422a86bf020d) (w 0x35c42f40df80b6 0x2284267888e81af 0x2dc23f80df00be 0x1fe258807e80bf))))) (q (q (q (q (w 0x9f442f84c310c5 0x244203fc05b00fe 0x1b7402d80d70e56 0x17e02f807f04fa) (w 0xda03fc2110c49 0x9f400688731686 0x8ca01bc05b0962 0x3425880d71686)) (q (w 0x17c02d803704fa 0x3433d8056806f 0x22aa02bc0370962 0xdc46680570986) (w 0xde01b88cd0162 0x16c43785a90165 0x17e13e8057806e 0x2c42f84cf00ed))) (q (q (w 0x17c25884830d16 0x2e01b805700b6 0x2f3201bc1a31155 0x2bec59a890309de) (w 0x21bc0a1869901ee 0x21bc159800b006e 0x2e79588cd0196 0x240c35a8dd51155)) (q (w 0xde005886f0b52 0x120423b8171001d 0x16e00682f480af 0xc4202fc00d05f1) (w 0x340764077801a 0x2de00681bc8167 0x12a050c00d0141 0x34020404b801a)))) (q (q (q (w 0x15cc20a8080801b 0xd0407a803f0702 0x19a45d0403f803e 0x2c8402b850f0d72) (w 0xfc00584810d32 0x2c35a80e10902 0x3dc23b8c86807f 0xdc0058481017a)) (q (w 0x2dc449403791fa 0x104c01f850f0182 0x2c24086b5006e 0xdc6ea8902806f) (w 0x2e00586b51156 0x2a01bc4db001d 0x1d41e9400b810e 0xea42b0403f865a))) (q (q (w 0xd3457f4041875e 0x206795886e80af 0x2de46d85b70809 0x257205ec7bb09a5) (w 0x1ea405e813d0566 0x58c154825d0082 0x2446d80570a9a 0x11b41ec88e700aa)) (q (w 0x22f447888951206 0x236a020c9050016 0xad435f8039162a 0x14446440bd920a) (w 0x1ea406982b51322 0x30676d88aa80a3 0x232432782390199 0x3042db85bf02ae)))))) (q (q (q (q (q (w 0x12e473187a900a2 0x2f4455841f0996 0x241435288f1112a 0x204020800b117a) (w 0x13f44a9405191fa 0x20402080510bda 0x2c45e890511fa 0x137424389328083)) (q (w 0x25fc27784f7119a 0x1ea446488150fea 0x236c0b188f1112a 0x22f448283d90012) (w 0x236c02b82b30016 0x22f448283d90012 0x379c63b40518016 0x20543fa841500af))) (q (q (w 0x1fc446684dd090e 0xacc00488db0742 0x179c1ec805500a2 0x22f423688e7120a) (w 0x20447e89030016 0x240c23688e704ba 0x2c45e890511fa 0x1afc01c80b680a3)) (q (w 0x28b44554039920a 0x10400588bd0072 0x28c201cc05111fa 0x10627d890b0ca2) (w 0x8607f80c30041 0x146389814b0251 0x2c45e846d0161 0x236c2db86cb11ce)))) (q (q (q (w 0xad467888ab0012 0x23f4473846d1206 0x2c6040800b117a 0x1534277845d00dd) (w 0x3952037c2ff01ca 0x32c1c782b3187a 0x236c4788895096e 0x15ec02a80530012)) (q (w 0x14c400588bd11fa 0x26d431040538286 0xe842dc83f31bfa 0x1ac46c0806f00a6) (w 0x15400588bd1206 0x15ec00488db11fa 0x1be43518a5880a7 0x16dc34984ef05fe))) (q (q (w 0x22f447888950042 0x1312010c1430016 0x1cbc0b280211caa 0x236c02986bf1b26) (w 0x23f447888950012 0x2c45e85250606 0x33c415440098286 0x22f405880091156)) (q (w 0x2604080390016 0x1a02010c0391d72 0x10540a485411d1e 0x121c20d87f515e6) (w 0xe447e85150116 0x240c00488cd0102 0x375415440098042 0x2c45e80091156))))) (q (q (q (q (w 0x1c0c1128c588013 0x134408d4021920a 0xad427d84fd0f5a 0x137438d8d868073) (w 0x1ec01c405387b2 0x19c72a8737071e 0x32c08284fd09f6 0x1a0201cc0e701d2)) (q (w 0x52402b80830112 0x14bc19f80390fea 0x318445584871a12 0x41403184131baa) (w 0x13dc46680531206 0x2254478800909de 0x22f404081350196 0x39a400440398016))) (q (q (w 0x15601c890509de 0x36435b82690df1 0x27a41cd81e510ba 0x104c07981211552) (w 0x18c387805f0d26 0x233402bc0091ae6 0x241402a890313c2 0x13bc04081350072)) (q (w 0x236c46c80208073 0x23c444a83d90022 0x3a406581350012 0x2c45e80811b02) (w 0x846e289028043 0x379a010c0810072 0x2c1ec80530506 0xe601088cd0012)))) (q (q (q (w 0x22ac00886cd11b5 0x241418782d91baa 0x240c00488f1112a 0x32c07f80e90072) (w 0x22f404082b3026a 0x145402b40098016 0x233404081350012 0x4a2004c0390042)) (q (w 0x100c007400b8e26 0x7c036801a801f 0x260438008803f 0x3792010c1cd065d) (w 0x23a201cc0cb0222 0x16a4430405385d2 0x15e1e5887a80ab 0x254c591886b11c5))) (q (q (w 0x12f425a80d51462 0x101412781010b7a 0x95a02fc6a50196 0x19e004899b07da) (w 0x95a036c11d1159 0x1612037c6db02a2 0x22fa03dc583028e 0x84033405580aa)) (q (w 0x34c55e88ae8043 0x179c0104067817e 0x83c30d807a8043 0x20632580a31c3e) (w 0x264411685891461 0x43443340838202 0x25cc0868864810f 0x2a5436385b5010e)))))))) (q (q (q (q (q (q (q (w 0x94c12b864702c2 0x104412940878582 0x192c054807a8113 0x22d203dc5e70c8e) (w 0x22fa045c8eb003a 0x242a051c907003a 0x404518895f014a 0x7443040a5845a)) (q (w 0x7446840b190e6 0x7403340b79162 0x64c04440678012 0x2d9c3f640bd857e) (w 0xf2205fc7e90fde 0x5a411d80010046 0x306065825704a6 0xfc44bb86ab16ad))) (q (q (w 0x172c31086230436 0x30e3b9878b0f02 0x1d52066c35d0211 0x94c12b823b0046) (w 0x3ac04e40238086 0x8e4155825281ab 0x1dec5df825881af 0x4dc00980d70efa)) (q (w 0x941e440d98196 0x2eec0b280710c96 0x1cda000c0030002 0x19463581150156) (w 0x189c10d85d50266 0x32c1d483ad0746 0x25dc71b84ff0342 0x1dcc3c0877d0f86)))) (q (q (q (w 0x9606580d70eee 0x31ac06fc0430209 0x156412a40e18196 0x192c125856481cf) (w 0x1f4313811901ce 0x189a03ec3fb0436 0x25404b823b01ce 0x4cc03281150e6e)) (q (w 0x127c199807d0baa 0x1ba462a849b0926 0x401283850d56 0x1df43dc879d0eee) (w 0x1e043bd873f0e9e 0x28c406580d70ee6 0x3fa000c0cb01ae 0x154458402581be))) (q (q (w 0x134c055811480ab 0x254635843f0e6e 0x1754099855f00ca 0x390c12a821b0c42) (w 0x191c322886b078e 0xe241c186e70dd6 0x1ddc3de87811462 0x406b877d0ee6)) (q (w 0x19603688a08003 0x1a203ec3f900fd 0xe3c32387491776 0x23a034c771182e) (w 0x189456f87490eb2 0x414070806903e6 0x1f409b8c6d15ce 0x32c034c5ef0fe2))))) (q (q (q (q (w 0x7401488d080fb 0x2c203fc0a300aa 0x7a047c00901b2 0x143c237837f0862) (w 0x1a542408a7900c2 0x15444a6409586ba 0x218c047807d10ca 0x219c43080b1012a)) (q (w 0x47a03ec00901ba 0x22cc4618a7900c2 0x1d405f408f8122 0x74459408f811e) (w 0xc06a409191be 0x1f607e807c8007 0x25e474804510cd 0x11443040ab8012))) (q (q (w 0x1f4055800912de 0x39463640338066 0xcc45f88ad16f6 0x3392019c07d0156) (w 0x27fc29a80c70056 0x1cc2618ad701c2 0xcc015c0d3026e 0x219c1fb88c48067)) (q (w 0x2ae04a8ed080e7 0x240198055012e 0xac457403380fa 0x1f62878c528057) (w 0xce02480fd0065 0x315c00f804b10e9 0x77c43c835d14fa 0x12e004869b110a)))) (q (q (q (w 0x136409b89fd0169 0x1f7205acc470962 0x4c2618a2509f2 0x2d445180d3026e) (w 0x231400486151026 0xcc04b88670b52 0x3f447480090096 0x3740f540138096)) (q (w 0x25e0048615019a 0x4ea05ac04510bd 0x2d405fc0cb026e 0x24025896f016b) (w 0x12c019809704e2 0x25e02580fd0026 0x5a421f84cd0ec9 0x1d5414780ad018e))) (q (q (w 0x3fc082804301a2 0x2b478f40cd81a6 0x4140218755051e 0x10e03880d301fe) (w 0x4c04b80fd0155 0x3b1a009c0490096 0x1c60048013003a 0x1ed423e80b91375)) (q (w 0x10a04bc35d16f6 0x19a404b88af0286 0x3ec44f80910caa 0x12c01980710212) (w 0x4c045801d06ba 0x1e143fc40338012 0x18408f806300ea 0xa40338a790162)))))) (q (q (q (q (q (w 0x22c051803311a2 0x4e004801d0026 0x22dc02580fd07fe 0x1ac13840138026) (w 0xf407e80090026 0x4e004801300ba 0x231403b80bf1145 0x23a402588670b52)) (q (w 0x1472014c40908aa 0x13c07d866b00b6 0x4c01481c906ba 0xffc0d780fc8053) (w 0x4c236804b08da 0x4e004802900a6 0xa606e810310e1 0x103400740138026))) (q (q (w 0xce0228864801f 0x3140348f170b59 0x2b9c01080d90176 0x167c06581370c32) (w 0x4c65680490012 0x2403b8cad016a 0x7403b80490056 0x115a015c3ff0012)) (q (w 0xac22a82a901ba 0x174024402b8012 0x13e65680fc8087 0x24015804300ee) (w 0x1c43c80fc80a7 0x14c015804f0012 0x31aa015c0090086 0xde45fb800f0e6a)))) (q (q (q (w 0x3bc00f801b067e 0x2844b1847101ca 0x1ad4665847d00f2 0x66c02b86ea801f) (w 0x33454082ef1b76 0x12ec26681d1143e 0x8ec14780c704a6 0x9463580d70eaa)) (q (w 0x24069810501a2 0x30c1d180c88037 0x7e06985e70042 0x114563807d10c5) (w 0xe8c57240259842 0x16b432186ab17fa 0x7c06280a90176 0x7e00480d30042))) (q (q (w 0x42af81f10b59 0x1ec50e801f1502 0x4cc01285e70042 0x115400d81310072) (w 0x3c03280d301ae 0x6460a40018012 0x173405786631536 0x30840198ac70cf2)) (q (w 0x24069859d0b3e 0x12400780650002 0x1c036400188aa 0x1e18b805507ea) (w 0x3c0008c5700c9 0x2c2000c009000e 0x1c22a800100fe 0x10c07e40018012))))) (q (q (q (q (w 0x4c004802b0002 0x1e08988a08003 0x21d2007c04901f9 0x21f4009c8790d6a) (w 0x4004803d18ae 0x1ad445740018056 0xa200cc01d11a2 0x23400a40018002)) (q (w 0x200ac487024e 0x40401a401b8586 0x8600b88ae803f 0x3fc02582c10045) (w 0x2302011c001020a 0x6401088b100a2 0x234404a88c08033 0x2c400c8437002e))) (q (q (w 0x1ad445140258116 0x184404788c5116a 0x7c47181ef0786 0x16f425e895f12a6) (w 0x4cc71889a50c2e 0x375416082af00be 0x9405e86dd0096 0x6c00086150012)) (q (w 0x1d9c06040238046 0x171c3e387cb0ea6 0xa603988b4804b 0xae458802d10c1) (w 0x8c61080290156 0x32c004801b0d36 0x1d6400181688047 0x1e843d382550ec2)))) (q (q (q (w 0x11c3f983350c96 0x2f4041801f1102 0x179c28c85b71322 0xe004859f15fa) (w 0xc0588dd50031 0x1ad465640038012 0x1674087401990fa 0x38c425e84d1004a)) (q (w 0x40405e82c1134a 0x1a6c01580190012 0x234200cc0030012 0x6400e80b107ee) (w 0x1a6c0018c210056 0x400d80cb0012 0x21c40c40038046 0x2422a869b01ba))) (q (q (w 0x38c477f8d228033 0x52416087e3134a 0x121c0d685410262 0x216c4ee881914aa) (w 0x3b4420980f110ce 0x29432884ef09fa 0x308400484550d36 0x34439401d8032)) (q (w 0x7476880f110ce 0x32c00480191842 0x36000801b0006 0x1174325809d0871) (w 0xb7c3be80830fe6 0x1eb41c780270ec6 0x14641d28f0f0b6e 0x179c70c829f014e))))))) (q (q (q (q (q (w 0x18542cf899104ba 0x66004803b0d4a 0x230c08784d1049d 0x2445080070022) (w 0x3084049887d0af6 0x2f408080410032 0x216c0878864800f 0x15ec00880f10246)) (q (w 0x3c442f401d9842 0x5b42e18b52803f 0x3c400e812310ca 0x1c1fa801f0022) (w 0x2405e81010082 0x6461086a50af6 0x37443240078196 0x5842da85b71942))) (q (q (w 0x8416084e10112 0x6600380090136 0x3b44078805910e5 0xb040108a450962) (w 0x6461080090126 0xc00680cb000e 0x2382001c01b0002 0xfac53c85df0b3e)) (q (w 0x28542588a5b027e 0xfdc4528c2101a6 0x169400488b70d6a 0x177a003c8690296) (w 0x2641f588d50b42 0x308425884ef0a82 0x23e43928b1916ba 0x2294243800b002a)))) (q (q (q (w 0x231c0a5800707ea 0x4004800310d2 0x2c5408640038036 0x32c0434007856a) (w 0x2418183f50042 0x3643e80fc8017 0xba003c0070015 0x18541818085014e)) (q (w 0x94a005c0090b3e 0x3b5c02680bd0102 0x167c1818085056a 0x2c06580158012) (w 0x18c0674007800e 0x82c4428161020a 0x299407e84e1026a 0xc18180850196))) (q (q (w 0xa44413400b8002 0x34a200cc38d09f6 0x644bb8dc3000a 0x8ec0b287690b3a) (w 0x95c3b9809f0c96 0x21402680bd04a6 0xebc01d810b0606 0x2415a89a51c62)) (q (w 0x36a002c0070196 0x43418f83870b3a 0x32c02680bd01fa 0x140048303010a) (w 0x400180070016 0x157c071806e800b 0x12476b8adb04ae 0x1e15a84e7017a))))) (q (q (q (w 0x3a005c4d5006d 0x32c00280070026 0x32003c0010006 0xc00d8007118e) (w 0x24a41cd800a800f 0xfc3f4400b8022 0x16dc2d0841b16ea 0x121c35a82b50012)) (q (w 0xcf433f83b0801b 0x3404885510166 0x22ec00180010d7e 0x1c00d80b70d6a) (w 0x22a006c0050012 0x2c45d800d002a 0x400186bf0a2a 0x2dc35a88c10196))) (q (w 0x1400380090036 0x5c6ea88ae8007 0x1c00080090006 0x62) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h20 h27 h28 h44 h58 h59 h64 h78 h79 h91 h92 h100 h116 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2510434 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3984,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1159 85),(R u100 Z2043 100),Z2841⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4087,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u92 Z1431 92),(R u100 Z2254 100),(R u121 Z2981 121)⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z4164,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,(R u79 Z1599 79),(R Z2406 u15 15),Z3291⟩,⟨Z934,(R (R u100 Z1870 100) u116 116),Z2613,Z3546⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4017 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1215,(R u57 Z2070 57),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z403,Z4115,Z403,Z403⟩,Z1496,(R u101 Z2304 101),(R Z3099 u116 116)⟩,⟨(R u79 Z756 79),(R u37 (R u1 Z1677 1) 37),(R u79 Z2427 79),Z3307⟩,⟨(R u92 Z1020 92),Z1905,Z2658,Z3644⟩⟩,⟨⟨⟨Z88,Z4036,Z88,Z88⟩,(R u121 Z1271 121),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z2911 u116 116)⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4132,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,(R u14 Z1519 14),Z2341,Z3168⟩,⟨(R u12 Z795 12),(R u100 Z1754 100),Z2483,Z3327⟩,⟨(R u85 Z1066 85),Z1957,Z2769,Z3756⟩⟩,⟨⟨⟨Z139,Z4069,Z139,Z139⟩,Z1331,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2938 121)⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4148,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,(R (R Z1579 u15 15) u27 27),Z2372,Z3227⟩,⟨Z883,(R u100 Z1801 100),(R (R Z2562 u58 58) u178 178),Z3489⟩,⟨(R u85 Z1107 85),(R u101 Z1996 101),Z2803,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3992,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1171 85),(R u100 Z2048 100),Z2851⟩,⟨⟨(R u79 Z335 79),Z4091,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u92 (R Z1446 u76 76) 92),Z2261,(R u121 Z3027 121)⟩,⟨(R u79 Z657 79),Z1614,(R u79 Z2412 79),Z3295⟩,⟨Z968,(R u37 Z1879 37),(R (R Z2619 u59 59) u179 179),Z3560⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4023 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1221,(R u121 Z2093 121),Z2887⟩,⟨⟨(R u1 Z414 1),Z4120,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1504,(R u101 Z2317 101),(R u57 Z3112 57)⟩,⟨(R u79 Z772 79),(R u101 (R u65 Z1703 65) 101),Z2439,Z3313⟩,⟨(R u92 Z1029 92),(R u37 Z1910 37),(R u37 (R u21 Z2719 21) 37),Z3661⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4041,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1288,Z2164,(R u57 Z2926 57)⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4136,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,Z1539,(R u14 Z2345 14),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z812 79),Z1763,Z2487,Z3359⟩,⟨Z1076,(R u37 Z1961 37),Z2777,Z3816⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4073,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u92 (R u91 Z1372 91) 92),Z2198,(R u121 Z2942 121)⟩,⟨⟨(R u12 Z521 12),Z4152,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u91 Z1584 91),(R Z2379 u78 78),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z906 u20 20),Z1817,(R (R Z2567 u58 58) u178 178),Z3500⟩,⟨(R u85 Z1111 85),Z2009,Z2812,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4002,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1192,Z2052,Z2856⟩,⟨⟨(R Z349 u69 69),Z4095,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1458 21),Z2276,(R u121 Z3037 121)⟩,⟨(R u14 Z687 14),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2416,Z3299⟩,⟨Z972,(R u101 Z1889 101),(R Z2641 u116 116),Z3612⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4027 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1226,(R u121 Z2106 121),Z2899⟩,⟨⟨(R u65 Z437 65),Z4124,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1511,Z2329,(R u121 Z3132 121)⟩,⟨Z777,Z1732,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3317⟩,⟨(R u21 Z1050 21),(R u101 Z1932 101),(R u101 (R u85 Z2745 85) 101),Z3668⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4045,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2168,(R u121 Z2930 121)⟩,⟨⟨(R u12 Z474 12),Z4140,(R u12 Z474 12),(R u12 Z474 12)⟩,(R Z1549 u78 78),(R u14 Z2349 14),Z3205⟩,⟨(R u21 (R u1 Z836 1) 21),Z1785,(R u121 Z2516 121),Z3380⟩,⟨(R u21 Z1081 21),(R u37 Z1972 37),Z2792,Z3825⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4077,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u91 Z1381 91),Z2218,(R u121 Z2973 121)⟩,⟨⟨(R u91 Z554 91),Z4156,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1588,Z2383,Z3245⟩,⟨Z923,(R u100 Z1853 100),(R Z2589 u116 116),Z3506⟩,⟨(R u21 Z1130 21),Z2021,Z2823,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4010,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1202,Z2057,Z2862⟩,⟨⟨Z372,Z4099,Z372,Z372⟩,(R u85 Z1478 85),(R u37 Z2285 37),(R u121 (R u91 Z3041 91) 121)⟩,⟨(R (R u14 Z696 14) u142 142),Z1656,(R u79 Z2421 79),Z3303⟩,⟨(R u91 Z982 91),(R u101 Z1895 101),Z2646,Z3635⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4031 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 Z1242 57),Z2135,(R Z2907 u116 116)⟩,⟨⟨(R u65 Z449 65),Z4128,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1515,Z2335,(R u121 Z3144 121)⟩,⟨(R u14 Z791 14),(R u100 Z1750 100),Z2472,Z3322⟩,⟨(R u85 Z1060 85),(R u101 Z1937 101),Z2765,Z3696⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4049,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1322,Z2183,(R u121 Z2934 121)⟩,⟨⟨Z479,Z4144,Z479,Z479⟩,Z1562,Z2361,Z3209⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1797 100),Z2548,Z3430⟩,⟨(R u85 Z1103 85),(R u101 Z1986 101),Z2796,Z3870⟩⟩,⟨⟨⟨(R u14 Z258 14),Z4083,(R u14 Z258 14),(R u14 Z258 14)⟩,(R u92 (R u91 Z1424 91) 92),Z2222,(R u121 Z2977 121)⟩,⟨⟨(R u91 Z558 91),Z4160,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u79 Z1595 79),Z2390,Z3260⟩,⟨Z929,(R u100 Z1866 100),(R Z2593 u116 116),Z3522⟩,⟨(R u21 Z1142 21),Z2031,Z2837,Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3988,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1167 85),(R u100 Z2044 100),Z2842⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4088,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u92 Z1433 92),Z2255,(R u121 Z2982 121)⟩,⟨⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z4165,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,Z1606,(R Z2408 u15 15),Z3292⟩,⟨Z936,(R u37 Z1873 37),(R (R Z2615 u59 59) u179 179),Z3547⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4019 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1216,(R u57 Z2074 57),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z404,Z4117,Z404,Z404⟩,Z1500,(R u101 Z2310 101),Z3105⟩,⟨(R u79 Z757 79),(R u37 (R u1 Z1678 1) 37),(R u79 Z2428 79),Z3308⟩,⟨(R u92 Z1023 92),(R u37 Z1906 37),Z2700,Z3645⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4037,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u121 (R u91 Z1274 91) 121),Z2144,(R u57 Z2923 57)⟩,⟨⟨(R u12 Z462 12),Z4133,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u14 Z1520 14),(R u14 Z2342 14),Z3178⟩,⟨(R u12 Z796 12),Z1755,Z2484,Z3328⟩,⟨(R u85 Z1068 85),Z1958,Z2770,Z3757⟩⟩,⟨⟨⟨Z141,Z4070,Z141,Z141⟩,Z1339,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2939 121)⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4149,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,(R u91 Z1580 91),Z2376,Z3231⟩,⟨Z901,Z1808,(R (R Z2563 u58 58) u178 178),Z3491⟩,⟨(R u85 Z1108 85),(R u101 Z1997 101),Z2804,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3996,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1182,(R u100 Z2049 100),Z2852⟩,⟨⟨Z336,Z4092,Z336,Z336⟩,Z1447,(R u100 Z2263 100),(R u121 Z3028 121)⟩,⟨(R u79 Z660 79),(R (R Z1627 u28 28) u160 160),Z2413,Z3296⟩,⟨Z969,(R u37 Z1880 37),(R (R Z2620 u59 59) u179 179),Z3608⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4024 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1222,(R u121 Z2096 121),Z2888⟩,⟨⟨(R u1 Z417 1),Z4121,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u14 Z1506 14),(R u101 Z2320 101),(R u57 Z3117 57)⟩,⟨(R u79 Z774 79),(R u101 (R u65 Z1704 65) 101),Z2444,Z3314⟩,⟨(R Z1038 u116 116),(R u37 Z1911 37),(R u37 (R u21 Z2720 21) 37),Z3663⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4042,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1293,Z2165,(R u57 Z2927 57)⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4137,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,Z1541,Z2346,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z813 79),Z1765,Z2488,Z3372⟩,⟨(R u21 Z1077 21),(R u37 Z1969 37),Z2778,Z3817⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4074,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u92 (R u91 Z1373 91) 92),Z2211,(R u121 Z2943 121)⟩,⟨⟨(R (R Z538 u15 15) u27 27),Z4153,(R (R Z538 u15 15) u27 27),(R (R Z538 u15 15) u27 27)⟩,(R u91 (R u79 Z1585 79) 91),(R Z2380 u78 78),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z920,(R u100 Z1845 100),Z2574,Z3501⟩,⟨(R u85 Z1112 85),Z2011,Z2813,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4004,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1196,(R u100 Z2054 100),Z2858⟩,⟨⟨Z353,Z4096,Z353,Z353⟩,(R u21 Z1461 21),(R u37 Z2278 37),(R u121 (R u91 Z3038 91) 121)⟩,⟨(R (R u14 Z692 14) u142 142),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u79 Z2417 79),Z3300⟩,⟨(R u91 Z979 91),(R u101 Z1890 101),(R Z2642 u116 116),Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4028 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1227,(R u121 Z2109 121),Z2901⟩,⟨⟨(R u65 Z440 65),Z4125,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u14 Z1512 14),Z2330,(R u121 Z3137 121)⟩,⟨(R u14 (R u12 Z788 12) 14),(R Z1734 u36 36),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3318⟩,⟨(R u21 Z1052 21),(R u101 Z1933 101),(R u101 (R u85 Z2746 85) 101),Z3670⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4046,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2169,(R u121 Z2931 121)⟩,⟨⟨(R u12 Z475 12),Z4141,(R u12 Z475 12),(R u12 Z475 12)⟩,(R Z1552 u78 78),Z2350,Z3206⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1787 u36 36),Z2537,Z3422⟩,⟨(R u21 Z1082 21),(R u37 Z1974 37),Z2793,Z3854⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4078,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u91 Z1393 91),Z2219,(R u121 Z2974 121)⟩,⟨⟨(R u91 (R u79 Z555 79) 91),Z4157,(R u91 (R u79 Z555 79) 91),(R u91 (R u79 Z555 79) 91)⟩,(R u79 Z1589 79),Z2385,Z3252⟩,⟨Z924,(R u100 Z1855 100),(R Z2590 u116 116),Z3517⟩,⟨(R u21 Z1131 21),Z2025,Z2824,Z3913⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4012,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1203 u20 20),Z2061,Z2863⟩,⟨⟨Z400,Z4100,Z400,Z400⟩,(R u85 Z1481 85),(R u37 Z2287 37),Z3052⟩,⟨(R (R u14 Z697 14) u142 142),Z1659,(R u79 Z2424 79),Z3304⟩,⟨Z985,(R u101 Z1896 101),Z2648,Z3639⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4032 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 Z1245 57),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z2908 u116 116)⟩,⟨⟨(R u65 Z450 65),Z4129,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u14 Z1516 14),(R u14 Z2336 14),(R u121 Z3150 121)⟩,⟨(R u14 Z792 14),(R u100 Z1751 100),Z2477,Z3323⟩,⟨(R u85 Z1061 85),(R u101 Z1939 101),Z2766,Z3746⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4065,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u92 Z1325 92),Z2185,(R u121 Z2935 121)⟩,⟨⟨Z495,Z4145,Z495,Z495⟩,(R (R Z1574 u15 15) u27 27),Z2366,Z3210⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1798 100),Z2551,Z3445⟩,⟨(R u85 Z1104 85),(R u101 Z1987 101),Z2797,Z3872⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4084,(R u14 Z262 14),(R u14 Z262 14)⟩,(R u92 (R u91 Z1425 91) 92),Z2250,(R u121 Z2978 121)⟩,⟨⟨(R u12 Z566 12),Z4161,(R u12 Z566 12),(R u12 Z566 12)⟩,(R u91 (R u79 Z1596 79) 91),Z2394,Z3261⟩,⟨Z930,(R (R u100 Z1867 100) u116 116),Z2594,Z3524⟩,⟨(R u21 Z1144 21),(R Z2033 u36 36),Z2838,(R Z3981 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3989,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1168 85),Z2045,Z2849⟩,⟨⟨(R u79 Z331 79),Z4089,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u92 Z1435 92),(R u100 Z2257 100),Z2998⟩,⟨⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z4166,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,Z1608,Z2409,Z3293⟩,⟨(R (R Z957 u20 20) u27 27),(R u37 Z1875 37),(R (R Z2616 u59 59) u179 179),Z3551⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4020 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1217,(R u57 Z2076 57),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z405,Z4118,Z405,Z405⟩,Z1501,(R u101 Z2311 101),(R u57 Z3106 57)⟩,⟨(R u79 Z761 79),(R u101 (R u65 Z1692 65) 101),Z2435,Z3310⟩,⟨(R u92 Z1026 92),(R u37 Z1907 37),(R u37 (R u21 Z2710 21) 37),Z3649⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4039,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u121 (R u91 Z1277 91) 121),Z2156,(R u57 Z2924 57)⟩,⟨⟨(R u12 Z463 12),Z4134,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1530,Z2343,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z797,Z1757,Z2485,Z3351⟩,⟨(R u85 Z1073 85),(R u37 Z1959 37),Z2771,Z3769⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4071,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u92 (R u91 Z1369 91) 92),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2940 121)⟩,⟨⟨Z512,Z4150,Z512,Z512⟩,(R u79 Z1582 79),(R Z2377 u78 78),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z903,Z1810,(R (R Z2565 u58 58) u178 178),Z3495⟩,⟨(R u85 Z1109 85),(R u101 Z1998 101),Z2806,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3998,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1190,(R u100 Z2050 100),Z2853⟩,⟨⟨(R u79 Z343 79),Z4093,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u21 Z1449 21),(R u100 Z2266 100),(R u121 (R u91 Z3029 91) 121)⟩,⟨(R (R Z669 u69 69) u78 78),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2414,Z3297⟩,⟨(R u91 Z970 91),(R u37 Z1882 37),Z2636,Z3610⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4025 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1223,(R u121 Z2100 121),Z2893⟩,⟨⟨(R u1 Z421 1),Z4122,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1507,(R u101 Z2322 101),(R u57 Z3118 57)⟩,⟨(R u79 Z775 79),Z1712,Z2450,Z3315⟩,⟨(R u21 Z1044 21),(R u37 Z1912 37),(R u101 (R u85 Z2736 85) 101),Z3665⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4043,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1296,Z2166,(R u57 Z2928 57)⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4138,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,Z1544,(R u14 Z2347 14),Z3187⟩,⟨Z823,Z1782,(R u57 Z2490 57),Z3375⟩,⟨(R u21 Z1078 21),(R u37 Z1970 37),Z2790,Z3820⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4075,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u92 (R u91 Z1375 91) 92),Z2214,(R u121 Z2944 121)⟩,⟨⟨(R u91 (R u79 Z550 79) 91),Z4154,(R u91 (R u79 Z550 79) 91),(R u91 (R u79 Z550 79) 91)⟩,(R u91 Z1586 91),(R Z2381 u78 78),Z3239⟩,⟨Z921,(R u100 Z1846 100),Z2586,Z3503⟩,⟨Z1128,Z2019,Z2814,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4007,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1197,(R u100 Z2055 100),Z2859⟩,⟨⟨Z365,Z4097,Z365,Z365⟩,(R u21 Z1462 21),(R u37 Z2281 37),(R u121 Z3039 121)⟩,⟨(R (R u14 Z693 14) u142 142),(R u92 Z1645 92),(R u79 Z2418 79),Z3301⟩,⟨(R u91 Z980 91),(R u101 Z1891 101),(R Z2644 u116 116),Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4029 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1228,Z2112,Z2905⟩,⟨⟨(R u65 Z441 65),Z4126,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1513,Z2332,(R u121 Z3138 121)⟩,⟨(R u14 (R u12 Z789 12) 14),(R Z1735 u36 36),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3319⟩,⟨(R u21 Z1057 21),(R u101 Z1934 101),Z2753,Z3689⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4047,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2170,(R u121 Z2932 121)⟩,⟨⟨(R u14 Z477 14),Z4142,(R u14 Z477 14),(R u14 Z477 14)⟩,Z1553,Z2356,Z3207⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1788 u36 36),Z2541,Z3427⟩,⟨(R u21 Z1083 21),(R Z1983 u167 167),Z2794,Z3866⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4081,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u92 (R u91 Z1421 91) 92),Z2220,(R u121 Z2975 121)⟩,⟨⟨(R u79 Z556 79),Z4158,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u91 (R u79 Z1591 79) 91),Z2387,Z3258⟩,⟨Z925,(R u100 Z1857 100),(R Z2591 u116 116),Z3519⟩,⟨(R u21 Z1133 21),Z2026,Z2829,Z3915⟩⟩⟩,⟨⟨⟨⟨Z35,Z4014,Z35,Z35⟩,(R Z1205 u20 20),Z2064,Z2869⟩,⟨⟨Z401,Z4101,Z401,Z401⟩,(R u85 Z1490 85),(R u37 Z2290 37),(R u92 Z3091 92)⟩,⟨(R u79 Z751 79),(R u37 (R u1 Z1666 1) 37),Z2425,Z3305⟩,⟨(R u92 Z1017 92),(R u101 Z1898 101),Z2649,Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4033 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1256 u27 27),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2909⟩,⟨⟨Z455,Z4130,Z455,Z455⟩,(R u14 Z1517 14),(R u14 Z2339 14),Z3155⟩,⟨(R u14 Z793 14),(R u100 Z1752 100),Z2480,Z3325⟩,⟨(R u85 Z1062 85),(R u101 Z1940 101),Z2767,Z3749⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4066,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u92 Z1326 92),Z2188,(R u121 Z2936 121)⟩,⟨⟨Z505,Z4146,Z505,Z505⟩,(R (R Z1576 u15 15) u27 27),Z2367,Z3211⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1799 100),Z2557,Z3447⟩,⟨(R u85 Z1105 85),(R u101 Z1988 101),Z2798,Z3899⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4085,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u92 (R u91 Z1427 91) 92),(R u100 Z2251 100),(R u121 Z2979 121)⟩,⟨⟨(R (R (R u12 Z586 12) u28 28) u140 140),Z4162,(R (R (R u12 Z586 12) u28 28) u140 140),(R (R (R u12 Z586 12) u28 28) u140 140)⟩,(R u91 Z1597 91),Z2399,Z3262⟩,⟨Z932,(R (R u100 Z1868 100) u116 116),Z2600,Z3525⟩,⟨(R u85 Z1156 85),(R Z2034 u36 36),Z2839,(R Z3982 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3991,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1170 85),Z2046,Z2850⟩,⟨⟨(R u79 Z334 79),Z4090,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u92 Z1438 92),(R u100 Z2260 100),(R u121 Z3026 121)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4167,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1609,Z2411,Z3294⟩,⟨(R u91 Z967 91),(R u37 Z1878 37),(R (R Z2618 u59 59) u179 179),Z3559⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4021 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1220,(R u57 Z2080 57),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u1 Z408 1),Z4119,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u14 Z1503 14),(R u101 Z2316 101),(R u57 Z3111 57)⟩,⟨(R u79 Z771 79),(R u101 (R u65 Z1698 65) 101),Z2437,Z3312⟩,⟨Z1027,(R u37 Z1908 37),(R u37 (R u21 Z2716 21) 37),Z3651⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4040,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u121 Z1280 121),Z2160,(R u57 Z2925 57)⟩,⟨⟨Z469,Z4135,Z469,Z469⟩,Z1533,(R u14 Z2344 14),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z811 79),Z1758,Z2486,Z3352⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1960 37),Z2776,Z3810⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4072,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u92 (R u91 Z1370 91) 92),Z2197,(R u121 Z2941 121)⟩,⟨⟨(R u12 Z516 12),Z4151,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1583,(R Z2378 u78 78),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z904 u20 20),Z1811,(R (R Z2566 u58 58) u178 178),Z3496⟩,⟨(R u85 Z1110 85),(R u101 Z2000 101),Z2811,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4000,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1191,Z2051,Z2855⟩,⟨⟨(R u79 Z346 79),Z4094,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u21 Z1456 21),(R Z2272 u76 76),(R u121 Z3036 121)⟩,⟨(R u14 Z683 14),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u79 Z2415 79),Z3298⟩,⟨(R u91 Z971 91),(R u37 (R Z1888 u5 5) 37),Z2639,Z3611⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4026 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1225,(R u121 Z2102 121),Z2895⟩,⟨⟨(R u65 Z434 65),Z4123,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u14 Z1510 14),Z2325,Z3129⟩,⟨(R u79 Z776 79),Z1729,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3316⟩,⟨(R u21 Z1048 21),(R u37 Z1913 37),(R u101 (R u85 Z2742 85) 101),Z3666⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4044,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1305,Z2167,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u12 Z473 12),Z4139,(R u12 Z473 12),(R u12 Z473 12)⟩,(R Z1547 u78 78),(R u14 Z2348 14),Z3198⟩,⟨(R (R Z829 u76 76) u78 78),Z1784,Z2511,Z3378⟩,⟨(R u21 Z1080 21),(R u37 Z1971 37),Z2791,Z3823⟩⟩,⟨⟨⟨Z179,Z4076,Z179,Z179⟩,(R u91 Z1379 91),Z2217,(R u121 Z2945 121)⟩,⟨⟨(R u79 Z551 79),Z4155,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u79 Z1587 79),Z2382,Z3242⟩,⟨Z922,(R u100 Z1851 100),(R Z2588 u116 116),Z3505⟩,⟨Z1129,Z2020,Z2815,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4008,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1198,(R u100 Z2056 100),Z2860⟩,⟨⟨Z366,Z4098,Z366,Z366⟩,(R u85 Z1475 85),(R u37 Z2284 37),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R (R u14 Z695 14) u142 142),(R u92 Z1649 92),Z2420,Z3302⟩,⟨Z981,(R u101 Z1894 101),(R Z2645 u116 116),Z3633⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4030 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1235,Z2117,(R Z2906 u116 116)⟩,⟨⟨(R u65 Z447 65),Z4127,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u14 Z1514 14),(R u14 Z2333 14),(R u121 Z3143 121)⟩,⟨(R u14 (R u12 Z790 12) 14),(R u100 Z1749 100),Z2471,Z3321⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1936 101),Z2764,Z3690⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4048,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2181,(R u121 Z2933 121)⟩,⟨⟨(R u14 Z478 14),Z4143,(R u14 Z478 14),(R u14 Z478 14)⟩,Z1557,Z2358,Z3208⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1796 100),Z2547,Z3428⟩,⟨(R u21 Z1085 21),(R u101 Z1985 101),Z2795,Z3868⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4082,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u92 (R u91 Z1422 91) 92),Z2221,(R u121 Z2976 121)⟩,⟨⟨(R u91 (R u79 Z557 79) 91),Z4159,(R u91 (R u79 Z557 79) 91),(R u91 (R u79 Z557 79) 91)⟩,(R u91 Z1592 91),Z2388,Z3259⟩,⟨Z927,(R (R u100 Z1865 100) u116 116),Z2592,Z3521⟩,⟨(R u21 Z1140 21),Z2027,Z2830,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4016,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1214,(R u57 Z2067 57),Z2875⟩,⟨⟨Z402,Z4102,Z402,Z402⟩,(R u85 Z1493 85),(R u37 Z2291 37),(R u92 Z3097 92)⟩,⟨(R u79 Z755 79),(R u37 (R u1 Z1672 1) 37),(R u79 Z2426 79),Z3306⟩,⟨Z1018,(R u101 (R Z1904 u69 69) 101),Z2652,Z3642⟩⟩,⟨⟨⟨Z87,Z4035,Z87,Z87⟩,(R u121 (R u91 Z1265 91) 121),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z2910 u116 116)⟩,⟨⟨Z459,Z4131,Z459,Z459⟩,Z1518,Z2340,Z3158⟩,⟨(R u12 Z794 12),(R u100 Z1753 100),Z2482,Z3326⟩,⟨(R u85 Z1065 85),(R u101 Z1941 101),Z2768,Z3752⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4068,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u92 Z1328 92),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2937 121)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4147,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,(R (R Z1578 u15 15) u27 27),Z2369,Z3226⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1800 100),Z2560,Z3488⟩,⟨(R u85 Z1106 85),(R u101 Z1995 101),Z2802,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4086,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R u92 (R u91 Z1429 91) 92),Z2252,(R u121 Z2980 121)⟩,⟨⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z4163,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,(R u91 (R u79 Z1598 79) 91),(R Z2404 u15 15),Z3263⟩,⟨Z933,(R (R u100 Z1869 100) u116 116),Z2610,Z3545⟩,⟨(R u85 Z1157 85),(R u100 Z2042 100),Z2840,Z3983⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
