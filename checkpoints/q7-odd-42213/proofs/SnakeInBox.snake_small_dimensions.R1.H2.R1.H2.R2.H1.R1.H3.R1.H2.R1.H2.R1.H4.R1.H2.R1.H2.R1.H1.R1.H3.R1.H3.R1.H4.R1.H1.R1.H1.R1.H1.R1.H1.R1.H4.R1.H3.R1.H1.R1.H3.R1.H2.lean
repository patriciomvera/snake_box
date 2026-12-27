import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s2730340 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 57349) (lf 57349)) (lf 55528894275589) (lf 11732412989545260630046) (lf 16980484301)) (node (node (lf 92918464454789) (lf 15771877406) (lf 92918464454789) (lf 92918464454789)) (lf 1925295) (lf 6912794631) (lf 2023655)) (node (node (lf 29139004497941) (lf 15033172035) (lf 29139004497941) (lf 29139004497941)) (lf 3557187603) (lf 53331750395921) (lf 3383707)) (node (lf 981886983952621714) (lf 136902151184537) (lf 14832738461) (lf 3375425))) (node (node (node (lf 4630585349) (lf 125353990062096) (lf 4630585349) (lf 4630585349)) (lf 1026919682631049348) (lf 12819226783) (lf 17248936173)) (node (node (lf 112709673787525) (lf 98967321215016) (lf 112709673787525) (lf 112709673787525)) (lf 11611185293) (lf 14027399365) (lf 16846119099)) (node (node (lf 99516339626117) (lf 13422649416) (lf 99516339626117) (lf 99516339626117)) (lf 1387141674136010772) (lf 679955) (lf 3293461)) (node (lf 8117414157133615939732) (lf 16845856923) (lf 15504023779) (lf 3195211))) (node (node (node (lf 2617319431) (lf 126454038577176) (lf 2617319431) (lf 2617319431)) (lf 127005875298439) (lf 7121298999747529801888) (lf 811091)) (node (node (lf 927837191354310790) (lf 13087703092) (lf 927837191354310790) (lf 927837191354310790)) (lf 11745419407) (lf 1925327) (lf 140754267586798)) (node (node (lf 3691241495) (lf 15772467302) (lf 3691241495) (lf 3691241495)) (lf 1396146124410372118) (lf 2040009) (lf 3227941)) (node (lf 855771900802187414) (lf 68723570810909) (lf 131407143297191) (lf 3408225))) (node (node (node (lf 22541666164743) (lf 126454307012636) (lf 22541666164743) (lf 22541666164743)) (lf 101716168319113) (lf 55530505183301) (lf 1859763)) (node (node (lf 1204243) (lf 12214689846) (lf 1204243) (lf 1204243)) (lf 12953460911) (lf 15906611405) (lf 17249050849)) (node (lf 10805780631) (lf 101717107974297) (lf 68725987057741) (lf 3244337)) (node (lf 106113677893777) (lf 139100905906333) (lf 893035) (lf 3482023)))) (node (node (node (node (lf 9518817198302440767492) (lf 3383707) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 95119098552453) (lf 106115691372719) (lf 9298226494919463764140)) (node (node (lf 110512261111941) (lf 12080021539) (lf 110512261111941) (lf 110512261111941)) (lf 3288703013) (lf 127007083520135) (lf 3080313)) (node (node (lf 10182836929063844724740) (lf 15435874371) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 12282405043) (lf 114912858284177) (lf 3326217)) (node (lf 10478164998020038606868) (lf 9150418326558640242840) (lf 6510305311) (lf 3506497))) (node (node (node (lf 9463472261) (lf 85772107743256) (lf 9463472261) (lf 9463472261)) (lf 56628540153895) (lf 1441187619047702576) (lf 17248936113)) (node (node (lf 112711552966797) (lf 13087604776) (lf 112711552966797) (lf 112711552966797)) (lf 15906218125) (lf 647245) (lf 1711436586065690684)) (node (node (lf 6641530511650192507012) (lf 125359358771296) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 6936804533563976614036) (lf 1728709) (lf 3424537)) (node (lf 1302559) (lf 35738222026781) (lf 13134568224772871192612) (lf 3391821))) (node (node (node (lf 9597689991) (lf 138548666662936) (lf 9597689991) (lf 9597689991)) (lf 1035927981531652230) (lf 9445602264933327044768) (lf 2056437)) (node (node (lf 10035389073414974177288) (lf 126455917625396) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 16040452239) (lf 1679437) (lf 140753999085758)) (node (node (lf 87421443301511) (lf 16644923512) (lf 87421443301511) (lf 87421443301511)) (lf 105015777091751) (lf 1794139) (lf 3227943)) (node (lf 88521357631641) (lf 103916399665309) (lf 1108016365720617126) (lf 3539297))) (node (node (node (lf 40133852209157) (lf 10603487262) (lf 40133852209157) (lf 40133852209157)) (lf 828755251310133384) (lf 125907840344261) (lf 16712114405)) (node (node (lf 10134659219) (lf 12885450816) (lf 10134659219) (lf 10134659219)) (lf 11879686313) (lf 663631) (lf 3162371)) (node (lf 6789122479188201341064) (lf 136902151184567) (lf 12839366271999406604316) (lf 3424565)) (node (lf 123708011454617) (lf 9298023808194401632412) (lf 1941739) (lf 3375481)))) (node (node (node (node (lf 1204359) (lf 92368640737296) (lf 1204359) (lf 1204359)) (lf 125905424130181) (lf 12953575599) (lf 16040911055)) (node (node (lf 7379382255801213173892) (lf 1597475) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4094009381) (lf 1646665) (lf 8389615707)) (node (node (lf 10268876947) (lf 1597547) (lf 10268876947) (lf 10268876947)) (lf 12282388627) (lf 114912724066449) (lf 3293455)) (node (lf 86322065875085) (lf 4094124083) (lf 1576312652178243614) (lf 3227973))) (node (node (node (lf 10000375941) (lf 98966247473176) (lf 10000375941) (lf 10000375941)) (lf 100617059377319) (lf 106115691421873) (lf 140753462198480)) (node (node (lf 9961593105864873598982) (lf 126455112319016) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4228259887) (lf 745539) (lf 139104127525053)) (node (node (lf 30238650343447) (lf 136354475212896) (lf 30238650343447) (lf 30238650343447)) (lf 9002857884217955877012) (lf 1810581) (lf 3293467)) (node (lf 88521357615255) (lf 35738221977645) (lf 1099008066820260004) (lf 3408215))) (node (node (node (lf 11208351879) (lf 98966515908636) (lf 11208351879) (lf 11208351879)) (lf 3288670217) (lf 581699) (lf 2056439)) (node (node (lf 114908697043081) (lf 138550545711156) (lf 114908697043081) (lf 114908697043081)) (lf 35737416622097) (lf 5167947789) (lf 17249050849)) (node (lf 100615985488007) (lf 7010591510958326464662) (lf 745499) (lf 3162411)) (node (lf 88521357598865) (lf 106115557138589) (lf 6913040425) (lf 3457383))) (node (node (node (lf 40134926082057) (lf 105563719991326) (lf 40134926082057) (lf 40134926082057)) (lf 876589) (lf 15369609413) (lf 2072821)) (node (node (lf 14161207443) (lf 125357211287616) (lf 14161207443) (lf 14161207443)) (lf 106114751733905) (lf 16040714439) (lf 3252619)) (node (lf 102815008792731) (lf 106115288703145) (lf 16980353243) (lf 3408183)) (node (lf 319523) (lf 35738356244535) (lf 1941613) (lf 3506553)))) (node (node (node (node (lf 1089541) (lf 9664225296) (lf 1089541) (lf 1089541)) (lf 125906229436549) (lf 12819325087) (lf 16040714415)) (node (node (lf 9887797121270329483268) (lf 15435874339) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879686309) (lf 13490512069) (lf 16980599003)) (node (node (lf 10537345173) (lf 16913031292) (lf 10537345173) (lf 10537345173)) (lf 1387141674136125476) (lf 14027399313) (lf 3358995)) (node (lf 103914654638229) (lf 12685107355) (lf 17248821469) (lf 3424585))) (node (node (node (lf 7231862348606289805445) (lf 13087473688) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875314855) (lf 106115557171377) (lf 140753461969072)) (node (node (lf 96217938911367) (lf 138549740404776) (lf 96217938911367) (lf 96217938911367)) (lf 11879702695) (lf 1794253) (lf 9445872513899808129212)) (node (node (lf 3691192343) (lf 15772450916) (lf 3691192343) (lf 3691192343)) (lf 34638307680279) (lf 188021991850006) (lf 3522845)) (node (lf 105014032031895) (lf 68723839311917) (lf 1099008066820014244) (lf 3178845))) (node (node (node (lf 13356032135) (lf 13087506460) (lf 13356032135) (lf 13356032135)) (lf 92919941079177) (lf 1630403) (lf 2056419)) (node (node (lf 7674638247921714299016) (lf 109963377180726) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11215841098488869093392) (lf 14832771277) (lf 2105569)) (node (lf 153933305790484) (lf 9076653869361651826838) (lf 16846119067) (lf 3309867)) (node (lf 123708011454623) (lf 139101174472861) (lf 8121000009) (lf 3309933))) (node (node (node (lf 110510650499207) (lf 123155906297886) (lf 110510650499207) (lf 110510650499207)) (lf 1433773) (lf 1630279) (lf 2007221)) (node (node (lf 15944596496403) (lf 136352327729216) (lf 15944596496403) (lf 15944596496403)) (lf 7084346957107568115856) (lf 1712209) (lf 3350935)) (node (lf 120409073901723) (lf 136901614280873) (lf 15101304989) (lf 3211583)) (node (lf 29140078370853) (lf 35738356146207) (lf 13429720636300764741676) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 3441021) (lf 548869) (lf 548869)) (lf 88253503491431971867082756) (lf 106115691405495) (lf 16980484269)) (node (node (lf 110510650499205) (lf 136350046027806) (lf 110510650499205) (lf 110510650499205)) (lf 1925307) (lf 98531217785703672605851654) (lf 2023607)) (node (node (lf 29138736029701) (lf 15033983072) (lf 29138736029701) (lf 29138736029701)) (lf 3959873587) (lf 53331750363153) (lf 3178761)) (node (lf 1286173) (lf 136901614182553) (lf 16980353181) (lf 3408193))) (node (node (node (lf 1409392645) (lf 126453501706256) (lf 1409392645) (lf 1409392645)) (lf 1368103) (lf 1581121) (lf 16040960209)) (node (node (lf 95118293082253) (lf 100066832859176) (lf 95118293082253) (lf 95118293082253)) (lf 15906218149) (lf 13490495625) (lf 2072701)) (node (node (lf 10537312389) (lf 15772221512) (lf 10537312389) (lf 10537312389)) (lf 103916265447589) (lf 1794259) (lf 3326229)) (node (lf 8117414157133615939724) (lf 9224227824150620029082) (lf 1053968771944571074) (lf 3244363))) (node (node (node (lf 4764803079) (lf 10201423896) (lf 4764803079) (lf 4764803079)) (lf 819750800968704134) (lf 9445602264933595545776) (lf 679987)) (node (node (lf 26939175854089) (lf 109963242962996) (lf 26939175854089) (lf 26939175854089)) (lf 16040452263) (lf 1794243) (lf 1153058960071049406)) (node (node (lf 3691175943) (lf 136354877866086) (lf 3691175943) (lf 3691175943)) (lf 1396149973036613654) (lf 1646745) (lf 3309861)) (node (lf 855771900802187406) (lf 106115557187765) (lf 1108016365720846534) (lf 3440993))) (node (node (node (lf 40133852209159) (lf 10469859356) (lf 40133852209159) (lf 40133852209159)) (lf 6789194545579406164104) (lf 11953832472922519257092) (lf 1728691)) (node (node (lf 1543675923) (lf 15772074038) (lf 1543675923) (lf 1543675923)) (lf 11879702673) (lf 15906480269) (lf 17249050817)) (node (lf 10268893321) (lf 136901614297269) (lf 53332555702301) (lf 3309875)) (node (lf 123705863938193) (lf 7084401006900703232156) (lf 909419) (lf 3359091)))) (node (node (node (node (lf 1106053) (lf 83572547584016) (lf 1106053) (lf 1106053)) (lf 125905692598437) (lf 106115691372703) (lf 1957999)) (node (node (lf 92919001391241) (lf 12214255651) (lf 92919001391241) (lf 92919001391241)) (lf 4094042157) (lf 927851487757353094) (lf 17249018041)) (node (node (lf 10182836931262867980292) (lf 15436636262) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12550840499) (lf 15101206735) (lf 3178765)) (node (lf 10478164998020038606860) (lf 9150449853405433495704) (lf 794703) (lf 3522881))) (node (node (node (lf 10000343173) (lf 86871619387416) (lf 10000343173) (lf 10000343173)) (lf 56628540203047) (lf 175926223028284) (lf 17248919761)) (node (node (lf 918828891648401540) (lf 109962437656616) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488437388) (lf 630851) (lf 1711436586065559612)) (node (node (lf 1237015) (lf 126458870415456) (lf 1237015) (lf 1237015)) (lf 9002857885867424759972) (lf 1728661) (lf 3473689)) (node (lf 4228112411) (lf 68723839311931) (lf 130307497681061) (lf 3178833))) (node (node (node (lf 10134560903) (lf 86871887822876) (lf 10134560903) (lf 10134560903)) (lf 1384489) (lf 9445602263833815416992) (lf 2007267)) (node (node (lf 10035389090457605750796) (lf 12080472116) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 8781505959783715618958) (lf 5436448837) (lf 137455464202430)) (node (node (lf 100615985504407) (lf 16912449643) (lf 100615985504407) (lf 100615985504407)) (lf 101717107859607) (lf 761947) (lf 3309863)) (node (lf 88521357631633) (lf 139100906021045) (lf 9076870067985174806694) (lf 3391845))) (node (node (node (lf 22541666230281) (lf 92369580261406) (lf 22541666230281) (lf 22541666230281)) (lf 828759099802173576) (lf 15369576645) (lf 2040053)) (node (node (lf 10403094675) (lf 13087801408) (lf 10403094675) (lf 10403094675)) (lf 106114751766673) (lf 647239) (lf 3187075)) (node (lf 1269787) (lf 101717107875993) (lf 15101305051) (lf 3506485)) (node (lf 123708011454609) (lf 9298010295745849426076) (lf 1958123) (lf 3408249)))) (node (node (node (node (lf 1597575) (lf 98965710602256) (lf 1597575) (lf 1597575)) (lf 99517413499013) (lf 12953575583) (lf 16040911023)) (node (node (lf 1155085) (lf 13422362659) (lf 1155085) (lf 1155085)) (lf 3020201997) (lf 4899528713) (lf 8389615675)) (node (node (lf 10537312403) (lf 16643981379) (lf 10537312403) (lf 10537312403)) (lf 12550824083) (lf 15101206733) (lf 3326223)) (node (lf 103914386186381) (lf 8254890043) (lf 1843297) (lf 3211591))) (node (node (node (lf 11074117765) (lf 100065759117336) (lf 11074117765) (lf 11074117765)) (lf 96218610196615) (lf 106115691389105) (lf 140753462198448)) (node (node (lf 87420906365063) (lf 11275165736) (lf 87420906365063) (lf 87420906365063)) (lf 7449485359) (lf 12175328519692063703106) (lf 9445872513900345131228)) (node (node (lf 2080579607) (lf 138553498501216) (lf 2080579607) (lf 2080579607)) (lf 9002857885867424645268) (lf 1613973) (lf 3391773)) (node (lf 105014166282395) (lf 35738221977629) (lf 1062975421309026468) (lf 3473751))) (node (node (node (lf 13355835527) (lf 100066027552796) (lf 13355835527) (lf 13355835527)) (lf 10920688686960707141640) (lf 680003) (lf 2023651)) (node (node (lf 114910844559501) (lf 105565330604086) (lf 114910844559501) (lf 114910844559501)) (lf 35737416605737) (lf 7315628109) (lf 17249050817)) (node (lf 711652314142883974) (lf 9076653869361651925158) (lf 16846135515) (lf 3195179)) (node (lf 106113677910169) (lf 139101174472885) (lf 8121016393) (lf 3539303))) (node (node (node (lf 79791760605864921497911300) (lf 10603749406) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 876591) (lf 13758931077) (lf 16980549813)) (node (node (lf 12013756563) (lf 126456722931776) (lf 12013756563) (lf 12013756563)) (lf 12953460905) (lf 13893165199) (lf 3260675)) (node (lf 120407194837147) (lf 106115288703129) (lf 14832853149) (lf 3473719)) (node (lf 417827) (lf 35738356244511) (lf 68726792429645) (lf 3539321)))) (node (node (node (node (lf 872488965) (lf 13087408144) (lf 872488965) (lf 872488965)) (lf 810742502202318980) (lf 105015642808479) (lf 16040911055)) (node (node (lf 9887797121271134789636) (lf 1925155) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12685025453) (lf 110514274869385) (lf 16980598971)) (node (node (lf 99516071190661) (lf 123158724870216) (lf 99516071190661) (lf 99516071190661)) (lf 1387141674136125460) (lf 15101206673) (lf 3178773)) (node (lf 121508719763613) (lf 16845873339) (lf 1153045214430625952) (lf 3457353))) (node (node (node (lf 1105927) (lf 109961363914776) (lf 1105927) (lf 1105927)) (lf 127004935774343) (lf 141300197728441) (lf 140753327751344)) (node (node (lf 113810124955783) (lf 100067638165556) (lf 113810124955783) (lf 113810124955783)) (lf 12819243183) (lf 1925325) (lf 9335178535360133824700)) (node (node (lf 30238650327059) (lf 136354743648356) (lf 30238650327059) (lf 30238650327059)) (lf 34638307581975) (lf 1843401) (lf 3522847)) (node (lf 105014031999119) (lf 68723839311901) (lf 1892455) (lf 3342685))) (node (node (node (lf 7305658333200028598407) (lf 109961632350236) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 101716705222823) (lf 1728707) (lf 2056403)) (node (node (lf 7674638256168252850316) (lf 123157516910646) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751783081) (lf 15906513101) (lf 2105537)) (node (lf 1261021641035644936) (lf 9076653868811560468630) (lf 1126020867820241050) (lf 3326251)) (node (lf 88521223381137) (lf 103915996946589) (lf 8120999977) (lf 3342701))) (node (node (node (lf 92919001325703) (lf 125354929586206) (lf 92919001325703) (lf 92919001325703)) (lf 1532077) (lf 6912811079) (lf 2040055)) (node (node (lf 29138736029715) (lf 138551351017536) (lf 29138736029715) (lf 29138736029715)) (lf 1466419) (lf 53331750412305) (lf 3416479)) (node (lf 981871590655615122) (lf 136901614280857) (lf 139103322218701) (lf 3244351)) (node (lf 29139809902597) (lf 34638576148511) (lf 16980484325) (lf 3277179))))) (node (node (node (node (node (lf 155655) (lf 3506557) (lf 155655) (lf 155655)) (lf 88255274378863047984037892) (lf 106115691405471) (lf 15906480301)) (node (node (lf 92919001325701) (lf 138549069316126) (lf 92919001325701) (lf 92919001325701)) (lf 128655344124076) (lf 127007486189767) (lf 16577781943)) (node (node (lf 29139004465157) (lf 15301640259) (lf 29139004465157) (lf 29139004465157)) (lf 3691405331) (lf 12396576851988690042896) (lf 3227913)) (node (lf 10478020865789331144716) (lf 7084382990303170461848) (lf 9298167940976811278492) (lf 3440961))) (node (node (node (lf 2483134469) (lf 136349106503696) (lf 2483134469) (lf 2483134469)) (lf 30239724216359) (lf 35738356260913) (lf 16040960177)) (node (node (lf 112710479126669) (lf 105564391079976) (lf 112710479126669) (lf 112710479126669)) (lf 12684992653) (lf 14027399305) (lf 68727731888189)) (node (node (lf 12147990677) (lf 136352864600136) (lf 12147990677) (lf 12147990677)) (lf 101716973625493) (lf 1728659) (lf 3375385)) (node (lf 8117414155484147122316) (lf 1548349) (lf 1876069) (lf 3293515))) (node (node (node (lf 2617434119) (lf 15771828248) (lf 2617434119) (lf 2617434119)) (lf 1035923583082487942) (lf 9445602264933595545760) (lf 1666398938913718322)) (node (node (lf 44533509398541) (lf 123157382692916) (lf 44533509398541) (lf 44533509398541)) (lf 12819226767) (lf 1925339) (lf 140754267586750)) (node (node (lf 87421443301523) (lf 138553901154406) (lf 87421443301523) (lf 87421443301523)) (lf 11437260579116744491030) (lf 2039961) (lf 3326245)) (node (lf 855771900802154638) (lf 106115557187741) (lf 1108016365720846502) (lf 3490145))) (node (node (node (lf 13745036271621) (lf 136349911810076) (lf 13745036271621) (lf 13745036271621)) (lf 828759099802173604) (lf 11953940561512599404548) (lf 9224480056518695862450)) (node (node (lf 1812127763) (lf 136351656640566) (lf 1812127763) (lf 1812127763)) (lf 106114751766697) (lf 8707854109071898083468) (lf 17249018049)) (node (lf 10805780617) (lf 106115288719529) (lf 68725987057693) (lf 3375413)) (node (lf 123708011454621) (lf 9298023808194401697964) (lf 876643) (lf 3391859)))) (node (node (node (node (lf 1204357) (lf 85771570872336) (lf 1204357) (lf 1204357)) (lf 99517145063557) (lf 12953575607) (lf 1648378493627121710)) (node (node (lf 110512261177481) (lf 12885426211) (lf 110512261177481) (lf 110512261177481)) (lf 3288702989) (lf 1035937878814244998) (lf 1153058410315284664)) (node (node (lf 86321931657363) (lf 876611) (lf 86321931657363) (lf 86321931657363)) (lf 12148170899) (lf 14027448465) (lf 3293453)) (node (lf 10478164998020038557708) (lf 9150449853405299277976) (lf 794655) (lf 3547567))) (node (node (node (lf 11074084997) (lf 10200834072) (lf 11074084997) (lf 11074084997)) (lf 56628540137479) (lf 175926223028272) (lf 17248919729)) (node (node (lf 918828892453707908) (lf 123156577386536) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433647) (lf 745549) (lf 14020088513050138345532)) (node (node (lf 30238247673875) (lf 15033262176) (lf 30238247673875) (lf 30238247673875)) (lf 9002857885867424759956) (lf 14832787605) (lf 3490073)) (node (lf 4228112407) (lf 68723570860085) (lf 130307497435301) (lf 3293521))) (node (node (node (lf 11208302727) (lf 10469269532) (lf 11208302727) (lf 11208302727)) (lf 26940786663461) (lf 1597507) (lf 2007251)) (node (node (lf 10035389090457605750792) (lf 15772057652) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1450033) (lf 7315529805) (lf 17249050873)) (node (node (lf 100615582834823) (lf 16913358972) (lf 100615582834823) (lf 100615582834823)) (lf 105015642742935) (lf 6241869907) (lf 3457321)) (node (lf 106113677910173) (lf 139100906021021) (lf 8121016421) (lf 3424613))) (node (node (node (lf 40133852274697) (lf 98966650126366) (lf 40133852274697) (lf 40133852274697)) (lf 828759099802157192) (lf 13490495621) (lf 16712114357)) (node (node (lf 12013707411) (lf 109964048269376) (lf 12013707411) (lf 12013707411)) (lf 12953460909) (lf 14027448519) (lf 3195139)) (node (lf 10404369013426501156891) (lf 136901614297257) (lf 139103322218715) (lf 3522869)) (node (lf 8264866511433774596240) (lf 9298023808193998979228) (lf 1925347) (lf 3424633)))) (node (node (node (node (lf 1597587) (lf 100065222246416) (lf 1597587) (lf 1597587)) (lf 125906229502117) (lf 105015911309471) (lf 1958095)) (node (node (lf 24740957921293) (lf 15033172003) (lf 24740957921293) (lf 24740957921293)) (lf 7315234853) (lf 5436416009) (lf 13946297033705294348346)) (node (node (lf 12147925139) (lf 16644595832) (lf 12147925139) (lf 12147925139)) (lf 837769598330101906) (lf 14027432081) (lf 3457297)) (node (lf 121506572230797) (lf 4228341787) (lf 6510321745) (lf 3227975))) (node (node (node (lf 11074183301) (lf 105563317338136) (lf 11074183301) (lf 11074183301)) (lf 127005338443943) (lf 106115691389089) (lf 130857723101360)) (node (node (lf 96217938927759) (lf 15771959336) (lf 96217938927759) (lf 96217938927759)) (lf 4228243495) (lf 1695949) (lf 9445872513900345131196)) (node (node (lf 30238247673863) (lf 126459138850916) (lf 30238247673863) (lf 30238247673863)) (lf 1499191) (lf 1098999269451923604) (lf 3440925)) (node (lf 88521357582479) (lf 68723839311925) (lf 1099004218327990436) (lf 3490135))) (node (node (node (lf 11208417415) (lf 105563585773596) (lf 11208417415) (lf 11208417415)) (lf 97318121824421) (lf 811075) (lf 2023635)) (node (node (lf 6493974569610265067656) (lf 12214362166) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416605713) (lf 100344827939109294114897932) (lf 2105593)) (node (lf 1253401) (lf 9076653869361651925142) (lf 14832853147) (lf 3244331)) (node (lf 106113677910161) (lf 106115557073053) (lf 8121016361) (lf 3178861))) (node (node (node (lf 84122371432583) (lf 13087522846) (lf 84122371432583) (lf 84122371432583)) (lf 876603) (lf 15369543813) (lf 2007269)) (node (node (lf 7748434236364146507923) (lf 12885778496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879653521) (lf 16040714383) (lf 3293443)) (node (lf 102815008776339) (lf 136902151184565) (lf 15101305037) (lf 3506487)) (node (lf 811043) (lf 35738356211759) (lf 68726792429613) (lf 3162491)))) (node (node (node (node (lf 1409359877) (lf 109960827043856) (lf 1409359877) (lf 1409359877)) (lf 1026915284316102788) (lf 12819292335) (lf 16040911023)) (node (node (lf 86321394720901) (lf 16643981347) (lf 86321394720901) (lf 86321394720901)) (lf 15906250925) (lf 14027399367) (lf 2056411)) (node (node (lf 10268876933) (lf 125357748158536) (lf 10268876933) (lf 10268876933)) (lf 1387137825643986964) (lf 8265082710607389065360) (lf 3227925)) (node (lf 6936696433977169445004) (lf 12819325083) (lf 1859683) (lf 3490121))) (node (node (node (lf 1006706695) (lf 123155503644696) (lf 1006706695) (lf 1006706695)) (lf 100617059360903) (lf 106115557105825) (lf 1007699)) (node (node (lf 113811198828687) (lf 105565196386356) (lf 113811198828687) (lf 113811198828687)) (lf 16040468655) (lf 1695939) (lf 9445872510601273245884)) (node (node (lf 3691175955) (lf 138553766936676) (lf 3691175955) (lf 3691175955)) (lf 1396149973036711974) (lf 2040033) (lf 3178789)) (node (lf 7010483411371519295630) (lf 33538661785629) (lf 56631493189671) (lf 3211615))) (node (node (node (lf 1122313) (lf 123155772080156) (lf 1122313) (lf 1122313)) (lf 101716168335497) (lf 1859779) (lf 2056371)) (node (node (lf 7674638256168252850312) (lf 125356540198966) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702697) (lf 14832738501) (lf 17248821441)) (node (lf 153933305790472) (lf 106115288719541) (lf 1810525) (lf 3178801)) (node (lf 106113677893785) (lf 139100905971885) (lf 6778593321) (lf 3285391))) (node (node (node (lf 110512261111943) (lf 126454441230366) (lf 110512261111943) (lf 110512261111943)) (lf 1925293) (lf 4899528711) (lf 16712130791)) (node (node (lf 29139004465171) (lf 13422362691) (lf 29139004465171) (lf 29139004465171)) (lf 3691421747) (lf 53331750395977) (lf 3514795)) (node (lf 981886983952629915) (lf 106115288604825) (lf 123709890863261) (lf 3277119)) (node (lf 55528894308389) (lf 34638307647519) (lf 15906676941) (lf 3375485))))) (node (node (node (node (node (lf 548883) (lf 3539325) (lf 548883) (lf 548883)) (lf 99517413531813) (lf 12953575611) (lf 139104127590573)) (node (node (lf 110511187370117) (lf 11274616867) (lf 110511187370117) (lf 110511187370117)) (lf 1417261) (lf 113812943986823) (lf 2039929)) (node (node (lf 10182728842672787832836) (lf 15302418532) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 92484965266054652776169490) (lf 14027448521) (lf 3293449)) (node (lf 10478164980977407000588) (lf 9150449853405433594024) (lf 794715) (lf 3473729))) (node (node (node (lf 2483200005) (lf 138548129792016) (lf 2483200005) (lf 2483200005)) (lf 30239321546759) (lf 1441187619047702576) (lf 17248936145)) (node (node (lf 112711552868493) (lf 11274838056) (lf 112711552868493) (lf 112711552868493)) (lf 15906349229) (lf 936859236700815496) (lf 1711436586065690716)) (node (node (lf 12147925125) (lf 138551887888456) (lf 12147925125) (lf 12147925125)) (lf 103915996881045) (lf 1810643) (lf 3408153)) (node (lf 8117414157133615890572) (lf 35738222026805) (lf 7315693605) (lf 3342667))) (node (node (node (lf 4765048839) (lf 136349643374616) (lf 4765048839) (lf 4765048839)) (lf 1035927981128999046) (lf 9445602264933595480224) (lf 2023669)) (node (node (lf 44533509398537) (lf 125356405981236) (lf 44533509398537) (lf 44533509398537)) (lf 16040583343) (lf 1053962173398220994) (lf 140754267521214)) (node (node (lf 100615582834835) (lf 16643981419) (lf 100615582834835) (lf 100615582834835)) (lf 101717107957927) (lf 136354475868312) (lf 3211559)) (node (lf 855771350710796430) (lf 139101174472891) (lf 1108012517094375590) (lf 3514795))) (node (node (node (lf 22541666164741) (lf 138548935098396) (lf 22541666164741) (lf 22541666164741)) (lf 792726454291169416) (lf 13758963909) (lf 16980582645)) (node (node (lf 82814444134824463330082835) (lf 138550679928886) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318390276241) (lf 1695823) (lf 17248821441)) (node (lf 12416458905) (lf 106115288719513) (lf 68725718491165) (lf 3391797)) (node (lf 106113677861009) (lf 9298023808194401697948) (lf 1007723) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 9663963152) (lf 1597573) (lf 1597573)) (lf 125906229469349) (lf 106115691307167) (lf 1958119)) (node (node (lf 110512261243017) (lf 548899) (lf 110512261243017) (lf 110512261243017)) (lf 7315267629) (lf 1035941177349128326) (lf 2056315)) (node (node (lf 99516071190675) (lf 1925187) (lf 99516071190675) (lf 99516071190675)) (lf 12550856883) (lf 14027432137) (lf 3326221)) (node (lf 88521223397525) (lf 4228358203) (lf 6510207007) (lf 3178821))) (node (node (node (lf 13221568645) (lf 92369177608216) (lf 13221568645) (lf 13221568645)) (lf 88859811084653856798556166) (lf 175926223011888) (lf 15906513073)) (node (node (lf 1171471) (lf 125355600674856) (lf 1171471) (lf 1171471)) (lf 3288719399) (lf 647235) (lf 1711436585126035516)) (node (node (lf 1677910035) (lf 15772418144) (lf 1677910035) (lf 1677910035)) (lf 9002839869819446395028) (lf 1810629) (lf 3522841)) (node (lf 10551816850382935736334) (lf 68723570860061) (lf 1099008066820260036) (lf 3359063))) (node (node (node (lf 13355786375) (lf 92369446043676) (lf 13355786375) (lf 13355786375)) (lf 2751782921) (lf 565315) (lf 2007219)) (node (node (lf 10035389090457605734408) (lf 136351522422836) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 35737416622121) (lf 5436448781) (lf 2105597)) (node (node (lf 100615985488019) (lf 138555109113976) (lf 100615985488019) (lf 100615985488019)) (lf 135801968320663) (lf 8255152219) (lf 3522857)) (node (lf 123705863954589) (lf 106115557138605) (lf 6913040457) (lf 3359079))) (node (node (node (lf 40134926016521) (lf 100066161770526) (lf 40134926016521) (lf 40134926016521)) (lf 483373) (lf 125907571875973) (lf 16980549861)) (node (node (lf 10403111059) (lf 123158187999296) (lf 10403111059) (lf 10403111059)) (lf 11879686289) (lf 16040730831) (lf 3227907)) (node (lf 87421711769747) (lf 136901614297241) (lf 123709890977949) (lf 3359031)) (node (lf 303139) (lf 1564735) (lf 2056427) (lf 3449251)))) (node (node (node (node (lf 106662426886276) (lf 105562780467216) (lf 106662426886276) (lf 106662426886276)) (lf 125905692565637) (lf 12819325111) (lf 1958063)) (node (node (lf 42333143965709) (lf 15301640227) (lf 42333143965709) (lf 42333143965709)) (lf 7315365933) (lf 12101424440460528091144) (lf 2072827)) (node (node (lf 99516339658901) (lf 16912449603) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 15101206729) (lf 3522833)) (node (lf 121508719730843) (lf 12819341499) (lf 193520556802128) (lf 3342663))) (node (node (node (lf 13221798021) (lf 10201096216) (lf 13221798021) (lf 13221798021)) (lf 100616656707719) (lf 141300197744801) (lf 1153052362329948336)) (node (node (lf 113810124972175) (lf 136350717116456) (lf 113810124972175) (lf 113810124972175)) (lf 4228243471) (lf 1679555) (lf 9445872513900345000124)) (node (node (lf 1677910023) (lf 15301697636) (lf 1677910023) (lf 1677910023)) (lf 34638307680295) (lf 581655) (lf 3490077)) (node (lf 87421577519247) (lf 35738221912093) (lf 9003074083391570215076) (lf 3539287))) (node (node (node (lf 13355901063) (lf 10469531676) (lf 13355901063) (lf 13355901063)) (lf 101716168335525) (lf 1614019) (lf 2023603)) (node (node (lf 7674566190327676371080) (lf 13087719478) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416572945) (lf 14027432133) (lf 17249018049)) (node (lf 1261021641035644936) (lf 9076626847213796245654) (lf 14698569883) (lf 3260715)) (node (lf 123705863954577) (lf 139101174472877) (lf 6912811049) (lf 3244397))) (node (node (node (lf 92918464454791) (lf 109961766567966) (lf 92918464454791) (lf 92918464454791)) (lf 10994736881380318609442) (lf 8412634141899923931268) (lf 16443547829)) (node (node (lf 1220629) (lf 15772155968) (lf 1220629) (lf 1220629)) (lf 12953460881) (lf 1071971074416623758) (lf 3326211)) (node (lf 120407194820755) (lf 101716973658265) (lf 16980386013) (lf 3522871)) (node (lf 1351717) (lf 35738356211743) (lf 68726792233005) (lf 3187075)))) (node (node (node (node (lf 2483101701) (lf 123154966773776) (lf 2483101701) (lf 2483101701)) (lf 1026919682362613892) (lf 12819292319) (lf 16040714415)) (node (node (lf 95117487743109) (lf 16912449571) (lf 95117487743109) (lf 95117487743109)) (lf 12684992677) (lf 13490512009) (lf 2056379)) (node (node (lf 12147957909) (lf 126457259802696) (lf 12147957909) (lf 12147957909)) (lf 11363464594523139899412) (lf 1728595) (lf 3277077)) (node (lf 8117288054694580748428) (lf 12550824091) (lf 6913040483) (lf 3162443))) (node (node (node (lf 1543577607) (lf 125354526933016) (lf 1543577607) (lf 1543577607)) (lf 127005875364007) (lf 141300197728433) (lf 1007667)) (node (node (lf 927837190414786694) (lf 12080144436) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226791) (lf 1794255) (lf 17248936127)) (node (node (lf 30238650327047) (lf 15435915366) (lf 30238650327047) (lf 30238650327047)) (lf 1396149973036711958) (lf 1843353) (lf 3195173)) (node (lf 720663361889681550) (lf 68723570810925) (lf 13208364209366475784230) (lf 3318163))) (node (node (node (lf 13745036271623) (lf 125354795368476) (lf 13745036271623) (lf 13745036271623)) (lf 101716705222821) (lf 1613893) (lf 1859795)) (node (node (lf 7674638256168252833928) (lf 126456051843126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783057) (lf 15906480325) (lf 17249050873)) (node (lf 153933305774088) (lf 101717107974313) (lf 68725987057755) (lf 3211569)) (node (lf 123705863938201) (lf 139100905971869) (lf 8120770601) (lf 3342703))) (node (node (node (lf 84122371432581) (lf 10604077086) (lf 84122371432581) (lf 84122371432581)) (lf 1532079) (lf 6912860231) (lf 16712130743)) (node (node (lf 15944596496389) (lf 13423370312) (lf 15944596496389) (lf 15944596496389)) (lf 3959857203) (lf 44535388905489) (lf 3547567)) (node (lf 981886983818403986) (lf 136902151184553) (lf 16980353229) (lf 3350935)) (node (lf 55528894341157) (lf 11732417495893935505438) (lf 15906676909) (lf 3391869))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10aa34ac5e70d29 0x195c1ac495187ee 0x1fbc3e1435186a2 0x193c19943598e52) (w 0xc241aa43298652 0x48410683288667 0xa7c150819c92a7 0x101c208828492ab)) (q (w 0x1f2e40087ca880f 0x1ae635e86490d71 0x1eba35ec3730659 0x20243b747af9012) (w 0xcfc4acc72512af 0x1ffa4adc2fd02b2 0x257e3e0895d9002 0x16ce2d9864b0b71))) (q (q (w 0x17122dcc2c9017d 0x1b024b0c6570cc2 0xcfa4b1c6550cb6 0x259e0a0896585fa) (w 0x25a633886970d65 0xc6a4b5c1410a71 0x25be1d9896d8202 0xe0c45249718c86)) (q (w 0x17ec463497391f2 0x1944359497591a2 0x1014207828492ef 0x233c2a088c2880b) (w 0x25e62a088ec881f 0x150c492497b91f2 0x150441d497d8a8a 0x25f64be884712ff)))) (q (q (q (w 0x1f044c0c8010e65 0x26162a188c29307 0x261e34b86d30d6d 0x24c444181d911f1) (w 0x1da43f787349313 0x262e40087828e6b 0xe044b947338e66 0x1b5c36688fa931b)) (q (w 0x23c42fd8968931f 0xdf445b499191f6 0x1ada4b9c973131a 0xf4c4c3498d8d2e) (w 0x1f8c32249938cf2 0x108414247e38e02 0x265e2a1891a932b 0x1fbc3b449998a7e))) (q (q (w 0x266e36988f88ed3 0xd424cec9570ec9 0x268611c899f883e 0x268e341841f06a9) (w 0x234a4d2c54311d9 0x228a4d3c8a506d6 0x269e4d3836706fa 0x20cc41783651069)) (q (w 0x1f1c3e249a7934e 0x1d9a4d5c7891353 0x1d9c18e49ad9316 0xdfc42349af8df6) (w 0x26c64b9882f106a 0x268a4d9c6970d69 0x24e414249b58612 0xa124dbc207041e))))) (q (q (q (q (w 0x1b444c649b98466 0x26ee2e689288da3 0x1e024dec1dd1095 0x81c14249bf92ae) (w 0x270e08f88509383 0xa124e2c6570659 0xbcc22549c785ca 0x272e0e481be9393)) (q (w 0xc724e6c76f0679 0x47c45049cf85fa 0x274e2fd86b893a3 0x1cda4eac9bf0859) (w 0x83c13647378dfa 0x1a2437e87f093af 0x1efc3d246fd8f8a 0x1f1613b84b30eb2))) (q (q (w 0x17ac4ecc6170509 0x27761e383d713b7 0x277e08a830d0659 0x110a4f0c115002d) (w 0x185c31949e385e6 0x74c209844893cb 0x9dc37c875a93cf 0x1d9c40087ea8eb7)) (q (w 0x273c4f5c68913d3 0x27be341835493db 0x27c6205823706a1 0x27ce1ef86730d6d) (w 0x21aa4e1c1191385 0xdac45d49f58392 0xd8445149f79142 0xa124fbc9f706ee)))) (q (q (q (w 0x20043b349f98532 0x245648a801693f7 0x5a4fec7c70ed5 0x8c41a849ff8622) (w 0x280e20b82849403 0x1a32502c9ad085d 0xbcc1364a0786f2 0x72443c4a09841e)) (q (w 0x1fbc3f641df83be 0x1f3a506c7851417 0x17ec31847cf9012 0x284634c855a941f) (w 0x9da509c5fb0c65 0x15dc36847598eb2 0x8ec13546d18ce2 0x12244ff8356942b))) (q (q (w 0x11224ffc2390d0a 0x21d400b4a1785e6 0x28662b2818c90eb 0x10aa50dc2f304d5) (w 0x1dbc1a049bf937e 0x1da4401476f8e02 0x28763f788028ed3 0x1ffa4f0c12713c1)) (q (w 0x287e215898b9316 0x16d2510c7f70ea1 0x28843854a2388d6 0x1e62385c09904ee) (w 0x18e23ccc7c30fde 0xd2415f824304b6 0x1b021a4c67d0d92 0x1a2c1a447c38d2e)))))) (q (q (q (q (q (w 0x1a2e037880a8693 0x243aa87e70ddd 0xf2c1ee82849017 0x289632e86ca9443) (w 0x289e2cb895f0d55 0xc624e0c9c1065d 0x1b543464a2985fa 0x122c27683491457)) (q (w 0x19f422c866b0a82 0xcf21a4c5c100b2 0xf841424a2d85fa 0x28c60d38a2f879a) (w 0x3d237bc6f90ded 0xc3c33246f9861a 0x1dd43e387b49467 0x28d618782848f6b))) (q (q (w 0x11124afc95f0b2d 0xe942234a378806 0x287e50f86aa9473 0xc6c4d6c9ad0855) (w 0x13b430284c69477 0x28f622c86390c66 0x28fe31c829d0c61 0x1a32520c6310c12)) (q (w 0x1a7c1424a438cd6 0x291e4c586a8948b 0x18e2524c7b50681 0x72c42b4a4b89da) (w 0x16344364a4d9032 0x1e763e3879c949f 0x1012397c6ff0e5d 0x734225844907aa)))) (q (q (q (w 0x294e27c859694a3 0x22503c66d140d 0x2732377c6f10dde 0x19a42d746f18e02) (w 0xafc15c84428e03 0x295628e8630939b 0x18cc31c84db0c11 0x29660b881c094af)) (q (w 0x57252dc3a50d55 0x28d41aa4a5d80d6 0xc241954a5f847e 0x1d3e37f874e94c3) (w 0x125a3bbc6ff0eed 0xa123ccc5970f32 0x1bfc3b64a63846a 0x1db640582768dff))) (q (q (w 0x1e62405c5f10d4d 0xc4c33247998a06 0x1d563aa82768627 0xa123d1c7a30965) (w 0xf241424a658786 0x262c3574a6787b6 0x19741cd89c09317 0x5cc2ad49c18bde)) (q (w 0x1c9a535c69d14d3 0xcb2536c7671002 0x1f843cd4a6f853e 0x29c61ac85968f37) (w 0x16c2539c3630665 0x25640ae4a758c0e 0x1bac374800892b3 0x3c607886648dd3))))) (q (q (q (q (w 0x14e2375c7e10e99 0x4e417e874d9492 0x29162f78a449493 0x57253bc69d0d95) (w 0x1fbc3944a79826a 0xe8a53dc7850e53 0xfdc1a14a7d861e 0x2a0634b86c294ff)) (q (w 0xc72541c13310dd 0x2a1e0af8a8594da 0x125a544c2fd0681 0x2a2e29a845f88be) (w 0xd02546c1cb034d 0x16d2547c5390c86 0x190c29c4a9188ea 0x10bc53d815c9527))) (q (q (w 0x2a5e038815c952b 0x57a54cc41f0d95 0x4c43b74a9b8206 0x2a7e4df8a2c953b) (w 0x36a550c16f0341 0x18fc3554aa38146 0x1ffc553c31b154b 0x1f0437dc6fb0ece)) (q (w 0x1ffe1da8a9e8ecf 0x27f639689fd0635 0x2a7e0c489810e4d 0x36a554c2fb06a9) (w 0xc443324aab85de 0x5bc07a4aad8a4a 0x1b2a557c11301eb 0x1dac5534ab18832)))) (q (q (q (w 0x26ac2cb4805900a 0x2ace03f80d6954f 0x6fa55ac1730341 0x26b418c4ab781d6) (w 0xe841cf8664935b 0x2ace04e8ab2873f 0x2ac255cc39907c9 0xb0405f4ab18d3e)) (q (w 0x2af616b842e9577 0xd161a287b50a71 0x52c20f8a251345 0x28961e78a648f6b) (w 0xf9e1f3827b07d9 0xc6a1f6c53d1265 0xeec217499d933a 0x18e426d863294cb))) (q (q (w 0x2afe05e81c289b7 0x54a560c0b501b9 0x69a561c00d0016 0xa641944ac58146) (w 0x1ac40e4ac78896 0xf541424ac980e2 0x79422543c5878a 0x278622c89e09597)) (q (w 0x1122566c5a10b89 0x10241e24acf85c2 0x28da568c4490896 0xbb41708285078a) (w 0x1fbc3e64a3795a2 0x112c17684048f9b 0x1f843e847ef888a 0x102417682848fa3))))))) (q (q (q (q (q (q (w 0x2b46222844b0806 0x14e2569c23f06a5 0x28743f64ad58a3e 0x1fa250ec6ab0fdb) (w 0x100c1424ad78f5e 0x2b6e0b883a295b3 0x2b76341840d06a5 0x247a56fc1710341)) (q (w 0x2b8e2ef8ae18baa 0x27e2572c5fb0d69 0x13c2e349f98576 0x2ba605c81c495cf) (w 0xcaa575c02f0b69 0xcba576c64b0cc2 0x1b0a577c64b0cc2 0x1bdc00442bd857a))) (q (q (w 0x2bc601980de8def 0x372579c0b50389 0x10745014af58166 0x2bde33c832e9407) (w 0x2be633b8219065d 0x1b0c57dc2c306a5 0x2bf63418697083a 0xcba569c68515a5)) (q (w 0x1e343c54a6f94de 0x1a0c50183328f17 0x1034341833295ff 0x2c0e05b84f69603) (w 0x2bf61848afd1441 0x1122582ca450d85 0xd4a583c1d9080a 0x11a42d74b0980aa)))) (q (q (q (w 0xf1c1424b0b8bfa 0x9fc1f54b0d87ae 0x16842e143eb84f2 0x1cee3c6873a961f) (w 0x2c463448a0d0859 0x2c4e47383bb10a5 0x1b2436286171489 0x25141dd8860962b)) (q (w 0x249c1dd885a962f 0xcfc1f786c49633 0x2c5258dc63f0d1e 0x1a043078ab1132a) (w 0xf3c176844a932b 0x2c7e32c85b6963b 0x10643624b218d66 0x1b22591ca45050a))) (q (q (w 0x16e2363c6c70ca2 0x14455d45b989ea 0x123e22c848e80a3 0x122a2d1c45d0b45) (w 0x115c23b448b88b2 0x123622c848c88ef 0x29ca304c5e90c11 0xd7458046c98cfe)) (q (w 0x17e62f085f894e7 0xc1a117c1f1045d 0x113c232430783e6 0x120e228848288cb) (w 0x1832101c1ef0405 0x113c23145e38bc6 0x8160f7820488c7 0x2852306c15113e1))))) (q (q (q (q (w 0x19d451149f180fa 0x288e3378a74942b 0x2a4253ac1db1565 0x50453f4a918cea) (w 0x2ace3378b2094ff 0x28f252fc68514bd 0x19244e04a3d84fa 0x27fe22c89fe9383)) (q (w 0x2237ac6f50011 0x1bcc00446ed8dda 0x39e38c80e68013 0x9da379c75104ed) (w 0x1d5c13b47198ea6 0xc1e3b1830684ef 0x12ca3a8c79f0965 0x1e9425947538f42))) (q (q (w 0x12ce3d384b28eaf 0x191226ac7a909a9 0x1fec34a46458fca 0x1a563fa86948ec7) (w 0x1352073c80901cd 0x200432244d59002 0x1c563f087148c8b 0x1ce2396c7c70e59)) (q (w 0x1e3438b47398f1a 0x1bce3fb86f28e2f 0x1a523a8c7f70ea1 0x1fe439f46958fee) (w 0x1bb63fc86ec8e7f 0x1d4a38cc7f90e31 0x1f9c38247538ff2 0x1c763f3871c8e0b)))) (q (q (q (w 0x1d223a0c7e70e81 0x1f9c3c847498fce 0x1e463f387948f1b 0x9da004c7dd0011) (w 0x1efc38342778fba 0x1c363df870c8e0f 0x1c82388c7bf0e21 0x1efc39847218f7e)) (q (w 0x1e563df87ac8e63 0x1d5a37ac7bf0de9 0x1dfc38947578f7e 0x1d163bf87448e27) (w 0x1c8a384c77f0e11 0x1dfc38747238efe 0x12f625e80168e1f 0x5a22dc45b002d))) (q (q (w 0x224400b445788ae 0x1e7e48880168eff 0x5a226c44d002d 0x117400b445988b2) (w 0x12de25b801688bb 0x5a261c4c3002d 0x241c00b47a19152 0x1e9e47f80168f4b)) (q (w 0x5a3d4c8eb002d 0x235c00b47ad9232 0x1f1e48580168f7f 0x5a3eec839002d) (w 0x230400b47e19206 0x1f9e40d80168fcb 0x131a00bc859002d 0x3c2634015802a)))))) (q (q (q (q (q (w 0x4e00984c6801f 0xd42263c3650c19 0xed4433460d94be 0x176c48e47f58766) (w 0xbfc3b647f78bbe 0xc6c0fd876d8602 0xb410e47f98642 0x24523fdc32f14de)) (q (w 0x25240078013002a 0x5340a384569003 0xfdc0a0833e9013 0x20e634285c69037) (w 0x17fc1f448598472 0xca419785b10616 0x2246107867715de 0x22a62fe85130c61))) (q (q (w 0x882460c2a70d6d 0x8ec4f882690532 0x29bc1f4832c91af 0xcba475c65d0d3e) (w 0x27ba47fc20f061a 0x283421549039406 0x11ec46449078d12 0x183c319490b9186)) (q (w 0x25c27f84d49223 0x25e2f9856708c2 0xcba230c2fd1035 0x176443b44d5841a) (w 0x176446c44ff90f6 0x1924475456791ba 0xed41dd885091d7 0x21dc1fb88d89233)))) (q (q (q (w 0x230c2ec88c693e3 0x24f42ec892694bf 0x2c0630789609577 0x2c860a681470f41) (w 0x2544506ca0d0d11 0x51c3f24b258776 0x8d45224b27829a 0x244436185c50bfe)) (q (w 0x2ca62d086810c1e 0x2cae30782390b89 0x1122596c6830b42 0x281418c4b2f8822) (w 0xb7c1758ad8940b 0x1122175c44b088a 0xd41954ad98812 0x2cce34b86c49663))) (q (q (w 0x57a59ac12d0ddd 0xc2c56d4b3781fe 0x2cee182833e9673 0x104c4374b3d825a) (w 0xd745304b3f881a 0x2d0e321833e9683 0x1c7a5a2c69b0d6d 0x72c42a40098012)) (q (w 0x49c226471f902e 0x3e437a4b47822a 0x4c00a87a89693 0x89c1a04b4b801e) (w 0x27404180de969b 0x2d463698b32969f 0x111a57ac07915e9 0x28c06a4b538826))))) (q (q (q (q (w 0xd741aa4b558166 0x2cd609a8b3496af 0x17842f386a91295 0xffc13b877c96b3) (w 0x179c3534b5b871e 0x2d7e34986aa96bb 0x2bd448a43af875e 0x1b4c4d94b61969e)) (q (w 0xcc4184838a96c7 0x7345a94b658652 0x2d4e36d8b5296cf 0x1eaa5b4c6f30eb9) (w 0xcb23d5c5050ea2 0x2cca5b5c30906ba 0xf3c58a4b6d883e 0x1b6c1ae840d0886))) (q (q (w 0xac4157834296df 0x2d762f08b5c855f 0x2d7a5b8c28b0d5d 0x7545a94b738756) (w 0x26004810a96eb 0x1fca5bbc1cd16a5 0x1bbc3b04b798e5e 0x2dee30786388ec3)) (q (w 0x2df648b86e311d1 0x2dfe198865d0d6d 0x2e0636786db11f5 0x1b1a5bfc67316fd) (w 0xc245ab4b838c1e 0x2e1601b845696af 0x2e1e1d583f30855 0x1e9253cc06114f1)))) (q (q (q (w 0x2e2600780150026 0x1b2a5b8c28f16e1 0x23dc5a54b8b8c1e 0x2e3609883409697) (w 0xf745c7c6031365 0x143406d4b918ce6 0x1b3c4c64b93816e 0x111a5cac673131b)) (q (w 0x104c0e68b1505da 0x1f642fc4b978db6 0x2bd43d24b998eae 0x2e6e0e58519169e) (w 0x17125cec4070d85 0xb4c3ac4b9f8c1e 0x8fc2e24ba1859e 0x1b3c5c84ba38c26))) (q (q (w 0x2dbc1768b14974b 0x2dbe36d8683081a 0x10025b0c1cb16c1 0x1964365477d8efa) (w 0x2ea61dd8864974f 0x2eae39487850855 0x2eb636d84071629 0xbb417084071609)) (q (w 0x15fc4004b058db6 0x25664ac8342975f 0x136a5d8c5d11285 0x1b6c3078b050c1e) (w 0x37c0da80d89767 0x141c287880081b3 0x16140e580d6836b 0x2ed625f80b70a1a)))))))) (q (q (q (q (q (q (q (w 0x1ad25dbc69b0d69 0x2ee61428a210c06 0x17125ddc0131709 0x183c3608bbd8cb2) (w 0x19642e14bbf8daa 0x183c1a48bc18d82 0x2c525dfc6d5177e 0x2f0e1ed8a670842)) (q (w 0x287e2b283bb143d 0x26ca523ca470855 0x13c43654bc58d9a 0x2f262808596978f) (w 0x2f2e17682e10509 0x101a54eca9d0e49 0x49c00b4b919722 0x255c19f4bcd824a))) (q (q (w 0x10ac31f8bcf8f02 0x2f4e1dd8a1f17a3 0x10ba5eac3f70262 0x4545e64bd79316) (w 0x168e2f685a2979b 0x2902598cb310659 0x185c3614a418c2a 0x18042bf896897b3)) (q (w 0xb8c05a80da8c03 0x185c21086c297b7 0x494533832c97bb 0x2f8605980d497bf) (w 0xcfa5f1c5d91155 0xb625f2c13107ee 0x8ac19e4b6996d2 0x8b41a04be787ea)))) (q (q (q (w 0x1d5437a8b3517d3 0x2f8c4574beb8eb2 0x2fb62e688b097c7 0xd4a5f7c2cd04d5) (w 0x36a5f8c231083a 0x18d25f9c0dd0052 0xb542174bf58c1e 0x2fe6118835297ef)) (q (w 0x2fee42d85d910bd 0x2ff647885d911d9 0xd262e183490b89 0xed43544bff8cf6) (w 0x300e4d487f09803 0x2b22d6c5ad0a69 0xa606d80dd0052 0x1b7420383cf158d))) (q (q (w 0x2b1e3418a80815b 0x30160a281490f41 0x2b62603c5fb0d65 0x2b441e38b0d1796) (w 0x302e2ff84069813 0x3036340860f1609 0x2b9a607c5f10b65 0x17f431d4ae7809a)) (q (w 0x110c3128b629823 0x304e5408617161a 0x16416185c10489 0x30563698a808b83) (w 0x1112604c6e31811 0x22c260bcb1d080e 0x279a60cc8ab0ba6 0x2bbc2da4c1b8db6))))) (q (q (q (q (w 0x257e4af86ae983b 0x14d260fc0a301bd 0x8542d84c218a46 0x19f43464c238bfe) (w 0x309e2d085b0984b 0x2bea614c5a10e01 0x5443d04afb858e 0x4543d04c2b829e)) (q (w 0x2c243644c2d824e 0x1a32364c3090cfe 0x1541224b098dbe 0xf642c18986985f) (w 0x19f42d083489863 0x17ec4bb8b088693 0x19ec59949778cd2 0x30ce36b86c49613))) (q (q (w 0x10ba61ac2b90489 0x30de1dc8b7196e2 0xcf60f881f30679 0x1a2261cc1390a71) (w 0x114461c8ad795ae 0xdc44e44c3b88a6 0x30f64ab87e89393 0x310619f8c3f8d12)) (q (w 0x16843324c4385fa 0x9ac1788818988b 0x11da178c05d00da 0x21ca623c00d11fe) (w 0x40440d885702e6 0x4040ac481b85fa 0x23a440d81589893 0xbf419f83ef1866)))) (q (q (q (w 0x1cbc3bb81390ab2 0x11442298c390f6e 0x57403888a69897 0x88c1344c4d86f2) (w 0x2e1419782fb0e9a 0x17403888a7188e 0x31345a3866b02ba 0x114c61c87b70e5e)) (q (w 0x14d409c88fd08a2 0x19ac62588bf168e 0x311e2aa85570972 0x1132625c53d1201) (w 0x15046234c4f81d6 0x31462a28836988f 0x311e33d88d5188e 0x712629c6170d8d))) (q (q (w 0x4746274c558592 0x315e2e68908989f 0x19d448286c10c1e 0x23f262cc6470db6) (w 0x241462dc5430bb2 0x317e2c6887298bb 0x14d423a844d02ee 0x155462c8c5d189e)) (q (w 0x1a222abc5590aae 0x240262cc7e30fd2 0x244c2ab8c5d8a7e 0x30ec4894557988e) (w 0x20dc46a8c4718c3 0x19c448b45578aae 0x150c61c883698c7 0x241423588fc98cb)))))) (q (q (q (q (q (w 0x31a613b876298cf 0x10bc1fa83f10512 0x223c1d9842b0632 0x1bfc3c584b1121a) (w 0x1b3c3594c6b85fa 0x114c2288c6498db 0x31be2ec890498cb 0x282c3444c718bf6)) (q (w 0x31c463288fc9417 0x31b434487e90f5e 0x15542ac8c6318cb 0x146c2cd4559922e) (w 0x244c2ac88d498c7 0x11444b54559988e 0x30ec41b496b88a6 0x31ce46a853f18e3))) (q (q (w 0x1c2a63acc471226 0x10bc1fa80c5818a 0x62c5b98c370856 0x215c2b283bb0b2e) (w 0x26a44b5887302e6 0x1e2c39c895d0f5e 0x1fcc3f587e90fe2 0x156463a89010d12)) (q (w 0x311c489855711d2 0x12ac001890d111e 0x10ba2abc16b11aa 0x165c0c58c37018a) (w 0x243444785650776 0x2e2a062c4ab0006 0x16fc48485598d02 0x115425784510bc6)))) (q (q (q (w 0x30dc257c75b0fbe 0xfd41f7890d111e 0x25743f9878b07e2 0x1a243f487cf0fd6) (w 0xa1405a88188bc7 0x12bc487828705aa 0x7142f186a5085e 0x31442b81710392)) (q (w 0xce419d86450d1e 0x1f3c4d485390256 0x1e2c39c895d0f5e 0x1fcc3f587e90fe2) (w 0x223c22984510d12 0xfbc0b58455121a 0x28c2062c3f107ea 0x178e487809d016a))) (q (q (w 0x16e2352c6cf0d8d 0x2b5c29c45b98bc6 0x714385c12b0bc7 0x160c22686a50b72) (w 0x114c22881c902de 0x1c2a2dccc4f07de 0x612385c45308a2 0x9dc0848095076e)) (q (w 0x31ac34a87630e36 0x1ebc29c83390c8a 0x1fcc3f587e90e72 0x223c22984510d12) (w 0x11540038003121a 0xfc41fa816b0962 0x223c16a84ae812b 0x19c46324339921a))))) (q (q (q (q (w 0x186c24285c2895f 0x2523b1c6810d2b 0x245c2dc885702aa 0x15fc2574095818a) (w 0x1ada3efc90f002a 0xe642bf8a318d9e 0x1f7c226817f001e 0x20640e881c5016e)) (q (w 0x1a5c1f7890f012a 0x245c33885b90e16 0x1a5c2574095818a 0x12be2ed8904818b) (w 0x1c8404c8109030d 0x223c5d082d70e1a 0x12ac0038003121a 0xc2c186817e8007))) (q (q (w 0x229c1bb832d000f 0xecc1d488bf0006 0x3142ae858310ae 0x10ac21683a50516) (w 0x5ac3f9878b0e72 0xe3388c4f02aa 0x2661bb820f0651 0x316340860f0d81)) (q (w 0x23a404a80030d11 0x10aa001c8d50aae 0x177c47e4109876a 0x12ae2a188a7030f) (w 0x37c05b8515001d 0x206403f809d01aa 0x724166890f05ae 0x229c1bb89528b73)))) (q (q (q (w 0x215c0b7844d0b72 0x2c4421583a50776 0x1fcc3c58109117e 0x25400189170d12) (w 0x317c47488d50aae 0x114429c40039202 0x177c453409588a6 0xe29f80028b73)) (q (w 0x1132386c6150d8d 0x23fa3efc015001e 0x176c4534b8b8cee 0x313e3f88688988f) (w 0x61a62fc2a30435 0x1b9c2cd41878a86 0x279e17989e698cb 0xdf44b588730db6))) (q (q (w 0x1fa43d78187114e 0xe344800311aa 0x61e10783710651 0xcb410c830d0899) (w 0xc6384c758652 0xf5c35a400391aa 0x181c33786970d6b 0x301e33a8c068c0f)) (q (w 0x113263bc7eb0d11 0x1aba63cc0eb0246 0x168450a4c7b981e 0x28bc5ee818098fb) (w 0x243c2c186b70732 0x1a5c366867b0cce 0x9ec13f8b2298ff 0x19ec487817f02f6))))))) (q (q (q (q (q (q (w 0x1f8a0bdcc7f0d9a 0x31fe22a84530d1e 0x5ea640c69717b9 0x5ee00189130aae) (w 0xcb2641c58d1201 0x1b343624c8586f6 0x622643c3ef0cf6 0x23f239ac31b0e6a)) (q (w 0x20dc6268c898a82 0xbf445f832d190a 0x1cbc3bb8667067e 0x321409c8c50990b) (w 0x30e46284c858f6e 0x321c2298451190a 0xcb2079c0eb01e6 0x1a5c0794c8586ea))) (q (q (w 0x744045816881e7 0x2c263668b08990f 0x322e366867b1901 0x4046458a21117d) (w 0x4e4487872f02b2 0x215c0be8c390f6e 0x322e1cc845308a2 0x5bc439853d1905)) (q (w 0x3cc2a288371916 0x244c2ab88d502f6 0x40439a40f38006 0x23a20bdc2fd0782) (w 0x9ac17882cd085e 0x1746268071114e 0x1e2c1118c8902ba 0x30e43db81390e5e)))) (q (q (q (w 0x5ec45f845108a6 0x240448b856502d6 0x2a943a6473590ae 0x1ec44ae81390e6a) (w 0x159422884531872 0x1cd648b88571202 0xeec47480071909 0x22fc5a38735074a)) (q (w 0x1594335816b02f6 0x1e42b8901122e 0x1fc47e87991031 0x113c228805d010e) (w 0x1e0038c50810f 0xc0bdc5451225 0x7dc16682668e6b 0x292418c842f0446))) (q (q (w 0x290a3a6c2fd076a 0xdfc33d87998dae 0x23f42ee88a7154b 0x1a3c33d8c32968f) (w 0xbf419f864507de 0x1ddc3d8813908aa 0x11442298c390f6e 0xdd463a4c33906e)) (q (w 0x2d1c4828c33117e 0xf4461988be968f 0x1e2c3a64b47968e 0x1cbc0ae805d0dfe) (w 0x11442298c390f6e 0xae4533474d8272 0x8344a9826904da 0x22fa4a9c90f189a))))) (q (q (q (q (w 0x1c445389530e9a 0x2d1c474815d00ba 0x4e461c87b70e5e 0x1cd441b854111fa) (w 0x245c2298451089a 0x3cc0038c790cd6 0x23542ab80031226 0x5bc64188728e6b)) (q (w 0x155c46a80070e6a 0x1e07980031226 0x10b2079cbcf0855 0x19a4515455785ae) (w 0x229c48283830e6b 0x254e33d85d70b9e 0xe861d0839d0d89 0xc489853d000d))) (q (q (w 0x1e1fb842c8007 0x1a325a3c5fb0b61 0x1cbc2a088fd189a 0x114409c8c390f6e) (w 0x3144336867d08a6 0x1b0c32c8bfe9867 0xcfc1f7860f18a3 0x4e461c87b70eee)) (q (w 0x22fc17e8545106e 0x19f422984511866 0x16c2619c8d50daa 0x1b40ae4c758646) (w 0x229c1148a4898f3 0xe041bf88bf106e 0x320e229845106ea 0x30e2642c46b0b5d)))) (q (q (q (w 0x2412644c45308a2 0x19ec2e7868d0cd2 0x322e64488370706 0xe0c41b813902b9) (w 0x182c2df822304d6 0x206417a80770c72 0x114427c84950a06 0x1f443db872f08aa)) (q (w 0x20da24acc8b0f66 0xe0c47488bf0e9a 0x88c1358c8306f2 0x182c2fd85bf122e) (w 0x115422886390c76 0x1b44a988368707 0x22fa3a6c2f51032 0x9b4111820f1492))) (q (q (w 0x114c228837f05e2 0x31344eb42f180ba 0x23a40ac881b117e 0x1454286801305e2) (w 0x20dc09c806d1032 0x1743a6838312a6 0x173c4828495092e 0x1ddc397879b0fa2)) (q (w 0x229c64587b70f66 0x11442a088fd0bae 0x2354001844f121e 0xbc66258c331212) (w 0xbc21c1c2fd0635 0x8ec56642f18daa 0x242448286810c1e 0x177c2e985d9114e)))))) (q (q (q (q (q (w 0xdf4135444f91fa 0x18fc620449580f6 0x1ece32985ae8e9b 0x316240dc5d31211) (w 0x254e22a845305fa 0x113a4ebc4050881 0xbc448980030a86 0x113e2e988fc8007)) (q (w 0xbc4489800318e1 0x1cb4627400391aa 0x166a619c15d05e3 0xbcc31d4c418af2) (w 0x21cc59288569897 0x1a6c5e54c4d91d2 0x1f7e00987de989f 0x2eda506ca0d085d))) (q (q (w 0x243c3ef4bb78bf6 0x316602a82688fbf 0x30c2572c66f15c9 0x1a742ad4c318ce2) (w 0x320e27786c698e3 0x31ce639853d1225 0xcba645c3b50631 0x83c646c5b50a66)) (q (w 0x19f448485cf120a 0x281c1bc86530cae 0x19ec3464c8f8cd6 0x324e36a866b1923) (w 0x325628a80a501bd 0xbd413389551629 0x1b442b8819149a 0x3dc080887300ba)))) (q (q (q (w 0x5645f2867b02ba 0xfbc649837f11d2 0xbf4524833f0446 0x114c2288c8f117e) (w 0x1ddc09c86d50006 0x20dc64487b70e5e 0x23542a088fd0a8a 0xd26307834892ab)) (q (w 0x175c2ee8909120a 0x150447e8955114e 0x19b41ba868c92ab 0x23544aa8c609493) (w 0x31862838638949b 0x25b2644c4ef0c65 0x1b3c6404c8f85fa 0x24344478b689903))) (q (q (w 0x325e2d085ae96d3 0xb8464cc6190c65 0x23a45be8ae5161a 0xbf44a98c7f18d6) (w 0x1fcc2fd86a3121e 0x255448986890fd2 0x17644894b7d91aa 0x2df445f4c7f92aa)) (q (w 0x24242d085b1041e 0x17ec2ef85d3114e 0x25544898c7f120a 0x31fe2a188fc96fb) (w 0x19c4526883716fa 0x104c21588e896fb 0x2df442b4c9b87de 0x15fc2b887df0b06))))) (q (q (q (q (w 0x104c08488e88fbf 0xcec2df4b7d87de 0x183c47489090212 0x1b1436586db0c16) (w 0x327646a845508a2 0x165c40c850318fd 0x4ac5be81c103a2 0xc4b5809510e6)) (q (w 0x293441b8c731202 0x1ebc3f9878b0aba 0x1a243f889a90fd2 0x245c46a89551226) (w 0x79c6264c9f8fbe 0x20dc46a81db03a2 0x31364aa8913149a 0x1a3c1fa833b0671))) (q (q (w 0x1aac64d842b085e 0x215c47483af0776 0x31340e481d31032 0x1fcc3c58a4d106e) (w 0x2543e787eb12ba 0x1fa43d7896b10e6 0x23544aa89130d12 0x5a41bb85b88673)) (q (w 0x255448980490b73 0x16e240cca4d106e 0x1be440c844d010e 0xce4439812b037e) (w 0x149c47e896b012a 0x327c45f811f0a86 0xc34487e90f5e 0x20dc46a8c731202)))) (q (q (q (w 0x1f7c48b855d149a 0x1132043c9551226 0x23fc19cc07b010a 0xddc107867704da) (w 0x255462d89128b73 0x11323efca4d106e 0x2a4418582691372 0x2bbc197829b0672)) (q (w 0x83c04c85b911fe 0x47c33c87df120a 0x293441b890f06ee 0x20dc4aa89130956) (w 0x2df464e4099949a 0x25ac04a868110e6 0x1e2c3d787cf1212 0x1a3c3f987e90ba6))) (q (q (w 0x150c4a9868911fa 0x26445f8a4d106e 0x2554489891711aa 0x28bc08c81a08133) (w 0x243c0e481c10842 0x21c52688370006 0x4ac4b588730132 0x702255c8d5012a)) (q (w 0x31ac474841303a6 0x21cc09584ab10ae 0x1fa43d7896b012a 0xc4a986890fe6) (w 0x1a8c526883711aa 0x12ae4aa89130132 0xb242dcca211729 0x21c04c890f0d4a))))))))) (q (q (q (q (q (q (q (q (w 0x16e2001c003038e 0x25ac43980030842 0x22fc04388d5121e 0x244c56b80990956) (w 0x2554489870b12aa 0xd4418789f88007 0xdac134826b06ae 0x177c48488a70472)) (q (w 0x21e001890f0ba6 0xce404cc31106ad 0x177c48488a70472 0x16ba19cc0030ba6) (w 0x193432f85b518be 0x16e634289088957 0x1832326c23904d1 0x1836001890f1406))) (q (q (w 0x2ac42ff823f0509 0x19d430785af0b8a 0x16840018685121e 0x1a9662e858d10e6) (w 0x31b2043c339010d 0xce633786970bf6 0x1a9448485d318fd 0x183c3da46a582f6)) (q (w 0xc342858d10e6 0x24140bd85cd1212 0x311c489470b8d4a 0xc385836f06d6) (w 0xd42352c6a5120a 0x8e4453470b881a 0xc2e685db1212 0x1a963528c5c8f6b)))) (q (q (q (w 0x2bda3efc23906ad 0x16e40434819823e 0x171a043c0030ba6 0x2424453866113fe) (w 0x1ed42e685db06ae 0x23f4235846d120a 0xc2a28913010e 0x173463345b98d4a)) (q (w 0x1a144898909010e 0x1a9400185b90cfe 0x176c2ef8c66810f 0xdbc1b58913114e) (w 0x21e3528003010e 0x11b447e847518dd 0x1a9400180871012 0x19dc197408782f6))) (q (q (w 0x43c197417b8612 0x86a1b7c677041e 0xc4422645b98542 0x2164108835b0912) (w 0xa8c306838d04ae 0x21c2d085b50b5e 0x31a2306c0030d06 0xe4c1da83b1055a)) (q (w 0xc3c3228319050a 0x223c229890f05f6 0xc2588455121a 0xd6c12b838c8727) (w 0x7dc151839313de 0x108c04385b50b5e 0xe4e0018683062e 0x182c258c2230b7d))))) (q (q (q (q (w 0x196433086cb06b6 0xc341845508a2 0x1834484839308ab 0x164c2a3846b083e) (w 0x4ac18b84230006 0x114c29c813310e6 0x19d4043883708a2 0xc11c881a8727)) (q (w 0x73c4b788568c1b 0x13c42458053038a 0x174c48485c50b8e 0xc1ad82fb0cc2) (w 0x23f43068087106e 0xc342881a8d4b 0x20262ff85b08f6b 0x82c22789090b42))) (q (q (w 0x1a9420d8415050a 0x23f42ef88a70f6a 0x19d41c989010a76 0x1fac3438003121e) (w 0x4ac3e787f30dfe 0x1ebc29c813310e6 0x114422986890fd2 0xd6a1c9c087106e)) (q (w 0x1a1411c841f1602 0x4cc439812b0006 0x114c3f487af0a72 0x229c043883708a2) (w 0x241462b86890bb6 0x1a0c54c43938726 0x229c1af89a2889f 0x4ac09988730baa)))) (q (q (q (w 0x1a243f487af0a72 0x21c41b845308a2 0xc1c988bf0612 0x1a0c20f835a8d4b) (w 0x11340ba83a28f6b 0x8641918285148a 0x243c2d08a15042a 0x12bc001841f0612)) (q (w 0x90445385df11fa 0x27bc3da835f047e 0x22fc184812b083e 0x1a9448480030726) (w 0xe4e22984510bc6 0x178a352c35f0659 0x11441c988730266 0xe4e043883708a6))) (q (q (w 0x5ee1af820f02f5 0x4cc1a8840b10e5 0x1ebc29c860d0256 0x21c41b845308a2) (w 0x16d22f1c00306ca 0x178c3f445338a66 0x23a42ef88a70d12 0xa8c5d645e38726)) (q (w 0x19d44878a150b5e 0x1836001868308d6 0x18342d084551211 0x14e42c6812b167e) (w 0x1a243f487af0f9e 0x178c47e853b1202 0xc19a845308a2 0x21ca22ac39311d2)))))) (q (q (q (q (q (w 0x1634484812b1342 0x14ec48085cd0a72 0xd943d785d911fa 0x176c34488a70fd2) (w 0xe4c4748455120a 0xe4e001845308a2 0x2902229c08904d1 0x115636c84b50a16)) (q (w 0x299c2f1c4191671 0xbbc1718285148a 0x83c185832a8c1b 0x223e16d89c69037) (w 0x170a46ac68506a5 0x152c259490f8d02 0x1a14519495389a6 0x25ae34085c892ab))) (q (q (w 0xdc10d496f8c1e 0x16c4380829f1343 0x17ec4e986b30cb2 0xae413449b98dbe) (w 0x271e510832704da 0x2c0a4fcc5a110b1 0x543ee49ff8a12 0x28ce422800f0026)) (q (w 0x290629281150df1 0x2b1a526c0e9156d 0xe5c1424a999406 0x1adc35982a7156f) (w 0x1db63b6831a958f 0x81256bc3bf0d55 0x1bd43a08143169a 0x1aba57bc7590eaa)))) (q (q (q (w 0x27ec1df8319052a 0x11c29c4b0392ba 0x1fa43bb87af0682 0x225259cc1430fe6) (w 0x7cc6454b7d8a7a 0x94c4434c4783de 0x315e2a18892989b 0x1dfa62dc5411125)) (q (w 0x2eac0ac4c5d822a 0x3c62d180f09757 0x22642a085d71125 0x19fc3368a2a98cf) (w 0x15144164c6986c6 0x19e409384d498d7 0x31b611b877e89ab 0x13540a681470efd))) (q (q (w 0x2062637c35f0612 0x2bfa639c35f0612 0x31bc44d8c73040e 0x2de40af4c6f86be) (w 0x31fe26a877e98e7 0xc241ab8237022a 0xac1344c8b86be 0x81c5014c9b841a)) (q (w 0x326c3bf804b04d2 0x3a41af889b069a 0xd4c02a8c7e993b 0xc2464580e9193a) (w 0x173444b4c8b86be 0x9a464fc20f193b 0xd3c64d877f0096 0x1a1444c835f01d2))))) (q (q (q (q (w 0xd3e634889d1916 0x22646348c9f1139 0x280264dcc8b0d0a 0x326c1958a250812) (w 0x191c1af83091136 0x9b21a7c34f1916 0x10bc0af82cd00ba 0x1a243f9878b0e5e)) (q (w 0x2234637882d01ee 0xe94634889d069e 0xc2464586470656 0x1a1444c8c9f06be) (w 0xd3e634889d1916 0x268c0a7815118fd 0x54a63fc35f0612 0x15411c867901e2))) (q (q (w 0x10ac1f789ef06a6 0x270434487f30f16 0x5ec1af8309074a 0x227463f8683069e) (w 0x54a078cc6f18d2 0xe8c4e0c23701de 0x2bfc501828506a6 0xcb41948649040e)) (q (w 0xd7c184889b01e2 0x31bc63f8683069e 0xd7c184868317e2 0xd4c0778c6c81e3) (w 0xa1420183a30666 0x191c324820d040e 0x226c512832d0652 0x22341a7835f0612)))) (q (q (q (w 0x327444c4bf181e2 0x2fc4204823111aa 0xd3c0bd80f1111a 0x31a444e830906be) (w 0xd3e28b863481e3 0x2262566c23f1599 0x175444e4bf18baa 0x31b6078888718d2)) (q (w 0x176c44b86131599 0x227463688990d0a 0x31b6078888718d2 0x202e2d7855d1015) (w 0x1dfc14286a10029 0x16bc10c82150bfa 0x31b444d846b142a 0x12142e282410cee))) (q (q (w 0x176c44b85a10b86 0x22642ef88930d0a 0x221c634889d0baa 0x16344344c6d81e2) (w 0x1b6420f889518df 0x31b433286cb12c6 0x22642d086850c1e 0x176c44b86770baa)) (q (w 0x31a444e80f1110e 0x1ac0af40f18612 0x83c2fd8c2692c7 0x17642e988971132) (w 0x23c4e34c698ce6 0x16c44498aef15da 0x19cc44d85fb18d2 0x543bf49c7841e))))))) (q (q (q (q (q (q (w 0x221a634c00f0026 0x4e41a04c6d8bbe 0x19f42e7889898ff 0x195c6464c8b8d1a) (w 0x225c1078a430ca6 0x316c1bc86731916 0x1a3433e8c669917 0x5740388c5a8cfb)) (q (w 0x4e41a087750e5a 0x7c433e837b105a 0x19cc078888b03e6 0x111233ecc8b110e) (w 0x30fc19e4c5b83a6 0x322e61f834098cf 0x19f444e882d0272 0x7cc0f880f11116))) (q (q (w 0x183c3408a80991b 0xcf41f78bf11937 0x32341bb8887187e 0x3c4445867d113a) (w 0x17344e3889697e3 0x4e441685d5110e 0x1fcc3bb834117e2 0x3c4445867d113a)) (q (w 0x227434481f303e2 0xfbc63349c78cfa 0x22744e388991936 0x19f6078888b0cfa) (w 0x19f24e3c6891139 0x7c463f467d8d9e 0x1b5c5244bf183e6 0x221c36a8a069493)))) (q (q (q (w 0x19ec396815d00e2 0x20b409c8bf10eea 0x222c2a088930a8a 0x15942cb4c6781e2) (w 0x203c4268503191b 0x327e0b48c870392 0x2134292816f0df1 0x21403d85650efe)) (q (w 0x203c2818c9f0b2e 0x1fc44d48377190e 0x1fcc3bb83410256 0x227433e889f0d12) (w 0x7c4078888b18ce 0x20b408f8c6d03e6 0x1ddc53f886917e2 0x22740f886890fe6))) (q (q (w 0x19f6078888b18ce 0x1ddc5f885431059 0x2274344880f8fe6 0x224c078888b18ce) (w 0x1a04362467d8cfa 0x19f429f8894990f 0x327e63389c68cfb 0x19f44168c3f17e1)) (q (w 0x3c44458c67113a 0x32862ec88968cfb 0x17fc512881b0509 0x83c13285b1046a) (w 0xbcc33b85a106e2 0x17642ef8897110e 0x2234633889d1136 0x140c2cb4ca38cfa))))) (q (q (q (q (w 0x3c4407888a994b 0x3c664f8ca31126 0x203e36d860f14ad 0x206a4ebc1d313ad) (w 0x206e1b886770786 0x23fc5778aeb0efd 0x994136804d0cee 0xdc444d881b111e)) (q (w 0x23fe107867d111a 0x13447f802b18b9 0x206c447826d04ca 0x223444d8371041e) (w 0x1754443467d8cfa 0x2264633889d0cfa 0x101c567467d81e2 0x206e60b8b1d144a))) (q (q (w 0x3c444c867d1939 0x2132078cc67113a 0x3dc08c831f0782 0x3c444481ef03e6) (w 0x1714278848a863f 0x53403d81688cfb 0x214188877e91ff 0x8e447f816906ae)) (q (w 0x52c637477f8d0a 0x23fc248848d0efe 0x22644fc8ca0891b 0x14fc44a848d0ba6) (w 0x7cc0f88c8a891b 0xb341798c4c8eff 0x1d3c19e83ef0882 0x17434487f30eee)))) (q (q (q (w 0x22743bf812b02d2 0x7740f781f10a8a 0x31b444e474f911a 0x22343a7838106fa) (w 0x177c24688868703 0x1236446836703ba 0x222c24685451139 0xe941e0884d0702)) (q (w 0xc7c62b8c470632 0x3c444489fb03de 0x734637431f83e6 0x123633f87988703) (w 0x1d3e0788c471111 0x27ec3a7848d1119 0x16042b98c68891b 0x127c50d477f9136))) (q (q (w 0x2264443823910b2 0x19d444b85cd0bb6 0x286a3ccc5350c96 0x226444382390946) (w 0x11ac44b85cd0bb6 0x18442e444a38f32 0x22644438239090a 0x18ea2e4c5cd0bb6)) (q (w 0x175444382f30db6 0x11ac2d785a11132 0x17c42e488970cea 0x15743bf85070d4e) (w 0x191428f895d0946 0x3dc3a7888d03ea 0x27ec18e8101109a 0x3c444481ef03e6)))))) (q (q (q (q (q (w 0x20b4246889d1126 0x11ac29a45c9863e 0x2b9c245477f8cea 0xbcc2e2826b0c22) (w 0x221c2d0823913f2 0x17642ef8899112e 0x22342e484910ba6 0x27ec246889d0e9e)) (q (w 0x128c235880a8b93 0x174c44985cd112e 0x191c32986851132 0x227418e80f70b92) (w 0x147c4ae81ef091a 0x7d407888890c8a 0x27ec3a7888d03e6 0x1dfc2d0880a891b))) (q (q (w 0x226444b867508d6 0x177c2ea85db1126 0xc74443889d01ee 0x7bc246836506d2) (w 0x2224322851f12ba 0x22340f981f501e2 0x112a0fac9fb0e9e 0xdfc37282f30702)) (q (w 0x302c488438196fa 0xe044e3448d9652 0xe0454b88868703 0x224c2a089c68703) (w 0x213439687e90702 0x4041d2877512ae 0x4e418e83190682 0x1d3c44681f51116)))) (q (q (q (w 0x7cc0f8831f105a 0x27ec078888903de 0xe945bb8c6e83eb 0xbcc29d88950632) (w 0x3c444481ef03e6 0x7cc18c83c1109a 0x2234078888903de 0x1854630431f8e9e)) (q (w 0x17fc36d8b9c8703 0x19d423585a10b5e 0x226444b86810c1e 0x150444e85d50bb6) (w 0xc7c443874f111a 0x123218fc68f1136 0x225c4468c0d0db6 0x17643a78899110e))) (q (q (w 0x123644d85d30bbe 0x175c44b83491131 0xdfc44384a38bba 0x19ec33586d70d1a) (w 0x1724623888c8b93 0xc7c449848d113a 0x27ec0fa80f11112 0x1504251889283eb)) (q (w 0x7d43f58689113a 0x1a2444e836d110e 0x222a18fc1f50fd6 0x7cc0f8831f18fe) (w 0x271a18fc1f50ee2 0xc7c41687eb0a8a 0x7d463b431f83ea 0x19fc3358a2a891b))))) (q (q (q (q (w 0x7d43b88bf11116 0x31ac246889d063e 0xd4a0fac48d113a 0x2b9444b431f861e) (w 0xe94221448d8bb6 0x1adc2c1884c8947 0x227c3388c908b93 0xecc2e4474f83ea)) (q (w 0xe9418c45c9874a 0x21342c186970d6e 0x27ec39681590202 0x2fc409c87710eea) (w 0x3c444481ef03e6 0x1e660fa889f0ce2 0x26e42fd852f1851 0x17742eb88971132))) (q (q (w 0x224c443867101e2 0x1e64445836d0a82 0x227c3a78545105a 0x196c29a474f83ea) (w 0x227c36f874e8f33 0x26bc3b8474f83ea 0x224e1be8c5a9017 0x19c407885c91111)) (q (w 0x22564f583188b93 0x227c0f786970b92 0x22243a7889d03ea 0x2c3244bc1f301e2) (w 0x313c24648998c2e 0xe944498447110e 0x1a243f986ff0632 0x3c444481ef1136)))) (q (q (q (w 0x22340e9833d07de 0xd040a08869112e 0x7d444f81f303e2 0x227c367874f113a) (w 0x271a0f8c82d03ea 0x30fc0f8433d8e9e 0x304a0f8c74f113a 0x180c446840706ce)) (q (w 0x1a5c34189b30b92 0x227c1d286711136 0x1bfc18c882d03ea 0x7bc0f9833d0fe6) (w 0x7c444580f11112 0x7c60fa889f0d9e 0x227219ec6851599 0x2b6a246c74f13d6))) (q (q (w 0x160c51845c9861e 0xc6408083a5109a 0x7c434b848d063a 0x227c33881ef03e6) (w 0x3c6078888903ea 0x2f12043c087106d 0xd8c36441ef8cce 0x7ce369860683e3)) (q (w 0x29220fac6cf1935 0xbdc5ba448d8cf6 0x1b263408bbe8c0f 0x21a3a7c6811655) (w 0x19bc5db482d9876 0x213636f8976906f 0xdba434c5e112a5 0x1a5c475436f86ee)))))))) (q (q (q (q (q (q (q (w 0x11562608454910f 0x235a444cb811321 0x1a045d9488b8016 0x225e33c8bde911b) (w 0x2e4240dc6db1035 0x19a44dc489b8db6 0x227e3398bb8913b 0x304a46bc4b51769)) (q (w 0x19ec39a48eb8da6 0xdbe186836e8e6b 0x2232445c07d1115 0x176c49a488d8976) (w 0x23441248ff8baa 0x1f448a4953916e 0x3fc5a44977916e 0x196c2d640ff81e2))) (q (q (w 0x160c35b86b916fe 0x2eea2d6c12507be 0x18e430c8991802a 0x87423b825f0942) (w 0xcb4142803709be 0x1a6c34c82a30a6a 0x1ae42f7865b0cba 0x4941ef89f316fe)) (q (w 0x306201bc6710b06 0x1a2c41d43df95c6 0x1b64631468b9592 0x19fc1b6868c935f) (w 0x1e563ca87d89373 0x23c23ecc4df0d71 0x4bc29c49c78b9e 0x27ce23d89eb8a42)))) (q (q (q (w 0x1d82518c68316d9 0x1d8607882d916d2 0xb43fd807b08b5 0x4e40ad47fb8cc6) (w 0x2b3649c8b889493 0x1a5c567c6830cc9 0x180c1ee86b895cf 0x1ec11b826895d7)) (q (w 0x2cae6018596963b 0x14e25a4c23304d5 0x126429a4b6988f6 0xc141a04b6d93c2) (w 0x10f41364b75827a 0x8341948085087b 0x9b25bec373023e 0x10fe1068a17087e))) (q (q (w 0x98a218c43104d9 0x17ac512888f0586 0xca4218843e8587 0x47c0428b7d041a) (w 0x161429a443186e6 0x12dc2618457087f 0x198c1868c59142f 0xf441e98679065e)) (q (w 0x2dfe23b853496fb 0x24d25c4c56512bd 0x17642e989b7046a 0x26dc491881a936f) (w 0x206a4dbc3c304d6 0x58417989b71292 0x150c2a2816316fa 0x58608f83730862))))) (q (q (q (q (w 0x248c4a485d31281 0x15c13185cb111e 0x198c1618a1700aa 0x83c1978aef0cae) (w 0x19e40b1816106de 0x150c2188373023e 0xf441e183d30a8a 0x1ec21e816882c3)) (q (w 0xcbc33182c3942e 0x47c33c836f041e 0xf441e9843106e6 0xc34161443d82c2) (w 0x47c33c832f0cc6 0xf441e9843106e6 0x248c2ec89488587 0x15144dbc5431272))) (q (q (w 0x2e462e9894496fb 0x116c24ac2330929 0x2e7424a8a16973b 0x28941e883d30cf2) (w 0xf0c2188b7d111e 0x2dfa24ac11f087a 0x29040be84b90aaa 0x74c24a817d8a4a)) (q (w 0xdcc08f867902d2 0xf441e185430862 0x5f224ac43d02c2 0x1fec50b417d8cf2) (w 0x10fa3fdc11f0cf2 0x315431a443f88ee 0x136627084d908ef 0x13864068565104d)))) (q (q (q (w 0x14d426f84d708ed 0x5dc202843f09b2 0x1fec2928a4102fa 0x223c24a816500f6) (w 0x10f41618b7d144a 0xf4c1e183d102c2 0xdcc08f8679079e 0x1b2a0b0c5430862)) (q (w 0x61c4db417d8c3a 0x61e2a2811f02c2 0x27244e6816504d5 0xbcc0c382850db6) (w 0xcb4194830b040e 0xdcc08f867902c2 0x61e2ec892882c3 0xb0e0a481450fc1))) (q (q (w 0x166a218c6cd0f85 0x1a9221ec5130afa 0x2874344443f8612 0x12562108abe88ef) (w 0x2ada26ccbcf0851 0x67c0d082c5054a 0x120a162c1c11396 0x197c29a44df8f2e)) (q (w 0x4cc0ae457d8c96 0x1a9607887f88c97 0x1bb2374c0f10dd1 0x3c437b46ed81e2) (w 0x1bbe07886ee8def 0x1d6237ac0f10de9 0x3c43ad475981e2 0x1d5607887548eb7)))))) (q (q (q (q (q (w 0x1c62379c0f10de5 0x3c413b471981e2 0x1e5e07887c484ef 0x223e2c0f11741) (w 0x3c45ad400981e2 0x1fee0788b348ff3 0x1db24dbc0f117d5 0x3c457b476d81e2)) (q (w 0xb3427c863a81e3 0x272e36f89b89393 0x1d2e37a874b045d 0x1e5a4e6c6f50eb1) (w 0xd5a50bc7ab05aa 0xa6431a4a1d92c2 0x1ba43814ab78546 0x1bd43a1470380e6))) (q (q (w 0x19ec2184abf840a 0x272e33389ca8863 0x5400780130fc1 0x1bdc2594af7925e) (w 0x10bc1f887c4966b 0xf145654b5b8856 0x20cc4b3882a9597 0x2df61f7840d0826)) (q (w 0x305226ec4dd0fb1 0xb413247d99132 0x1ee42b4489984d6 0x9c55f47b98ea2) (w 0x111a55fc3190636 0x16ca5bfc2a7053a 0xd7c5304b9d842e 0x162c2c387a29743)))) (q (q (q (w 0x240c1188a349767 0xd8457c4a3586a2 0x280c3654bb58236 0x1f7e34287de976f) (w 0x2ee633c81270a69 0x2eee32c86610745 0x2efe17e8139067d 0x176c5e2c2f31169)) (q (w 0x2f7e2ef8bc4979f 0x17b42f486751909 0x2fc6027848a97d7 0x17ac2e280590b85) (w 0x17545e24c038bda 0x302e2ea8948978b 0x2952609c2291459 0x130425d85eb05ee))) (q (q (w 0x2f144a44a558bd2 0x128429e8a54978b 0x17ac37287010c62 0x12865e285ed0bd2) (w 0x24e252acbeb1245 0x19ec36144a18942 0x174445a4bc58dae 0x30bc1aa44a18942)) (q (w 0x30bc1a94c1786a6 0x24e25abc30916ae 0xbcc250493994aa 0x170c601848a8943) (w 0x17b426085eb14ab 0x17b42f58bfe9833 0x1b0a250c4a11282 0x1bdc26f4c298d02))))) (q (q (q (q (w 0x12845ef894889bf 0x2fac5e78acc97bf 0x12844a48bdf1246 0x128625d84c1098a) (w 0x12ee1a086431871 0x1fcc3f487770f5e 0x11e447181390d12 0x17142e182230472)) (q (w 0x16ba262c5eb0bda 0x19124d0c5b11342 0x1a0460a46458a42 0x1b2c20f8880979f) (w 0x22062f585ef0b1a 0x20625efc3a51419 0x2c421b0c30906c2 0x252434086cb07de))) (q (q (w 0x17b42f585ef17fe 0x206625088f7059a 0x4e45a1cb431871 0x1fa43d787f30eee) (w 0x2ffe1fa879697d7 0x24e2101c0270405 0xf8a49cc5cd0ba6 0x1b343598a070b06)) (q (w 0x17bc13e866703de 0x19ec25085e90506 0x21145df88e283df 0x255c33585451372) (w 0xfbc1da84290f02 0x17bc50386c3119a 0x23dc33d82cd0bd6 0x1b540f7894d0942)))) (q (q (q (w 0xc40d041ef9292 0x193c1a940318346 0xa0e2eb892284fb 0x12861f7812b06b5) (w 0x25022f7c7410ea9 0x16ca466c8191272 0x23340f748e384aa 0x25042a0828283df)) (q (w 0x22d446689491032 0x17a431981ef83de 0x26fc5df42838bd6 0x23363d78b689033) (w 0xc82141c6d50505 0x29ec32548f783ee 0x7f418c494d885a 0x40c07d89b6982b))) (q (q (w 0x30ee01a821a985f 0x2cd25abc35d16ad 0xbfc18c4c3f81f6 0xa0c2e98948988f) (w 0x1a042488c18989b 0x1f5260ccc4d1282 0x24e44a447d58de6 0x1a042624c4d8506)) (q (w 0xa0c4a48c4d1282 0x302e1418c0a898b 0x300c2e288810485 0x17ac60589410d02) (w 0x131445a85ed0502 0xc440a78aae8503 0xd3c49744c58a4a 0x17ac60c89230502))))))) (q (q (q (q (q (q (w 0x7be42281ef0bd2 0x1a403186ed0ebd 0x89c377428185b2 0x152c353434f8eaa) (w 0x4dc37b45e98d22 0xeb43544845825e 0x10425d48818d26 0x1d1a45ac1390086)) (q (w 0xfbc21549238e32 0x248e491822e925f 0x18da24dc49b0b65 0x133435746378a36) (w 0x15845e44aaf8b2e 0x300e2c384b29793 0x1d52605c1430ddd 0x1c6c0834c1987e2))) (q (q (w 0x1a0452a4c4d8dd2 0x13062f684c10bd6 0x10a4516824d0631 0x9363c587770dfe) (w 0x2504260854303dd 0x7be14189491272 0x211437b84810a71 0x13062a787e28507)) (q (w 0x37427980b3091d 0x1b64363454f894e 0xffa2f5c60f083e 0x1a4c35445ed8ef2) (w 0x1bb43de85909273 0x1a0c1ab459189d6 0xc1e37a83068f7b 0x25065cb83d51629)))) (q (q (q (w 0x25261d881ff0641 0x1c2a52ac3ab1271 0x10341aa470b86ce 0x17943f14b9786ce) (w 0x168448745e58bce 0x1a0c5cb47e38c1e 0x313e341835a972f 0x313c501c1ef1405)) (q (w 0x315e2fd85b298ab 0x1d52623c3ad188d 0x16da1f9c3f307f2 0x2c2358c66f0d62) (w 0x18fc35340b1856e 0x316619c88d0856f 0xdcc1944c5b918e 0xe9447b8ab298bb))) (q (q (w 0x276247bc5fb13a6 0x194c58a87c3072e 0x19bc62b85af053e 0x7bc34b8ae50bf6) (w 0x1b8437188ee93b3 0x16e601985b898c3 0x2d46341840d16a1 0x2e7e34085a1173d)) (q (w 0x318e341840d0d89 0x2cea633c6590b5d 0x2e7c4644b3b827a 0x2b42224c69918e) (w 0x2b60f7837303d2 0x101a635c2290905 0x7bc142440783de 0x10160f78404850b))))) (q (q (q (q (w 0x295a528c1ef14a1 0x7bc5174a5783de 0x299e0f78a66945f 0xf12512c1ef1449) (w 0x7bc3f743c583de 0x26560f789948fdf 0x2c1a568c1ef15a1 0x7bc5864b0783de)) (q (w 0x28860f78a20961b 0x2bf2591c1ef1645 0x7bc57f4afd83de 0x240e0f7890295ff) (w 0xbaa007c1ef001d 0x7bc00942eb83de 0x560f780148027 0x227a582c1ef1609))) (q (q (w 0x7bc5d6489f83de 0x2f0e0f78bc2975b 0x23aa44bc1ef112d 0x7bc5e548eb83de) (w 0x206e0f7881a9797 0x303244dc1ef1135 0x7bc6044c0d83de 0x28de0f78a369813)) (q (w 0x2a62563c1ef158d 0x7bc4474a9983de 0x18360f7860c911f 0x275a162c1ef0589) (w 0x7bc4c849d783de 0x203e0f7880e9323 0x2eda565c1ef1595 0x7bc5314bb783de)))) (q (q (q (w 0x1f660f787d894c7 0x252a0f7c1ef1469 0x5143d64a3596ba 0x31be00787e498db) (w 0x1d6263fc15106a1 0x183c4874c8587ea 0x3c00a87be9917 0x326e00a87ac9923)) (q (w 0x3c00a80130f8d 0x7540e6880c993b 0xbf459c471f8e3e 0x279e4f3886c993f) (w 0x307610786771839 0x1b1c5bb86170789 0x328620986db05e6 0x31be00a801318dd))) (q (q (w 0x16ca651c20b1011 0x278a653c20b0bfe 0x543d04ca99136 0x223c2244cab801e) (w 0xf4c3698ca8995b 0x26f60e989bc9953 0x112c2228403111d 0x2c344478ad8995f)) (q (w 0x2c8a56cccaf078e 0x10846294cb197ba 0xa1265aca211967 0x2bf421f4cb78842) (w 0x191c4e2443f8ce6 0xc2c4ed86ca938b 0x6c44e04afd8cba 0xa1418783a306a6)))))) (q (q (q (q (q (w 0x1aba0d8c68303de 0x18fc18c49c1876a 0x3c0098c9a9973 0x10a614484289937) (w 0x32ee1d383b10eb1 0x1aaa65ec3bb109d 0x11f429c4cbf9972 0x330e21086c69983)) (q (w 0x5f24ecc6cf13b1 0x33020bec6810842 0x27d44274cc18286 0x1b3c65a8b9493eb) (w 0x2fe65018bf8972b 0xa1265ac05f02b9 0x99c662c2dd05d2 0x33260998c48998f))) (q (q (w 0x28c665c1710509 0x333651781a70342 0x2e82667c73d0409 0xa125d0c677041e) (w 0x6c2668c41b082a 0x103422182db05ca 0x123c27886c08363 0x7be50181ee99a7)) (q (w 0x3c00a8013002d 0x23140bd892899ab 0xb160b782c499af 0x33661d881ff0631) (w 0x18ca66dc3110fbd 0x32aa66ec60f05d2 0x4c6484cab8026 0x337e20182849923)))) (q (q (q (w 0x33863ef866110b1 0x2cec671c2b5045d 0x8e446a4ce596ea 0xb160a282c499cf) (w 0x224c22582e50809 0x337e2048cde9127 0x14e266bccd711b5 0xa5418c4ce9908a)) (q (w 0x33b6285859a99d7 0xa12677c6e7146d 0x319a678ccd114b2 0x319e60385fb0cde) (w 0x33ce44c822104c9 0x33d60a8814f1229 0x288a5f8cbf104d5 0x52448a4a238416))) (q (q (w 0x184c2e24cf7828a 0xa1452285e299f3 0x2d2616e8b488bc7 0x245267dc13902b1) (w 0x1dc5aa4cfd809a 0x33fe3708c0696ab 0x3406042807b0f59 0x340e3d2814510f5)) (q (w 0x45e08b8a670651 0x281a682c6ef1765 0xa12503c67b0d9a 0xcb4194830b040e) (w 0xb9c5aa4d0794ce 0x342636b88f296ab 0x764583829f0895 0x342e30f86ca960f))))) (q (q (q (q (w 0x16ca686c2371229 0x28aa687c5fd08d2 0x185c52b4a2b8cf6 0x33e2688c3c507aa) (w 0x2fc2531c28514c6 0xc3c4b084f1198a 0x1f7e11c87df19c2 0x122a5f8c14918d9)) (q (w 0x194c2da4c6d8c36 0x26ac2174ce18c8e 0x29b40ac49ab8b2e 0x345615c82489a27) (w 0x345e0a781510f59 0xd043fcc2b50ff1 0x17e268dcbbf1a33 0x106452c47d58faa))) (q (q (w 0x106e20d835a94b3 0x26e268ec50f0c75 0x5cc0cf4d1f8cd2 0x348e334868c9a43) (w 0x112a692c3bf0ff1 0x2eca693c1dd078a 0x11fc59a4d298e92 0x8b44e6447f8902)) (q (w 0x34ae05b80dc8903 0x172a2f7c5ef0409 0xfc464245cb8916 0x18742108a80990b) (w 0x10146564a818d02 0x74c44983d7078e 0x32b603288449127 0x28e2696c01f0641)))) (q (q (q (w 0x1a5c0d84d2f87de 0x56256cc36515b2 0x28bc35b4d318266 0x7ce0f984069a67) (w 0x22ea69ac3a50641 0xc8269bc37506d2 0x18444b54d398dfe 0x34f630184069a77)) (q (w 0x86a69fca6d02b5 0x34f44d94d41853e 0x184431c4d4383ea 0x351e05c82849a8b) (w 0x183c0fa8d3d0c65 0x177449d4d49981a 0x11bc10c85b49a97 0x2644283863a88df))) (q (q (w 0x16bc34c8bcb08d2 0x176c49449918b62 0x2d1a6a7c8ad1a9b 0xc3c46a4b478cde) (w 0x354e447826a9aa3 0x2b9441b86591321 0x2f3a4c8c5fb0cde 0x2f2c4f24bcf8c3a)) (q (w 0x17ec57283c7161a 0x20fa1e3c69711fe 0x176c45049e58bb6 0x22c26abc8c71aab) (w 0x264443d4d59878e 0x101c5e74d5b90ee 0x23725e7cb0d07ae 0x2426aec8d91322)))))))))) (q (q (q (q (q (w 0x1e9a44cc8990096 0x357e00a800f0026 0x33ca56ccad91ab9 0x33ce46e83650462) (w 0x2f2a6aeca6d0641 0x18445a54837906e 0x137457286330d32 0x26842d7829f0532)) (q (w 0x19bc2fd85a10b62 0x176c2ea88f111e6 0x121469d44dd8496 0x33763018cdc8cdf) (w 0x3512531c68114c5 0x180c1424d3b8a0e 0x358620c82849a8b 0x358e301829b0c65))) (q (q (w 0x2872560c2e31581 0xae43194a1d8d0a 0x185c54c4d6599f2 0x16c21f0ca2f07c2) (w 0x32da54cc9a10532 0x19644d04cb78832 0x1840ae46b38d66 0x35a617f87969acf)) (q (w 0x106a6b5c39707c5 0x15440b6441b847e 0x154630e833c82db 0x106a30ec1f90631) (w 0x1d448a441b8d0a 0x2e416485ca9adb 0xc245da45cb817a 0x2c761b58b1c976b)))) (q (q (q (w 0x26ba2d6c6770b59 0xdc46544d6f83ae 0x11be33b846e9953 0x2eda5d1c6851745) (w 0x114426f4bb78d06 0x28261b88a0889bf 0x32ba2f1ca670bc5 0x7946774caf86ca)) (q (w 0x224e1be889299df 0x2db21f0c6cf07c1 0x1b740564b6d8cf2 0x2bf632b8afc815b) (w 0x11fa21fc35f087d 0xb042e5447f88a2 0x172e20989408583 0x33924a0c37d13cd))) (q (q (w 0x9e467949e7800a 0x33ce36d8d1099cb 0x16420d8c1b1195d 0x16b401b445188a2) (w 0x16460e58b54806f 0x172a086c10d0589 0xb6c67242c58db6 0x172e1ec8cf28b5b)) (q (w 0x29220d8c3650361 0x106444f4b5580e2 0x1ae434d8d44995f 0x129a517ca2f0d6e) (w 0x83c5a34ce5890e 0x33ce036815e968f 0x3446328865d06b5 0x33c26a2ccb3145d))))) (q (q (q (w 0x7d2579ccd115e6 0x1b3c34b8a81195e 0x27fe30d89fe9503 0x7023b7c76f0e49) (w 0xd9c6044cf182e6 0x35c602684a686cf 0x35ce0ae805d094d 0x342a661ccc30bc5)) (q (w 0x73c2cd4d0b8842 0x35de45a815c9aeb 0x22ba6bcc5db10f5 0x24aa5f6c8ff17da) (w 0x35f64568d7b8baa 0x35fe41785d51081 0x2f8a6c0c9e5105d 0x176c46e4be38fee))) (q (w 0x194c33083549b07 0x309c14f89a09b0b 0x337450149a18b42 0x298a66ec6cf03ea) (w 0x3126c3ccc5147a 0x23226c4c6970d9e 0x6c5c8c70b9a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(3,1441187618577842207),(4,19949194611137382822494212),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(20,515044718053547161499015979150),(24,8117414157133615939717),(27,140754468380829),(40,113260906021007),(67,548888),(74,22951780374),(75,126035128835749417312296977),(76,9076626847212990808211),(86,8301904131263621701780),(88,9961593115210722435078),(98,17181917415),(108,62870636590030026458628232),(115,124824616366432827151122451),(120,3456759802112509794809503356645026060241616900),(121,2398355985748178911254),(122,63475173286816934754680979),(127,14942159953224739758086),(132,1441220604597878837),(134,8117288055794293743763),(139,6789217066326187810969),(176,1008912431551160473),(182,1270046982769180699),(189,1031424932129874068),(190,137454457053343),(195,1026943868463743049),(216,77380476696671216414826648),(218,1117012568382709880),(239,725165861937872926),(247,828762948294221974),(248,1121500773102297223),(249,139103590424767),(250,16980435134),(257,10773132750418941878293),(258,10773348923201055662084),(279,10847144907794660253702),(294,1072075721353374567144484126761),(315,1806001728584532012),(318,9076901570639759335590),(320,12130544221903226470881691335905116169),(321,1012738319093416726301094592516),(322,12483674284),(343,1396146124343336982),(347,1711436585126035507),(350,9445859000898815402159),(352,74357461319985226751139983),(353,8264857501485405077600),(354,135252883529885),(373,77378373745326616365760657),(376,2302073),(387,163425616602537183589726994436),(393,75566940623001156505264275),(399,9076653871010986516646),(404,846777897163456660),(409,9076653869361651949718),(412,16980418780),(414,1071983720276615343),(418,24785562125523634241191958),(420,16711999717),(423,17613609726801645310645872814238875652),(424,855785096552431766),(428,2892057),(432,100617461989529),(435,1139516820879048857),(439,1031423831812808851),(448,140751381536944),(449,1387141674270367764),(457,991299),(463,9076897086833086128283),(464,140753998667931),(471,1711436584052023325),(482,106115557081245),(483,9445872502901805359145),(495,126457260343417),(496,139100905988253),(499,1135012671898681500),(501,1135011022027219100),(502,138555176222816),(505,14610298723676822274079),(514,106115691282591),(515,12953575596),(519,98964100153396),(525,8523220018653901873302),(532,11806208975238779478053),(536,16980582638),(542,1153045213423599773),(543,9445872477062477193364),(550,80273342496835),(551,137454926880927),(552,29017540404456435337969668),(553,7416419872882549883013),(554,138553767764175),(555,108311694327940),(556,109411205955716),(557,116008275722372),(558,124804368744580),(559,12101951365465422479368),(560,1396151622304178207),(561,1459208065542299652),(562,1459221259950268420),(567,1031448572972146821),(571,563017031751532604),(575,32040334654432609967423492),(576,17614360195764928077432756408097587204),(577,12027736546106405347334),(581,113263121064070),(582,16711688373),(583,126457663250566),(586,932341340871843994),(589,8707894637619850805385),(592,9076622340864583655447),(593,9445602264933327044669),(597,8449559153044570308740),(599,125352446287913),(600,13208620918393862373446),(601,15053020595190753755202),(603,112709740839044),(605,103374594873658707395420182),(606,113809252466820),(608,15237452008780970213426),(609,120406322233476),(610,100615985537171),(611,869295344739147911),(618,828761849185247365),(620,19647332235249081641205782),(621,140753461944496),(622,77380587372627656836644905),(623,30830486416546749686530052),(624,9297861653862831333392),(639,1026930676807442462),(665,1099004218327728277),(679,4665469252651981267735742023606408),(680,127008962437295),(683,1441187619047546897),(684,16779108542),(691,1026930678418055222),(702,124809335308436),(712,6383334645262242160775),(721,15436906723),(726,68915892971990466381512758),(729,129757741613220),(732,98967322140813),(736,131404995559591),(740,75564874335441879613825181),(741,1026926830597570717),(753,815247201609703581),(754,227056332455986),(756,208915598770267),(757,127008694001823),(758,14462535618802949144606),(759,262473513614020486333089488900),(764,1639370194458083372),(768,17181941965),(771,106115489849489),(772,1135037413527748780),(774,815248850004713617),(782,11363464594523139973161),(795,9445804952208077619345),(802,1878068121399869459),(805,153933708468232),(806,8523224525001905701000),(823,127007486189734),(830,74357461319985228361810054),(837,900803498021822473),(842,1108012517094449353),(850,51177427936563469212387987541813526534),(856,76473007717346079250292900),(857,5192923329947888922090038879420584),(858,77380587633871627314798765),(860,1153060608667254972),(862,73751596286481079238598804),(867,17181819070),(868,2040039),(872,16980385980),(884,1751936540138848260),(885,3481897),(886,1769950938648330244),(887,1787965337157812228),(888,1860020734655873062),(889,1751958533056086060),(890,1823994134176776196),(891,1842008532686258180),(892,7748447747163028619411),(893,15385147558008749203476),(894,2891897),(895,3547445),(896,1121526064957112516),(897,178283314408939000453610389508),(898,3252489),(899,3318025),(900,3350793),(901,869295344537772182),(902,17181565118),(903,3350797),(904,3318031),(905,3350799),(906,3481873),(907,3547409),(908,1769972931565568044),(910,3252501),(911,725166955476254736),(912,3318037),(913,3350805),(916,3449113),(918,3514649),(919,3547417),(920,3318043),(921,2629917),(922,16711983288),(923,3514653),(924,3547421),(925,3547423),(927,3219749),(928,3252517),(930,3350821),(932,3252519),(933,252559716987521837668862312452),(934,554009278781251606),(935,127008761110697),(936,14352044320389790793794),(937,14499618272979467206722),(938,1783483730447679532),(939,14942340130748496445506),(940,1819512527466643500),(941,1842030525603495980),(944,1176501089039917271056484411686916),(945,127008761307337),(947,13023964316573926596628),(948,3121461),(950,51177427936563469212387987540404125700),(951,1265541735216627734),(955,3547447),(958,14757679017633627095070),(959,1031445275041407124),(965,3547457),(966,3252549),(968,3252551),(970,2990417),(971,262470492037476332793191841836),(972,1130537661654139028),(973,3481929),(974,3514697),(975,80273342496875),(976,756685010740740136),(977,14610298737421724516418),(978,1026900988382969956),(979,900800198816596040),(980,864771401797632064),(981,262470492148165809933201719312),(982,1134987379439861884),(983,3383639),(985,1112523264218669252),(986,824256599485046934),(988,262472305979671133941301526556),(990,828762948696850582),(991,819735405523927094),(993,140754468913390),(994,14905446628855839596585),(995,1035908187637710950),(997,3416421),(998,3449189),(999,3383655),(1000,3481959),(1002,32947139744644019507281964),(1004,1139545958608519357),(1006,684627416702812184),(1007,8523296583146639007894),(1008,1008886589873487968),(1009,15504023750),(1010,810728206269186100),(1011,657604719426961424),(1014,3121529),(1015,9445602263833815285919),(1018,1134992872366907445),(1019,125357748330537),(1020,32038895686789422534418462),(1021,14647012062339038109700),(1023,4611978786491718869030),(1024,1117012568181407864),(1026,15790975927630359339028),(1028,1099004218327802020),(1029,1400648624526098452),(1031,9298199470020815618220),(1036,2398355985748178935833),(1037,106115221594272),(1046,8120721463),(1051,9445872502352050094257),(1052,1040455772025577638),(1058,1842008533156159492),(1062,1139547610292125880),(1068,1040455772025577641),(1076,1837528577592639554),(1082,711649014467035166),(1088,1711436585125765173),(1091,9261130317297867784340),(1092,990897479460094016),(1093,69823878703367138647023751),(1094,15503827137),(1095,106115355779241),(1096,623990997887383082222459519124),(1097,9445872482559229943961),(1098,544968543817842724),(1099,828761849185288349),(1100,4056937535863762914952321812267145),(1101,139101174489269),(1102,9335174023513095176360),(1103,9445872513896452366510),(1108,1153052361860325581),(1114,12618969092540065718279),(1120,77380587633871627382128813),(1126,1860043276456370198),(1130,8523251547150365376678),(1131,623989487800123290906336002184),(1137,8707894634869595381927),(1141,9335160520958738415800),(1147,762648444787333532176175505428),(1151,126459139006505),(1153,828762948696899734),(1155,66524816064572),(1157,1035937877538168884),(1159,130857387704518),(1160,140753327939760),(1162,1116972980930379896),(1164,810733703222796349),(1169,262474118076930293647676858374),(1175,175934678769724),(1180,1711436585125773371),(1184,77378373709289570995437598),(1188,11363649248705133256724),(1190,2398355979149498327048),(1192,1441187618913443871),(1193,9150490359409638965264),(1194,75566866777478066511241399),(1195,3383607),(1196,2287643984011888607240),(1197,2287643992258225815572),(1198,3416445),(1199,4612172460519632535612),(1200,130857387319462),(1201,1261030437329993745),(1202,1396149973036736534),(1203,1396149973036736543),(1204,140754468831452),(1205,130857387475110),(1206,11363464594523139842073),(1207,15503769766),(1208,11363568183911840456729),(1209,833250051756654632),(1210,1067452076055625780),(1211,74960817064825511073480744),(1212,136902083149888),(1213,105561169920064),(1214,8053653528),(1215,136899398795288),(1216,3416349),(1217,2892061),(1218,98966314745908),(1219,1139544860908855484),(1220,9150310206077084893214),(1221,1445724207111176252),(1222,139104597278908),(1223,141303955292224),(1224,9445872502352587006140),(1225,139102986444981),(1226,140752991912095),(1227,123155570753608),(1228,10268442696),(1229,1157564209099112512),(1230,1400652473018236948),(1231,828762947891486870),(1232,73753182900152591254454440),(1233,828762948696793238),(1234,105563384512576),(1235,833201119059836952),(1236,3514721),(1237,3579082725450198777904),(1238,2398355985748044693540),(1239,123709823385745),(1240,833231906056503320),(1241,1153060609204256956),(1242,828762948898119830),(1243,3456759802610970293228846808983953707041439748),(1244,1153058410180567209),(1245,1026943868463800416),(1246,869283249036443676),(1247,170978420703292),(1248,14020088505352482988085),(1249,84122639171612),(1250,1112492474403037332),(1251,1026926275069550656),(1252,140753326710833),(1253,139104932520105),(1254,262463237744553761983627837444),(1255,1387138925356941332),(1256,756688860037414952),(1257,1153060608197492924),(1258,170978420703280),(1259,58337607600936672474423449),(1260,16980418756),(1261,16040542380),(1262,139104261513405),(1263,1098981675520925843),(1264,109413554888838),(1265,9445602264933595545769),(1266,1026904286044692504),(1267,11438305440069153259539),(1268,3088693),(1269,188021186174995),(1270,544965795038658580),(1271,855785096552530070),(1272,7379517371482253041727),(1273,1540287702308691987),(1274,6198831172421740118044),(1275,833250047327371304),(1276,1040457421293019305),(1277,3416373),(1278,1265544484197122068),(1279,8523328117690885988497),(1280,7010591510958125162646),(1281,12819292332),(1282,2398346974700297912356),(1283,139104932503721),(1284,1031430429688012936),(1285,3448953),(1286,66524816048176),(1287,1153060608801546448),(1288,1139531666702352538),(1289,1153060608801546416),(1290,125909249630372),(1291,144294679032498808326202026140991415001134),(1292,85838345315539249942134796),(1293,869295894495019144),(1294,8781690611767021191318),(1295,4612235510912603635741),(1296,139100905971886),(1297,1139536614974136489),(1298,106115557138606),(1299,4612235510914415722556),(1300,1387141674270367780),(1301,16712106168),(1302,1396149973036736550),(1303,9445872510600199127197),(1304,140754468397215),(1305,981897982155882520),(1306,208924121587804),(1307,9445602261634724921501),(1308,9445602264932790042685),(1309,2398355985748044693524),(1310,9445804942310728138925),(1311,140753461969069),(1312,99516138307731),(1313,140754200477880),(1314,16845750444),(1315,4612235516959917588540),(1316,1261038133911388168),(1317,1153052360383717552),(1318,720663361554112654),(1319,98966650495028),(1320,9445602261634255151261),(1321,193528073035868),(1322,1711436585125814331),(1323,9445868003702573760684),(1324,842261101920100502),(1325,1711471770639220828),(1326,1261030437330010129),(1327,1026930678283837492),(1328,9002857885867559002276),(1329,1040455771220181161),(1330,1441220604597764125),(1331,103915996954781),(1332,9224362949183414722717),(1333,990912328638914717),(1334,2531609),(1335,9002839869819446468756),(1336,154487894016080),(1337,106115154485398),(1338,7674552683927042113669),(1339,135255903920318),(1340,1261038134985170951),(1341,2629913),(1342,9224227824150620070042),(1343,1396151622304055327),(1344,139103724544159),(1345,819741997224108055),(1346,1265540635704983572),(1347,1955580071587468181512),(1348,1396146124611698710),(1349,6653234531235587542521142030417928),(1350,66497856770734981748236428),(1351,12618969100788416430102),(1352,125909249327237),(1353,188021186387990),(1354,2398346971949840908296),(1355,1261048030589820950),(1356,73753182891143742128267432),(1357,1261037034399662085),(1358,10367317894894614470681),(1359,10367484533577781297172),(1360,66497856775239681491239059),(1361,62870636653085369849487502),(1362,16711688361),(1363,176478126571600),(1364,9076653869361651695667),(1365,7674624745369370738828),(1366,9224480056518695641235),(1367,114860939934220949031329852),(1368,135255903658143),(1369,77380587570812985120686244),(1370,66499000599473590939918484),(1371,130855843766437),(1372,9298023808193998979227),(1373,1135032463845720185),(1374,1441187618913329169),(1375,51177306242105847302383458256748167174),(1376,7674633752569565028488),(1377,86871620378757),(1378,66497856833787026402869393),(1379,77380587633871626241040558),(1380,900799093062967305),(1381,77379554359465331444269213),(1382,1026940575633997924),(1383,9224471039422762508466),(1384,9445602263833815474336),(1385,8523251547150365376687),(1386,188030648893462),(1387,14020088513049064284205),(1388,5192923314532313564319074377859126),(1389,75564874335441879278280861),(1390,869295895434641574),(1391,66497856896837421320347796),(1392,1035937873578754089),(1393,126457259958313),(1394,1153060609606852796),(1395,9335151503865019818162),(1396,7010550965916021211271),(1397,1153060607593193645),(1398,1022420481855627428),(1399,1022418282630906004),(1400,62870636617056572025143429),(1401,55314702647994002919571601),(1402,62871559003799854343397511),(1403,1008926177124515936),(1404,8449437547608159715461),(1405,9076874545743393079471),(1406,104465752809644),(1407,828762948898226326),(1408,15503614118),(1409,15385147558008279416877),(1410,135255903707313),(1411,77379554359465331444195487),(1412,16980582590),(1413,1099004218328064201),(1414,139101174472878),(1415,1108016365720871110),(1416,66524816064560),(1417,9297978754048064987190),(1418,140753998692524),(1419,9298194926832661831741),(1420,9298059818841827450941),(1421,11438134382452713906198),(1422,824251651548455047),(1423,9261364533069014925476),(1424,6752265019837868179496),(1425,1153056756215414943),(1426,4612230989720118878237),(1427,6752319063033396625460),(1428,9445773423160046518441),(1429,207264452149328),(1430,127008962437289),(1431,9445602261634255282336),(1432,9002857885867424759941),(1433,140754468913342),(1434,262470492037476332790507159556),(1435,1261023840260128773),(1436,1697902143186812935),(1437,170428463505427),(1438,1396149973036507155),(1439,106115690315806),(1440,9002880406064719110308),(1441,103374594873662556826968086),(1442,9445872510600199241915),(1443,1139536614974202025),(1444,828758550046113927),(1445,981897982156210240),(1446,11437229051169969717255),(1447,62871559003799854209179781),(1448,16980123831),(1449,869298093987987615),(1450,10330505474289468383252),(1451,609136019684333933426464112808),(1452,208924121587772),(1453,122113314174702019414515753),(1454,208915598762076),(1455,1711436584052031547),(1456,5030552625516973389041000359534712),(1457,1139544861982597308),(1458,5030641754480161663230886806749332),(1459,9445602263833278406813),(1460,1540287702913064982),(1461,9002880406064719110292),(1462,8117513258868225253510),(1463,12953510069),(1464,114859759342597481028878381),(1465,1711436584052072507),(1466,170427993604115),(1467,869298093987979421),(1468,3088665),(1469,140752992207024),(1470,11437850625441565941784),(1471,9445800424966601416864),(1472,17247993920),(1473,17181761726),(1474,108312969494662),(1475,1441220604597854239),(1476,4612172460518827065373),(1477,8449437547607555735699),(1478,11437229051169768464409),(1479,1153060609203863725),(1480,1135033558257049673),(1481,7637744768021773295756),(1482,139102986346655),(1483,869295345343078550),(1484,269902968788186869195566759980),(1485,564561412930539113078005571684),(1486,1062975419295572101),(1487,15504023718),(1488,1031427681043259561),(1489,127008761110703),(1490,16980025517),(1491,135255903985854),(1492,9150287690829337731133),(1493,2398355985746165415956),(1494,16510361772),(1495,9335169515515287289976),(1496,1117019159478968361),(1497,1783483733065171010),(1498,1031424932129742981),(1499,137454926880940),(1500,990907379897245829),(1501,1022421581635739802),(1502,1130538762374013094),(1503,1396149973036736537),(1504,1153056760510865606),(1505,9445840955163620401309),(1506,1126036812013772990),(1507,1126035160666005694),(1508,1585335794821341201),(1509,12953534641),(1510,99515802632220),(1511,139103724642493),(1512,4538191810197216223254),(1513,37782510824075525693349910),(1514,37782510824071675792039961),(1515,4612172457769041362992),(1516,1153058960070656175),(1517,7674633752569565028492),(1518,1153058960070533279),(1519,103911969529904),(1520,53198639737299335484866695),(1521,125357748715641),(1522,11437274089915626545177),(1523,11437445232199360462895),(1524,11437445226701466550279),(1525,1697895546586849305),(1526,126459139391609),(1527,828755251309903921),(1528,9297875169613139968124),(1529,7674638256168252850309),(1530,129757875929264),(1531,1441187618913361937),(1532,74355727132375419448557737),(1533,1026930676673224732),(1534,1026930679089143872),(1535,17614096554156082120668585983862038572),(1536,14020088513050138124341),(1537,15053020599039044452418),(1538,6198822165229935296552),(1539,1153060609606852828),(1540,1139516820946346144),(1541,14647012062338903851012),(1542,15503728817),(1543,125907236061293),(1544,1153047412648550576),(1545,11437445230550093045801),(1546,11363649245956354228265),(1547,609136019573626447386241253544),(1548,119687567144360528807575596),(1549,869295894964723865),(1550,8449491592453157101716),(1551,62870636653085369849487496),(1552,1098999270055903380),(1553,1099004218327867565),(1554,1153058410180960440),(1555,1099008066954502308),(1556,1153058959534121150),(1557,6752265023136403062824),(1558,815243901531111464),(1559,3456759802610970293228846919682433648594984981),(1560,16980123805),(1561,66522131382280),(1562,1035925232349929606),(1563,14020966716625669070893),(1564,1540276157235519513),(1565,810742502202318997),(1566,3088695),(1567,17614096554156082120614521895129235460),(1568,1153045213624926365),(1569,544969643463712790),(1570,75566940623003906559590578),(1571,1387177408666705956),(1572,1261037034668236822),(1573,1153051260939149481),(1574,19948309149407446254534660),(1575,855784546461073558),(1576,9445854497302409699518),(1577,17181425839),(1578,824256599887757462),(1579,139103590449316),(1580,1031445273027510324),(1581,990890882390327348),(1582,7121289988698641997972),(1583,1067452079008948356),(1584,141304223498304),(1585,140754267152567),(1586,1013430876397641888),(1587,1153060608197492932),(1588,810739199237718068),(1589,807160482324201356930176049158),(1590,1076487317957959814),(1591,981897982156111924),(1592,120960977617050),(1593,207259619721224),(1594,73753182891143742732312757),(1595,3407993),(1596,1261048029516054545),(1597,114856402354971225879183420),(1598,127008962584740),(1599,7010591510957521100935),(1600,139104731127967),(1601,140751515803838),(1602,14905446628856175190060),(1603,140754267463870),(1604,1153051261006373040),(1605,15503999174),(1606,1585335794821365789),(1607,11363464595622852796441),(1608,981897982156128310),(1609,2039992),(1610,7563957791726800871560),(1611,1099008066954502340),(1612,1153051260871901359),(1613,1135026966690889852),(1614,1035947774888738918),(1615,1697902143186837511),(1616,106114214781085),(1617,1099004218327802025),(1618,1585320401322975249),(1619,125907236135081),(1620,139101174407337),(1621,981897982156013608),(1622,15089733903615258664969),(1623,77380587633842486565519519),(1624,1153058960070508703),(1625,17181302943),(1626,1261021641035620359),(1627,12819202207),(1628,1387176309222187044),(1629,14905446628856040955950),(1630,6198808639032118452264),(1631,114859316620739711664037924),(1632,1540276157436846087),(1633,9445804921967950946461),(1634,12483698857),(1635,837762450564874376),(1636,1261037034802487321),(1637,783720903834050715),(1638,626464157218668824716580651153),(1639,14315123785353289572356),(1640,105015642783903),(1641,9445859000901499936902),(1642,981897982155915292),(1643,67706081564503874487107636),(1644,11363649248705133297709),(1645,8523224525001905586323),(1646,139103724560553),(1647,106115691372716),(1648,135805055565988),(1649,10847144917140509089798),(1650,7674777890300112208007),(1651,8523251547150365376681),(1652,123625282997875907227754500),(1653,11363685274753373192237),(1654,1153045214430617760),(1655,1013416031379972253),(1656,8080529676185585819798),(1657,1261048029516038161),(1658,9150409306713055330424),(1659,9150301217023463555192),(1660,1108012517094187174),(1661,153935319080980),(1662,9150337241971252297848),(1663,1139548160047980764),(1664,9297920205609078169724),(1665,68914417101837637952241694),(1666,32040113230447829554610180),(1667,73751264213558706180432020),(1668,1157562008867749952),(1669,1126035160665809055),(1670,74960153085638142573183096),(1671,125907840344228),(1672,1130507972356915350),(1673,169876224393236),(1674,1035927981732978822),(1675,9297983259302731743356),(1676,51509734930558845013025570053903597590),(1677,421967748551133104773085811962240074719254),(1678,1153051260737888432),(1679,1153058409173934249),(1680,66499000473372251483439244),(1681,1153058410315161784),(1682,309517048717031858147919454238),(1683,77378373727307819205763225),(1684,1328620170700750914),(1685,62871780364728738858016904),(1686,11363464594521126412293),(1687,9445602257235134111805),(1688,153933708468244),(1689,77380587633871626240901277),(1690,1387212592636002324),(1691,1121502422502916148),(1692,1950091627557322772),(1693,1153048512093036720),(1694,139104127295679),(1695,1391626030229389320),(1696,851279296895164548),(1697,9445872510600937480380),(1698,9445872510600199004317),(1699,837764099362381959),(1700,140754468790465),(1701,1117018059967111209),(1702,1026943868463743017),(1703,1026943871618064480),(1704,8523251548799699968166),(1705,7121280983148990349448),(1706,810740300024422452),(1707,1026919682362253364),(1708,77380587543771592656887910),(1709,633901771793495302093614415902),(1710,1265544484197007380),(1711,981897982156275784),(1712,105015038804127),(1713,1153060608801218733),(1714,77380329325407001470845103),(1715,1261030437330010119),(1716,2150158270771006118239079124811820),(1717,7084410015749225414812),(1718,74959046177398833338679416),(1719,123709823377553),(1720,7674750867053080797319),(1721,84632482123891095309066262),(1722,9445746396615687790749),(1723,103374595819414628270784519),(1724,1026907584579575838),(1725,1035951067718484009),(1726,1035951070872805472),(1727,1035920283473485848),(1728,1026913084218744856),(1729,1026920778719215657),(1730,1022421581367271574),(1731,633897239723795466613968814249),(1732,2072807),(1733,1035953270701367348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730340,get4 s2730340 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730340 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21824ddc9bb1255 0x2de40ac4d8d87c2 0x17344204b798d12 0x173442f4d8f907e) (w 0x28845a282849b23 0x173448f46738ce6 0x174c49a4b458bb2 0x11725a2cb45123a)) (q (w 0x364e0098015001e 0x2354330830f14c5 0x24c26cac2391406 0x12840ac4d978a82) (w 0x1ac41244a18856 0x366e29e891a9b33 0x2a1e03881fd150d 0x4bc6cecd130639))) (q (q (w 0x149407a4d9f8602 0xc84100876c81eb 0x14f445649499292 0x15c42bf8caa9b43) (w 0x36962068b329b47 0x24921acc35902b1 0x14ec4984da78a76 0x1a5c46089689b53)) (q (w 0xfbc55448c18ce2 0x137a4b4c42b0636 0x2dc0e244df89d6 0x9de13b877c9553) (w 0xa123bec571175d 0x16344374baf8576 0x15c42bf8cd49b57 0x12826d6c58319ab)))) (q (q (q (w 0x2de2250c31b05f6 0x107c4384daf8256 0x12826d8c58d1666 0x116442c44a18766) (w 0xedc3ac485988ba 0xb4421643a98752 0x36ce29d883a876f 0x1c626dac2ff0635)) (q (w 0x1d2c3a385210bca 0x22d4148838f045e 0x29241c182b5003e 0x1bfc3d78bbf0682) (w 0x1fcc3f487770e5e 0xc17e89ed0d12 0x2a82117c139066a 0xa242174aa18226))) (q (q (w 0x20626dbc3b10642 0x2f3c6a14db987ee 0x350e2648796979f 0x34aa6ddc5831319) (w 0x160c6994d2b811a 0x5422b4d338ce2 0x36f623a84710026 0x246a6dfc45b0a69)) (q (w 0x164c2a34dc18bbe 0x359e09b8d669b87 0x37163a5804102b9 0xbf40fe81f901e1) (w 0x1d2a078c3350006 0x11e456a4dc7916a 0x327c15a874a95ab 0x2a0e09c8a82993f))))) (q (q (q (q (w 0x23126e4c57f18dd 0x15c46e44dcb8b1a 0x31360438c4c9b93 0x336a666c1cb1999) (w 0x23c266dc36b028e 0x2cc06b4dcd8bb6 0x2d360a18b4c81af 0x36926e7c2fd1829)) (q (w 0xef43fc4da58d06 0x255c1c18bbf0682 0x564393872513f6 0x3746080813905fa) (w 0xe0c1d2858d1ab5 0x1c9c2e685d313f6 0xcd4541810102b2 0x56453683829507))) (q (q (w 0x335430a86329ab7 0x2a0c6c883390bf6 0x21f26e9c2f31862 0x374c4274dd58b1a) (w 0xf1c6188dd51506 0x2b942e68936878f 0x356c6e883a5127e 0x110a6e8c1390202)) (q (w 0x213a69ecb631a7a 0x27743634dd38baa 0x1c343388da3130e 0x5e41f149dd8826) (w 0x15c42ad88c10d6e 0x1c343628b4b0caa 0x18046598d330ce2 0x284c2d643e38d2e)))) (q (q (q (w 0x174c56c8b0d0c2e 0x16b618b82f30b9a 0x16b42ea8da51145 0x284e2ea88a28b5b) (w 0x56256cccb31619 0x369608089fd93fa 0x24ea6ebc2fd0272 0x17ec4d04dd98ba2)) (q (w 0x195433183529343 0x2c342038c529bb7 0x2a0c2d64ddd87ae 0xbcc1c08c9d1466) (w 0x15fc2b885930a8e 0x2a0e3388ddd130e 0x2d126efc2f31a79 0x3774541854315ca))) (q (q (w 0xf1c2d64a838d2e 0xf1e61888611052 0xf1c1be8ddd1bbd 0x7b21e3c6711506) (w 0xe2469e844505ee 0x180c2038b330d06 0xc5c3388ddd16c6 0x7b61e385931862)) (q (w 0xf1c0f6854307bd 0x32720f6c671179e 0x2b644c385710baa 0x1c34300867113ba) (w 0x374451943c78826 0x6c42b88cd51922 0x19c44498ad9130e 0x6a461886970846)))))) (q (q (q (q (q (w 0xf1c209870d0c02 0xf1e2ec88f08363 0x362a2d6c5d71141 0x377434b8ae5179e) (w 0x32a45f648938ce2 0x1a5c5728bcf1126 0x21c2449c6711bba 0x173447849878b1a)) (q (w 0x2b6609c8a5c9507 0x2d2c5b1c4190e19 0x1b44924bcf913e 0x101c3ec4ca9904a) (w 0x4e441547d987ae 0x18542184cd58282 0x14d407683149a7b 0xda43464dd18cca))) (q (q (w 0x35766ae815e9bbb 0x36926efc3b30202 0x36f26d2c2fd0766 0x37866038c670d32) (w 0x22ba6f1c545105d 0x1b2448f4de58b9e 0x37a64d08d7c9bcf 0x19c429a80f711ed)) (q (w 0x185434187c291ef 0x37b6038864a9bd7 0x1c3235ec11f0d79 0x4e46ad4def8826) (w 0x15c42bf8af69be3 0xa126facde11be7 0x1a6c5118cc51932 0x1b1a34dc5fb0cb2)))) (q (q (q (w 0x188c2cd4a238822 0x20fc2ec883a9933 0x37826fcc53f1bef 0x187c511469b8d36) (w 0x37ee07481289447 0x2c324cec99d177d 0x2a145aa4dfd8462 0x2d560fe8dde950b)) (q (w 0x274c44e865918e9 0x21362fd8c07109a 0x2d0a44ec5d11155 0x25ac4ab87af08f2) (w 0x25640ae82230e4a 0x2bac3394b438272 0x22b44ee81ec8ce7 0x32cc6b04aeb8d0e))) (q (q (w 0x160c4304c758e1a 0x30541d283b30d6e 0x1a5c06286711162 0x30540628934982b) (w 0x327260ac69705fa 0x32cc2b8889f16c6 0x180434b88c9172a 0xd9e0f38366913f)) (q (w 0xa25b1c7570f89 0x2d6a6b0c27905c6 0x158c2cb4dff8752 0xb3c216456389fa) (w 0x224a6ffcdff07ea 0x229434389dd03da 0x6c60d881ec93bb 0x261a0f6c5db13b9))))) (q (q (q (q (w 0x2f3a4c9c993172a 0x264c4c385711966 0xc5c44986010d2e 0x277605b80289327) (w 0x1a1c4498d490361 0x20fa5e7c8f10363 0x7b45e74e018a86 0x173460a41ed9a9e)) (q (w 0x2f3e34487f30dfe 0x28c4701c58d10d5 0x28c44294e059146 0x176c7024e078b06) (w 0x32ba5e7c1ed179e 0x32be34b870d1966 0x21ac6578da31729 0x2f3c2c685db1142))) (q (q (w 0xfbc0fa8bec979f 0x1fcc3c583b30856 0x30520fac1ed0d12 0x1adc1f088dd0baa) (w 0x19c40fa885f0b06 0x1bfc34b8bcf115e 0x7b60f686890fe6 0x2e540fac58d10f5)) (q (w 0x2b3465781f4982b 0x231c60acc150ae2 0x7b65e7860103da 0x353a5e7c46d1771) (w 0x2bac44941ed83da 0xf4c3594893914a 0x35621ebc9d307ae 0x264c26e85d51a92)))) (q (q (q (w 0x36c152802889bb 0xf5e2fd83d68053 0xf7a26ec4dd1125 0x1fcc37f88f708d6) (w 0x19c418b86891342 0x1ace4e98c070cb6 0x19c455983270a69 0x18646b283de864f)) (q (w 0x19cc193846b1b7a 0x19442fd88a11127 0x301c34c865b0cb2 0x232247bc6b313a6) (w 0x274c33889a10baa 0x1a6444988f70d66 0x274c32886590cb6 0x165a359c5fb180e))) (q (q (w 0x224e1d2842f1392 0x26a43f9878b0bf6 0x1acc2ae86890fe2 0x1ace2fd86711366) (w 0x3c00a845d0b5d 0x17ec3388dbd0026 0x7b435984dc91ef 0xb8e171828489bb)) (q (w 0x137433883171bd1 0x11ac6e046b383da 0x196c35988c5064e 0x22b40f685fb180e) (w 0x141c48d46b389ba 0x1864318c5df0c62 0x1acc6f98de91442 0x22b40f685fb0ce2))))))) (q (q (q (q (q (q (w 0x184431846b389ba 0x274c6f988ad1afa 0x7b42fd84dd0d66 0x1376209886a83db) (w 0x36f400a845d0d61 0x15fc2b88013001e 0x1ac62f885ae8c63 0x7b2359c11f0a69)) (q (w 0x1e820f6c5930d9e 0x264e0e58b4f15ea 0x2cda4d0c0671089 0x19c54d49c980ce) (w 0x2ace05a8d6093a7 0x32aa575c5430fed 0x35ca284c5110a12 0x151a288c4790a6e))) (q (q (w 0x1a0c59945378d0e 0x160c5174b3790de 0x21bc59b884b083a 0x312a517c6cf0ce2) (w 0x4f46054b378dc6 0x302e02086ee980f 0x26cc6b5852f194d 0x2e04438858307c6)) (q (w 0x7b433886a31112 0x17ec18b85a50b1a 0x2e061f8871887c7 0x3122625c54310ed) (w 0x3ec37b4c498272 0x1b3c6a24caf8206 0x352623584a69a8b 0xd7c1ee8bf91441)))) (q (q (q (w 0x153a1eec6830612 0x1b4c0d8454f88d6 0x1b4e6c488408363 0x23cc2e683e311e1) (w 0xf8e6c481b1117a 0x16ec5fcc5431689 0x2b942ae88929a9f 0x1b3c34b85fb0672)) (q (w 0x1fc44d487f30f16 0xf8c3448d4f1127 0x363c44986889ab3 0x35662dd83e31ab2) (w 0xf8c344889317f1 0x1b4c34b86cf018a 0x34cc42f4d599ab2 0x237443d8c491966))) (q (q (w 0x1fcc449858d0e5e 0x17346ac83e30d12 0x2cca449c6cf0d2e 0x329c2d78d6b0ca6) (w 0x316c572846b0b06 0x224c6c589751186 0x19c435186970d9e 0x36241f1842303da)) (q (w 0x572449c5d30b9a 0x1ebc1a089759b8e 0x1fa41fa87770e5e 0x310c08180fb0fe6) (w 0x4e417e822f0d12 0xc46f88c918b7 0xf8c6ac8d891126 0x30521f1c1ed0496))))) (q (q (q (q (w 0x1f0a449c6cf0c02 0x2b9431886530c2a 0x1a5c1078b470672 0x17340f688930d9e) (w 0x227c6ea489387c6 0x1a5c36780c50d9e 0xf8e44983e3062e 0x6c4449ca8311e5)) (q (w 0x37842bf851c8363 0x2cdc1b3863309de 0xd9e2fd82f30dc6 0x227e47985d311d9) (w 0x164c0d8854306ce 0x26421b3c3e303da 0x1b8c66f83531bfa 0x1b3c6d8499186ca))) (q (q (w 0x16bc32986611322 0x17ec29b846b194e 0x164c33883670362 0xf8c66e83e303da) (w 0x3c22d41b183da 0x2b9c1c0852306cf 0x2ab411b834704b6 0x180433886830d2e)) (q (w 0x40425043478d9e 0xf846c88d8c8943 0x381c2c68a2e9323 0xcd433889910d6e) (w 0x2646367869707c6 0x5641a3812b12d1 0x264408083b30942 0x2d141f181ed0d06)))) (q (q (q (w 0x1cbc3c58d8b0b46 0x363c34487f30dfe 0x1ada1a3c1b117f2 0xf74573843f0a5a) (w 0xc2433886970d9e 0xf8c0f685a3068e 0x18c414f8d6a868f 0x26cc2c18b331bd6)) (q (w 0x19c434186cf0672 0x6c421183470bf6 0x174c46141b187c6 0x174c41d43dd9192) (w 0xd6a250c841087f 0x19843298d8504ae 0x1aec07b8d348a5b 0x18c632c86710afa))) (q (q (w 0x99235dc15108b9 0xf2c5108cc50462 0x6c41af820f1742 0x33741f181ed068e) (w 0x1bca0d8c1ed07c6 0x81439e86e9121a 0xac417f8301026e 0xc6c0ac8db70642)) (q (w 0xecc0808a0d0856 0x1fcc37f872f0f16 0x34b40af41ed8d12 0x1cbc1d9810103da) (w 0x7b634487f30dfe 0xd1e6a984031aa1 0xf7a1e5c1b11af9 0xf2e1e583e38a76)))))) (q (q (q (q (q (w 0xea2201c1d70b35 0x148c53540ff81fe 0x5460a8835a8753 0x2d12374c1b11375) (w 0x2fa2374c6e90a76 0x32143aa86f5180e 0x49c3ee490d87e2 0x141c287800e92d3)) (q (w 0x15dc34d8cfe9323 0x18546b18d6a8d37 0x1a6e370869a9367 0x1a6c48d85431079) (w 0x1ba41e581b10ba6 0x2cdc6448df4945f 0x23bc2fd8c6105e6 0x160c37f86309507))) (q (q (w 0x7b4344885d0fe6 0x315c0fb820f118a 0x17ec541846b0b5e 0x6c433885d31236) (w 0x28bc34d85a50496 0x1ba2517c3cb0dd2 0x28bc49583cb0d36 0x5420d8cd890362)) (q (w 0x38c62641518482 0x1ba636f899a8797 0x227648f889d1239 0x1d724cdc5d711b1) (w 0x22c23aec2d90de6 0x177449a4a839bca 0x2a0c5a3c5d715cf 0x173c49d489d913a)))) (q (q (q (w 0x2fa611e89149507 0xa1244ecd891139 0x1a7c5d185c3147a 0x303461486590d3a) (w 0x2e8e20686db0c1e 0x300257cc12715f1 0x300447a47ed8fda 0x18445874bf99196)) (q (w 0xd3e112834e8c23 0x1aba587c5f11801 0xfdc4a64c1592ba 0xd3c3fd8340929b) (w 0x318617e80fb0206 0x90a644c1630381 0x33762e285c300b2 0xd6a696c3651401))) (q (q (w 0x191c13e4d3580b2 0x191e29f884684fb 0xea26a8c5cf1249 0xf046eb43a98ae6) (w 0x323e1e08c8e9aa7 0x760ae801d02b1 0xd0c00e8c0b02b9 0x1f243bb872f167a)) (q (w 0x1d6c2c584b31792 0xee41d582d10eaa 0x4e42c3842b085a 0x2f240208b349817) (w 0xd0c2c5801d02ba 0x255c39489a9167a 0x302c3c087850f12 0x1d5259ac1390b0e))))) (q (q (q (q (w 0x1442605cc3716e6 0x321426c4d5988d6 0x1f8c02c8b9e89b3 0x18761df861c9ac3) (w 0x358e10c8aef1521 0xfa26b2c17507d1 0x12ca0cbc1970732 0xb443d54d6b8abe)) (q (w 0x1a2461e82ae9ae7 0x1044e642af9622 0xd0c00e815d0606 0x2cf439782af067e) (w 0x273634487f30eee 0x305c224830f1795 0x54e0748152967b 0x7dc31f8b0f0b65))) (q (q (w 0x2c3e1da83210636 0x21624cec2fd1339 0x8e41348b1d010a 0x2da242cccdb06d6) (w 0x1c944fd87af12e2 0x25c608081590e4e 0x1c0244ac3b51129 0x2c7633485b518be)) (q (w 0x1ee261ec5d10f49 0x157435747b989a6 0x1a5c3678ae498bf 0x363627e879699b7) (w 0x3ca4eac9d5067d 0x1e5a6c8c2fd076a 0x15842af8db18b16 0x15945e685349b8f)))) (q (q (q (w 0x2b3a5e6c6790aba 0x18fc23b4acf8612 0x1ace33c86b29bc3 0x1a7434f8d87121d) (w 0x1b64062860f0cb2 0x361e31e8538921f 0xfa2610c6791841 0x37a61cb82790822)) (q (w 0x2b726f5c13114b9 0xc241ae8a7300aa 0x37ce07d86ec94e7 0xc59d8bbf0011) (w 0x257465f4df5866a 0x19d46134cbf93f6 0xac41f88dc6984f 0x371e217842b0b2e))) (q (q (w 0x1002694cd2913cd 0x1a3c50f44018562 0x13f42b085969bfb 0x2a1617e8a849c0b) (w 0x348a703c3b51ab9 0x29b40ae4d238dca 0x348a704c1391452 0x16ba691c67f06d2)) (q (w 0xed44d64e0b8bfa 0x140c5538abc935b 0x38362b08bb2954f 0x367617e81391b39) (w 0x18c116876f02b9 0x1f4415985be9c1f 0xd143b989d50c82 0x4e41158be707ea)))))))) (q (q (q (q (q (q (q (w 0x255c68c89648567 0x1d2a1a2c3bf0e4a 0x1140ae477381f6 0x15cc00747d180c6) (w 0xa3c50649d58b02 0x168441c428f852e 0x384e02e8c329c23 0x385607480ef0339)) (q (w 0x385e08083c10641 0x257465f88690d51 0x40c29c828309d6 0xc8431f86430602) (w 0x1fa437f87af0632 0x386634487f30fd6 0x25d2358c6b10d51 0xeb41a74975856a))) (q (q (w 0x28a430e80fb0206 0x1ddc37f8341139e 0xe9462f4e1b85fa 0xbf444a4c5f8efe) (w 0x1d1c6bb8ce29c3b 0xfd41f883410e32 0xaba70fc139067e 0x32d416c42af87ea)) (q (w 0x1c6437a875f026e 0x10bc21582b10eb2 0x4360e4810c9c43 0x2ae60cf8ab9034d) (w 0x2c3a68ccd19067d 0x1fcc3f586ff12ba 0xd407684589c47 0x389636c8b7a81db)))) (q (q (q (w 0x161268ec6051a39 0x30225fc4b5097e 0x262c53240c18592 0x291e5e88a468593) (w 0x23225e8c5411139 0x1a1c2078d890b9e 0x3164713c8c711a2 0x7cc4d98ae498b3)) (q (w 0x31642c18dc91666 0x234436686970cf6 0x173c46341f39c4e 0x316600581289367) (w 0x3726285851318dd 0x3142346c67f0d19 0xf142234c518cf6 0x185c68e8a449c4f))) (q (q (w 0x2f2c1c0863918de 0x349a714c69f0d3a 0x3142597c1dd165e 0x23243078b4307de) (w 0x34dc45080710bae 0x20c420786d706fe 0x19ec52188cf0a8a 0x295a36bc8cf0dae)) (q (w 0xf561e283d50c26 0xf125a1c51518dd 0x29440e687ef05c2 0x349e2878c108fdf) (w 0x20de1708b0d106d 0x325a4e1c1831385 0x2cac3444d378bfa 0xd661ac85969657))))) (q (q (q (q (w 0x302639cc730d11 0x18c37740c189ea 0x84450a44f580d2 0x1f8c6b0848a9c57) (w 0x38be1ee8a5f1c5b 0x312718c6831759 0x107c45d4e338db6 0x38d6099813910da)) (q (w 0x194064802302bd 0x3262ff8c968047 0x233a71bc541119d 0x38e635181f30362) (w 0xa241bc6e3106d 0xb7e16f81d5016a 0x180271dc0b718dd 0x121c6a446018d9e))) (q (q (w 0x44c29a4d4980fa 0x38f633a846b0a4a 0x18de17b86e70c6d 0x29a22c4c5890f2d) (w 0x4462c4a698ae6 0x34862b98d2098b3 0x2e0a71fc3c50881 0xa2c4e64b838db6)) (q (w 0x36f42fe84e48517 0x2b1c16387c29c83 0x1b3c3e1c6970d8a 0x276c5db4e438ce2) (w 0x391627a87a293b7 0x2eba6f9c1031be5 0x27b21cbc3970536 0x2ebe54d8103003e)))) (q (q (q (w 0x5c41ad80510379 0x842314051861e 0x118e5e3848a8043 0x2f1e23980a109c9) (w 0x1be2723c1b1122d 0x1be6184832d0696 0x8fc19e82c706b5 0x2c2c245433d8d0a)) (q (w 0x20e42e284f1002a 0x149433286a10022 0x19dc34285a10612 0x122c08a86f88917) (w 0x1494332839f0736 0x19dc18485a10d0a 0x122e08a8330873f 0xa1410a85b1054e))) (q (q (w 0x19dc18485a1047e 0xc9440446a1873e 0x3a419e8357050a 0x1a841cf86770612) (w 0xcc219ec6850b42 0x19dc10a85b1054e 0x1a842a882848d43 0xc242d0839f067a)) (q (w 0xe7e33b8c22867b 0x8642da8a9108ad 0x17142e1824108b2 0x1a1419e86770b42) (w 0x48401c433d8c1e 0x48616782768073 0x2d020a8c68502a1 0x19dc66f8a25042a)))))) (q (q (q (q (q (w 0x1be60f18c408d43 0x20261848a6f1205 0xe3241cc5b909c9 0x2d061ad83510612) (w 0x29924b4c11512d1 0x11ac0644c2385ae 0x176c42f40c98cea 0xac426687969c93)) (q (w 0x2dcc217842b0d5e 0x1045474e4b986e 0x1ebc3f987770086 0x4040af40418fd2) (w 0x27246b386ee8087 0x196434f8a629393 0x23bc48788a494c7 0x78e0f189ae921f))) (q (q (w 0xd0c00e80471be9 0x1ddc09c8beb19f6 0x3112023c7f30e5e 0x338c1a04a8f8cea) (w 0x15d44004c45867e 0x1b6c6f7456b8ad6 0x1b7636e8a2299c7 0x277a511c5bb145d)) (q (w 0x102469649df8cf2 0x25a608f8968945f 0x2aa235ec6790d79 0x49c6b141d783ae) (w 0x2e3e3678b8e9a5b 0x382a6b1c69d18c5 0x148c5344def8cd2 0x102620486a094d3)))) (q (q (q (w 0x2e8a350c6691099 0x72c579484d8d06 0xf5e37183d695e7 0x1ae25d1c0fb1b3d) (w 0x9cc6b94327864e 0xb261dd82c884e7 0x285a09ac1351c1d 0x2d74605427384e6)) (q (w 0x285e5ae8e4a8d73 0x24f25c8cb91124d 0x3892605c9450b9a 0x174c46f4d738a2e) (w 0x20e46874d9f91b2 0x17845fc48398bfa 0x11a62348d3697f3 0x34de36c869d0189))) (q (q (w 0x21f26fac5d51289 0x2732705c86b0baa 0x280c58a4e0f8772 0xc7e501831e9c97) (w 0x34aa726c3811465 0xee45fb4d2b85ea 0x392e3418e4a9c9f 0x211418385e50965)) (q (w 0x300409b812f0272 0x12cc2f085e704ea 0x176c45c4307908a 0xae42e24e51927a) (w 0x394e3408659148a 0x395642d85d310c1 0x395e49385df1171 0x396646c833d1185))))) (q (q (q (q (w 0x177c451833d1141 0x152c3554e599cb2 0x1814272454b8d22 0x337c1a94e5b8152) (w 0xf044b64e5d86ba 0xe441c7833e92db 0x28de1b48a368723 0x2804651cca30509)) (q (w 0xed44834a019b0a 0x39861da8a0c9cbf 0x328e330830f1945 0x28061aa830f1401) (w 0x5bc0ce83970385 0x288c4334e63949a 0x39960d888b89447 0x192434e84691935))) (q (q (w 0x33c60e48cf09ccf 0x249a734c5d71289 0x2022735c9450bae 0x15bc2ad4e6d86c6) (w 0xfc44e6456f82e6 0x9b24e6c27504de 0x17fc2034e6f8422 0xbcc36d89111652)) (q (w 0x24365f3890c9223 0x2ca636a860f18a1 0x912628c69d0d89 0x5822e0c5c11ae2) (w 0x224455d41618a7e 0xddc2a18545129e 0x150c72b416182c2 0x34041b78aba9123)))) (q (q (q (w 0xfc020436f9cae 0x2dee36d8b7a8083 0x154c1868681151d 0x11bc4f08c210f5a) (w 0x2786291846b0b42 0x34558844f0629 0x163410d8a8f110a 0x399c64d89e10a46)) (q (w 0x1a046b087e30c1e 0x32463e85a10ec6 0x17544a2867508d2 0xc567288e571172) (w 0x395c18a853b1265 0x27862b9877e862b 0x2a3e3bf8b6d1875 0xdec4a783770629))) (q (q (w 0x5860b0831486f7 0xbe261dc53f1265 0xdbc0b442f98576 0x1514448894e86df) (w 0x150c08f836e9123 0x7241bd8545129e 0x11cc33186b286df 0x1634442466389aa)) (q (w 0x34026b8cbf11a03 0x22443318d7106de 0x58461d837b0b02 0x198e2a2894f023e) (w 0x15144a7811f02c1 0xea46858c9a82c3 0x2fc426a86570cba 0x30ec2c6888506de))))))) (q (q (q (q (q (q (w 0x47c4488d070cc6 0x5861bd81610cf2 0x57a1a3c239068d 0x2f5a1b7c1591342) (w 0xdee16983b90bea 0x42c4f58d591b15 0x1cbc4618159003a 0xeec27c87e90f5e)) (q (w 0x22fc2748587142e 0x26a42cb87eb12ba 0x1a243f9878b0fe2 0x362a26ac7230b76) (w 0x8dc3da864f1946 0x22ec00c84c50fca 0x13540958139108a 0x2284465875b055a))) (q (q (w 0x16344368b73186e 0x13a42c38a171232 0x165c3f5895d117e 0x1fcc3c587f11352) (w 0x34aa26ac5bb0d12 0x2f2463788130396 0x19643a7464f8992 0xfbc45d86638ab2)) (q (w 0x13542168c851192 0x193c25982730eae 0x13e450b89190752 0x165c43684e90b0e) (w 0x232c2c68c3716e6 0x1e2c46188a1117e 0x26a43f5895d0fe6 0x276a26ac6890fe2)))) (q (q (q (w 0x3444409830f0b22 0x1c5c11b80230f6a 0x643f987e50e5e 0x4dc42286890162) (w 0x21b420f8713117e 0x261441840238256 0x12cc20780230b23 0x22fc465855f0b16)) (q (w 0x214445d84c50ac2 0x21b471c88d10aca 0x17345cc40238b1a 0x1094168875b1272) (w 0x1cc727809b0196 0x7408580050162 0x1c140118c3302b2 0x1c3c3898bb30e3a))) (q (q (w 0x22fc2af858b0966 0x1e2c41888cb0ac2 0x25743f987170e5e 0x22f44c286890fd6) (w 0x22842c6886d1942 0x2344207856510a2 0x153c46340239c72 0x173404685190396)) (q (w 0xeac3cb82d11026 0x10b421582cd0772 0x1a243f9878b0046 0x157c20788bf1196) (w 0x328445e858b0ac2 0x2144450858d10da 0x230c71c88d10aca 0x11c2c840238b76))))) (q (q (q (q (w 0x294637409b8d12 0x14640e580df1a56 0xb3416a8813011a 0x26c64283b9085e) (w 0x232c34487f30f16 0x21444618e3911a2 0x198c464409b90da 0x26c45d8023083e)) (q (w 0x1d5c1d48ca1117a 0x232c2c6858b10da 0x15842af88a1117e 0x38e4468856510a2) (w 0x138c3044023881e 0x19d4651409b8552 0xaa629d83dc8217 0xc0e1d5830301e5))) (q (q (w 0x255c3d78a93067d 0x103e57d8c16867f 0x26aa171c2ef05c5 0x18ca271c3bb0aca) (w 0x27ac004454f8bfe 0x182630286348b23 0x1b2446489b31185 0x198e29e8dca8c9f)) (q (w 0x1b542d6cd1f0b59 0x36f46538b148e1f 0x1c8e36a870d18a2 0x185448c83a91b79) (w 0x329c3c086330856 0x32dc19f8cc50bfe 0xe1439183ef0832 0x22f40f9870f1176)))) (q (q (q (w 0x198c43686870dae 0x22ea0f9c6d50e6a 0x1b540f981390b5a 0x1514461890b1062) (w 0x19ec32786c91192 0x1066104845283e7 0x7ce3438e3703e5 0x114e45e89190855)) (q (w 0x39622d6c0a31555 0x193e0f988cf0192 0x1ef2331c20b10b1 0x2e7236bc2391602) (w 0xa7424d8091005e 0x198c132864d05ce 0x27e402b8d950416 0x1b5c52f802f8472))) (q (q (w 0x2fba14ec1f3119e 0xfbc6198b1100ba 0xc4456e8ce7117a 0x106459387e51062) (w 0xbc14e888b1b2a 0x7cc46786d70256 0x15e4462402f8472 0x38820d2c1a50b1a)) (q (w 0xa8414f81a51232 0x92c45f88cb04ce 0x2e1c619805d050e 0x1fcc397801d0f16) (w 0x22f471c88d10d12 0x1bba14ec1f3119e 0x10b440983f300be 0x7414e82cd05ce)))))) (q (q (q (q (q (w 0x1a243f9878b0e5e 0x53c077886d1866 0x22fc465812b01d2 0xcd44fb88310472) (w 0xbc1b288bd0496 0x38414381f3119e 0x30c01e8702853b 0x3dc0d2816b035e)) (q (w 0x740ac82a1053e 0x1cbc39d826708a6 0x1fcc02e82cd0f16 0x38d43448c331622) (w 0x2344248824b117e 0xfbc0f988cf1c72 0x1ed4627886d117a 0x8e40708311053a))) (q (q (w 0xbc4fb883106ca 0x25ba017c24b066a 0x30e11c803d8912 0x1f941048089198d) (w 0x8e413d802f0186 0xbc5318bb6805f 0x2e7c52f402f8c1e 0x8e401781f3119e)) (q (w 0x30e32d86ca805f 0x7cc467802f1aa9 0xa14522895481c3 0x30c3278675034b) (w 0x1a1419a85510c1e 0xbc07088c70b42 0x1b646e48a3e805f 0x21b46e5860f1a6e)))) (q (q (q (w 0xbe0178a03083e 0x3860f982a9119d 0xa7646281af805e 0x26140f985d3119d) (w 0xa7e01788c91062 0x1354011c5950045 0xa7c01788c90baa 0x23440f988cf118a)) (q (w 0x285c2cb429f9c72 0x10662b283bb0553 0x7cc46785d3053d 0x9da14fc02f1192) (w 0x10bc21582b1035a 0xa7a0d6cb73186e 0x14943bf41af835e 0x1b6c7148c62853f))) (q (q (w 0x23442b2859709f2 0x21b40e688511c72 0x26a40d788bd0b1a 0x233c01783dd0fe2) (w 0x146457a402f83e6 0x1a0c162442d85ee 0x6bc45e856510a2 0x38e4468858d10da)) (q (w 0x1a3c52d8b5288a7 0x1b6c5d68c6305da 0x21b40d788bd0d06 0xbc3f5895d0b1a) (w 0xbe2298e3911a2 0x6be517810b06a9 0x1a22229c0891cdd 0xa740f988cf005e))))) (q (q (q (q (w 0x1aac44784a2805f 0x1034631868f0d3e 0x126e1fa86f2853b 0x31bc15f869d0ab1) (w 0xbc63487630486 0x19d423485a10bb6 0x32463e821b0016 0x177c46185d51192)) (q (w 0x7cc4678d571142 0x19362868b428947 0x27aa327c58b1189 0x1c2437b80730926) (w 0x1cbc00e87e90f5e 0x4e461980410fe6 0x328442846638d12 0x135626a80f9117a))) (q (q (w 0x198c25984fd0e06 0x128c12588bf1196 0x161c2c6886d0c9e 0x1fcc397801d02b2) (w 0x20c409c8c330082 0xbc45d88c50d12 0x7cc46781b111a2 0x12cc26a86f68cc7)) (q (w 0x10433185030a02 0x161c6198159003a 0x128c12588bf1196 0x1fcc39781390c9e) (w 0x1a24418858d10da 0x234401788bb118a 0x165c0f988cf0362 0x231434487f11352)))) (q (q (q (w 0x8a26ac1f3119e 0x2469489eb08f6 0x30cc0ac801d0082 0x1ebc26a85610aca) (w 0x1fcc3f487770e5e 0x232c41881390d12 0x92c01788bb117e 0x233c0d888d10946)) (q (w 0x34a226ac8c503e6 0x301c37b852116d2 0x231c6b083dc8cc7 0x198c00c87e50bb2) (w 0x22fc2b087a30966 0x1244327855f1196 0x1ddc251824b0046 0x1a243f487af0fe6))) (q (q (w 0x7cc46781b111a2 0xf76462802f1176 0x10424b85d908c9 0x1e741ee800108fa) (w 0x8c08686890fe2 0x92c01788bb0b2a 0x21442ae84d50946 0x15843a8878f0aca)) (q (w 0x23142af88cb117e 0x7cc46781b111a2 0x29471d40018c9e 0xbd404580df01ba) (w 0x452740238392 0x261426a4001918a 0xea43268022805f 0x161c20c40238946))))))))) (q (q (q (q (q (q (q (q (w 0x3294409802310a2 0x21b43c5895d1352 0x16343f987eb0fe2 0x6c446888bf0d12) (w 0x193c46281f3119e 0x2502000c00109aa 0x231425186db0b1a 0x445e402389aa)) (q (w 0x1b1a000c02f0046 0x4c4707402387de 0x134124402f92a2 0x386070800087bb) (w 0x8c31c82cd1621 0x1b6469b860f1b92 0x7cc46788bd01c2 0x2c1431c40238002))) (q (q (w 0x8c373850b0c2a 0x38bc46740238002 0x4011853b03e6 0x434080e08003) (w 0x8e3708a0e8003 0x1b42070c3731035 0x20f9c6dd161a 0x168466e40e181c2)) (q (w 0x2232c6810c1e 0xf4c000447d944a 0x1fcc3c5802e87a7 0x1504493402f8d12) (w 0x4b609689b6892f 0xe7a251cb750011 0x14cc19444d58b42 0x3132299c67915da)))) (q (q (q (w 0x3cc013813b027e 0xfdc17e89ad1476 0x2cec1fa8c188277 0x1d0c3a08721020e) (w 0x340a09fc027040a 0xa12326c1a90292 0x2d45668a690736 0x70c05280a3016e)) (q (w 0x28c65b81930396 0x34606884f68327 0x15cc0ca84951599 0xb2c06984f6832b) (w 0x6e402b80550c3e 0x65455087a50026 0x2740c981cb016a 0x342069c173014a))) (q (q (w 0x13b406e404f809e 0xb1c15d804f00b6 0x4c06981c5057e 0x2a840d087a502e6) (w 0x27405281cb032a 0x2ad2027c0b50326 0x32dc0e1405b8ae6 0x28c027828502e2)) (q (w 0x64c02d8acd016e 0x70a027c0a50396 0x1e9405981910396 0x32dc04e804f0226) (w 0xea4566404f8146 0x44c0cf858100b7 0x5bc02781cb016e 0x3460b781cb037e))))) (q (q (q (q (w 0xf6c4ab8bbf0001 0x1740ae8cb70e4a 0x20fc73188dd01aa 0x19340dd814f1c2a) (w 0x72c1f780d10256 0x2dc02d40d1809e 0x67c2c081cb0386 0x5bc02781cb01d2)) (q (w 0x5bc0e0404f81a2 0x13e068804f0396 0x202dc3931225 0xdd440d40d1910e) (w 0x2a746f540d38002 0xfac2068b3c8323 0x2b444dc8c09184a 0xc5c1b4867f146e))) (q (q (w 0x10e41ea41938dca 0x6863128a98832b 0x2f14641869d1abd 0x18e426d85ff080e) (w 0x19ec3728b050c66 0x1dac3968cfa8377 0xf1442d810112da 0x29b402142bb85fa)) (q (w 0x64443b42c792da 0x1984163885b15b6 0x68440e868b148a 0x111c17b82ed1796) (w 0x185c45582fd062e 0x69c2b98d5e8323 0x216c07b80a30a2a 0x25644b681590d16)))) (q (q (q (w 0x4c431d89fb0e5a 0x21dc2ff87710eea 0x10cc20984071826 0x185415d819107de) (w 0x247c11481bb0c2e 0x1b9448e87350692 0x19ac0c988d905fa 0x17446f341919156)) (q (w 0x15042a288ab0322 0xdfc515419181a6 0x216a0c8c66b0322 0x112c1d283d91bae) (w 0x686372837f05e6 0x18cc31d84ef1abd 0x20dc2fd85710afe 0x6ee372889d07ae))) (q (q (w 0x23640c889270342 0x34c2a0866b0326 0x18743b48ad681a7 0x34c343897c8323) (w 0x64e15f824881a7 0x57442d81e10d15 0x1dd44fd872d12da 0x4e411483410ee2)) (q (w 0x1a3446c41a185fa 0x19ac612891f0342 0x34c55288ab0dca 0x174448e41a18a8a) (w 0xaec594891e8577 0x25b21c9caa51156 0xe6e17e81011a26 0x8a45c643d58262)))))) (q (q (q (q (q (w 0x1c944ab8349123e 0x216c0f0881d15b2 0xb1a0f0c2fd07aa 0x7340ea885b0d16) (w 0xbf41c981e110ee 0x6841b4843511b2 0x15140698aa51156 0x2a9433381ba81a7)) (q (w 0x25fc2a080d3124e 0x123400040d38a8a 0x1202069c0d30343 0xbf44b28341056a) (w 0x7865e487a28377 0x25b41e085651bc1 0x258a1a4c68913d2 0xd7400042f185e2))) (q (q (w 0xc06180864486bb 0xd42176c2ed1a39 0x21b4c04d0096 0x30445a2439396de) (w 0x144c37383df05e6 0x15d42898c6487ab 0x22ac3458c3287b3 0x8e444c44339076)) (q (w 0xd9417987df068e 0x7ac41d81330866 0x21dc1ea83d903d2 0x7a40ec859a83d3) (w 0x14ec2ba85130dce 0x358c3868d5e83d3 0x14ec0f4840d0dce 0xd1e42683de83d3)))) (q (q (q (w 0x2b7a1eac2950641 0x7341708bcb078a 0xd9436d829c87b3 0x14143ca85f8853b) (w 0x5844244433899a 0x10e62ae877e886b 0x2afa240c103187d 0x69224ac31b01f6)) (q (w 0x18fc60044ef8aa2 0x187e1dc875a8a0b 0x1e8a282c5050635 0x191607d84f50b16) (w 0x20a2326c40b18fd 0x16342b2882b039a 0x10f4007464f8b2e 0x30a22b7c56f039e))) (q (q (w 0x249a345c60f0cb2 0x150448e468d9b12 0x1b5e2a584188da3 0x1e5a245c30d0915) (w 0xf045c44395872a 0x1bce64280f28dbb 0xc6a384ca6b10e1 0x1dac5df83411a4a)) (q (w 0x1c3e17e81390eea 0x2dc2390c3b50705 0x1c9c396895d0f12 0xfc418147238772) (w 0x28ec0138c068607 0xcd400189ad01e6 0x41a39dc3b505fa 0x9c37a474393ce))))) (q (q (q (q (w 0xc6c66c8c850286 0x28b41a08b750632 0xcd400187770dfe 0xfdc079475185fa) (w 0x151441e47758282 0x186c363478f8a7a 0x93617e824c8f2b 0x37a3cec48513fd)) (q (w 0x290400046298c52 0x47e08f80008fbf 0x70e05a84210385 0x70c0ce80a30bc5) (w 0x204e65e88b88fcb 0x162c2c38bff1669 0x229445c88110606 0x4e419a80031166))) (q (q (w 0x204e40988a49037 0x22418c33f0e49 0xc32183051982 0x4940004837866a) (w 0xd9e009836690a3 0x23b242cc78b125d 0x1fec4b2486d81a6 0x57407d84f48ff7)) (q (w 0x222e1fb8d90910f 0x5b2447c4f502b9 0x3c429080e70356 0x31843988a8503f6) (w 0xcd400187550eb2 0x255c1a08225177e 0x25b2073c2fd0272 0x2672078c1011a7e)))) (q (q (q (w 0x1aa20b6c1010782 0x39a0d5c3bf19d6 0x39e17e896d0c3a 0x126a1bcc3790001) (w 0xf44000449b87e2 0x135e26b863a8e63 0x22462c682c510d5 0x22e244cc8ad0cf6)) (q (w 0x16341f78b090e1e 0x404624895b0e5a 0x2264427848d0002 0x4e421188b3115a) (w 0x348c6f2448d8a7a 0x1b24458848d1146 0x2246cde301a6 0x1374363437586ea))) (q (q (w 0x17cc3d144dd8b1a 0x41459c86ef157e 0x1abc31e869101fa 0xf0458184770706) (w 0x25743f986ff05fa 0x33ec41740fd8fd6 0x22da44cc0f713a2 0x1372450c48d0d12)) (q (w 0x1c0a26ec6db0c1e 0x1042c586ef03c2 0x5742c3801d01f2 0x150c417813919f6) (w 0x137445883df0ba6 0x1fcc39788b3114e 0x399445087f11352 0x22da0f0c48d116e))))))) (q (q (q (q (q (q (w 0x2c0c3fc44dd8b9a 0x22865e680008ff3 0xf1456d8bcb16a5 0xb1465986510cae) (w 0x21ac0e684130db6 0x7860f0884f0b1a 0x740ae80410cc5 0x1fcc39787770272)) (q (w 0x22da162c7e90f5e 0x224245dc48d0362 0x22e42b2884f0d06 0x1b1245ec8a31176) (w 0x22fe20686830db6 0xe941e08b310001 0x1a3c5cb84771642 0x22e445f86490cba))) (q (q (w 0x269c24688b716a2 0x22f44518423105e 0x22e41a48392917b 0x22dc45188bd1176) (w 0x2f2c5bb48bb891a 0x22ec448884e917b 0x7860f088a30d06 0x1a6034810302b5)) (q (w 0x111c22483d10711 0x119415f8b8287a3 0xf7c5f18347173e 0x1e663248798868f) (w 0x14ec2468347116d 0x285a0f0c1e1115a 0x361c35443478a96 0xbe1fb802e9123)))) (q (q (q (w 0x214245dc53d116d 0x22943518813076a 0x230e5c98caa917f 0x1c0a462cbe70ea9) (w 0x57c072803f0036 0x1ce450c818902b2 0xd8c4da40e58e5e 0x56443588a30256)) (q (w 0x1e143948d3119f6 0x161c3918db08e73 0x7c445183f11132 0x10ac21783ef0562) (w 0x20bc42785650e72 0x22fc4e88125185a 0x229445988a701ee 0x228a0f8c001091a))) (q (q (w 0x226609581391cda 0x150445587351bc9 0x206a463c6c91162 0x178c14380a9151a) (w 0x132436a8cb31786 0x21ac2c0867b091a 0x231c1b188a30b1a 0x445c84c903e2)) (q (w 0x206e1438b148153 0x10ac1f78c850daa 0xd8c45180a91026 0x162c33d8757118e) (w 0x229445988a70b0e 0x378c2648001091a 0x162c4f98e448153 0x161c0ae85411156))))) (q (q (q (q (w 0x1ebc3948de31132 0x7c405487810f0a 0x22e445988a70002 0x19ac36488b10992) (w 0x14d42388de48153 0x2c3a463cb690a3e 0x8044fd88af08e2 0x40c54d8d5d0e4e)) (q (w 0x12cc3d1884509ea 0xed426488b3114e 0x19ac463858b1193 0x27cc2c0848d114a) (w 0x1b2445885411156 0x211427a8a9a918f 0x1e8c44784b30f46 0x231c403872f0b16))) (q (q (w 0x132445988a713e6 0x22c42a088ab0b0e 0x19140ae488f8d92 0x4bc464464582b2) (w 0x1cbc4ae858b0c8a 0x161c44787b70f62 0x22cc45385411156 0x191624688a50992)) (q (w 0x4bc5d9801b0ddd 0x5640af8a19026e 0x1bec40287270e6e 0x264a00dc5650202) (w 0x22ac03288110a12 0x2ecc45384f50dde 0x132445988a7059a 0x21ac097803b0972)))) (q (q (q (w 0x162c183403b8266 0xc842af8643003e 0x27ec4ae86fb0636 0xc1e1da87810f06) (w 0x213c183803b085d 0x123445283b50036 0xee45388b30992 0x10bc17f82b11b61)) (q (w 0xc6c6db855f0212 0x1cb44fd86fb0f12 0x57a183c3b50e4e 0x1e8418381590076) (w 0x191407b81230226 0x22cc453801b109e 0x123445283b50992 0x162c14683948077))) (q (q (w 0x28640c482b10b0e 0x1e0c39b842b085e 0xed42b286fb100a 0x2a401d8de28313) (w 0x133c0c6403b9172 0x20143e087370b2e 0x213c2b281890df6 0x229c4e888bf0232)) (q (w 0x123445288b91166 0x1b5462840a981ee 0x439c842b07de 0x19ec24688bf114a) (w 0x394403418981ee 0x1f0420c85631792 0x1bec25480e58f06 0x213c2b281890036)))))) (q (q (q (q (q (w 0x22cc45385490752 0x123407b88bf114a 0x3920c4c58d10d6 0x159400d86fb095a) (w 0x71c0c781c48037 0x107c40c88a281cb 0x1e8405d80e507de 0x6c42781230226)) (q (w 0x139c07b88b3114e 0x5fc36a83a081cb 0x1ce421583ef038e 0x49461681150176) (w 0x62465580e50002 0x22fc452858d10d6 0x2ee33d848d01ee 0x6342cb84cf03e1))) (q (q (w 0x22cc45385650036 0x123407b88bf114a 0x1cbc3e487271302 0xc1c2b086fa8037) (w 0x6c42740e58e4e 0x40f881250952 0x229445988a701ca 0x6e24680f7117e)) (q (w 0x6c0ac812b0175 0x22e4054882f01ee 0x29bc725401b8076 0x1b5433683630612) (w 0x1c346288caa8153 0x49618680008177 0xc6a0c4c30702bd 0x10bc1588db71ad2)))) (q (q (q (w 0x14044af418d8856 0xea4655418f8be6 0x1b5438641f19c06 0xed440c83ef051b) (w 0x1514417848d114a 0xc1e45c803b03e2 0xc1c451841f0519 0xc1e701803b03e2)) (q (w 0xa6415081cb1725 0x197459a83311022 0x2f0c1f78cb71146 0x1b5414680a90d82) (w 0x22cc453867b0c2a 0x4701848d114a 0x19ac2a2882f060e 0x22e400d803b03e2))) (q (q (w 0x1b041f78dfc83e3 0x19ec30a86d5051a 0x1e02183c48d114a 0x11ec186c42b067e) (w 0x1b1445188ab07de 0x1a7436a80a90a82 0x229436488b10cf6 0x22641838cab091a)) (q (w 0x2a60008de30cda 0x1a4c39d89571189 0x228c14387810c7e 0x107c65b842b143e) (w 0x19ec36a80bb07de 0x229436488b11166 0x213c70180a9091a 0xec00d81f11026))))) (q (q (q (q (w 0x1e8200dc48d1172 0xa9c5518bc70166 0x5c41e283e50536 0x67c0d38ccd02de) (w 0xe5c0de403b814a 0x12c17181710346 0x1e8405980d701b6 0x2f6c01d81230226)) (q (w 0x192458f403b814a 0x35e20f8c508153 0x36da0cfc3730001 0xa2465c41a78202) (w 0xec4147842f1802 0x99c192826a837b 0xa6e1ed800083e3 0x2109c2130001))) (q (q (w 0xcac0004207840e 0xcae1978000860f 0x2197c3330001 0xd8c000432d865a) (w 0xd8e1e180008667 0x21b9c3cf0001 0xca400043318662 0x4a618b81288653)) (q (w 0x21cac6790001 0x454000410f821e 0x46e08d8000822b 0x2093c1270001) (w 0x19b40004325864a 0xf0e33b80008743 0x21b8c3710001 0x834000437786ee)))) (q (q (q (w 0xd7e1af8000841b 0x2184c3090001 0xf24000430b8616 0x83e10780008793) (w 0x210ac2150001 0xc5c1c642198432 0xe2618b8388871b 0xe1a1c2c3170709)) (q (w 0xc5c10d4387862e 0x87e18b821e8437 0xf9a110c3170441 0xc8c00043cf862e) (w 0xf6e53080008647 0x21f2ca670001 0x288400043e794de 0x12b657f8000891b))) (q (q (w 0x225ccaed0001 0xc5c1f5456395de 0x19165c5800087d7 0x2336cba50001) (w 0x2dac000467796ca 0x1ce644b80008cf3 0x12aa39dc89b0001 0x5ec00044ab862e)) (q (w 0x1836306800082f7 0x23d8cb6d0001 0x2d5c0004037806e 0x223e5dc80008f6f) (w 0x244bcbb50001 0x2bf400040ad815a 0x226e5ca80009133 0x245fca090001)))))))) (q (q (q (q (q (q (q (w 0x178c00048c5983a 0x231e5d080008bc7 0x2464c9c50001 0x281c0004117822e) (w 0x233e66180009197 0x2468ca810001 0x1af4000446f88de 0x242e18b8dd08d7b)) (q (w 0x2193c3270001 0x34b400046738ce6 0x24be18b8b1c9233 0x24a0c3171bf5) (w 0xc5c55c495198ba 0x25fe567800092ab 0x3502359c6b30001 0x277c0004985862e))) (q (q (w 0x16e618b85b8933b 0x24d0ca730001 0xcf400049ab9842 0x10262048000867b) (w 0x20e24d9c31717f1 0x20240004839862e 0xe601c80009013 0x21cfc39f0001)) (q (w 0xc5c62c496992d2 0x26e657c8000936b 0x24e2ce5d0001 0xd84000416182c2) (w 0x10d621a800086c3 0x2299c5330001 0x2f3c000448b8916 0x135626a800093a3)))) (q (q (q (w 0xea3f2c7e50001 0x7c4000403b862e 0x7c628a80de8003 0x10a18bc1411115) (w 0x1964380404380da 0x364a445cae50bf6 0x1a224efc5c509b6 0x179c2c5856501fa)) (q (w 0xcd4001856508ee 0xe9419840fd8782 0xf9456285e288ef 0xc2c1e4833093e7) (w 0xb7e16f847c8793 0x187a4fcc5630b69 0x70c1f2461f8756 0x7c2f747e58fca))) (q (q (w 0x1bfc1a0831d0456 0x14122f7c2fd0eee 0x1faa282c9fb12ba 0x73c21e49ff8df6) (w 0x28265fb8c84940f 0xfd400486f501fe 0x1fcc3c58beb13d6 0x1b2a07fc7e90f5e)) (q (w 0x38221bc6c1086e 0xecc07941e783ce 0xa8c10d4a0f85fa 0x134e26985f89443) (w 0x17e61da86ab1802 0xcaa512c20f0b65 0x126c6674a2f85f6 0x3d609280f4946f))))) (q (q (q (q (w 0x311c44081fd09a5 0x25743f986ff04de 0x1b6c31c426f8fd6 0x213c2c586d689a7) (w 0x1aa236bc8ad1026 0xf044734a3b8c7e 0x159437d4a4190a6 0x23dc2c24a4f8782)) (q (w 0x282e505880291ef 0x6ba527ca4f18ed 0xd9466f84531282 0xbcc2358ca70a86) (w 0x12d4234848e835f 0x116c2838d48896b 0x11ac29283670956 0x284e50988de94b7))) (q (q (w 0x22dc4238a7112c5 0x278252fc931104a 0xea441549e190a2 0x28cc2b288290b1a) (w 0x16347054a619092 0x1ac4064a638752 0xd24531884f18e6 0x148c3bf80f7062a)) (q (w 0x14645958a610aba 0x150c27c850f0a0e 0x285451085ae901b 0x19d440689911b26) (w 0x2036283850f08d6 0x5464d845b1141 0x141c28789910026 0x20a4178884e9443)))) (q (q (q (w 0xbc42b2831485e3 0x26ac07b885109c2 0x2cac2ae880d1442 0x146427c854308d6) (w 0xbc624e87e30362 0x1a8c1da8a61197d 0x101c51c8a2889c3 0x20d44d3864f0db6)) (q (w 0x188c3d944e189c2 0x1ece36d86c7175a 0x261a406cca7080e 0x20345a588550752) (w 0x3dc21c480d8cea 0xed45878439997e 0x138470b880d134f 0x1fac3f886ff1352))) (q (q (w 0x150c12f86890fe6 0x92c283850f09f2 0x83c0fb846b194e 0x11ac4d344e185e2) (w 0x10e621c8320901b 0x1c265a5870910a9 0x269e36d840713c5 0x21542b9858d0e11)) (q (w 0x10e41d289a71696 0x1fcc3f586ff101a 0x141c28786890692 0x83c0fb846b194e) (w 0xd4a4d3c4e105e2 0x130c02a8b490216 0x1a0c5018a0101d2 0x15607b89ed1066)))))) (q (q (q (q (q (w 0x1543bf855d1655 0x19d427089a71466 0x141c28784f90a86 0x7dc2358ca7094a) (w 0x282c1788211041e 0x188c31586c080ab 0x338450a85b30cb2 0x18c202ac46b00aa)) (q (w 0x16bc0fb868913d2 0x19d42fd8c57144a 0x18ac512410b88d6 0x23ec14281ed18a6) (w 0x156c43387b302f2 0x221434e83a9196e 0x42c4248c9b0b1a 0x19d42d285970aba))) (q (q (w 0x92c283850f09f2 0x15423582f1194e 0xd9a02ac6fd0a86 0x236a085c5250a46) (w 0x7dc3f089ed046e 0xbcc50d826d08a6 0x2172178ce2311de 0x3dc080877f0ae6)) (q (w 0x17ba270c543107a 0x273c5248291075a 0x236c09c822f0706 0x388c17888ef06ca) (w 0x129423585a509c2 0x2bdc2a1883d125a 0x1fcc37f872f0496 0x1540d889330d12)))) (q (q (q (w 0x14ec28785070216 0x10422880fe8523 0x4e467d8c33003a 0x88c46d8a7f16ea) (w 0x18bc136826706be 0x83c45f8a2511de 0x1fcc3bb872f0522 0x2404252846b0d12)) (q (w 0x207c2a1883d125a 0x15457b85490a32 0x14ec28785070216 0x4e41c988da81ff) (w 0x1ac611815d11de 0x1a243f9872f0f16 0x11464f0885c8523 0x146440f8af70522))) (q (q (w 0x20f445681b11266 0x143c283810b00aa 0x31ca148c5430a76 0x22b4035829109c2) (w 0x207c57b8543107a 0x141c08580550a32 0x1dfa148c53b0a1e 0x9b22a4c5730226)) (q (w 0x31240fb88db06ca 0x388c47782f31c2e 0x150c41e846b09c2 0x1fcc37f872f0a76) (w 0x122c2f88c5e8bdf 0x17bc1078a25022a 0x19d434487eb12ba 0x12940d8893308d6))))) (q (q (q (q (w 0xa4407f854910ba 0x141c085805515ee 0x27b202ac53b0a1e 0xd9413388db03ee) (w 0x1f425382f100b2 0x15243bf81230fc2 0x23bc17980550ae6 0x24cc34484e11c46)) (q (w 0x3fe29d846b0362 0x18fc0fb8c0f0d51 0x21741e0896d1c2e 0x1fac37f895d01fe) (w 0x20f423586890fe6 0x14ec0d889330a86 0x41668a6481ff 0x129c45f805911de))) (q (q (w 0x223c08a87e100fa 0x629d846b0efe 0x157429884770d5d 0x1fac3c5895d0002) (w 0x15433a86890fe6 0x17c429d81b11266 0x2854330846b144a 0x3fc22880ff041e)) (q (w 0x342c43c40018a76 0xdc414288ef005e 0x21444628cd70792 0x24b448086750b4a) (w 0x6c44998543107a 0x11ac6708ca70a76 0x1661078a150cb2 0x12f407fc07d19c9)))) (q (q (q (w 0x1dfc44781150523 0x343c57b8059097e 0x6c402a846b041e 0xe0202cc0010a76) (w 0x7b447782f30db6 0x150c41e85a510ba 0x12f2178c24b0a76 0x3fc17881230226)) (q (w 0x134a178c46b00aa 0x2704228c8ef05e6 0x185434487eb12ba 0x17c4178877f0aba) (w 0x11ac68785b315ee 0x40d8893300aa 0x1142178c53b00b2 0x1fac37f895d101a))) (q (q (w 0x15430a86890fe6 0x14ec02c81b11266 0x349a228c2f103ee 0x10e223bc2f30db6) (w 0x1a243f987eb0dfe 0x11dc47744a5876a 0x7dc2288af7094a 0x24cc000805905e2)) (q (w 0x83a000c53b0362 0x28545858e2b14b6 0x19d4000865f0a46 0xd9c34a8d7c8003) (w 0x197c29285231616 0x14ec00086750caa 0xbc62428d7a80b3 0x17fc10d802d094e))))))) (q (q (q (q (q (w 0x4456805508d6 0x325c6be43678a76 0x4235867506ce 0x11a46bd43678a76) (w 0x14ec00088ad0cea 0x14ec0008d7c88a3 0x1dfc2a98e32897f 0x12fc064821b006a)) (q (w 0x23bc1b3845115ee 0x6c449981f7094a 0x16602c853b0002 0x31441b3c6210d95) (w 0x16463e8d7a88a3 0x16629d8001115a 0x129c026804b06b5 0x2ac405e8284897f))) (q (q (w 0x2bda269c61509ee 0x138632c869d1616 0x35f22a4c0571a69 0x16429d8001067a) (w 0xbc470984a68bdf 0x4456805508d6 0x20f42f788db0272 0x1992178c5430a76)) (q (w 0x11bc0858459024a 0x16842348d610fc6 0x19d417884e11afa 0x16602c80010a76) (w 0xbc62ff82150b65 0x402c86811af9 0xa5c1a740018a76 0x158435586a70722)))) (q (q (q (w 0x27ac6c386ef1766 0x17403384a708f2 0x1ddc09c83350006 0x1ebc3f5895d0fe6) (w 0x164202cc2270fd2 0x1042c585110832 0x2de400e815d1c3a 0xcd400181e1114a)) (q (w 0x25743f9872f0f16 0x161c3f889a90fd6 0xc5434487e90f5e 0x128a033c1390362) (w 0x574128824f14ca 0xc0ac8d67003a 0xb7a113c139066a 0xbdc0ea83d11a4e))) (q (q (w 0x89c47986db0c0e 0x386c43e82f1196e 0x175449f88230b1a 0x1ddc397806715b2) (w 0xc5434487f30f16 0x15042358d7f0272 0xcd4001800100aa 0x30e2033c1b10a86)) (q (w 0x4e41a086430a22 0xd9c65842278f5e 0xa5e4358cb7049f 0x163414b80591865) (w 0x1ddc39782270272 0x16634487e90fe6 0x16449f82291165 0x1fa43bb872f044e))))) (q (w 0x35fc18a86890fe6 0x28542d986590bfe 0x11ac03381f719c2 0x6c400080550a86) (w 0xb3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,125907571253344),(1,1491011),(3,1441187618577842207),(4,19949194611137382822494212),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,1135044006570106920),(14,153933305790469),(16,1459208065542299657),(17,1139541562978214096),(20,515044718533180521813973803150),(23,309521583738395428196966457369),(24,8117414157133615939717),(27,140754468184116),(28,59243416400315122732539956),(29,36557989132888942947406864569157984296),(30,127007083249799),(32,207261632897031),(33,10330505473189151449105),(35,1697891148070354969),(39,68914638489795267929342052),(40,40877939517238254298639882952757133456),(42,125908108779641),(44,8486533708733255458871),(45,2031683),(52,10330505473188882989061),(67,548888),(74,22951780374),(75,126035128835749417312296977),(76,9076626847212990808211),(77,138554371768461),(84,1130533264211607716),(86,8301904131261742612532),(88,9961593115210722435078),(93,9445840963410561663016),(96,131402243891334),(97,135255903854782),(98,17181917415),(100,127008962584749),(104,9261130317296189997108),(105,16711688264),(107,1153056759235403935),(108,62870636590030026458628232),(112,106113610752052),(114,5699666615676053919609188736475156),(115,68627642574071255702200345418388545561),(118,896314743211597958),(120,37780887443024900887068680),(121,2398355985748178911254),(122,5866771763054439981108),(126,37783396411902403402858525),(127,7674777890300112478343),(132,1441220604597878837),(133,14161658060),(134,990879339733262483),(135,84122639949876),(138,10000425012),(139,6789185535630768283700),(141,84122639835188),(143,10268876852),(144,2150096369234905888838426198089758),(146,12013690932),(147,10000310324),(148,5756068780064155664437),(150,3456759802610970293228846808983953707041480708),(154,3800358072196891090951),(157,309504657079770822412660342808),(159,421967749281309754024528143833368843452437),(168,8523251546600273862791),(169,711652314142908550),(176,138548733771828),(182,4611965271844411645977),(189,1031424931324395572),(190,137454457053343),(195,1026943868463743049),(196,20771337609740637238386355854442135560),(198,435612607086797223265232412330160902545428),(199,37782658542159797596684305),(200,37783433282871452972195881),(201,1035932929870848134),(202,633901470964173111270768582813),(203,9298154414233064145051),(207,106115288473652),(208,16711688244),(210,73752998410183410258919596),(211,96725429056282854917644313),(213,114859316620756203868667949),(214,7708107968795620391543582935662615),(215,4990039799791947331556146542714933),(216,2072697),(218,1117012568382709880),(221,421967749342159459622661977496996930535428),(222,940931155286215545140632002605),(225,788217906391629969),(235,8301967182756440096913),(239,725165861937872926),(240,12953387048),(241,123709823361169),(243,106113140924468),(244,1013416031312355400),(246,36573695684920389966995481),(247,828762948294221974),(248,7563957791725995524232),(249,139103322104001),(250,125354929586273),(257,10773132750418941878293),(258,10773348923201055662084),(259,95119098552372),(262,92919806599220),(263,125905424130100),(265,95118829854772),(266,125905692565556),(268,125905155432500),(269,774711505958502453),(271,1026913085091250229),(272,1026915284114505781),(275,8377402773764978944750638573338649),(279,36573769426860688531464212),(294,130868618329269356340879401),(295,9224480052667988934815),(311,113954688291365544941494313),(313,17614096561584327188257083269163991089),(315,32038858770779428822024222),(318,1103486374659940518),(320,12130544221903226470881691335905116169),(321,1012738319093416726301094592516),(322,12483674284),(325,20106723535092572172644969163262205974),(326,16711803070),(327,66527768879149),(328,62871780477338521422676100),(331,75566940591446269479944222),(333,103915459944500),(334,14020394791363998097500),(335,1031445274436993171),(340,517287690242321588260938783469957099823164),(343,544971292731105302),(345,31132422692011236290584601),(347,1711436585126035507),(349,1026930673116053545),(350,9445859000898815402159),(352,74357461319985226751139983),(353,8264857501485405077600),(354,556767922868677045860537319183153266753561),(355,4611924736697375596552),(356,4612172457769041264669),(369,12483698833),(373,77378373745326616365760657),(374,1153034218039156909),(376,125907236134964),(380,7084410009151618744464),(384,1878068121399894035),(385,562985691509088278),(387,9002857885867223318580),(388,12282388532),(389,12550823988),(390,2582836938384003751958),(393,75566940623001156505264275),(394,138549740404857),(395,562985691240636447),(399,9076640358562769764518),(401,103916265316404),(402,101715899752500),(403,633901773380099974109601497140),(404,846777896022474804),(405,9002839868169239298100),(406,9002857885867223187508),(407,9076653869361651695668),(408,9002857882567748780084),(409,136901614297140),(412,16980418780),(414,127008962437172),(415,1860025133172187158),(418,46691668915608259886914172856651989014),(419,7708107968795103833177070395465788),(420,4612231007312170688537),(423,2150098843603716459575852614696964),(424,855785096552431766),(428,3579082725447514112020),(430,106115288719412),(431,101717107875892),(432,100616321048628),(433,106115557187636),(436,855785096552194183),(439,15090697696476712345620),(440,106115288604724),(441,106115557072948),(442,136902151184436),(443,101716168220724),(444,136901614182452),(445,4612140932571649646633),(448,140751381536944),(449,1387141674270367764),(450,7084382990302365024309),(451,9150449853405433495605),(452,9150418326557834805301),(454,9150449853404493840437),(457,12953509940),(458,2007092),(459,12819341489),(461,4611933745545897779222),(463,125909249400884),(464,16712114228),(468,14698143901),(471,1711436584052023325),(475,1441187619047596049),(481,16443547700),(482,106115557081245),(483,1026926276277510208),(484,9002853371271070253108),(485,1033125767164584837124),(487,1135012671898484789),(489,139101174472756),(490,11363685274753373151252),(491,9335151505514958430376),(492,8117436684477735870612),(493,9002857885867558862900),(494,1035927981531652233),(495,126457260343417),(496,139100905988253),(497,126458938065017),(498,103915527053364),(499,9002839868169843277876),(501,1135011021691519029),(502,138555176222816),(505,14610298723676822274079),(512,11732412989545260654622),(513,9445746396615687790737),(514,106115691282591),(515,12953575596),(516,1031430430359216180),(519,609138741132487128346504085672),(524,63145470000283397004500115044417675293),(525,8523220018653901873302),(532,11806208975238779478053),(534,7416460400330923974791),(536,16980582638),(537,32946918298147842523758608),(538,138546787024920),(539,1126035162746331297),(540,8458527445005698071776068515569700),(542,1153045213423599773),(543,900803496478826520),(550,80273342496835),(551,137454926880927),(552,1126035162679435454),(553,8449514110450958409861),(554,138553767764175),(555,108311694327940),(556,109411205955716),(557,116008275722372),(558,124804368744580),(559,12101951365465422479368),(560,1396151622304178207),(561,9224480032327627948166),(562,1040457420219203752),(564,1099005318041018569),(567,1031448572971753524),(571,1031437028100153513),(574,106115557081140),(575,32040334654432609967423492),(576,2150158270771006118239077379776518),(577,12027736546106405347334),(581,1098981674178469940),(582,139100905914420),(583,126457663250566),(586,51177306242105847302383458256748224518),(587,138555176222792),(589,14352044306644888641580),(592,1035937875659530264),(594,567040014014388068044948021284),(597,8449559153043764707381),(598,828762948294066228),(599,125352446287913),(600,13208620918393862373446),(601,15053020595190753755202),(602,9003042544998361391238),(603,112709740839044),(604,1022420481855488052),(605,103374594873658707395420182),(606,113809252466820),(607,4989987806310481871583679715098759),(608,15237452008780970213426),(609,120406322233476),(610,100615985537171),(611,869295344739147911),(617,9076734946800334897311),(618,127008962355252),(619,1153051260737855664),(620,8194355942810861777645007886712854),(621,140753461944496),(622,1116985073477656616),(623,3763460089243790000132),(625,4612122911576070422557),(631,73752998423703007046066348),(634,14647043593583743614985),(639,1026930676807442462),(642,126035128867268016761905172),(644,8043721778971679006760),(648,10331113540513914478617),(662,8375677594009993519254),(665,1031427681110229044),(667,123158725329017),(676,9076694405056833142919),(677,208915598630972),(679,1153052361859924141),(680,127008962437295),(683,1441187619047546897),(684,16779108542),(689,1022418281489924148),(691,1026930678418055222),(693,1117016417478754424),(695,633900866279821317423186026629),(702,124809335308436),(708,2150175601931556113565676156059679),(721,15436906723),(726,7674624745370176069774),(729,129757741613220),(732,92370050850869),(736,591804859687790478531419766951),(740,75564874335441879613825181),(741,1026926830597570717),(753,783720903834050612),(754,227056332455986),(756,208915598770267),(757,127008694001823),(758,14462535618802949144606),(764,940944446718709452740103675948),(768,2072781),(772,1071971074282225837),(774,797224555756265524),(776,1108012517295775942),(782,11363757328498919055401),(783,15089999660526313381934),(788,77682302390743850795761800),(795,1071986468787331217),(802,8449437541009076674612),(803,136354542321688),(805,153933708468232),(806,7121271975399778410631),(807,871568124268240326990485913624),(817,37364062767750901858131373211341114172228130357252),(822,16979959860),(823,127007486189734),(825,1153060607593136180),(827,5030641754480161604681891822338100),(828,9002880406064718839860),(830,74357461319985228361810054),(837,140752992362686),(838,127007015796808),(842,1108012517094449353),(845,139103590686889),(848,9445872513349582553256),(850,51177427936563469212387987541813526534),(856,940908182781512208338280988732),(857,990907379897016372),(858,77380587633871627314798765),(860,119697677108564913964982318),(861,8375646055617254277252),(862,869298094122147892),(867,17181819070),(868,2040039),(872,136904499298376),(873,139098422296600),(875,4237620758467674631520270278350074121695010856),(878,4612172460518827008029),(884,141304223694912),(885,3481897),(886,1769950938648330244),(887,1787965337157812228),(888,1860020734655873062),(889,1000287590675154025591431594006),(890,1823994134176776196),(891,1842008532686258180),(892,1153045213624901777),(893,15385147558008749203476),(895,3547445),(896,1121526064957112516),(897,178283314408939000453610389508),(898,3252489),(899,3318025),(900,544757093492074487237017059356),(901,869295344537772182),(902,17181565118),(903,8681180827411631937274374860775444),(904,3318031),(905,3350799),(906,3481873),(907,3547409),(908,1769972931565568044),(910,3252501),(911,725166955476254736),(912,11363757335096324431892),(913,1265580220942393389),(916,3449113),(918,3514649),(919,3547417),(920,106115556941876),(921,2629917),(922,16711983288),(923,3514653),(924,828760199649271860),(925,139101174489140),(927,3219749),(928,3252517),(929,51513548548462694989379256353932091396),(930,3350821),(932,3252519),(933,252559716987521837668862312452),(934,554009278781251606),(935,127008761110697),(936,1072088114281894175589920055334),(937,14499618272979467206722),(938,1783483730447679532),(939,14942340130748496445506),(940,1819512527466643500),(941,1842030525603495980),(942,32038674262801896899411984),(944,1176501089039917271056484411686916),(945,127008761307337),(947,13023964316573926596628),(948,3121461),(950,51177427936563469212387987540404125700),(951,1265541735216627734),(953,16948995716527066676862577939511820292),(954,292766964819312671),(955,3547447),(958,1139547059999326328),(959,1031445275041407124),(965,3547457),(966,3252549),(967,16710893592),(968,3252551),(970,140752992198846),(971,262470492037476332793191841836),(972,138003474841748),(973,3481929),(974,1040445326866243729),(975,80273342496875),(976,756685010740740136),(977,14610298737421724516418),(978,1026900988382969956),(979,900800198816596040),(980,864771401797632064),(981,262470492148165809933201719312),(982,1134987379439861884),(983,3383639),(984,8117513258868224868404),(986,824256599485046934),(987,609136019684333933425994301492),(988,269902968640626434001976442908),(990,828762948696850582),(991,819735405523927094),(993,1153060609338540252),(994,14905446628855839596585),(995,1035908187637710950),(997,3416421),(998,3449189),(999,3383655),(1000,1261048030455603207),(1002,32947139744644019507281964),(1004,139104731275453),(1006,684627416702812184),(1007,84672462872628),(1008,1008886589873487968),(1009,15504023750),(1010,48362899556350420451467316),(1011,657604719426961424),(1014,13909408048607880814645),(1015,1153027619828261021),(1018,1134992872366907445),(1019,125357748330537),(1020,567611759361722714666866220426568214568990),(1021,983018085378861543177628884996),(1023,4611978786491718869030),(1024,1117012568181407864),(1026,15790975927630359339028),(1028,9002839870917078843444),(1029,1400648624526098452),(1031,9298199470020815618220),(1033,9298023796647515365416),(1036,2398355985748178935833),(1037,140753998692397),(1046,8120721463),(1048,1265549982359281686),(1051,846773051796784138341539028996),(1052,567043036587551853609265463349),(1058,1842008533156159492),(1062,15503728823),(1064,10537312308),(1068,238057085739068),(1076,1837528577592639554),(1078,136902620020800),(1082,711649014467035166),(1088,1711436585125765173),(1091,983009018693486863787871092757),(1092,990897479460094016),(1093,9445872513349582356668),(1094,15503827137),(1096,114860570999345520677715990),(1097,1035953271506673728),(1098,4612230989719984816164),(1099,1031424930250530868),(1100,104465618534452),(1101,139102986166324),(1102,139103523373224),(1103,1035937878343884864),(1104,63475837256996001871011892),(1108,1153052361860325581),(1114,12618969092540065718279),(1117,123706333397032),(1118,869298094659068061),(1120,140754468700333),(1121,4422070426331027477288471005069352),(1123,1031427681043161140),(1124,1112492474402766900),(1125,139104932405300),(1126,1860043276456370198),(1127,9445804917019276189748),(1128,139103724363828),(1130,8523251547150365376678),(1131,623989487800123290906336002184),(1137,8707894634869595381927),(1141,9335160520958738415800),(1147,69219268309697920373457052),(1151,126459139006505),(1153,828762948696899734),(1155,66524816064572),(1157,41543364945224170936755318475294425141),(1158,421967749342159461738577318738276605116420),(1159,1040437073481826344),(1160,127008962519209),(1162,1116972980930379896),(1164,125906430500916),(1169,262474118076930293647676858374),(1175,75264081897717704300724277),(1180,1711436585125773371),(1184,5756068781163868618805),(1188,51177428023221085793878941840464576518),(1190,2398324453952106733576),(1192,7121289979352054923316),(1193,9150490359409638965264),(1194,5111711971772292256281481385705525),(1195,3383607),(1196,2287643984011888607240),(1197,2287643992258225815572),(1198,3416445),(1199,4612172460519632535612),(1200,130857387319462),(1201,1261030437329993745),(1202,1396149973036736534),(1203,1396149973036736543),(1204,81922609283096),(1205,130857387475110),(1206,11363757328498918924313),(1207,15503769766),(1208,31132533372474577626800150),(1209,833250051756654632),(1210,31243054494587022070383069002168034681112586502148),(1211,74960817064825511073480744),(1212,136902083149888),(1213,105561169920064),(1214,8053653528),(1215,9224471039422762508340),(1216,3416349),(1217,2892061),(1218,851272699623800885),(1219,105563720261696),(1220,9150310206077084893214),(1221,1445724207111176252),(1222,139104597278908),(1223,141303955292224),(1224,119860794826885),(1225,4219238902654275056262650025615400),(1226,140752991912095),(1227,123155570753608),(1228,10268442696),(1229,900819987944882217),(1230,103366442246196),(1231,828762947891486870),(1232,106115154108468),(1233,828762948696793238),(1234,105563384512576),(1236,3514721),(1238,4611978786491584626724),(1239,123709823385745),(1240,833231906056503320),(1241,14020390255875379257397),(1242,702645114753835061),(1243,3456759802610970293228846808983953707041439748),(1244,1031425481684066356),(1245,1035953273654157408),(1246,869283249036443676),(1247,170978420703292),(1248,14020088505352482988085),(1249,86321931657268),(1250,74356059173768746019110964),(1251,1026926275069550656),(1252,119996218070693340279676946),(1253,139104932520105),(1254,36572441306326677258969110),(1256,990907380232396852),(1257,1261037035473543173),(1258,121509860581509),(1259,58337607600936672474423449),(1260,16980418756),(1261,137451437220012),(1262,4219253766397522424581977686638737),(1263,633899657833711630902858481830),(1266,1026904286044692504),(1267,11438305440069153259539),(1269,188021186174995),(1270,544965795038658580),(1271,855785096552530070),(1272,7379517371482253041727),(1273,544746211462394819574118883380),(1274,6198831172421740118044),(1275,833250047327371304),(1276,73752924488084831673155636),(1277,3416373),(1278,2213848007114865426452),(1279,13909408032111985074196),(1280,609140252252868158485553291414),(1281,12819292332),(1282,2398346974700297912356),(1283,1153045213423591581),(1284,1000352269719158944693316149265),(1285,3121273),(1286,66524816048176),(1287,2398355982999265452054),(1288,1139531666702352538),(1289,1035927981128622134),(1290,125909249630372),(1291,63144820480369490933441471402446692412),(1292,85838345315539249942134796),(1293,869295894495019144),(1294,8781690611767021191318),(1295,4612235510912603635741),(1297,702629719711735836),(1299,4612235510914415722556),(1300,1387141674270367780),(1301,16712106168),(1302,1396149973036736550),(1303,9002839860471583375411),(1304,140754468397215),(1305,981897982155882520),(1306,208924121587804),(1307,2150183025642303247206571399487492),(1309,1711436585125773363),(1310,9445804942310728138925),(1311,140753461969069),(1312,9297978754047796494389),(1313,140754200477880),(1314,16845750444),(1315,37782916652445147639242774),(1316,1261038133911388168),(1317,1153052360383717552),(1318,720663361554112654),(1319,4612231007312170688532),(1320,9445602261634255151261),(1321,193528073035868),(1322,1711436585125814331),(1323,9445868003702573760684),(1324,842261101920100502),(1325,69219046903725342667604021),(1326,1261030437330010129),(1327,5030592229623706998099229381623828),(1330,1441220604597764125),(1338,7674552683927042113669),(1339,135255903920318),(1340,1261038134985170951),(1341,2629913),(1342,9224227824150620070042),(1343,1396151622304055327),(1345,1117018059967357001),(1347,30528070408622419048865812),(1348,1396146124611698710),(1349,6653234531235587542521142030417928),(1351,4645216556329540111601434193338502),(1352,125909249327237),(1354,2398346971949840908296),(1355,1261048030589820950),(1357,1261037034399662085),(1359,10367484533577781297172),(1361,62870636653085369849487502),(1363,29319845655362830996938769),(1364,7637807818416556523665),(1366,9224480056518695641235),(1367,114860939934220949031329852),(1368,135255903658143),(1369,62871669679760696973426833),(1371,130855843766437),(1373,1135032463845720185),(1374,1441187618913329169),(1375,51177306242105847302383458256748167174),(1376,7674633752569565028488),(1377,86871620378757),(1379,77380587633871626241040558),(1380,900799093062967305),(1381,77379554359465331444269213),(1385,8523251547150365376687),(1386,188030649950230),(1388,1261038134985170961),(1389,75564874335441879278280861),(1390,869295895434641574),(1392,1035937873578754089),(1393,126457259958313),(1395,1035953265466482729),(1396,7010550965916021211271),(1397,125354594213929),(1400,62870636617056572025143429),(1401,6752283037535315345553),(1403,1008926177124515936),(1409,15385147558008279416877),(1411,77379554359465331444195487),(1412,16980582590),(1413,1099004218328064201),(1414,139101174472878),(1416,66524816064560),(1417,9297978754048064987190),(1418,140753998692524),(1419,9298194926832661831741),(1420,9298059818841827450941),(1421,11438134382452713906198),(1424,6752265019837868179496),(1425,1153056756215414943),(1426,4612230989720118878237),(1429,66526963794000),(1430,127008962437289),(1431,9445602261634255134873),(1433,140754468913342),(1434,2535563673063673692252236503261201),(1435,1139540462057037993),(1439,106115690315806),(1440,5030646706240392600735480630411414),(1442,126459139653753),(1443,126459138613289),(1445,981897982156210240),(1446,1396146124410396679),(1447,62871559003799854209179781),(1449,869298093987987615),(1450,30527775260712291088408584),(1452,208924121587772),(1453,122113314174702019414515753),(1454,208915598762076),(1455,1711436584052031547),(1456,5030552625516973389041000359534712),(1457,2150158270771006118245676664365097),(1459,9445602263833278406813),(1460,1540287702913064982),(1465,1711436584052072507),(1466,170427993604115),(1467,869298093987979421),(1468,66522131382292),(1469,127007553233072),(1470,11437850625441565941784),(1471,9445800424966601416864),(1472,118780872779649556926545964),(1473,15503728830),(1474,108312969494662),(1475,1441220604597854239),(1478,11437229051169768464409),(1479,139104597016749),(1480,1135033563357347961),(1481,7637744768021773295756),(1483,869295345343078550),(1484,269902968788186869195566759980),(1485,564561412930539113078005571684),(1487,15504023718),(1489,29139474259987),(1491,135255903985854),(1492,9150287690829337731133),(1493,2398355985746165415956),(1494,16510361772),(1495,10330721647072387473413),(1496,1117019159478968361),(1497,1783483733065171010),(1499,137454926880940),(1501,1022421581635739802),(1502,1130538762374013094),(1503,1396149973036736537),(1504,1153056760510865606),(1508,1585335794821341201),(1509,12953534641),(1512,139104932888744),(1513,37782510824075525693349910),(1514,37782510824071675792039961),(1516,1153058960070656175),(1518,1153058960070533279),(1519,103911969529904),(1520,53198639737299335484866695),(1521,125357748715641),(1522,11437274089915626545177),(1523,11437445232199360462895),(1524,74960153112659740337406072),(1525,1697895546586849305),(1526,126459139391609),(1529,7674638256168252850309),(1530,129757875929264),(1531,1441187618913361937),(1533,1026930676673224732),(1534,1026930679089143872),(1536,14020088513050138124341),(1537,15053020599039044452418),(1538,6198822165229935296552),(1539,1787965339640979460),(1541,1135033565236396153),(1542,15503728817),(1545,11437445230550093045801),(1546,1878069771338743868),(1547,609136019573626447386241253544),(1549,869295894964723865),(1551,62870636653085369849487496),(1553,11806479192864413949969),(1555,129757876101284),(1557,6752265023136403062824),(1559,3456759802610970293228846919682433648594984981),(1560,16980123805),(1561,66522131382280),(1562,1035925232349929606),(1563,14020966716625669070893),(1564,1540276157235519513),(1566,8412372896833289904169),(1568,1153045213624926365),(1569,544969643463712790),(1570,767611684168060962188527058950),(1571,1387177408666705956),(1573,86871686840350),(1575,855784546461073558),(1576,140753998930110),(1577,17181425839),(1578,824256599887757462),(1579,139103590449316),(1581,299612319550725181515109826585),(1585,140754267152567),(1586,1013430876397641888),(1587,1153060608197492932),(1589,807160482324201356930176049158),(1590,1076487317957959814),(1592,120960977617050),(1593,66522131365896),(1594,140751381299359),(1596,1261048029516054545),(1597,114856402354971225879183420),(1598,127008962584740),(1600,139104731127967),(1601,140751515803838),(1602,14905446628856175190060),(1603,140754267463870),(1604,7010483411371519320201),(1605,15503999174),(1606,1585335794821365789),(1607,11363757329598631878681),(1608,981897982156128310),(1609,2039992),(1610,7563957791726800871560),(1611,1099008066954502340),(1612,9445809456357461164192),(1613,1135026966690889852),(1614,1035947774888738918),(1615,513162758637042475207382115998376980004868),(1618,1585320401322975249),(1619,125907236135081),(1620,9150485859658302169097),(1621,981897982156013608),(1622,15089733903615258664969),(1623,15089733919008555704326),(1625,17181302943),(1626,1261021641035620359),(1627,12819202207),(1629,14905446628856040955950),(1631,15385147558008749203492),(1632,1540276157436846087),(1636,1261037034802487321),(1637,783720903834050715),(1640,105015642783903),(1641,9445859000901499936902),(1642,86871619592215),(1644,11363649248705133297709),(1645,16980418748),(1647,106115691372716),(1648,135805055565988),(1649,13893116063),(1652,123625282997875907227754500),(1654,1153045214430617760),(1655,1013416031379972253),(1656,8080529675635695755414),(1657,1261048029516038161),(1658,9150409306713055330424),(1659,9150301217023463555192),(1660,1108012517094187174),(1661,153935319080980),(1662,9150337241971252297848),(1663,1139548160047980764),(1664,138549069316193),(1666,32040113230447829554610180),(1668,1157562008867749952),(1669,1126035160665809055),(1670,74960153085638142573183096),(1671,125907840344228),(1674,1035927981732978822),(1675,9297983259302731743356),(1676,6287809439765410196378456122703894),(1677,421967748551133104773085811962240074719254),(1680,8080394567646874599564),(1683,1153047412447191216),(1687,9445602257235134111805),(1688,153933708468244),(1689,1153060609606402205),(1691,15503991003),(1692,1950091627557322772),(1693,1153048512093036720),(1694,16980582607),(1697,507587455961990950708201242668),(1698,1139544860908576925),(1699,837764099362381959),(1701,1117018059967111209),(1702,1026943868463743017),(1703,125354594213991),(1704,1117002666804568165),(1705,562980193548083225),(1709,2213857015963387609108),(1710,2213847999418284015624),(1712,15504023687),(1714,623979815212817127169307402387),(1715,153934379556871),(1717,1010196854899879905402200621122),(1718,74959046177398833338679416),(1719,123709823377553),(1721,127008694149296),(1722,9445746396615687790749),(1723,103374595819414628270784519),(1724,1026907584579575838),(1727,1035920283473485848),(1728,1026913084218744856),(1729,1026920778719215657),(1730,1022421581367271574),(1731,188024743313430),(1732,2072807),(1734,17614238560735380225243086713983975468),(1735,1035953268822319128),(1736,4611978786491718869014),(1737,124809201172684),(1739,123158792175712),(1740,9150233644879728287753),(1741,136902620217416),(1742,247727118979637268),(1743,1035937877672796214),(1744,136900472733736),(1745,1139532215585407016),(1746,2398324456700751585302),(1747,136354542321736),(1748,136352931709024),(1749,100066162122806),(1750,139103053660188),(1751,83021248274452),(1752,262472608100382516163276816428),(1753,123705259261976),(1754,1387141674538803220),(1755,11807303351597028188180),(1756,2398346975800010727449),(1757,139104597016733),(1758,125908712800453),(1759,73752592446671712483852420),(1760,1008916275814727721),(1761,136352864862305),(1762,46525048821673617330527434279240220676),(1763,479170744280076426255537805137890456821804),(1766,1026926276277436457),(1767,11363649245956488470569),(1769,756690507426226204),(1770,126454441230433),(1771,270246217769000985),(1772,1117018059967356969),(1773,950363987329343654),(1774,9445854497302812041399),(1775,2398315440155648008200),(1780,1135012122142826652),(1782,1261048030589870105),(1783,1121522216464916676),(1784,270246217768968212),(1785,14499438108649850052614),(1786,1135033558257049641),(1787,1026930676404789272),(1788,1026944423521361944),(1791,122113314174702019078856733),(1792,125357815267352),(1793,92369580728360),(1794,1585335794821341257),(1795,37781330178397317089099784),(1796,2213857015964125831176),(1798,14610384314612012785730),(1800,1040457421293019302),(1803,11363757328497979400217),(1804,2535600813078240960559480024801302),(1806,4612230989720119058468),(1807,465557791212017646648774429441850196951065),(1808,3568500365629460897859111363821633588982595588),(1809,113949707990238809494560788),(1810,127008694206640),(1811,77378373754329416970010781),(1813,1031448572972048517),(1814,127008962625736),(1816,12953510060),(1817,16779108545),(1822,1031445274437066899),(1823,58337681387912967446855837),(1824,69219120722229034256801932),(1825,16980558044),(1827,8322490435),(1828,1026906485067948060),(1829,17181368492),(1830,77379296154597241260277784),(1831,1441220604597739537),(1833,1130534363857297580),(1834,1035937875927965724),(1837,8117504253867792375965),(1839,563016478237376565),(1840,563016478237302832),(1842,92367299223592),(1844,1135033558256656425),(1845,1135033563357347881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730340 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x225434788990cc9 0x89c15b86a7106a 0x1cbc4ae855d16f6 0x88c15c82bf0eee) (w 0x1fac3f4810b151e 0x11943408b9f0fe6 0x1a243b18d610fc6 0x32418a81f70be2)) (q (w 0x168463e8469192e 0x154235867500b2 0x1660d88543066a 0x2e9a033c46b13b1) (w 0x387410742278ca6 0x4e461942b983ee 0x185411342df9056 0xb7c2c6800086cf))) (q (q (w 0x329c65b854300ba 0x334a16fc46b00b2 0xb7c25382670c5a 0x15407f83670326) (w 0x19643298059066a 0x64e23585b30b42 0x21c43448a1f008d 0x1d342c6882b110a)) (q (w 0xfbc2038cb719aa 0x11446c942df8362 0x194c68785b30326 0x16465382df0cb2) (w 0x64e23585430002 0x221415c8bad10e1 0xae43fc43918ca6 0x1fcc37f83190fd6)))) (q (q (q (w 0x83c17e81f70d12 0xec445e88fa87a3 0x251451181bb15b6 0x28d41d2838f07a2) (w 0x257454489650632 0x1fcc3f587770dfe 0x1a2408080fb0206 0x196419a800313da)) (q (w 0xbf40fb85a10cc2 0xe461c88139041e 0x20d441482f316ed 0x212441582b901fa) (w 0xc641d2824b0722 0x7dc34487f30dfe 0x15742c6820f05fa 0x83c4f680f70afa))) (q (q (w 0x150c16f819303ee 0x1642358ca70002 0x148c52d41938362 0xec46f985ec85bf) (w 0xf444a289b7045a 0x1dfc2ae858d146a 0xad41c78223173e 0x25745df8a890632)) (q (w 0x3ec08187770dfe 0x27b43f987eb01ee 0xcd400180010d12 0xb7c17e81f70362) (w 0x1647158a15041e 0x4e433a81931616 0x1dfc2b98e4c871f 0x20a407b82f30db6))))) (q (q (q (q (w 0xae407e89ed106a 0x83c16f838f1092 0x28545858e2b03ee 0x16412581b10326) (w 0x16600085430cea 0x38c44ed83cf14f9 0x280c34e85730aaa 0x7dc4ae8c7a8327)) (q (w 0x1a2425283b50fd6 0x2124293855d08d6 0x393215cc5430362 0x150c0c986db08ee) (w 0x20d4179846b194e 0x150c41981b10572 0x2d9c43742b980b2 0xa742c683a51482))) (q (q (w 0x1a243f5895d0d5e 0x326a14ec6db05e6 0x17c414e88e70326 0x1b6c23b863b0702) (w 0x157402c800100aa 0xa76179846b194e 0x15414e85fb166d 0x239c25288d2853b)) (q (w 0x238c12f83528703 0x1eac02f8d0484bf 0x2cac0ae801d09d2 0x364c26485871746) (w 0x14b431a812b0c2a 0xe04501819304be 0x1fac397895d146a 0x19840fb86890fe6)))) (q (q (q (w 0x12442d785b30ca6 0x157402c80550cea 0xae42358ca70a4e 0xa7400081b100b6) (w 0x13143d6425f8a82 0x326c2c680ff110a 0x1a3c2a986a70b0a 0x12945a540ff8aba)) (q (w 0x1fd442a438f9936 0x404148838f0ae6 0x199417d8319063a 0x1bfc2d58675155a) (w 0x1fac4ae80ff0fe6 0x149c0fb83810d12 0x17c42fe821100b2 0xae40d8829d04be))) (q (q (w 0x11ac29d80550002 0x149c02c83810d06 0x3fe0fb829d0362 0x64c6c98615176d) (w 0x270446942b98cb2 0x28544ae82b911ce 0x17f434480ff0fd6 0xa740d8825f0be2)) (q (w 0x157402c846b194e 0x324430a86ca81ff 0x214c4378573196e 0x239c41983490b1a) (w 0x16cc32c85ff0572 0x33846878c57142a 0x150c02c800108d6 0x129c2428d7e84bf)))))) (q (q (q (q (q (w 0x185455b821b005a 0x20a42c085731466 0x1a243f58cbf0782 0x157402a846b1092) (w 0x97c0fb854301fe 0x22e452e8826853b 0x1fac397895d0d4e 0x4ac56180d90fe6)) (q (w 0xd5434485f10c5a 0xe3432e868f0b5e 0x38c472586cb044e 0x1a0c0c9800f09e2) (w 0xb425384b51406 0x11ac33a821b0016 0x15042a1855d00aa 0xa7407f825f0b72))) (q (q (w 0x1afc1c68c1681b3 0x194c330829d8db6 0xa6455b85af0c76 0x36413c80c90bfe) (w 0x150c02a846b0cea 0x6c407f825f0a82 0xae636d87ee81b3 0xd242c6885310de)) (q (w 0xe240d888e70702 0x97c0fb80d91066 0x42a0854301fe 0x1eb206cc52700b2) (w 0x326c26284d30a92 0x154c2c286a7110a 0x19d44bf846f0d1e 0xc24293855d0a76)))) (q (q (q (w 0x1a0c23582f11406 0x17c402a806701b2 0x66c3f240ff8bfa 0x221441384510b0a) (w 0xe940cb86af157a 0x19642d582970cee 0x1a0c29d858d01fe 0x1fac4ae87f30f16)) (q (w 0xbc450185410726 0x364033853102f6 0x11ac2a180010aba 0x65e2fe85f10cea) (w 0x3fc1d285ab0661 0x65c47d858d0d5e 0x1fac4ae83090be2 0x36403385310726))) (q (q (w 0x3fe33a80010aba 0x16042b98d0b1b25 0x23ca0cbc6590bc6 0x2c5a0cdc8a50baa) (w 0xd9c6c9425f9ba6 0xeec12f85810ae6 0x97e2ae86af0336 0x13a426685871731)) (q (w 0x15745ae8b2b186e 0x16bc18a825f0336 0x1fac3c5895d01fe 0x280c33a85a50fe6) (w 0x5ec19e846b05e2 0x3641c9805b0a62 0x1a242a080670002 0xcb4107838a80b7))))) (q (q (q (q (w 0x226450b83a50662 0x32dc2cb858b0b0e 0x21bc3c5895d1352 0x16343f987eb0fe2) (w 0x3fe00188d30d12 0x2c2c1d181790b09 0x194c142847d0bc6 0x2eb444c8cb30ca2)) (q (w 0x11ac178853b0cea 0x1634437817b8db6 0x19c47380ff080e 0x1642ae853100b6) (w 0x19d42a185410002 0x16e23580d905e2 0x36619286250885 0x194c670847d0b5e))) (q (q (w 0x101c5d686c71966 0x161c20c88d30db6 0x19d442888530b16 0x1fcc3c582f10006) (w 0x1fc44d487eb12ba 0x3fe0d888e70d12 0x42c10786951425 0x1dfc50a8b0b0caa)) (q (w 0x163443780ff0afa 0x16402d846b0cea 0x32dc06140ff8002 0x17fc01684a709e2) (w 0x2c2c32a810b05be 0x15f43bf8a150b5e 0x16c02a846b0cea 0x402c858d10de)))) (q (q (q (w 0x14c0e2419b81fe 0x17465384a7080a 0x2de463981e10256 0x734216881512c6) (w 0x44c71187bf11a6 0x1cbc0cd80f70246 0x163442987f310de 0x239c07f83490d12)) (q (w 0x150c23588330362 0x16602c800100aa 0x6a424384c70e11 0x53c07581c681ff) (w 0x3fc247845909e6 0x2932075c41f165a 0x258c22c84f30e3e 0x114414b85491b26))) (q (q (w 0x28542d986590cc2 0x388c39780eb0436 0x11ac1a486890fe6 0x14ac07b805b0002) (w 0x16420f81a90d06 0x364c0ea8aa881d7 0x36142288827071a 0x28542d989630cb2)) (q (w 0x150c235821b1172 0x345c20f86830a82 0x326a07fc06700b2 0x219c26283a90522) (w 0x28041b2888903da 0x1fcc39780ff0496 0x11ac33a85a50d12 0x345c20f868300b6))))))) (q (q (q (q (q (q (w 0x3ac02a806700b2 0x338c00940eb81ee 0x13141d488350fba 0x293c34488291c46) (w 0x150c23580eb1092 0x19c07b80590002 0x293c1d4882881d7 0x31ca07fc8491466)) (q (w 0x3fc23584a700ba 0x16434180eb09a6 0x407b805500ce 0x5e44ed40018a86) (w 0x1aea075c69d0ab6 0x343c41c852d01d2 0x11ac33a80011616 0x16420f805b00aa))) (q (q (w 0x28541b3800e8003 0x3ac00080351a1e 0x16420f852b00b6 0x2adc14e863a8003) (w 0x16bc2d986610532 0x9e465380c90bfe 0x15042a1846b0cea 0x3ae02c868300aa)) (q (w 0x152425f40018002 0xb2c02984a681ff 0x185c16e823100fa 0xc3c50a82850436) (w 0x15423580ff0cc2 0x1640758a030d06 0x129c076835a80a7 0x86c500826104ae)))) (q (q (q (w 0x1a0c02a846b0cea 0x54c02c80eb1406 0x3b62a1800100a6 0x2f620a7c367091d) (w 0x9741c682450db6 0x36141ad814f094e 0x3b450a86590cc2 0x150c235805302a6)) (q (w 0x434180550a82 0x602c80eb1406 0xac50a814f094d 0x11ac000800b006a) (w 0x1640758a0300aa 0x42d084ee8003 0x14ac02c867501d6 0x129c2788bb68003))) (q (q (w 0x42c16f85ff005a 0x28542d78b0b0cb6 0x19d4000857d0efe 0x16402d805508d6) (w 0x14e50180fe8003 0x11bc32a852508b6 0x16c02a857d0efe 0x4184846b05e2)) (q (w 0x36bc4b4405b80b2 0x280c34180ff065e 0x11ac1788055064a 0x402d80f70612) (w 0x14c22e40eb80b2 0x49c0758ce1142a 0xbc4184805b022a 0x11ac02a80590002))))) (q (q (q (q (w 0x338417880528003 0x14e50a866108d6 0x32dc02ac58d1105 0xbc429d893100b3) (w 0x16e000854108d6 0x11ac67082f11759 0x1c9c2b28c1481d7 0x21441d2815910ca)) (q (w 0x19d44fc853301ee 0x4a076c5b30be2 0x3b41c5829108a2 0x239409c805b01d6) (w 0x150c008800b00a6 0x14ec498849112fa 0x343c67085410002 0x285432c846b0b66))) (q (q (w 0x114426988008023 0x1642c68883029e 0x31f467082f10cb2 0x24c400885b31a1e) (w 0x11ac29d85410002 0x19643604011942a 0x16cc315862319c2 0x462358a150022)) (q (w 0x392a029ca030d85 0xbc432c8bb70c4e 0x159452f405b88d6 0x24c407b885110ca) (w 0xeec33c88f881d7 0x1f044ae86af074a 0x15742b988650b2e 0x16bc2f880eb0efe)))) (q (q (q (w 0x141c0da810b00b6 0x19d427c85190a1e 0x429d89310a86 0x44107846b0a82) (w 0x3ae2a9897e80b7 0x13142f18be9189d 0x16344418cd119ea 0x24c429380eb0b0a)) (q (w 0xc2435185410a76 0xc9414f891481d7 0x33d434184ad01fe 0xbc42c6888319a2) (w 0x24c4184821908d6 0x3ac29d85410002 0x4410c805b1616 0x433a846b05e2))) (q (q (w 0x103c170863481d7 0xcf4204835d0f6e 0x30d431a40ed8612 0x2eda0a7c40f06a6) (w 0x3bc5dd41538cb2 0x185c4ed82451682 0x24540a7832302a6 0x1504000854301fe)) (q (w 0xcf410c846b05e2 0x16ac07686590612 0x83c02d80eb0ca6 0x11ac1788a030022) (w 0x185c32a80c280b7 0x219442885e30efe 0xbc402c855d0aca 0x24c42c6888308d6)))))) (q (q (q (q (q (w 0x30e00085410a76 0xb2c27b8487048d 0x233c3b180bd0c5a 0x19d42d78b0b1002) (w 0x178c30b83a900b2 0x44107858d1106 0x24c402d846b05e2 0x3ae00085410a76)) (q (w 0x3ac32981970af9 0x220c23582f110a2 0x150429d89310b1a 0x2abc3cb40eb8002) (w 0x1c8c1fa895d0f92 0x5744ac87270e5e 0x1f4c3c58a6481db 0x129c23c85bf04a2))) (q (q (w 0x182c11480ed00ba 0x16742d082271286 0x161c18189471226 0x1bd2076c3bb0272) (w 0x29e400e851113d6 0x1e2c39787af1bfe 0x17c435788070ffa 0xeec2c580ed0b5e)) (q (w 0x19d406180eb10ca 0x25f409c89471226 0x4410788b700b2 0x11ac178805b11ca) (w 0x1504000853b1262 0x11f406c40c38922 0x32cc36385af0efe 0x2eb436d86530caa)))) (q (q (q (w 0x19d42c6888302f6 0xbc400880590d46 0x429d893108d6 0x406188f90a82) (w 0x1f2452940598a82 0x14644128a5d0e5e 0x4410788b700b2 0x24c402d88e50272)) (q (w 0x44be853b0a82 0x214443240118922 0x442ae85650efe 0x16428785070216) (w 0x14ec2a080011262 0x44033894e8023 0x220a008c5410002 0x4242c683ef049e))) (q (q (w 0x17c44e088070f16 0x1645d688f880b3 0x28542d986590bfe 0x14ec498846b19c2) (w 0x4033894f0aba 0x239202dc0110a82 0x318c43283ef02da 0x19640da85730d8a)) (q (w 0xa642d7863b0ca6 0x1b6c23586750bfe 0x44033894f00b6 0x1504000849112fa) (w 0x21946a988e48187 0x3664a785730326 0x22dc17b8d991ab9 0xf0408084771a4e))))) (q (q (q (q (w 0x1b6c4a788650b0a 0x1604386880081d7 0x30c20380d901d6 0x14ec248897d0db6) (w 0x150400080670022 0x2092061c05b03ee 0x23945e484c516c2 0x311c514886504e6)) (q (w 0x285c40386ff1c2e 0x165c44182cd09f2 0x162c2c3858d085e 0xed465f87830f82) (w 0x16c0fb80c312f6 0x25f42ae8067129e 0x24c44a389130922 0x442a080010a76))) (q (q (w 0x311c5e4827280b7 0x201c5b086ff104a 0x165c4418a17098a 0x162c2c3858d085e) (w 0x124465f87830f82 0x19e1da89471226 0xed40848401085d 0x147c0818ce88187)) (q (w 0x1ca421c83210a22 0x1e0c3c287af13f6 0x25f4489846b0f02 0x25ec00883b50a82) (w 0x311a06cc4910002 0x30c5cc8a550ed2 0x2d8441280d917ee 0x12cc4418779098a)))) (q (q (q (w 0x16942c5858d0ea6 0xcd41da89471226 0x25ec03385610abe 0x449880110922) (w 0x42a033c53b0a82 0x19d43bf857d1616 0x2eca061c05b08d6 0x26a406cc6ef1792)) (q (w 0x35743b5805f00ca 0x209406180f70642 0x251c48985190a0e 0x25f44bd8ba3076a) (w 0x429d89310922 0x2b52075c0110a82 0x1d943bf84a70f5e 0x382451480f700ba))) (q (q (w 0x11ac47281391ab6 0xed42a0897d00b6 0x1244000897b0022 0x197c35840ed81d6) (w 0x257418c84390c7e 0x44235867513f6 0x1bfc40381ac829f 0x15940808e1702b2)) (q (w 0x10bc166806710ca 0xcd40a787830e4e 0x251c1da80eb01da 0x12444be897b0022) (w 0x14ec2a080011262 0x19c19c894e80cf 0x7dc02d85410002 0x3b63718c6681d7)))))))) (q (q (q (q (q (q (q (w 0x11240cc894103dd 0x53e66f83650886 0x3dc0a78d9d11c9 0x150c69382df0efe) (w 0x16c0fb849112fa 0x329c00885410002 0x3ac179821108d6 0x1520a7c0eb0db6)) (q (w 0x1520a9c1a302e6 0x3fc0da8153039a 0x304a0a9c389081a 0x103447282fd1016) (w 0x1b6c221416d87de 0x16e471e891502a6 0x19843298299130a 0x250c0b685ff0b5e))) (q (q (w 0x1dfc07b821b0192 0x150c0a788b70956 0x3ac33a846b00b6 0x14ec498801103ee) (w 0x23920a9c5410002 0xf041228df106b6 0x54c43289b51282 0x16bc329866102da)) (q (w 0x3242ff80f71286 0x12ac10d877f04f2 0x253c0fb849112fa 0x11ac02d80eb01da) (w 0x22dc00885430cea 0x3260008541029e 0x85c3bf86551759 0x16c07580c9006a)))) (q (q (q (w 0xf141c484428193 0x188c30b862501fe 0x1702075c6db0d86 0x101c3618c550c2e) (w 0xf046f888e50db6 0x3dc08980e910ca 0x129c36d8cd281d3 0xae4da81290056)) (q (w 0x48c48a840701d5 0x1b0a015c0e90056 0xac3158623080e 0x31f4670849112fa) (w 0x198432c8c57129e 0x28542be85b30bfe 0x150c02d846b0192 0xae00085410022))) (q (q (w 0x3942c5836f0965 0x1641da855f0ac2 0x25f445b802b12f6 0x24c44a389130922) (w 0x253c67080110a76 0x19642a0800118ae 0x15f407b85b30bfe 0x16c23580c9142a)) (q (w 0x12cc00f88448057 0x3942c5818902b2 0x1641da855f0ac2 0x12444be897b00ce) (w 0x14ec49889471226 0x315c4a78ce10022 0x17fc32c85410002 0x28542be80f70b66))))) (q (q (q (q (w 0x16602d846b0192 0xd4c2298e3d1a19 0x150466f8365035e 0x198467080110002) (w 0x17fc02d8a150afa 0xbcc23580c90b66 0x88c3b740678056 0x48c4bb826702b2)) (q (w 0x37c41e088651c7a 0x19c472813905fa 0x12444be805905e6 0x462b894f0022) (w 0x28542be80f70a82 0x92c02d846b0192 0x359c657402b8056 0x94190405986de))) (q (q (w 0x964c089fb030a 0x1634166899310d5 0x22e445288ad1cc2 0x25744d486d680b7) (w 0x1fcc3f587f10f16 0x22e400d88b70d12 0x60c45688a5114e 0x2c2445b40678b26)) (q (w 0x32620f86a31cca 0x78406480671b41 0x3a41f188b681d3 0x32403388ad0bd6) (w 0x10f405d40c983c2 0x32442781cf0db2 0x2f8a05dc41f0d06 0x19da064c8b70a86)))) (q (q (q (w 0x268c1c683e50426 0x1e84324865d0246 0x8fc1208559148a 0x6c4033884f098a) (w 0x2d0405d88ad116e 0x2ee0f08683083e 0x2ee05d84dd1161 0x6f424a82fb13dd)) (q (w 0x2294453838d076a 0x3a645b882f03c2 0x9dc49c858b1731 0x3ae15888a71166) (w 0xa1c7278af31021 0x15842af80ea81db 0x10ac158827716e6 0x1e2c0d488b3141a))) (q (q (w 0x1a243f5895d0fe6 0x78445240eb9cca 0x3ae19a80eb01ff 0x4a65f6800107bd) (w 0x4a20a7c6d90e19 0xfbc36c86c70c1e 0x1e2c0d888130856 0x54e45286890fe6)) (q (w 0x78c7128a3f05f1 0x38b430784ed029e 0x4a45f186d90fc6 0x7840a985790a76) (w 0x4a42c588ac8253 0xcc410a85e282a7 0xc2442883e502db 0x3a4457823d072a)))))) (q (q (q (q (q (w 0x131405d87a11682 0x228c00c8683083e 0x4dc09c884510d6 0x554453812b0266) (w 0x16c306899282e7 0x20444518509098a 0x18c02f88b51156 0x1fa43d787f30eee)) (q (w 0x163443583a90d12 0x22b40f08067109e 0x134a02dc1b10252 0x22844ea859709f2) (w 0x2e144ed865b0a6a 0x1a243f889a91cca 0x2c1ca84c50d06 0x19c42785e304fe))) (q (q (w 0x163443581b103c2 0x151a0bdc129115a 0x1a3c355855d13a2 0xcc41d289db0cb6) (w 0x1a1c2f1827f02f6 0x1a243f5895d1cca 0x784033884f02aa 0x22b42c6886b0362)) (q (w 0x5ee18483950252 0x5ec14d82130661 0x22b40f08067109e 0xc241ca81b10252) (w 0x61610a833082f7 0x3ac11e83a502d9 0x3b405d8b41115e 0x11e40bd8c2b0f42)))) (q (q (q (w 0xe54184800913d6 0x1e2c7328687114e 0x740aa87e90f5e 0x57402d815901ee) (w 0x229434487f30e5e 0x21ac262841f0d06 0x784033884f0b1a 0x3ae0d88129115a)) (q (w 0x9dc35c88691271 0x3ec15886ef0dee 0x4241da81bd1cc2 0x229c45988a301d6) (w 0x257437f878b1cca 0x5642c681530fd6 0x1cbc0ae805b003a 0x78445286890fe6))) (q (q (w 0x248a075c129115a 0x2a240de80fb136e 0x3b615789cd05fa 0x1c1c23d8bc900e5) (w 0x5b66428e1f0f2e 0x12cc38282c500e5 0x393c61b85611766 0x2418289eb02da)) (q (w 0x2734157804701da 0x740ae805b01d6 0x399445388b302b2 0x1bfc39787770f16) (w 0x1ebc3f5895d0fe6 0x1a243f889a90fd2 0x78445281b100ce 0x4a4456858702a6))))) (q (q (q (q (w 0x165c27e88aa80b7 0x158445780e90022 0x228c259841f0176 0x4ac09b813902e6) (w 0x16342c3886b00b6 0x784033884f02a6 0x1a1c45388b302aa 0x1bfc3c581b11cca)) (q (w 0x26a43f5895d0fe6 0x4a445686890fe2 0xe541f389028023 0x20bc4fb8309023e) (w 0x2fb202dc8a30022 0x2b4c02d8b21112e 0x108c033884f0e72 0xc241f38a030362))) (q (q (w 0x228c4fb811f072a 0x4a44568011105e 0x1604461405b81fe 0xea430689f30146) (w 0x147c66040738bc6 0x6423986630d66 0x301457440a38992 0x43445580a30f42)) (q (w 0x16045d984b30a86 0x162c45388b30992 0x2745c940a38b0e 0x187c5fb409d8c1a) (w 0xc0c05dc4b30eb6 0x301404e88111792 0x32ac05e81c50256 0x22cc15684210146)))) (q (q (q (w 0x161c2c583a9114e 0x2c44168861e8147 0x1d5c2598c850856 0x1cc14388111792) (w 0x162c2c380a30bc6 0x19c435884f13ea 0x16c07f84230b1a 0x6c445388b3023e)) (q (w 0x1fcc3bb878b1cca 0x1fc44d487e90f5e 0x20bc09488ad0d12 0x161c3ab405b8022) (w 0x2f246e38c8509f6 0x2e62039c3b50856 0x157c2c580c90b4a 0x1cc13b8b731272))) (q (q (w 0x6f4730842b0562 0x1a1c45388b31792 0x25743f986ff0f16 0x1a243f889a90fd6) (w 0x20bc0d48129115a 0x78445283b50022 0xea039ce6500b6 0x2a8a01dc5810a2a)) (q (w 0x2aa452c8cb705c6 0x2dc2868a75180a 0x1cc408803b1956 0x4441781c900b6) (w 0x22b4701884f0752 0x78403340118252 0x4a445681b10022 0xfdc0a08a0e8023))))))) (q (q (q (q (q (q (w 0x16e00888ba8077 0x10c43e186151b45 0x6c335867b0d9a 0x4445b805b115a) (w 0x6e36f86a08023 0x259202dc51b0805 0xd1a022ca2d008a 0x10ba033c4e9076a)) (q (w 0xdf40084073818e 0x6c429e89248147 0x1b2464e40c78a76 0x36244a140c99002) (w 0x15ec2b680c881d3 0x1a6c00883d70bae 0x173c07440c98ce2 0x324074c53d1276))) (q (q (w 0x31e0f980c70362 0x25943a383f51701 0xbf400280e3188a 0x3260d880e8800b) (w 0x243419d852116d1 0x24c2071c3350006 0xfec4b340e98a7e 0x10fc0008d8e81d7)) (q (w 0x2076c8410003 0x231c00840018b76 0x81c1d284b881ff 0x3604483835f0e9e) (w 0xfbc0768e5f067a 0x3b6501840d106a 0x171a086c58f0b11 0x702094c5c518da)))) (q (q (q (w 0x74455441418392 0x1fcc3c582a882a7 0x1fc44d487eb12ba 0x5ce2ec893082db) (w 0x24a20bdc26d0021 0x177c2ec80110c8a 0x65e39883288327 0xcaa0ccc20f0021)) (q (w 0x178a087c10f024a 0x66e560860d183e 0x68e324865d0659 0x101c14282bd0885) (w 0x10dc3078bb0835b 0x854103893b0022 0x232407086db035a 0xc2c4a8819f0346))) (q (q (w 0x24a20d7c5450d7a 0x81c00885db03ea 0xc2c36d81ad042a 0x1af407081d30346) (w 0x67c46481af015a 0x30c28e40ad92a2 0x295c26d86391906 0x11f420381e70c2e)) (q (w 0x14fc05683d306e6 0x1b6c05683631796 0x1ee03d8010815b 0x1aba056c11f0159) (w 0x42061c3c10aca 0x286c00840e184d2 0x38b46068a4a833f 0x68e36d87e30c1e))))) (q (q (q (q (w 0x38ca0b9c6c902e5 0x1b6c69d8af70d3a 0x5cc48d888d181a 0x24a4488846482e7) (w 0x5ce208840d02e6 0x136c5bd8c8315ed 0x5cc361869d181a 0x5ce36d860f0d02)) (q (w 0x6b6111847912dd 0x12ea0d7c4911331 0x170c2e284790446 0x6b41a141c78272) (w 0x71c11383ef17d6 0x1ddc340860f0272 0x6b63f487af0fe6 0x1db20e9c6030d69))) (q (q (w 0x1bfc21581a70562 0x28343f9803f0f16 0xecc3448c7316f2 0x9c1e5403f8202) (w 0x1166218045034f 0x1f1a0f0c2270b89 0x76463241e78ba6 0x404543801083b3)) (q (w 0xdd41bf82fb0f4a 0x1f6447586651116 0x115c22e80d30cf6 0x1a5c0e9840708b6) (w 0x24520e9c7ad0dc6 0x5c0e981ef8362 0x74e3d686711862 0x7ba0f9c5d90f4d)))) (q (q (q (w 0x74c51981ef8a8a 0x1eb425b84c3097a 0x7be0f787ac83a7 0x232c44e88f70035) (w 0x1b7c01b853d0a82 0x12f426181b11002 0x2f4200dc7ad096e 0xf344854037925e)) (q (w 0x36b434b867b131a 0x1efc09c8da5002e 0x200400d80371396 0x116c22b845d0362) (w 0x19c425b84c3097a 0x1f740e987a90f5a 0x17643d2401b83de 0x74e3648d08806f))) (q (q (w 0x35a0f7c3950915 0x179c4d940d78d06 0x83e0ea842c83eb 0x13a109c6d919d9) (w 0xc244e2404f801a 0x14e3418052842b 0x2e6a10bc5e10fa9 0x17845cc423d809e)) (q (w 0x93e1da8504848f 0x4a2012c1050049 0x59464441298d02 0x14620a805082cb) (w 0x13620cac43b0329 0xb94008425185fa 0x97e173801084bb 0x42130c2e90021)))))) (q (q (q (q (q (w 0x81c00842098412 0x9a616d8010840f 0x42136c2f30021 0xdfc008427386da) (w 0x9fe1b2801084f3 0x42148c3710021 0x954008429785ea 0xa6616e801084ab)) (q (w 0x4212dc25b0021 0x234008408b8116 0x23e0478010811b 0x42042c0850021) (w 0x1dc00840818102 0x1f603e801080ef 0x42106c20d0021 0xd7c008429d86d6))) (q (q (w 0x8c61188010853f 0x42119c2330021 0x8ec0084235846a 0x8e611c80108477) (w 0x42105c20b0021 0x22400842118422 0x95e12b80108113 0x4212cc2590021)) (q (w 0xddc0084237846e 0xaf61bc80108553 0x42132c2650021 0x9ac008426384c6) (w 0x46133801084d7 0x912121c24b0485 0x92c10e42458496 0x86e125821a843b)))) (q (q (q (w 0xe2a10fc24b043d 0x92c1c642678496 0xb6e1258388858b 0xe1a16ec24b0709) (w 0xed4072424b8496 0x2c44145842a81cb 0xb7e33a85b48517 0x16d2170c02b0f4d)) (q (w 0x86a172c3c30332 0x19a438085b50546 0xb9e11c85c68547 0x1acc18587390b09) (w 0x6c351853f1c3a 0x12dc22d81f708ae 0x882174c2850986 0xba43d480ad0fc6))) (q (q (w 0x82c01b42e988b2 0xba2178c5430f4e 0x79c1788257046a 0x1fb2174c5430f4e) (w 0xbc644a86890c7e 0xba43df823903cd 0x24520f3c5430f4e 0x79e0f382e98a8a)) (q (w 0x1e9464585cd0f8d 0x116422e85470056 0xb943d242f3922a 0xbe60518b2e85eb) (w 0xc1600d8a0b0d5d 0x11040ce839d0301 0x157418283a513ae 0x5c08c81dd0a6a))))) (q (q (q (q (w 0x14fc3f085030dba 0x9ac04587e70156 0xbc43d480a304da 0x17c42fe845b0986) (w 0x16bc0fb81e70416 0xac33a82df0f4e 0x2ae00d845d08ae 0x2ac3d2854303e5)) (q (w 0x177c17087a48157 0xafc12141818bb6 0x2ae0c080aa833b 0x117422b85d905e9) (w 0x2ac2a187a70302 0x77634282e68157 0x30f2055c0ab05d1 0x11642e141e78546))) (q (q (w 0x1a220f9c45d0c1e 0x1f9a121c3b513fe 0x34c467988751ade 0x1f7434487f30e5e) (w 0x9fc22442bf8156 0x7f420582df84da 0xb861c183210f7e 0xfbc2058bbf0f7d)) (q (w 0x2452173c0ab0fba 0x14ec3d3853d057e 0x245401b87a6857f 0x36fa01bc53b0a7a) (w 0x3dc22b80370cea 0x17c40544037857e 0x176463186ad0f4a 0x385c3df863f03ee)))) (q (q (q (w 0x1bfc4ae8c8f12da 0x1ea434487f30fd6 0x5c08083c10486 0xdc2ae85790b32) (w 0x14ec29e87a7122a 0x6c05587dd08ae 0x6ec64f8a88806f 0x18f407d8139177e)) (q (w 0x9fc35482e10f7e 0x22045bb8449074a 0x7f4100826d0b4e 0x1fac4ae86ff03fe) (w 0xb9c1a48017039a 0x1f7436d858d10ea 0x1ddc226879f0156 0x1f8400d86890fe6))) (q (q (w 0xac2a340a9806e 0xdc34380a90f4a 0x9b45bb40a98156 0x9fc51487be8377) (w 0x9b45bb8449074a 0x2a40c081cd0db6 0x5c2c6887505ce 0x1ddc05587dd0692)) (q (w 0x6c34487f30dfe 0x5e3d480370fc2 0x2a637282791485 0x2a415185cf0f49) (w 0x1b2406987c70cf6 0x115c3d48017122a 0x17dc4af401788ba 0x12cc64284fd0ac2))))))))) (q (q (q (q (q (q (q (q (w 0x4d42c586f70dea 0x40c07d85410f4e 0x4e40798df10b0e 0x113413987bf05fa) (w 0xed405587dd0f3e 0x6c01b87e1002e 0x79c64986c90f8e 0x117422b86c90f8e)) (q (w 0x1f1413786b8802f 0x1a9407d86f50dde 0x1646b389d30fb6 0x1bfc397878b076a) (w 0x6e3f5895d0fe6 0x3ec3778e0d0d71 0xac41da89490206 0x1a040f940a98212))) (q (q (w 0xdc00b82f281e7 0xaf451540178156 0x1e9a01bc0170742 0x1f1c01b85d70a82) (w 0x5b201bc9150d92 0x13a43f5895d0a96 0x5b63f889a90b2e 0x1f1a0f3c7771635)) (q (w 0x1e9401b85cd01e6 0x7cc0c082e483e7 0xdc22b845d002e 0x21ec02788208303) (w 0x176c49e404f90be 0x7c18e41f38056 0x2e42100c10302b6 0xf2121cabb1c22)))) (q (q (q (w 0x24f460585db0472 0x8dc1208df4807b 0xf6015803c8483 0xf455d8b9f1721) (w 0x17fc613403d8482 0x1a142d0867c8483 0x90e55d8b910486 0x90a0cfc27f033d)) (q (w 0x280c46a426f8056 0x6041108311053e 0x27542be85c48547 0x245c01f88670c1e) (w 0x6433786851296 0x212400cc8fb08da 0x83401a819f0a86 0x127455b402d805a))) (q (q (w 0xb4151860f12de 0x24f42ed8c0b0486 0x127c4b7402d84de 0x24f42ed82430022) (w 0xd6016826f1816 0xd6c0778bdf0745 0xb343428a03148a 0xa14187826d11f6)) (q (w 0x382077c2610532 0x62151c29d011e 0xd6c0958b7901ee 0xa1418786851406) (w 0x224070829f1092 0x98415180ef0f5a 0xb401a826d0532 0x24f42ed8c0b0486))))) (q (q (q (q (w 0x82466f401984de 0xb613f80e111aa 0x27c12f808101bd 0x2061ca8330806b) (w 0x31cc3f9801f1a71 0x4041d98689007e 0x8e401e8018807f 0xf614b81f08033)) (q (w 0x3be4a386c9127d 0x21020f8c2910885 0xa12121c6c90a8a 0x9aa12fc2610532) (w 0x9fc56e426f8472 0x11c42d942a38472 0x2cc12242bf8bfa 0x37c02480da848b))) (q (q (w 0xb860918cf48093 0x139415080330435 0x21440cb40338b6e 0x30e42de8a88832f) (w 0xca10dc6410272 0x602019c5130bfa 0x9c10242a180f6 0xeb417f8c470636)) (q (w 0x602172c73f0e32 0x23ba089c1230226 0x51c0c0412382e6 0x602174c14d05cf) (w 0x942179c149028a 0x265a128c757180e 0x8ec4b542f58ba6 0x8341b042ff8912)))) (q (q (q (w 0x53411b870a860b 0x16841088a90829b 0xa14187802c862b 0x38412e82690442) (w 0xca2016c23904d6 0x38208dc11b041a 0xa12110c17b1a2a 0x280c18783510462)) (q (w 0x9840bd43219206 0xc4411b80368647 0xda192c9a3133e 0x7140b781711a8e) (w 0xbd449840378382 0x51c04c42f58a8a 0x26603d80850302 0x24aa196c5431b81))) (q (q (w 0x2e5a0b9c17305ea 0x1c642f642f58622 0xcee1d68db4865f 0xbd21a3c4eb0a71) (w 0xb9c19042f5828e 0x23c0bd820b0422 0x24ac4dd85d31236 0xb9e14e8239046e)) (q (w 0xa74173809904d5 0x2662a289310d06 0x60470e811f0325 0x23c04281f71236) (w 0x24cc135826500f6 0x23bc2a289310362 0x2e7c494419382e6 0x246c2e985d91256)))))) (q (q (q (q (q (w 0x38740fb8011011e 0x6c449981930552 0x5cc47785451262 0x38a047c09911b6) (w 0xe5408740e3866e 0x1ec04282590302 0x173c2ac892a8327 0x32dc0cc89291236)) (q (w 0x77c0688879040e 0x1fcc3bb822314fe 0x7dc70e811f0d12 0x151449881b11266) (w 0x5a40d7817311de 0x387408f820d0586 0x29fc43c817b03ee 0x1a243f987770446))) (q (q (w 0x151449881b11266 0x5020d7c17311de 0xb54532885d02de 0x1d441f78143157e) (w 0xed417e8a2d1512 0x64c0c082c3103e 0x6bc03d80850116 0x1bfc3c5892d1202)) (q (w 0x88c53f887916ea 0x24cc34487f30eee 0x23bc2a289310362 0x6f455f416f82e6) (w 0xbf454487510286 0x2dd40b782a9076a 0x1bfc4ae808f0446 0x1fcc3f5878b0eee)))) (q (q (q (w 0x240404c88db0d12 0x24cc0b988ef125a 0x23e2a289310362 0x32dc544812b0281) (w 0x217443c811702e2 0x1e2c3bb8a6514fe 0x5cc47786890fe6 0x151449881b11266)) (q (w 0x398418240998446 0xc8411b81470302 0x96c12a809911b6 0x151449881b11266) (w 0x266166817311de 0x21e20a0c683063d 0x5940704007800e 0x5c470e81f7196e))) (q (q (w 0x299442e80070bc6 0x236c34487f30f16 0x24cc0b988ef0282 0xb342a289310362) (w 0x98412f82990132 0x39841544007811e 0x23bc04782cd000e 0x24c40d8893302e6)) (q (w 0x1514498832d0a8a 0x1de03b8be0800f 0x26ec2e9802b1235 0x8c410a408f9256) (w 0x23b204cc37308fa 0x8dc0cf41418056 0x183c17f416580fa 0xa14103817a82df))))) (q (q (q (q (w 0x2e0a026c233009a 0x8d467c41718826 0x17fc130863a82e7 0x6be51f8e528327) (w 0xa120efc60f1c4a 0x79421e421584ba 0x2104647886084ab 0x794713425b928a)) (q (w 0x210463c88228587 0x13413242e7923e 0x3ae07580e6809b 0x54009800f0301) (w 0x136c009c50b001f 0x183c69b826d16f6 0x15d42388032802b 0x912019c6590c92))) (q (q (w 0x82c1204245816a 0x197c2b7801685ff 0xb0405e80b90cb2 0xb0c309823f0596) (w 0x2e62058685098a 0x5e03d8085002d 0xc1fb81310515 0x1d043eb40bd866a)) (q (w 0x32540074131840a 0xb060fa894a8517 0x1302096cdb70259 0x2140c042cb8a9a) (w 0xf2414c804d02f6 0xf0c08789c3022e 0x17e2087c1990552 0x314400741178262)))) (q (q (q (w 0xc1636c814f0263 0x21f218fc0b7001d 0x93a05ec93f017a 0xbc2127c33b042e) (w 0xfcc10b8741040a 0x257437f81bd170e 0x1a243f9878b0fd6 0x1a4c08b8c4685e3)) (q (w 0x93c08182f104ee 0xb943af82d91792 0x26a4506842b0562 0x257437f81bd0fe2) (w 0x1a243f9878b0fd6 0x2aa40074117876a 0x6f2127c1d119e2 0x25743f986ff0f16))) (q (q (w 0x17cc4e042d98fd6 0x1ddc16c813e85cb 0x1fcc37f87211c3a 0x81c19142d98d12) (w 0xd341cb826285e3 0xcb6111801084c7 0xcde5bc8cad18e5 0x1b6c23e8de918a5)) (q (w 0x20f21a6c73107a6 0x97c1374355800e 0x23540a38417002e 0x8e44b0829d143a) (w 0x19840ee41478c1e 0x15c09441dd8546 0x8e4206835103ba 0x15e151866104fe))))))) (q (q (q (q (q (q (w 0x3ce03e808901e5 0x5f2094c6811781 0x5f634081730cb2 0x77614c823504d5) (w 0x41c022849b0e35 0x9c34487f30eee 0x7fe0ff8005800a 0xa663a489e70ddd)) (q (w 0x2654094825f1479 0x34dc30786811562 0xa6c0c241298db2 0x381408641858786) (w 0x24ac19e8928821b 0x35ca14dc5d50bb6 0x1b643078c87035e 0x103447d41af8a2e))) (q (q (w 0x35840ce435b91ce 0xbf430e419d973e 0xd7e1d68b5e86bb 0x2832086c2b10219) (w 0x6a1b0c2d30772 0x52c127401b859e 0x27403f828a849f 0x9361da824c813b)) (q (w 0x6e50681bd0035 0x1b6469b88a9001d 0x11470e428b8c1e 0x2f9c0968158808b) (w 0x1b4140412d85fa 0x11602287208503 0x5b2167c571001d 0x4b20b6c3bb0aca)))) (q (q (q (w 0x4b65d78383074e 0x214a1b1c1990021 0x5ea1b2c8db0692 0xbc49342118422) (w 0xd9e00188d910ee 0x1c821b2c3651065 0x20d470e816d000a 0x163f986ff0eee)) (q (w 0x156411381731489 0x5b4414436b8c1e 0x2aa1b6c087106a 0x76c64a40ab823a) (w 0x20ec01589e4823b 0xdc611c896e86df 0x72c64a831f01b9 0x22c18fc29701bb))) (q (q (w 0xdde286800e86eb 0xde614b8c9501ba 0xde21bec2311619 0xdfe02e83798396) (w 0x1cb44fd87890319 0xdd4412418d8e4e 0x20921bac4f90a06 0xc7e0da8953063e)) (q (w 0x4ea012c0250f05 0x221c5d5413b876a 0xe162eb89428703 0x3a1c3c02b1bb1) (w 0x73c10986d9140e 0xe2613f8cee839f 0x9fc1a8837d0885 0x16042b9800e86a3))))) (q (q (q (q (w 0xe2e5c9880086fb 0x1e243e480670b2d 0x1c9c396872f12ba 0x36c060863680cf) (w 0x337c15282a70092 0x7ac17584490816 0x1112024c6e70a36 0x1b6c17c40c1880a)) (q (w 0x7ae1c2892481b7 0x29440e6825d0181 0xa965228bb68183 0xa9e13283dd02f5) (w 0x7120abcca902ad 0x346a122c34b048a 0xb2175c13905fa 0xa8c188827f01e6))) (q (q (w 0x255c2c682ea805b 0x33ec4fe8725077a 0x31c43289310202 0x23e44a3894f1862) (w 0x562151c13905fa 0x32bc0c440e581ca 0x162c5d984b309ea 0x8e42e242f98b0e)) (q (w 0x82c0d2434b8b42 0x1c9432188cc834b 0x4cc1da8d3113fa 0x23e40638546871b) (w 0xcfc6978382871f 0x56c393872513f6 0xe762858d748723 0xf121d6cd53108d)))) (q (q (q (w 0xeb44328b771966 0x1b6c49285d704da 0x15ac28981d8875b 0x35c400854719c6) (w 0x1b6c67183ad11ca 0x23e44a1838f129e 0x3c43f7886483b3 0xbf4492807105b6)) (q (w 0x253c00a884711ca 0x3262078c6e71b12 0x184461385c30ad6 0x14e449d84790b42) (w 0x385c32181f703fa 0x36244a7884712da 0x1c943d7872713f6 0xe741708050871f))) (q (q (w 0x15e417b8bcb07b2 0x14634286e70172 0x2194080838f02b5 0x1a1416f807100a2) (w 0x262437380f10816 0x23e40ec8dc31262 0x2e642389250352 0x3c613686e906a1)) (q (w 0x10a0ecc1cd1c7d 0x20940b5855d153e 0x142c0eb81c10b36 0x7120ebc8470202) (w 0xbec0a8841b017e 0x15ac02d8847058e 0x14443283c103ae 0x253c16f807103d6)))))) (q (q (q (q (q (w 0x24c44c480c70dce 0x4ac49281a91b86 0x2e409c88e50816 0xa8a028c8f9108e) (w 0x111a02dc8e51aa6 0x73436d84130b96 0x211c015805b10ca 0x376447c826d00a2)) (q (w 0x16e4a180510056 0x7343f7819516a5 0x2194015826d0db6 0x36244a788e51aa6) (w 0xb6c15c40b9908e 0x23946a988650172 0x16c6c4894f108e 0x67a02dc05111f2))) (q (q (w 0x33d405cc2310112 0x23e420580f1161a 0x20041768b22817f 0xfac671868318a2) (w 0x9b42058443017e 0x23e436d88f904fe 0x60205fc05b00a2 0x2fc26281d90172)) (q (w 0x59413f826d0816 0x2e602d805111f2 0x2e44a1838700a1 0x14647c805b109a) (w 0x15202dc95701d5 0x1e6c54540b980a2 0x24ec39580f70cea 0x32a42e7815d0722)))) (q (q (q (w 0x31040f1810b09f2 0x15e410986e704aa 0x21940f2892508f6 0x14444181330736) (w 0x23e442380c7129e 0x2b7205fc0b91262 0x1b1c32e860b0962 0x2da4320840d18c6)) (q (w 0x55c39287af0f9e 0xe2402488650202 0x11ec05f88e504fe 0x14444181331286) (w 0x2e449886e7108e 0x5447c826d124a 0x23e405c89310dce 0x30342088aca817f))) (q (q (w 0xe6c4a188651706 0x4cc47282db0bae 0x1b9c42380511106 0x2e449880c7129e) (w 0x14605f892511f2 0x14442681eb017d 0x2e46d4405191f2 0x38145d9405180a2)) (q (w 0x1d5c2b080668173 0x4e46c88c8502ba 0x211c4a3891311ca 0x107c0f040bf80a2) (w 0xa1414380bf0472 0x161c2c5817d1562 0x1a043078d89129e 0x152432c8462818f))))) (q (q (q (q (w 0x2632075c5c512c2 0x19c0af40f187c2 0x2a520a8c1010aca 0x239405f813905a6) (w 0x161c02883b5108e 0xce406440bf8b16 0x253c2a38577124a 0x144c0c98a828193)) (q (w 0x1a0c20f8943060a 0x249409486d91c96 0x4046f888e50a8e 0x3241da884710ca) (w 0x8e45de415780a2 0x183c34086d9018a 0x55c441838d1286 0x21940808df111ca))) (q (q (w 0xed42a38847124a 0x73a0abc0510192 0x151c0b2c5790752 0x107c503830482fb) (w 0x55a0cac6d90d06 0x13e422f419f82fa 0x64c2ff820b0b66 0x73e23d85cf1276)) (q (w 0x183c69b8a3d12dd 0x9840e789430472 0x1e6c23088e51c96 0x192c392872b12ae) (w 0x14442386d9124a 0x146c37c41cf8a8e 0x220c36c81cf1952 0x151c4238157033e)))) (q (q (q (w 0x23942f5838482af 0xed443281011be2 0x24940ab80510192 0x5f60be8547108e) (w 0x24ec0fb82411285 0x1c45aa8ddf12e2 0x16c4728e4b0266 0x37b4392872713f6)) (q (w 0x1b644a3892502ae 0x5f442388830a8e 0x20020cfc0c900a2 0x53c36280330d3a) (w 0x109c2ee83ef1276 0x15e40f1882505ae 0x2394341819f10ca 0x1b644fd878900b6))) (q (q (w 0x37b439387250e5a 0x251c0ab817d1106 0xed42a38847124a 0x3692019c0510192) (w 0x220c51888e50272 0x14ec36789310b1a 0x21940198051108e 0x1cc26787aa8193)) (q (w 0x26a43c18a19191a 0x54440286fb0e6e 0xecc2c3858b0aca 0x14ec01940738202) (w 0x3244a780731262 0x1444a3891310ca 0x3260198491108e 0x24c42c68d451105)))))))) (q (q (q (q (q (w 0x253c338853b0b06 0x15841da818c82af 0x1d9c5e4417d80ce 0x1943778bb30ac2) (w 0x2d8452c82e2831b 0x4bc0c688250396 0x57c0ac812b026e 0x37c447284c502fa)) (q (w 0x161c1da89471226 0x1441d481b50b16 0x220c064884702ae 0x311a0afc0330b1a) (w 0x361c13b8c010b4e 0x11fc1688c85108a 0x10bc5fb87570966 0x1ebc3c485610212))) (q (q (w 0x1cb403389fb12ba 0x5f61da87270e4a 0x6362598561031d 0x250c0be815d108a) (w 0x251c489831f018e 0xea42c58587076a 0xac49d858d1106 0xcc064815700a2)) (q (w 0x211c0af80fb0206 0x311c5b1842e818f 0x19c4fd87890ac2 0x19e1da87270e5a) (w 0x19744008615089d 0x4ac25989a30992 0x2fc033815d00b2 0x244c06382c503fa)))) (q (q (q (w 0x162c2c38423128e 0x24ec2c688830752 0x3240ab80510056 0x63202cc033108e) (w 0x32fa033c05f195e 0x10bc25987830ac2 0x1840fe82cd195e 0x19c412831f01ba)) (q (w 0x6d40af805900ba 0x220c01583a91276 0x244c2c3858b0b1a 0x55c1da8847128e) (w 0x36a402880330192 0x29ec52e40338066 0x12642be4051957a 0x183c11c896f0b8a))) (q (q (w 0x150c01940598d06 0x30413483c480c3 0x9b460d406794a2 0x36a05fc0550066) (w 0x25cc05f40c184da 0x250a05fc8f90066 0x15449285d702e2 0x2fe47c80bf00c2)) (q (w 0xda063c01702d1 0xab4522403799ee 0x139c30d87970d96 0x44405540c98d02) (w 0x72426280c68157 0x31e08c829d0296 0xdf206dc07f1ad9 0x32541c540dd91ae))))) (q (q (q (w 0x464690895505de 0x108c2c980dd0066 0xe6450840dd817e 0x195438682851002) (w 0x26347218ac71182 0x32cc30086970ce2 0x21643e441118d9e 0x15743be8ca50e1a)) (q (w 0xecc08cc6cf0222 0x28da0abc925017e 0x32fc04b8109020a 0x1a4c3cb878b0df6) (w 0xb5416887c90f82 0x15942718ca5144e 0x251c4898157129e 0x161c05f88e50766))) (w 0x25e49285030b16 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,83571004727320),(1,1491011),(2,282122431758834972096877957590593240303489834388095000),(3,15033639008),(4,19949194611137382822494212),(7,14631420108),(8,792724804889280552),(9,123709689569484),(10,1153048513300930600),(11,689131016530862120),(12,9298199445277173030952),(13,34714868012691474802039460739067757809755853496345),(14,153933305790469),(16,1459208065542299657),(17,1139541562978214096),(18,11843079940438178873349),(20,515044718533180521813973803150),(21,1876169),(22,69823878703372086649724968),(23,309521583738395428196966457369),(24,8117414157133615939717),(25,136349643374645),(26,7674624745369370665000),(27,5030508050910256627334684238446712),(28,59243416400315122732539956),(29,292764215905869853),(30,7563885725885284810792),(31,36573917050359472051167257),(32,207261632897031),(33,10330505473189151449105),(34,51513832128344997015257493595840806936),(35,1697891148070354969),(36,8301904129064732852369),(38,56221839806623085169639464),(39,8412377381734373883920),(40,2398346968101550211089),(41,1153058959533727916),(42,136350046027873),(43,1040441478038872104),(44,8523386664485035081768),(45,68627642574071255702186833519189418009),(48,136352931708981),(51,9445602261633114284072),(52,10330505473188882989061),(57,2535563673063895057686369778507801),(59,53198639737299335484858408),(61,84121834545192),(62,110510113611816),(64,846774597487591476),(66,84121834528808),(67,548888),(68,110510113595432),(69,84122371432488),(70,110510650499112),(71,126458870571104),(74,22951780374),(75,41210124801911355922966365885813727249),(76,9076667382909312073768),(77,138554371768461),(78,4422001096852792162627135766306868),(81,106115288473640),(84,34714232425089356591255997983226084185466204266502),(85,10268876934),(86,12953264180),(88,9961593115210722435078),(92,119696643212684413867991106),(93,435582200996393643314639737743656855388177),(94,792351144206987336039570792473),(95,1116958684795633717),(96,106113409425448),(97,14020088505352818434077),(98,17181917415),(99,6752224489640378671144),(100,38385657307546604375678228841550528556),(104,9261130317296189997108),(105,16711688264),(107,140752186695839),(108,7139717697535322519683602168463364),(109,9150274191577006022776),(110,343045835169754552535590247303362728697909),(112,828753601908244520),(113,465557787682870939208435907218863359844356),(114,2535563673063673692247286687645716),(115,68627642574071255702200345418388545561),(116,136349710483552),(117,609138438937970757079710228646),(118,7047480478460130828312),(119,8053940326),(120,1139544860908773533),(121,1040442024640192552),(122,5866771763054439981108),(126,37783396411902403402858525),(127,1031427681042202664),(132,1441220604597878837),(133,14161658060),(134,479138343962291096286975459904363337973791),(135,1031410636598706216),(136,1139547059931832440),(137,10537312390),(138,10000425012),(139,20771641868174867419195380908071125017),(140,5132063696042587151023504919855121),(141,6936804518167793008680),(142,7563957790077264994440),(143,10268876852),(144,2150096369234905888838426198089758),(145,127008626180160),(146,12013690932),(147,10000310324),(148,127008693805096),(150,29233489781398232091543330195542810466743161659412),(152,1153056758363160766),(154,3800358072196891090951),(157,37781330187413862595395608),(159,421967749281309754024528143833368843452437),(160,125906966872128),(163,1040432129504616488),(166,869295343665209384),(167,15101190334),(168,309514328707733704326712074248),(169,7637807817866398056593),(176,138548733771828),(178,15100797085),(182,13909408034861166895133),(183,127007082995752),(184,15503728799),(185,1108012517094187048),(189,828759099466383400),(192,9798992004),(194,8449410521610939695156),(195,1026943868463743049),(196,20771337609740637238386355854442135560),(199,37782658542159797596684305),(200,37783433282871452972195881),(201,1153047412648288296),(202,123707340349597),(203,869295894159401012),(204,125905154768936),(205,62870046294222966287826996),(206,1040457420823248937),(208,16711688244),(209,127008962576577),(210,4949479940808499476245508418478120),(211,1365185175439756402694),(213,114859316620756203868667949),(214,207273444433945),(215,127008694149310),(216,2072697),(218,1117012568382709880),(221,869298092847112232),(222,940931155286215545140632002605),(225,788217906391629969),(227,846844687699090309777214332953),(233,141303955112000),(236,58337681387912967446847645),(238,1040432680737505320),(239,1153059508820123856),(241,123709823361169),(243,15976033424585263603734),(244,1013416031312355400),(246,36573695684920389966995481),(247,103365100068916),(248,77378373754336014173110312),(249,1135017615338446889),(250,1711473419906539573),(255,28317943562667428423004941529295202814494670782485),(256,93097618525725993520513029),(257,10773132750418941878293),(258,10773348923201055662084),(259,95118829191208),(260,95118829854760),(261,125905692565544),(262,90718635196456),(263,905329638645047431),(264,8449437544856561950760),(266,869296994543583272),(267,4021840609816753848364),(268,125905155432500),(269,103374595022301685495537689),(270,1026915284114505769),(271,1026911433608568873),(272,69520023849405603923410984),(275,15973769406),(279,36573769426860688531464212),(280,100617059360808),(281,96218475716648),(282,127005338427432),(283,100616522227752),(284,127005875298344),(285,127004801294376),(286,68916188101872450326896740),(289,16710942744),(290,4665424681974384059709015861633065),(291,32946918338680239438708780),(293,9150449853405432553513),(294,130870831952070099880812585),(295,61662227387340251060183185),(296,36264691438283164387078738691387941752613735071748),(299,101716034101288),(300,91820295004200),(301,762647235012634889993859817525),(302,106114751766568),(303,12483698728),(304,11879686184),(305,472950223541218124266982146088),(306,828759099600830504),(307,9150449853405433364521),(308,106114751782952),(309,828759099600601128),(310,12953460776),(311,8523224525002375233576),(313,136901614297128),(315,32038858770779428822024222),(316,136902151184424),(318,1103486374659940518),(319,106115288719400),(320,1480779323962796200058800211902473),(321,1012738319093416726301094592516),(322,12483674284),(325,127008962781390),(326,16711803070),(327,66527768879149),(328,106115287646248),(331,11879456808),(332,983018086707045130882353512452),(333,8264965570280584282153),(334,101717107744808),(335,101717106917416),(336,689131016531509288),(338,130854166053036),(339,69520023849412203543560232),(340,101715093651496),(343,544971292731105302),(345,31132422692011236290584601),(347,1711436585126035507),(349,1026930673116053545),(350,136901613223976),(351,15369609380),(352,1711506409751666741),(353,77379554359468629979152541),(356,4612172457769041264669),(357,1860040528415645746),(359,139103053660364),(364,20771641868174866238558723643757789208),(365,9150418326556760252457),(366,7084382990301290471465),(369,12483698833),(370,114852565004322344052203573),(371,84633293776101446645497878),(372,100615582834820),(373,6287809439765410196380105390145561),(376,828757448319205416),(377,87421443301508),(378,106115154256019),(380,170158797698995302372518159031927476207622),(383,127008962355240),(384,1878068121399894035),(385,562985691509088278),(386,135255031382206),(387,9002857885867223318580),(388,12282388532),(389,12550823988),(390,2582836938384003751958),(393,75566940623001156505264275),(394,127008962027560),(395,562985691240636447),(399,614084153359024889931694931984),(400,828762948294066216),(401,828757450198941736),(402,55617339926758732715720744),(403,633901773380099974109601497140),(404,846777896022474804),(405,9002839868169239298100),(406,792723703497818151),(407,32038895686787773401235486),(408,9002857882567748780084),(409,136901614297140),(411,15089981624134886653969),(413,1387177408666705940),(414,127008962437172),(415,1860025133172187158),(418,46691668915608259886914172856651989014),(419,188021991923734),(420,4612231007312170688537),(421,9076870067985376010280),(422,12953559092),(423,2150098843603716459575852614696964),(426,15033171992),(428,3579082725447514112020),(429,1135012117779841078),(430,11363757329598632009769),(431,1711436584052023349),(432,563016478237237289),(433,8449401510561984184360),(434,554652149480711595650594553909),(435,5111662451147889607531420501680153),(436,855785096552194183),(437,1108012514678243368),(438,113948342751048217326788632),(439,684613668645969944),(440,127006882062376),(441,106115557072948),(442,41210489828338376600585412824657371176),(443,119860794851473),(444,8043496574799511093288),(445,4612140932571649646633),(446,14832746653),(447,8043496574799510306825),(448,65968618546274668070615277861471461398),(449,1387141674270367764),(452,1013416031312650280),(457,12953509940),(458,2007092),(459,12819341489),(463,125909249400884),(464,16712114228),(468,14698143901),(471,1711436584052023325),(475,1441187619047596049),(481,16443547700),(483,1026926276277510208),(484,9002853371271070253108),(487,1135012671898484789),(489,139101174472756),(490,11363685274753373151252),(493,9002857885867558862900),(498,103915527053364),(499,9002839868169843277876),(502,138555176222816),(515,12953575596),(525,8523220018653901873302),(532,11806208975238779478053),(536,16980582638),(537,32946918298147842523758608),(538,138546787024920),(551,137454926880927),(554,138553767764175),(556,109411205955716),(560,1396151622304178207),(561,9224480032327627948166),(575,32040334654432609967423492),(576,2150158270771006118239077379776518),(577,12027736546106405347334),(582,139100905914420),(586,51177306242105847302383458256748224518),(587,138555176222792),(589,14352044306644888641580),(592,1035937875659530264),(599,125352446287913),(601,15053020595190753755202),(610,100615985537171),(618,127008962355252),(619,1153051260737855664),(623,3763460089243790000132),(639,1026930676807442462),(667,123158725329017),(677,208915598630972),(679,1153052361859924141),(680,127008962437295),(683,1441187619047546897),(684,16779108542),(689,1022418281489924148),(691,1026930678418055222),(693,1117016417478754424),(702,124809335308436),(721,15436906723),(726,7674624745370176069774),(729,129757741613220),(740,75564874335441879613825181),(741,1026926830597570717),(753,783720903834050612),(754,227056332455986),(756,208915598770267),(768,2072781),(772,1071971074282225837),(774,797224555756265524),(783,15089999660526313381934),(788,77682302390743850795761800),(803,136354542321688),(805,153933708468232),(806,7121271975399778410631),(807,871568124268240326990485913624),(822,16979959860),(823,127007486189734),(825,1153060607593136180),(837,140752992362686),(838,127007015796808),(867,17181819070),(868,2040039),(872,136904499298376),(873,139098422296600),(885,3481897),(886,1769950938648330244),(887,1787965337157812228),(888,1860020734655873062),(889,1000287590675154025591431594006),(890,1823994134176776196),(893,15385147558008749203476),(895,3547445),(897,178283314408939000453610389508),(903,8681180827411631937274374860775444),(904,3318031),(905,3350799),(906,3481873),(907,3547409),(910,3252501),(912,11363757335096324431892),(916,3449113),(918,3514649),(919,3547417),(921,2629917),(922,16711983288),(924,828760199649271860),(925,139101174489140),(929,51513548548462694989379256353932091396),(930,3350821),(932,3252519),(933,252559716987521837668862312452),(938,1783483730447679532),(939,14942340130748496445506),(940,1819512527466643500),(941,1842030525603495980),(942,32038674262801896899411984),(944,1176501089039917271056484411686916),(945,127008761307337),(947,13023964316573926596628),(953,16948995716527066676862577939511820292),(954,292766964819312671),(955,3547447),(958,1139547059999326328),(965,3547457),(966,3252549),(967,16710893592),(968,3252551),(970,140752992198846),(971,262470492037476332793191841836),(972,138003474841748),(974,1040445326866243729),(977,14610298737421724516418),(981,262470492148165809933201719312),(983,3383639),(984,8117513258868224868404),(986,824256599485046934),(988,269902968640626434001976442908),(990,828762948696850582),(993,1153060609338540252),(997,3416421),(998,3449189),(1000,1261048030455603207),(1007,84672462872628),(1009,15504023750),(1015,1153027619828261021),(1019,125357748330537),(1021,983018085378861543177628884996),(1023,4611978786491718869030),(1024,1117012568181407864),(1028,9002839870917078843444),(1031,9298199470020815618220),(1036,2398355985748178935833),(1037,140753998692397),(1046,8120721463),(1048,1265549982359281686),(1051,846773051796784138341539028996),(1058,1842008533156159492),(1064,10537312308),(1078,136902620020800),(1088,1711436585125765173),(1094,15503827137),(1096,114860570999345520677715990),(1097,1035953271506673728),(1101,139102986166324),(1103,1035937878343884864),(1114,12618969092540065718279),(1118,869298094659068061),(1128,139103724363828),(1130,8523251547150365376678),(1151,126459139006505),(1159,1040437073481826344),(1162,1116972980930379896),(1164,125906430500916),(1190,2398324453952106733576),(1195,3383607),(1197,2287643992258225815572),(1198,3416445),(1199,4612172460519632535612),(1201,1261030437329993745),(1202,1396149973036736534),(1204,81922609283096),(1207,15503769766),(1208,31132533372474577626800150),(1210,31243054494587022070383069002168034681112586502148),(1212,136902083149888),(1213,105561169920064),(1214,8053653528),(1217,2892061),(1219,105563720261696),(1221,1445724207111176252),(1222,139104597278908),(1223,141303955292224),(1224,119860794826885),(1229,900819987944882217),(1230,103366442246196),(1232,106115154108468),(1233,828762948696793238),(1234,105563384512576),(1236,3514721),(1238,4611978786491584626724),(1239,123709823385745),(1240,833231906056503320),(1244,1031425481684066356),(1246,869283249036443676),(1247,170978420703292),(1249,86321931657268),(1251,1026926275069550656),(1252,119996218070693340279676946),(1262,4219253766397522424581977686638737),(1263,633899657833711630902858481830),(1267,11438305440069153259539),(1269,188021186174995),(1272,7379517371482253041727),(1277,3416373),(1281,12819292332),(1282,2398346974700297912356),(1284,1000352269719158944693316149265),(1286,66524816048176),(1287,2398355982999265452054),(1295,4612235510912603635741),(1299,4612235510914415722556),(1300,1387141674270367780),(1301,16712106168),(1303,9002839860471583375411),(1309,1711436585125773363),(1311,140753461969069),(1313,140754200477880),(1314,16845750444),(1315,37782916652445147639242774),(1316,1261038133911388168),(1326,1261030437330010129),(1330,1441220604597764125),(1338,7674552683927042113669),(1339,135255903920318),(1340,1261038134985170951),(1345,1117018059967357001),(1348,1396146124611698710),(1352,125909249327237),(1354,2398346971949840908296),(1355,1261048030589820950),(1357,1261037034399662085),(1363,29319845655362830996938769),(1364,7637807818416556523665),(1366,9224480056518695641235),(1368,135255903658143),(1369,62871669679760696973426833),(1373,1135032463845720185),(1374,1441187618913329169),(1375,51177306242105847302383458256748167174),(1377,86871620378757),(1380,900799093062967305),(1388,1261038134985170961),(1392,1035937873578754089),(1393,126457259958313),(1395,1035953265466482729),(1397,125354594213929),(1400,62870636617056572025143429),(1409,15385147558008279416877),(1411,77379554359465331444195487),(1412,16980582590),(1416,66524816064560),(1417,9297978754048064987190),(1418,140753998692524),(1420,9298059818841827450941),(1425,1153056756215414943),(1426,4612230989720118878237),(1433,140754468913342),(1434,2535563673063673692252236503261201),(1439,106115690315806),(1442,126459139653753),(1443,126459138613289),(1446,1396146124410396679),(1447,62871559003799854209179781),(1452,208924121587772),(1453,122113314174702019414515753),(1454,208915598762076),(1456,5030552625516973389041000359534712),(1460,1540287702913064982),(1465,1711436584052072507),(1466,170427993604115),(1468,66522131382292),(1469,127007553233072),(1470,11437850625441565941784),(1471,9445800424966601416864),(1475,1441220604597854239),(1478,11437229051169768464409),(1479,139104597016749),(1480,1135033563357347961),(1487,15504023718),(1492,9150287690829337731133),(1495,10330721647072387473413),(1496,1117019159478968361),(1497,1783483733065171010),(1503,1396149973036736537),(1508,1585335794821341201),(1513,37782510824075525693349910),(1514,37782510824071675792039961),(1518,1153058960070533279),(1522,11437274089915626545177),(1523,11437445232199360462895),(1529,7674638256168252850309),(1530,129757875929264),(1533,1026930676673224732),(1534,1026930679089143872),(1537,15053020599039044452418),(1539,1787965339640979460),(1541,1135033565236396153),(1553,11806479192864413949969),(1555,129757876101284),(1559,3456759802610970293228846919682433648594984981),(1561,66522131382280),(1564,1540276157235519513),(1571,1387177408666705956),(1573,86871686840350),(1576,140753998930110),(1577,17181425839),(1581,299612319550725181515109826585),(1589,807160482324201356930176049158),(1592,120960977617050),(1593,66522131365896),(1594,140751381299359),(1596,1261048029516054545),(1598,127008962584740),(1600,139104731127967),(1602,14905446628856175190060),(1603,140754267463870),(1606,1585335794821365789),(1607,11363757329598631878681),(1609,2039992),(1620,9150485859658302169097),(1623,15089733919008555704326),(1625,17181302943),(1626,1261021641035620359),(1627,12819202207),(1629,14905446628856040955950),(1631,15385147558008749203492),(1636,1261037034802487321),(1637,783720903834050715),(1644,11363649248705133297709),(1645,16980418748),(1649,13893116063),(1659,9150301217023463555192),(1661,153935319080980),(1662,9150337241971252297848),(1663,1139548160047980764),(1664,138549069316193),(1676,6287809439765410196378456122703894),(1688,153933708468244),(1689,1153060609606402205),(1691,15503991003),(1694,16980582607),(1697,507587455961990950708201242668),(1698,1139544860908576925),(1701,1117018059967111209),(1702,1026943868463743017),(1703,125354594213991),(1704,1117002666804568165),(1705,562980193548083225),(1712,15504023687),(1714,623979815212817127169307402387),(1715,153934379556871),(1717,1010196854899879905402200621122),(1721,127008694149296),(1723,103374595819414628270784519),(1724,1026907584579575838),(1729,1026920778719215657),(1731,188024743313430),(1732,2072807),(1734,17614238560735380225243086713983975468),(1736,4611978786491718869014),(1739,123158792175712),(1741,136902620217416),(1743,1035937877672796214),(1747,136354542321736),(1748,136352931709024),(1749,100066162122806),(1752,262472608100382516163276816428),(1753,123705259261976),(1756,2398346975800010727449),(1757,139104597016733),(1758,125908712800453),(1761,136352864862305),(1762,46525048821673617330527434279240220676),(1766,1026926276277436457),(1767,11363649245956488470569),(1770,126454441230433),(1771,270246217769000985),(1773,950363987329343654),(1774,9445854497302812041399),(1783,1121522216464916676),(1784,270246217768968212),(1785,14499438108649850052614),(1787,1026930676404789272),(1788,1026944423521361944),(1791,122113314174702019078856733),(1792,125357815267352),(1794,1585335794821341257),(1795,37781330178397317089099784),(1803,11363757328497979400217),(1804,2535600813078240960559480024801302),(1806,4612230989720119058468),(1808,3568500365629460897859111363821633588982595588),(1814,127008962625736),(1824,69219120722229034256801932),(1825,16980558044),(1827,8322490435),(1828,1026906485067948060),(1829,17181368492),(1830,77379296154597241260277784),(1831,1441220604597739537),(1834,1035937875927965724),(1837,8117504253867792375965),(1840,563016478237302832),(1844,1135033558256656425),(1845,1135033563357347881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2730340 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dc014c029171d 0x4443be8c750a1a 0x19c414b86cf0c02 0x25c41281d10306) (w 0x28401e41058066 0xaac2f8895e82af 0xd404f820909f2 0x2d40bc8284806b)) (q (w 0x54c0e281c11002 0x14344ee415f83a2 0x165c4c1818a82fb 0x2fcc06a84f90126) (w 0x4206ac16b036e 0x2c54365862715e2 0xa1412483a30cae 0x1a742ac80d50386))) (q (q (w 0x32dc0af817d1002 0x60c0058157006a 0x253c2b2808b03a2 0x1ccc215400b852e) (w 0x24c1f7816b0316 0x2cc03b81c5037e 0x2004053803c8023 0x2d40ba8177050a)) (q (w 0x7440a981c50382 0x7dc19640358116 0xd41f789ad0ffe 0x2c67b80110302) (w 0x253c1e78565052e 0x20940e8808b020a 0x60c2118033012e 0x2fc47282fd0766)))) (q (q (q (w 0x2dc17780288017 0x1df40e88c750a1a 0x180408c8111104a 0x3632014c6710d9e) (w 0x15643478a270322 0xc0c4a183ef07ea 0x251c48985d7141e 0x2fc17e83b3124a)) (q (w 0x37fa01ac94f0aca 0x2ecc3ab8c07004a 0x36c0bb88010992 0x2cc0b580ab02d2) (w 0x244c0a981c50382 0x161c05f83b3128e 0x4ac01981d10b16 0x1a4c0fd834e804b))) (q (q (w 0x287c4d687ff050e 0x4f401283ef196e 0x15945538825006a 0x161c2c58029129e) (w 0x60c01989471226 0x249447282fd0766 0x2fc211800b0496 0xa7419183208017)) (q (w 0xc8404282090296 0x960a5829d064a 0x28428a8629089d 0x2d4725815f148a) (w 0x107c0a581d1038a 0x189c53b403580fe 0x27c0bf80df01ae 0x1fc01a827b05de))))) (q (q (q (q (w 0x7440e08683001a 0xaaa006c41f0296 0x29c3028e2d043e 0xa141718801048a) (w 0x5d40bb89a30f6a 0x2cc00681810622 0x2aa40e281c1016a 0x1594553882503a2)) (q (w 0x108c014894f079e 0x940a5841f0306 0x2fc01983b30016 0x1b3c599400b924a) (w 0x1b0430a877c801b 0x9636786971c86 0x220a005c00b00a9 0x26341d28d450eea))) (q (q (w 0x422014c6710b06 0x279a01ac3b51412 0x301c083852116d2 0x27ec3908a29004e) (w 0x1e043c189570f5e 0x1d5c38e8749006a 0x162c2c383b51766 0x1bec09f8cbe806b)) (q (w 0x1f042f985f70eee 0x1584702895f0f92 0x22c1bc403d876a 0x1dc01a882480ef) (w 0x244c1d48375007a 0x24940198155128e 0xc5c441800b10ca 0x9445d94035817e)))) (q (q (q (w 0x28142b081f903f6 0xed417e82d7154e 0x1bca01ec58b0b0e 0xd743908a29034e) (w 0x1e0c4ab89fb169a 0xed417e8b5b0f02 0x16b41f7803680ef 0x143405b824d14ea)) (q (w 0x132470288010f92 0x162c01e88250eae 0x72449289130b0e 0x1dc18b88830752) (w 0xbf4014894f006a 0x2fc00588e510ca 0xa64a3803302aa 0xd6338858301e1))) (q (q (w 0x219401480c700a9 0x33201bc0330016 0x1e1c0e28715015e 0x1bc28182d7157a) (w 0x36c05280dc807b 0x131401e8825049e 0xcc0e4841f0296 0xd44a783b5124a)) (q (w 0xdc00588650052 0x287a005c055017e 0x1d5c3cb8c850d26 0x2e030800a8053) (w 0x3a2012c6830049 0x312005c0330016 0x237a019c50b03be 0xd636482430272)))))) (q (q (q (q (q (w 0x354c09c897111f5 0xf62a18848806f 0x20a2030c5431081 0x14f4005406f8a86) (w 0x1fe2a0891e80ef 0x13140c082370c99 0x22403e81808117 0x36f42be8dee8113)) (q (w 0x35c20f828d001e 0x9cc52140938daa 0x4e44ad40978cfe 0x28613c8a2a813f) (w 0x2152053c00b0cd6 0x32044c340ab9bae 0x2c33d80ab1a66 0x336c4e340ab8d2e))) (q (q (w 0x2ce2c18e42815f 0x234c05783a50155 0x29c47788fb11e6 0x2c364898f012e) (w 0x29c069897a814f 0x29e005853d0016 0x205a050c0a10015 0x1cb463c815b06fe)) (q (w 0x23d40d483a90e1e 0x1f22055c9870272 0x13f47028a2703ce 0x162c2c384b30ac2) (w 0xde440b40af8272 0x2ba05ac05d00da 0x2c33d8135195e 0x2d40ae834505fa)))) (q (q (q (w 0xbf447a81a90752 0xdc42a80ab0272 0x2c36488f30d46 0x28447788d3130e) (w 0x2c04b80030cd6 0x34c4bc4037814e 0x1b5400580370143 0xde005853d0016)) (q (w 0x36ea006c3ef0019 0x206443080a7874a 0x19ec333800d141e 0x4e400586c9128a) (w 0x1a746a1800e8157 0x1b1430a82871296 0x162c3638b151612 0xfbc1f883f50b0e))) (q (q (w 0x27e0058003013e 0x32041d28db910f1 0x1a5c2c18d330d6e 0x25c404f83ed10ba) (w 0x19ac01b81390156 0x34f4098409f8016 0x218c65d881907de 0x4d437a80b30016)) (q (w 0x25c423d82fd0566 0x2ce30080370272 0x36f430a854f18e9 0x1b41bc8826816b) (w 0xa1c071406d80ba 0x1ebc19f8b230682 0x5743928cb312ae 0x11ec09c83a900da))))) (q (q (q (q (w 0xfb44338d011296 0x27c08180fb0166 0x2ac4b882fd0006 0x19ec01b81390016) (w 0x29c42d406d8016 0x125c0068a0f1032 0xdc335867b0a82 0x3603681390016)) (q (w 0x1e5a036c3b51be1 0x3c264809f9036 0x218443e83a9051a 0x2c33d86c9127e) (w 0x1bfc24a40a78b16 0x9c40fa88070b9e 0x29c09a8caf015e 0x364418183ef07ea))) (q (q (w 0xc2118587062e 0xdc1da813905fa 0x29e080800b0cf6 0xcfc3b285cf157d) (w 0x4d423d8139190a 0x32dc58a40ab85fa 0x1e042148318815f 0xfdc3b8895713f6)) (q (w 0xa1c057887917ca 0xbf409a86f50156 0x24ac49680fb0206 0xc33d806d014e) (w 0xdc1da800b0d92 0x13242c5809e814f 0xa341d4809f801e 0x161c1f783f513e2)))) (q (q (q (w 0x248442d8d910606 0x1b42a081011236 0x2c00180a70cf6 0x3600680370272) (w 0x10c43e18615059d 0x1b6300867b0cd6 0x29e006800b11ce 0xbe42b087671c09)) (q (w 0xed4072812f026e 0x26a41c080b88157 0x4243c287890e52 0x181426b40af876a) (w 0x1b141be800f0f32 0x19ec6598b23051a 0x381417c40b38752 0x2bc3c481371352))) (q (q (w 0x214c05983ef0212 0x2ac07b810101f6 0x21bc6598b2304c2 0xdc47080030b1a) (w 0x2c33d854111b2 0x1dc00688db014e 0x1fa006c00b012e 0x1b5400640378d92)) (q (w 0x1de2eb800d8016 0x24a203fc53d1255 0x14f448d85d10056 0x24d415f800e814f) (w 0x373c6718c5103ee 0x346443e8c4707de 0xd7402d80e7177e 0x1c9c39289fb12ae))))))) (q (q (q (q (q (q (w 0x19ec479893f001a 0x237c17e81d3006a 0x39a454b800b0d92 0x1b2401a81d300da) (w 0x37ba01ac00d0016 0xd202dc00f1b7a 0x1cd4573403580ee 0x108c16e800b0d92)) (q (w 0x175c0aa800d006a 0x2c01b8035801a 0x174439a86d08157 0x2c01a80d305ba) (w 0xd60558155001a 0x19fc47986e51bb9 0x2c364866b006a 0x2be0158d9a8157))) (q (q (w 0x2ae00685d70155 0x282059ce41001d 0x15f2050c00b0156 0x381c43080f706fa) (w 0xafc4a281f702a2 0x3c02d8dbd0c02 0xd420f828d01ae 0x24d436a89090142)) (q (w 0x1c46ea800b0d92 0x177400586c9001a 0x2ae00685d7001a 0x2ac00586c900fd) (w 0x28fc501407780ee 0x1ca03fc14f0c2a 0xaea039c8fd1242 0xdf401b80f70126)))) (q (q (q (w 0x249c006807310b6 0x107c146800f0c02 0xd436a854101ae 0x24e05080770016) (w 0x145405280b30575 0xdf404981891592 0x1804493807310b6 0x35c146800f0992)) (q (w 0x28401b800d083e 0x1b542a088fd1242 0xd603b800b006a 0xd4039c58d10ed) (w 0xd600580770a82 0x1dc01b80a70019 0x20ca006c0350016 0x90a01ac545012e))) (q (q (w 0x1de006800b0bae 0x324a049c5d71081 0x1b5403640979362 0x602050c00b00db) (w 0x6e40bb85650022 0x156c28e88290366 0x196430a83a918a2 0x14bc23a80b50a52)) (q (w 0xafc2d985b10c66 0x20fc0c9820b0bfe 0x32cc59182610b9e 0x21241da866b0cf6) (w 0x90c2c984910142 0x3404b86d50a8a 0xec09d40118016 0x28442480111056))))) (q (q (q (q (w 0x15140068097006a 0x4603b800b0daa 0xd641d802b107d 0x25f201dc03d124d) (w 0x343c7800d0022 0x1f443a5400b8016 0xd0408180fb056a 0xbf41178139177e)) (q (w 0x124429b400d8016 0xf60d889448023 0x2c0c3aa832f0ff5 0x1de17e895d06be) (w 0x85204bc23106a5 0xd4c220830f04d2 0x208a050c27f0816 0xc6a021c8610086))) (q (q (w 0xfc00540a59476 0x6600c88e6807f 0x16841a581c711cd 0x1ebc340860f1576) (w 0x1a243f987770fd2 0x6c40058491007a 0x29e00585df0016 0x212a008c0110015)) (q (w 0x9940fb8b071c2e 0x9fc02480430472 0x10e373826d0712 0x12644087b906bd) (w 0x237a055c0eb06e1 0x104c02182c304b6 0x1b644798cb304da 0x29c35180110252)))) (q (q (q (w 0x1a243f986ff0e5e 0x3443740438016 0x21f4438887300ae 0x1cbc3bb84910086) (w 0x3600586890fe6 0x10e091858d1255 0xb9c0f28579135d 0x4cc24888f310c2)) (q (w 0x1cbc664858d0086 0x2c344800d0fe6 0x15c00a890e80af 0x342c680430db2) (w 0xfc0b28860801b 0x1a2a021c90910fa 0x1ddc5df81c707de 0x1a243f487af0fe6))) (q (q (w 0x15e30786810016 0x19644ef826100a5 0x8e41a585c508aa 0x4a469b805710de) (w 0x10c340860f0db2 0x108c0fa86a30022 0x1a243f5895d001a 0x1d82008c00b014e)) (q (w 0x10bc0de80fb07f2 0x31e40318b870856 0x4cc3258d3100d2 0x29c00683b50022) (w 0x1fcc37f872f0f16 0x2c34487eb12ba 0x30ba006c00b0bbe 0x144c009401185fa)))))) (q (q (q (q (q (w 0x10e0d888e68027 0x14e1df83d50149 0x3600585d30019 0x13e45bf864f0245) (w 0x2df4319880f002a 0x183c0d186db16f6 0x20d413686d31092 0x1fc44d487f30eee)) (q (w 0x124400688410d12 0x4a441e40578016 0x21c23080051056 0x1b4c42488411086) (w 0x1a243f987770846 0x1a6005800d00ae 0x1a0411c80ed0155 0x32dc1b540a78c1e))) (q (q (w 0x1a441582870157 0x1a04053883308c2 0x15c34487f30eee 0x2c42086d31092) (w 0x2c2e9800d0922 0x15e2bf82ce801b 0x142c3ca807f0339 0x32034c6d91c5a)) (q (w 0xde2006c00b0bbe 0x22d4619407f811a 0x3ec54482b50e96 0x8bc09c8bbf0206) (w 0x1ebc3f987771c8e 0x23600586890fd2 0x16842a881a518f9 0x9fc0168ddb04fa)))) (q (q (q (w 0x234021835b0472 0x3401e868d11f6 0x316a046c00b0362 0x89a053c00b1c8e) (w 0x2a059c7630c36 0x44c02c40198032 0x8e4337816f06fa 0x2340538018816b)) (q (w 0x6600581b1007a 0x2360058d890079 0x1a3400c81f30015 0x234005800d007a) (w 0x2360d8800a8033 0xc1d883a70021 0x29e17e8be7066a 0x28a414483f10021))) (q (q (w 0x4b40538a0d0856 0xc37f872f0f16 0x1ddc17e8be7066a 0x4600586890fe6) (w 0x16ec605802b124d 0x234006800b0032 0x224118826a8033 0x9fc20584c503b2)) (q (w 0x2de5a78180814f 0x2da045c27f0115 0x2de0ea82f7041e 0xb2053c26d014d) (w 0x25d454440b98056 0x2efc09c810301f6 0x1cbc3bb822f105a 0x1a243f487af0fe6))))) (q (q (q (q (w 0x1b6c03340bf8016 0x23cc43e88df04fe 0x2fc005834910c2 0xd9405c885480cf) (w 0x223400740c58016 0x234c20983a90166 0x2e443740cd816a 0x151c06280cd10e2)) (q (w 0x1a1c2c98349017e 0x163400c80670016 0x2fe07d8e2080cf 0x8bc4168baf07e2) (w 0x7d408483b50e5e 0x1fac4ae81bd0846 0x1a243f9878b0dfe 0x32d441140c58016))) (q (q (w 0x45c054807f026e 0x2424430887d0752 0x108c0fa872f0692 0x1fac4ae83b5141a) (w 0x1a243f9878b0dfe 0xd92054c0c50016 0x15742a380a900b2 0x164c19d80f706be)) (q (w 0x42415882770d0e 0x1fcc37f878b037a 0x16341da8a0d018a 0x2574033842303ea) (w 0x6400586890fd6 0x119c3cc8558819b 0x1fcc3c5810907de 0x3a069c00b0d12)))) (q (q (q (w 0x21ba06ac0b30752 0x33406980d500b2 0x3dc2ae85470152 0x31413b833b06be) (w 0x6f41f782b10b1a 0xed408481f5141a 0x1bfc4ae80670846 0x1a243f987eb0f16)) (q (w 0x2c00c85930d0e 0x217c28c80b680b3 0x23c4027882110f6 0x45a033c02b009f) (w 0x1bbc3bd40a98b9a 0x179c13a830107fe 0x15842408cfa816f 0x1fac05b80770b16))) (q (q (w 0x161c10d8bbf105a 0x1cbc10087e90f5e 0x8ac11682fd0dfe 0x1fcc3bb81391512) (w 0x2de2c6800b0d12 0xc72062c5611ad5 0x19400f8433056e 0x1fac4ae87f30dfe)) (q (w 0x1c0c5e484b2803f 0x21da00fc01f108a 0x19c476885b0376 0xcdc05283a500cb) (w 0x1bfc1a480c5048e 0x1a243f5895d0fe6 0x19e2af85610016 0x19c2cb8587003d)))))))) (q (q (q (q (q (q (q (w 0x4dc097858b0b9a 0x1fc44d48c7316f2 0x14a00fc00b0d12 0x1fac4ae87f30dfe) (w 0x2c344801f00a7 0x32bc4228cb4803f 0x19e5e48c030206 0x190c70c81ab0409)) (q (w 0x1d1414188451b0e 0x1bfc2b080c508fe 0x1ebc3f5895d0fe6 0x29600586890fd2) (w 0x32fc35782950865 0xe942a580a50b2e 0x1cbc1a4806700ca 0x1fc44d4895d0fe6))) (q (q (w 0x3ec08186890fd6 0x162c00585cd003e 0x215c0538872803f 0x7c00188fd11d2) (w 0x16400680190692 0x974665401f8016 0x22c22082310062 0xe9434181cd0142)) (q (w 0x218c59f827f0aba 0x2d745ac88e110fe 0xd24351801f03ea 0x2c34487eb12ba) (w 0x163400c8059016e 0x7d400880a8803f 0x1a243f5895d0846 0x6402c801f0016)))) (q (q (q (w 0x23bc05c88da8023 0x236200fc92b1236 0x14ec018c8ed03d2 0x2c117801f00b3) (w 0x217405388da803f 0x16448d88ef10f2 0x2a2415a8dc480cb 0x1944168bbf0272)) (q (w 0x7c081810101f6 0x1cbc3bb8011001a 0x7e00586890fe6 0x1642dd808f0015) (w 0xbac1c140598016 0x1fcc37f877700a6 0x122029c00b0d12 0x1eec1ff85690952))) (q (q (w 0x14c6f98caf0ef2 0x8b411580770596 0x86c64782011512 0xbf44168bbf0272) (w 0x1fcc37f872f0eee 0x1fa43d787eb12ba 0x246a024c00b0d12 0x12402c40318062)) (q (w 0x4400c800d003e 0x248429d892c803f 0x7e008800d003e 0x8ba024c1331aed) (w 0x14e005882d0ee6 0x172a02cc53b0061 0x1b6c13f84430056 0x217446d826d081a))))) (q (q (q (q (w 0x2c018805911de 0x9b462982c28063 0x14ec47686e710b6 0x1fcc3bb8bbf07de) (w 0x16ec047800b0d12 0x8041fe804900a6 0xc417e8bbf171a 0x1cbc37f87af1992)) (q (w 0x1a243f987e90eee 0x2c006801f0266 0x35cc47e401f8022 0x6f471082cd1212) (w 0x1e2c1da8b871cc2 0x7d43f986ff0e5e 0x108c34487eb12ba 0xc607d81030016))) (q (q (w 0x12643081291095 0x14ec48f812910ed 0x14a018c03100a7 0x1fcc39780311a62) (w 0x2fa018c00b0d12 0x1c841f8820119b2 0x236c17e8bbf0272 0xac42e8929016a)) (q (w 0x24ac48d8901007e 0x1ddc3c583b50062 0x7d43f986ff0e5e 0x108c34487eb12ba) (w 0x64008801f0016 0x2547104031801a 0xed45c38133037a 0x1fcc37f872f0f16)))) (q (q (q (w 0x25740fa87e90f5e 0x2c21186890fd6 0x216a01fc0fb0206 0xfc29d887702ca) (w 0x65446c403f8202 0x14e29d887710b6 0x34c402985cd03d9 0x1bfc397803f0e42)) (q (w 0x23c00586890fe6 0x2c00680310b76 0x4600c801f0022 0x7e005802b1a99) (w 0x44018c5db0015 0x24740348ae0807f 0x44006853b007e 0x241400d40538016))) (q (q (w 0x25743f986ff0f16 0xed400586890fd6 0x4400c80310056 0x22f434f85c88037) (w 0x3ec6b380d88063 0x13c03589631536 0xfc49489050692 0x4400c801b0056)) (q (w 0x1fc44d487f30e5e 0x6e029800b0d12 0x218c3f7803105b5 0x30c20986db074a) (w 0x24b443f81f516b2 0x1a8c343801b0bc2 0x1fac4ae80110032 0x66029800b0d12)))))) (q (q (q (q (q (w 0x64029858d003d 0x2c34385470022 0x2d41b6401180a6 0x20f40158849005a) (w 0x3441d8d890a76 0x336400240198022 0x444218087106a 0x2c34487f30dfe)) (q (w 0x1a74726400585fa 0x9b45be888d190e 0x6441980050db6 0x20f434487f30eee) (w 0x362442480350a76 0x4441d800b0b76 0x440004005801a 0x4400288410016))) (q (q (w 0x44006800b06de 0x2002c5430003 0x4006c0070a7e 0x660a380008023) (w 0x6e36c80330515 0xa1452285250625 0x35840b982ff08b2 0xc5433a86810fc6)) (q (w 0x2c2b3801f8b42 0x42a180198032 0x55407e82d8805b 0x2aa018c00b0002) (w 0x2214019c68105fe 0xb42c685a50062 0x1a243f5895d0582 0x2c21181b10022)))) (q (q (q (w 0x1c840ff8030807f 0x40aa8e1d01fa 0x1a243f986ff0eee 0x2aec018c00b0022) (w 0x1fac4ae82c1007e 0x108c2dd86890362 0xc6a016c02d0016 0x40aa8319034e)) (q (w 0xb6002802c807f 0x442c681711109 0x2c0d8802d11f6 0x1c743a48742809f) (w 0xbf40a1803e80a7 0xffc2b0835e807f 0x2a2415a858d1766 0x14c3bd803f12ca))) (q (q (w 0xc6418d8b59004e 0xbf40008155010e 0x25743f986ff0eee 0x2c07e86890fd6) (w 0xcc5fe40278022 0x44005858d10e2 0x1b6c2254053805a 0x1634008405984da)) (q (w 0x1944de805880cb 0x9c1d2801101fa 0x16ec016800b0362 0x402980a3009e) (w 0x42a18019000a 0x6401888f28033 0x1d5c06282e4804f 0x32142c585870eb6))))) (q (q (q (q (w 0xb6466c804507e2 0x40aa808717ce 0x1fcc37f877705fa 0x3f434487eb12ba) (w 0x9c00c889f0016 0x1a243f5895d0582 0x645c8800b0362 0x4006800b0362)) (q (w 0x3f40608860804f 0x64000800b128a 0xb600581b10ba6 0x3f401680c110b5) (w 0x645c8800b0002 0x34013800b0362 0x3600085430002 0x9e0058019113d))) (q (q (w 0x6f4730810d0855 0x26a4063887d170e 0x21843c586ff12ba 0x5b43f987eb0fe2) (w 0x24fc008891f0d12 0x40aa808711be 0x461da800b0032 0x174c72a80c700e5)) (q (w 0x21c344816d1b3e 0x2c00c800102aa 0x4600680270022 0x44013c53f000d) (w 0x6c400c8b910002 0x4600085430016 0x2c00680191b3d 0x5c1088180801b)))) (q (q (q (w 0x2d14136814d05ea 0x28c00c800b001a 0x1600280010022 0x8fc27985ad0549) (w 0x38b45cf87e30a1a 0xfc544400d8c1e 0x20740ed800d11b2 0xed40b68abd10b6)) (q (w 0x68c5cf89a50446 0x1e2c043854315c6 0x1a243f986ff0eee 0x2c2ef808d0076) (w 0x2bac0008155000a 0x9c00080050016 0x6c40b040018002 0x32cc44140058002))) (q (q (w 0x1b3c66d848d0b1a 0x1401380010a8a 0x7a002c00102c2 0x249c2e9803d0bbe) (w 0xd2005c1b10056 0xac6e1400d8b4a 0x18640114005800a 0x1a641938dbd0a16)) (q (w 0x1b8467f86730cb6 0x1449885770bf6 0x16000800b129e 0x4005c2bd0e69) (w 0xac7354011800a 0x1b400880050d92 0xe7c1f44005800a 0xcac1858001021e))))))) (q (q (q (q (q (q (w 0x47c15485630652 0x66400286a30786 0x5e00080f48023 0x4600080ad0021) (w 0x1d40cd811d06ed 0x27417980170302 0xea40e4811f0c1a 0x17a406440198002)) (q (w 0x2f2471684d5042e 0xee41d583ef07ea 0x207455e855715c6 0x25743f9878b0032) (w 0x24843f889a90fd6 0xcd4001816d10b6 0x150c476858d1896 0x16940028689015a))) (q (q (w 0x442ef80110002 0x150c0348ae28033 0x660088019000e 0x1e29f858d000d) (w 0x8e00082191521 0x71400b816701a1 0x118c0118cf7122a 0x6743408e2d09e6)) (q (w 0x250c2d087e31ac2 0x2b408f83350bae 0x150c0038883124a 0x1e00880190002) (w 0x20ac24880330941 0x211c41e800d0b1a 0x6c2504011800e 0x211c0088db30922)))) (q (q (q (w 0x1c0064011800e 0x4400388470bbe 0x13e40ea8ab2800f 0x216c1198c8d0122) (w 0x246413282a702f6 0x14148826d032e 0x66415f802b02aa 0x454195400d8002)) (q (w 0xf2412f4011824a 0xf0c015836310b6 0x2dd411180010332 0x3dc02e88b50012) (w 0x5b40ac8c33003a 0x1cbc3bb83350006 0x1a243f487af0fe6 0x40038139000a))) (q (q (w 0x3443b40198282 0x6401581a30b1a 0x1a243f889a9066a 0x17943d1400d800e) (w 0x20dc00482990a42 0x162c619801d00c6 0x174c0b681591c0a 0x1cbc3bb83350006)) (q (w 0x161c3f889a90fe6 0x4e434487e90f5e 0x7c44f40198002 0x8e00280190922) (w 0x29241a080f7145d 0x5ec132805d0446 0x4e40cc83c304da 0x8c013c0010522))))) (q (q (q (q (w 0x1fcc3978777001a 0x23a006c0070d12 0xe7a006c00d003e 0x393c381401f8cc2) (w 0x3e445a86f50eb2 0x30cc00e8303055e 0xd9c0b2885b02b2 0xac013892111da)) (q (w 0x4e419a80030d46 0x1fcc39787770f16 0x1434487e90f5e 0xb600d80bc8047) (w 0xa04249828f1121 0x299407c8c33055e 0x5940248cfb0776 0x1e2c19a8003005a))) (q (q (w 0x1cbc3d787eb12ba 0x1fcc01185d30272 0xb600286890fd2 0xb459283f7008d) (w 0x227a016c0050d12 0x1ddc013802d0036 0x124434487f30e5e 0x3600680070046)) (q (w 0xac00381550a8d 0x4600080108047 0x24640bd8cfd04c9 0x664148801104da) (w 0x31e2013c0010786 0x220c41283f71062 0x24942bc816503c6 0xe7c142402d8272)))) (q (q (q (w 0x20043298c7102f2 0xc14659856b0216 0xfdc44186d9029e 0xc32018c00107de) (w 0xb609c802d1752 0xac002892508f6 0x66415f8031000e 0xd6000800d0046)) (q (w 0x8ec04086570b8d 0x7bc432891510a2 0x291c23c83a50776 0x17c40008139005a) (w 0x250c2d08c27062a 0x1415f8031006a 0x1c006802b0332 0x23e2011c0010046))) (q (q (w 0x360068023004e 0x2dd44f5834718d5 0xc3c886ef0a42 0x2482011c139066a) (w 0x1c401187550056 0xc0c00e8d6706c2 0x1ddc09c8c33055e 0x1fa43d787f30e5e)) (q (w 0x3400380050d12 0xb60158ae2804f 0xac47681a315c5 0x9e013800d0bbe) (w 0x1c018c1551b85 0x1a449840078056 0x342eb8943000e 0x1e013802b124a)))))) (q (q (q (q (q (w 0x163443780331b3d 0x3600388db0056 0x342ef802b11b1 0x6c6cf400d800e) (w 0x3600680070a76 0x994070839706d1 0x6e0008237053e 0x3fc00889b90302)) (q (w 0xc241e18199053e 0x3419e802d0002 0x6c48a400d8002 0xa7c07f80111372) (w 0x239418483c30332 0x6e000800d000e 0x9e00088510309 0xac49285d70035))) (q (q (w 0x1c472833d1286 0x9a003c001001a 0x16a006c001003e 0x178c63a8bdd0cb2) (w 0x1c36a83a9001a 0x2c003400d8002 0x26fc1a1400b8002 0x4e42eb82291632)) (q (w 0x1514049897c8037 0x2c00386c90d0e 0x9e2eb8072803f 0xfd41468c51013d) (w 0x9c006801b07de 0x2bc49085870606 0xc00286a30bae 0xac36a867b0272)))) (q (q (q (w 0x6e003800b003e 0x343ab8dff10c1 0x1e243e4887d1c0a 0x161c396872f0b1a) (w 0x24ac038858b02ba 0x14f400d80ef006e 0xc34380050cf6 0x4e400580070d92)) (q (w 0xac4cd4005803e 0x1b2400288df0016 0x6844794005800e 0xac005886d0bae) (w 0x400280070d92 0x1c1998734800b 0x882002c001000a 0x1bc2003c181010a))) (q (q (w 0x287c21587810c7e 0x72c0cd400b8776 0x20c0c0400d8002 0x4183401b80f2) (w 0x9e000832a803f 0xcc2015c00106e5 0x4194402d8002 0xd600088508067)) (q (w 0x49a01dc0010229 0x4092403f8002 0x11e00083a0808b 0xc22024c0010729) (w 0x4185404f8002 0x16600083d280a7 0xf9202dc00107b5 0x41f340638002))))) (q (q (q (q (w 0x19e00080d080cb 0xe4a034c0010cd9 0x4004406d8002 0x1c600087388013) (w 0x1f7a039c0010e75 0x430640758002 0x1e600087b080ef 0x178a041c0011135)) (q (w 0x44ce40878002 0x23600089a08117 0xe2047c0011011 0x44b440398002) (w 0x24e00084348123 0x270a04ac001023d 0x4468409d8002 0x28600083c8813f))) (q (q (w 0x2b2051c0010579 0x415440a58002 0x2a60008290814f 0xa7a055c0010419) (w 0x410340ad8002 0x2d6000811a815f 0xd3205bc00103e1 0x417840b98002)) (q (w 0x136000804c817f 0x202060c0010405 0x404c40818002 0x6000829a8133) (w 0x602029c0530509 0x9a01dc03b007e 0x30e024803f0156 0x33c065805f0161)))) (q (q (q (w 0x5a404282a080bf 0x9b437180b68163 0x2ac019405980b2 0x22c04881810067) (w 0x60401f8032818f 0xfe00281868067 0x1c2019c08b0065 0x14e0ee80bf00a6)) (q (w 0x872045c1b10125 0x10c47240c980ca 0x24ec0d8893c8087 0x7401140cb800a) (w 0x9ba011c13914f2 0x30cc588805d059a 0xd4c1f783570256 0x13c05686850472))) (q (q (w 0x33e2e78da6819b 0x6040328d6500e9 0x30c02480330076 0x14064802680cb) (w 0x1d60558262804f 0x32605180a7108d 0x24ea04cc0990065 0x1441f80051a9e)) (q (w 0xd1c5e480ba81a3 0xea41bc85211042 0x217c02e88b50012 0xabc0ae8303003a) (w 0x4e40b6858702b2 0x1e2c49b802f10f6 0x1ebc3f9872f0eee 0x1a243f889a90fd2))))))))) (q (q (q (q (q (q (q (w 0x14ec48e4009800a 0x1400489290ba6 0x24ec46e80cb01a2 0x1734004c0050006) (w 0x31d402b8082805f 0x36a202bc6cf00d2 0x253c02b88830b1a 0x240178d51005e)) (q (w 0x20e1fa83b680d3 0x72404e80170161 0xbc2a18846802f 0x2c629d8354813b) (w 0x24017809d1aa1 0x17c26885a8813b 0xd6438b87cb0182 0x2f2428087c90f82))) (q (q (w 0x314388873d0be6 0x187c642849b0f2e 0x2ee1fa83b9084a 0x165402f82930b51) (w 0x2a543e587150042 0xb543c687830f0e 0x1e8c38985f51c9e 0x167c2b080c50f2e)) (q (w 0x4e42c58b3507ea 0x17d44c58e4e8043 0x2ec010818f0f2e 0x167c59a83f50b16) (w 0xea418f80218272 0x161c181858d1106 0x24001853b1262 0x27409c894700d2)))) (q (q (q (w 0x17e248802f11ca 0x2ee4418bd51b51 0xa43d585f512bd 0x1d72014c5650776) (w 0x1f3421785a90512 0x132c40388030f16 0xa42f9895f0d5e 0x2f4c1fa85650776)) (q (w 0x162c2c383030042 0x6a46d481390b3e 0xc02f88650176 0x2744a380690012) (w 0x3544248802f11ca 0x2ab2004c02f0012 0x244010c18100ce 0xd4c118823700e2))) (q (q (w 0x30c02480ed0d06 0x23a017c04f015a 0x30c017809505d2 0xbe056804f0092) (w 0x2b4027841d012d 0xec010405f8d06 0x16a010c6830092 0x12c50180af04c6)) (q (w 0x8411b835706a6 0x13c02480c300e2 0x8602f8683015a 0x108c2dd85a30012) (w 0x393c3aa4009800a 0x19bc1be80788077 0x18c040405b92de 0x149402d8257046a))))) (q (q (q (q (w 0x17e0b78035008a 0xe412f809b17e9 0x2ac23689910142 0x5bc02f80890302) (w 0xe600280350092 0x6c42c6882b0752 0x20a405880a71082 0x18202fc009014e)) (q (w 0x96402d40618012 0x5bc07985250022 0x18402dc04900a6 0x2c202fc06f00be) (w 0x24c02f868902da 0x5b4344405f8362 0x17e001805e80c3 0x5240a280ab000d))) (q (q (w 0x29c43e801705e6 0x58c00b84fe800f 0x1c00280a700a6 0x1e2c6805f0012) (w 0xbcc0c0804500c9 0x18e053808500f6 0x1402f800717f5 0x1c29f8354800f)) (q (w 0x1e002805f1bee 0xc0308df906a9 0x6c4049800700be 0xe402d4007800a) (w 0x208a01cc3a9013e 0x1fc02082990076 0x57418182af003a 0x24fc43080bd0752)))) (q (q (q (w 0x1cbc3bb878b007a 0x6b434481390fe6 0x30e201dc6890006 0x1d2c1a0864309be) (w 0xabc00e80f90082 0x4e401d815902ba 0x1fcc39787770006 0x124434487e90f5e)) (q (w 0xe46d588da8077 0xfbc0d7405b8a76 0x2c4c0b6842b11b6 0x237c021805b10a6) (w 0x1e2c00180090076 0x1c0d886890fe6 0x640b2892a8077 0xf443080bd123e))) (q (q (w 0x1fcc3c58009035a 0x66003803b0d12 0x30e41a384930905 0x1d2c3c983410c86) (w 0x7407c80410dda 0x640ac815d055e 0x1ddc00180090272 0x1fa43d787f30e5e)) (q (w 0xec2b380070d12 0x5c02a4007800a 0x211c064805302c6 0x5e00380091286) (w 0x77405f8ab10509 0x324340805700c6 0x244a1860f108e 0x15400380170846)))))) (q (q (q (q (q (w 0x97c3044017800e 0x2ac41b581b5001e 0x2f4c1f78a770166 0x4e4340803910ca) (w 0x16344418057129e 0x244a180170c1e 0x5a00cc00711ca 0x24c200bc0190062)) (q (w 0x6600380170c8e 0xb3414b8ca91299 0x4c44186390a76 0x183c09486d91a6e) (w 0x24c4004894311ca 0x1e00c8007002e 0x4e00285a3005d 0xba404280750169))) (q (q (w 0x8e43de88d501da 0x2b4027808b0026 0x142d180208027 0x1c2118013019a) (w 0x21413180b48027 0x98a00bc0ad05d2 0x4400f81810096 0x2b0c056804f0092)) (q (w 0x280c20f80af002e 0x4611c87bd11aa 0x13c05680131286 0x28aa003c009000e) (w 0x1c004c0470146 0x1a240d68892800f 0x5e00389a48027 0x234c00b80131069)))) (q (q (q (w 0x101a009c005000e 0x5e05b807d017e 0x29441d80b9018e 0x6613686db0152) (w 0x2a405c80170065 0x2d1200bc26d0db6 0x5c46c8689035a 0x4e00280130032)) (q (w 0x4c47c80171249 0x1c1e34017800e 0x2942a34019800a 0x7624885930032) (w 0x2a0a00fc07300b1 0x134019402f800a 0x203c13d802b015e 0x9b400f802f1286))) (q (q (w 0x1c00e88f90152 0x2d1200bc017000a 0x1b6c248803f002a 0x5c0098019000a) (w 0x5406789428027 0x24ec47c89310db6 0x1400b80070026 0x2b40278010800f)) (q (w 0x8404680988023 0x2b434180110b46 0x1e0048005000e 0x380448e40098ba2) (w 0x176c0034011800a 0x46008897d0027 0x2a00ac045004d 0x2e00383f5044a))))) (q (q (q (q (w 0xebc35586911b61 0x1e0c164895d0be6 0xdec1dd8c2305ae 0x3200bc0070aca) (w 0x23fa00cc5190036 0x140038689035a 0x6e00280071b06 0x4200ece49000d)) (q (w 0x174006401b8036 0x4e456c815d104a 0x393c6d8400d800e 0x161c1818bc90106) (w 0x1f2439687890272 0x2d3c00a401f8e5e 0x209403b81cb16c2 0xea40da800d003e))) (q (q (w 0x253c4a38049006a 0x36003854100ae 0x1ddc39787af0045 0x17cc35788070ffa) (w 0x5c3aa858b0052 0x159400583bb06f6 0xc0c2c3800d10ca 0x16344418057129e)) (q (w 0xc0aa842304ce 0x4e42a0893b128e 0xe00280070022 0x163444181711761) (w 0x150449d800311f2 0x15044728005000e 0xe00d8d970036 0x1c34385db0195)))) (q (q (q (w 0x1c2c68d788017 0x143c72d400d800a 0x354043837d08ce 0x107c027841b0166) (w 0x4ac00688ff002b 0x8f2006c005000e 0x4c43d882100ee 0x1cbc2c6800d14ba)) (q (w 0x1400886890fe6 0x5b400e400d800e 0xc00686890016 0x1400384af000a) (w 0x1c001806d1b9a 0x1c0018001000a 0x1504012894e8003 0x4ac00a8bb08017))) (q (q (w 0x64412893b14ba 0x140038541098a 0x7dc15a8252801b 0xe941d5802d04ee) (w 0x1e242ab8abd1c9e 0x34395872d0dd6 0x64412806b05ae 0xd42c68883098a)) (q (w 0x4402783350092 0x1c0058541128e 0x4e0c78bb2801b 0x29dc00784c91765) (w 0x244a1860f0f3a 0x272400988250013 0x220c4898947025e 0x24ec2b283bb0b1a))))))) (q (q (q (w 0x3e00280070a82 0x209407c89c90011 0x251c007805102b2 0xeec2c688831226) (w 0x1400385411276 0x10bc090842a8013 0x1cb44ae878916e6 0x220c20f80090e4e)) (q (w 0x15941dd837b0b1a 0x251c49d800d10ca 0x4434183350a82 0x400280070016) (w 0x1b447c40098006 0x246cb400b8a82 0x600180010016 0xe00380050fee))) (q (w 0xc49282bb006d 0x600280070002 0x1fdc49240038a76 0x1c00080030a7a) (w 0x177c0034001800a 0x145a380068007 0x352c00340098d92 0x40018009000a)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h43 h44 h47 h52 h58 h59 h64 h81 h106 h107 h108 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u111 := (R u47 Z2382 47)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2730340 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R u1 Z3 1),(R u1 Z3 1)⟩,Z903,(R Z1579 u63 63),(R u120 Z2793 120)⟩,⟨⟨Z179,Z3976,Z179,Z179⟩,(R u85 Z1068 85),(R u43 Z1785 43),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z471,Z4085,Z471,Z471⟩,(R u57 Z1245 57),Z2026,Z3341⟩,⟨(R Z670 u69 69),Z1439,(R u106 Z2373 106),Z3614⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3910,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z934 u81 81),(R u127 Z1599 127),(R u120 Z2887 120)⟩,⟨⟨Z286,Z4017,Z286,Z286⟩,(R u85 Z1108 85),(R u108 Z1855 108),(R u121 Z3150 121)⟩,⟨⟨Z502,Z4108,Z502,Z502⟩,(R (R Z1314 u28 28) u58 58),(R u57 (R u43 Z2080 43) 57),Z3418⟩,⟨Z720,(R u85 Z1493 85),(R u121 Z2516 121),Z3663⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3933,(R u1 Z91 1),(R u1 Z91 1)⟩,Z982,Z1653,(R u57 Z2926 57)⟩,⟨⟨(R Z352 u69 69),Z4037,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1167 85),(R u101 Z1896 101),(R u127 (R Z3258 u111 111) 127)⟩,⟨⟨(R u43 Z531 43),Z4149,(R u43 Z531 43),(R u43 Z531 43)⟩,(R (R Z1365 u28 28) u59 59),(R u108 (R u106 Z2263 106) 108),Z3491⟩,⟨(R Z773 u111 111),Z1519,Z2639,Z3759⟩⟩,⟨⟨⟨Z149,Z3954,Z149,Z149⟩,Z1029,Z1724,(R u121 Z2943 121)⟩,⟨⟨Z406,Z4059,Z406,Z406⟩,(R u120 Z1217 120),(R u101 Z1939 101),(R u120 Z3304 120)⟩,⟨(R u108 Z598 108),Z1423,Z2343,Z3547⟩,⟨Z817,Z1546,(R u37 (R u21 Z2710 21) 37),Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3881,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z921,Z1584,Z2804⟩,⟨⟨Z183,Z3983,Z183,Z183⟩,(R u21 Z1077 21),Z1801,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z483 u42 42),Z4089,(R Z483 u42 42),(R Z483 u42 42)⟩,(R u121 Z1265 121),Z2044,Z3359⟩,⟨(R Z694 u16 16),Z1444,(R u47 Z2386 47),Z3618⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3918,(R u65 Z62 65),(R u65 Z62 65)⟩,Z945,(R (R Z1628 u28 28) u64 64),(R u120 Z2894 120)⟩,⟨⟨Z293,Z4021,Z293,Z293⟩,(R u85 Z1112 85),(R u37 Z1873 37),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z506,Z4133,Z506,Z506⟩,Z1335,(R u108 (R u106 Z2145 106) 108),Z3434⟩,⟨Z724,Z1503,(R Z2566 u58 58),Z3672⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3938,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z988 u81 81),Z1657,(R u121 Z2931 121)⟩,⟨⟨(R Z375 u16 16),Z4043,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u85 Z1171 85),Z1905,(R u127 (R Z3262 u111 111) 127)⟩,⟨⟨Z543,Z4157,Z543,Z543⟩,Z1372,Z2276,Z3501⟩,⟨Z804,Z1532,(R Z2645 u116 116),Z3764⟩⟩,⟨⟨⟨Z156,Z3961,Z156,Z156⟩,(R Z1039 u116 116),Z1750,(R u121 Z2974 121)⟩,⟨⟨(R u65 Z434 65),Z4065,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u120 Z1221 120),(R u47 (R u37 Z1960 37) 47),Z3317⟩,⟨Z612,Z1427,(R Z2351 u42 42),Z3566⟩,⟨Z822,Z1550,(R u101 (R u85 Z2736 85) 101),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3900,(R u65 Z25 65),(R u65 Z25 65)⟩,Z925,(R u127 Z1588 127),(R u120 Z2838 120)⟩,⟨⟨Z189,Z3990,Z189,Z189⟩,(R u21 Z1081 21),Z1818,(R u57 Z3111 57)⟩,⟨⟨(R u106 Z489 106),Z4093,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u121 Z1277 121),Z2050,Z3388⟩,⟨Z702,(R u21 Z1452 21),(R (R u47 Z2406 47) u63 63),Z3635⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3923,(R u65 Z66 65),(R u65 Z66 65)⟩,Z967,Z1634,(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨(R Z326 u5 5),Z4027,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1131 21),(R u37 Z1882 37),Z3204⟩,⟨⟨Z518,Z4138,Z518,Z518⟩,Z1339,(R u108 (R u106 Z2156 106) 108),Z3447⟩,⟨Z751,Z1511,(R Z2589 u116 116),Z3718⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3944,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u52 Z1008 52),(R u37 (R u1 Z1672 1) 37),(R u121 Z2935 121)⟩,⟨⟨Z392,Z4048,Z392,Z392⟩,Z1190,(R u37 Z1912 37),(R u127 Z3293 127)⟩,⟨Z555,Z1388,(R u47 (R u37 Z2291 37) 47),Z3517⟩,⟨Z808,Z1538,(R u52 Z2651 52),Z3789⟩⟩,⟨⟨⟨Z161,Z3966,Z161,Z161⟩,(R u21 Z1048 21),(R u106 Z1755 106),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u65 Z447 65),Z4071,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1225,(R u101 Z1996 101),Z3322⟩,⟨Z647,Z1431,(R u106 Z2361 106),Z3574⟩,⟨(R u21 (R u1 Z842 1) 21),Z1554,Z2753,Z3863⟩⟩⟩,⟨⟨⟨⟨Z35,Z3904,Z35,Z35⟩,Z929,(R u127 Z1595 127),(R u120 Z2842 120)⟩,⟨⟨(R Z270 u5 5),Z4003,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1103 85),(R u108 Z1846 108),(R u121 Z3137 121)⟩,⟨⟨(R u106 Z498 106),Z4100,(R u106 Z498 106),(R u106 Z498 106)⟩,(R (R Z1310 u28 28) u58 58),(R u120 Z2056 120),Z3401⟩,⟨Z709,(R u85 Z1481 85),(R u108 Z2473 108),Z3654⟩⟩,⟨⟨⟨Z87,Z3927,Z87,Z87⟩,Z971,Z1643,(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z343,Z4032,Z343,Z343⟩,(R u85 Z1156 85),(R u101 Z1891 101),Z3208⟩,⟨⟨(R u43 Z522 43),Z4143,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1353,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3458⟩,⟨Z762,Z1515,(R Z2593 u116 116),Z3742⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3948,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1018,(R u101 (R u65 Z1698 65) 101),(R u121 Z2939 121)⟩,⟨⟨Z402,Z4053,Z402,Z402⟩,(R Z1205 u56 56),(R u101 Z1933 101),(R u127 (R u120 Z3298 120) 127)⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1392,(R u101 Z2322 101),Z3524⟩,⟨Z813,Z1542,(R u52 Z2661 52),Z3816⟩⟩,⟨⟨⟨Z174,Z3972,Z174,Z174⟩,(R u85 Z1060 85),Z1765,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z460,Z4076,Z460,Z460⟩,Z1229,Z2011,Z3328⟩,⟨Z660,Z1435,(R u106 Z2368 106),Z3608⟩,⟨Z894,Z1561,(R Z2776 u56 56),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3876,(R u1 Z7 1),(R u1 Z7 1)⟩,Z904,Z1580,(R u120 Z2794 120)⟩,⟨⟨Z180,Z3978,Z180,Z180⟩,(R u85 Z1073 85),Z1788,(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z473,Z4086,Z473,Z473⟩,(R u57 Z1248 57),Z2029,Z3351⟩,⟨Z671,Z1440,(R u106 Z2374 106),Z3615⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3911,(R u1 Z40 1),(R u1 Z40 1)⟩,Z936,Z1606,(R u120 Z2888 120)⟩,⟨⟨Z287,Z4018,Z287,Z287⟩,(R u85 Z1109 85),(R u108 Z1859 108),Z3158⟩,⟨⟨(R u106 Z503 106),Z4109,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1325,(R u121 (R u106 Z2096 106) 121),Z3420⟩,⟨Z721,Z1496,(R Z2537 u81 81),Z3665⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3934,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z983 u81 81),Z1654,(R u57 Z2928 57)⟩,⟨⟨Z359,Z4038,Z359,Z359⟩,(R u85 Z1168 85),(R u101 Z1898 101),(R u127 Z3259 127)⟩,⟨⟨(R u43 Z532 43),Z4151,(R u43 Z532 43),(R u43 Z532 43)⟩,(R (R Z1366 u28 28) u59 59),(R u108 (R u106 Z2264 106) 108),Z3495⟩,⟨(R Z774 u111 111),Z1527,(R Z2641 u116 116),Z3760⟩⟩,⟨⟨⟨Z150,Z3955,Z150,Z150⟩,Z1036,(R Z1734 u42 42),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z408 1),Z4060,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1218 120),(R u101 Z1941 101),(R u120 Z3305 120)⟩,⟨(R u108 Z600 108),Z1424,Z2344,Z3560⟩,⟨Z818,Z1547,(R u37 (R u21 Z2716 21) 37),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3895,(R u65 Z19 65),(R u65 Z19 65)⟩,Z922,Z1585,Z2806⟩,⟨⟨Z184,Z3985,Z184,Z184⟩,(R u21 Z1078 21),(R Z1813 u107 107),(R u108 Z3097 108)⟩,⟨⟨(R Z484 u42 42),Z4090,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u121 Z1268 121),(R u120 Z2045 120),Z3372⟩,⟨(R Z695 u16 16),Z1445,(R u47 (R u43 Z2387 43) 47),Z3619⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3919,(R u65 Z63 65),(R u65 Z63 65)⟩,Z954,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u120 Z2899 120)⟩,⟨⟨(R Z296 u69 69),Z4022,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1128,(R u37 Z1874 37),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z512,Z4134,Z512,Z512⟩,Z1336,(R u108 (R u106 Z2147 106) 108),Z3436⟩,⟨(R u47 Z740 47),Z1504,Z2574,Z3689⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3940,(R u65 Z116 65),(R u65 Z116 65)⟩,Z989,Z1658,(R u121 Z2932 121)⟩,⟨⟨(R Z377 u16 16),Z4044,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1180,(R u37 Z1906 37),(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨Z544,Z4158,Z544,Z544⟩,Z1375,(R u47 (R u37 Z2278 37) 47),Z3505⟩,⟨Z805,Z1533,Z2646,Z3776⟩⟩,⟨⟨⟨Z158,Z3963,Z158,Z158⟩,(R Z1040 u116 116),(R u106 Z1752 106),(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u65 Z437 65),Z4066,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1222,(R u47 (R u37 Z1969 37) 47),Z3318⟩,⟨Z618,Z1428,(R u106 Z2356 106),Z3569⟩,⟨Z823,Z1551,(R u101 (R u85 Z2742 85) 101),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3901,(R u65 Z27 65),(R u65 Z27 65)⟩,Z926,(R u127 Z1589 127),(R u120 Z2839 120)⟩,⟨⟨Z247,Z3993,Z247,Z247⟩,(R u21 Z1082 21),(R u52 Z1828 52),(R u57 Z3112 57)⟩,⟨⟨(R u106 Z492 106),Z4097,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u121 Z1280 121),(R u120 Z2051 120),Z3390⟩,⟨Z705,(R u21 Z1456 21),Z2435,Z3644⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3924,(R u65 Z67 65),(R u65 Z67 65)⟩,Z968,Z1637,(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z331,Z4028,Z331,Z331⟩,(R u21 Z1133 21),(R u37 (R Z1888 u5 5) 37),Z3205⟩,⟨⟨(R u43 Z519 43),Z4139,(R u43 Z519 43),(R u43 Z519 43)⟩,Z1340,(R u108 (R u106 Z2158 106) 108),Z3452⟩,⟨Z753,Z1512,(R Z2590 u116 116),Z3721⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3945,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1010 u28 28),(R u37 (R u1 Z1677 1) 37),(R u121 Z2936 121)⟩,⟨⟨Z395,Z4050,Z395,Z395⟩,Z1193,(R u37 Z1913 37),(R u127 Z3294 127)⟩,⟨(R Z560 u107 107),Z1389,(R u101 Z2310 101),Z3519⟩,⟨Z809,Z1539,(R u52 Z2655 52),Z3792⟩⟩,⟨⟨⟨Z164,Z3967,Z164,Z164⟩,(R u21 Z1052 21),(R u106 Z1756 106),(R u121 Z2979 121)⟩,⟨⟨(R u65 Z449 65),Z4072,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u120 Z1226 120),(R u101 Z1997 101),Z3323⟩,⟨Z648,Z1432,(R u106 Z2362 106),Z3577⟩,⟨(R u21 (R u1 Z847 1) 21),Z1556,Z2770,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3905,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z930 u81 81),Z1596,(R u127 Z2849 127)⟩,⟨⟨(R Z272 u5 5),Z4006,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1104 85),Z1848,(R u121 Z3138 121)⟩,⟨⟨Z499,Z4105,Z499,Z499⟩,(R (R Z1311 u28 28) u58 58),(R u120 Z2057 120),Z3412⟩,⟨Z713,(R u85 Z1482 85),(R Z2485 u111 111),Z3656⟩⟩,⟨⟨⟨Z88,Z3928,Z88,Z88⟩,Z972,Z1645,(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z344,Z4034,Z344,Z344⟩,(R u85 Z1157 85),(R u101 Z1892 101),Z3209⟩,⟨⟨Z524,Z4145,Z524,Z524⟩,Z1358,(R u108 (R u106 Z2260 106) 108),Z3467⟩,⟨Z767,Z1516,Z2594,Z3749⟩⟩,⟨⟨⟨Z139,Z3949,Z139,Z139⟩,Z1020,(R u101 (R u65 Z1703 65) 101),(R u121 Z2940 121)⟩,⟨⟨Z403,Z4056,Z403,Z403⟩,Z1213,(R u101 Z1934 101),(R u127 (R u120 Z3299 120) 127)⟩,⟨(R (R Z589 u28 28) u44 44),Z1393,(R Z2325 u111 111),Z3525⟩,⟨Z814,Z1543,(R u52 Z2662 52),Z3817⟩⟩,⟨⟨⟨Z175,Z3973,Z175,Z175⟩,(R u85 Z1062 85),(R u43 Z1773 43),(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z462,Z4077,Z462,Z462⟩,Z1235,Z2020,Z3331⟩,⟨(R Z666 u69 69),Z1436,Z2369,Z3609⟩,⟨Z897,Z1565,(R u120 Z2790 120),Z3870⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3878,(R u1 Z9 1),(R u1 Z9 1)⟩,Z906,Z1582,(R u120 Z2795 120)⟩,⟨⟨Z181,Z3979,Z181,Z181⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1797,(R u121 Z3040 121)⟩,⟨⟨Z476,Z4087,Z476,Z476⟩,(R u57 Z1251 57),(R Z2034 u56 56),Z3353⟩,⟨(R Z692 u16 16),Z1441,Z2379,Z3616⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3915,(R u1 Z41 1),(R u1 Z41 1)⟩,Z941,Z1608,(R u120 Z2889 120)⟩,⟨⟨Z288,Z4019,Z288,Z288⟩,(R u85 Z1110 85),(R u108 Z1862 108),Z3168⟩,⟨⟨(R u106 Z504 106),Z4111,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1328,(R u121 (R u106 Z2100 106) 121),Z3432⟩,⟨Z722,Z1500,Z2541,Z3668⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3935,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z985 u81 81),Z1655,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z369,Z4041,Z369,Z369⟩,(R u85 Z1169 85),(R u101 Z1901 101),(R u127 (R Z3260 u111 111) 127)⟩,⟨⟨Z539,Z4152,Z539,Z539⟩,(R Z1367 u59 59),(R u108 (R u106 Z2265 106) 108),Z3496⟩,⟨(R Z775 u111 111),Z1529,(R Z2642 u116 116),Z3762⟩⟩,⟨⟨⟨Z152,Z3958,Z152,Z152⟩,(R Z1037 u116 116),(R Z1737 u42 42),(R u121 Z2945 121)⟩,⟨⟨(R u1 Z417 1),Z4062,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1219,Z1957,(R u120 Z3308 120)⟩,⟨(R u108 Z609 108),Z1425,Z2345,Z3563⟩,⟨Z819,Z1548,(R u37 (R u21 Z2719 21) 37),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3896,(R u65 Z21 65),(R u65 Z21 65)⟩,Z923,(R u127 Z1586 127),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z186,Z3987,Z186,Z186⟩,(R u21 Z1079 21),(R Z1815 u107 107),(R Z3100 u116 116)⟩,⟨⟨Z486,Z4091,Z486,Z486⟩,(R u121 Z1271 121),(R u120 Z2047 120),Z3378⟩,⟨(R Z697 u16 16),Z1446,(R u47 (R u43 Z2389 43) 47),Z3620⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3920,(R u65 Z64 65),(R u65 Z64 65)⟩,Z956,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u120 Z2900 120)⟩,⟨⟨(R Z298 u69 69),Z4025,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1129,(R u37 Z1875 37),(R Z3183 u58 58)⟩,⟨⟨Z515,Z4135,Z515,Z515⟩,Z1337,(R u106 Z2150 106),Z3437⟩,⟨(R u47 Z743 47),Z1507,Z2586,Z3694⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3941,(R u65 Z117 65),(R u65 Z117 65)⟩,Z990,Z1659,(R u121 Z2933 121)⟩,⟨⟨(R Z378 u16 16),Z4045,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1182,(R u37 Z1908 37),(R u127 Z3291 127)⟩,⟨⟨Z546,Z4159,Z546,Z546⟩,Z1384,(R u37 Z2281 37),Z3512⟩,⟨Z806,Z1536,(R u52 Z2649 52),Z3778⟩⟩,⟨⟨⟨Z159,Z3964,Z159,Z159⟩,(R Z1041 u116 116),(R u106 Z1753 106),(R u121 Z2976 121)⟩,⟨⟨(R u65 Z440 65),Z4067,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u120 Z1223 120),(R u101 Z1985 101),Z3319⟩,⟨(R Z642 u5 5),Z1429,Z2358,Z3570⟩,⟨Z825,Z1552,(R u101 (R u85 Z2745 85) 101),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3902,(R u65 Z32 65),(R u65 Z32 65)⟩,Z927,Z1591,(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z261,Z3999,Z261,Z261⟩,(R u21 Z1083 21),(R u52 Z1837 52),(R Z3129 u63 63)⟩,⟨⟨(R u106 Z495 106),Z4098,(R u106 Z495 106),(R u106 Z495 106)⟩,(R Z1282 u81 81),(R u120 Z2053 120),Z3395⟩,⟨Z706,(R u21 Z1461 21),(R u47 Z2437 47),Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3925,(R u65 Z69 65),(R u65 Z69 65)⟩,Z969,Z1638,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z334,Z4029,Z334,Z334⟩,(R u21 Z1140 21),(R u101 Z1889 101),Z3206⟩,⟨⟨Z520,Z4141,Z520,Z520⟩,Z1341,(R u106 Z2168 106),Z3454⟩,⟨Z755,Z1513,(R Z2591 u116 116),Z3722⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3946,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1016,(R u37 (R u1 Z1678 1) 37),(R u121 Z2937 121)⟩,⟨⟨Z400,Z4051,Z400,Z400⟩,Z1196,Z1931,(R u127 (R u120 Z3295 120) 127)⟩,⟨Z565,Z1390,(R u101 Z2311 101),Z3521⟩,⟨Z811,Z1540,(R u52 Z2656 52),Z3810⟩⟩,⟨⟨⟨Z172,Z3968,Z172,Z172⟩,(R u21 Z1057 21),(R u106 Z1758 106),(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z455,Z4073,Z455,Z455⟩,(R u120 Z1227 120),(R u101 Z2000 101),Z3325⟩,⟨Z656,Z1433,(R u106 Z2366 106),Z3578⟩,⟨(R u21 (R u1 Z849 1) 21),Z1558,Z2771,Z3865⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3906,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z932 u81 81),(R u127 Z1597 127),(R u127 Z2850 127)⟩,⟨⟨Z284,Z4011,Z284,Z284⟩,(R u85 Z1106 85),(R u108 Z1849 108),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R u106 Z500 106),Z4106,(R u106 Z500 106),(R u106 Z500 106)⟩,(R (R Z1312 u28 28) u58 58),Z2059,Z3415⟩,⟨Z718,(R u85 Z1487 85),Z2488,Z3658⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3931,(R u1 Z89 1),(R u1 Z89 1)⟩,Z979,Z1646,(R u57 Z2924 57)⟩,⟨⟨Z346,Z4035,Z346,Z346⟩,(R u85 Z1159 85),(R u101 Z1894 101),Z3210⟩,⟨⟨(R u43 Z528 43),Z4146,(R u43 Z528 43),(R u43 Z528 43)⟩,(R (R Z1363 u28 28) u59 59),(R u108 (R u106 Z2261 106) 108),Z3488⟩,⟨Z771,Z1517,Z2610,Z3752⟩⟩,⟨⟨⟨Z141,Z3952,Z141,Z141⟩,Z1023,(R u101 (R u65 Z1704 65) 101),(R u121 Z2941 121)⟩,⟨⟨Z404,Z4057,Z404,Z404⟩,(R u120 Z1215 120),(R u101 Z1936 101),(R u127 Z3300 127)⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1421,Z2329,Z3545⟩,⟨Z815,Z1544,(R u52 Z2663 52),Z3823⟩⟩,⟨⟨⟨Z177,Z3974,Z177,Z177⟩,(R u85 Z1064 85),(R u43 Z1774 43),(R u121 Z3027 121)⟩,⟨⟨Z465,Z4079,Z465,Z465⟩,(R u57 Z1239 57),Z2022,Z3337⟩,⟨(R Z668 u69 69),Z1437,Z2370,Z3610⟩,⟨Z898,Z1570,(R u120 Z2791 120),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R u1 Z16 1),(R u1 Z16 1)⟩,Z920,(R u127 Z1583 127),Z2797⟩,⟨⟨Z182,Z3981,Z182,Z182⟩,Z1076,Z1798,Z3052⟩,⟨⟨(R Z481 u42 42),Z4088,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1256,(R u120 Z2043 120),Z3357⟩,⟨(R Z693 u16 16),Z1442,(R u47 (R u43 Z2383 43) 47),Z3617⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3916,(R u1 Z43 1),(R u1 Z43 1)⟩,Z944,(R (R Z1627 u16 16) u28 28),(R u120 Z2893 120)⟩,⟨⟨Z289,Z4020,Z289,Z289⟩,(R u85 Z1111 85),(R Z1867 u116 116),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u106 Z505 106),Z4112,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1331,(R u108 (R u106 Z2144 106) 108),Z3433⟩,⟨Z723,Z1501,(R u52 Z2554 52),Z3670⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3937,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z986 u81 81),Z1656,(R u121 Z2930 121)⟩,⟨⟨Z372,Z4042,Z372,Z372⟩,(R u85 Z1170 85),(R u101 (R Z1904 u69 69) 101),(R u127 (R Z3261 u111 111) 127)⟩,⟨⟨Z541,Z4156,Z541,Z541⟩,Z1369,(R u108 (R Z2274 u107 107) 108),Z3500⟩,⟨(R Z776 u111 111),Z1530,(R Z2644 u116 116),Z3763⟩⟩,⟨⟨⟨Z155,Z3959,Z155,Z155⟩,(R Z1038 u116 116),(R u106 Z1749 106),(R u121 Z2973 121)⟩,⟨⟨Z429,Z4063,Z429,Z429⟩,Z1220,Z1958,(R u120 Z3310 120)⟩,⟨(R u108 Z610 108),Z1426,Z2349,Z3564⟩,⟨Z820,Z1549,(R u37 (R u21 Z2720 21) 37),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3898,(R u65 Z23 65),(R u65 Z23 65)⟩,Z924,Z1587,(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z187,Z3989,Z187,Z187⟩,(R u21 Z1080 21),(R Z1817 u107 107),Z3105⟩,⟨⟨Z488,Z4092,Z488,Z488⟩,(R u121 Z1274 121),(R u120 Z2049 120),Z3380⟩,⟨Z698,(R u21 Z1449 21),(R u47 Z2391 47),Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3922,(R u65 Z65 65),(R u65 Z65 65)⟩,Z959,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u120 Z2901 120)⟩,⟨⟨Z300,Z4026,Z300,Z300⟩,(R u21 Z1130 21),(R u37 Z1878 37),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u43 Z516 43),Z4136,(R u43 Z516 43),(R u43 Z516 43)⟩,Z1338,(R u108 (R u106 Z2154 106) 108),Z3439⟩,⟨(R Z745 u16 16),Z1510,(R Z2588 u116 116),Z3716⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3943,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u52 Z999 52),(R u37 (R u1 Z1666 1) 37),(R u121 Z2934 121)⟩,⟨⟨(R Z379 u16 16),Z4047,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1187,(R u37 Z1909 37),(R u127 (R u120 Z3292 120) 127)⟩,⟨⟨Z550,Z4165,Z550,Z550⟩,Z1387,(R u37 Z2284 37),Z3515⟩,⟨Z807,Z1537,(R u52 Z2650 52),Z3784⟩⟩,⟨⟨⟨Z160,Z3965,Z160,Z160⟩,(R u21 Z1046 21),Z1754,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z443 65),Z4070,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1224 120),(R u101 Z1987 101),Z3321⟩,⟨Z645,Z1430,Z2359,Z3572⟩,⟨(R u21 (R u1 Z836 1) 21),Z1553,(R u101 (R u85 Z2746 85) 101),Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3903,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z928,(R u127 Z1592 127),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z262,Z4001,Z262,Z262⟩,(R u21 Z1085 21),(R Z1840 u44 44),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z497,Z4099,Z497,Z497⟩,Z1288,(R u120 Z2054 120),Z3399⟩,⟨Z707,(R u85 Z1475 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3651⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3926,(R u65 Z71 65),(R u65 Z71 65)⟩,Z970,Z1642,(R u120 Z2909 120)⟩,⟨⟨Z335,Z4031,Z335,Z335⟩,(R u21 Z1143 21),(R u101 Z1890 101),Z3207⟩,⟨⟨(R u43 Z521 43),Z4142,(R u43 Z521 43),(R u43 Z521 43)⟩,Z1352,(R u47 (R u43 Z2188 43) 47),Z3456⟩,⟨Z761,Z1514,Z2592,Z3724⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3947,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1017,(R u101 (R u65 Z1692 65) 101),(R u121 Z2938 121)⟩,⟨⟨Z401,Z4052,Z401,Z401⟩,Z1199,(R u101 Z1932 101),(R u127 Z3297 127)⟩,⟨(R (R Z587 u16 16) u44 44),Z1391,(R u101 Z2320 101),Z3522⟩,⟨Z812,Z1541,(R u52 Z2657 52),Z3813⟩⟩,⟨⟨⟨Z173,Z3969,Z173,Z173⟩,(R u21 (R Z1059 u5 5) 21),Z1761,(R u121 Z2981 121)⟩,⟨⟨Z459,Z4074,Z459,Z459⟩,(R u120 Z1228 120),(R Z2009 u111 111),Z3327⟩,⟨Z657,Z1434,(R u106 Z2367 106),Z3579⟩,⟨Z883,Z1559,Z2773,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3909,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z933 u81 81),(R u127 Z1598 127),(R u127 Z2852 127)⟩,⟨⟨Z285,Z4013,Z285,Z285⟩,(R u85 Z1107 85),(R u108 Z1853 108),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R u106 Z501 106),Z4107,(R u106 Z501 106),(R u106 Z501 106)⟩,(R Z1313 u58 58),Z2064,Z3417⟩,⟨Z719,(R u85 Z1490 85),(R u57 Z2490 57),Z3661⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3932,(R u1 Z90 1),(R u1 Z90 1)⟩,Z980,Z1647,(R u57 Z2925 57)⟩,⟨⟨(R Z349 u69 69),Z4036,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1166 85),(R u101 Z1895 101),(R u127 Z3246 127)⟩,⟨⟨Z529,Z4148,Z529,Z529⟩,(R (R Z1364 u28 28) u59 59),(R u108 (R u106 Z2262 106) 108),Z3489⟩,⟨(R Z772 u111 111),Z1518,(R Z2620 u59 59),Z3756⟩⟩,⟨⟨⟨Z146,Z3953,Z146,Z146⟩,Z1026,Z1712,(R u121 Z2942 121)⟩,⟨⟨Z405,Z4058,Z405,Z405⟩,Z1216,(R u101 Z1937 101),(R u120 Z3301 120)⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1422,Z2332,Z3546⟩,⟨Z816,Z1545,(R u52 Z2667 52),Z3825⟩⟩,⟨⟨⟨Z178,Z3975,Z178,Z178⟩,(R u85 Z1066 85),(R u43 Z1782 43),(R u121 Z3029 121)⟩,⟨⟨Z470,Z4080,Z470,Z470⟩,(R u57 Z1242 57),Z2024,Z3339⟩,⟨(R Z669 u69 69),Z1438,(R u106 Z2372 106),Z3613⟩,⟨Z901,(R Z1577 u63 63),(R u120 Z2792 120),Z3874⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
