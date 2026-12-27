import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s2752195 : Store4 := (node (node (node (node (node (lf 57349) (lf 1531963) (lf 68726792429645) (lf 15033171998)) (node (lf 5704425477) (lf 15369609413) (lf 1135045110511911098) (lf 136351522422836)) (node (lf 56628540153895) (lf 5704933395) (lf 3162411) (lf 126459138850916)) (node (lf 11745419407) (lf 6510207007) (lf 3228003) (lf 11745419407))) (node (node (lf 4630814725) (lf 68723570860085) (lf 69826438291503) (lf 1597475)) (node (lf 3691175943) (lf 1630345) (lf 1153060608667254972) (lf 14227767363)) (node (lf 10920688686960707141640) (lf 1540278906820018198) (lf 3359031) (lf 16912449643)) (node (lf 132503030800529) (lf 106993846205060452603936802) (lf 3375481) (lf 132503030800529))) (node (node (lf 13356032135) (lf 4228341815) (lf 1007699) (lf 16107462768)) (node (lf 102814874558611) (lf 5436448781) (lf 3293443) (lf 16644595832)) (node (lf 1417379) (lf 14832853203) (lf 3227975) (lf 1417379)) (node (lf 1482805) (lf 127008828350631) (lf 3383707) (lf 1482805))) (node (node (lf 3422724115) (lf 175926021685296) (lf 16577781975) (lf 15771959336)) (node (lf 1351717) (lf 1071971074416623758) (lf 3408153) (lf 125358687682646)) (node (lf 12685025453) (lf 105180088500219139439820828) (lf 3359063) (lf 12685025453)) (node (lf 1396149973036613654) (lf 8120999977) (lf 123155772080156) (lf 1396149973036613654)))) (node (node (node (lf 1335429) (lf 4228341811) (lf 132507057823949) (lf 1925150)) (node (lf 99516339626131) (lf 1630279) (lf 1711436586065690684) (lf 13087719478)) (node (lf 100617059377319) (lf 14698602707) (lf 3309867) (lf 138553766936676)) (node (lf 3288719401) (lf 8523571231) (lf 3211625) (lf 3288719401))) (node (node (lf 13221798021) (lf 8389107757) (lf 132507191861423) (lf 14362001443)) (node (lf 47832447049751) (lf 745549) (lf 141304224751857) (lf 15033172035)) (node (lf 828759099802173604) (lf 16711868629) (lf 3522875) (lf 136355548954736)) (node (lf 1466419) (lf 6778806341) (lf 3506553) (lf 1466419))) (node (node (lf 1140924421) (lf 4228309023) (lf 2056439) (lf 16912769148)) (node (lf 4228112411) (lf 7315628109) (lf 3416479) (lf 1597566)) (node (lf 1532079) (lf 68725987057755) (lf 3244363) (lf 1532079)) (node (lf 1387141674136010772) (lf 1071983720075411622) (lf 15771762704) (lf 1387141674136010772))) (node (node (lf 10134659219) (lf 565315) (lf 3080313) (lf 11275321384)) (node (lf 55528894275589) (lf 62128917192781) (lf 3522841) (lf 131955757547606)) (node (lf 15906218149) (lf 139103322218709) (lf 3293533) (lf 15906218149)) (node (lf 7010591510958326464662) (lf 893035) (lf 131951865233436) (lf 7010591510958326464662)))) (node (node (node (lf 1335443) (lf 16845889723) (lf 139104127590605) (lf 1032222)) (node (lf 117110136283269) (lf 15503843527) (lf 141304224768221) (lf 125356540198966)) (node (lf 127005875314855) (lf 1744981) (lf 3309873) (lf 131956831289446)) (node (lf 3288702993) (lf 8523472927) (lf 3309933) (lf 3288702993))) (node (node (lf 2617434119) (lf 103916399665309) (lf 62129856716849) (lf 15301640227)) (node (lf 118209782145159) (lf 1794253) (lf 141304157634784) (lf 15435874371)) (node (lf 828759099802157192) (lf 1843413) (lf 3440961) (lf 16644030584)) (node (lf 3959873587) (lf 129757741858980) (lf 3342715) (lf 3959873587))) (node (node (lf 11342520455) (lf 8523341855) (lf 2056403) (lf 100066832859176)) (node (lf 303139) (lf 15906480269) (lf 3547567) (lf 126458065109076)) (node (lf 3288703013) (lf 68725987057749) (lf 3178833) (lf 3288703013)) (node (lf 846777897163571348) (lf 7584145509) (lf 10940022812) (lf 846777897163571348))) (node (node (lf 7748434236364146507923) (lf 1614019) (lf 8523849851) (lf 116560312827956)) (node (lf 99517145063557) (lf 132506252353743) (lf 3178789) (lf 125359358771296)) (node (lf 4228259887) (lf 139103053652125) (lf 3342687) (lf 4228259887)) (node (lf 9076653869361651826838) (lf 1941739) (lf 1335326) (lf 9076653869361651826838)))) (node (node (node (lf 2483101701) (lf 1548349) (lf 9298226494919463764140) (lf 12080930868)) (node (lf 5838659603) (lf 127008023044231) (lf 1153060609606910172) (lf 131953610063926)) (node (lf 8486285992611741450374) (lf 1531274456545656852) (lf 3391797) (lf 16107044971)) (node (lf 7583703057) (lf 1843297) (lf 3342703) (lf 7583703057))) (node (node (lf 11208302727) (lf 139100905971885) (lf 1085498367919390896) (lf 1925155)) (node (lf 18790645768) (lf 1053962173398220994) (lf 3195139) (lf 1597547)) (node (lf 876591) (lf 1794139) (lf 3178821) (lf 876591)) (node (lf 12550840499) (lf 1892455) (lf 3441021) (lf 12550840499))) (node (node (lf 24740957921293) (lf 12819316918) (lf 1126035161941164210) (lf 117659019165736)) (node (lf 1351843) (lf 909391) (lf 3293449) (lf 136353669906516)) (node (lf 7315234853) (lf 68725718556749) (lf 3391829) (lf 7315234853)) (node (lf 1499191) (lf 7584145449) (lf 10469531676) (lf 1499191))) (node (node (lf 46732801122323) (lf 1613893) (lf 114248139091603012690067514) (lf 126455917625396)) (node (lf 125906229436549) (lf 132506252353681) (lf 3227943) (lf 131956428636256)) (node (lf 11879702695) (lf 6510272591) (lf 3490145) (lf 11879702695)) (node (lf 136901614297257) (lf 1941613) (lf 548894) (lf 136901614297257))))) (node (node (node (node (lf 155653) (lf 4228358203) (lf 68726792429613) (lf 15301640222)) (node (lf 5704687637) (lf 15369674949) (lf 2072701) (lf 138550545711156)) (node (lf 56628540203047) (lf 5839151123) (lf 3195179) (lf 15301697636)) (node (lf 16040452263) (lf 8523620383) (lf 3309923) (lf 16040452263))) (node (node (lf 10000343173) (lf 4094074925) (lf 110620845065368920025317422) (lf 1335363)) (node (lf 5838659591) (lf 1712325) (lf 8523833407) (lf 14228676692)) (node (lf 101716168335525) (lf 1108003719927611542) (lf 3408183) (lf 16913358972)) (node (lf 797232803100295312) (lf 15504023779) (lf 3408249) (lf 797232803100295312))) (node (node (lf 1122313) (lf 4228341791) (lf 1007667) (lf 16643981347)) (node (lf 51131384569877) (lf 6241755205) (lf 3318163) (lf 16912449603)) (node (lf 1532077) (lf 14698569883) (lf 3342663) (lf 1532077)) (node (lf 1387141674136125476) (lf 131407143297191) (lf 3408255) (lf 1387141674136125476))) (node (node (lf 3422740499) (lf 21475344432) (lf 16577781943) (lf 131952670539816)) (node (lf 29140078370853) (lf 1712209) (lf 3424537) (lf 126458199326806)) (node (lf 15906250925) (lf 105181121531399715726917660) (lf 3490135) (lf 15906250925)) (node (lf 105015777091751) (lf 8121098281) (lf 125354795368476) (lf 105015777091751)))) (node (node (node (lf 1597573) (lf 94905178124558541550665754) (lf 132507057823917) (lf 16107044894)) (node (lf 117110136283283) (lf 47834057990151) (lf 1711436586065559612) (lf 116560447045686)) (node (lf 96218610196615) (lf 14430134419) (lf 3326251) (lf 15301853284)) (node (lf 3288719377) (lf 8523538511) (lf 3228009) (lf 3288719377))) (node (node (lf 1543577607) (lf 8389107741) (lf 1080995317913600174) (lf 14362632278)) (node (lf 47832446984199) (lf 745551) (lf 141304224751841) (lf 15033983072)) (node (lf 792726454291169416) (lf 1843415) (lf 3277117) (lf 138554572243056)) (node (lf 3691421747) (lf 7315693637) (lf 3539321) (lf 3691421747))) (node (node (lf 2751537157) (lf 8523341879) (lf 2023651) (lf 1032227)) (node (lf 4228112407) (lf 15906513101) (lf 3449251) (lf 117661971955796)) (node (lf 1925295) (lf 68725718605909) (lf 3260747) (lf 1925295)) (node (lf 103916265447589) (lf 1108012517094375590) (lf 136349106503696) (lf 103916265447589))) (node (node (lf 14161191059) (lf 581699) (lf 17249018041) (lf 100067638165556)) (node (lf 88255274378863047984037892) (lf 53331750395921) (lf 3162395) (lf 136353804124246)) (node (lf 15906349229) (lf 139103322218701) (lf 3211615) (lf 15906349229)) (node (lf 9076653869361651925158) (lf 909419) (lf 136349911810076) (lf 9076653869361651925158)))) (node (node (node (lf 1597587) (lf 12550824091) (lf 139104127590573) (lf 11274616867)) (node (lf 1237015) (lf 15503909063) (lf 141304224768189) (lf 126456051843126)) (node (lf 127005875364007) (lf 1531274456545771588) (lf 3277107) (lf 136354877866086)) (node (lf 7583703085) (lf 12913153246644708950046) (lf 3211631) (lf 7583703085))) (node (node (lf 4765048839) (lf 139100906021045) (lf 141303419363565) (lf 15302156388)) (node (lf 18790662164) (lf 1695939) (lf 141304157569248) (lf 15436636262)) (node (lf 385069) (lf 2040021) (lf 3506497) (lf 16912466044)) (node (lf 3691405331) (lf 125909249589412) (lf 3375485) (lf 3691405331))) (node (node (lf 92918464454789) (lf 69823216705591) (lf 2056371) (lf 11274838056)) (node (lf 319523) (lf 8707854109071898083468) (lf 3358983) (lf 14227955796)) (node (lf 4094042157) (lf 53332555767837) (lf 3293521) (lf 4094042157)) (node (lf 828761849185206420) (lf 8121016421) (lf 92369446043676) (lf 828761849185206420))) (node (node (lf 1220629) (lf 1630403) (lf 8389615707) (lf 117659824472116)) (node (lf 125906229469349) (lf 132505178595473) (lf 3227941) (lf 126458870415456)) (node (lf 7449485359) (lf 6510305367) (lf 3375457) (lf 7449485359)) (node (lf 9076653868811560468630) (lf 1958123) (lf 11274616862) (lf 9076653868811560468630)))) (node (node (node (lf 4630585349) (lf 4094124085) (lf 1957999) (lf 12214255651)) (node (lf 2080563207) (lf 14027382981) (lf 1153060609606910140) (lf 136351656640566)) (node (lf 1384489) (lf 990909030104334484) (lf 3424565) (lf 16108052592)) (node (lf 91882494582086001678942224) (lf 193520556802128) (lf 3359091) (lf 91882494582086001678942224))) (node (node (lf 13355786375) (lf 139100905971869) (lf 9445818464107209818288) (lf 1335403)) (node (lf 32437673631771) (lf 1679437) (lf 3227907) (lf 1925315)) (node (lf 876603) (lf 761947) (lf 3227973) (lf 876603)) (node (lf 12148170899) (lf 7449927751) (lf 3506557) (lf 12148170899))) (node (node (lf 44533509398537) (lf 12819284142) (lf 16712130791) (lf 123156577386536)) (node (lf 1368227) (lf 647183) (lf 3391763) (lf 138552693194836)) (node (lf 7315365933) (lf 51132995575837) (lf 3424597) (lf 7315365933)) (node (lf 1396149973036711974) (lf 8121016361) (lf 13087506460) (lf 1396149973036711974))) (node (node (lf 3557007381) (lf 55531042086981) (lf 16980599003) (lf 12080472116)) (node (lf 6641602578041397330052) (lf 1728595) (lf 3309863) (lf 136354475212896)) (node (lf 12819243183) (lf 8523620439) (lf 3514795) (lf 12819243183)) (node (lf 136901614280873) (lf 68727060930661) (lf 1597470) (lf 136901614280873))))) (node (node (node (node (lf 548871) (lf 4094124083) (lf 110016382146554406048989228) (lf 15435874334)) (node (lf 46732801187861) (lf 15369543813) (lf 68726792364093) (lf 12080627764)) (node (lf 56628540137479) (lf 14430150867) (lf 3244331) (lf 15772450916)) (node (lf 16040583343) (lf 8523571287) (lf 3342691) (lf 16040583343))) (node (node (lf 11074183301) (lf 4094074909) (lf 132507192058063) (lf 14227767331)) (node (lf 5838921751) (lf 1613961) (lf 8523735103) (lf 14362001475)) (node (lf 101716705222823) (lf 15101255893) (lf 3506487) (lf 1032299)) (node (lf 1080961229026328744) (lf 8634112179769926238370) (lf 3424633) (lf 1080961229026328744))) (node (node (lf 1140924423) (lf 8523341883) (lf 679987) (lf 16644333688)) (node (lf 10478164998020038606868) (lf 7315497029) (lf 3326211) (lf 16913031292)) (node (lf 1925293) (lf 1810525) (lf 3162443) (lf 1925293)) (node (lf 1387141674136125460) (lf 1108016365720846534) (lf 3539327) (lf 1387141674136125460))) (node (node (lf 5570224147) (lf 21475328048) (lf 16577650871) (lf 136350717116456)) (node (lf 29139809902597) (lf 62128917192783) (lf 3473689) (lf 14362173526)) (node (lf 12684992677) (lf 139103322218715) (lf 3178845) (lf 12684992677)) (node (lf 101717107859607) (lf 1621357445350457384) (lf 126454307012636) (lf 101717107859607)))) (node (node (node (lf 1335431) (lf 12819341499) (lf 139104396091597) (lf 16643981342)) (node (lf 99516339626117) (lf 56630687883271) (lf 1711436585126035516) (lf 117659958689846)) (node (lf 127005338443943) (lf 14698569875) (lf 3178801) (lf 15435915366)) (node (lf 7583703087) (lf 5839118367) (lf 3342697) (lf 7583703087))) (node (node (lf 2617319431) (lf 68723570810925) (lf 1974385) (lf 15033172003)) (node (lf 84023517546408279781031942) (lf 12175328519692063703106) (lf 141304224686305) (lf 15301640259)) (node (lf 828755251310133384) (lf 16711950551) (lf 3375425) (lf 16107159664)) (node (lf 3959857203) (lf 6778560549) (lf 3187075) (lf 3959857203))) (node (node (lf 2751602697) (lf 4228243487) (lf 2023603) (lf 1335422)) (node (lf 10805805200) (lf 14832738501) (lf 3482023) (lf 123159530176596)) (node (lf 1925307) (lf 68725718605853) (lf 3293515) (lf 1925307)) (node (lf 101716973625493) (lf 1108016365720617126) (lf 9664708624) (lf 101716973625493))) (node (node (lf 14161207443) (lf 680003) (lf 140754200477880) (lf 12080144436)) (node (lf 99517413531813) (lf 62128917192721) (lf 3244315) (lf 138552827412566)) (node (lf 1433647) (lf 139103322218653) (lf 3277151) (lf 1433647)) (node (lf 9076653869361651925142) (lf 876643) (lf 10470015004) (lf 9076653869361651925142)))) (node (node (node (lf 873787397950718084) (lf 16845856923) (lf 139104127393965) (lf 11275624488)) (node (lf 2080563219) (lf 15503777927) (lf 141304224653501) (lf 12214689846)) (node (lf 127005875298439) (lf 1531274456545771540) (lf 3309875) (lf 138553901154406)) (node (lf 3288670225) (lf 12913288357932333383710) (lf 3285391) (lf 3288670225))) (node (node (lf 79187223900077411688054791) (lf 139100906021021) (lf 1153054011731837136) (lf 15435874339)) (node (lf 153933104447496) (lf 1794255) (lf 3162371) (lf 876611)) (node (lf 483373) (lf 2040033) (lf 3522881) (lf 483373)) (node (lf 92484965266054652776169490) (lf 1062975421309026468) (lf 3391869) (lf 92484965266054652776169490))) (node (node (lf 11342585993) (lf 69823216672815) (lf 1859795) (lf 13087604776)) (node (lf 417827) (lf 663631) (lf 3383707) (lf 15772319828)) (node (lf 7315267629) (lf 68725987057741) (lf 3342673) (lf 7315267629)) (node (lf 846776247694688404) (lf 6913040425) (lf 98966515908636) (lf 846776247694688404))) (node (node (lf 3556941843) (lf 1728707) (lf 8389615675) (lf 123157382692916)) (node (lf 125905424130181) (lf 16175079633) (lf 3309861) (lf 15033262176)) (node (lf 4228243495) (lf 8523620443) (lf 3408225) (lf 4228243495)) (node (lf 101717107974313) (lf 1925347) (lf 12080021534) (lf 101717107974313)))) (node (node (node (lf 2483200005) (lf 4094124061) (lf 69826572574823) (lf 12215148598)) (node (lf 3691241495) (lf 1630405) (lf 1153060609606779068) (lf 138550679928886)) (node (lf 26940786663461) (lf 1761367) (lf 3506485) (lf 16643981419)) (node (lf 132503030849705) (lf 1153045214430625952) (lf 3391859) (lf 132503030849705))) (node (node (lf 11208351879) (lf 139100905906333) (lf 1153054011731607728) (lf 1925283)) (node (lf 10404368998033204142098) (lf 5436448837) (lf 3252619) (lf 16107724912)) (node (lf 10994736881380318609442) (lf 745555) (lf 3293509) (lf 10994736881380318609442)) (node (lf 12550856883) (lf 6912794663) (lf 3539325) (lf 12550856883))) (node (node (lf 7674638247921714299016) (lf 175926021685296) (lf 16712130775) (lf 125355600674856)) (node (lf 1466531) (lf 16040730831) (lf 3277079) (lf 14228111444)) (node (lf 7315234829) (lf 68725718556701) (lf 3490133) (lf 7315234829)) (node (lf 1396149973036711958) (lf 8121098341) (lf 116558702215196) (lf 1396149973036711958))) (node (node (lf 5704491029) (lf 55531042021381) (lf 16980598971) (lf 15772057652)) (node (lf 1368103) (lf 5839167571) (lf 3457321) (lf 138553498501216)) (node (lf 16040468655) (lf 6510272543) (lf 3539297) (lf 16040468655)) (node (lf 136351858475176) (lf 68727060930637) (lf 14227767326) (lf 136351858475176))))) (node (node (node (node (lf 9518817198302440767492) (lf 8254890043) (lf 139104396091621) (lf 876574)) (node (lf 46732801122309) (lf 125907840311429) (lf 1711436586065690716) (lf 12214362166)) (node (lf 88859811084653856798556166) (lf 14295916691) (lf 3260715) (lf 131956697071716)) (node (lf 1450033) (lf 6107619359) (lf 3178857) (lf 1450033))) (node (node (lf 13221666949) (lf 8389107765) (lf 132507192058031) (lf 14228414548)) (node (lf 47832446984211) (lf 114362498449544) (lf 1720444884832075838) (lf 14362894422)) (node (lf 6789194545579406164104) (lf 1761493) (lf 3522871) (lf 1925246)) (node (lf 1080961229026328720) (lf 1876069) (lf 3449251) (lf 1080961229026328720))) (node (node (lf 2751537159) (lf 4228309039) (lf 1666398938913718322) (lf 16912449571)) (node (lf 10478164998020038557708) (lf 5167947789) (lf 3350935) (lf 1032259)) (node (lf 1433763) (lf 53332555817045) (lf 3195211) (lf 1433763)) (node (lf 1387137825643986964) (lf 1108016365720846502) (lf 123154966773776) (lf 1387137825643986964))) (node (node (lf 82814444134824463330082835) (lf 1597507) (lf 2039929) (lf 138549740404776)) (node (lf 55528894308389) (lf 53331750412305) (lf 3490073) (lf 15772336214)) (node (lf 11611185293) (lf 139103053766813) (lf 3277149) (lf 11611185293)) (node (lf 105015642742935) (lf 1925227) (lf 15771861020) (lf 105015642742935)))) (node (node (node (lf 1597575) (lf 16845873339) (lf 139104396091565) (lf 16912449566)) (node (lf 117110136348821) (lf 12027736546106338197510) (lf 141304224768237) (lf 123157516910646)) (node (lf 100616656707719) (lf 8043744303020015894674) (lf 3211569) (lf 15772467302)) (node (lf 3288703017) (lf 8523538463) (lf 3178861) (lf 3288703017))) (node (node (lf 4764803079) (lf 95509714816837451367415836) (lf 62129856946225) (lf 15033720928)) (node (lf 118209782145171) (lf 1679555) (lf 141303956250849) (lf 15302418532)) (node (lf 828759099802173576) (lf 2040023) (lf 3408193) (lf 138555109113976)) (node (lf 3557187603) (lf 129757741859012) (lf 3219847) (lf 3557187603))) (node (node (lf 9740061023700435124228) (lf 8523341871) (lf 2056419) (lf 98967321215016)) (node (lf 1335331) (lf 15906480325) (lf 3514795) (lf 125358553464916)) (node (lf 1053944579064430754) (lf 53332555767885) (lf 3342667) (lf 1053944579064430754)) (node (lf 846777897163571364) (lf 9076870067985174806694) (lf 10469228572) (lf 846777897163571364))) (node (node (lf 14161240211) (lf 811075) (lf 2056315) (lf 13087703092)) (node (lf 125905692598437) (lf 12396716465226540220432) (lf 3522845) (lf 14362329174)) (node (lf 3288719399) (lf 139103053717661) (lf 3318163) (lf 3288719399)) (node (lf 9076626847213796245654) (lf 1007723) (lf 286750) (lf 9076626847213796245654)))) (node (node (node (lf 1409359877) (lf 9224227824150620029082) (lf 9298240007368015970476) (lf 12080021539)) (node (lf 3691175955) (lf 127008023109831) (lf 139104127525053) (lf 15772074038)) (node (lf 6715398561535624495238) (lf 1531270608053633044) (lf 3375413) (lf 15436071014)) (node (lf 7583703081) (lf 12913288354633530064926) (lf 3309935) (lf 7583703081))) (node (node (lf 10134560903) (lf 103915996946589) (lf 1153054011731837104) (lf 15436374118)) (node (lf 18790662152) (lf 1794243) (lf 3187075) (lf 1925187)) (node (lf 483375) (lf 136354475983060) (lf 3547567) (lf 483375)) (node (lf 12282405043) (lf 129757741613220) (lf 3416479) (lf 12282405043))) (node (node (lf 15944059559941) (lf 69823216672799) (lf 1859763) (lf 116559507521576)) (node (lf 811043) (lf 647239) (lf 3178761) (lf 131955623329876)) (node (lf 4094009381) (lf 68725987057693) (lf 3375445) (lf 4094009381)) (node (lf 846777897163456660) (lf 8121098343) (lf 100066027552796) (lf 846777897163456660))) (node (node (lf 5704425491) (lf 1859779) (lf 8523833403) (lf 125356405981236)) (node (lf 125906229502117) (lf 16174948497) (lf 3211559) (lf 15772418144)) (node (lf 7449468967) (lf 6510305311) (lf 3440993) (lf 7449468967)) (node (lf 136901614297269) (lf 2056427) (lf 12214255646) (lf 136901614297269)))) (node (node (node (lf 4630683653) (lf 8389107771) (lf 69826438291535) (lf 548899)) (node (lf 5838725143) (lf 1712327) (lf 1139548160517701820) (lf 12214845494)) (node (lf 26940786647049) (lf 5839052823) (lf 3522869) (lf 16644923512)) (node (lf 132503030833321) (lf 1859683) (lf 3252619) (lf 132503030833321))) (node (node (lf 11208417415) (lf 1564735) (lf 1153054011597390000) (lf 16107044899)) (node (lf 10404369013426501156891) (lf 7315529805) (lf 3260675) (lf 16643981379)) (node (lf 1433773) (lf 745499) (lf 3342661) (lf 1433773)) (node (lf 12550824083) (lf 61029808136231) (lf 3359103) (lf 12550824083))) (node (node (lf 1543675923) (lf 21475344444) (lf 16712130743) (lf 126455112319016)) (node (lf 1859747) (lf 16040714439) (lf 3375385) (lf 123159664394326)) (node (lf 11879686309) (lf 68725718491165) (lf 3539285) (lf 11879686309)) (node (lf 1396146124410372118) (lf 7584129065) (lf 117658213859356) (lf 1396146124410372118))) (node (node (lf 3556941829) (lf 11953940561512599404548) (lf 16846119099) (lf 131953475846196)) (node (lf 30239724216359) (lf 6107603027) (lf 3522857) (lf 15033417824)) (node (lf 12819226791) (lf 8523620431) (lf 3195235) (lf 12819226791)) (node (lf 136351858458792) (lf 68727060930605) (lf 14362001438) (lf 136351858458792))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x97a23cc3ef08f1 0xf5c34c47358492 0x11340f847378d26 0x169c2bb41e983d2) (w 0x6dc0f641f189c6 0x23407881d68e73 0x121c22083128e77 0x1cfe04181c48e7b)) (q (w 0x17042b047418356 0x1d162e085208e87 0x2cc0ee874789be 0x16d23a4c0830356) (w 0x1d362ba874b8b6e 0x1d3e023804b000d 0x1d462268457078d 0x129a3a9c0a50165))) (q (q (w 0x6ac0ee4755883a 0x1d6617e83148eaf 0x7123adc5c10b7d 0x1d76222822500f6) (w 0x1b5c36d84070d9d 0x1a0419986708ebf 0x16fc2e085a08ec3 0x16dc297476388d2)) (q (w 0x1d9e2d785468ecb 0x166e26a859b088d 0xeba3b4c5b70ab1 0x15ec2bc476b880e) (w 0x1dbe3b285188edb 0x53a3b8c5a70ab5 0x36407680f30e0a 0x17062e0852c8ee7)))) (q (q (q (w 0x14b23bac3d30de1 0x98c0ed87778e8a 0x1dee22681d08ef3 0x12823bec1ab038d) (w 0x133c2d4477f880e 0x15322bcc57908d2 0x4f415685090ade 0x1e0e08781ee8f03)) (q (w 0x7b23c2c1bb03a1 0x131c2854787847e 0x16dc2d1450b827a 0x1df43c4c4690a32) (w 0x1e3611d849c8f17 0x523c7c5b70a31 0x1282360c6450d82 0x14723c8c371081a))) (q (q (w 0xf323c9c55d0af6 0x7423cac11108c6 0x17042df47978476 0x1e662bd855c8b83) (w 0x16923cdc1fb08d9 0x168a3cec5310b4e 0x1e7e23483170ed2 0xd9c15c47a185fa)) (q (w 0x1e9622283168f47 0x1e323d3c5090279 0x67c21f47a986da 0x17ec00a419f881e) (w 0x11940f745fb8be2 0x1e5e0db87968f57 0x97a3d6c24b03c1 0x169c2dc47778eee))))) (q (q (q (q (w 0x1ec621c84b28f5f 0x1ece12f824b0ddd 0x1ba412581970ef1 0x1b823dac4a90dde) (w 0x38407383f90762 0x14642da81c3091a 0x89c3d9852f0992 0x6ac3da86ed06a2)) (q (w 0x1ede23886ee8f6b 0x61c13247b98916 0x1ef612581da8f77 0x1efe125877703b5) (w 0x9923b2c7650b69 0xa0c1d947c18332 0x1f1623f84588f87 0x108c15687670b25))) (q (q (w 0x1f2612882628f8f 0x14143e5c59f0975 0x5a420b47cd800e 0x53a3e7c3af0766) (w 0x7443e8c2330472 0x1c3e585488fa7 0x1d3424547cb855a 0x6ac0e1474d8736)) (q (w 0x1f5e2cf85488fab 0x1de23ecc1b703a5 0x10441d747798496 0x1f6e12582628823) (w 0x6fe0df847d08b1 0x53a3eec1ab03b5 0x1e8a11ac235047a 0x131c262423d86e2)))) (q (q (q (w 0x1c60dd807086e3 0x1162262c0890029 0x9e41d744c7837a 0x1e123efc3130f47) (w 0x1cec00a87858112 0x1f8e0de814e8fc3 0x121a3f2c08d0f2d 0x92c3ee47e788e2)) (q (w 0xd4c04283148fd3 0xae420a814e8fd7 0x128424e847b08fa 0x97a11ec23d046a) (w 0x89c20ac1c50ede 0x1dbe33b80830356 0x16cc26a85210fb9 0x1fb414986728fdb))) (q (q (w 0xfec1d8876e8fdb 0xd443f6848707f2 0x10f40b184348edf 0x1fbe19986ca8fdb) (w 0x45a3f8c19704c5 0x12223f9c179024a 0xffc24447f58eca 0x1fba3fcc2270fef)) (q (w 0xccc36e47ef86f6 0xdf430847ef8fde 0x13a23fec37b0ff7 0xa4c3f744e989a2) (w 0xbf4149868c8fdf 0x14bc3ed47ff862a 0xfec21b867e9003 0x1f42ea480387f2)))))) (q (q (q (q (q (w 0x15d4171839a900b 0x16d433f84c9087a 0x92c3b7c4870ede 0x1a14401847106f6) (w 0x7ec09181250cd6 0xf0c07e845b08da 0x200e08883510782 0xdec12583f90edd)) (q (w 0x11b409181250762 0x19ac342867708e2 0xf041e180fd08b6 0x48e401811106a2) (w 0xc643b7c7710b71 0xecc1fc8279090e 0x110418a48038762 0x16e42ae88078916))) (q (q (w 0x146c28e84cb099e 0xd4411387410a37 0x116c3cd81230106 0x16ec3cc87fe8abb) (w 0x1a7c23882270916 0x20c08883510aba 0x48e22d879b0246 0x12f42aec4bb000d)) (q (w 0x39c401870a8e83 0x7140e4844301c2 0x1e6e1a882270a36 0x1114265855b0629) (w 0x146c24581c50b72 0xf043cd86688ab7 0x1e6e3f780830246 0xfe41fd83af0dc1)))) (q (q (q (w 0x71c22283149013 0x156a28cc5190ab2 0x20c1a8880b844e 0x1e6e3cd84710fde) (w 0x10dc21e82cb0831 0x10661c185f48597 0x2036149837b0ce5 0xdec404c8090dd1)) (q (w 0xb2c1e08293053a 0x45c09f814b02f2 0x1e6c236880d03ee 0x36c3f7812308b6) (w 0x203e1e184830082 0xdec12587f10cb1 0xdec34686e90fe3 0x16d4264852f0526))) (q (q (w 0x5e4165880f090e 0x7dc08b813f0296 0x10406d8471101a 0x11b41a884830786) (w 0x116c3f781230f36 0x121c22181de901b 0x133c2d98525101f 0x15842b183fb09aa)) (q (w 0x29416583210e5a 0x1bbc09f817905fa 0x7dc14981170d3e 0x203439386850e16) (w 0x10407e80db0512 0x11b41a884830786 0x116c3f781230f36 0x13602680b68597))))) (q (q (q (q (w 0x135402e84df0b9a 0xc8420b856105a2 0x5e417e80a5087a 0x1bbc1d7813f0302) (w 0xa8414f81170d3e 0x1a140fb8293053a 0x36c14486690e4e 0x11b41e083c30082)) (q (w 0xe0c2ff405d88b6 0x174149837b0543 0x1fbc091879b0596 0xc243e2405d8906) (w 0xb2e041880a8247 0x121c17183f90871 0xd442b985b30736 0xb16162848685a3))) (q (q (w 0x14b4168818704c5 0x44c3f181ec85a3 0x1cc18c430981b6 0x1e6e0db81ce8b9b) (w 0x6f43e2c21108b1 0x44c06d814f0612 0x13fe26884fe8fc7 0x52293c4d10a4d)) (q (w 0x1cee0e8873b0376 0x1df2405c10d029d 0x134428f480d8106 0x147e3e6813c89a3) (w 0x14623e6c3f9090d 0x9e41d948118106 0x204418c881381c2 0x71240ac0830ab2)))) (q (q (q (w 0x20c28dc4430a36 0xd44165c2cb044e 0x2066282813c902f 0x121c3b7c76f0629) (w 0xab240dc443088a 0x8c40a7481d8a92 0x7ec39d8237846e 0x207e3b2848c8e77)) (q (w 0x131a410c4410915 0x4940a7811708fa 0x36c21e87ed02f2 0x1e3422981d4824b) (w 0x10c05c44538476 0x1fb603e85e88f1b 0x1162411c083038d 0x2012249c1cf0926))) (q (q (w 0x6a40ea48058106 0x209e0fb879a904b 0xec2414c1f70e71 0x9e418b482b8826) (w 0x20be04e81e0905b 0x20c3ee87470171 0x20c63b484e08e8f 0x12d625b84b5000d)) (q (w 0x20ba3f0c1fb0fc1 0x156418a425784ae 0x14bc13248338992 0x20de2ac88358992) (w 0x131241cc3530629 0x8dc41381d1004a 0x1cca262c1b703ee 0x27c307482786f6))))))) (q (q (q (q (q (q (w 0x1bb241ec0b31077 0x20fe1498827904e 0x1e02420c37d0be9 0x121c24583e902b6) (w 0x35422181b1048e 0x9a41bc8373057a 0xc4c1cd81df03c2 0x155c2b985b30a4a)) (q (w 0x15842b184d5099e 0xbf41a880a50642 0x24c11f88288b67 0x14bc059825f1087) (w 0xc542ac84c909c2 0x13142f6807d0456 0x1c9c342869f0226 0x116c14482730b66))) (q (q (w 0xd4402080fd01b6 0x20c405945b385fa 0xdec2d94831862a 0x34406a88228b67) (w 0x16ce40b85b2908b 0x92c3de874505a1 0xb461cc86ef0966 0x13240c388010ddd)) (q (w 0xfe440485590872 0xb44222881b062a 0x3f414e829f0f6e 0x16cc1a883c10786) (w 0x176149883f00ba 0x2cc05c80970e9d 0x16cc02e868c85a3 0x97a02ec293107e)))) (q (q (q (w 0x24c414823f0456 0x1ede270852f0166 0xc54220822b0915 0x1edc26485590b6a) (w 0x17408984c50bbe 0x10406d845b04e6 0x205c33986e706a2 0x176149883f0b66)) (q (w 0x131606d81130989 0x1cee06d873b022d 0x1ee23dbc2790625 0xbfc3db47b98b6a) (w 0xafc21c82ad1012 0xb8c37286a507f2 0xd41cd82db101e 0x132c26985210aee))) (q (q (w 0x2dc26f84e309aa 0x15343a780070142 0x142425e84c30976 0x8a410f813d0a0a) (w 0xd442ac85b50f72 0xd637286290d4a 0x1c16dc0a1016d 0x141425e84bb0e9e)) (q (w 0x1ecc114821f027a 0xd426484e10a5e 0x5b40bc810d0cb2 0x177c262868d0e76) (w 0x1cc03b808100fa 0x1b9c40b867300ba 0x16cc35286290dca 0x10407e828904e6))))) (q (q (q (q (w 0x20fc14983c10786 0x146407386e0806b 0x17fa02ec083102a 0x14bc05982630196) (w 0x65c02e84c909c2 0x20c1e081110cb2 0x13a261c4a90dd2 0x140400c84b709ae)) (q (w 0x634264813d0a32 0x28410d82230332 0x1d243df87790a46 0x6ac3da87bd0e8e) (w 0x1ba4261868d0496 0x3f41bd86290dca 0x130e04184a90782 0x130c269c7fb0ddd))) (q (q (w 0x12f400c855c8987 0x4f428b8505101a 0x86c111818d09aa 0x1de429080970142) (w 0x1ef43a387490f7e 0x138a282c24b0356 0x2cc29885098b4e 0x17fc128809504c6)) (q (w 0x15241bf82ac8a33 0x14643a784bb097a 0x1a9431486e50106 0x9442ff4519832e) (w 0x138c265853104c6 0x19640cb85190172 0x1ba4282868d0222 0x1a9431486e50dde)))) (q (q (q (w 0x130c1a783470ffa 0x130e25480fd0106 0x146613182510be9 0x1842291c8410ce5) (w 0x9240f0455d86f6 0x2cc42182628b4f 0x14ba2d9c4df0a5a 0x8fc0cb82631066)) (q (w 0x148c08888290cb2 0x1ff4374845b0986 0xd4c01a84a90526 0x10c41cd473b80fa) (w 0x1324297857504c6 0x110c18a84a70ab2 0x1cec346824b0f7a 0x1ff437486ef01fa))) (q (q (w 0xd4c01a84a90526 0x10c62df852100fa 0xa7414882d30571 0x123c2488167053e) (w 0x1f8c22c849308f6 0x1ef434681b703ee 0x9cc21882fb088a 0x130c29183c101fa)) (q (w 0x1ff437786e708b6 0x59e29080350526 0x65c3a780e10241 0x6dc0fb86590926) (w 0xc040ef868d0222 0x3f422d82fb088a 0x12a437486290d4a 0x152425e84bb062a)))))) (q (q (q (q (q (w 0xdfc1ba82e9055a 0x15642bb84fd0736 0x139426484cb099a 0x24c05984e109c6) (w 0x148c1e0852102ce 0x1bbc37286a50986 0x12a414987fd0dd2 0x59e03e8353006a)) (q (w 0x65c16885b30ffd 0x12f426b84bb009e 0xab42a28549096e 0xdfc1ba82e905da) (w 0xc641cd802b0036 0x155c2b980b30172 0x1f40b384d509be 0x116c261852306a6))) (q (q (w 0x1bbc37286290d4a 0x12a414987fd0dd2 0x20bc2ff4167806a 0x1fc429684d50a42) (w 0x8ec34687e10496 0x1ba40b385df098a 0x148c3fe86e70dde 0x36c13984a90986)) (q (w 0xa4c01a804101fa 0x29404e85fe82cf 0xdec34f42d18526 0xa4c168868d05a7) (w 0xbee06d87f285a3 0x10c6374837b0e59 0xd4c112883500b9 0x196411e81970bbe)))) (q (q (q (w 0x20dc3f5448f8dce 0x8f40cb85ed044a 0xbf41bd87270cd2 0x9cc2188523091e) (w 0x2042218c3c101b6 0x14bc07383530992 0x196433986e10bbe 0x864269837b04ca)) (q (w 0xae42288341093a 0x1034203823d024a 0x10f421a818707e2 0x44408981f70862) (w 0x10406d827305a2 0xa7c23683c10786 0x116c01a81670522 0x16dc02e41258526))) (q (q (w 0x177c059835309c2 0x196411e8673100a 0x36c088811303ee 0x176373845b08da) (w 0xdec02e87ad0d19 0x1761e080fd04e6 0x17437782fd0641 0xa242908561024a)) (q (w 0xa4c01a81670522 0x8f43f585ec80bb 0x1bbc393868505fa 0x49606d811303ee) (w 0x1a7a168c3530bad 0x49622d846d024a 0x1b9a1a0c37b0d19 0xdec2ef43c186f6))))) (q (q (q (q (w 0x19cc3ae87ea881b 0xf0411e840d06f6 0x4941a0811303ee 0xa4423680db04e6) (w 0xa4c22d803502ce 0x17426a85570a2e 0x1fc40fd8672806b 0x18a437286e90a0a)) (q (w 0x1572092c37b0d4a 0x158c26785250b4e 0x1bbc17e80a50642 0x76417d843d024a) (w 0xd41e1829f0082 0x11b402e84d50a5a 0x3f4149845b02ce 0x27c2fb40358512))) (q (q (w 0x4961bd86dc80bb 0x1f4a0b3c1ab03bd 0x8f606d8117036e 0xa7e190844503bd) (w 0x121a01ac0350fdd 0x122217dc4c90b6a 0x1fc05c4341844e 0x10362d684ea8787)) (q (w 0x1964218c37b0cd1 0x12461fd8486891f 0x84e10a821308b1 0x85615687670ad5) (w 0x7dc2364397872e 0xecc16783b08927 0x12ee04f8600896f 0x175a25ec281075d)))) (q (q (q (w 0xd743ac44c380fa 0x12bc23644c580fa 0x132e05786c08993 0x13361ae876f0915) (w 0x10aa267c07d08e2 0x10843c044d385be 0xe8c1e344d5883e 0xfee1fd848889bf)) (q (w 0x122c271c7af0b49 0x13ae3a185a089cb 0xf2a27ec4070935 0x115c0e7403b8076) (w 0x145e22b81d28a0b 0x1a290c2f50879 0xf84383437186e2 0x3e40e9452587c6))) (q (q (w 0x1ce40bf81ee8a5b 0x118c39c417f836e 0x14d629b85348a93 0x133a2abc4710915) (w 0xfc0f544cf85fa 0x12f620484bc8ab3 0xf122b0c3d90e25 0x1e7413145638746)) (q (w 0x1696128857788d2 0x9fc15687d70a75 0x12061fb84808a77 0xc3a1d2c2770749) (w 0x36c08b427584ea 0x46606d8118822f 0x105a187c3f30855 0x36407d441787e2)))))))) (q (q (q (q (q (q (q (w 0x10ae22f882881f7 0x134a249c45f0925 0xfa420244d387e6 0x41e0698106880b) (w 0x9fa0dac0d50369 0x9ac147427f84d2 0x108e1f58422851f 0x3aa1d0c3ed0741)) (q (w 0x2a42d340d181a2 0xc26231830881d7 0x1a26ac3eb09a9 0x12e400344c18982) (w 0x1e25f80068973 0x4f2033c4db00cd 0x140c09e44bf8a02 0x4f6283813c89b7))) (q (q (w 0x6d2280c5130369 0x14a410541b58a2a 0x140e2a282ac8417 0xab2283c5470559) (w 0x153415645138a96 0xab62a782ac8a2b 0xe82294c5810741 0x15fc1d045458b0a)) (q (w 0xe862c183a08a8f 0x11e2223c59d088d 0x16dc03344798b62 0x111e2db844680cf) (w 0x13ba273c57b09cd 0x14dc10544ef8a6e 0x12fe2d684be8417 0x12e2281c5ad0a05)))) (q (q (q (w 0x16bc26d44b98b5e 0x141e2d7850689b7 0x13ca29bc5af0a8d 0x167c27c44f38b3e) (w 0x15062cf854089f3 0x14a22a3c59f0b15 0x165400345298b3e 0x4f62ca813c800f)) (q (w 0x1362289c5950a25 0x15bc29e44d98ade 0x152e2b785528a7b 0x13022a6c56f0ad1) (w 0x15bc28a44c18ade 0x153e35d80148a2b 0x52159c2b30029 0x188400a427184e2))) (q (q (w 0x15a635c80148aa7 0x52133c2670029 0x9dc00a427384e6 0xabe157801484ef) (w 0x5215bc2b70029 0x1abc00a456f8caa 0x15fe35180148af7 0x522c0c6c50029)) (q (w 0x1af400a45838d92 0x162e35380148b0b 0x522cac6890029 0x1aac00a459d8d66) (w 0x169e33780148b3f 0xae200ac5db0029 0x2c15c40138026 0x3e00782b88017))))) (q (q (q (q (w 0xe9215cc63d0a9d 0x33c2a943a581be 0x154e31d85688a9f 0x9da133c62304cd) (w 0x35c2a2427781be 0xe8606b83a08a8b 0x14a229bc0d70a6d 0x18542b7452981ae)) (q (w 0x15be319857a8ad3 0x16022bdc6270afd 0x19342c1457f8c92 0x160e32085848b03) (w 0x16522c2c62b0b15 0x18dc2ce458b8c3a 0x1676317859e8b2b 0x522cfc6190b4d))) (q (q (w 0xc240f440158ba2 0x6bc0d6851e8613 0x3c00986c08a3f 0x7722d3c71f0016) (w 0xf2a2d6c2490152 0x16c608885af88c6 0x16ce234879d04bd 0x92434f45b584a2)) (q (w 0x3c40e945b784a2 0xf7433b45bf836e 0xf7439645d78cfe 0xf7434c45db8e16) (w 0xf7439546218d22 0xf74388462f8e12 0x1e74234463b87a6 0x192608883c68c7b)))) (q (q (q (w 0x11bc1e7841b094d 0x940e743cf889e 0xc0417f87ca804b 0x1da43d281c488df) (w 0x146c2ad46558f1e 0x156e04b87408a37 0xb9617282e90559 0x1372337c0890af5)) (q (w 0x772003c0ad000e 0x6ce04b80ad8366 0x2ca26ec3470625 0x772344c077012a) (w 0x11f424e46a3888a 0x1aae128860c8d4f 0x14aa357c3830c19 0x76a09ec22f027a))) (q (q (w 0x3c2c0422f8886 0xe6a295c7270016 0x26c05b42e985d2 0x2842ad46b3808e) (w 0x1ae61a8839a8ab7 0xfa41f784890e41 0x1af623883fa8d77 0x111a362c3ef090d)) (q (w 0x11d424546c98362 0x132e05884ca8e77 0x1d1e0b88173094d 0x1d3e13682690625) (w 0x5c40b7822f0e8d 0xbbc2818550845f 0x5c40b781e08aa3 0x1b161f486c482df)))))) (q (q (q (q (q (w 0x1cea3aec1530919 0x20405c473b843e 0x9ec23747678096 0x1dbe3a783150632) (w 0xf123bcc4e90b55 0x86412f479d8526 0x1ebe122825e8f5b 0x97a3d9c02904e1)) (q (w 0xb6a3dac21f0486 0x3c2b74047808e 0x1d7216dc00b0026 0x23c18d475d82aa) (w 0x3643d94305860a 0x1ece12682628637 0x1cf23dbc477094d 0x10123dcc2bd057e))) (q (q (w 0x108a3dfc5150b22 0xe0c30147cb8b32 0x1eba3e9c3e10e16 0x63c3d347af843e) (w 0x93c13147d78312 0x109c08983c68fc3 0x2c00785848fc7 0x1ed23f7c6e70026)) (q (w 0x1eba3f8c73b0eca 0x155a3b2c73b0eca 0x1abc39847f38432 0xc4a3e9c7d30fff) (w 0x11f424d480185fe 0x183c1c187329013 0x203e21383cc901b 0x1acc34487670e81)))) (q (q (q (w 0x1fd63fa825e8d67 0x20461bf83750a29 0x20561bf83751039 0x137240dc769062d) (w 0x4c29544dd85fe 0xbac1cd452b8e4e 0x37406c81ce9053 0xc8c22a83ca905f)) (q (w 0x20de1a8869c906b 0x23e04780910029 0x8a41ff881f04c9 0x22e045808e8123) (w 0xf2c1e28183022d 0xe961fa83a4811f 0x74240fc2190919 0xcbc3e94025804a))) (q (q (w 0x1f4c37782a10fa7 0xb7616e830e8fa7 0xc4a3d9c18b0f65 0x15e41cd483f8756) (w 0x9fc29e85908af3 0x56c00f8591880a 0x9ec39e4843862a 0x9ee3a587690802)) (q (w 0x76a200c2d50735 0x77a081c2470206 0x2064260855b020a 0x644132473d8f4e) (w 0x168c23448478452 0xc62425c7691093 0x96a426c27d0102 0x126212cc2590292))))) (q (q (q (q (w 0x101c24c425b895a 0xee01c803a909f 0x214632e83dd0cc5 0x9fa163c2c7018d) (w 0xec229cc4b50a72 0xf1a429c40b01ee 0xec201ac3c5006a 0xe8c1d748558746)) (q (w 0x117c2ac842a90af 0x12a4236442b836e 0xfe01f81188953 0x99208cc08d0a59) (w 0x129a296c2290eba 0xc522acc4710ec6 0xc8219ec33b067a 0x13ac234475d814a))) (q (q (w 0x9b4135875d09d7 0x9b4041879e90b3 0x1d142d0485b84d2 0x77442fc46910bb) (w 0x218e0d581c490c3 0x1d3a432c7690625 0xd4c18c474f86a2 0x2a42fc486780fa)) (q (w 0x2a6136826b0642 0x11a23a7c84b0e9d 0x216435248698b42 0xc9c3ae86a490b3) (w 0x9b413585a10e86 0x1a92436c46910d7 0x13ac190486f8656 0x21c614883c489d7)))) (q (q (q (w 0x1b22439c0f30251 0x81e137826d040e 0xe8c364c4610f39 0x9b413583208f3b) (w 0x11a443285a290eb 0x21de04281c490cb 0x4f21b7c36f093d 0x1a82103c20702a6)) (q (w 0xcbc352486d90da 0x21ee0ca826290f3 0xec243ec24b094d 0x92c0ee487f880e) (w 0x20c18b48818356 0xeba441c26904da 0x5bc10348858506 0x1ad430f826304be))) (q (q (w 0x2182103c5270a6a 0x1d3c361461f8886 0x221e0d5844690c3 0x2166343832b10b1) (w 0x10d2444c0730f41 0x16a4234488b82fa 0x18f631e8264911b 0xeca404c4071011)) (q (w 0x92c12e488f8746 0x1fde11487f69123 0x1afa047c293011d 0x1aa242cc859066a) (w 0x21e4363885906f6 0x1a1c3a7886c90f3 0x21e435f88590d52 0x274124820690db))))))) (q (q (q (q (q (q (w 0x1a8442d88670bf2 0x1da42d5886d04d2 0x216435484690b46 0x21ac34388790d7e) (w 0x21e435f868708d2 0x1a1e11f825e840f 0x194a2d9c24b0b65 0x3d41d9485987b6)) (q (w 0x12b43bf40f58746 0x21b608881ee90d7 0x97a43cc345093d 0x27c27540c38186) (w 0x9b413586a50bf2 0x1f6244ac3271127 0x216444bc1f501e6 0x1cc103885b0cda))) (q (q (w 0x11a42d18769062e 0x9b444a86a104d2 0x6dc11d81d490b3 0xf4c3564899840e) (w 0x1e5c430485990b2 0x194c19581f50d52 0x19b4449820707c2 0x1f42ec807310b6)) (q (w 0x11a42d18769062e 0x2254350826d04d2 0x11f406082168ca7 0x3dc07c814f04ce) (w 0x8dc11e889903c6 0x1d3c08981150d86 0xcac14986a90796 0x194c35683a3112e)))) (q (q (q (w 0x1f42ec88590d62 0x6dc3b4831700e6 0x216c234866d0b46 0x224c23288950d42) (w 0x9a413686b70c46 0x4c2bd40c1840e 0x8f636a800f0016 0x13aa2ecc46303d5)) (q (w 0x118c26344eb85fa 0xa601480fa898f 0x16c207dc3af02ca 0x21c1b846238746) (w 0x8340a7465380f2 0x216624e849902d6 0xc8228fc51f0389 0x149c3a181df0066))) (q (q (w 0x2ae05585ab0b42 0x18c2430c37d0bdd 0xf6c1e98613112e 0x225619786289127) (w 0x192c19a862d06f6 0x226e1c1862c9133 0x1e0a44ec38f0bdd 0xe943e247838162)) (q (w 0x33c07680f3029e 0x8340e747c58c72 0x2e244fc1f5036e 0x10c3bcc4690ef2) (w 0x53c0e781610262 0x33c03587c5113e 0x1ce40bf80730c72 0x7d40db81ef0222))))) (q (q (q (q (w 0x923e2c8990c86 0x4c444f814f02c2 0x1f142a780f10046 0x7bc0bf8739021e) (w 0x7d40db8639019e 0x1f16273888c8e73 0x1ce4049888d8166 0x1ce603988990c86)) (q (w 0x18a244fc17b0251 0x1ce4232864b113a 0x17bc1c7864a8e73 0x2bc2df854e913b) (w 0x7d43c1873903de 0x18d22a7c1b708ca 0x18a42a781111126 0x1ce444c8643113a))) (q (q (w 0x1ce617a84388a9f 0x184a26fc11309bd 0x2264321854f07b6 0x18c421384de9127) (w 0x118c1f183e10c7e 0x226432188930c6a 0x17ba449c54f0c26 0x17be325832b1136)) (q (w 0xdec31283310c59 0x192c238844705fa 0x18b206bc0d701aa 0x35c314462d90c2) (w 0x21e418940d78bde 0x53c312847d05fa 0xebc07b82790506 0x191c3e884070762)))) (q (q (q (w 0x1da42f7862901ae 0x18e406784690b46 0xf8431883a31126 0xf8c31f83db0c6a) (w 0x2264321854f0c26 0x34c3de864a819f 0x186c069c85f01aa 0xcd432140d5819e)) (q (w 0x35644a862d01aa 0x7f206bc0f71055 0x34c32142838236 0x33e067861b01aa) (w 0x203a069c3510eb1 0xa541e540d5821a 0x17be3c488448a9f 0x97a309c34f05d1))) (q (q (w 0x118c26f461b84a2 0xc9c2f7862489bf 0x2264321889d0c52 0xe82067c0cf0c2e) (w 0x9bc29443a184de 0x151613785448a53 0x10aa29bc26f0a6d 0x7d42df442b83ee)) (q (w 0xd622d80348b7f 0x9ea2f7c4650f05 0x11241e7427b86b2 0x2460c98090879f) (w 0xf261e4844b0799 0x1c021e6c3590f71 0x172a30bc3db07c2 0xab2312c66500aa)))))) (q (q (q (q (q (w 0x71a314c347069e 0x33c29c40e981d2 0xe7617a839c8a73 0x18b6101820503b5) (w 0xb6a318c0a50169 0x8e425042db8e0a 0xf843344635881e 0x141c2b583948c73)) (q (w 0x190e36387250c7f 0x14e4156834b0625 0xc4a323c0cf06e2 0x1d2c3b48359058a) (w 0xe0c1be86ee858b 0x192c2ae85fe8c97 0x139627284688abb 0xa3a30fc61f094d))) (q (q (w 0x6b439f45438a86 0x1cfe04f80b68c97 0x12d226ac0cf09a9 0x33c25c44b5819e) (w 0x11be067846e8973 0x1d021b8c0cf06e1 0x33c2604741819e 0x1d6606787a68983)) (q (w 0x2062285c0cf0a15 0x33c25f4783819e 0x136e06784da897f 0x1a3b7c0cf0edd) (w 0x33c3c04007819e 0x1e2606787d68f03 0x1aca09ec0cf0279 0x33c2ad46b3819e)))) (q (q (q (w 0x1cf6067873c8ab7 0x194a28fc0cf0a3d 0x13ec08340cf819e 0xf4c34944fb8982) (w 0x13043ac46538d22 0x15440c887808d23 0x1e9e3a881ee8323 0x192220ac0830829)) (q (w 0x12d426b46498746 0x130427a47b9809e 0x3c2ce47bd81a2 0x1f5e37b80130016) (w 0x10fa407c3710559 0x39c0e34819880e 0x202e06d880a908b 0x15941b0485f8792))) (q (q (w 0x743de45658a06 0x1e6a3dec1c3038a 0x5cc211486183ea 0x21de11288768847) (w 0x772436c46310d9 0x1922449c1ab014a 0xfc4442489588c6 0x1041e2488587ea)) (q (w 0x22661fa83f3078e 0x74422c806b0571 0xae61fa83f7004a 0xa3e40e8541051d) (w 0x129a2a0c1010fb9 0x11c43aa489b89aa 0xfc41fb849a913b 0x129c1c484d48937))))) (q (q (q (q (w 0xffe1ff878089ab 0xfe0f5803f03d9 0xf22252c4a503c1 0xdc42a148a18512) (w 0x1c8c1b785e68a87 0xec401483ae86df 0x12bc17c84348053 0xe3c30442f98dee)) (q (w 0x1c9c14988a38dce 0xf1423088a2914b 0x22941f9872707ea 0x18261be86089147) (w 0x203a452c3c10e4d 0x1dcc1d8480f85aa 0xfc40a6814b0e0a 0x1a8c3ae414d87ea))) (q (q (w 0x1d0c2d58527014a 0x92c39346a38b42 0x229e19a871e8ee7 0x864112822706dd) (w 0xc621b7c3f107ee 0x127c13c83450106 0xdbc39186d5075e 0xfdc3dd8219044e)) (q (w 0x16ac29a83f507e2 0xdbe23485a30ed2 0x1c3c1b783d30e09 0x6dc0f5436f9146) (w 0x19f41e9814c8f77 0x228c387836f1153 0xf4c442870486df 0x229e1b788a69157)))) (q (q (q (w 0xdec456c32f0dcd 0x142a458c6f7115f 0x22c2459c21b0446 0xdbc38f8727114e) (w 0x229e40b86f686df 0xfc41f988af05f1 0x5141b781a50346 0xf6c38f41458296)) (q (w 0x514451870f0cc2 0x8a43c0414586de 0x69604981f28347 0x51439342f9847e) (w 0xdbe2798782828b 0x121e239834b090d 0x18f2279c50b0b31 0xcd44534599844e))) (q (q (w 0xfd41f883b09147 0x22c61ec870e914f 0xcd437b48b58cc2 0xfd445a8035116f) (w 0x51421b871b03f2 0x45a45ac3f107e6 0x226622d83c71132 0x1f43a9832d0dcd)) (q (w 0xda41b686d50bce 0x14c428488af0dee 0x126424d821904be 0x1a5c12583f707e2) (w 0xda63918727116a 0xfd40a583f31131 0xfde3bb88928297 0xfdc36a83290dcd))))))))) (q (q (q (q (q (q (q (q (w 0x1a5c0d58773082a 0xda40fd867d044e 0x52c4584369916a 0x1c6c45a83690cc2) (w 0xfc41f98145086e 0xda623884888297 0x52c236845d1149 0x182437b414b916e)) (q (w 0xfde456814b0956 0x7140ee805f0f79 0xfec08281ab0a82 0x11c411387e90fee) (w 0x1d2c2e284d10a4e 0x17e125889d0b86 0xae2082c3751135 0x92c34b81b70856))) (q (q (w 0x14b410c8105047e 0x1d2c13d875b0aae 0x15f42ba85730a6a 0x1d9421c82e30736) (w 0xd41a884b30e1e 0xfd41f883f30732 0x11c40a581450d6e 0x1b541fb87230e4e)) (q (w 0x1ec201ac8b70666 0x1c141d783350546 0xfd41f883f3006a 0xd61fb814b028a) (w 0x1c8c19988a30da9 0xd601a867d07ee 0x19f433080f3114d 0xf4402f81010e0a)))) (q (q (q (w 0x1d542e2852703c2 0xdec37b84af0e36 0x1a5c373824b014a 0x116c22f845d0e1e) (w 0x1adc3938471006a 0x11ac1fb87230296 0x25c05940358296 0x4160d881da80bf)) (q (w 0x12c20a5c4bf0b1d 0xfc41f9843905ea 0x76e01a8483028a 0xab2151c0830391) (w 0x76c38d42b98716 0x5141f883f3086e 0x1b241e041db8e36 0xfd41f983db0e1e))) (q (q (w 0x12b437b87270cc2 0x1c7c38d81db0e46 0xfc41f98437006a 0x22a21e0c71b028a) (w 0x1b5401a871f0106 0x16ac27480b9064e 0xfcc1fa86c90e1e 0x33c29d831687ef)) (q (w 0x19f41a7862908de 0xf4c455814d0daa 0x172402480450e1e 0xf9c17b83f70d92) (w 0xd438f86b707ea 0xfc41f981450872 0xdec37385a30ed2 0x1db41cd833b06fe))))) (q (q (q (q (w 0x10e423482e30b52 0xfcc25687270dee 0x1c7c38d814507e2 0xf0421b8723006a) (w 0xfc41f9871b03b6 0x9143db4145828a 0xbde114863c83b7 0xf0604c80a306e1)) (q (w 0xd438f83e30cc1 0x64c12e43e7828a 0x1b2438743f78452 0x1c7c1fa83f307ae) (w 0x9e43d043f3806a 0xbc016829e87f7 0x136c27b429f814a 0x9143ac4415820e))) (q (q (w 0x1e8c3d0442b849e 0x221437386d50106 0x1c140a6867d07e6 0xf9c1fa83f107ba) (w 0xd601a871f028a 0x7820a2c2fd0589 0xd54414414d81fa 0x97408e87dc87cf)) (q (w 0x1ecc1738780823b 0x824102825c87e3 0x12b43d443f3836a 0x12b41b6845287eb) (w 0x144c2b38362886f 0xa9c17a833686c7 0x114e18e82890f1a 0x11761a5847309c9)))) (q (q (q (w 0x6d2235c4030911 0x11d424442098412 0x126600d853888eb 0x2d416b801b0a75) (w 0x6c05c449b8642 0xb0c19e849a8957 0x126e17e8315062e 0x187c2a0c3bf03c1)) (q (w 0x150c2b583950496 0x2da25cc2d70972 0xfbc1a04567805e 0x20c2fa456b87d2) (w 0x171604f85f48ae7 0x11aa2e4c4c10369 0x87c23a446b8452 0x45608a83ca88eb))) (q (q (w 0x179e1f783ed0b35 0x38e07182230391 0x20721d0c5150741 0x178a304c3590696) (w 0x1e0a330c6f106da 0x14e233ec243049a 0x1a5e18a83170586 0x13d215cc3850571)) (q (w 0xeba35bc27f0a7a 0x29c05646c9889e 0x53e01a814e815b 0x8d2184c0350611) (w 0xd411b4235806a 0x1b5601a87ce846f 0x2a373c0350fa1 0xd4007400b806a)))))) (q (q (q (q (q (w 0x4e01a8012801f 0x217a37bc03510b1 0xd44054705806a 0x18fe16b863e806b) (w 0x162a387c2470eb1 0x2aa38dc00b0026 0x33e067871f8356 0x1c8e06e80d903a5)) (q (w 0x115c1fc881f03a9 0x33a393c3b3076e 0xdf42b940cf85fa 0x1d9622181c28eab) (w 0x70c3de815104b9 0x86c11187588ee7 0x1e8e04186748eef 0x4ba085c10b0259))) (q (q (w 0x3cc44747b18342 0x11602280b68f9f 0x21823e8c09f0165 0x3c00a47f781e6) (w 0x1a5a405c00b0026 0x544132481f8042 0x1c6e007871a9053 0x17b242cc4c50bd9)) (q (w 0x1e5c2f6485f86a6 0x21b2430c07300fa 0x16c42ca486d836e 0x16ac2748752910b) (w 0x1dc04083708ea7 0x221613b888486e3 0x178e38487970bc5 0x118c31184d30c91)))) (q (q (q (w 0x22661c785f48c93 0x10ac253842f04b9 0x11c411384890ff2 0x129c211825c9137) (w 0x22963a3825c9147 0x229e0e2815701a1 0xdf430648a9838e 0x1f42f648ab8df6)) (q (w 0x173e03e85ce915b 0x1832457c07d0bc1 0xb0c1b148b1871e 0x11c411584cc86c7) (w 0x3be077882a899b 0xf1a3d8c0550f61 0x10a421d482b884e 0x10a63738497033a))) (q (q (w 0x53a21dc4ad109d 0xcc2a144138826 0x77422184a6909f 0x42a45ac5270eb6) (w 0x3b40a7410b80a2 0x75e0e881d70372 0xe3c30048b7846e 0x22ee144875c9173)) (q (w 0x1c9a1ffc3fd07fd 0x10a2393c31304f2 0x93c452442985e2 0x22f61c7860e914b) (w 0x7b245fc8b10e61 0x8432a46878d0e 0x230e1c785f69183 0x213a462c44b0765))))) (q (q (q (q (w 0xbf419081df05ae 0x1fac3c98876909f 0xd2c3c047938356 0x52c20247eb86b2) (w 0xbb6176839a8297 0x17243bc7410cf9 0x9243a4405d814a 0x36406d81288e93)) (q (w 0x232619a868e918f 0x71c34b8021062d 0x13c2465c78f0ed2 0x3441a380bf081a) (w 0x29c03382230436 0x7140e383150006 0x6ac3c787691196 0x342033c2fd0f26))) (q (q (w 0xd8c18a40a786de 0xe2c1b140bf862e 0x906120870e86df 0x103621d844f10fd) (w 0x10ee1c3838d06c5 0x1da432a881f0391 0x640e446558f1e 0x13841b1881a8e1f)) (q (w 0x223a1b1c0b31062 0x17b23c9c0e104f2 0x21fc320481b810a 0x13440e4481f81b2) (w 0x233e1d68316919b 0x234614280f90765 0xf842e9836d0cb5 0x21fc31945d38cc2)))) (q (q (q (w 0x36406f861507c2 0x149629288508cc3 0x1cb231cc6390e15 0x234e334885187c6) (w 0x235633f83e30c9d 0x235e32f83e30e21 0x20b207ac28501e9 0x113c3ef428580e6)) (q (w 0x101c3bf84fd068a 0xe761a2839c8eff 0x1a5a3efc2f51031 0x190234bc883035e) (w 0x20661f1811b0cc2 0x16ac29c84e90955 0x20ca416c4690f42 0x11a441685a306b6))) (q (q (w 0xeb43d0435b85fa 0x1d4c23448338f16 0x28c04c835a91b3 0x16ac13484e90166) (w 0x14821adc4690f42 0x14863478693084e 0x1a4e38383d70e01 0x1c063d087930f15)) (q (w 0x1042383c3ad0391 0xdec45c44118502 0x14aa46dc3350f27 0x103c0a748dd884a) (w 0x113c23e87e30942 0xe3c301440f893a 0x1e9e23187a691bf 0x1bca438c42510e1))))))) (q (q (q (q (q (q (w 0x1f4430248e1866a 0x2396420867491c7 0x57e014815f0761 0xd9e23d8367093d) (w 0x53a218c4310cb5 0x239e227847d0fc6 0x1952474c7d10c01 0xcd432d48eb8132)) (q (w 0x23be260877691db 0x1bfa209c47d0825 0x226434247fd8ffa 0x127420984a091e3) (w 0xd1437b4413846a 0x1bde0c687768943 0x9d2209c36d0825 0x131c10b806f0686))) (q (q (w 0x7d4436406f837a 0x85e06f881e837b 0x1f8a13ac4ad0fbd 0x9b4237434388c6) (w 0x11be134853884db 0x150a263c4611069 0x9ac24c453984d6 0x150e39188b68933)) (q (w 0x14ea0ebc82f03ad 0x9ac147453b84d2 0xffe1f483fe851f 0x10a23a4c09d0e91) (w 0x9b43234429895a 0x2a6054884e8c8f 0x1e1225cc26b0971 0xbc24c47858476)))) (q (q (q (w 0x236c19a87fc8933 0x1f8e1bd86008fbf 0x22fa3fec37b0ce9 0x1b2424f47df8fbe) (w 0x35a364c34504f2 0x202427e814f089e 0x9d421a817d0dce 0x207e1bd864c9013)) (q (w 0x2dc153c043054d 0x174603e85d0906b 0x14e240dc81b0d09 0x2943ae81e10066) (w 0x213e05682fd0102 0x1a7a3aac7550f45 0x1e5c3f647a390c2 0x17923f6c0730d32))) (q (q (w 0xc7419b486180fa 0x75e37381d690db 0x22de2f983e10c05 0x185c32e83d30cbd) (w 0x1e8436483148c2f 0x11a42d1876905fa 0xf6c379465d8fbe 0x119c436465f8cb6)) (q (w 0x198a364c3110fbe 0x20b2331c3d707b6 0x694275482d8132 0xf2421e828902f6) (w 0x6962318113084e 0xd142e9807d0629 0xbd40d245d38732 0x1da42e9840f0dce))))) (q (q (q (q (w 0x185c23184690b46 0x1f7c33081b705fa 0xf6c38b41a5895a 0x20222e9c669081f) (w 0x12b40d2840705ea 0x119c0fe81ff0cc2 0x17ca0d2c6c90fbe 0x18520fec60b07c6)) (q (w 0xe3c0fe46159032 0x1f7c0d281fd91a6 0xd9c40d87a0834b 0x9e443884110a56) (w 0x1f7c0148165075e 0x185e20388550746 0xe8c43884110fad 0x11ec438852a8cc3))) (q (q (w 0xd1443248098892 0x72240cc407093e 0x21411287a11026 0x21623485ab09a2) (w 0x194632883e30d31 0x18e434cc38f116d 0x239c40c48138fbe 0xebc13c80d70dce)) (q (w 0xe8c1a18463080e 0x59422488188687 0x215417e80290c2e 0x101c1d183af04f2) (w 0x202230bc7df1026 0x17b411d88190822 0x168c3b4831306a6 0x9e430b86ff08d2)))) (q (q (q (w 0x1f7c17e83a3075e 0x1f7c2e98813080e 0x112423d86608c2f 0x21540b2881906f6) (w 0x101c1d183af04f2 0x1f7c30b82fd1026 0xd9c3bd866082cb 0x92c06185e10476)) (q (w 0x14d40d2837b0d1e 0x168c3b483130b56 0x9e43d0807308d2 0xa41a18617075e) (w 0x204c20383a302ca 0xa617e87df0c2a 0x185c014837b0cbd 0xd9446e40298fbe))) (q (q (w 0xbd4404843504b6 0x174c1d183af0502 0x12b440984070fbe 0x3ec42a40c38052) (w 0xfc2fb40fb8746 0x112c22b823f04a2 0x57c0be825d1122 0xbd413a8435030e)) (q (w 0x14d4256840701f6 0xfe10c84690b56 0x1b9c17a888b04e9 0x168c3b4877f007e) (w 0xa425680c308d2 0x185417e8813080e 0x1f7c0fe81a50fbe 0xfe1c5884e8053)))))) (q (q (q (q (q (w 0x13a429380a50936 0x1d0c2d187690b56 0x2ca061c4690b42 0x20c34240fb8106) (w 0x16ac27486110fa2 0x5963ef815f88d2 0x1da41128707062d 0x1f4427083630f1e)) (q (w 0x1c5a0d2c2fd013e 0x1bca0fec70b07a6 0xf0415c425b8eea 0xb0c13e845309d6) (w 0x20c3d0831504f2 0x216c23382fd0622 0x168c3b485ab09d2 0x1f7c1c7860708d2))) (q (q (w 0x59446f81651132 0x86401588ea82cb 0x20c32e80b90166 0x168c42d83a705fa) (w 0x1f7c23485ab09d2 0xd6a15cc165080e 0x1a121a1c5d5100a 0xd8e15c87fd0572)) (q (w 0x92c0d5871f0ee5 0x11a42d584d10a6a 0x67420983428893 0xd8c25682b904ea) (w 0x1f7c0b283a7042e 0x14e20b2c42d0052 0x1d7405b8379053e 0xbf403b8081014a)))) (q (q (q (w 0x1d0c2d584e90a4e 0x11ba13ac4690b42 0xbc13a82bd07a6 0x2943ae80b70736) (w 0x1d0c2d584e900ee 0x7c2d4876d0b42 0x168c3b483150626 0xfa15cc2fd08d2)) (q (w 0x16843a185ab0a4e 0xd0e125803f88d2 0x218403e83d30bc5 0xd8e039879700e6) (w 0x1ea441880cd0739 0xbd43d8819f11ce 0x118c088864d0126 0x1b2425682fd037a))) (q (q (w 0x1e8c0b2802903ea 0x5940ec81fd03ea 0x1282066c0290fbe 0x16c41e7831501be) (w 0xa243b4875b01aa 0x11a427585a30b42 0x1f7c36484ad05fa 0x8fc0de809308c6)) (q (w 0x7d408881b70bb2 0x75a0cfc02902ca 0xa2403980d50e46 0x118c04984eb033e) (w 0xa40b281f5037a 0x53a066c7df019a 0x4ba06ac6e70d4e 0x354084819d0f1a))))) (q (q (q (q (w 0x67e256863503ea 0x75e31983d30c6d 0x75c18a8345033d 0x168c274876906c6) (w 0x120c06684690b56 0x5940fa86c905fa 0x1482066c7df0052 0x67421387051176)) (q (w 0x18720cfc3b90292 0xa40cf80d50ea6 0x16843a180cd0732 0x1da418a83450c6a) (w 0x12b40b282fd0b46 0xd8e3ef84690d92 0x8ec22787911011 0xe7625688ad07ea))) (q (q (w 0x1f7c1b683430985 0x36421b85d08687 0x67c06a436d80e6 0xe6417e83430c6a) (w 0x16843a183b9095a 0x334014839d08d2 0x1b241b1836d0fbe 0x2364329419f82ca)) (q (w 0xd0e3ef819f019a 0xa34293875b0971 0xfc1c285ab0b42 0xe3c125846909d6) (w 0xd0c03b808103fa 0x1f7c0cf8653014a 0xfe06686c90732 0x3c009800b04ed)))) (q (q (q (w 0xdac22784fd0852 0x85c206887f06ca 0x1b24256803f01e6 0xfe014842d02ca) (w 0x6c23783dd0c15 0x2cc05c80a30132 0xbf418b83150586 0x1da42d584e906fa)) (q (w 0x178a066c4690b46 0x5960fa87ed07ba 0x20c03e86210bae 0xee4066827500e6) (w 0x1f7c01f80290906 0x67e31d8692819b 0x182c1c683870349 0x10ea0d2c3dd0e32))) (q (q (w 0x694381860306b6 0xc540cf80cd0906 0xfc425831704d2 0xa9a066c7df05fa) (w 0xf2405a818505ba 0x13ac2d5828909d2 0x6f42ec809308d2 0x3342eb81f5036e)) (q (w 0x444425831704f2 0xfc0cf802905fa 0x236431040cd8fbe 0x3363ef803f019a) (w 0x1cc24181d902c9 0x59604185d700fa 0xb5c427824b0bb5 0x1d0c0b286210eba)))))))) (q (q (q (q (q (q (q (w 0x11a42d585a10a4e 0xee401482fd019a 0x3363ef803f033e 0x20cc2d1871f00cd) (w 0x19e17e846906fa 0x5960f981850c91 0x69644a811108c6 0x6940d481c70d09)) (q (w 0x13441bd888f01c2 0x13ac2d582790126 0x1f7c01f84690f42 0x33401486230512) (w 0x126c051882c834b 0x1d0c2d584e90e1a 0xc5416182690b42 0xbf423485a30ed2))) (q (q (w 0x12ac29d41fd8f42 0x7f41eb83790e32 0xe9c01f81a5068e 0xb0c2d584e9019a) (w 0x11a42d18769062a 0x6963ef87a105fa 0x69437a84bb0935 0x3341d387a104d2)) (q (w 0x168c3b485ab09d2 0x1f7c23485a10e86 0xf5c33c41a58eaa 0xf5c37c41fd8cfe) (w 0x1df416942178de6 0x38423485ab09a2 0x1f7c3d08279111e 0x9a60d28841019a)))) (q (q (q (w 0x4d609a821b0f79 0xaa41a3827f1001 0x221c09a827588f2 0x1c7c067853f0a8a) (w 0x21c169837b0356 0x46c17e848300f2 0x81c06683a70052 0x168c3b485ab09a2)) (q (w 0xee43ef81a508d2 0x16b4300426984d2 0x2394134868f0356 0x69423485ab0a4e) (w 0xe7c44342698fbe 0x38415483b308f2 0x11240e1827908de 0x40c31487770626))) (q (q (w 0x4d43b482fd06f2 0x21c26083a70356 0x9d20e1c06700f2 0x70c2a2888706f6) (w 0x21c06781350a7e 0x149c1d3806700f2 0x168c3b485ab09a2 0x16840d585e70e3e)) (q (w 0x1cdc10b82fd08d2 0x694103826903fa 0xa408d87df0906 0x592033c0cd007e) (w 0x223c07081c70352 0x225401f87a104f2 0x13ac049811108c6 0x33401486230512))))) (q (q (q (q (w 0x1f7c23485ab09a2 0xa2427585c50106 0x33401487df0c46 0x13a43e8860a80f3) (w 0xfc3ef84690b56 0x16ac27488e2819f 0x33c3ef83d708d2 0x1e40fe808300f2)) (q (w 0xdba03cc03f0fbe 0xc5434a869f070a 0xbf424187a10e02 0x1da410380670732) (w 0x1e404284690b46 0x20c3ef80cd0746 0x14f4120406791e2 0x88c16180ad04fe))) (q (q (w 0x218c18a88cb0042 0x134429387a10f16 0x1c7c2d187690b56 0x11a42d081ab0bce) (w 0x7f439b808305fa 0x3341d3803f00ce 0x19e3ef8079040e 0x19c3ef83fb0f9d)) (q (w 0x7aa03cc029019a 0x125c06a8109113e 0xedc46280df092a 0x7d40db80f30766) (w 0x1e7a042c7f70472 0xa417e808504f2 0x2163ef8067019a 0x1e404288d90e6d)))) (q (q (q (w 0x153a042c03f0fbe 0x6e40dd8271006a 0x8ec0ea80f5089a 0x1f3c079861d0986) (w 0x1cc44b83a301de 0x92411d85ce815b 0xb5c0d4884f03aa 0x294040875d0152)) (q (w 0x3cc1dc82fd00ee 0x149c2d08743015a 0x19c03984690b56 0x1f7c03c8029019a) (w 0x8ec41281de80f3 0x1f43ae85e9077a 0x3cc17e8711014a 0x16843a185ab0a4e))) (q (q (w 0x1cc44b873708d2 0xa40668067010a 0x2b63ef803f00f2 0x20411d88250151) (w 0xf5c4308077014a 0x16ac29380f3015a 0x1cdc23485a10e86 0x19c0428073112e)) (q (w 0xfc03c8029019a 0xbe405940298fbe 0xcc436c403f84be 0xccc2bd4067866a) (w 0x2160d481f280f3 0x10ac12f86f704c5 0x33609286cc815b 0xfa067c17b029d)))))) (q (q (q (q (q (w 0x10aa01fc1c50352 0x89401f40d58326 0x97c06a8264807f 0x354099877681ab) (w 0x62c13140ad815a 0x3be0d681c481ab 0x11a420d88a10d45 0x534052875b0c3e)) (q (w 0x21a407ac0a50e8a 0xc0c2f384da8267 0x80c08384fb09ee 0x5d400c829f02ae) (w 0x224c0ef863110c6 0x149c27484d10e86 0x1e2c23485ab0b42 0x2940ec82070356))) (q (q (w 0x88c41481c8826b 0x55e19888b8829b 0xa40ab838f0bf9 0x92c099415786f6) (w 0x97c122878882cb 0xcc437f417584ca 0xa436e815702f7 0x55c3fd41a582ae)) (q (w 0x3fc3ee4157834a 0x142c3e540ff84aa 0x70e30d8600834b 0x98a0efc3d30e05) (w 0x1862101c24f0312 0x12c1e14217905e 0xa2418f88348097 0x9561e986028473)))) (q (q (q (w 0x9a62f283d70bd1 0x1f0a01fc07b007d 0x12fa13ac0d901be 0x34427884b50d6a) (w 0x5c40d681af0146 0x714059814d0392 0x89403d863d04be 0x16ac26884e90a6a)) (q (w 0x1c3c05c40d188d2 0x13a4112807b01a2 0x34623485ab09a2 0x1eea07ac24b01e9) (w 0x6b608881f508c6 0xec3a8817d0255 0x6e41388035029e 0x143201ac44d0376))) (q (q (w 0x1cc201dc19b097e 0x86435d417d8d56 0xa3611387f48377 0x154a14fc32f0e39) (w 0xb76007800b0026 0x181a17cc3410cf5 0x16843ad84a704a2 0xc0e1f583ef08d2)) (q (w 0x1c9218fc4250ac5 0x94414643038606 0x1b94181829e851b 0xc0e1fc8340853f) (w 0xd0e37e83310db5 0xf1c1e28041022d 0x11140d786548083 0xd6e0ab862a868f))))) (q (q (q (q (w 0x8f63f780290479 0xd8e05b80170165 0x2cc05c802b0edd 0x6c136436d909a) (w 0x2e418c83150056 0x6342a8426d8166 0x21740b7418b8316 0x1a420b7c57708d2)) (q (w 0xd8c05b81b1005a 0x13a40b781dd03c2 0x11a42d585270366 0x5be3b1822e805b) (w 0xd5c2bd83050029 0x1e9a00ac34506a2 0x4fc0898309030a 0x110c18183b6827f))) (q (q (w 0x89c0e481c501c2 0x36c06f83ca8607 0x18ac2308293060b 0xd8e0ab86728613) (w 0x15921b7c3d50add 0x8541c9439d8592 0xe4e12885fa842b 0xed21e7c1570611)) (q (w 0xed606f80d9080e 0x12da1eac3010629 0xec420b80df01b2 0x37e06f80d90282) (w 0x18da1fac2530f6d 0x2436083d7079e 0x1b021e7c00d0022 0x10b406f440d87ba)))) (q (q (q (w 0x1b041ee8633079e 0xf3e00680110012 0x4b44638055034d 0x24014807880ab) (w 0x1e61e7800d0022 0x36c06c814100a9 0x1e41844055828e 0x36e19983ce80f3)) (q (w 0x36c31387490be1 0x7e40fd858b0b3e 0x34004801100aa 0x37a02ac42d079e) (w 0xf7c31b863300f2 0x4402a856907b2 0x156216800d0012 0x1b0203cc34b0915))) (q (q (w 0xb6a06dc32f08d2 0x17ea06fc3dd0daa 0x98c0c9802d013a 0x92c06d85ab0a6a) (w 0x1b042c082670aa6 0xf5c44240db865e 0x9cc2bb81970ad2 0x1b042c0839300aa)) (q (w 0x36e06d858b065e 0x50603b80810981 0xf2c1e28183061d 0x37e21680de828f) (w 0x1b520c1c3330819 0x10b40c182db02ae 0x36c3f7827104ee 0x15415782b3056e))))))) (q (q (q (q (q (q (w 0x9dc06f86c08307 0xadc06d823d04e2 0x64e02a82b3055e 0x64c19a88170fad) (w 0x60c11e857f0af6 0xacc15782b701b6 0x150c405418380aa 0x434418807300fa)) (q (w 0x116c2c583cb014a 0x15bc1e88595110a 0xbf42bf86d506a2 0xcd42bd823d0fae) (w 0x9dc21681fb0666 0x36c3f7827304e2 0x15415782b3056e 0x37a086c1830b3e))) (q (q (w 0x9dc08686c102ae 0xadc06d87ef04e2 0x37e02a82af0566 0x169c2ca845b028d) (w 0x37c2b483e307b2 0x9cc15b8277085a 0x37e02a82af0566 0x1cca086c4410641)) (q (w 0xa5c18f418386a2 0x69e19386dc8327 0x56e0ad81550c79 0x66a0fcc3a30b5d) (w 0x130428780a3008a 0x97c0b8875909b6 0xb54177404584ca 0xdf40bd42738736)))) (q (q (q (w 0x69c37786dd0c22 0xc0c1d6870a82f7 0x9e4268874b0392 0x11a43d085ab0b46) (w 0xa5e11380830e62 0x168c268874b0605 0x5440e442db8b56 0x19f413142ef82a6)) (q (w 0xcbc1be86728607 0xe6418883370bea 0xd441e68578863f 0x64e23081928643) (w 0x2da19bc40910ad 0x11c427243938f8a 0xf4620c8684879f 0xf7e24f84330939))) (q (q (w 0x10361e8832b0ce9 0xf4433a441386c6 0x7e00f853a87a3 0xb220cc1870a31) (w 0x9340d1442982a6 0x68e3da826304ca 0x15ea187c185061d 0x10de0348023006e)) (q (w 0x33e1068161019d 0x643c5443b824e 0x21da1e1c3c300fe 0x1d02224c0950136) (w 0x12fa04ac0950136 0x1b0a226c24d0486 0xa5408a445382ae 0xc3c1e3429588c6))))) (q (q (q (q (w 0x118c03781d103c6 0x794038445b836e 0x7ca038c1b703a2 0x118c08984df030a) (w 0x4c25e845a830b 0x16bc0f982df041a 0x11440db83a308c6 0x1b4035830b060e)) (q (w 0x78c0e841e5861a 0x4a0e8c1b7041a 0xec4167841710e2 0x8cc0e581e38766) (w 0xe8c231806f0a92 0xc2c18384510286 0xf1a037c30d00da 0x1ac03781d103ca))) (q (q (w 0x4a037c3a308c6 0xf1c16f84d3097a 0x1bc22c847f0b5e 0x52423183a3036e) (w 0x15240e681e28293 0x8440a4807100d2 0x84c23e820f08fe 0x118c0a1806f08b2)) (q (w 0x1202037c1b70746 0xa740a34071856a 0x754035845900e2 0xecc1d8816b0816) (w 0x44c0a780f701ae 0x440db83a308c6 0x102c187406b80de 0x7bc0a781cd0762)))) (q (q (q (w 0x6dc034818503e6 0x16bc16f806f0022 0x118c1d1806b078e 0xec40b581d480d3) (w 0x11ec009407181ee 0xa7436a40d78822 0x116406b84810562 0x53c415818500da)) (q (w 0xf1c16f806900e2 0x44037806b0b5e 0x1a60db83a308c6 0x1cca035c3a30529) (w 0xa54138406d917a 0x3dc03883b3004e 0x1be03481b70746 0x16142c0838f0bf5))) (q (q (w 0xe8c468806900d6 0x35e06f858280d7 0x37e23182990229 0x2c1198425082d) (w 0xc6c14381d50762 0x9e1d18271004e 0x45623484e30fcd 0x1b04195859d002a)) (q (w 0x101c219857f0926 0x36c157858311ba 0xecc1d780f907f2 0x1bc0a78123004e) (w 0xf2c1e283050226 0x37c03481b708c6 0x1ac14983a300d6 0x15602a8640804f)))))) (q (q (q (q (w 0x1a6044808d01ad 0x1ae36c80290dd5 0x10bc16c833b0f8d 0x14d412e84a702e6) (w 0x1aec2d0875b0b56 0x11c41a082c90906 0x168c3a582270aae 0x5c415f878080df)) (q (w 0x1cec132825f091a 0xef40f040db8a5a 0x16ac29380a50d46 0x108c0b784f281bf) (w 0x9740aa848881f3 0x60408b41138452 0xf241708463007a 0xed402a403d878a))) (q (q (w 0x50e33188d6822f 0x62a0a3c3eb0349 0x37401a41398272 0x4e609c8190806b) (w 0x181206dc6c501b5 0xf4c384414984aa 0xf8c395416b8e2a 0xf5c38a41738cce)) (q (w 0x2d424c84ea8303 0xc5416185ab09d2 0xbf423485a30ed2 0x1d4c34e41858f42) (w 0xb5c29d418b8052 0x61627581850006 0xb6a0c8c0830d05 0x11a404181a587f6)))) (q (q (q (w 0x194407a88d28397 0x16840e588d5004e 0x50c014817308d2 0x69423441438a4a) (w 0x6060c0872a82e7 0x1dc03881a90151 0x105c05280730102 0xec4140869d0316)) (q (w 0x149c07987cf004e 0xf5c2d087430b56 0x18bc0c083a30e56 0x64441e40718052) (w 0x11a42d584e900e2 0x28c0c240718052 0x1e8416183ad068e 0x117435d81c9038a))) (q (q (w 0x216c11380830596 0x168c3a585ab09a2 0x50c038802908d2 0x2940de86208153) (w 0x22340c0c19f0126 0x62e0a180a90bae 0x20403b85670a71 0x13ac16b818b034b)) (w 0x67c2eb83b90302 0x50c23485ab09d2 0x1818152 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,212945636025492529259076435972),(5,119860593524869),(7,119860593524871),(9,119860593524883),(10,4361203391989789400602839052197981),(15,32040223973969267557703701),(18,846777897163571333),(19,127008962437301),(20,16979255381),(22,36573917050357822918066198),(26,4685796226887568003430141805232260),(29,277330607474187983474303238160),(30,71939609680760368596041896),(31,792374722762038369784028373021),(32,74357719596934550942761128),(34,3568500366627193245553119526452629703219101700),(35,153935319212039),(37,153935184994309),(38,153934379532305),(42,1966243),(46,12214525975),(47,153935319040019),(51,15100477524),(52,1080963426908545158),(53,1139547059529613432),(54,16912449623),(55,113945944534679554886189109),(56,8855198331895452196949),(60,14020088513048997437500),(66,9076653868810755031091),(69,959366236432547868),(71,74357461319993473558184070),(72,68727060791341),(74,1787965338030366724),(83,262473513614020486333089488900),(84,1080930436861567029),(85,13909236889828251287559),(86,14906410433264648798261),(95,462804624196584106184806590227570263031828),(96,991299),(97,21103948867121700961110700665090850871),(102,123159530102868),(103,105016045478050),(104,4464562473632761446429),(105,12544348973408069525524),(106,175926021578769),(107,131951194325124),(109,7708107968795103873711117114556476),(111,1697913690206486583),(113,1387137825308483604),(116,11363649242107861958661),(117,1396163716931960863),(119,1387141674538803220),(122,15238051006225121468471),(124,3456788389321487764654666310379947648509943852),(125,153937332576278),(127,11437553313092724973609),(129,1396172513025081391),(130,1396149973305188390),(131,10847144907794660253702),(133,828758550046343303),(134,1540298698364862486),(137,14020966716627682312237),(138,572025880273846364),(139,139103590449315),(140,8449437547608159789189),(142,792375319181330021054232731685),(145,9076816018191838306482),(146,116554742816852),(153,8522967785732781359159),(154,36573769570976976991485972),(156,2271892346101135253292024943034417),(158,307041168527758110209454997532),(159,1040432681274695830),(160,1824004582758588422),(161,1080956277666537557),(162,15385147574503235821645),(163,33854018585804027250196524),(164,126459139006494),(165,277331515939669825596911108140),(166,1441321209106374676),(167,102266259734690),(171,2072663),(173,8121065517),(175,810717210280124501),(178,1040401341031833655),(179,1396146124611698710),(181,1135033565236396153),(183,11437553349376742924335),(185,69215615403939337012158484),(186,14906410433264178659369),(189,1032276),(190,16643981375),(191,9076626847213997645974),(192,1080989263015370837),(193,1134976381840236629),(194,20106723619280051552868720911493283860),(200,1135006070466060309),(201,1085494519158989007),(209,6490680590218210865775342847918111),(210,84628570891663933022846997),(211,14429438036),(214,1040435979809628329),(217,170428463505427),(218,14905230450026009223186),(221,208924122259563),(222,1040432131384615062),(223,9335160511064274591891),(225,1441275034584481852),(229,8449171802238688600117),(235,126459139350649),(237,210015244632123),(239,125352446615655),(244,855785096552431766),(248,2892057),(252,1040457421293019302),(254,1080990366486700084),(257,175930383654953),(259,1491011),(260,14905252968024146075666),(261,130870721258093759498174490),(266,262472305868972655100534734878),(267,103366442377268),(279,14094708658021262041135),(282,1139514621251829917),(283,851279847053607069),(284,1261122258027077703),(286,9335034403677772824780),(288,1819512527802261548),(299,1396185707164516383),(300,1564854),(301,1035953273654157408),(307,80273342496835),(308,1080990364876087324),(310,841883855432555732500256227348),(312,887298196832829572),(313,106397868842561390946910224),(314,15369674915),(315,124804368744580),(317,1878069770868924493),(319,1459221259950268420),(321,136351858475049),(322,1531332185201221714),(326,4686036011753104908319),(327,32040297760945562395926534),(331,9150152582838302187573),(335,876630),(336,117656267792470),(337,1387155418501259300),(339,114362498449417),(342,15053020595190753755202),(343,923326993851793540),(345,932334193106534532),(347,986377388634980484),(348,4464548965584940474423),(354,15385147574503101579341),(355,85837127740363342447091732),(360,6715317457704702353462),(361,100062068400182),(366,119860593524843),(370,123314603042287727034376258),(372,1585329197751697485),(374,1585329197751697425),(375,1387137825576951828),(379,68727597301805),(380,14020336212679850819691),(381,1878069772278399068),(385,14611262516536061296671),(388,15503482966),(397,108312969494662),(399,963869282814042164),(400,114860497212376374477234253),(411,1085494519158907076),(414,186923084324884),(416,1711436586065690677),(417,138546787385428),(429,16980295843),(433,139102583685172),(435,1139540462795194525),(436,1711437685778645052),(438,841883855432596268745663037460),(439,8412372896833289904169),(440,1842018981268070406),(457,8120352776),(459,311992929754936902669436469278),(462,2211045119104011747347490360803356),(464,262474119626695511910847709250),(466,15436906723),(480,1842020080779714564),(481,1261074419808641029),(484,130857387475110),(486,14021056788617746849869),(487,572025880273715260),(488,15033860148),(490,1531274456545263635),(495,9335178533711067709628),(499,1585335794821341201),(504,435579043897361968613270922093486078681105),(505,122113313940507691361632274),(506,1720444884026351671),(507,1441220607819104301),(511,309519165997544756919495245870),(512,193520556802127),(514,13429734148748914294828),(518,14429880372),(519,126452293902377),(521,16980017204),(522,262474118076930293647676858374),(524,1441250848684367924),(529,13503521126143398363185),(532,299613528476531288644071596054),(533,1819524075560099884),(536,123156577312808),(539,954846144130785364),(541,472950223541155074972583215240),(547,1878068121400131634),(548,32038969473756370651242500),(550,1751958533391613983),(553,8322211907),(558,563016479982395452),(565,1711436586065633325),(570,208915598770235),(579,1711436585126027349),(583,117659019255848),(584,14020088513050473963612),(585,140754199961781),(594,11437553343879184695318),(596,1139547611433148600),(602,1751936540138848260),(607,1751958533056086060),(608,1823994134176776196),(609,819740899793092629),(610,1531292598621872157),(611,1040449724711485590),(612,1121531563320549560),(613,9150553435095270719608),(614,4686035991410394767380),(615,4686035992510107975709),(616,3547445),(618,63473212966837898922990863073946206239),(620,3318025),(622,1531277205727518788),(625,3121529),(627,3514649),(628,3547417),(629,544983389372465174),(631,3547421),(636,3252519),(639,3547433),(640,14757656497436332810258),(641,14352044320389790793794),(642,1022420481855627428),(643,14499618272979467206722),(644,3449113),(645,1842030525603495980),(649,14794766178158820032578),(650,14942340130748496445506),(651,1022418282630906004),(653,4612100396326377136148),(655,51177427936563469212387987540404125700),(657,117659824562228),(659,3547447),(660,218259904036963),(661,119860593524862),(662,1711543788650594349),(666,3547457),(667,216060880781411),(668,3763487110841554223108),(669,32040223973969267557703684),(670,3318085),(672,93695846661227923003334678),(674,224307217989731),(675,3252585),(677,3318097),(678,3318109),(680,277330608654923736974124138512),(681,80273342496875),(683,1711437685778513980),(684,572025880273862718),(685,1787965339640979460),(686,1753185),(688,1117019159479066665),(693,208915598762037),(695,1026900988382969956),(697,98961750999061),(699,8120680496),(701,954843394345042004),(703,1134987379439861884),(704,80273342496894),(706,963850593599782998),(709,819735405523927094),(712,33853944789819434383802372),(714,1035908187637710950),(716,68727597342768),(717,1860053722890649650),(718,1008886589873487968),(722,69827108929567),(728,1040455772025577641),(729,69827109027895),(730,69827109027871),(731,12214329375),(735,824258248953725061),(736,3137857),(740,163425616602537183589726994436),(742,1531305793096949828),(749,131956697186425),(755,227056332455986),(759,7932928714643804070023),(765,80273342496798),(772,119688268305299409180672066),(777,1585329197751640141),(781,175930383761439),(785,1040457421293019305),(786,1116968032187777040),(788,123314344747336099095494722),(790,1396149423549374502),(796,125355600887929),(798,8120664112),(799,311992929976315844852613398558),(801,4649011901622292938782),(803,462804790350093481308189430282135533568004),(805,1387155418501308469),(823,64079746868077093224218708),(830,1783483730783207455),(835,96723142196017547772608572),(836,153937332396051),(840,262463237744553761983627837444),(843,6896266878942124191754822730432516),(844,1026913082541023319),(849,1697904892972613687),(855,136347965653089),(857,14647975849154721423391),(859,1319609671501783044),(860,1585335794821406800),(861,208924121587772),(862,14020097521898996146236),(864,1116972980930379896),(866,208915598762076),(883,1139514621721690274),(909,981897982156128310),(915,63145226386079993468115362949943173202),(922,175925887426591),(923,1080990366620917814),(924,1085498367919530160),(925,208915598639163),(926,421967749342159459622661963987299036446724),(927,153937466613768),(928,1787965337157812228),(929,3383639),(931,1720444884831576111),(933,3416445),(934,4612235510914415722556),(935,563016480385048643),(937,207263780757524),(939,1396149973036736534),(941,3383679),(942,1540278906820018231),(943,8744711522236567945300),(944,98964100251700),(946,1387176309222187044),(947,153937332477957),(948,3416405),(949,1139543212245663940),(950,3514721),(952,3449173),(955,1819512527668027438),(956,8120336392),(960,262470492037476332793191841836),(961,1783483730447679532),(962,1139511872942481555),(963,9076626847213796114495),(964,1819512527466668073),(965,544965795038658580),(967,3416373),(969,15033426007),(970,1071983718196240553),(972,3514709),(973,846777897297813668),(974,130857387729111),(976,544983389372448788),(978,1531270607113969684),(981,7932928714643804045462),(982,21476384830),(983,175930384293947),(985,175925014814737),(986,175930249535519),(988,19948751844240868136501252),(991,2271899778577775274351287710793772),(992,175929444237329),(994,2302073),(995,2271904730338006202848682145497134),(996,175930383663135),(998,1711498158918287452),(999,1040457421158785193),(1000,153937466613780),(1001,125350835830825),(1002,1387141674270367780),(1003,1008926177124515936),(1004,828762948898160788),(1005,175930383720496),(1006,1396149973036736550),(1008,175930383663151),(1009,123153825849374),(1010,9334881264245931221125),(1011,1711437685778645084),(1012,1396185707164639270),(1013,2535563671855448907461402672087084),(1015,981902380337037398),(1016,68725651234847),(1017,1711471770773463132),(1019,1031427681043259561),(1020,14020088513050473570349),(1021,8456511575),(1023,16643981409),(1024,1531274456948449348),(1025,567044848352607465658708041748),(1027,114860497212360430753120276),(1030,16912449633),(1031,262470492148156797232764469252),(1032,14942434715138039316546),(1034,14610393321811267387458),(1035,68725986992181),(1038,14610298737421724516418),(1039,10939539543),(1040,1711436584052219964),(1041,1387155418031472676),(1043,138552827412577),(1051,9297978721614351212598),(1052,12544222866021097381908),(1053,138546787311639),(1055,12544276918013390397522),(1057,56494461720635688689786308427396980797),(1058,11363649242107862130708),(1059,175930249420817),(1060,3407993),(1061,2793593),(1064,131949852041257),(1065,1085493419445756077),(1066,129757876101284),(1067,129757876101316),(1068,12544488600941986766933),(1071,702630817612669013),(1073,1387141674270367764),(1074,544986138151632964),(1075,1531277205324726301),(1077,9335137994716412084412),(1079,15100198979),(1081,8449437547608025669798),(1082,188022327369750),(1084,1139548160517439581),(1085,175926021529617),(1086,1720444884832075831),(1087,1139543212245663908),(1088,1396185707164639254),(1089,186922681524277),(1092,671102870770851908),(1094,8120352788),(1095,127008962543780),(1096,1441221703773904944),(1098,1071983720276615337),(1099,1031424932129874068),(1101,8195039380925048233427537897537589),(1102,14093884498193834369086),(1105,63478060952964682481458105457817665596),(1106,14094753694022032130095),(1107,6247705145132758223095811149037572),(1108,762659319474213650280250245124),(1109,136354475212887),(1111,1008892084881104917),(1112,136347965653079),(1113,1842030525804879918),(1114,130881457555906122228359190),(1115,125355600846878),(1116,123153825923159),(1118,138546988941399),(1119,16643981399),(1120,126033652911562739270451205),(1121,100064081666102),(1124,136901412257846),(1126,1950091627557322772),(1127,12544240880419606929428),(1128,125909249466501),(1134,8892407130847169839230),(1135,125352849211479),(1136,136904633532512),(1140,1261131047409213460),(1142,136900472733736),(1143,262463237855265752722788368388),(1144,12080308276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752195,get4 s2752195 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752195 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cfc1ca80f50bed 0x191c289802f0ada 0x20403b83590696 0xbf41cc87a10626) (w 0x168c3b485ab09d2 0x11a42d082d704d6 0x6943a9418b89d6 0x62c13c87cf0cd6)) (q (w 0xb5c1d385ab09d2 0xa2431183b908d2 0x2a40a1807109d6 0x92c1ca418b8302) (w 0xcc2b680eb03c2 0xd641a586470a26 0x1cdc39382d704d6 0x1cc0408077112e))) (q (q (w 0x1da42d5852705fa 0x13ac1d385a30e96 0x612019c0f308d2 0x1e8418a833d0586) (w 0xe640c581fd0066 0x11a42d1876905fa 0xe9c054814300e2 0x42c03440338302)) (q (w 0x1fdc0fa8897046e 0x9a40fe873701e6 0x9c02e405580aa 0x1c426280a500aa) (w 0x2a423485a30ed2 0x27c2fa81810286 0x2222019c0a90066 0x1c3444781d504f2)))) (q (q (q (w 0xf5c07982190352 0x1c6433d86bb0bce 0x50c05481810066 0x11a42d185a10e96) (w 0x752019c2fd0052 0x168c039874b0376 0x15601484690f42 0x182434e80f50e65)) (q (w 0x168414587690626 0xa423484eb0b46 0xdc41e0820705fa 0xf942a3858d0102) (w 0xee41d3842d0236 0xd402a8027040e 0xe8c468803310a6 0x1e8407987cf04f2))) (q (q (w 0x141a01ac7cf04f2 0x168c0a283850716 0x1a0c33d846908e2 0x57a02ac2070052) (w 0x72c34e4071806a 0x1c401a80550052 0x10b408d83e50b12 0x4d41dc83a70066)) (q (w 0xd403880550106 0x10b408d83e50b12 0xd61dc83a70066 0x8fc0498085088d) (w 0x11c42ac84eb0b46 0x13aa02ac2fd08d2 0xa431182891076 0x2254144841b00aa))))) (q (q (q (q (w 0xd4311811108c6 0xf942c4853700e2 0xe9c019842d0236 0xfc05f40358772) (w 0x1c8436186830322 0x9bc1d0403f8732 0x11c402a814507da 0x11a41c583850b46)) (q (w 0x1da41c2838b007e 0x168c29a84e909a2 0xbf401484690b56 0xa2401383b9074e) (w 0xe8c1e3841b03f2 0xa445e403f88c6 0xc54362801e80ab 0x1d9c29d401f8626))) (q (q (w 0x1e840b9864f0cf6 0x1562038c3a70ae6 0x13ac21180930f0e 0x111c14781210352) (w 0x4010801b07ca 0x14ec2c385290b26 0xbf4281881d0a0e 0x13fc2d18471028a)) (q (w 0xbe2000c4690b56 0x108c0ed408587d2 0x184041850107e6 0x14a42c987a1088e) (w 0x207428385150002 0x3040ff80850a26 0x1d2c3ad83850716 0x168c2d081450a6a)))) (q (q (q (w 0x15423484710b56 0x9c231803f01fa 0x10b417e846703b2 0xd41dc83a70066) (w 0xe141c780708003 0x13a42388145006a 0x11a41c585a30b56 0xf201fc029117a)) (q (w 0xa0419b403d8522 0x18429d87a080e3 0x81445140038006 0x111c00185010412) (w 0x141c28a85290b26 0x1a54054c81d0a26 0xee4019842d02ca 0xce42d58535040e))) (q (q (w 0x5142d0875b0716 0xbf423485a308e2 0x3ae212803c817f 0x1c6c12582dd0185) (w 0xee401982f501d6 0x1c402a80bf040e 0xcc000803f0382 0x601a83a3074e)) (q (w 0x117424388431001 0x1da417e82a90696 0xfe23485a30e96 0xbd446e803d0a55) (w 0x401a83a30066 0xf1c0bc8040806b 0x1c401a403d8872 0x40af40358066)))))) (q (q (q (q (q (w 0x8a40164041804e 0x3ae39a85b7017f 0xc5422180ab06e1 0xe541ac82c50ae2) (w 0x14d43b480eb0c86 0x13ac2d585a305ae 0x1b1c17e839908d2 0x29401487330e4a)) (q (w 0xce402080ab8d3e 0x30a000c001006a 0x92c43e80df07d6 0xeda01ac5a10eb6) (w 0x1060798897050a 0x10410c83f906d1 0x15439940418fee 0x13aa061c02900ab))) (q (q (w 0xfc05540df814a 0x30c1d38033085a 0x81c01a88c28157 0x30c2348471074e) (w 0x438b40ab8156 0x1da411b88588217 0x11a434285a30fee 0x4863268467052e)) (q (w 0x67408481f510e5 0x19a414b81210d0a 0xcc233810b07b6 0x17d2085c0ab0186) (w 0x1d2c020838f0396 0x11a405585a30ed2 0x10617e80c30216 0x1c3435881cb0151)))) (q (q (q (w 0x11c40a283a7007e 0xe2c2d585350b46 0xbf423485a10eb6 0x2a41ed85f28153) (w 0x7640008041071e 0xcc216810b0156 0x9e415340018186 0x16ac27487a1016a)) (q (w 0x106275828908d2 0xdc429c81df0559 0xd2c1ac8393005e 0x1dc11c82790626) (w 0x9ac16b80410102 0xcc17a82fd09d6 0x168c3b485ab09d2 0xa4000816b08d2))) (q (q (w 0x17242f382ac80ef 0x28c04c80a50782 0xfa41f7813b0682 0x200204cc3c1055a) (w 0xd2c243803f0756 0x11a42d1874b0ed2 0x1dc04f8148807f 0x100c21540778002)) (q (w 0x168c3a5806f0682 0x20fc3f3406f88e2 0x1da400f874b0ed2 0x87c0da401f8e96) (w 0x28e23883690682 0x5540ac82a307e5 0xc0518485080a 0x1454294858f088e))))) (q (q (q (q (w 0x1c0c01a86090a06 0x1d2c2d584d10a6a 0xe2c2388145003e 0xbf423485a3007e) (w 0x18403180408007 0x11a42d5853507e6 0xd60008698803f 0x13ac14485b10bed)) (q (w 0xea43d080810132 0x9ec1c58447073e 0x168407a838f05fa 0x11a42d1874b08e2) (w 0x7c21185588083 0x14542c9806f0856 0x9ec1c5803f0a0e 0x168c3a5847108d6))) (q (q (w 0x8fc0d6401f88d2 0xfac34a80850ab2 0x1d2c07a8041003e 0x16842d183b908e2) (w 0xe3c2fc803f08d2 0x1dc01982f5085a 0x7e01488bd006a 0x7c38486ad0005)) (q (w 0x4019842d0052 0x1c2a001c0770772 0xa3a00fc0030002 0x1cfc275802f071a) (w 0xee40de86110126 0x1c9423485ab09d2 0x1ccc23382970d0a 0x18e403b82590052)))) (q (q (q (w 0xcc216803f0002 0xa4001873304f6 0xd623485a3003e 0x2943ae80eb0c7d) (w 0x14d417e83990d3e 0x1c942d087430b56 0xcc216803f0d8e 0xa4001873304f6)) (q (w 0x7e23485a3003e 0x7c0d682970d09 0x119c31c8733006a 0xc03b80010052) (w 0x11cc19d848a8003 0x2dc05083708007 0x11c4248401f8172 0x3cc14d803c8067))) (q (q (w 0x21541d18461078a 0x1acc40e403590ae 0xfe0ab86e2807b 0x14d408e40418656) (w 0xe0c30740618a4e 0x1be09c826080c7 0xc441a18327104d 0x21640686fc80ef)) (q (w 0x1eaa04cc3310df9 0xc9c33840a3836e 0x1acc18140a98a46 0x2d6359867c8157) (w 0xcd43b0831f0ce9 0x1e0205bc467065e 0x56c1b440eb8702 0x47614987948217))))))) (q (q (q (q (q (q (w 0x4862ac84130d05 0x17d405b868104a2 0x19cc08e81358836 0x1a1208ec68511e2) (w 0x19cc33b879d026a 0x47432783e111e2 0x12fa08ec0b70d02 0xd5c1cd4135849e)) (q (w 0x1ed419080ea8273 0x6243c140eb86ee 0x1f9c1fc87388277 0x1d1c20d841f0fd6) (w 0x1a0c23885590f6a 0x1d6c30d81530826 0x168c2d085350e96 0x169423481870b56))) (q (q (w 0x19b433d868504a2 0x2dc340811d0cf2 0xe043d985508287 0xc841bb80eb0d72) (w 0x1da43a5876d0a5a 0x16ac2d185a90a6a 0x104c341835108d2 0x1a04216866d0cf6)) (q (w 0x7f40a18675016e 0x17d405b8681023a 0x36e06d839a81d7 0xcc433a80eb0151) (w 0x1542054c0eb0ce2 0x27405f40eb879a 0x11d43f540bf8e6a 0x44c210841f0fce)))) (q (q (q (w 0x10e4238855907f2 0x106420982f50d06 0x16ac2d185350e96 0x19ec193867108d2) (w 0x92c33c83d10cda 0x1a0434280a90cd6 0x149c2a0411d816e 0x11a42ac85ab0d46)) (q (w 0x19cc1b180a50d06 0x2a433580b70d02 0x47420d81208287 0x19e4342824b0286) (w 0x2dc34080a90cd6 0xb6407c87da823b 0xd641a587c681f3 0xb6407c81370e76))) (q (q (w 0x14d4293874b0226 0x11a42ac85ab0b46 0x4cc33983270ce2 0x92c209868308e2) (w 0x10b4335866d0cf6 0xee405b86810152 0xb207cc685023a 0x16ac29a824907ee)) (q (w 0x1a0c05285f508d2 0x3e433f867306c6 0x2dc34080a90cd6 0xb6206867b0cda) (w 0x2942d585270949 0xd941b587ee8153 0x16ac29a80be816f 0x25c39e40bf88d2))))) (q (q (q (q (w 0x4761d1885281f3 0x4863c0818d0f7d 0x18626880610fa9 0x4ce37680550db5) (w 0x1e0209bc3510629 0x284407414386fe 0xc0417f801b057a 0x219c059839b0172)) (q (w 0x13a41a9807d1072 0x1db42d187690b56 0xdb203ec4690b52 0x436e41458802) (w 0x42ee41498dde 0xdc0f4415f8bbe 0x436840378072 0x5640e440398dc6))) (q (q (w 0x5ae0ab86de82b3 0x192a0b9c1570dc1 0x1ddc0ba41818436 0xcbc2ae41758406) (w 0x62e04180d2830b 0x1b7a0c8c4430681 0x11c4146419d8052 0x69645c86de833f)) (q (w 0x7120d4c2290a15 0xcbc0d241918322 0x19ba0d6c3350dfe 0x6b2046c5dd011a) (w 0x34c02a4185830a 0x55c30740558052 0x6b601485fe81a7 0x1fa404980fd098d)))) (q (q (q (w 0x67436641b59102 0x6ee11584ce833b 0x6cc02387670d21 0x149c27487af0406) (w 0x92c0ec82070a6a 0x33619a80cc8397 0x22720e6c1fb0059 0x746128861b0b82)) (q (w 0x10aa012c0250059 0x22d42d0410b8216 0x2fa0efc24b0b56 0x89c28d41e38492) (w 0x7a6197848e83cb 0x11a20fdc1570e41 0xbd421a841b03be 0xc741bd816b095a))) (q (q (w 0xf4c36b875f014a 0xa424186d107ae 0x1ec0a640a582ca 0xd040a8876483fb) (w 0x56e111815b04ca 0x8162af85bd100d 0xd7410284ef018d 0x3b6076802c818f)) (q (w 0xb20e7c1cf0059 0x7dc01641d383a6 0x7560ea802c83ef 0xb2044c0890059) (w 0x7d401640f181e2 0x6de0db802c83eb 0xb20dcc1b90059 0x8cc01642098462)))))) (q (q (q (q (q (w 0x3ce079802c841f 0x7fa07bc0f70059 0x8ec01641c18382 0x8463cd802c83ff) (w 0xb2109c7e50059 0x124c016422b846e 0x8ce373802c8463 0xb20bfc17f0059)) (q (w 0x145c01642378a0a 0x8ee2df802c8473 0xb2045c08b0059 0x1f6401641198232) (w 0x6f60de802c849f 0xb212ac7f70059 0x5401642598f0a 0x1a6034802c802b))) (q (q (w 0xb2013c0270059 0x28c0164035806a 0x236046802c8147 0x3a2016c11d0059) (w 0x208a074c27d0f4a 0x6408ec317088a 0xb6410a401b8036 0x72212ec471094e)) (q (w 0x13442d180871182 0x6b42fe42698b56 0x8e611c83b2835b 0x6420d4c21f0351) (w 0x1352135c78f0e96 0x2fc2fe426f88e2 0x1b6c12586a10da6 0x17f205fc6cb014a)))) (q (q (q (w 0x9f635086d303c6 0x17aa140c0270fa5 0x1644243415f82be 0xa8436f42858552) (w 0x102c07b83b6850f 0x1bfc19381a481ef 0xc9c2ae41a58662 0x1b437641a5834a)) (q (w 0x168c3a5810a80db 0x11a42d5853504be 0xa2619884308217 0xd240aa87af0285) (w 0xd04452863d06aa 0x14d423882270aae 0x11a42d0875b0b56 0xa2419386588287))) (q (q (w 0x19940f488ec8513 0xa2e10d80ee83d3 0x19a20a8c1510fa9 0xcac32d85f30706) (w 0x9e4070811c851b 0x38604183af0762 0x10c208ec31b0761 0x195c14686590002)) (q (w 0x1d5a0f4c1e90512 0x9b2018c7dd0062 0x752144c319057a 0x21c074428d8b9a) (w 0x3a60188414810f 0x12e02584c102e9 0x7a20bac43b03d5 0x11cc03c428f84aa))))) (q (q (q (q (w 0xa4641b868a80f3 0x168a14ac2d10d15 0x2194234844105f6 0x1a2c000868c852f) (w 0xcd414342998d1e 0x8642da429b8dde 0x17fc14d86eb0dde 0x10fc0c385a48547)) (q (w 0x21ac05b82f10bfe 0x12b420386ef0546 0x17fa05bc29b0dd6 0xa8e2d585350c36) (w 0x1d2c2d5853501b5 0x36e2d4876d0b46 0x42c0d487470fc1 0xf9c1ba8515055a))) (q (q (w 0x1d6c2d5853508e2 0x11a42d4876d0b42 0x4c609881e88217 0x15ba079c0f303d1) (w 0x4b40f442a787c2 0x9140c7850a825b 0x80c459825f04ca 0x21f416c8146848b)) (q (w 0x5c428f42a98886 0x14d4268825f03fa 0x223431e85ab0056 0x1ec11284690ef2) (w 0x8cc084817482e3 0x6dc11d80250046 0x1832012c0f103ea 0xbf426640f18002)))) (q (q (q (w 0x22dc013860482eb 0x7f630681e907b6 0xf7430280270c05 0xf64302423b87ae) (w 0x8ec197860c8563 0x8ec0ab85fe8477 0x7dc254423b8c1e 0x8ec30581fd08be)) (q (w 0x6fc0a741fd8c1e 0x84412a80ed074a 0xc2c0bf81bd0466 0x17bc01285fb015e) (w 0x17fc23281fd03ea 0x6dc30785f102ae 0x2be3598782804b 0x23a076c3830bf5))) (q (q (w 0xa9c0f4408f88c2 0x1daa0dec32f0d82 0x35c0de8407023a 0xd4414b411d84ee) (w 0x6f41978644837b 0x15fc1fc81a50af6 0x4761388279023a 0x7a408e83b106dd)) (q (w 0x9dc0ec808f0b2a 0xcd4322408f8636 0x6f618481d6823b 0x6fe08a83f90761) (w 0xcc42bd80010239 0x476138832b0b0a 0x61436081bd04e1 0x4742ce8271103e)))))))) (q (q (q (q (q (q (q (w 0x75c13a827083af 0x162c047858483fb 0x74c0fb837b039a 0x37440180730106) (w 0x15ec1a8847104e2 0x21fc2bf811d0b3a 0x35c13b831b03ae 0x23c0df86c0811f)) (q (w 0x16740fe857b06a2 0x75c43f857f023a 0x193406b82770636 0x6f4360408f84e2) (w 0x45c1ad831d030a 0x15fa06bc57f011e 0xc9c2c240dd82ae 0xcac2ce40dd81ba))) (q (q (w 0x37411e80ed022f 0xabc15985810afe 0x23206bc0d7056e 0x62c061408b8116) (w 0x3760dd80c2811b 0x52076c3e90295 0xfac3e34015811e 0x52e1f487be823b)) (q (w 0x22920c5c22704d5 0x55409041bb88e2 0x6e040801a8243 0x7a20aac1a103d1) (w 0x1440f4405380a6 0x6860fa81e880a3 0x7a2084c10903d1 0x43c0f441118222)))) (q (q (q (w 0x6fe0e681e8821f 0x7a2094c12903d1 0x4bc0f44127824e 0x4ae09581e8825f) (w 0x186a08dc11b0381 0x92c04e87c90852 0x15dc214825e8383 0x74e07983b2839b)) (q (w 0xcac3eb83830b01 0xacc15b82af0bf6 0x118c08883ca83af 0x75c06c83b283d3) (w 0x75a06cc277011e 0x3640dec31d037a 0x7d640b80d681b3 0x1b040fa832d0b39))) (q (q (w 0xca42bd40d981b2 0x6942bd40d981b2 0x11a4271814283eb 0x99c0fec5810287) (w 0x36436080d70aa6 0x7f436040d9822e 0x35c2a982670666 0x23208bc3310b3a)) (q (w 0x1614000859d1096 0x23608b857b01b2 0x23406cc1850d81 0x16741bd8580811b) (w 0x6f60e981bc822f 0x6f201dc7470075 0x3640478277011a 0x6c40bb82a883a7))))) (q (q (q (q (w 0x36a0d8c1dd03c2 0xb542d1874b0006 0xe2d4876d0736 0x74c14083db0b29) (w 0xcac2ce808d063a 0x119c14140db81b2 0x23c0de80d901b6 0x23e06c808d04ee)) (q (w 0x75c10b82190005 0x167400a8469011e 0x36404682670656 0x408b400381ae) (w 0x7d4001858501b2 0x21f423581b08007 0x1bf200ac4710496 0x236099832b00c6))) (q (q (w 0x232047c8bd0dd9 0x1a5a03bc73300ee 0xb0c13f408d888a 0xdec04c40d7862e) (w 0x6446640998e66 0x11a40b887790b56 0x130200cc07b044a 0xc8a06cc14107aa)) (q (w 0x44409740db853a 0x4be45f86ea822f 0x5c603a81af038d 0x520aac1550261) (w 0x1684293874b0eb6 0x93a00ac5ab0b46 0x88407741b181e6 0x1e24120810481df)))) (q (q (q (w 0x4440fc4105831e 0x5d60ba85e0837b 0x71e0f580cf0251 0xeda029c05302a9) (w 0x2c001415581e6 0x4c2005c013001e 0x28a007c16302d2 0x4e0d0810f0162)) (q (w 0x81c124809d0399 0x2c6300809d83b2 0x1e0a0b1c14d01f1 0x26c04a87b90f66) (w 0x26e00d80958d12 0xd3c01086b71151 0x26a010c315062e 0x20c0a681811106))) (q (q (w 0x3bc076818a8137 0x9e422b828c81db 0xfe4077c3b70762 0x5a60218130829b) (w 0x1da43a58821026d 0x33c093413786a2 0xf5c379412783ce 0x53610c814c8317)) (q (w 0x73a010c8cf0041 0x16c2bb41cf8372 0xab428a801f0482 0x13a40ec820705ce) (w 0x16e17584690b56 0x11a42d585350139 0xddc01e41ad835a 0x74e3098381007b)))))) (q (q (q (q (q (w 0xba2091c1b90245 0x88c31e41b986aa 0x1bcc01386f083af 0x17a0eec3db07c2) (w 0x76410384c10282 0x7860c782f680bf 0x6ac08181630165 0x486090848882c7)) (q (w 0x58a058c0b10d1d 0x58e1e188630436 0xa095c0f30255 0x260088009001a) (w 0x3629a86f50161 0x16aa008c55b02cd 0xe040d140b1801a 0x59e1bb81970372))) (q (q (w 0xea0d1c85f0db9 0x38201dc7af0216 0x98a070c4070746 0xc447741b9845e) (w 0x149c07f824b00c2 0x18619787fe8063 0x101c03883670015 0x10602086f280e3)) (q (w 0x1bea07fc32b0d99 0x186030832f0656 0x1b720e9c76d03a5 0x26c05c41838306) (w 0x112412f41e781f6 0x53e004814e83eb 0x8aa0fcc0090469 0x2411941fd8012)))) (q (q (q (w 0x33e00480ce8423 0x71a093c009024d 0xf6436840098012 0x70e29a81c2838f) (w 0x122210bc0830bf9 0x8862388557073a 0x184112c8b10dd5 0x17fa115c73100c3)) (q (w 0xa6c11541d183a2 0x8d60c2822a8467 0x81c3c184150021 0x8bc074401183b2) (w 0x92c3f4829f0fb6 0x16ac293853506f6 0x8d423485a10eb6 0x2f42ad84ec845f))) (q (q (w 0x94c10583750eae 0x149c0ec820708ee 0x1ec3ea801d0706 0x6ac26881c500ea) (w 0x220404b8030803b 0x220c35040318a4e 0x192c05381c8817b 0x6600c8234814f)) (q (w 0x71604183250dad 0x3e2105c3830bed 0x64207cc1ab0206 0x2242081c22d02b2) (w 0x1c520a8c22302a2 0x69c37740418082 0x92c07487e882b3 0x64604e861081d3))))) (q (q (q (q (w 0x18120d3c5ab0a6a 0x6e407441ab8706 0x306060823481d3 0x6bc0b880650041) (w 0x86015801b000e 0x1a2a020c1ab0081 0x86c00e41ab837a 0x8d423485ab045e)) (q (w 0x6ae0d586ce803b 0x20c07d80210171 0xc9c0dcc5fd0043 0x13a40608383003a) (w 0x168c3b485ab09a2 0x6d200ec23508d2 0x98a0dac5ab0a4e 0x22a40cc84f1026a))) (q (q (w 0xac00d804f011a 0x2b405980b909b2 0x168c3b484e90a6a 0x16ac26881810106) (w 0x6ac056c23508d2 0xa4c0da83dd064e 0x79a09ac23508d2 0x182c36b86f9038a)) (q (w 0x6ae19586f08333 0x1c0b88065119d 0x2cc05c802b012a 0x1e04381810106) (w 0x66407f80e10356 0x4d403b83270182 0x10400e8293036a 0x16ac26884e90a6a)))) (q (q (q (w 0x8d423485a30ed2 0x3543dc401d853e 0x25c00880b9048e 0xf0c04181810142) (w 0x13a426886dd01f6 0x16ac19385350a4e 0x8d439280c108d2 0x1063e282348023)) (q (w 0x21e10c834507bd 0x168c29a8769000d 0x10411a84690b56 0x514043825e812b) (w 0x1e3c3cc876d0a5e 0x7cc11f80950a3a 0x20c02080fb0126 0x113c22b83270dba))) (q (q (w 0x7a41e485db0e16 0x4434f8111037a 0x118439987250182 0x8d400e87170526) (w 0x10619586fe8023 0xa84008c01d0022 0x1b9412580e8803b 0x2b437440878302)) (q (w 0x25637283a7016e 0x21c04a80070dc1 0x1da43ad83310d96 0x14d429384e909a2) (w 0x11a42d585a30b42 0x1b7c11a86e50182 0x1e00886ed003a 0x1bba00ec1a708d1))))))) (q (q (q (q (q (q (w 0x4ca003c011000e 0x1c18e81570132 0x20c19386d0800f 0x134417781d68023) (w 0x8d4043c4690b56 0xc9c111861b042e 0x1c23485ab0a6a 0x20c0434095846a)) (q (w 0x8d404a83270dba 0xa8c2344087800e 0x1bbc0ab8223046a 0x1dc043800702ae) (w 0x16ac0728030800f 0x1c5c00884690f16 0x76410382350e1a 0x11a414981b48023))) (q (q (w 0x460038011046a 0x4400ec7250039 0x128c2cd4011846a 0x211408f85450aee) (w 0x12c0d7817100ca 0x168444687790056 0x14d412284e909a2 0xc611a84690b56)) (q (w 0xc2025c19300e1 0xc7414f8383042e 0x1da40038327017a 0xc611a84690b46) (w 0x2ba038c3e30469 0xcac30040778406 0x14d414580ff00ee 0x2f418e829f09a2)))) (q (q (q (w 0x13a419385a30ed2 0x21e11a84690b56 0xc4043808301fd 0x1cb2018c007064e) (w 0xf841f1870b01c2 0x8d4270878f0ed2 0x12c1f0870a810f 0x1c4396813f03f2)) (q (w 0x2cc04980190bda 0x20c04386c7053e 0x1c5c34f83270dba 0xc408d8235063a) (w 0x4411a800708ce 0x88c0c7863c8023 0x460088007046a 0x60407180770c1d))) (q (q (w 0x134419386db0106 0x11a42d5853509d2 0x4436187210e66 0x17fa008c007046a) (w 0x20c0c080e300ee 0xa8436f83310d96 0x16ac29a84e909a2 0x1b94352800708d2)) (q (w 0x1e11a801102ae 0x1c00cc1570ddd 0x1e008806d0022 0x3e2008c1fb053d) (w 0x22040a8825f0436 0x764103829f0496 0x58c04181588063 0xf0c10380310e4a))))) (q (q (q (q (w 0x13a4293853503b2 0xc7423485ab09a2 0xe0c0dc4031846a 0x13442748327017a) (w 0x11a42d187690b56 0x8d40038031063a 0x2e404d80208097 0xc9c36e808301f6)) (q (w 0xc4008804b0d8e 0x13442748535063a 0x11a42d187690b56 0xa82008c235000e) (w 0x4400c801102ae 0x441ed80068023 0x229c4114011846a 0x35a00cc083011a))) (q (q (w 0x12d429e80d900ca 0x20c00c84f109ea 0xcac0d286cc8033 0xac00c40218022) (w 0x20c05980b90036 0x168c27484d10ed2 0xf4c01084690b56 0x1ba200cc007046a)) (q (w 0x5ac0b98157016e 0x8d41e983d70032 0x1aa200cc0070022 0x6200dc45310de) (w 0x1c008801b07b6 0x460318007846a 0x4437e832b011d 0x1e0038733000e)))) (q (q (q (w 0x1d2c2b580c10285 0x8d400384690b46 0x1c40b81588023 0x4600887fb0022) (w 0x1d2c2d584d10205 0xffc1a040198b46 0x14017810d071a 0x63422684d7009e)) (q (w 0x5c2cc815b04be 0x1ed43e8809f070e 0x1d0c26884e90e7e 0x168c3a5856b0b42) (w 0x11a42d585350f82 0x29a002c227046a 0xe141b0808304d2 0x1fe406883fd0a9a))) (q (q (w 0xf3c35e83691136 0x14d411384710376 0x16843ad85ab09a2 0x11a42d1874b0ad6) (w 0xcc436e4017846a 0x8611a80010037 0x1600280170c02 0x41c783310bf9)) (q (w 0x11200bc8b9046a 0x1ed404f815b10ea 0x13442748535044e 0x15ac2d087430b56) (w 0x8d423485a30e96 0x84300807500fe 0x1c0088005002e 0x13a400b802111d2)))))) (q (q (q (q (q (w 0x4411a84690b56 0x5e19585fe800b 0x1d2c1c483910441 0x186c0cf852f07d2) (w 0x8603d8083044e 0x1c06080170036 0x6e04180050022 0x1aa437f80210c01)) (q (w 0x6e00880070036 0x8611385b50469 0x160038005002e 0x1423481c30b55) (w 0x1c1138011046a 0x9a429a81f4800b 0x11a444685ab0032 0x184400bc227046a))) (q (q (w 0x1b1c37f83310dba 0x4400d80050e4a 0xf8c0764005800e 0x1d6c0e481bb01ce) (w 0x168400c853509a2 0x7941ac85ab0b46 0x89c11a808308d2 0x4401085fc8023)) (q (w 0x160d28007000a 0x5c36e40118c22 0x5e3638725034a 0x4400b808302f5) (w 0xb1a002c005000e 0x5dc08e400786be 0xd641a5825c8023 0x660028122802f)))) (q (q (q (w 0xec200dc2190b65 0xec1314021846e 0x81c125811306fe 0x1d2c2d5853503b2) (w 0x11a42d0875b0b46 0xeec43e402b88e2 0xc615f814a805f 0x4a409680cf006d)) (q (w 0xde002810f0342 0xee002887901dd 0x11643f844f0f5a 0x5343f3404b880e) (w 0x1a7a027c0050aae 0x3c01040638416 0x14079813102c2 0x6e00d86dc801f))) (q (q (w 0x1cc446809301b5 0x115c22a801b03aa 0x1d7c43f81550896 0xe9c365827d0db6) (w 0x14079842d034a 0xe6c00f86288037 0x10f409582e30086 0x18b41bf841b01fa)) (q (w 0xac258813d07ea 0x61c0b7815300fa 0x1f6c14f825f0096 0x3cc21683990496) (w 0x16ac27485270a6a 0x16843ad85a30ed2 0x6c23485a90eda 0x113c01d4021800a))))) (q (q (q (q (w 0x3cc203887f03fe 0xa1426e402b800a 0xb5413683970102 0x60c35c83210a5a) (w 0x1f42f6802b0e66 0x1db40108725013a 0x14d427487690e96 0x11a42d585a30b52)) (q (w 0x10b40d283a70036 0xa5401582908037 0xa22010c1a50d16 0x1a741bf802b0986) (w 0x1db4010804f0736 0x16a427487690e96 0x1a7c23485ab0b46 0x81c00d868b0d2a))) (q (q (w 0x6e00280f3034a 0xa415c837b0305 0x17f2010c2d3024a 0xae36e80298706) (w 0xdfc211403b834a 0x1e2408283f50202 0x12e2cb829f0fb6 0x12c032c7250321)) (q (w 0x1d6c023876700be 0x168429a852709d2 0x10b401d84690b56 0x18c0d280210036) (w 0x12420e819a8037 0x1d04288801f020e 0x2054408862909f2 0x4f41fa862d06fe)))) (q (q (q (w 0x140a98351069e 0xb94288819a803f 0xa2402d83710282 0x28400f839b06fe) (w 0x6cc03e816f02a6 0x1f6c1ba81cd04be 0x149c29a824b053e 0x168c3b485ab09d2)) (q (w 0x16a43b685a10eb6 0x14d4032801f88d2 0x12601d84690b56 0x21443ed81970095) (w 0x124023876700be 0x14d429384e90eb6 0xec23485ab0b42 0x81c010801b00c6))) (q (q (w 0xdd4018401b834a 0x3ba010c37f0736 0x143b4874b0f9a 0x6e00d87fe8063) (w 0x73a01dc4e703a5 0x6a023c0050412 0x1a411c401b830a 0x140798051054a)) (q (w 0x4b40bc814e8093 0x11c0248131001e 0xa6a007c00501e6 0x7c405540478186) (w 0x65c01d853302ce 0x6da01dc3510122 0x141074049800a 0x14600282128097))))))))) (q (q (q (q (q (q (q (w 0x8c202dc00503f9 0x14108405f800a 0x196002817e80c7 0x962034c0050231) (w 0x14013406d800a 0xd60028034804f 0x22a038c0050145 0x140164075800a)) (q (w 0x1ee0028088805b 0x3da03ec00503ed 0x140df407f800a 0x20e00280f28103) (w 0x682012c0050049 0x141474087800a 0x22e00281b08113 0x772009c0050025))) (q (q (w 0xf6c3984005800a 0x640b6814e811b 0xd4213814e811f 0x23c3c04091805a) (w 0x121c23a800b06b2 0xfe420482d90fce 0x14d43a580350226 0x15642d585a30836)) (q (w 0xe8c103824b08d2 0x11840c98471005a 0x14d40418044805b 0x11a42d187690b56) (w 0x1bfc12584070d9a 0xd600d83db034a 0x13c1ac834b0429 0xf6c43e808305b2)))) (q (q (q (w 0x1da437a820703c6 0x16843ad85a30e96 0x1bf423886cd08d2 0x1bfc37c831d006a) (w 0xba01ac01b034a 0x1b7c09980df08e2 0x16843ad8035033a 0x6c36686ff08d2)) (q (w 0xb34005402f834a 0x12c23e8019093e 0x64c23088570122 0x30c37e86df080e) (w 0xe8c0d2801b0d9a 0x1b3437a802c8017 0x1be401786f30016 0x2e00d81a50dfe))) (q (q (w 0x1bcc00580f50dbd 0x1bfc23485a1005e 0xcbc37d400b8036 0xb60c286fa8033) (w 0xcac005c01b0016 0x70400b804e805f 0x1da43a5875b07d6 0x168c2d085590a6a)) (q (w 0x69413e84690b56 0x5e125801b040e 0x11c43a587f30061 0x52405280b68063) (w 0x72c0414035834a 0xfac05f8001002e 0x14d42d1874b0226 0x156423484710b56))))) (q (q (q (q (w 0x52412580350266 0x5e017800b034a 0xbc00b8335025d 0xfac12e40178016) (w 0x4412b40358ab2 0x462ac803505b2 0x1ba400083350e51 0x2c00b86d7005e)) (q (w 0xcac347400b834a 0xbe00580178036 0x94408987b500ed 0x1d2c2d584e90a6a) (w 0xd623884690b46 0x2c01788c30d19 0x116464869a805f 0x2e005802f0d3d))) (q (q (w 0x6400d80b108d1 0x5940c540198036 0x6c00580190dbe 0x37400785e0805f) (w 0x6c366800b085a 0xbc37d8081034a 0x3e00c801b0dbe 0x6c00783e30059)) (q (w 0x3e195800b8016 0x17fa00cc1a5017d 0x11a42d585350382 0x81c00c80010dca) (w 0x1aa00cc00f0016 0x892016c133008e 0x2c19a8019001e 0x2c00d80408017)))) (q (q (q (w 0x1bfa007c00b0dde 0x6c00787310002 0x6140d2800b0dba 0x112007c0170017) (w 0x6c0d2800f0532 0x424004400b8016 0x21fc031844b001f 0x1240d286d70db6)) (q (w 0x2c04480870106 0x1cbc0078062802f 0x22404380830092 0x14d4343400f8016) (w 0x11a444685ab0126 0x1cc04482190092 0x2c00cc0870116 0x42403180848037))) (q (q (w 0x6c007832d0012 0x21c041804908ca 0x6a007c00b0112 0xb4099887f0896) (w 0x5c061800f0dd2 0x62007c083034a 0x1b3200bc00b08ca 0x5c36c832d0056)) (q (w 0x1ebc0904019834a 0x168c29a874b0716 0x18f41af834d0b56 0x1b7423883cf08d2) (w 0x1b2c35086d3074e 0x33436c402b834a 0x1d400c86cb0056 0x22c04181a5006e)))))) (q (q (q (q (q (w 0x2c0448219010e 0x5a405c402b801e 0x18f42d5818709d2 0x22410c808308d2) (w 0x2c043808b00e6 0x10635786fa805f 0xe5c06480bb00dd 0xb54160833f0082)) (q (w 0x15d42778139018a 0x4dc06382050a5e 0x1afc37d85eb06a2 0xac04580730432) (w 0xc7414f802f001e 0x20c004810900b6 0x2242328049010e 0x172a022c32f0016))) (q (q (w 0x14c128826f00b2 0x8340f684cb0c1a 0x1c03f814f0402 0x13bc3b8831904f2) (w 0x31c10285b90b86 0x1cc10c85570062 0x9c38986bf0116 0x42402d85eb06ba)) (q (w 0x12404380830012 0x1cc4005808908ca 0x3c022832d0e52 0x1baa003c02f0056) (w 0x15c29d40319156 0xb043b8855110ce 0xb541ba80c70b72 0xa7c35285df0aae)))) (q (q (q (w 0xe9c1bd83510e9a 0x22c03980890432 0x1c015800b010e 0x1b7a022c00f08e2) (w 0x22c039804502ea 0x117c004810900b6 0xac01780070062 0x1240438083001e)) (q (w 0x52a022c00b0112 0x16ec160848d02ba 0x15d43cc83790d72 0x4dc02a8373018e) (w 0x1bfc37781a30bda 0x42402d80450d8e 0xe9c018845f0012 0x8640418049034a))) (q (q (w 0x21c04580730112 0x1c017800f0016 0x1ec00140098056 0x21c045804900d2) (w 0x133439840458016 0xbf401b804502be 0x22404181a50dd6 0x2c043808b00e6)) (q (w 0xbc0038009001e 0x1e00483350056 0x7ac2658023024d 0x1cbc031810900ca) (w 0x2240418049002e 0x2c23280870116 0x61c0be82608013 0x15d417686250262))))) (q (q (q (q (w 0x17ac1a981370a5e 0x20c004801b0df6 0x22c03980890432 0x1142328007010e) (w 0xcbc00c800b0026 0x7ac21b81268013 0x1240d2810900ca 0x21c04580890106)) (q (w 0xcac004400f8016 0x5e1eb86d88013 0x224031800f08be 0x2c01386d1000e) (w 0x12cc02f400f834a 0x1b44003842d002e 0x694007800b004e 0x9c00b86d0801f))) (q (q (w 0x5e0d280070016 0x3c00b846700cd 0xb41eb86e2801f 0x1c01381a50186) (w 0x5e00780090016 0x9c0c581371091 0x22c03980890432 0x5c003800b010e)) (q (w 0x660048031001e 0x401c81d10291 0x22410c8027034a 0x3c004800b000e) (w 0x892000c019002e 0x439880010012 0x1c21684b28003 0x402f80170906)))) (q (q (q (w 0x600083350016 0xf6c36c400787b2 0x9c0d286d10002 0x1bf2004c32f0016) (w 0xbcc21c400f8706 0x207200bc2bb0fae 0xd9c00b86f3083e 0x76c2f0841b0712)) (q (w 0x1acc03b8407043a 0xe0c35486f90b8e 0x8640c3818f001e 0x94430d87c910f6) (w 0x1d6c274831d053e 0x11a42d585350b42 0x40058009004e 0x3e020800b004a))) (q (q (w 0x2c0008027081d 0x3c398800f002f 0xf8c000400f8656 0x3c00580270ac2) (w 0x8408a400f8002 0x11a42d4876d06a2 0x1acc30240198e9e 0x1e0c27483db0d62)) (q (w 0x1ebc01381e10406 0x2423485ab0a6a 0x2c18e829f0002 0x1ed409d82628037) (w 0x5a010c0b50d66 0x9ca00bc00f0036 0x1d2c2be86b9079a 0x6e27084e90ed2))))))) (q (q (q (q (q (w 0x1e243c1854b0d66 0x6540c7818906a2 0x430683510fe2 0x3c004831d053e) (w 0x1832011c0170d7e 0x1ae416a83cd007a 0x1da43a585090eda 0x98c29785310a66)) (q (w 0xc7414f80010046 0x3c00b86fb0d7e 0x8c37d402b8012 0xf9c1f84023802e) (w 0x13a42be86b906ee 0x132010c8470042 0x8429885090196 0x155400d40218486))) (q (q (w 0x99411481a90156 0xb54075401b86a2 0x1d2c3b686b906ee 0x6c29785330ed2) (w 0x8c306824d0042 0xa7c00086fb0056 0x1afc004800f063a 0x1c4c1ec832b002e)) (q (w 0x40058027002e 0xf6c0354009865e 0x9c0d28133007e 0x3e004800b0002) (w 0x2c013808d0e2d 0xd437540178002 0x6e0008009053e 0x6a010c38f0d95)))) (q (q (q (w 0x69400480210d4a 0x3e00b800f071e 0x119c004838f0465 0x132437f401b801e) (w 0x2c03e845f0e5a 0x6c00486ef06fa 0x6940e3401b801e 0x400d800b004e)) (q (w 0x1e003801a8043 0x1ac4386803b11c1 0x6c0108047000e 0x2c0008027001e) (w 0x242ff40078012 0x1c2fe4009800e 0x64002400f834a 0x400583a703c2))) (q (q (w 0x66004800f0186 0x2400c837b0df5 0x24007800701e2 0x12bc3f1400f802e) (w 0x1f422f800708da 0x182c004800b001e 0x1c3084009800e 0x9c15840098012)) (q (w 0x24000800b000e 0xa8419380288003 0x1b3419386de800f 0x7c2fb4007800e) (w 0x410383830fa6 0x1c23485ab001a 0xcc2a840098082 0xd4435c83210216))))) (q (q (q (q (w 0xdfc2fc80250c06 0x168c3a587690706 0x11a42d4876d06ea 0x24003829f0002) (w 0x1b402880028017 0x9ec3a387808007 0xc37e8471043e 0x186c0a983910712)) (q (w 0x1aa437886010f92 0x1d6c2d585350b46 0x4c04384690b42 0x44412d40038002) (w 0x22bc446809300e2 0x414f80870006 0x1c004800b000a 0xcbc001c2870082))) (q (q (w 0xcbc36f40058542 0xe3c980050006 0x437080058656 0x149c0b78576800f) (w 0x26234824b0b56 0x1e00088df000d 0xaac03c821f028d 0x1d6c00481130022)) (q (w 0x14d4293874b04f6 0x15642d585a30b42 0x1c001839908d2 0x11c40ec82070496) (w 0x1bb419881ac8013 0x2e00286e50006 0xf4c00483310d95 0x1400580070006)))) (q (q (q (w 0x10c0c381168013 0x7bc04983930aee 0x118c08881eb047e 0x1b8c005c049010e) (w 0x1a3400383d307c2 0x1baa004c0050012 0x240018005066a 0x541df86a2800b)) (q (w 0x230c0ef824b0152 0x1402e800708d2 0x26002838f01a6 0x2400583d30c09) (w 0x260038005071e 0x24002c8b10009 0xcd4002800707c2 0xcd400140058006))) (q (q (w 0x141ee80068007 0x1c2a001c00300c2 0x8ac1e980030002 0x1a7c001801c800b) (w 0x1e00187310006 0x1400580030e2d 0x6140018731000e 0x1c2c1f08730800b)) (w 0x6140008003000a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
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
  intro h12 h16 h28 h32 h44 h47 h52 h58 h59 h64 h79 h100 h108 h122 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752195 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1447,Z2770,(R Z3972 u79 79)⟩,⟨(R u12 Z474 12),(R u100 Z1750 100),(R Z3155 u127 127),Z4047⟩,⟨Z945,(R u57 Z2074 57),Z3517,Z4141⟩,⟨(R u85 Z1167 85),(R u47 Z2391 47),Z3769,(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z45 1),Z1507,Z2824,Z3990⟩,⟨(R u12 Z520 12),(R u108 (R u100 Z1853 100) 108),(R Z3210 u122 122),Z4081⟩,⟨(R Z1010 u28 28),(R (R Z2194 u44 44) u59 59),Z3572,Z4158⟩,⟨Z1227,Z2511,Z3858,Z1227⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1554 32),(R u57 Z2924 57),Z4010⟩,⟨Z650,(R u37 Z1909 37),Z3325,Z4098⟩,⟨(R u85 Z1061 85),(R u101 Z2307 101),Z3645,(R u85 Z1061 85)⟩,⟨Z1288,Z2636,Z3881,Z1288⟩⟩,⟨⟨(R u1 Z414 1),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u121 Z3039 121),Z4029⟩,⟨Z883,(R Z2009 u111 111),Z3433,Z4125⟩,⟨(R u85 Z1104 85),Z2351,Z3716,(R u85 Z1104 85)⟩,⟨(R (R Z1366 u28 28) u59 59),(R u52 Z2662 52),Z3952,(R (R Z1366 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1458 21),Z2791,(R Z3976 u79 79)⟩,⟨Z491,Z1765,(R (R Z3180 u58 58) u64 64),Z4052⟩,⟨Z967,(R u121 Z2102 121),Z3524,Z4146⟩,⟨(R u32 Z1187 32),(R u47 Z2398 47),Z3794,(R u32 Z1187 32)⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1515 32),Z2842,Z3997⟩,⟨Z531,(R u37 Z1875 37),Z3301,Z4085⟩,⟨(R Z1037 u116 116),(R u108 Z2252 108),Z3596,Z4162⟩,⟨Z1235,(R u52 Z2544 52),Z3863,Z1235⟩⟩,⟨⟨(R u12 Z152 12),(R u32 Z1559 32),(R u121 Z2935 121),Z4014⟩,⟨(R u47 Z740 47),(R u37 Z1913 37),Z3331,(R Z4102 u127 127)⟩,⟨(R u85 Z1066 85),Z2332,Z3665,(R u85 Z1066 85)⟩,⟨(R (R Z1314 u28 28) u58 58),(R Z2643 u116 116),Z3913,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z434 65),(R u37 (R u1 Z1666 1) 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z4033 u127 127)⟩,⟨Z903,Z2025,Z3439,Z4129⟩,⟨(R u85 Z1109 85),Z2367,Z3747,(R u85 Z1109 85)⟩,⟨Z1388,(R u37 (R u21 Z2710 21) 37),Z3957,Z1388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1488 85),Z2796,(R (R Z3980 u79 79) u127 127)⟩,⟨Z505,(R u100 Z1797 100),Z3187,Z4057⟩,⟨Z971,Z2117,Z3550,Z4150⟩,⟨(R u32 Z1196 32),(R u47 Z2402 47),Z3816,(R u32 Z1196 32)⟩⟩,⟨⟨(R u1 Z102 1),Z1532,Z2869,Z4001⟩,⟨Z558,(R u101 Z1891 101),(R (R Z3313 u96 96) u127 127),Z4089⟩,⟨(R Z1041 u116 116),(R u108 (R u100 Z2260 100) 108),Z3616,(R Z4166 u127 127)⟩,⟨(R u57 Z1248 57),(R (R Z2589 u116 116) u122 122),Z3872,(R u57 Z1248 57)⟩⟩,⟨⟨(R u100 Z177 100),(R u32 Z1563 32),(R u121 Z2940 121),Z4018⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1941 101),Z3339,Z4117⟩,⟨(R u21 Z1077 21),Z2341,Z3689,(R u21 Z1077 21)⟩,⟨(R Z1337 u122 122),(R u52 Z2648 52),Z3942,(R Z1337 u122 122)⟩⟩,⟨⟨Z455,(R u101 (R u65 Z1692 65) 101),(R u57 Z3106 57),Z4039⟩,⟨Z923,Z2045,Z3488,Z4133⟩,⟨(R u21 Z1131 21),Z2375,Z3757,(R u21 Z1131 21)⟩,⟨Z1392,(R u101 (R u85 Z2736 85) 101),(R Z3962 u79 79),Z1392⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1500,Z2804,Z3984⟩,⟨(R u12 Z516 12),Z1811,(R Z3205 u122 122),Z4061⟩,⟨Z985,(R (R Z2143 u44 44) u58 58),Z3564,Z4154⟩,⟨(R u32 Z1202 32),Z2435,Z3825,(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z117 65),Z1544,(R Z2908 u116 116),Z4006⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u101 (R Z1904 u69 69) 101),Z3319,Z4093⟩,⟨(R u21 Z1052 21),Z2276,Z3632,(R u21 Z1052 21)⟩,⟨(R u121 Z1268 121),Z2594,Z3876,(R u121 Z1268 121)⟩⟩,⟨⟨Z261,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R u121 Z2945 121) u122 122),Z4024⟩,⟨(R u85 (R u65 Z862 65) 85),(R u47 (R u37 Z1972 37) 47),Z3357,Z4121⟩,⟨(R u21 Z1083 21),Z2346,Z3708,(R u21 Z1083 21)⟩,⟨Z1341,(R u52 Z2654 52),Z3947,Z1341⟩⟩,⟨⟨Z469,Z1712,Z3129,Z4043⟩,⟨Z929,Z2057,Z3501,Z4137⟩,⟨(R u85 Z1156 85),(R u47 Z2387 47),Z3762,(R u85 Z1156 85)⟩,⟨Z1429,Z2753,(R Z3967 u79 79),Z1429⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1449 21),Z2771,(R Z3973 u79 79)⟩,⟨(R u12 Z475 12),(R u100 Z1752 100),Z3158,Z4048⟩,⟨Z954,(R u57 Z2080 57),Z3519,Z4142⟩,⟨(R u85 Z1168 85),(R u47 Z2392 47),Z3773,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z63 65),(R u32 Z1511 32),Z2829,Z3991⟩,⟨(R u12 Z521 12),(R u108 (R u100 Z1855 100) 108),(R u47 Z3227 47),Z4082⟩,⟨Z1017,(R Z2222 u111 111),Z3574,Z4159⟩,⟨(R Z1229 u96 96),(R u121 Z2516 121),Z3859,(R Z1229 u96 96)⟩⟩,⟨⟨Z141,(R u32 Z1556 32),(R u57 Z2925 57),Z4011⟩,⟨Z690,(R u37 Z1910 37),Z3326,Z4099⟩,⟨(R u85 Z1062 85),(R u101 Z2320 101),Z3651,(R u85 Z1062 85)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2639,Z3882,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z420 1),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u121 Z3040 121),Z4030⟩,⟨Z894,Z2011,Z3434,Z4126⟩,⟨(R u85 Z1106 85),Z2353,Z3722,(R u85 Z1106 85)⟩,⟨Z1372,(R u52 Z2665 52),Z3953,Z1372⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1470,Z2792,(R Z3977 u79 79)⟩,⟨Z495,Z1783,(R (R Z3181 u58 58) u64 64),Z4054⟩,⟨Z968,(R u121 Z2106 121),Z3525,(R Z4147 u127 127)⟩,⟨(R u32 Z1190 32),(R u47 Z2399 47),Z3795,(R u32 Z1190 32)⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1516 32),(R Z2856 u127 127),Z3998⟩,⟨Z532,(R u37 Z1879 37),Z3302,Z4086⟩,⟨(R Z1038 u116 116),(R u108 (R u100 Z2254 100) 108),Z3602,Z4163⟩,⟨(R u57 Z1239 57),(R u52 Z2553 52),Z3864,(R u57 Z1239 57)⟩⟩,⟨⟨(R u12 Z155 12),(R u32 Z1560 32),(R u121 Z2936 121),(R Z4015 u127 127)⟩,⟨(R u47 Z743 47),(R u101 Z1934 101),Z3333,Z4114⟩,⟨(R u85 Z1068 85),Z2335,Z3666,(R u85 Z1068 85)⟩,⟨Z1325,(R Z2644 u116 116),Z3915,Z1325⟩⟩,⟨⟨(R u65 Z441 65),(R u37 (R u1 Z1672 1) 37),(R u108 Z3097 108),Z4034⟩,⟨Z906,Z2026,Z3441,Z4130⟩,⟨(R u85 Z1111 85),Z2369,Z3752,(R u85 Z1111 85)⟩,⟨Z1389,(R u37 (R u21 Z2716 21) 37),Z3958,Z1389⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1490 85),Z2797,Z3981⟩,⟨Z512,(R u100 Z1799 100),Z3188,Z4058⟩,⟨Z980,(R (R Z2138 u44 44) u58 58),Z3559,Z4151⟩,⟨(R u32 Z1197 32),(R u47 Z2404 47),Z3820,(R u32 Z1197 32)⟩⟩,⟨⟨(R u1 Z104 1),Z1533,Z2887,Z4002⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R u101 Z1894 101),(R (R Z3314 u96 96) u127 127),Z4090⟩,⟨(R u21 Z1044 21),(R u108 (R u100 Z2263 100) 108),Z3618,(R Z4167 u127 127)⟩,⟨(R u57 Z1251 57),(R (R Z2591 u116 116) u122 122),Z3873,(R u57 Z1251 57)⟩⟩,⟨⟨Z179,Z1566,(R u121 Z2941 121),Z4020⟩,⟨(R u21 (R u1 Z842 1) 21),Z1957,Z3340,Z4118⟩,⟨(R u21 Z1078 21),Z2342,Z3694,(R u21 Z1078 21)⟩,⟨(R Z1338 u122 122),(R u52 Z2649 52),Z3943,(R Z1338 u122 122)⟩⟩,⟨⟨Z459,(R u101 (R u65 Z1698 65) 101),(R u57 Z3111 57),Z4040⟩,⟨Z924,Z2047,Z3491,Z4134⟩,⟨(R u21 Z1133 21),(R u47 Z2383 47),Z3758,(R u21 Z1133 21)⟩,⟨Z1393,(R u101 (R u85 Z2742 85) 101),(R Z3963 u79 79),Z1393⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1501 32),Z2806,Z3985⟩,⟨(R u12 Z517 12),(R u100 Z1845 100),(R Z3206 u122 122),Z4062⟩,⟨Z989,(R Z2168 u122 122),Z3566,Z4155⟩,⟨Z1205,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3833,Z1205⟩⟩,⟨⟨(R u65 Z118 65),Z1545,Z2909,Z4007⟩,⟨Z621,Z1905,Z3321,Z4094⟩,⟨(R u21 Z1057 21),(R u47 (R u37 Z2278 37) 47),Z3635,(R u21 Z1057 21)⟩,⟨(R u121 Z1271 121),(R u52 Z2600 52),Z3878,(R u121 Z1271 121)⟩⟩,⟨⟨Z372,(R (R (R Z1604 u79 79) u96 96) u127 127),(R u121 Z3027 121),Z4025⟩,⟨(R u85 (R u65 Z868 65) 85),(R u47 (R u37 Z1973 37) 47),Z3403,Z4122⟩,⟨(R u21 Z1085 21),Z2347,Z3710,(R u21 Z1085 21)⟩,⟨(R (R Z1363 u28 28) u59 59),(R u52 Z2656 52),Z3948,(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R u12 Z471 12),Z1729,(R u121 Z3137 121),Z4044⟩,⟨Z930,Z2064,Z3505,Z4138⟩,⟨(R u85 Z1157 85),(R u47 Z2388 47),Z3763,(R u85 Z1157 85)⟩,⟨Z1435,Z2764,(R Z3968 u79 79),Z1435⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u21 Z1452 21),Z2776,(R Z3974 u79 79)⟩,⟨Z478,(R u100 Z1754 100),Z3178,(R Z4049 u127 127)⟩,⟨Z956,(R u121 Z2093 121),Z3521,Z4143⟩,⟨(R u85 Z1170 85),(R u47 Z2394 47),Z3774,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u32 Z1512 32),Z2838,Z3995⟩,⟨(R u12 Z522 12),(R u108 (R u100 Z1859 100) 108),(R u47 Z3231 47),Z4083⟩,⟨Z1020,(R u108 Z2250 108),Z3578,(R Z4160 u127 127)⟩,⟨(R Z1230 u96 96),Z2537,Z3860,(R Z1230 u96 96)⟩⟩,⟨⟨(R u12 Z146 12),(R u32 Z1557 32),(R u57 Z2928 57),Z4012⟩,⟨(R Z694 u16 16),(R u37 Z1911 37),Z3327,Z4100⟩,⟨(R u85 Z1064 85),Z2329,Z3661,(R u85 Z1064 85)⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z2641 u116 116),Z3886,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z421 1),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u121 Z3041 121),Z4031⟩,⟨Z897,Z2019,Z3436,Z4127⟩,⟨(R u85 Z1107 85),Z2358,Z3742,(R u85 Z1107 85)⟩,⟨Z1375,(R u52 (R Z2670 u36 36) 52),Z3954,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1475 85),Z2793,(R Z3978 u79 79)⟩,⟨Z502,Z1785,(R (R Z3184 u58 58) u64 64),Z4055⟩,⟨Z969,(R u121 Z2109 121),Z3545,Z4148⟩,⟨(R u32 Z1191 32),(R u47 Z2400 47),Z3800,(R u32 Z1191 32)⟩⟩,⟨⟨(R u1 Z91 1),Z1518,Z2859,Z3999⟩,⟨Z538,(R u37 (R Z1888 u5 5) 37),Z3304,Z4087⟩,⟨(R Z1039 u116 116),(R u108 Z2255 108),Z3614,(R Z4164 u127 127)⟩,⟨(R u57 Z1242 57),(R u52 Z2557 52),Z3866,(R u57 Z1242 57)⟩⟩,⟨⟨(R u12 Z158 12),(R u32 Z1561 32),(R u121 Z2938 121),(R Z4016 u127 127)⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),(R u101 Z1936 101),Z3335,Z4115⟩,⟨(R u85 Z1073 85),Z2339,Z3668,(R u85 Z1073 85)⟩,⟨Z1328,(R Z2645 u116 116),(R Z3917 u127 127),Z1328⟩⟩,⟨⟨(R u65 Z447 65),(R u37 (R u1 Z1677 1) 37),(R (R Z3100 u116 116) u122 122),Z4036⟩,⟨Z920,Z2031,Z3445,Z4131⟩,⟨Z1129,Z2371,Z3754,Z1129⟩,⟨Z1390,(R u37 (R u21 Z2719 21) 37),(R Z3960 u127 127),Z1390⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1493 85),Z2799,Z3982⟩,⟨(R u12 Z513 12),(R u100 Z1801 100),Z3199,Z4059⟩,⟨Z982,(R (R Z2140 u44 44) u58 58),Z3560,Z4152⟩,⟨(R u32 Z1199 32),(R u47 Z2406 47),Z3823,(R u32 Z1199 32)⟩⟩,⟨⟨Z113,Z1536,(R Z2906 u116 116),Z4003⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u101 Z1895 101),Z3317,Z4091⟩,⟨(R u21 Z1046 21),(R u108 (R u100 Z2266 100) 108),Z3619,(R u21 Z1046 21)⟩,⟨Z1256,(R Z2592 u122 122),Z3874,Z1256⟩⟩,⟨⟨(R u100 Z186 100),Z1571,(R u121 Z2942 121),Z4021⟩,⟨(R u21 (R u1 Z847 1) 21),(R u47 (R u37 Z1960 37) 47),Z3341,Z4119⟩,⟨(R u21 Z1080 21),Z2343,Z3696,(R u21 Z1080 21)⟩,⟨(R Z1339 u122 122),(R u52 Z2651 52),Z3944,(R Z1339 u122 122)⟩⟩,⟨⟨(R u12 Z462 12),(R u101 (R u65 Z1703 65) 101),(R u57 Z3112 57),Z4041⟩,⟨Z925,(R u100 Z2054 100),Z3495,Z4135⟩,⟨(R u21 Z1140 21),(R u47 Z2385 47),Z3759,(R u21 Z1140 21)⟩,⟨Z1422,(R u101 (R u85 Z2745 85) 101),(R Z3964 u79 79),Z1422⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 Z1503 32),Z2811,Z3986⟩,⟨(R u12 Z518 12),(R u108 (R u100 Z1846 100) 108),(R Z3207 u122 122),Z4063⟩,⟨Z990,Z2170,Z3569,Z4156⟩,⟨Z1215,(R Z2485 u111 111),Z3835,Z1215⟩⟩,⟨⟨(R u65 Z126 65),Z1546,(R Z2910 u116 116),Z4008⟩,⟨(R Z640 u5 5),(R u37 Z1906 37),Z3322,Z4096⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u47 (R u37 Z2287 37) 47),Z3639,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u121 Z1274 121),(R u52 Z2604 52),Z3879,(R u121 Z1274 121)⟩⟩,⟨⟨Z402,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u121 Z3028 121),Z4026⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1987 101),Z3427,(R Z4123 u127 127)⟩,⟨(R u21 Z1086 21),Z2348,Z3713,(R u21 Z1086 21)⟩,⟨(R (R Z1364 u28 28) u59 59),(R u52 Z2658 52),Z3950,(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R u12 Z472 12),Z1732,(R u121 Z3138 121),Z4045⟩,⟨Z936,(R u57 Z2067 57),Z3512,Z4139⟩,⟨(R u85 Z1159 85),(R u47 Z2389 47),Z3764,(R u85 Z1159 85)⟩,⟨(R (R Z1445 u76 76) u96 96),Z2767,(R Z3970 u79 79),(R (R Z1445 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1456 21),Z2790,(R Z3975 u79 79)⟩,⟨Z479,Z1757,(R (R Z3179 u58 58) u64 64),Z4051⟩,⟨Z959,(R u121 Z2100 121),Z3522,Z4144⟩,⟨Z1182,(R u47 Z2395 47),Z3793,Z1182⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1513 32),Z2839,Z3996⟩,⟨Z528,(R (R u100 Z1867 100) u116 116),(R (R Z3233 u59 59) u64 64),Z4084⟩,⟨Z1036,(R u108 (R u100 Z2251 100) 108),Z3579,(R Z4161 u127 127)⟩,⟨(R Z1232 u96 96),Z2541,Z3861,(R Z1232 u96 96)⟩⟩,⟨⟨(R u12 Z149 12),(R u32 Z1558 32),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4013⟩,⟨(R Z697 u16 16),(R u37 Z1912 37),Z3328,(R Z4101 u127 127)⟩,⟨(R u85 Z1065 85),Z2330,Z3663,(R u85 Z1065 85)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2642 u116 116),Z3909,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z429,Z1659,Z3052,Z4032⟩,⟨Z898,Z2020,Z3437,Z4128⟩,⟨(R u85 Z1108 85),Z2365,Z3746,(R u85 Z1108 85)⟩,⟨Z1384,Z2700,Z3956,Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1482 85),Z2794,(R Z3979 u79 79)⟩,⟨Z504,(R Z1788 u36 36),Z3186,Z4056⟩,⟨Z970,Z2112,Z3546,Z4149⟩,⟨(R u32 Z1193 32),(R u47 Z2401 47),Z3810,(R u32 Z1193 32)⟩⟩,⟨⟨(R u1 Z92 1),Z1525,Z2863,Z4000⟩,⟨Z554,(R u101 Z1890 101),Z3307,Z4088⟩,⟨(R Z1040 u116 116),(R u108 (R u100 Z2257 100) 108),Z3615,Z4165⟩,⟨(R u57 Z1245 57),(R (R Z2588 u116 116) u122 122),Z3868,(R u57 Z1245 57)⟩⟩,⟨⟨(R Z164 u36 36),(R u32 Z1562 32),(R u121 Z2939 121),Z4017⟩,⟨Z830,(R u101 Z1937 101),Z3337,Z4116⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2340,Z3670,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R Z1336 u122 122),Z2646,(R Z3940 u79 79),(R Z1336 u122 122)⟩⟩,⟨⟨(R u65 Z450 65),(R u37 (R u1 Z1678 1) 37),Z3105,Z4037⟩,⟨Z922,(R Z2034 u36 36),Z3458,(R Z4132 u127 127)⟩,⟨(R u21 Z1130 21),Z2374,Z3756,(R u21 Z1130 21)⟩,⟨Z1391,(R u37 (R u21 Z2720 21) 37),(R Z3961 u79 79),Z1391⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1496,Z2803,Z3983⟩,⟨(R u12 Z515 12),Z1808,Z3204,Z4060⟩,⟨Z983,(R (R Z2141 u44 44) u58 58),Z3563,(R Z4153 u127 127)⟩,⟨(R u32 Z1200 32),(R u47 Z2408 47),Z3824,(R u32 Z1200 32)⟩⟩,⟨⟨(R u65 Z116 65),Z1543,(R Z2907 u116 116),Z4004⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u101 Z1898 101),Z3318,Z4092⟩,⟨(R u21 Z1050 21),(R u108 (R Z2272 u76 76) 108),Z3620,(R u21 Z1050 21)⟩,⟨(R u121 Z1265 121),(R (R Z2593 u116 116) u122 122),Z3875,(R u121 Z1265 121)⟩⟩,⟨⟨Z258,Z1572,(R u121 Z2943 121),Z4023⟩,⟨(R u21 (R u1 Z849 1) 21),(R u47 (R u37 Z1969 37) 47),Z3351,Z4120⟩,⟨(R u21 Z1081 21),Z2345,Z3707,(R u21 Z1081 21)⟩,⟨(R Z1340 u122 122),(R u52 Z2652 52),Z3945,(R Z1340 u122 122)⟩⟩,⟨⟨(R u12 Z463 12),(R u101 (R u65 Z1704 65) 101),(R u57 Z3118 57),Z4042⟩,⟨Z927,(R u100 Z2056 100),Z3500,Z4136⟩,⟨(R u21 Z1142 21),(R u47 Z2386 47),Z3760,(R u21 Z1142 21)⟩,⟨Z1424,(R u101 (R u85 Z2746 85) 101),(R Z3965 u79 79),Z1424⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 Z1504 32),Z2823,Z3989⟩,⟨(R u12 Z519 12),(R u108 (R u100 Z1849 100) 108),(R Z3209 u122 122),(R Z4064 u127 127)⟩,⟨Z1001,(R u47 Z2188 47),Z3570,Z4157⟩,⟨Z1221,Z2488,Z3854,Z1221⟩⟩,⟨⟨(R u65 Z128 65),Z1553,(R Z2911 u116 116),Z4009⟩,⟨(R Z642 u5 5),(R u37 Z1908 37),Z3323,Z4097⟩,⟨(R u85 Z1060 85),(R u47 (R u37 Z2291 37) 47),Z3641,(R u85 Z1060 85)⟩,⟨(R u121 Z1280 121),Z2613,Z3880,(R u121 Z1280 121)⟩⟩,⟨⟨(R u1 Z408 1),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u121 Z3029 121),Z4027⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1996 101),Z3432,Z4124⟩,⟨(R u85 Z1103 85),Z2349,Z3715,(R u85 Z1103 85)⟩,⟨(R (R Z1365 u28 28) u59 59),(R u52 Z2660 52),Z3951,(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨(R u12 Z473 12),(R Z1735 u36 36),(R u121 Z3150 121),Z4046⟩,⟨Z941,(R u57 Z2070 57),Z3515,(R Z4140 u127 127)⟩,⟨(R u85 Z1166 85),(R u47 Z2390 47),Z3767,(R u85 Z1166 85)⟩,⟨(R (R Z1446 u76 76) u96 96),Z2768,(R Z3971 u79 79),(R (R Z1446 u76 76) u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
