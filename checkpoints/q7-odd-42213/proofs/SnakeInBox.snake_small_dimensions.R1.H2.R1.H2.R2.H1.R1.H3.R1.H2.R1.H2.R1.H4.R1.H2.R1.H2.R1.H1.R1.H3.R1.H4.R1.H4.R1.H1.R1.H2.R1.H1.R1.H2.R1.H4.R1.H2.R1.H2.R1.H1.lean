import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10469859356) (lf 57349) (lf 57349)) (lf 26940786647049) (lf 47833655336967) (lf 59930162274341)) (node (node (lf 13490004101) (lf 12885778496) (lf 13490004101) (lf 13490004101)) (lf 7449468967) (lf 7315497029) (lf 7315693645)) (node (lf 5838659591) (lf 1098981675520925860) (lf 6107619411) (lf 17114816699)) (node (lf 106113677893777) (lf 1581121) (lf 6241820701) (lf 3227973))) (node (node (node (lf 873787397950718084) (lf 14228414548) (lf 873787397950718084) (lf 873787397950718084)) (lf 128105521160357) (lf 127008023044231) (lf 57731273252903)) (node (node (lf 918828892453707908) (lf 1925187) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416622121) (lf 6376005711) (lf 140203773255855)) (node (lf 6107144219) (lf 4228341787) (lf 134705007206597) (lf 9445881521099733975230)) (node (lf 1351717) (lf 106115557105825) (lf 53332690034775) (lf 3277139))) (node (node (node (lf 1105927) (lf 105564391079976) (lf 1105927) (lf 1105927)) (lf 1532077) (lf 468418346611146760) (lf 7047274597)) (node (node (lf 7674566190327676371080) (lf 126458065109076) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879686313) (lf 8781650092566125265038) (lf 1007699)) (node (lf 121508719763613) (lf 35738221977629) (lf 1108007568553951382) (lf 3326211)) (node (lf 125906229469349) (lf 1630403) (lf 1144036915530088654) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 116560312827956) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12685025453) (lf 12175328519692063703106) (lf 128108608430249)) (node (node (lf 29139004465171) (lf 15301697636) (lf 29139004465171) (lf 29139004465171)) (lf 12148170899) (lf 14027448465) (lf 2056403)) (node (lf 279240770828025870) (lf 103915996946589) (lf 14967070875) (lf 3326245)) (node (lf 6912598055) (lf 112713432342661) (lf 1013431976714698912) (lf 9664552976)))) (node (node (node (node (lf 548871) (lf 11275624488) (lf 548871) (lf 548871)) (lf 468400752277372936) (lf 56630687883271) (lf 486445941139210276)) (node (node (lf 13490266249) (lf 13423370312) (lf 13490266249) (lf 13490266249)) (lf 11879702695) (lf 3984911095072614285324) (lf 15906676909)) (node (lf 14429642887) (lf 4161159206) (lf 14698586323) (lf 8255283261)) (node (lf 15100813457) (lf 35738289143856) (lf 123709890977949) (lf 3227975))) (node (node (node (lf 4630585349) (lf 15033720928) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034123428) (lf 8486466157489704943750) (lf 495453140528414790)) (node (node (lf 9961593105863934074886) (lf 2080963) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 26941055115281) (lf 7449862223) (lf 16040927409)) (node (lf 120409073885339) (lf 12819325107) (lf 134154714497220) (lf 17249067233)) (node (lf 55528894308389) (lf 7121298999747529801888) (lf 6510338127) (lf 3228003))) (node (node (node (lf 2617434119) (lf 116559507521576) (lf 2617434119) (lf 2617434119)) (lf 1925295) (lf 128106595147913) (lf 7047274537)) (node (node (lf 7674638256168252833928) (lf 123159664394326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751733905) (lf 53331750412305) (lf 679987)) (node (lf 8117414157133615939724) (lf 4362575901) (lf 1794139) (lf 3326217)) (node (lf 125906229436549) (lf 46734412161093) (lf 53332689952801) (lf 9663963152))) (node (node (node (lf 22541129293829) (lf 126455917625396) (lf 22541129293829) (lf 22541129293829)) (lf 15906218149) (lf 1925325) (lf 15638012073)) (node (node (lf 46731190509573) (lf 15772467302) (lf 46731190509573) (lf 46731190509573)) (lf 33538661720085) (lf 15101206733) (lf 1728691)) (node (lf 4362346525) (lf 1564735) (lf 1810525) (lf 3162411)) (node (lf 127005338443943) (lf 125908377247941) (lf 1153045214430625952) (lf 10940022812)))) (node (node (node (node (lf 1204357) (lf 12886237248) (lf 1204357) (lf 1204357)) (lf 92919941079177) (lf 118211393167559) (lf 130307497435301)) (node (node (lf 112709673787525) (lf 14362894422) (lf 112709673787525) (lf 112709673787525)) (lf 12819226791) (lf 14832738501) (lf 1648378493627121710)) (node (lf 12416376969) (lf 106115288703145) (lf 14698569875) (lf 8188166204)) (node (lf 303139) (lf 106115691421873) (lf 123709890863261) (lf 3195211))) (node (node (node (lf 2508919334607006007301) (lf 15436374118) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 8560118009301034107016) (lf 40136939708425) (lf 131407277777063)) (node (node (lf 113261375774854) (lf 125357748158536) (lf 113261375774854) (lf 113261375774854)) (lf 11215908654132681342992) (lf 14966989007) (lf 17248886961)) (node (lf 981886983818403986) (lf 1548349) (lf 51682885648454) (lf 141304291655872)) (node (lf 55528894275589) (lf 9445602264933327044768) (lf 140202833862875) (lf 3178861))) (node (node (node (lf 11208302727) (lf 126455112319016) (lf 11208302727) (lf 11208302727)) (lf 1417261) (lf 936859236700815496) (lf 57731139051561)) (node (node (lf 5570207763) (lf 15772336214) (lf 5570207763) (lf 5570207763)) (lf 7084346957107568115856) (lf 53331750363153) (lf 2007267)) (node (lf 4228128795) (lf 4094009373) (lf 6376087579) (lf 3277077)) (node (lf 8412526037914533249156) (lf 55530236715013) (lf 436900847076114464) (lf 105562780467216))) (node (node (node (lf 9740205138888510980100) (lf 12885450816) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 8707709976289488437388) (lf 1794243) (lf 909419)) (node (lf 10182981046450943836164) (lf 270245118056103956) (lf 123709085524113) (lf 16443416757)) (node (lf 6510092321) (lf 532543) (lf 6241869853) (lf 3326251)) (node (lf 1035920284480454790) (lf 7822338331541218279556) (lf 15504023779) (lf 10469531676)))) (node (node (node (node (lf 1335431) (lf 1597603) (lf 1335431) (lf 1335431)) (lf 128104984289447) (lf 118210990497927) (lf 9003056068993060733092)) (node (node (lf 112710479093893) (lf 15302418532) (lf 112710479093893) (lf 112710479093893)) (lf 16040583343) (lf 15906480269) (lf 17114718415)) (node (lf 12349259912) (lf 105565532881064) (lf 50583239802948) (lf 141304358756543)) (node (lf 1351843) (lf 141300197744825) (lf 1008927827197264028) (lf 3342667))) (node (node (node (lf 11074117765) (lf 1925283) (lf 11074117765) (lf 11074117765)) (lf 876591) (lf 468418346611163204) (lf 9076843046387410583718)) (node (node (lf 44533509398537) (lf 17047289928) (lf 44533509398537) (lf 44533509398537)) (lf 106114751783057) (lf 13893165199) (lf 1153052362329948336)) (node (lf 33537050976269) (lf 33539064504349) (lf 122609976533143) (lf 3227907)) (node (lf 99517413531813) (lf 581699) (lf 140202699612375) (lf 3211631))) (node (node (node (lf 13355835527) (lf 105565196386356) (lf 13355835527) (lf 13355835527)) (lf 4094009381) (lf 1044949476249731208) (lf 128108608659657)) (node (node (lf 12013723795) (lf 15033262176) (lf 12013723795) (lf 12013723795)) (lf 3557187603) (lf 14027448521) (lf 2023651)) (node (lf 4228079639) (lf 103916399665309) (lf 16846135515) (lf 3178789)) (node (lf 56628003282983) (lf 97926681079912863791333380) (lf 141302345474257) (lf 116557896908816))) (node (node (node (lf 110512261111943) (lf 117660629778496) (lf 110512261111943) (lf 110512261111943)) (lf 3288719375) (lf 5436448837) (lf 1958123)) (node (lf 188435) (lf 9002857885867424759972) (lf 1728595) (lf 2056315)) (node (lf 53330676293649) (lf 140200686117051) (lf 6510321741) (lf 3178813)) (node (lf 22542605918217) (lf 1630279) (lf 59930162520101) (lf 117658213859356))))) (node (node (node (node (node (lf 548869) (lf 15771861020) (lf 548869) (lf 548869)) (lf 216195324652584968) (lf 56629748359175) (lf 486445941139456068)) (node (node (lf 110512261111941) (lf 15772155968) (lf 110512261111941) (lf 110512261111941)) (lf 4228243471) (lf 5167947789) (lf 7315693613)) (node (lf 712727) (lf 4228276263) (lf 5839151123) (lf 16846119099)) (node (lf 123705863938193) (lf 35738356260897) (lf 6241755165) (lf 3293509))) (node (node (node (lf 1089541) (lf 14362001443) (lf 1089541) (lf 1089541)) (lf 128104447385737) (lf 7896134315035445444742) (lf 61029808365639)) (node (node (lf 1171471) (lf 1597547) (lf 1171471) (lf 1171471)) (lf 26941189333009) (lf 7449747535) (lf 9372022478413690945710)) (node (lf 10404369013426366930962) (lf 8254906427) (lf 1098999269653364932) (lf 9445881521099197104318)) (node (lf 29140078370853) (lf 141300197728433) (lf 6510338139) (lf 3178845))) (node (node (node (lf 1543577607) (lf 11274838056) (lf 1543577607) (lf 1543577607)) (lf 1925293) (lf 114912455614661) (lf 57731273498697)) (node (node (lf 7674638247921714299016) (lf 14227955796) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751766673) (lf 1712209) (lf 1007667)) (node (lf 846764701413228684) (lf 4362575925) (lf 1108003719927611542) (lf 3350935)) (node (lf 125905424130181) (lf 1728707) (lf 1843297) (lf 3187075))) (node (node (node (lf 1122313) (lf 117659824472116) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 1695949) (lf 15638241481)) (node (node (lf 46731190509587) (lf 15772450916) (lf 46731190509587) (lf 46731190509587)) (lf 12550824083) (lf 123709085556937) (lf 2056371)) (node (lf 423372451980984334) (lf 864795044787683500) (lf 14698569883) (lf 3211559)) (node (lf 6912532487) (lf 125908377215173) (lf 1153045214564941984) (lf 15771762704)))) (node (node (node (node (lf 548883) (lf 12080021539) (lf 548883) (lf 548883)) (lf 468400752277356552) (lf 98530627489893313900199942) (lf 125909316706469)) (node (node (lf 7379454313395251101828) (lf 14227767363) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819243183) (lf 14027432133) (lf 15906480301)) (node (lf 117657878806662) (lf 4161159190) (lf 14295916691) (lf 8255152189)) (node (lf 15101075617) (lf 35738289143840) (lf 121510733455517) (lf 3293511))) (node (node (node (lf 2483200005) (lf 15301640227) (lf 2483200005) (lf 2483200005)) (lf 8560081976655523119240) (lf 1646665) (lf 495453140528414758)) (node (node (lf 113809185431687) (lf 116561655005256) (lf 113809185431687) (lf 113809185431687)) (lf 35737416605713) (lf 6375989263) (lf 17248936145)) (node (lf 102265051635858) (lf 12819325083) (lf 1098999269653364932) (lf 17249067201)) (node (lf 55528088969221) (lf 9445602264933595545776) (lf 6376087639) (lf 3309923))) (node (node (node (lf 4764917767) (lf 117659019165736) (lf 4764917767) (lf 4764917767)) (lf 1532067) (lf 114912455598217) (lf 57731273269289)) (node (node (lf 1204243) (lf 125358687682646) (lf 1204243) (lf 1204243)) (lf 12953460905) (lf 53331750395977) (lf 67076786634802)) (node (lf 990895282651873420) (lf 33538661785629) (lf 6376104027) (lf 3211535)) (node (lf 6641602578041397330052) (lf 55530505183301) (lf 53332555735073) (lf 10939924496))) (node (node (node (lf 40134925950981) (lf 12080472116) (lf 40134925950981) (lf 40134925950981)) (lf 12684992653) (lf 1695939) (lf 1049465172316979368)) (node (node (lf 46732801187861) (lf 17047535718) (lf 46732801187861) (lf 46732801187861)) (lf 32988906012708) (lf 123709085556881) (lf 9224480056518695862450)) (node (lf 6509830173) (lf 4362592315) (lf 53332555817045) (lf 3195179)) (node (lf 127004935774343) (lf 117111747289221) (lf 1859683) (lf 92369446043676)))) (node (node (node (node (lf 1335429) (lf 548899) (lf 1335429) (lf 1335429)) (lf 128104447402149) (lf 127007486189767) (lf 9003074085041039229124)) (node (node (lf 95118293082253) (lf 15033172035) (lf 95118293082253) (lf 95118293082253)) (lf 11745419407) (lf 15906480325) (lf 17114718439)) (node (lf 101165808402568) (lf 12953526453) (lf 1744981) (lf 8188035132)) (node (lf 319523) (lf 106115691421857) (lf 121510330736797) (lf 3244363))) (node (node (node (lf 9463472261) (lf 876579) (lf 9463472261) (lf 9463472261)) (lf 483373) (lf 44535120453641) (lf 9076870068535266394310)) (node (node (lf 44533509398543) (lf 126457259802696) (lf 44533509398543) (lf 44533509398543)) (lf 106114751783081) (lf 16040730831) (lf 1153052362330144976)) (node (lf 119859250946194) (lf 35738222026805) (lf 51682885648406) (lf 3162371)) (node (lf 88253503491431971867082756) (lf 9445602263833815416992) (lf 123710025162959) (lf 3244397))) (node (node (node (lf 13355786375) (lf 11275165736) (lf 13355786375) (lf 13355786375)) (lf 3288703013) (lf 8560226109437932765320) (lf 7047028777)) (node (node (lf 3422740499) (lf 17047404630) (lf 3422740499) (lf 3422740499)) (lf 1466419) (lf 12396576851988690042896) (lf 2007251)) (node (lf 4228128791) (lf 95507501207548606221221916) (lf 4501428942933745877018) (lf 3293461)) (node (lf 8412526040113556504708) (lf 55531042086981) (lf 53332622835744) (lf 9664225296))) (node (node (node (lf 9731907719) (lf 13087801408) (lf 9731907719) (lf 9731907719)) (lf 1433647) (lf 1925339) (lf 876643)) (node (lf 10182981059645553156114) (lf 32988905898004) (lf 14027399313) (lf 17114783975)) (node (lf 35736342732817) (lf 4362592303) (lf 53332555767885) (lf 3178801)) (node (lf 1035923583015338118) (lf 8412634141899923931268) (lf 8634112179769926238370) (lf 13087506460)))) (node (node (node (node (lf 1597575) (lf 13422362659) (lf 1597575) (lf 1597575)) (lf 97318121808009) (lf 127007083520135) (lf 9003074083391570215076)) (node (node (lf 112711552966797) (lf 15435874371) (lf 112711552966797) (lf 112711552966797)) (lf 16040452239) (lf 8707854109071898083468) (lf 17114718383)) (node (lf 101165808402568) (lf 1531963) (lf 50583239802900) (lf 140203773386943)) (node (lf 1368227) (lf 106115691323553) (lf 995415378645057692) (lf 3178833))) (node (node (node (lf 13221601413) (lf 2080803) (lf 13221601413) (lf 13221601413)) (lf 10994736881380318609442) (lf 3837283095438648967176) (lf 9076870068535266164902)) (node (node (lf 44533509529617) (lf 117661971955796) (lf 44533509529617) (lf 44533509529617)) (lf 12953460911) (lf 16040845519) (lf 1153052362061512880)) (node (lf 3394471143134332141580) (lf 4094124085) (lf 135804116066455) (lf 3252619)) (node (lf 95119098552453) (lf 680003) (lf 140202699579599) (lf 3244399))) (node (node (node (lf 11208417415) (lf 12080144436) (lf 11208417415) (lf 11208417415)) (lf 7315234853) (lf 647245) (lf 128108608659625)) (node (node (lf 12013756563) (lf 15772418144) (lf 12013756563) (lf 12013756563)) (lf 483379) (lf 114912858284177) (lf 2023635)) (node (lf 6375858203) (lf 106115557138605) (lf 14832853147) (lf 3195173)) (node (lf 2751782919) (lf 97926681115943859833552900) (lf 123709890896033) (lf 117657408552976))) (node (node (node (lf 9731907717) (lf 123158187999296) (lf 9731907717) (lf 9731907717)) (lf 7449485359) (lf 6241787981) (lf 1925347)) (node (lf 5838659603) (lf 1098981675520925874) (lf 5839167571) (lf 1007707)) (node (lf 10805813393) (lf 140200686117039) (lf 53332555702301) (lf 3326269)) (node (lf 57727112241189) (lf 47834058006599) (lf 55531981545509) (lf 123155772080156))))) (node (node (node (node (node (lf 155655) (lf 17046929436) (lf 155655) (lf 155655)) (lf 468400752277372964) (lf 56630687948871) (lf 486445941139456036)) (node (node (lf 11342585993) (lf 17047224384) (lf 11342585993) (lf 11342585993)) (lf 7449600047) (lf 7315628109) (lf 13429720636300764741676)) (node (lf 5838659591) (lf 4228276247) (lf 102157552558725185994768402) (lf 1144052309766652090)) (node (lf 123708011454621) (lf 35738356162593) (lf 105180088500219139439820828) (lf 3342661))) (node (node (node (lf 1409359877) (lf 14362632278) (lf 1409359877) (lf 1409359877)) (lf 128105521225897) (lf 8486430125394151096454) (lf 56631493189671)) (node (node (lf 1140973575) (lf 1925315) (lf 1140973575) (lf 1140973575)) (lf 35737416622097) (lf 6375989319) (lf 16040960209)) (node (lf 102814874558611) (lf 12819341499) (lf 120960574963908) (lf 9445881518900173848766)) (node (lf 55528357437477) (lf 141300197728417) (lf 53332690001999) (lf 3318163))) (node (node (node (lf 2617319431) (lf 13087604776) (lf 2617319431) (lf 2617319431)) (lf 1433763) (lf 128106595147973) (lf 57731273498665)) (node (node (lf 7674638256168252850316) (lf 15772319828) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12953460909) (lf 53331750412361) (lf 811091)) (node (lf 990879889489084556) (lf 35738221912093) (lf 1108007568553853078) (lf 3178761)) (node (lf 99517413499013) (lf 1859779) (lf 53332690051153) (lf 3219847))) (node (node (node (lf 22541129293831) (lf 123157382692916) (lf 22541129293831) (lf 22541129293831)) (lf 12684992677) (lf 1679555) (lf 15638241449)) (node (node (lf 46732801122323) (lf 17047519332) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 14027432137) (lf 1859795)) (node (lf 423372451980951566) (lf 864795044787617948) (lf 16846119067) (lf 3227943)) (node (lf 88859811084653856798556166) (lf 117111478853765) (lf 9445746397716005126304) (lf 17046831120)))) (node (node (node (node (lf 9518817198302440767492) (lf 12080930868) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121824421) (lf 98531217785703672605851654) (lf 130307766132901)) (node (node (lf 42333143965709) (lf 14228676692) (lf 42333143965709) (lf 42333143965709)) (lf 11879702671) (lf 14832771277) (lf 1067481769849749676)) (node (lf 10805764233) (lf 3355754518) (lf 14698602707) (lf 7315628093)) (node (lf 1008911880453062800) (lf 35738289045536) (lf 123709890928845) (lf 3342663))) (node (node (node (lf 4630683653) (lf 15302156388) (lf 4630683653) (lf 4630683653)) (lf 8560118005452542083208) (lf 44535120453701) (lf 468430992672604198)) (node (node (lf 113811198713999) (lf 117661166649416) (lf 113811198713999) (lf 113811198713999)) (lf 35737416572945) (lf 4058707078566841466894) (lf 17248919761)) (node (lf 119857237680274) (lf 12550824091) (lf 134155184283844) (lf 141304358772929)) (node (lf 29140078338053) (lf 9445602264933595545760) (lf 6376054863) (lf 3342691))) (node (node (node (lf 4765048839) (lf 123156577386536) (lf 4765048839) (lf 4765048839)) (lf 1925307) (lf 128106595131529) (lf 7047258185)) (node (node (lf 1543675923) (lf 126458199326806) (lf 1543675923) (lf 1543675923)) (lf 11879653521) (lf 44535388905489) (lf 2023669)) (node (lf 990895282853224588) (lf 4094074925) (lf 6241869907) (lf 3178773)) (node (lf 8412526040113757855906) (lf 55531042054213) (lf 53332622934096) (lf 92368640737296))) (node (node (node (lf 40134926016521) (lf 15772057652) (lf 40134926016521) (lf 40134926016521)) (lf 15906349229) (lf 1794255) (lf 1925227)) (node (node (lf 46732801122309) (lf 2080875) (lf 46732801122309) (lf 46732801122309)) (lf 32988906012692) (lf 14027432081) (lf 16443547861)) (node (lf 4362346513) (lf 4362592315) (lf 6510321755) (lf 3244331)) (node (lf 783718705347707014) (lf 125907840311429) (lf 6913040483) (lf 98966515908636)))) (node (node (node (node (lf 1597573) (lf 1597475) (lf 1597573) (lf 1597573)) (lf 101716705222823) (lf 113812943986823) (lf 9003074085041039229092)) (node (node (lf 112710479126669) (lf 15033983072) (lf 112710479126669) (lf 112710479126669)) (lf 16040452263) (lf 13758931085) (lf 16040911055)) (node (lf 10738647176) (lf 12416622761) (lf 51132995624981) (lf 67077457805372)) (node (lf 417827) (lf 141300197744829) (lf 1008927827197329612) (lf 3260747))) (node (node (node (lf 11074084997) (lf 1925155) (lf 11074084997) (lf 11074084997)) (lf 876589) (lf 57729796874309) (lf 9076870068535266394278)) (node (node (lf 26940249612297) (lf 13422649416) (lf 26940249612297) (lf 26940249612297)) (lf 97318524493969) (lf 14966972615) (lf 1153052362330144944)) (node (lf 1286173) (lf 35738222026781) (lf 47834259308566) (lf 3187075)) (node (lf 88255274378863047984037892) (lf 1597507) (lf 140202833862871) (lf 3309933))) (node (node (node (lf 10134610055) (lf 15771959336) (lf 10134610055) (lf 10134610055)) (lf 4094042157) (lf 1044945627757707400) (lf 13282128667113555558440)) (node (node (lf 3025491222364862709779) (lf 125359358771296) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 434227) (lf 12396644407632502292496) (lf 2007219)) (node (lf 6375612439) (lf 106115557187765) (lf 14967087323) (lf 3326229)) (node (lf 1368103) (lf 55531042021381) (lf 53332488618016) (lf 13087408144))) (node (node (node (lf 11342520455) (lf 109964048269376) (lf 11342520455) (lf 11342520455)) (lf 3288719399) (lf 1053962173398220994) (lf 1007723)) (node (lf 10182981059645083369476) (lf 103916265447589) (lf 15101206673) (lf 17114783959)) (node (lf 53328528777233) (lf 516155) (lf 6510321749) (lf 3244337)) (node (lf 1384489) (lf 8412670170696942895236) (lf 1876069) (lf 109961632350236)))) (node (node (node (node (lf 1335443) (lf 13423108168) (lf 1335443) (lf 1335443)) (lf 128104984289445) (lf 127008023109831) (lf 9003074085041038983332)) (node (node (lf 918828891648401540) (lf 15436636262) (lf 918828891648401540) (lf 918828891648401540)) (lf 8781505959783715618958) (lf 1695823) (lf 140203773452495)) (node (lf 12349341832) (lf 4228358203) (lf 46734747664404) (lf 9445881521099734106334)) (node (lf 1466531) (lf 141300197744817) (lf 1008927826794610844) (lf 3211601))) (node (node (node (lf 13221798021) (lf 2080931) (lf 13221798021) (lf 13221798021)) (lf 1433773) (lf 468414498119122952) (lf 9076870067985174806694)) (node (node (lf 2951695242168969052172) (lf 123159530176596) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 11879702673) (lf 14966972559) (lf 1153051262549885104)) (node (lf 88521223397517) (lf 4094124061) (lf 1108007568553951430) (lf 3260675)) (node (lf 125905692598437) (lf 811075) (lf 1008928926708973774) (lf 3285391))) (node (node (node (lf 13355901063) (lf 13087703092) (lf 13355901063) (lf 13355901063)) (lf 7315365933) (lf 745549) (lf 15638257865)) (node (node (lf 14161240211) (lf 17047486560) (lf 14161240211) (lf 14161240211)) (lf 417811) (lf 15101206735) (lf 2023603)) (node (lf 6375858199) (lf 106115557138589) (lf 14967070931) (lf 3227941)) (node (lf 6912548903) (lf 117111747322053) (lf 141302345474209) (lf 123154966773776))) (node (node (node (lf 92918464454789) (lf 125357211287616) (lf 92918464454789) (lf 92918464454789)) (lf 4228243495) (lf 7315529805) (lf 2056427)) (node (lf 5838659603) (lf 1098979476296319140) (lf 6107603027) (lf 1007675)) (node (lf 12953329821) (lf 105565935583406) (lf 6510321693) (lf 3350935)) (node (lf 26940786663433) (lf 56630151028807) (lf 59930430971973) (lf 125354795368476))))) (node (node (node (node (node (lf 286727) (lf 11274616867) (lf 286727) (lf 286727)) (lf 468396903785332744) (lf 56630151012359) (lf 468429893160960036)) (node (node (lf 13490069641) (lf 13422362691) (lf 13490069641) (lf 13490069641)) (lf 4058562945784431820814) (lf 7315496973) (lf 15906676941)) (node (lf 14429642899) (lf 4228177943) (lf 14430150867) (lf 8255283293)) (node (lf 12953329809) (lf 35738221944865) (lf 123709890978005) (lf 3211591))) (node (node (node (lf 2483101701) (lf 15033172003) (lf 2483101701) (lf 2483101701)) (lf 6789194545579406164104) (lf 8486466154191170060422) (lf 61029808136231)) (node (node (lf 5301985295) (lf 2080835) (lf 5301985295) (lf 5301985295)) (lf 35737416605737) (lf 7449731143) (lf 16040960177)) (node (lf 120407060603027) (lf 12685107355) (lf 134155184283858) (lf 9408965512754617893054)) (node (lf 29139809902597) (lf 141300197695665) (lf 6510338135) (lf 3162467))) (node (node (node (lf 4764803079) (lf 109962437656616) (lf 4764803079) (lf 4764803079)) (lf 1532079) (lf 110514274869385) (lf 7047274569)) (node (node (lf 7674638256168252850312) (lf 17047388244) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686289) (lf 44535523123217) (lf 811059)) (node (lf 990895282853224602) (lf 4362575917) (lf 9076798001593970114710) (lf 3211529)) (node (lf 125906229502117) (lf 1613893) (lf 53332690051105) (lf 85771570872336))) (node (node (node (lf 40134925950983) (lf 125356405981236) (lf 40134925950983) (lf 40134925950983)) (lf 11611185293) (lf 1794253) (lf 128108474212521)) (node (node (lf 29139004465157) (lf 15435915366) (lf 29139004465157) (lf 29139004465157)) (lf 29140480991253) (lf 114912724066449) (lf 1859763)) (node (lf 1318945) (lf 851282596235411612) (lf 9224371956933029675162) (lf 3309863)) (node (lf 96218610196615) (lf 125907571875973) (lf 1153045214564843680) (lf 10469269532)))) (node (node (node (node (lf 1106053) (lf 12885426211) (lf 1106053) (lf 1106053)) (lf 101716168335525) (lf 98531217821735768159698950) (lf 128108474179749)) (node (node (lf 86321394720901) (lf 14362001475) (lf 86321394720901) (lf 86321394720901)) (lf 16040468655) (lf 15906513101) (lf 1957999)) (node (lf 12416458903) (lf 4161060886) (lf 14430134419) (lf 8188166236)) (node (lf 1335331) (lf 35738154827808) (lf 123709890928797) (lf 3162443))) (node (node (node (lf 4630814725) (lf 15435874339) (lf 4630814725) (lf 4630814725)) (lf 8560118009301034123400) (lf 57729259987013) (lf 495453140528185382)) (node (node (lf 95667176464518) (lf 123158724870216) (lf 95667176464518) (lf 95667176464518)) (lf 11215841098488869093392) (lf 14027448519) (lf 15906513073)) (node (lf 119859250954395) (lf 16845856923) (lf 1761367) (lf 17248821441)) (node (lf 55528894341157) (lf 9445602264933595480224) (lf 123710025195735) (lf 3342697))) (node (node (node (lf 10134560903) (lf 125355600674856) (lf 10134560903) (lf 10134560903)) (lf 1053944579064430754) (lf 1044949476249747652) (lf 7047258153)) (node (node (lf 3422724115) (lf 14362173526) (lf 3422724115) (lf 3422724115)) (lf 12953460881) (lf 53331750395921) (lf 2056437)) (node (lf 2214813719) (lf 4094074909) (lf 6376087635) (lf 3227925)) (node (lf 8412490009117514285188) (lf 46734143692805) (lf 53332622934048) (lf 98965710602256))) (node (node (node (lf 9740061023700435124228) (lf 17047126068) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 15906218125) (lf 1925327) (lf 893035)) (node (node (lf 10182836931262867980292) (lf 2081003) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 29140413874196) (lf 15101206729) (lf 16443547829)) (node (lf 6509830161) (lf 4362592303) (lf 6241869909) (lf 3309867)) (node (lf 8486285992611741450374) (lf 125908377182341) (lf 106993846205060452603936802) (lf 105563585773596)))) (node (node (node (node (lf 1204359) (lf 1335363) (lf 1204359) (lf 1204359)) (lf 97318121824393) (lf 127008023060679) (lf 8707908163813707907236)) (node (node (lf 112711552868493) (lf 15301640259) (lf 112711552868493) (lf 112711552868493)) (lf 12819226767) (lf 15906611405) (lf 16040911023)) (node (lf 12349341846) (lf 12953526441) (lf 51132995510293) (lf 7248511036)) (node (lf 811043) (lf 106115691389105) (lf 1008927827197329564) (lf 3293515))) (node (node (node (lf 13221568645) (lf 1335403) (lf 13221568645) (lf 13221568645)) (lf 385059) (lf 44535120437257) (lf 8781695141208057757862)) (node (node (lf 44532435656713) (lf 15772221512) (lf 44532435656713) (lf 44532435656713)) (lf 11879702697) (lf 16040714439) (lf 1071986469257216176)) (node (lf 33537319477269) (lf 4362575931) (lf 51682885550102) (lf 3195139)) (node (lf 88255274414894044026257412) (lf 565315) (lf 140202833862863) (lf 3342701))) (node (node (node (lf 11208351879) (lf 17047027752) (lf 11208351879) (lf 11208351879)) (lf 7315267629) (lf 1044949476249747592) (lf 15638257893)) (node (node (lf 10403111059) (lf 126458870415456) (lf 10403111059) (lf 10403111059)) (lf 3959857203) (lf 123709085573321) (lf 2056439)) (node (lf 6375858209) (lf 106115557187741) (lf 14832853203) (lf 3293467)) (node (lf 3154452519) (lf 97926090784102505085681668) (lf 123710025212065) (lf 109960827043856))) (node (node (node (lf 13490004103) (lf 116561118134336) (lf 13490004103) (lf 13490004103)) (lf 4228259887) (lf 1679437) (lf 1941739)) (node (lf 1237015) (lf 846777897163571364) (lf 8265082710607389065360) (lf 16577781975)) (node (lf 53330676293661) (lf 516143) (lf 53332555767837) (lf 3326257)) (node (lf 26940786663461) (lf 8412670172895966150788) (lf 59930162520133) (lf 116558702215196)))) (node (node (node (node (lf 1597587) (lf 14227767331) (lf 1597587) (lf 1597587)) (lf 101716168319113) (lf 118211393151111) (lf 1892455)) (node (node (lf 918828892453732493) (lf 876611) (lf 918828892453732493) (lf 918828892453732493)) (lf 1450033) (lf 5436465223) (lf 140203773452463)) (node (lf 1269787) (lf 4094124083) (lf 50583239688212) (lf 9445881521099734106302)) (node (lf 1859747) (lf 106115557171377) (lf 1826911) (lf 3293521))) (node (node (node (lf 882795696314450053) (lf 98967321215016) (lf 882795696314450053) (lf 882795696314450053)) (lf 1417379) (lf 468418346611163144) (lf 1908841)) (node (node (lf 114908697043081) (lf 125358553464916) (lf 114908697043081) (lf 114908697043081)) (lf 106114751766697) (lf 16040714383) (lf 1007715)) (node (lf 103914386186381) (lf 35738221977645) (lf 999917328870719638) (lf 3293443)) (node (lf 99517145063557) (lf 1614019) (lf 1144037465621479630) (lf 3342703))) (node (node (node (lf 13356032135) (lf 109963242962996) (lf 13356032135) (lf 13356032135)) (lf 11879686309) (lf 647235) (lf 15638257833)) (node (node (lf 945853788618670227) (lf 126459138850916) (lf 945853788618670227) (lf 945853788618670227)) (lf 12550840499) (lf 123709085573265) (lf 2056419)) (node (lf 6375858191) (lf 106115557073053) (lf 16846151899) (lf 3309861)) (node (lf 56627600613383) (lf 125907840344261) (lf 1153045214564942032) (lf 126453501706256))) (node (node (node (lf 11342520453) (lf 126456722931776) (lf 11342520453) (lf 11342520453)) (lf 3154436111) (lf 6241755205) (lf 1941613)) (node (lf 188423) (lf 1098981675319574692) (lf 5704933395) (lf 17114816731)) (node (lf 15100813469) (lf 139650796044462) (lf 6241820749) (lf 3178821)) (node (lf 57727649128487) (lf 56630687899719) (lf 59930430971941) (lf 126454307012636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x5a4478c3710715 0x23d61ff853091e7 0x23de20285a50a61 0xbde17b86d50601) (w 0x1462180c4fb0a65 0x93a47cc70f0d82 0x17a247dc37906f6 0x125404e48fd8e5a)) (q (w 0x240618982fa91ff 0x16ec29e490386ba 0x1b1c18649058dea 0xffc29b49078c5a) (w 0x185c368861c9213 0x1b6c370871c8c2f 0x53419381328c3b 0x1b0c185490b828a))) (q (q (w 0x243e3648532921b 0x149629686d30a49 0x40c296c2d50615 0x244e27d851a9223) (w 0x14d248ac6f50a81 0x246627d89178206 0x14fe29f86db0a89 0x14a22a2c5b30822)) (q (w 0xc4c420491b87ca 0x17b4314491d862a 0x24863e28790923f 0x178a491c4ef0bbd) (w 0x106403049258e5a 0x249e362860680c3 0xbba494c4170a85 0xf74291492b85aa)))) (q (q (q (w 0x24be3788526925b 0x6e40e088e3049d 0x106429f49318332 0x24d60f3824e9267) (w 0x235249bc5b51265 0x1b7417d49398c82 0x24f615f824e9277 0x208446288fb118d)) (q (w 0xa0c13f8308927f 0xa0e1ee852484ff 0xe324a0c4ef0bd1 0x754184494386d2) (w 0x216418b883e928b 0x1e943cb4947923a 0x252611d84610ede 0x252e33c869b049d))) (q (q (w 0xeaa4a6c2e105f5 0x1064010494f8596 0x8ec3a1877092a3 0x254e0be88588ee3) (w 0x8b24aac5070a4d 0x13ec28e495780be 0x256e363860692b3 0x2576425831510c5)) (q (w 0x257e22a848b08ad 0x93a4b0c59f0ba5 0x164c292496384be 0x25842a0496587ba) (w 0x21940c5885892c3 0x25461e0895092cf 0x25a645e818b10ed 0x25ae464818b10f1))))) (q (q (q (q (w 0x181a4b6c2cb0461 0x5f443d496f8bda 0x66c116497182fe 0x16bc49949738332) (w 0x25de320896e92eb 0x8ea4bcc6c90a39 0xa441bf476f8ede 0x7ac117497b864a)) (q (w 0x124c359497d8cc2 0x1554248847492ff 0x26062f385e9096a 0x260e28881270acd) (w 0x261615f81b90461 0x93c02d82b3045d 0x25cc06c82df0216 0x5f408e4987930a))) (q (q (w 0x262e165822e9313 0x104c456498d8cd2 0xd3c389498f883a 0x156437549918afa) (w 0x265604381149327 0xe224cbc3ef0a51 0x3dc08c499986e2 0x1d343e187689337)) (q (w 0x18624cec0f10476 0x1c0c375499f87c6 0x26861a782ea8e07 0x248623089210f71) (w 0x1db44d1c7c10e71 0x15a429549a5801a 0x344d18792934f 0xb5417549a388c2)))) (q (q (q (w 0x26ae3e087929353 0x17524d6c6bf0c09 0xcc417d49af82f2 0x26ce16a83089363) (w 0x37a3a0c7430e81 0x1b14301474385c2 0x6a410249b58a32 0x26e627d8530936f)) (q (w 0x26ee2bb80eb0a35 0x26f643e83cd10e9 0x11d24dfc331075d 0x1aec35a84af0d16) (w 0x98c35949c18782 0x1acc34682638d76 0x2716380824e9387 0x17524e3c3cd0a31))) (q (q (w 0x19fc38749c98986 0x1cec39c800c9397 0xbbc364851a8e73 0x1aec247868c8e77) (w 0xcc438949cd8d6a 0x217c1e68866939f 0x274e1a1871293a3 0x1c3a4eac7710f7d)) (q (w 0xf41fa49d78902 0x276e0f4824e93b3 0x27761ea83cf1161 0x17524d2c9a50475) (w 0x1b0c17649df89a2 0xea24e9c9d30686 0x1db411d49e182ce 0x278e36383088edb)))))) (q (q (q (q (q (w 0x279628d86c10e1d 0x11824f3c6bf0c05 0xd5412747938f26 0xd841ac824e93d3) (w 0x27ae360871286c3 0x99417d49ed8a32 0x27c6047814c93df 0x324f9c5730a31)) (q (w 0x173a399c7350e66 0x19f44e247358aee 0x27d62cf85ce938b 0xc324fbc371061d) (w 0x1b2418649f985aa 0xfbc30c49fb8a6a 0x27fe364853493fb 0xbb4500c6c30e25))) (q (q (w 0x281616380c49407 0x31a503c07b0181 0x3ac1764a09810a 0xdc44d94a0b869e) (w 0x283e0b585ce941b 0x1502508c9bd0a31 0xcb43754a138a0e 0x23c503432d865e)) (q (w 0x28561938362940f 0xe3a50bc0890239 0xd3c3f74a19855a 0x287636085309437) (w 0xd924f4c35b13d1 0xb345044a1f84ca 0x28861e385249413 0x1782511c58f1009)))) (q (q (q (w 0x141c2944a25895e 0x28a62c08912944f 0x123c35a4a2b81d6 0xa4c0584a2d8d76) (w 0x14d43628628945f 0xeb415c89e89463 0xb0c47d4a338762 0x146a161c3ad0766)) (q (w 0x1a7c1274a358b02 0x28e62d9853c946f 0x28ee28685af0a79 0x28f61e689270a39) (w 0x18c635c86310d79 0xd5e1ab835f049d 0x18aa51fc3c70c35 0x6141d94a418bda))) (q (q (w 0x2916362862c9487 0xbf2523c0510235 0xec2524c11d006a 0x138c2f44a4b8576) (w 0x293e26e85e6949b 0x294626e85b30bcd 0x294e27485910bd1 0x29562d785890bc5)) (q (w 0x18f252bc0810239 0x130c2f44a5987f2 0xbec1928a1e94b7 0xa241d84a1f85fa) (w 0x17b41ff862c94bb 0x2986347862894bf 0xbda531ca450a69 0x29142984a65806a))))) (q (q (q (q (w 0x19244594a4587fe 0x16c0f64a678ca6 0xffc29a4a698522 0x258e145896294d7) (w 0xea2536c0530c71 0x1b7c38f4a6f86fe 0x29ce379863d14e3 0x29d636886e705f1)) (q (w 0x29de36886e705f9 0x289a53cc6f70c79 0x1d040064a7b8de2 0x29f637986348e83) (w 0x18e253fc5b50a7d 0x17c432b8a818dee 0x2a1603684409507 0x2a1e19883690759))) (q (q (w 0xbf2544c3ff0c5d 0x1ae2545c6ef0392 0x27bc17e4a8d8cfe 0x2a3e2da891493df) (w 0x2a46008800f0215 0x18b22eec5dd0239 0x271438f4a938bda 0x14a41f181ce952b)) (q (w 0x197422b4a9785fa 0x167c2f14a9989de 0x2a760758a349537 0x91e11e824706cd) (w 0x14a254fc5f10c65 0x106c54c4aa1806e 0x1c8434d89c49547 0xd243fa4aa58e4a)))) (q (q (q (w 0x2aa61b48720954f 0x2aae36186f90616 0xf6423089ab0f01 0xd6c16283b29357) (w 0x1c8c36b8724955b 0x1c96170810a8e47 0x2abe01c8267039d 0x28ba47fc03b11fd)) (q (w 0x66c5344a2f80ae 0x2abe0cc8aae94d3 0x1c120f8c19b03e1 0x19e435147058cfa) (w 0x10a61e084288d47 0x17ca212c3c10849 0xf0421145f3878a 0xfde1df83f68847))) (q (q (w 0xfca1f8c3bf07e1 0xefc1fa43f3877e 0x7b60cd81ec87eb 0x7ba0f9c19b03e5) (w 0xf0421341ef8336 0x1a3633b868c884f 0x72a0e7c199039d 0x6640e841cb8332)) (q (w 0x74e0cc81d283a3 0x27620e6c1990399 0x6644b149d9877e 0x1a16337868492c7) (w 0x14120f2c19303c9 0xedc1ed45058776 0xf661db83d887b7 0x103a205c3b90815))))))) (q (q (q (q (q (q (w 0xee4206440f8772 0x6ce0c881b2881b 0xf5a348c6710d21 0x19cc2f743d7876e) (w 0x6d60c881b48bdf 0x26220dbc191036d 0x1e44be4ab18626 0x2616188898492fb)) (q (w 0x281a4cfc6ed133d 0x1bb44fe4a0782f6 0x2ace378852893fb 0x27da52fc64314bd) (w 0xefc4c04ab58206 0x270612189c09303 0x261a55bc57d141d 0x1cfc00649878622))) (q (q (w 0x1cde39b800c8e7f 0x8ea006c73d0019 0x1dac11d473d8ed2 0x1da63c784608477) (w 0x11823b5c79108c1 0x1e5c230478f8f2a 0x11863cc84608f23 0x17ba282c7a10a09)) (q (w 0x1eb42f747958f52 0x1e663d585ee8f2f 0x1cf22f7c7a70bdd 0x1f0c3b4473d8f86) (w 0x17be3e185ee8ed3 0x1cda3adc7c50eb5 0x1f1411d47378f8a 0x1dae3e2876a8477)))) (q (q (q (w 0x1d723a7c7c10e9d 0x1f043b2475d8f82 0x1e063e087808ecb 0x1e523c4c7c10f11) (w 0x1ef400647958f82 0x1e3e3de878e801b 0x1d5a3a9c7a50ea5 0x1e943c147578f4a)) (q (w 0x1e2e3d2878a8f07 0x1cfa3cfc7a50f3d 0x1e943c8473f8f4a 0x1d863be87608f23) (w 0x1d523a4c77d0e91 0x1df43bd47558efa 0x1dde3be87768ef7 0x823bec8a50041))) (q (q (w 0xf0c010446b88d6 0xefe1df80208787 0x823d0c8150041 0xed401047a59146) (w 0xf061e08020876b 0x821e2c3c50041 0x11c4010446588ca 0x1e9e422802088e3)) (q (w 0x823d4c8990041 0x223401047ab9112 0x1ef643980208f5b 0x823e0c8a90041) (w 0x227401047c39122 0x205644a80208f8b 0x82422c85d0041 0x1fcc01047d58faa))))) (q (q (q (q (w 0x7e00f84748043 0x11d23f9c81908e9 0x6c23a4015802a 0x11d641c87f28037) (w 0x17ca3bec8390ef9 0x63c3d045f3833e 0x1e9641b87a48f43 0xf121dac8170769)) (q (w 0x65c3cb43c5833e 0x1e660cb87988f2f 0x1e522f7c1970bdd 0x20243d34795832e) (w 0x1ea641687a88f4f 0x1eb23d5c81d0f55 0x20443de47ad9042 0x1f0641e87c08f7b))) (q (q (w 0x1f123e1c8250f85 0x20a440a47c59062 0x205640688448fe7 0x823e5c7cb0fa9) (w 0x19fc30d40218fd2 0x15a437287d58e2e 0x206637685250a52 0x1822422c3711221)) (q (w 0x256c175485d8352 0x2a8a444c1a910e7 0x193c458488d80ee 0xb5c4d248918ca6) (w 0xf8c22c489585b2 0xd40e748998cc6 0x116244ec2fd13de 0x228e33184ef07ce)))) (q (q (q (w 0xdc4452c1030615 0xb7c34483649153 0x29dc17b82fd0c2a 0x256e33281c10dde) (w 0x2a8e34384e90d65 0x2ae62d885b70035 0x1c044f7836505f5 0xb541764abb8dc6)) (q (w 0x70417082fc957b 0x13bc3348456957f 0x95c24089489583 0x2b0e30286070cde) (w 0x2b1642f83ff10d1 0x2b1e32f86930d69 0x14dc28184010e71 0x13342444ac98a66))) (q (q (w 0x1a042c183cb011a 0x16b42d58790811b 0x23941e688b88913 0x160e0df82fc899b) (w 0x2b2e45c864d11c9 0x1fb255dc6cf1575 0x177a566c3430692 0xefa567c5b709ba)) (q (w 0x14944978ad18a16 0x217c326886695a7 0x2b5e081830095ab 0x23ca56cc34911e5) (w 0x6a41754adb8682 0x2b7e1e3852a95bb 0x150a570c2d30615 0x2abc0a64ae381ee)))))) (q (q (q (q (q (w 0x1afc3874ae585ee 0x13f44d14ae78c0a 0x68430349a389fe 0x2ba628c86c505ee) (w 0x2692575c97905d9 0xbea0ecc1d903be 0x1b842a14aed85be 0x2bc60ee8a4095df)) (q (w 0x812579c5a30b9d 0x118257ac1930322 0x105c31e4af78ad6 0x2bee240851e95f3) (w 0x2bca57ec2dd0615 0x15ac28c4aff8ad6 0x2c0e0d082fe9603 0x18b2582c3710719))) (q (q (w 0x2c262f68b0783ba 0x1ef2585c4111209 0x2c3600a801b003e 0x1502587c08f0191) (w 0x76c1864b1181ee 0x5400d87c09627 0x15a428d4b1591de 0x65c302882a962f)) (q (w 0x19d43884b198322 0x1de41a94b1b8cde 0x2c762d485d28ef3 0x2c7e24a803b07e5) (w 0x1b2a590c6750e1d 0xdcc1c64b2385b6 0x2c9e37e8712964b 0x1bd43934b29867a)))) (q (q (q (w 0x2cb6378891a9657 0x2cbe1dd83b70a31 0x2cc628d86c90611 0x134c3ce8aff0ed5) (w 0x2cd626685189667 0xac6158873d0ee5 0x1e6a3b9c02d0c11 0x2ce62698b378ed2)) (q (w 0x2cee37b84170a79 0x18b259ec6730c09 0x9d41874b3f8d8e 0x9dc1844b4184ee) (w 0x2c863378b209687 0x2d160c98191040d 0x26d25a3c2550e2d 0x2c9a5a4c68107a6))) (q (q (w 0x12c3164b27866e 0x9ec13a8a409697 0x2d3e2f68604969b 0x2d4625284a90c51) (w 0xc225a5c0491695 0x105c5404b5386d2 0x2a0645c88eb0cba 0x180a5aac6930d75)) (q (w 0x6ac3b94b578bda 0x11fc24286088ee7 0x2d6e242860296b3 0x18ca5aec6930e45) (w 0x1a4c32e8b5f882e 0x2d8e2f68b4a96c3 0xe2a5b2c5070a55 0x1a0c3044b678662))))) (q (q (q (q (w 0x2cf63378b3c96d3 0x2dae34182550e21 0x2db638385f90d95 0xefa4f3c9e70e21) (w 0x1c343044b6f807a 0xcdc1b6838a96e3 0x2dd6268844096e7 0x26b634189ad16d5)) (q (w 0x81a5b5c5150d95 0x6c3d44b778056 0x2d1a5bcc015003e 0x1a4c3934b4784ae) (w 0x2df6283892896f7 0x2dfe37a86930c75 0x173a5b7c19916dd 0x220c5864b8182ba))) (q (q (w 0x2e0e2d18792961b 0x2e1623c847d1369 0x180a5c3c6f90e4d 0x11825c4c66f0ce6) (w 0x12442cc4b8b8b46 0x7c1e04b8d8a52 0x11e423e88f8971f 0x1e443da86849723)) (q (w 0x2e562ba85ce9727 0x1dba5cbc6fb0e25 0x1f0a5ccc2a1054e 0x234400f80150036) (w 0x151c37286329737 0x2e7632e84170d26 0x29a45cfc6df0e4d 0x1a4c5bf8b9d0c66)))) (q (q (q (w 0x2a5a5bfc4170dee 0x2cb437882e113de 0x2e8627e8518952f 0x2e8e39588fb1549) (w 0xb1415d88fb1529 0xf4421e4a958e56 0x2dfe32e8b7e974b 0x18b25d3c61d0a79)) (q (w 0x17b43228af1094e 0x1a4c5164ba983ba 0x1a4c54a8bab8cba 0x141c59d4bad8e56) (w 0x2ebe00b80b09677 0x19745d8c41708ad 0x14a424883f29767 0x2ede0088bb58a4e))) (q (q (w 0x2dba5dcc3c70879 0x15f42e74bbb8036 0x2efe00a83f2977b 0x2f0629385290922) (w 0x2c52580c4fd1601 0x2b8a58ac8ef003e 0x12dc3934bc387f2 0x2f1e26785d4978b)) (q (w 0x2f2616282bb049d 0x23ba5e5c4d10ba5 0xbe25e6c67d0e3a 0x2f325e7c19d0332) (w 0x13443ec4bcd8cf2 0x2f4e37182fc97a3 0x2f5607b83f90a8d 0x27b25ebc4210a85)))))))) (q (q (q (q (q (q (q (w 0x2ba65748bd98662 0x1f8a5edc35d05ed 0xd745e74bdd859e 0x10645c74bcf8fd2) (w 0x141c5964b8f8822 0x2f861f0845897bf 0x11525f1c347071d 0x7b25f2c95f07ee)) (q (w 0x2f9e31c8633052a 0x113a2f9c67b0be5 0x8125f4c457006e 0x3dc1874beb83ba) (w 0x2fbe28783c297db 0x5325f8c6991385 0x1a6c38f4bf3812a 0x2fde1b082fa97eb))) (q (q (w 0x174a5fcc37d0e4d 0x2fee2628439094a 0x2c924e7c6f9139d 0x2d041c64b25854a) (w 0x6541864bfd86e2 0x27543484bff8326 0x2d341c649d583c2 0xf2c3408602969b)) (q (w 0x3006597888a8797 0x14f2601c3710615 0x124c1f94c0587f2 0x2c762628b1c980f) (w 0x102a5a8cb510ba5 0x1e0c3da4c09809a 0xb4605c68507b2 0x303e56c87fc981b)))) (q (q (q (w 0x303628d825d1819 0x304634083d311f1 0xc22609c1f30455 0xc3260ac36f03c2) (w 0x127c3144c1783c6 0x2d465a88c198946 0x1a4260dc3f90871 0xdcc5a64c1d8f72)) (q (w 0xedc21c8886969b 0xcc0624c1f8772 0x78c3164c21818e 0x16e429e4407880e) (w 0x309612d81b29847 0x18ca613c1bf0461 0x2d82614c6930cba 0xd0c3884b618dea))) (q (q (w 0x30b625b84249857 0x17425a85390845 0x30c606b8132985f 0x165a619c5a70b9d) (w 0x211a2cbc59d08ce 0xcc050459d810e 0x179a019c0c5018e 0x15405840a189ae)) (q (w 0x2ab447d4c35897a 0x167c2984c378e5a 0x2ba61e68ae89873 0x30ee37986931529) (w 0x109261ec3cd0879 0x1445364c3f80a6 0x310634386bc94db 0x14ca621c5a70a65))))) (q (q (q (q (w 0x1ec08e4c4581ee 0x312603b83c2988f 0x312e2a084b50849 0x313655688fb0759) (w 0xbea627c5a70601 0x191c4284c518dde 0x183c0e74c53908e 0x13c08e4c55807a)) (q (w 0xe9417b4c57822e 0x316601b803d023a 0x316e399877f07b1 0x173a4f7c9ef039d) (w 0x59c2e74c5d82de 0x3186284852a98bf 0xbea631c5a70b99 0x71c30a4c658de2))) (q (q (w 0x169c2e94c678d12 0x17c430a4c6982e2 0x2ba63268ae898d7 0x13143aac75508c1) (w 0x31be283854298db 0x1af2638c3cd0c0d 0xf3428f4c7389de 0xd1c5a3838e98eb)) (q (w 0x31e627785e698ef 0x153e2a5854f0a35 0x31ee0c981950611 0xecc1d6832b12c5) (w 0x31fe39688a698fb 0x15d45974c818bc6 0xbec1708b6e9907 0xb543654c8585ee)))) (q (q (q (w 0x32261de83bb190f 0x1c8a645c581165d 0x1cac4534c8d8d36 0x3246641888a991f) (w 0x1a4c44d86410c51 0xee4453871d0d1e 0x1bb4649c897077a 0x1b346478c831116)) (q (w 0x320c293888a991f 0x158c2b0855b191e 0x169c5074c8f8aca 0x178a64bc57d192b) (w 0x1cbc0c5855b0ac2 0x2af2647cc8f1126 0xf942924c99869e 0x150436685269937))) (q (q (w 0x327e19888f0993b 0x245e1dd83b9122d 0x32862ad85630a4d 0x223a651c4f50bc9) (w 0xdc4454830b1622 0xb544388563194b 0x19344434ca78ac2 0x1b346478ca69953)) (q (w 0x13bc6548c1e994f 0x1fc40bf85e10986 0x222c2ad85611916 0x216c37788970de2) (w 0x13d43e94ca7994e 0x210c5cc838d02da 0x17845248753062a 0x24bc445851d01de)))))) (q (q (q (q (q (w 0xb4c16d82d510b6 0x49c0bf8ca5076a 0x204c1dd8ad90fe2 0xedc0058003113e) (w 0xdc42ad85610ac6 0x49e6538c8f10e2 0x13bc4438647183d 0x245c44786f71136)) (q (w 0x1fc40bf85e10986 0x222c2ad85611916 0x49e65381271942 0x322e07b83710a59) (w 0x1b3442d8ca58a82 0x15842b18ca1125e 0x245c4474ca78ab6 0x320c4458ca71953))) (q (q (w 0x323c43881271126 0x323e2098632824f 0x181a653c6f30d3a 0x70417b4cab8c9e) (w 0x1a4c38e4cad862a 0x9d44ce4caf8de6 0x1bf40bb85c7168e 0x1b2c1c5838905da)) (q (w 0xeec16a83431366 0x2c001889f1026 0xcd43f8400b877a 0x30c063823b027a) (w 0x1f4c05480850e96 0x117c2e984c30166 0xa7c004889f1026 0x9e4051838b04aa)))) (q (q (q (w 0xdc41c6811f02c6 0xcdc11d40a382e2 0x210c15680a90e96 0x58c12a82790146) (w 0x204c22f838b071a 0xdc408f8009113e 0xfbc5df400982e2 0x29ec596869907d6)) (q (w 0xcbc195885b0e4e 0x35c6188343076a 0x1bd44508507122a 0x224c0b883710716) (w 0x167c4538c9110e2 0x223c43888930012 0x229a051c127122e 0x16cc51240a98dea))) (q (q (w 0x30e04c890a8167 0x22841da812d002a 0x14f406b80b3023f 0x2a445385b5151e) (w 0x2ce56c87f08153 0x2a6054816382fe 0x178213cc17f0259 0x9e408f85b309ba)) (q (w 0x1782054c0a90a1e 0x2d7a08fc5b309ae 0x194c421432f8dee 0xee4031807f087a) (w 0x1ca4453474b876e 0x28c0548ca8933b 0x18d2054c12710e2 0x16dc3914a25841a))))) (q (q (q (q (w 0xed2658c699177f 0x1374659c01f002a 0x3ac1a082ec996b 0x2cba65cc2d5196f) (w 0x32ee4458b2f8ad2 0x2cbc445858f0165 0x21c405180a90167 0x2a63778abe8147)) (q (w 0x4c6193835d0261 0x6fc44b8cab1085 0x4c417b81a10392 0xc4c1de83b7076a) (w 0x240c193812e8263 0xc4c09880db05f6 0x245445340db8de2 0x2cbe2e7859f0263))) (q (q (w 0x224c5978c33111d 0x15a408b81670316 0x225c0d4896e965f 0x125c44d86170c92) (w 0x7c20b84470892 0x228437a8b0b0a86 0x3745974cbd876e 0x5f409640dd81ae)) (q (w 0x163c5ba8892965f 0x221c421812d0ca6 0x1ec040807f0fa6 0xed4597811d00c6) (w 0x28c65d83b701ba 0x194c21e40dd824e 0x229a096c3b70772 0x22842c9801f1616)))) (q (q (q (w 0x1bdc2a14cbf8a0e 0x72c65e88a69983 0x141c421812f0482 0x221c42d8cbf0022) (w 0x32f64218063025a 0xef41db81a91955 0x221c036812c9957 0x225c376852907c6)) (q (w 0x4540c387d31956 0x141c421885b197a 0x105c2f88be6997b 0x35c65e4cbf8dee) (w 0x1bb429483ef076a 0x32f665d850701b6 0x216c65e8cab112d 0x210c0938cbb01b6))) (q (q (w 0x37605180dd062e 0x206265dc2690395 0x374654481987c6 0x47406b8b2e81bb) (w 0x210c03183170232 0x225c3268cab087a 0x223c28385270dda 0x216c1db83b9122e)) (q (w 0x22408c4cbd81b6 0x35c42183171987 0xf9444b83b51956 0x216c65e888707c6) (w 0x300206dc52501b6 0x5f444987f10aee 0x24a265ec88b0316 0xee458349298dee))))))) (q (q (q (q (q (q (w 0x16d46404cc5877a 0x331e64188929903 0x245c44788a71902 0x37406d8cbd1116) (w 0x32d2051c0a3024e 0x31f417b40db89d2 0x70418882f681bb 0x31f61f18528824f)) (q (w 0x150a65ac3690615 0x14d265ec541096a 0x44a664c3bb0772 0x12442944ccb810a) (w 0x2e342934ccd8a4e 0x333e16680c8971b 0x3312668c41d1209 0x5c42e74cd38c96))) (q (q (w 0x335e156838c99ab 0x223a06dc8a101b5 0x336645385b5108a 0x150266dc58d0a49) (w 0x14fa66ec53d00ba 0x5c41c64cdf883e 0x1862671c37119c3 0x16c2a14ce587e2)) (q (w 0x33a61f1861299cf 0x33ae03a8317045d 0x2263ec6ed18f9 0x2cbc08a40098b3e) (w 0x150c48a80530ac2 0x1bd4641888b0a0e 0x2cbe4538109002e 0x42445380091229)))) (q (q (q (w 0x324459788710a0e 0x15a462f40098146 0x32460c380c6965f 0x1c8a004c0091951) (w 0x2a6c2984ced8d32 0x3372677c3bb0772 0x4c2678c6d70dc2 0x15842b18ca90212)) (q (w 0x1dc08481148263 0x4c400b82791952 0x158e05180091126 0x3dc0848cc9111d) (w 0x1d4096884299e7 0x4b6679811500c6 0x158c443801704f2 0x2444980a30262))) (q (q (w 0x28e66988428013 0x4c627183df08a1 0x9e62b4858f1801 0x58e0c5816310e1) (w 0x36a2b1c99d0bd1 0x16c445340db8036 0x178c27484dd01b6 0xfc2669c8a10bd2)) (q (w 0x184c09681c915a6 0x13a435688870c2a 0x334c40b856309de 0xf8c2924cd38dde) (w 0x334e0b18cd299e7 0x267427781630bd1 0x158c2618c1e99eb 0x221c323816382c6))))) (q (q (q (q (w 0x334c2f8889b19ea 0x226c051888699a7 0x28e32b86630cca 0x33144214cd399a6) (w 0x33d632e86691136 0xa241458a710c69 0x1a4c13186bb05a2 0x62445387290de6)) (q (w 0x226c2b18a718316 0x2b4a67bc843198a 0x33e61f2811900ba 0x41c170850f01bd) (w 0x15144ba801a99f7 0x33f62da85de92eb 0xadc39e831b049d 0x6cc35b87590582))) (q (q (w 0x19fc12d868f0502 0x181c30186290c5a 0x190466288430cd2 0x245c4478bb31136) (w 0x204c45088170772 0xef41db8003113e 0x149a001c4ef05ca 0x2240014cff8a16)) (q (w 0x33da680ccd3112e 0x113468088430c9e 0x13bc66988970006 0x226c32e8a708007) (w 0x13bc421864f198a 0x19a40448458889b 0x158c001844d14e3 0xe669889709de)))) (q (q (q (w 0xc443864d02c5 0x21c2001ccd3112e 0x11360c5816395b2 0x9e600182790fe2) (w 0xec2659c01b1965 0xe3a669c2290522 0x228406d4cf782e6 0x340624680db89ba)) (q (w 0x14c44478a511965 0x163468085e70b3e 0x21c43978c010b0e 0x22841dc82790166) (w 0xe00185690776 0x1ae2059c8a11965 0x42466f42798516 0x228e04088a29967))) (q (q (w 0x42420c813112e9 0x142c63e413180ee 0x337e2f8861892eb 0x340e1db83b90879) (w 0x341627485910ac5 0x26744388cd90bc5 0x1d2c421811d062e 0x221c60f809d0ca6)) (q (w 0x9ac26184ef09ea 0x5146828563028e 0x15a407587f102fe 0xedc1dd8c010a3a) (w 0xc445885b0012 0x16bc298888e84d7 0x322437c85670b3e 0x142400483bb0772)))))) (q (q (q (q (q (w 0x34142c7856301b6 0x9ac001885b02fe 0x16c437f856681b7 0x12c425987228ac7) (w 0x33bc640888e8e97 0x21c24cec8a70316 0x26764ce8c0195b6 0x1fc44ce8c7f1801)) (q (w 0xe001885b01b6 0x34042f38c7f02c5 0x2cc45385b7089a 0x1fc400185870b1a) (w 0xc2a001c26b01b6 0x20422840db81ee 0x1bdc20b863a84d7 0x26760c585e6889b))) (q (q (w 0xbaa600c50d19b9 0x143c4944c7f8686 0x3366044889c9903 0x33be27680950191) (w 0x1142680c4d90d75 0xf8c2274d059392 0x341e20884d90cc6 0x33d2684c1a10c2d)) (q (w 0x7d43354cf58c7e 0x343620984569a17 0x1142687c1770715 0x42429f80770962) (w 0x42408383b49a23 0x37c20c83b49a27 0x34560048d130a86 0x2a4c31481af13a9)))) (q (q (q (w 0x190436586070dfa 0x204c1dd845f0772 0xb541de83b7113e 0xda4005887088bf) (w 0x167c64987270e56 0x17d437c80031126 0x117c44d86930de6 0x270a005cc89114e)) (q (w 0x21c43f8872b0b26 0x17342618cd502d6 0x197c349800b0b9e 0x117c655889b1086) (w 0xc44988a10bea 0x227e45385130ad2 0x2cc4eac6990d75 0x1cac2c58593059e))) (q (q (w 0x5bc43887f10fa6 0x17342618cd502d6 0x15a400188930b9e 0x15044cb8d129927) (w 0x32a437685070dea 0x229c0518c930b3e 0xed2051c89f112e 0x31f41f78887025a)) (q (w 0x29ec0048cfb0a0e 0xc4c66a8870825b 0x227e0018893023a 0xdc1f980770769) (w 0x29ec666812d113e 0x223c0b3850719f6 0xeec1dc85310b9e 0x1bc400188930012))))) (q (q (q (q (w 0xed403b8114913f 0xc3a4cbcd1307e6 0x21c4421837103f2 0xc4c18a86071a06) (w 0x45408e864d01ee 0x265c5ef8037110e 0xef41db812d112e 0x333453d800919f6)) (q (w 0x1fc24cbc6f10a0e 0x58e0bd818702c6 0x2cb468989330769 0x58c3e984d1110e) (w 0x33ec4cb81670baa 0xc44980090a0e 0x26654889f0b3e 0x28e2b480a310b6))) (q (q (w 0x227e03a807f0769 0x1554499c4250a79 0x265e666859908da 0x15a405185191115) (w 0x51a051c3b70776 0x2afc44f4c9382fa 0xc540e086ef0462 0x115c25980b29957)) (q (w 0x1b6c37285090c66 0x14944978cf907ba 0x1904443889b0112 0x18fc05188170c9a) (w 0x24d41da40b3862a 0x227c4fe82df045a 0x2afc53b82fd04c2 0x225c0e08cad1956)))) (q (q (q (w 0x320c44586f10166 0x224c4508817062a 0x222a059c63f0006 0x320c443889719e6) (w 0x2cc42186530c9e 0x2ce05180031126 0x1f4c0b1812d1951 0xee41db843909a2)) (q (w 0x224c0518cf3110e 0x15d428c412d8006 0x24d60018cc6913f 0x2649a80091115) (w 0x340c2e58201071d 0xc4498887183e 0xed420d8632983f 0xf9436d86e50a16))) (q (q (w 0x307c67a8525125e 0x210c662889b0d2e 0xd741b0831510e2 0xb4c3f882ff05fa) (w 0x245b6857d0e1a 0x205c30386030342 0xef41db83bb1142 0x1bc400188930146)) (q (w 0x24d4445812d112e 0x1b5468a40098166 0x28c292852707ca 0x2c29840b38a0e) (w 0x226c37980b3111e 0xee41f1889708be 0x28c29288a70776 0x2442d8c831116))))))))) (q (q (q (q (q (q (q (q (w 0x21c2005c0031126 0xec1b880c9059e 0xc2c664888f1a26 0x1f4c0b1811501ee) (w 0x10e403184c309a2 0x149400588871a06 0x222c05183b70772 0xc44982d51906)) (q (w 0x21c2005c00910b6 0xda438f872b141a 0x1a4c31a81d51366 0x1be42f888a70de6) (w 0x1934644889b112e 0x18fc004885b0c8e 0x2cc443400b8016 0x224c641888b0016))) (q (q (w 0x117c44b40b38006 0x1bdc291889b07c6 0x28c28380b30d9a 0x2442d8c831116) (w 0x2c44380031126 0x5c41c540039952 0x2e0b388f08013 0x2d92051c0f71805)) (q (w 0x139422c40b387c6 0x58e2868540825b 0x1b9430c8cbb0c25 0x13bc2f0445f8da6) (w 0x1fc627784588fa7 0x46a1a0c3410715 0x5fc08b488780ee 0x226e3448616912f)))) (q (q (q (w 0x16fa49ac6f105f9 0x1bbc17e4c0388ce 0x32260e082fc983f 0x336408c4ca98dde) (w 0x32ee2da871c9957 0xe2a662c2670395 0x124c1fb4cc78686 0x2fc2664c44f17d2)) (q (w 0x2fc6394846309ba 0x1eb266cc90f0619 0x231400d8015003e 0x15042108bee99eb) (w 0x26925f7c6f70a7e 0x3054186836b019a 0xb7c17c4cf98612 0xacc49e4d038382))) (q (q (w 0x344e27d8534927b 0x108a68ac6f30c65 0x345e31a86370dee 0x18ea5bec6f716f9) (w 0x72a68cc6930de6 0x3b43a04d1b807a 0x15d44f64d1d81ca 0x1d0e28587429a3f)) (q (w 0xbb2690c90f0615 0x1bb40594895912a 0x1bd42868c228167 0x348e0b785d29847) (w 0x16344964d2589a2 0x41458981b4925b 0x1dbc3b6873f0eba 0xbac12d87169a4f))))) (q (q (q (q (w 0x13429a4d29869a 0x1032695c105061a 0x2afc3d04d2d893e 0x14da55fc07500fe) (w 0x2acc40f4d2f87f2 0x160e37885829a63 0x34ce1a481690715 0xe2a69ac1771779)) (q (w 0x13bc35b4d378692 0x34ee20b8a829a73 0x31a69ec577141d 0x2d8269fc4f50312) (w 0x32fc4154d418be2 0x1924327881b105e 0x32fe31f88070ca6 0xc326a1c6e905f9))) (q (q (w 0x40c5ff4d458206 0x141c63e4d479046 0x1d263a480709a93 0x31ea6a5c37118f5) (w 0x17c45af4d4d86d2 0x353e0b3838c96bf 0xfc26a8c649105d 0x1b842a34d538926)) (q (w 0x62c1d84d558e4e 0x65427d86ca9aaf 0x1a143884d59832e 0x3576324862a9ab7) (w 0x357e283858f125d 0x474083807f0f41 0x89a6b0c18b022e 0xbdc4f483a103d2)))) (q (q (q (w 0x1e8403f81bf023a 0xc4c41a818f020e 0x1e862108d4b101e 0x59c0c38bcb0f91) (w 0x209c2a081170b3e 0x352c40783131ac2 0x105c40d86f70f42 0x61c3e447a18842)) (q (w 0x3dc031806d0226 0x6540c9830d168a 0x1f266a5880f0626 0x206c3d08807197e) (w 0xc323d0c4170842 0x1e840ca819315c6 0x27a417d47a18dee 0x63c3198639052a))) (q (q (w 0x203c18986f7106a 0x1b9437486d31a96 0x209e32e84170f42 0xbf43e481c1100d) (w 0x1f9c2c08ae91056 0x352c40783131206 0x194c64488068f93 0x206c574882b0f92)) (q (w 0x207c3f38581104e 0x1b4c37485071206 0x352c40783130f42 0x1f2607b85468f43) (w 0x285a3d0c7a11a8d 0x142c54b481b8316 0x18dc2578d16904f 0x1cac34989cc952f)))))) (q (q (q (q (q (w 0x1bbc1aa8d0295c7 0x1bbc55f4bcb8622 0x8c46a5880f0622 0x7045e5893d0cca) (w 0x203c41a818f0622 0x18c08c4abf9a96 0x1e844178649168a 0x2afc4038bff01ee)) (q (w 0x2afe6a5880f0626 0x2ab44f488fb1495 0x13f43654a4b989a 0x102c3c3876b0df6) (w 0x14bc53d881f079a 0x20cc4098007032a 0x181c1e38b190d02 0x18b431584a70322))) (q (q (w 0x2afc4158641032e 0x1e0c987a1105e 0x1bec40fc9210d21 0x1a044198813046e) (w 0x18b431584a71632 0x2afc4158641032e 0x64e0c987a1105e 0x1b2c6ac84f91a61)) (q (w 0xf1c00388230326 0x2afc41586410c0e 0x6440ca87a1105e 0x1a646804007832e) (w 0x65e04481148327 0x47211bc4b10bd1 0x204e18b87a180fe 0x3202411c6411525)))) (q (q (q (w 0x12cc351482b820e 0xfc2417c6b50d7a 0x13d42f34833807a 0x1bb458f49218312) (w 0x2a4e293814d0a4a 0x203c1658d4d075d 0x354457a4abf9a96 0x2afc14f8c3b100e)) (q (w 0xbac1b48331075e 0x20d40c7819518f6 0x203c003880b0322 0x1f9a0c7c83b1a96) (w 0x6540c7817d1342 0x203c003880b0322 0x120422040079a96 0x352c395880e831f))) (q (q (w 0x1e62003c83b000e 0xef43ca4191877a 0x1e561de8796832b 0x25521dec3bd0bdd) (w 0x1ca456745ef8de2 0x1e663788b648f2f 0x2d8a3f3c6411481 0xd7464948078c82)) (q (w 0x203e18a8ca89017 0x2eda41ac6f51739 0x74413483b8de2 0x25562bf8c10904f) (w 0x2fc255fc16d1649 0x1bcc5d64acf88de 0x2c663788bf695eb 0x334a525c72b1495))))) (q (q (q (q (w 0x94c4d64b1f8566 0x2c963798b7a935b 0x18de31b86d90c75 0x2bc231dc2e1101d) (w 0x142c41d480f8c8a 0x2bc62348af49077 0x2e1257ac57f1691 0xc4c62c4b4588f6)) (q (w 0x2d8e2bf8b909693 0x2dee324864f11bd 0x14625c2c1a91255 0x19c4d18d1d15ee) (w 0x10e421e84cb098a 0x118257bc00701da 0x2eea2b5c56b0ae6 0x299c6294b91803e))) (q (q (w 0x3345a589a4973b 0xbbc1758277063a 0xb544d9830d040a 0xbaa4d2c00703ba) (w 0xb544d2820504aa 0x9417749a583ba 0x81c00182d5134a 0x17b40ee8645134b)) (q (w 0x203c3388bad8352 0x3b40748352976f 0x2eee0d882ee86a7 0x328a5f8c00718b5) (w 0x7741864bf78e52 0xc7418f830897ff 0x278e4f1862a863f 0xfca608c27b04ee)))) (q (q (q (w 0x3136666803d0c1e 0xf0a629c6f11566 0x1ba401a889d00ea 0xffc314489d8332) (w 0x2b7a62dc5ed18b3 0x2b7e298843909f2 0x24825bcc8e316f1 0x6142f44c7b8b6a)) (q (w 0x320639784ef0b1e 0x322608481070f81 0x1752649c64f10ad 0x14342a34ca38ad2) (w 0xb741864ca98dea 0x275c28c4cbf81fa 0x1d3407749d78afe 0x6da669c0070e66))) (q (q (w 0xaa426a4d0184a6 0x34c608381169a07 0xd6c4f488fb1919 0x1bc44f789349a8f) (w 0x352e0c5811c93df 0x89c4f481e9132d 0x2e341d084731522 0x1bc408e85270232)) (q (w 0x1b7403f800f0026 0x2cb40df82f706ba 0x160e18985830dd2 0x13444cbc1750ba9) (w 0x16642954d4d8afa 0x35462328471077e 0x234a6acc2cb044d 0x22746a84d618b4e))))))) (q (q (q (q (q (q (w 0x1f1a44ec1990de2 0x35842e74d638afa 0x359e39588dc9acb 0x20ea6b4c1e7044d) (w 0x315c50b87f30c76 0x15546a388dc9ad7 0x2b4c17d83a5171a 0x1bc400b82e10a16)) (q (w 0x35ac0be882911b6 0xa726a3c3130b06 0x27a41c983a10d36 0x314a14ec82911b6) (w 0xbdc3748987131a 0x236c378829d05f6 0x42402d80551ad6 0x1fcc18980750232))) (q (q (w 0x15646e85831a8e 0xc4c1178ceb1139 0xa760e0835d0b06 0x22761d0821b0239) (w 0x8bc14e80891075 0xa76189889d0382 0x1d449e8d69049d 0xb845c68d5108e6)) (q (w 0xd541ae819d0dd2 0x1bc417b82fd06b6 0x354244ec5830626 0xa544e649878786) (w 0x142c5c68473049e 0x1bc41aa83a5130e 0x6e40e081990b06 0x4745588213041a)))) (q (q (q (w 0x2274108811900b6 0x29ec39242138626 0x16c10982fb190a 0xc4c37882110232) (w 0x1d44c64213913a 0x333429483bf07e6 0x1bc417d86e905c2 0x7040cc85830626)) (q (w 0x358214ac213113a 0x1b8436d859f0e42 0x14cc5de87f899d7 0x263462984f919d6) (w 0x59c1ae80550212 0x3dc08e83a50726 0xa5414e82230232 0x156189889d0426))) (q (q (w 0x1544c3898d1075 0xa541ae829d0446 0x22740cc81c10426 0x15618986f10b06) (w 0x84e0b5816f0f8d 0x1bcc31e8679146d 0x5400f87ca852b 0x178a14ec7e30036)) (q (w 0x4146694237846e 0x16d42a3458381fa 0x16442f2489d8dea 0xd1c389498789d2) (w 0x314e054883a946f 0x33ae02d805f0a7d 0x351e02780530a7d 0x28ee37b84171475))))) (q (q (q (q (w 0x17826a8c78d0819 0x193421c4b17962e 0x1b44372852a9ad3 0x174c23d85ce9ad7) (w 0x76600381d89adb 0x1cca561c0071585 0x1c0064733800e 0x1cde0038736801b)) (q (w 0x1d024d1c0071345 0x1c39c4741800e 0x1cfe003873e8e73 0x1dc23b7c0070edd) (w 0x1c3b64771800e 0x1cf6003873c8edb 0x2b2211dc0070475 0x1c4a44ac9800e))) (q (q (w 0x2e660038b989293 0x33e2158c0070561 0x1c44a4cf9800e 0x34760038d1c912b) (w 0x16f2003c0071a4d 0x13144a44d278aaa 0x1cfc3b381e49adf 0x35ce2aa85be9ae3)) (q (w 0x19645af4d75896a 0x35de39f876e96bf 0x25223ddc7390f75 0x212a155cb390556) (w 0x11826bcc8cb0352 0x1ccc3a24d7b9a3a 0x6d439f875e9afb 0x5400d87f29aff)))) (q (q (q (w 0x11826c0c8db003e 0xfec21c4d838e82 0xd5c5214d85898a 0x361e0c083ae9487) (w 0x362618686c70c55 0x25226c5c1a905dd 0x8a26c6c6fb0d02 0x17a26c7c22f006a)) (q (w 0x66c4ed4d918316 0x4246a3811493b7 0x33ac6a380609b27 0x1e8c2c240618212) (w 0x109429f45858ed2 0xac6bf47a397de 0x295a6bfc2eb05da 0xbb44374a578626))) (q (q (w 0xbaa6cac7130d86 0x108431c4d97835e 0x334a6ccc6f703d6 0x16843c94d9b819a) (w 0x9bc04f4d9d8b4a 0x368637a8bcc9b3f 0x360a6d1c015162a 0x15d466a4da58792)) (q (w 0x36a60ea8a589b4f 0x193c6d5c2cb10a9 0x19e427786b29b5b 0x3dc08b4daf8cee) (w 0x184c41986149b63 0x20ce33d867708d2 0x46a6d9c1d50c79 0xb541858db581ee)))))) (q (q (q (q (q (w 0x36e63298daa9b6f 0x33a26ddc5750a35 0x19ec33b86ed0cb2 0x36f61b4891099d3) (w 0x200a5eec4d117b9 0x14c2114dbf869e 0xb546d8830a9b83 0xe6c1cb8db186d2)) (q (w 0x3716036820a9b87 0x18d26dbc0631b6d 0x6a41054dc78cae 0x372e32d86149b93) (w 0x32146e6c6e91565 0x373e3788c5705f6 0x19ec33c821d1449 0x18d402f8632944b))) (q (q (w 0x2dbc5128c551ba3 0x1b7437482e10a52 0x19e412182f705f6 0x3742512c6f10cf6) (w 0x373a62ac67b0cf2 0x21b41cb83910736 0x68417b4dd39b86 0x75410c8855040a)) (q (w 0x375631f886d053e 0x18f4029805d0225 0x19ec33c8c551baa 0x236c52d84389bab) (w 0xf3457485690aea 0x11a423986ef16f2 0x296e1fc88b708de 0x105c4688db51a25)))) (q (q (q (w 0xfe431f8a5b0892 0x18f410c81ec94b7 0x19ec124867914b6 0x7b410682f694b7) (w 0x92433c8a5b0c6a 0xe741cd83970cf6 0x21b46e988c50722 0xe6c6ea82fb1b86)) (q (w 0x370c43683970722 0x1e4c3c4840c94b7 0x296c36682fa9b6b 0x370c4368391072e) (w 0x10844a2863c94b7 0x23424a2c67b0cf2 0x167c4a28dd595ae 0x374c4628369179a))) (q (q (w 0x296c36e839d05a6 0x2516532811c873b 0xb841ce877d0722 0xe6c6e1886d14b6) (w 0x77452f439d872e 0x370e2cf8ad694b7 0x73a6e9c1dd0611 0x90c17b811d0436)) (q (w 0xe5c1cd8391128a 0xbec06c877c9baf 0x375c3778c57022e 0xe5c1cd8391128a) (w 0xe6e0ee82088723 0x21546e9c2d51ba5 0xe7447483690596 0x17521c8c39110da))))) (q (q (q (q (w 0x19246d5439d82de 0x375e36985469b57 0x19dc1f186ed0c25 0x371445b4dd98cf6) (w 0x11bc167829d053e 0x18540d0846908e6 0x17526edc6770cf6 0x360440181750aee)) (q (w 0x2314239846908de 0x36bc6ec844b1562 0x1acc68d84c31bb6 0x19e412186130c2a) (w 0xa7442a867b0cee 0x11a4239846f059e 0x28fe0d08a3e8897 0x198c45b806d0735))) (q (q (w 0xa7442a829f0896 0x11a4239846f059e 0x6845f5444b9b56 0xa7c22586b10c2a) (w 0x36ac42a867b0cee 0x19f438f88ee8897 0x1cac4774beb8cf2 0x112c3668beb1b57)) (q (w 0x16f2225c8e30722 0x2fae38f87230dea 0x1c8c37a859f1ba9 0x375633c867d0e3e) (w 0x6a4436831305f9 0x376e14f82050342 0x376a6eec3f91045 0x1c7c36686dd03ba)))) (q (q (q (w 0x19e41c888550c8a 0x23bc395844b0cfa 0x27be59689ee8897 0x3762225c2cb0895) (w 0x206c02a4ddb8cce 0x377e379871e9037 0x22da6a8c7411aa1 0xcbc45b4bdd97ba)) (q (w 0x2de40368dc89bc3 0x18fc32e8657116e 0x3726239846f08d2 0x346e30a8d1b0c25) (w 0x378e33d86770486 0x18d46f2c6f311dd 0x23a433c867b1bcf 0x31540f64de98896))) (q (q (w 0x238c30a86cd1bd7 0x75410281a10352 0x19dc124829f1bd2 0x112c47482cb10aa) (w 0x37ac31a4de98cf6 0x238c6f186cd1bd7 0x9241658de91b5a 0x19ec22588e905ca)) (q (w 0xb546a24dad8cf2 0xb3c6e4829c9bc7 0x11cc2378469053e 0x21546d6844b11d2) (w 0x372639388ee9b5b 0x36b26f4c0fd0a65 0x1cb42de4dad8596 0x23bc379871f0e4e)))))))) (q (q (q (q (q (q (q (w 0x11cc23786790cfa 0x112c4748ded8722 0x30bc2cd85e29bdf 0x251408b835d0746) (w 0x20e40c58d310782 0x37bc20b847308d2 0x21b4189844b11d2 0x195c41949459b5a)) (q (w 0x10e41e688e30dde 0x144c4a288db17ba 0x36e46d6886d07f2 0x23a46f78417116e) (w 0x377c47748338896 0x20cc4628a250746 0x19f46d6886d0626 0x112c47483910cf2))) (q (q (w 0xe442108dec8723 0x7b21c8c44b11d2 0xf3447143a380b6 0x44c1d082f69067) (w 0x18fc42a82050342 0x8640f6805b00a2 0x379431e863303aa 0x19e46d6886d0626)) (q (w 0x23a414f867b0492 0x291a1c8c3910896 0x41c08c43a180b6 0x25161b48ce08897) (w 0x452512c1030a6d 0x1bcc6f54a4782f6 0x92433d867911de 0xa7c1a4838e97bb)))) (q (q (q (w 0x30be0b483911106 0x19e433e837d1bbd 0x9245ee86b1049a 0x197c5eec8ef0722) (w 0x238c49886149b5b 0x19ec33b824d0492 0x36e617b886c9263 0xda41c4833105ed)) (q (w 0x19e433e86f30e4e 0x8541c88883053e 0x379c4778bdd041a 0xe226f2c67b0cf2) (w 0x220c14f8deb8686 0x1bcc3934ded8722 0x19e433e836911de 0x37946f6886c9bdf))) (q (q (w 0x37965ee865f1bde 0x220c29886c91151 0x37941fc859f0722 0x236a6f6c42111a2) (w 0x379414f85b519c6 0x108c47783911106 0x18da6f6c46f1bda 0x23ba6d6c6791b5a)) (q (w 0x19e46d682191a2a 0x336210ccbdd0cf6 0x85c468859f1336 0x379420b81d5042a) (w 0x379c5ee82191bda 0x19e410c8ded0cba 0xcfc6cb42178cf6 0x2f762b485188433))))) (q (q (q (q (w 0x1d026cbc36f1291 0x24c207dc46101f6 0x22a2498c8e30dde 0x9743024dad85a6) (w 0x5b43f14de584b2 0xa7c1b8838d059a 0x22da6f3c3911106 0x190432388e31bb2)) (q (w 0x19f437a8cba9bb3 0x21c22b4cbb8cf2 0x37be37686149bdb 0x37c620587410f19) (w 0x25126f9c3471291 0x25161c88883053e 0x19e427a87290d65 0xa7c6714df58cee))) (q (q (w 0xb444778df511b6 0x220c12482431bce 0x35f40384de78722 0x10240828a629afb) (w 0x19f44a28bea94c7 0x170c239846f0cf2 0x1c3a4a2cde70d62 0x379a5f5c6fb0ade)) (q (w 0x19946f346b18d62 0x37de08189089beb 0x2cfe0ee8b3f0611 0x220c1b8821711d2) (w 0x32ec46883ff0722 0x198c45b821711d2 0x379c31f8df510aa 0x37d64a288db0d62)))) (q (q (q (w 0x37e618080f70229 0x23142c78c2f1005 0x2504490859f1bf2 0xe444418189010e) (w 0xb443358cbb11a2 0xe4410b82490486 0xcc41a18db8842f 0x220c1b8829f0712)) (q (w 0x85c112821d0722 0x251446d86b11bce 0x45210bc8ef1bea 0xe3a112c543187e) (w 0x17c673439182da 0x1efa4a2c1f30d63 0x532617c6910ee2 0x1ca46d74c3f8ad2))) (q (q (w 0x1df4039811c99cf 0x311e0c38d31188e 0xc326d7c35d1005 0x2f0e0ee862f1786) (w 0x2ba2498c93110a9 0x30943014db98aea 0xb5c1754c258c0e 0x37d616d83089bcf)) (q (w 0xf346fcc56f1741 0x37f639e87b09bf7 0x82a6ffc73f1731 0x1352700c1a5054e) (w 0xf543034b37966e 0x10244114e038356 0x33a447141df83be 0x13c627885e099d3)))))) (q (q (q (q (q (w 0x38163b681db0e71 0x77466c4e07861a 0x382e0ee88e89c13 0x383637d854b0e1d) (w 0x383e37e833b0e21 0x1752708c3c712b1 0x1343a045738ae6 0x385611d87629c27)) (q (w 0x23a270bc4a50871 0x128470b4e198dee 0x385670a81e49c2f 0x22da70dc1730715) (w 0x13ec4eb4ce999d2 0x195c419843c9c3b 0x388604e814c9c3f 0x284a711c0370a49))) (q (q (w 0x13d43184e258dee 0x7bc15687e30e52 0x92403180510412 0x21540ea82170cee) (w 0x9241be8dd483df 0x1ae2318c729049a 0xf3422084c30e52 0x1fc3be863b11c6)) (q (w 0x19dc33c806300ea 0x112431a4dd5842e 0xab41cd88e9052a 0x19e412180870fc6) (w 0x18c33d824d1072 0x5fc56c88028893 0x10f451f88e29c4f 0x7741ff8a5f040e)))) (q (q (q (w 0x22dc6e0863d11d2 0x19dc23786790892 0x1126031852f0cf6 0x7741b28b03040d) (w 0x1bcc29388e90b1e 0x7bc22486db0dba 0x220c126824300c6 0x45446286f110aa)) (q (w 0x7be4418e270c62 0x29a4187863d1c15 0x19e433e872706d2 0x112607b88550cf6) (w 0x1bcc47481dd13ed 0x344c2cf83f90892 0x3dc42a88ef0602 0x17432e84228893))) (q (q (w 0x11bc33c863d0c6a 0x77455a46318cf6 0x14bc31888e913ef 0xc341a48a008c63) (w 0x15a42c781dd1006 0x1b6c379852711d2 0x231437883a30c62 0x21540f780f70892)) (q (w 0x236c47788830492 0x375462988c483df 0x285c03f88b70efa 0x7bc18a8c57023a) (w 0x220c47788db1c4e 0xc042cd8a9a83df 0x112623984690a26 0x15a4318c90d0e25))))) (q (q (q (q (w 0x20e422488c515a6 0xd7419883b106d2 0x62c10b83130766 0x40c62b81171522) (w 0x7bc0c583130e5a 0x7be29788ef11b6 0x220a224c1550715 0x28fe0f7886d108a)) (q (w 0x351254dc16d0715 0x36f46ef88e903ba 0xb5439686790cfa 0xc5c6de83b09607) (w 0x62c3968b0310aa 0x85c0f7886d147e 0x32ea0f7c8ef11b6 0x7bc51fc8d10e52))) (q (q (w 0x24c20f7c8db11de 0x24c631f86530c9a 0x19e43238d39116d 0x18fc46d82170cee) (w 0x339c2114b0383de 0x315446d846f0a5e 0x19ec47786f31a2a 0x18fc33c8b0311d2)) (q (w 0x236c4778a3f03de 0x174c0bc87e283df 0x236e0f784c309e6 0x18aa51fc4d10fc5) (w 0x31542114b038d7e 0x76c6694c558c66 0xc1c69782949977 0x93441c824303aa)))) (q (q (q (w 0x243c45442958cf6 0x7ca673c5a70206 0x34be11882270cbe 0x220a5e3c579178d) (w 0x23a269cc1ef19ce 0x243c18581dd052a 0x7bc2d3810319b2 0x40c627429591de)) (q (w 0x215402a88c5189f 0x170c4368d39052a 0x41439c429583de 0xe240fb89b29a73) (w 0x197c3798c549a8b 0x315633d846f0cf2 0x33626e0cce703dd 0x16f43914dd58206))) (q (q (w 0x170c239846f0cf2 0x220c6de872b03de 0xa54477852f1b82 0x37060f18a62852b) (w 0x389e13e82850c55 0x220c1b8800903dd 0x26cc0fb82ea9c53 0xea2715c2d50712)) (q (w 0x85c0b381751b5e 0x23126d7c31303de 0x173c2b485ef0aea 0x1f8a6d7c1ef1b5e) (w 0x2344623cdaf188e 0x1f8a6d7c313052a 0x59c0f7899502de 0xddc0a98e069c5b))))))) (q (q (q (q (q (q (w 0x228433680e506ea 0x18c5dc4e0785aa 0x150c08a861b07f2 0x381c46285070dda) (w 0x22dc0b3867b0cee 0x2ee614a88d11c5a 0x2ee4703c6f511dd 0xa54468886d10aa)) (q (w 0x19e46d586b89773 0x174c26182170cee 0xda46d781ef1772 0x23a429c863c9773) (w 0x23bc0ee86f50e4e 0x19f407b83a3061a 0x215433d82490cf2 0x68c5dc88e29c5f))) (q (q (w 0xbac0d081a70352 0x21b416a8abd1c5e 0x234471483691b5e 0x311a5dcc855052a) (w 0xc5c14a88d106d2 0x1f8a623ce291772 0x38c645b80851a4a 0x7bc0b38e2d0226)) (q (w 0x1f8c0c38cca9c67 0x174c66188b709a2 0x332e18b81ef1c66 0x1df40ea807f044d) (w 0x3dc0848107061a 0xbac0d08ccb042e 0xc5c14a88d105aa 0x311c4368e291772)))) (q (q (q (w 0x1df40978cfa9773 0x45c03b808102fa 0xc4c239824d0232 0x332e32b88e2988f) (w 0x18f431a83f91c3d 0x7540ee88e90dee 0xa54468867b0cf2 0x38ce2ba87129c3f)) (q (w 0x38d60f783090d86 0x1b43f181870225 0x2ee471a8e1f00c6 0x38a462388b70626) (w 0x45a71ac29511a2 0x2cbe0f785ef165e 0x23445978e351189 0x38d67148313052a))) (q (q (w 0x1c4447186830edd 0x76c0118a8b0e7e 0xb4c16d82dd03ae 0xc2c486830f0efa) (w 0x38d407b8109020e 0xa5446888a10cda 0x215471483131772 0x5f439a88029c6b)) (q (w 0x110271bc1ef02ce 0x1df4268863b1066 0x1fc04280750fc6 0x45a419c1ef00c6) (w 0x231471b8e398626 0x38ee0f785c300aa 0x42408387a10ef9 0x1544628e371c76))))) (q (q (q (q (w 0x7bc2e183131c6a 0x1e86714829511a2 0x6a437b8ccb0c69 0x374c17581d511d2) (w 0x19ec33c82d51366 0x21545dc829511a2 0x89a665c7a110da 0x7540d08cc31c62)) (q (w 0x85c16a89b305d6 0x1e844368bb903de 0x332e7148ccb062e 0x332c714c0f70a59) (w 0x1e863d0886d1772 0x77447486f715f1 0x2be633d867903aa 0x1f8a5dccb9503dd))) (q (q (w 0x7bc0b38179132a 0x7bc0b88bb89997 0x17bc2b48cd49773 0xa544688bb9118a) (w 0x374a5dcc86d03de 0xd0c3d04e3186e2 0x25225dcc8831772 0x387c1034e358992)) (q (w 0x38fe08980631c7b 0xbdc0d088551c6e 0x22dc3d083310626 0xa544688bb9188e) (w 0x390459788c49c83 0x2ee4189829511a2 0x2cbc71d8bb8965f 0x22dc57c830e965f)))) (q (q (q (w 0x36bc46283691b72 0x6fc4718a7b10aa 0x1df417b81c9007a 0x2cbc07b8109020e) (w 0xa5446881ef0626 0x2cbe5dc87a10662 0x2e560f78e2d1729 0x85c1b48dab075d)) (q (w 0x2ee471b87a10662 0x145c21b85cc9b5f 0x18f449583f915ee 0x387c47481f90dee) (w 0x36bc4d98dd303aa 0x19b433c8b95116e 0xa5446888a10cf6 0x2bde597886d03de))) (q (q (w 0x26925cac663133d 0x238c4d2c1a90bda 0x24a44748af918fa 0x2bdc46285070cda) (w 0x21b442a829511a2 0x16fc3d14daf965e 0x1ae4039807b0e56 0x173426184d10fc6)) (q (w 0x5f454981150ad2 0x36bc45b834f1006 0x11cc23788390cf2 0x7bc2e182170cee) (w 0x21b45dc87a10662 0x2bdc4628507165e 0x1e8e14a88d110aa 0x3dc18583691c5d)))))) (q (q (q (q (q (w 0xa5446887a305aa 0x45a3d1cb2f10da 0x1e846df87e382fa 0x1e8c18b8b2f10da) (w 0x5f46df48399772 0x41c3be807f023a 0x1e8c18b88390212 0x1e845dc8b2f10da)) (q (w 0x23a23d0c29511a2 0xfe420b86c70c5a 0x234457c853f0612 0x1e8e3d0859f052a) (w 0x143c1708e070dd5 0xa54468867b0cfa 0x249e1e689269073 0xb4c2108e0b0611))) (q (q (w 0x19ec33e86eb0a8e 0x1e842cf829511a2 0x334c6cd8afc95ef 0x372257cc519079e) (w 0x19f441c837d0d9a 0x167c12682490cf2 0x19c6694b2f8f42 0x271c63a843d09fe)) (q (w 0x151c47183f9079a 0x228436686d30dde 0x1e842cf829511a2 0x15044684bb990da) (w 0x36be3d0859f052a 0xbfc4e381c911c5 0x1ad26e4c6e909f2 0xbfc39881c90cd6)))) (q (q (q (w 0x36bc36e86f50dee 0x19e40118bb91b92 0x1e8c45b82170cee 0x170c14a88d106e2) (w 0x2154441886d0aea 0x38f26d7c13503de 0x2ee4471806b0356 0x146a5dcc86d0dde)) (q (w 0x386257cc8a115f2 0x13e41848af703ba 0x1045dc8af90d92 0x4d45978daf0efa) (w 0x23441b887a3116e 0x220c4368575052a 0x343a57bc1ef10aa 0x7bc57b88030692))) (q (q (w 0xc2257bc88306e2 0x1b0c4868af90092 0x5dc2e3871313d6 0x7bc3d083310716) (w 0x353c0894af986e2 0x22dc70f806303fa 0x2bda597c3710f46 0xdc43d188b715f2)) (q (w 0x335a57bc88310aa 0x2cbc4d94af982f2 0x2bdc172831906e2 0x151a57bc8551106) (w 0x1b74374877d00a6 0x73c37782fb1072 0xd7408982f714ca 0xa54468824302fa))))) (q (q (q (q (w 0x20e618987a10b3e 0x59c0c38a3f0ba9 0x19f45954a3f83de 0x167c14a88d10cf2) (w 0x2cbe477867d8f42 0xc4c17b81a11c7d 0xda43d188b7147e 0x7bc4018577165e)) (q (w 0xe546d088ee9773 0x234441c8b2f1772 0x21543d0859f052a 0xe645e6439595ee) (w 0x387c4748db70dee 0x1e8c4d98dd3116e 0x167c14a88d106d2 0x21540be8b2f0f42))) (q (q (w 0xe6657b839510da 0x200c0758dbf05d9 0xe5443682d50732 0x141c48a88ee872b) (w 0x23441ca8399918a 0xe563d0859f052a 0x924477837d0cf9 0x20cc089424d849a)) (q (w 0x93418b87e28cfb 0x28fc33e47a3872a 0xa544688c47116e 0x15dc1ca824d062e) (w 0xe560f787a31006 0x326233ec6cd0a81 0xe54436883381d6 0x23441cc87a31006)))) (q (q (q (w 0xe563d0859f052a 0x1df42cf872b1b45 0x11a42378109020e 0x9343d088ef08e6) (w 0x93614a88d1072a 0xcbc46885a711b5 0x194c47488b70d6e 0x19dc33c88550c92)) (q (w 0x93431f82170cf6 0x339c468429583de 0x330c45b439583de 0xe661268931062a) (w 0x3e4234c0ed0e71 0x954199892b0eda 0xe341c581a1182a 0xcbc665822b11d2))) (q (q (w 0x19ec33686790112 0x93431f82171142 0x754296804905aa 0xe6443683711366) (w 0x345a239c295072a 0x22dc32388e91b32 0x21b44d981d508e6 0xa541ca83710732)) (q (w 0x18fc33d846f0cf2 0x36ac35a4295849a 0x18fc10b86770cf2 0x6844954399849a) (w 0xa541cc888288e7 0x194c6f088e8852b 0x18fc33d86790c92 0x3dc6214399849a)))))))))) (q (q (w 0x19b60f784fb052a 0x18fc10b8315184d 0x41c3be807f049a 0xe6442a82950212) (w 0xa523d0c66d11a2 0x1e863d0886d1916 0xcbc471864d116d 0x363c11881f30386)) (q (w 0x1fc3d08883062e 0x42408388550efa 0xa5433688d10732 0x85c33d82490cf2) (w 0x124c24d0c7e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(3,144296340689158281091032394228289358675972),(4,53330676531260),(5,10805059644),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(25,515044718053547161499015979150),(42,1008923427472842921),(48,999917328266281095),(70,454905898461274129),(80,9445746397715132653728),(81,10133970994),(84,1031425481885687955),(89,1031445275377049801),(97,66498963782546637051805829),(109,10133946418),(110,633896029395852146904122261659),(125,2150158273491163044391430826016772),(143,8302025743298712903840),(147,1031430430157873321),(150,1044947826982289544),(152,8634107674520226177159),(177,1108007568822427798),(199,4021858626415561875464),(200,222108194734179),(201,9445881511201511907504),(202,218259904036963),(203,110512261300374),(217,10773132750418941878276),(218,10773348923201055662084),(219,10773348927599370608644),(229,810742502202318980),(230,1026919682631073957),(231,1026915284316102788),(232,1026919682362613892),(233,1026919682631049348),(236,2150190453584585897409895756611588),(239,463926292795170823),(242,10847144907794660253702),(246,95668787273862),(247,1925216),(248,126455112851590),(249,126455515504774),(265,85771571437601),(267,1925297),(268,454899300049502253),(274,609136020496080757307890466966),(283,1153045214430617760),(285,1769972931565568044),(291,103915929854108),(292,1925205),(294,1925224),(305,1153052362061512877),(309,936859236700815493),(316,9445804952206936891567),(319,3355828239),(321,120960574922953),(334,981897982155816976),(341,144294679032498808326202026140991415001134),(344,32038895664264827462058000),(353,5192928278684144909916849378164881),(379,103366442524836),(384,51682885672982),(399,4094124070),(406,9076897086833086128283),(407,8781695141208057897161),(416,292768064196575261),(425,782403796863485137507091390469),(427,8633945525139679756445),(432,8633927506343123763357),(456,35738154827793),(458,15772336193),(461,468430989316923400),(462,53332488618001),(464,101166278246535),(465,95668787273879),(474,80273342496835),(478,213861857525859),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(485,468429893161033801),(491,11953868503918762827780),(492,11953940561512800755716),(493,11953940565911115702276),(504,954875284611965060),(505,1026932878649892996),(506,1026937276696404100),(507,1026937276964839556),(515,468430992672677895),(517,12027664488512367419398),(518,12027736546106405347334),(519,12027736550504854511622),(529,963883583378350214),(530,1035941177416278150),(531,1035945575462789254),(532,1035945575865442438),(548,427877702889340951),(549,118209849221256),(550,8781695141207319584934),(559,70126147096801536703266948),(560,15053020595190753755202),(562,923326993851793540),(564,119989023840511190087385094),(565,932334193106534532),(568,986377388634980484),(569,11073396756),(570,119860593524899),(580,14942340133497879494722),(614,1144039663100141637),(632,8302034753246343725201),(642,14757800630218742456338),(658,14765695172),(662,4161183766),(671,122060220711062),(674,1013428127551529110),(679,52232909922324),(689,9408852908469007302810),(693,123314344747336099095494722),(697,436895898468458528),(705,26296571781038489540403204),(706,2150173130585465956269840052797468),(715,123160135106716),(718,756684461185761320),(750,1157548814124908680),(759,120960709206197),(761,15436906723),(779,1062977070777794724),(782,1153061708313116883),(792,50581696118806),(795,1071984270166769830),(797,125906229469331),(830,1103503968926580886),(834,1639370194458083372),(838,130307430383788),(840,201218077605934),(849,1144045712428351662),(856,1108003719927357575),(897,74357940935341590908985522),(898,139654822838458),(913,1153061708313116862),(914,963869838073323654),(921,1751936540138848260),(922,436900846605959197),(923,1769950938648330244),(924,1787965337157812228),(925,414377898519330836),(926,1751958533056086060),(927,1823994134176776196),(928,1842008532686258180),(929,959366236768223379),(932,15089760920264280948740),(933,1153061706366836926),(935,3252501),(937,3318037),(938,10219973647878851231810),(939,3318043),(941,3219749),(942,3252517),(944,3350821),(946,3252519),(948,14352044320389790793794),(949,14499618272979467206722),(950,1783483730447679532),(951,1819512527466643500),(952,1842030525603495980),(953,3984965149810598518789),(955,3350833),(956,117268165960611931365933084),(957,3350845),(960,3252549),(961,3318085),(964,3252551),(965,3318087),(967,14794766178158820032578),(968,14942340130748496445506),(969,14610298737421724516418),(970,224307217989731),(971,140202833838287),(972,990910129817288885),(975,3318097),(978,80273342496875),(979,756685010740740136),(980,1026900988382969956),(981,900800198816596040),(982,954843394345042004),(989,1652857348336697348),(990,864771401797632064),(992,139647775719556),(993,963850593599782998),(994,1035908187637710950),(996,9076798001593970114583),(997,657604719426961424),(1001,1013431976714641568),(1002,73752924623199417563578428),(1009,106115221397654),(1011,60480052568102),(1016,1044958822098567304),(1017,1008886589873487968),(1027,56631627014151),(1029,990898033041580186),(1031,60480052568105),(1033,106114214789253),(1034,810728206269186100),(1036,1031441426146426940),(1037,7859218305040592052393),(1039,33551602609416438540681262),(1041,56631627399206),(1043,7859218300092588294291),(1045,127008023060627),(1047,77380624464302782478155950),(1049,5704687645),(1050,9408879931166014644374),(1053,1026937826452086931),(1058,5839003701),(1070,3984965149812410720297),(1081,3837377668281373466660),(1091,905324690909872263),(1092,3837377668281373466665),(1094,127008694149255),(1096,125357748199465),(1098,2150098844208105591415719610859524),(1099,123707407442070),(1100,1031441426616492168),(1101,1044961020786090148),(1102,9408852905719624155286),(1103,53332018872388),(1105,125909182521477),(1106,5838979122),(1108,5839003698),(1144,4362567712),(1145,4362567709),(1146,463922444504809545),(1147,463924093772251215),(1148,59379802611780),(1149,9408893426020367302818),(1150,9408852908468268966048),(1151,108313439240333),(1152,1098984424568430770),(1153,1098984424098644125),(1154,1148536116574019782),(1155,468430990793293846),(1156,463922444504735766),(1157,8117549265122436989068),(1158,8254898198),(1159,51682885394454),(1160,5838979125),(1161,50583374045204),(1162,1148539965200285846),(1163,712771),(1164,5839167558),(1165,1098995421161267333),(1166,101716972797992),(1167,495453140528439366),(1168,140752589668497),(1169,1153045214564942025),(1170,9408852909568585900192),(1171,3837377677628765970468),(1172,1040449725517078678),(1173,3557064724),(1174,9003024534998502449353),(1175,120960574963893),(1177,609136020754357694537387278470),(1178,959367887847833764),(1179,9408852905719019782279),(1180,1026943867390058592),(1181,1112523260997075125),(1182,8633945523490613698722),(1183,954869236693827668),(1184,1153045214430568608),(1185,105007722922016),(1186,9076834030390988882087),(1187,101709120962600),(1188,262470492037476332793191841836),(1189,1148549309102653602),(1190,1098981675520925843),(1191,9445602264933595545769),(1192,7933005284632488460420),(1193,810736454149341236),(1194,6778691661),(1195,70125040170545079710187655),(1196,47834460618772),(1197,8449473578054647619740),(1198,963872030854643752),(1199,1044947826982305928),(1200,74356870952089780981727264),(1201,1053947328648847525),(1202,117111747322013),(1203,810736450055700532),(1204,954851638131720256),(1205,963858837386477632),(1206,8560158546095726952584),(1207,468430992873914404),(1208,88521222914112),(1209,1044936279962443912),(1210,125908377215123),(1211,56631627382820),(1212,46733808001044),(1213,139650796069031),(1214,8523301086745796616327),(1215,9445804950007913750725),(1216,77379886544987041975279776),(1217,9224371956933029240979),(1218,8560158544446727987336),(1219,9445746397714998100125),(1220,106115221397640),(1221,8560158546095726968968),(1222,7416460413525734768776),(1223,1040445326731427912),(1224,67076719288349),(1225,74357940935342691024781490),(1226,110511657238673),(1227,436899746758762513),(1228,4362567728),(1229,12349145111),(1230,1153045214564843713),(1231,8560320698775009566884),(1232,29140413874205),(1233,262468981064678267941168398340),(1234,32040371606481295229919270),(1235,1098995421161226333),(1236,4026966052),(1237,2150183033198643116711202311913476),(1238,57181383041069),(1239,436899746759057425),(1240,1098979476296319037),(1241,4161183782),(1242,3984965149814021595204),(1243,3837377660034230853670),(1244,51682885673030),(1245,436895898602479645),(1246,8412616123095850721344),(1247,9445602264932790042685),(1248,77380034150470326601253037),(1249,77380034159485224383807692),(1250,1148555905367113890),(1251,454914145604223049),(1252,114905475416096),(1253,15905800284),(1254,77380034159485224383545516),(1255,16845873244),(1256,8412616116498780954676),(1257,50581897388052),(1258,9445881511201579065520),(1259,67075914219597),(1260,1026937276696404133),(1261,8634116660276118233255),(1262,1026930671908069381),(1263,436899746289025041),(1264,7121298999747529801761),(1265,495453140528119846),(1266,59379802611732),(1267,486445941139210300),(1268,8633945525140149616802),(1269,6174695484),(1270,50583239688252),(1271,564565040962565720007884816552),(1272,8117414157133615865989),(1273,436895898602676292),(1274,122602056810528),(1275,56630687834153),(1276,3557081110),(1277,47833453740054),(1278,8560320698775009263749),(1279,47833453846550),(1280,6174507059),(1281,50581561843732),(1282,7674624745369370738828),(1283,936835043887792261),(1284,936841641964216462),(1285,46732801359901),(1286,4362510374),(1287,53332622934045),(1288,68916151280405058473836608),(1289,1108007568553975958),(1290,864795044384964763),(1291,110513268007072),(1292,292766963879641105),(1293,864776894657568821),(1294,67626274054214),(1295,73751559406505380170580124),(1296,14765695045),(1297,1144038015243034652),(1298,6308945990),(1299,134154848739524),(1300,47834460299284),(1301,47834460495901),(1302,1153052362061488304),(1303,13825794191),(1304,4058752127208035762198),(1305,5192876272810894574414864539975825),(1306,46734747344916),(1307,67076383842349),(1308,9076811512392852299974),(1309,1040455223679312073),(1310,3837377677628094578708),(1312,495453140528439334),(1313,5192876282482411811793592221188253),(1314,3837386689776091471910),(1315,86321730297992),(1316,9002839869819446362245),(1317,77077654945955001257967776),(1318,9445746396615486808224),(1319,1153045214564835488),(1320,1153045214095073440),(1321,1153045213423599773),(1322,9445746396066401747101),(1323,905329640121565317),(1324,9076870067985174544455),(1325,463926292795433001),(1326,77378373754333815083688096),(1327,463926292795432998),(1328,1076417492459208774),(1329,468430991934144519),(1330,846777897163235461),(1331,126457259827241),(1332,105014636109975),(1333,463918595878494230),(1334,9076843046387410083975),(1335,628931877564583127918799339680),(1336,114362699776169),(1337,77380661366797577248817318),(1338,1022420481855627428),(1339,124806919266468),(1340,8781690634858913120422),(1341,118211795779765),(1342,9408911461862038323366),(1343,1148541614467629206),(1344,9371963921168878846024),(1345,1040457422433992870),(1346,3837283095438514528273),(1347,9445602261633180622909),(1348,4058752127208035786790),(1349,1031425481885761669),(1350,1153052360450637933),(1351,1148541614467727510),(1352,14362534021),(1353,66498779337645890406187165),(1354,77078097870502242115002530),(1355,589329584920792349826102902918),(1356,1040455222471213192),(1357,35738289143825),(1358,46734747541533),(1359,9076870068535266418886),(1360,1098995421160743045),(1361,9445804950009323200717),(1362,77380661402821425928437922),(1363,900805692213436477),(1364,9445881521099733975103),(1365,9445881518899099295766),(1366,9445602261634590810272),(1367,125355601207437),(1368,106115020071048),(1369,117112082825397),(1370,5839003686),(1371,6510329885),(1372,9408893443614701092999),(1373,9408969986663807099036),(1374,4026966036),(1375,4362461201),(1376,1013420430365892744),(1377,17282012711237326575327518455906025508),(1378,8486403092793753395252),(1379,9445881513402145570985),(1380,119989355976491107170304004),(1381,139653279187049),(1382,98966516015165),(1383,1148545463630962895),(1384,7859263343234412232836),(1385,8117526758669507674244),(1386,1026930678283706420),(1387,6308946005),(1388,532509),(1389,4362510365),(1390,454896551270432809),(1391,4949452701287430391396619166228550),(1392,12012994582),(1393,631420150756321103077707219116),(1394,564567155771016743521914978461),(1395,486445941139406884),(1396,6789217026189180969033),(1397,382843355748802580),(1398,1098981675722277045),(1399,1130538760830238870),(1400,9408879921819226218658),(1401,53332488708128),(1402,57181383336013),(1404,436884902143926289),(1405,490942942623146004),(1406,4160929811),(1407,53332421550112),(1408,53332421550148),(1409,554003234286264358),(1410,4362469408),(1411,468430992672604201),(1412,468430992873930793),(1413,1148536116574019785),(1414,981897982156210240),(1415,62870636594536924620849285),(1416,1108007568553951255),(1417,27490542338055),(1418,139652608147660),(1419,68010268644528307246350356),(1420,579420320474669516182225436829),(1421,876604),(1422,53331616145440),(1423,633895424932924320242417828000),(1424,876636),(1425,67076786634811),(1426,1148555359436914878),(1427,6174548027),(1428,6174498845),(1429,9408965508355497582782),(1430,959382182841196677),(1432,414377899123326996),(1433,17614238548355979832402798062946484240),(1434,9371972920116830183506),(1435,262472305868950137102397882384),(1436,262470492148165809933201719312),(1437,1040453574143418569),(1438,58830852235300),(1439,468430990793490473),(1440,3288719382),(1441,27491079413798),(1442,468429892288651341),(1443,6174416941),(1444,1157533419083047045),(1445,468430992672219143),(1446,3837386693622905561120),(1447,486445941273698340),(1448,3837386691975785865248),(1449,12818202662),(1450,9445881511203122577584),(1451,486445941273698372),(1452,468429892825489444),(1453,3837377684776262672452),(1454,1153061707843354814),(1455,9076870067985376272585),(1456,1148544913740849353),(1457,5704917069),(1458,1098999269787607236),(1459,103908211408928),(1460,468429891147505700),(1461,4501446957881608257557),(1462,4021845122763840700453),(1463,108312969494662),(1464,3837377682025805750308),(1465,4362559520),(1466,3837359656632179630088),(1467,3837107435808439205893),(1468,1026940575633997924),(1469,126459138875433),(1470,1040449725718405270),(1471,9408879931166014644392),(1472,436899745617936407),(1473,119687567288493310613225538),(1474,55528894308372),(1475,9408947493956987895931),(1476,58830852235332),(1477,123314344747337198137344066),(1478,9003020034147855515804),(1479,579421832775745762476176982148),(1480,8634058124478226407589),(1481,269902968788186869195566759980),(1482,1031448573777617060),(1483,6174761020),(1484,14905446628855839596585),(1485,981902380337037398),(1486,126457260343401),(1487,9408947493957323702462),(1488,50583642480708),(1489,77078097852481246535712930),(1490,3837377671030823256069),(1491,77380661402830224169296070),(1492,56631627472937),(1493,9445881510651621875888),(1494,477438192128532521),(1495,113261375807631),(1496,8560329699926614810760),(1497,1040449725382860936),(1498,9003038045797384519812),(1499,56631627259945),(1501,454892702778163205),(1502,53332622442525),(1503,9445881514501254799550),(1504,604185469744410229399898144968),(1505,609131486839339345667049275433),(1506,77078245480477032680317118),(1507,53331481591825),(1508,1053948428160475298),(1509,1031430430090764457),(1511,9002880403865561489436),(1512,7822068058931142991945),(1513,1130537659238097060),(1514,9076798001593969074199),(1515,9076838533990616055943),(1516,103910023536708),(1517,869295895300309149),(1518,121501739794500),(1519,968391031363379333),(1520,8560226111637156855941),(1521,35737349496864),(1522,70126110207819738898301060),(1523,74357498236005667501834374),(1524,1044949476249747589),(1525,7248502869),(1526,10133946406),(1527,8523395679379461947524),(1528,247610980104290664207699984388),(1529,8117490733720645378193),(1530,9445881521099733713071),(1531,9408852909568585629841),(1532,631424986976139917557063172270),(1533,3837359659931050475552),(1534,35737282281494),(1535,56628204609558),(1536,1108007568822427783),(1537,1144037465621381325),(1538,1108007568553951303),(1539,1067478469435760772),(1540,12027664488512367419431),(1541,32946918275626545650696196),(1542,2211030262614319319231187575676989),(1543,125354795368513),(1544,468430989384081446),(1545,574473697957081921931403395206),(1546,56629211316271),(1547,56628204453895),(1548,468430992672694351),(1549,896273505820680260),(1550,215511728767022),(1551,1031425481885761700),(1552,7674638256168252850309),(1553,140202431144134),(1554,722988418740655753939327975428),(1556,9408947490108965724358),(1557,67077457584181),(1558,1076486768202145926),(1559,4095654608808867905580),(1560,119859250946199),(1561,53332488675360),(1562,122607224676495),(1563,5172593872878760172899240877768864),(1564,122601385640006),(1565,9408893446911222489250),(1566,3837377677628094857224),(1567,846764701413113949),(1568,9445777926760882086064),(1570,83019436843090),(1572,7785431311700773118084),(1573,609136020496080754009288392838),(1574,73753072138612911082348709),(1575,6510272597),(1576,1031427681110368434),(1577,7859213796492960931987),(1578,9408897950512259334313),(1579,12349341831),(1580,4058752127208774099017),(1581,4058752127208975425609),(1582,53332622934033),(1583,88517196365916),(1584,1098999270056042692),(1585,53332488675408),(1586,959370087072440498),(1587,9003056068993060610221),(1588,53332153073729),(1589,9003074085041173471396),(1590,685850821877394178768682688578),(1591,1108003720128938134),(1592,3837377684775725768740),(1593,9445795942809799827632),(1594,454914145604149268),(1595,50581897322528),(1596,1153045214564786336),(1597,1153061707440644241),(1598,125908377288905),(1599,35737685082148),(1600,1013427027637182621),(1601,6510256195),(1602,9002898420463295701126),(1603,67076786634805),(1604,139652406370436),(1605,10133970997),(1606,1153061707239112879),(1607,74357719601440902302261449),(1608,7674714826158011170952),(1609,139649251876965),(1610,53332488675357),(1611,6510272541),(1612,3557007380),(1613,120960574890117),(1614,8191345278856858321046),(1615,12684107808),(1616,134155117174939),(1617,121502545084448),(1618,9076798001593969025077),(1619,9408884439714182586569),(1620,9408839397120100843670),(1621,73752887617114683532001430),(1622,125906699329705),(1623,1153061709118496990),(1624,1153061707440578750),(1625,122060220784775),(1626,12818202646),(1627,382841706011574301),(1628,46733606690845),(1629,163423802734133856290178482180),(1630,1108003719927685270),(1631,5838782483),(1632,1040449725517054102),(1633,110513268007062),(1634,810740302977540228),(1635,35738289086496),(1636,71637415128354257066598598),(1638,134154714497229),(1639,7674606730970861240456),(1640,1148544913002610895),(1641,19949194611137382822494212),(1642,53332622934081),(1643,292768063391268881),(1644,51682885287958),(1645,123709353992388),(1646,1108007568553951367),(1647,9003056070092773687460),(1648,53330676531248),(1649,6510092336),(1650,4949482416688578056024804088381572),(1651,6510272577),(1652,1058472920320081992),(1653,122060220457095),(1654,1153061707239252158),(1655,7563957791726800871560),(1656,138003609215111),(1657,125908847075529),(1658,981901280825409620),(1659,292766964349378577),(1660,17614360195767043513140630773060124676),(1661,118209647952019),(1662,9445881507354093740240),(1663,134155184283795),(1664,10773348927599706152964),(1665,831924723608170158329017245737),(1666,60755828229068605277044768),(1667,1031442526463713481),(1668,1062977070777794597),(1669,1049465172316979241),(1670,8560329696078257004680),(1672,7933032307332180639879),(1673,47834460635158),(1674,9408911461862038323398),(1675,589329584920792348176835461254),(1676,1148545463832068262),(1677,604186074354943536044875022504),(1678,15089819494550180372486),(1679,53332018757692),(1680,51682885484566),(1681,53332622835729),(1682,53332622778385),(1683,1008928926910300366),(1684,50581092057133),(1685,47834259144711),(1686,12027736547755672788998),(1687,55617081739906142700634246),(1688,118209849327763),(1689,4362584093),(1690,53332622712861),(1691,35738288914461),(1692,14647106643978392584196),(1693,1040457422434017446),(1694,53332622876701),(1695,1013406682913554568),(1696,1148544913942175945),(1697,1098994319904645284),(1698,2398355985748044619813),(1699,122060220211335),(1700,125908511531209),(1701,123708011643016),(1702,53331213131793),(1704,252563344724350999821138575364),(1705,1067469673342738564),(1706,631423777755100336306609701014),(1707,9445746381771073061040),(1708,7121271967703197057160),(1709,13429779179795774930988),(1710,495452590436589606),(1711,1013428127954018461),(1712,139652338819167),(1713,702640713217318928),(1714,1144031959606591520),(1715,141302278135904),(1716,454907547729051716),(1717,124809335447748),(1718,53332622811168),(1719,17614238560735380151456110419145769004),(1720,252559716987521837668862312452),(1721,1144037465621504206),(1722,1144037465621504199),(1723,262463237744553761983627837444),(1724,8412679160296561352741),(1725,2150158272886700134584118252052486),(1726,21763099804354644795244548),(1727,2028404386586195586886435954900998),(1728,1008926177124515936),(1729,262470492037476332790507159556),(1730,3837359664329499680836),(1731,77378373754336014173970577),(1732,495453140527923222),(1733,454892702778335252),(1734,2495006284217980488453061087707180),(1735,8560118009301034123397),(1736,1153045214430625985),(1737,122060220399751),(1738,1144013267573112852),(1739,2150158270771006118245676999983148),(1740,8560329705974398263431),(1741,19949194611138482535448580),(1742,119687567288493311217205314),(1743,1067465272343003277),(1746,17614096571487847391846150224063021060),(1747,53332622876737),(1748,9076870067985173766183),(1750,12013199425),(1752,105015709794357),(1753,9076870067985174806567),(1754,2150187984958800258232302042628102),(1756,6789217026189516513353),(1757,53332018872340),(1758,12818505781),(1760,57181517570055),(1761,14965989461),(1762,3837251556495415607313),(1763,9076870067985376362662),(1765,73753182900152593737392292),(1766,117111143178419),(1767,959370087072440480),(1768,9076870068535266394247),(1769,56629010014249),(1770,6308945958),(1771,9076901588234025877654),(1772,1058473470075936871),(1773,1058471820809281705),(1774,109408320004134),(1775,9445881521099197178046),(1777,5838905382),(1778,468429893160902701),(1779,32989308690468),(1780,51682885648403),(1781,35738289086512),(1782,1044949476249747601),(1783,8707908163813708046500),(1784,212949263467218831024366600196),(1785,2150158270771006118245676865765422),(1786,4161232934),(1787,56631157776457),(1788,6107603012),(1789,55531444805705),(1790,1643872141999194156),(1791,2150098845719447346883892655210500),(1792,3837377666631099293704),(1793,3837377684775725506565),(1794,2150098843603384418182525842767876),(1796,463922444504473622),(1798,7248535643),(1799,7248240693),(1800,108307734503444),(1801,15089756444154457636868),(1802,262474118076930293647676858374),(1803,468426593351049284),(1805,292768064666312721),(1806,67076048461901),(1808,544755279439118145865691299972),(1809,120960574365829),(1810,1040453574143418518),(1811,468430992672546863),(1812,10133946421),(1813,292768064666509353),(1816,56629211340841),(1817,67076719550524),(1818,17614238560735380151424580822902341649),(1820,106115020095638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23a4327865319d1 0x18fc12488c51bb2 0x42c08c4295849a 0x25f411881d30022) (w 0x85c12180891bb6 0x93431f8dd911d2 0xe544418055062e 0xa5442a81ef0b86)) (q (w 0x23ba0f7c249118a 0xa5442a81ef18aa 0x9244628dd911d2 0x112a0f7c24d0c7e) (w 0x18545b7820f0422 0x193447186ed0c26 0x36641978d17116e 0x23a414a885503de))) (q (q (w 0x18fc12488c51bb2 0x11bc33b867b049a 0x13410441ef8cf2 0x82a10bc40d008e) (w 0xbc10542438356 0xf4c5ad85188493 0xa566968530849b 0x1c421cac56f172d)) (q (w 0x164458643998d06 0x12943b4446f8b12 0x19de02682068cdb 0x356a33cc5a71099) (w 0x1da44a487b10dfa 0x1bf4388467b8ade 0xe6c68082068efb 0x1cfc6a8875f03ba)))) (q (q (q (w 0x81c68082088f43 0xa42188bf08f47 0xcfc0d782f29007 0xe661a383989073) (w 0x197442ac4ef089d 0xc4c1ae8ae490db 0x252419b867a9107 0xcdc3be48a18ade)) (q (w 0x2fc40178206916f 0x231640183ff03ba 0x23461e783fb1b05 0x220a124c0290491) (w 0x236e3fe888382fa 0x82a471c02516ed 0x21ea474c0250056 0x2cdc22048ef8bc6))) (q (q (w 0x1b2a4bec3fb1263 0x346251fc6750ce6 0xa8c3b64ae58cba 0x68c19f82f295ef) (w 0x13bc331844e965f 0x2f605e8d7c96b7 0x195c34985f11a29 0xffc3c8819096ef)) (q (w 0x10141de4bb987f6 0x2ee41ec89ab0efe 0xef623f870b0d96 0x2ee62bf856f0f25) (w 0x81a57bc2a915ed 0x1db457b82751afa 0x379a5e6c0030e72 0xcf438a4c278676))))) (q (q (q (q (w 0x21b443f433d8dfa 0x822621c87b10ea 0x1db205ec003017a 0x24aa623c20503ae) (w 0x1db262ac0ed034e 0xc8c3654ccb84ee 0xc8409d43238612 0x2bdc16d831f0612)) (q (w 0x1e840ee8d7d016a 0x2fc422d84831aa2 0x2d600187390a2e 0xc2409dc6c30e1d) (w 0x116e18982f68643 0x23423d0cd2d0b99 0x3472674c3c90802 0x33a423085350202))) (q (q (w 0x16ac07284fb0792 0x11c33b4d018b5a 0x331233bc1010a6a 0x40429a4cc58072) (w 0x343e03182088203 0x14d206ac0fd01a9 0x7746a84d2d81fa 0x16b46808535061a)) (q (w 0x39416a84fb0206 0x356e3498dde9a9f 0xf6431781f9087d 0x31e26bec7850f2a) (w 0x1fbc43d887512e2 0x17c43498dc69b43 0xa8433d4da38de6 0x55c1c7467b8afe)))) (q (q (q (w 0x19ee33d8dab8712 0x1b2c34281950f65 0x12a43a08d7c8f67 0x14d407d80fd0942) (w 0x15fc38583bd0d96 0x1474495854f05da 0x34ac51f8c550a36 0x18ba07dc4fb05aa)) (q (w 0x16b45dc43bd83ba 0x39439c8a3f1afb 0x13ec16a8d2b01f6 0x14626d7cc550006) (w 0xc07d8daf1a9e 0x34ac51f8c5515ae 0x26ca07dc4fb05aa 0x1dbc0eb89b704ee))) (q (q (w 0x39419d834d0e7e 0x3ec0d4892b05d6 0xb5462a8a3f1a56 0x40207dc00309f6) (w 0x1e0c3af41018802 0x12421f87a307b2 0x129425085350086 0x12429a4d4f8002)) (q (w 0x1d7c20080670f46 0x46a787911356 0x16ac2d68d831a9f 0xb744688db49b5f) (w 0x2ad4454853503ba 0x234627d81030b5a 0x239c4708da311d9 0x76c0ee88d11b6f)))))) (q (q (q (q (q (w 0x11fc2a78ab503aa 0x234627d851b0a3a 0x2bf26dfc6570c25 0xa41034afd81fa) (w 0x371e65f8741005e 0x219c4378da310d1 0xb46748d509b93 0x62c61b83ac9bb3)) (q (w 0x1e8a6edc1ef0626 0x379e0ed8de1808e 0x4140ed8de10a69 0x36fa3adc75b0e6e) (w 0x7bc47d4dbf8be2 0x93e0f7824e91f7 0x27324c0c1ef1301 0x7bc1b049cd83de))) (q (q (w 0x27a60f789e886c3 0x270a1abc1ef06ad 0x7bc4b149c383de 0x28ce0f78a3292c7) (w 0xb0a00ac1ef0029 0x7bc00d42c383de 0x7e0f7801e8037 0x2a5255cc1ef1571)) (q (w 0x7bc5e04a9583de 0x2e8e0f78ba29783 0x30da58cc1ef1631 0x7bc5e44c3783de) (w 0x292e0f78a4a9793 0x2e3a61dc1ef1875 0x7bc0984b8f83de 0x3760f780dc8263)))) (q (q (q (w 0x2e4249ec1ef1279 0x7bc5714b9183de 0x290e0f78a4295c7 0xac20f7c1ef13b5) (w 0x1d745a08af704a6 0x19dc6f3821705b6 0x1e1c6ec8ce91a56 0x1d6e01684fb0eb6)) (q (w 0x3ba191c2db0645 0x20c24edccbf11c6 0x66c416883d1b46 0x37866d1887e9bb3) (w 0x235a6f3c87d110a 0x382e46a8e079b46 0x376c1d8828f13d1 0x386639683130316))) (q (q (w 0x38b63968e1f8e46 0x1cbc1d64e2f9c16 0x2014189818b06ba 0x38be6ec8e2f11ba) (w 0x7541b48de71b92 0x36bc0718cbf15fa 0x313c016859f0006 0x38de27d8ad701f6)) (q (w 0xc4c16986ef1361 0x28fc47088810e2a 0x26c6337867510d6 0x754717c3691c5d) (w 0x1d6c0718cbf15fa 0x16ac2d6859f0006 0x26c471b83c91886 0x14d41fc851715ae))))) (q (q (q (q (w 0x313c1e384fb0206 0x7546e44c4381f6 0x26c43ad8c43197e 0x40c2d685ab0a6a) (w 0x3ec56b84fb0a2e 0x38bc57e475b8006 0x2c8e37e8b229887 0x944748d030881)) (q (w 0x37246218de69a07 0x2c8c3b78d0301de 0x7540ed81d71b6a 0x1d3c0ca879b13b6) (w 0x15fc5dc84890ed2 0x40c2d685350b02 0x313c2cf800301f6 0x13ec3ad85190a96))) (q (q (w 0x240c400479b95ae 0x276e16986ef0b02 0x21ac51f88e11102 0x13ec3ad85190f36) (w 0xa7c102475b81f6 0x62c3fd479b8342 0x30dc70f4c4382fa 0x379e3968c431a07)) (q (w 0x55c0af80b50179 0x29ac29a84790906 0x13ec0818daf061e 0xc4718cd315ae) (w 0x77465f8a6301f6 0x238c66985810a32 0x13ec0ee8cbf14c6 0x2d63ad800301f6)))) (q (q (q (w 0x238444089db1361 0x13ec05a886b147e 0x7746f040b581f6 0x16b42308dc703aa) (w 0x15fc6a7887d110a 0x153c28e88810a36 0xc56b80fb016a 0x15d4489415f89f6)) (q (w 0x3540ad8afc8907 0x23146da40d585ba 0x2b5c27d8d4f19d2 0x23b20adc00301f6) (w 0x3540ad88d91bce 0x2f3c08185ad0a6a 0x167c18988db0dde 0x153c28e848302be))) (q (q (w 0x15a451481f515ae 0x2d427d851b0afe 0x56e00a881481ab 0x21944b3892510dd) (w 0x120c28d856901aa 0x2b5c2cf80fb09f6 0x240a05ac15f016a 0xc2c140d58dde)) (q (w 0x19ec1538daa82bf 0x81431281908a9f 0x1c2c5cc81b70d96 0x1d742a78337068e) (w 0x14d42528bb90f22 0x13ec6698d9b019e 0x152c05a800301f6 0x22820c8c57f15ae))))))) (q (q (q (q (q (q (w 0x23a415082a70b5a 0x189656c80b48a9f 0xdc455a8afd1975 0x3ec27d8519005a) (w 0x19ee31280b50006 0x2d40c881db1569 0x15fc2a7867b0c4a 0x2d40018ad70cf6)) (q (w 0x261c5fb8e208323 0x20040e381c902fe 0x160419882ff0e52 0x2c6c16986ef0ad2) (w 0x238446c88ed1642 0x13ec0c8886b147e 0x313c56b859f01f6 0x153e1b7876e8323))) (q (q (w 0x2b5c001819111a1 0x1a4c68a40b5816a 0x27444b38c788323 0x19ee39e87788c4b) (w 0x189642c872f0c49 0x32fc0ee85ab1b69 0x271c57a8003000a 0x2b5c25284fb016a)) (q (w 0x69466582088eb7 0x19dc02382db061e 0x334c3a78d2b03b6 0x160c29a875b01de) (w 0x13ec28d851907aa 0x1d6e05a800301f6 0x2da23bcc3751291 0x36d41e68779034a)))) (q (q (q (w 0x14d40eb81dd094a 0x1407e8cbf15fa 0x2d457a800309f6 0x35f2450cad70a96) (w 0x13ec33b88c58e72 0x1d6c4508ad70006 0x2312468c0b507aa 0x1d6c4508ad70006)) (q (w 0x1de2462c0b507aa 0x14d418784a506ee 0x694462810503b6 0x2bd400184fb11a2) (w 0x2b5c3ad854b016a 0xc3bc88a4918b 0x75c2d680b515ea 0x1a0c3638cd311c6))) (q (q (w 0x3ec30486070cee 0x228456b854b0006 0x13ec462851d0eb6 0x19b43a648d1816a) (w 0xac2c180ef0a6a 0x2284462851d11a2 0x2b5c27d875b0a96 0x2d457a800301f6)) (q (w 0x19b65e68c4681f7 0x1ce42fb86831646 0x1ce433645f78006 0xd4438a466d8006) (w 0xcf4302866d0d7e 0x1e4a19ec6770bee 0x2b5c57a86011c1a 0x3a419e80030e72))))) (q (q (q (q (w 0x271c28c8a3501c6 0x2d427d80fb0b02 0x19b62c087168bef 0x4e405e82770641) (w 0x1284255866d026e 0x1ce43b681d70bee 0x2c8c0d28ad70006 0x3a419e86010bf6)) (q (w 0x14644e38a3501c6 0x2d407d858109f6 0x2f409d8d2a817b 0x38c074833d0c02) (w 0x160451a89c70a32 0x2f605a84fb01f6 0x2004277817f162d 0x15d42c088b511b2))) (q (q (w 0x2e2459083cd0a2e 0x2b5c2cf84fb017a 0x6c3e240b5816a 0x27a205ec015003e) (w 0x30dc71640fb8d36 0x292a09bc809109a 0xb5469541399052 0x22e219ecd1d0643)) (q (w 0x13ec50b84ab938e 0x17de05a8857062e 0x2d4426818b026d 0x2b8c34d81f28bf7) (w 0x1044c2898d139a 0x22bc3a080890cd2 0x17d457a89c708c2 0xeaa020c2cb0006)))) (q (q (q (w 0x38c02040fb81f6 0x13ec0c58c4301d2 0x2d448e872b0bf6 0x644e387aa8083) (w 0x340c38ac01d0026 0x1cac0208139142e 0x2d448e85fb09f6 0x4e61ad88fa8083)) (q (w 0xeb23adc3b10766 0xacc15f89e911f6 0x104489475b8eb6 0x146c19e84608083) (w 0x2d427d883f15ea 0x28ac62148a18006 0x23ea462c5a712ce 0x23461d883b306be))) (q (q (w 0x20a439588db8596 0x244c07587fb130b 0x189428c49b190ca 0x271c3fa462589f6) (w 0x13ec521862501d6 0xdec165872d0bea 0x13ec16583b10e2a 0x244c50b89b10e5a)) (q (w 0x22842d3859f118a 0x16b42d5859f0082 0x10445083170b4e 0x16ac2d685a70b3e) (w 0x23740c585f68083 0x1fc2020c5a70082 0xf1c2fbc0890cd2 0x21ec4e3851910ea)))))) (q (q (q (q (q (w 0x10405a884109f6 0x1a6c1ab40418b4e 0x7c00d815a8c4b 0x24742d385fa8e2b) (w 0x211a2fdc0b50b3e 0x169c680884d18f2 0x5f4001859f0e56 0x17ec41f80eb0fd6)) (q (w 0x13ec42b851b0a32 0x307c41645fb816a 0x340a450c19d0332 0x1f52462c72d0316) (w 0x29dc1988519078e 0x23540e086ef024e 0x228446284fb0b4e 0x310a462c59f062e))) (q (q (w 0x276e4b389b181d6 0x8a4563807503e5 0x6f43448a298462 0x219c406866511f6) (w 0xdec165872b062e 0x1a243328a289457 0xd5c47d87fd037a 0xdec165872b062e)) (q (w 0x20b433282289453 0x3ac51481990336 0x276c1d983b11456 0xc5c39582cb0b4e) (w 0x231602085fb118a 0x226e33281bd1135 0x276e0e08b1f13d1 0x1f5653b83310fa9)))) (q (q (q (w 0x28a60e086ef024e 0x22e45148d0110dd 0x169c46e818b142e 0x23144728519078e) (w 0xc5c001804109f6 0xbda2fdc9130bf6 0x24740e086ef0faa 0x1b8c34d871c8fab)) (q (w 0x256c17e83610dba 0x23160e086ef195a 0xcec3b683771221 0xc8469487391afe) (w 0x1f5442c80e505aa 0x13ec28c83c7005a 0x21f405a884110e2 0x2312020c5fb0082))) (q (q (w 0x10448945fb9022 0x5400f87a68083 0x2046366893a8fab 0x1b8c16f894b0e4d) (w 0xcf627d833c918b 0xbaa49dc3430e2d 0x1a4c4e1494b8d86 0x2bf470985349453)) (q (w 0x11841b88103156a 0x28fe2d685ab1457 0x146401680030082 0x22a2489c91309f6) (w 0x1044898e1d0d86 0x244e32d8cde8083 0xbac6bf82530711 0xccc19f876e9487))))) (q (q (q (q (w 0x2b8e1a487ea94c7 0x1c4a58bc17f142d 0x2245604b1f9296 0x62427a8cce9583) (w 0x2f36347872296d3 0x4725e7c84510dd 0x19a46394c1f810a 0x4de09b8840988f)) (q (w 0x202c1ae872d01b9 0x2afc1a3876e98e7 0x32ee2bf84890716 0x1f74665c8a905b6) (w 0x59c4b8817b06e2 0x1fec18a8984999f 0x32ee0b68cba930b 0xb6c65d8c1f0fb9))) (q (q (w 0x261443d83711152 0xc5400187fb199e 0x1042c080b5109a 0x2fdc3e649858b4e) (w 0xdc445482db1976 0x307e05a85690b3e 0x5fc60f8947026d 0x16042cf80b50fd6)) (q (w 0x307e19b838a826f 0x1fbc3e383711995 0x59c0c5817f0312 0x7044894ccb8b02) (w 0x1ca447749138dde 0x23be2b4831518e6 0xf3c4ac802512f9 0x344c020857f0a96)))) (q (q (q (w 0x25f45fb87d692fb 0x22a451f82db1976 0x13ec50b88ef06e2 0x169c09b83150206) (w 0x167c2b4857f1996 0x23be0208003130a 0x1fd23adc72d0eb5 0x32ec3e3897d09e2)) (q (w 0xdc44548a3f05b6 0x23bc3f4875b0fde 0x40c09b83151996 0x167c27d85810afe) (w 0xc2d380410ad2 0x1cb446d4137930a 0x25f416d8cba89e3 0x129451583711152))) (q (q (w 0x15d42a584fb0a6a 0x23be08180410afe 0x5fc4bec7290bc5 0x15d42c088650fda) (w 0x4dc02085690b3e 0xddc1a68778826f 0x118419e8911157a 0xadc160824e8ef3)) (q (w 0x28ae3ac81b4930b 0x28fe0c5817f0fdd 0xc2a585ad0ef1 0x4dc02087798afe) (w 0xd7439780dc826f 0x37618b817f1016 0x3743bcc77910dd 0x2d442b8569110a)))))))) (q (q (q (q (q (q (q (w 0x1604402857511ba 0x22e206ec1370082 0x215c18a8a1711de 0x2014453817f016a) (w 0x1042ba88dd0b02 0x1043bc80dd026e 0x247a020cad7026e 0x1a6c35c40dd8d1e)) (q (w 0x1de637d8552826f 0xc22477c4c30881 0xa7c4a14c7384ea 0x5fc0c487c69287) (w 0x1f5600d87d49977 0x792665c5771009 0x32fc57e8ccf84fa 0x199c49e823099bf))) (q (q (w 0x369249ec1c11796 0x17b41264ce9879e 0x340612d82ea849b 0x1e4a681c4dd0bc9) (w 0x5fc0cb4d4f8eca 0x11ee23d84389afb 0x2e265c48c5111c1 0x239c1e6891311c1)) (q (w 0x214c339867118b2 0x31461e380b50082 0x2e246288b171169 0x15d4198880111b2) (w 0x19bc38787110b02 0xb4c43580b510a6 0x19cc27d86750d96 0x214c43583150082)))) (q (q (q (w 0x321a05ac041016a 0x2d433984fb0cea 0x1a5c31a40418082 0x1a5e0bc89de816b) (w 0x1c8a5c4c5a719a9 0x3ee39582cb01f6 0x224560866912ad 0x314662f811c92af)) (q (w 0xbda62fcd530c29 0x1346a84d5386c2 0x369636e82fc9aa3 0x7a6d5c1e10c55) (w 0x306a6d7c5890b22 0xf7c30b4c1b8986 0x167c6574dc78d0e 0x116425784289bc3))) (q (q (w 0x1a742114de788aa 0x70c1f386169c1b 0x1b6430c4e138cce 0x12946a84e1f8d9a) (w 0x13ec29a8301061a 0x36743d089b8894b 0x26e61b58d968f43 0x8b46a8c28903e5)) (q (w 0x7541864d978462 0x15fc2b789489c43 0x37f66fe86849c5b 0x17da717cb291291) (w 0x38de2778ac11302 0x17a214ac2950b99 0x139435e4e3b89d2 0x13c60c284f09c7b))))) (q (q (q (q (w 0x38fe0be83570765 0x8a23b2c7651b39 0xeca720c1990336 0x1c2c28d4e4382ce) (w 0x236e0be88da8e17 0x391620484051b05 0x14d26bbc1e31aed 0xdac2a744098812)) (q (w 0x102608284088a9f 0x391e25a84af0bc9 0x2a52542c4d11509 0x34943e846a98d52) (w 0x33a61db8ce89c93 0x18e2725c6950c6d 0x1a3c35a4e4d80b6 0x213432788d49c9f))) (q (q (w 0x324e64988e49ca3 0x25ce40e808912e5 0x20fa729c69f0c69 0x325272ac8670c9e) (w 0xc5c4b94e578aee 0x14bc6b08ad69cb3 0x11ce075847295af 0x7c00a801b0f55)) (q (w 0x392e2098e4a9cb7 0x1bcc12781ef1ca5 0x1a4c34a8b149ca7 0x1b3c09485669cbb) (w 0x1a546474e5f8da6 0x398626c8714991f 0x31aa5a7c645169d 0x13242e94c6b8cae)))) (q (q (q (w 0x399639f8a629cc7 0x822733c1a305d5 0x12646cf4e6980ce 0x32a62dc8ca89b3f) (w 0x371a5afc6f716bd 0x19747254dc78cc6 0x31ee3948c7a9c97 0x2c5a40dc3131035)) (q (w 0x2145b44b17862a 0x323e32e8c8e96d3 0x334a4d1c3bb1345 0xedc5f84cd38006) (w 0xe6e324839a97e3 0x200a6cdc0031b35 0xc4449e48038772 0x1d6e188875a927b))) (q (q (w 0x81246dc31711b5 0xedc4d54e6b8c9e 0x26ae1dc8db4876f 0x3ea6dac72d1bb5) (w 0x1b7446240fb8622 0x36963668da4918b 0x30426edc3b91c89 0xc444ed4c1183c2)) (q (w 0x337e0028cde93b7 0x12922fdc3150bf5 0x190c62d44a5922e 0x200e0238802922f) (w 0x1472462c19d1189 0x1dc22b4c5b879a 0x138c26b80149c8b 0x39b61488da289c7)))))) (q (q (q (q (q (w 0x1ffa737c07b0229 0x56a738c86901d6 0x16dc2d88ab9003e 0x23fe47f814c82b7) (w 0x2142739c891108d 0x39d65bd884f0c82 0x39de426864911ad 0x2244739864d109d)) (q (w 0x215c32488ea9ce7 0x110c24583f09cf3 0x39ee0ea8ab48887 0x17c463582651a35) (w 0x26144e08e529cfb 0x239432088ea9ca7 0x219c32088689cff 0x24e649c88d69d03))) (q (q (w 0x20c2741c3311351 0x22ca742c82d0c82 0x237a743c64d0c82 0x3a1e74388b10c8e) (w 0x67c41e869314f9 0x541e24a7d8336 0x1032744c01b003e 0x6c444a4e8b8f16)) (q (w 0x267a41cc83905e6 0x31a32cc5f10cb2 0x9a40e948958962 0x93a6c7c2291b1e) (w 0x17c46e5428b8516 0x17c40e189fc9b97 0xce41a5876e9d1b 0x3a4624583f29d1f)))) (q (q (q (w 0x14da749c2d705d9 0x3a56082830d009a 0xefa74bc3f90879 0xfa423a801b003e) (w 0x68c0034e9987de 0x1e00182d50352 0x388274dc983003d 0x119c2de4e2185aa)) (q (w 0xdc0604e9d88c6 0x14042994e9f8076 0x1ccc3a680f09d43 0x3a960128ea38006) (w 0x2c4a6f4c5031bd1 0x28844444b13820a 0x384073873e9443 0xb5456e4ea79d1e))) (q (q (w 0x1b6c36e89ee9d53 0x2eee0738bba93df 0x3a54755c3771c29 0x3abe16a8bfe9d5b) (w 0x2d5a72cce591011 0x12d42114eb1878e 0x67c53e863d0cba 0x2632759c0190336)) (q (w 0xeaa75ac3170112 0x39f275bc2cb062e 0x40c7044e7d8cae 0x38241ff88469c13) (w 0x291275cc1030a6e 0xa441be4a4583ba 0x8f4120837e9d77 0x11d428486ea9d7b))))) (q (q (q (q (w 0xdf275fc19d033e 0x21721bec23d0482 0x16c4657485d878e 0x6ac1e886069d83) (w 0x140447a4ec38ca2 0x3b1e1bd8bbe9d8b 0x378a764c4e90bbd 0x62c47e4de383ba)) (q (w 0x3b1e3508ec691fb 0xf0a687c29f1a1d 0x1b245354ecb88ea 0x2692766c1031152) (w 0x62c71b49a583ba 0x2e6433b873e9c6f 0x1b2416b82d9005a 0x2cf456e888905e6))) (q (q (w 0x269216bc64f0352 0x175216cc1a9167a 0x20122bdc4cb0af6 0x5ac3f74ecf82d6) (w 0x3b4e4e486b89da3 0x1fb215ec2bd049d 0x167c5074ed582d6 0xce0568032941f)) (q (w 0x14c2056cc950fdd 0x3a8a1dcc3b90776 0x3b662d38ed79bd2 0x240276dc08708a1) (w 0x39c00349019b9a 0xc4c6e74dcd81c2 0x3b7603981129b9f 0x14c4299804b1355)))) (q (q (q (w 0x66c75a881c9357 0x22433384589dbf 0x3f469c4ee187c6 0x19c448b88e69a73) (w 0xdbc1b58e149dc7 0x3072772c52d061a 0x297c60ec76b0502 0x34b2771cee3122e)) (q (w 0x37047518d2d8a06 0x34b439b4ee787fe 0x10fc014806f0e8e 0xc1ff8dc10872) (w 0x1d1e36f863c80df 0xe3a26dc4db1a19 0x1e2c3b340b98172 0x3436326887c8ecf))) (q (q (w 0x34b6247848b0c25 0x3ba643f864110f9 0x3bae43e864d10e9 0x3bb643f864710e9) (w 0x3bbe47586471171 0x3bc6434864710bd 0xe240a981571211 0x34e460b4ef3871e)) (q (w 0xdac2a7876d0e7e 0x3bde2cf8a249deb 0x3be626c84e50029 0x1a3c3138ef70e45) (w 0x28c4183862e8c4f 0x18d402f84229def 0x3347514efb8c66 0x3bfe03188ee9dfb))))))) (q (q (q (q (q (q (w 0x3c066c58ea715b9 0x6c411d833305d5 0x8640f28d710ec6 0x26cc57e830b020a) (w 0x156c2ca476385aa 0x3c162da853c9e07 0x15a42ba80b31185 0x6a459e4f079642)) (q (w 0x198431c48e191c2 0x20408c4b3d882e 0x3c2e32486289e13 0x2202786c5070a79) (w 0x2862787c86b1856 0x19c46ae4a1982f2 0x1a5454f4d5d8ce6 0x2a7e369853c8d2b))) (q (q (w 0x812788cbe9077d 0x75c7024f13804e 0x3c5633f8c2a9c0b 0x1e4c5dc85711d45) (w 0x1a1278bc0030e72 0x1b142984f198902 0x7b278dcc190942 0x3c7631a863300be)) (q (w 0x1baa52ec29114b9 0x221278fc19d033e 0x104429e4f2191e2 0x3c961e68b569e47) (w 0x346a793c4b70d71 0x3c8a68dc61504ce 0x16cc0504f238b66 0xefc5c7886c8143)))) (q (q (q (w 0x6c00f8015017a 0x212c32788ca9e53 0x14f4372863c9e57 0x1b9429e4f2d8dee) (w 0x12bc00d84249e5f 0x3cce27487149e63 0x3c1254fc6cd153d 0x1b5c5774f058dea)) (q (w 0x150c2ae85be95df 0x1aac3904f358a7e 0x199c30b46ab8e4e 0x107468a466787c6) (w 0xb1c0644f378d3a 0xdc1154f3989e6 0x166279dc1c30c32 0x1bc429285290aae))) (q (q (w 0x2ddc02f8da29e7b 0x3d062c685229e7f 0xd347334f439d32 0x1b543748ccc9ccf) (w 0x72453b89fc9e8b 0x3d2633f87169e8f 0x2ce27a5c56d08c1 0x2c9c6f942a5854a)) (q (w 0x1ba429e4b3993da 0xf0c29e4df38dba 0x31ec3e04f4d8782 0x1eb42ba87f31e9f) (w 0x1eb27a8c5690bde 0x3d4e2b485750f32 0x227aac8f30f79 0x3d661988f5786e2))))) (q (q (q (q (w 0x10443c4f5b8f7a 0x6141ab83ac9ebb 0x1b0c78a86169ebf 0xd0c17982ed0342) (w 0x66c0cf86389e2b 0x3d8641286f7082e 0x3d8e2dd85b90e29 0x1ac47884f6596fe)) (q (w 0x105c37b882b089e 0x3c462c484748d63 0x1db2720c2cb1c81 0xc8c11d4f678f12) (w 0x102e20589a30f0e 0x6945a782570409 0xc3416d823a969f 0x102c3488b4b0f72))) (q (q (w 0x34c6f8440b8082 0xe6c1878309008e 0x3da60ee8c111c4e 0x20dc40b8f6b8816) (w 0x208c5d485ed0082 0x29e27b6c80f03ba 0x3c4253cc19f0336 0x29f44184f118b22)) (q (w 0x3dc6379883c9edf 0xd0c40686f105fd 0x1eb40cc819d0662 0x3dce00c801d0026) (w 0x1be439383690891 0x27ac38985310a6a 0x1f04379863d07f2 0x20c40098019003a)))) (q (q (q (w 0x14c2224c19b033e 0x11ea7bac5010a96 0x197c404447b88fe 0x20dc40b87911732) (w 0x20343788ade88ff 0x20a416b85c70b96 0x197c35c87290f4e 0x11fc3be867f1bb2)) (q (w 0x1eb41c4838b053e 0x11ec2b480411ee6 0x18f41fc8f75102e 0x67c41887c10de6) (w 0x7400c863f0336 0x54c29b42d78026 0xdb423f838f02ae 0x11247ba847b05ae))) (q (q (w 0x18f41fc84b5095e 0x67c0cd87c10de6 0x7400c8f731062 0x127431f80410026) (w 0x743de8f6f0f56 0x18f216bc0190026 0x209416b84231ee2 0x64418819f0336)) (q (w 0x1bfc666847485af 0x2fe21b6c5070d9e 0xdb400488290b6a 0x92c12287c11ee6) (w 0x7400987ad0f7a 0x743de83710032 0x1ef21b6c0190026 0x7400c801306e2)))))) (q (q (q (q (q (w 0x5fc788897c8893 0x369c41485b50b97 0x8256fca79083a 0x4c00e8adf1a66) (w 0x2d8c23f4adf8032 0x16a4593838d0baa 0x11fe2ba81710b46 0x172e69b85cb0fd1)) (q (w 0x13ac23a86ff17f1 0x1fa43e58f110bc2 0x172c0b3816902da 0x2b7c2cf847f1052) (w 0x10741b684490f82 0x91416b86f714f2 0x4c41887bd0496 0x9167b7801d0032))) (q (q (w 0x179c2f1848d08e9 0x914349883c85af 0x197453e42459062 0x916122883106db) (w 0x1c5a224c65d1ec1 0x20a223fc5250ad2 0x32fc3cb8ddb0ada 0x1b840ee8ebf0c5a)) (q (w 0x2034378892f0db6 0x19a43d381ab0352 0xf1c1ee85ed0c0e 0x15a467985250f52) (w 0x743888713090a 0x18fc41b80190026 0x6445487bc8b97 0x1b0c56fc013003a)))) (q (q (q (w 0x1eb47b985cb17f3 0x1ef4122863f0082 0x172e00c8013003a 0x14942b48bf90e25) (w 0x643de85131ee6 0x5325fcc013003a 0x3d2c4144f618b1e 0x2ea416e87970e82)) (q (w 0x1e9c75f81df0356 0x24bc18a86db0dc2 0xb5440689350de2 0x2b7c36187130ad2) (w 0xf745ab86070d02 0x3a142f68bf9078e 0x144c4cf8f730f52 0x205c0cf8199033a))) (q (q (w 0x1ef4122861f106e 0x172c00c8013003a 0x59c61f8d2895bf 0x1fa4072802b1dea) (w 0x30544d48389071e 0xd0c54e8abd05aa 0xb3440a8363013a 0x25cc1158315053e)) (q (w 0x3a144048dc70112 0x208427d80410c92 0x66c0cc823f15be 0x187c41b88170496) (w 0x4c00e87bd048a 0x20f42e5842b0032 0x67c0cc8dee8b97 0x7f4115880895bf))))) (q (q (q (q (w 0x1adc261843f00c6 0x3bcc0cd8199053e 0x1047b983ff0cfe 0x191c48b8a5f0d1e) (w 0x12a469c879297f3 0x1b0437d8a6b0a62 0x2fe45ab871107a2 0x205c2f689170796)) (q (w 0x1047b983ff106e 0x307431643d18c8e 0x1bec23d8c1918b2 0x1c4438b84390d7e) (w 0x2b7c30c867f078e 0x6641e8882d0dda 0xffc41b8817033e 0x191c0208f730f5a))) (q (q (w 0xf46009801d0032 0x14c414084a9103d 0x1bec23d8c590c5a 0x1c4438b86bf0d82) (w 0x191c1ff8837102e 0x1e9c0fe8ef2903f 0xf1c21e83d10cca 0x3dcc40f867f0c36)) (q (w 0x20b4376819f0332 0x191c1ff80410f5a 0x172c3d587bd048a 0x2fe600e80190026) (w 0x1b47ba85c5166d 0x1b143d387130a62 0x2fe431686650d7e 0x10e421e847d1e36)))) (q (q (q (w 0x207c33f861b078e 0x67c0cc882d0dda 0x3dcc1ff8837102e 0xf4432380410f5a) (w 0x1ef412285cb0f56 0x207e00c8013003a 0x2fe63898f751dc5 0x2fe430f86fb1dc5)) (q (w 0xffc30f88171e36 0x17b41e580411ee6 0xc5449a4bf98c8e 0x1dba60ec199033a) (w 0x18040d7873f0efa 0xa477389a901c2 0x307440a88390872 0x2fe421f80450cd6))) (q (q (w 0xffc1e8861f0bea 0x1047b988370f5a 0x245c52f8281102e 0x172c3d58647103e) (w 0x4c00e87bd048a 0x180423f43d18032 0x101c3c7447f878e 0x15340688505001a)) (q (w 0x17b441b881716da 0x30641fe8438880f 0x1c4c37d89490a0b 0x6c45ab8407164e) (w 0x26a455e81af08fe 0x20dc40b8f730796 0xb543208c150bda 0x7400c80130f5a))))))))) (q (q (q (q (q (q (q (q (w 0x6400e80130f7a 0xa7c4cc4407848a 0x224334822b0a9b 0x66c0cc89a51012) (w 0x20743208f73106e 0x4c3de8245080e 0x2072203c019003a 0x66431f8647133e)) (q (w 0x1bd478f45cb833e 0x15a438987c10df2 0x1eb42838f730a4e 0x1df600c801d0026) (w 0x1df23c7cadb0041 0x1eb4203882d0dda 0x4c00e87bd0f86 0x163c1b244078032))) (q (q (w 0x17bc17f8f5b1052 0x1eb4203880d0de2 0x92c0cc819d047e 0x64009801d0f86) (w 0x647aa80208497 0x101e1988013003a 0xb41868b4b1b35 0x347c28d86c30d7e)) (q (w 0x1df62ba89eb0e26 0x207e389856912f9 0x207c36183710611 0x4c3e181dd0b6a) (w 0x5fc41e8019003a 0x101c09a877d1052 0xc543d3864903ba 0x67417f82fd0662)))) (q (q (q (w 0x92c3de82450332 0x64009880d07a2 0xc544b94407803a 0x18fc32386491012) (w 0x47404387ca8efb 0xdc41c5816702da 0x207e00c8013003a 0x3d441c5816d0f95)) (q (w 0x1a0c28287910a9e 0x37ec1e68ae90796 0xcc440f87ab1e4a 0x20dc40b819905ee) (w 0x1ef4122877d0bda 0x207e00c8013003a 0x150c41cc37117d9 0x1e9c0ee882307f2))) (q (q (w 0x1bbc3d4881f062a 0x1f0c20386cd0da6 0x64009801d0f7a 0x91440683d10496) (w 0x16e42dd8474880f 0x91471887a6903f 0x7400c80130f7a 0x25f61a18abc92e7)) (q (w 0x298c39f81e31419 0xc324d2c837102e 0x1ce40da81e3100e 0x20dc40b876d0eba) (w 0x297e3ba82ae900f 0x78c39c8a6382da 0x201c1b589b30716 0x25cc0fa881704a6))))) (q (q (q (q (w 0x39407689a51352 0x91416a8c1512fa 0xf44203824b0f7a 0x266400e80190026) (w 0x25f407280ed134a 0x92c3de8245182a 0x6400983d105aa 0x11d2125c407003a)) (q (w 0xf4640f86f502c6 0x65e08b81970631 0x18ba203c0e508d1 0x146a234c1e30806) (w 0x389c4a4497389fe 0x20dc40b86c509fa 0xbbc18e82591b76 0x10fa177c2d5157a))) (q (q (w 0x172c74249998c8e 0x6645ca45cb8c3e 0xd3c01049a5833e 0xc5c5ff87a6972b) (w 0x92c00c8013003a 0x30fe3248e5897f3 0x92c020863f0c8e 0xffc661881c9bdf)) (q (w 0x77431388091462 0x1f045fc830d06d2 0x209408581031222 0x4c3d685cb05aa) (w 0x2022313c019003a 0x1ea416c8e279dbe 0x4c00e881d1a92 0x38c62e5824b0032)))) (q (q (q (w 0x35660cd81991ab1 0x10947864e598496 0x1bd40c585b514a2 0x26642cf8c049d0b) (w 0x3a1441484d11a4a 0x396403180850f96 0x92c00c8013003a 0x10ac37a85070c3e)) (q (w 0x2a3c2af8b8c980b 0x1bb4391871f0fc6 0xda4416868f01ee 0x374c16c8bc3061a) (w 0x7460287a703ba 0xb5412580190026 0x172c37a8e310a0e 0x150c2dd84248abf))) (q (q (w 0x157c5fc80f7122a 0x187c37a8e310856 0x1eb4313850705aa 0x20f400c801d0026) (w 0x4c71887ac8abf 0x92a2e5c019003a 0x189e41e855f0e56 0x17525e1c72b0f81)) (q (w 0x92a5fcc5cd02ae 0x6400e80131786 0xf4440f8cec9787 0x3dc41687c11b8e) (w 0x374c18682d906d2 0x3ad43d381dd0c92 0x92c0cd81991786 0x189c6f787c305aa)))))) (q (q (q (q (q (w 0xb6600c801d0026 0x1b8434c84250a8d 0x2f0e37a87210e46 0x268c2b5877908c1) (w 0x11dc17780ed1a3a 0x2f0c2da881f1052 0x3dc07f815902ba 0x191c30f8837102e)) (q (w 0x1f0439583690f56 0x5660098019003a 0x5f455e80eb0041 0xb2c75b83b10662) (w 0xc340ee8809062e 0xda43e0872b02b2 0x37bc3e182d50496 0x7400982d90c4e))) (q (q (w 0x268c59141598032 0x11f40d781b1100e 0xf347928c710882 0x89c3d480630bda) (w 0xc5c72082cb0cca 0x202407c80ff03c2 0x5646e9830b1366 0x92c41b819b0332)) (q (w 0x1eac323862705aa 0x6400e801305b2 0x92c31f8c3e82b3 0xbbe257842485b3) (w 0x161c2c684d708e9 0x29322b5c5e30bce 0x16c423a86278b1a 0x15ae396856b0b6e)))) (q (q (q (w 0x308c54f89030b35 0x179c2f1848d05de 0x640c5872d0b6a 0x6641258313126a) (w 0x36e44504807833a 0x208421588071052 0x20341258313126a 0x146a403c19d0332)) (q (w 0x67417e481793d6 0x389a41bc80d0332 0x1c5c1ea86831eda 0x2bd42ba83311a3e) (w 0x4c00e86ef0f52 0x24d4410877d0032 0x6740cc824b0626 0x1f04403883705ee))) (q (q (w 0x20846f787c30c3e 0x20341258313126a 0x4c0ce819902b2 0x31e23bec019003a) (w 0x62c39688a18b6a 0x201c40e877d1052 0x37bc3e1861f0f82 0x92c18989351042)) (q (w 0x6740cc8159101a 0x56600c801d0026 0x17b42d48c190b99 0x15d441b86ef0f52) (w 0x67440689351042 0x6400e81590332 0x389a3bec2d90026 0x1734251849f077a))))) (q (q (q (q (w 0x56412585cb0aea 0x101451242d985b2 0x16a40ac82d9104a 0x173216cc77d02b2) (w 0xb3c1d845cb8b52 0x1f2c1b481870e56 0x35643d3806d1ba6 0x4c00e899900c6)) (q (w 0xb641fe84c50032 0x20923bec24b02b2 0x187c40388379bde 0x1df440689351042) (w 0x20f416c8199033a 0x37bc45087c285b3 0x1f04396856b1042 0xb64414818b103a))) (q (q (w 0x6400e80130496 0x16d461182d68ad7 0x24d42af881485af 0xb5c4128def0f5a) (w 0x62c0cc819d0e5a 0x4c12582d91052 0x15ac2158425003a 0x187c00c8159093a)) (q (w 0x20dc41042d7907a 0x20b46e389a507a2 0x6641868ba901ee 0x1e9c0ee8159093a) (w 0xc4c40a82d5062e 0x743e0824b05ae 0xb6640e80130032 0xb3c27686870d71)))) (q (q (q (w 0x1b43e187cb07a2 0x1b1421f85310e56 0x20b434784a30952 0x2ea4317862d01ee) (w 0x1f0416c83fd061a 0x20540ee864905aa 0xb5c18b83130f4e 0x4c00e8159093a)) (q (w 0x179a0acc24b0032 0x1f1216bc72d0b6a 0x302431442d982b2 0x15d44f243d18c56) (w 0x15ae2c785248abf 0x178a314c5b51425 0xb62315c5af0b0e 0x1df600c801d0026))) (q (q (w 0x6640ce83131269 0x92c1898bda833b 0x391c21148078332 0x16342c38474906f) (w 0xeb44b183b29333 0x2936378852292c7 0x269a5e1c63f0081 0x353c0f24bdb8de2)) (q (w 0x16cc66e41e587f6 0x30262d78cdc980b 0x3452492c18b1249 0x1b7c37f87011ca6) (w 0x1ca465786930cbe 0x33b63608534987f 0xd92630c6f118c1 0x353e192823d06f6))))))) (q (q (q (q (q (q (w 0x356638786c1138d 0x1f0a6f7c58115d1 0x25e2713c07500fe 0xc2a65bccb701d6) (w 0xd2438b4e31819a 0xbc650082f09c8f 0xe42500ca0115b9 0x13ac58a4391855a)) (q (w 0x35845de44df89be 0x3bbc5a58a6a9ca7 0x17d43338d7f1172 0x199e47581f5114e) (w 0x3966376867f18d5 0x18b41ff88191171 0x39644758e7903b2 0x23b442b81a911ca))) (q (q (w 0x68438986bf114e 0x14c20ecc71704b6 0x23943408ddb1ac2 0x14bc47688eb0cce) (w 0x1bec36086bf0d86 0x19fc12d81a10e26 0x39c07081d90e2e 0x231c58f82e51b2a)) (q (w 0x15f41a78b291066 0x1e1c6c282948ccf 0x1ce439b87931b3a 0x17fc30086811a56) (w 0xa5630f88a711da 0xa5447286ed1b95 0x39c07081d90cce 0x1b0437d81a10cfe)))) (q (q (q (w 0x2c7c38b8d950d86 0xd3c5948713118e 0x766172857d1066 0xa5666f87651bd1) (w 0x17522ffc9270a31 0x1a52333c4cb0af2 0x9a44174695883a 0x14a239bc23d04be)) (q (w 0xf42924765989a 0x9041328a6e9033 0xb5463f482f847a 0x20642b48b1e924f) (w 0x3d0458a4a6f8342 0x141c2d985af1d32 0x35244634c4d8dda 0x361656c880499bf))) (q (q (w 0x141c37685270b1e 0x346c0624d95918e 0xc5c189808b074e 0x62c08b81150bce) (w 0x107c25c8d95110a 0x14fc5f78e991e62 0x149c41e8c4d0b0e 0x182c66f8765199a)) (q (w 0x14a401e8c890c22 0xe9e46386ed0a0e 0x7741fc8a8311d5 0x194c103843d03aa) (w 0x45418b806310ae 0x277c3f2441f822e 0x59c0c388b9189b 0x15a41e381a1083e))))) (q (q (q (q (w 0x14a401e8c890a4e 0x107e45c86ed0a0e 0x168c1c68c111291 0x20141b88335068a) (w 0x5ec79088eb1dde 0x132c2cf87e517de 0x17542e784a109a2 0x23b441e811502ce)) (q (w 0x32242938569114e 0x1bb42838529007a 0x337c20f88851172 0xcd61d388dd118e) (w 0x14fc25d85551721 0xa7c26183f90d6e 0x215c1058441087a 0x1d9466685270342))) (q (q (w 0xf46448611078e 0x22e437685070a52 0xcd403188c719be 0x107e5ba87e4868b) (w 0x14a41e38345010a 0x337c45c86ed0a0e 0x18c1d388dd118e 0x12d474c4335866a)) (q (w 0xd165f785430aaa 0x322419a8eef0dee 0x20f42948527007a 0x337c46386ed0a0e) (w 0x1bdc2838344866b 0xe9e7268be6868b 0x337e2c9858b0029 0x5f4618cc310285)))) (q (q (q (w 0xd0c40288850b16 0x9041328b1f069e 0x15a453d886f039a 0x6846448819007a) (w 0x107451c41cd955e 0x161c00a4a398dee 0x23aa68dc8190b1a 0xf1c4948d9592de)) (q (w 0x7443788a7b176a 0x324c47285070342 0x36764638335039a 0x1b342a18d750a81) (w 0xf428388190a52 0xcd40e685c31b3a 0x16cc33e4d75918e 0x19f62838d1b0a52))) (q (q (w 0x141c33e8ab303a1 0x346e2a28b908cfb 0x149c6668bb50b0e 0x19f401e81d10de2) (w 0x141c0e68d7511ba 0x32720e6c335118e 0x19f628385af0b0e 0x5340c289271109)) (q (w 0x32763e080df025e 0x2b2c64e84211b29 0x9941338b9107ba 0x21bc0e984b50482) (w 0x1bc429085430a82 0x23940d086cd0daa 0x19f4283803d078e 0x333468d8bb484cf)))))) (q (q (q (q (q (w 0xf4283867d04ce 0x23ac73f896e84cf 0x239428381a11252 0x16fc2a04521878e) (w 0xfcc366846308ce 0x141c1338521176a 0xcd401e8c89007a 0x15546b54267918e)) (q (w 0x13941088b15167a 0x2cec227845509b2 0x2b2c73f86f7082e 0xc5c39842118c7e) (w 0x74c12f8737045e 0x201212fc1d51566 0x162c3c18b1f1d1e 0x20641eb886f0ad2))) (q (q (w 0xa0412f8023037e 0x1814316891f0902 0x23ac58a85ed0c0e 0xfe4208841709ca) (w 0x22422a84590fe2 0x141c0d088ed0cd2 0x734133821111ca 0x97e21588c7066a)) (q (w 0x6060b381811899 0x12ec35b82230239 0xa0461742238962 0xf5e2f6862d123e) (w 0x23b41fc841d11d6 0x88435b4521893a 0x2a7c25884bb0446 0x237458a81810a42)))) (q (q (q (w 0x163c2c9858b0596 0xd0c19d8805110a 0x19fc3418b1f069e 0x15a43788ae710de) (w 0x141c0d085250a52 0x99c108825f1172 0x231c19a88e5039a 0x7362c68e3a8303)) (q (w 0x84612e8257071d 0x2372110c3690a59 0x156c09942239aca 0x142c559425f829a) (w 0xcd619d8e0484cf 0x36fa290c7bb0d21 0x39e432988b907c6 0x215c64981f50dda))) (q (q (w 0x173c25084d28b7f 0xd2447844d38baa 0x1cde03b87c08cfb 0x2b4c29386ed03a1) (w 0x15a42c782228f07 0x5341988f208447 0x88e0bd83810446 0x184439880bf0d79)) (q (w 0x1e0c55987650b1e 0x88c5578cc50dda 0x194c285820b053e 0x1cc42b88b90f82) (w 0x68441e8085010e 0x2fe01a80630702 0x324c45c89750e6d 0x215c156820b0ca6))))) (q (q (q (q (w 0x249c437422380c6 0x1d43e08c530e6f 0x1f941118089043e 0x2fe0d08035017e) (w 0x339c46e8b170e6d 0x47418a8736843f 0x34923b2c17f0e6f 0x22e43b288dd1ac2)) (q (w 0x2fc46981a1043e 0x19f440288c70302 0x1f940bd8736843f 0x201405f81a1043e) (w 0x87e46381810cfa 0x2abc475860f074d 0x1b6c372814d03ba 0x24bc17a8ab500ba))) (q (q (w 0x454292831915a6 0xe0441e858f023a 0x339c469405d90ae 0x234c02e88dd05eb) (w 0xd1c2b68e34874f 0x2e246348d6d157e 0x35843f2839116e6 0x23b40bf817b11ba)) (q (w 0xd8a3b2c8d3114e 0x242c193826518c2 0x2e242b48145029a 0xe401e80110702) (w 0x23742c788188073 0x215c3b283a70072 0x19f440280bf043e 0xe6463818111a6)))) (q (q (q (w 0x163c05fc17111b9 0x17405f421f9032 0x176469821f02ce 0x3cc24084870061) (w 0x12743a987910e7e 0x2c545cc86fb0cee 0x2c7c38b871313d6 0x15a42c9858b164e)) (q (w 0xe1c09a88a711da 0x231c0c088d30416 0x142c3c180390342 0x22e43e086530196) (w 0x88c3f2808700e6 0x20f410f805d00c6 0xe446381810342 0x5a4402403190ae))) (q (q (w 0x1cda018c0390062 0x53202ec1670342 0x1f9205fc145142a 0xc402e808502da) (w 0xd3c4d440318072 0x1bb4293858f100a 0x314c437882f03a6 0x315c10d810b0a16)) (q (w 0xc5c0d08d4b142e 0xc5c08b818b1026 0x22140c088c70316 0x34943f240398062) (w 0x3aaa02ec0851ac2 0x336474a834d0676 0xb544d489111212 0x234c0fa88ed1ac2)))))))) (q (q (q (q (q (q (w 0x285c45c81a101ee 0x764402817d062e 0x2374469805510de 0x17408940f3910a) (w 0x5f450b88b901e6 0x15443781d9100a 0x234c18b803911ba 0xc444288c70302)) (q (w 0xcec0b782b08073 0x15a413a8b1f0b9e 0x16fc0a6820b040e 0x2014128826904ca) (w 0xb940ec8cc50396 0x17642b81a111da 0x21ba079cab71009 0x18c442805d1c72))) (q (q (w 0xe40188d61022a 0x23740c088d3118e 0xb545898ed8828b 0xc4c43781d91256) (w 0x51401180350226 0x215c01888850342 0x60446988dd0072 0x37a45898ea4828b)) (q (w 0x358449582d500ba 0xe442b80310342 0x231c0c088d303b2 0x2f2202ec1811522) (w 0xd7448183a905be 0xc2c1b480f30626 0x21bc3788d61121e 0xc4442883d00ba)))) (q (q (q (w 0x3dc0c088d3118e 0x201202ec8dd028a 0x1740b3817d1ca6 0xc4442818111ba) (w 0x137c15c803280bb 0x16342c3808b162a 0x1f0456981cf12ea 0x9944f4835d006a)) (q (w 0xc4c6e78d4b18ae 0x231c01c883d10de 0xc4442805d0316 0xd3c7b088048067) (w 0x6840e582651352 0x5161728cc50316 0x163c402834f14dd 0x17401981451032))) (q (q (w 0x231c01888850072 0xce23c83da8063 0x58a01cc3490721 0xb2c114405d8b5e) (w 0x105c43641458622 0x7662c585268303 0x33fa10dc58f0bc1 0xdc568421f8de2)) (q (w 0x15ac62b811d0a4e 0x335a111c17f0b1e 0x1ca45aa42b982da 0x15d45b185d48723) (w 0xf6e3458e3c874f 0x1662243c1070a85 0x5226fc46308da 0x1c522dfcb8f0822))))) (q (q (q (q (w 0x12c62aa84b1091a 0x336a33bc5690a4d 0x161c38a467d87d2 0x119c2c880c28e6f) (w 0xa6e14d80b08187 0x20521bfc32506fd 0x93a3b2c109020e 0x137479947838532)) (q (w 0x178c2f485af0f77 0x1aec1368782905f 0x1cda3c1c3250d7a 0x20be4178a51039a) (w 0x21b63e7806d0735 0x1a8e35982bb0d45 0x2342481c2db1c09 0x1a8c35e48d182fa))) (q (q (w 0x28561fc83bc8d47 0xeba537c67f1c9d 0x15943824a91996a 0x1c7a196c32d0dd6) (w 0x7b438a837b0dfe 0x3cfc6538bab0d26 0x21bc6e486f31876 0x192442f88690be2)) (q (w 0x18fc3278e550ca6 0x15960fa880d0082 0x203461d8bab1ec9 0xfe42f68f0a8e0b) (w 0x1a3c3438cc910ce 0x21a42898a2d0d7a 0x7d42b288630e0a 0x259c16b4aaf89ca)))) (q (q (q (w 0x3daa568c38110ca 0x380c407862d1752 0x198c43385ed169e 0x21ac42d8477155e) (w 0x21a432481dd0856 0x1594431886f0e0a 0xfe45d34aaf83ea 0x1bd440788230d1e)) (q (w 0x28546114ad383ba 0x64c35a87150d1e 0x2b4c43386630d12 0x7d438288690c92) (w 0x218c37a8f631746 0x2e8a50ac80d0aca 0x20347b18a15058a 0x28562b288630dea))) (q (q (w 0x6843f38dc710cd 0xa7c54a82050d1e 0x7743248a15155e 0x7d4406870510d2) (w 0x1594431886f0dea 0xb3c43688688e0b 0x21b6406829f1876 0x32404887650229)) (q (w 0x1b43e7818709da 0x2462b2886300c6 0x285616d83750611 0x2a141e683cf0f45) (w 0x28543b682b10eba 0xe6c1038c1104a6 0x194c1c0886b03ba 0x19fc2ba89b4942b)))))) (q (q (q (q (q (w 0x274422084c30d72 0x1a4c516865710ce 0x21b40488a1510d2 0x2b42048c85f0ca6) (w 0x19aa4dac86509d2 0x26d24e8c6bd0d26 0x1c142b288630122 0x29bc792409190de)) (q (w 0x7d4434866b101e 0x35624dac5f510be 0x1c542ba84e1151a 0x26d43498caf0dfe) (w 0x194c1e68a850f9e 0x195c35a4a1590be 0x1f241874a6f8d26 0x1ae41b486ff1e62))) (q (q (w 0x1bd4391871d0c3a 0x3dc1fc8ca88f93 0x1a646c4862f0e2a 0x21a40ee87c90d1e) (w 0x217c329868914de 0x1bfc3dd47c99ec6 0x2854657886515a2 0x2e8c3e48867136a)) (q (w 0x194c43680911ec6 0x1bd4406870510be 0x2462b2886310de 0x3102382c2130b9d) (w 0x163c47f47c989ca 0x14a247fc3570ad6 0x20ba4dac5070dda 0x1b45ba886512ce)))) (q (q (q (w 0x285617180de905f 0x60451d83dd0e29 0x1cda537c5071472 0x1bb40598d07125a) (w 0x1cde2838a6f1d02 0x24b63768f430e29 0x1bb449685870a4d 0x1cdc7788ad51472)) (q (w 0x36437547378a0e 0x149c2948559068a 0x17c437b86ed0a0e 0xd1637b869481b3) (w 0x3a6434ac6871b7d 0x3641a287150dd7 0x20fc6cc8e8d102a 0x217c77886530be2))) (q (q (w 0x24b6376863f101a 0x2cec20b84b1089d 0x162c4cb87ec94df 0x13cc27287cf0e2a) (w 0x2cc68385690986 0x21a4324883f1dc2 0x24b41f180b314de 0x2245d940b38c7e)) (q (w 0x29be64d8764925b 0x130c2798d230f9d 0x395459d859f125a 0x2ce0598ad51d02) (w 0x2ce059873710c9 0x36439bce990a51 0x11c206cc6ed0a0e 0x3a643b280d917ae))))) (q (q (q (q (w 0x1bdc283880d07de 0x36632b8345136a 0x1092496cf631229 0x1f3a4dacc231802) (w 0x12fc14d4a8d9a9a 0x12fe2778ef08537 0x2abe431804110c1 0x328a568c6ed07e5)) (q (w 0x5c42ea4ad382de 0x13cc4cb87ce962f 0x1ab4352871c932f 0x3a04324883f1c26) (w 0x308c3b2841710d2 0x24b259ec6f50a82 0xda40ea830f01ee 0x3bc456a86ab1b46))) (q (q (w 0x155c25886f5167a 0x21bc24685950ab2 0x2ddc79f84228aaf 0x2cf67788ad50d57) (w 0x1cac2b288db107d 0x13cc3e789af10b2 0x218c59e84c3101a 0x165c236886f0aae)) (q (w 0x12342b488650b2a 0x1596277855790c2 0x194c41f8c3f10dd 0x12c4406856510be) (w 0x1eea25fc557097e 0x159625f85578b0e 0x1c542578b7710dd 0x26be56a8ef1091a)))) (q (q (q (w 0x26bc2368b3d10dd 0x265a4d7c4bf0166 0x159443285690986 0x12fc2c587ed135e) (w 0x12fe24689af1cc2 0xc322b2cc6310c9 0x265e36484ff1c0a 0x1eec2ac8caf10dd)) (q (w 0x21622ecc4b10bb2 0x21bc0b88caf0e56 0x1cac65749af8baa 0x15a458b886495ab) (w 0x21bc56a88590986 0x12342ec85950ab2 0x15644d74b3d8962 0x12bc78649af8ad2))) (q (w 0x2cf659e86f70962 0x130c59e89af0e29 0x1764432848d0962 0x26bc6318862935f) (w 0x176443285690986 0xbb3 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(3,2150150837085292667578302660231172),(4,53330676531260),(5,10805059644),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(24,17047003220),(25,11953940565911451246596),(28,35736879603729),(32,6980034645),(42,1008923427472842921),(46,1108009218089869462),(48,999917328266281095),(55,31435871731116695655612432),(70,454905898461274129),(72,9445602259429124112425),(80,9445746393866841956512),(81,10133970994),(84,1031425481885687955),(86,7084252339178826293312),(89,968391029953470516),(90,9076843046387410395302),(92,2988665306904222900233),(94,1035947774888738918),(95,66498004439271410742042764),(97,8301958159064376688773),(106,1031430429688086685),(108,8523427204580276338740),(109,10133946418),(110,1076417492459233350),(121,139648446505054),(125,77077212224100530763669666),(128,47834259333127),(143,8302025743298712903840),(147,1031430430157873321),(150,1044947826982289544),(152,1031448024156020871),(155,9445881513400602067119),(156,9408708777335999340706),(157,7248511027),(162,8560158544446459527332),(172,1335399),(173,9408852910117267865652),(175,3209967671400791711748),(177,1108007568822427798),(192,1040455223410761924),(199,4021858626415561875464),(200,1148545463832297670),(201,9445881511201511907504),(202,218259904036963),(203,905329090298642582),(206,117110941851811),(217,10773132750418941878276),(218,10773348923201055662084),(219,10773348927599370608644),(229,810742502202318980),(230,1153045213960839328),(231,1026915284316102788),(232,1026919682362613892),(233,1026919682631049348),(236,1098998719897551005),(239,463926292795170823),(242,1182078345683406479799258878105598260983160838),(246,95668787273862),(247,1040433780048076967),(248,126455112851590),(249,126455515504774),(264,59927746158624),(265,85771571437601),(267,807168341448865030987638505513),(268,454899300049502253),(269,8302034749398522790045),(271,120960574726291),(272,12818227222),(273,9003024534996757266589),(274,609136020496080757307890466966),(283,1153045214430617760),(285,1769972931565568044),(289,3837377657284981751813),(290,12886237286),(291,103915929854108),(292,468412297619251205),(293,1573027),(294,3837386693624248025165),(295,102266259734690),(303,56826376431345253609521292),(305,1153052362061512877),(307,117111143178387),(309,936859236700815493),(316,9445804952206936891567),(319,3355828239),(321,120960574922953),(325,860289795288826018),(330,262474119515960996575674957843),(333,16040190086),(334,981897982155816976),(338,17614096561584327188257083269163917359),(341,144294679032498808326202026140991415001134),(344,32038895664264827462058000),(348,35738288988177),(350,837766849014022289),(353,633902376256405123706014400657),(363,9408852905719489896608),(364,1035917534291869828),(375,1035942826683719814),(376,414364154623983636),(378,139652338819137),(379,103366442524836),(384,51682885672982),(399,4094124070),(400,47834259169287),(401,53881573171238),(406,76775866442615785679896731),(407,8781695141208057897161),(410,2150098844510337037310529657520132),(414,15089828512195668254741),(416,292768064196575261),(418,1044962122512654543),(425,782403796863485137507091390469),(427,869298643609600157),(432,851279847053607069),(438,15503794339),(446,12886466733),(447,139650796069038),(456,9408884439714115485872),(458,6107603004),(460,67076987822125),(461,56628070391816),(462,53332488618001),(464,101166278246535),(465,95668787273879),(467,53332018831392),(474,80273342496835),(475,262473514794756239832910438404),(476,6308945987),(478,495453140528185385),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(485,468429893161033801),(488,807170154911494033511581073480),(491,262474724200294784269340327980),(492,11953940561512800755716),(493,9445777913566272553133),(504,954875284611965060),(505,1026932878649892996),(506,1026937276696404100),(507,1026937276964839556),(515,14647097636781151133702),(516,56630687973383),(517,83069744660916154822715892154901013264668188465217540),(518,12027736546106405347334),(519,12027736550504854511622),(527,76772102676249873404690440),(529,963883583378350214),(530,1035941177416278150),(531,1035945575462789254),(532,1035945575865442438),(545,954878033323925636),(548,127007083225174),(549,118209849221256),(550,8781695141207319584934),(557,106115490029732),(559,70126147096801536703266948),(560,15053020595190753755202),(562,923326993851793540),(564,495453140528209927),(565,932334193106534532),(567,8302030241949530955840),(568,986377388634980484),(569,90715413979165),(570,119860593524899),(573,468425493705203782),(575,959322250598121509),(577,53332153114644),(579,1108003719927611539),(580,14942340133497879494722),(594,252566065287064973457032888324),(597,9371846764901438234706),(600,1004424226965717044),(607,995410428694437940),(614,1144039663100141637),(617,101553347930352102320373776),(621,8560329695528098078856),(623,123160135065756),(625,1013429776953188485),(632,77077322904561673680732317),(642,3837386691974577856580),(656,33550569483644323670048772),(658,14765695172),(662,4161183766),(671,122060220711062),(674,1013428127551529110),(678,11878801468),(679,1819512527936544812),(683,8302030245798962692148),(687,59380138156052),(689,9408852908469007302810),(690,8264952043538179817524),(693,123709353918621),(697,436895898468458528),(701,436891499951816733),(705,26296571781038489540403204),(706,2150173130585465956269840052797468),(715,123160135106716),(718,756684461185761320),(735,8043748802220925706402),(741,53332488618063),(748,1040453023984681012),(750,1157548814124908680),(759,120960709206197),(761,15436906723),(763,123708548612265),(765,633902377584723823799754367040),(767,31435797966661147733557284),(779,1062977070777794724),(782,1153061708313116883),(786,9408915944018369855645),(787,9445746392767196111008),(788,9408947486809692741782),(789,9445746396066402181280),(792,50581696118806),(795,1071984270166769830),(797,125906229469331),(812,1040457422299799716),(819,53331481927712),(822,59379332644893),(827,134154714497117),(828,1008898681883779112),(829,262462633392378466706752110620),(830,125909182619853),(834,1639370194458083372),(838,130307430383788),(840,201218077605934),(842,1099005318041018564),(843,436899746289295377),(849,633902075611568394063201288385),(852,9408947491206262562978),(853,9408879935014238273736),(856,574474001627545014367587459234),(885,73752998423698609201070285),(897,74357940935341590908985522),(898,702640713217327196),(901,553989488914178068),(906,981897982156111924),(913,1153061708313116862),(914,963869838073323654),(921,1751936540138848260),(922,436900846605959197),(923,9003042552145992368334),(924,1787965337157812228),(925,414377898519330836),(926,1751958533056086060),(927,1823994134176776196),(928,1842008532686258180),(929,959366236768223379),(931,9261373541367915528358),(932,15089760920264280948740),(933,1153061706366836926),(935,3252501),(937,3318037),(938,10219973647878851231810),(939,3318043),(941,77077322904560024413290656),(942,3252517),(944,3350821),(945,17614340000019892293845105676376195112),(946,968372886065676340),(947,2679079),(948,14352044320389790793794),(949,14499618272979467206722),(950,1783483730447679532),(951,1819512527466643500),(952,1842030525603495980),(953,3984965149810598518789),(955,3350833),(956,423388948615282714),(957,3350845),(958,1884323),(960,3252549),(961,77379812681440206951678114),(964,3252551),(965,3318087),(967,5756041750219114160181),(968,14942340130748496445506),(969,14610298737421724516418),(970,224307217989731),(971,140202833838287),(972,990910129817288885),(973,797227850733527078),(975,3318097),(976,4415991295129868275898312370162379153788649478),(977,722988418703555085364703068164),(978,80273342496875),(979,756685010740740136),(980,1026900988382969956),(981,900800198816596040),(982,954843394345042004),(985,302090316577803481804960055340),(989,1013429776953016372),(990,864771401797632064),(992,139647775719556),(993,963850593599782998),(994,1035908187637710950),(996,9445777926760680726704),(997,657604719426961424),(1001,1013431976714641568),(1002,981897982156013608),(1009,106115221397654),(1011,60480052568102),(1016,1044958822098567304),(1017,1008886589873487968),(1025,3689691127350883926025),(1027,12148039837),(1029,990898033041580186),(1031,60480052568105),(1032,135802304004277),(1033,106114214789253),(1034,810728206269186100),(1035,50583239622676),(1036,120960574595205),(1037,959377234502000809),(1039,1148540514956050595),(1041,56631627399206),(1043,7859218300092588294291),(1045,127008023060627),(1047,348484871050026641627293265919686551609361),(1049,5704687645),(1050,9408879931166014644374),(1051,633893310308999296356407574662),(1052,10133970982),(1053,1026937826452086931),(1058,5839003701),(1066,1044958822098583748),(1070,7268503610982702424105),(1078,77076142254390306379563049),(1081,3837377668281373466660),(1089,8412706195644597207197),(1091,905324690909872263),(1092,3837377668281373466665),(1094,127008694149255),(1096,125357748199465),(1098,67405252188283597323616392),(1099,123707407442070),(1100,1031441426616492168),(1101,125907236135081),(1102,9408852905719624155286),(1103,53332018872388),(1104,9445881507353758081184),(1105,125909182521477),(1106,5838979122),(1108,5839003698),(1115,7248289851),(1122,9408839381174900383916),(1128,77380661164109754017267869),(1133,9445881489758484709533),(1136,1026879545892315177),(1137,468396903785209861),(1140,468400752277233669),(1143,941309501624582152),(1144,4362567712),(1145,4362567709),(1146,463922444504809545),(1147,463924093772251215),(1148,59379802611780),(1149,1148524020670759074),(1150,1148541614803255489),(1151,4564069581615452455436954258088080),(1152,9002970482455984177333),(1153,262463237486290336104581316612),(1154,1148536116574019782),(1155,468430990793293846),(1156,463922444504735766),(1157,8117549265122436989068),(1158,8254898198),(1159,51682885394454),(1160,5838979125),(1161,1040457421158785193),(1162,1148539965200285846),(1163,495452590638293065),(1164,5839167558),(1165,1098995421161267333),(1166,101716972797992),(1167,495453140528439366),(1168,140752589668497),(1169,1153045214564942025),(1170,1148541614937571521),(1171,4362510372),(1172,1040449725517078678),(1173,3557064724),(1174,77076954046252389009375284),(1175,120960574963893),(1176,144297005485757287149308028575904713277448),(1177,609136020754357694537387278470),(1178,959367887847833764),(1179,9408852905719019782279),(1180,1035953273654026336),(1181,59379802447925),(1182,69218419633349396719222920),(1183,954869236693827668),(1184,1153045214430568608),(1185,105015239254048),(1186,9076834030390988882087),(1187,101709120962600),(1188,262470492037476332793191841836),(1189,67623992074276),(1190,1098981675520925843),(1191,9445602264933595545769),(1192,7933005284632488460420),(1193,810736454149341236),(1194,6778691661),(1195,8301940157860812193927),(1196,47834460618772),(1197,8449473578054647619740),(1198,963872030854643752),(1199,1044947826982305928),(1200,74356870952089780981727264),(1201,77378373745327715944538272),(1202,117111747322013),(1203,810736450055700532),(1204,954851638131720256),(1205,963858837386477632),(1206,8560158546095726952584),(1207,468430992873914404),(1208,88521222914112),(1209,50583239294995),(1210,125908377215123),(1211,56631627382820),(1212,46733808001044),(1213,139650796069031),(1214,4362510356),(1215,9445804950007913750725),(1216,9445746390018014355616),(1217,9224371956933029240979),(1218,102266461036706),(1219,9445746397714998100125),(1220,106115221397640),(1221,8560158546095726968968),(1222,7416460413525734768776),(1223,1040445326731427912),(1224,67076719288349),(1225,74357940935342691024781490),(1226,110511657238673),(1227,2150145892881401568039396918345732),(1228,1013431426489106595),(1229,12349145111),(1230,1153045214564843713),(1231,8560320698775009566884),(1232,29140413874205),(1233,32039670540121858879045636),(1234,125908377215139),(1235,1098995421161226333),(1236,4026966052),(1237,2150187986168168849249794175631432),(1238,57181383041069),(1240,7121168344774156394517),(1241,4161183782),(1242,631423777459952433327421112520),(1243,3837377660034230853670),(1244,262470492037476332793661743148),(1245,436895898602479645),(1246,8412616123095850721344),(1247,9445602264932790042685),(1248,77380034150470326601253037),(1249,9445804950009255952588),(1250,1148555905367113890),(1251,454914145604223049),(1252,114905475416096),(1253,15905800284),(1254,9445804950009255690412),(1255,16845873244),(1256,5192928280196888784582656652607656),(1257,50581897388052),(1258,9445881511201579065520),(1259,67075914219597),(1260,1026937276696404133),(1261,5192871331931180512407868379775136),(1262,1026930671908069381),(1263,436899746289025041),(1264,7121298999747529801761),(1265,495453140528119846),(1266,59379802611732),(1267,486445941139210300),(1268,869298644079460514),(1269,6174695484),(1270,50583239688252),(1271,74659582035878196991664296),(1272,8117414157133615865989),(1273,436895898602676292),(1274,122602056810528),(1275,56630687834153),(1276,3557081110),(1277,47833453740054),(1278,8560320698775009263749),(1279,47833453846550),(1280,454914143926263849),(1281,50581561843732),(1282,7674624745369370738828),(1283,936835043887792261),(1284,936841641964216462),(1285,46732801359901),(1286,4362510374),(1287,122602056810525),(1288,68916151280405058473836608),(1289,1108007568553975958),(1290,945858736420995219),(1291,110513268007072),(1292,436884902009708561),(1293,864776894657568821),(1294,67626274054214),(1295,73751559406505380170580124),(1296,66498778860209895488528425),(1297,1144038015243034652),(1298,6308945990),(1299,134154848739524),(1300,77380661339775981498007756),(1301,14315123785353289572356),(1302,1153052362061488304),(1303,13825794191),(1304,4058752127208035762198),(1305,633883637795502616463772221585),(1306,46734747344916),(1307,67076383842349),(1308,1040455223410835663),(1309,1040455223679312073),(1310,3837377677628094578708),(1311,123705863176220),(1312,495453140528439334),(1313,16616688747296235092697038377055305734),(1314,3837386689776091471913),(1315,86321730297992),(1316,9002839869819446362245),(1317,9408708773487171616928),(1318,990909030104334517),(1319,1153045214564835488),(1320,1153045214095073440),(1321,1153045213423599773),(1322,9445746396066401747101),(1323,905329640121565317),(1324,9076870067985174544455),(1325,463926292795433001),(1326,9445602261634188107936),(1327,14610042008051426590736),(1328,1076417492459208774),(1329,119686054439279543999332385),(1330,846777897163235461),(1331,126457259827241),(1332,105014636109975),(1333,463918595878494230),(1334,9076843046387410083975),(1335,66498853138133533345374260),(1336,114362699776169),(1337,77380661366797577248817318),(1338,1022420481855627428),(1339,124806919266468),(1340,1071983719337214115),(1341,118211795779765),(1342,15571148963),(1343,1148541614467629206),(1344,9371963921168878846024),(1345,1040457422433992870),(1346,3837359656632179826705),(1347,9445602261633180622909),(1348,4058752127208035786790),(1349,1031425481885761669),(1350,6641476438212993253405),(1351,1148541614467727510),(1352,77378373745322216774844438),(1353,66498779337645890406187165),(1354,9408947493955041632418),(1355,589329584920792349826102902918),(1356,1040455222471213192),(1357,35738289143825),(1358,46734747541533),(1359,134705074331846),(1360,1098995421160743045),(1361,9445804950009323200717),(1362,77380661402821425928437922),(1363,900805692213436477),(1364,9445881521099733975103),(1365,9445881518899099295766),(1366,9445602261634590810272),(1367,963886880570277940),(1368,106115020071048),(1369,117112082825397),(1370,5839003686),(1371,6510329885),(1372,1148541615004549255),(1373,9408969986663807099036),(1374,4026966036),(1375,4362461201),(1376,123708548628649),(1377,17282012711237326575327518455906025508),(1378,8486403092793753395252),(1379,9445881513402145570985),(1380,119989355976491107170304004),(1381,139653279187049),(1382,98966516015165),(1383,1148545463630962895),(1384,9039863975001919627396),(1385,121502545084433),(1386,1148555359436914881),(1387,139644487000149),(1388,532509),(1389,4362510365),(1390,454896551270432809),(1391,1062977070777933987),(1392,12012994582),(1393,756690503667785768),(1394,1148544912062988454),(1395,486445941139406884),(1396,6789217026189180969033),(1397,382843355748802580),(1398,1098981675722277045),(1399,138003139313814),(1400,9408879921819226218658),(1401,53332488708128),(1402,57181383336013),(1403,14610298719827592028177),(1404,436884902143926289),(1405,490942942623146004),(1406,5838979091),(1407,53332421550112),(1408,53332421550148),(1409,554003234286264358),(1410,4362469408),(1411,468430992672604201),(1412,468430992873930793),(1413,1148536116574019785),(1414,981897982156210240),(1415,62870636594536924620849285),(1416,1108007568553951255),(1417,47832111587335),(1418,139652608147660),(1419,53332488618049),(1420,64382089111547529435299997),(1421,876604),(1422,53331616145440),(1423,50581561843748),(1424,876636),(1425,6577340475),(1426,1148555359436914878),(1427,6174548027),(1428,6174498845),(1429,9408965508355497582782),(1430,959382182841196677),(1431,292763115857453076),(1432,414377899123326996),(1433,17614238548355979832402798062946484240),(1434,9371972920116830183506),(1435,262472305868950137102397882384),(1436,17614137148688570892724093505833017390),(1437,1040453574143418569),(1439,468430990793490473),(1440,3288719382),(1441,27491079413798),(1442,468429892288651341),(1443,6174416941),(1444,1157533419083047045),(1445,468430992672219143),(1446,3837386693622905561120),(1447,3837386693621563334694),(1448,3837386691975785865248),(1449,12818202662),(1450,9445881511203122577584),(1451,486445941273698372),(1452,468429892825489444),(1453,1031448023216472260),(1454,1153061707843354814),(1455,1071983720276877513),(1456,1148544913740849353),(1457,5704917069),(1458,1098999269787607236),(1459,103908211408928),(1460,123706400710796),(1461,4501446957881608257557),(1462,4021845122763840700453),(1463,108312969494662),(1464,3837377682025805750308),(1465,4362559520),(1467,140203236565190),(1468,1026940575633997924),(1469,126459138875433),(1470,1040449725718405270),(1471,9408879931166014644392),(1472,436899745617936407),(1473,119687567288493310613225538),(1474,55528894308372),(1475,9408947493956987895931),(1476,53332488675393),(1477,123314344747337198137344066),(1478,9003020034147855515804),(1481,269902968788186869195566759980),(1482,5756041750219114127413),(1483,6174761020),(1484,14905446628855839596585),(1485,981902380337037398),(1486,126457260343401),(1487,9408947493957323702462),(1488,50583642480708),(1489,9408947485158948569250),(1490,3837377671030823256069),(1492,56631627472937),(1494,477438192128532521),(1495,113261375807631),(1496,8560329699926614810760),(1497,1040449725382860936),(1498,9003038045797384519812),(1499,56631627259945),(1500,14610298739071461736514),(1501,454892702778236933),(1502,53332622442525),(1503,9445881514501254799550),(1504,73752887693691822062289096),(1505,15637078101),(1506,77078245480477032680317118),(1507,53331481591825),(1508,106115355779234),(1509,1031430430090764457),(1510,1153061707239112815),(1511,139650057035841),(1512,7822068058931142991945),(1513,1130537659238097060),(1514,9076798001593969074199),(1516,103910023536708),(1517,959382182505652317),(1518,121501739794500),(1519,968391031363379333),(1520,8560226111637156855941),(1521,35737349496864),(1522,70126110207819738898301060),(1523,74357498236005667501834374),(1524,1044949476249747589),(1525,7248502869),(1526,10133946406),(1527,8523395679379461947524),(1528,30225949719762040749342724),(1529,8117490733720645378193),(1530,9445881521099733713071),(1531,9408852909568585629841),(1532,53332488618047),(1533,3837359659931050475552),(1534,35737282281494),(1535,56628204609558),(1536,1108007568822427783),(1537,1144037465621381325),(1538,9076811512392852299911),(1539,1067478469435760772),(1540,9076811514592211124359),(1541,32946918275626545650696196),(1542,2211030262614319319231187575676989),(1543,125354795368513),(1544,57181517258799),(1545,574473697957081921931403395206),(1546,56629211316271),(1547,56628204453895),(1548,468430992672694351),(1549,941361730507317316),(1550,117110136447139),(1551,35738289135648),(1552,7674638256168252850309),(1553,140202431144134),(1554,722988418740655753939327975428),(1555,3959857188),(1556,9408947490108965724358),(1557,67077457584181),(1558,1076486768202145926),(1559,4095654608808867905580),(1560,65893393982526506971357324),(1561,53332488675360),(1562,122607224676495),(1563,631417429234200764237563052192),(1564,122601385640006),(1565,1148544911525945506),(1566,3837377677628094857224),(1567,9408879932815751585954),(1569,106113677393948),(1570,83019436843090),(1571,9445795938959898312873),(1572,7785431311700773118084),(1573,609136020496080754009288392838),(1575,6510272597),(1576,828737104737189980),(1577,7859213796492960931987),(1578,46732801286149),(1579,12349341831),(1580,4058752127208774099017),(1581,454910297112125460),(1582,53332622934033),(1583,4949482416688578056022604863799428),(1585,53332488675408),(1586,959370087072440498),(1587,9003056068993060610221),(1589,1099008066954502308),(1590,685850821877394178768682688578),(1591,1108003720128938134),(1592,3837377684775725768740),(1593,34088216305711),(1594,454914145604149268),(1595,50581897322528),(1596,1153045214564786336),(1597,140202833797265),(1598,125908377288905),(1599,35737685082148),(1600,1013427027637182621),(1601,6510256195),(1602,9002898420463295701126),(1603,67076786634805),(1604,139652406370436),(1605,10133970997),(1606,1153061707239112879),(1607,1108012517094449353),(1608,7674714826158011170952),(1609,139653278924905),(1610,53332488675357),(1611,6510272541),(1612,3557007380),(1613,120960574890117),(1615,12684107808),(1616,134155117174939),(1618,9076798001593969025077),(1619,9408884439714182586569),(1620,1148538315932745878),(1621,73752887617114683532001430),(1622,125906699329705),(1623,1153061709118496990),(1624,1153061707440578750),(1625,122060220784775),(1627,382843356084346909),(1628,46733606690845),(1629,123705862881296),(1630,1108003719927685270),(1631,5838782483),(1632,1040449725517054102),(1633,110513268007062),(1634,98967322140813),(1635,35738289086496),(1636,71637415128354257066598598),(1637,1144000073769394261),(1638,134154714497229),(1639,10847144917140509089798),(1640,1148544913002610895),(1641,1918587496001439842308),(1642,53332622934081),(1644,51682885287958),(1646,1108007568553951367),(1647,995412629462950021),(1648,53330676531248),(1649,6510092336),(1650,4949482416688578056024804088381572),(1651,6510272577),(1652,262470492295739760873408970758),(1653,122060220457095),(1654,67625804152854),(1655,7563957791726800871560),(1656,138003609215111),(1657,125908847075529),(1658,981901280825409620),(1659,292766964349378577),(1660,17614360195767043513140630773060124676),(1661,118209647952019),(1662,9445881507354093740240),(1663,134155184283795),(1664,490925348289396781),(1665,9445746397716005118112),(1666,60755828229068605277044768),(1668,1062977070777794597),(1669,1049465172316979241),(1670,1026926275203768384),(1671,797212457570738214),(1672,7933032307332180639879),(1673,47834460635158),(1674,9408911461862038323398),(1675,589329584920792348176835461254),(1676,1148545463832068262),(1678,15089819494550180372486),(1679,53332018757692),(1680,51682885484566),(1681,53332622835729),(1682,53332622778385),(1683,1008928926910300366),(1684,50581092057133),(1685,47834259144711),(1686,9003056068993060839629),(1687,55617081739906142700634246),(1688,118209849327763),(1689,4362584093),(1690,53332622712861),(1691,35738288914461),(1692,1787976885251268612),(1693,1040457422434017446),(1694,53332622876701),(1695,1013406682913554568),(1696,1148544913942175945),(1697,1098994319904645284),(1698,2398355985748044619813),(1699,122060220211335),(1700,125908511531209),(1701,123708011643016),(1702,53331213131793),(1703,1148522921024938140),(1704,126455716831366),(1705,6789217066326187851933),(1706,631423777755100336306609701014),(1707,9445746381771073061040),(1709,1153061709118496958),(1710,58830784634918),(1711,1013428127954018461),(1712,139652338819167),(1713,702640713217318928),(1715,141302278135904),(1716,454907547729051716),(1718,53332622811168),(1719,17614238560735380151456110419145769004),(1720,252559716987521837668862312452),(1721,1144037465621504206),(1723,2150190453584585906418744278794244),(1724,8412679160296561352741),(1725,2150158272886700134584118252052486),(1726,1013420428419637398),(1727,2028404386586195586886435954900998),(1728,1008926177124515936),(1729,262470492037476332790507159556),(1730,17046929473),(1731,77378373754336014173970577),(1732,495453140527923222),(1733,454892702778335252),(1734,2495006284217980488453061087707180),(1735,586853704731351957705168593062),(1736,1153045214430625985),(1737,122060220399751),(1739,70126183868677649702387846),(1741,1918587497101152796676),(1743,130302598054029),(1744,77379443674448904067743772),(1745,140203236565158),(1746,135802035544228),(1747,53332622876737),(1748,9076870067985173766183),(1749,495453140528414767),(1750,12013199425),(1751,1013431426018943123),(1752,105015709794357),(1753,9076870067985174806567),(1754,9408852893623519715490),(1755,91266646589540),(1756,6789217026189516513353),(1757,53332018872340),(1758,12818505781),(1759,1099008066954502340),(1760,57181517570055),(1761,14965989461),(1762,3837251556495415607313),(1763,125907840344228),(1764,810739199237718068),(1766,2150150837085292667578302660321301),(1768,9076870068535266394247),(1769,56629010014249),(1770,6308945958),(1771,9076901588234025877654),(1772,10939580516),(1774,109408320004134),(1775,9445881521099197178046),(1776,1153061709118496863),(1777,56630687735849),(1778,468429893160902701),(1779,70126184003803232857030790),(1780,6308945939),(1781,35738289086512),(1782,1044949476249747601),(1783,6789217026188711108637),(1784,212949263467218831024366600196),(1785,122060220711091),(1786,4161232934),(1787,56631157776457),(1788,6107603012),(1789,55531444805705),(1790,32947139744644019507281964),(1791,2150098845719447346883892655210500),(1792,3837377666631099293704),(1793,3837377684775725506565),(1794,262463237744544753136515039236),(1795,9408870925062982385760),(1796,56631157776425),(1797,9408848375174713344096),(1798,77077839584549018143350918),(1799,7248240693),(1800,108307734503444),(1802,262474118076930293647676858374),(1803,468426593351049284),(1804,77077839557515874835800226),(1805,292768064666312721),(1806,67076048461901),(1807,1112516666678870180),(1808,11207614486),(1809,120960574365829),(1810,1040453574143418518),(1811,963863238788849750),(1812,10133946421),(1813,292768064666509353),(1814,262471398990104467996261335084),(1815,2150163226158014550623503847358493),(1816,34088216076307),(1817,67076719550524),(1819,1153045213155434665),(1823,77378373727307819205804189),(1824,1044941228771451043),(1825,9445602263833815416865),(1826,1044949476249747591),(1827,59379802447901),(1828,7084198295983431950400),(1829,127007486189734),(1832,1026943871617933408),(1834,1026919682362122292),(1835,53332153114653),(1837,981897982156275784),(1838,131407143452876),(1839,9039904516195933970589),(1841,436900846203306001),(1842,2150098845719558045365482201071620),(1843,29140413947945),(1844,3837251556495415623687),(1845,454889953395261476),(1846,1148544913941979311),(1847,87970997739653),(1848,8486313007608073199637),(1849,125357748715625),(1850,126459139391593),(1851,1035951070872674400),(1852,139653413142633),(1853,11207893057),(1854,73753182900152591254454440),(1855,139653413634153),(1857,12684009508),(1859,126459139653737),(1860,124809201172684),(1861,14942322109752514502662),(1864,1026935627428962436),(1865,32989308690452),(1866,51682885386247),(1867,896273505350877192),(1868,1031444175731146949),(1869,75566055071188231870718099),(1870,123160269340877),(1871,7674732831760427630725),(1872,51683154124822),(1873,3099179116718851145732),(1875,262463237855265752723526688774),(1876,55529364168745),(1877,262474118261451777580300820486),(1878,17614339982688731633137785590465757223),(1879,56628405936150),(1880,887268507200053349),(1881,9076870067984973611171),(1882,110513871986854),(1883,1153027620231151785),(1884,900812291363815511),(1885,105565935583399),(1886,17047216301),(1888,9445881521098727366875),(1889,454917443333464069),(1890,463922444773285961),(1891,9445881507353221144751),(1892,1153045214564942029),(1893,65894242622850078675615876),(1894,56630687899713),(1895,139648446504993),(1896,864776896872185889),(1897,77380034168461628520759328),(1898,810733701343641633),(1899,28412966872730374338822148),(1901,936859236700815505),(1902,828750302433910919),(1903,106114214813768),(1905,4665209255016674736903205031583810),(1906,2150187977402091431328198667976710),(1908,1035953271506542656),(1909,1026930679089012800),(1910,1035937878343753792),(1911,139653413404777),(1912,1035937877538447412),(1914,144296839149656702550584550842952958754820),(1915,4058752127208035762239),(1916,119860794826885),(1917,609138438975003871660595593416),(1918,3099179117818564100100),(1919,941327645646856260),(1920,2150185501824244315472405742198790),(1921,1008927826794610843),(1922,1148541614467727558),(1923,1031442525657587809),(1924,110513267851397),(1926,1108007568553976006),(1927,864790092689801323),(1928,1013431426018992285),(1929,3837138962656239099909),(1930,8560320682272401825812),(1931,262471398731841019023376564228),(1932,1639370194458026028),(1934,74357719601440902301991080),(1937,9076811512392852299977),(1938,3984965150914137202761),(1939,9445795929614452318384),(1940,557138912068617926376649146470),(1941,1026938374059794518),(1942,8781690632659889864870),(1943,1108010317802823878),(1946,76775866352537745550262422),(1947,9408884439714182652111),(1948,7416370328337436999816),(1949,604184865318429918686031954053),(1950,8265100723905849893020),(1951,140203236565127),(1954,14295867571),(1955,8560320691626237665413),(1956,15905554492),(1957,123314344747336098625716290),(1958,74357129229031411410845828),(1959,8302003187363263594628),(1961,532373460936253588940776022109),(1963,6510092348),(1964,12684369985),(1966,963875880353570880),(1967,633893309312767021187264168093),(1969,9408843898519966613556),(1971,1472735356159115308),(1972,141574580437445222013958393585373624475652),(1973,5574716196964148349401947209844673821326827269179486727618564)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21924d7cacd11e5 0x13cc27787cf073a 0x251a59ec5690986 0x21bc39588d10122) (w 0x1c54406858b10c2 0xb3c1c0848d09c2 0x2dd60b8885889c3 0x130c2ea8ed509c2)) (q (w 0x5bc3e744e18ad2 0x15a426185d509c2 0xbbc611886e89c3 0x12c43dd8b3d1b26) (w 0x176427088650bb6 0x138630e89048963 0x15a426185570ac9 0x12c4431804110c2))) (q (q (w 0x12bc27044b1897e 0x1a246df44b38966 0x155e5a58c16897f 0x146c2b2c02d076d) (w 0x34f43f645d98a32 0x2cf65b784548f77 0x173a5a5c0811891 0x118c6014b8f9daa)) (q (w 0x2e9e1678d869723 0x6dc1e7802b0a39 0x14761e489f2836f 0x103a1a2c6570689) (w 0x27ce21c8441008e 0x2c3a5d5c4c50b99 0x259c1d04b0f80fa 0xe825ebc3170702)))) (q (q (q (w 0x5f41d04c03862e 0x217a1d0c3170fda 0x27d40304c179a9a 0x15c2be8c3310c6) (w 0xe845eb8c0302ce 0x300c0c387cf182e 0x218a030cbd70742 0x18fc4c543a1992e)) (q (w 0xc5c4c487ec9317 0xc5c4c54bd780ea 0x2f5a4c5c06100ea 0x42408d43a18742) (w 0x179c25885e29807 0x305c0e68ab8982f 0x2194430886f0e5a 0x300c43183a10082))) (q (q (w 0xe8603a83171316 0xc5c6a6898d10bd 0x259c5eb806100ea 0xe840c387cf0702) (w 0xe8637a8ba280c3 0x17624c5c4211981 0x16fa2ecc4fb0b42 0x121c50980df0ac2)) (q (w 0x14941ee880d14de 0x141c29386d50d9a 0x150c37a886e8dab 0x217c28384190212) (w 0x2ae64d78858931b 0x1fb25ebce230ec9 0x305c2c7872d1572 0x2a3c2da810d17ae))))) (q (q (q (q (w 0xe7255cc50710de 0x1f3c42f839d89a2 0x2f5c03d80810ad2 0x164c5c74bd78eca) (w 0x21bc48a892d0b3e 0x2e3e5eb85690a0e 0x263404088150daa 0x3a5c2a146d590be)) (q (w 0x149c29286cd078e 0x2cc0318507171e 0x2ae443246d58daa 0x263236ac6d5131b) (w 0x53236ac6d517ae 0x23c0bd80c90962 0xe341988acd053e 0x1fb24c6c1710012))) (q (q (w 0x23c5b449af935e 0x21940c4811d0632 0x26bc1b88381131a 0x5842a88122931b) (w 0x1d5c39f80a502ca 0x2afc1c583470ede 0x4d44c687cf02da 0xc2c16d82dd135e)) (q (w 0x8c435885b06e2 0x82c0d28866814b 0x381443482a901b2 0xc3c16d82dd03ba) (w 0x2cc435885b0616 0x1cac300882e8247 0x19ec3ae87110f46 0x82410382a915ee)))) (q (q (q (w 0x4d443586c30606 0x48c437837706ea 0x5f408e894700da 0x1b5405980a510b2) (w 0x58607b87650046 0x1a4c53985390e45 0x7540ee88690e56 0x21bc0b0830d02cb)) (q (w 0x8c036812306d2 0x21640be811d128e 0x1b543b280f7014a 0x251c0b288588247) (w 0x1d9408e80f7014a 0x58643783690daa 0xd7c2768f631549 0x1cac43683af0192))) (q (q (w 0x20341b4886f0dea 0x21640be811d128e 0x23c36a80f7014a 0x48e3b281230f9e) (w 0x219c0d286830c09 0x774702886901b2 0xc3c36382db05ba 0x4744a381230616)) (q (w 0x8c435885b02fa 0x1d9405980a510b2 0x219a091c6d501ee 0xd4406c87110d06) (w 0xb740ee8e0510d2 0xc2c18786c305b6 0x259a06cc86b10b6 0x59642c8187151a)))))) (q (q (q (q (q (w 0xc0e2da872d182d 0x13142a8c5a31291 0x1c4c2ea85cf06a2 0x21940b5857d0af6) (w 0x21bc18686c30606 0x3641ba837702c2 0x1fb40b2811d128e 0x8c435885b0246)) (q (w 0x3dc3b280a510b2 0xb3c06440a58daa 0x29c441f40d9830e 0x105c43485ed160e) (w 0x12c4433845107f2 0x217c5378d4907ca 0x1b543b280b3014a 0x2c9c4a987ec814b))) (q (q (w 0x1c3c12e823b1652 0x1dac37d856d0e26 0x21ac42d86910f72 0x11dc08a816716a2) (w 0x17b448f88230502 0x219449680b30daa 0x1bd42a183f9151e 0x1fb2091c507014a)) (q (w 0x34943e78a47156e 0x48c434841710be 0x219437a85430daa 0x141c48a859f151e) (w 0x1bb439b4123814a 0x1bd465e812310ce 0x29428389150b72 0x48e4ef87ce814b)))) (q (q (q (w 0x1822052c0a510dd 0x1cbc0e6416184b2 0x95612a838c82cb 0xa2a181c72b16b9) (w 0x12541f846098656 0x1c044c244958076 0x2cf236ac6bb0e3a 0xa2a39bc82b082e)) (q (w 0xc3a130c32504c2 0xa2e1cd81dd070a 0x2f121c2c61f1dc5 0x264a211c423096a) (w 0x144438147578a22 0x21dc1a487f68a23 0x1e8e3778c668e07 0x1bbc0e483ed0c35))) (q (q (w 0xbac1a18a1a87db 0x21b60b687dc905f 0x3c62496cc970fdd 0x3a6430949538f6e) (w 0x218c50587f8930b 0x282c3fa498d9176 0x1bb44c249939156 0x126e662849a930b)) (q (w 0x277e27e856f0ef1 0x282e2c3858d0fa9 0x12fe37683e3097d 0xf041df865d08a9) (w 0x29be1ee812c9437 0x1c5c13b847d1291 0x31dc593838f0716 0x11c02289fa951b))))) (q (q (q (q (w 0x10343b38cce93f7 0x18d40f48360881b 0x7046d28cad12b6 0x1d9e32f83150be2) (w 0x1c42080c6c90201 0x1a0c362864d1bca 0xb3c648495b8d82 0x18c03684c30f96)) (q (w 0x2c41e68c3d0872 0xfe420e881d1012 0x29e45b0863f0cbe 0x20c46ec8a7d0d26) (w 0x64009801d02b2 0x2a4a0cfc37b033e 0x8440f817d0b26 0x3dc198834f0a82))) (q (q (w 0x6a4283830b1352 0x197c48888090f86 0x1bcc53e836d05aa 0x6744188dd9101a) (w 0x741b4893f02b2 0x207e47d80190026 0x18fc53cca7d0ef9 0x207c0cf88250082)) (q (w 0x191c6ec419f91f6 0x60c5fb481f8c9a 0x18a2566c5b51573 0x15b46b746298dea) (w 0x2bde6b685cf0ba6 0x1be435f8a610e4d 0x2d762878814967b 0xd1c1c482570e21)))) (q (q (q (w 0x15c14981ec96d3 0x3b1a149c6370982 0x1bc44a64b8f8e5a 0x27c60bd89f0929b) (w 0xb5a5e2c72f1c6d 0x143460442d78316 0x1f2633187c897af 0x12ca243c50f090d)) (q (w 0x1bc448044b38b76 0x2fde3268c3c9203 0x1e0a061c0110185 0x16ec270426184c2) (w 0x136026840c89c3 0x1ac2206c4751e51 0x19145a746b18336 0x17fe1e685fe8c8b))) (q (q (w 0xa921dcc3b91591 0x61447f42398472 0x89665e8224854b 0x265a11cc2390555) (w 0x2c8454642ab8776 0x30414680b08777 0x13bc1c840c18192 0x23fe7088f148f07)) (q (w 0x146438b848117e1 0x265e1a480e90b02 0x23fe020863f11fd 0x24ec58f867f1a11) (w 0x2a361a183c70a2e 0x7045e581ef0289 0x24620a2c5f10f46 0x371a0f7cac107f2))))))) (q (q (q (q (q (q (w 0x31e224dc6870936 0x159248cc72f0316 0x159628c851b1642 0x1a52564c66f1e1d) (w 0x30345d04b4f87be 0x11742b7839517d6 0xf045bb4bcb89f6 0x2c5400f801b002a)) (q (w 0x104c6e182929807 0x10431f8e5d1806 0xa4e1b681ef09de 0x1adc31a82891e39) (w 0x21bc54e88049813 0x126c2c88c090d26 0x1a1c5a786cd0dde 0x18fc27d829307be))) (q (q (w 0x7bc2f884ef0082 0x1ca437f8ec08527 0x24642aa89408937 0x22143978b4f8316) (w 0xa4c24d880515b2 0x5fc6e185e0981b 0x303461ec58909de 0x361444242938526)) (q (w 0x10473c8bc5187a 0x2a7442c4bc58526 0x368432488410bf6 0x16c448c45fb90fe) (w 0x38c2048996981b 0x344a204c4fb146a 0x265e0818ab50c42 0xc5404489571b2d)))) (q (q (q (w 0x104149863f0382 0x10240bf87ea92af 0x1026215885118f2 0x1f7c0bf80390ffd) (w 0xe6324892118f2 0x21a43d7833d11fd 0x265c2fa80410caa 0x17ec01c840912ae)) (q (w 0x13ec02085c3181a 0xc14985f50856 0x10265e285b10e52 0x17ee43f86491081) (w 0x23fe1b4816d0719 0x14641fc83c716b5 0x25042cf85690a62 0x13ec397818b1232))) (q (q (w 0x1f542b487969243 0x39e41e383df0a32 0x14c41fc8ac116b6 0x1924204829309f6) (w 0x5fc40249418082 0x16042ef85e10e52 0x255e2cf84ef0ad2 0x120438b834902bd)) (q (w 0x344c214849d0aca 0x17ec1fc8077151a 0xb42fb8b5b0fe2 0x255c28d8519078e) (w 0x14bc5e589211282 0x17d4215863f09f6 0x39c20afc0410526 0x3dc6be8cc3062a))))) (q (q (q (q (w 0xfe41e38d1312b2 0x57c1498ac10bee 0xe43948e788853 0x10a442880410b3e) (w 0x26aa01cc29302be 0x146405e857f093a 0xfe45ad83c707be 0x13ec5e580390a62)) (q (w 0x239c20485f50856 0x21fa01cc29302be 0xa4c0af80391242 0x2f2c2fe8ba08073) (w 0x57e020856f17d6 0x10401c81ef1ce9 0xfe461c85de8527 0x270c3598cc9092e))) (q (q (w 0x7bc64986930e52 0x10431f84fb0a26 0xe6149803909de 0xe420f7c97f1385) (w 0xa2431a42939876 0x102637986df138a 0x396c601864d16f1 0x126c13184dd09d2)) (q (w 0x8fc394863f0d26 0x3c01b8c128853 0x6f435e84e907e2 0x3a1c16086891136) (w 0x18fc11e8429173a 0x207c40e44298e52 0x39cc73689c48bef 0x1a4c61f8caf0e46)))) (q (q (q (w 0x13022fdc7290bee 0x834672481f89ba 0x226e35986bb0d0e 0x18642ed820f0235) (w 0x13a400d83f10ac6 0x1b3436c881f1136 0x17c02b832b0e3a 0x2714007805100b6)) (q (w 0x144c14881f3049e 0x15e39487230c3a 0x46e16a8589105d 0xd8c095817f0299) (w 0x3bc408d85630656 0x1c7470f81a10382 0x6c1f8809d0dfe 0x18fc26e84e909ea))) (q (q (w 0x18742fd8e87173a 0x370c3948723033e 0x144c02080390852 0x158a00bc00f002e) (w 0x5fc0a1412b8236 0x20ba1b1c5130b36 0x4ac1b185e502fe 0x6840e08ef105aa)) (q (w 0x1b641f8809d0c32 0x1a1c16686090d9a 0x1acc35d86d504c2 0x2e7431f800f002e) (w 0x67c30e85fb1d0e 0x17dc6e187290e46 0x144c02080390852 0x2f43238e5a802f)))))) (q (q (q (q (q (w 0xa5c16680ae817b 0x2be26e84c10d76 0x3a6a095c2d5105d 0x3bc4238812b0236) (w 0x2e740d081c10386 0x10401c80bd1d0e 0x18245ee85628257 0x18641e383f11e76)) (q (w 0x1c7436686d90256 0x2a8c05780bd0dfe 0x67c02b8017084e 0x13ec29787230c3a) (w 0x2e7439485f70c7e 0x10a46e185fb1d0e 0x5e02080390a26 0x15e3fa86470ffd))) (q (q (w 0x2be27d8041153a 0x1b9430c84950295 0xcac2c48e5f0ac6 0x1bbc17f412b864a) (w 0x18fc09580af1de2 0x17ec34c80bd1d0e 0x93c19483251b86 0x144c21480170d36)) (q (w 0x4ae02080390bee 0x2ae404e817f0291 0x70c77880af0236 0xc9409581a10382) (w 0x3a1c5ce819f0656 0x2f42fb869b049e 0x370c2fd80170d32 0x10401c85130852)))) (q (q (q (w 0xe409480ae8237 0x24ac0758056815f 0x3bc405785630b12 0x3a1c5ce81a10382) (w 0x1a6405e869b049e 0x2a9436d85fb002e 0x370c28984290236 0x1ca402080390bee)) (q (w 0x1a9c0078c12815f 0x387c30a83f1006e 0x2a9436686d9015e 0x1ca42fb863f0236) (w 0x370c2fd8e87173a 0xe402085130852 0x3b2200bc0170d36 0x2be6e180170e52))) (q (q (w 0x70477880eb1255 0x124402b86170342 0x5c34380af0b22 0x370c2fd8b9d1d0e) (w 0x10431f85130852 0x70462f40178072 0x2be2f886ef1226 0xe402080171595)) (q (w 0xec46de886e817b 0x62c18b81450596 0x1a9c118411b8e5e 0x2bc3b38615006e) (w 0x17c437789130382 0x17dc31f8513179e 0x2214020865310ae 0x2bc18a8bce815f))))) (q (q (q (q (w 0x18fc42b811b110a 0x194c01c8017017a 0xe400b88b90082 0xe400b80411dde) (w 0x23043248848802f 0x1bec2a587128073 0x2f62658572815f 0x21e208dc2530c09)) (q (w 0x812094c877002e 0x4243f9412b9686 0x16d466e414b820e 0x110c60442978dea) (w 0x1bdc31981c90382 0x195c6df8c6b0be2 0x188425243298dde 0x109e1a18a9a86c7))) (q (q (w 0x10a613e82850c5d 0x129621f80330879 0xb541858a8705d9 0x158e25985e68a97) (w 0x15ce2f1848d0bcd 0x1fc22edc0810229 0x77448345fb9302 0x24c79c46a78c92)) (q (w 0xb2c18b83b08dab 0x13428e82948ecf 0x32fc57e8d130c42 0x13602084fb01fa) (w 0x292214acc151de9 0x27ea310caa10dd2 0x3a9c495481f8086 0x1cac5aa482f9352)))) (q (q (q (w 0x244e20b8dec9137 0x24862848587125d 0x1bc455080351a85 0x255e3678bd29283) (w 0x33a24acc6d31a85 0x147c28d84fd09fe 0x221e084888692ff 0x2a3a4cbc3131495)) (q (w 0xae24d5c1070a1e 0xe9439049fb86e2 0x2a1e3208b569493 0x2cda54dce031345) (w 0x2a6a54ec56f0afe 0x2a6e32886c50796 0xf2c2bf86c5138d 0x2ae66ee8542954b))) (q (q (w 0x173c2d283a70bb1 0x21844358aaf0c9e 0xa9c5f145d990c6 0x9bc24c868c9583) (w 0x7340ad8c1684df 0x1ca4491415b8e52 0x2cde2cf8da68933 0x1a3c349891710d1)) (q (w 0x17ac6d98206922f 0x2d0e3288ec30356 0x14924ffc9ff0615 0xb1c15e43eb87d6) (w 0xb1e25b89c2857b 0x25225aac6cf0e39 0x21c5234b578b52 0x20542728be0948f)))))))) (q (q (q (q (q (q (q (w 0x143c5a584190b7e 0x20342a0853f02c6 0x118c2368594902b 0x117c01a899e96f3) (w 0x1dc44a9445f8dca 0x11843428bea92a7 0x1bb4635499f8f6e 0x28160498a049743)) (q (w 0x2e925e2c4ff01dd 0x30e43934ba580d6 0x2d0a5e5c6e109f2 0x2d0e5d2806b07f2) (w 0x2192048c72b0121 0x167c2da8ba59b4e 0xfe406e81ee979f 0x9ec581870e81bb))) (q (q (w 0x2d341c6868504ea 0x2dcc63b894906e6 0x20520f7c7910f6a 0xeec2ea43738cd2) (w 0x2c0e2be83490777 0xe3413a827b0c5d 0x11f4387427b8852 0x21ba317c5790b9a)) (q (w 0x24641f88610122 0x2f4e68981770b05 0xb45bb83f90bb2 0x146c28c886910de) (w 0x19243298e550aea 0x216c4318aaf09f6 0x217a2ecc83f10c2 0x194c72a88691a82)))) (q (q (q (w 0x65a557c83f0c92 0x9ec39e4bdd82ce 0x2fc41ec804b0efe 0x3345ee83a718ee) (w 0x15d4593886b01ee 0x12e42f885910c2 0x1b0c4eb8a370815 0xc341b784a70c46)) (q (w 0x12c6c4830f0d4e 0x21ac28d851911c6 0x774430857510b2 0xc345ea862c8097) (w 0x9ee36484f90d8a 0x208c2f686451ed5 0x238c1e9880f1752 0x9ec28d85190096))) (q (q (w 0x217c5bf886903ba 0x15d4297885b10d6 0x218441f8bcf0dea 0x21642ec886f155e) (w 0x5dc6cd828a8097 0x100c21684310baa 0x28dc4a9428b8aea 0x1b1c35f8c150e1e)) (q (w 0x1464471828b0c5a 0x77413d851b138e 0x21842ba8b2710d6 0x1be44e58dbe8517) (w 0x3c7414887270d9e 0x37241e386570be2 0x21844e3851910ce 0x10b643788690d26))))) (q (q (q (q (w 0xc24218c36f0e79 0xf3478c8e050f62 0x306c604451b879e 0x1a4c32b85f116ee) (w 0xe0c5fd894892a7 0x2d0c702830906de 0x146c4a9886712aa 0x27ac3878a370cfe)) (q (w 0x1b2436084fd09fe 0xa2c4348693085a 0x1bd45e78aaf0096 0x176442d886b10de) (w 0x20fc4308575164e 0x12e432809110b2 0x24638786c10ac9 0x2b12145c5a710c5))) (q (q (w 0xa2c51283f916ee 0x294431886f0856 0x12c440c428b90ce 0x196461d889b0396) (w 0xe0e331880d097e 0x148a216c1030d4d 0x113c22a84b108be 0x10b41fc83e30dda)) (q (w 0x20fc331838310d2 0x21bc433828b10be 0x2b92145c0a510c6 0x33641fc886903aa) (w 0x40c2d385371c12 0x10b605288630707 0x37a41ba895b1c09 0x169c6908cd90a66)))) (q (q (q (w 0x21a43798b430206 0x10b442f891714b6 0x21ac05288630516 0x20fc432804b10b6) (w 0x339c431428b90de 0xa2c42c804b014a 0xe0c437428b90ca 0x194c42f80b310c6)) (q (w 0x12c432828b107e 0x2ce34386b68097 0x2162145c72b0ecd 0x1cac46d438399ce) (w 0x12c4068383085b 0x21942be87ed10de 0x10b464a87ec88bf 0x2194437804b101a))) (q (q (w 0x5dc581445f88be 0x219422f83828963 0x2945d288608707 0x1eea22fc38310c6) (w 0x203422f8859085a 0x2194430886f0096 0x117e1c18863014a 0x12fe0b5842d0fd9)) (q (w 0x21bc025880d0859 0x2c045fe8b388a37 0x29c440a83c701ee 0x12c42d886b0cd2) (w 0xe9c2cf886f0dea 0x15d42ea84a10986 0xe0c43180a510c2 0x21943f6851b10b2)))))) (q (q (q (q (q (w 0x12e438a45d988be 0x218c37a81630a7e 0x117c2cf886f0706 0x2ac5ae85468cb3) (w 0x167c43786f50972 0xe0c431876508be 0x16413980b08157 0x1c542a48ca91292)) (q (w 0x3243b280950156 0x5ec1668a09161e 0x217c26887cf010a 0x175426184a10bb2) (w 0x15d45938c77074e 0x21ac3f6851b10b2 0x21bc025886510b6 0x218c052886108be))) (q (q (w 0x2b6442c40598706 0x196404b83a10157 0x117c2cf886f101a 0x28241c1886300b2) (w 0x12c04282cd0192 0x17542508b02812f 0x251c058c349015e 0x117c02581f510b6)) (q (w 0x29443080590aee 0x146e432838310c6 0x16404b81870155 0x117c42d80b0812f) (w 0x29443080590aee 0x2ae432838310c6 0x218c37a83730095 0x117c2cf886f0706)))) (q (q (q (w 0xb2c32f889a8163 0x15dc04b812286e7 0x218c052886100b2 0x2c442f88650706) (w 0x218402c85771392 0x21941c18863014a 0x1fc0dd8d2e80b3 0xe8411e80590eca)) (q (w 0x2ac42c80610596 0x21bc025880d0a36 0x117c2cf838310c6 0x219440684be80b3) (w 0x2dd402c886f0096 0x56c025c86500b2 0x218c2da8c1680b3 0x1ca402c8861002e))) (q (q (w 0x5fc4d740598096 0x2164437804b00b2 0x25e797832e80c3 0x8a4118805103e5) (w 0xb0433281bd014b 0x259c02c886e8157 0x12c2e180610702 0x16624585248097)) (q (w 0x1864648d3d0ff1 0x6e422d40b18b3e 0x3adc41288d311f6 0x234c05880fa8247) (w 0x62c1c980551176 0x2c6091882506ba 0xd6c16589db1399 0x352c41d8e2682b7))))) (q (q (q (q (w 0x232c6f788bb00aa 0x3ad4456815b0cca 0x2c41d88a5d0532 0x48c1ae89e90ff2) (w 0x2c61658313104a 0x2c6058872b11a5 0x293a091c1d70255 0x265c025412b8b6e)) (q (w 0xa662db8d0282b7 0xcbe6e3879b0f91 0x1a4c2f886571e39 0x16c449243838de6) (w 0x12a25fc58708bf 0x1974149451b93d2 0x16dc5cd429389de 0x137c69345d98b62))) (q (q (w 0x2f5c602801a8cb3 0x17c432b87a28e2b 0x1d9e0ee8d888ecb 0x25a080c1011625) (w 0xfaa04bc6f7082e 0x41c02e479b8b1a 0x1f3e084898a8f77 0x18823f6cabb0095)) (q (w 0x240a310c6f1021a 0x3c6428f480d85ba 0x206614881f2902b 0x1bfc2dc898312a1) (w 0x21662b48a00907f 0x180442dc4811815 0x14646948b1f0e2e 0x38cc50186c101da)))) (q (q (q (w 0x149242fc2d50aea 0x21762b4870d10ba 0x302a430c7470e4d 0x279428f802f0c02) (w 0x9f46bb48639256 0x219616a852d061a 0x219e37a85b902c5 0x289a141c58d0505)) (q (w 0x330a434c6f1190a 0x22449e486b820e 0x236e24b868c90df 0x240e32e841717d1) (w 0x17a21edc2c507b5 0x231a48bc5e70aaa 0x256e4698953802e 0x259e3fc80170fed))) (q (q (w 0x260e5cd801719e9 0x11d24c5c23d0d19 0x5c4604475922e 0x97c0a149af919a) (w 0x1bb45b2425f86be 0x27a60e2845a93b7 0x28062ba857d0fed 0x30aa288c511003d)) (q (w 0x21745734a098d86 0x1074270485d8352 0x13ac2f44a378d3a 0x293e1a3877089d7) (w 0x288252dca0905d9 0x12ec31b485990b2 0x16442c480149443 0x17ee27785fa94bb))))))) (q (q (q (q (q (q (w 0x29c634986df1bbd 0x50a4c5c98b0d6d 0x2bc5814aaf9e06 0x2b16136868c9577) (w 0x1c5a581c5a11d41 0x28e45e04b0f8afa 0x12a5b2c58716bb 0x337c1f54b499692)) (q (w 0x100429b43eb802a 0x9d43b14401820a 0x414015873e8ec7 0xbac17682190a9e) (w 0xc4d9830d197e 0x20341874b7585aa 0x2efa406c0030616 0xfe421d4ba58d3a))) (q (q (w 0x2efe1a18e2a8877 0x1fbc51f846f0bc5 0x48c5898f0088df 0x2f3e0d482d50006) (w 0xcd2434c8690095 0xbac19ac003069a 0xb0c09c8a3297ab 0x39407683348273)) (q (w 0x76628481d88587 0x2ed25ebc3311a3d 0xf344244bdd8dca 0x36bc1e04be1908e) (w 0x138c5f44a5d94ba 0x2f8e00a8eca89c7 0x1fe2571cae31081 0x2fc643c8be98692)))) (q (q (q (w 0x29ca275c18309d5 0x6c5f14bfb87f2 0xcce1998e1497c7 0xc32171c2e30a21) (w 0x331a288c2d517aa 0x34043884bd586e2 0x145c38b4bfd869a 0x166a28bc9e705da)) (q (w 0x118c2ef85e702fe 0x163c67f45df88da 0x227e27d889e9807 0x13aa218c36b0861) (w 0xf946f344eb8b22 0xd761ae804a980b 0x1c82507c57d141d 0x12c604c6cf0442))) (q (q (w 0x150407b8a7b144e 0x12a605c5070dea 0x1b3c37887210442 0x1c841b48630981b) (w 0xd3c5c685270ab2 0x3dc60681350b86 0x15f437a85070a82 0xd6c48e8c848c63)) (q (w 0x149c2ac872111f6 0x3034318804b171a 0x170c1c088091816 0x150407b8cdd026a) (w 0x283c39585070dea 0x1a043c9463190ae 0x39c69587391afe 0x1c5c36086fb01c2))))) (q (q (q (q (w 0xd3c6948713157a 0x292408e491d85aa 0x209c5a589010db6 0x2e321f1c3e318fa) (w 0x2872480c6e10dfe 0xd3c48e8713093e 0x18c464b884a941f 0x28d41a987388c63)) (q (w 0x1b2406980ff0e26 0x784184830f0d86 0x1dc45bf837710a2 0x118442382510ef6) (w 0x16a426883a10f26 0xe9c3e6859f0b46 0x59c0c387350baa 0x20cc0258b29132e))) (q (q (w 0xe0440488531086 0x34e72b884b0aee 0x268a1a9cb110a59 0x34c424477b8aae) (w 0x19ea069c8570c62 0xc2c296871105b6 0xfe465480f71556 0x39d43f3891f03c2)) (q (w 0x214c33f8689109e 0x20241d082510702 0x2b54428872106d2 0x1bd437f871d0d1e) (w 0x17d444146318e56 0x9c409e8996943b 0x202450e884f038e 0xe8402582c506be)))) (q (q (q (w 0x1bfc28685671012 0xe7209ec7eb0c62 0xd4c09e439d8aea 0x143437f872106d2) (w 0x53209ec6f50e56 0xe841af809b02fa 0x1874585414d9012 0x19aa1a9c72b0d32)) (q (w 0x10744e086b90d12 0x1a641a984e1095e 0x1cac09e814d0faa 0x20241d082c50fd6) (w 0x123425987d4827b 0x1ae437c89ca829b 0xff425643538e3a 0x267c05385a9098a))) (q (q (w 0x309c2038d1d0eda 0x17d40e3804b1256 0x9c4424866b0342 0x26c2c984690d7a) (w 0x21445ce84770d16 0x1a3c34c86930faa 0x210c423814d06a6 0x15a412886f510a6)) (q (w 0xecc2968946814f 0x17345fc816702aa 0x3d9a1fec3810baa 0x127c4d183d11646) (w 0xf540f181e107fa 0x17b44b787e7123e 0x21244278e750342 0x26c2c987c904e2)))))) (q (q (q (q (q (w 0x1a643ea84770d16 0x94439588530d1e 0x10ac2b482c506be 0x5341a9409b90a2) (w 0x2dfc04d85690dea 0xd7c395852f014e 0x26e40483a1058a 0x23444a38e2910cd)) (q (w 0x156439083690702 0xe84162813d0136 0x1cac37a87eb1012 0x13146bd897e8137) (w 0x2540648087108e 0x130c3e689df059e 0x173c2e6816f029e 0x11dc42988430aea))) (q (q (w 0x10f2053c0ff02fa 0x3a6403188471ce6 0x4544b283f9078e 0x21242c98c6f0a4a) (w 0x3dc0be87d5014e 0x2a4c312871e814f 0x141c66689650d9e 0x5f439586f50b26)) (q (w 0x324262859c827b 0x277c3c882cf012a 0x544261876f0f9a 0x173c2e68d2902de) (w 0xddc09e88490aea 0x29c296836906ea 0x5f44cb804b05aa 0x1bd440488531086)))) (q (q (q (w 0x16ec2dc87d508ee 0x26e3f5809b0b3e 0x14b2053cbdb0095 0x4f62ea8bf902aa) (w 0x26e42b80d30135 0x210c4238eb903c9 0x2ff44a4414d90a6 0x265c428804b080a)) (q (w 0x18bc0a6817d15ca 0xfe40ea837506ee 0x14dc66c830b0d82 0x243c74a85331606) (w 0x214c42185a70206 0x17f42b2414d9012 0x55627d8e1d0e1e 0x55436183630619))) (q (q (w 0x120c0268d13005a 0x1362ba8041113e 0x1fac04d814d1095 0x14a204dc85701a6) (w 0x282a069c6cf0dc2 0x5362f385e90b6e 0x282c3ea85b10bc5 0x5360e6814d09ba)) (q (w 0x26c426872d0316 0xbbc611415590ae 0x13a43ea849b1802 0x1bd40c582d714a2) (w 0x212400b884b0b6a 0x26c426872d02aa 0x5c424415590ae 0xb5c0a6884b03cb))))) (q (q (q (q (w 0x13bc42b872d0316 0x26e04d884d02aa 0x34420aac65d0899 0x28ec27142718822) (w 0xd7e32e878285df 0x1fac4208ae311e5 0xff66af804a86c7 0x1c7a226c0171095)) (q (w 0x26d213cc69b04f2 0x12a234c46d0b72 0x15b42e742e185c2 0x138637686ea895b) (w 0x12a271cdbd075d 0x94c4a543138626 0xcfc108838f1856 0xb5c39684b28423))) (q (q (w 0x15660848b7c867f 0x12a0e2c1c50095 0xbe402541b98372 0xbf617e804a85f3) (w 0x12a17dc2fb0095 0xd6c025435586aa 0xbfe17f804a86b7 0x12a17bc2f70095)) (q (w 0x1bbc025459d8de2 0xc46188804a8c4b 0x12a18ac3150095 0xb941b341bf837e) (w 0xb7e16f804a86cf 0x12a1acc3590095 0x71c02541c18382 0x7260e4804a838f)))) (q (q (q (w 0x72a18cc2e50631 0xb940e841cb85ca 0x74e17281d283a3 0x12a318c92f0095) (w 0xd84025466b9562 0x1bae556804a86c3 0x12a377ca650095 0x29ec02546f19566)) (q (w 0x247e50f804a8f07 0x12a497ca8b0095 0x29d4025494b9466 0x268e53b804a932f) (w 0x12a123c2e5048d 0x1c9402549b595da 0x2a6054804a8e4b 0x12a3ccc7990095))) (q (q (w 0x209c025483b9076 0x2706596804a904f 0x12a4e5cb190095 0x292c0254a0b986e) (w 0x49e093804a943b 0x12a50fccad0095 0x33ec0254a33990a 0x24d649a804a9497)) (q (w 0x12a532ccab0095 0x1d0c025480b9016 0x29d65ef804a8e87 0x12a2f7c5ef0095) (w 0x154025463b8c76 0x29de574804a80ab 0x12a53dcc530095 0x295c025481b9036))))))))) (q (q (q (q (q (q (q (q (w 0x2a2e6dc804a94af 0x12a556cdb50095 0x386402548839106 0x3ee07d804a9563) (w 0x12a462c8c50095 0x24f402540d581aa 0x1d6e3ad804a927b 0x12a408c8110095)) (q (w 0x36940254ab39aa6 0x2bb61728e7c95d3 0x12a588c2e51b1d 0x3d1c02549ef93de) (w 0x2cb67a9804a9633 0x12a5becc1d0095 0x3cf4025419d833a 0x116e22d804a97b7))) (q (q (w 0x12a0cbc2e5032d 0x87c0254bdf98ca 0x2fe17280be843f 0x12a526ca4d0095) (w 0x99c0254807900e 0x25364a6804a84cf 0x12a564c2e51591 0xfb40254145828a)) (q (w 0x1e8e3d1804a87db 0x12a172c2e51319 0xca402549219242 0x255e4ab804a8653) (w 0x12a4acc9590095 0x37bc02549419282 0x2c6058804a931b 0x12a4f4c9e90095)))) (q (q (q (w 0x21bc02546218c42 0x1d963b2804a90df 0x12a09cc1390095 0x6844d0404b87c6) (w 0x3e40d3833487c7 0x14b44d98abd1256 0x30061c188cc9343 0xb5417284f112b5)) (q (w 0x13c641283170162 0x302e49582c3040d 0x2ab24d0c2c31341 0x26845564c0d9366) (w 0xcc44ad8825119e 0x3034278884b1176 0x26864ad88250662 0x30364ad88251559))) (q (q (w 0x7741478ddf1199 0x1be418983090762 0xdec2c087130d86 0x30341ae851b12ce) (w 0x212c45d818b104a 0x26844ad872d09e2 0x2c8c28a8712981b 0x1d0470287950dfa)) (q (w 0x3947338ea903b6 0x26cc6e98abd01da 0xd745564c1385aa 0x303260bc58112ce) (w 0x223c46789a11826 0x2686278884b1176 0x256c45d8825182d 0x23345588dde981b))))) (q (q (q (q (w 0x1b0c37c830d03ba 0x212c4128c0d0e26 0xda44ad872d09e2 0x1e545b54ab19342) (w 0x77437e8d1d0e26 0x3aa41868e0503b6 0x2af407680e51cce 0x223c4678ab105aa)) (q (w 0x1e56278884b1176 0x69c155870b190d 0x1db45c2892b032a 0xc4c0ee834d0586) (w 0x212c45d88cf04fa 0xcc41d6831d09e2 0x62c4d083690f2a 0xc4a0cac95b0e5a))) (q (q (w 0xeb40ca830d05aa 0x1cb40c587950662 0x6564d0836912b6 0x256c0c5882502b5) (w 0xec468781128e17 0xdd41bb876e8f2b 0x3e40ca4ab18e7e 0x2dac62a8ab096d7)) (q (w 0xc143858e6701fe 0x13c442589a1032a 0x65645d888f119e 0x4de1ab839f026d) (w 0x1a1c35e848b0c2d 0xe7e2be891c860b 0xe7c2d28a0f0b99 0xc2be87130cea)))) (q (q (q (w 0xd6417f439f869e 0x156c097435985be 0x1af64d1861889e3 0x1c9a385c337149d) (w 0x1a743308f2d14d2 0x1b94370853f194e 0x247620b86f70a7a 0x26867028e690e7d)) (q (w 0x2c2a507c18b14ad 0x16d424c4a4f8a0e 0x28ee51d8b6b91d6 0x303620c81090a7d) (w 0x141c5278a3911d5 0x304c51d840c9827 0xf740c08b6a881b 0x5641df440d881a))) (q (q (w 0x1c5429283e5081a 0xa0c28385270d9a 0x58c06b856687cb 0x3c8c1f2801f0b5e) (w 0xa0c29386cd0d9e 0xb2c62343e58a0e 0x41c2a2440d8e5e 0xf942c68587003e)) (q (w 0x141c48d846a8e2b 0x32cc0ac8411153e 0x28ee38a85b31826 0x541e08f051629) (w 0x1c5451d801b1332 0x141c1f285870b1a 0xfe4530861c87cb 0x1ca42da8a7f151e)))))) (q (q (q (q (q (w 0x46e12b811a8e2b 0x6fc3d6841917c9 0x21ac16586690462 0x67a51dc3130112) (w 0x1c7c00d86b90d16 0x1cac65485bb0d52 0x1a3c46384c30dea 0x167c500880f0ba2)) (q (w 0x2bbc5f2816712d2 0x1064443866b0a7e 0x2084007810900ee 0x212445f83130702) (w 0x1b3455c45d19476 0x41c170850f14ca 0x3da461746a9917e 0x19145948ba9101e))) (q (q (w 0x28043fb80f7120e 0x2044b4817d0232 0x1aa43d6802314ae 0x190442481dd0ba2) (w 0x230c45f8a3b0bda 0x10ac18983811116 0xfb404f45d18a5e 0x5f40c3835b1b3e)) (q (w 0xf9c22d803f1346 0xc4c0e48a570102 0xfb60c3815a813f 0x4dc56e8687117d) (w 0x4de46882d50662 0x1f6416783ed174e 0x28042e98d250986 0x1cac41088ab0b9e)))) (q (q (q (w 0x22fc5db85d08d53 0x230401c81dd065e 0x7d441086a915e2 0x13b409b40398e56) (w 0x1fdc16783ed174e 0xe40b7816b0fb2 0x22f467a872b1042 0x167c2da85b90b76)) (q (w 0x231c41083a1127e 0x1bfc2dc871c8073 0x43c17e41378dea 0xcbe54f8df30a7e) (w 0x218a2b1c5b50ac5 0x2f1a354c9e515f6 0x155c558417582ea 0x218e36484ff0612))) (q (q (w 0xf1c443cef908a1 0x9344a485491602 0x2ea47b488630646 0x8c21586451046) (w 0x9362f681dd0c9e 0x2cfc1b48bcd0779 0x4e618981388647 0xc2a12fc24104bd)) (q (w 0xc320a7c14f02a2 0x8da2a4c1db01fe 0x28ee231846d0b36 0x16d416b848d1249) (w 0x24965b885fe85af 0x90e328806b0485 0x30c2492c3cd1249 0xd6436e8cbd021e))))) (q (q (q (q (w 0xec01e82f705fe 0x141c3c18bb51782 0x184a530c59d03b2 0x29961ef86870cc6) (w 0x352a53fc4850d09 0xc4c31d80551c4e 0x19f45c78b9a951f 0x15545244a9f9242)) (q (w 0x183c2938c5715d2 0x2f6c28483ef077e 0x24046a783131736 0x146c54f835d0dda) (w 0x16f43904a49904a 0x1b6c1e18c57074a 0x119c7a28ccd125e 0x24046a783131492))) (q (q (w 0x146c54f835d0dda 0x183c4ac4a49904a 0x118c2368bdb171a 0xd7418986ed1492) (w 0x11b6412851b153e 0x233407b86c317fd 0x328437980df0e26 0x24d474c860b0eae)) (q (w 0xb84133850b09be 0xcc4547884b043e 0x146c54f88c90afa 0x1bb41ae87f9104a) (w 0x196402540df8626 0x1bb4480831319e6 0x12c6a688ac8097 0x1f0c62b81870fb6)))) (q (q (q (w 0xc4c06f846d1632 0xd743fc8d4f151e 0x209428d8a9f1192 0x1cac15d83aa8097) (w 0xb7c47d824f01bf 0x12c17b82fb038e 0x12e18986ed104a 0x5f44b58d4d0ff1)) (q (w 0x12c469446d90f2 0x168c3c8404b90f2 0x137e2ea85cf0996 0x61c2ea84d10fb5) (w 0x10c4515460b82ce 0x2607680091352 0x274c1a18a8d1a3d 0x209450e44318aea))) (q (q (w 0x3004795460f9b62 0x26ca32cc84b0c92 0xa2a140c281050a 0x1e52145c8d30c1e) (w 0x23340ee89f901ee 0xec415d8c3b0cb2 0x212c30788250e56 0x209450e828b11a6)) (q (w 0x389c08e428b91a6 0x3d5c464460f8c76 0x12c31288250446 0x1fe4479804a8f2b) (w 0x3dc76e47958f2a 0xdc415c830b0fb6 0x25340e482d30f86 0x1e5419882f705f6))))))) (q (q (q (q (q (q (w 0x12c312860f1096 0x12c64f8a1e8573 0x1f6a307c2b902ce 0x28760bd890193f6) (w 0x1e5450e8be90095 0x12c15c860f1096 0x3dc03981188097 0xdc44fd830b0fb6)) (q (w 0x72416982e10f86 0x287c17b82fb1096 0xbea15cc3310c4a 0x59c089460f85c2) (w 0x18ec71382b911e2 0x16c2a682268f2b 0x18ec71387950216 0x234a31dc2b90382))) (q (q (w 0x77446681d51b46 0x3dc187863b1096 0xae4478463b86e2 0x18ec0b381168573) (w 0x61c14542b98572 0x21e231dc2b910f2 0x2e4a3cac2b90516 0x1b04389870f06a2)) (q (w 0x2bfc2d484cf0aca 0x15dc030860b0baa 0x1e540b3817d0ff2 0x654464863b0fb6) (w 0x12c45d82b910f2 0x12e2fa888f119e 0x309c70781a914fd 0x68c55840618466)))) (q (q (q (w 0xb5455e82eb11c6 0x399c0348ab08467 0xa7c167839b0fb6 0x3e41198331075e) (w 0x19246e989f90a92 0x1cac44788cf03ba 0x19fc576406985aa 0xcc417587111af2)) (q (w 0x377c1d786cf0df2 0x1a44668c3b0d26 0x212c16a872b104a 0x18f421d88ac80d3) (w 0x1ae42f5865d0986 0xb433f86070d6a 0xcd2119c0250ee6 0x1bcc11942b9919e))) (q (q (w 0x35e47548d8b0572 0x75434983831196 0xc2c18488cd01f2 0xe5c1bd86591ba6) (w 0xc5c425806906d2 0x20940ad828b05aa 0x35e441740698e56 0xdec184838303ae)) (q (w 0x212c44788cf06d2 0x1be44c8423385aa 0xb542a482331bbe 0x8ce349884b0e56) (w 0x9a411e89971e39 0x197435a89cd158a 0x12c23688ad15e2 0x1bcc34982330626))))) (q (q (q (q (w 0x25ac39588251876 0x61c3ed817d0ff2 0x3b4a119c87900d2 0xda4184813b0cfe) (w 0x26d215cc3130756 0xae45e48a950d9a 0xae6189872b104a 0x1c4c38b82731b19)) (q (w 0x1a3c15c83310a36 0x19145948a411752 0xc4c02588cb0afa 0x7744478825119e) (w 0x69c55842b99096 0xddc07c882f0346 0xb546e989f90a92 0x8cc46681dd0572))) (q (q (w 0x25ac0b3888f119e 0x21e4034817d0ff2 0x1bfc5cd42339096 0x1a6c4c78ddf145a) (w 0x23345bb837b0576 0x192479586590ca6 0x1cac42582330c7e 0xd3c587423390f2)) (q (w 0x2b1c1c1c67f0573 0xe5e05882cb0e56 0x26cc4fc80f91561 0x2c4430281d5035e) (w 0x1c8a21dc6b50cfe 0x11b44564565833e 0x155c21d866908db 0x232c32085ed1776)))) (q (q (q (w 0x1f6c395888f119e 0xb541658317030e 0x1fe41cb88cd0162 0x10ee43c896b02fa) (w 0x10ec33283830d69 0x5f43fc896b0e56 0xe0e43c80b10596 0x67c0d08e831d6d)) (q (w 0x1cac33280ab014a 0xe5c05882cb062e 0x296034817d0ff2 0x1f9c0ea8eb508d9) (w 0x1a3c34d80a51196 0x8cc1cb88cd0706 0x5f40c387f90fb6 0x1a643c806912d6))) (q (q (w 0x1fac2e785a51575 0x296425884d15c6 0x25d44d28b4b1131 0x2c624685988157) (w 0x2ac24684d917c5 0x2ae67989750a12 0xf02119c1671865 0xe0e22c844f00ee)) (q (w 0x253a055c0ab18f9 0x2f8a1cbc72b033e 0x2e7a21dc50b0a12 0x3d2430b444f8db2) (w 0x12363958bf488db 0x292284c8fb0e3d 0x21043f581771086 0x13bc10d40a5909a)))))) (q (q (q (q (q (w 0x182e04d88408437 0x5321b1c09b06c5 0xd8c0bf88570e52 0x18ee3948cb0829b) (w 0x5344268ce70c15 0x1b667ab884c8cb3 0x26c4208343029a 0x1e5637a88568ee7)) (q (w 0x5c41b88b6714c1 0x41c3d383ef1382 0x141c0a6884d0212 0x226632c884b0f06) (w 0x1f5444c87951979 0x212c2838ccd03b2 0x21043b9859d0cb2 0x215c05189148f2b))) (q (q (w 0x2e3438985550d86 0x17bc420879515c6 0x5343b9859d0cee 0x26c32c884b0a0e) (w 0x5362c98bf28147 0x175425884a11a69 0x19662be87130df6 0x212404d8da71081)) (q (w 0x16d476447738146 0x11a43cb87d48f2b 0x16d430f89230dea 0x38b45cb47958f2a) (w 0x1ca43ca48999292 0x1dcc42688570f2b 0x21243b9884d089a 0x2a8c3ea47738146)))) (q (q (q (w 0x195c349849b0e52 0x212400b884b068a 0x369c424494f8146 0x2104426896b8146) (w 0x214442b809b129e 0x143429e47738ee6 0x25d620b86f70b3e 0x215a4c8c69310ad)) (q (w 0xca24cbc70f170e 0xa4421889970cfe 0x21044c886351e3a 0x1bdc2f887730b3e) (w 0x26c05188490aea 0x21344a78856932f 0x10e24a7c657132e 0xe2a4cbc3c90996))) (q (q (w 0x34b42df425584aa 0x186401a845508b2 0xf9c28686e50da6 0xf0a4d2c8090cc6) (w 0x202428789a5181a 0xbfa4d2c7730b3e 0x1bfc2b3813f15c2 0x72401f80990faa)) (q (w 0xf9c3b9859f0c4a 0x20407b8b0b0a5a 0x337448a81070f4e 0x1dcc2cf83710dea) (w 0x269442b809b1082 0xcc416982fe807f 0x18940e4838b0616 0xfc3f581690682))))) (q (q (q (q (w 0x210408387a706e2 0x3dc37a8cdd0136 0x167c42b89a5122a 0x14745c9403f8ee6) (w 0x27ac58f80af04b6 0x210c42983431276 0x28c42485750bea 0x5c40f74099908e)) (q (w 0x210c42985a3027f 0x212404d88410aea 0x9466941698146 0x110428f84ff0806) (w 0x147426589970962 0x7be2ba845d0792 0x210c323809902d2 0x21044a788510ee6))) (q (q (w 0x212401f88470136 0xfe3b985a90146 0x215c01f87951099 0x19e201fc94f10a2) (w 0xfc4258773002e 0x79201fc0a31092 0x1ca42b140998146 0x5fc04c884b10ae)) (q (w 0xd8c2c885890faa 0x1242964169807e 0x34a400440499366 0x261a189d305aa) (w 0x6d43b087b70d09 0x1b0458f851d1276 0x3b41a185f51c66 0x1b0c69441b593a6)))) (q (q (q (w 0x21041a18e33036a 0x15a405188490136 0x5a44268847007e 0x7960b486d8836b) (w 0x37442ad8a4b0f4d 0x26442ca81c91df6 0x2de432b86950c32 0x18940b480a3007e)) (q (w 0x2aba1a0c5f1036a 0x11762cb84950922 0x11741a086f310ad 0x1f340bd81e50662) (w 0x21342b488470d2e 0x28c0b4803f0b2e 0x168c2d4813e83cb 0x214c2d481ef0683))) (q (q (w 0x25ac2b488491086 0x7944288b9d0146 0x213442381b5007e 0x25fa0b4c60b02d2) (w 0x2e4c04841b5880e 0x17241d38c770b46 0x17d442188530942 0x5a4215803f0ad2)) (q (w 0x15a466a80a31092 0xfc2b48b17007e 0x26442640918c16 0x16243ea40998122) (w 0x244426803f0b22 0x1e9c1f3826a83cb 0x16fc26b8545020e 0xd8c2c8858903ca)))))))) (q (q (q (q (q (q (w 0x213404c884b0262 0x202401f81690122 0x2463948856807f 0x16442c487d50142) (w 0x16bc3e9409982fe 0x41c3d380c30faa 0x2660bf8099023e 0x176c3d389ab10ad)) (q (w 0x215a04cc17f0132 0x26604c8109126e 0x1b9474484e50d61 0x308c5728b610b76) (w 0x30e32e841716fe 0xd046d3411f90ae 0x214c0b4c57515ea 0x39d4428884f1086))) (q (q (w 0x264426803f023e 0x26c42080a31092 0x347c3008b1e8133 0x7962ba83431276) (w 0xf420f7c5750ba9 0x9ae3c387b90d22 0x132455f8aff0ed6 0x39d42f685d5168a)) (q (w 0x214c42b80c310a2 0x213c05188491086 0xd8e215852f007e 0x17545a28c191665) (w 0x212442188531cea 0x213c42885ed0146 0x5c41b1811f007e 0x47e04d88410856)))) (q (q (q (w 0x1d643b48e171755 0x17fc1a3802b0366 0x79468f89550a3e 0x21047398b010aea) (w 0x2f8442188530136 0x264423803f109e 0x5821b1c0a31092 0x2554424416184ba)) (q (w 0xf4601f884f0146 0x1f5222ec03f1ce5 0x2baa24aca5114a6 0x14544f5451d8686) (w 0x14545b685188a2b 0xba42a2c2e70a2b 0x5b4478451d8a3a 0x110428f84d50e1a))) (q (q (w 0x1e7461280270056 0x37e4230876b0ec2 0x2a1c4b785050a3a 0x212442188530bda) (w 0x213c0518be1108e 0x26422e8363007e 0x103c5fb455b87a2 0x1e1c6128001004e)) (q (w 0x13f4230876b0ec2 0x2fda27ec6c518e2 0xc3224fc441093e 0x1d643998043008a) (w 0x13f424f80270366 0x13fc638860304b6 0x210c42986c90d8a 0x2f84423852f1092))))) (q (q (q (q (w 0xf4401f884f0146 0x11604c845d0ab6 0x1d4c07780cf16d9 0x4d43018c250ebe) (w 0x316c0158be10a32 0x212422e803f109e 0x33e04c88470146 0x1d4c1b78e3101dd)) (q (w 0x6cc3ac875f0e7a 0x1afc2fc8399116e 0x4d442980cf0d8e 0x213c0228c5b0056) (w 0x211c0518849007e 0x1407740cf8132 0x2ee43a78789081e 0x2de05b80b88367))) (q (q (w 0x2fdc0d98001081d 0x1e744f984d5016e 0x37e45dc876b0f12 0x18f4534889c816f) (w 0x1ca4349861d0e46 0x1bdc1fc88570b6a 0x1f3456688568173 0x2dc05c8d69098e)) (q (w 0x33c30385eb124a 0x11462d85190ad2 0x4d4424884310a6 0x28c5f088470a5e) (w 0xd8c426803f109e 0x11742ad885107a2 0x151457540458132 0x21241a189e710e6)))) (q (q (q (w 0xfc42780a317c2 0x116022809908ba 0x6143978a550929 0x1144208363109a) (w 0x28c424844d008b 0xc042d2804c8133 0x2102026c4830b06 0x21342ba809b1712)) (q (w 0x2124022884b0132 0x5c05240458146 0x21242c0852f0702 0x182c02287eb0146) (w 0x2b8c55587128133 0x26442586f5008a 0x15a42f6871501ee 0x2dfc49188511cea))) (q (q (w 0x213c04d88570b6a 0x29604c884b007e 0x2b8c05cc58113d9 0x2f8402287eb0136) (w 0x28c424803f109e 0x2c04258409b814a 0x211c5f085d5098a 0x15dc01f884f1086)) (q (w 0x1fac0bb80a31092 0x47c425403f808a 0x28c42485770132 0x213401f80450fd6) (w 0x246048860b0136 0x21342bb811f007d 0x28c424860b0122 0x26442580450fd6)))))) (q (q (q (q (q (w 0xbda022c317007f 0x1dba048c311037e 0x3b9204cc0031342 0x1616a8005019a) (w 0xa54183850314d5 0x5cc157409b8006 0x2bf469c8ea30eea 0x26c4ff838b0712)) (q (w 0xc60a8dc107fe 0xdbc1b580988137 0x2961ff83228147 0x33e00182d51485) (w 0x4ba08fc3751221 0x249444441b390ce 0x25e32e8096852b 0x1542180cb1d09bd))) (q (q (w 0xf2c188caf7163a 0xf463218f2486c7 0x10e4012804719a5 0xc5c4b640478882) (w 0x18d47068638881f 0x11360c588128883 0x234a22ec65110b1 0x12c61c0849580d2)) (q (w 0xefc0a5841918dd 0x27bc41389c107ca 0x674189881b0156 0x2372263c5070f06) (w 0xe4c2cc85550e42 0x352c335895715d2 0xf45a48a33023a 0xc4c5da800f1542)))) (q (q (q (w 0x1e0c24885070b3a 0x131e25884c70bde 0xd741aa84f11495 0x16740ce8a33077e) (w 0x135618987830bde 0x62c6a385550b31 0x42462b81190fc6 0x17bc3c184910626)) (q (w 0x13541f784c689bf 0x131e258878309be 0xe4c278cbf511b9 0xbdc4ab8ae90a36) (w 0x474009803d1692 0x17fc45744fd8626 0xe8429c85b9110e 0x6fc46a80131ca2))) (q (q (w 0x2fd20e2c1a1038a 0x146c1c983a50dea 0x16040e282f712ae 0x22f400984fd11ba) (w 0xc4c08c811d1886 0x8c6118803e838b 0x146c1c983a509e1 0x72436e86e305ee)) (q (w 0xc4c08e81c5125e 0x4342a141c58026 0x1a7c14784250762 0x23ec395871f0d42) (w 0x2ba41ad851b11ba 0x1bbc040895912ae 0x4c18981c5006a 0x1c820e2c4c70962))))) (q (q (q (w 0xa3e2da872d1416 0xb4c364892f1669 0x146424f8a9a89e3 0x23b432984cd11ca) (w 0x13f4312861a89fb 0x1c5c33f84f10a92 0x160440244f19346 0x18c01f84f189e2)) (q (w 0x1bbc1ae8331006e 0xd44ab8ae9051e 0x2ba414788b90026 0x231c009803512ae) (w 0xd44ab8ae9051e 0x11340c58a0f023a 0x12c41898013038a 0x5143d441c5898e))) (q (q (w 0x194c32687c5007e 0xb620a2c63f0c8e 0x16d40ad819f0606 0x62c698872f0dd6) (w 0x62c69887c10626 0x2a446a428f8626 0xb66329864d007e 0x7141478d310fe5)) (w 0x226c3130962 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,67),(2,262474118335216235877002027027),(3,2150150837085292667578302660231172),(4,262473515053073712206959779880),(5,10805059644),(6,1805979735667294212),(10,119860593524869),(11,15100207189),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(24,17047003220),(25,11953940565911451246596),(28,7933054820930525233193),(31,1376296),(32,6980034645),(34,12953526312),(35,257515709381282297887949234194),(36,4161183751),(37,1031441974760751156),(38,144295842289559092201246081758410215489540),(42,1008923427472744500),(43,1035937875927834652),(44,120960574955725),(46,1108009218089869462),(48,1639361395613409321),(52,140202094542912),(55,31435871731116695655612432),(70,454905898461274129),(72,869298093518004276),(75,1071983719807115465),(76,17614380495505692020844087172137107460),(77,79328117770472223992109018159989589984336611633176580),(79,1031434828539535412),(80,9445746393866841956512),(81,17614380495507808194439742183734132740),(82,633902377325937933077214470185),(83,959382182504931380),(84,1031425481080201268),(85,15369674953),(86,7084252339178826293312),(87,6376087612),(88,1008927827197304988),(89,8781695140107338227888),(90,9076843046387410395302),(91,357262081580970544754699716893816150919339007162410165617930998611989),(92,46733808074781),(94,436895898267099168),(95,66498004403236016451846197),(96,62871743399174749788635270),(97,1148544913002537128),(103,247607655189311302961283088390),(105,16846069956),(106,1031430429486587956),(108,936854835097075848),(109,10133946418),(110,5192871331629502504871210376814693),(111,9408708776786176442543),(121,139648446505054),(125,77077212224100529958305844),(128,47833655091207),(141,468429893160804397),(143,5838954549),(145,468401852191678500),(147,1031430430157774900),(148,1013427578131185728),(149,1153061707440578720),(150,1044947826982289544),(152,1031448024156020871),(155,1153061708313092311),(156,77380661164097658315481140),(157,7248511027),(158,436901396831928373),(159,17614380569793883028219801864629665857),(162,58336057849230305750753332),(165,1008924524165496928),(166,7859236316688711655569),(167,3355713563),(170,1071983719337238694),(172,1335399),(173,1148524018724503604),(175,50033618231368),(176,468429891147636781),(177,1108007568822427798),(178,1013427027905618080),(180,262474724200294794715707490369),(186,53331481567249),(192,1040455223410761924),(199,4021858626415561875464),(200,1148545463832297670),(201,9445881511201511907504),(202,1013427578131193942),(203,905329088956383285),(206,117110941704244),(207,140200686117036),(217,9408807853776807616662),(218,8052379083746471807875246555832326),(219,722987209224468274106188791845),(220,95119098552372),(223,92919806599220),(224,125905424130100),(226,7121046767925920972852),(227,125905692565556),(228,125905155432500),(229,774711505958502453),(230,1153045213960839328),(231,1026915284316102788),(232,1026913085091250229),(233,1026915284114505781),(236,134155117174941),(239,463926292795170823),(242,454916894383153205),(246,95668787273862),(247,53332018855968),(248,126455112851590),(249,126455515504774),(264,35737685041184),(265,85771571437601),(267,807168341448865030987638505513),(268,454899300049502253),(269,8302034749398053027997),(271,120960574447668),(272,12818227222),(273,9003024534996757266589),(274,74357424376962982666829974),(280,8560118009300698333224),(281,88517196349527),(283,1153045214430617760),(284,17614096561584327188257083269163991089),(285,1769972931565568044),(289,454903697760395269),(290,12886237286),(291,103915594154037),(292,468412297619251205),(293,1573027),(294,2241494418686502760282680085656245618713575465),(295,102266259734690),(298,35738289020960),(303,7121222423158889529484),(304,9445777915214869012642),(305,1153052362061512877),(307,117111142899764),(309,970576426671518795111340769326),(311,15906668685),(312,968387732828618887),(316,77380661420849021664755887),(317,74357129228999522687541286),(319,3355828239),(320,7449518127),(321,123709353992393),(325,963876435478708310),(327,8302003213201048633396),(329,9408879932814342496418),(330,257522056684579659256053440548),(331,1148541614467727495),(332,9445881507354093674656),(333,16040190086),(334,981897982155816976),(338,557137400099542536064081305744),(341,262468981064588178354757353476),(344,32038895664264827462058000),(348,59380137893917),(350,102266460979345),(353,32039670441028920833007637),(355,77379812771521546556113095),(363,1148541614467686593),(364,67706634962325234925510708),(367,12550823988),(368,12013690932),(369,74357940935334443680751763),(370,7896161312436369399858),(375,70126220946838673094656133),(376,414364154623983636),(378,139652338819137),(379,103366442385460),(380,9002857885867223318580),(381,1098981675520901172),(382,1098979476094877748),(383,1098981675118133300),(384,122407650382624576653246496),(385,1148544913472233662),(386,9445777926760680521892),(392,2150175601326982523293919311396896),(393,12953526324),(394,12416524340),(396,105565532782645),(399,4094124070),(400,47834259169287),(401,77380661294670157846200361),(404,71939794170730649237487668),(406,76775866442615785679896731),(407,8191322751509583896628),(409,17614339910880350967769306588158156806),(410,32038784961277988551409668),(414,15089828512195668254741),(415,1148541614467702977),(416,2150192940648667375355135791743041),(418,127008962699471),(425,633902378211985196394403463260),(426,106115557187636),(427,869298643609600157),(428,1098981124422737972),(429,106115557072948),(430,106115556941876),(431,1148544913673625776),(432,851275997957562420),(433,144297005587189147950481877954389386559520),(435,851282595698409525),(438,15503794339),(441,1148544912532709545),(446,12886466733),(447,139650796069038),(449,70125372288514443420254340),(450,255046176790539395337235800130),(456,9408884439714115485872),(458,6107603004),(459,9408708775686396281001),(460,67076987822125),(461,56628070391816),(462,53332018798609),(463,436896996167843869),(464,9408839394919600980130),(465,95668787273879),(467,53332018831392),(474,80273342496835),(475,262473514794756239832910438404),(476,14647138180724011745284),(477,240188176235980160128348815392),(478,495453140528185385),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(485,468429893161033801),(488,486445391383535689),(491,262474724200294784269340327980),(492,11953940561512800755716),(493,9445777913566272692397),(497,90713266470941),(498,123709488275657),(501,981901830580838533),(502,1148524018724380724),(504,954875284611965060),(505,1026932878649892996),(506,1026937276696404100),(507,1026937276964839556),(510,1013428127953821748),(512,51682885574663),(515,14647097636781151133702),(516,631425288912419899384035377314),(517,83069744660916154822715892154901013264668188465217540),(518,1062973220608024745),(519,1044941227764777096),(527,76772102676249873404690440),(529,631424986976031819071848169606),(530,1035941177416278150),(531,35738289086481),(532,468430990793498671),(534,1148524019194282141),(536,8560320627847918526517),(541,117112150016204),(544,5172623585556725316543522345894022),(545,954878033323925636),(548,127007083225174),(549,118209849221256),(550,7121163862065988419636),(551,1148548762098712766),(557,106115489890356),(558,7858767879098834788393),(559,1148541614803345601),(560,15053020595190753755202),(562,923326993851793540),(564,9408947489558740263112),(565,932334193106534532),(566,8560320682279045922876),(567,77379554490081816338759708),(568,986377388634980484),(569,90715413979165),(570,77379554427031422361690272),(573,468425493705203782),(575,959322250598121509),(577,53332153114644),(579,135254360244371),(580,14942340133497879494722),(582,9408965512751597732015),(586,14362001472),(588,1148541614937571529),(589,140203236532443),(591,31435797935132651807080456),(594,802216581217963555740656402436),(597,9371846764901438234706),(598,53332622925856),(600,14362878038),(601,1153061706769506511),(607,1148541614736187585),(611,959372829945151540),(614,1144039663100141637),(617,101553347930352102320373776),(618,7933059324527602860084),(621,8560329695528098078856),(623,968391030826131508),(624,8523427206229543993549),(625,77378373745322216775147573),(629,1153045213423575185),(632,23203568833959888125417911202611503209911310163976),(642,3837386691974577856580),(644,633902378359595186576185196706),(648,32038489759326863750217732),(650,269901457077410939608659959829),(651,32644834507272614939369522),(653,869298643609600052),(654,32946955209644890424516645),(656,33550569483644323670048772),(658,14765695172),(662,4161183766),(671,122060220711062),(676,3355779079),(677,77378373727299014991462420),(678,11878801468),(679,1819512527936544812),(683,468430992672440327),(684,1040449725718405255),(687,59380138156052),(690,9445881514501053358252),(693,123709353918621),(697,1153045214564819104),(701,436891499951816733),(705,26296571781038489540403204),(706,2150173130585465956269840052797468),(718,16443416628),(735,8043748802220925706402),(741,53332488618063),(744,564565645499262508559877439540),(748,9408852910117939150934),(750,1157548814124908680),(751,9445746397715468255439),(759,120960709206068),(761,15436906723),(763,13423108201),(765,77379812758006898846072968),(767,3837377681477190885412),(772,860284847150874779),(775,1098981675520647220),(779,1062977070777794724),(782,1153061708313116883),(784,7859141720754028060724),(786,16443547700),(787,9445746392767196111008),(788,1148541614467752086),(789,9445746396066402181280),(791,67076719624269),(792,120960574963764),(795,1071984270166769830),(797,140202833731774),(802,463926289976598566),(812,3578965623613214162973),(819,53331481927712),(821,106113409286196),(822,59379332644893),(827,134154714497117),(829,262462633392378466706752110620),(830,125909182619853),(838,130307430383788),(840,201218077605934),(849,633902075611568394063201288385),(851,56629546786838),(852,3394583755116859719700),(853,9408879935014238273736),(856,70126220901799928511668391),(862,73753035317174660045766708),(874,7416370328338242347144),(887,846777894210412596),(888,117112082825268),(897,954868684588482621),(898,702640713217327196),(901,1842030526073380910),(913,1153061708313116862),(914,963868736682508340),(921,1751936540138848260),(922,436900846605959197),(923,70126220901794977823129734),(924,1787965337157812228),(925,414377898519330836),(926,1751958533056086060),(927,1823994134176776196),(928,1842008532686258180),(929,959351393092788276),(931,9261373541367915528358),(932,15089760920264280948740),(933,1153061706366836926),(937,3318037),(938,10219973647878851231810),(939,74357940935342691024519315),(941,77077322904553426873745460),(942,3252517),(944,3350821),(945,144296673280162957671179105700873991684135),(946,127008962355252),(947,495453140527947798),(948,14352044320389790793794),(950,1783483730447679532),(951,1819512527466643500),(952,1842030525603495980),(955,3350833),(956,423388948615282714),(957,17614380569794185001388763292597895172),(958,1884323),(960,3252549),(961,118211795779636),(965,3318087),(967,5756041750219114160181),(968,14942340130748496445506),(969,14610298737421724516418),(971,140202833838287),(972,990910129817288756),(973,123709353992325),(975,3318097),(976,4415991295129868275898312370162379153788649478),(977,1044961022799355956),(978,80273342496875),(980,1026900988382969956),(981,900800198816596040),(982,954843394345042004),(985,302090316577803481804960055340),(989,1108009218089869459),(990,864771401797632064),(992,139647775719556),(993,963850593599782998),(994,1035908187637710950),(996,1153047412447191216),(997,657604719426961424),(999,127008023134343),(1009,106115221397654),(1011,60480052568102),(1014,9408969986663806894132),(1016,1044958822098567304),(1017,1008886589873487968),(1025,3689691127350883926025),(1027,10940031028),(1029,990898031430942772),(1030,3910988990995329368068),(1031,60480052568105),(1032,135802304004148),(1034,110016271425549869557055508),(1035,50583239622676),(1036,126456656355462),(1039,5838544903),(1041,56631627399206),(1043,7859218300091715706932),(1045,127008023060627),(1047,32038969428721474224758790),(1049,5704687645),(1050,9408879931166014644374),(1051,633893310308999296356407574662),(1052,10133970982),(1053,1026937826451808308),(1055,5172559208745083154613084496306308),(1058,5839003701),(1066,1044958822098583748),(1068,7858781405290879688745),(1069,4021840607618468773892),(1070,64379284859628815494062121),(1071,436895897931448373),(1072,631423777755140872551546732710),(1073,17614380569794185001388756693380546564),(1074,2150190453584585937943940529537028),(1075,140202431144086),(1076,7933059321782179250228),(1077,968384433152663699),(1078,1008885487811174433),(1079,8449514115398290915380),(1089,8412706195643724701748),(1092,3837377668281373466665),(1094,127008694149255),(1096,125357748199465),(1098,67405252188283597323616392),(1099,123707407442070),(1100,2150145891370613264440178894028844),(1101,9408884439712974512304),(1102,9408852905719624155286),(1103,53332153114692),(1104,9445881507353758081184),(1105,125909182521477),(1106,5838979122),(1108,5839003698),(1115,7248289851),(1122,9408839381174766108724),(1128,77380661164109754017267869),(1133,130307430523052),(1136,1026879545892315177),(1137,468396903785209861),(1140,468400752277233669),(1143,941309501624582152),(1145,4362567709),(1146,463922444504809545),(1147,463924093772251215),(1148,59379802611780),(1149,1148524020670759074),(1150,1148541614803255489),(1151,105007722922001),(1152,963849490866380841),(1153,1040449725382860933),(1154,1148536116574019782),(1155,468430990793293846),(1156,463922444504735766),(1157,8117549265122436989068),(1158,8254898198),(1159,51682885394454),(1160,5838979125),(1161,8560329699926614810769),(1162,1148539965200285846),(1163,1153045214363517088),(1164,123709957939393),(1165,1098995421161267333),(1166,9408879931166014693577),(1167,73751559406505379969073204),(1168,123709756710964),(1169,1153045214564942025),(1170,3837377677628094783524),(1171,4362510372),(1172,1040449725517078678),(1173,3557064724),(1174,864776896872374336),(1176,144297005485757287149308028575904713277448),(1177,609136020754357694537387278470),(1178,959367887646392372),(1180,1035953273654026336),(1181,59379802447925),(1182,69218419633342799179481140),(1183,954869236693827668),(1184,959367884894674996),(1185,105015239254048),(1186,9076834030390988882087),(1187,101709120962600),(1188,262470492037476332793191841836),(1189,633883637795502606018277417012),(1190,959370087072161844),(1192,7933005284632488460420),(1193,139653077958743),(1194,6778691661),(1195,138001058660404),(1196,116010826104884),(1197,139653077975252),(1198,963872030854643752),(1199,1044947826982305928),(1200,74356870952089780981727264),(1201,77378373745327715944538272),(1202,117111747322013),(1203,1013427578130890780),(1204,954851638131720256),(1207,468430992873914404),(1208,88521222914112),(1209,50583239294995),(1210,1040451924875878495),(1211,56631627382820),(1212,46733808001044),(1213,139650796069031),(1214,4362510356),(1215,32039928803546089866297350),(1216,9445746390018014355616),(1217,8302016735550037934284),(1218,71335183677961896652873934),(1219,9445746397714998100125),(1220,106115221397640),(1221,71939646583255715068379311),(1222,6788856729421622968349),(1223,1040445326731427912),(1225,7822320292945063223346),(1226,110511657238673),(1228,1013431426489106595),(1229,12349145111),(1230,1153045214564843713),(1231,1010191112280821755587106193452),(1233,124806919127092),(1235,1098995421161226333),(1236,4026966052),(1237,140202833797267),(1238,57181383041069),(1239,1035951623716372582),(1240,7121168344774156394517),(1241,4161183782),(1243,3837377660034230853670),(1244,262470492037476332793661743148),(1245,436895898602479645),(1246,8412616123095850721344),(1247,9445602264932790042685),(1248,959382182840803380),(1249,9445804950009255952588),(1250,1148555905367113890),(1251,454914145604223049),(1252,114905475416096),(1253,64382089098034530724585524),(1254,9445804950009255690412),(1255,16845873244),(1256,5192928280196888784582656652607656),(1258,9445881511201579065520),(1259,67075914219597),(1260,1026937276696404133),(1261,1031445275377049796),(1262,1026930671908069381),(1263,51683154108442),(1264,7121298999747529801761),(1265,495453140528119846),(1266,59379802611732),(1267,486445941139210300),(1268,869298093786439732),(1269,6174695484),(1270,50583239688252),(1272,990895282651799685),(1274,122602056810528),(1275,56630687834153),(1276,3557081110),(1277,4362412049),(1278,8560320698775009263749),(1279,47833453936662),(1280,116558702321757),(1281,50581561843732),(1282,7674624745370176069774),(1283,936835043887792261),(1284,59377990410291),(1286,4362510374),(1288,68916151280405058473836608),(1289,1108007568553975958),(1290,945858736420995219),(1291,110513268007072),(1292,436884902009708561),(1293,69822882403525879189782660),(1296,8560329704324594188454),(1297,1144038015243034652),(1298,6308945990),(1299,134154848739524),(1300,77380661339775981498007756),(1302,1153052362061488304),(1303,13825794191),(1304,4058752127208035762198),(1305,9002898420463295316020),(1306,46734747344916),(1307,1153061707843297487),(1308,1040455223410835663),(1309,9445746392217574178972),(1310,3837377677628094578708),(1311,123705863176220),(1313,16616688747296235092697038377055305734),(1314,3837386689776091471913),(1315,110511455912081),(1317,118207835955252),(1318,990909030104334388),(1319,1148536116775346377),(1320,1153045214095073440),(1322,9445746396066401747101),(1323,905329638712057908),(1324,9076870067985174544455),(1325,486424497910882324),(1326,68010231742054406217244806),(1327,14610042008051426590736),(1329,119686054439279543999332385),(1330,1099004218328064201),(1331,126457259827241),(1333,463918595878494230),(1334,9076843046387410083975),(1335,1044952225297277064),(1336,1153061707843395774),(1337,77380661366797577248817318),(1338,968391031362986036),(1339,6788856733270719143988),(1340,1900707),(1341,7859213796492155445300),(1342,15571148963),(1344,9371963921168878846024),(1345,1040457422433992870),(1346,3837359656632179826705),(1348,4058752127208035786790),(1349,6788856736019498213428),(1350,70126146529278156947759125),(1352,77378373745322216774844438),(1353,66498779337645890406187165),(1354,9408947493955041632418),(1355,589329584920792349826102902918),(1356,1040455222471213192),(1358,262472305979648617592566333456),(1360,1098995421160743045),(1361,9445804950009323200717),(1362,468429892288618569),(1363,900805692213436477),(1364,9445881521099733975103),(1366,9408852893623519559732),(1368,32038969473756369778688004),(1369,6789185535631103860788),(1370,5839003686),(1371,6510329885),(1374,4026966036),(1376,35737148137504),(1377,17282012711237326575327518455906025508),(1379,9445881513402145570985),(1380,105561304424501),(1381,139653279187049),(1383,1148545463630962895),(1384,9039863975001919627396),(1385,121502545084433),(1386,1148555359436914881),(1387,139644487000149),(1388,532509),(1389,4362510365),(1391,1062977070777933987),(1394,1148544912062988454),(1395,486445941139406884),(1396,135802035404852),(1399,138003139313814),(1400,9408879921819226218658),(1401,53332488708128),(1402,57181383336013),(1403,2150175606767148711559750597574688),(1404,436884902143926289),(1406,5838979091),(1407,53332421550112),(1409,53332421566486),(1410,4362469408),(1411,468430992672604201),(1412,468430992873930793),(1414,981897982156210240),(1417,47832111587335),(1421,876604),(1422,53331616145440),(1423,50581561843748),(1424,876636),(1425,6577340475),(1426,1148555359436914878),(1427,6174548027),(1428,6174498845),(1429,9408965508355497582782),(1430,532373459644927459483718492212),(1431,292763115857453076),(1432,414377899123326996),(1435,122602056753217),(1436,17614137148688570892724093505833017390),(1437,1040453574143418569),(1438,631423777164660360175984369734),(1439,468430990793490473),(1440,3288719382),(1441,609138438937538357631559999493),(1443,6174416941),(1445,950370033166598281),(1446,3837386693622905561120),(1447,1153045214363459777),(1448,3837386691975785865248),(1449,12818202662),(1450,9445881518900643741918),(1451,2150175607070007400802309141545004),(1452,468429892825489444),(1453,1031448023216472260),(1454,4949479940506231163900095528321224),(1455,1071983720276877513),(1456,1148544913740849353),(1457,5704917069),(1458,4949479940506231177410894410432712),(1460,67074571878445),(1463,108312969494662),(1465,4362559520),(1466,32040260853939468195242022),(1467,140203236565190),(1469,126459138875433),(1470,117109331091508),(1472,436899745617936407),(1473,119687567288493310613225538),(1474,55528894308372),(1476,53332488675393),(1477,123314344747337198137344066),(1478,9003020034147855515804),(1480,139653010940109),(1481,269902968788186869195566759980),(1482,5756041750219114127413),(1484,14905446628855839596585),(1488,1062976521022120100),(1489,9408947485158948569250),(1490,9445881510652964102334),(1492,56631627472937),(1494,477438192128532521),(1495,113261375807631),(1496,8560329699926614810760),(1497,1040449725382860936),(1498,9003038045797384519812),(1499,56631627259945),(1500,14610298739071461736514),(1501,454892702778236933),(1502,53332622442525),(1503,35738289086505),(1504,73752887693691822062289096),(1505,15637078101),(1506,83419017873729301931794436),(1507,53331481591825),(1508,106115355779234),(1509,77078097870489597529219142),(1511,32040371597466399393783837),(1512,7822068058931142991945),(1513,16118654228998587969906427055126519812),(1514,4362510368),(1515,103910359081028),(1516,103910023536708),(1518,9003038053494167240836),(1519,959370087072415796),(1522,70126110207819738898301060),(1523,74357498236005667501834374),(1525,7248502869),(1526,10133946406),(1527,8523395679379461947524),(1528,963875883843239997),(1529,8117490733720645378193),(1530,9445881521099733713071),(1531,454910296508121096),(1532,53332488618047),(1533,77380661366797576711749703),(1534,67073766473773),(1535,56628204609558),(1537,1099002018432000147),(1538,574473699359210129509103747205),(1539,1067478469435760772),(1540,77380661402834072458666006),(1541,262474723536031839884859965448),(1543,125354795368513),(1544,57181517258799),(1546,56629211316271),(1551,35738289135648),(1552,7674638256168252850309),(1553,140202431144134),(1554,722988418740655753939327975428),(1555,3959857188),(1556,9408947490108965724358),(1558,1076486768202145926),(1562,122607224676495),(1565,1148544911525945506),(1569,106113677393948),(1570,83019436843090),(1573,609136020496080754009288392838),(1575,6510272597),(1576,828737104737189980),(1578,46732801286149),(1579,12349341831),(1580,4058752127208774099017),(1582,53332622934033),(1585,53332488675408),(1589,1099008066954502308),(1590,685850821877394178768682688578),(1591,1108003720128938134),(1592,3837377684775725768740),(1593,34088216305711),(1594,454914145604149268),(1595,50581897322528),(1596,1153045214564786336),(1597,140202833797265),(1599,35737685082148),(1600,1013427027637182621),(1601,6510256195),(1604,139652406370436),(1605,10133970997),(1606,1153061707239112879),(1607,1108012517094449353),(1611,6510272541),(1612,3557007380),(1613,120960574890117),(1618,9076798001593969025077),(1623,1153061709118496990),(1627,382843356084346909),(1628,46733606690845),(1629,123705862881296),(1630,1108003719927685270),(1631,5838782483),(1633,110513268007062),(1635,35738289086496),(1637,1144000073769394261),(1638,134154714497229),(1640,1148544913002610895),(1641,1918587496001439842308),(1642,53332622934081),(1646,1108007568553951367),(1647,995412629462950021),(1648,53330676531248),(1649,6510092336),(1651,6510272577),(1653,122060220457095),(1654,67625804152854),(1655,7563957791726800871560),(1656,138003609215111),(1659,292766964349378577),(1660,17614360195767043513140630773060124676),(1662,9445881507354093740240),(1666,60755828229068605277044768),(1669,1049465172316979241),(1670,1026926275203768384),(1673,47834460635158),(1674,9408911461862038323398),(1675,589329584920792348176835461254),(1676,1148545463832068262),(1678,15089819494550180372486),(1679,53332018757692),(1680,51682885484566),(1681,53332622835729),(1682,53332622778385),(1683,1008928926910300366),(1684,50581092057133),(1685,47834259144711),(1688,118209849327763),(1689,4362584093),(1691,35738288914461),(1692,1787976885251268612),(1693,1040457422434017446),(1694,53332622876701),(1695,1013406682913554568),(1696,1148544913942175945),(1698,2398355985748044619813),(1699,122060220211335),(1701,123708011643016),(1702,53331213131793),(1704,126455716831366),(1706,631423777755100336306609701014),(1707,9445746381771073061040),(1709,1153061709118496958),(1710,58830784634918),(1712,139652338819167),(1713,702640713217318928),(1715,141302278135904),(1720,252559716987521837668862312452),(1721,1144037465621504206),(1725,2150158272886700134584118252052486),(1727,2028404386586195586886435954900998),(1728,1008926177124515936),(1729,262470492037476332790507159556),(1730,17046929473),(1733,454892702778335252),(1736,1153045214430625985),(1741,1918587497101152796676),(1745,140203236565158),(1747,53332622876737),(1748,9076870067985173766183),(1749,495453140528414767),(1750,12013199425),(1755,91266646589540),(1757,53332018872340),(1758,12818505781),(1759,1099008066954502340),(1760,57181517570055),(1762,3837251556495415607313),(1766,2150150837085292667578302660321301),(1768,9076870068535266394247),(1769,56629010014249),(1770,6308945958),(1771,9076901588234025877654),(1772,10939580516),(1775,9445881521099197178046),(1776,1153061709118496863),(1777,56630687735849),(1780,6308945939),(1781,35738289086512),(1784,212949263467218831024366600196),(1786,4161232934),(1787,56631157776457),(1788,6107603012),(1789,55531444805705),(1790,32947139744644019507281964),(1791,2150098845719447346883892655210500),(1792,3837377666631099293704),(1793,3837377684775725506565),(1794,262463237744544753136515039236),(1795,9408870925062982385760),(1797,9408848375174713344096),(1805,292768064666312721),(1807,1112516666678870180),(1808,11207614486),(1809,120960574365829),(1810,1040453574143418518),(1813,292768064666509353),(1814,262471398990104467996261335084),(1815,2150163226158014550623503847358493),(1817,67076719550524),(1823,77378373727307819205804189),(1824,1044941228771451043),(1825,9445602263833815416865),(1826,1044949476249747591),(1827,59379802447901),(1828,7084198295983431950400),(1829,127007486189734),(1832,1026943871617933408),(1838,131407143452876),(1839,9039904516195933970589),(1841,436900846203306001),(1842,2150098845719558045365482201071620),(1843,29140413947945),(1845,454889953395261476),(1847,87970997739653),(1850,126459139391593),(1851,1035951070872674400),(1852,139653413142633),(1853,11207893057),(1855,139653413634153),(1857,12684009508),(1859,126459139653737),(1861,14942322109752514502662),(1864,1026935627428962436),(1865,32989308690452),(1866,51682885386247),(1868,1031444175731146949),(1869,75566055071188231870718099),(1870,123160269340877),(1871,7674732831760427630725),(1873,3099179116718851145732),(1876,55529364168745),(1877,262474118261451777580300820486),(1878,17614339982688731633137785590465757223),(1879,56628405936150),(1880,887268507200053349),(1881,9076870067984973611171),(1885,105565935583399),(1886,17047216301),(1889,454917443333464069),(1890,463922444773285961),(1894,56630687899713),(1895,139648446504993),(1896,864776896872185889),(1899,28412966872730374338822148),(1901,936859236700815505),(1903,106114214813768),(1908,1035953271506542656),(1909,1026930679089012800),(1910,1035937878343753792),(1911,139653413404777),(1915,4058752127208035762239),(1916,119860794826885),(1917,609138438975003871660595593416),(1918,3099179117818564100100),(1919,941327645646856260),(1923,1031442525657587809),(1924,110513267851397),(1926,1108007568553976006),(1928,1013431426018992285),(1929,3837138962656239099909),(1931,262471398731841019023376564228),(1932,1639370194458026028),(1939,9445795929614452318384),(1943,1108010317802823878),(1946,76775866352537745550262422),(1947,9408884439714182652111),(1951,140203236565127),(1957,123314344747336098625716290),(1958,74357129229031411410845828),(1959,8302003187363263594628),(1963,6510092348),(1964,12684369985),(1966,963875880353570880),(1967,633893309312767021187264168093),(1973,5574716196964148349401947209844673821326827269179486727618564)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x237227ec15b11b9 0xd5409785610742 0x22ba27fc82906b6 0xc4c0e78cc314ee) (w 0x73e46a845b0296 0x23740e782410365 0x160427f82fb0c4a 0xe0422689711886)) (q (w 0xb8452588bd0296 0x12c4263828f0fe6 0x2fd20e2c313038a 0x146c1d281cf8726) (w 0x1b4c37482fb0032 0x1bd41898aef0a86 0x462120c10911ba 0x424189824100a6))) (q (q (w 0x1c7a029c4b1038a 0x1b9c17d424192ae 0x6427e428f8da2 0xe96165803e8727) (w 0xe4a226c1c1007d 0x315a029c1c500a6 0x71402983130316 0x7161898c5680a7)) (q (w 0x2ec3e0807b0fc9 0x231a05dc5cf0b9a 0x135205dc0bb0aea 0x71405d83939282) (w 0xe4a05dc3131a62 0x13c445c41c58626 0xdc198835d118e 0x7143e080350dde)))) (q (q (q (w 0x34c405d859f1a8e 0x201205dc0630626 0xe4e45c87e51a9a 0xe4a05dc0bb007d) (w 0x2ec263c17d030e 0x17542838a008177 0x1a4c3ef44f192c2 0x167c3b783531822)) (q (w 0xc045a385cf1652 0x1f846b187c70e56 0xa7c27884c309a2 0x13245c544f18dea) (w 0x15f40ba85d50b9e 0x15f459481758ee2 0x1f5c3fa82a90546 0x61c08684f1116a))) (q (q (w 0x13c6001816702fa 0x245227ec81d02b5 0xecc17c87190da6 0x1b0c38983310752) (w 0xc2407b81a105a6 0x9d413b8b41040e 0x13fe14f80630626 0xac22a2c7e902b5)) (q (w 0xe042a28b291a9a 0x13f427f8b471642 0x17bc50044fd89e2 0x56a27ec4fd0ad2) (w 0x2ec27884fd100e 0x5f40ad40bb807e 0x1df227ec80709e3 0x5d227fc15b0186))))) (q (q (q (q (w 0x1ffc3ef8b290546 0x5d65008b471642 0x116c4ab81cf0a35 0x5d40ee82070342) (w 0xc39580c30efa 0x13f437a803f0626 0x21c03184ff02ce 0x30e05d8077038a)) (q (w 0x5f42648e2f1009 0x15d41d38aff0baa 0x23b43e088c71a62 0xa8c189800302de) (w 0x71406187e50552 0x2ec0408077010e 0x2ee029803f0962 0x30e3e0882b11d5))) (q (q (w 0xd543e2812f1495 0x219c4ac845b1252 0x30c27e84ff021a 0x30e189808100ee) (w 0x23a40d58817117d 0x1c5c37e825b1c0a 0x189458d8a010e26 0x116c17e833106ba)) (q (w 0x4406582e109aa 0x460d083130006 0x368c0ad8a8b1059 0x1f143e081870f5a) (w 0xc4c04584d50f56 0x11f444c8038821b 0x175437e825b0942 0x84c38987170b9e)))) (q (q (q (w 0xd6c3c18b1b1402 0xdc03d833106ba 0x1ee18980030dde 0x30c03d80110219) (w 0x75c1cd81a103aa 0xfc031820b0412 0x173c2cf8d468023 0x30e1ae845a80f7)) (q (w 0x1cc500821300f5 0x684061801109be 0x2ec031803f0416 0xfc2008c0530962) (w 0x1864343803709aa 0x17c437b8a6d18d6 0x18fc4488a670c4a 0x105c1e28be680f7))) (q (q (w 0xbf205dc6f71056 0x1f14312810d85c2 0x20403b80bb1cea 0x192431f831300f6) (w 0x6cc73c407b807e 0x292c06a82fb06aa 0x1f14312810705c2 0xc4c03b80bb1cea)) (q (w 0xd401f86490c7e 0xcb4525407780f6 0x1eac1f682e10a1e 0x17c437b8a6d0116) (w 0x1dc4488a670c4a 0x194c03d8199006a 0xfc25880110c7e 0xd61ad89e88023)))))) (q (q (q (q (q (w 0x41c1978b6f08a1 0xfe42ea84c30212 0x2e8c54081dd120e 0x17cc3be80f70856) (w 0x27c73a8a5702ce 0x19ac53a8a01007e 0x9344724077806a 0x1dc540853b0ba2)) (q (w 0x4240f880030742 0xd459085f30efa 0x29d404f866b1402 0x10ac2588011007e) (w 0x28040b389f500a6 0x443358a7514ae 0x341203bc4b100a6 0xf041df8a0102d6))) (q (q (w 0x1df403b84d50042 0x41c02980110cd6 0x286a03bc4b10212 0x1cdc4d1407b8892) (w 0x197420b86f717ce 0x44189810900ee 0x4418981190962 0x147c63a8f1880ef)) (q (w 0x15541d08392813f 0x4741ad8b8d030e 0x141c26f88690cd6 0xc4c0ce859d0bde) (w 0x2f442ea40bb8b86 0xe206ac167030e 0x41c08487ad006a 0x35618980d50226)))) (q (q (q (w 0x72408480d70f59 0x5f406188830226 0x3542b48a011016 0xfc18980bb1156) (w 0x356189811c8177 0x5d63f284d11171 0xd4c0e3826913a1 0x1cac1ad82c505ee)) (q (w 0x56418188308367 0x1bd40d983a1033e 0x17542cf84c302ea 0x3540b381870b9e) (w 0x1dc05d85750626 0x4602984b10022 0x2f9203bc59f0e09 0x103c49e81bf12a2))) (q (q (w 0x21ac04486691dbe 0x1da05dc3130856 0xfb421683a11402 0x1540cc81b900ef) (w 0x33ac40c40d58b86 0x59c2e7859f01f6 0x197c500819b02b6 0x35420780c3044e)) (q (w 0x15425882cb0626 0x35602985c30022 0x1eac3d6839d0f95 0xde43808d5a81f7) (w 0x219c65e812f084a 0x143c525842d090e 0x21407d801d020e 0x1cac37a80d500ea))))) (q (q (q (q (w 0x14c2e180550176 0x1da06ac4b10022 0x12c406a8013006a 0x14c2e1801100aa) (w 0x239425588c6806b 0xcc43328a0113d6 0x6fc048840f0186 0x239203bc5c300aa)) (q (w 0x280418988c714ee 0x103c33280919172 0x15401a84b10176 0x35602985c30022) (w 0x2ec06a81c10121 0xd425885c300aa 0x1eb2048c0530022 0x2cb43d587a914ee))) (q (q (w 0x44c4ec81070212 0xd740be80c3024e 0xd418980770122 0x14c2e180550176) (w 0x107a03bc4b10022 0x231c45c8acb099a 0x24405480fa8123 0x170c02a80bb0626)) (q (w 0x21403f807500c6 0xd4258801100ee 0x35343e5401180a6 0x14e6168726806b) (w 0x10202ac02b0405 0x1ea43d680778c9e 0x116c0cc84f08123 0x2ee0dc83968153)))) (q (q (q (w 0x440cc823302b5 0x2ec72840c39402 0xc4c06188bd0082 0x66455680a90022) (w 0xbec3128bdf08b6 0xb4c45240a98626 0x1cac5e483ab06d2 0x664054831305be)) (q (w 0x1c12054c01108b6 0x22f205dc8bd1402 0x254c00840c38b4e 0x35618980a917be) (w 0x116c46e8ad70061 0x352054c0a90022 0x62c397896305be 0x2a6189845b0152))) (q (q (w 0x209c0ad8a3b0b81 0x14bc189810b003a 0x24640c5835d0022 0x2a408b872f169e) (w 0xc4c0c58a1718ae 0xc449a893e81ab 0x252c00b835b0626 0x42c392801d0272)) (q (w 0x315c05480110a5e 0x3ee0c58313022e 0x62c410815b118d 0x250462b808a824f) (w 0x22e0c583131a96 0x22c0088017024d 0x22e39780d501f6 0xc4c0858a7b12a5))))))) (q (q (q (q (q (q (w 0x315c08b80110a5e 0x354045818b0626 0x1eb40a2804081f7 0x4c00c8b7d103a) (w 0x22c07d875b003a 0x22e008818b01aa 0x28b435d874b09ed 0x18fc1f68bc90d36)) (q (w 0x1040cf85f70a36 0x2a41aa835b0022 0x280438b40d58116 0x19fc37f8ddf1cee) (w 0x273435a85bd10de 0xcc428d869b191a 0x64c008852f06ba 0x3ee1ad819f0c7e))) (q (q (w 0x3ea093c36d0ef9 0x35402081271792 0x2a41aa80110a26 0x2ac05d40d58116) (w 0x1aec2cf874b09ee 0x1a6c64689cd145a 0xd7428d88fb07da 0x35404580a906b6)) (q (w 0x2a41aa8a791792 0x157431880ba81f7 0x167c3a58d270b7a 0x183457482408177) (w 0x3a7405d86b90d1a 0x23ec1f6869b191a 0xd74008852f0a36 0x35404580a906b6)))) (q (q (q (w 0x208205dc31301f6 0x2f2405d40fb833a 0x35407d80a906aa 0x23746b080f28177) (w 0x2a41ae80110a5e 0x14ca05dc0bb0116 0x22c6b340d58b5a 0x1cac05d408b8176)) (q (w 0x2ec64b88048177 0x2a41ae80110116 0x2a632480408117 0x364203ac075007d) (w 0xfa05dc59109d2 0x42408c40f3845a 0x14bc415807a81f7 0x235c5bb88dc80f7))) (q (q (w 0x6a446a83f907fe 0x1cac19188d6825f 0xda443d88dd0606 0x7e410089b30146) (w 0x3f4399877f094a 0x4bc29885350b3e 0x236400181a70352 0xb547338b130ca6)) (q (w 0x2ffc4718d388273 0x1aea0a2c00303ba 0x1a4c3558c3b095e 0x56e32b872b16ee) (w 0x20a461d872b09c5 0x25c40a288d711ba 0x20bc198876d0ff6 0x48c4d48c2710f6))))) (q (q (q (q (w 0x23640018c7f1256 0xb547338b130ca6 0x21ec0ad88dc828b 0x7e410089b30146) (w 0x1dfc58384a511ae 0x1b142818733025e 0x69c0d4813911aa 0x1045898e67028a)) (q (w 0x20a446c80030a5e 0x28e329842b05aa 0xd1432b8a2d1b01 0x310c07c8a90825f) (w 0xd3c39e874d01e2 0x6a446c8c27124a 0x3aa419882d51b16 0xb545a181231cce))) (q (q (w 0x2b52078c1a90ca6 0x4e62dd8f370dbe 0xdcc32f848f1b02 0x4dc4148c3b158e) (w 0x18f20a2c6930e56 0xdec36f85470746 0x10741818ad50c3a 0x1cac37986930b76)) (q (w 0x1bcc078801082eb 0x4bc46a852f007e 0x360457888af1876 0x1cac09b814502ea) (w 0x22a008c8290d26 0x4446483691222 0x29cc0ea8dd481e3 0x3c4181859f096a)))) (q (q (q (w 0x44464872b0d26 0x1c7c37f83030b7a 0x1cac34986f301e2 0x9d46b840f18022) (w 0x5163b189b2825f 0x1bcc5b084171e5d 0x1c7c4a18a2c82eb 0x7060158efc8367)) (q (w 0x21b20e2c52d0092 0x5c3ec41c982e2 0x5c43f941cf8fb6 0x161c22f8ebc83e3) (w 0x8ce2798eda845b 0x9061df84490ef9 0x1a945d0424d8a5e 0x2a0c31a89810886))) (q (q (w 0x1df4397818b0dee 0x66c5b783c50496 0x195c3be42a3877e 0xa8e1df82a30553) (w 0xb2e2c6872f1b21 0x92a17dc72919f9 0xfd41f983bf0596 0x93612682a31d22)) (q (w 0x20f447e824b077d 0xa8e1df84910916 0x2b7c3528a970ef9 0xfcc1df819b078a) (w 0xfcc15482a309de 0xb2e15183bf09de 0x2662189c2a9077d 0x17a42f389811442)))))) (q (q (q (q (q (w 0x66c189877d0316 0xb2e165872f077e 0xfc3278bcf0115 0x1a34640840d0042) (w 0x1e9416587a907e6 0x9343e183bf047e 0xa8e1df824b0546 0x1f0c15180170f59)) (q (w 0x9041fa424d849a 0x1fcc1e3889e8483 0x90612087ad049a 0x3902151c0af0959) (w 0x1df4125865f062e 0x2a140a687ca8597 0x5f419887ab07e6 0x1fcc444834f0042))) (q (q (w 0xb2c01f864f049a 0x9040ce83c70f52 0xefc09383bf0496 0x536165803e824f) (w 0x67668f833105fd 0x17d4120c1591bb1 0xfa093c3bf024e 0x16d42ec424d8cd2)) (q (w 0xc4e4d8808a8597 0x39ba18bc6751591 0x1ca414c432d82f6 0x44608886208533) (w 0x11a2197c46309c1 0x3c4452e43558dea 0xd762dd891c86b7 0x123206fc37b01bd)))) (q (q (q (w 0x19bc6fe436d86f6 0xde631286bc86e7 0x19da1cbc1271659 0x192c522439d8b3a) (w 0xefe3378b928747 0x11021f6c34314b5 0x15d454e43f18de6 0xfd636d8bca87e7)) (q (w 0x1a206c64d093d 0x95c5c94007834e 0x103e1f28b6484af 0x216220fc0031561) (w 0xafc01f442d90ba 0xb06160803e857f 0xfa0ddc1bb007d 0xacc01f41b98372))) (q (q (w 0xb26164803e8567 0xfa220c665007d 0x197c01f44438cb6 0x116e330803e8893) (w 0xfa166c2cd007d 0xadc01f420d841a 0xad615a803e856f 0xfa10ac215007d)) (q (w 0x21401f421d843a 0x226044803e810b 0xfa03fc07f007d 0x1e401f407d80fa) (w 0x6fe0df803e80f3 0xfa0f3c1e7007d 0x7ac01f41e983d2 0x6f60de803e83d7))))) (q (q (q (q (w 0xfa0e1c1c3007d 0x83c01f40838106 0xc5618a803e841f 0xfa114c229007d) (w 0x8bc01f4227844e 0xfe115803e845f 0x72a0f6c1f503d9 0x7d40e841cb83ea)) (q (w 0x8ae0fa82d083a3 0x37fa0fac1f50631 0xc3c18480f905b6 0x2cdc3de42d186e2) (w 0x1f0437a808b1e9a 0x3d3416587c08633 0xc62234c52f08ca 0x11a407b8d8113f2))) (q (q (w 0xf043e086f50a86 0x11ac23884650786 0x2bda18cc7c503ba 0x54c1ba815d06ee) (w 0x374c4fc8e6702bb 0x1eb2243c1dd05aa 0x110432b83198632 0x12362b68af28917)) (q (w 0x123e1da87a5090d 0x11a623486f50f81 0x198c3d5848f0fe6 0x1e0c22086570f8a) (w 0x1862245c1270916 0x1e0a247c625089a 0x4fc3e2449f824e 0x132c2628aff16ee)))) (q (q (q (w 0x127c3d685d50f82 0xed43d28171072e 0xb2c29e413f8782 0x1f0424fc52f0dea) (w 0xf0c1e0813f0fe6 0x22c3de413f88ca 0x9a40e5413f827e 0x187c37683188397)) (q (w 0x18640e5861284d3 0x122c09f82690397 0x1f0209fc3c5024e 0xc663e2826996ee) (w 0x8ba09fc3c1027e 0x1143de44a5874a 0x14b40ea8371045e 0x2142a180f713f2))) (q (q (w 0x167c69287cb059a 0x49c24786f51e9a 0x4fc24f8d81078a 0x11ac23883c30916) (w 0x2ddc3e2864708ca 0x4fa24fc7c10782 0xe5c4e444ab8ca6 0x21546c081f10706)) (q (w 0xf04093813f0f56 0x122c235847108ca 0x1f020f8c08b0f7a 0x19243d587c516c2) (w 0x7c61e281f10ca6 0x15d43e5859f18b9 0x21546c082331e9a 0x11c423283c1024e)))))))) (q (q (q (q (q (q (q (w 0x1eb4366848b08d6 0x12ac3d542338dda 0xf140f881cb0466 0x11520f8c48b024e) (w 0x127c3d582338112 0xf04093848b03e2 0xe0e126823283e3 0xe5e1e081270f56)) (q (w 0x29dc3e0856905f5 0x2ac43b448b862a 0x186224fc87d10ea 0x8a2255c4410dda) (w 0x9143be80450892 0x5660cc819b02b2 0x175419889e10f79 0x15d442f89271032))) (q (q (w 0x8bc26187f30342 0x2242298b5b0462 0x191c3d487ab091e 0xf14093863f0c82) (w 0x1eb430f81590782 0x187c11e81f282b3 0x9140e986f0848b 0x9160cc83c3024e)) (q (w 0x68409389270de1 0x74a256c1990786 0x12b43de808b04d2 0x2e52134c1990782) (w 0xda41d489a902fa 0x249c3de84ad9366 0x7540d082650372 0x9a6134820d041e)))) (q (q (q (w 0x249c3de8e830959 0x12b42268244895b 0x7540d082690f8a 0x31fa106c20d041e) (w 0x1bcc614420f9412 0x1bc40e88382848b 0x7441cb42698156 0x1141d2815883a3)) (q (w 0x10432484310f7a 0x7440f886630f86 0xf0413487ad0856 0x1f0a0e8c1270786) (w 0x2a60f8844d0152 0x1f0c37a8b370a79 0x1ea432084ad8082 0x74404587bd0152))) (q (q (w 0xf0c09382690f5a 0xf141e082450f8a 0xf041e184ac8153 0x192424787a883a3) (w 0x1ef40e8863f0c82 0x9143e281270116 0x14220e8c3c50782 0x1b3c34486ad0d4a)) (q (w 0x185c70f84530f7a 0x1ea404484310c32 0x49c31f86410c92 0xf141e082450f8a) (w 0x1ea2054c1d10152 0x1f0c0f88397175a 0x1e940e880a90082 0xf0412287c50856))))) (q (q (q (q (w 0x2edc1c140a9878a 0x1eb405587a90de2 0x49c12287c50152 0x2a61e083c3078a) (w 0xe940e8c04511a1 0x841c1c72b04d3 0x114e1a1834f0f7a 0x1bec4a4847f0a09)) (q (w 0x1e941da86cb1646 0x12b632385ed0796 0x3444f5857d1d45 0x13340d784ac899b) (w 0x155c55e89a90362 0x144c32385ed05aa 0x13561408daa895b 0x191c5db8453095a))) (q (q (w 0x17b43f980a90f56 0x1ef45c487c288a7 0x114c053808b0f06 0x114e3f983c3024e) (w 0xd9a256c9a7163d 0xecc1d884df864a 0x13862b5818b0e5e 0xea40a1832b0265)) (q (w 0x14ac2b487170662 0x1fcc15c802102fa 0x8bc042809d09c2 0x83c3de8045074a) (w 0x19fc34383c308e2 0x6640d0820d037a 0x1bb422084ab0c26 0x1f1204ec3c5024e)))) (q (q (q (w 0xf041e284530322 0x170c04e87a90f82 0x1f1422987c08267 0x27604e87a90b86) (w 0x27604e84490265 0xb343de8cf70f95 0x841a7829f074a 0x53404e87f30ad6)) (q (w 0x15ac3c74133824e 0x534093809d0fe6 0xb2c37a8f0c8323 0xec46de87c31d7a) (w 0x1140c5872f09c2 0x1fcc09981910f7a 0x5341e08465013a 0xd43f9409d824e))) (q (q (w 0x5f40c581870042 0xb3c6e287ca806b 0x4ce04e81a9053e 0x1fcc29284d115a5) (w 0xa720c8c1270ad6 0x97c2c585930126 0x8451b819f0322 0xcc41a787c5075e)) (q (w 0x1cac22e8525176e 0x1f043e1809d024e 0x72a01ac0350266 0x1ea4376813f0552) (w 0x2741e28127006a 0x323c6b940358f86 0x149459d8b610dee 0xf943d48bb70f8a)))))) (q (q (q (q (q (w 0x49c01a87ab0156 0xd63e1809d078a 0x194c3d480ab0f55 0x21643d440938c9e) (w 0x1ef4125834303e2 0x27404987c3006a 0x19fc4d3893a806b 0x1bb425681a10c36)) (q (w 0xd0c1e188590f52 0xf1409387bd0496 0x14a2099c09d0126 0x195c3be813f8786) (w 0xf1409386ed0396 0x2edc3d44191813a 0x1f020e5c09d0322 0xa440f6420d8152))) (q (q (w 0x30ec31e83af04bf 0x1f0472e872b0de6 0x11c423283c1078a 0x8fc75985648553) (w 0xaa439586f30d26 0x5f40e587c50f82 0x2164198834f0042 0x4cc01a852f0126)) (q (w 0xd604e81910f52 0x1674045824b027d 0x123a01ac127006a 0x29dc1cb40938882) (w 0x22c12580350f5a 0xf1404987a9062a 0x3bfc245409d824e 0xe5c1e6864d023a)))) (q (q (q (w 0x1fcc010898302fe 0x1ea404e85750b02 0xf1409383150126 0x11c423280350f5a) (w 0x86045824b08d6 0x11944fd8f4f0539 0x1ef4125846b08e2 0x17d404887c30116)) (q (w 0x11a04ec021006a 0x3441a480ef18da 0x31d44e38d1f0356 0x15d41e685ff1bf6) (w 0x8343d5404792aa 0x2743f9804701df 0x1eb43d283b50c9e 0x1ef4010824b006a))) (q (q (w 0x192418c409d8116 0x1ea40f887c30082 0x92c1e08021013a 0x8601a87ad0116) (w 0x1eac3e08dd90151 0x7c204ec6490ca6 0x27402087c30482 0x2763d480350f5a)) (q (w 0x345c34386a508e9 0xd140c5872f0c2e 0x1df41258d3b0cae 0x1f0c0f881990336) (w 0x1ea404e87f3002e 0xd43d683c5024e 0x1eac1e68294813b 0x1eb4093877d0302))))) (q (q (q (q (w 0x1f0c01081a90c9e 0xd404e85f50122 0x49e2da87c08153 0x2443e180a908d1) (w 0x24601a809d0bea 0x26cc054c043083d 0x97460582c30a22 0x3b40728ae7163e)) (q (w 0x2443f985750e76 0x1e9404e864f0352 0x24601080350f5a 0x17fc68f82e918e9) (w 0x193404ec3cd0aea 0xe5c0f887a90267 0x10432680ee827f 0x2440a6813f0f86))) (q (q (w 0x3be01a87ad0042 0x1141d281590631 0x3bc3d484310f7a 0x4fc3e180410c7e) (w 0xf0401080350f5a 0x260a010c091029a 0x11ac01087f308d2 0x2440a6846508e2)) (q (w 0xf043194021806a 0x1f041e2869314fa 0x1bb430d40358892 0x3be37980348123) (w 0x175425080af0775 0x1f0209fc5cf015f 0x13bc5d840ef81de 0x6062ce82fe82b3)))) (q (q (q (w 0x18cc31e81ed0891 0x64665786930dbe 0x66616082b7049d 0x115a0cdc00f1809) (w 0x1dba0e5c089049a 0x1fc6a541f18912 0x3ee03a80fa841b 0x1fca11fcc231b01)) (q (w 0x326a120ca7504ce 0x7646c0424b99be 0x20fa133c59d12ca 0x293c1258c230b16) (w 0x92c5278d808497 0x2f544b842959052 0x25c40a3429d82ce 0x472154c3310686))) (q (q (w 0xae643d8971008a 0xc664648089108a 0xe5e327834310b1 0xea61cb80f110f5) (w 0xc641d48bb711ad 0x259414a80ab11aa 0xc660928a14852b 0x3c45928e5f1d75)) (q (w 0x162c2dc86ff03b2 0x191c48343b586aa 0x33441fc80f711ae 0xed46c08905197a) (w 0x1bd428388af03aa 0x89c6638314876b 0xdc44fd81c90332 0x1cac550803d10f6))))))) (q (q (q (q (q (q (w 0x1c8c36780d30e02 0x1f7428388291656 0x6fc19882f68777 0x724663838b062a) (w 0xda459f807f0572 0x235c50386470776 0xfe425784b90296 0x241465e869919a2)) (q (w 0x1bd428388af0b76 0x112215cc8bd1192 0x21ec31a88d5072e 0x1a4c6d186310da2) (w 0xd542c581d901e2 0x141c1da82b91b02 0xae645e88c90dea 0xe5c1d489710449))) (q (q (w 0xfac0a5859d0dea 0x1bb446a846708c6 0x1ada1d4c507199a 0xd422483190332) (w 0xd637a86930f9e 0xea401a829d0449 0x14940a58c071d22 0x164c1f586ed0b3a)) (q (w 0xae42318467199a 0x232437a85071052 0x16ec29f4035917a 0x219c41485bf1b02) (w 0x164c1f48524844b 0xae656c87fa853b 0x2c921d4c08b10f6 0x2d4c59543b586d2)))) (q (q (q (w 0xef4583868f0d8e 0x7ac31b43bb83ba 0xb3411843bd8836 0xf6c08482248783) (w 0x3c40cf837b03e6 0x10640f942258e56 0xe842dc8d8112be 0x8941d58265048e)) (q (w 0x9340c9822f0462 0x3c404588290112 0x7ce022872b074a 0x27f2112cc4b18dd) (w 0x70e22185f10386 0x2934058c0b108a1 0x141c6118d8107ba 0x17cc3ab43c3949e))) (q (q (w 0x2ac1708b8d082e 0x27041e1863112a2 0x141c37a88290b3a 0xf74223823e8787) (w 0x13c637423f949e 0xf0c11f82410832 0xfbc513404f8dea 0x14947118ad0847f)) (q (w 0x9065c88d730a4e 0x74a07dc04501f5 0x66c11780f3057e 0x4b20cdc0ab0116) (w 0x3992096c3df0cc6 0x6fc17b43c381f2 0x8962838224878b 0xbf201bc037144d))))) (q (q (q (q (w 0xc5441d82e1089a 0x1fc08e43db8b3a 0x8c46a880f287bf 0xb06160823087d3) (w 0x189445e807711a9 0xc2416982ff0302 0x1de17b831503ae 0xa840eb8e6b11a9)) (q (w 0x71e0d081b9038e 0xa3c45e8bc30c71 0x235c18a86f317be 0x7540f081d707f2) (w 0xb7c0818ab513fe 0xdbc03b81c7049e 0x1de13988dd1052 0x3dc18a80850225))) (q (q (w 0x5cc5a082a10fba 0xdbc1c5838902ce 0x1dc19883610ff6 0x290a03bc2731052) (w 0xe2457e8c15028a 0xdbc16a8e2b0092 0x224c43d80770686 0x3c446e407791b2)) (q (w 0x22ba0b9c077028b 0x2a2446a81c78156 0x235c02088bd0fce 0xa1413e863f02e6) (w 0x235c3f388d482e7 0x22bc3238a888837 0x106e20d88d70156 0xcc40d0858105e1)))) (q (q (q (w 0xeac11887fb0626 0xe940448e3f0762 0x191c3958045115e 0x106c45e80410c92) (w 0x9cc46e882911ae 0x9f41b480770116 0x23740788173050a 0x1dc045891100ee)) (q (w 0xbc016892a80ef 0x2af419d800682e7 0xcec74942859256 0x106e6f1808a85e3) (w 0x66a223c14511ae 0x66e0228089049a 0x1a3c2cf872b0e45 0xc2c1b48ef70a6e))) (q (q (w 0xffc04582d511ba 0x22bc081814511ae 0x14bc02088bd0336 0x66e0ea8447028a) (w 0x191c45780890949 0x235c0ea819b0c7e 0x66e2238045028a 0x234411884730ff5)) (q (w 0x1cac05583a5117a 0x2374414863f1272 0x22402281450116 0xb541f14453888e) (w 0xe9412687fb0462 0x114c02088bd052a 0x22c46e88af0112 0x29aa14ac447008a)))))) (q (q (q (q (q (w 0xffc31686c50206 0x235c14a819b0c8e 0x249c16c4145828a 0x1fc0d088af0042) (w 0x8bc11480750112 0x66e31f814510f6 0x22bc323864d1c15 0x249c0d0803f0112)) (q (w 0x237431f819b062a 0x2ed20cdc14510f6 0x142c6d183f10da2 0x11fc01942958042) (w 0x1d0421f843d0f0a 0xa5446b8dc107fe 0x1fc45780210196 0xfc03180750112))) (q (q (w 0x22f41a188dd1126 0xac0d0819b0082 0x14bc18a892712fa 0x26a019c14510f6) (w 0x235446b8b750432 0x9342208449115e 0x249c4be802b0066 0x236418a834305aa)) (q (w 0x66c020814510f6 0x22bc76688d68067 0x51443d824d0892 0x8449383da8137) (w 0x1d4044807f0342 0xcc04d822f0452 0x21ec0cd8041117a 0x51443d8e7b028a)))) (q (q (q (w 0x51455a887a8067 0x66e0e48b048137 0xb3414f814510f6 0xe5c43d40338066) (w 0xb6645e8145052b 0x235405580a3115d 0x28e45e803305b2 0x249c0d182e70f65)) (q (w 0x68c0f842d98e0e 0x14c416c820f116e 0x2ddc4f683f90afe 0x192446a88d7151a) (w 0x10427d863f0c9e 0x236444983430146 0x21ec019807711ba 0x39ec6d140a3828a))) (q (q (w 0x193c32488d511ae 0x51443d803311ba 0x3d400687508347 0x32fc4718101001b) (w 0x224c6d181d503e3 0x2ac457803311ba 0x28c0d18041117a 0x235c0ee81f0841f)) (q (w 0x224c05588af041e 0x68c02088bd0066 0x238c29041f18146 0x7744078ba9197e) (w 0xcc03b889303be 0x77e0f888d50346 0x207c1878e010a9d 0x1d343a98733020a))))) (q (q (q (q (w 0x296207accbf01ea 0x167c29a8369089e 0x37a428180fd15fa 0x3d40ea81db001a) (w 0x10f4457400d8de6 0x18f431a83f90cba 0x940ea86070bd6 0x3d60d588e3005a)) (q (w 0x235c3798693001a 0x1040f888d503be 0x236444980a30346 0x51443d803311ba) (w 0x181c1e386f0801b 0xe641b58e050356 0x1b14281830d0616 0x224c36486c109f2))) (q (q (w 0x22f40a2887b11b2 0x3b0c39f40a38082 0xc3418786c70a9e 0x22bc0ea8101197e) (w 0x1be4122863d0732 0xcc46c88930dbe 0x1a4c379814510f6 0x3b0c45741ab91ba)) (q (w 0x7541cc8e0515ca 0xc3c48686c705b6 0x2c941b48afd0616 0x14cc1fc859f0356) (w 0x236444980a30a6a 0x51443d803311ba 0x153c6fa40a38346 0x28a0d1c2a71732)))) (q (q (q (w 0xcc4fb88d70206 0x381a051c14510f6 0x26c0d5c1d503ba 0xcc46e80a311aa) (w 0x6a424283728137 0x2cbc1f68a0305e2 0x3404d834305e6 0x51443d80770066)) (q (w 0x1de03e83c0801b 0x1f634181af0c09 0x237443d801111ad 0x24e432381c68023) (w 0x12bc793409b91ae 0x81c03282b08147 0x20bc0708e05136e 0x362c091834b0672))) (q (q (w 0xb545dd8ea90352 0xe94022822680cb 0xc34757807f03aa 0x22c16a80f70296) (w 0x7cc07d8224828b 0x23541ab8ea90353 0x333436786ed06da 0x141c4338cbd1b02)) (q (w 0xcc437a80f11052 0x152420f41c78116 0xec40228e671ba6 0x1fec1ab82bb06f6) (w 0x22f4075831301ca 0xac0d08145038e 0x236416a8abd05d6 0xcc407888d71052))))))))) (q (q (q (q (q (q (q (q (w 0x238c49541458116 0x399c0e3c41f034e 0x3fc16a81dd1ba6 0x236413481df81f2) (w 0x7c607888d71052 0x20cc45e81df0351 0x236407b81f10ff6 0x6a637a80f111ae)) (q (w 0xda41d280450755 0x235c0d4852d1d5e 0x5160a2808b01e2 0xe841d281bb007d) (w 0xef20d4c083049a 0x8c20ddc24d0d26 0x79c028824f0372 0x7c62d38dd480a3))) (q (q (w 0x28920e9c26503a5 0x83e1ff81f38b4e 0x91634c84b30d75 0x2d206fc24701bd) (w 0x278a05ac44903d2 0x7c010426583ba 0xe6a00ac0150036 0x2c3200dc06d055a)) (q (w 0x183c3de401f89d2 0x7a134c947078a 0x7e1aa82fb0f2e 0x185a16cc4dd0bbd) (w 0x24ca173c441089a 0xbc637a85b5052e 0xbce45181310041 0x166c0b1810f07d1)))) (q (q (q (w 0x25443f88b6f07c2 0x9340e580890832 0x26ac27786f50b6a 0x1b345aa416382fe) (w 0x8ae146822a8627 0x1022146c6571545 0x1a4c1c8833984c6 0x1c8c25b82f08697)) (q (w 0xdb62da85071e1a 0xe46022818b0765 0x521ccc0451aad 0xb5c19fc33f06aa) (w 0x1c8437f80148757 0x187444e43b38c76 0xc3c1fc868f01ee 0x16d40ee832304ca))) (q (q (w 0x8b40958014877b 0xe640e6832506ce 0x62c0a688d10722 0x8b61d2808b008a) (w 0x52028c0510451 0xf060c581cd097e 0xf862c385b10bc9 0x28b41f1c4dd0029)) (q (w 0x126c22483a51136 0x16c44e43ed8d26 0x187437981910c7a 0x16d465786df0d26) (w 0x64634586b880b7 0x16c20e801509d2 0x4c00c802080b7 0x161c00a4013803a))))) (q (q (q (q (w 0x26740e685e309ba 0x2ec00a40198316 0x760c58a5114aa 0xe44114897b0731) (w 0x2ee22483a5008a 0x6f60de86891741 0x52114c5b70781 0x189c63c85b70b62)) (q (w 0x17a424b801487e3 0x82050c0a1122e 0x10fe03a841980fe 0x2322223cf5d10ed) (w 0x15d40044453801a 0xd0c7ab400983ca 0x11765a8894883cb 0x1b846788c2d0a79))) (q (q (w 0x118e37a87210e46 0x4fa232c0850461 0x11a61a184678aea 0x11a21a0c3411165) (w 0x113455944698006 0xe3460887ff11be 0x267c3b8827306de 0xd02235c3150006)) (q (w 0x2bc1a4846b1516 0x173c5938b210942 0x15d41d38c770baa 0xc0a68469062a) (w 0xbdc1e38bd6815f 0xd06220844d06f2 0x2ba1bcca771195 0xc541a040af82e2)))) (q (q (q (w 0x2bc31f8e870862 0x9dc5b98310815f 0x106411844698716 0x2acc1ac82b700a2) (w 0xc54312810d0882 0x1c0c09f4051889a 0x153a20cc88b1402 0x1c2c1c7838b0236)) (q (w 0xd8a08dc4610f22 0x46c2b68b2718ee 0x22fc2f68b4d16a2 0x2084333841900a2) (w 0x5c4323888b1186 0x2bc45588c103ca 0xd8e67388ba815f 0x6d438786bf0aad))) (q (q (w 0x34a43238793077e 0x131457f83bf85aa 0x220443880bd0baa 0x11ae323809d0aea) (w 0x277a238c4c50b95 0x4f42e644738b46 0x11cc1df8b6308eb 0x11ac16a814f08e2)) (q (w 0x191c4408871013a 0x21dc2ba887510fe 0xd0443e43bf815e 0x21dc1df83151516) (w 0x33a057c0af10ea 0x33e506837103c6 0x25f407283430bea 0xf3428e83d08683)))))) (q (q (q (q (q (w 0x21ec493834111aa 0xdbc1e483728683 0x34dc4f6871718ee 0x1fec1a485811652) (w 0xefe41485f500a2 0x17b45a685050235 0x23541e689551bf6 0x191c46c8893077e)) (q (w 0x20a402882b88237 0xe240b682ae877f 0x2acc3bb854f04e6 0x68438684610f22) (w 0x29dc3fd85050d06 0x37ec2f683d118e2 0x23544c683cd12aa 0xd0418a811b077e))) (q (q (w 0x21ec41488d91126 0x22f445788d70c8e 0xc5402540af815e 0x5208dc8cb0097) (w 0xd5416c817f0ae6 0x109a0b6c5b50e52 0x5b423187c706d2 0x20cc2da872918f6)) (q (w 0x101c2138a5e855f 0x94e1c4804904a6 0x94a157c2af015d 0x94e1b889270686) (w 0xd0c16a8abd182a 0xabc4d78017111e 0x29dc3fe42af815e 0x24c1c58349154e)))) (q (q (q (w 0xbec0b385690922 0x5437284e90ae6 0x118c16c836905e2 0x1ca41aa831502da) (w 0x24e05785b5055e 0xc1400a84dd13a9 0xbee3948441089a 0x309413c802711dd)) (q (w 0x1d745598ae912ae 0x19fc4b38bb90342 0x263453b896f0a0a 0x232c1e685ed07a2) (w 0x209439483150096 0x5c323888f119e 0xabc04989af115a 0x1fda013c0af002e))) (q (q (w 0xda40b687031c36 0x1ca463d84630fb2 0x24e01380af0b6a 0x23040498ecd1175) (w 0x2842013c0271156 0x125c41984f905ce 0x166c3f782f10922 0x7c2b4816d05b2)) (q (w 0x4a42da872906aa 0x7e0138877015e 0x100c07f81e3120d 0xcc472183a6804f) (w 0x39468e8d7f133e 0x11c404e802712fe 0x34a402b87ff1002 0x15d416a88331326))))) (q (q (q (q (w 0x11446880030116 0x7c39583a5029a 0x22bc32381448127 0x7c395809311ae) (w 0x2caa049c01f0756 0x1b8429e409d8d1e 0x39c0708d82815f 0x15ec1a78c990546)) (q (w 0x1fdc0b58027163a 0x222c461882103a2 0x7c39583a50c8e 0x24c45e88ab1182) (w 0x7c1d5801f0116 0x7441cf80568127 0x1cac1d280130066 0x7c1c080690082))) (q (q (w 0x30c51240338126 0x230445d88ab07fe 0xe62019c0930066 0x6541d2872d1b7a) (w 0x22c049801f0066 0xc5c004401f803e 0xb5469486a88067 0x3fc2508d7a80af)) (q (w 0xe9c2ea85cf15fe 0x219407b819702ce 0xcec02b80e501da 0x21fc2ba885f1a52) (w 0xc21583170066 0x25f2019c01f05aa 0x235c43d8c1504a6 0xce16a80030066)))) (q (q (q (w 0x1ca449181630bcd 0x24e2da801309de 0x65a019c01f0066 0x2e43b8c8b0016) (w 0x7c005834310ed 0x119a019c0330017 0x114c1a181710006 0x5fc4b340c38066)) (q (w 0x2240e585fb1972 0x7c394824d09de 0x318a061c0330186 0x23dc01683b716c6) (w 0x10ac0af889f0906 0x19042ba84fb1102 0x4a4223887910f6 0xcc00f80c310fe))) (q (q (w 0x1fdc0bb84188067 0x211445d40c390ee 0x2e019800a829b 0x41c1f481bf0041) (w 0xb02019c3150212 0xcc08c41638372 0x7c1268089062a 0xc7c56140338016)) (q (w 0x8c411781a103aa 0xdc457f829f0716 0x2d44020888f19c6 0x17b418a88c9169a) (w 0x2334020804b1196 0x2c04481710082 0xcc12684471192 0x7a0cac01f0082))))))) (q (q (q (q (q (q (w 0x19b2049c1950126 0x4720cbc96717e2 0x37422b41e382fe 0x93427787290fe2) (w 0x104044804b1196 0x1040ca8093119a 0x36ea025c00b003e 0x11b2049c57513d6)) (q (w 0xd2406ec9ed078e 0x94e32088ca832b 0x132028c01300a1 0x57c44f8483005a) (w 0xa8c12988cc8547 0xc49c85751642 0x4d4215805104a7 0xcc025800b003e))) (q (q (w 0xbe419880dc855f 0x8c4500819905be 0x4c0448453062a 0xb0631f8625089a) (w 0x28041a48177027d 0xc160893904a6 0x2c00f82af0856 0xa8a09fc0330096)) (q (w 0x10ac09a888110e2 0x21e443d8575015a 0xcc005801f027e 0x26bc320811a815b) (w 0x12c01980ad002e 0x41c010404b8016 0x22418a81e2815b 0x22f41b188768237)))) (q (q (q (w 0xfa2019c0330096 0x22fa02fc0f300be 0x17c0d0844d12ee 0x13bc3f881cb078e) (w 0x93402588c10066 0x2c18a801f0112 0xec41598f5e8017 0x266c1864033830a)) (q (w 0xb54044822f03aa 0x7c02283a5049a 0x1146a5401f8016 0x7c045404b8112) (w 0x108414d400b8016 0x7e51786350c72 0x9d402482550665 0x5c41b88ce31eae))) (q (q (w 0x14544f3405f941a 0x8cc1f3807a81e7 0x7ac20b845b0112 0x754506413f9a76) (w 0x3ca0c2c00b1b46 0x22bc46a83cd0c9a 0x249c4be83170012 0x260c2834305aa)) (q (w 0x34a44fc815d0611 0x368c0ea82d50aea 0x21d444088710016 0x3cc099887c81e7) (w 0x3ce004887510f6 0x1ac403d8c231df1 0x5540dd84490112 0x2d8437284170d26))))) (q (q (q (q (w 0x3ce00580f30267 0x10ac1a1885f08a5 0x267a004c0f30012 0xf2407e8d290e82) (w 0xc8428c8d13079e 0x1aac1fc849d05aa 0x21d4326887d16ee 0x21e427d888110e2)) (q (w 0x19541e987a082bb 0xcf4203878d0f5e 0x10ac190851900ae 0x21e427d857502ba) (w 0x21c4440887b088e 0x2c30f80f30012 0x3cdc27480148013 0x16d465786df0696))) (q (q (w 0x20da079c49b0e52 0x3cfc5bb80dd0ad2 0x145428b40dd8e52 0x37446583cd0c9a) (w 0x249c4be81a102fe 0x5c45682e50686 0x37616a801301e6 0xb3438f88ff0fb5)) (q (w 0x13bc1af834b053e 0x1ca434986f301ba 0x112400480f3002e 0x3cc09480130016) (w 0x2c00984490012 0x3760a98b808013 0x1cac09b81390029 0x167c56a41398d26)))) (q (q (q (w 0x15d438785cd0df2 0x226c35a84c30cfe 0x1cac349844901e2 0x3c6004800b074a) (w 0x24078872d07d9 0xf1c47c40098016 0x189430a86190cfe 0xbf2078c5f1089a)) (q (w 0x2d4127815385be 0x17c43b2844d0c4a 0x110c078415d8026 0x1dbc09d8c7281e3) (w 0x2c741d38c7704ae 0xdc457f8ce30602 0x2c9c00188b102e2 0x8e42ea41858aea))) (q (q (w 0x369c57f8ce30b52 0x6144aa8a8b02e2 0xc542ba8b270006 0x4cc2ba8b2101e2) (w 0x21f44a38a8a830b 0x4cc2ba887501e2 0x6160058009030a 0xa3a0ddc009077d)) (q (w 0x346468a81e906c2 0x8ba129c4490d26 0x7a622482b703d2 0x6fc07781251495) (w 0x58c0f48ab3049e 0xfe42108bf700c6 0xc544c687fb04a6 0x22bc0dd88d50892)))))) (q (q (q (q (q (w 0x21ec009800b0012 0x4960058133030a 0x4ce2c18b030099 0xa8c0bb834908cd) (w 0x6ee1bc88ac830b 0x10d42178bd30ba9 0x391a12bc0410006 0x95c45881330bfa)) (q (w 0x10444f848313ba 0x4ce2ba8b210006 0x3c4099895d0375 0x2bfc11c41338aea) (w 0x12845928369071a 0x25542e785d50b3e 0x2c8400188cb02e2 0x6ee2158575164e))) (q (q (w 0x15d459080030309 0x7a44e281ba830b 0x61418a808902c6 0x4c07881330856) (w 0x2c22481250012 0x3c468641338aea 0x15d462840f190ea 0x3c42d38089062a)) (q (w 0x15d40998879088e 0x114c09280090016 0x28b409c40f1824a 0xe9439586930892) (w 0x2404580f0824b 0xbec10a815c81e3 0x4ce24d86f31b46 0x6cc0b38149032d)))) (q (q (q (w 0x1acc33f80170252 0xcac192872909d2 0x66446d8d5b04de 0x28b4131834b0d66) (w 0x4cc567801509d2 0x112424d872901e6 0x2c37980130d26 0x2404580f10012)) (q (w 0x10046f48d708013 0x24442d38dd506ee 0x249c1b881c481e3 0x30c09a812992fa) (w 0x4940048877117a 0x22a445d41498016 0x61600482d50292 0x1cac0e8839f0fed))) (q (q (w 0x4c0c28877074a 0x240a488bb117a 0x1124079814c8293 0x52439483ed10ee) (w 0x52600480130016 0x93a0a6c08b10ed 0x2d428781070632 0xbdc14780ef0372)) (q (w 0x10847ac8315078a 0x49443b831504a6 0x52422480f3117a 0x24009800b0de6) (w 0x3cc45e81250186 0x24009800b0892 0x2445e836301df 0xd2c6f0890e830b))))) (q (q (q (q (w 0x40c1b884e90616 0x1ca40998acf1306 0x22ec22481850936 0x4c005814901de) (w 0x240a4814d0012 0x1b841fc83ba8013 0x3be37a85410a7e 0x3ba099c0e512e5)) (q (w 0x536757814981ee 0x38ca0c2c17b17e5 0x38aa0cbc33b0dfa 0xdc40eb852d0786) (w 0x6ce16a8549141a 0x2720ddc3771365 0x774187876706d2 0x7166cd8dba813b))) (q (q (w 0x20341ba83770ed9 0x8566eb82fe83a3 0x1b8437f8a390029 0x7745f680ee8473) (w 0x3be1b88d330ffe 0x27632481490139 0xc8c04e83f9015d 0xc4204ec6490dea)) (q (w 0x48c41740af8cce 0x77c757414985aa 0x77407c81c683bf 0xb542a48dd31d5e) (w 0x2c4c7518284838f 0x23a4142425385aa 0xebc0fb8e8284af 0x2444081836913f2)))) (q (q (q (w 0x3c4c1044263853e 0x1e42137c3071a72 0x9d657f80bd163a 0xeba14dca650029) (w 0xa8e61d8d5b139e 0x15d468f8f190e2d 0x1914701840a855f 0x203c5d485ed1046)) (q (w 0x315405442b383ba 0x2a616a8e670266 0x194c42f82e900ad 0x27e405482090406) (w 0x65c0998e671c0a 0x2c840018c5505aa 0x6dc09140578aea 0x1edc42d873d0ec2))) (q (q (w 0x23a436186fd0f62 0x347c157871713d6 0x15d459088170e26 0x146413a83d88153) (w 0xaac5b1877f02d6 0x2fe439e876f0cf6 0x2c84001837701ba 0x157a0dbc31d0aea)) (q (w 0x2a213ac575102a 0x23a428f40a9836e 0x132403841b78492 0x22640ed8bf90e8a) (w 0x48c102820b0e7a 0x1b0c37e83cd0c02 0xc3898d1f0e2e 0x2bd42ba81b71642)))))))) (q (q (q (q (q (w 0x12345ab873480e3 0xc1bb867b02d6 0x3341864123863a 0x48c03840cd85ba) (w 0x15c59080a915ea 0x1d22038c575036e 0xf641db87850992 0x15d45908bf9086e)) (q (w 0x81410581db0153 0xe5438b848104b6 0x48e2ba81b71a3e 0x15d45fc8b630151) (w 0x82c5f588f903b6 0x48c12c825d040a 0x2b9a054c575036e 0x1c405481a50d06))) (q (q (w 0xb442d40718aea 0x15d40498d1f0e2e 0x14641d383d88153 0x19ec155878102d6) (w 0x2c841bb80dd03a2 0x2a402b831d0aea 0x48e03886530c9e 0x19ec3d880e904e9)) (q (w 0xa410140e98e7a 0x9402a4029805e 0x3a40eb80290a3e 0x2c84054831d0246) (w 0x193c32980570aea 0x13f43ff402980e2 0x554448402f90fe 0xbc34980559b46)))) (q (q (q (w 0xc3439981d501c6 0xf643bf80dd0a92 0x347c38b86c30902 0x15d400187130126) (w 0x2432786530c92 0x1a4c0ea80548153 0x15d406e802f061a 0x97409d80090c92)) (q (w 0xbe2ba80a906a2 0x156049802d1a3d 0x9742af802d11f1 0x1c4014802f00aa) (w 0x15d41b8800900ae 0xbe62780688053 0x114a014c3710052 0x15645788d51a82))) (q (q (w 0x1924329864f11ae 0x1cac0a240578012 0x24e1b8887a80e3 0x15c02088c900e2) (w 0x2f1428f40298052 0xce2054c3cd138e 0x1a4c6ad835f0cba 0x118a074c4ef0e52)) (q (w 0xb5c4d5887d05e6 0x1bfc00a87230d26 0x1ca42da86f50e42 0x48e00b80690c76) (w 0x2440782d710fd 0x5439186930d1e 0x16d437a87210dfe 0x18ec394801700d2))))) (q (q (q (q (w 0xa41b881238246 0x1bfc14d402986d2 0x2dec53386cf0dbe 0x1bd42da80f30e42) (w 0x18ec39480090026 0x3a445641458c7e 0x19243298145135e 0x712074c0090026)) (q (w 0xe6c0ee804304f6 0x3552021c575036e 0xc3c34783f901ee 0x1bd40ee8265167e) (w 0x24940d588d4828b 0x68417f41ab840a 0x2d8445781ab038b 0x2c9422786cf0dc6))) (q (q (w 0x338c0a288d70d26 0x241c483430662 0x381459841ab8052 0x203407f80f91b36) (w 0x1fec0c28569036e 0x72400a8ce311b2 0xcdc0d585bb0b72 0xe2419883430692)) (q (w 0xc0048029071a 0x65c0998e048357 0x15d459080031366 0x746045887e8393) (w 0x26f449281a10339 0x1c3c33f832910fa 0x1b8c37c88750e26 0xc0c59288350d9e)))) (q (q (q (w 0x3dc0e481d10d26 0x15d459081b7101a 0x6ac00481450022 0x72400841458052) (w 0x3daa0cecc551ba6 0x2cfc25186230866 0x1041cd81dd04ca 0x265443a41db8006)) (q (w 0x1f443da89e5013e 0x5ac0b7873f19a6 0x59c00180f901fe 0x3dc2cf85750b9e) (w 0x27c39582a2813f 0x20340b381db03a2 0x2c840db85cf0b9a 0x2401480130aea))) (q (w 0x16ec00a84770b3e 0x1c443d41db8b72 0x5140ce81db0407 0x51601480090356) (w 0x6ae6d18f3f04bd 0x3dc16981a10429 0xc3c184820507f2 0xedc1dd167e)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,67),(2,262474118335216235877002027027),(3,262469584605138265085242023954),(4,17114497064),(5,140203169316904),(6,15033172055),(8,1008924520876867648),(9,163),(10,14631420108),(11,15100207189),(12,1153045214564884673),(13,463910898155986961),(14,1153045214094958749),(15,74357498236005668642996367),(16,9798992004),(19,57181517455367),(20,1148534458916790320),(23,1148535559233904704),(24,17047003220),(25,633893309312767021186458820648),(26,77077286042583875346677844),(27,1098996520873697413),(28,7933054820930525233193),(31,8560081975006121230376),(32,6980034645),(33,2743293865886204452127810362295750623559385111),(34,12953526312),(35,17614380564842122612747295941626069033),(36,4161183751),(37,123708548587560),(38,144295842289559092201246081758410215489540),(39,631417127814501688359462371380),(40,125904617898024),(41,5172633493308243056726681073467526),(42,9408879932257807892552),(43,1148541064509726816),(44,120960574955725),(45,42540468468895521576820424262248939693),(46,1108009218089869462),(47,3911169164119093190696),(48,1639361395613409321),(50,262474724126350174289821769757),(52,140202094542912),(55,31435871731116695655612432),(56,9408848402118855164000),(58,9195020328),(59,8560118002702353473576),(60,110510113611816),(61,8523364146483743998084),(62,468429893160837165),(63,9195003944),(65,110510113595432),(66,9731907624),(68,13490004008),(69,1581108),(70,454905898461274129),(72,8707894651364685938852),(73,123158187999295),(75,1071983719807115465),(76,17614380495505692020844087172137107460),(77,1035951073892573280),(78,9445881505704489836585),(79,4523452739908995450972052817895428),(80,77379997225455333127299232),(81,1153051260872089776),(82,633902377325937933077214470185),(83,959382182504931380),(84,683373430457058936797526196228),(85,15369674953),(86,118207634522244),(87,262472607473148177262026522656),(88,554663938795069819943981908104),(89,8781695140107338227888),(90,1108012517094187048),(91,357262081580970544754699716893816150919339007162410165617930998611989),(92,46733808074781),(93,77380624441780933567479848),(94,436895898267099168),(95,66498004403236016451846197),(96,62871743399174749788635270),(97,954868684588589140),(102,2550308883),(103,31133529496658407844020242),(105,16846069956),(106,47834259382294),(108,936854835097075848),(109,10133946418),(110,53332488478743),(111,9408708773486768914485),(116,9408852904069013774422),(119,631418941461494509791911354409),(120,252569087675405498722608807940),(121,9408884439714115543202),(122,40878588655867834022474756459866529797),(125,118210453102632),(128,47833655091207),(134,1098979475155214388),(136,959349742952816692),(141,1013420427613470760),(143,5838954549),(145,9408852904069013610560),(146,1148544913002471464),(147,8302039254093500825732),(148,46183850876956),(149,1153061707440578720),(150,125907840344200),(151,252559717098202302111119622148),(152,1031448024156020871),(153,50583239565331),(155,1153061708313092311),(156,9408884439713444364481),(157,7248511027),(158,436901396831928373),(159,1040457422434017320),(162,5172569111056360887984384385613868),(164,262474722835019529689472671750),(165,1008924524165496928),(166,77077212323132438330384425),(167,3355713563),(169,1098981125764972596),(170,1071983719337238694),(172,8560329705424642711688),(173,77077544427636639535734946),(174,9076838541685451817000),(175,50033618231368),(176,468429891147636781),(177,8560118007649551155240),(178,1013427027905618080),(180,262474724200294794715707490369),(182,77077507516134644168327325),(185,4630945797),(186,1148544913472413897),(192,959370086669647924),(194,990904630581108881),(199,4021858626415561875464),(200,9445804936813572653229),(201,9445881511201511907504),(202,70126146885075173236023325),(203,53332018683957),(204,102266460979240),(205,123154966519856),(206,554662120498889406468141187113),(207,140200686117036),(209,14905446628855235551270),(212,5172564159295797931638552089632808),(213,1148544913941979177),(217,3911007016939516403716),(218,8052379083746471807875246555832326),(219,3837337145229770563589),(220,95118829191208),(221,3557154854),(222,1040457422299570216),(223,90718635196456),(224,3099219652964123844614),(225,1040457422299242536),(226,1098981675117215781),(227,3911178174616077434921),(228,29319587351399605018632196),(229,114362699792424),(230,1153045213960839328),(231,1013427578130792464),(232,126450682822708),(233,1026924629963341877),(236,134155117174941),(237,40878264097689214006248261352797110313),(239,477438742018564137),(241,123707407442056),(242,6510092341),(243,96218475716648),(244,1040432680737505320),(245,127004801294376),(246,95668719894569),(247,53332018855968),(248,6510272550),(249,6510272582),(250,105565531840553),(257,9408848402112882409536),(262,1013416031379562536),(263,56631359103049),(264,35737685041184),(265,85771571437601),(267,807168341448865030987638505513),(268,454899300049502253),(269,8302034749398053027997),(270,128104984256552),(271,120960574447668),(272,12818227222),(273,9003024534996757266589),(274,74357424376964631934189702),(275,6789194543930004275240),(276,9445881507354295050433),(277,7084346956006177234985),(278,9445881507353623797800),(279,8560118009300832550952),(280,8560118009300698333224),(281,1044945627757707304),(283,1153045214430617760),(284,9408970008107035582668),(285,1769972931565568044),(287,1099004217589932165),(288,628941248031078837940175569033),(289,454903697760395269),(290,9445881511202048827568),(291,103915594154037),(293,77077101642727926034350237),(294,15638011944),(295,102266259734690),(297,2150150844943310495073391691841540),(298,35738289020960),(299,2150192935811340571723659049320453),(304,9445777915214869012642),(305,77378373619172491760377897),(306,495453140528119849),(307,67707705139246668746326068),(308,73751559392967085645004840),(309,970576426671518795111340769326),(311,982955826473932659667153264663),(312,968387732828618887),(316,77380661420849021664755887),(317,74357129228999522687541286),(319,3355828239),(320,7449518127),(321,123709353992393),(322,32039744191972570361397266),(325,963876435478708310),(326,9445804949459567386829),(327,124807187726388),(329,9408879932814342496418),(330,67707705076141294287757353),(331,1148541614467727495),(332,1148541614803247264),(334,125908377247901),(338,557137400099542536064081305744),(340,8117274542242538168373),(343,13429680098955309318188),(344,32038895664264827462058000),(345,2150192940648814904262932832829481),(346,97318524297256),(348,123155772080193),(350,102266460979345),(351,106114751766568),(353,32039670441028920833007637),(355,77379812771521546556113095),(356,106114751537192),(357,1148541615004549206),(358,11879456808),(360,262463238002821688166518407172),(363,1148541614467686593),(364,1153045214564876495),(367,12550823988),(368,12013690932),(369,74357940935334443680751763),(375,70126220946838673094656133),(376,77077507516134644034158792),(377,1031448024156020882),(378,139652338819137),(379,103366442385460),(382,1098979476094877748),(385,1148544913472233662),(393,1153061708783010014),(394,12415565864),(395,12885778485),(396,945858736622321811),(399,4094124070),(404,71939794170730649237487668),(406,86321730297989),(407,1040457422635442381),(410,32038784961277988551409668),(415,77077507516134643631456449),(418,127008962699471),(421,633902378396425620482678194338),(425,633902378211985196394403463260),(426,1148544363515273416),(427,869298643609600157),(428,1098981124422737972),(429,8302030241950000717958),(430,1148544913002586313),(435,851282595698409525),(438,5192928282312287594472423474921662),(441,4021840609816753848364),(446,12886466733),(447,139650796069038),(449,1148524018724479016),(450,255046176790539395337235800130),(456,9445746381770938777640),(457,1144024266985046113),(459,959322250329628713),(460,9445746381771072995368),(461,56628070391816),(462,117112081981492),(463,436896996167843869),(464,9408839394919600980130),(465,463922444504735785),(466,12953460776),(467,53332018831392),(468,123155772080180),(473,77380661402823077343625406),(474,1148555359436914751),(476,14647138180724011745284),(478,633902377437118297628939370537),(480,9445881507353623904449),(482,846777893941313576),(485,468429893161033801),(491,262474724200294784269340327980),(493,959376681658122280),(495,101165808263208),(496,77380661308244186030014624),(497,123709689569484),(498,123709488275657),(500,70126183868674899044253736),(501,981901830580838533),(504,9445881507353623863456),(505,32039965697035886888763408),(506,9408911450314413629510),(507,1026937276964839556),(510,1013428127953821748),(516,631425288912419899384035377314),(518,3726625152293264719880),(519,604184563050077048023790821586),(525,106109785006121),(527,3910993494593413103620),(529,631424986976031819071848169606),(530,1035941177416278150),(532,468430990793498671),(534,7858799421341408075817),(536,8560320627847918526517),(541,117112150016204),(543,9799016488),(544,15638241320),(545,128108608659496),(548,15638257704),(549,118209849221256),(550,125905154768936),(551,1148548762098712766),(553,15034138720),(557,128108608430120),(558,1182081070102560498961714816132588662172254240),(559,1148541614803345601),(560,15053020595190753755202),(561,77380661330763833568460990),(562,8560118009300698406952),(564,17614238526070640830855319893272002592),(567,77379554490081816338759708),(568,53332488609865),(569,53332421550106),(570,53332488618037),(573,468425493705203782),(577,53332153114644),(579,32040334685956157756317737),(582,6510305312),(586,14362001472),(588,1148541614937571529),(589,140203236532443),(591,864746109674258496),(600,14362878038),(611,1144024269468213345),(614,29319550552490896521216004),(617,101553347930352102320373776),(618,468430992672464943),(621,8560329695528098078856),(623,860291444220592181),(629,1153045213423575185),(658,14765695172),(662,4161183766),(676,3355779079),(677,77378373727299014991462420),(678,11878801468),(679,1819512527936544812),(683,468430992672440327),(684,1040449725718405255),(697,1153045214564819104),(705,26296571781038489540403204),(706,2150173130585465956269840052797468),(718,16443416628),(735,8043748802220925706402),(750,1157548814124908680),(759,120960709206068),(761,15436906723),(767,3837377681477190885412),(772,860284847150874779),(782,1153061708313116883),(786,16443547700),(788,1148541614467752086),(789,9445746396066402181280),(791,67076719624269),(792,120960574963764),(797,140202833731774),(802,463926289976598566),(812,3578965623613214162973),(830,125909182619853),(838,130307430383788),(840,201218077605934),(849,633902075611568394063201288385),(851,56629546786838),(853,9408879935014238273736),(856,70126220901799928511668391),(874,7416370328338242347144),(888,117112082825268),(913,1153061708313116862),(924,1787965337157812228),(926,1751958533056086060),(927,1823994134176776196),(928,1842008532686258180),(929,959351393092788276),(931,9261373541367915528358),(938,10219973647878851231810),(939,74357940935342691024519315),(946,127008962355252),(948,14352044320389790793794),(950,1783483730447679532),(951,1819512527466643500),(952,1842030525603495980),(956,423388948615282714),(957,17614380569794185001388763292597895172),(961,118211795779636),(965,3318087),(968,14942340130748496445506),(969,14610298737421724516418),(971,140202833838287),(972,990910129817288756),(973,123709353992325),(975,3318097),(977,1044961022799355956),(989,1108009218089869459),(996,1153047412447191216),(999,127008023134343),(1009,106115221397654),(1014,9408969986663806894132),(1016,1044958822098567304),(1025,3689691127350883926025),(1030,3910988990995329368068),(1031,60480052568105),(1032,135802304004148),(1045,127008023060627),(1049,5704687645),(1050,9408879931166014644374),(1052,10133970982),(1058,5839003701),(1068,7858781405290879688745),(1072,631423777755140872551546732710),(1073,17614380569794185001388756693380546564),(1074,2150190453584585937943940529537028),(1076,7933059321782179250228),(1094,127008694149255),(1096,125357748199465),(1098,67405252188283597323616392),(1099,123707407442070),(1104,9445881507353758081184),(1105,125909182521477),(1108,5839003698),(1122,9408839381174766108724),(1133,130307430523052),(1136,1026879545892315177),(1140,468400752277233669),(1145,4362567709),(1146,463922444504809545),(1150,1148541614803255489),(1152,963849490866380841),(1153,1040449725382860933),(1156,463922444504735766),(1157,8117549265122436989068),(1158,8254898198),(1159,51682885394454),(1160,5838979125),(1161,8560329699926614810769),(1164,123709957939393),(1165,1098995421161267333),(1167,73751559406505379969073204),(1168,123709756710964),(1170,3837377677628094783524),(1171,4362510372),(1173,3557064724),(1174,864776896872374336),(1176,144297005485757287149308028575904713277448),(1178,959367887646392372),(1181,59379802447925),(1186,9076834030390988882087),(1188,262470492037476332793191841836),(1190,959370087072161844),(1192,7933005284632488460420),(1194,6778691661),(1197,139653077975252),(1202,117111747322013),(1204,954851638131720256),(1210,1040451924875878495),(1212,46733808001044),(1214,4362510356),(1217,8302016735550037934284),(1218,71335183677961896652873934),(1219,9445746397714998100125),(1220,106115221397640),(1221,71939646583255715068379311),(1222,6788856729421622968349),(1223,1040445326731427912),(1231,1010191112280821755587106193452),(1233,124806919127092),(1236,4026966052),(1237,140202833797267),(1238,57181383041069),(1239,1035951623716372582),(1241,4161183782),(1244,262470492037476332793661743148),(1245,436895898602479645),(1246,8412616123095850721344),(1247,9445602264932790042685),(1249,9445804950009255952588),(1250,1148555905367113890),(1251,454914145604223049),(1253,64382089098034530724585524),(1259,67075914219597),(1261,1031445275377049796),(1269,6174695484),(1272,990895282651799685),(1276,3557081110),(1277,4362412049),(1279,47833453936662),(1280,116558702321757),(1282,7674624745370176069774),(1283,936835043887792261),(1286,4362510374),(1289,1108007568553975958),(1292,436884902009708561),(1297,1144038015243034652),(1298,6308945990),(1299,134154848739524),(1300,77380661339775981498007756),(1304,4058752127208035762198),(1305,9002898420463295316020),(1306,46734747344916),(1308,1040455223410835663),(1310,3837377677628094578708),(1311,123705863176220),(1313,16616688747296235092697038377055305734),(1315,110511455912081),(1329,119686054439279543999332385),(1331,126457259827241),(1334,9076843046387410083975),(1335,1044952225297277064),(1336,1153061707843395774),(1338,968391031362986036),(1346,3837359656632179826705),(1349,6788856736019498213428),(1353,66498779337645890406187165),(1354,9408947493955041632418),(1356,1040455222471213192),(1362,468429892288618569),(1364,9445881521099733975103),(1370,5839003686),(1371,6510329885),(1374,4026966036),(1376,35737148137504),(1383,1148545463630962895),(1387,139644487000149),(1388,532509),(1389,4362510365),(1396,135802035404852),(1400,9408879921819226218658),(1403,2150175606767148711559750597574688),(1404,436884902143926289),(1407,53332421550112),(1409,53332421566486),(1412,468430992873930793),(1417,47832111587335),(1421,876604),(1423,50581561843748),(1424,876636),(1426,1148555359436914878),(1427,6174548027),(1428,6174498845),(1436,17614137148688570892724093505833017390),(1437,1040453574143418569),(1438,631423777164660360175984369734),(1439,468430990793490473),(1443,6174416941),(1445,950370033166598281),(1446,3837386693622905561120),(1448,3837386691975785865248),(1452,468429892825489444),(1454,4949479940506231163900095528321224),(1455,1071983720276877513),(1456,1148544913740849353),(1460,67074571878445),(1463,108312969494662),(1465,4362559520),(1467,140203236565190),(1469,126459138875433),(1473,119687567288493310613225538),(1474,55528894308372),(1478,9003020034147855515804),(1480,139653010940109),(1484,14905446628855839596585),(1489,9408947485158948569250),(1490,9445881510652964102334),(1492,56631627472937),(1494,477438192128532521),(1495,113261375807631),(1497,1040449725382860936),(1498,9003038045797384519812),(1499,56631627259945),(1501,454892702778236933),(1502,53332622442525),(1503,35738289086505),(1504,73752887693691822062289096),(1507,53331481591825),(1514,4362510368),(1516,103910023536708),(1518,9003038053494167240836),(1519,959370087072415796),(1522,70126110207819738898301060),(1527,8523395679379461947524),(1528,963875883843239997),(1532,53332488618047),(1533,77380661366797576711749703),(1534,67073766473773),(1537,1099002018432000147),(1540,77380661402834072458666006),(1543,125354795368513),(1544,57181517258799),(1546,56629211316271),(1551,35738289135648),(1552,7674638256168252850309),(1553,140202431144134),(1562,122607224676495),(1565,1148544911525945506),(1570,83019436843090),(1575,6510272597),(1578,46732801286149),(1579,12349341831),(1580,4058752127208774099017),(1594,454914145604149268),(1597,140202833797265),(1599,35737685082148),(1601,6510256195),(1604,139652406370436),(1607,1108012517094449353),(1611,6510272541),(1612,3557007380),(1613,120960574890117),(1618,9076798001593969025077),(1623,1153061709118496990),(1627,382843356084346909),(1629,123705862881296),(1630,1108003719927685270),(1635,35738289086496),(1637,1144000073769394261),(1638,134154714497229),(1640,1148544913002610895),(1641,1918587496001439842308),(1642,53332622934081),(1646,1108007568553951367),(1648,53330676531248),(1649,6510092336),(1651,6510272577),(1654,67625804152854),(1655,7563957791726800871560),(1660,17614360195767043513140630773060124676),(1669,1049465172316979241),(1675,589329584920792348176835461254),(1679,53332018757692),(1680,51682885484566),(1681,53332622835729),(1682,53332622778385),(1684,50581092057133),(1685,47834259144711),(1689,4362584093),(1694,53332622876701),(1695,1013406682913554568),(1696,1148544913942175945),(1698,2398355985748044619813),(1701,123708011643016),(1702,53331213131793),(1709,1153061709118496958),(1710,58830784634918),(1713,702640713217318928),(1721,1144037465621504206),(1729,262470492037476332790507159556),(1730,17046929473),(1745,140203236565158),(1748,9076870067985173766183),(1750,12013199425),(1755,91266646589540),(1758,12818505781),(1759,1099008066954502340),(1760,57181517570055),(1766,2150150837085292667578302660321301),(1768,9076870068535266394247),(1770,6308945958),(1775,9445881521099197178046),(1780,6308945939),(1781,35738289086512),(1784,212949263467218831024366600196),(1787,56631157776457),(1788,6107603012),(1789,55531444805705),(1793,3837377684775725506565),(1794,262463237744544753136515039236),(1808,11207614486),(1810,1040453574143418518),(1814,262471398990104467996261335084),(1826,1044949476249747591),(1828,7084198295983431950400),(1829,127007486189734),(1838,131407143452876),(1841,436900846203306001),(1843,29140413947945),(1855,139653413634153),(1861,14942322109752514502662),(1866,51682885386247),(1868,1031444175731146949),(1869,75566055071188231870718099),(1871,7674732831760427630725),(1876,55529364168745),(1877,262474118261451777580300820486),(1878,17614339982688731633137785590465757223),(1879,56628405936150),(1880,887268507200053349),(1889,454917443333464069),(1890,463922444773285961),(1894,56630687899713),(1895,139648446504993),(1896,864776896872185889),(1899,28412966872730374338822148),(1908,1035953271506542656),(1909,1026930679089012800),(1910,1035937878343753792),(1911,139653413404777),(1916,119860794826885),(1917,609138438975003871660595593416),(1923,1031442525657587809),(1924,110513267851397),(1926,1108007568553976006),(1931,262471398731841019023376564228),(1946,76775866352537745550262422),(1951,140203236565127),(1957,123314344747336098625716290),(1963,6510092348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x90c04c80f91019 0x291c12788af04e6 0x27c40a3814b0656 0x22ba04cc8d90662) (w 0x3fc5238cd318ea 0x6dc40680f701f2 0x6ac46a80990ad2 0x66c1be81db11ae)) (q (w 0x59c0a286f50026 0xd0c46c8331071a 0xe041a487fb066e 0x338c01480090712) (w 0x125c30486b88133 0x13b404a81850286 0x1c6c0cd837d002a 0x26438c85bb0b72))) (q (q (w 0xcc467183490ff6 0xe041c6838902ce 0x2660a280290026 0x275c28c86011005) (w 0x28d407186c30276 0x10c184820504f6 0x15d41cd81dd167e 0x11c44aa8d828087)) (q (w 0x21f407c80ff1bf2 0x15d400189bd10ea 0x6ac41a808b01c7 0x2c8437a804303a2) (w 0x240148575036e 0x130c0c8404381ee 0x173400a819f152a 0x16ec2dc871b013e)))) (q (q (q (w 0x2034021859f0e32 0x15d40ce8b21036e 0x51437a80290026 0x26410180990012) (w 0x1a467088c88133 0x26602080290132 0x26401483470711 0x50e16a8e66813f)) (q (w 0x516389825d0e1d 0x38a0a3cb2503a1 0x356c6d181550e56 0x52e03481d10d26) (w 0x1c6c0d5815501c5 0x52c02181d1033e 0x243418481d503ba 0x50c0a286c30df2))) (q (q (w 0x9440148575036e 0x27c0348099046a 0x1a410180090082 0xeca021c041013e) (w 0x2662da86f50e52 0x1ca4450816d0ffd 0x15cc11c409f8692 0x1ca465780e38b6a)) (q (w 0x1ca41de809f0b6a 0x10c1c4838d02ce 0x26ba04fc0290012 0x24347869304ca) (w 0x81416981c48297 0x1d520b6c1dd0612 0x22b40db80a91bf6 0xa644aa8c8f0ad2))))) (q (q (q (q (w 0x260c46586df093a 0x1bcc24d81ab195e 0x1c8c189816d135e 0x59c0018729130e) (w 0x2fc41a48deb119e 0x1041c4838d0662 0x2404f814b0702 0x73a054c0290086)) (q (w 0xb2c2c889fb030a 0x27c1988bf10152 0xa400480430712 0x11ba04fc3810082) (w 0xcfa054c5b505ae 0x2a451f846f1142 0x52e2da872905b2 0x32bc16c80a90471))) (q (q (w 0x52a054c7290b6a 0x52e43f808b1066 0x2632054c8330151 0x11bc2a080e3021e) (w 0x187465786f505b2 0x1a4c04b88750e52 0x25e43e80a90b6a 0xef4091814b0356)) (q (w 0x27c03480290012 0x2a602187290082 0x67c61d837b00b5 0x52c349849b0152) (w 0x27c03483bd0246 0x4c02080430e52 0xdca021c0290012 0x15a04fc13b13ae)))) (q (q (q (w 0x24aa054c04319c6 0x7ec071c9a90586 0x43e32488e71366 0x1924014887f0116) (w 0x48e05480090086 0x7540fd8db701c5 0x193c32480291366 0x4e2014c0090086)) (q (w 0x350419488750d0e 0x22c43e40e38d26 0x194c31f80e30273 0x38e01780090c9e) (w 0x15c05481230052 0x26ac17940298086 0x26bc5bd8a670153 0xa402180090c92))) (q (q (w 0x3cc0d588ca8247 0xa400b80e90246 0x4c021863f0c9e 0x13144cf40298012) (w 0xe1c1d385d509a6 0x1dc43cf87b1055e 0x15d4593876f0e7a 0x5c426940439906)) (q (w 0x37606e89f881d3 0x65c09981c91c0a 0x2d1c590800318aa 0x11c07441238aea) (w 0x2e64021879f12aa 0xc15682a1164e 0x11e2ba8b471642 0x2401480e98246)))))) (q (q (q (q (q (w 0x133c264899e82db 0xdd45fc82b10ee2 0x15d45a38b210006 0x1b2416d809e8323) (w 0x644184409f8d86 0x2d1c0ee8c11013e 0x218c4e341918aea 0x25542f682b31c06)) (q (w 0x7440ee8c110322 0x2c845a3812302da 0x2400180290aea 0xb6c716809e82db) (w 0x99459f8309094e 0x77446c80030126 0x27e43d82a71822 0x2ea41598dfb0f21))) (q (q (w 0x21ec0d1809f12aa 0x232403881dd1822 0x1040b688d911ae 0x27e00480030052) (w 0x2d1c15682a10085 0x2aa408740438aea 0x1bfc37a81d10b72 0x1cac0c987c9002a)) (q (w 0x239c5bd804310fe 0xa414f86490c9e 0xbc0048a670c7e 0x193c02b88e70086) (w 0xa4004809f0c92 0x5426180b2805f 0x15e2cf85b90b9a 0x19fc0a386f90e1d)))) (q (q (q (w 0xd140d5832900ae 0x1a4c30f829f0cae 0x11c0348575005e 0x10400480290246) (w 0xc2413b82b080af 0x2a140fb86c9063e 0xf342ff89c71a3e 0x139400a409f8aea)) (q (w 0x1b941ae8c230d62 0x19740aa8b61082e 0x27c045869310ea 0x11c03480570272) (w 0x15d40918b21168e 0x10401780290012 0x2ce4100840c808f 0xa841e685ff1bf6))) (q (q (w 0x24c6a2405792aa 0x4403889270686 0x104464802f0c3e 0x2c92049c0470012) (w 0x1a1c00a86ff0b72 0x1a4c1a281ab0652 0x68c2068790813f 0x2ce1e681f70402)) (q (w 0x19c066841f0611 0x3d405b840d03fa 0x24943038a3d0d8e 0x10430f83cd0166) (w 0x255415388d91126 0x244a059c5810ade 0x2de457865d09e6 0x1f7434986f30166))))) (q (q (q (q (w 0x187c0088029055a 0x2324049809f11aa 0x11c004802f0082 0x2cc02b80b68167) (w 0x1f74049809f11aa 0x23644648011055a 0x2402080471126 0x46017861f0052)) (q (w 0x10c07180dd1365 0x193c01785751642 0x24014801103fe 0x44329864f00aa) (w 0x16a008c009005e 0x8f439486930936 0x31ec04e87de805f 0xab42da80090e52))) (q (q (w 0x11e00480110052 0x125c2c08cbb0bc9 0x5427486b906a6 0x2714148863d083a) (w 0x32bc01787230dbe 0x4c02386930936 0x241568729053e 0x442da86f50052)) (q (w 0x179c27582ca808f 0x2b643fc40558306 0x13d4394801700aa 0xa400482ad039e) (w 0x52a023c0470022 0x16d40048729013a 0x4400b804700d2 0x16d401783a080ab)))) (q (q (q (w 0x3cc32b8097005f 0x1a4014829f0026 0x1540088017008e 0xa615080ae8023) (w 0x2da44558ce302e2 0x3dc36182db148e 0x2be418783090fb2 0x77444588c306e2)) (q (w 0xe0400880090186 0x11e00888c1117a 0x338c5b98ac10051 0x22ac02ac1710053) (w 0x22ec44588c302ea 0x4400488bd008e 0x1f641988184808f 0x27ec00a85690716))) (q (q (w 0x16e466a837102e2 0x30c023859f0b76 0x4445e83811176 0x169473140478012) (w 0x1db41378b030f22 0x2f1c19b836f0a9e 0x2b041568a1915f2 0x339c023405782f2)) (q (w 0x16e0088047917a 0xdc455a83bd1175 0x16c394801103ba 0x1d1c65740698012) (w 0x243c4ff859f07f2 0x2ad4454810303aa 0x27ec3ec8c7b1176 0x2402d872906e2))))))) (q (q (q (q (q (q (w 0x1a446086930de6 0xa3400a405b8022 0x1a634987290936 0x22fc5bb8413008e) (w 0x194c32788c11156 0x44004805b0c92 0x230c0e3808a808f 0x2401c82510c92)) (q (w 0x16e008804710ee 0x44023841b10ed 0x230402d88bb0012 0x5cc21e405b8022) (w 0x18f419a802507f2 0x75407c8ea9170a 0x22ac4d9852d117e 0x5d436f83690356))) (q (q (w 0x1cac4618caf0e46 0x22c34986f30012 0x96008804710ee 0x1ae469284ed0fb1) (w 0x54578868b1156 0x4c61d859f0b76 0x24e3958693026e 0x5d401281ab1121)) (q (w 0x2401c80930e46 0x16c34988bd0e56 0x96008804710ee 0x2c0c13e849d1291) (w 0x244408f8dd50b7a 0x50c317859f0206 0x377c2cf86f90dfe 0x230c0458dbd0606)))) (q (q (q (w 0x11c43b872b1116 0x16c34988bd0012 0x9600880251176 0x22c6de89bf1d51) (w 0x170c395887712d2 0xbc0ad88bf1176 0x9402d82931876 0x4402388770026)) (q (w 0x337402940098012 0x4628386f51e1a 0x118c2a080f70441 0x9600485070dea) (w 0x2428386f51949 0x50401b811c805f 0x12442cc88690042 0xc541aa8cdd07b6))) (q (q (w 0x141c37a87830bde 0xd2432c40378b3a 0x2401780368073 0xfbc1eb887c808f) (w 0x4459e80d317fa 0x14b424e836906ea 0x3dc08384250042 0x150466e83f905aa)) (q (w 0x21d43238f0d006e 0x141c37a888110fe 0x2b6c3fd40118012 0x46023801080a7) (w 0x218201cc1770071 0x14b44fc836903aa 0x1a7420e854701ee 0x11e00485070dea))))) (q (q (q (q (w 0x4c12589650b7d 0x24e0f287ee80b7 0x3846948b2910c9 0x21fc16a8abd01ce) (w 0xd3c2be8adb1102 0x21ea049c0030126 0x16c029c09300a6 0x44509853d01ee)) (q (w 0x4600485070dea 0x92049c0130705 0x41c4a840258e56 0x284c29e89450352) (w 0x445d1823d004a 0x4c00485070dea 0x7542278d168023 0x3dc18589f906d2))) (q (q (w 0x141c37a87cf0a82 0x11c16a80091676 0x4600884490d26 0x18c417087571719) (w 0x14f42f9895100b6 0x1bd4012c0ab14ea 0xdc009859d0a0e 0x47201bc0090022)) (q (w 0x76403f8077031a 0xf6c00a802116de 0x1e0c18a8cd1199a 0x11242ce85070f9e) (w 0xdc59d8011024a 0x11a41c740118012 0xdf201bc3430422 0x110446d826d0722)))) (q (q (q (w 0x1c040cc82450146 0xdb434c87970e3a 0x3c341f2850705e2 0x1de00987290dea) (w 0x1dc009844901e5 0x8fa008c0090022 0xbc43f40778dda 0x1b3c37f8bc0805f)) (q (w 0xda40178047164a 0x44329814d0a5a 0x41c010807701ee 0x141c37a8cdd0a82) (w 0x342c122402f8012 0x4dc5e04047884a 0x11c3498cd10626 0xbc3958ba3058a))) (q (q (w 0x3374083802100ee 0x141c37a8f0d0a82 0xbe00980110012 0x22cc43a82210605) (w 0x1dc4588bad072e 0x337407b81070042 0x1bd401788b50a82 0xbe00880090a0e)) (q (w 0x843958c091235 0x3dc02d810700a6 0x2cec5098cdd0a7a 0x2428386f5005e) (w 0x1ff41cb87ee805f 0x14e1b88bbe808f 0x16e46a80710529 0x5418586ff0769)))))) (q (q (q (q (q (w 0x21fc3a0841d05ba 0x3334246805508c2 0x1a9c1ce8b210b3a 0x3374010802301ee) (w 0x13142838541020e 0x10f403384390996 0xfe40178783078e 0x194c37a80091e1a)) (q (w 0x107406040978022 0x25c43f87d102ce 0x44401d84c300aa 0x8421c86a7150a) (w 0xf1c59080f7020e 0xe742a08cdd07f2 0x141c37a8f0d0f06 0x44329802f0012))) (q (q (w 0xee017808b0006 0x840118ac11019 0xdc40b880f7020e 0x22c43a854119ba) (w 0x22d400485070dea 0xee017803b0022 0x141c37a8b3b0049 0x2401d80130b3a)) (q (w 0x334446b4025805e 0x162c07b86a7002a 0x150466683a907f2 0x141c37a8f0d0bde) (w 0x24017859d0022 0x1e6c04c4025804a 0x141c14b89ab0042 0x14b41b48009004a)))) (q (q (q (w 0x94004862901ee 0x62474f8020805f 0x1b435387df1356 0x12e431480f7087a) (w 0xfe451383c7095e 0x161c66680151472 0xa5c017859d0a4e 0x2428386f51e1a)) (q (w 0xee00880250ca6 0x18c443a840f01dd 0xbc2ce83fd0116 0x26ac01080771122) (w 0xec28382970022 0x46004802507ca 0x4a2012ce9913b5 0x2400185130072))) (q (q (w 0xbc01a82b8805f 0x442da842b0a26 0x33ba017c0090a5e 0x2adc3f7403582f6) (w 0x1f441668085006a 0x167c017887b1a4a 0x16d42dc85bb002a 0xfac056402f8022)) (q (w 0x21408e40358fc6 0x31a01dc1670426 0x61c11280df186a 0x358c07d8045010a) (w 0x1bd42e985cf0986 0x1b609283a50b3e 0x349403680450075 0x242cf80930856))))) (q (q (q (q (w 0x1c201dc02f0022 0x442da80090136 0xbe01781250076 0xde01b8bbd0fdd) (w 0xee2ce85071999 0x16ec2dc8015005e 0x21f2017c0090022 0x614012833110b2)) (q (w 0x11dc01480370fa2 0x173c2b485d309a2 0xbc32983170b3e 0x442dd85b9002a) (w 0xd5a012c0030012 0x2a4c24986cf04f2 0x1cac0be8525199a 0x75c0dd40298026))) (q (q (w 0x1ec4030814315ee 0x1bd401488010ed2 0x5423b80090a0e 0x2ef421585bb0b72) (w 0x15a42e984c50986 0x167c01785cf0ada 0x9600180250022 0x242c11e8baf1409)) (q (w 0x13b404a8593017e 0x5ac0b887d10fde 0x167c0b380151a4a 0x164c02c8028806f) (w 0x1ff433f842c8053 0x1ffc349832f0d72 0x240b58801090e 0x84c27682cf0ca6)))) (q (q (q (w 0x2428386f50052 0x442dd85b9002a 0xdc395802f0856 0x442dd85b9004a) (w 0x2401d80030012 0x442dd85b9002a 0x23543768ccc804b 0x141c43d834310b2)) (q (w 0x16ec2dc80150076 0x9401786530012 0x1c201bc0110b6a 0x16d4012802f0ca6) (w 0x29ba012c0370022 0x21d2017c24d0112 0x54017802517aa 0x2400885bb0b72))) (q (q (w 0x326c29c80b0806f 0x167c5de40599e12 0x3ec02280350fea 0x2400885bb0b72) (w 0x1640104061804a 0x1841ee80890896 0x2407d8045006a 0x16ec2dc80150b6a)) (q (w 0x22c201ac0370022 0x1fd201bc29d072e 0x167c01b8059977a 0x442dd85b9002a) (w 0x224201bc009004a 0x21d2030ca67065e 0x11a01bc025006e 0x2594055859f177a)))))))) (q (q (q (q (q (q (q (w 0x16ec2dc8015006e 0xde01a80090022 0x141c37a802900b1 0x16ec2dc80150b3e) (w 0x11e00480250022 0x216458d81df11bd 0x1ff45db87fe80b3 0x25945788059069e)) (q (w 0xdc01a80470156 0x442dd85b9002a 0x2dea023c0130012 0x11c03080ab15e2) (w 0x16ec2dc80150012 0x4c01b80350022 0xde0b88ed0806b 0xdc4b2817110e9))) (q (q (w 0x5ac01487f4806f 0x5401285070dea 0x2400885bb0b72 0x114429c81148053) (w 0x2594109808709ce 0x54004802907ba 0x59c00885bb0b72 0x540048035006e)) (q (w 0x9400885bb0b72 0x16e400a80090076 0x22ba014c0110b76 0x16d40128029005e) (w 0x442dd85b9002a 0x2ac02d40358012 0xa40048025115e 0x235201bc0110b6a)))) (q (q (q (w 0xdc327809b065e 0x16e400a85b50012 0xd401480110b76 0xd4133804e806b) (w 0x16ec0128029115e 0x4600480110b6a 0xc62014cccb118d 0x22e201ac50f020e)) (q (w 0xdc402440378022 0x6d40898045110a 0x322447685a30f26 0x5ec16680c9011e) (w 0x13142e287e5010a 0x440f784c309a2 0x13141f94047817a 0x11c2e985cf09a2))) (q (q (w 0xc00888ed118e 0x20cc4024047806e 0x231a023c0470022 0x11e023804f8022) (w 0x1662e485c70279 0x364089808f1911 0x130c26887e5010a 0x221402285750b9a)) (q (w 0x59c008805902e2 0x231c00888b9008e 0x4476740598022 0x6ca023c04700b2) (w 0x53c239405991da 0x1d04265846115fe 0xb542a4847108ea 0x44476813318aa))))) (q (q (q (q (w 0x22e402380030aea 0x12f444a405b8022 0x76397801c80c3 0x1b62c9858b0029) (w 0x272a038c013049d 0x4c5f7408f8026 0x26600982a4812f 0x2d2a04dc01304c1)) (q (w 0x4c204409d8026 0x28e00982bc813f 0x56a056c0130445 0x4c01940b18026) (w 0x2ce00981988067 0xbba009c0130695 0x10440e540b7882e 0x3e439c40bd89b2))) (q (q (w 0x163400a40bf81fe 0x24410e89848183 0x24637685230dca 0x1de2061c72d07e1) (w 0x242063c5ab0242 0x117c11b86af1d32 0x82048c18b11fa 0x2392041c08300f2)) (q (w 0x26e2064c8b90156 0xe12066c30b1606 0x231a069c5a10b4a 0x44466405b80b6) (w 0x4443c40d991d6 0x4446e40dd910a 0x29c2071c8c901bf 0x13a41f140e786d2)))) (q (q (q (w 0x233c00888ec81df 0x2af412c892a81e7 0x316425488f481eb 0x11ec35f86c11e2e) (w 0x3f46948bfd035a 0xb546e080f51352 0x3d61a6864707fe 0xb5407a8ced17f9)) (q (w 0x6ac5d240f587fe 0x232a07ec7290d56 0x231a087c8e50022 0x4445c88dd07ca) (w 0x48601b88ac8223 0x48e40280110ff1 0x3d2a092c009118d 0x161c06041298af2))) (q (q (w 0x9340558499159e 0x375475689108183 0x326a099c2d50b4e 0x56405e807b1ae6) (w 0x22400885591676 0x4f600488d2826f 0x2b41cc84df0721 0x51e02283a50e5e)) (q (w 0xb8a009c013195d 0x1c43e780210cfa 0x1bb40e181bd0a0e 0x1bdc2f880b5068a) (w 0xe641bf8390816b 0x290a0a5c3a50e5e 0x53607283710092 0x115a0a7c35b1d35)))))) (q (q (q (q (q (w 0x26220aac98f09ae 0x56e08b8107087e 0x2424d802f0029 0x10ac044815511a6) (w 0x2f720aac8cd0892 0x5477d879b0da2 0x126c3798693159e 0x233422488d30012)) (q (w 0x74c05d416782aa 0xe94397820d0722 0x59c22940bb808a 0x1124044815882cf) (w 0x124097838882b3 0x140d88371141a 0xc1a1897d1352 0x3cc08782d50432))) (q (q (w 0x52c1238390800b 0x4400e83a50e5e 0x59c00280dd0093 0x1140ad400581c6) (w 0x8346448116825f 0x4a0a5c0450316 0x1ca4009c4dd0b6e 0x110c0aa88d30d56)) (q (w 0x25f20aac005119a 0x231c4428343029a 0x36416a80b50092 0x17d400181550022) (w 0x2114002c0e3000a 0x2d6396822c8093 0x2214209849b0029 0x2240258a99005e)))) (q (q (q (w 0x2ee05d8884829b 0x2b3c77d80e71221 0x2ec39486f30d26 0x4942978449029a) (w 0x140068049002e 0x1ca400980688177 0x4c0a388848027 0x1243768443037a)) (q (w 0x49405d8005001a 0x4e002800d002e 0x12443f80b511d5 0x14bc0068013135e) (w 0x116c09b4013800a 0x1a667380128093 0x17c00940b58c3e 0x187c05a80f300bf))) (q (q (w 0xbac0e082ec816b 0xe9423283928177 0x68424a80250892 0x4d42be834f163e) (w 0x4c05a80dd008a 0xa2a012c1210c3e 0x39e022817d025e 0x48c01280490929)) (q (w 0x9605a80dd01ce 0x44c11380f71c41 0x12602280850592 0x3c6009800301e1) (w 0x41616a81050175 0xbac0158e951dad 0x169c089c2d505da 0x21d209ac013073e))))) (q (q (q (q (w 0x2d430f802501e2 0x244475589f881e3 0x220407880010206 0x9409a833b069a) (w 0x630f8513016a 0xd34078c1330025 0x144c01281350676 0x24c40041338c3e)) (q (w 0xe7c000813311da 0x630f8013004a 0xcec1a6888101e1 0x2002099c513026a) (w 0x4cc02280f11312 0xe7c09a834d0676 0x3c604485130026 0x2d430f80250002))) (q (q (w 0x960be812e8003 0x24476805f1109 0x234a02fc61f0002 0x2405ac8c7189e) (w 0x4be000861f0026 0x2f9401e83a50461 0x22422d84170466 0x1140978047027e)) (q (w 0x430f801300be 0x4034887e8003 0x40c4848874807b 0xb5401e88a90b4e) (w 0xa04214828680bf 0xb540f0827f1822 0x28c43df869080d3 0x47c08185ad0ee2)))) (q (q (q (w 0xffc034831701ea 0x3bb443a83ff144a 0x17c0098001108a 0xe7c04987fe80bf) (w 0x1a6107800111d6 0x1a445c80930fe9 0x22c2034c05f073e 0x6bc2b488b90122)) (q (w 0xac4328d2901ea 0x2c6c4d4831b0196 0xafc1988367087e 0xcc1cc83ad1a96) (w 0xc296854b06d2 0x62c08b80f705aa 0x4c229872f008a 0xc2a009c05f00d2))) (q (q (w 0x2b6c1b880270176 0xce1a1864705aa 0x364090851310f2 0x4c25880010026) (w 0x1184360862e8027 0x1dc42998b03080a 0x47c2d3810303e6 0x17e2f684d500fa)) (q (w 0x144c0018ee9093e 0x211418b80ab0856 0xfc2034c03d0002 0x2192048ca3f0e52) (w 0x24464c8bbb01c2 0x17b403e811f0206 0x22044428ee9093e 0x10ac16a85130006))))))) (q (q (q (q (q (q (w 0x401e88450156 0xf6009806908a6 0x1ff4400864100bd 0x114a02fc003073e) (w 0x17c01e80130096 0xe04022898901e2 0x4c04480ab007a 0x7542a6803e807b)) (q (w 0x684015824d19f2 0xc1a1897d1352 0x17b42ab88cf0112 0x190416a88790432) (w 0x36400980ab021e 0xf42588001007a 0x256c56b84528027 0x4009800b118e))) (q (q (w 0x4009800b11a6 0x14bc0f280dc8017 0x44201ec00b0027 0x23ac289803d0066) (w 0x2c008852f01ba 0x2fc53140338002 0xc2c6638deb135a 0xd0c0018371019e)) (q (w 0x3b407282d5182a 0x1446380dd12fa 0x442978033007a 0x32dc09140058016) (w 0xf1c2a086d7029e 0x1fc42d78c890396 0x228c179813109de 0x54286843101c6)))) (q (q (q (w 0x224463812d017a 0x37473f8eef0156 0x14bc00080050c7e 0x2a002c00b0022) (w 0x11e43bd4025804a 0x16a428f86c502e6 0x34f407589bb0baa 0x23ac16a88c70052)) (q (w 0x48c000801111da 0xfa2014c00b0a5e 0x144c07d8031049a 0x2240128ecf0052) (w 0x2c0088005008a 0x61c02440298002 0x144c07380310726 0x442978029008e))) (q (q (w 0x48a014c0050016 0x2ac46380251066 0x40148e7f1dde 0x1400580110a5e) (w 0x40a580e28003 0x1400580110a5e 0x4757887e8003 0x2e00980de800b)) (q (w 0x41c010802300b1 0xc0fa811718ae 0x2c0bf80110002 0x14bc56d81228017) (w 0x2e00888850016 0x4e22a83e7021d 0x96040882b0041 0xa601280b700f5))))) (q (q (q (q (w 0xce0088d230fc9 0x400888ed03bd 0xfda01ec01111d6 0x2e4425d827116be) (w 0x4242ac80971e6a 0x3e20b86f7001e 0x13cc77c89750065 0x8446e8bb30986)) (q (w 0xf4415800f004a 0x240c09340338022 0x20ac0058919111a 0xce019803d09de) (w 0xcc324801111d5 0x94009403f8002 0x20ac20b800f0042 0x18fc008852f007e))) (q (q (w 0x3e00080330c9e 0x1a8c009c88d0051 0x1cbc27785b30142 0x18fc007818b1232) (w 0x3e00580110066 0x32f471282410229 0x131a012c5070dee 0xa6007800b0022)) (q (w 0x1a042a984711291 0x54406887090e1a 0x3aa45c2842d02ae 0xdd4702810f015e) (w 0x27e4011807706ee 0x9407b8c890a5a 0xc47688b90052 0x170c01e800f0a5e)))) (q (q (q (w 0x9600080110286 0x1bdc02e81650029 0x141c51c800b0316 0x54397862a8053) (w 0x28e40148c890f36 0x2c29780e30316 0x94283803d0022 0x44007805a804b)) (q (w 0x740914029804a 0x2c297804f1066 0x44012802911ba 0x194c00780368017) (w 0x21e2005c0010016 0x3e000800b00a6 0x24ec23e818f042d 0x3340fb81f90a6a))) (q (q (w 0x3abc4fc84cd0252 0x69c3b8878b0b4a 0xdac2a781130382 0x25f463f803906de) (w 0x50c0018bbf0686 0x7600082d51626 0x1b1443e81730c0d 0x14cc5bb8253000e)) (q (w 0xddc00283f91bd2 0x7cc08f85a7192e 0x7444289110206 0x144c0008317001e) (w 0x35c1548ea8800b 0x315c376810b10fa 0x28fc2c780ad022e 0x114c00081f50fde)))))) (q (q (q (q (q (w 0x37340a440078016 0x47c1bb80071932 0xb5458980031222 0xc5c002800f108a) (w 0x2c24a40058002 0x5bc73140078702 0x23a431782b11292 0x37a470286c1050a)) (q (w 0xddc4fc8b030a66 0x2444081811f0b4e 0xe0400081430006 0x2c4473400f800e) (w 0x238405588b518b2 0x3c338867311da 0x3e000800b000e 0x1cbc00c82290191))) (q (q (w 0x37a412b83b8803b 0xddc08f876d0206 0x9600081431222 0x98c012859f0031) (w 0x3c229818b0e5e 0x2c0008005000e 0x1fd406188048033 0xb3c16282bb0132)) (q (w 0x3aa40328331075e 0xda400c801d0e5e 0xe0400080031222 0x1c00784530316) (w 0xf02003c00b000a 0x1c476872d0256 0x1400784530316 0x2c05a40058016)))) (q (q (q (w 0x1422980078012 0x14004895b0016 0x1cc01040058016 0x7341f08014801f) (w 0x13d400cc7290256 0x2ac465401d8312 0x193c329800b115a 0x27e2012c001000a)) (q (w 0x7541a18039020a 0x3240588da3093e 0x2c00180ab14ce 0x193c32980250a26) (w 0x2fea014c001000a 0x14dc1b481d50e56 0x24442d38dd5093e 0x9428988a90206))) (q (q (w 0x194c32780c90d26 0x4002802916f6 0x3f4064402585aa 0x193c32980ab14ce) (w 0x942298001000a 0x1ca451440298016 0x2dec27782830192 0x194c31f80291122)) (q (w 0x114c00080050c9e 0x1c000c00b004a 0x144ad8452800b 0x600080090016) (w 0x110402887a306c9 0x404540058002 0x2e6738874800f 0x268c17b82df0009))))) (q (q (q (q (w 0x22c2268315126a 0xc02a40058002 0x22c06e80f3004b 0xa600080ab0242) (w 0x32ec1fe801911a5 0x37456c80010246 0x248400a84dd0116 0x19f44fd80338002)) (q (w 0x22c06e802901c6 0x22c00540298002 0x400280290156 0xf66738028806f) (w 0x60201fc5a70745 0x1c3c19880a70c22 0x27c35b867f0e22 0x108c1fa88c50df2))) (q (q (w 0x1a4c1fc84b5095e 0x2ddc79f81ab0de6 0x21fc3b286570d56 0x22c01e8885007e) (w 0x4014852f0156 0x1f5a01bc005006e 0x2ac43a801d13f6 0x17d406480010116)) (q (w 0x6451185e0807b 0x27ec6908cbb0b3e 0xfe0818ad906e2 0x248433e801509ba) (w 0x29443f40458002 0x22142db80fd0e52 0x14bc055808b008a 0x194c490867d002a)))) (q (q (q (w 0xffc35340458002 0x27fc6d4830e808f 0x34022803c8093 0x160028029006e) (w 0x31a014c1dd03e1 0x18c201bc5010ae2 0xc5201ec0010b1e 0x54c05940458002)) (q (w 0x113431280750462 0xfa2025c0010882 0x2012027c02100fe 0x13a029c8c7032a) (w 0x434574815d0096 0x4220844d0c4a 0x10c671404b808a 0x142fa8f07118e))) (q (q (w 0x48447680548087 0x2402580430006 0x10e002813d000a 0x10c000808b01b9) (w 0x14450080528087 0x14004844d0882 0x3a2c2a7404b8002 0xd1c695890d01aa)) (q (w 0x1c5c09d858319da 0x120c33f802d0e1e 0x19241e388eb1b7e 0x10401c85190ca6) (w 0x231c476857509f6 0x2400186250096 0xb60008043000a 0x1404580091109))))))))) (q (q (q (q (q (q (q (w 0x492016c02d0002 0x417e4043800a 0x14600082e08097 0x1892029c0010b39) (w 0x416f40558002 0x16e000863080b3 0x1e0a02ec0010de1 0x448f405f8002)) (q (w 0x1a600087ec80cb 0x23a039c0010f31 0x451940778002 0x1f6000893480f7) (w 0x17ba040c0010e85 0x4545408b8002 0x2460008810811f 0x2f7a049c00115d1))) (q (q (w 0x410f40978002 0x27e000894c8133 0x2482050c0011319 0x41ac40a58002) (w 0x2ae000844c814f 0xa3a026c0010099 0x40df40af8002 0x2d600081b88163)) (q (w 0xf1205bc0010219 0x408d40bb8002 0x30e0008162817b 0x4e2063c00104d1) (w 0x40ae40c98002 0x6000803a819b 0x8c405980590095 0x11405b804f00ea)))) (q (q (q (w 0x1104055861f00aa 0x3600680e28077 0x27ec3f2402d805a 0x3746c28107148e) (w 0x2a4179852f000e 0x454196800e8097 0xf3c0158978801f 0xdc4013873f0612)) (q (w 0x32c10482070346 0x357408a800f00c6 0x36140ee86491072 0x48400d87e50312) (w 0x1c00480dd0a5e 0xc002804b0a5e 0x14004895a804f 0x10c01d802d004e))) (q (q (w 0x24c06688ea804f 0x52015c0ab008a 0x29b404a80210f76 0x1bdc69f80c51842) (w 0x3a01dc4f502fe 0x281c0518c89006a 0x1f9465d84f50076 0xdc469989fb0246)) (q (w 0x195c1a286f7003e 0x9c01580d90be2 0x10c00b80050012 0x5c00380dd005a) (w 0x244ad802d0086 0x2032002c02d000a 0x164038400f817e 0x9e0038876803f))))) (q (q (q (q (w 0x5e004801711b9 0x45c65e81410121 0x840a083de8057 0xac084810700f6) (w 0x22c283805300da 0x82015c04500be 0x82016c09f0176 0x16c04c843b082a)) (q (w 0xbe0178c9b0396 0x1da01ac2c70029 0x11240f480c3003e 0xee3748bb4803f) (w 0x512021c2b5045d 0x1db43c981a516b2 0x2945ae404b8c9e 0x14029850707ca))) (q (q (w 0x4e32e8012809f 0x15602980450159 0x1fba02dc0530159 0x1c440405f800e) (w 0xd601a81ca80db 0x13bc04485dd005d 0x13bc0528283006a 0x303a01ac005049a)) (q (w 0x14c67388d5015a 0x11408788e50012 0x22408e4075800a 0x36c08c4077808a) (w 0xb403c809705a6 0x2ec01d4079808a 0xee0028045012e 0x5c41c5833100f1)))) (q (q (q (w 0x5a4092407986e2 0x1904079800300f2 0x304422e407980ea 0x5c42468c1f04aa) (w 0x4841e5837119c6 0x3cc2f6800300f2 0x48a03cc0750c82 0x24e05e809195b2)) (q (w 0x25602980ad0121 0x78c44b807f1911 0x4f4050807f8246 0x48404a81250012) (w 0x1d403c80e30126 0x2fc44794079808a 0x8ec13540938246 0x2c9c5a68b51012f))) (q (q (w 0x3ac4039409f8bda 0x1ae2039c5690e1a 0x105403d40a98d1a 0xbc0e584590282) (w 0x2240ec801509b2 0x14c022896500ee 0x339c006402f849a 0x104092804500b6)) (q (w 0x16e03c80750c82 0x1de1c280d31d89 0x1fd203dc0450069 0x1ec76680ab95b2) (w 0x49402d8ce7001a 0x1d432080790082 0xae015809080b7 0x15d405d83c717b1)))))) (q (q (q (q (q (w 0x105c0068be508aa 0x4940ac808908b6 0x1fc0714075800a 0x1d4090808f0142) (w 0x16c475802b024a 0x1402288d311ca 0xc46d6807c8057 0x13203ac045024a)) (q (w 0xe40af851907aa 0x10400b864d0aea 0x2394476851309f6 0xc0158075000a) (w 0xb40578dd0802f 0x3d5c19884490d26 0x3400486f3008a 0x16c06c8045012a))) (q (q (w 0x32015c0170012 0x240228ce7006a 0xaa016c0170056 0x1a042c2404d99ce) (w 0x16b42d587130e22 0x40c1b88d21121a 0xec3fe88010662 0xc026800d00aa)) (q (w 0x2401580530a26 0x2b64002802d002e 0x1c7c04d803a802f 0x1a4c39480ef006a) (w 0x29402986f30892 0x840f380428057 0x14405a80b100e2 0x1c442402d80b2)))) (q (q (q (w 0x24b201dc017006b 0x49400b8875005e 0xec0088495000e 0x169c724402f802e) (w 0x7e00b801f010a 0x17b41e580d31bed 0x4424a801f10fe 0x10ac00b8eeb10fa)) (q (w 0xec0018045000a 0xf2c2628076803f 0x3112021c5ed00de 0x1c9c4f580810b3e) (w 0x840328331064e 0x7ac058802d018e 0x30c117823100e2 0x7a422486f30d26))) (q (q (w 0x214034804310fe 0x21f4008849500a6 0x1fbc2be842b1dd6 0x1400b87d1059a) (w 0x7c3f78d4d008a 0x1c00b803b0006 0x29ba00fc125005e 0x175c00a80990106)) (q (w 0x9341f885b70b62 0x21ec43a87290182 0xec00f8007002e 0x16b44844021824a) (w 0x40c01b887f070a 0x1a43e8802b011a 0x11400e805500be 0x1254001887b10fa))))) (q (q (q (q (w 0x1400b803b0022 0x7c0928021000e 0x5c2898008802f 0x1cc04f40178076) (w 0x15c50c817911a6 0x774322864f11da 0x7e002801711ca 0x21c05186d50151)) (q (w 0x1a3c00f87e502f6 0xe44028965101e 0x22e4003888511ca 0x270a00fc017000a) (w 0x7c475865d1cba 0x29c0ec801509b2 0x1cc401c880512ca 0xc40038053110a))) (q (q (w 0xc46e88b9118e 0x339c087401f800a 0x25a010c00510fa 0x1f6a015c36f06d6) (w 0xc3c57c80f7148e 0x17b40ee86450056 0x5c32788ad119e 0x7b4144898a805b)) (q (w 0x197472584131c8a 0x136434c802d01b2 0x7644b28015093a 0x4402980dd115a) (w 0x5a016c017000a 0x494010802d0052 0x392c0ea81f08053 0x259400a8ce710fe)))) (q (q (q (w 0x15a017c05303b2 0x5c0178875116a 0x197404384da805f 0x54673887f0fa2) (w 0x2c02981d912ca 0xa400b864f005e 0x4940108003005a 0x7c00880928017)) (q (w 0x339c496402181ba 0x7c0058021001a 0x182005c007001a 0x27410d87e50146) (w 0xf40bf80a713f6 0x1c44280531806 0x5c0528283002a 0xc400388851b0a))) (q (q (w 0x6200fc00b1172 0x66052817f01de 0x111435c822b0981 0x18741be805d0d1a) (w 0x7431d8699159e 0x16dc27780070e52 0x5c0528283002a 0x5600f800b000a)) (q (w 0x1c00a80ab10e9 0x49400f800b0032 0x3c2658b828017 0x11c412a85d50b9e) (w 0x15a4011837102e2 0x10ac283808b176a 0x5c45388ed00a6 0xd446e82f5000a))))))) (q (q (q (q (w 0x233c012400f8016 0x3467380170022 0x1ce200ac00f0016 0x1b04362804b1d86) (w 0x14cc6f4837507f6 0x75c5818d210a6e 0x4040f881030b4e 0x440068495002e)) (q (w 0x14064806d0006 0x49400a800f0016 0x23ac00d80328007 0x5c469804f0002) (w 0x294077803e8003 0x231c000800d802e 0x2402000c0030016 0x3400b8011003a))) (q (q (w 0x60018001024a 0x1c8c36f83690091 0x3634986f3195e 0x16dc29984f91781) (w 0x11c43f800d0b3e 0x1c05280dd0206 0xd439480530856 0x40138017000a)) (q (w 0x144c000c0030016 0x193c0748ce28007 0x14000801711ca 0x193c02080e3110a) (w 0x1400b800111ca 0x3e407f8df08017 0x380c322802b061e 0x17b45d481dd1612)))) (q (q (q (w 0x229c476801311d6 0x14000801711ca 0x193c020813d0242 0x4002801711ca) (w 0x1034498400d8006 0x5c00083cd0c9e 0x5c0fe82d0801f 0xe240b0880c8023)) (q (w 0x1ac08a801101ee 0x27ec007806300ce 0x193c45388ed06e2 0x400b88e5079a) (w 0x5fc5528dfb000a 0x4472864f0b86 0x2e2007c005002e 0x10400781230692))) (q (w 0x447283cd0c9e 0x22140068017000a 0x1c00180090016 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  intro h15 h27 h28 h44 h60 h62 h63 h64 h74 h76 h91 h108 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u60 (R u57 Z2947 57) 60) 62)
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3955,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1001,Z1774,Z2560⟩,⟨⟨(R u76 Z182 76),Z4073,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u21 Z1142 21),(R u37 Z1911 37),(R u62 Z2770 62)⟩,⟨(R u15 Z530 15),(R Z1340 u74 74),(R u57 Z2076 57),(R u121 Z3144 121)⟩,⟨Z817,Z1606,(R u62 Z2348 62),Z3635⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3996,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1030,Z1811,Z2604⟩,⟨⟨(R Z298 u69 69),Z4092,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1187,(R u37 Z1960 37),Z2852⟩,⟨(R u15 Z622 15),(R u21 Z1461 21),Z2160,Z3260⟩,⟨Z883,Z1646,Z2383,Z3703⟩⟩,⟨⟨⟨Z88,Z4019,Z88,Z88⟩,(R u85 Z1062 85),(R (R Z1844 u44 44) u164 164),(R u60 Z2649 60)⟩,⟨⟨Z401,Z4117,Z401,Z401⟩,(R u120 Z1221 120),Z2009,(R u57 Z2924 57)⟩,⟨Z713,Z1512,(R Z2219 u108 108),Z3327⟩,⟨Z924,(R u101 (R u65 Z1698 65) 101),(R Z2434 u79 79),Z3854⟩⟩,⟨⟨⟨Z139,Z4039,Z139,Z139⟩,(R u85 Z1104 85),(R u37 (R Z1888 u5 5) 37),Z2683⟩,⟨⟨Z465,Z4142,Z465,Z465⟩,(R u121 Z1271 121),(R u120 Z2047 120),(R u121 Z2940 121)⟩,⟨(R (R u15 Z745 15) u143 143),Z1543,(R u101 Z2317 101),Z3496⟩,⟨(R u27 Z954 27),Z1751,(R Z2483 u108 108),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3982,(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z1014 u28 28) u148 148),Z1785,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u76 Z187 76),Z4080,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u85 Z1156 85),(R Z1931 u166 166),(R u120 Z2792 120)⟩,⟨(R u76 Z547 76),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u121 Z2096 121),(R u62 Z3167 62)⟩,⟨(R u76 Z821 76),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2359,Z3645⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4000,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1037,Z1817,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R Z323 u5 5),(R Z4102 u63 63),(R Z323 u5 5),(R Z323 u5 5)⟩,Z1194,(R u37 Z1972 37),(R u120 Z2892 120)⟩,⟨Z654,(R u85 Z1484 85),(R (R Z2167 u74 74) u108 108),(R u120 Z3298 120)⟩,⟨Z898,Z1653,(R u15 Z2391 15),Z3769⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4023,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1068 85),Z1854,(R u60 Z2656 60)⟩,⟨⟨Z405,Z4124,Z405,Z405⟩,Z1225,Z2020,(R u57 Z2928 57)⟩,⟨Z721,(R u62 Z1516 62),Z2276,Z3359⟩,⟨Z929,Z1723,Z2444,Z3898⟩⟩,⟨⟨⟨Z153,Z4043,Z153,Z153⟩,(R u85 Z1109 85),(R u101 Z1892 101),(R u120 Z2692 120)⟩,⟨⟨Z477,Z4149,Z477,Z477⟩,Z1305,(R u120 Z2051 120),(R u121 Z2944 121)⟩,⟨(R u15 Z780 15),Z1553,Z2329,Z3517⟩,⟨Z969,Z1755,(R Z2487 u108 108),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3988,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1018,Z1796,Z2586⟩,⟨⟨Z286,Z4084,Z286,Z286⟩,(R u85 Z1166 85),(R u101 Z1936 101),(R (R Z2830 u56 56) u63 63)⟩,⟨(R u76 Z599 76),Z1431,(R u121 Z2109 121),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1634,Z2370,Z3663⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4004,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1041,Z1822,Z2627⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4106,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R Z1206 u56 56),(R u101 Z1986 101),(R u120 Z2903 120)⟩,⟨(R Z669 u69 69),Z1500,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3313 u124 124) u126 126)⟩,⟨Z903,Z1657,Z2411,Z3810⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4027,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1076,(R Z1866 u108 108),Z2663⟩,⟨⟨(R u1 Z415 1),Z4128,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1229,Z2029,(R u121 Z2932 121)⟩,⟨(R u15 Z727 15),(R u62 Z1520 62),(R u37 Z2291 37),Z3417⟩,⟨Z933,Z1728,(R (R Z2459 u64 64) u176 176),Z3903⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4065,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1128,(R u101 Z1898 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨(R Z481 u12 12),(R (R Z1313 u58 58) u154 154),Z2055,(R u121 Z2982 121)⟩,⟨(R u15 Z787 15),(R u27 (R u15 Z1559 15) 27),(R u62 Z2339 62),Z3525⟩,⟨(R Z986 u91 91),Z1760,(R u121 Z2516 121),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3992,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1022,Z1800,Z2591⟩,⟨⟨Z291,Z4088,Z291,Z291⟩,(R u85 Z1170 85),(R u101 Z1941 101),(R u120 Z2840 120)⟩,⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R Z1442 u91 91) u124 124),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3247⟩,⟨(R u85 (R u65 Z862 65) 85),Z1639,(R Z2379 u126 126),Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4008,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1052 21),(R (R Z1839 u44 44) u164 164),Z2644⟩,⟨⟨Z372,(R Z4113 u63 63),Z372,Z372⟩,Z1216,(R u101 Z1997 101),(R u120 Z2909 120)⟩,⟨Z688,Z1506,Z2214,Z3321⟩,⟨Z920,(R u37 (R u1 Z1672 1) 37),Z2420,Z3820⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4035,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1081 21),(R Z1870 u108 108),Z2676⟩,⟨⟨(R u65 Z446 65),Z4135,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u57 Z1245 57),(R u120 Z2043 120),(R u121 Z2936 121)⟩,⟨(R u15 Z736 15),Z1532,(R u101 Z2310 101),Z3488⟩,⟨Z943,Z1735,Z2475,Z3907⟩⟩,⟨⟨⟨Z177,Z4069,Z177,Z177⟩,(R u21 Z1132 21),(R u37 Z1906 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨(R u27 (R u15 Z524 15) 27),Z1336,Z2064,Z3105⟩,⟨Z797,Z1583,(R u62 Z2343 62),Z3598⟩,⟨Z992,Z1765,Z2548,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3956,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1010 u28 28) u148 148),Z1775,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z183,Z4074,Z183,Z183⟩,(R u21 Z1143 21),(R u37 Z1912 37),(R u62 Z2771 62)⟩,⟨(R u27 (R u15 Z531 15) 27),(R u27 Z1352 27),(R u57 Z2080 57),(R u121 Z3150 121)⟩,⟨Z818,Z1609,(R u62 Z2349 62),Z3639⟩⟩,⟨⟨⟨Z35,Z3997,Z35,Z35⟩,Z1031,Z1813,Z2606⟩,⟨⟨Z300,Z4093,Z300,Z300⟩,Z1188,(R u37 Z1961 37),Z2858⟩,⟨(R Z643 u5 5),(R u21 Z1462 21),(R Z2164 u108 108),Z3261⟩,⟨Z894,Z1647,(R u15 Z2386 15),Z3742⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4020,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1064 85),Z1845,Z2650⟩,⟨⟨Z402,Z4118,Z402,Z402⟩,Z1222,Z2011,(R u57 Z2925 57)⟩,⟨(R Z718 u74 74),(R u62 Z1513 62),(R Z2220 u108 108),Z3328⟩,⟨Z925,(R u101 (R u65 Z1703 65) 101),Z2435,Z3866⟩⟩,⟨⟨⟨Z141,Z4040,Z141,Z141⟩,(R u85 Z1106 85),(R u101 Z1889 101),(R u120 Z2685 120)⟩,⟨⟨Z466,Z4143,Z466,Z466⟩,(R u121 Z1280 121),Z2048,(R u121 Z2941 121)⟩,⟨(R (R u15 Z748 15) u143 143),(R Z1548 u126 126),(R u101 Z2320 101),Z3500⟩,⟨(R u27 Z956 27),Z1752,(R Z2484 u108 108),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3983,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1015 u28 28) u148 148),Z1787,Z2577⟩,⟨⟨Z190,Z4081,Z190,Z190⟩,(R u85 Z1157 85),(R u101 Z1932 101),(R u120 Z2795 120)⟩,⟨(R (R Z564 u79 79) u91 91),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u121 Z2100 121),(R u62 Z3168 62)⟩,⟨(R u76 Z822 76),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2362,Z3649⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4001,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1038,Z1818,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z333,Z4103,Z333,Z333⟩,Z1196,(R u37 Z1973 37),(R u120 Z2893 120)⟩,⟨(R (R Z665 u69 69) u79 79),(R u85 Z1487 85),(R Z2168 u74 74),(R u120 Z3299 120)⟩,⟨Z899,Z1654,(R u15 Z2395 15),Z3773⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4024,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1069 85),Z1857,Z2657⟩,⟨⟨Z406,Z4125,Z406,Z406⟩,(R u120 Z1226 120),Z2022,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z722 u74 74),Z1517,(R u37 Z2278 37),Z3384⟩,⟨Z930,Z1724,Z2450,Z3899⟩⟩,⟨⟨⟨Z157,Z4044,Z157,Z157⟩,(R u85 Z1110 85),(R u101 Z1894 101),(R Z2697 u124 124)⟩,⟨⟨Z478,(R Z4153 u63 63),Z478,Z478⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2052,(R u121 Z2945 121)⟩,⟨(R u15 Z781 15),(R u27 Z1554 27),Z2330,Z3519⟩,⟨Z972,Z1756,Z2488,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3989,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1019,Z1797,Z2588⟩,⟨⟨Z287,Z4085,Z287,Z287⟩,(R u85 Z1167 85),(R u101 Z1937 101),(R u120 Z2837 120)⟩,⟨(R u76 (R Z612 u74 74) 76),(R u76 Z1432 76),Z2117,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1635,Z2373,Z3665⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4005,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1046 21),Z1825,Z2641⟩,⟨⟨Z363,Z4107,Z363,Z363⟩,Z1213,(R u101 Z1987 101),(R u120 Z2906 120)⟩,⟨(R (R Z670 u69 69) u79 79),Z1501,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3317⟩,⟨Z904,Z1658,Z2413,Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4028,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1077 21),Z1867,(R u60 Z2667 60)⟩,⟨⟨(R u1 Z420 1),(R Z4132 u63 63),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1235,(R Z2034 u56 56),(R u121 Z2933 121)⟩,⟨(R u15 Z730 15),Z1521,(R Z2299 u173 173),Z3418⟩,⟨Z934,Z1729,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3904⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4066,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1129,(R u101 Z1901 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨(R Z482 u12 12),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u120 Z2056 120),(R u121 Z3036 121)⟩,⟨Z791,(R u15 Z1561 15),Z2340,Z3545⟩,⟨(R Z988 u91 91),Z1761,Z2537,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3993,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1027,Z1801,Z2592⟩,⟨⟨Z293,Z4089,Z293,Z293⟩,(R u85 Z1171 85),Z1957,(R u120 Z2841 120)⟩,⟨(R (R u76 Z616 76) u108 108),Z1447,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3257⟩,⟨(R u85 (R u65 Z868 65) 85),Z1640,(R Z2380 u126 126),Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4015 u63 63),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 (R Z1059 u5 5) 21),(R Z1841 u164 164),Z2645⟩,⟨⟨Z373,Z4114,Z373,Z373⟩,(R u120 Z1217 120),(R u101 Z1998 101),(R u120 Z2910 120)⟩,⟨(R Z695 u142 142),(R u62 Z1507 62),Z2216,Z3322⟩,⟨Z921,(R u37 (R u1 Z1677 1) 37),Z2425,Z3821⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4036,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1083 21),(R u37 Z1873 37),Z2677⟩,⟨⟨(R u65 Z449 65),Z4136,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 (R u27 Z1248 27) 57),Z2044,(R u121 Z2937 121)⟩,⟨(R u15 Z740 15),Z1537,(R u101 Z2311 101),Z3489⟩,⟨(R u27 Z944 27),Z1737,Z2476,Z3908⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4070,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1133 21),(R u37 Z1907 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨(R u15 Z525 15),(R Z1337 u74 74),(R u57 Z2067 57),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u76 Z814 76),Z1588,Z2344,Z3604⟩,⟨Z993,Z1770,Z2551,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3960 u63 63),(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1011 u28 28) u148 148),Z1782,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u76 Z184 76),(R Z4078 u63 63),(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1144 21),(R u37 Z1913 37),(R Z2776 u56 56)⟩,⟨(R u27 Z532 27),(R u27 Z1353 27),Z2086,(R Z3155 u126 126)⟩,⟨Z819,Z1614,Z2351,Z3641⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3998,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1033,Z1814,Z2610⟩,⟨⟨(R u15 Z305 15),Z4094,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1190,(R u37 Z1969 37),(R u120 Z2888 120)⟩,⟨Z650,(R u85 Z1475 85),(R (R Z2165 u74 74) u108 108),Z3262⟩,⟨Z896,Z1648,Z2387,Z3756⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4021,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1065 85),Z1847,Z2651⟩,⟨⟨Z403,Z4119,Z403,Z403⟩,(R u120 Z1223 120),Z2016,(R u57 Z2926 57)⟩,⟨(R Z719 u74 74),Z1514,(R Z2221 u108 108),Z3351⟩,⟨Z926,(R u101 (R u65 Z1704 65) 101),Z2437,Z3868⟩⟩,⟨⟨⟨Z147,Z4041,Z147,Z147⟩,(R u85 Z1107 85),(R u101 Z1890 101),(R u120 Z2686 120)⟩,⟨⟨Z469,(R Z4147 u63 63),Z469,Z469⟩,Z1288,(R u120 Z2049 120),(R u121 Z2942 121)⟩,⟨(R (R u15 Z749 15) u143 143),(R Z1550 u126 126),(R u101 Z2322 101),Z3501⟩,⟨Z959,Z1753,Z2485,(R Z3917 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3984,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1016,Z1788,Z2580⟩,⟨⟨Z262,Z4082,Z262,Z262⟩,(R u85 Z1158 85),(R u101 Z1933 101),(R Z2804 u126 126)⟩,⟨(R u76 Z596 76),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u121 Z2102 121),(R u62 Z3178 62)⟩,⟨(R Z827 u79 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2366,Z3651⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4002,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1039,Z1819,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z336,Z4104,Z336,Z336⟩,Z1199,(R Z1983 u167 167),(R u120 Z2899 120)⟩,⟨(R (R Z666 u69 69) u79 79),(R u85 Z1490 85),(R (R Z2169 u74 74) u108 108),Z3300⟩,⟨Z900,Z1655,(R u15 Z2400 15),Z3774⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4025,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1073 85),Z1860,(R u60 Z2661 60)⟩,⟨⟨(R u1 Z408 1),Z4126,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1227 120),Z2024,(R u121 Z2930 121)⟩,⟨(R Z723 u74 74),(R u62 Z1518 62),(R u37 Z2281 37),Z3412⟩,⟨Z931,Z1726,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3900⟩⟩,⟨⟨⟨Z160,Z4045,Z160,Z160⟩,(R u85 Z1111 85),(R u101 Z1895 101),Z2700⟩,⟨⟨Z479,(R Z4160 u63 63),Z479,Z479⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u120 Z2053 120),(R u121 Z2980 121)⟩,⟨(R u15 Z785 15),(R u15 Z1556 15),(R u62 Z2332 62),Z3521⟩,⟨(R Z983 u91 91),Z1757,(R u57 Z2490 57),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3990,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1020,Z1798,Z2589⟩,⟨⟨Z288,Z4086,Z288,Z288⟩,(R u85 Z1168 85),(R u101 Z1938 101),(R u120 Z2838 120)⟩,⟨(R (R u76 (R Z613 u74 74) 76) u108 108),(R u76 Z1434 76),Z2124,(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1636,(R Z2376 u126 126),Z3666⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4006,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1048 21),Z1830,Z2642⟩,⟨⟨Z370,Z4108,Z370,Z370⟩,Z1214,(R u101 Z1995 101),(R u120 Z2907 120)⟩,⟨Z671,Z1503,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3318⟩,⟨Z906,Z1659,Z2414,Z3816⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4029,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1078 21),(R Z1868 u108 108),(R Z2670 u56 56)⟩,⟨⟨(R Z429 u137 137),Z4133,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u57 (R u27 Z1239 27) 57),(R Z2035 u56 56),(R u121 Z2934 121)⟩,⟨(R u15 Z731 15),Z1527,(R u101 Z2304 101),Z3420⟩,⟨Z936,Z1732,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3905⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4067,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1130 21),(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨(R Z483 u12 12),Z1325,(R u120 Z2057 120),(R u121 Z3037 121)⟩,⟨Z792,(R u27 (R u15 Z1565 15) 27),(R u62 Z2341 62),Z3547⟩,⟨Z989,Z1762,Z2541,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3994,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1028,Z1808,Z2593⟩,⟨⟨(R Z296 u69 69),Z4090,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1180,Z1958,Z2849⟩,⟨(R (R u76 (R Z617 u74 74) 76) u108 108),(R u21 Z1449 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3258⟩,⟨(R u85 (R u65 Z873 65) 85),Z1641,(R Z2381 u126 126),Z3690⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4016 u63 63),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1060 85),(R (R Z1842 u44 44) u164 164),Z2646⟩,⟨⟨(R Z377 u136 136),Z4115,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u120 Z1218 120),(R u101 Z1999 101),(R u120 Z2911 120)⟩,⟨Z699,(R u62 Z1510 62),(R Z2217 u108 108),Z3323⟩,⟨Z922,(R u37 (R u1 Z1678 1) 37),(R Z2430 u79 79),Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4037,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1085 21),(R u37 Z1875 37),(R u120 Z2679 120)⟩,⟨⟨(R u65 Z450 65),(R Z4140 u63 63),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 (R u27 Z1251 27) 57),(R u120 Z2045 120),(R u121 Z2938 121)⟩,⟨(R u15 Z743 15),Z1538,(R u101 Z2313 101),Z3491⟩,⟨(R u27 Z945 27),Z1749,Z2477,Z3909⟩⟩,⟨⟨⟨Z179,Z4071,Z179,Z179⟩,(R u21 Z1140 21),(R u37 Z1908 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨(R u27 Z528 27),(R Z1338 u74 74),(R u57 Z2070 57),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u76 Z815 76),(R (R Z1600 u79 79) u91 91),(R u62 Z2345 62),Z3613⟩,⟨Z995,Z1771,Z2553,Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3981,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z1013 u28 28) u148 148),Z1784,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u76 Z185 76),Z4079,(R u76 Z185 76),(R u76 Z185 76)⟩,(R Z1154 u151 151),(R u37 Z1915 37),(R u120 Z2791 120)⟩,⟨(R u76 Z542 76),(R u27 Z1358 27),(R u121 Z2093 121),(R u62 Z3166 62)⟩,⟨(R u76 Z820 76),Z1620,Z2356,Z3644⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3999,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1036,Z1815,Z2613⟩,⟨⟨(R u15 Z320 15),(R Z4101 u63 63),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1193,(R u37 Z1970 37),(R u120 Z2889 120)⟩,⟨Z651,(R u85 Z1481 85),(R (R Z2166 u74 74) u108 108),Z3263⟩,⟨Z897,Z1650,(R u15 Z2389 15),Z3765⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4022,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1066 85),Z1848,(R u60 Z2655 60)⟩,⟨⟨Z404,(R Z4123 u63 63),Z404,Z404⟩,(R u120 Z1224 120),Z2018,(R u57 Z2927 57)⟩,⟨(R Z720 u74 74),(R u62 Z1515 62),Z2222,Z3352⟩,⟨Z927,Z1712,Z2439,Z3896⟩⟩,⟨⟨⟨Z151,Z4042,Z151,Z151⟩,(R u85 Z1108 85),(R u101 Z1891 101),Z2689⟩,⟨⟨Z476,Z4148,Z476,Z476⟩,Z1296,Z2050,(R u121 Z2943 121)⟩,⟨Z777,(R Z1551 u126 126),Z2325,Z3505⟩,⟨Z968,Z1754,(R Z2486 u108 108),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3987,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1017,Z1791,Z2583⟩,⟨⟨Z284,Z4083,Z284,Z284⟩,(R u85 Z1159 85),(R u101 Z1934 101),Z2806⟩,⟨(R u76 Z597 76),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u121 Z2106 121),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z830,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2368,Z3661⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4003,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1040,Z1821,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4105,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R Z1205 u56 56),(R u101 Z1985 101),(R u120 Z2901 120)⟩,⟨(R (R Z668 u69 69) u79 79),(R u85 Z1493 85),Z2170,(R u120 Z3310 120)⟩,⟨Z901,Z1656,Z2409,Z3800⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4026,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 (R Z1075 u69 69) 85),(R Z1865 u108 108),(R u60 Z2662 60)⟩,⟨⟨(R u1 Z414 1),Z4127,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u120 Z1228 120),Z2026,(R u121 Z2931 121)⟩,⟨(R u15 Z725 15),(R u62 Z1519 62),(R u37 Z2287 37),Z3415⟩,⟨Z932,Z1727,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3901⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4049 u63 63),(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1112 85),(R u101 Z1896 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z480 u12 12),(R Z4161 u63 63),(R Z480 u12 12),(R Z480 u12 12)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u120 Z2054 120),(R u121 Z2981 121)⟩,⟨(R u15 Z786 15),(R u27 Z1558 27),(R u62 Z2335 62),Z3524⟩,⟨Z985,Z1758,Z2511,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3991,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1021,Z1799,Z2590⟩,⟨⟨Z289,Z4087,Z289,Z289⟩,(R u85 Z1169 85),(R u101 Z1939 101),(R u120 Z2839 120)⟩,⟨(R (R u76 (R Z614 u74 74) 76) u108 108),(R u76 Z1437 76),Z2135,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1637,(R Z2378 u126 126),Z3668⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4007,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1049 21),Z1831,Z2643⟩,⟨⟨Z371,Z4109,Z371,Z371⟩,(R u120 Z1215 120),(R u101 Z1996 101),(R u120 Z2908 120)⟩,⟨Z683,(R u62 Z1504 62),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3319⟩,⟨Z908,(R u37 (R u1 Z1666 1) 37),Z2416,Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4033 u63 63),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1080 21),(R Z1869 u108 108),(R u120 Z2674 120)⟩,⟨⟨(R u65 Z443 65),Z4134,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1242 57),Z2042,(R u121 Z2935 121)⟩,⟨(R u15 Z734 15),Z1529,(R u101 Z2307 101),Z3447⟩,⟨(R u27 Z941 27),Z1734,Z2465,Z3906⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4068,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u21 Z1131 21),Z1905,(R u101 (R u85 Z2736 85) 101)⟩,⟨Z512,(R Z1335 u74 74),Z2059,(R u121 Z3039 121)⟩,⟨Z793,(R u27 (R u15 Z1570 15) 27),Z2342,Z3551⟩,⟨Z990,Z1763,Z2547,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3995,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1029,Z1809,Z2594⟩,⟨⟨(R Z297 u69 69),Z4091,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1182,(R u37 Z1959 37),Z2850⟩,⟨Z618,(R u21 Z1452 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3259⟩,⟨(R u85 (R u65 Z875 65) 85),Z1643,Z2382,Z3694⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4017,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1061 85),(R (R Z1843 u44 44) u164 164),Z2647⟩,⟨⟨Z392,Z4116,Z392,Z392⟩,Z1219,(R u101 Z2000 101),(R u57 Z2923 57)⟩,⟨Z705,Z1511,(R Z2218 u108 108),Z3325⟩,⟨Z923,(R u101 (R u65 Z1692 65) 101),(R Z2432 u79 79),Z3825⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4038,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1103 85),(R u37 Z1878 37),(R u120 Z2680 120)⟩,⟨⟨(R Z455 u74 74),Z4141,(R Z455 u74 74),(R Z455 u74 74)⟩,(R u121 Z1268 121),Z2046,(R u121 Z2939 121)⟩,⟨(R u15 Z744 15),Z1540,(R u101 Z2316 101),Z3495⟩,⟨Z946,Z1750,(R Z2482 u108 108),Z3911⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4072,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1141 21),(R u37 Z1910 37),Z2753⟩,⟨(R u27 (R u15 Z529 15) 27),(R Z1339 u74 74),(R u57 Z2074 57),(R u121 Z3143 121)⟩,⟨(R u76 Z816 76),(R (R Z1605 u79 79) u91 91),(R u62 Z2346 62),Z3632⟩,⟨Z996,Z1773,Z2554,Z3954⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
