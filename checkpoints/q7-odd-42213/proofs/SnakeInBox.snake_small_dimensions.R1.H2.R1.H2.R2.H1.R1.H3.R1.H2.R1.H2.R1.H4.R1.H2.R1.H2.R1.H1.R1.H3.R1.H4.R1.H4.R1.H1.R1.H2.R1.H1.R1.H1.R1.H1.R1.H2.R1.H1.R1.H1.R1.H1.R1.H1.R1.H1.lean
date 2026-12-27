import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 62126769446929) (lf 120960574849172) (lf 3195139)) (node (lf 110512261177481) (lf 69823350956079) (lf 123710025162959) (lf 3219847)) (node (lf 720660063086346376) (lf 118210990497927) (lf 128108474212521) (lf 125357211287616)) (node (lf 26940786663461) (lf 14027448463) (lf 132507192107217) (lf 26940786663461))) (node (node (lf 11074183301) (lf 8855234388183685070992) (lf 8255152219) (lf 3309861)) (node (lf 114910844690577) (lf 869299194305052832) (lf 1013431976714698912) (lf 92369177608216)) (node (lf 53328528744465) (lf 40136872591368) (lf 13429788191944442740780) (lf 131955623329876)) (node (lf 1044928033423917192) (lf 62127843385361) (lf 2056419) (lf 1044928033423917192))) (node (node (lf 13355901063) (lf 103915996881045) (lf 68725987057749) (lf 3195205)) (node (lf 117108257235091) (lf 11953868503918762827780) (lf 59380406452260) (lf 1736788)) (node (lf 55528894275589) (lf 1794253) (lf 62129856897071) (lf 138553766936676)) (node (lf 12684992677) (lf 132506252353737) (lf 16980598971) (lf 12684992677))) (node (node (lf 79791760533807327459983364) (lf 16845873339) (lf 1008927827197329612) (lf 3211615)) (node (lf 5838659591) (lf 1630279) (lf 60480052543526) (lf 138549740404776)) (node (lf 3154452519) (lf 13758931085) (lf 131407143362735) (lf 3154452519)) (node (lf 16040468655) (lf 14698586323) (lf 2089087) (lf 16040468655)))) (node (node (node (lf 1204359) (lf 132503030849705) (lf 52232641372183) (lf 3326211)) (node (lf 7379454313395251101828) (lf 140200686117051) (lf 140202699579599) (lf 98965710602256)) (node (lf 87971199090824) (lf 127007486173319) (lf 1049465172316979368) (lf 139650862661696)) (node (lf 26391030841380) (lf 16040845519) (lf 1085498367919587504) (lf 26391030841380))) (node (node (lf 1105927) (lf 3959857203) (lf 16846135515) (lf 3309863)) (node (lf 7674638256168252850316) (lf 106115624206496) (lf 123709823778976) (lf 116558433779736)) (node (lf 123705863905425) (lf 128106595147973) (lf 139104396091597) (lf 125358687682646)) (node (lf 163831125229612) (lf 123709085573321) (lf 1859763) (lf 163831125229612))) (node (node (lf 22541666164743) (lf 846776247694688404) (lf 8389402717) (lf 3211591)) (node (lf 117110136316053) (lf 125907840344261) (lf 130307497435301) (lf 1884262)) (node (lf 99517413531813) (lf 5436448837) (lf 69826438291503) (lf 139653412798566)) (node (lf 15906218125) (lf 8265082710607389065360) (lf 2072701) (lf 15906218125))) (node (node (lf 110510650499207) (lf 139100906021045) (lf 53332690034775) (lf 3342691)) (node (lf 83573018345606) (lf 56630687899719) (lf 1071984270166999206) (lf 116560312827956)) (node (lf 56627600613383) (lf 5436465223) (lf 1144046262788145326) (lf 56627600613383)) (node (lf 12819226767) (lf 14698569875) (lf 69827176546398) (lf 12819226767)))) (node (node (node (lf 4630585349) (lf 106114751766697) (lf 51682885550102) (lf 3326217)) (node (lf 112161729912964) (lf 1581121) (lf 1843297) (lf 117657408552976)) (node (lf 1318945) (lf 1035945575462789254) (lf 62129722662989) (lf 125357748158536)) (node (lf 97318121824421) (lf 53331750412361) (lf 1085497268139327664) (lf 97318121824421))) (node (node (lf 2617434119) (lf 12550840499) (lf 1810525) (lf 3260715)) (node (lf 10134659219) (lf 55530505183301) (lf 15504023779) (lf 126454038577176)) (node (lf 123156108083344) (lf 8560226109437932765320) (lf 139104127590573) (lf 139652339056726)) (node (lf 12483674284) (lf 123709085573265) (lf 8523849851) (lf 12483674284))) (node (node (lf 22541666164741) (lf 4228177943) (lf 8389369933) (lf 3162443)) (node (lf 954862087049461892) (lf 125907571875973) (lf 1062975421309026468) (lf 98967321215016)) (node (lf 125905424130181) (lf 7315497029) (lf 140203907735783) (lf 125905424130181)) (node (lf 4228259887) (lf 8855446076609772716176) (lf 8389492828) (lf 4228259887))) (node (node (lf 84122371432581) (lf 139100905971885) (lf 69825498701903) (lf 3342701)) (node (lf 2147688470) (lf 56630687883271) (lf 132506789404901) (lf 126455917625396)) (node (lf 96218610196615) (lf 7449731143) (lf 62129856946225) (lf 96218610196615)) (node (lf 62125695688745) (lf 5704925252) (lf 140203773386943) (lf 62125695688745)))) (node (node (node (lf 11074084997) (lf 106114751733905) (lf 122060220711062) (lf 3326231)) (node (lf 113261375774854) (lf 35738289045536) (lf 53332622835744) (lf 131951059927056)) (node (lf 4362346513) (lf 40136939708425) (lf 68726792429645) (lf 139651399532616)) (node (lf 128104447385737) (lf 62127843418185) (lf 811091) (lf 128104447385737))) (node (node (lf 11208302727) (lf 434226) (lf 68725718605909) (lf 3211569)) (node (lf 10403111059) (lf 55530236715013) (lf 59930162274341) (lf 1376296)) (node (lf 55528357437477) (lf 745549) (lf 1135037413527748780) (lf 138553498501216)) (node (lf 7315234853) (lf 114912724066449) (lf 8523833403) (lf 7315234853))) (node (node (lf 40133852274697) (lf 4161060886) (lf 123709890928845) (lf 3342667)) (node (lf 1677910023) (lf 125908377182341) (lf 61029808365607) (lf 123156577386536)) (node (lf 810742502202318980) (lf 15906513101) (lf 140203907735727) (lf 810742502202318980)) (node (lf 7449600047) (lf 5704933395) (lf 139105000063164) (lf 7449600047))) (node (node (lf 110511187370117) (lf 4362592315) (lf 12913288357932669026382) (lf 3309935)) (node (lf 88520954929301) (lf 118211393167559) (lf 132506789404841) (lf 109964048269376)) (node (lf 95668787273862) (lf 4058707078566841466894) (lf 62129789829168) (lf 95668787273862)) (node (lf 62126769446957) (lf 120960574963908) (lf 140203706269886) (lf 62126769446957))))) (node (node (node (node (lf 141838207991812) (lf 91880723694654925561987088) (lf 1761367) (lf 3227907)) (node (lf 110512261243017) (lf 8523341883) (lf 140202833862871) (lf 3309947)) (node (lf 87971199107220) (lf 127007083520135) (lf 132506789159081) (lf 126456722931776)) (node (lf 22542605918217) (lf 14966972615) (lf 132507192107185) (lf 22542605918217))) (node (node (lf 13221666949) (lf 8855301943827497320592) (lf 6376087635) (lf 3326245)) (node (lf 6493974569610265067656) (lf 106115624304816) (lf 123709958095008) (lf 98966247473176)) (node (lf 53330676293657) (lf 43985364631560) (lf 139104396091621) (lf 138552693194836)) (node (lf 1044931881915957384) (lf 62128917192721) (lf 2056403) (lf 1044931881915957384))) (node (node (lf 13356032135) (lf 103366241173668) (lf 6510321749) (lf 3227973)) (node (lf 117110136283283) (lf 11953940561512800755716) (lf 130307766132933) (lf 1753174)) (node (lf 10773132750418941878276) (lf 1794255) (lf 69826572574799) (lf 139653278580836)) (node (lf 15906218149) (lf 123709085524113) (lf 17114816731) (lf 15906218149))) (node (node (lf 79791760605864921497911300) (lf 16845889723) (lf 1135030266232520908) (lf 3293535)) (node (lf 10256777027746147745798) (lf 47834058006599) (lf 56631426072614) (lf 139649252048936)) (node (lf 56628003282983) (lf 15906611405) (lf 140203773255855) (lf 56628003282983)) (node (lf 12819226791) (lf 14295916691) (lf 69827243663455) (lf 12819226791)))) (node (node (node (lf 9798992004) (lf 106114751783057) (lf 51682885648454) (lf 3350935)) (node (lf 9887797121270329483268) (lf 140200686117039) (lf 1008928926708973774) (lf 105562780467216)) (node (lf 12483518610) (lf 127008023044231) (lf 1080992019110232232) (lf 116561655005256)) (node (lf 22542538801160) (lf 16040714383) (lf 8892402629997261095088) (lf 22542538801160))) (node (node (lf 1543577607) (lf 3557187603) (lf 14832853147) (lf 3162411)) (node (lf 7674638256168252850312) (lf 106115489988768) (lf 1859683) (lf 117657945423896)) (node (lf 123708011454617) (lf 128107132035269) (lf 139104396091565) (lf 126458199326806)) (node (lf 1433773) (lf 132505178595529) (lf 1728691) (lf 1433773))) (node (node (lf 40133852209159) (lf 103366241058964) (lf 68725718556749) (lf 3227975)) (node (lf 117110136283269) (lf 112713432342661) (lf 1062977070778040516) (lf 1966192)) (node (lf 125905692598437) (lf 6241787981) (lf 13503521126143398363182) (lf 138554572243056)) (node (lf 8707709976289488437388) (lf 8855378520966094717072) (lf 68727664902236) (lf 8707709976289488437388))) (node (node (lf 92919001325703) (lf 106115557138605) (lf 69825498701915) (lf 3178861)) (node (lf 117657878806662) (lf 47833655336967) (lf 1044962122311188646) (lf 117659824472116)) (node (lf 6912598055) (lf 6376005711) (lf 1144045712428351662) (lf 6912598055)) (node (lf 16040583343) (lf 1744981) (lf 69827176546366) (lf 16040583343)))) (node (node (node (lf 4630814725) (lf 132503030833321) (lf 122060220809414) (lf 3195149)) (node (lf 96216999387271) (lf 35738356162593) (lf 53332690051105) (lf 123154966773776)) (node (lf 2214797329) (lf 1035945575865442438) (lf 62129722662957) (lf 126457259802696)) (node (lf 92919941079177) (lf 62127843434569) (lf 1007715) (lf 92919941079177))) (node (node (lf 4764917767) (lf 12148170899) (lf 53332555817045) (lf 3309867)) (node (lf 10403094675) (lf 42336097181701) (lf 15436906723) (lf 131951596797976)) (node (lf 123158188531856) (lf 1044945627757707400) (lf 130307497500845) (lf 125359358771296)) (node (lf 1417261) (lf 132505178595473) (lf 8389615707) (lf 1417261))) (node (node (lf 40133852209157) (lf 4161159206) (lf 123709890978005) (lf 3195211)) (node (lf 1237015) (lf 125908377247941) (lf 1062977070777794724) (lf 105564391079976)) (node (lf 99517413499013) (lf 7315628109) (lf 132507192058063) (lf 99517413499013)) (node (lf 7449485359) (lf 1728595) (lf 139105067180221) (lf 7449485359))) (node (node (lf 92918464454789) (lf 864795044787683500) (lf 69825364451415) (lf 3211631)) (node (lf 1677901832) (lf 12027664488512367419398) (lf 128108608659657) (lf 131953475846196)) (node (lf 127005338443943) (lf 5302181903) (lf 62129856716849) (lf 127005338443943)) (node (lf 62126769446959) (lf 6174711876) (lf 140204511707358) (lf 62126769446959)))) (node (node (node (lf 13221568645) (lf 132504104607913) (lf 999917328870719638) (lf 3178789)) (node (lf 1187857) (lf 4362469408) (lf 53332488618016) (lf 138548129792016)) (node (lf 6509830161) (lf 44535120453641) (lf 68726792429613) (lf 123159530176596)) (node (lf 128104984289417) (lf 62128917192781) (lf 811059) (lf 128104984289417))) (node (node (lf 13355786375) (lf 3557179428) (lf 6241869909) (lf 3277119)) (node (lf 14161207443) (lf 55531042086981) (lf 59380406698052) (lf 1474612)) (node (lf 29139809902597) (lf 745551) (lf 1957999) (lf 139653010145376)) (node (lf 11879686309) (lf 132506252353741) (lf 13946306041455445753914) (lf 11879686309))) (node (node (lf 40134926016521) (lf 8254906427) (lf 139103322218709) (lf 3211601)) (node (lf 47830433718279) (lf 954875284611965060) (lf 56631493189671) (lf 125355600674856)) (node (lf 1026915284316102788) (lf 14027432077) (lf 132507191861423) (lf 1026915284316102788)) (node (lf 11879702695) (lf 6107619411) (lf 139104999932092) (lf 11879702695))) (node (node (lf 110512261111941) (lf 69823350956091) (lf 12913288357382577635406) (lf 3342703)) (node (lf 84122774184073) (lf 127007486189767) (lf 128108608430249) (lf 116561118134336)) (node (lf 126455515512999) (lf 14027448519) (lf 62129789599792) (lf 126455515512999)) (node (lf 35737416572945) (lf 120960574963860) (lf 1148555359906676926) (lf 35737416572945))))) (node (node (node (node (lf 1106053) (lf 91882494649641645491191824) (lf 52232641470535) (lf 3252619)) (node (lf 6198790635083801870468) (lf 8523341871) (lf 140202833862863) (lf 83572547584016)) (node (lf 84122707067016) (lf 127008023109831) (lf 1080992019110461640) (lf 131954281152576)) (node (lf 26940786663433) (lf 16040714439) (lf 132507057660081) (lf 26940786663433))) (node (node (lf 13221798021) (lf 1466419) (lf 6376087579) (lf 3211559)) (node (lf 7674566190327676371080) (lf 106115624304800) (lf 1013431976714698912) (lf 105563317338136)) (node (lf 53330676293649) (lf 43985364615176) (lf 132507057823949) (lf 139652204838996)) (node (lf 1044931881915941000) (lf 101553310987325458780586000) (lf 2056371) (lf 1044931881915941000))) (node (node (lf 7305658333200028598407) (lf 103366241173652) (lf 68725987057741) (lf 3293509)) (node (lf 99516071190661) (lf 11953940565911115702276) (lf 130307766132901) (lf 1835104)) (node (lf 10773348923201055662084) (lf 14631420108) (lf 69826572574767) (lf 131956831289446)) (node (lf 12684992653) (lf 132505178546321) (lf 17114816699) (lf 12684992653))) (node (node (lf 84122371432583) (lf 106115557187765) (lf 1135028616763703500) (lf 3318163)) (node (lf 118207768879251) (lf 56630151028807) (lf 60480052314150) (lf 105565196386356)) (node (lf 2751782919) (lf 15906480269) (lf 1144046262788341966) (lf 2751782919)) (node (lf 11745419407) (lf 14698602707) (lf 69827243532351) (lf 11745419407)))) (node (node (node (lf 1089541) (lf 132504104607919) (lf 51682885648406) (lf 3178761)) (node (lf 95117487743109) (lf 105565935583406) (lf 1144037465621479630) (lf 109960827043856)) (node (lf 14631256219) (lf 963883583378350214) (lf 1941613) (lf 117661166649416)) (node (lf 26391030841352) (lf 8781650092566125265038) (lf 1085498367919390896) (lf 26391030841352))) (node (node (lf 2617319431) (lf 483379) (lf 14967070931) (lf 3195179)) (node (lf 7674638256168252833928) (lf 1613893) (lf 6913040483) (lf 123155503644696)) (node (lf 123708011454609) (lf 1044949476249747652) (lf 132507057627309) (lf 131955757547606)) (node (lf 1532077) (lf 114912858284177) (lf 137454121795762) (lf 1532077))) (node (node (lf 40134925950983) (lf 4228276263) (lf 6241820749) (lf 3293511)) (node (lf 810731505810817156) (lf 125908377215173) (lf 1062977070778040484) (lf 2064508)) (node (lf 99517145063557) (lf 7315529805) (lf 13503584177088541343790) (lf 139654083887216)) (node (lf 1433647) (lf 8855446076609906966672) (lf 8389607532) (lf 1433647))) (node (node (lf 110511187370119) (lf 139101174472885) (lf 53332690001999) (lf 3195245)) (node (lf 1253401) (lf 56629748359175) (lf 1071984270166769830) (lf 123157382692916)) (node (lf 6912532487) (lf 7449747535) (lf 1974385) (lf 6912532487)) (node (lf 1450033) (lf 50583239802948) (lf 69827176415294) (lf 1450033)))) (node (node (node (lf 9463472261) (lf 106114751766673) (lf 122060220809366) (lf 3211543)) (node (lf 113809185431687) (lf 4362584112) (lf 53332622934096) (lf 125353990062096)) (node (lf 4362346521) (lf 1646665) (lf 68727060930637) (lf 131954818023496)) (node (lf 128104447402149) (lf 62128917192783) (lf 1007699) (lf 128104447402149))) (node (node (lf 4765048839) (lf 1482805) (lf 68725987057755) (lf 3326251)) (node (lf 12013707411) (lf 55531042054213) (lf 1876069) (lf 138548666662936)) (node (lf 1351717) (lf 1044949476249747592) (lf 1080994217999302828) (lf 126458870415456)) (node (lf 3288703013) (lf 123709085556937) (lf 8389615675) (lf 3288703013))) (node (node (lf 40134925950981) (lf 4161159190) (lf 139103322218715) (lf 3244363)) (node (lf 1677910035) (lf 117111747289221) (lf 1892455) (lf 109962437656616)) (node (lf 125906229502117) (lf 14027432133) (lf 132507192058031) (lf 125906229502117)) (node (lf 4228243495) (lf 5839167571) (lf 139104127525053) (lf 4228243495))) (node (node (lf 110510650499205) (lf 1135012671898730668) (lf 69825364418639) (lf 3244399)) (node (lf 17593863946248) (lf 12027736546106405347334) (lf 128108608659625) (lf 138550545711156)) (node (lf 127004935774343) (lf 7449862223) (lf 62129722499121) (lf 127004935774343)) (node (lf 35737416605737) (lf 117112149942421) (lf 140204511707326) (lf 35737416605737)))) (node (node (node (lf 11074117765) (lf 132503030800529) (lf 1794139) (lf 3195173)) (node (lf 44533509529617) (lf 106115691421857) (lf 123710025212065) (lf 139647641436176)) (node (lf 6510092321) (lf 43985364631620) (lf 13429734148748914294828) (lf 125358553464916)) (node (lf 792726454291169416) (lf 62128917192777) (lf 679987) (lf 792726454291169416))) (node (node (lf 10134610055) (lf 434212) (lf 8389369947) (lf 3350935)) (node (lf 7748434236364146507923) (lf 46734412128261) (lf 59380406698020) (lf 1572928)) (node (lf 55528894308389) (lf 181425459019852) (lf 69826572574823) (lf 126459138850916)) (node (lf 12685025453) (lf 123709085556881) (lf 17114833147) (lf 12685025453))) (node (node (lf 40134926082057) (lf 12819341499) (lf 139103322218701) (lf 3244369)) (node (lf 5838675991) (lf 1026932878649892996) (lf 61029808136231) (lf 126455112319016)) (node (lf 1026919682631049348) (lf 14832738501) (lf 140203773452495) (lf 1026919682631049348)) (node (lf 12819243183) (lf 5839151123) (lf 1139548160517701820) (lf 12819243183))) (node (node (lf 92919001391241) (lf 4362592303) (lf 123710025195735) (lf 3252619)) (node (lf 88520954929289) (lf 113812943986823) (lf 132506789388489) (lf 117660629778496)) (node (lf 126455515504774) (lf 14966989007) (lf 62129655382064) (lf 126455515504774)) (node (lf 62126769446953) (lf 117112082825364) (lf 3162371) (lf 62126769446953))))) (node (node (node (node (lf 1204357) (lf 106114751783081) (lf 52232641470487) (lf 3293443)) (node (lf 7379382255801213173892) (lf 11732696719620923932718) (lf 140202699612375) (lf 1179664)) (node (lf 87971199107208) (lf 118211393151111) (lf 1080992019110461608) (lf 138551351017536)) (node (lf 26940786647049) (lf 13893165199) (lf 1085498367919587536) (lf 26940786647049))) (node (node (lf 7231862348606289805445) (lf 434227) (lf 14967087323) (lf 3227943)) (node (lf 7674638247921714299016) (lf 869299194305052832) (lf 123709957996704) (lf 109961363914776)) (node (lf 106113677861009) (lf 114912455614661) (lf 132507057823917) (lf 123159664394326)) (node (lf 483375) (lf 101553901283135817486237712) (lf 1859795) (lf 483375))) (node (node (lf 1122313) (lf 99517749035156) (lf 6510321741) (lf 3342661)) (node (lf 117108257235077) (lf 117111747322053) (lf 128108474179749) (lf 1867876)) (node (lf 10773348927599370608644) (lf 1679437) (lf 69826438291535) (lf 138553901154406)) (node (lf 15906349229) (lf 132506252353681) (lf 16846119099) (lf 15906349229))) (node (node (lf 92918464454791) (lf 139101174472891) (lf 1826911) (lf 3309923)) (node (lf 118207768879239) (lf 43435608825863) (lf 1071984270166999238) (lf 109963242962996)) (node (lf 6912548903) (lf 1695823) (lf 1080995317645164718) (lf 6912548903)) (node (lf 16040452263) (lf 14430134419) (lf 69826438225983) (lf 16040452263)))) (node (node (node (lf 2483101701) (lf 132503030849681) (lf 47834259308566) (lf 3211529)) (node (lf 112161729937549) (lf 139650796044462) (lf 1144036915530088654) (lf 116557896908816)) (node (lf 50579682574348) (lf 1035941177416278150) (lf 68727060930661) (lf 123158724870216)) (node (lf 26391030824968) (lf 1712209) (lf 1085498367650955440) (lf 26391030824968))) (node (node (lf 4764803079) (lf 417811) (lf 9224371956933029675162) (lf 3244331)) (node (lf 3422740499) (lf 46734412161093) (lf 194620404039779) (lf 125354526933016)) (node (lf 105563922038928) (lf 936859236700815496) (lf 139104127590605) (lf 138552827412566)) (node (lf 1532079) (lf 132506252353743) (lf 2056315) (lf 1532079))) (node (node (lf 13745036271621) (lf 3422871575) (lf 8389369941) (lf 3342663)) (node (lf 954846693886673028) (lf 117111478853765) (lf 1044961022799544484) (lf 2080894)) (node (lf 125906229469349) (lf 6241755205) (lf 13503584176538181550126) (lf 139654889193596)) (node (lf 3288719399) (lf 8855446076609906933904) (lf 8389607516) (lf 3288719399))) (node (node (lf 110512261111943) (lf 139101174472877) (lf 69825498701911) (lf 3309933)) (node (lf 17593863946248) (lf 56630687948871) (lf 1071983720075411622) (lf 125356405981236)) (node (lf 10847144907794660253702) (lf 6375989319) (lf 62129856946257) (lf 10847144907794660253702)) (node (lf 35737416622121) (lf 6174711890) (lf 69826371108926) (lf 35737416622121)))) (node (node (node (lf 10000343173) (lf 132504104607917) (lf 118211594469526) (lf 3227927)) (node (lf 95667176464518) (lf 4362584096) (lf 53332622934048) (lf 126453501706256)) (node (lf 6509830169) (lf 44535120453701) (lf 68727060930605) (lf 138551887888456)) (node (lf 97318121808009) (lf 53331750395977) (lf 1007667) (lf 97318121808009))) (node (node (lf 10134560903) (lf 3557179428) (lf 6510321755) (lf 3178801)) (node (lf 14161191059) (lf 46734143692805) (lf 55531981545509) (lf 139648178307096)) (node (lf 29140078370853) (lf 1044949476249731208) (lf 1135039063399170220) (lf 131956428636256)) (node (lf 7315267629) (lf 132505178579145) (lf 8523833435) (lf 7315267629))) (node (node (lf 22541666230281) (lf 3355754518) (lf 139103053766869) (lf 3293515)) (node (lf 47830433718291) (lf 125907840311429) (lf 61029808365639) (lf 117659019165736)) (node (lf 125906229436549) (lf 14832771277) (lf 140203907735759) (lf 125906229436549)) (node (lf 7449468967) (lf 6107603027) (lf 139105000063196) (lf 7449468967))) (node (node (lf 92919001325701) (lf 1564735) (lf 12913153249393756520526) (lf 3285391)) (node (lf 2147688456) (lf 12027736550504854511622) (lf 132506789404873) (lf 139650057355316)) (node (lf 127005338427527) (lf 7449731087) (lf 62129789829200) (lf 127005338427527)) (node (lf 62125695672361) (lf 121510330671253) (lf 140204511576254) (lf 62125695672361)))) (node (node (node (lf 13221601413) (lf 7084346957107568115856) (lf 6376104027) (lf 3227941)) (node (lf 97317584773257) (lf 106115557105825) (lf 123709958095056) (lf 1245208)) (node (lf 35736342700049) (lf 360328107062231048) (lf 13429788193594314162220) (lf 126458065109076)) (node (lf 1044931881915957412) (lf 53331750363153) (lf 67076786634802) (lf 1044931881915957412))) (node (node (lf 11208417415) (lf 103915996995733) (lf 53332555767885) (lf 3178821)) (node (lf 99516071190675) (lf 55531042021381) (lf 55531914428452) (lf 1638472)) (node (lf 55528088969221) (lf 1695949) (lf 62129856897103) (lf 131956697071716)) (node (lf 15906250925) (lf 132505178579089) (lf 16980599003) (lf 15906250925))) (node (node (lf 79790579942186610048679940) (lf 12685107355) (lf 139103053717709) (lf 3293521)) (node (lf 5838659603) (lf 1026937276964839556) (lf 60480052543558) (lf 131952670539816)) (node (lf 1368103) (lf 15906480325) (lf 140203773452463) (lf 1368103)) (node (lf 11879702671) (lf 14430150867) (lf 139104060407996) (lf 11879702671))) (node (node (lf 110511187435657) (lf 8523358271) (lf 140202833862875) (lf 3187075)) (node (lf 88520954912905) (lf 127008023060679) (lf 132506789388457) (lf 123158187999296)) (node (lf 1384489) (lf 16040730831) (lf 132507192107241) (lf 1384489)) (node (lf 62125695639569) (lf 990909030104334484) (lf 3187075) (lf 62125695639569))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd123a8c2e90815 0x16c42f64753890e 0x1d5e1ea840c8eab 0x1d662e5859507d9) (w 0x1d6e144828b0361 0x8e23aec5950bd9 0x1224209475f844e 0x138c2cd82568ec3)) (q (w 0x1d9617484108ec7 0x6a4142816104a5 0x181430d862f028a 0xc2fe86030bfe) (w 0x1d9e06e80f08c37 0x29a3b4c53d0bd5 0x2561a28091012a 0xb72053c5a30be5))) (q (q (w 0xfe41fd85230046 0x1dae1f085bf0bae 0x9523b6c0b30215 0x1674206476f8b2e) (w 0x175c2d183fa8ee3 0x1dd611382548ee7 0xfba3bbc5bd0bad 0x16c42e7477987aa)) (q (w 0x120417c84188ef7 0x32c16783fc8efb 0x1e062ce82388eff 0x176a3c1c4ad09bd) (w 0x3241fd47858b7a 0x1e2629187768f0f 0x1c1c38487050e02 0x1b843c486da8f17)))) (q (q (q (w 0x194a3c6c6df0dc6 0x4ac362478f8d02 0x1e4e13687848f23 0x1e5635286b50d6e) (w 0x1e5e2de82710bb5 0x1123ccc12b0d79 0x15442fa40458602 0x1e762cc84be8f37)) (q (w 0x13aa3cfc5010995 0xbfc20b47a185fe 0x1e962d885e88f47 0x17a23d3c2270475) (w 0x1eae20587a98b2a 0xfe23d6c44307e5 0x16c42f547af858e 0x1ece2de85d88f63))) (q (q (w 0x17b23dac3010831 0x185407147b784fe 0x1eee10881b08f73 0x10023dec00f0f4d) (w 0x86c15547bf858e 0x1f0e1e084a88f83 0x1f1638580c90dcd 0x1c923e3c5230bbd)) (q (w 0x1c823e4c6f70192 0x17b23e5c6f30192 0x199432b47cd8b5e 0x1f3e0d4833d0c66) (w 0x1f4606182330489 0xdce1b983770f55 0x2a1bbc21b0545 0x9b42ed47ab8602))))) (q (q (q (q (w 0x6a430586348fa7 0x1f561ef83fa8c6b 0x9b40a4875b0545 0x1f662e081b08faf) (w 0xcd230bc67d0c2d 0x12623edc33306aa 0x182c30c47dd88ce 0x1f7e0dd81b08c33)) (q (w 0x1ad23eec7dd0829 0x4ac37247e18882 0x4ac37e47e38dda 0x86c0d247e58e4e) (w 0x1fa625684be8fcf 0x17b23f5c47d0f69 0x148c2c347ed8b6e 0x1fc62df842e8fdf))) (q (q (w 0x6a23f9c45d093d 0x14f42f746338c66 0x13ec0ba81a28feb 0x12b429e84de8fef) (w 0x1fee3ae840c8ff3 0x1ff607380e50015 0x1ffe281821b0345 0x8f2400c4490b9d)) (q (w 0x143c2e84803827a 0x201e21485ac900b 0xcda404c1110535 0x41a405c38f008e) (w 0x9fc129480d80fe 0x204616684ce901f 0x19ca2e3c5c70b59 0x152c409c33d0f1e)))) (q (q (q (w 0x205e2cb87b6902b 0x16f42f94819901e 0x207602d86849037 0x18bc40fc67d0c05) (w 0x70c29b48218006 0x6c2411c4cb099e 0x1952412c26904e2 0x207e19e8003103e)) (q (w 0x12f2413c67d0ca9 0x11bc20548298b26 0x20b629784ca9057 0x94a417c52f0999) (w 0x182c3044831844e 0xfb42cc84ba8c13 0x1f3613b87cc8c17 0x16b2419c5b10b95))) (q (q (w 0x110c1f748358b7e 0x1c0415a86f8906f 0x20ee1ce849a9073 0x20f62c781bf0b0d) (w 0x6c241fc5870a72 0x145c2e648418b8a 0x21160f6829a9087 0x15c42e648478b1e)) (q (w 0x212e06980f49093 0xfb2426c3a30931 0xe3c24d484f856a 0x1814301800290a3) (w 0x78c0ed82a28c07 0x8ec2ce83ee8c0b 0x163c1ac853890a7 0xe3c2c748558b12)))))) (q (q (q (q (q (w 0x216602b80f490af 0xc822e3c3e50b8d 0xad4377485b80ba 0x18d433d485d8dce) (w 0x218606980f090bf 0x6c2431c3510b95 0x9dc2f5486582e6 0x219e0f685710542)) (q (w 0x174434c39d0645 0x208641081a890d7 0x173c436c5970471 0x21c61ce831c90df) (w 0x94a317c62f0351 0x16542e548738b36 0x164c25d487587de 0x195632a833c90ef))) (q (q (w 0x173a43cc2650361 0x21f61f6887b8b2a 0x3da43fc2b50639 0x7041224881808e) (w 0xe741d1868c9107 0x221e29884cc910b 0xa444c5970bd9 0x125a2fec5ff0bfa)) (q (w 0x45c24b45ff8886 0x223623384969117 0x17d2447c0d901e9 0x9ec42f48918b7a) (w 0x17a42f681d90a96 0x225602980f69127 0x95a44bc22704ad 0x133a44cc40f0b3a)))) (q (q (q (w 0x1674207489b85b2 0x227e28785ca913b 0x1ae2450c5970b9d 0x1b8a451c6bf00ba) (w 0x1de2452c6d708de 0xf7c20a48a78886 0xcf43c786609153 0x422455c47b0f1f)) (q (w 0x7ec14d48ad8106 0x22c61ce86ca915f 0xff243cc26b10f1 0x45414d48b387be) (w 0x22de0888296916b 0x8ec45cc59b0979 0x22f622787789177 0x22fe2c783590b11))) (q (q (w 0x137a460c05d0319 0x21e2461c40f0b32 0x231615482a50416 0xa9415582150eb5) (w 0x16940dd8242918f 0x17a2464c1bf0bb2 0x113c1f748cb8a7a 0x7840de8220919b)) (q (w 0x104a467c2a9054a 0x11f420948d18902 0x1e741f848d387ca 0x6ec12548d5856a) (w 0x15c34641bb8556 0x12b427048d780ba 0x1906340864091b3 0x113c2e748db8cb6))))) (q (q (q (q (w 0x90a46fc5b111bb 0x23860d6823102b6 0x15a2471c465093d 0x15243e748e5870a) (w 0x166427148e78a8e 0x23ae01c810691d3 0x137a476c20d0551 0xed425448ef8b26)) (q (w 0x129a479c45d11e3 0x120425348f5875e 0x143c2e648f7875e 0x23ee17084ee91f3) (w 0x143c26048fd8a76 0x24060ed82a891ff 0x138a481c5a50489 0x103a482c4ad05d2))) (q (q (w 0x10c43bd490791d2 0x5c00c824a9213 0xba4474840a9217 0x78c01f8178921b) (w 0x244629185d8921f 0x1f7a489c2e9081d 0xec27547df83ba 0x92c11887de922b)) (q (w 0xff248bc2ab048a 0x14f43d249198192 0x24762d482429237 0x246248fc5a9048d) (w 0x7842fa492187be 0x24961ac84a89247 0x249e27e83c10b1d 0x1062304c6090005)))) (q (q (q (w 0x120c20c492988fa 0x24b602d83249257 0x1392497c3a10af9 0x55c123493185d2) (w 0x24d618183349267 0x1052441c883048d 0x1407549378906 0x14f42bc4939800e)) (q (w 0x7f40fd86989277 0x24fe25684e2927b 0x250634281ff0d65 0x56a4a1c8410be9) (w 0x91c1fe8945859a 0x1a3c0ff8720928f 0x1c540ff868c9293 0x253628786ca9297))) (q (q (w 0xfea4a7c3a10d09 0x119c251495188b6 0x9bc13381b092a7 0x255e25884e692ab) (w 0x1a1a4acc01b07f9 0x156442048af915e 0x17da4adc5f90bee 0x16bc12a895d84ee)) (q (w 0x209c321495f8b2e 0xaaa413c2c3067a 0x13424b0c26b042e 0xa924b1c5d70b42) (w 0x1d0248bc26d122e 0x3aa4b2c717056a 0x1bc3fb49678466 0x232613888c88fef))))))) (q (q (q (q (q (q (w 0xa1b9c47506e5 0x180400146078c0e 0x180631581a88007 0x6a2315c62d0351) (w 0x194419e41a98c62 0x18c6329833c8c5b 0xcf2328c6570679 0x19a4257433d8cb2)) (q (w 0x12be33384ae8ca7 0x18022ddc6830b75 0x19fc31646018cfe 0x184e34086128c5b) (w 0x19b230ec6810c39 0x1a0400146578d02 0x18ae340862a8007 0x187a318c6810c61))) (q (q (w 0x19f4313461f8cfa 0x190e33e86428c4f 0x6a2325c67d0c95 0x199432241a98cee) (w 0x1936332864c8c8b 0x198a32cc6650cbd 0x1994303465f8cca 0x194633286508c0f)) (q (w 0x1842311c63d0c45 0xd043b546118c7a 0x25600280948c7b 0xd12331c13d1175) (w 0xd12332c0a70aae 0x14a43328667890a 0x116c1fd877307c2 0xf8c167800a8ccb)))) (q (q (q (w 0x19a622d83fb0802 0x4ec11582291041 0xcda114c23d0472 0x19b61e084fd059a) (w 0x19de29283bb0b0d 0x176a333c47f0ccd 0x19fe29a867d838e 0xfec200835f0b46)) (q (w 0x912340c45b0ee6 0x16942e2888304ea 0x53c11982468d07 0x304063800a8ed7) (w 0xf0428183349177 0x1b9c17486f092d3 0x17dc0f5828c92d7 0x180a4b6c5bd1036))) (q (q (w 0x103420883dd05d6 0x1bcc29e86f092df 0x25ce100829892e3 0x175a4bac14d048d) (w 0xebc24f467f8cfe 0x2a4bcc48512ef 0x19fa4bdc78707c6 0x1ddc2de83f906be)) (q (w 0x15c0c7497d88b6 0x4f411b497f83fe 0x260e15683fe9303 0x28a41dc1231075) (w 0x90a4c2c1dd03d2 0x238411889878042 0x23240ee81b111c3 0x262648b82ab054a))))) (q (q (q (q (w 0x172a4c5c63f0581 0x207a4c6c4bd0b26 0xc924c7c3d907ae 0xe6c24d4991873a) (w 0x26560e185349327 0x26524cbc049131d 0x119c20d499986c6 0x176c0df87d89337)) (q (w 0x5a441047d98bbe 0x16f42fb482182c6 0x26261368988933b 0x91401081c302b5) (w 0x177c2ed85a50486 0x8c44708244933f 0x85410581b091c3 0x268e06a86029343))) (q (q (w 0x12b429e816709c1 0x62409c8632934b 0x269e14282510506 0xcf23f6c46b0fd9) (w 0xcf24d4c3950736 0x12642be84710a22 0x181c4d387ed1352 0x14402480d50c12)) (q (w 0x17a24d5c0f701e2 0x14442bb49ad8b6e 0x26c62d18416935f 0x15cc4d4846b1359) (w 0x179c4d7833c935b 0x26b424c847108d6 0x18d24d7c2830c6a 0x15cc4d485eb0b72)))) (q (q (q (w 0x59c46c49b38fda 0x3d4128818c936b 0x26e606a881e936f 0x125c29d84670be5) (w 0x176c28684310af2 0x176a4ddc5bd0f66 0x7f414d49bd8b5e 0x35430389a6937f)) (q (w 0x26dc07880510092 0xfbc0288996934f 0xe6c4cbc44301ee 0x19bc29049b7872a) (w 0xf5c1f749c18ca2 0x271606a80f09387 0x3544e3c22f04a9 0x272e08888609393))) (q (q (w 0xa92219c43307d9 0x11ac24b49cd8222 0x27461b18534939f 0xfba4e9c59d04a9) (w 0x17042ed49d58862 0x264e21f899293af 0x1b1a4e7c437139d 0xb024d5c6cf1356)) (q (w 0x276625d84bd027e 0x45c4dd81171355 0x26ee01282dc9357 0x105a4edc0cb0015) (w 0x138a4eec2ff10c2 0xbf419749df82ce 0x176a4f1c34513c3 0xbe43b049e586c6)))))) (q (q (q (q (q (w 0x27a622f87ae93cf 0x1af24f5c0cb07f5 0x26ac13681170536 0x27b62cb82529357) (w 0x27be12c81650c11 0x15da4f8c16504ad 0x26dc24d49f38a1a 0x110c24d49b78886)) (q (w 0x27de0fe86bc93eb 0xd124fcc7850d9d 0x26dc36049fb8aba 0x3644d149b7822e) (w 0x27f602e80f49347 0x3da4ffc05d01ed 0x18d41168253030a 0x7c44d78447067a))) (q (q (w 0x11c424d841f03ee 0x32c3d549af8932 0x1c441fd84130186 0x10c41ef89ff135e) (w 0x26be24c84670936 0x280607b81870981 0x26b44d982830c69 0x26b60fb81f1135e)) (q (w 0x3c400580d30f69 0x1c641fd80c30196 0x126421884670f0a 0x16b23dac3df0936) (w 0x3a42de84b30466 0x105417f83010e92 0x1afc4d7c3df0826 0x159a4d9c0ed136a)))) (q (q (q (w 0xa2c20989e705fe 0x1d0c388881b133a 0x1d224d9c3df1366 0x1d0c38c89b513ba) (w 0x119c24b84310f0a 0x1ed42b983df1366 0x15ce4ff856d135a 0x27da3dac8610829)) (q (w 0x26dc4d586c30ae6 0x9b44fb4573822e 0x12ea2b9c9ab0ae6 0x110424d49ab8a1e) (w 0x26ce2d888f8935b 0x26de220850f10e9 0x6a614381a90c75 0x1b3428784490ba1))) (q (q (w 0x167a143c5730d8e 0x16d42e74573845a 0x277630386208c77 0x21d24fbc75b0bf5) (w 0x58c27048758882 0x74c2f54a038a82 0x270c3164a0583a2 0xd341b5851f0cd6)) (q (w 0x6dc08b849b092e 0x281e318865a9387 0x12407a80310315 0x281e50383a69413) (w 0x265a505c05701ed 0x45c24d849706d6 0xa1c4e1860b0576 0x147c32b8638932f))))) (q (q (q (q (w 0x270e0db834d040a 0x2836316866b0a3d 0x2832507c1b7069a 0x27b45024a11836e) (w 0x18da4f6c1d1039e 0x284e10286378c02 0x104a50ac28304a5 0x12b43648a1785fe)) (q (w 0x283c50383490976 0x119c23586c107be 0x147a507c31506d6 0x26bc360451f836e) (w 0x195c28f89d9095a 0x119c1d3865b0c82 0x1906076831506d6 0x280232bc18701ed))) (q (q (w 0x283c3208349069a 0x26be17c83448c83 0x191a4ecc22d1429 0x282c3204a018c12) (w 0x95a320c49b092e 0x3da507c0f5030a 0x198423d4a1580a2 0xa1c320447b8006)) (q (w 0x3da320c117132e 0x193a451c17f1146 0xe7c37c49978c12 0x45c32088a29433) (w 0x286e2a585ea8c83 0x2876151826b12b5 0x1b3250fc59b09c5 0x73c12c46418c82)))) (q (q (q (w 0x146c2e84a2183a2 0x146415d860a9447 0x289e31d8a12944b 0x196c309808b021d) (w 0x3dc02e8051074e 0x126c1b588ab084a 0xd2443b85ca8117 0x288c045410f8a32)) (q (w 0x22e08b849b021e 0x22a212c8db074d 0xa1c08b877b1416 0x138a045c88b0c82) (w 0x15443a346138066 0x288e25684bc8c83 0xfbc1f982bb131d 0x28ae43c824a9453))) (q (q (w 0x12f2309c0310c25 0x28840c3859b1386 0xb02516c0f5141e 0x9dc12942c18692) (w 0x28c62a8858e945f 0x1952519c4ad0975 0xd4c2604a358722 0x3540014a37869e)) (q (w 0x3d431c80d91473 0x6d40c3813f040a 0x28544dc8a0e830f 0x28dc50884bd0b36) (w 0x107c23886571412 0xdb42a542058926 0x285430185e90cea 0x12f450480d50b26)))))))) (q (q (q (q (q (q (q (w 0x270c0c38a2d1446 0x45c24c8a0b13da 0x61e0458287040a 0x81612485a50bb5) (w 0x195a249c3531421 0x19cc50d49b98246 0x164c3e7863104f6 0x26e451b84bd1446)) (q (w 0xa1c20f84710926 0x61c0fa81ef0116 0x147c31a86709387 0x124c13d87ec8a3f) (w 0x164c44944938a3e 0x124e24984bd1446 0x9ec2c9851f0979 0x124c1b685ef0bd2))) (q (q (w 0x270c24c89b90696 0x7bc091808b050e 0x17b20c3c18703ea 0x224e13d84938b72) (w 0x17e24dcc3530975 0x9b44fc49c38aa2 0x61c35e84310d9a 0xbfc27341878116)) (q (w 0x27e62a884f713db 0x18cc507c279052d 0x28540fa81ef0c0e 0x195c50480f101aa) (w 0x175a0c3c1870246 0x17419146578a1a 0x12641b685e89413 0x146c2e64a1b88e2)))) (q (q (q (w 0x28de43b85cc945b 0x61a51dc0250015 0x56a045c08b0892 0x12444741878a56) (w 0x28fe2d78a1a947b 0x1742045c08b0d8d 0x1440c74a41836e 0xf7c3d14a43827e)) (q (w 0x291e045829a948b 0x286a524c55109d9 0x1e1438c8655137a 0xe0c1a249bd8e2e) (w 0xf7c2df84171152 0xf7c1fc82c70bb6 0x3c406989bd0d9a 0x26f413686cc937b))) (q (q (w 0x28fc39249bd8c06 0x195413687850bb6 0x1744de4a3f8e46 0x1af451e8603147e) (w 0x10dc22389c501ee 0x10c40458a430892 0x8340d849bd948e 0x45c22189bc947f)) (q (w 0x291e021841a937b 0x1302525c4670831 0xd343054a4d826a 0x19741d34a4f8692) (w 0xf6402480570c06 0xdac52783ef01ee 0xa1c50a849b092e 0x292e1708a4a8cbb))))) (q (q (q (q (w 0x3d4190849701a6 0x26f432e805d056a 0xb041a484248cbb 0x196c51c80f0884b) (w 0x11ea32dc36b074e 0x95c12980d5134e 0x12ec260859b0306 0x12432d8339069a)) (q (w 0x290c1b58057084a 0x10962dc85ea8673 0x126c24b833901ed 0x26f4045828713fe) (w 0xa1e1ae84628117 0x155c40d433987fa 0x9c429587b288f7 0x45c32e808a8cb7))) (q (q (w 0xd343ac408b8d8e 0x19bc28e465d8692 0x19ec2a5466f8ca2 0x26f61c78334934f) (w 0x13a251cc5b30b9d 0x18ca521c4f70aa2 0x1b0a527c1ef03ea 0x16842fd408b8116)) (q (w 0x30c441894694a3 0x106a4a3c77f0466 0xf5c1f64a5387be 0x295e2e085dc94ab) (w 0x256a40bc81704a9 0x1d6c4a1495b8eb6 0x62a4a1c217041a 0x8b412a4a5982ce)))) (q (q (q (w 0x26d41b884e294b7 0x22fa52ec167095a 0x15444a184f70aa2 0x285e1ef8a1694bf) (w 0xcd2530c2e10831 0xd7416e4a6385fe 0x30c532c3fb07fa 0x17042ec4a67800e)) (q (w 0x209429585d894d3 0x1040744a6b8362 0xc82536c4150826 0x112424b4a6f855a) (w 0x11c4235865094e3 0x11c4235865494e7 0x10ce1eb843294eb 0x17ea53bc53b0bdd))) (q (q (w 0x85c51f4a79870a 0x29ee1cf8498947f 0x91a32dc65b0eb5 0xb8420d4a7d8b4a) (w 0x143c3054a7f81a6 0xf7c3bf4a818882 0x1f6c16f83329507 0x276e06189da950b)) (q (w 0x5e240bc27f102d 0x2a1e27584e703ce 0x2a2603483c50669 0x2a2e19a87db0799) (w 0x2a3619a801b0659 0x912547c0c307f9 0x59c0c44987930e 0x2a4e0f585669523)))))) (q (q (q (q (q (w 0xcba54ac99d1036 0x34c12c4a97806e 0xee41974a998832 0x2a03ac0750596) (w 0x155c41f42cb87ce 0x14a422f87768773 0xc741b784989537 0x16bc2e74a9d8722)) (q (w 0xac428c84ba953f 0x2a8e1af82dc9543 0x137a552c16d04ad 0x104a553c36d06d2) (w 0x6e40a14aa9890e 0x2ab61c2830e9557 0x1472557c4530689 0x29ea558c6010cd6))) (q (q (w 0x540484a7b8242 0x17fa00ac0a90156 0x9fc14b4ab3823a 0x2ade1d484a6956b) (w 0x2a55cc3830625 0x41c05f8abb80da 0x3140844abd8206 0x9ac0dd4abf80f2)) (q (w 0x116c20041bb8eb6 0x2b0e29185d69583 0x28da562c2b507e5 0x15444a14ac78a1e) (w 0x2b2e15a83209593 0x105c240803b061d 0xe448a4acd882a 0xa8c2c187b2922b)))) (q (q (q (w 0x160e448855912aa 0x422567c39d0931 0xe8c2be4ad180e2 0x14fc17284de95a7) (w 0x2b5e3ad82a495ab 0x5ac46c4ad992c2 0x40c01b810895b7 0x2516167894495bb)) (q (w 0x2b7e2fe863f0585 0x125a570c37105e9 0x16e43e74ae38222 0x17bc2f683710a8a) (w 0x5542664ae58816 0x12c42664ae78a4e 0x2bae1ef841695d3 0x160a576c9450801))) (q (q (w 0x6e450645838cb6 0x35c06d8608941b 0x195419e896f15df 0xdce1b9837895e3) (w 0x12fa1bcc54305c6 0x1e4c3704af3856a 0x2bd616683f88dc3 0x177a576caed048d)) (q (w 0xf042c84af788b6 0x2bee520829a95f3 0xfba57ec3c1094d 0x103a57fc41f0846) (w 0x12c42d64b0181ba 0xfe401183fa9607 0x2c1e08b849a960b 0x92c12282331475))))) (q (q (q (q (w 0x2c2e08b80f09613 0x17e2424c8490bd5 0xf0424f4b0d8ab2 0x2c4617d84e6961f) (w 0x15442f94b138aba 0x2c5e1d78344962b 0x155c58cc4850bf1 0x2c760e181589637)) (q (w 0x92a58fc0830209 0x13241ff4b21829e 0x2c9616683fc9647 0x14c42de826f0bb1) (w 0x2ca62588810964f 0x129a595c2cd09a5 0xe0c20b4b2d8762 0xe0c2464b2f882a))) (q (q (w 0xff2598c415082e 0xfea599c3fb06ba 0xc143b043398672 0x2cde2d887b6966b) (w 0x105259cc4590801 0x106259dc4130082 0x148c2664b3d860e 0x2d0601f8416967f)) (q (w 0x2d0e1c78467093d 0x17da5a2c05901e9 0x68a549c5f31526 0xf7c4f44b4780d6) (w 0x2d2e0af82589693 0xcca5a6c43115c5 0x168c59d4b4f8606 0x249649285de96a3)))) (q (q (q (w 0xa5a5a9c12b0945 0xb241974b55822a 0x14f43d84b57876a 0x2d6e10d859096b3) (w 0x2d7606482cd0801 0x2fc11983e70179 0x1fac1a240bd81ca 0x46414d47eb8efa)) (q (w 0x29a62918a6896bf 0x2cf25b0c1dd0b19 0x2d5c3f54b3d81ce 0x2d5e03680e70602) (w 0x1fc25b1c3e31649 0x9fc14a47f188fa 0x11fc2e1842e96cb 0xdf41bf85f896cf))) (q (q (w 0x2dae1f08b6696d3 0xd641fc85a30bad 0x1e41974b6d86aa 0x2dc617f84ec96df) (w 0x89c5b9c27f04a9 0x8041d0857a96eb 0x2de60e3853696ef 0x15ea5bdc3e51675)) (q (w 0xf9c3d14b7d83fa 0x2dfe1d5858e8f47 0x202e07b880b0935 0xeac27e82cd0659) (w 0x156c2c44b8185f2 0x2e160bf85089707 0xa5a17dc2fb0669 0xdf41974b87823a))))))) (q (q (q (q (q (q (w 0x2e26073841900da 0x109c5c5c30f0825 0x2e3659984630686 0x10523eac0c90fa9) (w 0x169c2654b8f87ca 0x133c58e84ca9723 0xf0419b4b1d8b4e 0x2d8e0608b629727)) (q (w 0xfe25cac06d020d 0x116c3bb4b9788b6 0x2e6e06482469733 0xa525cec3410919) (w 0x2fc1234b9f83da 0x121423d4ba1829e 0x2a341af82de88f7 0xebc1dc4ba3865a))) (q (q (w 0x1dc412b43b9867e 0x105418582ca8ee3 0x7842b442cb8832 0x53c1188242974b) (w 0x1eee10387ba974f 0xcdc1c2803b0625 0xa143e74ba9865a 0x940ac4bab8506)) (q (w 0x2ebe091869e975b 0x1fc25d8c44110f9 0xd123f8c45507ca 0x6c25d9c3a9076a) (w 0x176c2eb81c704ba 0x8400b819c976b 0x2aa61f28aa8976f 0x1342400c5b11001)))) (q (q (q (w 0x11643d745338a66 0x2eee1b482f49773 0x1fee13f846f0ff5 0x25d22ddc6510b75) (w 0x47453849758196 0x2efe08a80f0977b 0x10325e0c64b0ce9 0x116c3ea47a98f52)) (q (w 0x2f162d582469787 0x2f1e22e85350bb1 0x22425e4c3df1649 0x49414d4bcb8aa2) (w 0x12c44f64bcd8402 0x2f3e1a8831c93db 0x2f4629d84670bf1 0x106a5e9c35f05b5))) (q (q (w 0x2f5e2fd8bd58b46 0x22b25ecc26b0eb5 0x2f760958bdb8192 0x2e9a4a3c3e3128d) (w 0x44c07b4bdf84ca 0x21e43ad88ec97c3 0x1532476cad912c2 0x1ac0804ad99026)) (q (w 0x2f9616683fe97c7 0x13aa5bfc55716fd 0x132a5f3c1750606 0x15644aa4be986b2) (w 0x2fb61be84a897d7 0x286c1b485951055 0x2fbe0df85349437 0x1e8a5f8c0770211))))) (q (q (q (q (w 0x9416d47a381ca 0x14a41dd859097e7 0x249622e892497eb 0x129a530ca6109c5) (w 0x25425fbc129078e 0x16bc2fb4bf987be 0x2db61ab8b6c97f7 0x1a0a31ec4570c79)) (q (w 0x112c51246838b7a 0xde623a8378944b 0xf3a576c88315d9 0x2e821e7c3d1067e) (w 0xf8c53343d18466 0x43e1a5810e94cf 0xde232ec44b0cb9 0x8c54243798726))) (q (q (w 0x168c5914ba18666 0x2c8e2ed85df040a 0x207646b881d0d4d 0x177a46bc16704ad) (w 0x14ec42b4bfd86be 0x2ffe1ae8bf290af 0x30061ee80d7081d 0x21cc2704c0385d2)) (q (w 0x30160e981d110e7 0x2ccc01284c705b9 0x2a263c0c91232 0xba426f4c0780d6) (w 0x260a605c4ad1813 0x3036205831d07a6 0x177a607c0dd01e5 0xd12138c52b04e2)))) (q (q (q (w 0x304e22a8c1188ba 0x34260ac3590a69 0x11e260bc009000a 0x126a60cc6310cc2) (w 0x144425d4c1b8862 0xfea60ec5990562 0xf9420d4c1f93b6 0x37c11782569843)) (q (w 0x112c43183ec9847 0x309e0eb854e984b 0x2b420a3c1b5028d 0x2fc0814ad1818a) (w 0x3743b84c2981ca 0x30b609581089857 0x67443c81731719 0x2c14082829f1272))) (q (q (w 0x9b403b80050212 0x1dfc064814d0496 0x126a5c6c9750b56 0x11241cf8c2f8236) (w 0x30ce0f3819c9863 0x1b3a61ac2dd07fd 0x30e63618c3788de 0x1b2a61dc77b0d9d)) (q (w 0x2d1c0054c3d959e 0x30fe61c8496968f 0x23e2620c1710339 0x2e345a348299052) (w 0xa7c0cb8108968f 0x2d1c0418a66832f 0x3240cb814f0346 0x2a2e1898a8a832f)))))) (q (q (q (q (q (w 0x1ac3dd8c410361 0x9ac13282330016 0x2e34064824b048e 0x5cc42a8a8a968f) (w 0xce41a181b103ce 0x2c1f18a6701ca 0x53c5c6826d04ca 0x49c0ca81910292)) (q (w 0x64c082803f0212 0x259a0c8c0c9168e 0x6441228b091242 0x3240c98105007e) (w 0x25344c64191968e 0x10c409a86cd0d8e 0x53c16e87ff0f0e 0x2c03581911666))) (q (q (w 0x91411985ab07fa 0x64e0648b47171a 0x39c0c987b3187d 0x1ffc08881050a6a) (w 0xb742188add00d6 0x2ccc1fe87870016 0x32412285ab0466 0x5240a786c5171a)) (q (w 0x1b2a0c9c191168e 0x65624d86870746 0x168c23385f71871 0x1034224872e929b) (w 0x10c43c383d3129a 0x29c43974a8b832a 0x131c1e9894d081a 0x1b140738a8b0ffe)))) (q (q (q (w 0xa74093811104da 0x66408280d30212 0x2d1c0c88193032e 0x1ffc0ca44c78192) (w 0x25ec005843114ce 0x4240888127098e 0x6440c981970332 0x2e343628b47029e)) (q (w 0x46c34341918192 0xe8c1cf87148327 0x65e5f684a2832b 0x15ea263c4830835) (w 0x27024a6c1cf03ae 0x27062bb857b036e 0x954129803101c5 0x30c3b58a669517))) (q (q (w 0xfc02184188ed7 0xdc01d8418968f 0x234e17f88d2971b 0x2fb62db84730bd1) (w 0xbd23b7c76f0bd5 0x11d43e74c3f8c9e 0xec41a24c4188e6 0xd2c24b4c43877a)) (q (w 0x109c2454c458932 0x181c314816e988f 0x312e213848c9893 0x1c343948b290e55) (w 0x27b627989ec9653 0x5122fec5fd0c19 0x11d42f7414593ba 0x27761ce857a8c1b))))) (q (q (q (q (w 0x167c51484210b75 0x14a41db85868b77 0xa6c13c8a4e9453 0xb8c18e4c4d852e) (w 0x166c2704c4f8722 0x314e0b38c5184ae 0x11825fec35d17f9 0x31562ec85df0b7e)) (q (w 0x67a5f5cbeb1121 0x1a9a62bc1a30032 0x12a24a7c6b3129e 0x2e340224c598256) (w 0x28a022c0e7168e 0x28e03889a1011a 0x150c2f4836b0aed 0x317615a83f098b7))) (q (q (w 0x317e23a82e30815 0x31860d581af04e5 0x1952631c30b09d5 0x152a632c46d08d2) (w 0x113c4374c6783a6 0x7260e4808e98d3 0x1002635c2af103d 0x23ea636c2cf018e)) (q (w 0x37412a48fb82be 0x13c42744c6f844e 0x31ce2d5891898e3 0x32456e82451612) (w 0x31de02e8c0e98eb 0x31e632a864b05e9 0x94a63dc1671209 0x59c12944d989b2)))) (q (q (q (w 0x31fe0b3818c98fb 0x42263ec22718f9 0x207a640c1070162 0x46c4fa4c8381c2) (w 0x321e28b87ce990b 0x2b4a644c5e704b1 0x2f740c84ad38a1e 0x322e17084ec97bb)) (q (w 0x2c0261fc609187d 0x374646c2570b3a 0x13345d684ca991f 0x32462f2859e975b) (w 0x23aa649c0df0819 0x2cc00548eb807e 0xdac40f4c958046 0x32664448252992f))) (q (q (w 0x326e06e89d31601 0x2c1264ec3df172d 0x96264fc45b07be 0x328e49f8ca18812) (w 0x287e0b38a1f101d 0x1ee24cbc99705e5 0x17f403047b98006 0xbc407089068bfb)) (q (w 0x32960918298920f 0x187e0a1861f0c5d 0x329e2d984390b95 0x962654c4671931) (w 0x328464c4cab82ce 0x32860b3827f143e 0x15325a0c0431681 0x10c1874cad90be))))))))) (q (q (q (q (q (q (q (q (w 0x32c62d885cc995f 0x21aa659c1350479 0x18ba435c41305c2 0x840ac4cb59346) (w 0x32e62208ac4996f 0x2aae25f8aab0975 0x284a65dc22d04a5 0x191c16249d993b2)) (q (w 0x10e452a4cbd8c12 0x4e40fa818e997f 0x4fc15f84be9983 0x5a4178893e827f) (w 0xc941a7849a897f 0x26e424d4cc3872e 0x1092662c3970562 0x1741924cc784f6))) (q (q (w 0x332e0ea818c9993 0x333631781650c05 0x1d5a667c1fd0529 0x107c2e54cd181ba) (w 0x10d44d44cd38b66 0x173266ac4970932 0x9dc2fc4cd78b6a 0x336e0fc829499b3)) (q (w 0x15ec66ec1b70aed 0x3386091829699bf 0x126a445c4491115 0xb4646443f887e) (w 0x1892671c0dd005e 0xd2c2bb4ce58c56 0xc72673c5150b96 0x5ba674c36b06de)))) (q (q (q (w 0x9ec3194ce599ca 0x23bc3b4427b8502 0x164c2704ceb8a7a 0x33be29e88cb19db) (w 0x180a678c11d0935 0x5b4483460381c2 0x7540ec84e0920f 0x29be0238a6e99e7)) (q (w 0x20da3cec2b50f39 0x15ea67ac2390b3a 0x36c0794cf786e2 0xd40c64cf98092) (w 0x15ea67dc2f5005e 0x306267ec37506d6 0x4c0c74cff99a6 0x33ec5dd8cf69a03))) (q (q (w 0x102c01986090c9e 0x1d5c06f83d50eae 0x1824178840e9777 0x11cc4494cf795de) (w 0xdc43d24cfb867a 0x18e08f80629a07 0x9ec23a8c670849 0x341e21c8a389a0b)) (q (w 0x31e40b38c23103d 0xd3c15a82bf19c6 0xfbc1f88c0f15fe 0x1d5c1ea8b0106de) (w 0x1240794ce381ba 0x338e67186b88093 0xaaa684c26d133d 0x22f43664d0b84da))))) (q (q (q (q (w 0x28241b5833c9a1b 0x102406b8aef15be 0x285408a86bc9a1f 0x2bfc67c834f1a1e) (w 0xf541f78ce307e2 0x342c3664d1199a2 0x7b468888cd1a27 0x4c50a818f0222)) (q (w 0x2bfc6718d0f0022 0xfc41a78cf919a2 0x209a688c3d507de 0x3cc1b7805d00a2) (w 0x2bfc1a78d11081e 0x338c1ea83ef07e2 0xabc61f4ce399a2 0x328412c8165067a))) (q (q (w 0x103c1b7847304fe 0x51c0c64c3f87aa 0xc6456f41478316 0xc644134d118022) (w 0x103c079836f0022 0x345e00880f69a2b 0x3452671cce30d71 0xfc41a7875715fe)) (q (w 0x96268cc3d507de 0x1aea68dc76f09ba 0x293c14d4d1d9006 0x2bc2690c8931a3f) (w 0x347456f82e30876 0x1d5c06d840b01ae 0xf541f783f1069e 0x4c11e86ba95e3)))) (q (q (q (w 0x338c1ea8af107e2 0x2bfc67c8d0e95e3 0xf541f783f1069e 0x2bc46718d1d1a32) (w 0x8f467186ba95e3 0xf5457883f10026 0xbc0314af18d72 0x2bbc20780f301e2)) (q (w 0x330413d40638c22 0x348408c8061052a 0xcf43288611149e 0x9fc30640619126) (w 0x2bc435e806106e2 0xf542058033069e 0x10ec15a82bf0eae 0x1861ea83f107de))) (q (q (w 0x2362308c8f30689 0x28442a68a230302 0x69c12d829503fa 0x12b435e859f0b76) (w 0x192c33980af05ea 0xcf432a86310c12 0xafc01983ef069e 0x6061ea83f1056a)) (q (w 0x69e27b83c10659 0xf0419684f70d91 0x15dc2ddc6bf0d96 0x1b3c2de85d70a1a) (w 0x10c436682b5055a 0xbbc1b8836905c2 0xfbc1f8843b0302 0xf54205875700c2)))))) (q (q (q (q (q (w 0x2df437940618d8a 0x18645e80608303 0x34244b28abf1579 0x342439c464b8256) (w 0x12d43ab80d30c96 0x15ec29e8bba8c97 0xd1246cc2b5057e 0x236437b896588fe)) (q (w 0xe3c1e1868903fe 0x23cc37984a9032e 0x1bd43f187c316a6 0x1a7c32586ed10ba) (w 0x22f414884b515e2 0xfc41f7843100c2 0x13f42c8406187aa 0x37c304464b8a46))) (q (q (w 0x51a37ac2e3067a 0x2b7a46cc59f049e 0x2846019834f01be 0x1edc21086f50816) (w 0x1af42058033069e 0x13b237ac3d50eae 0x59c38184f314ee 0xb8438086f904a2)) (q (w 0x29de0af83d50816 0x9fc6508ae10bdd 0x29dc4498a4f0c9a 0x44009818f0316) (w 0x102c01986f5056e 0x236237ac75707aa 0x194e32986210842 0x37c3048607067a)))) (q (q (q (w 0x2844171831905d2 0xc66019834f07aa 0xbd42cf864d095d 0x16ea19dc33b0842) (w 0x13cc524442183fa 0x1c3c39d87350e6e 0x7f40b384210e66 0x63c0c5815f0d7a)) (q (w 0xc6415b80110026 0x102c17082ad0eae 0x62a18cc6f507aa 0xba40b38adf0026) (w 0xb8c40f44219a22 0xc641f845bb856e 0xc6603083d507de 0xcec63c83710c19))) (q (q (w 0x4c0c58251049e 0x37c2108d1115be 0x194a19dc34f0066 0xadc2dd86090c0e) (w 0x37c2108d1107aa 0xcec210c34f0066 0xcee3ab83d50816 0x1cea306c12b1a25)) (q (w 0x1aec30687390f26 0x2b7c009818f03da 0xcec06f84211a22 0x102c019834f0862) (w 0xaa219dc75707aa 0xcea210c2ab17b2 0x2bc434f8319117a 0x1841ea83ef07e2))))) (q (q (q (q (w 0xc660088d0080c3 0xf541f7844300c1 0x176c3e682a480c3 0x8142868a4c8677) (w 0x4a434342058bbe 0xda41b885768c1b 0x1bd609589168ca7 0x8f23e6c12b1a15)) (q (w 0x8ac11c48d9826e 0x293609d823c9423 0x4f411381370c35 0x13c42a889568c37) (w 0x2b7c21d85ba94ef 0x8f41a7813b027a 0x102c01983ef07e2 0x184508875707aa))) (q (q (w 0x28461a9852080c3 0x2af629184fd09a5 0x174256fc1f50535 0x96c2cf4ae186a2) (w 0x165c2e5425b84a6 0x148c659896295e3 0xabc17585ba96fb 0x2eee2df83448b77)) (q (w 0x59c63e85e709c9 0x12c42a88c7098f3 0x338e0b384e498e3 0x1882680c1fb16bd) (w 0x51c1618d0f8c8a 0x103c01580310646 0xb0e000836f06d6 0x1340a38031081d)))) (q (q (q (w 0x1944413862105d6 0x132a018c0010586 0x157c40d42c38b42 0x2b0c3a28621904a) (w 0x209e2de85db0d8e 0x148c688c4f10995 0x1d0c3a4874d0962 0x7f467e4827904e)) (q (w 0xdbc1ba8ce3104e 0x271a413cc1908ce 0x341452749c781be 0x440c781f503fa) (w 0xcf433c86090026 0x271c23a80310ca2 0xab4413827f1942 0x1e143108702904f))) (q (q (w 0xdd467186cf0f26 0x18862338c1906de 0x32461178c91138d 0x175c38085230e09) (w 0x93c2074d058fa6 0xadc008818b05ea 0x32442cf86090026 0x344e23a83d5095e)) (q (w 0x182400980110315 0x7dc6824d1d9846 0x31040098011031e 0x32442d785b90c12) (w 0x5840b384af1a26 0x18c419e86491a3a 0x11d41ea80310ca2 0x2bfc35d88270c42))))))) (q (q (q (q (q (q (w 0xfbc1f8834f0862 0x1c22018c6cd07aa 0x12be35b873b0dea 0x6ee09581bb0549) (w 0x15f22dcc53102b1 0x28bc2fc462183fa 0x338c271853b0b36 0x11541a246f582ce)) (q (w 0x1843af8030904f 0x271c4f78c3e8063 0x27ec40d49ef84fe 0x12be25786f6987f) (w 0x1aea620c4b11a21 0x17240184c918f26 0x8b412d403182fe 0xc6453803084b7))) (q (q (w 0x15ca126c24d0b3d 0x1e4434f45738b6a 0xc60188d0c9a0b 0x3062688c27d0c65) (w 0x34243664d139756 0x5fc3af86bd0d76 0x10c445e8031096a 0xed429a4d1d8ef2)) (q (w 0x1e5c24f85d70782 0xf040c04d218b7a 0x1b120c0c49f071e 0x348435f4d23914e) (w 0x343425a84671826 0x30641b38d23109e 0xc41ea83ed0576 0x34960bf8061114e)))) (q (q (q (w 0x304c69281810dcd 0x30641b383750d9e 0x229c03084670ebe 0xfb415d884f1a1a) (w 0xc41ea817f1a3a 0x336465141819a46 0x328e4da81670a76 0x117461f4cd988ce)) (q (w 0x336435f86c91a42 0x1b3c35d84b508ce 0x1843af8181083a 0x348c018884f1a1a) (w 0x25b20c0c17f07aa 0x1b3c61fc78504d2 0xa4468681810862 0x5fc03084671a3a))) (q (q (w 0x27ba0c0c75f0d76 0xc415f82bb1906 0x271c030847508e6 0x5fc68e818104fe) (w 0x1ae4018c3d507e2 0x606427871880c3 0x81c108887915ad 0x140c5c944218842)) (q (w 0x8443ad49ef8106 0x1eea56bc2a50556 0x92c12287d70462 0x196c1bb47d784da) (w 0x1d6c3dd82a88cb7 0x2b5e56b826f04ce 0x2f1a32dc26d0cb5 0x1eec3ec8bdf0b82))))) (q (q (q (q (w 0x342c3e082071192 0x8c44b647c184da 0x8da641c245178f 0x2c0434f4cd98b2e) (w 0x173a685c3d506de 0x25a2686c4b919b2 0x14bc1a249698106 0x348629d85f89a3b)) (q (w 0x3062691c7930d79 0x1de420f844d1a16 0x30fc3664d0b914e 0x1b4a692c12b187f) (w 0x108438346e18dc2 0x1b8601886e11a46 0x34943708291187d 0x10c4233844f0d8a))) (q (q (w 0x1aec68588a70ef2 0x82410981b08dc3 0x1b3c3af86e0987f 0x3346668869e8dc3) (w 0x122a685c11d092d 0x348e4ce88910712 0x17642c881e11049 0x28a629483b71452)) (q (w 0x3342692c1c10bbd 0x140c2c74cd18dc2 0x10ec2dd4d278782 0xab44f78d298d7e) (w 0xcbc2808c149a57 0x34ac69480830666 0x1e5c2eb83f1055a 0xb8435c86cd0b7a)))) (q (q (q (w 0x1b143ab80df0816 0x334445e803107aa 0x1de421886e1114e 0xf542dd83f08dc3) (w 0x1b8435d443b8876 0xcbc28183cc8b77 0x1d7c2dd46e18666 0x7cc14c45bb8d9e)) (q (w 0x80414d479784fa 0x33460ea816e982b 0x34a608887671a09 0x86c2818ba91a4d) (w 0x1b143e086cc9a57 0x18445388bd1a52 0x1f4a453c6bb0d7a 0x69245ec26d1206))) (q (q (w 0x53c5ef85010f76 0x68c27f815c9207 0x343044d29833a 0xbd421d83ec9a5b) (w 0x18c4001864d057a 0xd40b786250c52 0x1dbc12c84dd03ae 0x31aa01ac3d5081e)) (q (w 0xaf41f842b7856e 0x5bc31286310006 0x16dc1b884dd03ae 0x1edc06f85ef1932) (w 0x102c019803104fe 0xaf62dd875707aa 0xc41ea82bf00c5 0xad468c42bf9a2a)))))) (q (q (q (q (q (w 0xd3c15f833c8877 0x11d423983f10ef2 0xa6a15fc3d50b76 0x10ec15f4625836a) (w 0x229c1ea869f07e2 0x18c08a8d16857f 0xfc415b834f067a 0x1a7c06b80db0ef2)) (q (w 0x229c01883d5057e 0x18e2dd847508e6 0x11d423980310069 0xc62dd827f138e) (w 0x1da201ac5450bd5 0xadc1f842bf8b26 0x16ec13f89c707aa 0x183221dc0e1114e))) (q (q (w 0x18a6365811112e6 0x1afc4f78083020e 0x10ec1f882ad0d8a 0x18c13f803101a6) (w 0xf54237847308ea 0xaf403085bb114e 0x319c14a4031914e 0xebc25240618bd6)) (q (w 0xaf62a2857880c7 0x2b0c27f85230585 0x10ee1a5831c87ab 0x13a2018c75f0061) (w 0x52c44345bb91ca 0x1d5e2aa84e88297 0x1de610481710345 0x1632453c21b1439)))) (q (q (q (w 0xd3418e48e58ab6 0x287629e88ee93df 0x1f02633c8870361 0x24746334c6b8256) (w 0x6940ed8825174e 0x20c2808ba78342 0x21dc44f4c67829e 0x301e03b8c0690ef)) (q (w 0x92c134826d12d9 0xd64247849e9a2b 0x19fc2eb833f0682 0x2e9e0a78ba69a2f) (w 0x133c266802317a5 0x34660e681b097a7 0x34be2a0816b09c1 0x15e2643c515190d))) (q (q (w 0x2e9a2bcc57d06da 0xf461e884ff180e 0x301e29282c909a5 0x15640d181e30bf1) (w 0x320c1348825187e 0x34c621384609907 0x13b20f9c1f30579 0xba43fc42bd8a76)) (q (w 0x34d60ed817c9a67 0x1f3a69bc1ed0af5 0xfc269cc44b0872 0xeec25444b7896e) (w 0x34f61db85909a77 0xaf24e6c2771399 0x187430742bd85c2 0x18761c7831c8c1f))))) (q (q (q (q (w 0xd12688c2791a21 0x35061d78d3f8776 0x14bc16482c30bad 0x186e09d861a8587) (w 0x1f6263ccc790815 0x2c9c3ad4d4383ba 0x26726a2c5f7164f 0x351e2de85f50712)) (q (w 0x282a42cc12110b1 0x23641144d498242 0x353616f83309a97 0x133a0acc1c102b1) (w 0x133a2dcc4cb0b72 0x16426a7c2d102ae 0x28fc16483450756 0x29a42d084cb0b7e))) (q (q (w 0x22426a8c5231222 0x109c6914d538abe 0x35565938785133a 0x354a2ddc5bb09d5) (w 0x354e4aa826f0eb6 0x35426abc05717c1 0xf043254d5189fa 0x356606d8d4a8c97)) (q (w 0x28fa6adc11101e1 0xb244164d5d94d2 0x1b4c63386a4905b 0x357e29581b098cf) (w 0xd12588c5531621 0x156c2c34d618a52 0xaf60af82bc9ac7 0xa6a574c4f115d1)))) (q (q (q (w 0x159c4484d65823a 0x175c2d08bac9123 0x35a630d82369acf 0x22426b5c3590cfd) (w 0x97413948919a8e 0x35ae6b585d69adb 0x221e2988d25110d 0x72209bc137046d)) (q (w 0x121c61041c986ca 0x301e27e8c0686cb 0x147a588c4f71621 0x5ac602451f836e) (w 0x28e09380a2980b 0x357a4a9c11112a5 0x30862ed85df0b82 0x34961d5855b0b1d))) (q (q (w 0x345a6afc05901ed 0xaaa68bc5bf08aa 0x152a5f7c5d917de 0x27943d94bc19782) (w 0x153e42f854e93cb 0x238242fc485156d 0x109c2fc4d6f84d2 0x28a42c4846103ba)) (q (w 0x1564561852309fa 0x28a62de8911104a 0x35c6448825d0519 0x4ac4c44d7398c2) (w 0x2c4658883449aeb 0xc9e193835505b5 0xf0441285590b0d 0x148c2de8a291222)))))))) (q (q (q (q (q (q (q (w 0x2ba40e08bac86ab 0x21442c841c18962 0xd12428c29b03da 0x28a622a845d08f6) (w 0x275e41289d70361 0x3c25d6c1150ecd 0x36c07840d781ae 0x35e62df867e9aef)) (q (w 0x1f1a6bdc5bf0bad 0x35f627885230382 0x35fe22b845f0689 0x163a6c0cd530f09) (w 0x842004d838aaa 0x361e16c889b1b0b 0x1f66153820b0fb1 0x1dda6c4c0310d81))) (q (q (w 0x204233ec5bd0cfa 0x1b1a6c5c4b109e6 0x116c3ec46638cc6 0xa946a182aa9b1b) (w 0x363e08887669a87 0x67c62b81c302b9 0x1afc02c868698af 0x322c64d4d9181ee)) (q (w 0x2d2c06e876f0a76 0xf0c19b4b4b81ba 0xaf615e87a88787 0x2bd420083e30199) (w 0x1aea645c2cd08b6 0x189411e4d938ebe 0x221e4438d668c4b 0x1ae26cac37b0689)))) (q (q (q (w 0xb4c1a24d97927a 0x366e31f82c49b33 0xf6c60e82e30ca9 0x3676206841112de) (w 0x367e19f83410915 0x2926d0c25f04e5 0x1032052c01f0036 0x36962398da387b6)) (q (w 0x28d21eec3dd1925 0x28d66228499139e 0x1882649c59d046d 0x175c254850d071e) (w 0x1b2c0fe86b89b4f 0x4a46cb829a9b53 0x200c3804d978222 0x119c5a986bc9b57))) (q (q (w 0x1b2c60a860c9b5b 0x3844f84c158222 0x65c31e8d3e93e3 0x36be22d87c30952) (w 0x4a408888af0d71 0x36ac3694db19b5e 0x22e645c89809b57 0x2e5a4d3c635134d)) (q (w 0x11c0844db385ba 0x36de0cb83449b6b 0xaa415581e312a9 0x13f45c88b249b73) (w 0xfe25c8c523059a 0x230a6ddc45707c2 0x3745854dbd9a42 0x235a6e0c69f1b7f))))) (q (q (q (q (w 0x200c36348d7844e 0x1ffe04187fe9b87 0x70629184f10381 0x21942c4852318ad) (w 0xecc2c6486589f2 0xe7c35f4c578d3a 0x59c4864dc58d0e 0x372606e88d69b8f)) (q (w 0x348a6e5c26d0d75 0x1d6c5f54d238eb6 0x115c6914beb84de 0x2fac3d9852b0f0a) (w 0x2162691c4030922 0xec04a485981ba 0x6ac0d6828e812b 0x373e06489169b9b))) (q (q (w 0x1632551caa307fd 0x1a52295c52b037a 0x6b414646958746 0x16844884dd18356) (w 0xf542df8d989ba7 0x45c4ff43d59586 0x375e1af84009bab 0x37662de87770cfe)) (q (w 0x36ba67cccf91a95 0x73467c4d4b8256 0x302c42b8a0899f3 0x1b4428486f112d6) (w 0x1ae242bc6e70dde 0xe242c64ddb9b86 0xffa6eec3af00c6 0x239265bc4d1196e)))) (q (q (q (w 0x99e1338955147e 0x36ba472c47f1629 0x16c35b869d0252 0x2df4156832100ba) (w 0x1b8c3a4871905d2 0x2bd46be87890dee 0x35f622d8ac30b46 0x1a7a6efc0c90489)) (q (w 0x356c3e14de19aea 0x31dc35f4de388b6 0x9b44c182049bcb 0x3792102c7d30b46) (w 0x1ae46f080dd1bc6 0x32433286ce9307 0x1c0618aa29bc3 0x11fc5b38b0f0216))) (q (q (w 0x2e6423d834507c2 0x378435b8d6f1536 0x2dac1a24aa388b6 0x2a6c22d847b0216) (w 0x19966b786650186 0x3743328bbf0e11 0x199633286ce96d7 0x14a457689bb048d)) (q (w 0x25443b98ac10b56 0x4544ff49bb88b6 0x1e3435b871915db 0x12d42b685c90f16) (w 0x1e1c3e3826d0f12 0x116c56185a315ea 0x30864aa8c208f17 0x52c61f8b830361)))))) (q (q (q (q (q (w 0x13fc29185a10b82 0x2e0e1458b188297 0x1dca5a2c1131689 0x2d9a61fc63d1ac2) (w 0xd1413983e104be 0x1bdc54d87850cfa 0x30d26b0c75f08b6 0x2d9c08580070186)) (q (w 0x6bc54d834507c2 0x30d622d827113ae 0x30fe22d80c9187d 0x1ada624cc4904ad) (w 0x30d43848c3f175a 0x349c2ac86ce986b 0x9c44eb8209186a 0x189c33a4c3588b6))) (q (q (w 0x12146b685f89bc3 0x116c3c285570cfa 0x25d416e4de58d9e 0x1e1c0648ac10b56) (w 0x25418842dd88b6 0x18c09781e9071a 0xd0c19f84850bf2 0x9c44eb855b075e)) (q (w 0x33dc211896e80c7 0x19ec33a863115de 0xae4158854d0ce6 0xba425d8c030f06) (w 0x1c6435b8749095a 0x143427c80630e86 0x8242ad858d0b1e 0x15b420189d7039a)))) (q (q (q (w 0xb7413883af06ce 0x18e19f845b1bca 0x349c4b4821d025d 0x1f0c58783890706) (w 0x36ca031c45b00c6 0xf5204ac45b160a 0x324515414b8296 0x108e6ed86ba8623)) (q (w 0x376233ac45b0f26 0x2d4a33dc45b0192 0x2e64297845b12ca 0x25ac0b38c8e92cb) (w 0x1a7c3688d810de2 0x34741f08af50ebe 0x116c3c98b9912ca 0x2d9c3c38da092d3))) (q (q (w 0x25be22d878507c2 0x25d60b382e9191d 0x12a468b8b6d0689 0x1cfa515c45b0256) (w 0x33e437b4b679006 0x116c2ed87d312aa 0x33e6095819699ef 0x25545c1c5631705)) (q (w 0x35b268bc45b0f0a 0xdfc5b480a70f0e 0x13ba693c485093e 0x5de2b081770612) (w 0x1bdc0e68d5901e5 0x3d2184c26d12aa 0x1bdc06e8c6f139a 0x2bd438c805d0612))))) (q (q (q (q (w 0x1adc22d8cf70b46 0x25946b543098dc6 0x15862de845b18b2 0x207a4b2c75f0de5) (w 0x244c6018ad507b6 0x1b9c6ad88f29ab3 0x241c25d80131ab2 0x360437884ad1446)) (q (w 0x3744b2875f0dde 0x19fc1a387930a1a 0x1a7c5cc85bd08b6 0x1bc44b58dbc8cff) (w 0x3743af8d810eb6 0x2bd434f87930cfa 0x19fc68e83e108fe 0x19fe22d8b990ac2))) (q (q (w 0x1f4c0a785a50485 0x88c0ce496584da 0x31840ae8d7302ea 0x30407f800b0252) (w 0x1e146ec84a9018e 0x116c2de8d6b0cfa 0x9dc69040ff8cf6 0x88e06e8c9b1186)) (q (w 0xd12690c3a9093d 0x3324b7c96f1a4e 0x33e45154d278162 0x352c3814a2b88b6) (w 0x168c04a4d598d62 0x116c6b58b6d012b 0x2e642428d1c9ae7 0x35b463088909a3b)))) (q (q (q (w 0x224622d87850cfa 0x31e2630c27113ad 0x23a60b382e911d2 0x37411184670821) (w 0x1af469186c48447 0x2f4613b8bd098f3 0x1afa6d0c8030d71 0x2e1a6d9c6b918f6)) (q (w 0x36f63648bcb04ee 0x1b1463c86c71b66 0x89c4c086e298f3 0x2d365a689889303) (w 0x1af4102c0c9040a 0x375434f4db388de 0x1b3c35c86bb1b66 0x1b1435f8c791bb6))) (q (q (w 0x111e223849a9b67 0x194468f4dd9872e 0x16644154d1f939e 0x6d426084bd062e) (w 0x7343e7829b0a3e 0xe44218827113ae 0x273c6ec8499092e 0x1b8c4528893023a)) (q (w 0x9c62b684030b92 0x311424c83911a3d 0x11bc449811d08de 0x36cc35d82710d9e) (w 0x347a138cc791bb6 0x47462284991436 0x1b5438c846f1126 0x1b146d98c7904e2))))))) (q (q (q (q (q (q (w 0x13c30442718d8e 0x35c6bb833d140e 0x126462289cf01ee 0x143445c404f88de) (w 0x1af206bc13d0eee 0x1a7a18bc6cf1a46 0x81434f44c1822e 0x1aea102c1170d76)) (q (w 0x11bc24b84311a12 0x1ae4401846f040a 0x1b1436383170d7a 0x26d452e854c840b) (w 0x2f2c31586c90ce6 0xa6c13b827903ea 0x15b463081cd052e 0x328c364451f8d9e))) (q (q (w 0x10c424b8467162a 0x1b3c2de811d0a3e 0x8146d086b90d76 0xdc45e082f48a3f) (w 0x94c41584dd03ae 0x3843ae85ef1112 0xbd623787fb04fe 0x9c428f856d062a)) (q (w 0x81636286c7040a 0x1b5413382e90c39 0x1b7415682cd1b32 0x9bc13681c1196e) (w 0x1f1c2d085a30b7e 0x35a2138c5231586 0x89c4f883dd0506 0x1dde0c984988a3f)))) (q (q (q (w 0x2b0c2d7851f0bd9 0x18723fdc31708de 0xab42c686e712d6 0x359c65b8a3f09fa) (w 0x148c136826f0382 0x17042d185a10f8e 0xecc6cc461d9586 0x32410783ff0b1a)) (q (w 0x45c08d86a50d16 0x13f450c868a9057 0xe3c2c68587041e 0x1b94630882b0932) (w 0x17a429d87fb0c3a 0x2b0c2d185af0b7e 0x83e18b846f0a46 0x8dc4f884930c35))) (q (q (w 0x8de11383dd0a3e 0x1632133c2671afd 0x16bc2f4853b1aba 0x99e29182671222) (w 0x5605481c50029 0x12541c782670d79 0xc5c237820f0862 0x1eda054c2050d72)) (q (w 0x16bc201878d114a 0x1d440c18c92838b 0xba41908c39121a 0x83e20187490e32) (w 0xa6c1c781ed0b19 0xecc34342678932 0xc5c2958272862f 0x17a429d8267024a))))) (q (q (q (q (w 0x36640e2820f08de 0x7045be82ad059a 0x12d42b685c9046a 0x16bc29187890522) (w 0x1f1c56185bf0b82 0x258c12083fe824b 0x7b40fd8c568383 0x7046cc855b0536)) (q (w 0x1e3437b8c61023a 0x148c25a856d0b92 0x2b0c2df85a30f12 0x47413341c58f8e) (w 0x71423785e90a76 0x148c56185af024a 0xd142ab86ce824b 0x126c0f6838f0b1a))) (q (q (w 0x115c291811d0536 0x716092843108be 0x10c40e2846f1a15 0x1b1410280a9024a) (w 0x49623782368153 0x1af20e2c6630d75 0x83e6c9820584da 0x8de38088030dc9)) (q (w 0x1bda120c1270fb1 0x1e143a18803133e 0x4442de8bee84cf 0x712139c4970d9e) (w 0x100c61c87b30a1a 0x99c22f843104e6 0x4444c441c58d72 0xc446e04273892e)))) (q (q (q (w 0x1ecc29a81c30356 0x1ae413381c508be 0x7145a684031872 0x71635e86b904ce) (w 0x99e107899f1b25 0x4f41a48ae50de5 0xc463ae84bd0976 0xc4439f839b15c9)) (q (w 0x176428685350366 0x1fb43ae85af0b26 0x12544e6846f0bda 0x1a12188c46f092e) (w 0x9cc18843178236 0x1ae4133843108be 0x2a410781c508de 0x36a414d41c58d7a))) (q (q (w 0x1d32133c0a9038a 0x9ce39f86f301ae 0x7160e2811d04cd 0x3552133c0a90d95) (w 0x1af40e2820f0806 0x49435d420f8d9e 0x195a188c26d0d72 0xc4410743b38b5e)) (q (w 0x16543a843118d7a 0x31cc6ef44939196 0x1a6457a81948977 0x16bc2f682770482) (w 0x126421885db0b46 0x27fc38a451f892e 0xc54027452b8d66 0x11bc24c8a1b0a56)))))) (q (q (q (q (q (w 0x1ae4237851f0d66 0x2a40e2820f0622 0x2bd4120868c809f 0x4c2120c5db0b46) (w 0x90419d82a31342 0x16bc2e085ed04ee 0x125c42684310bb6 0x11bc0e2804f159e)) (q (w 0x1ae2027c311041e 0x373c35d4125824a 0xd12092c1250222 0x90600581c582ee) (w 0x1302188c16719dd 0x1af4027820f024a 0x13c4df86b8809f 0x1b14027811d04ce))) (q (q (w 0x232c1d9893a809f 0x83e6448c2a824b 0xa6c14b81f91a21 0x99e1cd844683f3) (w 0x1aea19dc0c90d75 0x2bbc07843b398ea 0xbbc3c14447942a 0x1244027451f8a7e)) (q (w 0x134c258850a8a57 0x143409a859389a2 0x24b42be818f055a 0x186e18a81ff00b6) (w 0x10de2348437092d 0x302230ec75d0ea1 0x5ac2cc83db15b2 0x364a32bc90d0ea2)))) (q (q (q (w 0x198e29584910322 0xaac15481e912a9 0x86403e81270156 0x1af46de86ce8d17) (w 0x15b433183910cae 0x25ea32bc499188a 0x20c2818c6d0ef2 0x1de635d86bf18c2)) (q (w 0x10c429586570ebe 0x47435e4657892e 0x195e33186570f1b 0x152a3ecc6630f19) (w 0x1d4462f816f1bc2 0x17bc3ae80e103ae 0x1af413f88171932 0x15b4331852b02fe))) (q (q (w 0xbd435e40e18cae 0x15b4331865701c2 0x5be33186bc81c3 0xe5417ac65103f1) (w 0x311424c84370d96 0x3863ec80e102de 0xcda0c8c1910d75 0x10de16680830a02)) (q (w 0x152e1e881910dc9 0xe3c1bf8c1b07a9 0x13fc10d8b5b0b12 0x37c30143d58a46) (w 0x5ac6628ad881bf 0x1b244828c0b095a 0x30e436385bd162a 0x11b423784670806))))) (q (q (q (q (w 0x180e070856d08d2 0x1b2c32bcdd905e9 0x11a40b786030cc7 0x2142301c0e108da) (w 0x1f6629187890862 0x13fc1ea86bd1872 0x180c070852b0806 0xc7400882c487ab)) (q (w 0x309c12b47fb8646 0x27043fd840905d2 0x319431886430ce6 0xe74234846d08de) (w 0x12c427a84ea8c87 0xba412b86c902be 0xd3c18e82e10812 0x1b2c321839d0936))) (q (q (w 0xf5401885c9096a 0x14ac0708603044e 0x152c3ec86f687ab 0x152e24884ff07a2) (w 0x6442a586630d79 0x14ac248860307aa 0x384234846d08de 0x47456b86bc87ab)) (q (w 0xf54088852b0a97 0x152e088854a87ab 0xf5607083d5186d 0x320a301c5a71059) (w 0x1aec04185030192 0xbd2321c2910d7e 0x14ac32186cb04ce 0x384234846d08ce)))) (q (q (q (w 0x152c3af816f07aa 0x3842018c390a56 0x5be174822281c3 0x2e9a070c0e11b81) (w 0x101426f42678a02 0x140440843d58b32 0x137e6dd8344880b 0xdec1a2860313d1)) (q (w 0x20c21b8dbb0666 0x8246c1452b859a 0x2cc066454b98c2 0x8ac06d81448167) (w 0x8e40788625047a 0x5143de80f6828b 0x352c6d587e2828b 0x200c351422b9b5e))) (q (q (w 0x8ac301c6a10d5e 0x18966a586bc8457 0x1894321c9830d49 0x198e07080a90456) (w 0x30841068ddb10ad 0x1ef633180a908b6 0x8de3de82370da5 0x1f4c1068bf50129)) (q (w 0x25d437c409588b6 0x318404a86d30e06 0x2a422d8663046e 0x1ccc40186ec812b) (w 0x26043a142378db2 0x1bbc63d86e68cc7 0x1aba376c6d10de2 0x1c42377c6a11006)))))))))) (q (q (q (q (q (w 0x205e36a87bd9006 0x3741118b750cc5 0x1cf2331c6dd05d2 0x1bbc33188031b92) (w 0x8dc37688171b62 0x444423423781c2 0x30fc6d783af0ab6 0x1ac463d86ae8ab7)) (q (w 0x2d52331c6a70d42 0x198c33286ed84fe 0x318411b804f0ab6 0x25411b804f08b6) (w 0x8de06e8de2812b 0x8ae07080a90456 0x8342df8d25091d 0x318435e87d30f26))) (q (q (w 0x2a422d8b0f0456 0x16b2054c0950806 0x163c2e98ba907ea 0x8fc42283c115f2) (w 0x1f0c088899f1376 0x2a4211804f08b6 0x2562598403012a 0x190a054c625009d)) (q (w 0x142411580a9046e 0x2a8a054c04f012a 0x444076822b956a 0x8ac55a8b6a846f) (w 0x116c3e181110522 0x25428480a90846 0x23a437c4095809e 0x36bc3f18d590da6)))) (q (q (q (w 0x2bd407080ed1a96 0x116c29185d70b46 0x2a602780951afa 0x1a9c6ac88e90d41) (w 0x2bd40548d7d0d46 0x25429185d70b46 0x1b4a054c04f08b6 0x25d4364422b84e2)) (q (w 0x2a411586bf047f 0x148c2eb85a315ea 0x2a6027809508b6 0x1c0c37c89750d49) (w 0x2a413687870da6 0x175c2d18af515ee 0x13c22d80950a46 0x377469f84a48153))) (q (q (w 0x2d943db81ed08ce 0x16bc13f82970222 0x116c29185d70b7e 0x2a402780951afa) (w 0x7b40888ddc8457 0x9c613f8b65052e 0x36621fac2e910b5 0x8ac3c581c104e2)) (q (w 0x175c2d185bf0152 0x148c027845b15ee 0x384362404f812a 0x20843048cfa812b) (w 0x241466082b9154e 0x2a61a484ad097e 0x3d416280db1401 0xd240548115142a))))) (q (q (q (q (w 0x17460183f51412 0x27cc44340db85d2 0x70625284ab071e 0x1b9469980d70e11) (w 0x1bca115c7050e02 0x200c3a1427196ce 0x34cc36344238dee 0x8ac33a82710846)) (q (w 0x1ef4373422b88b6 0x1cf2115c22b04e3 0x13c11586f11006 0x2e5a115c6b9012a) (w 0xc743a882ad07a6 0x12a4251838f08ce 0x108e174845b0256 0x7022adcd1712d1))) (q (q (w 0x14f42338c091a0a 0x108c35983090926 0x7062ad845b01c2 0x15dc1a2850d1af5) (w 0x33e4254838f16da 0x1c54353853d0256 0x156c22d81c10e32 0xcf469685b88383)) (q (w 0x302427284ab02d2 0x2824156834906f2 0x2fb417483f51806 0xc2436586bf0a7a) (w 0x7062ad81c101da 0x1e1433e852f12dd 0x124a184c45b1732 0x70435e43799b5a)))) (q (q (q (w 0x13c285822b0d92 0xa9a0e0c6b9012a 0x7b44a08277025a 0x1e5429e893b0bd6) (w 0x27fc0888d428457 0x4b46c642a784da 0x24ec2f5894b04ee 0x8ac15387190a7a)) (q (w 0x1e4c2e486cb0d72 0x9b457b850d0b5e 0x116c3e985a30f0e 0x8ae02780950382) (w 0x1b743898c770d61 0x1f4c2d187870456 0x1af40e0809508b6 0x1b446d086da8383))) (w 0x4a449e829a8457 0x116c6b984a90222 0x54f 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,216055242866692),(10,62871669742819887916654734),(24,712789),(26,572024230469156911),(34,8191322753158112985223),(36,22541666271239),(39,9335137995265362165847),(48,906210496653181138926179983422),(49,42041723991981112383887123901597073495),(58,923348437818286213),(69,8412530502476195242009),(74,139103255044183),(81,58337533764408135539343493),(82,7674732831760427630725),(83,140203706269907),(84,172880558255021266250353688692857738772488),(89,810733155279609988),(94,968373436022988947),(107,9408979009250653544489),(109,314467903028453477856324165657),(111,218258896773124),(112,139102515896407),(127,5172640919135016266128037105705113),(135,68726255394893),(146,76472675230037009498882096),(155,29140413947945),(159,454917444138770437),(162,30226355516597670351470617),(163,88255274414892394825711620),(165,76473819441643716538441897),(172,851279296895164548),(183,1148474535667376153),(187,1040455772629491847),(192,76774168810667520975085650),(195,76473450488747290592059524),(200,8265100717856723771444),(201,9664471073),(202,1080973868241920017),(203,123709823770784),(211,8892371098750475092164),(212,4648867771589467684908),(221,77077322904563873509220500),(224,76473044552275884761604160),(226,8523413695430057648263),(228,15905980557),(249,572019282331312175),(252,222108932644896),(258,139100905971776),(263,4685972942112170385430),(273,1148474535667351577),(276,238716071971201030),(277,125356406538280),(283,42041723991981112383770017116609257537),(287,1035875747950305305),(288,69823804992963032254660740),(294,549493036112404519),(301,53881573171238),(307,9335083936124767641736),(312,1026930678283436073),(313,626470203840285485343519408169),(317,1819524072808636460),(323,1135030266232520901),(339,5132043909859803312034320472350761),(347,27203967239142594794635270),(350,574473998380395573308752715798),(351,572019281996046398),(352,11953868506667541897220),(353,9335097462319430082761),(357,1040453574142902404),(366,5132014198391723335806587216666777),(378,4169369527510876299296),(381,8560329696078257004680),(388,77078356084381930942365849),(392,572019281996005417),(395,684626314707345432),(396,37936372719621),(403,954878033323925636),(412,9298167939327208341652),(413,117108257234996),(414,224306412503116),(426,631425893486010170043717460149),(434,1148538315932745878),(441,38387453479846891496267846),(443,1085473625820594345),(444,4564086900685009994926763893399616),(473,959370085461598260),(476,77078319244940828349309135),(481,8560302670631463428232),(487,1080987069898621072),(488,9335137994713458876569),(490,495452590235639891),(494,6308945939),(506,3800421132488487018521),(514,8449626716386238996644),(528,1148524019999645856),(530,69826370846779),(537,53332421550148),(539,8449568166842304110745),(541,418877101442646084),(543,436895898468458528),(547,1842020079102066713),(573,1148557009375469775),(599,628950009975867557095984758808),(603,454917993894920229),(605,959374485387387033),(607,463926292795170823),(608,10201341985),(611,9408852905719624155286),(620,499956190131241010),(623,1139527817539190980),(655,508963389520404559),(661,76473118411316922678583449),(665,8449626711987856973988),(677,626470506219363903182126620841),(679,38085258954455229361668140),(685,631425893043256778279928266839),(688,631425893449085147902411022489),(697,68726054076475),(700,62129655373872),(705,1148557009375207605),(713,72544257071514820376068260),(733,76775645027646455489609894),(739,1017933926738911410),(766,21761550277852453192908804),(767,53332622876704),(768,213858904293420),(769,1026919682362507288),(770,106115489980583),(771,222652312633348),(772,224851335888900),(773,486444291267928132),(774,123705863905296),(775,2400521),(776,9335065931073784979616),(777,56631425687559),(779,3252503),(780,3350807),(781,594280436058770428981498159121),(782,4685936917166730846270),(783,17531343052985563626119172),(784,508966136890007593),(785,3350821),(786,9335137992516582973504),(787,3252519),(788,8855450553817697361982),(789,216057927548972),(790,213861052039244),(791,217707194990636),(792,216060075294796),(793,222105241501740),(794,224854020571180),(795,167679415926828),(797,8389361723),(798,1139543211574468808),(800,9408974517205159870566),(802,3318085),(805,9335137994716411928752),(806,3318087),(808,222657145061452),(809,62129655373895),(810,217709342736460),(811,34155733477830426154770464),(812,3318097),(813,9408979020801700700329),(814,68725181653069),(815,3318111),(817,69521647243951083753234456),(819,140202833862860),(820,9335065928324669931654),(822,8892362091552025682056),(823,33853944789827131569438764),(826,77078356079878331315003560),(827,8892402627798036652237),(829,631425893449098665298832564377),(831,631425893449085147902411022423),(832,9335133490567028842644),(833,1148555906575147156),(837,9334989356133740912785),(842,8412363878087015538769),(880,4543769844176793034921651578470536),(886,8523358233),(890,1148539957682946089),(936,463922444504809545),(937,1148540514956067020),(938,69827377741886),(939,8892375605650314879142),(940,563009333223923780),(941,140200686117036),(942,69825297276990),(943,53),(944,1148536116574019782),(945,56629546762262),(946,463922444504735766),(947,5838733337),(948,572024230469492798),(949,959376683940782227),(950,12483518613),(951,69826370846742),(952,51682885287958),(953,1139540462862508180),(954,4161183766),(955,79171347529808),(956,626470505776560952578566324276),(957,8523849820),(958,1013428127551529110),(959,959382182841196677),(960,679989),(961,60480052568134),(963,990909030104211609),(964,1148557009375502556),(966,12885696545),(967,192970331111500),(968,106113677860960),(969,1148557007965921461),(971,62126769430560),(972,123705863905344),(973,1148555360108077246),(974,454910297179234340),(975,8707894651363880632489),(976,8560329705974398525606),(977,1040449724912705683),(978,69827377872990),(979,434212),(980,572017632124526614),(981,968384434159108228),(982,6510256196),(983,990909030104408265),(984,69827377872958),(985,140204713017532),(986,999917328869359641),(988,3172948079714691497988),(989,106115355779241),(991,990909029768831124),(992,9335065917328211648672),(994,7379386762146062336052),(995,1139543212245614780),(996,9371635122109512581172),(997,8855126288044705611828),(998,9335065917328211706009),(999,3320765255823988736044),(1000,117110606307475),(1001,1139548159443738805),(1002,990910129817165977),(1003,9408978994412616229012),(1004,631425893486010170035998826528),(1005,1044947826982305928),(1006,7933045790086737297440),(1007,105015844151461),(1008,9297843613625530097688),(1010,7895931627206777421888),(1011,8892375584755768656008),(1012,56631627382820),(1013,8302003219252859027591),(1014,69825498669118),(1015,9335137999664684245200),(1016,1139534415481462938),(1017,1139534415682732237),(1018,572019281996005438),(1019,1040442026653720711),(1020,572019281996062790),(1021,97926681115946059326627910),(1022,118207768879236),(1023,8892235973167320187033),(1024,8523849825),(1025,6778429481),(1026,68727060865116),(1027,1017935026519163058),(1028,10805059632),(1029,70125114011524982825549849),(1030,905311496300576913),(1031,69823350849574),(1032,8560320698775009566884),(1033,201766424133708),(1034,33854018585810625662386222),(1036,69825297129510),(1037,140204713033950),(1038,900803498021822473),(1039,3320765255821304053764),(1041,76171182117838041390874820),(1042,139100905971886),(1043,1139534415615606988),(1044,563012083076866084),(1046,9335097462319832735945),(1047,9335097462319832735908),(1048,4161183782),(1049,69827377856604),(1050,1139534965237235890),(1051,6510256210),(1052,8412616123095850721344),(1053,4169401060404647960601),(1054,1085498367650955437),(1055,76171219038349435975893196),(1056,140204578291884),(1057,68727664943149),(1060,4686036011753440526385),(1061,83015275585544),(1063,454914145604223049),(1065,50583239565348),(1066,76171219038349435975631020),(1068,436896995362414609),(1069,328801260268757017),(1070,8412616116498780954676),(1071,1148541613930782880),(1072,10133700633),(1073,563017029805252677),(1074,5132046388762417671152144211083433),(1075,477901680581208801499799199793),(1076,508960089106333704),(1077,549710364953654599420469387289),(1078,1007669),(1079,8389361717),(1080,508960089106333764),(1081,60480052248614),(1082,68726725288021),(1083,4612194984565687418948),(1084,106115557138606),(1085,8389361747),(1086,68725651447876),(1087,454910296977907782),(1088,9194176537),(1089,99517749108884),(1090,900799097895395409),(1092,69825297104947),(1093,68725987065881),(1094,122602056810528),(1095,17593863831559),(1096,631425893449107672498087395508),(1098,40134322102277),(1099,3557081110),(1100,47833453740054),(1101,8560320698775009263749),(1102,47833453846550),(1103,563017031214735452),(1104,8389361715),(1105,109953914503193),(1107,77077913330981370791895209),(1108,122060220833942),(1109,4649007398023202455628),(1110,905316444572688532),(1111,79169199611936),(1112,131947905556553),(1113,118211795779732),(1114,4362469401),(1115,10805059646),(1117,117108257235078),(1118,1139531664957284500),(1119,1085498367650930864),(1120,328789163828887577),(1121,495452589698629654),(1122,869299193835159697),(1123,1148524020469334161),(1124,139100369068205),(1125,572024230469492830),(1126,8389304402),(1127,72544367589844176610787472),(1128,1013428127752904902),(1129,1040455223679312073),(1130,55531042054180),(1131,56628405936150),(1132,3557138473),(1133,2761029),(1134,8389607509),(1135,8523849813),(1136,1026924081684324520),(1137,76170628670473785577177292),(1138,9408965510005369086171),(1139,38387490413869084560539692),(1141,91819959591047),(1142,1148550409084117152),(1143,67627347927110),(1144,1013430876196380832),(1145,1139534414541824160),(1146,1085491220154278048),(1147,1085491219684516000),(1148,68727664943205),(1149,1071983720074371111),(1150,1040455769877504071),(1151,563012082606833700),(1152,869299193432563872),(1153,8449514115399096279176),(1154,463926292795432998),(1155,6912925703),(1156,14832099453),(1157,103366240837765),(1159,105014636109975),(1160,1139548160853319868),(1161,463918595878494230),(1162,1044962122310688903),(1163,1139516820744831124),(1164,959382182505652377),(1165,572025879736934494),(1166,124807187701924),(1167,124806717800596),(1168,968391031027835033),(1169,1148555356685082799),(1170,1139534414541717664),(1171,8892402626148500578480),(1172,1013430327111630998),(1173,1148541614467629206),(1175,508966136420106257),(1176,495452589698654246),(1177,1031423832416747653),(1178,8560329696077853819015),(1179,1148541614467727510),(1180,14362534021),(1183,56631627399206),(1185,1148550412104114353),(1186,7859218307238809895077),(1187,959377233696587923),(1188,8855391997672062066729),(1189,8855337954475728314409),(1190,62127776063527),(1191,8855337958878606925848),(1192,1139534415078768788),(1193,123709822853153),(1194,139101174472878),(1195,1071984270167023814),(1196,959382179284066437),(1197,1148550411030372524),(1198,140204511576127),(1199,140202631716886),(1200,1085473625216491680),(1202,9335083946570933510313),(1203,963869838073323654),(1206,1148557008100131002),(1208,8855473082259450224692),(1209,508942496181780497),(1210,463918595274252313),(1211,1085491220154384591),(1212,1148550411231920335),(1214,77078356133923176916361426),(1215,508929300297359377),(1218,7047444454062500708488),(1219,103366241173637),(1221,14315051745353585434628),(1222,563009333827960868),(1223,3136320334185749331972),(1224,508960089106317320),(1225,508960089911697440),(1226,1080994217999302821),(1227,25994783138088232987705348),(1228,1080994217999442085),(1229,968389381894357087),(1230,140204712902846),(1231,9335079442970970595496),(1232,106115355779217),(1233,218254736023556),(1234,572019281996062761),(1235,33854018585804027250196524),(1236,1837530776884428881),(1237,563012082607079492),(1238,563003285440167968),(1239,981902929958609095),(1240,138003139313814),(1241,69827377897573),(1242,60480052568105),(1243,563012082607071317),(1244,454917444675936324),(1246,1044945627757215825),(1247,62126769381408),(1249,1148550411634589886),(1250,2147688467),(1251,5838979091),(1252,4160954387),(1253,10805764121),(1255,69825498669088),(1256,1080994217999442092),(1257,5570543638),(1258,14831755346),(1260,314470622262839742549553627152),(1261,117110136283270),(1262,508967237542551600),(1263,56631426072617),(1264,7674777890300112208007),(1265,65894131933376791251583111),(1266,1148557009979285692),(1267,1148536116574019785),(1269,990909030104211589),(1270,1071983720276877513),(1271,490934695480574020),(1274,53332018855968),(1275,9408965508355497402540),(1276,9408924972110828986569),(1277,1148549312122929356),(1278,328785314934104086),(1279,40134926139417),(1281,508963389318750249),(1282,69827176046639),(1283,33853243727977340482420752),(1284,360328107062009881),(1285,22542136057873),(1286,37480832969667857997201445),(1287,4362559520),(1288,13429788191944442880044),(1289,33852284393686771224117264),(1290,22542136057861),(1291,1040453574143418569),(1294,572024780225306694),(1295,572013782223036457),(1296,3288719382),(1297,59380540940324),(1298,68726255427661),(1299,309518863138783445221504286736),(1300,1148557009375469789),(1301,5152358509531364595704641019715737),(1302,68727664844845),(1303,12818202662),(1304,9408924972660920287408),(1305,59380540940356),(1306,14610393316863263711264),(1307,68726725320772),(1308,8389361755),(1309,108312969494662),(1310,22542136057863),(1311,132504104681649),(1312,68725651152941),(1313,9408924972110828871846),(1314,1040449725718405270),(1315,8191322758106854899847),(1316,9408924972660920205478),(1317,118207567093831),(1318,3557105669),(1319,1819489987478298665),(1320,1148548762098712766),(1321,999917329072046230),(1322,50583642480708),(1323,1139540462862303419),(1324,56627600588808),(1325,4161232918),(1326,56631627472937),(1327,9408924972109419585729),(1328,8191322725117210673190),(1329,8560329699926614810760),(1330,8412674679794329354372),(1331,1026937826452086931),(1332,1139543212245352635),(1333,9335178533707510620334),(1334,999917328870342802),(1335,108311089848390),(1336,68725987065888),(1337,1824027674583752780),(1338,1783495277937418316),(1339,1148550411634647238),(1340,9408965499558397796542),(1341,436900845800595473),(1342,138000857333908),(1343,999917328869679127),(1344,4612194980717128228932),(1345,968391031363379333),(1346,70126110207819738898301060),(1347,8560329705973257404550),(1348,8892375589155761168519),(1349,10256777048638680662034),(1350,1044949476249747589),(1351,959382182505652371),(1352,56628070391844),(1353,9408965509455546138830),(1354,9408979020254428250318),(1355,7674750867053080666247),(1356,999917328064299046),(1357,1148557009375371469),(1358,436892599463739424),(1359,16845348956),(1360,563005485335814217),(1362,56628204453895),(1363,56631426162767),(1364,140202431144134),(1365,88255311515560969450618884),(1366,1076486768202145926),(1367,1013431426489106636),(1368,33853944789819433645621292),(1369,53332622876737),(1370,8523358240),(1371,1013431975842226336),(1372,1035950524204638342),(1373,905307647540011140),(1374,9335137994714801275044),(1375,905323041642455173),(1376,1139534415078654100),(1377,1139548160853319900),(1378,55531511914569),(1379,68727060865092),(1380,1148550411634352305),(1381,454910296508121096),(1382,69521536631063728872407177),(1383,508960090515644448),(1384,815239503753126021),(1385,4612194980717127925777),(1386,508963389319012425),(1387,1148557006153785504),(1389,60480052568111),(1390,87971199090823),(1391,35737148137504),(1392,68725651382341),(1393,88517196365916),(1395,8892375604550803300525),(1396,1085497268072390820),(1397,118211795796118),(1398,40136536825881),(1399,1842020078028251140),(1400,68726725247027),(1401,454917444139032612),(1402,1031445275242807497),(1404,8892393620598513279152),(1405,563000535318634528),(1406,1085491220154228896),(1407,6376087637),(1408,47834259308569),(1409,1126026915805282482),(1410,120960574963845),(1411,53332488618009),(1412,887312492832915590),(1413,6509764630),(1414,1148550411030347951),(1415,1085491220154384585),(1416,8892371099301371805897),(1417,9408884439714182586569),(1418,1148555360108077278),(1419,1085491219885859020),(1420,1148548761964372158),(1421,1148550411231813822),(1422,70126147096801536703266948),(1423,905316444102901908),(1424,1031427680908943508),(1425,76473007690320082902622356),(1426,1031441426750709908),(1427,1148557008569901247),(1428,574468863618817452035002777672),(1429,8707908163812835532964),(1430,1013431975841890449),(1431,118211594543254),(1432,9371954915622180765846),(1433,117112082899092),(1434,1148544913002610895),(1435,69827377741889),(1436,1013427027905642644),(1437,122060220809351),(1438,999917328669024391),(1439,9335137996365948010660),(1440,118211594215559),(1441,123709822853201),(1442,40133852315665),(1443,122060220457095),(1444,1139528917520589001),(1445,8560329651539981877273),(1447,8560329692229227577479),(1448,138003609215111),(1449,1013431976714576025),(1450,4362584089),(1451,8449622213886123122823),(1452,572025879736934462),(1454,8449599694788474871961),(1455,4362469393),(1456,8892402629995650343087),(1457,1031441426146336915),(1458,8523358256),(1460,140201759989950),(1462,139102516814029),(1463,7674750867053080682629),(1464,8781695141207319584934),(1465,69823350849558),(1467,508967235931873297),(1468,1135039063399170237),(1469,122060489285767),(1471,9408924972659309617328),(1472,8892362086054467592393),(1473,1148541613930717359),(1474,1049465172316979241),(1475,6510092350),(1476,64987400661665223802036359),(1477,69521425950599287018160262),(1478,122060220211335),(1479,122060489285782),(1480,9335137994715606622356),(1481,8892375602350102446216),(1482,905311496300576903),(1484,1148557009039925461),(1485,959366238378950809),(1486,1144037465621381325),(1487,11878801470),(1488,70126110207819738898407560),(1489,71637415128354257066598598),(1490,1144046262788145329),(1492,72241878047169870420320452),(1493,4685878361574743728172),(1494,5839003673),(1495,83569393803297),(1496,68725986992196),(1497,123709689569481),(1498,1139548159443722414),(1499,792726454291046533),(1500,1013427028241260745),(1501,139105066926284),(1502,68725987065921),(1503,4362280982),(1505,9335065929424987136153),(1506,116010624778388),(1507,9408979010356273127603),(1508,1031442526463664276),(1509,1148557009375518910),(1510,62128917061649),(1511,490936345016475718),(1512,140195182403647),(1513,70126147164364328548991125),(1514,1130525566690705558),(1515,77077802650529023699435670),(1516,1148524020670898357),(1517,7859218298442515480729),(1518,7859218305040390627481),(1519,1031430430090764457),(1520,1677860872),(1521,6235720156976914792583),(1522,8449599694789079015572),(1523,8560329705973458739335),(1524,8560320698774741164228),(1525,1148557009375207613),(1526,69826371084375),(1528,761196308224704645),(1529,954875284611965093),(1530,9335137996365679403184),(1531,1085491220153835665),(1532,1139534415213011092),(1533,140202632265851),(1534,139101979844796),(1535,995412079304810661),(1536,47833453633555),(1537,463918595274121235),(1538,6912614447),(1539,1085493418036633764),(1540,495452590436966473),(1541,495452590638293065),(1542,544757998046121431976292982854),(1543,5838675976),(1544,1139534415615705294),(1545,139103322218702),(1546,1080987616432824385),(1547,116560313360519),(1548,4649011904371877331020),(1550,508962288800735305),(1551,990909030104211590),(1553,5838782483),(1554,563017029335531597),(1556,968373436425642131),(1557,51682885287961),(1558,1013416029299310728),(1559,53332488618001),(1560,68725986893841),(1561,8818336396986193051784),(1562,344405802942309272648766425520335762735191),(1564,139652338819167),(1565,17046675548),(1566,1080917243191697440),(1567,626470505961028413659781963929),(1568,1085497268072390852),(1569,123709689569425),(1571,1008928926910300366),(1572,252554881284243369806314651652),(1573,1144037465621504206),(1574,222105711222816),(1575,436896997912944708),(1576,60480052051990),(1577,60480052076566),(1578,9335115473968623616188),(1580,1013430876397641881),(1581,572024230469533775),(1582,55531042127945),(1585,8560329705974398238855),(1587,626466878298031264889001279512),(1588,8389304373),(1589,9335065917328211648665),(1590,990909029500002437),(1591,47832916992025),(1592,1148550411634647206),(1595,47833655091225),(1598,56629010014249),(1599,56628070391816),(1600,87971199082632),(1602,53332018855953),(1603,37783101318059662709833774),(1605,626466879183569567022136361092),(1606,391851653038546966),(1607,47833453740057),(1608,1148557007965921332),(1610,108312298430598),(1611,28715308994614063085436932),(1612,69825297104934),(1613,47833453936665),(1614,1139534415213011140),(1615,1139534415213011077),(1616,572013783363887145),(1618,436884902143983641),(1619,68726725238869),(1620,122604069830694),(1621,56629009915926),(1622,38085295888475773427105836),(1623,1035941177416278183),(1624,8523849836),(1625,1351733),(1626,2140029502324100751364),(1628,563005485268770889),(1629,4161232934),(1630,30226244885681618611650564),(1631,68725584339012),(1633,436891499951816712),(1635,69826370871355),(1636,360328106927792153),(1637,283753167957860360),(1638,17531121683047830522052612),(1639,62126769553449),(1640,10847144917140509089798),(1641,68726725271643),(1642,15053106176229332729888),(1643,8389492795),(1644,8254824484),(1645,62126769553453),(1646,508967236401504301),(1647,62129789599789),(1648,53330676531225),(1649,60480052314153),(1650,30829748429675369062522886),(1651,563017031214809165),(1652,52232104517700),(1653,572019281995808830),(1654,67627347927078),(1656,53332488618049),(1657,56631426015279),(1658,6510256181),(1659,42208120934838832416538832562538487833),(1660,1013430876330533017),(1662,62128782958640),(1663,38085775490320789081276492),(1664,4362412049),(1665,572025878461669447),(1666,106113677393944),(1667,8389353557),(1668,9335079442971306139816),(1670,4612176966318283071541),(1671,2662693),(1672,222105711403052),(1673,29017724957491957525372972),(1674,9408979010355534790804),(1675,9408979012006950068417),(1676,12483657775),(1677,572013782290120726),(1678,77078356084381931613667541),(1680,1013431976714690761),(1683,810731505945059460),(1684,596741507091464576815783280772),(1685,4888630234908097343743416488960169),(1687,62129319985199),(1688,1008928926910283980),(1689,4685981958111746515017),(1690,126455716831366),(1691,97314363261008),(1692,37782363340203724858834988),(1693,1085491220020043936),(1694,8892393620597171101872),(1695,1085491219885859022),(1696,132506252427473),(1697,1139531664957341856),(1698,9408979025751919280321),(1699,140204712779966),(1700,53329065615377),(1701,9335137992516583301273),(1702,4706083592785844875715963922743428),(1703,8560320698774204096645),(1704,9335137994714801250492),(1705,1148557008704118973),(1707,2751668241),(1709,10804731926),(1710,9335137994714264338609),(1711,40134322102289),(1712,626470505961028413659245084798),(1713,8892393620597372477615),(1714,6510092336),(1717,9335178533160573698257),(1718,864796144500637868),(1719,1139536062601142440),(1720,77078356133924274213200046),(1722,76472970819338938034225305),(1724,9335133490566693347532),(1727,139103053717710),(1728,1148557008704340161),(1730,990909029164556421),(1731,8560320698775479427205),(1732,1736791),(1733,1040457422299799716),(1735,10805239833),(1736,109960826716185),(1737,180),(1738,119860794851527),(1739,8855450557666525651009),(1740,1031444175731146949),(1741,14315123807345938309124),(1742,34155881069802362142638084),(1743,123160269340877),(1745,51683154124822),(1746,69825095983126),(1747,626473226044154046478209785897),(1751,1139543211977121952),(1754,87971199090697),(1755,1013430877068820640),(1756,1139516820409344160),(1757,139102919499972),(1759,6510272537),(1761,15301255209),(1762,109960827248721),(1763,463922444504735785),(1765,139101174472756),(1766,17047216301),(1768,12886466733),(1769,1139543212245672124),(1770,53331213230105),(1771,1067474072261730452),(1772,53331481927712),(1775,959370086871089305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a8c69980d70d6d 0x116c15386af0d66 0x2a413940d784e2 0x4f435d40a98e7e) (w 0x4c3048647058a 0x7f40c6818f02d2 0xfd450483490152 0xc4174805d1806)) (q (w 0x13c11580d704e2 0x2a60e0809508b6 0x1b8c33d82230d41 0x1b7c36d82e91a66) (w 0x32434040d78daa 0xa6c0fe854c8447 0x2a9c0b186070cf2 0x12fc60589050572))) (q (q (w 0x28243638115095a 0xba406d8c0307ea 0x7f445a40db8062 0x198c06d87150457) (w 0x13c05480d70446 0x369a054c1c1012a 0x7f42de80d79012 0x369c5b68bba81b7)) (q (w 0x9c622d81970952 0x1ae434f86cb1b2e 0x5a409d8cbc84e7 0x7f4460818f0d76) (w 0xfd450483490d96 0xba460186b900ba 0x2a413984b50062 0x1afc02780950382)))) (q (q (q (w 0x16ac2648b9a84e7 0x1f2c3c387731582 0x8d422d80310d66 0x7f44048270854f) (w 0x191a138c6b9054e 0x285407a82c515de 0xfd45048349022a 0xba413886b900ba)) (q (w 0x9cc35f84b50062 0x70404a804f0152 0x7060638b1c8153 0x2242054c0a90d91) (w 0x19d435e42718cf6 0x4945a1857a84e7 0x269436741258a7a 0x25436586b904e6))) (q (q (w 0xcb2139c6c7009e 0x1b3a153c3370076 0x1b2c0fe80db024a 0x1ae4027827308b6) (w 0xc2435240db812a 0xd12139c55b024b 0xfd638486b719f2 0xe3c24f84670621)) (q (w 0xfd4188c53d0aee 0x175c286852f04e6 0x2bd42d182cd1b76 0xd12139c6cb08b6) (w 0xb346dd8d1d1a42 0x2bd42d185d70a5e 0x33dc38443f588b6 0x143436583f50622))))) (q (q (q (q (w 0x116c57a85a30bae 0x7f406b427384e6 0x116c57a85a30d96 0x1ae404a80db04e6) (w 0x1ada027c04f0152 0x13c36440a98f92 0x35e3c88108809f 0x36e04a86250d3d)) (q (w 0x116c67c85611455 0x36c04a84030d7a 0x363c3e040db8d3e 0x13c3af86bb04e7) (w 0x36e35e809501b6 0x9363b785e50499 0x18742f184070b3d 0x244a188c4ad1816))) (q (q (w 0x93c18843f593a6 0x1dba127c90507ea 0x307460c43118812 0x9443b2891307b6) (w 0x18c61f86ba8813 0x44414b829104fe 0xc543bc44239b5e 0x108e22d875f0846)) (q (w 0x1c6428f84091209 0x412204c27f0e9a 0xfd456080d314de 0xc438c80a905d2) (w 0x1fe418887f48927 0x93c38a853d0623 0x93e07084090926 0x1a72204c27f0d9d)))) (q (q (q (w 0x2f6c088812912e6 0xc42249c74d0dee 0x2f6a188c6f312e2 0x102424983110c52) (w 0x108c138875f049e 0x25406d8291009e 0x18c6b0424f8d8e 0x18e0318c3484e3)) (q (w 0x9c2127c24f0d3d 0x346c64d406380c6 0xd12138c0dd04fe 0x93a188c3ab076e) (w 0x51206dc0db175a 0x52c5614145822a 0x345c33f414b88b6 0x14aa092c125049f))) (q (q (w 0x94427244098a02 0xafc60444239186 0x49405484ae857f 0x4960a580e10062) (w 0x124e3798c6b0e09 0xde43738c6b0df1 0x116c3af81250926 0x36c20480950296)) (q (w 0x53c5e24125809e 0x2a605486f712a2 0x9fc365853d057d 0x53c5e28786857f) (w 0x2a415f86e70f8a 0x102409282910612 0x52c22d875f0062 0x2a602780db012a)))))) (q (q (q (q (q (w 0x49657a85a70809 0x1af2054c0a90d3d 0x1b3c127c14b049e 0x179c46142bf812a) (w 0xba406e8c6f0eca 0x54409242bf857e 0x3b412787191916 0x1b2a127c23508b6)) (q (w 0xf54126414b8296 0x14f421187a909b6 0x89c63782570296 0x25415f824f01ba) (w 0x230c2f384108297 0x1aea126c0dd1936 0x25422d86bd12ca 0x53c092414b8296))) (q (q (w 0x36c0a580a8824b 0x14c190414b809e 0x12d40a2424f8566 0x52c02780db02fe) (w 0x93c00141458152 0xdd423c8c190cc2 0x2c04461841107b6 0x300c17480dd120e)) (q (w 0x1aea15fc0e1049f 0x49435f4309829e 0x25422d82bf0d76 0x13c06d814504e2) (w 0x13e36480a90296 0x2d92031c06301fd 0x9fc5a540a983da 0x2542f0806281b7)))) (q (q (q (w 0x169c27d8be680c7 0x168c3e986bc81ff 0x2546c9845b0f0e 0x364c11b8dae824b) (w 0x364c1118125012a 0x26541244125812a 0x71441241458bba 0x1af20a2c1450cd2)) (q (w 0x2546c9845b1a12 0x71644a86068297 0x169c1f082c70289 0x254456085a30b56) (w 0x2eb434f414588b6 0x4960a581250447 0xb54005879915b9 0x32416e8a671582))) (q (q (w 0x52e0928d93012a 0x52c3528d050f81 0x4946c9809501c2 0x25413986bc81c3) (w 0x38607081251b26 0x52e27d83c10a95 0x25f41d48ba50fed 0x1bc07f84ed066a)) (q (w 0x32c005830302ea 0x3fe0a581450186 0x116c02780e109f6 0x3860928d93012a) (w 0x49434f80630d9d 0x2b72031c0e10522 0x2b0416a800b116e 0x25434f82dd14ce))))) (q (q (q (q (w 0x18c13f81251b26 0x32434f406381c2 0x2d52031cd9300c6 0x2eb4031414584ee) (w 0x116c07f406381c2 0x364c092806309f6 0x922031c095009e 0x2c8a070c5dd0992)) (q (w 0x2546c9845b040a 0x9040d840ff80c6 0x17042df852f0a62 0x12c413687d30bbe) (w 0x3fc06180cb0d7a 0x18c04a8d9308b6 0x5dc41240ff809e 0xb646cc80e10016))) (q (q (w 0x168c2d583e307c2 0x12c406487871582 0x13c031822308b6 0x13e04a80ff1b26) (w 0x2a02031c1850649 0x120c2094095856a 0x173a07fc5a301c3 0xf7c20941258882)) (q (w 0x5de2a989568297 0xfba0c2ca8d0015 0x3c0c442058f02 0x8de0b08ccc8447) (w 0xfe2120c50d0b99 0x1c5a0e0c4010382 0x1ce439187410cda 0x9ce1a8851c84e3)))) (q (q (q (w 0x13a4273804302f1 0xb560f18900857f 0x176c05c825f0215 0xd0c31e83ca8173) (w 0x2bd46b5410b8682 0x11542df810b0782 0xc4361410b87c2 0x1fc405c841484bf)) (q (w 0x11542df825f07ca 0x16fc05c8b8e85bb 0x1b0205cc7f108aa 0x127c25181290216) (w 0x1bf2085c2dd08aa 0x1db21a8c6fb009e 0x2544375842f04d2 0x11542df804f07c2))) (q (q (w 0x11542df85db0d82 0x10ba05cc2dd0172 0xf844a88b050166 0x42c05c82350d82) (w 0x2ce16e84550b7e 0x2e607a8a7f0645 0x1b0c085c04f0d81 0x1af408f868685bb)) (q (w 0xde623e80b2823f 0x104a085c0310215 0x120469043d585f2 0x3be02380ee880b) (w 0x10261bd83590689 0x17aa255c2b51465 0x1632257c53d19da 0x12041ea44bf870a))))))) (q (q (q (q (q (q (w 0x13262408ab687ab 0x136e20985a709dd 0x142e29e81ff0af5 0x2cb2298c4810689) (w 0x8841a2854b8902 0x24946a181dd08aa 0x9b44648d5d054a 0x4ac6c987cd1aea)) (q (w 0xef45db809083bb 0x25543458db9130a 0xaac154810904de 0x886095821900fa) (w 0x3ec18789290689 0x352c6948865182e 0xb540d781ab0f82 0x77410382a903d6))) (q (q (w 0x209c62c40fb8256 0x77411080fb0796 0x1ba442e831e81f7 0x13a427a875f0dce) (w 0x7ac16a87c10b42 0xe3c09582070552 0x105c56682e10bae 0x39464083e7008e)) (q (w 0x31645b6835901a2 0x7743e080fb08ba 0x1ff408140d18256 0x2fc2068c12b01a2) (w 0x81c16a80d1176e 0x2492068c1dd0256 0x3441a2812b12aa 0x34c3ba40d186f2)))) (q (q (q (w 0x1a2207dc2770832 0x3ec3738493125e 0xa9411087c10522 0x23dc0ee82ab03da) (w 0x129c1bd85d90a1a 0x98c06884810256 0x255415582a50f76 0x67207dc12b03ba)) (q (w 0x2fc4010820705aa 0x39400580fb00ee 0x129c1bd841901ce 0x4ac0ee80d10902) (w 0x13241bc861081a3 0x34609580d101f7 0x1a8a0d7c3790689 0x9b407881dd8ebe))) (q (q (w 0xcd416f84c30bb2 0x2d445c680d3065e 0x12043be845b0222 0x2ecc1a284050992) (w 0xde406889af0016 0x44407886028443 0x9b414f815d033a 0xcbc5fe82c904de)) (q (w 0x3440698037007e 0x57618088f3076a 0x772131c9b10bad 0x23cc08880d101ee) (w 0xcbc02389b10fa6 0xed422e826306be 0x884005815d0602 0x13244e5877c82bb))))) (q (q (q (q (w 0x88600280e883bb 0x106420b842d0919 0x11c42a185ee84c7 0x157418284e684df) (w 0x5b41788c8e85ab 0xc7e241899c85e3 0x42435f807f0d0d 0x29dc0218c7080ff)) (q (w 0x55c48f889a877b 0x124e28685d0891b 0xfbc0158011131d 0x156e07880f707e6) (w 0x1bf22b0c5ab0825 0xe8430d459f8062 0x18d433885208743 0x16e62d98c868a43))) (q (q (w 0x1706224863b0b9e 0x134a2dcc5b50b71 0x8e409a85970482 0x13c38d423d847a) (w 0x2f7c28245d38062 0x6740d0821b0f76 0x179624487528bc7 0xbfc3d18b410309)) (q (w 0x192412d862a8bdf 0x62212dc2f3131e 0x4e609c8a23036e 0x19cc12b822d0c55) (w 0xc412d854d0c26 0xbc057899684b7 0x33cc63f825904a6 0x2ba2301c167180a)))) (q (q (q (w 0xd3c21d46098a46 0x11de3c784768877 0x1dba308c4831035 0x10c42e8461b84fe) (w 0x12e615684b90802 0x187655382e50639 0x2442312c11d1569 0x151c23b46298b7a)) (q (w 0x190e1ec8a8a8c7b 0x5b60b682ed09c9 0x23c2323c3d907dd 0x21ec1f7466188b2) (w 0x199624184a68cc7 0x109231bc6370405 0x14543ac44258506 0x3a420d4669855e))) (q (q (w 0x19e624188a88ceb 0x128a33dc44f0cc5 0x20ca33ec47d08a6 0x21245b2467f8a1a) (w 0x19a2344c5b104fe 0x1f7c15546698896 0x334c20542a5854a 0x11a424a440b87b6)) (q (w 0x120459d468b873a 0x1a8e23e8b3a8d43 0x208a368c595081d 0x150c3d246d397d2) (w 0x321c2e646d599fa 0x1b7606383fc8db7 0xfb236fc44f1589 0x111424d46e38f3a)))))) (q (q (q (q (q (w 0x5da373c3970dcb 0x946c24177860a 0x2c941668b1c804b 0x6260fe81888dd3) (w 0x1bae1c283890831 0x2e2377c05d14b1 0x1bce23386f180ba 0x32b237bc30511a1)) (q (w 0x12b4271878303ae 0x1cf622c8d3a8e2f 0x23dc39e867d0689 0x1db60db829a8cfb) (w 0x1dd23b9c04b111d 0xf8c547477984ee 0xc0c03483308f03 0x1e1628b85d08663))) (q (q (w 0x126c24b836b074d 0x1e2e1a482c4874f 0x69a3c7c47d171d 0xb3c36e41a785fe) (w 0xf8c06183fa859f 0x1e461368b788dbb 0x2d601080b50015 0x1976220865d0935)) (q (w 0x105a3cac52d1a79 0xd0c231479981ca 0xdf41e6479d867e 0xb4e1698b388f53) (w 0xcda3dbc8cf0be9 0x1406647bd86ae 0x1f166938a648f87 0x15ae2c3820d0ad5)))) (q (q (q (w 0x16423e4c22d046d 0x7dc2be456b8ad6 0x180e301825a8b23 0x35723e5c193092d) (w 0x31023e6c20d12aa 0x2dec18747df8a4a 0xef418647e39552 0x29c3b047f194ee)) (q (w 0x17aa3fbc37f06f6 0x12b44d547f984fe 0x205e1ce8cf09013 0x351a410c6131549) (w 0x10c44464827964e 0x13cc0f384ea9057 0x15942b482ff0962 0x13ae51d833283cf))) (q (q (w 0x2aea2b2c4831529 0xcfc5ce456980f2 0x211e244881a908b 0x13c40bb48498aae) (w 0xc9401782f682ef 0xe4424a484d863a 0x105a42bc47110a3 0x48c55a430b8616)) (q (w 0x2196063895890bb 0x1f0a443c4590689 0x325421747c38012 0x29d451a442f87f2) (w 0x22462e18a92911f 0x17dc5da81eb1035 0x9fc25748938b7a 0x7c1b082da912b))))) (q (q (q (q (w 0x1e8c17f84ea803f 0x24ac1f380e886c3 0x29e2275c4830826 0x201a186c30d0706) (w 0x71c124438387d2 0x1b0a1f4c155099a 0x226c00548079b12 0x20d2452c00b02ae)) (q (w 0xb5c268483587ca 0x117c2ee42d782ae 0x14ce0aa85329173 0x230e35480310d55) (w 0x9ca467c1930d89 0x1f0c1fe48d18ce2 0x107c40a48e987c2 0x17ac0e9857106ea))) (q (q (w 0x17341a982950bda 0x1f3a40ac77b0b62 0xa5c2e881d1069a 0x23c657d863b0536) (w 0xb6017802d1131 0x18222a5c12d0a95 0x22662918c4117fe 0x204a47bc597101d)) (q (w 0x1dec2e6806106a6 0x16c42e7841f0b62 0x1863d8875506ea 0x204e29184fd0999) (w 0x240612a8cd104ad 0x181c41982b313dd 0x152447386330876 0xa540db85cc8567)))) (q (q (q (w 0x8b426c857291cf 0xfd423982b3080e 0x241c1748755138e 0x1d441ed82b2880f) (w 0x101c14185e707ba 0x2f3a159c2e9120e 0x101e21d8833069a 0x28a059c47f0165)) (q (w 0x32c24640a3835a 0x1236095866488e7 0x1e6226cc3e50d45 0x12243fb457387ce) (w 0xd5627e83548ccb 0xe82351c2b50dc5 0xf0451843a182fe 0x1d4616487de8dc7))) (q (q (w 0x162c27481db057d 0x1e662e188e4857f 0x13a23fbcac91461 0x76e2d0884103b6) (w 0x1b6a472c3af0719 0xb241a246db8b62 0x69e0d3817711a6 0x241e2d9841f0b9d)) (q (w 0x10fa486c0310e39 0x6d425e443f872e 0x167e2cf86fa897b 0x1e82494c0e70015) (w 0x92a3d0c4b109e6 0x120c59d492b818a 0x53c19382be925b 0x2ba425884e702ae)))))))) (q (q (q (q (q (q (q (w 0x1c7a0a7c4f11882 0xafe3958031009e 0x1e92193c36f1a05 0x1392497c36d06d6) (w 0xc820eac1d503b2 0x129a0ecc3230f16 0x59c44a478b8cca 0x24ee0b38762912b)) (q (w 0x24f61f0845315e9 0x1e1a015c02b0059 0x2a62016c3e108a6 0x2f124a0ca1f05c2) (w 0x254606488650032 0xfbc1eb83d9056d 0x39c5ca495587e6 0x255c614800a92af))) (q (q (w 0xf9c49b4957957e 0xbf419a495981ca 0x112c2cc884e92c7 0x26a437249659542) (w 0x33542368469067a 0x146e28d8cb08dcb 0x2032100c20116bd 0x18b44c5480d824e)) (q (w 0x25ae3fe82ca92d3 0x23fa4b7c1231359 0x102c40f48ff855a 0x207e44e82548817) (w 0x204244ec385107d 0x662d38b1d0032 0x1262408c63511a1 0x21042fd43918722)))) (q (q (q (w 0x147465344998ace 0x2c1a28ec671067a 0x19c61ce85678892 0x15443cc86770689) (w 0x1124478849a8cef 0x224c4248d7e91a3 0x147631a851c91e3 0x166412b8a7f09c5)) (q (w 0x1802271c59d07a6 0x1674321463584fa 0x25c628b85908c87 0x321a4b9c5250b15) (w 0x11b424a497b88d6 0x474468497d872a 0x9fc0b3894091a3 0x260601c817c9283))) (q (q (w 0x167401580531891 0x300450483231442 0x3741718cfd081e 0x22461a18890881f) (w 0x18da480c22f1201 0x18de2bb857b036e 0x242107c0dd041d 0x82c4c280ab06b6)) (q (w 0x238451f40918356 0x2ae10d826d0f9a 0x1d52105c7c7133d 0x1024199435b9872) (w 0x23d2204c5010f3e 0x217c1a2479f890a 0xd123e6c8f30166 0x12a40cb83590166))))) (q (q (q (q (w 0x1aea0cbc45b1732 0x21e435d485f91da 0xf0427b87f690f3 0x23865ef86ba8fef) (w 0x218a476c3c11a55 0x23dc2f5434f869e 0x1b32431c27f02ce 0x1a841a248f5809e)) (q (w 0x13c457344d989b2 0x170c2fb46a18962 0x1124221872291ef 0x2436027890c9307) (w 0x15ea4c4c2610361 0x232a47ec31d11fa 0x39c18548cb943a 0x1a0e34186ba8617))) (q (q (w 0xaaa3e4c22f0f91 0x22424c5c26d0156 0x78c0be4995890e 0x267e2438b8e932f) (w 0x32606484590f7d 0x325a3dfc2fd0659 0xf5c008834901b2 0x3c424d80f707b2)) (q (w 0x110c41b87ad0bfe 0xdac24d4011822e 0x269658488b28bff 0x26a605f80e5163d) (w 0x1ecc3c989990495 0x1124450426d84da 0xd8c29c47938472 0x10140a584649333)))) (q (q (q (w 0xcfc1a182f90902 0x1e5610b879488cb 0x1aea4d5ccb3180d 0x109c254490b9216) (w 0xc439249ad894e 0x19fa4ddc7311363 0x1e3c1a2467f889e 0x163429285089383)) (q (w 0x29ac35d49c78b1e 0x54e0a9892a9397 0x1b0a4e6cc3914e1 0x174c39349d3809e) (w 0x27a61e2813093af 0x23da106c20d0545 0x111c37249ef88fe 0x22e04586ba888f))) (q (q (w 0x14e2414c50f1051 0x30c12449f1838e 0x11a46d149f38466 0x21de28788769403) (w 0x1f2612a87c904b1 0x1aea504c55d1631 0x2f6446249a5934a 0x12e441448c7918e)) (q (w 0x24d225cc50f146e 0x47414c4935922a 0x286606e86c28533 0x27ac06580251789) (w 0x211e2ae8846804b 0x36020cac1950d31 0x57c52449eb9afe 0x18b63168d9a9437)))))) (q (q (q (q (q (w 0x17cc19f837f11c5 0x258a471c8911526 0x6224b1c3451766 0x9e431a418982ce) (w 0x115c21783fa8c6b 0x36641fc442f8b7e 0x115c1a08d78943b 0x1d841c2881a8683)) (q (w 0x261c35d47618912 0x288627b8b70930f 0x109423a82850db5 0x28ae5f687a50f62) (w 0x8ea51ac2f91711 0x8ee2cd8599096e 0x70223cc90708f1 0x13dc37141c1859a))) (q (q (w 0x1b8e1dd87f2896f 0x28de2918d991881 0x29262ac8b610be9 0x1f8e1a184870fc5) (w 0x125a119c2330d75 0x28142bd4a59886a 0xba412645458a8a 0x17340da8cd8849b)) (q (w 0xc922bdc76d0536 0x12322e6c34f0732 0x39c522476d8cca 0x2dc0588936948b) (w 0x5260a486ba816f 0x1aea121c2430d75 0x91435d4247848e 0x99613286ba848b)))) (q (q (q (w 0x1aea135c26b0d75 0x92c35d42498492 0x33611a80cc8497 0x1aea05fc0bf0d75) (w 0x31435d40c38186 0x32e06586ba818b 0x1aea0a6c14d0d75 0x9a435d42318462)) (q (w 0x5560aa86ba84d3 0x1aea0abc1570d75 0x258435d47878f0e 0x246648c86ba92c3) (w 0x1aea490c9210d75 0x220c35d48c99192 0x209641286ba9107 0x1aea499c9330d75))) (q (q (w 0x247435d48c5918a 0x247e48f86ba923b 0x1aea4b3c9670d75 0x251c35d4a6794ce) (w 0x1dfe3bf86ba928f 0x1aea4edc9db0d75 0x2d7435d45838b06 0x29be59086ba94d7)) (q (w 0x1aea538cb090d75 0x2f435d47d38fa6 0x29d65e186ba817b 0x1aea53ccb9b0d75) (w 0x1f5435d4a7f9506 0x2a0660f86ba8fab 0x1aea541cc290d75 0x1dac35d4a8b95a2))))) (q (q (q (q (w 0x2a365ee86ba8ed7 0x1aea547cabf0d75 0x229c35d41bb8376 0x2a4e5e386ba914f) (w 0x1aea481c9030d75 0x1f0435d44218842 0x245e48b86ba8f83 0x1aea45ec8bd0d75)) (q (w 0x196c35d47d78fae 0x2a6668a86ba8cb7 0x1aea1e8c3d10d75 0x35bc35d4aa398ce) (w 0x2ad66a786ba954b 0x1aea55bcddf0d75 0x8d46b6435586aa 0x99e13386ba957f))) (q (q (w 0x1aea25dc4bb0d75 0x178c35d447388e6 0x2b0611a8d268bc7 0x1aea36ec6dd0d75) (w 0x8d40ac47918f22 0x1e063c086ba82b3 0x1f123e8c7d10d75 0xb5c35d47c5846a)) (q (w 0x229645286ba85af 0x1aea299c5330d75 0x2b9c35d43e987d2 0x23a611a88e8959b) (w 0x1aea3e1c2350f85 0x53c35d402d805a 0x29f653e86ba829f 0x1aea00cc2350031)))) (q (q (q (w 0x24ac35d4ad1978a 0x25464a886ba9257 0x1aea4abc9570d75 0x27cc35d498b9316) (w 0x54e0a986ba93e7 0x1aea055c0ab0d75 0x8d4374420b8416 0x26a64d486ba8dd3)) (q (w 0x1aea064c0c90d75 0x9b435d46a18d42 0x231e46386ba84db 0x702012c0250d75) (w 0x7fc0c741c1846a 0x12606c8048846b 0x1d5435dc37508ed 0xc8a2f5c5b10bd6))) (q (q (w 0xe8256cc92f064e 0x23ec1914ae58ada 0x24946db4323831a 0x1abc56386b291f7) (w 0x209c6b887b2924b 0x258c19782df0986 0x120c2758005171a 0xe141d4833f06f2)) (q (w 0xc7c30881eb0aca 0x10ae215810c89d7 0x2bf45d988d31121 0x2872448c483094e) (w 0x169c592496387be 0xcdc01d89db114a 0x17ea50ec781065a 0x157427d84db121e))))))) (q (q (q (q (q (q (w 0x169c2d184191626 0x2a3a2aec2ff0826 0xf7c4f3490f8256 0x31c0ac84d093cf) (w 0x31e1fc84010b4e 0x19445c38adf04f5 0xf7c3d74159823a 0x134654b8aea84f7)) (q (w 0x3a43c789af082d 0x1ebe13d83df09b2 0x9ec058877d1381 0x136400547af8f5e) (w 0x2c07387ea89b3 0x1ebc13d8c6d0182 0xf52060c3df07f6 0x114c22c834507be))) (q (q (w 0x11744d740c18182 0x10f431e427b88aa 0x11563bd87b10eaa 0x115622a84510ef5) (w 0xaf63b882bd0821 0x18f60b3820f18a1 0x3745a585e70579 0x94c2cd89de857b)) (q (w 0x6de0db84bc8ee3 0x21dc31d80130c3d 0x23a25ec50f131a 0x49c13581c905ae) (w 0xb441258027123e 0x9e0ab8a8f00f2 0x17ca047c12710bd 0x27b20e4c5c3090e)))) (q (q (q (w 0x158412342d783ce 0x1ebe0948a8a8c3f 0x1ee23c5c4830f15 0x16741ec82571042) (w 0x1dc60b387708f73 0x120c246835716a5 0x149427e84ca8fd7 0xc2426949c18592)) (q (w 0x10c44a94a8b8a02 0x1ede53e87b692a7 0x964019822f01c5 0x185c0b38771101e) (w 0xce13f862f134e 0x41230bc98f18b9 0xbf445d800b1272 0x2d8c2b482cd065e))) (q (q (w 0xcec08248bb87be 0xf7c45d83130082 0xb34197833709e6 0x22ee3af8b630ad2) (w 0x2ecc49cc35708c5 0x280a4c7c3e11176 0x236411c82290b36 0x1b6439a87370453)) (q (w 0x280e36687930473 0x2c27e84f30052 0x2ecc4c78c6d0382 0x7065b183e11176) (w 0xf842d382cd0811 0x102645d8b630ad2 0x169c199882d1b29 0xd6406388b8905b))))) (q (q (q (q (w 0xf842d183451afe 0x1cb42858690818f 0x1b3c02782bf0dae 0xeb41be83df1036) (w 0x13f427980c706fe 0x15a416681c1105a 0x2d8c1f088bb071e 0x13c49c40c78812)) (q (w 0x2ecc0638a6b0d86 0x31e1f083df1176 0xafc36b82290e59 0xd5c1e6879d009e) (w 0x8a61d18c2e8383 0x8e43c9874b0d36 0x70419782fd1afe 0x278a0e0c0290862))) (q (q (w 0xb3449e84591766 0x2d8c005806d15ea 0x278211cc0c7059e 0x35fc50142fd875a) (w 0x1b401481c105fa 0xd662798b4e8383 0xcbc6bf84271271 0x39c1808a350832)) (q (w 0x68a0e0c1c100da 0x10c1e681070142 0xccc3ce83570082 0x704280852b086e) (w 0x8e403683591232 0x2bd41678b630016 0xcda020c2cd018e 0x64c24d41c19576)))) (q (q (q (w 0x8e443782708473 0x12d4036834508ae 0xe3c21883eb062a 0xeac1e28af506ae) (w 0x2d8c16784fd0382 0xb3406389190082 0x2d8c06382cf0016 0x1a6c5f086b48083)) (q (w 0x1a4c5f086ac818f 0x9c618b849a8383 0x11c0208793018d 0xeac1a284570382) (w 0x11c1ab83c1078a 0x1041668333065a 0x2d458140c789fa 0x118c1f08429164a))) (q (q (w 0x1e741898d8b0ea2 0x12440638403009e 0xb345a484de816b 0x45c40541c19702) (w 0x1e4c0e086b5059f 0x10c427e8041059a 0xc5c16786aa862f 0x13f402082cd016a)) (q (w 0x116c4eb40b58862 0xc4c6598d8a859f 0x2d416780c70f3a 0x47e08f80f68627) (w 0x4b459280170109 0x2ae447684a70032 0xf0427e8041059a 0x12c458843178cda)))))) (q (q (q (q (q (w 0x11c040811e865b 0x129c04f858e823f 0x2ae4020811f010a 0xb3427e83c11752) (w 0x24f422c832d062e 0x27e06383130cda 0x1ec00b80191649 0x8f435a4017859a)) (q (w 0xc4c3368017013e 0x13f402082cd059e 0x26ac2314019816a 0x5c56088a9084e) (w 0x1040e08bc909fa 0x22a200bc0190182 0x1cea04fcbc90162 0x14342c081c91962))) (q (q (w 0x27c005802109a6 0x5c19b8939084e 0x2f2406081c10e72 0x13f416680b50032) (w 0x27043368462802f 0x2e4437485a700de 0x143e188e9164a 0x13f402082cd002e)) (q (w 0xf8c6c380cc802f 0x5c1fc84010b4e 0x5e27e8041059a 0x661a283ab0f7d) (w 0xb3400b87810015 0x641db82a68043 0x2ad42d3877e8033 0xb3400c8020813f)))) (q (q (q (w 0x6627e8017013e 0x1b62010c2710d59 0x8411c86931aae 0x10c449e8041071e) (w 0x27c00582a7078a 0x5c1fc878109fa 0x2d600c83e1059a 0x2d454585850345)) (q (w 0x2c153803b0086 0x13f400b8781013e 0x64c34940b5859a 0x10401080f70226) (w 0xf141c78431127a 0x11c1f082a707f2 0x6400580b50666 0x5c3c084fd013e))) (q (q (w 0x8cc2d64017859a 0x8622488328033 0x134a04fc0dd0c79 0x34c58540b58926) (w 0x3363c986cc818f 0x8208fc35b0d9d 0x358c41240218a1a 0x1a603482fc8383)) (q (w 0x2f2453f80c30015 0x173c2b788ee847b 0xdac5de42718ba2 0x173c2d9849b11a2) (w 0x127a167c449054f 0x34e451c42fd9766 0x32c428b83138f9e 0xcb62788676862f))))) (q (q (q (q (w 0x33b219bc39d0aed 0xd6629e8545129a 0x19bc5588375198d 0x28140e78cec86b7) (w 0xdac66e8cfc8757 0xede2a487b0875b 0x18540088bab0c85 0x156a1e6c3d70c62)) (q (w 0x2dba1a4c3f30692 0x2ec21f0c00b05a2 0x100622085d11a1a 0x2b2a204cce910a1) (w 0x2aac000800f05ee 0xcf431886230c92 0x62cc8af307ae 0xbde19283691595))) (q (q (w 0x224c25985c71821 0x1844549855112da 0xbf219ec48308f6 0x27ea059c4830166) (w 0x2cc30884eb08ba 0x1fcc1a242fd8182 0x1b3c24183699092 0x1b3a214c3790782)) (q (w 0x3b41bc842905fa 0x10de08586c28853 0x4ac3e644298852 0x1f940cb44598d52) (w 0x97c22c804f0d56 0xda20cbc2910922 0x120c1bc82fd0782 0xd120cbc19701a2)))) (q (q (q (w 0x10467c8daf0682 0xc439282fd88b6 0x344095873111e6 0x65e21481970d6e) (w 0x201c09588f305f9 0x1aac02788c285fb 0x127420942fd85fa 0xd062ec85df0b46)) (q (w 0x124417e8d0501f5 0xbfc440832e81f7 0x4441af83b501f6 0x212c20b42fd91e6) (w 0x141c03d815d07ce 0x3ec5d1832f008e 0x4441da835f0182 0x14bc17e852911e6))) (q (q (w 0x65c46586c886d3 0x127c23385290d96 0xb8417e83b508ba 0x373415142fd86d2) (w 0x214281819b0a6a 0x57416f8009065e 0x2e8c20285d50a96 0x3040d783a905f2)) (q (w 0x1e00382208337 0x3be28080ef0669 0x21419784c30669 0x5740cd800901de) (w 0x152c0698111000e 0xbe41d4877d0992 0x65c2f082fd035e 0x372a042c0fb01da))))))))) (q (q (q (q (q (q (q (q (w 0x13241a080ef8ebe 0x177a07dc08505f2 0x3ec0d7845d01de 0x3ee4038085810a) (w 0x21607d808513a5 0x4440968d5f0d0d 0xfcc4dc861681f7 0x50615a823b0282)) (q (w 0x245c0aec33b0d81 0x1d7c068812b04be 0x2ff436e84d8832f 0x168c16e8c9d193e) (w 0x372c360845b0fa6 0x364434f419b8ebe 0x23ec088812d035f 0x1d7c6e58085032e))) (q (q (w 0xde4298422186f2 0x176211dc22108ba 0x9120c3c911030e 0xbe611982dd9b96) (w 0xf9c17c80b10829 0x912058c23b0ebe 0x33c00583070ac2 0xfac3af8dcb0162)) (q (w 0x117411d83450336 0x2c60cb83790442 0x178a067c14d0495 0xddc0a6890b132e) (w 0x163c2c685230a12 0x106437583050156 0xebc0588005000e 0x372c042823b068a)))) (q (q (q (w 0x11741bc875f032e 0xad435740b18442 0x1a1411dc3250742 0x34c07986a70d66) (w 0x20741c7837b0832 0x1a144a7823a85fb 0x3dc40e86a70d66 0xbf42538111103a)) (q (w 0x66c0cb80850d72 0x2c41a2854b0902 0x2c6110845d06f2 0x2c43e08111035d) (w 0x88422e83450a96 0x2140cb875f06f2 0x2c629d838c810b 0x97a0cbc1eb051d))) (q (q (w 0x502042c19b010a 0x208415a87a70c3a 0x1bd20a0c227095a 0x27442ed419b85d2) (w 0x11d41b941af8bb2 0x2052110c92f0a8e 0x16541f8423b84fe 0x110436042fd8ff2)) (q (w 0xd062af828c864b 0x376402989a3111d 0x118207bc0f701e2 0x2baa19fc33f0686) (w 0x1dfc00587fd0602 0xd0e1ef8a8d128e 0xcec532886501ad 0x35e361834307be))))) (q (q (q (q (w 0x2c132842b0179 0xcec49087d514e2 0xda601d8aea8687 0xdce19d80e7020a) (w 0xdcc1a182d901ad 0x9b206bc6c31242 0x69435c426d8b06 0xdde2278c3a834b)) (q (w 0x1b821d0cc250a39 0x1413382df146a 0x1eca133c06d0602 0xea66e58c9106c6) (w 0x1ae21daca7d0be9 0x19ec36043f18612 0x35c36280d10d9a 0x27434e40d18d86))) (q (q (w 0x112424b84950ef6 0x1c434e40d780ca 0x12543bd809d0016 0xd0a192c325092e) (w 0x35c192840592a2 0xddc39240d79506 0x1014192c4490ef6 0x35e06b8467171a)) (q (w 0xdde38c8c310d39 0x30c435f44058ef6 0x35c09384298d0e 0x126c1ef898281af) (w 0xe7c343442b8fba 0x3f435f85c90856 0x1c2a215c111024e 0x19403883430cc6)))) (q (q (q (w 0xd0e42f84491296 0xb8407283e71335 0xe74434800b092a 0x744450825288b3) (w 0x116451341cf839e 0xa4404d806500e2 0x284a04dca41008e 0x2904148863b1862)) (q (w 0x1164442823888b3 0x10ac1a181cf0136 0x10c43ea89828137 0x1ae406b85c90136) (w 0xf9c44684148137 0x255c08880fd0016 0x26c03680790892 0x91a036c0d10d86))) (q (q (w 0x26e05f80798466 0xc4c36040d7826a 0x16d40dc836b069a 0x173c2e884970936) (w 0x1c449084490326 0x35c005401b8036 0x63c0c681610036 0x2e3200dc6b9008e)) (q (w 0x11240c9849708ce 0x1b0c036801b00ca 0x1e8c005401b81a2 0x35e446841880db) (w 0xcba07ec26b02a5 0x39c072861f1476 0x1d8c170849b071e 0x44406986c902ce)))))) (q (q (q (q (q (w 0x112435c80c5151e 0x2524569871c82a7 0x1a5424d41618d1e 0x1ae43658161136e) (w 0x1b0c00d815282c3 0x1124088888d01a2 0x1b0c3fe80d1151e 0x2a1c1b0891e82a7)) (q (w 0x13dc0b0418f85fe 0x11240888127031e 0x31453f8027151e 0x39407381530016) (w 0x9e36180d10036 0x112406bc7ab01ad 0x4140c980c5017e 0x3443618027101a))) (q (q (w 0x198c0ae40278036 0x198a0a9c0d10892 0x23dc20241618892 0xa7419c8127084e) (w 0xdcc4d284490212 0x172424887d507be 0x14342c9418f8d82 0x55c43e85d1055a)) (q (w 0x32e4220885f0d8e 0x9dc4628376839f 0x24cc11282550ef6 0x73c65c84410d8e) (w 0x39407386bf0016 0x73e0c7810101a6 0x126a0cac8850329 0x73c08881271b8a)))) (q (q (q (w 0x1b1a0c7c18f0882 0x63a0e7c6bf1972 0x1b0c00d802702a6 0xad43d6401b81a2) (w 0x9e06886c70d7e 0x12520a9cc850d19 0xec20d84670886 0x55c00580e70202)) (q (w 0xb7412585ab0466 0x1a72080c1951b96 0x126c4aa811b10ae 0xa40ca81530886) (w 0x34406280bf0016 0x40408889f48053 0x1b3401381950052 0xa636180d10036))) (q (q (w 0x22641ab8197138d 0x29a41058c550546 0x9c01480ab0a46 0x1b346e580d10922) (w 0x1afa013c3eb0036 0xabc03140299162 0x16442f383cd04a6 0x167423883370afa)) (q (w 0x12c415b88fc80c7 0x94c364815f02ca 0x219c4ee85e70a7a 0x16742ca83d900c6) (w 0x1b2c1f7847108d6 0xa424a86cf0d7e 0x49c4c58dcb0d72 0x34400d86cd004e))))) (q (q (q (q (w 0x18e05f82f88053 0xa606884430051 0x19414780930121 0x6c2032c127000a) (w 0x3f4495801d130a 0xa84032800b1216 0x372c0148aa51342 0x1b34013812700c6)) (q (w 0xdcc4d2401d8036 0x372c36080278676 0xa600d86cd0d86 0x14343638a230d91) (w 0x261c09a85a50bb2 0x114510800b1256 0x312c30281e903d6 0xa8c552833f051e))) (q (q (w 0x18c0558d510416 0x2462488dcb004e 0x110c24d83a30d0d 0x44409380910d96) (w 0x344014801d12ae 0x76361801b0d9a 0x26743ad80fd12d5 0xcfc1a28d31132a)) (q (w 0x742c18c910752 0x6c3668dcb004e 0x6e06884910d86 0xcfc1a28d31171d) (w 0x2b5c64883a901f2 0x1f2a00ec1910fae 0x65424d402788ce 0x35a048c1110053)))) (q (q (q (w 0x3f4125809381f2 0x4443ad829d0292 0x108409380911352 0x124400e86cd0892) (w 0x444062809281af 0x30cc2fa40939352 0x33c53e8879053e 0x2c7c073800b029a)) (q (w 0x26a404180d70126 0x112421081270122 0x76248801d0d9a 0x240c0a687ab1509) (w 0x26a404185030fce 0x256c22480268123 0x1b340a48027811e 0x265a049c01d0cb6))) (q (q (w 0x125c23388a7168e 0x13e4224885f0222 0x86c04987e7033a 0x1b0c00e865b0d9a) (w 0x1e6a049c0d10036 0x43418782890b8a 0x2f42b9899f165e 0x1ac00580e507ce)) (q (w 0x64400e80910126 0x1b0c00d80d10922 0x24c07e80268127 0x1b0c00e865b0d9a) (w 0x1c9200ec0d10036 0x1dec43d87430302 0x1b0c04887e709fe 0x6c0c88449003a))))))) (q (q (q (q (q (q (w 0x1b1a013c0d10922 0x112435f86c1158a 0x64404880270612 0x34400d86c30922) (w 0xe7c351868e804f 0x1b1c35f80938936 0x12440c883d10122 0x1b344c581270222)) (q (w 0x16fc59840bd826a 0x22f43e980f90b46 0x169411889ca81af 0x2f40ce824303c6) (w 0x262c15180d70862 0x1b0c01386cd1b96 0x86c00e80d10922 0x18c00540278036))) (q (q (w 0x2f421486cc817b 0x1ac24881910122 0x1b1a03ec07d00ee 0x24635f86c10d46) (w 0x6c068807d0d85 0x39c5f14027804e 0x18c6e580cf0016 0x64422186c080fb)) (q (w 0x24a458f40bd8922 0x211420c40cf819e 0x3e400587ab04ce 0x255c0678127018a) (w 0x33e0318dcb0322 0x2f408881270051 0xa206bc491019e 0x4d404840298326)))) (q (q (q (w 0x19447082310486 0x372c01482190542 0x31400584910322 0x33c06b807d00c6) (w 0x30ea014c0bd0922 0x9c01486cd017a 0x344361801b003a 0x762d282448037)) (q (w 0x1c7439089831009 0x6a013c0310e36 0x18e55b80299b12 0x1d6c0d889230545) (w 0x367c1be83c880cb 0x1b2203ec5f30b1a 0xab425d40918fd2 0x154401481350122))) (q (q (w 0x8c403281550d8e 0x2461258063003a 0x163403e832b0975 0x70c01480910b12) (w 0x100c0478a3f00ca 0x92c0dd801d0036 0xffa03ec0630462 0x246402843111fe)) (q (w 0x55436386cb004e 0x12ea05ec5c9026a 0x1c6c02d870f128a 0x4d40bf8031046a) (w 0x260c3e540cf8036 0x1afa068c5c90e36 0x1b1c56780d78082 0xc406880910326))))) (q (q (q (q (w 0x33e067869281fb 0x18c118801d00c9 0x9b405e86cc80cb 0x6ec00d806502aa) (w 0x1f403185ab0496 0x1b34085801a80cb 0x16ac04886c680fb 0x92c09a8027156e)) (q (w 0x6c03e86cb0b92 0x33c23780fc804f 0x8c415281270d9e 0x55412286b90b56) (w 0x1f4365802714de 0x19412581350036 0x40c4b38244804f 0x4ac00d840315ba))) (q (q (w 0xecc6c44027804e 0x2734362407d8036 0x19403e81110806 0x24c38540918036) (w 0x100c4eb804f121a 0xc42ed89110862 0x4d400e80910d9a 0x49c08880270496)) (q (w 0x2b8a03ec01b00fa 0x1dfc36040938892 0xa3c30287ff030e 0xb7415185ab0462) (w 0x24436680310156 0x92c00e801b00fa 0x18a013c02700ca 0x9c09582a50462)))) (q (q (q (w 0x251c01440278496 0x22b456e890f0016 0xec400a40638256 0x56c1fe8b331b32) (w 0x36243d7802d14f2 0x21e44d088c503d2 0x100c07589670176 0x9c132826b0036)) (q (w 0x56095810315ba 0x30b44a88add0111 0x18c00a80290256 0x3ac3b58d88802b) (w 0x2b74081801b0806 0x5603180150256 0x342014c0310035 0x119c5b483c9002e))) (q (q (w 0x2c3442a88bf0b1e 0x21e43ad808f0ab2 0x9c6e586cd04d6 0x99451f8029002a) (w 0x1e1c0684063804e 0x2da4623848b085a 0x13141da406588ce 0x367c032858d0a72)) (q (w 0x1d6c0478559161a 0x9ac00d840310f2 0x540138dcb0d9a 0x99451f80630052) (w 0x11241144063804e 0x1b3436586c50d0e 0x1d6c15481271b96 0x54013806304d6)))))) (q (q (q (q (q (w 0x1a4c6da823480cb 0x17444be85c080fb 0x6c365807d0892 0x73400a8dcb0d9a) (w 0x4d435c802710f2 0x2684031829f0f6e 0x1d6c03282650f76 0x47a031c02704d6)) (q (w 0x100c46286c504ee 0x9c6e586cd0036 0x1960938063002a 0x1b3400d84031399) (w 0x233c03186c51b96 0x56013801500ca 0x57200dc06b0d71 0x26200ac0150052))) (q (q (w 0x85405180ad0702 0x9e03881270356 0x2baa014c1a10d71 0xdec2c740638f56) (w 0x29dc2a887f11592 0x168458a406589e2 0x161a035c48905aa 0x57c646407186ae)) (q (w 0x37427384e905c2 0x2261708a1a80fb 0x294413b8c9b04b2 0x23e2a880dd00fa) (w 0x26ba048c7db0689 0xc041ef8b49085e 0x28e10b81ca8133 0x22243fc8375134d)))) (q (q (q (w 0x19ec36640ab8b2e 0x10e422585ea815b 0x2f65d786c48177 0x33e28c834f1465) (w 0x1afa068c0c10d81 0x282c34340eb802e 0x26464f870e81fb 0xf7c59d84130016)) (q (w 0xf0427e87ee8203 0x4362de89e48207 0x1ae208fc90714b1 0x5434f41278a06) (w 0x56e244855c82a7 0xd520aec28b0419 0x16f46a24165802e 0x9e00280268303))) (q (q (w 0xeaa0c3c54915b5 0x1d6c47b418f83a6 0x64e2ea81c08323 0x720cac2ef0441) (w 0x65e2d288831312 0x1ae20d0c2110d71 0x52435c41bb8426 0x70610386b88293)) (q (w 0x1ae20e5c2190d71 0x13fc35c41cd8436 0x7a627a86b883a7 0x1ae2103c5010d71) (w 0x13ec35c420b89f2 0x84610e86b8841b 0x1ae2104c2090d71 0x20c35c40818102))))) (q (q (q (q (w 0x1de03b86b88107 0x1ae2039c0730d71 0x1bc35c406780ce 0x5360a686b880df) (w 0x1ae20b8c1710d71 0x5d435c417382e6 0x5460a886b882eb 0x1ae203dc07b0d71)) (q (w 0x67c35c41998332 0x6760ce86b8833f 0x5ea0d1c1a30d71 0x5fc0bc417b82fe) (w 0x5fe0bf821e82f3 0x133a109c22d0065 0x20c199421587e2 0x78e0f18178842f))) (q (q (w 0x2aa10cc1d30429 0x95412c822d03ae 0x16c413f87f9145a 0x86e08586cc8157) (w 0x82a10ec3c114c5 0x168427384ef02f2 0x181a0bccb150aa2 0x8240d8421f8c8e)) (q (w 0x49c19a42218376 0x24d40c242298106 0x13cc25881e706fe 0x2420c2c2ff13da) (w 0x17ea048c15b1552 0x277c29d859b145e 0xcea0f3c16719c6 0x8d625c88f910da)))) (q (q (q (w 0x8e6181817509d9 0x7a425881511135 0x1fd45258cea82a3 0x9563d18184848b) (w 0x3392132c2d91241 0x32a44a041d783ae 0x314499426782ce 0x3140a6824a84db)) (q (w 0xa3e01b83688513 0x299c11983f1048d 0xa862e98738853f 0xa960d28d350051) (w 0x3062154c1bb0349 0x23401342dd8696 0x145421d85ca804f 0x66404d800a811b))) (q (q (w 0x32ea0ccc01b00ee 0xbbe0fa8a4f1a22 0x12fa140c281076d 0xd5c52442f986f6) (w 0x14a408685d7104a 0x18a425943098b7a 0xd142ac81c88627 0xcae4248309104a)) (q (w 0x115c102c2050df5 0xcac5f587890862 0x2a6c10243378c52 0x1e242188337068a) (w 0x18a41958beb1092 0x4f42218852840b 0x1fa430e8a0c827b 0x1c219bc4ad0956)))))))) (q (q (q (q (q (q (q (w 0x2afc09e85df0416 0x1c0437d8dd10a52 0xc2454d85511796 0x4f60a4875a80e3) (w 0x256c01b85271a99 0x1eac1a2848706ca 0x16042bf8009000a 0x6c40a481a48013)) (q (w 0xd1201cc1710072 0x19942c7433f8392 0x52412143438aae 0x17cc4ad85a504d6) (w 0x92a1a5c5570912 0x6721aac2a3027a 0x2c4e58171051e 0x90c06585a50462))) (q (q (w 0x7346e589f30496 0x82c0b98756851f 0xd8642389ea86af 0x224c218816d12a9) (w 0x374412e81ae86cb 0x59c43941af851a 0xf9c02283e084bb 0x2cfc5fa8bf2808b)) (q (w 0x9842d082210996 0x74c29187c71586 0x16c0fd8c7e84c3 0xda62408976851b) (w 0x2cf426d81e5012d 0x120418288e517ee 0x79604286fa812f 0x120c4238c131125)))) (q (q (q (w 0x1db402281ae86e7 0x1d8433281eb0b7a 0x120c3088c130716 0x11618f80b304f6) (w 0xfc40c98dd3167d 0x148c0a740b383a6 0x74c1f884d28327 0x120c4968b8a83d7)) (q (w 0x2e4c51d82a484f7 0x49c11480830602 0x5fa1bbc9590782 0x20f40ed417f83be) (w 0x231a0efc5511462 0x9c0c8437d825a 0x1fac4b583450796 0x9e241876d091a))) (q (q (w 0x276c5c181970be5 0x52c13d892d070a 0x9ea0c8c48307be 0xf7c0a585f9070a) (w 0x4ac15541978906 0xfec5998aae8557 0x29c263437f93b6 0x964170853b01a6)) (q (w 0x120c0b386f504ba 0x21e0b880868703 0x129201cc039033d 0x2c5a1c5c45308fe) (w 0x82c0e68a31117e 0x131a1d1c5510f32 0x29c0bc84ef007e 0x120c58a85a10aa2))))) (q (q (q (q (w 0xeae296858c82f3 0x5e418283450776 0x128c2298bb282f3 0xec63308667094e) (w 0x70c004817d033d 0x1fdc241895b0f2a 0x163c2ac8b7f15f2 0x2609383c1039a)) (q (w 0xd145dc85a30be9 0x70e58d85f908fe 0x26b441f8389091d 0xa9a1d9c73d094e) (w 0xed636682a78882 0x6740d183f10a09 0x15dc5078520876f 0x2a741ba83ad056a))) (q (q (w 0x1e5c24d841f1156 0xe74018843f159e 0xeee2f083ad823a 0x29f42f943c98d96) (w 0x1b2c22088168797 0x1af436086bf0792 0x4435243c98d8a 0x1f3c1b78782879b)) (q (w 0x15dc66f83530a42 0x9e413e85fb0a76 0xf4620f846704ee 0x168c5a88aad0825) (w 0xc4a1f0c5f70bf2 0x2a4c4b685ad04d2 0xc241a2848707ca 0xcda189c5bd1092)))) (q (q (q (w 0x74c3ec43378866 0x10fc15a833687cb 0xc4c395870d0e52 0x15b42e483e50ebe) (w 0x4741e483b50062 0x1f8c18483448627 0xc4c36043379092 0x6ba189c6c50d7a)) (q (w 0x159418f86110ac6 0x10dc36641af8b7a 0x5160a2831e876b 0x1bac1f880f90c3d) (w 0x18440d7878b070a 0x3e624186cd0aca 0x18441b3853b06c9 0x6be24186b50aca))) (q (q (w 0x3e40d781450d99 0x1d7c18983b50d92 0x1b0435f86bd0cf6 0x516514889281f3) (w 0xcf44248c1304c1 0x1d7c07c83130d9a 0x3e6360825f0cf6 0xada0a2c4830289)) (q (w 0xf5c1f9882115aa 0x20dc221859907b2 0x5411386c50d96 0x6be36480f90d7e) (w 0x1a7c130c0110d89 0x81436341af835e 0xa440a082b78d9a 0x50419b86cc8283)))))) (q (q (q (q (q (w 0x6bc33d86bf0d92 0x214366414181f2 0x173c3ad8bfa835f 0x19ec0d7431384d6) (w 0x3e636080f90282 0x97a0a0c53b0bf5 0x2a07cc6c101f2 0x33d436243378ae6)) (q (w 0xd965498834867b 0xc242598345090e 0x2a0b2c84902ca 0x39c07282a5029a) (w 0xaa60a482a88793 0x126c1b58aff1155 0xc42218ab307af 0x1b144ab81111326))) (q (q (w 0xf663af80f90bc2 0xf641f2c0110d3d 0x59436543d98d8a 0xf2408341658d9a) (w 0xa9c08880bd0106 0x1b140b286cb024e 0x1af43af80f907b2 0x114275410784be)) (q (w 0xab41f9404581f2 0x2b20b2c50d09a6 0xa9e083856d008a 0x3e436583770d3d) (w 0x27541e987b486ef 0x1b2c58788910222 0x3e424182a706ee 0x2d2083c25f020e)))) (q (q (q (w 0x69205ac87d055a 0x113c05a42a78412 0x41e08386c086ef 0x10e01480430549) (w 0x209c4ca810d0689 0xf4e10384ca8793 0x54a1e4cdcb0791 0xfbe3af83d98022)) (q (w 0x1d021fec6c5020e 0x14ec18987470f06 0x2dc00e829d0bf2 0xd7417080e907a6) (w 0x38449b843106c6 0x168c5a88345093e 0x238c2328bb30b42 0x120c02289951122))) (q (q (w 0x1d7c00a80f907fa 0x76360825f020e 0x1160418cb30349 0x49c0228cf50d59) (w 0x41c00e80f9039a 0x67c037817c808b 0x734093815d034a 0x116130804481c3)) (q (w 0x3e4022800904bd 0x263608107003a 0x734151813d01c1 0x163c49389e8808b) (w 0x217c43c855910aa 0x3861358dcb002a 0x2409381cd008a 0x2607c8107003a))))) (q (q (q (q (w 0xad467484331155 0x264c35f86c7159e 0x85c168806c803b 0x1e840ba82ff041a) (w 0x8340418090808b 0x1c419f406d85fe 0x1c62a887071092 0x2462f78aa90621)) (q (w 0xbfc2a88a210416 0x34fa07cc9f90b4e 0x2c542d081df05aa 0x1182083c7990906) (w 0x6046c0810d090e 0x1ac1a2410d9aa6 0x92a035c5510392 0x133c5e9835f16f2))) (q (q (w 0x12c40f483f1099a 0x14341568758827b 0x12c41f884cd099e 0x2124184833e82bb) (w 0x6c4118824682fb 0x1a841f8835717a6 0x2a620e4c20b0962 0xb545e9882f0ea6)) (q (w 0x85e25881e907e2 0x1cfc1ce844319e1 0x8c412142618e22 0x214ec8250362) (w 0x4746ec83ed153a 0xb5638a82b50886 0x113415a800118b9 0x50c307805e8623)))) (q (q (q (w 0xb9c1b8851316ee 0xe4c007887f0ca6 0x202fc2b505ee 0x17c188884f183a) (w 0x1c3c39982b511aa 0x7202fc6ff0e6e 0x178413082d5023a 0x1b410b840309aa)) (q (w 0x200ec0090ebe 0x213c24a8c1d19d2 0x1c0441c839d0886 0x135400e87050df2) (w 0x1d7c03682170806 0x1b3410b805f0012 0x2426a80ed00da 0x1afa00ec4030ebe))) (q (q (w 0x2a02fc5e1075a 0xbd203dc06f00f6 0x264c2218ab30bfe 0x1b1400e83e4842f) (w 0x5760f4815c803b 0x986220880504c1 0x213c15a84090001 0x98438a873f12ca)) (q (w 0x1aba000c4410806 0xd22130c441100a 0x984091896f072a 0x403686cb0882) (w 0x1d7c00484d502ba 0x57438040018882 0xf3204ac441012a 0x1c1404a86f900da))))))) (q (q (q (q (q (q (w 0x743af80090002 0x5f436640018d8a 0x73a036c551003b 0x257204ac44102ba) (w 0x6ec1048ca51082 0x329c286858b03da 0xe3c233836b1156 0x48c4b784970cba)) (q (w 0x110410585510bc2 0x25407c869e82bb 0x1af4036840302ba 0x600480010ebe) (w 0x82c10481730345 0x97c00086c4812b 0x1f6258807c8003 0x63af83d90001))) (q (q (w 0x2f4c1af87910495 0x7a41f884cd099e 0x22fc03540f98962 0x5760e685510416) (w 0x1b32000c0010d89 0x19ec004800106e6 0x636080310d86 0x17da004c35f16f1)) (q (w 0x9dc06982e117aa 0x6ee63e88d70dea 0x10642d182e103cd 0x120c0dd41cf882a) (w 0x73a0ddc001067a 0x6ec364426181a6 0x1e2c2b241bb84be 0x4962da812485ab)))) (q (q (q (w 0x9e0958891004d 0x1b3419e83730375 0x4ae01886c318d2 0xbc12b822f0bf9) (w 0x59c0e781e701a6 0x6ee2338ab2805f 0x62463f800f005e 0xc540fe85bd0d92)) (q (w 0x45e680ed00be 0x25aa007c6c50d9a 0x2aa41a280750376 0xeec35f82ff02b6) (w 0x1b140078bcd0d0e 0x314c13b8140801f 0x1af2017c16704b2 0x3e0958015001e))) (q (q (w 0x17e000811d137d 0x3c02f822b0d59 0xf2435e405f8002 0x3c34f84030116) (w 0x1b1402f812b0002 0x43435e40758d9a 0x402f869f0116 0x1d400784030256)) (q (w 0x125a007c6cd0d8a 0x100c2f0865d07ae 0x17e007811d0882 0x4ac03ac0150d79) (w 0x156c34f405f80be 0x110424d839b072a 0x1b14007805f0982 0x17dc1a085f2801f))))) (q (q (q (q (w 0xb5202fc5a50462 0xb8407f410d86e6 0x34c241893b005e 0x2b207fc483039e) (w 0x1af2086c00f021a 0x4340888129115e 0x4007812b002a 0x50648e8bd28257)) (q (w 0x23320adc12b0d3d 0x171a0c4c16709c6 0x44445141bb8462 0x4095810d0d3e) (w 0xbfc43084188257 0x4444df8702839f 0x400780ff021a 0x444241815b039e))) (q (q (w 0x3fe007812b021a 0x3fc09680fd02b5 0x4007810d0222 0x984017400f8d96) (w 0x1b04007825e805f 0x3f60918446801f 0x96412b822d0351 0x174416e840c81ff)) (q (w 0x16542d986210af2 0x4360fe88430a2e 0x11e2095c2230319 0x144607415b99fa) (w 0x8dc0ad83dc80a3 0x344432f827903fa 0x181a0adc0dd021a 0x56c611818d0056)))) (q (q (q (w 0x14406e810d1a22 0x43402887c903fa 0x43c1d2402b81ba 0x22c10286cc821b) (w 0x73e54f879a82b7 0x79e3648bcb0d99 0x267442483090ea5 0x2042111c6cd040b)) (q (w 0x100443a8bb1026e 0x9cc2e84137844e 0x96a113c4411762 0x12b449f8139027e) (w 0x4e60b389b514ba 0x3c01882b70d85 0x46b2822b9006 0x3c01886c30446))) (q (q (w 0xc641f9425b84ee 0x1b140b0825a84c3 0x7e00f80a282c3 0x28e2fb85af11b9) (w 0x2e142998155003d 0x120c051401f8a5a 0x1b34051c0310d86 0x58401886c3063e)) (q (w 0xa64362416184ee 0x31f4364425b82c2 0xb840698bd684e7 0x9743b882590a76) (w 0x58414a429982ce 0xa6432085f8852b 0x31f40f342b7933a 0x3c111800f0002)))))) (q (q (q (w 0x494323823683cf 0x2b3211bc4411062 0x22c1a289c1003e 0x1ac42ab85a10b86) (w 0xc4c00a85f90bee 0x3c000870312b6 0x110413082371386 0xc400782990d8a)) (q (w 0x58414a81e70002 0x135c18d8602803f 0x59c12e877106da 0x1b2214cc03118fe) (w 0x98424a8299039e 0x3c2b685e10882 0xd1c233800102c2 0x1b142438489068a))) (q (w 0x7e0b081e7003e 0x73e63883bd03c5 0x1b320f1c2730001 0x3c0f185511036) (w 0x206c29d825c83c7 0x56c0a986cd0e06 0x78c036800f0002 0x36c031001e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17114497064),(1,216055242866692),(3,10201784453),(4,1135039063399112893),(7,17114726612),(8,6510256153),(10,12953264180),(11,132506520821961),(12,1126024165750628404),(13,84121834545192),(14,9408924975958380740660),(15,631417127814497178707755925548),(16,130300651741281),(18,120960574332980),(19,77077876478043213882990745),(20,1044926384022028328),(21,311998673001175340491993325593),(22,1013430326977044532),(23,9408965499558933880873),(24,712789),(25,172882053839338143530159276788530974892056),(26,572024230469156911),(28,70124560519167615516966952),(32,125908377215129),(33,8560325187527941095464),(34,8523427204579470811176),(36,2751668231),(39,16980287575),(40,47831507476485),(47,9408879931164470960180),(48,4686036006255144214590),(49,7933059328926723227780),(50,77077913371533560258298049),(51,79723788034088),(52,932355636938809479),(53,9408924972660920344780),(54,5172564159296203449221861092098110),(55,110510113611816),(56,5172611205853990277820978173845568),(57,79723788017704),(58,10268180532),(59,84121834528808),(60,90169886793780),(61,110510717607976),(62,8781695141208258175001),(63,720660062951505936),(64,110510650499112),(65,110511187370024),(66,16980385985),(67,495228912380657396922425835560),(68,9408924972660919164967),(69,8412152194057900466201),(70,4612235519709502054470),(71,77077913376038259933241369),(72,42374031000832675128926031853091348633),(73,88519075438686),(74,1085494515534463016),(75,72846562322415716933427353),(76,9335052418626105188551),(77,90170222338100),(79,572013783363690521),(81,1148541612789309525),(82,7674732831760427630725),(83,140203706269907),(84,11879309377),(85,38388006963242143821864982),(86,2064469),(88,8191291231262276173935),(89,626470506108638396146457673768),(90,8560320664684242632789),(91,1148541614467227795),(92,549710364953505967435875033096),(93,38388006891179600975142974),(94,123155503390753),(95,84122639949876),(96,123709488275657),(97,117107988783156),(98,84122639835188),(99,10134233113),(100,8301994212603360124980),(101,117107988668468),(102,16912228405),(103,563017030543646797),(104,123709488177236),(107,125908376821832),(109,8560329651539981901849),(111,218258896773124),(112,631422266376370301448219918388),(117,132506520821832),(119,16980123837),(123,572010483889209369),(124,594281042772628935630511308840),(125,1013416029835567129),(126,37783101264014817041391641),(127,4648867762242679259158),(128,76472749413385050012778568),(129,9335137999664482885833),(131,9408924972660920426711),(133,2072663),(134,831933489058313194882934046736),(135,68726255394893),(143,68725987041312),(146,68725986992187),(147,132506789158952),(149,26391030841349),(155,309518863323345466499046686761),(156,2555860939762476878826276244537385),(158,623994323872435739229776412712),(159,454917444138770437),(160,574473397053909695616869638196),(162,1148557009375469783),(163,88255274414892394825711620),(164,95118829191208),(165,122060220833990),(166,90718635196456),(167,72846562344937014544728116),(168,1040457422299242536),(169,12952436760),(170,125905692565556),(171,125905155432500),(172,38386973846481628467568681),(174,9408924972110090608680),(176,1148534458916790320),(178,8560320664683168890965),(182,60480052338695),(183,1148474535667376153),(184,96218475716648),(185,127005338427432),(186,127004801294376),(187,1085494519158989007),(188,42374031015687955969321513118195892397),(189,126455515504681),(190,9408979020804720877620),(191,7084346956006177234985),(192,1148557008570138817),(194,76775645023141755612635282),(195,69825901404207),(196,8191322711373315219497),(199,69825900978223),(200,631418941572175005576693555252),(201,76473450493252543580897332),(202,572025879065714767),(203,77077507516134644235436222),(204,1049422835011190824),(205,9408839333339835473961),(206,792724804889280552),(207,1044931881714614312),(208,106114751766568),(209,1044931881714384936),(210,1044931881580167208),(211,8892371100951109099721),(212,4648867771589467684908),(215,15101075580),(219,55531914272813),(221,1017933926738911284),(224,106114751782952),(225,77077913403056558559535294),(226,14942191480071398768646),(228,72846304058984337911480360),(229,106114751537192),(230,132504104607784),(231,9408924972111030116393),(233,132506789388328),(234,56629546967087),(235,33551454891329966674599942),(236,97926681115942210632744964),(237,77078282337941882249027756),(238,1013428127551528985),(239,9408970013605063614672),(242,1139534415010627648),(243,9408807868072740225086),(244,128108608659496),(245,8892393618947298459688),(249,572019282331312175),(252,222108932644896),(256,7583834129),(258,9408979020803177168948),(259,128108474212392),(260,132503030849576),(261,132506789404712),(262,128108608430120),(263,572018181410177049),(264,132503030603816),(265,172882053839338143530159245263333583298584),(266,8560320698773867495464),(267,4169401059305941639200),(268,8892362092100639424552),(269,1015895),(270,72846340961486832418758792),(271,1824008432324231172),(272,132503634845736),(273,9408924963312319299636),(275,110016861775407822643306540),(276,8892267502764704342056),(277,77076842978412950070927401),(280,12550823988),(281,12013690932),(282,959350841658974309),(283,309514329408696468329799688196),(284,8781695141206379520040),(285,69827377807425),(286,8449577176790337634356),(287,1035875747950305305),(288,15905824890),(289,103366039732276),(290,7932775561465785278526),(291,97867541938228),(292,846774597487591476),(293,103365100077108),(294,572013783363952665),(295,4649043430118823370777),(298,76775645023141755612635289),(301,9408848400462339645488),(303,1753173),(304,414377898183827461),(305,9371954913972309246102),(306,8449577176787116400692),(307,7932671965476994662441),(308,139100906020916),(309,106115557072948),(310,1031422181471461428),(311,572019281593229374),(312,4612194981816304279622),(317,77077507516134644034158792),(320,572025879065534511),(323,1135030266232520901),(324,846760851511083048),(326,463910898155986961),(327,626470505592093525036348375080),(330,1148534458916806704),(334,1139506374780420148),(335,7859213776699468972072),(336,123153624596567),(338,8560325168284608544808),(339,8892375574859828232232),(340,8892375573758436868136),(341,1013416031648350361),(345,38388006958739093010849836),(347,631422266007498468715181621289),(350,8560329651541592694809),(351,139103657705574),(352,11953868506667541897220),(353,9335097462319430082761),(357,1040453574142902404),(359,68725986828320),(361,1031448024021835924),(363,76775645023141755612676297),(375,1819489986874253350),(376,56630687506439),(380,1085497266461532336),(381,8560329696078257004680),(382,572017631520391233),(388,1148557009375305780),(389,1040449725516685447),(390,77078245336349749439611014),(395,314474553079696556498826510382),(396,37936372719621),(401,589329282504212405109125357576),(402,139652204830817),(403,69827377619015),(405,9408979020803177160756),(406,9408924972111030395086),(408,70126220870269782511984775),(411,968382781804560516),(412,9298167939327208341652),(413,117108257234996),(417,9408924972659846537392),(421,77077913299463870181965864),(423,68727664648261),(424,1139528366354497600),(426,77076142290418558675877928),(427,1085494518957334568),(428,572019281995890735),(429,21103766332862303684425424588553699372),(432,9408979015305619218625),(434,631425892932562806338800320564),(436,1085491220020125903),(443,1044961018638213205),(444,139103322202327),(446,1148541612990799924),(447,8301994215352474583092),(448,9408852905712442392617),(449,1017935026518900883),(453,9408852907918848819360),(456,436900846203641888),(464,20771662165439751099645084773223088172),(465,9408924972110761697320),(467,831929559901807477600748306448),(468,1148557006959288372),(469,8892402614602286104749),(472,1148541614333436064),(473,42208100630148424231462375054489813152),(474,1753212),(475,594280739471100727415955423272),(476,77078319244940828349309135),(478,1148550411634647175),(481,8560302670631463428232),(485,9408911456359983251508),(487,1080987069898621072),(488,42374213275088392064050430589853507647),(490,1013428127752904905),(496,9408875427566387265726),(500,70126147164345635039248436),(503,12952805461),(504,125905154768936),(506,463918595274424342),(515,572025877320769606),(517,2535568621801959056138523656634372),(519,279805279992169346329320431641),(529,495452589698629695),(530,8523726907),(539,2072790),(554,4686036001306939408446),(569,1044961021926613044),(571,3542202753600629358668),(588,631421964071223004235155488940),(599,572019281995743270),(603,9408924972110761762992),(604,959348092879904869),(606,309519165702405844644403707944),(616,64987622054120955110260871),(625,999917321689128998),(653,69827377799213),(655,508963389520404559),(679,38085258954455229361668140),(691,68725986951193),(693,628946386445513125418786996417),(700,62129655373872),(701,562985691106353184),(719,117661972824128),(732,4612240023311276949550),(733,76775645027646455489609894),(742,4612235519709502054408),(754,140202699579596),(757,38388006891177951707627582),(768,213858904293420),(771,222652312633348),(772,1139543212379906212),(773,486444291267928132),(774,123705863905296),(777,56631425687559),(780,3350807),(781,69826370871318),(784,508966136890007593),(785,3350821),(786,8523620417),(787,3252519),(788,1148557009375502524),(789,216057927548972),(790,30226466282644251840389124),(791,217707194990636),(792,216060075294796),(793,222105241501740),(794,213859374194732),(795,279807697290302658488111005712),(797,8389361723),(802,3318085),(805,9335137994716411928752),(806,3318087),(808,222657145061452),(809,62129655373895),(810,217709342736460),(811,34155733477830426154770464),(812,3318097),(819,140202833862860),(820,563012081533165641),(824,563012082338439193),(826,67103316034428397904085126),(828,1148541614467752086),(829,1024085),(830,1085491219684565152),(831,130300651741269),(832,9335133490567028842644),(833,1148555906574876724),(836,69827377897537),(837,4169401060405856100425),(848,1085494519158644788),(861,4095609582160590848076),(872,67625804152854),(873,76171182117838041390915780),(874,572025879736737840),(877,38388006967739144835907630),(878,120960574447668),(879,68726255427657),(881,1139543211977195725),(882,15053106176229332672544),(883,563003284903239712),(886,8523358233),(887,463910896545333273),(888,549710364953505967436479070233),(889,532377689003484988348226076697),(891,1040455223410835663),(907,311994743623349224523654709292),(926,1085491219550281888),(938,69827377741886),(941,140200686117036),(942,69825297276990),(943,53),(944,1148557007630516431),(946,463922444504735766),(947,5838733337),(948,572024230469492798),(951,69826370846742),(952,56629546958889),(953,40134322102279),(954,4161183766),(955,79171347529808),(956,12818227222),(957,8523849820),(960,117111142899764),(962,68727060791341),(964,1148557009375502556),(966,12885696545),(967,123709756727446),(969,8389402677),(972,1148550411634614491),(973,1148555360108077246),(975,1148550411231813792),(977,1040449724912705683),(978,69827377872990),(979,434212),(980,8855446084306689687696),(981,968384434159108228),(982,6510256196),(984,69827377872958),(988,255045269948591727322652147716),(990,8560284658432313163912),(994,564565040962561198814057758773),(996,279247368904425476),(999,3320765255823988736044),(1000,117110606028852),(1002,990910129816936500),(1007,1085494519158907076),(1008,9297843613625530097688),(1009,1148544363515273416),(1012,56631627382820),(1014,69825498669118),(1016,77077913371533560258347208),(1019,9408924972110761763009),(1020,69827176546369),(1021,97926681115946059326627910),(1022,118207768879236),(1024,8523849825),(1025,6778429481),(1027,1753300),(1028,563012082741321796),(1031,69823350849574),(1033,9335137994716479037604),(1035,508960090381426753),(1036,69825297129510),(1037,140204713033950),(1039,47833453936662),(1041,76171182117838041390874820),(1042,139100905914420),(1044,68727060865060),(1045,122610378350624),(1049,69827377856604),(1053,4169401060404647960601),(1057,68727664943149),(1058,139653010940109),(1060,1148557009375387855),(1061,83015275585544),(1062,98531217821736868141146180),(1063,454914145604223049),(1068,436896995362414609),(1069,328801260268757017),(1070,69825498456089),(1071,1148550409083945012),(1073,572017632728326185),(1077,549710364953654599420469387289),(1080,508960089106333764),(1083,563012082607030340),(1084,106115557081140),(1091,1013431426824708302),(1093,68725987065881),(1094,122602056810528),(1098,572019281995767849),(1099,3557081110),(1100,76473450461726246140805320),(1102,623994626140779625236309573831),(1103,563017031214735452),(1106,70126147164364874680680500),(1108,122060220833942),(1109,4649007398023202455628),(1113,118211795779732),(1114,4362469401),(1115,10805059646),(1120,328789163828887577),(1121,117661972496408),(1124,139100100599860),(1127,15033565217),(1129,1040455223679312073),(1132,3557138473),(1133,2761029),(1134,8389607509),(1135,8523849813),(1139,563017027993190445),(1141,91819959591047),(1144,9408979020803647135957),(1146,14295203927),(1152,10847144904494917246982),(1154,463926292795432998),(1155,8389386331),(1156,14832099453),(1161,463918595878494230),(1162,1044962122310688903),(1164,959382182505422900),(1165,572025879736934494),(1166,124807187562548),(1167,124805576818740),(1168,968391031027605556),(1170,8855464059666898124824),(1174,1148541614467727495),(1176,495452589698654246),(1180,1135030266232520913),(1181,56629546786838),(1182,1031448024424554697),(1184,8191322712472826683433),(1185,1148550412104114353),(1193,123701434228769),(1194,414377900197355526),(1195,968384431541919796),(1196,1148541614467260563),(1197,1148550411030372524),(1199,140202631716886),(1200,1085473624679514164),(1201,8449599697538193727694),(1204,27203930345656096844718084),(1205,1040453574142926980),(1208,563012081197359145),(1209,72846562326921515114274992),(1210,463918595274252313),(1212,1148550411231920335),(1213,2576175538829759720132764454305838),(1214,508960090381541455),(1215,508929300297359377),(1216,126455515504777),(1222,563009333827960868),(1224,508960089106317320),(1226,1148549861811642583),(1228,1135037413527888044),(1230,140204712902846),(1233,218254736023556),(1240,139652204838999),(1241,69827377897573),(1242,60480052568105),(1245,139652339761278),(1246,1044945627757215825),(1247,62126769381408),(1249,1148550411634589886),(1250,2147688467),(1252,4160954387),(1255,69825498669088),(1257,16980295893),(1259,139103255052384),(1260,314470622262839742549553627152),(1261,117107988676660),(1262,508967237542551600),(1267,1148536116775346377),(1270,1071983720276877513),(1271,140202833830078),(1272,1135037413527748797),(1273,959370085729984564),(1275,9408965508355497402540),(1276,9408924972110828986569),(1278,328785314934104086),(1279,40134926139417),(1280,53332421566486),(1283,33853243727977340482420752),(1284,1148544913673674942),(1285,22542136057873),(1287,4362559520),(1288,13429788191944442880044),(1290,22542136057861),(1291,1040453574143418569),(1292,14361501719),(1294,70126147105815334437290036),(1295,572013782223036457),(1296,8892402627247341117606),(1297,59380540940324),(1298,68726255427661),(1301,572025879736991831),(1305,59380540940356),(1306,7933032307332046069895),(1307,76473450461726245939486926),(1309,108312969494662),(1310,22542136057863),(1312,68725651152941),(1313,9408924972110828871846),(1314,8523364153085175996551),(1315,8191322758106854899847),(1318,3557105669),(1321,999917329072046230),(1322,50583642480708),(1323,1139540462862303419),(1325,4161232918),(1327,9408924972109419585729),(1328,8191322725117210673190),(1329,8560329699926614810760),(1330,8412674679794329354372),(1331,1026937826451808308),(1332,1139543212245352635),(1334,999917328870342802),(1337,1824027674583752780),(1338,9335065929424986906676),(1339,1148550411634647238),(1340,959364588171894836),(1341,436900845800595473),(1342,137999716352052),(1343,968391031362986036),(1344,990909030103826484),(1348,8892375589155761168519),(1352,56628070391844),(1354,9408979020254428250318),(1357,1148557009375371469),(1360,563005485335814217),(1361,626466878298031200566765748248),(1363,56631426162767),(1368,33853944789819433645621292),(1370,8560320698774203703348),(1371,959370086669557812),(1374,9335137994714801275044),(1377,1139548160853319900),(1378,55531511914569),(1379,68727060865092),(1380,1148550411634352305),(1383,508960090515644448),(1384,116009483796532),(1386,508963389319012425),(1388,572025877454987272),(1392,68725651382341),(1394,1031386441974095889),(1396,1085497268072390820),(1397,118211795796118),(1398,40136536825881),(1400,68726725247027),(1410,120960574963845),(1418,1148555360108077278),(1421,1148550411231813822),(1428,574468863618817452035002777672),(1429,8707908163812835532964),(1431,118211594543254),(1433,117112082899092),(1434,1148544913002610895),(1435,69827377741889),(1437,122060220809351),(1439,9335137996365948010660),(1442,40133852315665),(1444,1139528917520589001),(1445,8560329651539981877273),(1451,8449622213886123122823),(1452,572025879736934462),(1455,4362469393),(1458,8523358256),(1465,69823350849558),(1468,1135039063399170237),(1469,122060489285767),(1487,11878801470),(1488,70126110207819738898407560),(1493,4685878361574743728172),(1494,5839003673),(1497,123709689569481),(1503,4362280982),(1512,140195182403647),(1513,70126147164364328548991125),(1522,8449599694789079015572),(1530,9335137996365679403184),(1531,1085491220153835665),(1532,1139534415213011092),(1537,463918595274121235),(1538,6912614447),(1540,495452590436966473),(1542,544757998046121431976292982854),(1543,5838675976),(1545,139103322218702),(1546,1080987616432824385),(1548,4649011904371877331020),(1554,563017029335531597),(1557,51682885287961),(1566,1080917243191697440),(1569,123709689569425),(1574,222105711222816),(1575,436896997912944708),(1577,60480052076566),(1581,572024230469533775),(1582,55531042127945),(1585,8560329705974398238855),(1595,47833655091225),(1598,56629010014249),(1599,56628070391816),(1608,1148557007965921332),(1612,69825297104934),(1613,47833453936665),(1614,1139534415213011140),(1616,572013783363887145),(1619,68726725238869),(1621,56629009915926),(1623,1035941177416278183),(1624,8523849836),(1626,2140029502324100751364),(1628,563005485268770889),(1630,30226244885681618611650564),(1631,68725584339012),(1633,436891499951816712),(1636,360328106927792153),(1637,283753167957860360),(1639,62126769553449),(1641,68726725271643),(1643,8389492795),(1645,62126769553453),(1647,62129789599789),(1648,53330676531225),(1651,563017031214809165),(1653,572019281995808830),(1658,6510256181),(1663,38085775490320789081276492),(1664,4362412049),(1666,106113677393944),(1667,8389353557),(1671,2662693),(1672,222105711403052),(1673,29017724957491957525372972),(1676,12483657775),(1687,62129319985199),(1691,97314363261008),(1696,132506252427473),(1700,53329065615377),(1709,10804731926),(1727,139103053717710),(1733,1040457422299799716),(1740,1031444175731146949),(1742,34155881069802362142638084),(1746,69825095983126),(1757,139102919499972),(1759,6510272537),(1761,15301255209),(1763,463922444504735785),(1765,139101174472756),(1768,12886466733),(1770,53331213230105),(1771,1067474072261730452),(1772,53331481927712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16341c783bf0eed 0x1c43ad89430a5a 0x463e86c9039e 0x17c41a2801d001e) (w 0x1b42338489090e 0x29c20a406d801e 0x3c0c486c90aa2 0x34c000816100da)) (q (w 0x250c1c783aa80e3 0x1af424a83450eb6 0x119c24484870be2 0x110413087c900e2) (w 0x7c0b0800f00da 0x1b0c362825b0002 0x1d6c35e401f8062 0x1b0c03681e680e3))) (q (q (w 0x1e6c364406d8062 0x94c0b38071001e 0x11042e785970b5e 0x7c0d9816100da) (w 0x7e362800104b6 0xada038c2950d79 0xc436184830146 0x5e2051c00f0002)) (q (w 0x1c43ad8ac90516 0x28c36485510f32 0xc400f86c30702 0x7e0b0800f0002) (w 0x1c65788c251561 0x1e22051c0150d5d 0x89a0adc99d1056 0x110431d86010cd6)))) (q (q (q (w 0xd142f8836482c3 0x2124102830902fa 0x56c36641798d9a 0x3c63e82770526) (w 0x56e3648001003e 0x56c366832b0c51 0x370c000415b801e 0x3c0ad84b302f2)) (q (w 0x56e362825f0522 0x9dc111822b0001 0x3c0ad86c300da 0x4da036c6c50062) (w 0x2934092823703a2 0x1b2209bc4411482 0x5845128cb90272 0x7c2208a4103de))) (q (q (w 0x1784000800f0ada 0x1674116807082b7 0x4940d440718b2e 0x59c602807104a6) (w 0x213a038c4411482 0x22c09c813f0f72 0x1c425a8a25095a 0x56c3648167180a)) (q (w 0x15b42f08441026e 0xc4000801f001e 0x582036c06d0d8a 0x1c62208a4103de) (w 0x1b42a88cf50039 0x1b1401886c3001e 0xd141c78972803b 0x4962338487092a))))) (q (q (q (q (w 0x196465c811d074d 0x1c431d8633144a 0x110452081fb03de 0x17dc2d785ca8273) (w 0x73c0a781250a1a 0x15440f684f102ee 0x4dc361844100da 0x15b4000801f003a)) (q (w 0x1c02092c031001e 0x169c04840a38146 0x13dc51089f905fe 0x2462a886a50df2) (w 0x1a9c52f84f700d5 0x28c65c8091002a 0x4e436181250116 0x3c2b68001026e))) (q (q (w 0x74018806d003e 0x51400740018d8a 0x19ec1da86cd0002 0x34c3bc40018d82) (w 0x41ef83e1082a 0x1b2c08e8ace803b 0x1afc362801d08ce 0x28ec1e5401f8d7a)) (q (w 0xd140a58b3b070a 0xcec1ae829f0bca 0x1f8c00f89210faa 0x52a00fc00107be) (w 0x1ae5a485e50132 0xd14163875f1241 0x400f89e7132a 0x126c1e88296803f)))) (q (q (q (w 0xe742de85c9159e 0x189c4d1890080db 0x337c688862f0c0e 0x9e413e85fb0a76) (w 0x12c0298ce104ee 0xf7c1ce806d0172 0x1b609185bd0002 0xb8418d884b14a5)) (q (w 0x19c039800a8123 0x7e00f869e80e7 0x1fea051c4490d99 0x191456a82e5095a) (w 0x337c1a98d111156 0x9dc2fc853b0aee 0x496233841f0bc2 0x48c4e4860703f1))) (q (q (w 0x1fea025c0530096 0x3444287836f0c8a 0x1b9c42185771156 0x17e43a385af0a76) (w 0x12c13b81250bee 0x107c23380b900da 0x178441d839d159e 0x41ef840307d6)) (q (w 0x1afc365801f0246 0xcba00fc6bd0d8a 0x24e43d5800b00de 0xf7c53f83f90f02) (w 0x1d7c025c345058e 0x7c4f3806b132a 0x9e43e7401f8002 0x47c35f81d10dce)))))) (q (q (q (q (q (w 0x47414d857b052e 0x2cec18783670d9a 0x23c400083df0296 0xa1a029c001003e) (w 0x47e49087d50fc6 0x7c47880530d3e 0x14e35e86c50002 0x7c36688f10001)) (q (w 0x32bc01f841a824b 0x49409182ce826f 0x1aca029c6c500a6 0xb64005895904e2) (w 0x276c1fd84311166 0x1c5a092c3df125a 0x202451987e90372 0xc744ac86a68273))) (q (q (w 0x1b1c16c81250016 0x22cc15685e10272 0x276c1fd84310c76 0x1b2400083df125a) (w 0x41ef827b06ce 0xb8440d875f0d9a 0x7c13d814b070a 0x1262092c00107be)) (q (w 0x4e60d081c10eb6 0xc3c657803b076d 0x4dc01b83b68077 0x2c209fc03b0836) (w 0x7b40e589dd079e 0xfc01e8037076e 0x41ef83070836 0xf63af8152806f)))) (q (q (q (w 0x2efc35e40b1824a 0x433c80b101a6 0x1d8454a401f803e 0x49600086cd07be) (w 0x4d41f888290d8d 0x5160618233048e 0x4e401d813f0ce9 0x27da01dc00107be)) (q (w 0x92c53e838504d6 0x3a4065814d0836 0x51401d80370016 0x64405880ed07be) (w 0x494000801f003a 0x7c00e81910d8a 0x7635f86cb0002 0x1eac2e184b30031))) (q (q (w 0x1d7c53f804b047a 0x279c0358b3b0826 0x41ef801d0182 0x2cd46bf8b048033) (w 0xb3a00ec3df12d6 0x7434f401f823a 0x25ac0a68a78803b 0x400c805f0d3e)) (q (w 0xde3af81530ebe 0x285c36286bf00da 0x1af436580010032 0x1b2c051883a8077) (w 0x6450b86c50d7e 0xec35e8001006e 0xe742b386cc8077 0x1afc000801906c2))))) (q (q (q (q (w 0x1b140008019142e 0xde365803b006e 0xf7c49686f706fd 0x12e0ba8c628077) (w 0x643af803b006d 0x14c35e40198002 0x447880cc806f 0x1b3201dc6c50032)) (q (w 0xe0c19c405391e2 0x276c540823300bf 0x2cec20984b30f56 0x23c41ef801714fe) (w 0x6401d803700d7 0x4dc0ce40378002 0x2c2f980670aae 0x90c09880cb0b4a))) (q (q (w 0x5244b087d106aa 0xdc0e6895b04d6 0x23c4035811f07be 0xde000803b0032) (w 0x1b3401dc01f0d79 0x6401b88f102ba 0x71201bc6c50002 0x1ae3b98067938a)) (q (w 0x374415580070f89 0xbe40e98999038e 0x17cc2e282210686 0x9ec0cb855712f2) (w 0x19e406088f107be 0x82c08340078296 0x1a0a003c00700db 0x17cc003834b13b6)))) (q (q (q (w 0x24b4036827b0aae 0xf7c00c80370182 0x48c4df40078002 0xde09189fe8033) (w 0x1a036c63f03b1 0xbc3a24037806e 0x248417082ad10e2 0x1a7c00380010296)) (q (w 0xbe3af86cd0b7a 0xbc08b89ff000d 0x400e86cc805f 0xdc4358704803b) (w 0x41ef802f003a 0x1afc0008053000e 0x22c0c086cc803b 0x74003840302a6))) (q (q (w 0x264366401d8ebe 0x41ef801d0826 0x216c50a8cbc803b 0x330c51e809101aa) (w 0xf7c1f586f113fa 0x22c25a805d0002 0x72017c0070806 0xde3af81530076)) (q (w 0x1d7c01b8117005d 0x12cc02f402f8d7e 0x8f44ed8a810466 0x29fc59d84130f56) (w 0x172401783df142e 0x1b143af8001003a 0x4ec0c1806c803b 0xfac40187a70c6a))))))) (q (q (q (q (q (q (w 0x23640a582e10d7a 0x19e40698775112e 0xbe003801d0002 0x9c59980b701d1) (w 0x27bc50489c3068a 0x1dd413b802f032e 0x34c1ef892d0182 0x9e000801d0cf2)) (q (w 0x256409480a50015 0x16c49d86b10d2e 0xe1c33c80d30642 0x22cc156885b06f6) (w 0x2ccc1a286f705c2 0x9c4ed83fb08a6 0x41ef814b125a 0x30435f8007003a))) (q (q (w 0x30f2003c001003a 0x120c23386c5017a 0x122424383451536 0x1f5435e8001000e) (w 0x121c1a283a908be 0x1b3400080070912 0x7c362401d8ebe 0x1af40038483004f)) (q (w 0x120c362402f803a 0xde00e8793000e 0x14e1ef833b1665 0x121c1a280370d3e) (w 0x16e00080070912 0x16c3658117159d 0x217a02dc00708ce 0x74233805b0126)))) (q (q (q (w 0x1b1401b802f000e 0x7635f80070906 0x276c3d5893909a1 0xb1c599878107f2) (w 0x332017ca7f1692 0x121c1a2801d1692 0xde00080070912 0xf7c01b802f0039)) (q (w 0x121c1a284830002 0x120c36280070912 0x763678007800e 0x62a017c4430e49) (w 0x133201bc04d02d2 0xda41a2404d83d2 0x1aa202dc6e306f2 0x4c162405f8fc2))) (q (q (w 0x11f4240896280db 0x24e22786c08123 0x16a04cc44f0d51 0xb0a02dc45b0122) (w 0x28e10382c90f7a 0x63204bc553012d 0x242052c163031e 0x2cba058c481110e)) (q (w 0xf0a05bc00b01ce 0x36417940818102 0x67c4c081a4819b 0x136258804c81ab) (w 0x37c3e440d98a1a 0x13340d0853681bf 0x21438240e9834a 0x36ec0348344820f))))) (q (q (q (q (w 0x2b0c2d08b3e80d3 0x1c6400b8742823f 0x36606c8cb0824b 0x17a207bc11701ed) (w 0x2e2098c54308e2 0x2b3a05cca7b08ce 0xd209bc39d0de6 0x1b0a01ac1f11996)) (q (w 0xafc3a34139800e 0x4fe21a868a8277 0x2baa0a2c0850df9 0x3cc42d80d305c2) (w 0x52602e8c9d055a 0x1cba0a5c1e50e45 0x13c3a74145828a 0x56e04286b482a7))) (q (q (w 0x2e6090839f0171 0x1caa090c01d0d85 0x1cba0aec749000e 0x1bf20b0c74f000e) (w 0x2e20b1c709000e 0x1c39d405980b2 0xe4432840b98e4e 0x5a66ec89cf14e6)) (q (w 0x2b8418e4179823a 0x28da0bec397088a 0x73c504418182ee 0x51439341838fe2) (w 0x1c042873a828b 0x298a0c4c161028a 0x1c394418d9766 0x30435f418f8e86)))) (q (q (q (w 0x1cb4003874c8323 0xc4027814a832f 0x58a0d0c9d7028a 0xc409041898312) (w 0x1c3400387188373 0x71600087248383 0x1b3a0e8c2071655 0x84409741d98002)) (q (w 0x4be3fb84b70762 0xb5c0c283e707a9 0x78e68283b0830b 0x8720efc1df1629) (w 0x2fd20f2c20b0106 0x8340c641e78152 0x77a0c6c8d30106 0x77e19683af090a))) (q (q (w 0xb7a08dc11b02d1 0x21141c48a3513da 0x39c52282cb04c6 0x1b0a002c2ff000a) (w 0x290c364416991ea 0x1b1a0f7c6cf0d7e 0x1d0a102c6bf0082 0x1cf2108c7190082)) (q (w 0x8765fb86670252 0x1e7c39e838b0689 0x74c48f8b3e8447 0x2502113c75f07e2) (w 0x9fc133422b88ce 0xe5c4e781588467 0x10c408e82050936 0x1b343ea8d7f06ce)))))) (q (q (q (q (q (w 0x1c36781598ebe 0xcec25a82270d7a 0x8163af86cd002a 0x10419d829f016d) (w 0x2de3af826507be 0x1bfc39d82330e69 0x115c53a8181040a 0x1f546bf80b7000e)) (q (w 0x6063af80150d9a 0x8161858305066d 0x56410888170e99 0x1d7c00387d50862) (w 0xe743c6849a82b3 0x10c40ac86f90e0a 0x5663af80150faa 0x1cec39b88950e69))) (q (q (w 0x12d40c081590dfe 0x2dc53a8041002a 0x1b343ea8d7f040a 0x1d7c00383df04ca) (w 0x7d4095800282b3 0x2bc07180330c2a 0x203c12c82ed045a 0x151c0b38a1f0a92)) (q (w 0x5a2001c27f10c6 0x1d7c0dd403382b2 0x8646cc81b1015f 0x12c4350817706ae) (w 0x7f45b2412b8ebe 0x13cc3698a1c82b3 0x6063af84b1059a 0x1e64ed80790015)))) (q (q (q (w 0x3a43e889150015 0x54410a835f16f2 0xfc425881e9009a 0x1bc19940e98ebe) (w 0xb3411e82070602 0xa3c35241518ebe 0xfc402d86ad0c4a 0x13c35580070d6e)) (q (w 0x34c12241bb8ebe 0x7d629e827f0c36 0x9bc3f680bd0cad 0x1a9413f86b30d5a) (w 0x13c35580070d6e 0x276c0488b3a840b 0xf7c1028bf908b6 0x8163af804f0d56))) (q (q (w 0x337c319811b0c6d 0xe7429e8359084a 0x1ac40f4804a8237 0x92c48e89db0236) (w 0xa440ad8dcb0d5a 0xfc40dd86b3040a 0x54435380070d6e 0xcc366804f0d56)) (q (w 0xfdc124404b8ebe 0x6ee0a886be8237 0x46e3af811b0bb9 0x1af413f80bd052d) (w 0x16a408d8dcb00b6 0x7ac0e98b3f0b42 0x4843af83f10a46 0x1bb4090405b809e))))) (q (q (q (q (w 0x12c366804f017b 0x81604286bc8237 0x1b3407b82118d8a 0x86608d804b0376) (w 0x119c0698a470339 0x2b3c07881cb00e6 0x32c08b869d0016 0x372c4f9824b00b2)) (q (w 0x8640b181970312 0xcc0dd805b0236 0x12c1f886cd009e 0x12e3af800707be) (w 0x1661cc841d08ed 0x12e366804b13a5 0x1a1a019c0330d3d 0xb3411e80691a92))) (q (q (w 0x16e35f875f1692 0x1a434988cf1415 0x3045a482cd047a 0x24408040698ebe) (w 0x1c3c5fc845b0186 0x1b34019805b00d2 0xca02dc75f0096 0x1a602d804b1baa)) (q (w 0x842039c117026d 0x1a401986cd0dda 0x2440a480b88123 0x13c02d803300d2) (w 0xce0b4804b0d9a 0x1aac1f5801906a1 0x74c08f4019809e 0x29a2025c75f07e2)))) (q (q (q (w 0x2dea02dc75f04d2 0x26c1a2800b084e 0xfc405b87d504ca 0x14e3af80530ebe) (w 0x3540d2812d010d 0x73433e8473033e 0x5441f8812b03a6 0x412029c75f00a6)) (q (w 0x2c00d819d007e 0x8c413a82d9037a 0x2b44123809b1232 0xcc2e4833b0496) (w 0x1a7c01fc75f07e2 0x24f45d98a1c80d3 0x21e3af82cd040e 0xca034c03d00d1))) (q (q (w 0x24243ea40919002 0x128205bc75f0066 0x1a441d781291212 0x119c5ac828d0e5a) (w 0xd1411d827f0eaa 0x1c9c386802d05a6 0xcec0348033016e 0x1af43af80910082)) (q (w 0x9fc6508060816f 0x2dc35e803302b2 0x1a601e869f00d2 0x7a40268009099d) (w 0x1d7c1f880330b92 0x1d7c00a803e8013 0x174413e85b8807f 0x19cc0be8630816f)))))))) (q (q (q (q (q (q (q (w 0x1dc413e80cb8a9a 0xba4498846d08d2 0x162a080c1671b8e 0xc342d781db0482) (w 0xef40e7855106f6 0x13c435087f114ee 0x1b24367875f0237 0x48420180410202)) (q (w 0x32a080c56d0066 0x11b4234877103aa 0x59c6e382e91262 0x32c08d87028197) (w 0x542b681010e12 0xcc09084030082 0x344406f40cb8ebe 0x264432a865100aa))) (q (q (w 0x10c460640df989e 0x18b4236897d05c6 0x188428a80df0632 0x7f41ce813f12e2) (w 0xcec1f584b50d96 0xfc09080d70196 0x32e3af803300d2 0x32c03ac75f00e9)) (q (w 0x183411186ce8197 0x1b2206fc3af051a 0x10406f86cf0306 0xcec16983450806) (w 0x1c0a06fc75f005a 0x1c2424281830336 0x100c020801501be 0xb419d82d3068a)))) (q (q (q (w 0x2dc2e740418ebe 0x310c2508431199e 0x1b2c572860d0d0e 0xd141b386cf090a) (w 0xcc016833b05a6 0x32c36280d70082 0x1d7c034803f0242 0x1a7c3af80150d7a)) (q (w 0x1cb40a88714807f 0x4c44bd404181d6 0x1a62d8870f1962 0x1a40e8850d1961) (w 0x2d6448d8283050a 0x1a63af83f10066 0x1c4c42e80e90df1 0xcc2e481510e1e))) (q (q (w 0x1c341038b28816f 0xfc425a8069016e 0x4843af80410ada 0xfc42e86bc8083) (w 0x3540b8807880d3 0x1a40e68473033e 0x1a63af83f103a6 0x1e636284d50d96)) (q (w 0x1c12034c12b00d1 0x1a43a2885d01d2 0x1e401f80330b92 0x1cd4095873680d3) (w 0x132034c07900d2 0x1a4393872b0042 0x1d7c01983f100f2 0x19c401940218242))))) (q (q (q (q (w 0xfc01080410d8a 0x10607586ca8043 0x7340d28047181d 0x1a63af83f103a6) (w 0x1b1401f8dbf0041 0xfc05e86bc8043 0x1b0c02986ca80f3 0x1c52029c02100f2)) (q (w 0x75a03cc0eb010e 0x239c12c822d05d6 0x9fc3fc8b73103e 0x2de06e85b1049a) (w 0x32e36781df0d91 0x1e405b824f03a6 0x1c0a05bc4910066 0xfc4019824d01b2))) (q (q (w 0x5bc38140d58ebe 0x2dc06a870903be 0x1b2c03c81d300d2 0x14e010803f00a6) (w 0xca034c0870d7d 0x1ac0fc40798d12 0x1e603c812080d7 0x80c36a89071a25)) (q (w 0x18ac03386390226 0xa0c65885170c66 0x5b42d88ce7050a 0xcc5ac853d1236) (w 0x19e03c80690922 0xcc03380d90d91 0x19e090875f07e2 0x21c35f811500d5)))) (q (q (q (w 0x7a415e8a2a80d7 0x19c034824d0d92 0x44c3b340698066 0x1c6437c837d0d1a) (w 0x6fc01c40798ebe 0x27cc29b88a5035a 0x134004821506be 0xcc2e484b103d2)) (q (w 0x263af856d07e2 0x2341ed853f1831 0xfd448984230da2 0x13606e82e90eca) (w 0x1d24381837d0d2d 0x1e40048b45009a 0x19c06e806b00d2 0x842488053010e))) (q (q (w 0x263af803f0066 0xaa010c0bd007d 0x3ac365802b82b2 0x1363b381230066) (w 0x13c439d855100f9 0x13c406d80cb00a7 0x25d43b38123047e 0x48c01586cb009a)) (q (w 0xfc01980210ece 0x6d44ec40218012 0x59c3778c7f014a 0x343c162404d80ba) (w 0x3324009834f028e 0x1bbc63f804d013a 0x1d7c2d8805d02ce 0x19e4ff8040809b)))))) (q (q (q (q (q (w 0x45c361867d0d89 0x27fa033c0670222 0x19c365404d809a 0x2440c886c480cf) (w 0x95c32480cc80d3 0x145c193859b0c56 0xa1465884e509c2 0x59c5ac853d0506)) (q (w 0xcc03380690e56 0x1a4361406b8242 0xf8c0618be480d3 0xd8c3488331114a) (w 0x132c369897f000e 0x13cc09a86cf1046 0x1a40e082cd1b16 0x15b42e4806b0962))) (q (q (w 0x24019803f00ce 0x1e3c05840698ebe 0x3cc06986c51152 0x19c02e83df00e6) (w 0xfc00480690d86 0x10663b804080cf 0x1a636481810d7d 0x27c020856d0b92)) (q (w 0x19c0048c770066 0x2f446154041807e 0x1c4c0b38cab18a6 0x5c09286f900ca) (w 0x37420184b50d96 0xfc6df8066802f 0x14c0c186ce80cb 0x1b2418a86cb0806)))) (q (q (q (w 0x24032801712ea 0x10401f80670042 0x165c42180fe802f 0x59c62982570a82) (w 0x1724034805381ba 0xcc01f80670042 0x2400b856d0082 0x2401f806718ee)) (q (w 0x5e3af837c8013 0x1aa2010c1651065 0xe400580bf0f5a 0x209413480230412) (w 0x7ac48e891f055a 0xfc40048523167e 0x23aa011c75f03a6 0xa41528a890266))) (q (q (w 0xfc402280830086 0x106a019c75f03a6 0x91c5e985a7111a 0x10c110811d0462) (w 0x112400d80e7034a 0xcc0e983f10392 0x1d7c00484910522 0x2c03b82a48073)) (q (w 0xcc0e48039007f 0x74c1f880090136 0xce3af84910522 0xcc354805f0169) (w 0x1b340e983f10012 0x8e3af86c30046 0xcd420c80a10f51 0xfc02181a501ce))))) (q (q (q (q (w 0x81c04189570146 0x1d7c1f8809b008a 0x23240b8829c8067 0x1d7c00d81a50052) (w 0xa40b988248073 0x2c01f80770512 0xe63af809b0072 0x10638a811d042d)) (q (w 0x7043a6802f102d 0x1b3401980090c4a 0xce24880230d86 0x3c01980090649) (w 0x3e34f80230012 0x8e13f822b0ea9 0x1e8c55a80050015 0x163af84fd0962))) (q (q (w 0xce27e80210241 0x1c9438580030e3d 0x17e00f86cc808b 0x193a032c2330d91) (w 0x184c17980e30c32 0x9642a384d7045e 0x218c0018a1f101e 0x3132001c27f02ce)) (q (w 0x6c2033c11d02f2 0x2a44364406994ae 0x11040388033026a 0x1b042b684b50d9a) (w 0x240008491000a 0x1eac07384168067 0x2af42d382d10016 0x1ae3af809b1026)))) (q (q (q (w 0xf1405f87ab0669 0x7ec023869d020a 0x8cc548818b0ffa 0x55c364875f02ce) (w 0x13f4019806b026a 0x12440048001000a 0xc09040058ebe 0x19c38940338ada)) (q (w 0x148c574803302ba 0xdc02a821e8067 0xbbc001802f0382 0x1140b38a910316) (w 0x1a2001c6c90002 0x22640c98555104a 0xcc09a81550006 0x242b6805f0a46))) (q (q (w 0x1b0c007875f000a 0x95403240038d3e 0x1a7c09080090002 0x163618003001e) (w 0x102017c0090d81 0x9fc3f6802f00ce 0x484001800f000a 0x5c4014400380ea)) (q (w 0xe001869e800b 0x247400d82a71049 0x74c3048b3f007e 0x3e3af83f10136) (w 0x2400086251361 0x542cf40298006 0x1a7c3af80090806 0x762001c0290006))))))) (q (q (q (q (q (q (w 0x4401740298012 0x50412540038006 0xce02489548023 0x463af80090021) (w 0x9b201bc2ad197d 0x39c12b800b044a 0x692020c75f01a6 0x26c01f801b173e)) (q (w 0x9fc26a83f103a6 0x1aa400a86fb038a 0x1152022c75f0012 0x10da024c27f1942) (w 0x11402486cd0466 0x5437d8003038a 0x1163af80090d52 0x16c0d885550325))) (q (q (w 0x1d7c35080090d9a 0x9fc38f80610093 0x5437d81c5008a 0x1d7c00486a90e42) (w 0x304c1d780b2808b 0xc00786ad0096 0x1d7c124400f8ebe 0x1963af824a80ab)) (q (w 0x312033c75f017d 0x1d7c0a140698ebe 0x1c63af887880d7 0x2322039c75f1231) (w 0x1d7c41240778ebe 0x21e3af8a6680fb 0x22a046c75f1921 0x1d7c53f408b8ebe)))) (q (q (q (w 0x2763af8aa28123 0x1b7204fc75f156d 0x1d7c3e840a18ebe 0x2963af83e88147) (w 0x53a058c75f13b5 0x1d7c06440b58ebe 0x2f63af86a0816f 0xb205fc75f14e9)) (q (w 0x1d7c19d402d8ebe 0x963af80248187 0x852062c75f0979 0x1d7c1f840c98ebe) (w 0x563af80148197 0x26a066c75f0299 0x1d7c0cc409b8ebe 0x3563af828881a7))) (q (q (w 0xaa206bc75f01c1 0x1d7c05940d98ebe 0x37e3af813c8167 0xfa070c75f01f1) (w 0x32c04d820716ae 0x1f400d800481c7 0x32c04d8011007e 0x57c054819c800b)) (q (w 0x166c2338a608023 0x441298c990082 0x41c065809b04fe 0x1acc071800501a6) (w 0xc361800f0e6e 0x11401886cd09aa 0xc411986c2800b 0x5435e8005008a))))) (q (q (q (q (w 0x56c11986a4801f 0x2400786ad1186 0x112002c0050006 0xdda002c0050372) (w 0x11400281d30196 0x4604c877a801f 0xc362401b8d6e 0x1d4119801c807f)) (q (w 0x203c47382128083 0x9fc43185490a8e 0xc44dd859f0b62 0x2400a81670002) (w 0x114002800f0082 0x167411683a0801f 0x203c140832711ce 0x16c40b38a1f04fe))) (q (q (w 0x3e007869e8083 0x2666588d0706b5 0x101c61284dd09c5 0x119c2a488e70132) (w 0x16c413f87550f62 0x100c0718715032e 0xc39b84d5096a 0xc436180150e0a)) (q (w 0x3c3598005008a 0x4020874c8133 0x543828009096a 0x1400780990d66) (w 0x2bc68c4005808a 0x12602486c8801f 0x14024827f00c1 0x1af402280310242)))) (q (q (q (w 0x3c3e74045802a 0x329c66b83450896 0x143429283751066 0x14ec05a88e7166e) (w 0x12c4004827f0f62 0x3e0bb85b1017a 0x1ac427881df0035 0x140048049008a)) (q (w 0x7a401c4005807e 0x14365401b8196 0x304c1d780b2800b 0x107c2f640398096) (w 0x1bb40b040458b6e 0xfc01c80050806 0x1b0405d80208093 0x8613f80030012))) (q (q (w 0x1240e980cb0806 0x7840d84049803a 0x16c081864b00ee 0x12c57681c08097) (w 0x16e20186ed02c2 0x1b0400780410d91 0x12402d8009096a 0x3e00e8005007e)) (q (w 0x3c00ec009100d 0xe4056802e801f 0x8143664039807e 0x6bc02587068083) (w 0x14340ee856a8093 0x1af41e0844f1066 0x69c00480010d82 0xfc024812109fa)))))) (q (q (q (q (q (w 0x1260028403001e 0x3c025c041007d 0x12d4026870a80b7 0x12400788dd0012) (w 0x16c2d880050072 0x2433f80b4801f 0x1f7c01b8476809b 0x6c40578345068e)) (q (w 0x13429d85550f4a 0x2b642278032806f 0x1afa019c71300ba 0xc01b404d8092) (w 0x5dc05e84b10806 0xcc026805d15b2 0x12402d800f005e 0x100c09080050072))) (q (q (w 0x1c7a002c6cb003a 0x3e004800503ea 0x24354814b0036 0x1ac2017c6cd007e) (w 0x1404e80e303ea 0x1be2019c03f010a 0x28441f6403783ea 0xe64157866b0aee)) (q (w 0xb940b587cf0c02 0x33ac25785950b6e 0x109413f8cdb0ed2 0x12d401b80410a7a) (w 0x1b34019803f010a 0xce364802f000a 0x203c03e822500a9 0x14ec274815f02e6)))) (q (q (q (w 0x6c15686a505fa 0x6140f480c917a6 0x15b400480330962 0x21406585e1000a) (w 0x6e017803f0d9a 0x1af42d888dd001d 0x6c0048011002a 0x3c0c280de801f)) (q (w 0x15b4004801b0b92 0x3e01f85e1000a 0xfc02081f50d91 0x24c2e74011800a) (w 0x4600885b10012 0xc741a280591031 0x13a4170830502be 0x100c29d854309ce))) (q (q (w 0x186c2128cb48037 0x9fc0f9801b19b6 0x3c00186bf0082 0xb6c00682ad0a1a) (w 0x2406584cd06be 0x15b401f85e1030a 0x12c40f480c9000a 0x2eac129400d8022)) (q (w 0x1bec225843918b6 0x16c400480211066 0x16ec112815f000a 0x14dc0d581b3014a) (w 0x14341af800d0b92 0x2f4c07084cd0192 0x44258818503d2 0x142b680090196))))) (q (q (q (q (w 0x36201803f0bc2 0x12007c1850d7d 0x12c00dc00d02b2 0x7dc0f886328043) (w 0x17840078010805f 0x3e002856d007e 0x334c2b785710645 0x1ec43aa85eb0a76)) (q (w 0x2132019c5b10b9a 0x1914326857500da 0x94431988c10316 0x10f407985cb0f0a) (w 0x2b6401982830db6 0x1aa402e80350b9a 0x2425a86fb002a 0x6c2d884030006))) (q (q (w 0x12c426a800d0042 0x2600780050022 0xc5a01bc0750d3d 0x2b642d880350cd2) (w 0x174019828300ba 0x12c40078009006e 0x3420180030022 0x7400d80050042)) (q (w 0x1eac5d040038052 0x20c082806700d2 0x1fe2002c003024e 0x31742ca875d0d76) (w 0x2613f844d008a 0x3635e86250d89 0x18a007c0030d8d 0x4604880ef0146)))) (q (q (q (w 0x2c400580cd00c9 0x31c008401b8146 0x4407b86be8023 0x1b04006803d0d9a) (w 0x76066800a8023 0x4636288010021 0x5d429d8d370345 0x86037820d0472)) (q (w 0x1b1400883ef0019 0xaec288860a801b 0x3600686c28023 0x32014c89d0689) (w 0x13c383403391ea 0xc401986c0806b 0x2992006c801001a 0x3436240338b56))) (q (q (w 0xe60f38344801b 0x304c6a088b70951 0x10c072801c807f 0x49c04180050602) (w 0x1606083c10452 0x7621b88b70cf9 0x7439680bf0d65 0x342488454803b)) (q (w 0x74366806104fe 0x2b1200ec00d04fe 0x1436086bf0012 0xe2021c00d0922) (w 0x10c1bc80970416 0x3c00e800d0d96 0xfa01cc6cd0d3e 0x1b2c1bc86c9012e))))))))) (q (q (q (q (q (q (w 0x1a7c13f800d0466 0xe636186cd0072 0x1afa002c1e50009 0x3c360803f8dbe) (w 0xe400e800d000a 0x237c39040058d86 0x1601c801d000a 0xe413f802300c1)) (q (w 0x1d434f86c3000a 0xf7c0438a6c800b 0x1434f401d8006 0x32011c6ed000b) (w 0x10201cc67b01a2 0xe4021c00d0046 0x1b0407d867c8073 0xe435f800d0d7a))) (q (q (w 0x3a002c0050046 0xe40218005007e 0x1fa002c6cb0d86 0x18408881190566) (w 0x16c447387b1052e 0x42c36086cd0186 0x1a7c002803104fe 0x137464d4023806e)) (q (w 0x186c13f820f0156 0xe600280dd001e 0xfe00286bd0436 0x137409d820b01b5) (w 0x9fc3b782591936 0xe4002840301ba 0x12440d086cc8073 0x2eac52d40438806)))) (q (q (q (w 0x146c00781870f9e 0x36942d880cf032a 0xa8a022c005001e 0x11c13b809500e2) (w 0x1b24607820b1696 0x1406e8045039a 0x3401c8043007e 0x1201cc023000a)) (q (w 0x13dc1d940478436 0x1a1c35f83c7025a 0x1b24607805700ba 0x342e484030bc2) (w 0xfc06e80450006 0x11c01186c1000a 0x1601c80050062 0xb405b80290451))) (q (q (w 0x8e00181270782 0x632002c0050d95 0x1413f800d199e 0x150c23b875c8053) (w 0xbf40088a5507da 0xa435f82b50012 0x9fc36081f50d92 0x1b1c361869f017e)) (q (w 0x1b34002800d0922 0x254c14b40098006 0x9fc00687550ef6 0x3402086ed0012) (w 0x3c4d980048013 0x1410d8009000b 0x1aac00386b6800b 0x3600281208013))))) (q (q (q (q (w 0x22008c6cd009e 0x3540194009800a 0x762014c003013e 0x1b3a019c0050022) (w 0x30540844039800a 0x172406180830046 0xdd43b240238d3e 0xa5c0db82510e2e)) (q (w 0x1a1c08c8b5f141e 0x1b3c11a86cb043a 0xba42568c09120a 0x8c35f869f000a) (w 0x714019801f0d8a 0x14007800d0062 0x375a011c00d175a 0xc4f881c71332))) (q (q (w 0x20410086848063 0x4bc3598925055a 0x1ac4106801f0d8a 0x402786cd0046) (w 0x83417d403f8006 0xb41a28bb30d92 0xfc0138083016e 0x402786cd0046)) (q (w 0x161a013c039001a 0x1b2c10585511a82 0xc436386c90972 0x1b34061802d0052) (w 0x1a7c0018001009e 0x9c011801f0d8a 0x4006804f0d9a 0x224208401f8072)))) (q (q (q (w 0x82c04784671856 0x2eb4006402381ba 0x257c44f401f803e 0xa600f86bc804f) (w 0xa8c03780d90eb5 0x73409380d70036 0x71401c80290d7e 0x1aa00dc0050d96)) (q (w 0x1e144c686230026 0x45c22486e510ee 0x1b3401e800f0a1e 0x714014800d009e) (w 0xda018c0050036 0x5bc364403f803e 0xdc3658023008b 0xe400f80070d86))) (q (q (w 0x112404686cc8047 0x2408b849b0862 0x36fc01e4047802a 0xe7401c8029008e) (w 0xda011c0310046 0x1b0c36283a3008a 0xc601c801f000e 0x37400b8b450d31)) (q (w 0x5401887370d66 0x1c361801b0052 0x31200dc0230072 0x8c36240318f0a) (w 0x10e0218144808b 0x25a4553853f0aed 0x4c018843d08a2 0x12b45198a231a5e)))))) (q (q (q (q (q (w 0x26f401040138a1e 0x284005807b0606 0x9a005c20d004a 0x1cac0058431093a) (w 0x1c3450c83b10026 0x54003818f0012 0x1a9a005c003000a 0xec2009c01503c6)) (q (w 0x44c07840219ab6 0x3740108078804b 0x1400f800b0026 0x7c01480450086) (w 0x1c00d8023038a 0x102a005c0050072 0xbc41748aa10572 0x12b428f8c031466))) (q (q (w 0xe4c20740138a1e 0x841588cfe8043 0x4c56382b91b3a 0x143c11a86a501ba) (w 0x7c37e8701006a 0xe40038023038a 0xc002801b0016 0x1b1400b86868027)) (q (w 0x4e401f80dd168a 0x8c01c800b0026 0x2c1f580008017 0x140e2400b8072) (w 0x4401d86c48027 0xe32008c03d0026 0x14e4194858d02fe 0xee40538dd100e6)))) (q (q (q (w 0x5410e8b1b0aae 0x2dc1a284851766 0x1b2c001800b005a 0xe40088139009e) (w 0x46009869f0d7e 0xdac503834d0ba1 0x1b3422485671116 0x13c06e88591402)) (q (w 0xc00580110116 0x26d40f740158d8a 0xc002800b0d8e 0x12cc29d855902f6) (w 0x7b413b84b70386 0xec408888b5052e 0xe400880030016 0x1a1a00bc6cb002a))) (q (q (w 0x3d402b86bd025a 0x3041d881111432 0xe400880170016 0x140e286bf002a) (w 0x4e4027805e8023 0xdc00ac0390d8a 0x1b146ea800a802f 0x140e28011002e)) (q (w 0x2c680860c802f 0x1a7c0168d410446 0xdc00b80390026 0x76241801c8037) (w 0x7402e8a1901e5 0x714005831501da 0x6c00b80110072 0x1b32008c6cb000a))))) (q (q (q (q (w 0x1c045801901fa 0x2c001829101da 0x2e401582a0800f 0x1e002800b000e) (w 0x5600280150389 0x13c34080c30011 0x8d400740098006 0x15b400486cd0d3e)) (q (w 0x2600980150022 0x1404580fd02a5 0x4439d80030016 0x2e2009c0050012) (w 0x1400580030116 0x2400380108007 0xac00640078026 0x2400580110922))) (q (q (w 0x140e280070066 0x15da004c037000f 0xbc2a78659021a 0x1428781f103fe) (w 0x23d40e240138016 0x5600280090006 0x4c0d486531935 0x143c00381f703e2)) (q (w 0x4e00580050022 0x43c1d288db0581 0x4c2bc857d00a2 0x335c009c025158e) (w 0x3c2878dbf00a6 0x37400a8011000e 0x1400580090006 0x5463b8002802b)))) (q (q (w 0x102001c00b0012 0x4a00ac003000e 0x124400380dd00a6 0x340048cd70006) (w 0x54008800f0a1e 0x2a001c0050016 0x24006800318ee 0x401c400387d6)) (w 0x6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h28 h30 h44 h52 h58 h59 h60 h64 h79 h91 h92 h108 h122 h123 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u27 := (R (R (R Z3965 u15 15) u79 79) u91 91)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1202,(R (R Z2169 u108 108) u122 122),Z3319⟩,⟨Z186,Z1562,Z2413,Z3868⟩,⟨(R Z612 u92 92),Z1800,Z2689,Z4071⟩,⟨Z990,(R u101 Z1988 101),Z2888,Z990⟩⟩,⟨⟨(R u65 Z69 65),Z1231,(R u37 Z2284 37),Z3495⟩,⟨Z399,(R Z1653 u92 92),(R Z2483 u108 108),Z3922⟩,⟨Z795,(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2778 u53 53),Z4120⟩,⟨(R Z1039 u92 92),Z2030,(R u121 Z2939 121),(R Z1039 u92 92)⟩⟩,⟨⟨(R u65 Z129 65),Z1331,Z2341,Z3633⟩,⟨Z489,(R Z1734 u33 33),(R (R (R Z2567 u52 52) u58 58) u178 178),(R (R Z3970 u15 15) u79 79)⟩,⟨Z903,(R u101 Z1891 101),Z2813,Z4146⟩,⟨(R u85 Z1107 85),Z2054,(R u121 Z3138 121),(R u85 Z1107 85)⟩⟩,⟨⟨Z163,(R u85 Z1482 85),(R Z2377 u78 78),Z3752⟩,⟨(R u27 Z532 27),Z1765,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4032⟩,⟨(R u27 Z941 27),(R u101 Z1938 101),Z2851,(R u27 Z941 27)⟩,⟨(R u85 Z1159 85),(R u121 Z2096 121),Z3211,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1215,Z2188,Z3327⟩,⟨Z190,Z1583,Z2425,Z3901⟩,⟨(R (R Z617 u92 92) u108 108),Z1810,(R Z2697 u124 124),Z4078⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1998 101),(R Z2907 u128 128),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z88,(R u57 Z1242 57),(R u101 Z2310 101),Z3505⟩,⟨Z403,(R (R Z1657 u92 92) u128 128),(R (R Z2487 u108 108) u128 128),Z3929⟩,⟨Z821,Z1847,Z2793,Z4125⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2042,(R u121 Z2943 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z149,(R Z1339 u122 122),(R u14 Z2345 14),Z3644⟩,⟨Z501,Z1750,Z2586,(R (R Z3974 u15 15) u79 79)⟩,⟨Z920,(R u37 Z1906 37),Z2824,Z4153⟩,⟨(R u85 Z1112 85),Z2059,Z3158,(R u85 Z1112 85)⟩⟩,⟨⟨Z174,Z1533,Z2383,Z3774⟩,⟨(R (R Z559 u79 79) u91 91),Z1773,(R Z2642 u123 123),Z4039⟩,⟨Z946,(R u37 Z1959 37),(R Z2856 u117 117),Z946⟩,⟨(R u85 Z1169 85),(R u121 Z2109 121),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1219,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3359⟩,⟨(R (R Z298 u69 69) u78 78),Z1606,Z2435,Z3908⟩,⟨Z777,(R Z1815 u97 97),Z2765,Z4106⟩,⟨Z1016,Z2016,(R Z2911 u128 128),Z1016⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1268 121),Z2329,Z3522⟩,⟨(R u65 Z434 65),Z1724,(R u121 Z2516 121),Z3933⟩,⟨(R (R Z825 u78 78) u79 79),Z1867,Z2797,Z4132⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2046,(R u57 Z3106 57),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z155,(R u27 Z1358 27),(R u14 Z2349 14),Z3661⟩,⟨(R Z510 u78 78),Z1754,(R Z2592 u122 122),Z4017⟩,⟨Z925,(R u37 Z1911 37),Z2837,Z925⟩,⟨(R u21 Z1131 21),Z2063,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u21 Z1131 21)⟩⟩,⟨⟨Z178,Z1544,Z2390,Z3817⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1785,Z2674,Z4043⟩,⟨Z968,(R u37 Z1970 37),Z2863,Z968⟩,⟨Z1189,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3257,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1225,(R (R Z2221 u108 108) u123 123),Z3430⟩,⟨(R (R Z352 u69 69) u79 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3914⟩,⟨(R u14 Z791 14),Z1822,Z2770,Z4113⟩,⟨Z1031,Z2023,(R u57 Z2926 57),Z1031⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),Z2335,Z3546⟩,⟨(R u65 Z443 65),Z1728,Z2560,(R (R Z3963 u15 15) u79 79)⟩,⟨Z896,(R u37 Z1875 37),(R Z2804 u117 117),Z4139⟩,⟨(R u21 Z1083 21),Z2050,(R u57 Z3118 57),(R u21 Z1083 21)⟩⟩,⟨⟨Z159,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2366,Z3670⟩,⟨(R u27 Z520 27),Z1758,Z2607,Z4025⟩,⟨(R Z930 u81 81),(R u101 Z1934 101),Z2841,(R Z930 u81 81)⟩,⟨(R u21 Z1144 21),(R u57 Z2074 57),(R (R Z3206 u122 122) u128 128),(R u21 Z1144 21)⟩⟩,⟨⟨Z182,(R u27 Z1554 27),(R Z2406 u15 15),Z3824⟩,⟨Z592,Z1796,Z2680,Z4067⟩,⟨(R (R Z983 u81 81) u91 91),(R Z1983 u167 167),(R (R (R Z2881 u52 52) u64 64) u184 184),(R (R Z983 u81 81) u91 91)⟩,⟨Z1197,(R (R Z2164 u108 108) u122 122),(R (R Z3262 u123 123) u128 128),Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1203,Z2170,Z3321⟩,⟨Z187,(R u27 Z1566 27),Z2414,Z3871⟩,⟨(R (R Z614 u92 92) u108 108),Z1801,Z2692,Z4072⟩,⟨Z992,(R u101 Z1995 101),Z2889,Z992⟩⟩,⟨⟨(R u65 Z70 65),Z1232,(R u37 Z2287 37),Z3496⟩,⟨Z400,(R (R Z1654 u92 92) u128 128),(R (R Z2484 u108 108) u128 128),Z3923⟩,⟨Z796,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2790,Z4122⟩,⟨(R Z1040 u92 92),Z2031,(R u121 Z2940 121),(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1336 u92 92) u122 122),(R u14 Z2342 14),Z3635⟩,⟨Z495,(R Z1735 u33 33),Z2579,(R (R Z3971 u15 15) u79 79)⟩,⟨(R Z904 u17 17),(R u101 Z1895 101),Z2814,Z4147⟩,⟨(R u85 Z1109 85),Z2055,(R u121 Z3143 121),(R u85 Z1109 85)⟩⟩,⟨⟨Z164,(R u85 Z1488 85),(R Z2379 u78 78),Z3755⟩,⟨(R Z534 u15 15),Z1770,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4033⟩,⟨Z943,(R u101 Z1939 101),Z2852,Z943⟩,⟨(R u85 Z1166 85),(R u121 Z2100 121),Z3225,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1216,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3328⟩,⟨(R Z270 u5 5),Z1588,(R Z2430 u79 79),Z3903⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1811,(R Z2698 u124 124),Z4103⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z2000 101),Z2908,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1245 57),(R u101 Z2311 101),Z3517⟩,⟨Z404,(R (R Z1658 u92 92) u128 128),Z2488,Z3930⟩,⟨Z822,Z1856,Z2794,Z4126⟩,⟨(R u85 Z1060 85),Z2043,(R u121 Z2944 121),(R u85 Z1060 85)⟩⟩,⟨⟨Z150,(R (R Z1340 u92 92) u122 122),Z2346,Z3645⟩,⟨Z505,Z1751,(R Z2588 u122 122),(R (R Z3977 u15 15) u79 79)⟩,⟨Z922,(R u37 Z1907 37),(R Z2829 u53 53),Z4163⟩,⟨Z1128,Z2060,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1128⟩⟩,⟨⟨Z175,Z1537,Z2385,Z3810⟩,⟨(R (R Z564 u79 79) u91 91),Z1774,(R Z2644 u123 123),Z4040⟩,⟨(R u27 Z954 27),(R u37 Z1960 37),(R Z2858 u117 117),(R u27 Z954 27)⟩,⟨(R u85 Z1170 85),Z2117,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1221,(R (R Z2217 u108 108) u123 123),Z3373⟩,⟨Z332,Z1614,Z2439,Z3909⟩,⟨(R u14 Z788 14),(R Z1817 u97 97),Z2766,Z4107⟩,⟨Z1018,Z2017,(R u57 Z2923 57),Z1018⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1271 121),Z2330,Z3524⟩,⟨(R u65 Z437 65),Z1725,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3936⟩,⟨(R (R Z827 u78 78) u79 79),(R Z1868 u108 108),Z2798,Z4133⟩,⟨Z1076,Z2047,(R u57 Z3111 57),Z1076⟩⟩,⟨⟨Z156,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2356,Z3663⟩,⟨Z512,Z1755,(R Z2593 u122 122),Z4019⟩,⟨Z926,(R u37 Z1913 37),Z2838,Z926⟩,⟨(R u21 Z1133 21),Z2064,Z3193,(R u21 Z1133 21)⟩⟩,⟨⟨Z179,(R Z1547 u78 78),Z2394,Z3820⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R Z1787 u33 33),Z2676,Z4046⟩,⟨Z969,(R u37 Z1971 37),Z2869,Z969⟩,⟨Z1191,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R (R Z3258 u123 123) u128 128),Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1226,(R Z2222 u123 123),Z3488⟩,⟨Z353,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3916⟩,⟨(R u14 Z792 14),Z1825,Z2771,Z4115⟩,⟨Z1034,Z2025,(R u57 Z2927 57),Z1034⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u14 Z2336 14),Z3610⟩,⟨(R u65 Z447 65),Z1729,(R (R (R Z2562 u52 52) u58 58) u178 178),(R (R Z3964 u15 15) u79 79)⟩,⟨Z897,(R u37 Z1879 37),Z2806,Z4140⟩,⟨(R u85 Z1103 85),Z2051,(R Z3129 u53 53),(R u85 Z1103 85)⟩⟩,⟨⟨Z160,(R u21 Z1462 21),Z2367,Z3690⟩,⟨Z521,(R Z1760 u97 97),Z2610,Z4026⟩,⟨(R Z932 u81 81),(R u101 Z1935 101),Z2842,(R Z932 u81 81)⟩,⟨(R u85 Z1156 85),(R u57 Z2076 57),(R (R Z3207 u122 122) u128 128),(R u85 Z1156 85)⟩⟩,⟨⟨Z183,Z1557,(R Z2408 u15 15),Z3825⟩,⟨Z593,Z1797,Z2683,Z4068⟩,⟨(R (R Z984 u81 81) u91 91),(R u101 Z1985 101),(R (R (R Z2884 u52 52) u64 64) u184 184),(R (R Z984 u81 81) u91 91)⟩,⟨Z1199,(R (R Z2166 u108 108) u122 122),(R Z3263 u123 123),Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1206,Z2181,Z3322⟩,⟨Z188,(R u27 Z1571 27),Z2416,Z3895⟩,⟨(R (R Z615 u92 92) u108 108),Z1808,(R Z2694 u124 124),Z4075⟩,⟨Z995,(R u101 Z1996 101),Z2901,Z995⟩⟩,⟨⟨(R u65 Z71 65),Z1235,(R u37 Z2291 37),Z3500⟩,⟨Z401,(R (R Z1655 u92 92) u128 128),(R Z2485 u128 128),Z3925⟩,⟨Z797,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2791,Z4123⟩,⟨(R Z1041 u92 92),Z2033,(R u121 Z2941 121),(R Z1041 u92 92)⟩⟩,⟨⟨Z139,(R (R Z1337 u92 92) u122 122),Z2343,Z3639⟩,⟨Z499,(R Z1737 u33 33),Z2580,(R (R Z3972 u15 15) u79 79)⟩,⟨(R Z906 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2815,Z4150⟩,⟨(R u85 Z1110 85),Z2056,(R u121 Z3144 121),(R u85 Z1110 85)⟩⟩,⟨⟨Z172,Z1527,(R Z2380 u78 78),Z3756⟩,⟨Z542,Z1771,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4035⟩,⟨(R u27 Z944 27),(R u101 Z1941 101),(R Z2853 u117 117),(R u27 Z944 27)⟩,⟨(R u85 Z1167 85),(R u121 Z2102 121),Z3227,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨Z35,Z1217,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3351⟩,⟨Z285,(R (R Z1600 u79 79) u91 91),(R Z2432 u79 79),Z3906⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R Z1813 u97 97),Z2753,Z4104⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2009,(R Z2909 u128 128),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z91 1),(R u57 (R u27 Z1248 27) 57),(R u101 Z2313 101),Z3519⟩,⟨Z405,Z1712,(R u57 Z2490 57),Z3931⟩,⟨Z823,(R Z1865 u108 108),Z2795,Z4129⟩,⟨(R u85 Z1062 85),Z2044,(R (R (R u121 Z2945 121) u122 122) u123 123),(R u85 Z1062 85)⟩⟩,⟨⟨Z151,(R u27 Z1352 27),(R u14 Z2347 14),Z3649⟩,⟨(R Z506 u78 78),Z1752,(R Z2589 u122 122),(R (R Z3979 u15 15) u79 79)⟩,⟨Z923,(R u37 Z1908 37),(R Z2830 u53 53),Z4164⟩,⟨Z1129,Z2061,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z1129⟩⟩,⟨⟨Z176,Z1539,Z2387,Z3811⟩,⟨Z565,Z1775,(R Z2645 u123 123),Z4041⟩,⟨(R u27 Z956 27),(R u37 Z1961 37),Z2859,(R u27 Z956 27)⟩,⟨Z1182,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1222,(R (R Z2219 u108 108) u123 123),Z3424⟩,⟨Z333,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3910⟩,⟨(R u14 Z789 14),Z1818,Z2767,Z4110⟩,⟨Z1019,Z2019,(R u57 Z2924 57),Z1019⟩⟩,⟨⟨(R u1 Z104 1),Z1288,Z2332,Z3525⟩,⟨(R u65 Z440 65),Z1726,Z2541,Z3938⟩,⟨Z883,(R Z1869 u108 108),(R Z2802 u117 117),Z4134⟩,⟨(R u21 Z1077 21),Z2048,(R u57 Z3112 57),(R u21 Z1077 21)⟩⟩,⟨⟨Z157,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2358,Z3665⟩,⟨(R u27 Z515 27),Z1756,Z2594,Z4022⟩,⟨Z927,(R u101 Z1932 101),Z2839,Z927⟩,⟨(R u21 Z1140 21),(R u57 Z2067 57),Z3204,(R u21 Z1140 21)⟩⟩,⟨⟨Z180,(R Z1550 u78 78),Z2399,Z3821⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1788 u33 33),Z2677,Z4048⟩,⟨Z972,(R u37 Z1972 37),Z2875,Z972⟩,⟨Z1193,Z2152,(R (R Z3259 u123 123) u128 128),Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1227,Z2276,Z3489⟩,⟨Z373,Z1635,Z2465,Z3917⟩,⟨(R u14 Z793 14),(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2776 u53 53),Z4116⟩,⟨(R Z1036 u92 92),Z2028,(R u57 Z2928 57),(R Z1036 u92 92)⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R u14 Z2339 14),Z3613⟩,⟨Z455,Z1730,(R (R (R Z2563 u52 52) u58 58) u178 178),(R (R Z3966 u15 15) u79 79)⟩,⟨Z898,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2811,Z4141⟩,⟨(R u85 Z1104 85),Z2052,(R u121 Z3132 121),(R u85 Z1104 85)⟩⟩,⟨⟨Z161,(R u85 Z1475 85),Z2369,Z3691⟩,⟨(R u27 Z522 27),(R Z1761 u97 97),Z2613,Z4027⟩,⟨(R Z934 u81 81),(R u101 Z1936 101),Z2849,(R Z934 u81 81)⟩,⟨(R u85 Z1157 85),(R u57 Z2080 57),(R Z3209 u122 122),(R u85 Z1157 85)⟩⟩,⟨⟨Z184,(R u27 Z1558 27),Z2409,Z3854⟩,⟨Z596,Z1798,Z2685,Z4069⟩,⟨(R (R Z988 u81 81) u91 91),(R u101 Z1986 101),(R (R (R Z2885 u52 52) u64 64) u184 184),(R (R Z988 u81 81) u91 91)⟩,⟨Z1200,(R (R Z2167 u108 108) u122 122),Z3317,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1213,Z2183,Z3325⟩,⟨Z189,(R Z1577 u15 15),Z2420,(R (R Z3897 u15 15) u79 79)⟩,⟨(R (R Z616 u92 92) u108 108),Z1809,(R Z2695 u124 124),Z4077⟩,⟨Z1001,(R u101 Z1997 101),(R Z2906 u128 128),Z1001⟩⟩,⟨⟨Z87,(R u57 (R u27 Z1239 27) 57),(R u101 Z2304 101),Z3501⟩,⟨Z402,(R Z1656 u128 128),(R (R Z2486 u108 108) u128 128),Z3928⟩,⟨Z820,Z1845,Z2792,Z4124⟩,⟨(R u21 Z1050 21),Z2034,(R u121 Z2942 121),(R u21 Z1050 21)⟩⟩,⟨⟨Z141,(R (R Z1338 u92 92) u122 122),(R u14 Z2344 14),Z3641⟩,⟨Z500,Z1749,Z2583,(R (R Z3973 u15 15) u79 79)⟩,⟨(R Z908 u17 17),Z1905,Z2823,Z4152⟩,⟨(R u85 Z1111 85),Z2057,(R u121 Z3150 121),(R u85 Z1111 85)⟩⟩,⟨⟨Z173,Z1530,Z2382,Z3773⟩,⟨Z547,Z1772,(R Z2641 u123 123),Z4038⟩,⟨(R u27 Z945 27),Z1958,(R Z2855 u117 117),(R u27 Z945 27)⟩,⟨(R u85 Z1168 85),(R u121 Z2106 121),Z3231,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1218,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3352⟩,⟨(R (R Z297 u69 69) u78 78),(R (R Z1605 u79 79) u91 91),(R Z2434 u79 79),Z3907⟩,⟨(R (R u14 (R Z693 u10 10) 14) u142 142),(R Z1814 u97 97),Z2764,Z4105⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2011,(R Z2910 u128 128),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z92 1),(R u57 (R u27 Z1251 27) 57),Z2325,Z3521⟩,⟨(R u1 Z420 1),Z1723,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3932⟩,⟨(R (R Z824 u78 78) u79 79),(R Z1866 u108 108),Z2796,Z4131⟩,⟨(R u85 Z1066 85),Z2045,Z3105,(R u85 Z1066 85)⟩⟩,⟨⟨Z152,(R u27 Z1355 27),(R u14 Z2348 14),Z3651⟩,⟨(R Z507 u78 78),Z1753,(R Z2591 u122 122),(R (R Z3980 u15 15) u79 79)⟩,⟨Z924,(R u37 Z1910 37),(R Z2832 u53 53),Z4167⟩,⟨(R u21 Z1130 21),Z2062,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u21 Z1130 21)⟩⟩,⟨⟨Z177,Z1541,Z2388,Z3816⟩,⟨(R (R (R Z587 u10 10) u44 44) u140 140),Z1782,(R Z2646 u123 123),Z4042⟩,⟨(R Z959 u17 17),(R u37 Z1969 37),Z2862,(R Z959 u17 17)⟩,⟨Z1187,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191),Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1223,(R (R Z2220 u108 108) u123 123),Z3425⟩,⟨(R (R Z347 u69 69) u79 79),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3911⟩,⟨(R u14 Z790 14),Z1819,Z2768,Z4112⟩,⟨Z1027,Z2022,(R u57 Z2925 57),Z1027⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u14 Z2333 14),Z3545⟩,⟨(R u65 Z441 65),Z1727,Z2551,Z3939⟩,⟨Z894,(R Z1870 u108 108),(R Z2803 u117 117),Z4137⟩,⟨(R u21 Z1080 21),Z2049,(R u57 Z3117 57),(R u21 Z1080 21)⟩⟩,⟨⟨Z158,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2361,Z3668⟩,⟨Z516,Z1757,Z2606,Z4024⟩,⟨Z929,(R u101 Z1933 101),Z2840,Z929⟩,⟨(R u21 Z1142 21),(R u57 Z2070 57),(R (R Z3205 u122 122) u128 128),(R u21 Z1142 21)⟩⟩,⟨⟨Z181,Z1553,(R Z2404 u15 15),Z3823⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R Z1791 u33 33),Z2679,Z4049⟩,⟨Z981,(R u37 Z1974 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z981⟩,⟨Z1195,Z2161,(R (R Z3260 u123 123) u128 128),Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1229,(R u37 Z2278 37),Z3491⟩,⟨Z396,Z1646,(R (R Z2482 u108 108) u128 128),(R (R Z3919 u15 15) u79 79)⟩,⟨Z794,(R (R Z1841 u52 52) u164 164),(R Z2777 u53 53),Z4117⟩,⟨(R Z1037 u92 92),Z2029,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z1037 u92 92)⟩⟩,⟨⟨(R u65 Z128 65),Z1320,Z2340,Z3632⟩,⟨Z488,Z1732,(R (R (R Z2565 u52 52) u58 58) u178 178),(R (R Z3969 u15 15) u79 79)⟩,⟨Z899,(R u101 Z1889 101),Z2812,Z4144⟩,⟨(R u85 Z1106 85),Z2053,(R u121 Z3137 121),(R u85 Z1106 85)⟩⟩,⟨⟨Z162,(R u85 Z1481 85),Z2372,Z3694⟩,⟨(R u27 Z528 27),(R Z1763 u97 97),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4030⟩,⟨Z936,(R u101 Z1937 101),Z2850,Z936⟩,⟨(R u85 Z1158 85),(R u121 Z2093 121),(R (R Z3210 u122 122) u128 128),(R u85 Z1158 85)⟩⟩,⟨⟨Z185,(R u27 Z1560 27),Z2411,Z3866⟩,⟨Z602,Z1799,Z2686,Z4070⟩,⟨Z989,(R u101 Z1987 101),Z2886,Z989⟩,⟨Z1201,(R Z2168 u122 122),Z3318,Z1201⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
