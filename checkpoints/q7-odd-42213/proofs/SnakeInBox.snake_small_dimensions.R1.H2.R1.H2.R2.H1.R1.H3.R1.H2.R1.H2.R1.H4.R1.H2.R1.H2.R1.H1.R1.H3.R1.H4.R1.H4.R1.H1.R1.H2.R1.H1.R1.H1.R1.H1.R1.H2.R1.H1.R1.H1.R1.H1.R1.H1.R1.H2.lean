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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123159664394326) (lf 57349) (lf 57349)) (lf 15906218149) (lf 53331750395977) (lf 62129722499121)) (node (lf 110510650499205) (lf 12550840499) (lf 122060220809366) (lf 140204511707358)) (node (lf 10268893331) (lf 35738289045536) (lf 1144037465621479630) (lf 3227973)) (node (lf 99517145063557) (lf 40136939708425) (lf 132506789388457) (lf 117657945423896))) (node (node (node (lf 13221568645) (lf 138553901154406) (lf 13221568645) (lf 13221568645)) (lf 12819226791) (lf 132505178595473) (lf 811091)) (node (lf 112711552835717) (lf 103366241058964) (lf 9224371956933029675162) (lf 3211529)) (node (lf 88520954912905) (lf 46734143692805) (lf 1013431976714698912) (lf 3244369)) (node (lf 96218610196615) (lf 745549) (lf 68726792429613) (lf 1966192))) (node (node (lf 11208302727) (lf 62126769446957) (lf 6107619411) (lf 8523833403)) (node (lf 7674638247921714299016) (lf 16845889723) (lf 8389369941) (lf 3178789)) (node (lf 2214797329) (lf 125908377182341) (lf 130307766132901) (lf 3342701)) (node (lf 22542538801160) (lf 15906513101) (lf 1135039063399170220) (lf 116560312827956))) (node (node (lf 40133852209157) (lf 132503030833321) (lf 120960574963908) (lf 139104127525053)) (node (lf 117108257235091) (lf 69823350956079) (lf 53332690001999) (lf 3326251)) (node (lf 123156108083344) (lf 118211393167559) (lf 131407277777095) (lf 105562780467216)) (node (lf 483375) (lf 7449731087) (lf 132507192058031) (lf 139650862661696)))) (node (node (node (node (lf 1106053) (lf 138552827412566) (lf 1106053) (lf 1106053)) (lf 8707709976289488437388) (lf 62128917192777) (lf 62129655382064)) (node (lf 92919001391241) (lf 12550824083) (lf 1794139) (lf 1148555359906676926)) (node (lf 14429659287) (lf 106115691323553) (lf 53332690051105) (lf 3211591)) (node (lf 125906229502117) (lf 40136872591368) (lf 1080992019110461608) (lf 131951596797976))) (node (node (node (lf 13221666949) (lf 139654889193596) (lf 13221666949) (lf 13221666949)) (lf 16040583343) (lf 132506252353741) (lf 2056419)) (node (lf 113809185431687) (lf 12752142486) (lf 6510321755) (lf 3244301)) (node (lf 84122707067016) (lf 11953868503918762827780) (lf 6913040483) (lf 3211615)) (node (lf 127004935774343) (lf 1794253) (lf 13429788191944442740780) (lf 105564391079976))) (node (node (lf 13355835527) (lf 62126769446929) (lf 14295916691) (lf 16980598971)) (node (lf 1204243) (lf 106115557187765) (lf 139103322218715) (lf 3326245)) (node (lf 6509830161) (lf 1026937276964839556) (lf 1062977070778040484) (lf 3285391)) (node (lf 92919941079177) (lf 15906611405) (lf 62129856897103) (lf 126455917625396))) (node (node (lf 40134926016521) (lf 106114751733905) (lf 120960574849172) (lf 1139548160517701820)) (node (lf 117110136316053) (lf 140200686117051) (lf 69825364418639) (lf 3309873)) (node (lf 29140078370853) (lf 118210990497927) (lf 1071984270166999238) (lf 123154966773776)) (node (lf 1532079) (lf 16040730831) (lf 140203773452495) (lf 125357748158536)))) (node (node (node (node (lf 1089541) (lf 131956428636256) (lf 1089541) (lf 1089541)) (lf 7449485359) (lf 101553310987325458780586000) (lf 1085498367919587536)) (node (lf 6198790635083801870468) (lf 3557179428) (lf 6376087579) (lf 3227907)) (node (lf 1253401) (lf 106115624304800) (lf 53332622835744) (lf 3162443)) (node (lf 1026915284316102788) (lf 128106595131529) (lf 1941613) (lf 1474612))) (node (node (lf 1543577607) (lf 35737416622121) (lf 132505178546321) (lf 1859763)) (node (lf 113261375774854) (lf 4228341811) (lf 53332555767885) (lf 3211543)) (node (lf 12483518610) (lf 125907840344261) (lf 1876069) (lf 3342687)) (node (lf 1035923583082487942) (lf 6241787981) (lf 139104396091597) (lf 123156577386536))) (node (node (lf 7305658333200028598407) (lf 106114751783081) (lf 1744981) (lf 1144052860663316666)) (node (lf 10134659219) (lf 139101174472885) (lf 139103322218701) (lf 3260711)) (node (lf 53330676293657) (lf 56630687899719) (lf 1892455) (lf 3162491)) (node (lf 792726454291169416) (lf 1695823) (lf 62129856700463) (lf 109964048269376))) (node (node (lf 84122371432583) (lf 8855301943827497320616) (lf 51682885648454) (lf 69826438225983)) (node (lf 954862087250813074) (lf 17114325179) (lf 123710025195735) (lf 3162431)) (node (lf 55528088969221) (lf 127007486173319) (lf 1071983720075411622) (lf 138548129792016)) (node (lf 7315267629) (lf 16040845519) (lf 1144046262788341966) (lf 139651399532616)))) (node (node (node (node (lf 4630814725) (lf 131956697071716) (lf 4630814725) (lf 4630814725)) (lf 11879702695) (lf 132505178595529) (lf 1085497268139327664)) (node (lf 7379454317793767399556) (lf 103366241173668) (lf 14967070931) (lf 3318163)) (node (lf 17593863946248) (lf 1613893) (lf 123709890896033) (lf 3293515)) (node (lf 56627600613383) (lf 1044945627757707400) (lf 68727060930637) (lf 1753174))) (node (node (lf 4764917767) (lf 62125695688721) (lf 1728595) (lf 8523849851)) (node (lf 2951623176328392572936) (lf 12685107379) (lf 6510321741) (lf 3326231)) (node (lf 50579682574348) (lf 125907571875973) (lf 59380406698052) (lf 3342691)) (node (lf 26940786663433) (lf 5167947789) (lf 139104127590573) (lf 138549740404776))) (node (node (lf 40133852209159) (lf 132504104607919) (lf 6174711876) (lf 8389607516)) (node (lf 10403111059) (lf 1135012671898730668) (lf 1135028616763703500) (lf 3195179)) (node (lf 123705863905425) (lf 56630687883271) (lf 60480052543558) (lf 83572547584016)) (node (lf 1044931881915957384) (lf 6375989319) (lf 13503584177088541343790) (lf 125357211287616))) (node (node (lf 110511187370119) (lf 3959857203) (lf 122609976631495) (lf 69826371108926)) (node (lf 47830433718291) (lf 35738356162593) (lf 140202833862863) (lf 3326271)) (node (lf 10773348927599370608644) (lf 1035945575462789254) (lf 132506789404873) (lf 98966247473176)) (node (lf 12685025453) (lf 53331750412361) (lf 1974385) (lf 126458065109076))))) (node (node (node (node (node (lf 155653) (lf 125358687682646) (lf 155653) (lf 155653)) (lf 12684992653) (lf 62127843418185) (lf 62129789829200)) (node (lf 92919001325701) (lf 12148170899) (lf 118211594469526) (lf 140204511707326)) (node (lf 118207768879251) (lf 4362469408) (lf 1144036915530088654) (lf 3293509)) (node (lf 125906229469349) (lf 44535120453641) (lf 128108474212521) (lf 123155503644696))) (node (node (node (lf 10000375941) (lf 139653412798566) (lf 10000375941) (lf 10000375941)) (lf 11745419407) (lf 123709085556937) (lf 811059)) (node (lf 112161729937549) (lf 12819259543) (lf 1810525) (lf 3326217)) (node (lf 720660063086346376) (lf 55530236715013) (lf 123709957996704) (lf 3293521)) (node (lf 127005338443943) (lf 745551) (lf 68726792233005) (lf 2064508))) (node (node (lf 13355786375) (lf 35737416572945) (lf 5839151123) (lf 13946306041455445753914)) (node (lf 7674638256168252850316) (lf 12550824091) (lf 8389369933) (lf 3195173)) (node (lf 4362346521) (lf 1026937276964864197) (lf 128108474179749) (lf 3162479)) (node (lf 26391030841352) (lf 14832738501) (lf 1135037413527748780) (lf 117659824472116))) (node (node (lf 40134925950981) (lf 106114751766673) (lf 120960574963860) (lf 139105000063196)) (node (lf 117110136283283) (lf 1432179870104240174) (lf 69825498701911) (lf 3178801)) (node (lf 123158188531864) (lf 127007486189767) (lf 128108608413863) (lf 109960827043856)) (node (lf 163831125229612) (lf 4058707078566841466894) (lf 140203907735759) (lf 116561655005256)))) (node (node (node (node (lf 1204357) (lf 139652339056726) (lf 1204357) (lf 1204357)) (lf 1433647) (lf 53331750363153) (lf 132507192107217)) (node (lf 110511187435657) (lf 1482805) (lf 6376104027) (lf 3162371)) (node (lf 14429642899) (lf 106115557105825) (lf 53332689952801) (lf 3227975)) (node (lf 125905692565637) (lf 43985364631560) (lf 1049465172316979368) (lf 138548666662936))) (node (node (lf 13221798021) (lf 16040452239) (lf 123709085556881) (lf 2056403)) (node (lf 113811198713999) (lf 11946737814) (lf 68725718605909) (lf 3293453)) (node (lf 87971199107208) (lf 11953940561512800755716) (lf 194620404039779) (lf 3277151)) (node (lf 15503581351) (lf 1794255) (lf 139104396091621) (lf 109962437656616))) (node (node (lf 11208417415) (lf 91880723694654925561987088) (lf 14698602707) (lf 17114816731)) (node (lf 1812127763) (lf 139101174472891) (lf 139103053766869) (lf 3162407)) (node (lf 6510092321) (lf 1630279) (lf 1044961022799544484) (lf 3309935)) (node (lf 128104447402149) (lf 14832738445) (lf 62129856897071) (lf 131953475846196))) (node (node (lf 40134926082057) (lf 132504104607913) (lf 1761367) (lf 139104060407996)) (node (lf 117110136283269) (lf 12953575599) (lf 12913153249393756520526) (lf 3326257)) (node (lf 55528357437477) (lf 127007083520135) (lf 1071984270166999206) (lf 125353990062096)) (node (lf 12483674284) (lf 14966972615) (lf 140203773452463) (lf 126457259802696)))) (node (node (node (node (lf 2483101701) (lf 138553498501216) (lf 2483101701) (lf 2483101701)) (lf 4228243495) (lf 101553901283135817486237712) (lf 1085498367919587504)) (node (lf 7379382255801213173892) (lf 3557179428) (lf 14967087323) (lf 3252619)) (node (lf 17593863946248) (lf 869299194305052832) (lf 53332488618016) (lf 3195211)) (node (lf 1026919682631049348) (lf 1044949476249747652) (lf 68727060930661) (lf 1572928))) (node (node (lf 2617319431) (lf 62125695688745) (lf 132506252353681) (lf 1728691)) (node (lf 26939175837705) (lf 4228341787) (lf 68725987057749) (lf 3227927)) (node (lf 14631002258) (lf 112713432342661) (lf 59930162520101) (lf 3162467)) (node (lf 1384489) (lf 7315529805) (lf 139104396091565) (lf 125355600674856))) (node (node (lf 1122313) (lf 97318524493969) (lf 50583239802948) (lf 2072701)) (node (lf 10403094675) (lf 139101174472877) (lf 139103053717709) (lf 3309863)) (node (lf 53330676293649) (lf 47833655336967) (lf 61029808365639) (lf 3187075)) (node (lf 1044931881915957412) (lf 5436465223) (lf 69826438291535) (lf 116561118134336))) (node (node (lf 92918464454791) (lf 8855234388183685070992) (lf 51682885648406) (lf 69827176546398)) (node (lf 954862087049461892) (lf 17114325167) (lf 140202833862875) (lf 3211583)) (node (lf 55528894341157) (lf 127008023044231) (lf 132506789404901) (lf 139647641436176)) (node (lf 3020201997) (lf 16040714383) (lf 1080995317645164718) (lf 117661971955796)))) (node (node (node (node (lf 9463472261) (lf 138553766936676) (lf 9463472261) (lf 9463472261)) (lf 12819243183) (lf 114912858284177) (lf 1007715)) (node (lf 9887797121270329483268) (lf 103366241173652) (lf 16846151899) (lf 3326211)) (node (lf 2147688456) (lf 46734412161093) (lf 123709958095056) (lf 3342667)) (node (lf 1324083581899038726) (lf 1044949476249747592) (lf 68727060930605) (lf 1835104))) (node (node (lf 4765048839) (lf 35737416605737) (lf 5839167571) (lf 8389615707)) (node (lf 97317584773257) (lf 12685107355) (lf 8389402717) (lf 3244315)) (node (lf 6174277658) (lf 125908377247941) (lf 59380406698020) (lf 3178861)) (node (lf 26940786647049) (lf 7315628109) (lf 130307497500845) (lf 139649252048936))) (node (node (lf 40134925950983) (lf 132503030849681) (lf 121510330785989) (lf 8389492828)) (node (lf 14161207443) (lf 1135011022429913260) (lf 1826911) (lf 3244331)) (node (lf 123708011454617) (lf 12027664488512367419398) (lf 60480052543526) (lf 1179664)) (node (lf 1044931881915941000) (lf 7449731143) (lf 13503584176538181550126) (lf 126456722931776))) (node (node (lf 110512261111943) (lf 3557187603) (lf 118211661586583) (lf 140204578824415)) (node (lf 47830433718279) (lf 35738289045536) (lf 140202699612375) (lf 3350935)) (node (lf 99517413531813) (lf 1035945575865442438) (lf 132506789404841) (lf 105563317338136)) (node (lf 15906250925) (lf 62127843434569) (lf 62129856946257) (lf 131955623329876))))) (node (node (node (node (node (lf 155655) (lf 126458199326806) (lf 155655) (lf 155655)) (lf 15906349229) (lf 62128917192781) (lf 62129789829168)) (node (lf 110511187370117) (lf 1532083) (lf 122060220711062) (lf 140204511576254)) (node (lf 10268893319) (lf 106115691421873) (lf 1843297) (lf 3342661)) (node (lf 125905424130181) (lf 44535120437257) (lf 132506789159081) (lf 125354526933016))) (node (node (node (lf 11074117765) (lf 138554572243056) (lf 11074117765) (lf 11074117765)) (lf 16040452263) (lf 132505178579145) (lf 679987)) (node (lf 112161729912964) (lf 12819161239) (lf 53332555817045) (lf 3178765)) (node (lf 720660063086346376) (lf 55531042086981) (lf 123709823778976) (lf 3342685)) (node (lf 11342766215) (lf 181425459019852) (lf 13429734148748914294828) (lf 2080894))) (node (node (lf 10134610055) (lf 62126769446953) (lf 14430150867) (lf 17114833147)) (node (lf 7674638256168252850312) (lf 16845856923) (lf 105181121531399715726983244) (lf 3227941)) (node (lf 6509830169) (lf 954875284611965060) (lf 130307497435301) (lf 3211631)) (node (lf 26391030824968) (lf 15906480325) (lf 1957999) (lf 123157382692916))) (node (node (lf 22541666230281) (lf 132504104607917) (lf 117112082825364) (lf 139105000063164)) (node (lf 99516071190661) (lf 1432213954964701230) (lf 69825498701903) (lf 3211569)) (node (lf 123158188531856) (lf 113812943986823) (lf 131407143526599) (lf 116557896908816)) (node (lf 1433773) (lf 14027448519) (lf 140203907735727) (lf 117661166649416)))) (node (node (node (node (lf 1204359) (lf 125359358771296) (lf 1204359) (lf 1204359)) (lf 3288719399) (lf 62127843385361) (lf 132507192107185)) (node (lf 110512261177481) (lf 3557179428) (lf 8255152219) (lf 3187075)) (node (lf 14429642887) (lf 869299194305052832) (lf 53332622934096) (lf 3293511)) (node (lf 125906229436549) (lf 43985364615176) (lf 1080992019110232232) (lf 139648178307096))) (node (node (lf 7231862348606289805445) (lf 8781505959783715618958) (lf 132506252353737) (lf 2056371)) (node (lf 95667176464518) (lf 12752044182) (lf 6241869909) (lf 3211535)) (node (lf 87971199090824) (lf 11953940565911115702276) (lf 15504023779) (lf 3293535)) (node (lf 127005338427527) (lf 14631420108) (lf 132507057823949) (lf 116559507521576))) (node (node (lf 13355901063) (lf 91882494582086001678942224) (lf 14430134419) (lf 17114816699)) (node (lf 3422740499) (lf 139100906021045) (lf 123709890928845) (lf 3211559)) (node (lf 35736342700049) (lf 47834058006599) (lf 1062975421309026468) (lf 3342703)) (node (lf 97318121808009) (lf 15906480269) (lf 69826572574799) (lf 138550545711156))) (node (node (lf 79791760533807327459983364) (lf 132503030800529) (lf 47834326425623) (lf 2089087)) (node (lf 810731505810817156) (lf 17114341567) (lf 12913288357932669026382) (lf 3227955)) (node (lf 29139809902597) (lf 127008023109831) (lf 1044962122311188646) (lf 126453501706256)) (node (lf 1417261) (lf 16040714439) (lf 131407143362735) (lf 131954818023496)))) (node (node (node (node (lf 4630585349) (lf 139653010145376) (lf 4630585349) (lf 4630585349)) (lf 7449468967) (lf 101553901350691461298487312) (lf 1085498367919390896)) (node (lf 7379454313395251101828) (lf 434212) (lf 16846135515) (lf 3260675)) (node (lf 2147688470) (lf 106115624206496) (lf 123710025212065) (lf 3244363)) (node (lf 1368103) (lf 936859236700815496) (lf 62129722662989) (lf 1638472))) (node (node (lf 4764803079) (lf 35737416622097) (lf 8855378520966094717072) (lf 137454121795762)) (node (lf 44531361882121) (lf 8254906427) (lf 6510321749) (lf 3277079)) (node (lf 14631256219) (lf 125908377215173) (lf 55531981545509) (lf 3228003)) (node (lf 26940786663461) (lf 6241755205) (lf 132507057627309) (lf 126455112319016))) (node (node (lf 13745036271623) (lf 132503030849705) (lf 6174711890) (lf 68727664902236)) (node (lf 12013707411) (lf 139100905971885) (lf 1008927827197329612) (lf 3326247)) (node (lf 10625756967207516176400) (lf 56629748359175) (lf 56631493189671) (lf 3219847)) (node (lf 8560081976655523119240) (lf 6376005711) (lf 69826438291503) (lf 117660629778496))) (node (node (lf 110510650499207) (lf 8855301943827497320592) (lf 47834259308566) (lf 69827176546366)) (node (lf 954862087250813060) (lf 1144019871287689390) (lf 123710025162959) (lf 3277119)) (node (lf 55528894275589) (lf 963883583378350214) (lf 128108608659657) (lf 1245208)) (node (lf 7315234853) (lf 8781650092566125265038) (lf 1144046262788145326) (lf 123159530176596)))) (node (node (node (node (lf 10000343173) (lf 139653278580836) (lf 10000343173) (lf 10000343173)) (lf 11879702671) (lf 132506252353743) (lf 1007699)) (node (lf 95117487743109) (lf 99517749035156) (lf 14967070875) (lf 3350935)) (node (lf 88520954929301) (lf 55530505183301) (lf 1013431976714698912) (lf 3178833)) (node (lf 1324114368627269638) (lf 1044949476249731208) (lf 62129722466349) (lf 1867876))) (node (node (lf 9597689991) (lf 62125695672361) (lf 6107603027) (lf 8389615675)) (node (lf 114910844690577) (lf 16845873339) (lf 68725718556749) (lf 3277083)) (node (lf 6174228492) (lf 117111747289221) (lf 55531914428452) (lf 3195245)) (node (lf 26391030841380) (lf 14027432133) (lf 139104127393965) (lf 105565196386356))) (node (node (lf 13745036271621) (lf 106114751766697) (lf 117112149942421) (lf 139105067180253)) (node (lf 7748434236364146507923) (lf 1564735) (lf 53332690034775) (lf 3260715)) (node (lf 123708011454609) (lf 12027736546106405347334) (lf 56631426072614) (lf 92368640737296)) (node (lf 385069) (lf 5302181903) (lf 140203907735783) (lf 131954281152576))) (node (node (lf 84122371432581) (lf 1378133375302656018) (lf 122609976533143) (lf 140204578824383)) (node (lf 1252013892092182534) (lf 4362584112) (lf 140202699579599) (lf 3178821)) (node (lf 95119098552453) (lf 1646665) (lf 128108608430249) (lf 109961363914776)) (node (lf 12684992677) (lf 62128917192783) (lf 62129856946225) (lf 138552693194836))))) (node (node (node (node (node (lf 141838207991812) (lf 131955757547606) (lf 141838207991812) (lf 141838207991812)) (lf 15906218125) (lf 53331750395921) (lf 62129789599792)) (node (lf 110512261111941) (lf 1466515) (lf 999917328870719638) (lf 140203706269886)) (node (lf 118207768879239) (lf 106115691421857) (lf 53332690051153) (lf 3162439)) (node (lf 99517413499013) (lf 43985364631620) (lf 1080992019110461640) (lf 126454038577176))) (node (node (node (lf 11074183301) (lf 139654083887216) (lf 11074183301) (lf 11074183301)) (lf 12819226767) (lf 114912724066449) (lf 67076786634802)) (node (lf 1216014783430647814) (lf 12752142502) (lf 68725987057755) (lf 3195149)) (node (lf 87971199107220) (lf 55531042021381) (lf 1859683) (lf 3162463)) (node (lf 15503532199) (lf 1695949) (lf 13429788193594314162220) (lf 98967321215016))) (node (node (lf 11208351879) (lf 62125695639569) (lf 14698586323) (lf 16980599003)) (node (lf 7674638256168252833928) (lf 9224227824150620029082) (lf 123709890978005) (lf 3309861)) (node (lf 4362346513) (lf 1026932878649892996) (lf 1062977070778040516) (lf 3244399)) (node (lf 97318121824421) (lf 13758931085) (lf 69826572574823) (lf 125356405981236))) (node (node (lf 40133852274697) (lf 132503030833297) (lf 990909030104334484) (lf 139104999932092)) (node (lf 117108257235077) (lf 12953575611) (lf 69825364451415) (lf 3244337)) (node (lf 1351717) (lf 127008023060679) (lf 131407143297191) (lf 117657408552976)) (node (lf 1532077) (lf 14966989007) (lf 132507191861423) (lf 123158724870216)))) (node (node (node (node (lf 9798992004) (lf 126458870415456) (lf 9798992004) (lf 9798992004)) (lf 4228259887) (lf 62128917192721) (lf 132507057660081)) (node (lf 110512261243017) (lf 434226) (lf 6376087635) (lf 3195139)) (node (lf 963853893275631750) (lf 106115624304816) (lf 53332622934048) (lf 3342663)) (node (lf 810742502202318980) (lf 128106595147913) (lf 1080992018976014504) (lf 1376296))) (node (node (lf 1105927) (lf 1450033) (lf 123709085524113) (lf 1859795)) (node (lf 113259362508934) (lf 104465551376534) (lf 8389369947) (lf 3162391)) (node (lf 1270064576834265106) (lf 117111747322053) (lf 15436906723) (lf 3318163)) (node (lf 15503515783) (lf 5436448837) (lf 132507057823917) (lf 117659019165736))) (node (node (lf 13356032135) (lf 91882494649641645491191824) (lf 981902380739747986) (lf 16846119099)) (node (lf 5570224147) (lf 106115557138605) (lf 139103322218709) (lf 3227943)) (node (lf 53328528744465) (lf 56630151028807) (lf 1062977070777794724) (lf 3252619)) (node (lf 128104447385737) (lf 8707854109071898083468) (lf 69826572574767) (lf 139650057355316))) (node (node (lf 79791760605864921497911300) (lf 132504104607889) (lf 52232641372183) (lf 69827243663455)) (node (lf 954846693886673028) (lf 140200686117039) (lf 12913288357382577635406) (lf 3309875)) (node (lf 55528894308389) (lf 118211393151111) (lf 1071984270166769830) (lf 131951059927056)) (node (lf 3288703013) (lf 13893165199) (lf 140203773255855) (lf 138551887888456)))) (node (node (node (node (lf 4630618117) (lf 126459138850916) (lf 4630618117) (lf 4630618117)) (lf 7449600047) (lf 123709085573321) (lf 1085498367650955440)) (node (lf 7379454317793767399558) (lf 103915996881045) (lf 14832853147) (lf 3293443)) (node (lf 1677901832) (lf 106115489988768) (lf 123710025113761) (lf 3260747)) (node (lf 56628003282983) (lf 8560226109437932765320) (lf 62129722662957) (lf 1736788))) (node (node (lf 2617434119) (lf 62126769446959) (lf 8855446076609906966672) (lf 2056315)) (node (lf 44533509398537) (lf 12819341499) (lf 68725987057741) (lf 3293463)) (node (lf 2147696652) (lf 117111478853765) (lf 59930162274341) (lf 3309923)) (node (lf 22542605918217) (lf 7315497029) (lf 139104127590605) (lf 131952670539816))) (node (node (lf 22541666164743) (lf 106114751783057) (lf 5704925252) (lf 8389607532)) (node (lf 14161191059) (lf 864795044787683500) (lf 1135030266232520908) (lf 3162411)) (node (lf 106113677861009) (lf 56630687948871) (lf 61029808136231) (lf 3309947)) (node (lf 1044928033423917192) (lf 7449747535) (lf 13503521126143398363182) (lf 123158187999296))) (node (node (lf 92919001325703) (lf 1466419) (lf 51682885550102) (lf 69827176415294)) (node (lf 1237015) (lf 1581121) (lf 140202833862871) (lf 3309887)) (node (lf 10773348923201055662084) (lf 1035941177416278150) (lf 128108608659625) (lf 92369177608216)) (node (lf 11879686309) (lf 1712209) (lf 1144045712428351662) (lf 125358553464916)))) (node (node (node (node (lf 11074084997) (lf 131956831289446) (lf 11074084997) (lf 11074084997)) (lf 16040468655) (lf 123709085573265) (lf 1007667)) (node (lf 112711552868493) (lf 846776247694688404) (lf 16846119067) (lf 3178761)) (node (lf 88520954929289) (lf 55531042054213) (lf 123709958095008) (lf 3211601)) (node (lf 11745435815) (lf 647245) (lf 68726792429645) (lf 1884262))) (node (node (lf 10134560903) (lf 35737416605713) (lf 5704933395) (lf 8523833435)) (node (lf 7674566190327676371080) (lf 12819325083) (lf 6241820749) (lf 3211553)) (node (lf 1318945) (lf 125907840311429) (lf 59380406452260) (lf 3309933)) (node (lf 216195324652584968) (lf 14832771277) (lf 1080994217999302828) (lf 109963242962996))) (node (node (lf 22541666164741) (lf 97318390276241) (lf 121510330671253) (lf 139105067180221)) (node (lf 99516071190675) (lf 69823350956091) (lf 69825498701915) (lf 3309867)) (node (lf 105563922038928) (lf 12027736550504854511622) (lf 60480052314150) (lf 98965710602256)) (node (lf 483373) (lf 7449862223) (lf 132507192058063) (lf 138551351017536))) (node (node (lf 92918464454789) (lf 1482931) (lf 122060220809414) (lf 140203773386943)) (node (lf 1252047976952643590) (lf 4362584096) (lf 1008928926708973774) (lf 3195205)) (node (lf 125905692598437) (lf 44535120453701) (lf 132506789388489) (lf 116558433779736)) (node (lf 11611185293) (lf 62127843434513) (lf 62129856716849) (lf 139652204838996))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xeb2415c35108e1 0x9fc154482d89f6 0x20c631c8676905f 0x114a419c43b08e5) (w 0x7aa41ac6550c3a 0x19da174c2e905de 0x13f423f48378c3a 0x20ee1a884769073)) (q (w 0x19d241ec6310ad5 0x2a4060483f8b8e 0x1a02054c3ad014a 0xa41a348418c56) (w 0x198c23084630b56 0x4c2421c4470c8e 0x1894239484581a6 0x198c3158462908f))) (q (q (w 0x212e32286629093 0x1962426c43b08a9 0xd84242484f8c72 0xcdc232485189ea) (w 0x1894147485381d6 0x1b463a486d090ab 0x1f2c3e685ab0f8d 0x2166294855890af)) (q (w 0x118a42dc6450ccd 0x16ac425485d81d2 0x1eec3dc87b310bf 0x1d5438948618f6e) (w 0x29c1d286ad10c7 0x56c3cd40a78002 0x216a432c12b0d5b 0x1e2c3c6886785a2)))) (q (q (q (w 0xb5433348698ef6 0x21943eb486b8c8a 0x21b40ad879290db 0x1774341486d8256) (w 0x1e8432282ed10df 0x1e7c3d188718f4a 0x21d6310853c90e7 0x1ea43e885830fb1)) (q (w 0x21e62c1854690ef 0x120a43dc3670ad9 0x18e4339487d86ce 0x220630e867290ff) (w 0x12d422c488388e2 0x221e1978460910b 0x1992444c6390ce9 0xda4242488b8c8a))) (q (q (w 0x223e0bd81ea911b 0x11a2448c25d03d5 0x9ac18b4893865e 0x225e2168524912b) (w 0xb9244cc2dd0601 0x226e30f82790ce6 0x1ada44ec5ab0cd5 0x18b433246998d32)) (q (w 0x1f3c07487fe8d6f 0x1f2c07487fa913f 0x228e31b86769143 0xe9436f872f0e31) (w 0x69415548a583c6 0x38c141829a914f 0xf741f088829153 0xf86135830e87bb))))) (q (q (q (q (w 0xaa2455c369001d 0xb4433348ad85ba 0x78c34e86e0915f 0x22c622284628dc3) (w 0xab2459c04f03ad 0x10ec22b48b5834a 0x22e6311853c916f 0x1aca45dc64903d5)) (q (w 0xef41cd46b38e9e 0x1a7435c48bd8732 0x22fe0fb81ea8d73 0x3a460c5b10cd5) (w 0x67c15648c3850e 0x231e17881ea918b 0x23263e2815b0f79 0x232e3fa815b0fa5))) (q (q (w 0x2232466c26b03b5 0x18fc33b48cf89e2 0x234e2d5861091a3 0x128246ac6330555) (w 0x134428d48d78c8e 0x236e312845691b3 0x19e236fc6df03c5 0x6a40ec48dd8b8e)) (q (w 0xfb42fb48df8afa 0xdac46182aa91c3 0xf0c1d648e3834e 0x148c29283eb0926) (w 0x239e2e3855891cb 0x98430c48e98a52 0x40c00748eb8b66 0x40400748ed820e)))) (q (q (q (w 0x9ac0ec48ef820a 0x12ec32c48f18b0a 0x23d60b7829491e7 0xc0a47bc5930cb5) (w 0x23ee11788f9827e 0x23f61fb80530739 0x152a47fc08b0255 0x193c31a4901866a)) (q (w 0xe9443187448c9f 0x1a02482c5d71207 0x1a43ac49078c8a 0x242e3a786909213) (w 0x7aa486c0070db6 0x1c52487c2cd05aa 0x242e1d280071216 0x14ea488c74f0e29))) (q (q (w 0x138c23849138c36 0x245e2db8546922b 0xa2614486490c69 0x1a6a48cc16f0a79) (w 0xa0c06e469b8d3a 0x114c31085388d3b 0x24760fe81ea9237 0x228a48fc2850c69)) (q (w 0x5bc0de48a385ba 0x248e14281ea9243 0x18d2492c6390ca9 0x12d422a49278c8e) (w 0x1f6418f87d09253 0x24b620485129257 0x184c1f285b50759 0x7ec308492f8c2e)))))) (q (q (q (q (q (w 0x18442e189318c2e 0x24d632681ea9267 0xc0a49bc59b0cad 0x103c2884939845e) (w 0x24f618f84529277 0x115249fc3f70a25 0x1a4400349418c3a 0x86418746918d26)) (q (w 0x189422a46938442 0x86418949438522 0xf042e149458442 0x185a4a3c6130c2e) (w 0x112c327494987ee 0x252e03583888c9f 0x25363df831f0f8d 0x4524a7c6e10e99))) (q (q (w 0xedc32a495181ee 0x6ac49182a892a7 0x255e13f829892ab 0x78a4acc1a303d5) (w 0x187c147490d921a 0xe1a4aec65912b7 0x1b6c0f1495f8812 0x115430e86548db7)) (q (w 0x258e30d853892c3 0xe924b2c13f0235 0xb240f547158e2a 0x25a630e865892cf) (w 0x14c08d496b88a6 0x25be0fe829a92db 0x25c6204840f0ec5 0x25ce03580670eb9)))) (q (q (q (w 0x19da4bac5b90a91 0x1a2c00349778c3e 0x12d4287468b8d1a 0x25e60a2850e8d1b) (w 0x143a4bdc0f708ed 0xa14163497d89b6 0x2606322868292ff 0x253a4c1c20505ad)) (q (w 0x19dc10b85d705be 0xd042a5494f8ce6 0x261e2c98654930b 0x19624c4c16f0381) (w 0x9dc154498b8c3e 0x1e54035878e931b 0x26460358988931f 0x264e3d784e30f75))) (q (q (w 0x265622482870c69 0x21324cbc1a70f51 0x11142404999896a 0xb1416186349337) (w 0xe9443187288587 0x4b2431c4ef058b 0x3dc23a499d811e 0x26861218302933f)) (q (w 0x1e844d1c5930f39 0x259e1678966934b 0x11924d3c1fd05b1 0x50c18149a9888a) (w 0x26b609f82fe9357 0xa444d7c6230a75 0x26ce260884c9363 0x26d630b83c10c25))))) (q (q (q (q (w 0x70a4dbc2230161 0x18842ac49b980d6 0x259a4dec4751377 0x26fe18a831104ae) (w 0xba24e0c0d101dd 0x270e188831704c6 0x199431681f70531 0x171c33949c583f6)) (q (w 0x27262608454938f 0x272e0f281e705e9 0x273617382eb03d5 0x273e0058009021d) (w 0xb624e8c5eb03d5 0x13d423f49d3856e 0x275e2e3860693ab 0x276622584f108fd))) (q (q (w 0x276e085844d0905 0x277618f887508ad 0x277e17684f70d09 0x278603580650ec5) (w 0x156a4f1c92b08ad 0x1d5437f49e58a52 0x279e26086588dff 0x64414c49e98c72)) (q (w 0xaaa4f5c1e70502 0x17d24f6c04d009e 0x175445249ef87da 0x18842ae49f18ba6) (w 0x27d6296856a93e7 0x4aa4fbc2210361 0x27b44fb49f98082 0x42424182ab0552)))) (q (q (q (w 0x4b400f829c93ef 0x96418a49fb81ca 0x27fe30d855893fb 0x1344500c4230a49) (w 0x281620e85229407 0x281e20e84f50a45 0x15c2504c5930cad 0xaaa505c5c50696)) (q (w 0x49a506c19501ee 0x269a507c12b003a 0x269e14e829b056e 0x1a4508c40d0719) (w 0x285610c83149427 0x7aa50bc62d0535 0xc5c17382eb04ca 0x6ac1534a198622))) (q (q (w 0x14a41a8855c9437 0x287e2e28672943b 0x7aa510c4a3109d 0xbb41534a2385ce) (w 0x7400f82a0944b 0xd444f98470944f 0x28a62d5866493e7 0x22fa515c35108e9)) (q (w 0x10c2b648bf8436 0xa8414088be945b 0x1192517c3170536 0x136c4184a3181d2) (w 0x28d62e3887e9467 0x28c251bc6310531 0x87c3414a39888a 0x28f61e085249477))))))) (q (q (q (q (q (q (w 0x28fe2bf842d0c2d 0x121234dc69b000d 0x15cc2b64a4189ee 0x7ec2a64a438a5a) (w 0x291e034838c948b 0x1822524c25912cd 0x28541534a4b881a 0x6bc1554a1585d6)) (q (w 0x293e1758966949b 0x157a528c317062a 0xadc17a4a5386a2 0x17942ee81b094ab) (w 0x231a52bc683054e 0x7a416c48c785e6 0x296e0c6829c94b3 0xa9a52ec5c50d05))) (q (q (w 0xbcc3418a5f844a 0x8841554a618c8a 0x7ac531c27f105e 0x10344eb4a658c92) (w 0x20bc5318a5494cf 0x29a61b5839a94ab 0x12024b7c96f0539 0xb741564a6b89ee)) (q (w 0x171c3024a6d832a 0x914121876e94df 0x29ce10c82ac94e3 0x157253ac8c7105d) (w 0x295414d4a778a52 0x91c3c44a5584fe 0xbb44174a798eb2 0x9fc530890e94f7)))) (q (q (q (w 0x29fe49a868294fb 0x1194540c3350321 0x91c3fd4a83853a 0x91c3b14a858eca) (w 0x164c3d04a878fda 0x3400480ee9513 0x2a3602582a69517 0x118a547c40d0eb1)) (q (w 0x136c28f4a91899e 0xb4c16581ea9527 0x7940f482da952b 0x2a5410f8980952f) (w 0x2a6e31686829533 0xc5254ec52d0ad1 0x1192539c2eb14e6 0x26843ad4a9f8042))) (q (q (w 0x1a142f289349543 0x24443804aa38d0e 0x2a961958911874a 0x29265288a491431) (w 0x29461678265062d 0x198c553c6290a99 0xb4451783109553 0x1fbc18f881a945f)) (q (w 0x11e02389b69557 0x271246fc07b11bd 0x13a41ee49b785aa 0x1a5e34b800687bb) (w 0x1a347c68f000d 0x1b5c0f140078d2a 0x1b5e36c81e28d2b 0x9f20f1c6dd03c5))))) (q (q (q (q (w 0x1bbc13e46d98dda 0x1b7638883a484fb 0xe92376c7130749 0x1c641d246ef8e2e) (w 0xe9638d83a48e23 0x14aa389c7350a55 0x1cdc29547178e72 0x14ae399852a8e33)) (q (w 0x190a38dc7570c85 0x1d4c37846438ea2 0x1abe3a986ae8de3 0x1c1a365c7530d95) (w 0x1d4c39347078ea6 0x1cce3a987428e4f 0x1b7234ac7530d29 0x1d4c29546dd8ea6))) (q (q (w 0x190e3a986428a57 0x1b0a353c7550d4d 0x1d5439e46c38eaa 0x1a3e3aa868e8e6b) (w 0x1bb236bc7550dad 0x1d3c36246ed8eaa 0x1b3e3a786ce8d8b 0x1c2a380c74f0e01)) (q (w 0x1d3c36c470b8e9e 0x1c4e3a787128db3 0x78a003c749000d 0x1d2437741e38e92) (w 0x1aae39786aa8ddf 0x1c32381c72f0e05 0x1cbc391470d8e5e 0x1cb6397872c8e47)))) (q (q (q (w 0x1c4234bc72f0d2d 0x1bec37c47118e5e 0x1b2637d86c88df3 0x1a8a36ac6fb0da9) (w 0x1bec37546a38df6 0x1bee4aa82ac8dd7 0x2a62397c3a91085 0x240544737860a)) (q (w 0x1ce631182908153 0xeb239ec16f1361 0x15323a1c8410bc6 0xeb23a4c65b0b22) (w 0x16c43a1874f89f2 0x133c2318849088e 0x112419b800e8e87 0x1d46267846308d2))) (q (q (w 0x1d4e13d82791219 0x1d5614a828f02da 0x10b42bf83350739 0x25bc00f81908eaf) (w 0xce41ce4843853a 0x15b24aac57f085a 0x98416b49b1834e 0x19ac33186190c92)) (q (w 0x18424e2c5810b56 0x1d3a54cc5ad0852 0x814333474f89e6 0x18ac557c5bf155b) (w 0x21242318469078a 0x86c13a4ab1899e 0x25bc16c829a84eb 0xaa2559c62d0c9a)))))) (q (q (q (q (q (w 0x39c0074ab5918e 0x292a55cc0e1156f 0xe6a525c2490b26 0x229255dc42d0b0a) (w 0x14f40f88abd876e 0xd443e44abf8a76 0xd4c3484ac18f7e 0x2b0e23984770886)) (q (w 0x2b163e585c70f91 0x3a563c2490601 0x60414e4ac9820a 0x3a566c27f1597) (w 0x2b4646a8acf834a 0x146a557caaf0cc5 0x11240074ad3883a 0xf145574ad590ba))) (q (q (w 0x212c3228ad788c2 0x5bc1464ad9899e 0x1cdc177831495b7 0x98c5114737952a) (w 0x288e18b831104ae 0x95c56ec2eb0629 0x119a56fca23152a 0x1cdc1884ae18632)) (q (w 0x2b8e30f8ada8e6f 0x171433a4ae59412 0x2b9e31486370ae2 0xa62496c1511259) (w 0x27ac1408ae9804e 0x26dc10d81eb13d7 0x28be51783170622 0x2bae29d861b0ca9)))) (q (q (q (w 0x2bb621f843d1215 0x2bb2577c2010b7d 0x236c1474af180ae 0x199c0fd88ba95e7) (w 0x66448648bb8cd6 0x1914342490d832e 0x28be1688a2e95eb 0xa6c01382010321)) (q (w 0x19ac333862d0532 0xa044f5829a95ef 0x98c12b81ea93d7 0x234626f88d095f3) (w 0x2bee1fe84050749 0x18fc3394afd8d36 0x2c062ca860295ff 0x2bfa581c62b0905))) (q (q (w 0x2bfe2ff8afb09be 0x2bec33a86410dc1 0x3fa582c8d10bfe 0xb92583c0070d6a) (w 0xc0a584c6d70de6 0x17c5784b0b848a 0x2bc625a811b08aa 0x16a2586c3fd080a)) (q (w 0x1152587c7110e7e 0x4fc4a84b11887a 0x2c5625284529627 0x143a58bc13f0621) (w 0x2c6e2528b1989be 0x14d458ec19d0379 0x6f45068114963f 0x2c8617687a4941b))))) (q (q (q (q (w 0x1e4a591c3c90b7d 0x128c22a4b2582a2 0x2ca602981c4964f 0x2c62595c6490ccd) (w 0x38c0074b198952 0x5c41944b2d86d2 0x2832597c5390a76 0x283613f895702ce)) (q (w 0xac1a34b31828a 0x2cd6075800e9667 0xeb459bc3650729 0x2cee1e486669673) (w 0x221a59ec3611071 0xc0c3c94b3f89a6 0x2cc416881451683 0x1ac18f838c9663))) (q (q (w 0x2d162c886029687 0x2c3625a8b0d0a25 0x1e4a5a3c4b50a25 0x216c3d24b49848a) (w 0x51458687969697 0x2d360358118961b 0x2c1433982b50dc1 0x2d3e28885ff15fe)) (q (w 0x14fa5a8c06b0235 0x22325a9c11b0376 0x3ac08a800f01ee 0x216c3f8846301c6) (w 0x144c28884a309b6 0x2544240488d888a 0x2d56222851109b6 0x2c1437082b30275)))) (q (q (q (w 0x2d545a7850715fe 0x3a09dc23d0466 0x120401380e3021a 0x111413f82990536) (w 0x2c16176868495ff 0xc6429f4b4f8c8a 0x9fc14c846102ce 0x143c251885b103a)) (q (w 0x22343008aff09b6 0x1e6409d844516a2 0x4ee5868b31028a 0x2cc409d82d11691) (w 0x22362c985388277 0x282257fc4b30a25 0x78c37a4b0d8c72 0x2d2625d865a9663))) (q (q (w 0x4ec3ce87a30b26 0x14fc02f83288277 0x2d5e31e865896ab 0x25825acc6970d8d) (w 0x65c2ad4b5b8966 0x84433a4b5d8b96 0x84433c4b5f841e 0x2c4436e4b61841e)) (q (w 0xecc1ea85a70e76 0x7c40a285130a1e 0x19d42e286149623 0x2d96376871e96c7) (w 0x15c08c80370381 0x2da62d982e896cf 0x46a5b5cb650825 0xf545784b6d80ca)))))))) (q (q (q (q (q (q (q (w 0xc940a285130a1e 0x2bc609d8b111236 0x93c2d387350dc9 0x1e52588c1f10766) (w 0x1cec2d34b6f863e 0x19ca5b8c1f10dba 0x2afc30d85290bae 0x1d1412781df03de)) (q (w 0x1b8a5b9c6ed0dca 0xd9c23f46e38d2a 0x169e0f885a696eb 0x169c0b38b550235) (w 0x1c7c37f873512ae 0xb441be83d50826 0x2dde0dd811a96ab 0x2d4e1d783b316a5))) (q (q (w 0xd841d64b5596aa 0x2dee34d870496f3 0x9fc14d4b7d8652 0x143c5b68b5496ff) (w 0x266c3cb4b558a26 0xdf45a98b6a9703 0x2d4e1ea84df16da 0x1e843cf85dd120d)) (q (w 0x2cbc29487a51707 0x1c7c37f87350b4e 0xdf41ea84db0826 0x46407b8b80965f) (w 0xebc1d9853f0376 0x46a597c4db165e 0x3dc4cd4b8180be 0x19412181190fa6)))) (q (q (q (w 0x4ec5aa8b53165e 0x143c26d851315e2 0x263c08d4af1828a 0x6ac487498f8366) (w 0x2d4e20587d0965f 0x243a597cb2f1045 0x2bc44c74b55844a 0x175c33a4af1828a)) (q (w 0xc3c1678aa2970b 0x42c0074b8785da 0x214c5c5c10d1713 0x1e8a5c6c4451336) (w 0x168432d4af195e2 0x167c192891a971f 0x1a9c04d81389723 0x1ac02f84130e3e))) (q (q (w 0xf5443184910236 0x258c32a46a78a26 0x1a9a5c9c59f075e 0x5142898b93171e) (w 0x14ce29986268d4f 0x5144278b6d0d4d 0x1a9e4bc8af10276 0x2792578c0390ab9)) (q (w 0x14ea5c7c211041a 0xc945764b958a52 0x15625cbc45508b2 0xb445bf4b9987be) (w 0x2bc601b8af09737 0xca2373c6910dcd 0x15e443d4329875e 0x2e7641387f11046))))) (q (q (q (q (w 0x14e25cfc5dd0c2d 0x1ac0e04ba18a52 0xfe438a4ba3833a 0x2e9e1688956974b) (w 0x2ea61da83bb0a7d 0x77c5d5c2e30ce9 0x1d2c5af824f0bae 0x1c4430d86f50dd6)) (q (w 0x2e5429d86ef074a 0x14245bb8ba916e2 0x14245b684e50916 0x1b545d183288dd7) (w 0x1d143a684a50dfe 0x19cc1eb85d716e6 0x14ec29f861b1702 0x2c445bb8b67172a))) (q (q (w 0x2db428883b116c2 0x4ec35386eb028a 0x2c4631686668dd7 0xeec5b84b67853e) (w 0x2dde0a88b7696e7 0x1bb416f87451709 0x14ec5ca861b114a 0x13945b98b771752)) (q (w 0x8c4353813b0916 0x1d025c2c6eb0476 0x23425d1c5a70dc2 0x2dce5d18b7305be) (w 0x14ec5ca861b129d 0x2e8c29d494f96e6 0x19e433982df0c36 0x2ddc1d8894f07ae)))) (q (q (q (w 0x1a9c09d8b850a22 0x1bac11d823102a2 0xb7c32086768dd7 0x2dce2458862929f) (w 0x1a1a5c2c3bb0a71 0x22c43fe4bad8bba 0x1e8c1688b4a975f 0x1a9c37587930946)) (q (w 0x2ec61b385689697 0x119a5d9c52915e1 0x2ddc5a54bb5888a 0x2dce5d48b7296ef) (w 0x14fc19484a50dd9 0x1c7c37f87350b4e 0x2dcc2888ba90826 0xd9c21883968653))) (q (q (w 0x1fc441187730af2 0x2cbc5ce45a7904e 0x19ac33186290c8a 0x2bd416e82fe8dff) (w 0x164429f83190b4e 0xf6453b87a30dfe 0xaba597c4a309b6 0xbfc16e898116aa)) (q (w 0xc642d386450cce 0x1e8c37f85910a7e 0x14441e98a7704fe 0x1ac0dc8329165e) (w 0x3dc251811b00a6 0x2e040a88243022a 0x1bac353813b16ee 0x198a194cb4b02a2)))))) (q (q (q (q (q (w 0x1ac1c545a78b22 0x14441eb86728dd7 0x168432b46ff89ca 0x2d2e16f82fe965f) (w 0x3a4b1c9630cad 0x244c5974b558056 0x12ec1944b738b42 0x2cb423143298d4e)) (q (w 0x1e72353c48310a6 0x17c34b43298652 0x2dde0f8865a965b 0x2e760b8805f0389) (w 0x2e363fe8b8d0fdd 0xc0a5dbc44510f9 0x11143534bb98652 0x2ed2353c7d30fa2))) (q (q (w 0x3c3e987d1066e 0x2ebc086810b1736 0x2eee59a87d2975f 0x2eba5dec951105d) (w 0x1a9c086810b1776 0x2ebe0ca81c28d4f 0x12ec2518b510d4d 0xbac4b38a0c8d4f)) (q (w 0x2ee419486a7177a 0x2ee612c81ea8d4f 0x1a9e0a284b50d4d 0x12125ddc2dd0ced) (w 0x59c29f4bbd89b6 0xebc1d9891a977f 0x1a4439084129237 0x46c21f805700ca)))) (q (q (q (w 0x143c1ea891b08aa 0x1c8609d8b810a26 0x143c07b834b1779 0x1ac18f81190712) (w 0x2d02390c6a70e42 0x18ec2774b418652 0x1c74393884f0cb2 0x143c1ea80650826)) (q (w 0x13be08d85131726 0x136c50682d11719 0x283632086748e4f 0x2d4428784ef0e4d) (w 0x1a9c194813b1682 0x11941e184d68277 0x13be2f189068653 0x1a9e16a85b31115))) (q (q (w 0xeb209dc7210275 0x96c0f547218792 0x4ee0a2813a8e4f 0x2d0607b8195055d) (w 0x20d209dc13b0f39 0x16925c6c3af0766 0x175a5c9c7110e7e 0x164430c4bbd8e9a)) (q (w 0x2f0e259850e9783 0x1b7a5e2c63b0cb1 0xc025e3c2310476 0x6ac2b54bc985c2) (w 0x4ec3cc4bcb8bc2 0x2e1c1328aa28277 0xbac1874b8785da 0x38c4b78a82979b))))) (q (q (q (q (w 0x120a541c8530506 0x1a125e7c369021a 0x19143538bd1918e 0x2f5621e845297a7) (w 0x29fa5ebc2e91545 0x29fe132825905d2 0x26d25ecc3230711 0x177453f85790bba)) (q (w 0x2dd62228b7497b7 0xe6a5eec34b0909 0x2f862bc8bdf86ce 0x118c23283c3068d) (w 0x2f9600580e317c7 0x143a5f3c6490cc9 0x16cc3324be987aa 0xe225f5c1eb121e))) (q (q (w 0x12ec2874bed8632 0x139426f871097df 0x139426f871497e3 0x2c5621e8b1497e7) (w 0x1a225fac5930c11 0x101c2894bf787da 0x2ee61328bb8880f 0xba25fcc40b0ec9)) (q (w 0xd2c2434bfb8d4e 0x18bc2b64bfd81ee 0xebc29c4bff890e 0x300e22288529803) (w 0x1212602c3330739 0xd241cc4c0786ce 0x38c59a4c09917a 0x1d4218839a966b)))) (q (q (q (w 0xe6c45e84369817 0xe6c0108392981b 0x30461a48392981f 0xa6a609c0e308c9) (w 0x8a42f94ae995d2 0x305e57a8907182b 0x1e7a60cc03f0729 0x4342424c1b8b8e)) (q (w 0x11340074c1d86d2 0x30862f18932983f 0x308e2d884d31095 0x309618e859f0a71) (w 0xd6a613c3c5068d 0x1c0c39f4c298076 0x144a615c5a50656 0xf4c2ac4be997d2))) (q (q (w 0x1d142ec4c2d87ae 0x31400d80c2985f 0x30ce11f83029863 0x11fa61ac19f054d) (w 0xc9c22c4c3789f6 0x1a242e2855a9873 0x30ee32c86370c36 0xeb261ec3ed06ed)) (q (w 0x169261fc4cd098e 0x3f2620c6950e76 0x292003c0070d6a 0x29606180c50036) (w 0xab2062c14b0d19 0x31160ca8c4381ee 0xdea623c4170a45 0x1e40074c4987d6))))))) (q (q (q (q (q (q (w 0x49c09580df1897 0x214072812c989b 0x314628a8666989f 0x11a2629c2f50551) (w 0x16ac3314c55899e 0x3cc006809498af 0x316650781270256 0x2b7239bc2ed0e6d)) (q (w 0x28641658a951772 0x317618f845898b7 0x258e18f859312c5 0xe2253fc5dd14fd) (w 0x31861a88c5f863e 0x120c27a804306ed 0x1045164c638902 0xaac0208128945b))) (q (q (w 0x14a42c8853898cb 0x31a6084848098cf 0x222a635c0f708e5 0x179454a830f0c1a) (w 0x1024288460d9302 0x42446a848298db 0x31c61f5837698df 0x31d62418c738902)) (q (w 0x156263bc07d001d 0x1a3263cc5c9069e 0xba41884c7b89b6 0x25f263fca5118fb) (w 0xfc096497d827e 0xcdc5404c81824e 0x320e07b88329503 0x321634586fd0655)))) (q (q (q (w 0x143a643c96f0321 0x19044524c89827e 0x19e433b83db0b9e 0x6242a44c8b88e2) (w 0x10242864c8d8b5e 0x32462968548991f 0x120a52fc22914bd 0x2a042344c93888a)) (q (w 0x18365fd860c9503 0x6ac2f58a9b1449 0x2fee02581b09537 0x1a6a64ac5cd0ce5) (w 0x2b0c64bc0f901f6 0xc3a64cc715074a 0xf741f14c9b83f6 0xf8e2e6834d07bb))) (q (q (w 0x118264ec6c50e29 0x297c49a4c9f888a 0x328646386870d0a 0x2842651c33508c1) (w 0x2a0414e4ca580ce 0x32a617388be994f 0xab4655c2190361 0x32a66548956995b)) (q (w 0x1862657c4cf0cd5 0x57456f4cb1885a 0x32ce0868c9295bf 0x148a5bbcb770605) (w 0x123c22a4cb5885a 0x14b431a4cb78916 0x118401484629973 0xa6c1418b549977))))) (q (q (q (q (w 0x51408a4cbd8542 0x330627180c4997f 0x1482661c42d0a35 0xd8c2b44cc58866) (w 0x33262ee8680998f 0x178c665c4f90d0d 0x333e100818e999b 0x119a668c08f0251)) (q (w 0xcd42324cd38a8a 0x30466078c1099ab 0x335e658842d0b62 0x16e432282d30cc9) (w 0x336e19a854e99b3 0x120a66ec5b70cd1 0x140266fc48107d6 0x3386240848307d6))) (q (q (w 0x338e23183c308c9 0x1202194c32908c5 0x1212672c47f009a 0x16ac2a4436f86de) (w 0x33a6025848299cf 0x33ae1fb84db0a35 0x33b62d585b1068d 0x30563408c150d09)) (q (w 0x2cfa677c07703b1 0x53c49d4cf1888a 0x33d62518c8899e7 0x339267bc36b0731) (w 0x28f43354cf98c56 0x33ee0ad851e947b 0x222267ec14305fd 0x9ac30c4cff8b8e)))) (q (q (q (w 0x340e19a84689a03 0x113406e4d0581d2 0x341e08180df0506 0x233e42888cf0759) (w 0x2f9a684c1470605 0x86c30a4be78b56 0x13d4083836e9a17 0x3436042895486df)) (q (w 0x3352687c2070b81 0x14b42a54d118892 0x235e27888d69a27 0x3456279864b0941) (w 0x345e1f383e90d0d 0x3a68cc4471a29 0x18ac3314d1b99ca 0xef41e084611a3b))) (q (q (w 0x348604283949a3f 0x181a691c2050b81 0x113443e4d25848a 0x210e04788429a4f) (w 0x23f608d88fd0a25 0x10642bf83350725 0x179c3094d2986c2 0x34b60d9858a9a57)) (q (w 0xe52697c14b05fd 0x41c242807907ce 0x34ce1bb847e9a63 0x327a69ac0e91161) (w 0x112c2404c9f866a 0x151a69cc4db1a6f 0x19144ef4d3b8c5e 0x152c66785469a7b)))))) (q (q (q (q (q (w 0x10b41ce4ccf8c5e 0x35060d381d69a7f 0x4aa688c0e11a21 0x35160828d4380f2) (w 0x1762632c10518c9 0xbb41564d47842a 0x352e26784609a93 0xaaa6a6c4cf1095)) (q (w 0x3a414e4d4f834e 0x8401481289aa3 0x1040218c6e9aa7 0x355e13b828e9aab) (w 0x2e6a6acc3a90a01 0x326c4454d5b81d2 0x357613f829c9937 0x357e0c180df0539))) (q (q (w 0x4a26b0c08f0255 0x13e427748439086 0x358e367819c89df 0x35720ffc1ff031d) (w 0x10746104d658306 0x3940074c21874e 0xdcc60f4d6781be 0x17d26b4c4850902)) (q (w 0xa0414c4d6b843e 0x9444484d6d8306 0xfb4021837a9123 0xd226b7c393073a) (w 0xe9222fc02908be 0x63a6b8c3bb0916 0x8540cd4d738056 0x26c26bac5590aba)))) (q (q (q (w 0x5443ba4d778a5a 0x35ee259896a9af3 0x1a7622480e30d39 0x235e264844b11ad) (w 0x35f620b84230759 0x7aa6bfc8c71301 0x199c3318205056e 0x9400d81d09b03)) (q (w 0x1d4e3a9828e9b07 0x23ca61bc44b186d 0x6400348f38c72 0x3616147829504f6) (w 0x15326c3c1090909 0x15dc6bb4d898b76 0x221e26688869aef 0x362e11583f30be5))) (q (q (w 0x1c6a6c6c3d306b9 0xbac61a471b8e22 0x3a451084669b1f 0x2b2e0758aca9b23) (w 0x2fba453c10d114d 0x13dc6c34d938296 0x226644c82a89b2b 0x4526cbc0e51599)) (q (w 0x3640874d998286 0x136c2394d9b834a 0x6ac4fa4d9d8d12 0x2206440847293eb) (w 0x34d26cfcd550255 0x18cc14e4da1899e 0x13442df86649b47 0x369e2228cd49b4b))))) (q (q (q (q (w 0xc0a6d4c5dd1301 0x2ec26d5c24902a6 0xedc1c34bb18a5a 0x171426d86869b5b) (w 0x36c61e283449b5f 0xba26d9c4db138d 0x3a44ce4db5859e 0x11245414db782b6)) (q (w 0x36e61648d6c9507 0x27f26ddc1410235 0x31fc528896705d2 0x15ac1f6837493fb) (w 0x31fe03b812294a3 0x15b2528ca511361 0x76a6dec1a906d6 0xa141534dbf82fa))) (q (q (w 0x370e2f28a949b83 0x143a6e2c3e70a49 0x18fc3134dc789c6 0xf4c30e89149b93) (w 0xfdc2884dcb8dfe 0x373e17689809b9b 0xc0a0fdc1fb0b7d 0x12cc4ae4dd182a2)) (q (w 0x349e0818d269ba7 0x184c30c83e90bed 0xd1601583449bab 0x375e2d884290c31) (w 0x148a51ec4d11479 0x2a426ecc1590866 0xf346874ddb888a 0x117e1e1845e9a1f)))) (q (q (q (w 0x1cba68fc3bf1a3d 0x1914559472f8996 0x2e4625e8b909567 0xf8a5b9c1ef16e5) (w 0x25bc65343e389d2 0x25c0048098994f 0x3c400580f4812f 0x3c61418d5e8133)) (q (w 0x246a07ac44917c9 0xbcc54d491b8762 0x2e3625e8b8c9537 0x2e9a1f1c3fb07c5) (w 0x12c41d24be582f6 0x14a448c44b1894a 0x2d9c3158cd29abf 0x1df2669c6670cd6))) (q (q (w 0x16fa484c9e11212 0x5d414849e1879a 0x377e1e2866a9bbb 0x11d24a4c5c51291) (w 0xd446f0c44301f2 0x936373824c9bc7 0x338c0158543068d 0x3a373c0e91462)) (q (w 0xd442ac4de580ee 0x2b826f4c5291bcf 0x37ae23883870872 0x37b62d982d50cd5) (w 0x37be26484d10759 0x66a6f8c62108a9 0x3e42394df38066 0x1dc0d281d69beb))))))))) (q (q (q (q (q (q (q (q (w 0x37e61ab890a9bef 0x37ee419847101f2 0x37f6376872909d9 0x5e26ffc4a30a25) (w 0x37c0934e0183de 0x321c6a84e038206 0x56c0964c8781d2 0x381e13f8aca9c0b)) (q (w 0x102c704c1490a25 0xd1c2334e0b8976 0x383e27187a49c1b 0x213c3d24e118f32) (w 0x38565f787a29c27 0x3a70bcc6d0f41 0x20c43d14cef99de 0x386e708850e9c33))) (q (q (w 0x28220d0c1a103a1 0x381c67749139226 0xc2c0e6812c99df 0x33bc04780f4839b) (w 0x3a40e6818303b2 0x30361bd8c0c839b 0x1dc44881a103d5 0xb3c1648283001e)) (q (w 0x381c07482a1053a 0x68c4a38c0c8343 0xca41d581eb044a 0x3c22480f50206) (w 0x60c70382d10592 0x55c0e581c702f6 0x724094804b025a 0x3a45bf80e90342)))) (q (q (q (w 0x1e745448aea8347 0x217425181670f46 0x338c0c1834711e2 0x119400780770346) (w 0x381c14d82830c66 0x386a0e3c0e90342 0x16fc08381c71116 0x1dc478813f0252)) (q (w 0x3c1a384a31902 0xa0c671846510ba 0x381c074829b0c66 0x6840bd81830f36) (w 0x103c3d041c78346 0x38420e4c5130eb6 0x251e31584db0d0a 0x251c23984bb1011))) (q (q (w 0x724251885d0872 0x11cc5f788089513 0x23c43738439128e 0xb443cd81071512) (w 0x4b41838157027e 0x7340e7812901ee 0x3a40d081a3038e 0x3d447881c88dcf)) (q (w 0x1b9c56a800f0946 0x73c096813f02ae 0x60c0d181c7039a 0x3a4703879b0342) (w 0x68e0a4875a8343 0x1fb20e3c9d10ae1 0x147a0e4c40f0816 0x12cc28641cd9b8a))))) (q (q (q (q (w 0x1b9e27b8486839f 0x251e10682150c0d 0x2c3a4e8c61d1929 0x2a26301860703e2) (w 0x121256ac14d1865 0x2292575c04b009e 0x14f429d83b70b2e 0x27661b389d8981b)) (q (w 0x30ce31f84e70ce5 0x229264ac70f06b9 0xa3a677c4e709d2 0x107c1d64dc584f2) (w 0xec42874e1d8856 0x124c2804e1f8a22 0x2ec62ba8bb09c43 0x388e5b5823f1149))) (q (q (w 0x15aa712c83d0555 0x389e29681a70aee 0x38a6401816f0f5d 0x1a7e037868b0d3d) (w 0x66a5accb5902ed 0x19e2715c6db0d9e 0x123438d4e2d89d2 0xeb238dc627172e)) (q (w 0x42c2404e2f8926 0xf0c6ef4e31889a 0x19ac32384d49bbf 0x370c4c04e338cca) (w 0x38d6043800e9b87 0x38de0ec801f03a5 0x1df271cc62d0cc5 0x1492547c789151e)))) (q (q (q (w 0x4241544e3b82b6 0x4244cd4e3d8c66 0x19cc1ea86029c7f 0xd342384e418b9a) (w 0x7a416b4e4389d2 0x5cc1464e4583ca 0x138426e87149c8f 0x175e10885d69c93)) (q (w 0xab455a819f1245 0x3936260895c9c97 0x1a22727c0e514b5 0xc6c4854e51918e) (w 0xcdc07384689ca7 0x11a400e83949cab 0x12cc22a4e57866e 0x396e27188309cb3))) (q (q (w 0x15aa72ec04306e9 0x5bc0e24e5f8ae6 0x1c54385835c9cc3 0x399608482aa9cc7) (w 0x399e09580d10259 0x157a734cb650821 0x166c4524bdd97ba 0xa9c5fd82a89cd7)) (q (w 0x39b60738e0497f7 0x39c0964e6f810a 0x36de6db81a09ce3 0x3252739c15d0a49) (w 0xd2c4bd4c958d36 0x39d62b8897b855e 0x35ce2a48d730a8d 0x27e273bc4430c4d)))))) (q (q (q (q (q (w 0x38409449f98096 0x4240954e798206 0xa4069800e9cf7 0x321e13f8c869cfb) (w 0x352a73fc00708e9 0x111465d4e81888a 0x23542404e83899e 0x391e7238e2a9d0b)) (q (w 0x2432743c27f054d 0xaba744c27904f6 0x1b6a745c2dd01ee 0x12ac32a4e8d8d8a) (w 0x4241564e8f8c76 0x3a4e03581c49d23 0x33a2621c2dd1885 0x13c1bb4ce9809e))) (q (q (w 0x3a5e0b78b949d2b 0x18e432b4e998b26 0x3a762718c6c9d37 0x35d474fc6970da5) (w 0x3a8e0b382949d43 0x3a9620484e30a19 0x3a9e2cb85951149 0x1152754c0710255)) (q (w 0x1241bb4eab8872 0x3abe013818e9d5b 0x189a758c4b318b9 0x9e41464eb3819e) (w 0x13942e986729d6b 0x1a6c382832c9d6f 0x3aee18f8af29d73 0x2f5275ec4e71215)))) (q (q (q (w 0x2c1a5eac31f0956 0x8ec0e24ebf84f6 0x2d9420a416b82d6 0x3b0607c811696cb) (w 0x3b0e0b883270a79 0x3b160cc835914ed 0x100418e8b850a25 0x3b2616f8a0c9d8f)) (q (w 0x46a765c06b022d 0x1ac1c64b2d965a 0x3b3e10981c29d9b 0xb74768c24505f9) (w 0x18ec24586549da7 0x14442538afa9dab 0x18f432b4ed78a1e 0x3b6e2e786da9db3))) (q (q (w 0x2236294831f1119 0x3b7630381f10c05 0x25e276fc15105fd 0x2b5403749798976) (w 0x19541d886029dc3 0xb7c36f4ee38b32 0x842344ee585c2 0x3ba61ed83a49dcf)) (q (w 0x156a775c4330c29 0x171c4e38eed8c36 0x101e25b84069ddf 0x3bc610982170ab5) (w 0x742779c0e70251 0x1ce448c4ef582ce 0xe5248cc16f063e 0xc7c43a4ef787ee))))) (q (q (q (q (w 0xa3c312892890eb 0x15c07d81169df3 0xd401d81c29df7 0xf543034efd86ba) (w 0x5345634eff87be 0x246c2cb8cee9e03 0xb8433886070c0a 0x173c58f4f0385be)) (q (w 0x33431f8c330c4e 0x1c3c34786ed0daa 0x2c7e01c8efd0e12 0x11d277ec0190389) (w 0x3c1664b869b06b2 0xc961928b8508a5 0x2e161d284e7129d 0xe946fd83571731))) (q (q (w 0x3c1e21d8f051733 0x12b408a8c971731 0xed42948ec50286 0x10ec22b832708aa) (w 0x3c261ed887e9733 0x1ba785c4e908e2 0x2e643cf4f0d829a 0x3c3e0a1811a9733)) (q (w 0x3c461a5839900a6 0x1b7c17f82b3026d 0x1a5c34586a50136 0x11d407c80fb0286) (w 0x11541da83191e22 0x90c21d8457064e 0x1e842bc82310476 0xace5cc89ab048a)))) (q (q (q (w 0xacc21d8b6f08ad 0x1ac63042b38f1e 0x2e662558bc496df 0xe5a5e2c2450f41) (w 0x12b422a4c618b12 0x3b0c1928f070876 0x3ec07c843b0a52 0x2c844174f119066)) (q (w 0xac413e4f138f26 0x3c5e48786669e2b 0x190433c82e30416 0xacc78986730c6e) (w 0x1bcc22a84a301ee 0xc9c64a83db0d1e 0x3e407d8457063e 0x10ec2388f111066))) (q (q (w 0x1e8c43f8f129e33 0xc9c64a83db1e32 0x11c41598457063e 0x3ec07c80f70876) (w 0x672788cf111066 0x3c660e081c5041a 0x1f5c662842f18c1 0x3ba630c9e30ec2)) (q (w 0x3c6e5cd8ba7004e 0x318278ec42f0a41 0x318625184511e36 0x1fbc3b88f1d1025) (w 0x4fc2848c611392 0x45402980650696 0x32407c8ec108ea 0x32dc25183191e0e))))))) (q (q (q (q (q (q (w 0x14c4088845508ae 0x154478884db0566 0xc947618b6f1d8a 0x45a192c43b0a52) (w 0x2dbe64b869b00ae 0x1c2423a800506b9 0xe943768c9716de 0x11d407b8f1296df)) (q (w 0x20ba630c3d909d2 0x13a423a8b2101ee 0x1e4c5b7843b07b2 0x32dc1da831f064e) (w 0x2dbe21d845508ae 0x2dba760c03b0381 0x1e3c1598f11064a 0xc961688af68567))) (q (q (w 0x9f25b7c14100dd 0x189c761c17903be 0x1b34363848d1e32 0x1c5c035834d1932) (w 0x325c642868f0d2e 0xed423880fb01f2 0x3c460a18b809e0f 0x3c1a78ec351190a)) (q (w 0x11c41458f1d1e22 0xed407d80f90876 0x10ec22a84570f26 0x7740ce4f119066) (w 0x3c6470081790386 0x77417282fa9e3b 0xb96700817903be 0xc5a17dc2b31e21)))) (q (q (q (w 0x4fc1178f1185a2 0x5400c8b81038a 0x3e41a88c851e3f 0xed4238883301f6) (w 0x3c8621d845508ae 0xa2c7908f1f1e0d 0x10ec22a84571066 0x3c7e36a8f189e0f)) (q (w 0x3c1c790c9b30f45 0xe9217dc2b305f6 0x325c64286eb07aa 0x1e4a783c46f01f2) (w 0x3c1c5c08f238286 0x115c65b8efb076a 0xbec21d84550566 0x272478887a29e4b))) (q (q (w 0x71409f822f1e4a 0x3c1c00a80191702 0x3bec17d8cb70566 0x10ec22a8457076a) (w 0x1ac02f8aa49e4b 0x3c9423a811707b2 0x115422b8cb7076a 0xace17d82b30876)) (q (w 0x19d217dc2450385 0x3c72792c6410aae 0x1a3c34b86cd0d8e 0x70470081c29e4f) (w 0x541c08c849c03 0x541c08aa49e53 0x3cae23a811707b2 0x1e3a796c0150235))))) (q (q (q (q (w 0x32dc79542b38566 0x115422b83b51066 0x23d43c84f2f8876 0x3cce5e383029e63) (w 0x12b464c4f35929e 0x3e47988c85069a 0xed441980fb08e2 0x3cde21d845508ae)) (q (w 0x3c6279cc2950f21 0xd5c4524f3b8aae 0x115c00c8f389e7b 0x3cde159843b1e6e) (w 0xed465b8efb1e0d 0x3cbc21d845508ae 0x3ce61198efe9e0f 0x3cdc1598f311e0d))) (q (q (w 0x3cde34b827c9e0f 0x6414a82b30f21 0xace21d8f0708ae 0xe9454486d51e75) (w 0xebc6424f078382 0x32141a683a49e77 0x3cfe07d80f9192e 0x3ba27a0c1730529)) (q (w 0x3b9433b8679091a 0x3d0464b8ee98d2e 0x3ec07c83b5064e 0x22ec4a282ae9e87) (w 0xacc3c749458626 0x45401a8f0c9e8b 0x1a8c64b8475022e 0x45401a8b6e9e1b)))) (q (q (q (w 0x1a8c64b8475022e 0x11541da84e9074a 0x115c18f8327196e 0x5ac7724b6f8876) (w 0x3cd40a3806d05fa 0xe9438886a3178e 0xb744174f47929e 0x1e4c7a383db1c5a)) (q (w 0xe41da80f71e8a 0xc9c419843b08e2 0x11542568791063e 0x1a0a716c43b08ae) (w 0x3d143ba4f47918e 0x6d60da89e49e93 0x9145b885d9172a 0x1c6c0f082b505fa))) (q (q (w 0xd7429487930c4e 0x1a6c3858745019a 0xed41d287150dda 0xc7c193803908aa) (w 0x2bda38dc43b08ae 0xe4a5b8ca63121e 0x1e7a7a5c579085a 0x1e8421683930af2)) (q (w 0x198c2c886030f2a 0xc7c18c87a50c8a 0xf4c1a584a30f46 0x12b438d835707b6) (w 0x20cc716845508ae 0x26cc3cd843b08e2 0x2aac6278c4c8e37 0x204a626c15b064a)))))) (q (q (q (q (q (w 0x20cc07b8c4d064a 0x171c58f4c4d8a62 0x11c4419860707b6 0x2c7e18f83270876) (w 0x1f3c716c4f30759 0x10bc3af8247163e 0x1f2c29281cd07ee 0x232444b8cfb1406)) (q (w 0x31343e2894d0f9a 0xbdc2988f450eea 0xed4251871b1366 0x10be21d845708aa) (w 0x30cc1ae85530c4d 0x1b238dc3a3091a 0xd5c79a8f1d028e 0x1b24351871b154a))) (q (q (w 0x1c1438186cb0e0e 0x321419580cd0dfa 0x2c7e2388039076a 0x1c5436086cf1e39) (w 0x15fc30c4c4d8dba 0x1b5478e4f358b56 0xe041a88c4c9e9b 0x1b047a64f4f869a)) (q (w 0x189c7a6c52b0e2e 0x2c7c066838106a2 0x3d462388039000e 0x3d442468f4f163d) (w 0x1e4c2388039076a 0xaaa58fc43b1066 0x1ef40ca8f4f84fe 0x1c6c79e4f5181ee)))) (q (q (q (w 0x1b3436d86d9033a 0x8ec5e3870d0dae 0x7041068f51129e 0xc8400a8019038a) (w 0xe41da8b1f0006 0x1c6e419843b08e2 0xed41ab84ad1549 0xb940f08b1c963f)) (q (w 0x189c12181470c86 0x3c7438c83a300da 0x33421d8b1f06ba 0x1bc401c8c850e06) (w 0x1b2437e87070d96 0xed419587050d46 0x189c2468c4c80db 0xb9679380cd1e9a))) (q (q (w 0x1b41a6838106a2 0xe41da843b0f26 0x1c5435980fc80db 0x155478f87168c87) (w 0x1a6407e46f18382 0xd5c78c87078da6 0x6401c84ad0c86 0x20cc0368003002a)) (q (w 0x1c6c21d8471076a 0xc841a6890a80db 0x115c4d9806c8c87 0x3d14217843b08aa) (w 0x1b242aa8e0080db 0x33424687050c4e 0xed46428aa50656 0x29cc4b345558072))))) (q (q (q (q (w 0x227238dc15b062e 0x2034409881105a2 0x91c208471b8e36 0x1f2a58ec1c51e0e) (w 0x1f143df88c9112e 0x1c7458e871b8e36 0x8bc2ab8c330dba 0x155400c81c50382)) (q (w 0xe41da84a301ee 0xd5c1a882f71066 0x30ca2aac43b08e2 0x33424686270aa6) (w 0x155400a8f29154a 0xe41da835106ae 0x1236419843b08e2 0x1c1436586c91e39))) (q (q (w 0x180a2a9c32b0dfa 0xf6c38d823d0b52 0x1cd4386835d1b1a 0x3c6411786cd0da6) (w 0xbdc2a98019038a 0xc841a682e48aa7 0x128c07b843b0aa6 0x1e8a172c039076a)) (q (w 0x189c31b8791115e 0xcac06686fd0a56 0xb9400a83811e52 0xe41da84a3091a) (w 0xb96419843b08e2 0xbdc07b8f130f21 0xc52172c83305ca 0xb92246c3171b6a)))) (q (q (q (w 0x3d143ba806d1366 0x10bc21d845508ae 0xb9634d8ee880db 0x3f2217cd630db5) (w 0x12c455286b90006 0x3bf2252c4a5076a 0xbb415444b1802a 0x115425a806c8a57)) (q (w 0x29b446e406d8876 0x6bc2b645539dde 0x199c45183108aab 0x18dc5dd82a88d97) (w 0x1c764e682a88e37 0x19ac5b38591177d 0x1f160ac875a8e6b 0x180a451c6cd1e31))) (q (q (w 0xa5258fc3d307b6 0x6414a4b6782d2 0x2efe0f881c49777 0xa52626c27b051d) (w 0x15fc1c94d6382da 0x316c40c4d8d885a 0xe041a88f189dd3 0x15cc2ee8a9c9dfb)) (q (w 0x32142568642953b 0xa541da816d02de 0x11c401c845508ae 0x1c62783c8330876) (w 0x1c643134f138e22 0x1b46268f068e33 0x8f411986da80db 0x3c7e1dd85a89e0f)))))))) (q (q (q (q (q (q (q (w 0x1f743ec8d8d0fa1 0x8ec1814d8d8fae 0x115c1da8c849e4f 0x3ba43ec4c8588aa) (w 0x3cf64638af49dd3 0x3d3632286630b72 0x1e727a8c279178d 0x128c26d87a31e9a)) (q (w 0x2aa27a9c43b08aa 0x209c7aac5ab1d46 0xc647a98829103a 0x10ec22a84570946) (w 0xc6c1a986429ea7 0x3d5e32383ac8c87 0x3b027accf5300d9 0xc40e04ec1806a))) (q (q (w 0x3b067608475006e 0xbf27acc8f51eb1 0x1c44772828f1ea2 0x115c5b383b51ea3) (w 0x1b427384e908aa 0x1f627acc43b1eb2 0x1e14774880d02b6 0x3d344134ee99eaa)) (q (w 0x1e827adc8251032 0x128c18c87a31dd2 0x3d4c271845508ae 0x1b47ac88f50876) (w 0x3d442764ee99e8a 0x1bb430487290a0e 0x32dc5b383b5161e 0x91477f845508ae)))) (q (q (q (w 0x7fe01281fe9ea3 0x3ba4036843b1ea1 0x3d46486855a9dd3 0x1e4c5908af50f49) (w 0x3ba403687a309b6 0x3d6602d838a9ea7 0x138c26d8cfb0f35 0x115425187930eea)) (q (w 0x1b47748f450876 0x9ec34d4ee99ea6 0x1cf414883271ae2 0x35c60b7845508ae) (w 0xc9c13d83d91cfd 0x10ec22b82911ae2 0x3ba40b78ec102de 0x35c60368f450876))) (q (q (w 0x397e29685dd1cbd 0x39fe1a9805b0711 0x35c621d89c91ae1 0x11d451583811e39) (w 0xe06195869b019a 0x3f42768f2508e9 0x3c6437687290d62 0x3ba60e087110da6)) (q (w 0x2e42ab8a89049d 0x1424053847505fe 0x78477484a50a0e 0x7040e28f1903be) (w 0x5400b827d1e2a 0xe0400180190642 0x1b1c36986e90dfa 0x32dc38886dd074a))))) (q (q (q (q (w 0x10ec22a8457076a 0x543688f18802f 0x3f400386b50032 0xf7c23a8559019a) (w 0x115c311801707b2 0x1b1c76140178876 0xf641ea8f58814f 0x29c38187110656)) (q (w 0x5c00280011d82 0x115422b8cb7076a 0x13843cd40178876 0x1b47a28016814f) (w 0xed46fe40179ae2 0x37b45328c568173 0x3dc3ce8d251eb6 0xf7c23a87910f46))) (q (q (w 0x136c05c83d907aa 0x192448e40b98946 0x19ac3318aa91c8a 0x267a127c7c710ae) (w 0x2aa40b38a651dfa 0xc642d58ded18ae 0x1e7425187a104fb 0xbdc18c84a3049e)) (q (w 0xe061218d08849f 0x1c44369824f1549 0x3b94506424f876a 0x11d411d8bc70aae) (w 0x3f478c81c50382 0x1b4c0018019002a 0x12946b8824e894b 0x10ec38886ed0d62)))) (q (q (q (w 0xed47a2806d09d2 0x19bc2e38718849f 0x2c3c0fa81c48cdf 0x19bc6928605070a) (w 0x1e8a374c711048a 0x129455286e9049e 0x13a438886ed0d62 0x5c6b88f450172)) (q (w 0x115c1da806d196e 0x1b1a05cc43b08aa 0x3804195824f8e06 0x11d401880370716) (w 0x129600083d907aa 0x16c700803708e9 0x1c4455286c706a6 0x1f72252c001094a))) (q (q (w 0xc5a13ec7d904fa 0x3c6c35683111952 0x9f63c8827d05a2 0xb8c0ef809b026d) (w 0x65c065861b0cea 0x380423a855902aa 0xe141bf840d1e3a 0x32413e866f1512)) (q (w 0x1b1c228869b154a 0x1afc38886f70da6 0x1ca427686dd0d4a 0xed425283a50dda) (w 0x115c65b84550946 0x18dc45741558876 0x1bc46c687910c4e 0x3f423a834b163a)))))) (q (q (q (q (q (w 0xc00c8321002a 0x1c7c358831902aa 0x128c1da84a50dda 0x10ec22b8cb708aa) (w 0xed425280b90f46 0x5c22b8cb708aa 0x10ec7a2806d1ae2 0x5c6308790802f)) (q (w 0x32dc1da84a50172 0x1b421d845508ae 0x29d200bc9991ae2 0x9fc52d896f11de) (w 0x1f343c5881b1052 0x55631485468173 0x63a13ec5730a8d 0x91430444a58b72))) (q (q (w 0x122c25f8dfc8cdf 0x9f6296827c8d4b 0x5a358c8670f21 0x1e8a00bc1b30ca6) (w 0x1ab43ba46bf924a 0xbb450a8bfa8dd3 0x5c79046f184fe 0x8541098888802f)) (q (w 0x1c6652f8e508def 0x1e8a394c61f0cad 0x35c43c98791064a 0x26cc00b85310366) (w 0x1dd23e6c84d0946 0x2f42159c1b30566 0x2dc242bc64510d6 0x6cc1ec847501ee)))) (q (q (q (w 0x10ec79086a50a62 0x266442684a3002e 0x35c43c881b300da 0x3c0c17e46a58366) (w 0x6cc00b806d048a 0x331444b8762923b 0x247422b831f0f42 0xacc3cd83810f8a)) (q (w 0x266400b84db0876 0x6cc036884d0946 0x1e6a00bc7cd0d4a 0x5c3c7406d9332) (w 0x1a9649e87f08567 0x94412e896718f9 0x161469f448d891a 0x97417447cd811e))) (q (q (w 0x1d2248ec311062e 0xc41c547498632 0x267e4638aa2927b 0xb2c17488910629) (w 0x369248ec91d05a6 0x224445d8db90c92 0x3c4444a8251136e 0xb9c448489585a2)) (q (w 0x2b724dbc3170622 0x26dc1658a951122 0x2c7653e8b7e95bb 0xa141638d9b054d) (w 0x35d25b8ce4b03d6 0x187c1464bd195e2 0x31f62bb8d1298c3 0x14dc689cc610cb1))))) (q (q (q (q (w 0x65453b88209ae3 0x2aee0478aba9aeb 0x1c626c6c5b70759 0x161465847198c8a) (w 0x9b42c281d89b37 0x38060c18c7c9b4b 0x1e8a760c8c71869 0x213425189b310ae)) (q (w 0x2874410485789b6 0x1e42761c195034e 0x41445a485790ae 0x95413081ea916b) (w 0x3bf65a787929dd3 0x8d41814f038f46 0x7cc3a9809b1e23 0x1aa435d812f026e))) (q (q (w 0x371414a80190d22 0x3ec07c8f030286 0x115c6fe83d908ea 0x122c26d843b0eea) (w 0x130442b806d0a0a 0x1f6a354c84d097e 0xbcc6c046bb9aee 0x3c5632286851e07)) (q (w 0x130425184db0fbe 0x1aa4036815b109a 0xb745638b829e3b 0xf641ef8af50ab2) (w 0x136c3d18dfd0f8a 0xa3c311813f0a0a 0x1aa4036848b1e3a 0x213425f84c110ae)))) (q (q (q (w 0x213425184db0a3e 0x60c4ab406d80da 0x1b603687a4897f 0x2dc2354ca7b0f25) (w 0xbb4187825104ba 0x2dc60298ef690af 0x15f41938dfb0fb5 0x21de3e8843b10ee)) (q (w 0x13fa5c1c14b0a1d 0x37ee57a898107e2 0x19aa725c8c71c95 0x24c44634f1d83fa) (w 0x1e4407b86a89e43 0x1342be837a8d53 0x13e428b8395073a 0x392c43587a28a2f))) (q (q (w 0x3d2441980f70982 0x1e44036884d0946 0x298c6c0882e9e4b 0x1ee4419864501ee) (w 0x161430b4f45802e 0x3b0c3f74f49885a 0x2c7408880b91e9e 0x3dc2518f4519a2)) (q (w 0x1b44d9884d1066 0x2b3c7a740b99e4a 0x3dc05c80df01ca 0x21342518f451066) (w 0x2e60368f251366 0x3b0e304822f03a1 0x12b421d864308ad 0x2e605c87909e4b))))))) (q (q (q (q (q (q (w 0xe641ca8585086d 0x1e4c59082a89e8b 0x20cc6ab8f5381ee 0x1ba7acc0b900da) (w 0x3d0435086df1e22 0x64794868f0d2e 0x50c13c82950236 0x2082788c28f1e4a)) (q (w 0x3c42792caab1aee 0x115c1da877501f2 0x11c401c801708aa 0x2e47ac88330876) (w 0x9843094f1180da 0x3612794c57b0bba 0x115c7acc0390222 0x1b441984710876))) (q (q (w 0x1e9405c843b1e22 0x26dc5398a9480db 0x26de13f8d4e8173 0x26c66a786311361) (w 0x9241814f118afa 0x3d762c8853a9eb7 0x204a7afcb9b0f45 0x35bc7a44f619736)) (q (w 0x1c727b1c26b0b0a 0x9fc5f28f1b01a2 0x1e8a7b2c7a308a2 0x3d7a44ac79b112a) (w 0x1e4c15989b31eca 0x285c4574f5f8f22 0x14c0e84a1785a2 0x160c44881da9ecb)))) (q (q (q (w 0x22526dcc1831b72 0x3d7c15986ad1366 0x1e443c9806d09c6 0x3d7c4cc86ac912b) (w 0x266464181269333 0x4aa641cf5f112a 0x20cc07b800f00ee 0x266464180df01ca)) (q (w 0x1e4c44a8f5f0566 0x16040c948958f22 0x1a6a4ccc1d103b2 0x243c4ab40118022) (w 0x394e1908e529907 0x5c21d83271e19 0xc7c7974f2b9e56 0xed479583a49ebf))) (q (q (w 0x13a42738457109a 0xc0a795c43b00da 0x3d7c7954f6783de 0x225421d877508ae) (w 0x3c340a18f2c9e57 0x115c72983b5074a 0x35943ce4f0d909a 0x3e407d8f0c9e5b)) (q (w 0x5c21d8f2b0eea 0x1b427484e7112a 0x3cae2e786749e1b 0x3cb27afc083001d) (w 0x23bc6684f2d863e 0x3cb47b4cacd0f2a 0xacc786843b08ae 0x243c10d81d09ed7))))) (q (q (q (q (w 0x12fc03b88b5034a 0x1e8c3ce800f0306 0x115c18f80e501be 0xb745634f6d8876) (w 0x22d409f87c50f42 0x1e540078d450f9a 0x26cc7b68ac78f36 0x37c07284570632)) (q (w 0x138c44a843b1ed6 0x3c3678682b300da 0xacc21d8f2d08ad 0x3cb44d98f6c9e5b) (w 0x3da41594f2d8566 0xc645634f699e5a 0x37c07284571982 0x10ec1598f2d1ed2))) (q (q (w 0x1e1a563c06d112a 0x1c5c6e44cc1936e 0xc7c3218c971e6e 0x330445b80f90642) (w 0x3dc4a782b306a2 0x20cc21d84710072 0x2b1c03688951e1a 0xb74462890e9983)) (q (w 0x5478787749b93 0x1a847708f0e9e5b 0xe434782e5000e 0x3cb2172c43b08e2) (w 0x21341da82e5158e 0x225478688331982 0xb9645b801700da 0x20cc17280f90ee9)))) (q (q (q (w 0xb963c88f0d158e 0xbf2350c1f50519 0x24dc77286750bfa 0xbf244ac6390cae) (w 0x14822ebc6750bae 0x181420a4ac7883a 0xc40a386710716 0x7cc23a813705fa)) (q (w 0x190c09781f503de 0x9ec13c81771ca6 0x5c21d828f052a 0x1bb438f84e305ca) (w 0xe9436486ef0d7a 0x1b427484e7076a 0x1e7a097c31f0642 0x28ac1a581379aee))) (q (q (w 0x1ab405c80f708ea 0xc7c097879d0f26 0x13043d184e30876 0x2d7c17e412f80da) (w 0x3d047728cef03e7 0x187c13c8019154a 0x33ec3c9828f052a 0x128c1da8711025e)) (q (w 0x13a427384db05ca 0x1e6c42688b700da 0x1812097c06d09c6 0x2eec64b44158b9e) (w 0xb9400b8b6f1e5e 0x13a427383b5074a 0x4bc45b877500da 0x4be00b878f109a)))))) (q (q (q (q (q (w 0x11c2321c57b1361 0xb94419843b1eb2 0x55235ec8b7025e 0x55662b85810b56) (w 0xed42568f3f1b09 0x11c418f83210072 0xb9409788330876 0x3e45dd8c849363)) (q (w 0x361401c843b1e86 0xb9403689b10072 0x4bc419843b08e2 0x1aee35d89e285cb) (w 0x12b405c8c990dd1 0x390c1a88f250d76 0x14141da837d0642 0x10ec238834b01ee))) (q (q (w 0x46c0a087608d77 0x21dc1cc8053011a 0xd2c18c877b0fa2 0xe6243bc43b08e2) (w 0x4fc2c2811b00a6 0x1e8c05c87950f42 0x3dc18c88770eea 0x10ec23880390696)) (q (w 0x1b5c37982e28173 0x2d840f8864110ef 0x2c7c30386730cf2 0x154c73183d307b6) (w 0xb9435d84ad0172 0x20cc07b84710072 0x4bc03680170876 0x1af445b83b51366)))) (q (q (q (w 0x38dc0c981d2802f 0x2e64718f1080db 0x7aa097c1770521 0x12d43cd42e58402) (w 0x5e159884d002e 0xc4a159c3b1070d 0x27bc2b543b19772 0x108c19983948877)) (q (w 0x25bc38e8a548d77 0x363c4b346bd84fe 0x2408280ee9067 0x9fc419484d81a2) (w 0x22de72e81d89067 0x25d21cbc37b072d 0x2346d248e382fe 0x26ce2f0856a9363))) (q (q (w 0x18524f1c4330a49 0x25d40f54aa58bce 0x2aec2c288b2963f 0x28dc58f48b3811e) (w 0x76c10c890f1ada 0x20c6f24a3783ae 0x152c6d88548963f 0xf04281851a96c3)) (q (w 0x2abc33183a70752 0x19d42e2856a96df 0x28de0c18a369983 0x36c26b6cb5f0829) (w 0x36162a585490052 0xa6c1508281111d 0x363e2cc8e6a911f 0x28da6d2c5c51689))))) (q (q (q (q (w 0x3c60788581163e 0x2c7e2d683310a9d 0x22da6d8c49309a9 0xa1441e83ed1dd2) (w 0x190e0d38d4f0c86 0x10520f9c2e103e5 0xd4447448b7846e 0x390e2f483749bcb)) (q (w 0x3a731c01915e5 0x12ac4524e6b93da 0x14d422b4ee1897a 0x2aec47287cc8a6b) (w 0x10a429247cd885a 0x3c36212861891cb 0x3c3e0958e671591 0x3922788c1010555))) (q (q (w 0xb7458b4f258d9e 0x37e61ac8df8962f 0x5da796c61b0ced 0xfdc1c34e8d9d1a) (w 0x35062be8d409e5f 0xeb279bc8c71bf5 0x3d0e20e8f3f8852 0xc3a7acc0130529)) (q (w 0x3da613585b3139a 0x1e1242bc64510ad 0x26f27b5c31f18fa 0x38aa7b6c0fb06b2) (w 0x86c45d4f6f8482 0x11cc07b85529ee3 0x336666c82e89ee7 0xfc457a4f758d0a)))) (q (q (q (w 0x2db27bbc6450d06 0x1a4c5fd4f79829e 0x2d9c3aa4f7b854e 0x3dfe7ab8aae9efb) (w 0x3e066d485b3118d 0x185a7c1c1fd031d 0x12942a54f858bbe 0x2da430944a58a8e)) (q (w 0x2da653f85dd1b52 0x3e1e19c818d0a95 0xcc41d684190c31 0x3e262a386471772) (w 0x764047811f0c85 0x22440ec4643834e 0x2f9c3148f889f17 0x26027c4c5ab1452))) (q (q (w 0x124c6fd4f8d8bd6 0x3e3e66c885b15ea 0x1bea7c8c5eb0ad5 0x25fa7c9c9cd0202) (w 0x87c4fa4f958c92 0x10ee21d856c9f2f 0x2f947ccc9cd054d 0x3e327cdc27f034e)) (q (w 0x3e3654a82d305d2 0x3e227cec0651b75 0x2f944e64f898afe 0x3e8630d89c69f3f) (w 0x321279ac42d1e69 0x3ec7be4c8584f6 0x24e01f80929f47 0x38ba7d2c13f0229)))))))))) (q (q (q (q (q (q (w 0x1b2717cf770792 0x2f9c5dc406d833e 0xae415b82a69f4f 0x16cc7944fa99dd2) (w 0x7ac4ac8f909e53 0x245e19889169f23 0x7aa7c2c4191f09 0x2f2c3358fab8b66)) (q (w 0x3eb633386290c92 0x184a663c5df198d 0x16c41d64faf8432 0x3ece2f28d7e9f63) (w 0x27c27d7c2251f5d 0x3ed633b867305be 0x18a43248bcb03d5 0x32462b98c909f6f))) (q (q (w 0x26027dcc14b0605 0x8741384fbb8be6 0x35ca05fc0c7017e 0x2c3a10ec6630c52) (w 0xecc5874fbd87fa 0x3f0602b81189f7f 0x3eea7e1c3c1155d 0xadc16b4fbb9eee)) (q (w 0x3f1e7bb8e2c9f8b 0x25d27e1cfc30cc5 0x30c278ec5b91e3a 0x7f42a64c319c3a) (w 0x3f2e2f589f49f93 0x70a7e6c1690519 0x9fc7274fcf80b6 0x2c7e2bf8b1e9c9f)))) (q (q (q (w 0x2e8a663c579198d 0xc146544ba383e2 0x1c660f287189953 0x1c6a66bcf3519ad) (w 0x19b47a9471b8c5a 0x2a4e09f8a929ea7 0x242a7e8c2010cc9 0x181a485c40300c6)) (q (w 0x19247d54fbf9f7e 0x185a7d5c6670cd6 0x46a7e9c4190bce 0x3f5e0a68fd580ce) (w 0x2dba7eccd6f0c21 0xc5a5b7c6470992 0xaba0fdc66503f6 0x1347254fdb8c5a))) (q (q (w 0x3f7e03c839a9fbb 0x242e1c3890b0711 0xb9259dcb3b1115 0x29f414c888b13d6) (w 0x5ec4ab42e594c2 0x5b41484fe1921e 0x4b422f83949fc7 0xe4419c8f0e9fcb)) (q (w 0x199431489750a9a 0xb9c4e688bf0b72 0x28521c8c3170622 0x9fc17249758c62) (w 0x3f9e16689ea85cb 0x3fa63488e490a1d 0xeb27f5c15b145d 0x243c4474fed8b7a))))) (q (q (q (q (w 0x3fc607b89b69fdf 0x3fce35388c71b51 0xaa27faccc70759 0x7f46b94ff78c62) (w 0x3a7fcc52d1922 0x3ca44634ffb86d6 0xb7433c4f299b52 0x15bc31885c5055e)) (q (w 0x11cc1a580f70ada 0x18627fec4e3122a 0x24fe181822f127e 0x132426884ef0759) (w 0x365e6cb88ee9fff 0x2cae4878b2b03d5 0x452800c27b0521 0x3ec08a500381f2))) (q (q (w 0xa540ba8752a00b 0x191c33150079e82 0x12940138c54a013 0x14b42ba83351202) (w 0x16ac7fc889ca017 0x134c1d6500d8ae6 0xbb47bb500f8996 0x404e7c6885aa023)) (q (w 0x2a5480ac5e10c2d 0x40660138468a02f 0x22ea80dc341130a 0x1e5a80ec31304ae) (w 0x6ec14a501f802e 0x138c38d41bb8606 0x1e440dd811a8e37 0x1914556884aa043)))) (q (q (q (w 0x4086810878e955b 0x194c28784e310e5 0x10147f448738aa2 0x454289805f01f2) (w 0x1e4c4398efb0236 0x9bc80b8fac90e7 0x1e543d0875b0af2 0x21c4271851107ee)) (q (w 0x2bf2438cb511ef2 0xff464a89150882 0x1e9257ec4e30a22 0x17c07c8afd2026) (w 0x21c477d811b022a 0x128c3c98b510aa2 0x5143c7902110e6 0xa3c16e898c90e3))) (q (q (w 0x372c288487385fe 0x2bf613b82ae931b 0x2bf27f4c3db1929 0x2a5414789cd0356) (w 0x6ac0f54afd85a6 0x21c64388774a02f 0x1e4a5e4c2311791 0x1e443c7811b0376)) (q (w 0x40862c8873c8377 0x1d54811c2dd1e55 0x409e0b68f18a04b 0x32520ddcf230375) (w 0x9ec423847507b2 0x15d44804c958c4a 0x3b42314f238a5a 0x22ec0d58fdaa053)))))) (q (q (q (q (w 0x1e6a815c3130cce 0x2bf4815487190e2 0x40b639e879ca057 0x7ac65785910b72) (w 0x40ac17582e7152a 0x4072815c4cf01ee 0x3254147502f899e 0x40ac08b806b00be)) (q (w 0x32563c88efb0aa2 0x40ae0fa81ef0c11 0x1d6a64acc950f1d 0x40c608d878f00ca) (w 0x3254819c13f02ba 0x6ee0dd901f10e2 0x21c61888f71062d 0x64a0ddc1bb0ee9))) (q (q (w 0x32560e98e370402 0x29427b8c21b03d5 0x100c3014a51834e 0x199410081d2a06b) (w 0xab43168309139a 0x40de56e81a71a9e 0x50c6cc8e8b05fd 0x40e614782771d17)) (q (w 0x40e281dc2411dc9 0x6144c2503d834e 0x40f43c8503f8a5a 0x15bc41e897aa07b) (w 0x20dc33982dd0b8a 0x25ee2718ffd0c3a 0x3ff60dd903d0f25 0x18b43198ad71c71)))) (q (q (q (w 0x3a760a88e9ca07b 0x40ee17f903b0605 0x30cc1d285952069 0xa540b98752a06b) (w 0x325c81a85cf2083 0xc8c45c503581f6 0x1d6a45cc1751bba 0x4fc08d879500ce)) (q (w 0x2b72821cadf15ba 0x411e08a9045827e 0x2c8445c83e32069 0xab43d087950f3a) (w 0x1e440d3904701ee 0x40d62bb857d0af6 0x45407b8afd206d 0x40d43c88add027e))) (q (w 0x14f20ddc1bb1ffa 0x51c3ac4ffd802a 0x6ec3ba4cc5998a 0x231c14282ae8377) (w 0x15c431882a6a06b 0x20dc1a585c505ba 0x40de23984771102 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,108099036648620036),(8,224859053506566),(11,712789),(35,13825794191),(54,70126110063690805383889065),(73,7379382259649973657732),(75,900812294652559497),(76,116560313385109),(82,62871669684270893737582734),(83,123151678365775),(84,539804728798110070748749037703),(92,1040442026183803012),(95,4868293345967529398097962876371080),(98,53332622876737),(120,9335137994713458876569),(122,1026937826452086931),(151,88255274419400942658322436),(155,125907370319974),(157,8412530502476195242009),(170,9335137994716076343465),(181,454899299512557576),(208,8265100717857529208985),(209,9664471073),(218,4058747622506346389541),(221,1139537711398584407),(227,77077544414117043620905126),(228,1080973868241920017),(230,123709823770784),(231,563003286044188752),(241,220455974060076),(249,69827176177711),(253,626473226597592421681140826272),(255,98967322140813),(270,626468995062080377694524375208),(294,2271751207637107473949635981131780),(295,2662693),(314,8855301951524280041616),(318,1085497268072390852),(324,1139534964633067667),(345,418877101442646084),(353,124258908332187),(354,192970331111500),(370,1148557008502694056),(372,140200686117036),(381,508942494772543496),(402,9335079442971306139816),(404,9298167939327208341652),(418,954875284611965093),(439,1013428127551135879),(448,4362412049),(456,76473007604740694866133145),(459,4706088545150464936051577227116678),(466,224306412503116),(472,8892199942722309013664),(494,38387453479846891496267846),(496,1085473625820594345),(497,572019280922140745),(515,563003284902903825),(522,572019282331172911),(535,3763397025106856566790),(541,76775645027646455489609894),(559,125359158239381),(582,1148524019999645856),(594,626467786025566774630070681732),(600,37936372719621),(607,125906699329705),(631,1148557009375469775),(651,42373706459990957543757139521574199432),(661,140200686010518),(665,4501496501875354517541),(666,454917993894920229),(681,675609770678083678),(682,1044962122311188615),(723,139104999932013),(747,906210496653181138926179983422),(774,1148557009375207605),(801,596757225156450570135946928281),(807,1017933926738911410),(823,508966136890007593),(837,213856219611140),(838,53332622876704),(839,216055242866692),(840,218254266122244),(841,106115489980583),(842,213858904293420),(843,222652312633348),(844,3318039),(845,224851335888900),(846,959366236768223379),(847,21762140573662811898560516),(848,59926940893229),(849,3350793),(850,76774168810667520975085650),(851,1148557009375109293),(852,140192027934743),(853,3318029),(854,106113677860960),(855,3186967),(856,1148557007965921332),(857,3252503),(859,139104060145843),(860,3350807),(861,8301958181607116439685),(862,139650124660884),(863,138546988810332),(865,3219749),(866,3252517),(868,3350821),(869,76472675527315820416852062),(871,3252519),(872,3285287),(874,3350823),(875,216057927548972),(876,1787960941393371154),(877,217707194990636),(878,213861052039244),(879,222105241501740),(880,224854020571180),(881,167679415926828),(883,9408852905719624155286),(884,106113677393944),(885,360328107062009881),(886,216060075294796),(887,220458121805900),(888,9408875411621186699424),(891,69827377356839),(892,3350847),(893,127006345101462),(895,572024229395554336),(896,3252549),(897,3318085),(899,1328575085757480966),(901,3252551),(902,3318087),(904,222657145061452),(905,218259904036963),(906,217709342736460),(907,224307217989731),(908,1148557008100016303),(909,1130485978365698135),(910,106114818867350),(912,130306960736462),(913,3318097),(915,1085469776657350801),(916,8389492787),(918,3318111),(919,1139543211574468808),(921,3187055),(922,76472675504793973183782980),(923,140204712665248),(924,6644211748),(926,59380406329385),(929,9408979020803848446100),(932,8449626689443103211589),(935,140202833862860),(936,9335065928324669931654),(937,238716071970914308),(938,238716071971201030),(939,8892362091552025682056),(994,123705863905296),(998,8892344063956423540889),(1045,463922444504809545),(1046,1148540514956067020),(1047,12752167062),(1048,69827377741886),(1049,106115557138601),(1050,563009333223923780),(1051,69825297276990),(1052,1148536116574019782),(1053,463922444504735766),(1054,1071984270166614182),(1055,572024230469492798),(1056,140203706269907),(1057,68916188124400893555818644),(1058,12483518613),(1059,51682885394454),(1060,1139540462862508180),(1061,140204713017564),(1062,116558367203463),(1063,8523849820),(1064,1013428127551529110),(1065,959382182841196677),(1066,679989),(1067,77078356016810342667853976),(1068,60480052568134),(1069,140204712886460),(1070,990909030104211609),(1071,1148557009375502556),(1072,66497118752335101304799272),(1073,4649007398023202455628),(1074,869278850789474400),(1075,1148557007965921461),(1076,66497598484775708381413400),(1077,1148557007965823149),(1078,689133215487361088),(1079,1148555360108077246),(1080,1139531664957341856),(1081,82467734593568),(1082,454910297179234340),(1083,288265014660677676),(1084,8707894651363880632489),(1085,8560329705974398525606),(1086,1040449725517078678),(1087,69827377872990),(1088,572017632124526614),(1089,572017632124526662),(1090,6510256196),(1091,1013427028241260745),(1092,69827377872958),(1093,140204713017532),(1094,4612194981816908292169),(1095,846776247426293908),(1096,106115355779241),(1097,990909029768831124),(1098,1819524076835577921),(1099,1085491220020011168),(1100,801723201406500896),(1101,96113661366432238636785710),(1102,1139543212245614780),(1103,9371635122109512581172),(1104,8855126288044705611828),(1105,14462706743492684611590),(1106,3320765255823988736044),(1107,118209446748295),(1108,117110606307475),(1109,968384434159108228),(1110,11946606655),(1111,1139548159443738805),(1112,120960709206164),(1113,72846082571931021915398279),(1114,104464947290247),(1115,572019282331312175),(1116,55530236583941),(1117,1139531664621707438),(1118,1044947826982305928),(1119,105015844151461),(1120,1139543211641512124),(1121,12013584516),(1122,104465350074518),(1123,17114325164),(1124,6641553030194527731764),(1125,7822144650911939199040),(1126,8892375584755768656008),(1127,8302003219252859027591),(1128,69825498669118),(1129,9335137999664684245200),(1130,14161330326),(1131,1139534415481462938),(1132,1139534415682732237),(1133,5704810547),(1134,572019281996005438),(1135,1040442026653720711),(1136,1144045712428294318),(1137,9335097462319832473769),(1138,1085491220020043936),(1139,572019281996038214),(1140,572019281996062790),(1141,9335137996364538290345),(1142,118207768879236),(1143,10268893316),(1144,8892235973167320187016),(1145,8523849825),(1146,6778429481),(1147,68727060865116),(1148,10805059632),(1149,11879587905),(1150,70125114011524982825549849),(1151,905311496300576913),(1152,8560320698775009566884),(1153,201766424133708),(1154,33854018585810625662386222),(1155,140204713033950),(1156,900803498021822473),(1157,2292135137996457148764911801876486),(1158,31131979875570177766735876),(1159,139100905971886),(1160,178676679950412),(1161,563012083076866084),(1162,572010484829143110),(1163,9335097462319832735945),(1164,454910296507981865),(1165,55531042119757),(1166,1148557006153785504),(1167,137454121795771),(1168,454892702644117542),(1169,12013912236),(1170,69827377856604),(1171,1139534965237235890),(1172,6510256210),(1173,8412616123095850721344),(1174,4169401060404647960601),(1175,72846562326915467196104877),(1176,1085498367650955437),(1177,76171219038349435975893196),(1178,140204578291884),(1179,68727664943149),(1180,11878801440),(1181,508960090515308561),(1182,360328107061862407),(1183,72846488539872644722860064),(1184,8255144021),(1185,50583239565348),(1186,626464157919780223450692714646),(1187,62127776063527),(1188,1085495065357181009),(1189,328801260268757017),(1190,8412616116498780954676),(1191,69825297129531),(1192,10133700633),(1193,563017029805252677),(1194,8892362091551219843205),(1195,12617949348),(1196,1040433780048076967),(1197,1007669),(1198,8389361717),(1199,508960089106333764),(1200,68726725247061),(1201,563012082606973001),(1202,10804731912),(1203,106115557138606),(1204,8389361747),(1205,68725651447876),(1206,9194176537),(1207,99517749108884),(1208,900799097895395409),(1209,756683907134595081),(1210,124807523197088),(1211,69825297104947),(1212,68725987065881),(1213,8560329672983143260247),(1214,122606351818844),(1215,1126004373065261210),(1216,140204713033918),(1217,1067458677488173236),(1218,8560320698775009263749),(1219,563017031214735452),(1220,454892702174330888),(1221,8389361715),(1222,4685909895568966672416),(1223,109953914503193),(1224,3726571094801937383449),(1225,9371909852130196578344),(1226,137454121820307),(1227,1040437078246555688),(1228,596741507091464576815783280772),(1229,122060220833942),(1230,905316444572688532),(1231,140203907596460),(1232,35736879628305),(1233,125352715100269),(1234,131956697178221),(1235,9298023809293577765012),(1236,118211795779732),(1237,4362469401),(1238,10805059646),(1239,59380406312996),(1240,1085478022457639057),(1241,8892375605650314879142),(1242,1085498367650930864),(1243,127005741097110),(1244,328789163828887577),(1245,60480052420678),(1246,495452589698629654),(1247,869299193835159697),(1248,954846694020915332),(1249,1148524020469334161),(1250,626470506108633892545824719017),(1251,572024230469492830),(1252,8389304402),(1253,139650863194285),(1254,12953575596),(1255,117657945956485),(1256,572019281391935567),(1257,1135012672032972972),(1258,1013428127752904902),(1259,572019281995890736),(1260,1040455223679312073),(1261,14430027923),(1262,55531042054180),(1263,1148555359034204353),(1264,1080994217999040653),(1265,1085491220019675281),(1266,60480052568102),(1267,8389607509),(1268,8523849813),(1269,1026924081684324520),(1270,13356122247),(1271,1144046262788087982),(1272,38387490413869084560539692),(1273,463922444504735782),(1274,1071984270167023791),(1275,8486470663286946070681),(1276,91819959591047),(1277,815249399827603589),(1278,1148550409084117152),(1279,67627347927110),(1280,1013430876196380832),(1281,1139534414541824160),(1282,1085491220154278048),(1283,1085491219684516000),(1284,68727664943205),(1285,1040455769877504071),(1286,69826370846779),(1287,87971199107205),(1288,508946894630821896),(1289,508946894631018513),(1290,106114818891936),(1291,1139531664957284500),(1292,132504104698016),(1293,127006345150639),(1294,463926292795432998),(1295,131400163344478),(1296,14832099453),(1297,106115489857681),(1298,140200686010534),(1299,103366240837765),(1300,1139548160853319868),(1301,463918595878494230),(1302,1044962122310688903),(1303,9335079428127093751968),(1304,959382182505652377),(1305,122604070346814),(1306,572025879736934494),(1307,9335097462316812542088),(1308,968391031027835033),(1309,1148555356685082799),(1310,1139534414541717664),(1311,8892402626148500578480),(1312,1148541614467629206),(1313,1085494519158849702),(1314,8449626707038779580580),(1315,360328106927792145),(1316,132504104640672),(1317,4612194980715517452305),(1318,127005539614855),(1319,106115691421877),(1320,70126220951341722898866310),(1321,495452589698654246),(1322,1144019870616305812),(1323,77078245457941440411009158),(1324,1135012671898640556),(1325,1031423832416747653),(1326,140204511314031),(1327,16040476847),(1328,140204712542383),(1329,12148138134),(1330,1139548706582134934),(1331,4685981958109867147281),(1332,8560329696077853819015),(1333,1148541614467727510),(1334,10066845735),(1335,572019282331623472),(1336,1080943079768596521),(1337,106114617442454),(1338,140199880654998),(1339,56631627399206),(1340,8855121781692070961176),(1341,140200686035094),(1342,140204712632501),(1343,1148550411634352305),(1344,66498779297098099254927508),(1345,959377233696587923),(1346,8855391997672062066729),(1347,8855337954475728314409),(1348,307043285955912527111399260236),(1349,116558434312327),(1350,104465551253639),(1351,8855337958878606925848),(1352,1139534415078768788),(1353,123709822853153),(1354,139101174472878),(1355,138551150149807),(1356,8892402627798036652237),(1357,140203236270255),(1358,1148550411634647238),(1359,959382179284066437),(1360,79169199611936),(1361,1148550411030347948),(1362,8892393607403165581487),(1363,1130533264211607716),(1364,9335115476717939490980),(1365,9298185943824139460677),(1366,140204712886445),(1367,9335178533160573698252),(1368,9335133490567028842644),(1369,1148555906575147156),(1370,140199679328406),(1371,959350843269857414),(1372,117108257235078),(1373,8892344063958369771673),(1374,32946549349750620708782124),(1375,250093509938992619872183500836),(1376,8486403092793753395252),(1377,14647138180724011745284),(1378,8855473082259450224692),(1379,8892344075504718569632),(1380,84122774159492),(1381,959366238378991749),(1382,99517144924293),(1383,92919940923524),(1384,950352440175247492),(1385,1085491220154384591),(1386,35737148006417),(1387,626473226597632967273738838226),(1388,77078356133923176916361426),(1389,55528894382121),(1390,139101174309024),(1391,139103321989265),(1392,990909030103941189),(1393,67626743537705),(1394,563012082606710825),(1395,9261305965378909757502),(1396,103366241173637),(1397,122060220457095),(1398,3136320334185749331972),(1399,1080994217999302821),(1400,56631425687559),(1401,5704810549),(1402,140204712902846),(1403,9335079442970970595496),(1404,106115355779217),(1405,1837530776884428881),(1406,9335092938926512586805),(1407,563003285440167968),(1408,508967237811044429),(1409,138003139313814),(1410,140204511576257),(1411,387322213545590788),(1412,567488191557648428),(1413,62126769381408),(1414,69827377897573),(1415,37480722248671019093557292),(1416,139102986404019),(1417,10805764121),(1418,53332421550148),(1419,106115489062945),(1420,69825498669088),(1421,572010485097603104),(1422,140204712566932),(1423,1085493418036633764),(1424,12953575550),(1425,1080994217999442092),(1426,105559626096665),(1427,14831755346),(1428,75319768064036),(1429,1139531664151920812),(1430,14942047364883322912774),(1431,68727664844845),(1432,175375997321260),(1433,1026932878649893029),(1434,117110136283270),(1435,7674777890300112208007),(1436,65894131933376791251583111),(1437,1148557009979285692),(1438,1148536116574019785),(1439,1139527817807634633),(1440,104465550336023),(1441,3726625152843020312601),(1442,130299712094288),(1443,53332018855968),(1444,8389492833),(1445,69823350923296),(1446,328785314934104086),(1447,140204712902849),(1448,40134926139417),(1449,7379562373944026071057),(1450,108312969494662),(1451,8389361723),(1452,30224768984008543076139012),(1453,68726725288021),(1454,508963389318750249),(1455,69827176046639),(1456,70126147164364328548991108),(1457,72846488431829686724542526),(1458,33853465129440271045066768),(1459,3557138473),(1460,9408979020804318355649),(1461,33853243727977340482420752),(1462,22542136057873),(1463,76776124679019519622734038),(1464,905332389906620425),(1465,68726255132717),(1466,1040453574143418569),(1467,563000535318634528),(1468,981902929958609095),(1469,178671847522308),(1470,25390246441303524050518020),(1471,12617949332),(1472,22542136057861),(1473,53332622934081),(1474,123315119465542951681663035),(1475,1148550411030372533),(1476,118207634522244),(1477,14429642884),(1478,68725181653069),(1479,56631627227183),(1480,68726255427661),(1481,33853944789827131569438764),(1482,59380540940324),(1483,3726656680789526233092),(1484,8389353557),(1485,139101174407316),(1486,454889953395154949),(1487,9408924972660920287408),(1488,59380540940356),(1489,37480832969660160073408558),(1490,14610258205025279508553),(1491,139101174407332),(1492,55531578957860),(1493,96114288681857373589422126),(1494,1148550411634589886),(1495,91812442480648),(1496,1071983720276877513),(1497,56631627014151),(1498,990910129817288852),(1499,1040449725718405270),(1500,132504104681649),(1501,4630945797),(1502,15053047628335000698926),(1503,490917101146767368),(1504,1085495067505197165),(1505,563003286044188704),(1506,131945757810729),(1507,1819489987478298665),(1508,571992889958408224),(1509,1085495069049110703),(1510,106115489988783),(1511,118211594494087),(1512,10847149439983603220503),(1513,1148557009375445173),(1514,563005484866117705),(1515,1148550411030372524),(1516,454903699236519941),(1517,9408924972109419585729),(1518,8191322725117680476198),(1519,8560329699926614810760),(1520,8892371093253386739848),(1521,8412674679794329354372),(1522,1139516820744937641),(1523,1139543212245352635),(1524,53332488609824),(1525,9335178533707510620334),(1526,108306794856456),(1527,68725987065888),(1528,1824027674583752780),(1529,1783495277937418316),(1530,563012082606932016),(1531,9408965499558397796542),(1532,7822068058931142991945),(1533,1035932379846656168),(1534,999917328869679127),(1535,70126220933327874010955926),(1536,486444291670548557),(1537,968391031363379333),(1538,8560226111637156855941),(1539,1040453574143320214),(1540,70126110207819738898301060),(1541,8892375589155761168519),(1542,279804977871408416812245041188),(1543,1044949476249747589),(1544,70126110207823587592184006),(1545,959382182505652371),(1546,9408965509455546138830),(1547,9408979020254428250318),(1548,7674750867053080666247),(1549,126452360945775),(1550,122060220735623),(1551,118211661054084),(1552,77078319244940828349309135),(1553,1148557009375371469),(1554,563005485335814217),(1555,1067478469435760772),(1556,12027664488512367419431),(1557,277331515718200808123054522372),(1558,56631426162767),(1559,14462814868921438027822),(1560,68010120926460533521105029),(1561,69826371084375),(1562,104465551450281),(1563,140202431144134),(1564,55531511914501),(1565,77077212210553992518533158),(1566,1076486768202145926),(1567,123709890928846),(1568,33853944789819433645621292),(1569,11140587543),(1570,12751003671),(1571,1013431975842226336),(1572,1035950524204638342),(1573,905307647540011140),(1574,434195),(1575,905323041642455173),(1576,9335178524913900683425),(1577,9371810782839435542678),(1578,1139534415078654100),(1579,1139548160853319900),(1580,524947029589566527259999912080),(1581,139104395731104),(1582,55531511914569),(1583,454910296508121096),(1584,8254824484),(1585,69521536631063728872407177),(1586,97866803740807),(1587,130299040931908),(1588,122060220809369),(1589,83019436843090),(1590,508960090515644448),(1591,118210788901017),(1592,1035950523265114246),(1593,69521167673658758919274630),(1594,8486470663288422318214),(1595,689131017068421254),(1596,508963389319012425),(1597,122602056753184),(1598,1040457421158686884),(1599,6235720156976914792583),(1600,87971199090823),(1601,139100369043620),(1602,247613700556333182251805229060),(1603,8412674663849263308932),(1604,88517196365916),(1605,2576145822525718206518734099038252),(1606,8892375604550803300525),(1607,508960090515800137),(1608,1085497268072390820),(1609,118211795796118),(1610,71637415128336662732808358),(1611,1842020078028251140),(1612,232759931426677612220204130308),(1613,9408978994413220364461),(1614,161084493905996),(1615,1031445275377049801),(1616,140202632167596),(1617,1031445275242807497),(1618,508946894630887441),(1619,66498779297103047728365716),(1620,106115691356337),(1621,1035925232349929606),(1622,8486358055153648713862),(1623,1139540463198052540),(1624,8892393620598513279152),(1625,118211795796103),(1626,1085491220154228896),(1627,6376087637),(1628,1126026915805282482),(1629,120960574963845),(1630,887312492832915590),(1631,6509764630),(1632,70126220951315329720467518),(1633,1085491220154384585),(1634,4888617854601231269958851190071320),(1635,1085494518957596873),(1636,1148555360108077278),(1637,1148548761964372158),(1638,1148550411231813822),(1639,70126147096801536703266948),(1640,905316444102901908),(1641,76473007690320082902622356),(1642,1031441426750709908),(1643,626470506219336877185846263984),(1644,1148557008569901247),(1645,8707908163812835532964),(1646,9335178527112722751676),(1647,118211594543254),(1648,9371954915622180765846),(1649,117112082899092),(1650,122060220809351),(1651,9335137996365948010660),(1652,118211594215559),(1653,123709822853201),(1654,9335137999112780685444),(1655,38386900045993434027507756),(1656,1139528917520589001),(1657,508960090515251217),(1658,121506840191070),(1659,8560329692229227577479),(1660,138003609215111),(1661,1013431976714576025),(1662,4362584089),(1663,572025879736934462),(1664,8892393620597372362921),(1665,1031445275242733716),(1666,8449599694788474871961),(1667,968373436022988947),(1668,4362469393),(1669,8892402629995650343087),(1670,8892362091551219982469),(1671,138554573168781),(1672,1031441426146336915),(1673,68725651185700),(1674,9408852908469007302810),(1675,140201759989950),(1676,9408852908469007327386),(1677,999917328870293636),(1678,139104060408019),(1679,139102516814029),(1680,7674750867053080682629),(1681,1135039063399170237),(1682,508967236401635369),(1683,1040449724912705683),(1684,8892362086054467592393),(1685,8892393620597305114799),(1686,1049465172316979241),(1687,6510092350),(1688,64987400661665223802036359),(1689,69521425950599287018160262),(1690,990910129817165977),(1691,122060489285782),(1692,120410952876127),(1693,1062977070777917636),(1694,1148557008301646017),(1695,8892375602350102446216),(1696,1040442026183917704),(1697,905311496300576903),(1698,110511657263239),(1699,13503584177088541343783),(1700,140200685912214),(1701,1139534415078768836),(1702,1148557009039925461),(1703,127005539770518),(1704,959366238378950809),(1705,108312164221061),(1706,118207768764551),(1707,1466421),(1708,1144037465621381325),(1709,1139527816666587289),(1710,12148048020),(1711,463926291520200745),(1712,905316444572688534),(1713,3557105669),(1714,125906229469332),(1715,99516071190662),(1716,1040453574142902404),(1717,1144046262788145329),(1718,572024230469533743),(1719,72241878047169870420320452),(1720,4612176966318283071541),(1721,71335183677961894102401192),(1722,9298194932881452474438),(1723,127008962560169),(1724,83569393803297),(1725,68725986992196),(1726,123709689569481),(1727,140204713033900),(1728,1139548159443722414),(1729,792726454290980997),(1730,70126147164364328548991125),(1731,122060220711065),(1732,8449626711987856973988),(1733,131957436235919),(1734,1139541013222342862),(1735,37783101318059662709833774),(1736,64383048409795004600410237),(1737,68725987065921),(1738,1148541614467629209),(1739,99517144965271),(1740,4362280982),(1741,8892393616748611764393),(1742,77078245444430635421286422),(1743,968361891083763847),(1744,9335065929424987136153),(1745,116010624778388),(1746,131407545245776),(1747,1031442526463664276),(1748,1148557009375518910),(1749,62128917061649),(1750,490936345016475718),(1751,140200484135007),(1752,1008928926910283980),(1753,1004372544080191591),(1754,1148524020670898357),(1755,7859218305040390627481),(1756,8449514115399096279176),(1757,1677860872),(1758,8560329705973458739335),(1759,8560081978854747472005),(1760,12752216230),(1761,9408979020801700774077),(1762,483381),(1763,572010485164728352),(1764,9334903781143751082047),(1765,4685909891720273322016),(1766,114905475432480),(1767,140204713033921),(1768,53330676416537),(1769,68725986992181),(1770,76775681939149551442460846),(1771,9335137996365679403184),(1772,1085491220153835665),(1773,1139534415213011092),(1774,55528894382085),(1775,139101979844796),(1776,47833453633555),(1777,463918595274121235),(1778,4685981958111746515017),(1779,495452590436966473),(1780,495452590638293065),(1781,544757998046121431976292982854),(1782,1139543211641315501),(1783,139103322218702),(1784,6644531285),(1785,1324083581899038729),(1786,423386199231766547),(1787,1044928033289609351),(1788,31133160660864922755940356),(1789,9408979011457529856190),(1790,4649011904371877331020),(1791,121502545084448),(1792,1040457421158785193),(1793,968373436425642131),(1794,1013416029299310728),(1795,117110136447109),(1796,53332488618001),(1797,68725986893841),(1798,564567156693471053444235296900),(1799,139644487065687),(1800,139652338819167),(1801,17046675548),(1802,138544975429664),(1803,1080917243191697440),(1804,138546988695614),(1805,1144031959606591520),(1806,123709689569425),(1807,53332622811168),(1808,1144037465621504206),(1809,18611017558423014092934938014148599854),(1810,1071984270166507670),(1811,130857387729065),(1812,8412679160296561352741),(1813,2140029502325107515398),(1814,1148541615004565708),(1815,9408979018604691038398),(1816,14899929235),(1817,9335115473968623616188),(1818,905316443633033350),(1819,1044931881915957381),(1820,139104060407987),(1821,1013430876397641881),(1822,118211661512857),(1823,122060220833945),(1824,572024230469533775),(1825,77077839584549018143350918),(1826,105565801316527),(1827,250081419315611304738689441798),(1828,1783478785128718412),(1829,140199276650646),(1830,8389304373),(1831,125906229338245),(1832,1148555359906676908),(1833,27203967239142594794635270),(1834,990909029500002437),(1835,8117526773515532419205),(1836,68725986992210),(1837,572025878663061566),(1838,963883583378350217),(1839,1148550411634647206),(1840,454892702644117512),(1841,46732801253381),(1842,118209446723737),(1843,87971199082632),(1844,29017540449518823783596048),(1845,109413353537668),(1846,8301994206003068993669),(1847,8301994210403799998597),(1848,959354691828908165),(1849,1013430876397641873),(1850,589329282504707858800415850583),(1851,549493036447842323),(1852,968391028141875336),(1853,118208238657672),(1854,108312298430598),(1855,391853304319385607),(1856,1139534415213011140),(1857,1139534415213011077),(1858,122060220448918),(1859,12752167078),(1860,31131795439656287464644612),(1861,97867675475993),(1862,30225285519868054475153412),(1863,68726725238869),(1864,118210252030105),(1865,328789163828871193),(1866,1035941177416278183),(1867,486445391383273513),(1868,4612194981816908029993),(1869,8523849836),(1870,38387564173822132165812249),(1871,162179173105668),(1872,31133455732189113677299716),(1873,1351733),(1874,4685981954812607651913),(1875,34156176249234388490338350),(1876,720660063086321799),(1877,14160724053),(1878,1035941177416278159),(1879,810742502202318997),(1880,563005485268770889),(1881,549493033964593171),(1882,3959857188),(1883,572024229798355023),(1884,30226244885681618611650564),(1885,55531042054197),(1886,314465485176787228646323568644),(1887,3173078699497383575556),(1888,1148515773259808937),(1889,51083240936415667466109008),(1890,463926292795170823),(1891,3726683708984293662752),(1892,69826370871355),(1893,40134926082070),(1894,360328106927792153),(1895,283753167957860360),(1896,62126769553449),(1897,105010944286761),(1898,68726725271643),(1899,15053106176229332729888),(1900,8389492795),(1901,14610393325660497461292),(1902,62129789599789),(1903,53330676531225),(1904,37782363340203724858834988),(1905,563017031214809165),(1906,1819524072808636460),(1907,990909025943101573),(1908,132503634845865),(1909,8892402629996791070865),(1910,67627347927078),(1911,572019281996005414),(1912,56631426015279),(1913,959350843336884357),(1914,792726454290939941),(1915,905332389907071057),(1916,6510256181),(1917,47831507476487),(1918,140204712902720),(1919,62128782958640),(1920,508942496181723153),(1921,1148557009979408575),(1922,123616465476733266517180420),(1923,1783487578738401321),(1924,572025878461669447),(1925,572025877991931983),(1926,8892393620597171101872),(1927,87971198992516),(1928,97867676197011),(1929,3763586205431351590988),(1930,140204712902876),(1931,1139548159443640494),(1932,10847144905045612494854),(1933,9335007370533055692946),(1934,9335097462319832858797),(1935,13429788191944442880044),(1936,9408924975959522279615),(1937,1040457422299799716),(1938,1328615222764298316),(1939,35737148137504),(1940,1148557009375518889),(1941,572024230469156911),(1942,69825632911422),(1943,114903864623172),(1944,12080422953),(1945,1819489987478233120),(1946,9335137994716411928752),(1947,9408979011457529856172),(1948,508958989997170729),(1949,30226134187202777844858884),(1950,140204712902828),(1951,1085491219885859022),(1952,6778429485),(1953,132506252427473),(1954,4543769844176793034921651578470536),(1955,140204511707308),(1956,8892402623947866505385),(1957,8892371098750475092164),(1958,1148557008570138844),(1959,12148064406),(1960,272377942098461808596523040772),(1961,140199678443543),(1962,9335137994716076343349),(1963,139105066926284),(1964,3556843525),(1965,62126769307665),(1966,130298906689572),(1967,761192459464155270),(1968,8265010639265697071200),(1969,4888630234908097343743416488960169),(1970,792726454291169289),(1971,35737148104736),(1972,9335137999112310849705),(1973,4685721942022102832367712372039704),(1974,495452589698260999),(1975,279794096063107694074792304646),(1976,105015844151468),(1977,4685981958111276752978),(1978,9408979025751919280321),(1979,140204712779966),(1980,53329065615377),(1981,8486371573100698812584),(1982,29140145479686),(1983,9335133490566693241036),(1984,1148557009375568103),(1985,851279296895164548),(1986,8892375605649040023728),(1987,8560320698774204096645),(1988,9335137994714801250492),(1989,8560158547195238596744),(1990,1148557008704118973),(1991,77078356084381381253669052),(1992,77077581330138582339649705),(1993,1040437628338643091),(1994,1139515171947372698),(1995,1044962122512343215),(1996,106114818867366),(1997,1139537712271237289),(1998,2751668241),(1999,1139516821416091817),(2000,572019281996046430),(2001,3209972184897231724567),(2002,10804731926),(2003,9335137994714264338609),(2004,1085471425924767910),(2005,1139543211641372846),(2006,9335137996366082179260),(2007,1085497268139057319),(2008,1139543212782469326),(2009,1148557009375060140),(2010,314473646016437503046470606892),(2011,9335183037310225408172),(2012,6510092336),(2013,9408979020254427988142),(2014,2515298598248603998723620597235756),(2015,2515298598551167508531403343396908),(2016,184665178586136583),(2017,9335178533160573698257),(2018,864796144500637868),(2019,9408979012007621132478),(2020,8707894651363545030829),(2021,1148545463832322223),(2022,29140413947945),(2023,328789163828887559),(2024,1139548157296091301),(2025,8892375592454497632431),(2026,40134322102289),(2027,40136536694801),(2028,596758434119235751399917166788),(2029,138001461330070),(2030,1148527317930549383),(2031,8560226109437932413063),(2032,1139510223205408937),(2033,29140413915141),(2034,564567458740417980666567925896),(2035,1139536062601142440),(2036,33551454954395203388096516),(2037,76472970819338938034225305),(2038,1139541012484047021),(2039,1139510223205376148),(2040,127005741096983),(2041,1148557009375518901),(2042,8892371099301371805897),(2043,15235268758),(2044,596758434119240263244606505128),(2045,1040442028197036164),(2046,454917440850173957),(2047,1148557009375469789),(2048,3557064723),(2049,47830903496723),(2050,47830903496711),(2051,55528894349318),(2052,139104060408027),(2053,626467483794107376720407855272),(2054,76473450461726246073434280),(2055,139103053717710),(2056,140204712779969),(2057,1148557008704340161),(2058,8892375605649106927791),(2059,127006076666023),(2060,990909029164556421),(2061,8560320698775479427205),(2062,76472675527316921807798417),(2063,1736791),(2064,130298906320937),(2065,860257356004335663),(2066,472931482903302519370797096966),(2067,88859811116179601865359365),(2068,66498779337634892873875588),(2069,62127776047141),(2070,125351573757993),(2071,626465669814938016584607989905),(2072,92368640671769),(2073,1013416030306050073),(2074,1148520720860758166),(2075,8523143429417253658646),(2076,91263827615769),(2077,1819524076029878304),(2078,9335133490566693298355),(2079,8560329707623531487365),(2080,454892702509613060),(2081,9335065921177307652121),(2082,139101174308897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x328c234844901d9 0xa52823c335099e 0x2b6c3ec4f679ece 0x3c7678e821ca093) (w 0x330631486371981 0x220a825c3e50759 0x35dc713834b0b8a 0x4136538878e9107)) (q (w 0x25ea827c33b0759 0x414e2bd9051834e 0x462451c68f1145 0x1bf41965055827e) (w 0x1ac02b8fe8a0af 0x3fa608c84771102 0x41427e0c0fb1f81 0xb7c5e350518afa))) (q (q (w 0x13fa82cc30305fe 0xb5a27fc3a70752 0x1104239505b8576 0x4fc662505d89ce) (w 0x181c2ce8eda998b 0x1c5478384030c12 0x144458c8ba49db7 0x18941464ba59c3e)) (q (w 0x16441fb866e9e0f 0x353a82fc6630a4a 0x418614782771592 0x11c2831c3191a95) (w 0x9143c74a0b9416 0xb7417e90658f42 0x3c08281af055e 0x4184833c28f04ee)))) (q (q (q (w 0x41860dd80e101ce 0xfdc82783f10a39 0x10c1c6858f0ae2 0x6bc0928053145a) (w 0x11a418c837d020a 0x4fc7af812ca0d3 0xa9c63282dd05fe 0x41341814f5f834e)) (q (w 0x4b2826c13f02b2 0x4134834800f0042 0x11247af844708d2 0x133c23186330c5e) (w 0x198c1428982a0d3 0x260e7ed82af0cce 0x41840dd90690f35 0x3c72a8794a0d3))) (q (q (w 0x1124833506b820a 0x848268124a0cf 0x6ec8358f5f20ce 0x11243198c55099e) (w 0xfcc0284f5f9522 0x41a48308f5e80a3 0x355c1554f5f8f36 0xdc48275061834e)) (q (w 0x191c6608ae70b1e 0x19a42968c2695cf 0xabc16e8ae70c6a 0xdf42678b11035e) (w 0x3df481182ae95cf 0xa3c3d482770c3e 0x6bc0178ae715fa 0x2bf657e887095cf))))) (q (q (q (q (w 0x2b9c6a54b118fc2 0xdc4028857095cf 0x2c4446a8ae680a3 0x39c00781af20c2) (w 0x284a573c4cf01c2 0x1d843d488d520c6 0x4184573815902b6 0x384073800f035e)) (q (w 0x1f740ad8afc9427 0x1f62509c4cf1426 0x1ea48058ae791ea 0x2bf62678afd0fa2) (w 0xaac80582772091 0x2bf40ad87d10f52 0x39c00781af20c2 0x2b2450981bb01c2))) (q (q (w 0x6ec7af80e101ce 0x31946a9800e9427 0x315454884490c66 0x136c67d87929593) (w 0x2b2407b847315fb 0x133c5098a910872 0x19e2509cf5f0376 0x1e6a505c8371416)) (q (w 0x9d2509c7911426 0x3d6c3e242759396 0xeb2564c13f0f42 0x3cfa1dec3bd07d2) (w 0x2c4629281cd0e5e 0x190a3e6c4cf0f9a 0x15ec3e6813f1272 0x133c44b8b109273)))) (q (q (q (w 0x4fc550878e9623 0x11ac49c8b1102b2 0x190a49cca130376 0x69c3e68fad1f52) (w 0x1ea2321c4cf0af6 0x190c80687cd95ce 0x56c62d4aa1899e 0x11ac49c8aa115cf)) (q (w 0x2b6a49cca130376 0x1b845de49af935e 0x2a864e686fa9427 0x2ef63c889390f35) (w 0x1e5a660c3471a95 0xeb27adc017177a 0x3842314f5f839a 0x15fc69d8cd49f53))) (q (q (w 0x2aba69dc5ab066a 0xbb427f8dfb0996 0x11827d6c645169e 0x216a811c4cb088e) (w 0x2c846fd8dc30996 0x4126336850508d6 0x23c47850618f26 0x16ac2b98ff891e3)) (q (w 0x418e31982a69ff3 0x419e3b984210c29 0x1e52834cfa30229 0x41a2835c75b0816) (w 0x41b654a820b028a 0x370a837c2d10f21 0xa626e1c2d305d2 0x10c054507182f6)))))) (q (q (q (q (q (w 0x41ce22386348153 0x14bc16b82b90c69 0x132c223885f155a 0x41d63228da91bf6) (w 0x41de2d981f90c29 0x37ec26590750ccd 0x103c3b550758c8a 0x554323904ea0f3)) (q (w 0x5145a8415598ae 0x2abc1e28468a0f7 0x3df283ec6451096 0x56c588507f9df6) (w 0x41fe105907ea103 0x25243755083952a 0x162c3e48ac11bd2 0x162e3df87c70f4e))) (q (q (w 0x1e724a4c62b08c1 0x421e3c7908591ea 0x119a844c3f10c29 0x2a52757c54d1d5e) (w 0x2ee420e86150bce 0x2ee4552508b8596 0x413a552c2cb152a 0x41d2845ceaf2116)) (q (w 0x13cc664508d918e 0x2e9c5748190a11f 0xa6a848c2d104fe 0x3e9444b509381d2) (w 0x2b8439a5095899e 0x1cd6457862b05a2 0x2b862678ded2121 0x18cc643802b1aa1)))) (q (q (q (w 0x133c074885d18aa 0x1e347d98b2aa12f 0x3ece2678ded212e 0x13bc0988d190759) (w 0x1d0c0718c23099e 0xa72277c7a51fce 0x18cc2d88ca71666 0x133c548884918aa)) (q (w 0x5c4191853c9667 0x34660a18b50994f 0x7aa7d5ca951f55 0x19244718ee91a56) (w 0x34ae2c085ab0c52 0x1df2774c2ef1995 0x26627f3c7871bd2 0x23142c289cf0126))) (q (q (w 0x2b7c4e6806d033e 0x3eac049c1e504d6 0x1cbc7d888489333 0x111c15d8d14a133) (w 0x216c55683ad05ae 0x308c1d6509b9846 0x140c214851aa13b 0x133c397909d075a)) (q (w 0xeb42798af4a13b 0x1e346118aad118e 0x37dc1bd509f899e 0x395447581930c86) (w 0x427421685851576 0x190e267846b213e 0x208a84dc4cf2135 0x18542bd85c51bd2))))) (q (q (q (q (w 0x426c3d2509d9bae 0x2c0718e0ca137 0xeb42238d150262 0x37b459581e91846) (w 0x3a484c4e0d899e 0x3d9408d5099899e 0x67c1a38467052e 0x191c22386671c0e)) (q (w 0x3d9612a84cf0752 0xeb42d884292139 0x42643c681431eca 0x383440e87e10fe2) (w 0x133c6f68b2b04aa 0x3d242f287a49c1b 0x37b459582551c1a 0x22cc0074e0d899e))) (q (q (w 0x64c223846301c2 0x1a1a459ce550a06 0x178c55684f91f8a 0x3d963d284cf10b6) (w 0x31543198acb068d 0x2b2e267885d01d2 0x89c1fa80a906f1 0x13e43438ac702be)) (q (w 0x179c20e83ab074e 0x2b0a054cded1656 0x1bb464b8f05091e 0x17643a2874d0e8e) (w 0x378c42c8323063a 0x208c29483510a72 0x2a440e87f10f1a 0x185430b85910af6)))) (q (q (q (w 0x2cac10582550bce 0x10741e885f908d6 0x133c7b28acb1bda 0x9b40af40a9874e) (w 0xfc41f58f491576 0x133c05488971986 0x133c65d8cc08153 0xc766958154844f)) (q (w 0x1e721bccdaf1379 0x421c3c8474782de 0x330626788671587 0x34ae3db873d1031) (w 0x3d9626780e920f9 0x16dc2678e2d19f5 0x13cc5a74e2d9a9a 0x42766a690999b1a))) (q (q (w 0x111c68a885d20b5 0xeb268ac4cf10b6 0x56c2928b6f1a3e 0x23d440c505b899e) (w 0x2a5483f87cea13f 0x41fe2678667115e 0x3ba2850c15b0399 0x133c42d8a950bde)) (q (w 0x210442e8fc49dd3 0x13e428d83e91a2e 0x4fc07b8944a147 0x15c24a2c11b022e) (w 0xdc62f681ad06e2 0x1f3c1058fa3022d 0x25127d1c2d1152a 0x32bc2dc862d139a))))))) (q (q (q (q (q (q (w 0x328c3f8806b1f46 0x1e34267907f0c56 0x38b47e149458f76 0x38b632284cf1c76) (w 0x161c28b803f021d 0x2d3c0368e4b132a 0xf144338aad15ba 0x2a546a68645155e)) (q (w 0x14bc42d82cb1122 0x145e23584cf2026 0x38ee6a68e2d2132 0x22bc0c1862d0531) (w 0x3f141544fa385a2 0x40f483e8525023a 0x3f0c556885b1eca 0x146a81ec4cf0c8a))) (q (q (w 0x428c1d6507d882e 0x3440764d159a2a 0x133c850905aa133 0x41c42df8caea0b7) (w 0x133c557862d05a2 0x4296211851aa147 0x1852113c62b044d 0x347c11350a78bee)) (q (w 0x3632113c4cf1f86 0x352a854cd4d09f2 0x133c8278d8d1a3a 0x3f147228fba9a3b) (w 0x42ae267885b155a 0x1e6a856cded1655 0x1e3a857c7932092 0xb7469750b191ea)))) (q (q (q (w 0x36a63cf8da92167 0x37a485ac5c51afd 0x421c3c887950d4e 0x36a6857879b1b52) (w 0x421c6d482e50f8d 0x36a60ab877285cb 0x1ec2835d06b0a21 0x189472350af91ea)) (q (w 0x33d667a8a2ea16f 0x1e1a39ac0e90e6a 0x1cd43c950b9828a 0x41ec3ba50bb89c6) (w 0x1e943c787912176 0x1e6c3ca82e5210e 0x42f625c8512a177 0x1c4479944018802))) (q (q (w 0x188448a50bf9632 0x7bc29f853b06fe 0x82c45283031746 0xfe42518ded1656) (w 0x2c6420085110a1e 0x1eec4c9894f0296 0xdfe2fc846b0ca6 0x387c28883f9217d)) (q (w 0x138c4a7814b09c6 0x42ec3c8837f0f4a 0x42fa1bfc2e5210e 0x14fe70f85111b96) (w 0x1fc4271894f0296 0x42ec172837f0f56 0x3a172c79d0f36 0x17434d437f9f52))))) (q (q (q (q (w 0x400c80283a516d6 0x144470f8b190236 0x16444d74ba389c6 0x1e924d7c16f1096) (w 0x5143ba4fa9a0c2 0x1e4439a8774a00b 0xc943c84735828a 0x1cd4271850f0946)) (q (w 0x1cd63c788f509c6 0x1e4a85dce55190d 0x1e6c3ce8fa90e6a 0x9fc8398dfa8e6b) (w 0x3fcc463852f0c8a 0xbdc2358aad211a 0x1e443538f369bf7 0x1e942358dfb0996))) (q (q (w 0x22926fdc7352162 0x1ddc6e58b6b15aa 0x128c85690bb0416 0x2c64288850f1c3e) (w 0xdf42fc87a70296 0x14fa56ac4e3129e 0x42c456a84e3129e 0x1cd41728dfb0296)) (q (w 0x2cb2172c79b0f3a 0x3ec7f4453fa006 0x14fc00280011d8a 0x2afa002c94f1e66) (w 0xbfc16f8671036a 0x13a40dac5290606 0x3e12002c00509ce 0xd44797453f8af2)))) (q (q (q (w 0xcd482787ab154a 0x3fe475787b50632 0x18ac32382d305a2 0x16ac62b889d0c52) (w 0x10840d185108e6b 0x20ea56acaa507ee 0x1f6c3e889f31682 0x3fe419a904f15aa)) (q (w 0x16ac71c828b1eaa 0x19dc16e889d0c8e 0x3ea42718c570c6e 0x1efc5608f2e95ab) (w 0x2ee42bf83190c2a 0xb4c7fc821d1d5e 0x18a444e85ab05a2 0x2b0662b86490c56))) (q (q (w 0x119c30a8421209d 0x1dec3b080e904b6 0x1d82596c1450292 0x184412d857f16a6) (w 0x2cb428883f70c2a 0x2b5456087bd215a 0x18dc32386730b8a 0x138c2d58c570c56)) (q (w 0x2a948074ac19f52 0x17147d3861495ab 0x2b5451486370ce6 0x14341fb87930b56) (w 0x3ea42718ac10946 0x6547ed4ac185ca 0x20ec4f982dd01ee 0x264c3da87ab0cee)))))) (q (q (q (q (q (w 0x264e31b846b10c2 0x27cc41581b71e0d 0x1fc41a883891c22 0x18520dbc46b1046) (w 0x144418183f7045e 0x1086210875a95ab 0x54c210907705ad 0x138c33985c515aa)) (q (w 0xcd48278993036e 0xa2c7fc8f550632 0xbdc29885f90ca6 0x192431b85ab10be) (w 0x6de44e8c570c8e 0xa5e554829708cd 0xc0c117824320cd 0x52c14b904f0bce))) (q (q (w 0x194c43087cf215a 0x217c2d585310bf2 0x227462b86470c56 0x17140a58ad485af) (w 0x6dc16b84e30ce6 0x6de2d58c570c6e 0x18541d685e30f49 0xc0c289822f07ee)) (q (w 0x134c26585ab0296 0x2e0a16bc1b70946 0x6dc25182d709c6 0x6de3cd82e51582) (w 0x395404581571e1d 0x1fa43b590830f0a 0x1cf4636893b0fb2 0x1e42045c4e31a56)))) (q (q (q (w 0x16443c782d7a05a 0x1eec47a87ce85cb 0x6b41ba4421903a 0x2cfc2c7856b0ad2) (w 0x271c54a87b5035b 0x11ac3db87a9075a 0x23d42fd881888cf 0x22e27185110116)) (q (w 0xeb46368b3f0f7d 0x1714233808b0f96 0x191c21084e30ce6 0x198c314862b0c6e) (w 0x2a522f3c2e51096 0x218647a87d9142a 0xeb456281ad1529 0x179c09f88610f7a))) (q (q (w 0x138c33985c508ce 0x18ac31b86470842 0x212c3318e390c52 0x1e4a0d6c46b05ca) (w 0x6dc0d682e585a2 0x2ac0ab80a4835b 0x1d741fb846795f2 0x179e1d3893b0a22)) (q (w 0xf9420d858f0ad1 0x264e57c80ab014a 0x179c09f81490eba 0xb4c54a87b50376) (w 0xe9c3db87a9138e 0x119c3af45e789c6 0x103c1698a950376 0x1f2c3de8ac507ee))))) (q (q (q (q (w 0x17142f3808b0a22 0x191421084e30ce6 0x2abc31486370c92 0x264c3af408b874e) (w 0x2b141698a950292 0x22c09f88610f7a 0x138c33985c50bce 0x18dc31686290842)) (q (w 0xe9c55786450c92 0x22e0db81ad05ca 0x29657c80ab0149 0x2a5417485ef0d0d) (w 0x82c60640ab85a6 0x2b6c54a862304f2 0x20743e7882702de 0x13743c983ad0156))) (q (q (w 0x6b626d84e309c2 0x10863ec88f50f79 0xb4c16580a51529 0x1f2c207875f014b) (w 0x29483c446787ee 0xeb423388f51032 0x143409f83f70842 0x1e3c17281ad0a1e)) (q (w 0x22c25184cb09a6 0x55c80e408b836e 0x23d457b87ce814b 0x7ea0d6c85b103a) (w 0x143c3d2813f0c8a 0x222c2c882d683f7 0x128c0fd846b1c22 0x7ee3c781ad09a6)))) (q (q (q (w 0xb5e287813f145d 0x33d426d8b2115e9 0x38443c781ad03f6 0x6b40fd8cf508d6) (w 0x6ea0d6c7930f1e 0x24ec40b876b014a 0x18dc2718819138e 0x2943af41fb8cce)) (q (w 0x1f2c562893b0376 0xb7433981fb11ea 0x199c31b84e30cee 0x7ec09f86ca83f7) (w 0x6b43c78af709c6 0x1f2a0fdc1b70116 0x14e40b783af1916 0x322a233c8370a76))) (q (q (w 0x7b42338819080a 0x186c33285910b7e 0x19dc46888370c6e 0x5143c4446789c6) (w 0x16fe0dd90b90b8e 0x143c2868b1708cd 0x5243ac446789c6 0x134c16b84668bcf)) (q (w 0x138c3c781fb0946 0x1e4c0db808b035a 0x22c83283028117 0x26bc41341ad836e) (w 0x6b20fdc8190f96 0x1e82045c08b0296 0x6dc3d041ad9616 0x2ab485a860485af)))))))) (q (q (q (q (q (q (q (w 0x2292233c84b0b22 0x8cc11e85ef9b8a 0x14441fe8e1f08ce 0x29f43c8850f0952) (w 0x55c6a2800e88cf 0x1e343aecd111caa 0x1dcc16887cf20da 0x103c23387e10fe2)) (q (w 0x3cf2233c51118da 0x11ac7088aad09b6 0x22c3c782d708ce 0x1e4c05583ac88cf) (w 0x143c708850f09b6 0x128c26584d308d6 0x4fc39b40ab88ce 0x2ae05587a50f26))) (q (q (w 0x22c055846b1f1d 0x1dd2055c7a50f26 0x119e3ca875b0eba 0x23744e382b505c5) (w 0x128c8348466856b 0x138c49d8c6d0a1e 0x1d763d08a950416 0x1e42430c1570629)) (q (w 0x1d76168878f0eba 0x68c4e6825710c1 0x19ca12bca9505a6 0x138c12b85bf12b6) (w 0x18dc2d3425785a2 0xb4412b87908b7f 0x6dc04580ab0eba 0x271c30e8f7284af)))) (q (q (q (w 0x95e12b87928ebb 0x20aa4c9c43918d5 0x72250ac9c70c3a 0xb74052876f1946) (w 0x199c31586370cee 0x2abe28785110946 0x2b063c48b510fd9 0x372c560837d1745)) (q (w 0x2abc3c484e30a22 0x2ac12b878f09c6 0x1d8a557c1b70116 0x199c3158ca3014a) (w 0xc3c57c8160814b 0x19dc16e80a50d96 0x128c33386370c92 0x2abc636850f1276))) (q (q (w 0x95c05584e30116 0x2960d782a68117 0x2ae09f8a230345 0xeb2365c9490ccd) (w 0x2526007893b86e2 0x1e4c04582570155 0x2ae585878e8117 0x22c0a582d70116)) (q (w 0x95e10b8b088117 0x29ba045c08b0f35 0x2c3a16bc9c70b7e 0x30cc30383b316ce) (w 0x13a42dfc5c714de 0x2202557c65305ae 0x171c4748f7308da 0x66c36886f488db))))) (q (q (q (q (w 0x23741ac8213056a 0x2b062e388e913ca 0x2b1613b80f70551 0x1e4256ac4052179) (w 0x12e42864b1781d2 0x325c08a4b2d880a 0xd5c42c4b419702 0x14140454b538b92)) (q (w 0x237410982b49707 0x14b42c642b59dde 0x16440b3854d0a9e 0x291c30481c50632) (w 0x291e1be824700d2 0x1e7a5d1c62f0a99 0x2f4423b4c0d8376 0x31ae41583510c42))) (q (q (w 0x322e26e84a90a1d 0x1e5267acc4b0729 0x20dc4154d2b98da 0x9fc5468a649b97) (w 0x37ee82487a4951b 0x161447882250c2d 0x3cbe1358fab0f2a 0x3cce09f891d0f49)) (q (w 0x144428784a915f5 0x3cf62e38c329e6f 0x31ac7b9d0530f3d 0x3cbc0d98ba50d9e) (w 0x144428783f70946 0xb744bb828e974b 0x37ec5d2813f062a 0x6843c88b8304d6)))) (q (q (q (w 0x209a5d2cb830a0a 0x3eb46d44dfb9f5a 0x14146fd840f15ba 0x3ccc5c1846b0a22) (w 0xe407e4da99706 0x9ec42386b508e2 0x12a414786ef0c4a 0x3a941f180fd965a)) (q (w 0x11b43cf46b58222 0x1ad43ca879d20a2 0x2e946d48b830f42 0x2e0c28281a10f22) (w 0x1bbe0a587928d6b 0x110c38348478d6a 0x20ac635883b006e 0x3ca43ed870793e6))) (q (q (w 0x4445c181b30fc2 0x41d43d24b2d8d6a 0x36a66358822974b 0x11ac17f82dd1749) (w 0x1ad41458ba58a0a 0x2cb6596814b165a 0x2ab43338a7d2119 0x36a26fdc46b0c8a)) (q (w 0x1c546cb86cf136e 0x12a40d98dfb0f9e 0x387c1fc84a30a0a 0x2cb437785110a1e) (w 0x1c52596c6b51706 0x187422086cf1d6e 0x3dca6d4c82b18d6 0x2e0c0d98b2d0e0e)))))) (q (q (q (q (q (w 0x41843f047078222 0xa2c35a8ba5165b 0x37ee35a8b2d0296 0x3a963e78aad2119) (w 0x1fc413f8d971085 0x128c75280e9163a 0x52c282846b0a1e 0x1ad45c18b2d1bf6)) (q (w 0x83c71148438e0e 0x253c58c830305fe 0x14444c685f90f26 0x210c35a87071c3e) (w 0x35147338ab69087 0x1f444c6c08f133a 0x210c09f814b133b 0x1c1e35a8b830e0e))) (q (q (w 0x3bd429e48439c2e 0x1f84463831904be 0x14a40d288b508c2 0x1f6c0078ad108da) (w 0x1d8409480b901c2 0x23c72a840f11de 0x2e63ec87d10fba 0x23c23189930251)) (q (w 0x264e477812888db 0x83c55bc2410bdd 0x1e5258ec30305fe 0xff458e8b1708da) (w 0x210c05c8c8b0f42 0x14442878e1f0946 0x211c38386b51706 0x128c68089c48173)))) (q (q (q (w 0x1604288850f07ee 0x1e4a236c0f10b56 0x2e0c236814b208a 0x3f74413446d8172) (w 0x220c6bb8a5111c6 0x31ac40f852d0aee 0xfe425483a50daa 0x14442878e1f18da)) (q (w 0x12a61be81b308d6 0x1894238834d01f9 0x3f6204850d051e 0x14140d0c1a10f21) (w 0x3a46b246b59706 0x1e8407e86b50f7a 0x2e0c23684a90296 0xe7207ec0b90222))) (q (q (w 0x3f43ca446d8b06 0xcd4047846c8953 0x14441fb84a908db 0x1e52254cb830172) (w 0x1ad628683f708da 0x119e4ce811108cd 0x52423384a30d69 0x3f4254814b027e)) (q (w 0x55205ccb830172 0x184c1fb83e91bfe 0x16ac2c0826b1a02 0x55609f898c81fb) (w 0x119e3c880e91fdd 0x28743768215185d 0x1ad620084a99bd2 0x16ac42f84a3127d))))) (q (q (q (q (w 0xe1c00a832c8dab 0x3bf470847078716 0x2e4421c4db08d6 0x1e7435a879e908f) (w 0x1ad63228cc90bf2 0xe2c7638f251be5 0x37a450e85290b96 0x3ad2441c40906a2)) (q (w 0x9040e888a502ce 0x24fe181822f046e 0x2ea42ca81671d85 0x220c3cf81a7127e) (w 0x36ac289875b0112 0x6cc3ce87a10812 0x2e0c35a84dd09c2 0x137427084e309b6))) (q (q (w 0x1c6235ac8470172 0x119e3c8846704fe 0x2e0c05c84db0d6a 0x1ad605c846b1c22) (w 0x392236ac5810da9 0xe1c1da87070e02 0xd2c1a881368e33 0x1e8420485130e32)) (q (w 0x2e0c00b8efd0daa 0x1ad429880b909b6 0x1e4a09bc0b91c1e 0x4fc5c1814b123a) (w 0x4de05c8e0f026e 0x2e9235ac62f122d 0x3bf414582f709c6 0x2ada36ac0b909b6)))) (q (q (q (w 0x13841818ad5046e 0x3bf436a87a109ba 0x1e5236ac0b909b6 0x1b54233415582aa) (w 0x2e426d8b8302aa 0x11ac05c8e11026e 0x1b209bc7750173 0x9ac2c28fab11d6)) (q (w 0x160c51b406d81fa 0xb54760890e81fb 0x231c153415584fe 0x1b5683087a088cf) (w 0x1e4c59088c51f75 0x17e408a866d01ee 0x6ec09b8b830daa 0x36a43d246d58172))) (q (q (w 0x1e5238ccb830366 0xfdc38c879300da 0x14442878e1f0946 0x1b63d08b830daa) (w 0x171c3798c330dd9 0x1b41fe87a5056a 0x1b636a85111c3e 0x1b603680b91819)) (q (w 0x37e236ac8551055 0x322c08d8b6b00ba 0x5d47fe405d86ae 0x3e402e47198236) (w 0x144470f86d5022a 0x1be444d405d826e 0x17fc11b8edf051e 0x17428883031e6e))))))) (q (q (q (q (q (q (w 0x1e4409b885508e2 0x2e40dd879f00da 0x4c39c8bd080bb 0x45408d846f192e) (w 0x138472483a50d9e 0x17fe56a806d89ba 0x1b237cc84300b9 0x1745c181b30972)) (q (w 0x4c126406d826e 0x83c13d80fb016e 0xa3c08a811b1ece 0x144c1818edf052a) (w 0x1be45c181b300da 0x4dc02e85ff026e 0x1e7c3c88b830366 0x29d202ec0b90376))) (q (q (w 0x45407b8a631fc2 0x4dc5c1805d00db 0xb447cf83e0816f 0x2e0c02e8793049b) (w 0x2a347ae86688973 0x59c40c800f0a52 0x3e7c5d384bf01c6 0x1f741688b9b17ca)) (q (w 0x381c28784a30972 0x1a7a25cc05d1706 0x11dc40e80351ffa 0x1884221875d0226) (w 0x17fe207840908e6 0x17fc07b8acf0559 0x2e9c25f80e302ce 0x6cc1688b9b1f3e)))) (q (q (q (w 0x17470380b7026e 0x1f82288c5111706 0x2dc25c85110eba 0x14466e48ede8973) (w 0x255c0bd8a650ccd 0x45425180f70a22 0x4dc5c184b90a1e 0x160c48044b980ba)) (q (w 0x12e405b8e108bff 0x40dc3f040b788d6 0x265c0bd84668973 0x55442b89570fb6) (w 0x1e7a34fc27f0366 0x3dc25c46f9816e 0x1be44db81a71f36 0x2dc05c846b0d3e))) (q (q (w 0x199a05cc05d1706 0x26dc28888230e36 0x128c036811501ee 0x2dc09b80b90a1e) (w 0x384205bcb8300ba 0x2e0c23580b700da 0x4dc0a2805d026e 0x1b681183ac80bb)) (q (w 0x344419a8ffb0731 0x2cfa05bd03f011e 0xe641f283ad0d6a 0xcd4047846d2046) (w 0x42b412a90148173 0x34e06980ec826f 0xa5413d80fb16b1 0x12e614781151ece))))) (q (q (q (q (w 0x12e4288cf590235 0x3e2c1738dc08973 0x2dc0c181ba8d3f 0x1f3446440b79e46) (w 0x1de235acb112102 0x1ad43bb878511ea 0x1be684087928d6b 0x1ad437c8ae10ef5)) (q (w 0x162a38dc05d036e 0x133c7d58259210e 0x1ea20dbc71b036e 0x1e120dbc1b70842) (w 0x1fa2210c77711ea 0xd94281458b91ea 0x1d443a184471fbe 0x330c21680e910ba))) (q (q (w 0x1cd43d4471b899e 0x1ce618c894a8e6b 0x1a3a1c3511295 0x1e415883b0886) (w 0x1a5a3d4c05d0f35 0xc0c16f8bc72006 0x314a3e6c14305fe 0x21247228649023a)) (q (w 0x227462b885f1c72 0x2c4435a88438b56 0x211e26781112102 0x18a431586472115) (w 0x16ac44e8c5705a6 0x17435a877b1107 0x133c44146b5899e 0x1ac5f68f549107)))) (q (q (q (w 0x220c3e887bd06a2 0x211c35a878f036e 0x1ad63d484cf00ba 0x315459985451091) (w 0x9fc26780e91aa2 0x37b48488792908f 0x1ea435a84cf1137 0xa5c1a887389193)) (q (w 0xb4431587d10ef6 0x16ac44e8c570e6a 0x133c35a88471192 0x220c0db46b58f52) (w 0x6de3d486b50fb6 0x9640db82d11799 0x133c35a87db1f56 0x23d43b541b78f52))) (q (q (w 0x1e3c4d086b58ebe 0x210c5888159027e 0x1cd617b84cf1622 0x1ce618c87430f29) (w 0x1e7a421cfc91d5d 0x1e3c3ba88430e72 0x227462b86290c56 0x133c39a8ac30b56)) (q (w 0x6d239ac1b70f52 0x1c26d84e7198a 0x3f9c10585d3194e 0x3ecc85685291d8a) (w 0x133c3be87870f0a 0x1ea439a8847036e 0x1a6c5c240078f1e 0x5ac1918c2d121a)))))) (q (q (q (q (q (w 0xebc2948ec5143a 0xcb407d8b7a82d7 0x5ac0a18b810232 0x378c3a186eb075e) (w 0x120dac35100d6 0x1fa485681430416 0x1faa421c017036a 0x13bc42188839a32)) (q (w 0x6dc267878f000e 0x220a003c7a90e6a 0xa5c3c787750e72 0x16ac44e8c570c56) (w 0x6dc39a8847000e 0x3f62003c7a9099e 0x6de2d583350afe 0x6dc267889b1585))) (q (q (w 0x11ac3d48007085a 0x1e7c002879c852f 0x1e3c3ba84ef1792 0x6dc14b8ac3108e) (w 0x1c2168897027e 0x1623587a9099e 0x149c1fb8b451e39 0x26bc3f040078a42)) (q (w 0x1f743ec87bd1bca 0xa5e84f87ca836f 0x13be3e788f51039 0xa5c2778de50f39) (w 0x6de26781b71982 0x6dc14bc58b0f7d 0x1f2447a8816836f 0x1e3c3d48005036e)))) (q (q (q (w 0xc6421c8d4a836f 0xfdc26d83871056 0x133c0ad85250a3e 0x3ba484e44ef86a2) (w 0x379c37480068b17 0x251450a85c709b6 0x133c02e84ef0f12 0x164480440078b16)) (q (w 0xfdc68f8603075a 0x171c0ad90a10a4a 0x1c3f887ed0efa 0x1292003c58b099e) (w 0x149c0cc83a50022 0xebc1f18de70abe 0x1d0c6f186eb0632 0x462e38c3306a2))) (q (q (w 0x65c320823d1661 0x3bbc4e382d7056a 0x1e840088794856b 0x162c0038111128a) (w 0x2ab42db8d14800f 0x462678d4d10b6 0x6dc3cf80070f25 0x1e3c3d480050b1a)) (q (w 0x1ea42678324800f 0xb740ae8312836f 0x29bc33a822f14f2 0x21c2189c8690b8e) (w 0x149e1688b51027e 0x2a1c16e815d205d 0x1fc42e38a6f0cea 0x1e843c783130a4e))))) (q (q (q (q (w 0x164431b88670ca6 0x18ac42e82d1195e 0x1ea400384cf115e 0x27344174313800a) (w 0x6dc2dc811701ee 0x1ed43f5878700d6 0x32bc315885d0626 0x1ea426782d1115e)) (q (w 0x21ac6bf4007800e 0x1e0038792836f 0x1eec2e28aad1afd 0x1edc3d98de51bd2) (w 0x1ea400284cf0f56 0x56453883028627 0x133c1138525027e 0x37944d7878c844f))) (q (q (w 0x89c3c287890ef2 0x7ea113c297099e 0x1e420b5c81902d6 0x1a6c382832d02de) (w 0x70c0e281990032 0x1bac1d7816b048a 0xd440358de30e86 0xc4c1138297002e)) (q (w 0x1c3d484cf000a 0x1eec2e281b682d7 0x1edc3d98de51bd2 0x2ac20fdc4cf0f56) (w 0x6dc3c6422781d2 0x1df47f38de50b8a 0x17620dbc7850f12 0x1a5c3a58303048a)))) (q (q (q (w 0x28741918c2d032e 0x50c2948ec51bd2 0x378c3a186eb0f3a 0x6d600b8351036a) (w 0x1fb414bc2451355 0x7ec11381b7036a 0x1ea4267800502d6 0x23e482f416b800e)) (q (w 0x6de1228645036b 0x149482f8d1f1ead 0x41340fdc4cf039a 0xc4e3c787750f42) (w 0x1e440cc816d1d71 0x1e8412289b9038a 0x1ac3a186eb075e 0x5c1a88de30f1e))) (q (q (w 0x1c0b583130a62 0xc4e3ca80050f52 0x315431985451aa1 0x1e24450885d1092) (w 0x149e14584cf002e 0x149c12288f903f5 0x325c38241fb8f1e 0x50c5c08119065a)) (q (w 0x1ac3a186eb075e 0x5c1a881fb0f1e 0x5ac18987950a62 0x1e00387a9000a) (w 0x333a0b5c1590a39 0x1c3cf41fb81ce 0x96012818e800f 0x42aa0c7c3191551))))))))) (q (q (q (q (q (q (q (q (w 0x3c0420843139eca 0x1c443768ee50e3e 0x181430385970b2a 0x13a47d08c2c8823) (w 0x149e2e385bf0c0e 0x416a2cbc6231de1 0x11ac3ec87851982 0x330482d87748b7f)) (q (w 0x89c3de464188d6 0x16fc47a86410ef6 0x1e2447a88a08b7f 0x3f7a320c0171032) (w 0x23a4007834b1afa 0x395444f80e116de 0x2ac4267801708d6 0xb5c6758d248e3f))) (q (q (w 0x6dc38f878d0b8e 0x2ac4320824511ea 0x2abc40e471f899e 0x1e1411383130f8e) (w 0x2ac432082450e3e 0x16fc17b8589099e 0x14003878f0f52 0x16fe6608792844f)) (q (w 0x171c16b8ceb0c0d 0x45c23782b485af 0x23a44f282d70372 0x1e3c2df87a50b8e) (w 0x1ea411387a1099e 0xe4a0dcc79d000a 0x1e92113c39d0086 0x1e8412281b705ae)))) (q (q (q (w 0x1e3c00281b9099e 0x443bd41b78f52 0x42841d641b98b16 0xad216bc7e10f1a) (w 0x180c1fb851b09b6 0x6e416b82b58b8e 0x408c33185910b6e 0x133c651862b066a)) (q (w 0x41f41d642d78f42 0x16dc19a90232152 0x133c651862b0cc6 0xad483f87e08b17) (w 0x198c2c887a10b16 0xb5c2678ca30c56 0x1e8412281b4856b 0xad42678ca30c56))) (q (q (w 0x1c3c787a9036e 0x4b2002c79f000a 0xc1c61a40078d5a 0x1dd20dac633152a) (w 0x416a0dbc7a90df2 0xad626790a11c5a 0x6dc3d4846b0f26 0xb5e0da86ca836f)) (q (w 0x24a0dbc1b70ee9 0x3eac088846b049a 0x1ea42678005036e 0x19c441d40938f26) (w 0x410c3d4458b9bd2 0x280c0e68f7e8b7f 0x44428b87a48c83 0x2b0423788e88a2f))))) (q (q (q (q (w 0x145c0d987a1022a 0x16fc2678641027e 0x6dc00287a90f3a 0x1e52049c7930126) (w 0x6de3d087a51bca 0x383228bc0a90c85 0x145e28b85bf8152 0x14a41a88bd10b15)) (q (w 0x330c6248aba8c83 0x2874622858a8c87 0x1e7445a86430f2a 0x146a365c46b05ba) (w 0x1e546e584db1e86 0x22ca38fc4cf0e5e 0x190c38d88eb06ca 0x16142168cc31576))) (q (q (w 0x133c002846b0e3e 0x133c00286cb0cda 0xbdc00285170eea 0x1e92321c7a90126) (w 0x1ea404982f70626 0x55472243138c86 0x216c55688c71f76 0xbdc00283130f1a)) (q (w 0x190c3d484cf0126 0x6de33681b68627 0x3840078ac91a89 0x6dc0478e551326) (w 0x29ba0dbc79d099e 0xd647158ea70482 0x23a45a989e51866 0x1b2e17082df0b8e)))) (q (q (q (w 0x190c18981b70ee9 0x6de3d48093000a 0x19cc1ac861f1c8d 0xb8416f89e510b2) (w 0x11c45d990b68627 0x38aa2abc55708ee 0x279442c83591e82 0x190e17082df0ce2)) (q (w 0x19c620c84250759 0xbdc05485bf2135 0x2a600280930f52 0x15742dfc359200d) (w 0xb7c29483130aae 0xc4e67e864305c2 0x162c3208bb31d3d 0x1845ec45579bc6))) (q (q (w 0x155e1a885570b17 0x1e4407b88c51655 0x42542c2842d11d6 0xb742ab8795099e) (w 0x6cc1898cfd0366 0x6dc04987a90152 0x37d2054c79d000a 0x16fc42c43138886)) (q (w 0x3a822abc5291de2 0x155a2dfc3511bc6 0x1e942678aad216a 0x5543c845578f52) (w 0x1e94267885b02ab 0x155e00287a90aae 0x1d6c6bf8d8b0185 0xbfc117813f029a)))))) (q (q (q (q (q (w 0x2ab47e189e105fa 0x1e9426786451a9a 0x24c0db87a90aae 0x1e822abc79d0152) (w 0x3dba320c1b30d96 0x28341ac8411171e 0x23a46f28c3313ca 0x19043d085c716a6)) (q (w 0x12e21acc1b300ba 0xd643ce44118286 0x24c0db80a90aae 0xc7462b4093800a) (w 0x3ba471d40a9899e 0xc762c180b8836f 0x35342db8fc70d09 0x35342dc88c70c8a))) (q (q (w 0xd6604987a90f4a 0x13bc3ee8afd0eb9 0x2a418e8795099e 0xd643ba80050126) (w 0x31142af44b98f52 0xd443d085c7137a 0x4aa277c79505ba 0x352c21c8a2b01ee)) (q (w 0xe2c1c380530632 0x372c26d851d07ee 0x13bc3ca84cf06a2 0x12e41ac831d1592) (w 0x1404987a90152 0x1bb42ce8a6e863b 0x66c71586cd0482 0xc7618e877486b3)))) (q (q (q (w 0x12e6651862f0bfd 0x13be05481b70f25 0xe2a2abc7a90f4a 0x1bb4347840300c2) (w 0x19d4109819b0d9a 0x30cc6f3855f0c36 0x1e842e383e31eda 0x6cc1a88de30aae)) (q (w 0x12e20cdc7a90152 0x13bc3f89047030a 0x13be14584cf0222 0xcd465182d70a3d) (w 0x133c3ae84db0f2a 0x66c27787a10f26 0x1e420cdc7a90152 0x1ea426787931f46))) (q (q (w 0x60c25c419b8336 0x24c0cd831c85af 0x16dc3a7419b800a 0x133c4138d4d1e9a) (w 0xe2c3688df28973 0x37f427684030e56 0x28ac31084410aba 0x29ba276c3511076)) (q (w 0x22da120c2410d42 0x7760ee82371f7e 0x10460d985310821 0x24a277c2e106b1) (w 0xc740cd80050822 0x172c2e484ec8823 0xbfa276c351137a 0x3dc0a184bf1b92))))) (q (q (q (q (w 0x17425c879109da 0x12e63d480a90366 0x1e52276c1830f21 0x133c25c879105ae) (w 0x253c1ac42d78f52 0xd5c23781dd1dde 0x13ba1acc5c71866 0x3e8441f84e905be)) (q (w 0xd642af85590c36 0x171c7b68c331b32 0x194c20882d70f42 0x1ea405485310366) (w 0xc740cd80050126 0x145c81e40058f3e 0x66e173897e8127 0x24e216bc2e105f9))) (q (q (w 0x1be415a87bd207a 0x140dd805d08d6 0x19b404942b58f52 0x1747ad87a90222) (w 0x2b0c17b80050376 0x15f46de4093856a 0x425c04942b58c5e 0x2bbc14f431d8f52)) (q (w 0x24ec48743598cd2 0x1e521acc3590ea2 0x9fc745441180d6 0xc943c944b98356) (w 0x13be3d48093099e 0x3a2a0d6c1430359 0x145e59a827f035e 0x18bc223832f06b1)))) (q (q (q (w 0x2a4462a862b0c66 0x12e44874359899e 0x1426787a510b6 0x17c3e645578f52) (w 0x1e3c0a18efb0236 0xc7404987750aae 0x7a4856431d89de 0x147cd879289df)) (q (w 0x4da2abc31d0126 0x237a09bc57d085a 0xe6c56c84171ad6 0x6a403d82b50ade) (w 0x38c075800f06d6 0x1dd209bc13706b2 0x319400741a981d2 0x3d462a8633067a))) (q (q (w 0x1dd4267885d1596 0x6a418e80930f52 0xb7467e40f58126 0x3d47f88d988353) (w 0x155c18e8093000a 0x15f4267813681eb 0x14049831d01ea 0x151414f40938f52)) (q (w 0x4440dc40f58cd2 0x1402e81bb177a 0xb9466941378126 0x24c3d48137099e) (w 0xad61a0854c8373 0x16dc2dc894903d5 0x22bc33586490c8e 0x3ac3c9852d05a2))))))) (q (q (q (q (q (q (w 0x4dc26781b901c6 0x4de00280930f52 0x1740dd80111779 0x243a008c093000a) (w 0x413c07a800f06e2 0x18cc22484470682 0x3a442e8c550c56 0x26ca074c4cf0a5a)) (q (w 0x14b42b985ab1f5e 0x6e625c877681eb 0xbdc00880e90ee9 0x4dc00280930f52) (w 0x3d40dc81ad05cb 0x243c002809301d2 0x1ea409b82f70022 0x6b60c682b481eb))) (q (q (w 0x1dd40358bc50389 0x227415081670f1e 0x4407484cf01ea 0x24c3d4813705ee) (w 0x145c17240e9800a 0x4dc17b801101d2 0x3a63ca80050f52 0x1745de81b70021)) (q (w 0x24c07480a9000a 0x87c0ea40118f52 0x25640f58a2d107a 0x1761418281001e) (w 0x24c0748d650021 0x152432f86348153 0x15dc471818300ba 0x2a422e84bf0a5a)))) (q (q (q (w 0x442bb8e01207e 0x46002809301d2 0x15d405b900b0115 0x1760088093000a) (w 0x3c6be836b0725 0x133c540902301c6 0x16e402e818d0f52 0xcd42ba8547016e)) (q (w 0x24c29680111e46 0xfb42f94005800a 0x3f6c24382250ace 0x4634286870c56) (w 0x11fa02ec10910f9 0x24bc0f5408b89ee 0x192c3268bcb0ad2 0x177453f86830c52))) (q (q (w 0x18ac045409385da 0x15f42b640a993be 0x19fc2b740b786ce 0x3a5415640e997fe) (w 0x4de0428ef281eb 0x19620c1c0eb14b5 0x111423f41b78966 0xb7426d86788373)) (q (w 0x318a15ac2ad1d0a 0x3dc08b42e5889a 0xd66607800e863b 0x195a1b8c85508a9) (w 0x7ec23044b98b22 0x1d5c3f741fb88d2 0x145e40987fd1036 0x11c22a2c3b70b49))))) (q (q (q (q (w 0x155e61683d50c42 0x4c22cec5930c09 0x4c633380d90576 0xea41d5872f0869) (w 0x10b46518fc28577 0x111c26486470576 0x172e00b87988577 0x112c46b81310901)) (q (w 0x17fe26486470b96 0x132432381311a6d 0xaec3cb413191ae 0x132428d851f02b2) (w 0x143ea42bb8bfe 0xb3442246418fa6 0x111c54887c30942 0x1e5c2648647000a))) (q (q (w 0x4c426486470cce 0x34c25041318bfe 0x1e5c2238a911976 0x191c15d81310516) (w 0xe2a069c5ff0992 0x3afa098c11917fa 0x46c147803100c2 0x143cb42bb822a)) (q (w 0x190e018811a8bff 0x1e1c3c485c70c05 0x5343ad468f8f1a 0xaba365c793029b) (w 0x13c406946cd809e 0x16cc169866a8da3 0x1c6e0da86668df3 0x1c7e3e080170f85)))) (q (q (q (w 0x2c12395c0170bfd 0x19c3f1472f89e6 0x1b443cc47358eca 0x2b7451747398e56) (w 0x6244e683108e97 0x2662188cba705a2 0xc3a3a8c4cf049a 0x1a4c153475d9122)) (q (w 0x27341878fa704e6 0x2e9c13f82d10312 0x38c478d427395be 0x133c28a87f30f53) (w 0x1cac139874b064a 0x1f0403289888e97 0x1dfc3b287ad0fee 0x32bc5db8c268f6f))) (q (q (w 0x6540d887b71d02 0x1c7415581e505a6 0x34005874b0216 0x23d440147b7850e) (w 0x1edc3e3c7c30f5e 0x1ede56f874b0e56 0x2a423e4c36108fd 0x1f362228e8301da)) (q (w 0x1cac3db87970f8e 0x13d4563474b8e96 0x2aa416980248f6f 0xcc42db83cf0cd6) (w 0x13d483e40258846 0x13d47188d1a8847 0x1f1e2228e831a3a 0x1d2c3cb87390f32)))))) (q (q (q (q (q (w 0x2544462474b8e56 0x4fc3e7c307152a 0x27343ae481995ba 0x32bc33385b90c92) (w 0x1ce43e387811032 0x1f1e267874b0e56 0x171c40289511a9d 0x224418782dd0cea)) (q (w 0x202c31686370c92 0x4fc26788570cce 0x1d2c3a8880715ba 0x1f3c39587810f8e) (w 0x1d2c56e813f0f02 0x377c85147518e56 0xeb23e7c2d1049a 0xaa427a83071bbe))) (q (q (w 0x1f34143810b1c62 0x1d4474087cf15ba 0x1d463a587390f8e 0x1fe43158c670cc9) (w 0xd840158d4108fe 0xd0c1a484f5010e 0x1ce418c8ddf075a 0x307471a43438fee)) (q (w 0x38c420b8361072a 0x1cd44b247c789ea 0xc3c12888ba8f9b 0x37bc33585bd139a) (w 0xd0c3e687c7075a 0xd0e56f8add0e72 0xeb46f785b70cd5 0x1cd639a811a8b7b)))) (q (q (q (w 0xce460e8e31001d 0x16f427a87350f8e 0x4fc56f87390686 0x355c153434395ba) (w 0xd0c1838a95033e 0x1c721a1cadd0f82 0x9fc5f28f1b0216 0x1fcc3bf83430b7b)) (q (w 0xd0e395874b0ea2 0xaa406e82e70269 0x1cd6143844d0216 0x120428a8fed0cd5) (w 0x13d4240474b90a2 0x1ce43a584831d2a 0x25b40ed474b95ba 0x3da41d688510b0e))) (q (q (w 0x19940be84d10b72 0x1d2c3158ad10e36 0x1c7415583070612 0x2b7409f8d4f0552) (w 0x2a5238dc7390e6a 0x12023a5c307118a 0x18b4319874b18a2 0x1d7238dcadd0e36)) (q (w 0x2242151c2850546 0x44a163c30f058e 0x1d4610081d100a6 0xb1c4e68309054a) (w 0x4cc56e813f0cca 0xa8e15180f70e72 0x3c0be8d830411 0xc7c50842c78cba))))) (q (q (q (q (w 0xb1c3a8866a8ebb 0x224418789cd054a 0x2b7409f82a30c92 0x1ce439a810d01ee) (w 0xfb411642a38e36 0x145423f83ad07de 0xf041d642c789a2 0x11fc28d864987ca)) (q (w 0x1d7e147875e8ea3 0x1d7c033828f0f7d 0x16c42f880b70226 0x13d405783ad045a) (w 0x2de163813f0ea2 0x38e2089c31f1741 0x9dc31882c7016e 0x2a540da819f054e))) (q (q (w 0x43415183070616 0x16f404c871b01ee 0x114439c8add15be 0x3e5205bcd3d0686) (w 0xa8e18488910616 0x16e43be875d0f09 0x7441048053010e 0x19d238dc17d1b06)) (q (w 0x1e1c3a8c5c71dda 0x273438d8195034e 0x1d763c4830f05ba 0x1d2c3168c511d09) (w 0x2b7408688a7034a 0x3da438d87888e97 0x1c6e0be8d830412 0x18523aec75d0f19)))) (q (q (q (w 0x14641d6848507da 0x3da433584d10a2a 0x26439a81330546 0x1ce41a184510b7a) (w 0x1c6c152875d15ba 0x1d6469e830f139a 0x2b7409982a315be 0x26439a874b001e)) (q (w 0x2dc1a184510b7a 0x3dac34745198e72 0x843be8a8f1422 0x59c0e88053010e) (w 0xa4e3ac87890526 0x1df43c281130f0d 0xa4c2c285810af6 0x38dc71c82770b22))) (q (q (w 0x6d40cf82c7054e 0x34f428c8307152a 0x4cc151877915be 0x1cd43a5800f15ba) (w 0xd0c22885bd0132 0xd0a05bc739016e 0x2de05b81138b96 0xd620dac4f50f91)) (q (w 0x105c1b08c1d1c62 0x11443d4429389ea 0x250a151c1130686 0x1e7422c894d02de) (w 0x1eac62e87b2858f 0xd0c27a82a3058e 0xeb42518113016e 0x3cc2151c73909a2)))))))) (q (q (q (q (q (q (w 0x1e7405b82a3064a 0x1eac75d87b2858f 0xc941a182c70f4e 0x1d6a151c0b70546) (w 0xb1e34781150282 0x146629690170ae1 0x333c24380f7058d 0xa5418c8167005a)) (q (w 0x163410e859115e6 0xb2c16980a30a32 0xfa41f2809710e2 0x1edc29083f7083e) (w 0x9cc22880991a7a 0xe9c1a180b70546 0xb1a04bc11309ea 0x11fc07b862b0b4e))) (q (q (w 0xfdc20e83e5090a 0x2a3c4eb409989ea 0x28e3c6878914f2 0x28c2d58aa51139) (w 0x1eaa051c7770f0e 0x87608d89731212 0x57409f80990146 0x1e245478a468133)) (q (w 0x28e3bb877d0eb2 0x57404c900d043a 0x44c69e8097027e 0x25e05b82a304e6) (w 0xa545798167031d 0x1ce404b83ad0b6e 0x9cc3c883430546 0x1e4204bc0b70546)))) (q (q (q (w 0x26605b82a304e6 0x63e07b8411022d 0xd0c04b84a306e1 0x134401240978132) (w 0x2662518eaa804b 0xeb421182a3836a 0x1ce41398025058f 0xd0c04b8113016e)) (q (w 0x1e3c5b686b4804b 0x9416384d1064a 0x2dc39c813f02ba 0x961a18113012e) (w 0xeb405bc4f5188d 0x1ce40128a0304e7 0x963ba8113012e 0x2a5453981090f31))) (q (q (w 0x5c012815b0722 0x1fe42ba8d72812f 0x198454a852712ea 0x1fcc3fd8a8505a6) (w 0x2dc5738adf0722 0x1ffc1d687ad0f82 0x280c39b87390ca6 0x14c4267802502b6)) (q (w 0x940ad8311012e 0xfac5948fe4812f 0x38a412381138a46 0x1f0c4038767082e) (w 0x9ca163c7af075a 0x5c163427382b6 0x5bc08942c79406 0x1eb43fb8a85082e))))) (q (q (q (q (w 0x2b9c56f82c7075a 0x1ce450182730e3e 0x56c04b8a2f099e 0x940ad8add004a) (w 0x56c39c8a031ebe 0x4242814097804a 0x10d451e8a9514e6 0x1ce428f81cd0a4a)) (q (w 0x2b9c04b815b0e6e 0x200a089c02515be 0x1a4508831f148e 0x201c3b387e5081a) (w 0x2b9c04b80170f5e 0x940ad8add15be 0x2b741888fea839b 0x1fe2139c02502b6))) (q (q (w 0x2a143b28f5b14ce 0x1ffc3f187fb0f5a 0x7343f942c7802e 0x2b7456f8273058e) (w 0x25c08984cf15ce 0x1414012815b0e6e 0x7340848c58839b 0x133c56e8adf04e6)) (q (w 0x940ad80970226 0x11fc3178570804b 0x171c1238606812f 0x2dc58988508227) (w 0x120c24c8500816f 0x173433c41cd890a 0xdb42b4424789ca 0x13dc57a42738bd2)))) (q (q (q (w 0x46c0188b96858f 0x397a165cc39022a 0x338a188ca9d009e 0x5245f743258c66) (w 0xc400a8aec8687 0x45408d845908aa 0xcc01a855c8723 0x372019cbb30232)) (q (w 0x104622682870216 0x190420bc0170fa9 0x10d62068a46883f 0x126637087410b51) (w 0x2ee2293c4051601 0x2fec18a858d850a 0x196431d8d8e8b4f 0x20aa2d4c4bb16ae))) (q (q (w 0x153a2dec44109ce 0xa3c0b3861f0972 0x143fa44b9852a 0x41c44e64641802e) (w 0x1a3e417827f1066 0x20b235ac967111d 0x16ac648471b89fa 0xace1da82b28e3f)) (q (w 0x1cd62c986010e0d 0x241a162c2c509d5 0x31c4241473989ee 0x1d2e22281091c7e) (w 0x28a23aec5b70a99 0xf64452475f8c8a 0x1ea621f84548ef3 0xdda3d5c377090d)))))) (q (q (q (q (q (w 0x1334500437787ca 0x33fc62189bc8f6f 0x25a422a47bf8b8e 0x1f0e27b85228f83) (w 0x20d2371c6e30495 0x15623e3c31b0b32 0x266a3e4c55b1852 0x13043e047cd89ee)) (q (w 0x13c4263851e8f9f 0x20d6251898a9033 0x261a3e3c4bd0f8d 0x18744c3483f8c72) (w 0x21160fb8a449087 0x15c42b481a70b1d 0x110476a84708b1f 0x102426e850c908f))) (q (q (w 0x215613f8a5a9093 0xb0e34e84490585 0x21fa42bc64b20e5 0x195a433ceff0b9a) (w 0x10cc73948699b1e 0x21c6073846490d7 0x9fc53d804b1449 0x223e2608c5c9107)) (q (w 0x16fa229c87508a5 0x144a2dfc06100b2 0x8046ea4875896e 0x4062448c1e503ee) (w 0xcd4667489b8056 0x22862d68546913f 0x282244fc89f19a9 0x248c38e48b38c3e)))) (q (q (q (w 0xfb41f88484916b 0x16401b81189177 0x4c60358130918b 0x226a464c36d13a9) (w 0x2d443f848df987e 0x239626688e491c7 0x281c47288190759 0x23a60f883029033)) (q (w 0x304a475c52d0ad9 0x166c32d48f98892 0x143c1ea8412921b 0xebc19644138a26) (w 0x248e2788d36923b 0x118a438c33710e1 0xa52497c44901c6 0x354007493983de))) (q (q (w 0x2e34289493b804e 0x16d4786493f8966 0xe9c1d584d6928b 0x2c611580b09293) (w 0x2f8a115c00901d9 0x6543df494da132 0x9642fb47bf8abe 0xdcc65946118c22)) (q (w 0x259668b852292b3 0x18622c6c58d061d 0x8f430446118c22 0x96454a8fa6847b) (w 0x25ce24d863492db 0x35606880d50902 0x2c24bac5ad04f9 0x16434840b187e6))))) (q (q (q (q (w 0xc441ba497f80c2 0x210441c4311953a 0x1c1a420c3e907ca 0x33647bb49878e02) (w 0x11fc1a585589313 0x15b24c6c4390c42 0xd9c2968575044a 0x305a2f8c5f10bea)) (q (w 0x214625499389ee 0x26661d38d58932f 0x178c4cec4fd120d 0x19cc1ed83869343) (w 0xd7a1fcc4e507f2 0xd7e1c3838d006a 0xaaa4d7c3730905 0x3baa4e2c2870216))) (q (q (w 0x39c54f426f84de 0x27560738ee6938f 0x29da4ebc4cd0759 0x3411549e1832a) (w 0x118473e84a08457 0x28063258c148943 0x17d2501c3411769 0x2e2c5db4a078452)) (q (w 0x6246ae4a09866e 0x3a508ca7501be 0x2876068801d007e 0x28a6344862d054d) (w 0x3dc22abc3d30aad 0x744517c2b703f2 0x1104221890a946f 0x24dc30f8fcc9217)))) (q (q (w 0x291628b8824947b 0x291e1ba83eb17ed 0x255a528c36b0aa9 0x14b40c48549040a) (w 0x14b40c48b610aea 0x27d411482ae94cb 0xadc5bf49f58356 0xadc06d882e856f)) (q (w 0x34441740db81ae 0x18d415e82c116fe 0x36e13f852d01b6 0x81414f80e314c9) (w 0x6ac0f581890a92 0x36c005827f0a5a 0x9fc06882aa856f 0xa65856e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,16980287575),(3,869278850655256672),(8,9408920463562660888726),(11,712789),(18,16980385985),(25,3800484196624749502471),(35,13825794191),(40,69823804943402543954854023),(46,1040449725517078681),(54,1139527817539190980),(69,1148541614467727558),(73,1148550411701772481),(75,8781690632659889864870),(76,14832787541),(81,72543998686475804109570072),(82,127006345150599),(83,123151678365775),(84,1148541614467629249),(85,92366560567328),(88,16040190086),(91,1013428127551528985),(92,76473118411316922678583449),(95,4868293345967529398097962876371080),(98,53332622876737),(105,139103322226907),(106,8338914727846705537171),(109,1040457420554805395),(116,631419546256445733528854118550),(120,9335137994713458876569),(122,8486430125394151063702),(126,9335083936124767641736),(137,4685981958110336851985),(151,88255274419400942658322436),(152,549710364953505967436479070233),(155,959377231817392261),(157,8412530502476195242009),(166,79169199546393),(170,1148557005885349940),(181,8302034753246813429905),(193,1031441424804364421),(199,109961296551961),(205,1126006022332702874),(208,8265100717856723771444),(209,9664471073),(212,12818325529),(214,8707894651364685815941),(218,1013428127752904905),(219,68727664812117),(220,122060220833990),(221,1139537711398584407),(227,77077544414117043620905126),(228,1080973868241920017),(230,9371954913972309246102),(231,563003286044188752),(238,2576173062949718056368412178260015),(241,220455974060076),(249,69827176177711),(253,574473397349116151990498689177),(255,98967322140813),(270,7379454317793766539289),(275,1044949476249731207),(277,98966248267911),(286,508966136889843753),(288,38387564200831633959829549),(291,572019281593229374),(294,1139543209829376169),(295,2662693),(299,567514580172357676),(311,8892402629996791210129),(313,9408884439714182652111),(314,9372026958920956649616),(318,1085497268072390852),(324,1139534964633067667),(329,1044958823038181577),(331,62126769381401),(337,8302030246898340274261),(345,51132458672198),(346,968365189417132142),(347,8560329707621383987347),(349,387349703685308441),(353,8338887690853832376467),(354,3542202753600629358668),(355,1148557008301646014),(357,3726656680789526446105),(363,69823350833199),(370,69521536631058227958800521),(372,140200686117036),(381,508942494772543496),(392,77077913371533560258347208),(393,51682885181459),(398,10133643272),(402,117111747141780),(404,9298167939327208341652),(417,68725987065873),(418,954875284611965093),(428,8560226109437932355718),(431,98531217821736868141146180),(439,1013428127551135879),(440,6174711861),(443,1035942826683719814),(444,77076031227103613777657878),(447,8117526774611822297220),(448,4362412049),(456,3394583758416938008601),(459,4706088545150464936051577227116678),(466,224306412503116),(472,8892199942722309013664),(478,131406270963909),(494,38387453479846891496267846),(496,1085473625820594345),(497,572019280922140745),(508,4686022487208381456452),(512,53331481927712),(515,563003284902903825),(520,118207835963539),(521,831929559901807477600748306448),(522,572019282331172911),(523,117660629770304),(527,139102583783488),(528,1026913084218187800),(529,1013430876867518665),(535,3763397025106856566790),(538,72543998542330374161506321),(541,76775645027646455489609894),(553,3726656680789191196708),(559,125359158239381),(563,140199679328422),(566,8449568166842304110745),(582,1148524019999645856),(588,37480722248663321169739820),(592,619037123143232547231437594758),(594,626467786025566774630070681732),(596,2555860939762476901350322098241609),(600,37936372719621),(604,1044961020785696821),(607,125906699329705),(630,125905424130100),(631,1139543211641364661),(639,123160269340877),(648,29139205824517),(651,623994622598536329341751165000),(652,8781690636507039613100),(659,508967237811183693),(661,140200686010518),(665,4501496501875354517541),(666,454917993894920229),(671,1085494517682479280),(674,13429734148748914237484),(681,675609770678083678),(682,1044962122311188615),(683,56630687965263),(709,454903699236659205),(710,1085473625820594355),(711,72544330867513709645332678),(715,56629077106735),(718,563012083211083824),(723,72846267003354507535253664),(724,4612194985115174682670),(734,572013783632502857),(735,31133455808768450761007113),(741,1753173),(747,906210496653181138926179983422),(755,684626314707345432),(759,3320765255823653191724),(760,76775645059170552631640265),(767,16979255380),(774,1148557009375207605),(776,628946386445513125418786996417),(800,139103254085719),(801,17593863954439),(804,130306759336135),(807,1017933926738911410),(823,508966136890007593),(824,132505782591689),(837,213856219611140),(838,53332622876704),(839,106115020169366),(840,218254266122244),(841,106115489980583),(842,213858904293420),(843,222652312633348),(844,3318039),(845,224851335888900),(846,959366236768223379),(847,1044941227764793480),(848,59926940893229),(849,3350793),(850,76774168810667520975085650),(851,1148557009375109293),(852,140192027934743),(853,3318029),(854,106113677860960),(855,3186967),(856,1148557007965921332),(857,3252503),(858,869294245563146388),(859,139104060145843),(860,3350807),(861,8301958181607116439685),(862,139650124660884),(863,138546988810332),(865,3219749),(866,3252517),(868,3350821),(869,105562780213273),(870,896320791397974151),(871,3252519),(872,139103322202327),(874,463922444504735797),(875,216057927548972),(876,1787960941393371154),(877,217707194990636),(878,213861052039244),(879,222105241501740),(880,224854020571180),(881,19344953156848290564997136),(883,9408852905719624155286),(884,106113677393944),(885,360328107062009881),(886,216060075294796),(887,12885696545),(888,9408875411621186699424),(891,69827377356839),(892,1139543211641413805),(893,127006345101462),(895,572024229395554336),(896,3252549),(897,3318085),(899,97926681115946059326627910),(901,3252551),(902,3318087),(904,222657145061452),(905,218259904036963),(906,217709342736460),(907,224307217989731),(908,3726683684792017559557),(909,140202699579596),(910,106114818867350),(911,1139543212379906212),(912,130306960736462),(913,3318097),(915,1085469776657350801),(916,8389492787),(917,2072663),(918,3318111),(919,1148555359034237121),(921,3187055),(922,6571810230749138735093132105924657),(923,140204712665248),(924,1148557009174143191),(926,59380406329385),(929,3800421132488487018521),(931,125347882672165),(932,8449626689443103211589),(933,8486470664937689784454),(935,140202833862860),(936,572019281995743270),(937,238716071970914308),(938,238716071971201030),(939,8892362091552025682056),(942,9335083949870273822884),(943,1148557009375502524),(956,28715308972093318854197292),(980,6174711827),(981,569519521387309359252768997510),(987,1013427027905683616),(991,38388006967750141630144582),(992,8389361749),(993,1148541614467711136),(994,123705863905296),(995,563012081533165641),(996,98531513046213137300832328),(998,1148541614467752086),(999,1024085),(1036,1085491219684565152),(1045,463922444504809545),(1046,1148540514956067020),(1047,12752167062),(1048,69827377741886),(1049,106115557138601),(1050,14832082995),(1051,69825297276990),(1052,1148536116574019782),(1053,463922444504735766),(1054,1071984270166614182),(1055,572025879736918108),(1056,1148539965200277711),(1057,563012082607030355),(1058,1031448572636569773),(1059,563009333156831302),(1060,4169401060405856100425),(1061,140204713017564),(1062,116558367203463),(1063,8523849820),(1064,1013428127551529110),(1065,959382182841196677),(1066,125906229297285),(1067,1148542164492001458),(1068,60480052568134),(1069,140204712886460),(1070,990909030104211609),(1071,1148557009375502556),(1072,869299193499558033),(1073,4649007398023202455628),(1074,869278850789474400),(1075,572025879736737840),(1076,37783433377467387991244846),(1077,1085491220019945617),(1078,689133215487361088),(1079,1148555360108077246),(1080,959382182840967301),(1081,82467734593568),(1082,563003285104599072),(1083,288265014660677676),(1084,8707894651363880632489),(1085,8560329705974398525606),(1086,1040449725517078678),(1087,69827377872990),(1088,572017632124526614),(1089,140200686035079),(1090,6510256196),(1091,1013427028241260745),(1092,69827377872958),(1093,140204713017532),(1094,4612194981816908292169),(1095,68726255427657),(1096,9372031484513433788581),(1097,990909029768831124),(1098,1819524076835577921),(1099,1085491220020011168),(1100,801723201406500896),(1101,120960574595205),(1102,1139543212245614780),(1103,574473397090807682966138028164),(1104,8892375604550803497156),(1105,30829121195326570865147908),(1106,3320765255823988736044),(1107,118209446748295),(1108,117110606307475),(1109,968384434159108228),(1110,11946606655),(1111,1139548159443738805),(1112,120960709206164),(1113,68727060865075),(1114,106114550431894),(1115,572019282331312175),(1116,55530236583941),(1117,131406069620886),(1118,1044947826982305928),(1119,105015844151461),(1120,1139543211641512124),(1121,12013584516),(1122,328784215422476295),(1123,17114325164),(1124,1040455223410835663),(1125,7822144650911939199040),(1126,8892375584755768656008),(1127,8302003219252859027591),(1128,69825498669118),(1129,9335137999664684245200),(1130,14161330326),(1131,1139534415481462938),(1132,1139534415682732237),(1133,5704810547),(1134,572019281996005438),(1135,1013427027972497541),(1136,1144045712428294318),(1137,9371846778641910595609),(1138,1085491219550281888),(1139,572019281996038214),(1140,59927746158624),(1141,1044962122512515238),(1142,118207768879236),(1143,10268893316),(1144,8892235973167320187033),(1145,8523849825),(1146,6778429481),(1147,68727060865116),(1148,117111143178387),(1149,11879587905),(1150,70125114011524982825549849),(1151,905311496300576913),(1152,8560320698775009566884),(1153,201766424133708),(1154,33854018585810625662386222),(1155,140204713033950),(1156,900803498021822473),(1157,2292127711867563191954186176897030),(1158,68727060791341),(1159,139100905971886),(1160,178676679950412),(1161,563012083076866084),(1162,572010484829143110),(1163,9335097462319832735945),(1164,454910296507981865),(1165,55531042119757),(1166,11953940565911451246596),(1167,137454121795771),(1168,454892702644117542),(1169,123709756727446),(1170,69827377856604),(1171,1139534965237235890),(1172,6510256210),(1173,8412616123095850721344),(1174,4169401060404647960601),(1175,120960574726291),(1176,1085498367650955437),(1177,76171219038349435975893196),(1178,140204578291884),(1179,68727664943149),(1180,3557171245),(1181,98417364869254),(1182,360328107061862407),(1183,563003285440143392),(1184,8255144021),(1185,50583239565348),(1186,8892375591354986004653),(1187,62127776063527),(1188,138553499295951),(1189,328801260268757017),(1190,564565040962561214207287812228),(1191,69825297129531),(1192,10133700633),(1193,563017029805252677),(1194,8892362091551219843205),(1195,12617949348),(1196,127008023158919),(1197,1007669),(1198,8389361717),(1199,508960089106333764),(1200,68726725247061),(1201,563012082606973001),(1202,9408852909567713460384),(1203,106115557138606),(1204,8389361747),(1205,68725651447876),(1206,1139543212245393585),(1207,99517749108884),(1208,900799097895395409),(1209,1017936126030790834),(1210,1085494519158907076),(1211,69825297104947),(1212,68725987065881),(1213,8560329672983143260247),(1214,122606351818844),(1215,1787969185918369801),(1216,140204713033918),(1217,76472675522813321643606166),(1218,8560320698775009263749),(1219,119989577323913041765015622),(1220,1148557008570015937),(1221,8389361715),(1222,999917322159054931),(1223,109953914503193),(1224,3726571094801937383449),(1225,77078356133924276428005582),(1226,137454121820307),(1227,110511187443849),(1228,139653010940109),(1229,122060220833942),(1230,1148557009174061263),(1231,140203907596460),(1232,1148557009375387855),(1233,125352715100269),(1234,131956697178221),(1235,9298023809293577765012),(1236,118211795779732),(1237,4362469401),(1238,10805059646),(1239,1040449725516660871),(1240,1085478022457639057),(1241,8892375605650314879142),(1242,1085498367650930864),(1243,127005741097110),(1244,328789163828887577),(1245,60480052420678),(1246,495452589698629654),(1247,869299193835159697),(1248,954846694020915332),(1249,1148524020469334161),(1250,14429765779),(1251,959382179619610757),(1252,8389304402),(1253,139650863194285),(1254,12953575596),(1255,117657945956485),(1256,572019281391935567),(1257,1135012672032972972),(1258,990909026278645893),(1259,1013431426824708302),(1260,1040455223679312073),(1261,14430027923),(1262,55531042054180),(1263,1148555359034204353),(1264,91816133959750),(1265,1085491220019675281),(1266,60480052568102),(1267,8389607509),(1268,8523849813),(1269,1026924081684324520),(1270,13356122247),(1271,1144046262788087982),(1272,38387490413869084560539692),(1273,463922444504735782),(1274,8560329707621182726294),(1275,8486470663286946070681),(1276,91819959591047),(1277,815249399827603589),(1278,1148550409084117152),(1279,67627347927110),(1280,9408920467961177399502),(1281,8449599695888791535749),(1282,1085491220154278048),(1283,1144046262788145343),(1284,1040449725718405317),(1285,69823804758733514997424190),(1286,69826370846779),(1287,87971199107205),(1288,9408870901422610366611),(1289,33854018585804027250196524),(1290,4685981958111276752969),(1291,1139531664957284500),(1292,132504104698016),(1293,127006345150639),(1294,10134659209),(1295,131400163344478),(1296,14832099453),(1297,106115489857681),(1298,140200686010534),(1299,103366240837765),(1300,1148548761762906278),(1301,463918595878494230),(1302,1044962122310688903),(1303,12819341489),(1304,959382182505652377),(1305,122604070346814),(1306,572025879736934494),(1307,7047507509406495703176),(1308,968391031027835033),(1309,1148555356685082799),(1310,563012079385419817),(1311,8892402626148500578480),(1312,1148541614467629206),(1313,1085494519158849702),(1314,623962887852995544361357443144),(1315,77078245336349749439611014),(1316,132504104640672),(1317,4612194980715517452305),(1318,127005539614855),(1319,106115691421877),(1320,1044962122311213191),(1321,495452589698654246),(1322,1144019870616305812),(1323,77078245457941440411009158),(1324,1135012671898640556),(1325,1031423832416747653),(1326,140204511314031),(1327,16040476847),(1328,140204712542383),(1329,12148138134),(1330,8560329707621383839891),(1332,8560329696077853819015),(1333,1148541614467727510),(1334,10066845735),(1335,572019282331623472),(1338,140199880654998),(1339,56631627399206),(1341,140200686035094),(1342,140204712632501),(1343,1148550411634352305),(1345,959377233696587923),(1348,307043285955912527111399260236),(1349,116558434312327),(1352,1139534415078768788),(1353,123709822853153),(1354,139101174472878),(1355,138551150149807),(1356,8892402627798036652237),(1357,140203236270255),(1358,1148550411634647238),(1360,127006546428054),(1361,1148550411030347948),(1363,1130533264211607716),(1365,9298185943824139460677),(1369,1148555906575147156),(1370,140199679328406),(1372,117108257235078),(1374,32946549349750620708782124),(1375,250093509938992619872183500836),(1378,12751101975),(1382,99517144924293),(1385,1085491220154384591),(1386,62128917159968),(1387,626473226597632967273738838226),(1389,55528894382121),(1390,139101174309024),(1393,67626743537705),(1394,563012082606710825),(1396,103366241173637),(1397,122060220457095),(1400,56631425687559),(1401,5704810549),(1402,140204712902846),(1403,9335079442970970595496),(1404,106115355779217),(1405,1837530776884428881),(1407,563003285440167968),(1409,138003139313814),(1411,387322213545590788),(1412,567488191557648428),(1413,62126769381408),(1414,69827377897573),(1415,37480722248671019093557292),(1418,53332421550148),(1419,117108257234996),(1420,69825498669088),(1421,572010485097603104),(1423,1085493418036633764),(1424,12953575550),(1425,1080994217999442092),(1426,105559626096665),(1427,14831755346),(1431,68727664844845),(1434,117110136283270),(1435,7674777890300112208007),(1436,65894131933376791251583111),(1437,1148557009979285692),(1438,1148536116574019785),(1440,1842020079102066713),(1441,3726625152843020312601),(1443,53332018855968),(1444,8389492833),(1445,69823350923296),(1446,328785314934104086),(1447,140204712902849),(1448,40134926139417),(1450,108312969494662),(1451,8389361723),(1453,68726725288021),(1454,508963389318750249),(1455,69827176046639),(1457,72846488431829686724542526),(1458,33853465129440271045066768),(1459,3557138473),(1460,9408979020804318355649),(1461,33853243727977340482420752),(1462,22542136057873),(1464,905332389906620425),(1465,68726255132717),(1466,1040453574143418569),(1467,563000535318634528),(1468,981902929958609095),(1470,25390246441303524050518020),(1471,12617949332),(1472,22542136057861),(1475,1148550411030372533),(1476,118207634522244),(1477,14429642884),(1479,56631627227183),(1480,68726255427661),(1481,33853944789827131569438764),(1482,59380540940324),(1484,8389353557),(1485,139101174407316),(1486,454889953395154949),(1487,9408924972660920287408),(1488,59380540940356),(1489,1062975420302393508),(1491,139101174407332),(1493,96114288681857373589422126),(1494,1148550411634589886),(1495,91812442480648),(1496,1071983720276877513),(1498,990910129817288852),(1499,1040449725718405270),(1500,132504104681649),(1501,4630945797),(1503,490917101146767368),(1504,1085495067505197165),(1505,563003286044188704),(1507,1819489987478298665),(1508,571992889958408224),(1509,1085495069049110703),(1511,118211594494087),(1513,1148557009375445173),(1514,563005484866117705),(1515,1148550411030372524),(1517,9408924972109419585729),(1518,8191322725117680476198),(1519,8560329699926614810760),(1520,8892371093253386739848),(1521,8412674679794329354372),(1523,1139543212245352635),(1524,53332488609824),(1525,9335178533707510620334),(1528,1824027674583752780),(1529,1783495277937418316),(1530,563012082606932016),(1532,7822068058931142991945),(1533,1035932379846656168),(1536,486444291670548557),(1537,968391031363379333),(1538,8560226111637156855941),(1539,1040453574143320214),(1540,70126110207819738898301060),(1541,8892375589155761168519),(1543,1044949476249747589),(1544,70126110207823587592184006),(1548,7674750867053080666247),(1549,126452360945775),(1550,122060220735623),(1551,118211661054084),(1552,77078319244940828349309135),(1553,1148557009375371469),(1554,563005485335814217),(1557,277331515718200808123054522372),(1558,56631426162767),(1560,68010120926460533521105029),(1563,140202431144134),(1565,77077212210553992518533158),(1566,1076486768202145926),(1567,123709890928846),(1568,33853944789819433645621292),(1569,11140587543),(1572,1035950524204638342),(1573,905307647540011140),(1574,434195),(1575,905323041642455173),(1576,9335178524913900683425),(1579,1139548160853319900),(1581,139104395731104),(1582,55531511914569),(1583,454910296508121096),(1584,8254824484),(1585,69521536631063728872407177),(1586,97866803740807),(1588,122060220809369),(1590,508960090515644448),(1591,118210788901017),(1593,69521167673658758919274630),(1594,8486470663288422318214),(1595,689131017068421254),(1596,508963389319012425),(1597,122602056753184),(1598,1040457421158686884),(1599,6235720156976914792583),(1600,87971199090823),(1601,139100369043620),(1602,247613700556333182251805229060),(1603,8412674663849263308932),(1604,88517196365916),(1606,8892375604550803300525),(1607,508960090515800137),(1609,118211795796118),(1610,71637415128336662732808358),(1611,1842020078028251140),(1612,232759931426677612220204130308),(1613,9408978994413220364461),(1614,161084493905996),(1615,1031445275377049801),(1616,140202632167596),(1617,1031445275242807497),(1618,508946894630887441),(1620,106115691356337),(1621,1035925232349929606),(1622,8486358055153648713862),(1623,1139540463198052540),(1624,8892393620598513279152),(1626,1085491220154228896),(1627,6376087637),(1628,1126026915805282482),(1629,120960574963845),(1630,887312492832915590),(1631,6509764630),(1633,1085491220154384585),(1635,1085494518957596873),(1636,1148555360108077278),(1637,1148548761964372158),(1638,1148550411231813822),(1639,70126147096801536703266948),(1640,905316444102901908),(1642,1031441426750709908),(1643,626470506219336877185846263984),(1644,1148557008569901247),(1645,8707908163812835532964),(1646,9335178527112722751676),(1647,118211594543254),(1648,9371954915622180765846),(1649,117112082899092),(1650,122060220809351),(1651,9335137996365948010660),(1652,118211594215559),(1654,9335137999112780685444),(1655,38386900045993434027507756),(1656,1139528917520589001),(1657,508960090515251217),(1658,62871559102898836952203396),(1659,8560329692229227577479),(1660,138003609215111),(1661,1013431976714576025),(1662,4362584089),(1663,572025879736934462),(1665,1031445275242733716),(1666,8449599694788474871961),(1667,968373436022988947),(1668,4362469393),(1669,8892402629995650343087),(1670,8892362091551219982469),(1671,138554573168781),(1672,1031441426146336915),(1673,68725651185700),(1676,40136536825881),(1680,7674750867053080682629),(1681,1135039063399170237),(1682,508967236401635369),(1683,1040449724912705683),(1684,8892362086054467592393),(1685,900782054391398432),(1686,1049465172316979241),(1687,6510092350),(1688,64987400661665223802036359),(1689,69521425950599287018160262),(1690,990910129817165977),(1692,120410952876127),(1693,9335137994715606622356),(1695,8892375602350102446216),(1697,905311496300576903),(1698,110511657263239),(1699,13503584177088541343783),(1700,140200685912214),(1704,959366238378950809),(1705,108312164221061),(1706,118207768764551),(1707,1466421),(1709,1139527816666587289),(1710,12148048020),(1711,463926291520200745),(1712,905316444572688534),(1713,3557105669),(1715,99516071190662),(1716,1040453574142902404),(1717,1144046262788145329),(1718,572024230469533743),(1719,72241878047169870420320452),(1720,4612176966318283071541),(1721,71335183677961894102401192),(1722,9298194932881452474438),(1724,83569393803297),(1725,68725986992196),(1726,123709689569481),(1728,1139548159443722414),(1730,70126147164364328548991125),(1731,122060220711065),(1732,8449626711987856973988),(1733,131957436235919),(1734,1139541013222342862),(1735,37783101318059662709833774),(1736,64383048409795004600410237),(1737,68725987065921),(1738,1148541614467629209),(1740,4362280982),(1741,8892393616748611764393),(1742,77078245444430635421286422),(1743,968361891083763847),(1744,9335065929424987136153),(1745,116010624778388),(1746,131407545245776),(1747,1031442526463664276),(1750,490936345016475718),(1751,140200484135007),(1752,1008928926910283980),(1753,1004372544080191591),(1754,1148524020670898357),(1755,7859218305040390627481),(1756,8449514115399096279176),(1757,1677860872),(1759,8560081978854747472005),(1760,12752216230),(1761,1148557009375207613),(1762,483381),(1763,572010485164728352),(1766,114905475432480),(1767,140204713033921),(1768,53330676416537),(1769,68725986992181),(1771,9335137996365679403184),(1772,1085491220153835665),(1773,1139534415213011092),(1774,55528894382085),(1776,47833453633555),(1777,463918595274121235),(1779,495452590436966473),(1781,544757998046121431976292982854),(1783,139103322218702),(1784,6644531285),(1787,1044928033289609351),(1788,31133160660864922755940356),(1790,4649011904371877331020),(1793,968373436425642131),(1794,1013416029299310728),(1796,53332488618001),(1797,68725986893841),(1800,139652338819167),(1801,17046675548),(1802,138544975429664),(1803,1080917243191697440),(1804,138546988695614),(1805,1144031959606591520),(1806,123709689569425),(1808,1144037465621504206),(1810,1071984270166507670),(1811,130857387729065),(1812,8412679160296561352741),(1813,2140029502325107515398),(1815,9408979018604691038398),(1816,14899929235),(1817,9335115473968623616188),(1820,139104060407987),(1822,118211661512857),(1823,122060220833945),(1824,572024230469533775),(1825,77077839584549018143350918),(1828,1783478785128718412),(1829,140199276650646),(1830,8389304373),(1831,125906229338245),(1832,1148555359906676908),(1833,27203967239142594794635270),(1834,990909029500002437),(1835,8117526773515532419205),(1836,68725986992210),(1837,572025878663061566),(1838,963883583378350217),(1840,454892702644117512),(1841,46732801253381),(1842,118209446723737),(1844,29017540449518823783596048),(1845,109413353537668),(1846,8301994206003068993669),(1847,8301994210403799998597),(1848,959354691828908165),(1850,589329282504707858800415850583),(1851,549493036447842323),(1852,968391028141875336),(1853,118208238657672),(1855,391853304319385607),(1856,1139534415213011140),(1857,1139534415213011077),(1858,122060220448918),(1859,12752167078),(1860,31131795439656287464644612),(1862,30225285519868054475153412),(1863,68726725238869),(1864,118210252030105),(1865,328789163828871193),(1866,1035941177416278183),(1867,486445391383273513),(1868,4612194981816908029993),(1869,8523849836),(1870,38387564173822132165812249),(1873,1351733),(1875,34156176249234388490338350),(1876,720660063086321799),(1878,1035941177416278159),(1880,563005485268770889),(1881,549493033964593171),(1882,3959857188),(1883,572024229798355023),(1885,55531042054197),(1886,314465485176787228646323568644),(1892,69826370871355),(1893,40134926082070),(1894,360328106927792153),(1895,283753167957860360),(1896,62126769553449),(1897,105010944286761),(1898,68726725271643),(1899,15053106176229332729888),(1900,8389492795),(1901,980486898678163469707078221865),(1902,62129789599789),(1903,53330676531225),(1904,37782363340203724858834988),(1905,563017031214809165),(1906,1819524072808636460),(1910,67627347927078),(1912,56631426015279),(1913,959350843336884357),(1915,905332389907071057),(1916,6510256181),(1917,47831507476487),(1919,62128782958640),(1921,1148557009979408575),(1922,123616465476733266517180420),(1923,5570469924),(1924,572025878461669447),(1925,572025877991931983),(1927,87971198992516),(1928,97867676197011),(1929,3763586205431351590988),(1930,140204712902876),(1931,1139548159443640494),(1932,10847144905045612494854),(1935,13429788191944442880044),(1936,9408924975959522279615),(1937,1040457422299799716),(1939,35737148137504),(1941,572024230469156911),(1942,69825632911422),(1946,9335137994716411928752),(1947,1837530776884461600),(1948,508958989997170729),(1949,30226134187202777844858884),(1950,572019281995980887),(1951,1085491219885859022),(1953,132506252427473),(1954,4543769844176793034921651578470536),(1955,140204511707308),(1956,8892402623947866505385),(1957,8892371098750475092164),(1959,12148064406),(1960,272377942098461808596523040772),(1961,140199678443543),(1968,8265010639265697071200),(1969,4888630234908097343743416488960169),(1971,35737685041184),(1978,9408979025751919280321),(1980,53329065615377),(1981,8486371573100698812584),(1982,29140145479686),(1984,1148557009375568103),(1985,851279296895164548),(1987,8560320698774204096645),(1988,9335137994714801250492),(1990,1148557008704118973),(1992,77077581330138582339649705),(1993,1040437628338643091),(1995,1044962122512343215),(1996,106114818867366),(1998,2751668241),(2002,10804731926),(2005,1139543211641413806),(2008,1139543212782469326),(2010,314473646016437503046470606892),(2011,9335183037310225408172),(2012,6510092336),(2013,9408979020254427988142),(2014,2515298598248603998723620597235756),(2016,391835709717291015),(2018,864796144500637868),(2021,1148545463832322223),(2023,328789163828887559),(2024,1139548157296091301),(2025,8892375592454497632431),(2026,40134322102289),(2027,40136536694801),(2029,138001461330070),(2033,29140413915141),(2042,8892371099301371805897),(2043,15235268758),(2044,76473450461726243993059496),(2047,1148557009375469789),(2048,3557064723),(2050,10201341985),(2055,139103053717710),(2056,140204712779969),(2057,1148557008704340161),(2061,8560320698775479427205),(2063,1736791),(2064,130298906320937),(2065,139102919499972),(2066,472931482903302519370797096966),(2067,88859811116179601865359365),(2068,66498779337634892873875588),(2069,62127776047141),(2072,92368640671769),(2073,1013416030306050073),(2074,1148520720860758166),(2075,8523143429417253658646),(2076,91263827615769),(2077,1819524076029878304),(2080,454892702509613060),(2085,119860794851527),(2087,1031444175731146949),(2090,88512363937800),(2091,14315123807345938309124),(2092,1819524072808456224),(2094,69825095983126),(2097,14161526950),(2101,900799096821628960),(2103,139101174472756),(2105,1126024166355148978),(2109,53331213230105),(2114,15301255209),(2116,8892393615649570152624),(2119,9408965510005369086171),(2121,959370086871089305),(2124,810731505945059460),(2130,1013431976714674377),(2131,628946386445504106124769886382),(2134,1139543211641315502),(2135,1008898682286506037),(2137,12818587713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6242a48205053d 0x29c652f81ea94cf 0xadc2b58a6514ce 0x36e13f852d01b6) (w 0x3a15bd01f0f31 0x152c0148d8514a2 0x9fc296818914ce 0x22841d64a6581b6)) (q (w 0xb0431a8447209e 0x159c1ba804d055e 0x2f2c64681eb04fe 0x159e2ef82b70a5a) (w 0x6bc450c18d001d 0x29e64c2800e94e7 0x15b4539c1af14e6 0xadc29680db0ace))) (q (q (w 0x3c0c68a788acf 0x14b4539856a94f3 0x152a539c2b701b6 0x18d40c48a6708ba) (w 0xabc4f7867d118e 0x6bc2b6804d13ea 0x36c13f852d14f2 0x3a22eca73056e)) (q (w 0x11742b38a511f0e 0x117606d852d14e6 0x159e29680db14f1 0x17022aac3730aa9) (w 0x15241d682cd0bbe 0xa45aa833f053e 0x152a4fac52d001e 0x7ac32789f51142)))) (q (q (q (w 0x15b42b481ab14ca 0x15542b380db04fe 0x17022b4c52d08ba 0x18d40d589b30cbe) (w 0xeb4327844b03d6 0x15246c2833f053e 0x2994007818d0a96 0x15542b380db04fe)) (q (w 0x15a41b683670a5a 0x231c32840db88ba 0xea416085bb0b6e 0x36c2b987a08583) (w 0x112e225892688bb 0x6341d6833f0eb9 0x15a64e2800e8acf 0x9fc296844b0ace))) (q (q (w 0xdb41b980db0ac6 0x36c2b18e868b6f 0x28c365821c8c9f 0x2fe00e80bf0147) (w 0x58c05f89d3053d 0x113400784790a36 0xf241e082c10c6a 0x14b42a08d0f0b76)) (q (w 0x15cc2bb857504fe 0x193c2db837301b6 0x63419f854c817f 0x158c29680bf0ad2) (w 0x82205fc37301b6 0x259c0c485bb0142 0x273465489c51cd6 0x193c05f827f05d6))))) (q (q (q (q (w 0x1532050c0db0ac6 0x296c57480291a46 0x14b44e28e6b031a 0x36c2b1857304fe) (w 0x15a2014c5b70142 0x158c1b980291c9e 0x43c155402981b6 0x11d2050c27f13da)) (q (w 0x1c1436e8c970882 0x247420183fb0dfa 0x252c74986eb0032 0x3444b740bf848a) (w 0x28415382ab139a 0x9fc3bf80bf0fa6 0xaaa0b1c7f30696 0x1f8c0b18e4f11de))) (q (q (w 0x15d413f85310f5a 0xa406d85630aee 0x393c7888e6a82c7 0x3a4c3f2421d84fe) (w 0xb0600b87af0f02 0x58e01485cb02c5 0x1ebc3c0894b0fc9 0x1fec00b880688f3)) (q (w 0x36c2b9802902c6 0x22a452782a68053 0x1e52050c27f0142 0x14c43ba878f017e) (w 0x11441a585770aea 0x158c22e821d0052 0x50c81d40bf81b6 0x1ccc30282150bb6)))) (q (q (q (w 0x153437e87030b22 0x59c00c83fb123a 0xc644dc8e930dd6 0x1e043f28479048a) (w 0x154429880bf0f5e 0xd2c2bb85750a5a 0x158c10e802908a2 0x2843c9845d01b6)) (q (w 0xa406d8563043a 0x6b424a87208143 0x127c09a40bf9406 0x58e085869d0586) (w 0x2cd431a80bf001e 0x2841b9836d088a 0xa613f852d0052 0x9fc22281630c69))) (q (q (w 0xf2469140a18a5a 0x6340d6829f0cba 0x19ec50340bf9406 0x121c2b882af07e2) (w 0x2fa0b1c10d035e 0x28400740bf81d6 0x111431a8163017e 0x36c2b9827f0a5a)) (q (w 0x297c28c40a18052 0x25bc1648967017f 0x58e014827f16fe 0xaf410ec0bf03d5) (w 0xa413f88a912de 0xb0e296899501c6 0x87223cc4d30cd1 0x1dd210ec02904fe)))))) (q (q (q (q (q (w 0x1e3c3c987a1052e 0x127e06d85770ae6 0x14663dc8d190fdd 0xbee3d782fb100d) (w 0x127a2b1c1891b11 0x17d446382af020a 0x15cc13f81af0ae2 0x7a41d3802901b6)) (q (w 0x14b419d8563043a 0x393c24f421d82c6 0xb0c0b1821d001e 0x7a423385f4843b) (w 0x15c453881af04fe 0x874075800f035e 0xa406d857304fe 0xcec2b183a70586))) (q (q (w 0x231c503421d8a5a 0x259c0c4895688cf 0x41cc1d6449f939a 0x22243f085e90cfa) (w 0xb742e2841f0fbe 0xeb442b8a06883f 0x1eec14b88268ac7 0x16dc44485188b6f)) (q (w 0x1b3c0ce82fa8a33 0x201c76d806b03ba 0x146400287af0fca 0x222476486750c7e) (w 0x158c1e885e90b6e 0xb74114849f083e 0x15dc13f85510a62 0x1714017821d0ae6)))) (q (q (q (w 0xa429681af0ae2 0xa9c06d85750142 0x2863ba827f035e 0x2840eec1051499) (w 0x3ac42a40a184fe 0x28616180a1001e 0x9fc0528a5f093d 0xa429681af0ae2)) (q (w 0x20bc531849e814b 0x259c16780be843b 0x3440078ae90592 0x9fc0b180a5043a) (w 0x43452640a58052 0x276c4d58780817f 0x29520b1c245002e 0xa40b181011422))) (q (q (w 0x3a0b1c45d014a 0x9fc72781dd83ba 0x3c08682c0843b 0x9fc14e8a5b02ce) (w 0x15dc22e82450aea 0x8a60b1821d01b6 0x1e2c260874912d5 0xb7415781951372)) (q (w 0x91413f852d05fa 0x15c423382ae8583 0x3c029819500a2 0x6340c481c5037a) (w 0x15cc13f852d02ce 0x8a4160802901b6 0x11741228163043a 0x36c2ba879480a3))))) (q (q (q (q (w 0x2ad452a405180a2 0x1e3a0b1c27f12de 0x14606d857700a2 0x14602880a10f2d) (w 0x65415782dd05f9 0x626122827f1372 0x624114c7cf0f15 0x8720c4c7970f2a)) (q (w 0x1f3c3dc42c181be 0x2842ba81890f5a 0xb0406d857708ba 0x63c114418980a2) (w 0x1f8c765877e8453 0x62407b878f0452 0x15dc2ba80510582 0x1e4a028c0a101b6))) (q (q (w 0x2952028c051014a 0x62610e8a110582 0xa62114c1ab1905 0x8a42b885ed121e) (w 0x434007818d0ace 0xa413f852d0896 0x5c3c0422980a2 0x63e0c782c18efe)) (q (w 0xb0e3d680170f5d 0x874114818f831e 0x28406d85770aea 0x42c080818e843b) (w 0x36c2bb8575043a 0x2940c4418f8142 0x276c15b4189831e 0xaba10ec0290142)))) (q (q (q (w 0x3c0d78571140e 0x63c15b844b0ace 0x36c2b980290142 0x874296827f00a2) (w 0x28c01180c08453 0xa7c13880ef003a 0x243c33285410b72 0x9fc2f683f307d2)) (q (w 0x13d4243862b043a 0x63c0c482b70452 0x15cc05080a500a2 0x36c2bb80290aea) (w 0x243c574800e8147 0x28c2b881ab035e 0x14b413f80510052 0x135478b40a3843a))) (q (q (w 0x2c0c45d85710356 0x112c11483a70146 0xa4050818f056e 0x28e296827f00a2) (w 0x6bc2b8867f055d 0x112c27e8567001e 0xa4050818f056e 0x874296827f00a2)) (q (w 0x63c15b84850146 0x1e9a014c0290142 0xa343de87cb1616 0x286176830c80a3) (w 0x28e31a867d055d 0x1f52052c1a30f35 0x36e40387af1da2 0x151a077c8c71b81))))))) (q (q (q (q (q (q (w 0x40d40f54189a09e 0x31f47e5817f031f 0x407c06d421d8aee 0x8a67ed868281b7) (w 0x15dc725817f1bed 0x2860ad80a084e3 0x492028c13f00a1 0xabc13b805101e6)) (q (w 0xdcc0d780db05ba 0x59c007804d0086 0x9c47c180a10052 0x146014800f009a) (w 0x1a14050c2dd01b5 0x28415740db8c5a 0x3c02684ff01b6 0x1341388373035e))) (q (q (w 0x14b40c481f700a2 0x352400783ad0b76 0x152400781af009a 0x63c29683ad0b76) (w 0x3c02681af1f96 0x134463822880a3 0x1442b0800f035e 0x10c079812880a3)) (q (w 0xa419d800f009a 0xefc060816481b7 0x7fc0798461099a 0x1534422812b0252) (w 0x16ec06d8e6b0c66 0x14b41388d4900a2 0x10c1d681af0052 0x1260078049009a)))) (q (q (q (w 0xdcc0d780a10559 0x6bc6a4800f009a 0xc92028c00f009a 0xa40288e6b0456) (w 0x126024800f075a 0x3e42028d04f0439 0xf14142854902fe 0x15dc296821d0146)) (q (w 0x124028844f1c4e 0xeb40d78373009a 0x8ac2324049801e 0x122c4824051888e) (w 0x19d410885fd07be 0x195c1dd82fd0cee 0x22fa050c84f0c72 0x10941ce40a3850a))) (q (q (w 0xecc45240db865e 0xc0c17f865b041e 0x1a42092cb7716ae 0x240a0c4cb811f82) (w 0x213c32b85d70776 0x18e432c848b0c72 0x63e444883107be 0x7de53b8d4710b1)) (q (w 0xe1a0ffcc1f18c5 0xf8c1eb85a50646 0xecc6d6421d8e22 0x1a42114c2b3124a) (w 0x229410e83d7127a 0x11dc23884410886 0x1b6c677874110fe 0x21fa10ec6df0dc2))))) (q (q (q (q (w 0x34a138c831042e 0x133485240d389e6 0xbee0ad87c28567 0x2102191c64b0e5d) (w 0xbac24f433b89fa 0xf4601287a2878b 0x114a1f9c1051b3d 0x1ac2df441f863e)) (q (w 0x10d60d98434889f 0x3a229c42d173d 0x9ac0e940c98192 0x11960ad8cb488bb) (w 0x423a233c33112e9 0x124c44b449f8c96 0x15aa28cc15b08ca 0x86631489350432))) (q (q (w 0x21a22a0cf130c4d 0x79452c45618c72 0x159e00b87f68ac7 0x16de006810b0f55) (w 0x152a20bc4170fa5 0x3a19cc5750672 0x15d443d454b820e 0x39415045bf8a5a)) (q (w 0x176e27b8ce48baf 0x17d600b80050ff1 0x20122feccb70589 0xf6478445f58bea) (w 0xf5c1ea887e8c9f 0x1ee400287ac87af 0x84c10b855e8ca3 0xe2c48e83888cbb)))) (q (q (q (w 0x19ee19d85228cd3 0xf0e1c983c31821 0x26a233eca8b0361 0x131c651467f8682) (w 0x21c6df469d888e 0x1c860c281da8e0b 0x1a6a349ca970d25 0x15e41bd469b82da)) (q (w 0x271c31989fa8e5f 0x1d266be8c0e8e67 0x392479b475d93b2 0x111c263885c8f4f) (w 0x39406f8e6a8f57 0x10fc72947b984fe 0x10f622c8455087a 0x3a3dec1071a85))) (q (q (w 0x1f0e62787bd1c06 0x1f2e081844d14d5 0x210662d813f1c35 0x1a7a422c2d31935) (w 0x2bec43a469f834e 0x3b5c27084dd074a 0x81c1e685c289bb 0x21562d08e9a879b)) (q (w 0x342242bc4e304e1 0x55c47f42498492 0x21a64768d6890bb 0x11a243ac15115fd) (w 0x297c5fd433d867a 0x99e133872690f7 0x2402393c0871809 0x22863178ccf003e)))))) (q (q (q (q (q (w 0x39b245dc8e91d35 0xd9c07448bf93aa 0x127c54c83ac81d3 0x24d448f48ff8bba) (w 0x33bc7da490183d6 0x12ec09285129207 0x3c544d0900e824b 0x834108855e920b)) (q (w 0x31a248ec65d0602 0x21c390491f9c7a 0x8f62cd823c8e43 0x166e1fe84e10a19) (w 0x2802092c14b0249 0x7c437149278756 0x3ab2371c6030c0e 0x27ac5dc43ef87de))) (q (q (w 0x24d613582d112da 0xe6249ec89d15ed 0x19262c188790c92 0x1e4243cc4f91409) (w 0x13cc67d496b93fa 0x259c3c8496d898e 0x26ce2168f6292eb 0x1e8a4a9c3b512a5)) (q (w 0x192c34249d3800a 0x12ec25a87fc93ab 0x159e002856693d7 0xf7c4528f2b1725) (w 0x73a4fac8310cea 0x28241cc41cf8812 0x280e4d7800e9403 0x26ba19ec4cd0679)))) (q (q (q (w 0x2acc3c849af820e 0x47e08f8732940b 0x3a399c27f1aa1 0x24d418b4a119976) (w 0x13ec4934a4d85a2 0xede1db8c2a924f 0xd9c67a4a4f8a6e 0x13344494a519a4e)) (q (w 0x29661b283929127 0xda408d8b710a25 0xb2e5f482ca94b7 0x33424d4ccbd1351) (w 0x262a081c0df0206 0x27da4c5c28f0976 0x3c1438d27089a 0x4243de8d61141e))) (q (q (w 0x299655c812693ef 0xe52533c27b1ced 0xe52538c04f0082 0x29c4156803f009a) (w 0x1a7e2be869e94e7 0x1c8439387050b85 0x9413585851962 0x13dc4cf4705885a)) (q (w 0xab434988b48e43 0x2fea349c9cd105e 0xae654b82db0572 0x1e3216dc58d1ef5) (w 0x164408c878b1d36 0x292409f8515079e 0x14c00d82db0572 0x303c19986bb0af2))))) (q (q (q (q (w 0x13d4278847d075a 0x1c844e68705085a 0x94349810901ee 0xf3e1e485c28037) (w 0x15e443d827f0571 0x941858cb10c2a 0xd9c607447d885a 0x6e426c45158af2)) (q (w 0xeac211c4f50846 0x13662fb88e1074e 0xfd61b084f507e9 0x4543c589610efd) (w 0x146c07b84a3098e 0xfd41d684f11246 0x136430a85910b6a 0x273417682eb015a))) (q (q (w 0x4fc0ad815d0612 0x940048a1905b6 0x2b6382842d0a2a 0xc1410284d90c29) (w 0x10b401289cd05d6 0x96418585a6860b 0x11f40f284d887eb 0xc5421680250c2a)) (q (w 0xf3c00d8cc288fb 0x11f200dc025040a 0x21ea1e7c30507ea 0x13dc4ef86870c5a) (w 0x746ae43f585da 0x6c15c818d12aa 0x9416d83cf040a 0x1c14216851507ea)))) (q (q (q (w 0x6c18280ac8037 0x10b428a870507ea 0x1eec39e881c8037 0xeac1b08422815b) (w 0x9944a242b9874e 0x1eb447a87f6860b 0x39343f943cf802e 0x11f67518b1e8847)) (q (w 0xe5a1e7c423079e 0x242c280870d3e 0xf3c1cbc333074e 0x9400d87a3085a) (w 0x34fc39786ba879f 0xccc1d38009010a 0x1ebc5b687668667 0x292409f815d203e))) (q (q (w 0xe5c16083cf0f22 0xb0600d8333085a 0x395c2818bdb06f5 0xea416082b3099a) (w 0x6c004842d074e 0xc8c66683ac8583 0x15e469f433385da 0x395c234837b003a)) (q (w 0x2421683ad098e 0xd8c7a54397866e 0xc261848cac86c7 0x3ac3c886bf0159) (w 0xf342e18201005a 0x185451f838f0b22 0x128c4e783090c2e 0xfb423285231986)))))))) (q (q (q (q (q (q (q (w 0xccc004842d1892 0xe5c1b18705004a 0x289c3c840ad866e 0x1e9442787a28613) (w 0x395c1b1c4a3004a 0x2b6199842d015a 0xe3e29184930a49 0xe5e40580170ffd)) (q (w 0x6c16080ad056d 0x29243c8401b8f42 0xb061b18896815b 0xd8e09f85852061) (w 0xf3e020803f0559 0xc3c14382a501b9 0x8140078c95026a 0x170c03d86b503ce))) (q (q (w 0xcd422d839b08be 0xfc46b783ed1986 0x3d246cd8fd30a7e 0x941b1903304d6) (w 0xb040ae83ad085a 0x1ba206ec2b70666 0x351453241e78a0a 0x128c427878b11de)) (q (w 0x943d281e7112e 0x37615b833301ba 0x8042fb81a708b9 0x3d246cd85c303ca) (w 0x79e012826b0b0a 0x24400689572051 0x265400742c18736 0x814160836b0aca)))) (q (q (q (w 0x126c22385c30402 0x79c01289331986 0x131c43583ab0d3a 0x2ee20f3c42d0a32) (w 0x79c658830b0336 0x126c216838f0666 0x79e2638cc3093a 0x17dc30881e50b85)) (q (w 0x10b4012893303ce 0x79e34e83ab0666 0x21ac0f383630ee9 0x37428c84c7071e) (w 0x6c3d082b7085a 0x79e49183ac81bb 0x42c4ed892316f1 0xcce08688ce8583))) (q (q (w 0x37419982c1001d 0x16d485340dd8036 0xb9c4e682eb1772 0x2e2c3494333874e) (w 0xd8e0128585060a 0x15e430a83f50bed 0x79413289450b6a 0xe9c21680250d26)) (q (w 0x43a1b1cb8b06c6 0x34484c85031106 0xacc3db889302b6 0x1e421b5c3a9074e) (w 0xdac15b438f970e 0x3b4224888686d7 0x224c0ad850314f6 0xdac15b82b30f6e))))) (q (q (q (q (w 0x3741d383a906c6 0x1e5400dc7a10036 0xace2218df881bb 0x1e421b1ced91149) (w 0xb4449e436b97d6 0x7d414a43f5849a 0x3a22dce9b0847 0x1e8a22ec92f1136)) (q (w 0x349c0d8446591e6 0x61e0c385d689b3 0x1e6a26cc4d9001d 0x145606e850388ca) (w 0xc3c1f08a7f1955 0x13fc0408b888a33 0x15fc1e685c30182 0x20621886170c2a))) (q (q (w 0x20041e6c0170fe9 0x58408e81090652 0x295c315849b0102 0x20cc18585e50446) (w 0x289428c82cf12ce 0x27f45c38a7b1106 0x20613f881505da 0x2e1c26d813f1c29)) (q (w 0x168c36b422393fa 0xf6c2ec87450dda 0x186c31d855b0aba 0x12ec32d865916ae) (w 0x286c11188291046 0x6544b389cd0416 0x206167808104fe 0x9fc0408a250f49)))) (q (q (q (w 0x220c28c8a248103 0x145404087a505da 0x9fc3ca80dd0f42 0x15e419940818f22) (w 0x88e1768425128a 0x10c41ca8075001d 0x356c45481611cd6 0x6442d982231c66)) (q (w 0x2ba47c4830f08be 0x2e6c526893507ea 0x20412682d1174e 0x3743d0879104fe) (w 0x106484440818f2a 0x19d459042238a02 0x191c33886150b8a 0x2ee416e86650c6e))) (q (q (w 0x1e544e685b305ce 0x9361758a950f42 0x934168c3e105b5 0x143cc42db8f42) (w 0xc2e320880085cf 0x1fca199c0ff022d 0xd2c23b8841096a 0x19ac708860f1822)) (q (w 0xea424b830b1caa 0x4cc07b810911de 0x2ee47c986fb0336 0x15e47c4830f04ca) (w 0x16c424b84d48753 0x2edc06c813287b7 0xf6c33240d9892e 0x408433240d981b2)))))) (q (q (q (q (q (w 0x3eac06c87af1006 0x6ec1f08f890336 0x58206cc28b0752 0x7ac2d986190862) (w 0xea406c8bb90762 0xc141d640d98af2 0x18a43238fb7198e 0x37416d857901b2)) (q (w 0x1e843ca824d0102 0x11421880ae81b3 0x18c41168617055e 0x2f2c2f081ab0a7e) (w 0x1cf440140458af2 0x3a5c3c340af8f5e 0xc3a099c7770f0a 0x1e8406c819b84b2))) (q (q (w 0xc47be40d9849a 0x1ecc0a281150236 0x1c64820422d901a 0x1ed429481450066) (w 0x82c11690af11ea 0xd9c057422d952a 0x6ec309856f0b22 0x8b42bc85e10356)) (q (w 0x2a5412c828b0222 0x11612c8044815f 0x8b64018e291729 0x159c5ca816f0585) (w 0x8b62fa822d000a 0x14bc32f8d570c69 0xaa42498e388587 0x42416182238446)))) (q (q (q (w 0x4cc116891f1c7a 0x11654a804504b2 0x96448f81090445 0xc2c6e686148267) (w 0x8b62b388028447 0x202c3d78ae30ce5 0x5c44087fe8587 0x8b407b82c3000a)) (q (w 0x88c2e28225055a 0x4cc09f830b1c22 0x1142c8842118b6 0x9343ca80dd015e) (w 0x1e8406c8a9504b2 0x18c443d40458102 0x16ac7fc8d730c26 0xa2c3ca80450afe))) (q (q (w 0x964169824d0102 0x1163d080d9152a 0x67c47889b102c1 0x36454a804515ba) (w 0x1163d0879501ba 0x2752057c8771061 0x2fc481d40d989e6 0x39406f81dc8267)) (q (w 0x1ca414741dd84fe 0x1f4c48c87d08447 0xbac50d422d8fb2 0x9665c58a02849b) (w 0x2352161cb4109b9 0x6be12c800f035e 0x1e4212cc2ed1089 0x40463b413b8276))))) (q (q (q (q (w 0xb4e093812d1902 0x228a16dc5931225 0xdb42b74305918a 0x2e2c43e43a98bbe) (w 0x15bc1de839a8763 0x24dc1b143bd8732 0xf6e2f48cca86c7 0x26fa1f0c9a90f21)) (q (w 0x29a21fac9c31b6a 0x52c1804421945a 0xfc02583bc88bf 0x137631f82c4877b) (w 0x1dba27fc5e91339 0x17346c741c98392 0x51425a82ca8a2b 0x146680790128597))) (q (q (w 0x195a292c6dd20ad 0xc6425c453f8d42 0x159e459828e8acb 0x191c26584a108c5) (w 0x15be82784608943 0x16362c985990e0d 0x13f441c83ed120d 0x169e57487908b47)) (q (w 0xa422e1c3611a61 0x14d631186210a6a 0x19422ebc8bb1dc9 0xcd40fd45d9802e) (w 0x114e2bc845283f7 0x1a0a2efc42911b1 0x1e422f0c5e51a16 0x129c28742838506)))) (q (q (q (w 0x14fe312853e8c23 0x3af219ec0e70679 0x11de11484771bc2 0x19462e78b5f0c0d) (w 0x24dc23b83830ea6 0x11de1f180590c72 0x3d9a32fc1f514dd 0x7bc63046718286)) (q (w 0x7be47483030cae 0x1a4e4a984030719 0x242c2a080cd08e9 0xe0c1c286910cba) (w 0x194476d8ee30b3a 0x18e42e78b5f1e56 0x1584031805b07c6 0x164c389459d87c6))) (q (q (w 0x33417186270cde 0x1b6c0f186970dea 0x11cc1c1823d0dbe 0x11c44188a1504e2) (w 0x18e42ce844109ce 0xbea02dc06300b6 0x5ec3c840638676 0x5ee14c8790819b)) (q (w 0x1e420f1c29d0f21 0xa6c3c8423d905e 0xa6e16487908533 0x1e4214ec2cf0f21) (w 0xa843c8429f853e 0x3b614580ec8543 0x1e42079c28b01e5 0x38c3c840df81be))))))) (q (q (q (q (q (q (w 0x396072879081c7 0x1e42075c0eb0f21 0x9fc3c841818302 0xa06140879084ff) (w 0x1e42164c2cd0f21 0xa2c0c9418d831a 0xb3616a87908327 0x1e42167c9570f21)) (q (w 0x28c43c842d594f6 0xe0e51c87908677 0x1e422cec96f0f21 0x243c3c8466f934e) (w 0x1a8652a87908d3f 0x1e4235aca7d0f21 0x298c3c846bb94ea 0x1ba64fd87908d7f))) (q (q (w 0x1e42376c28b152d 0x2e6c3c846f5959a 0x1c665d387908e0b 0x1e42393cbd30f21) (w 0x2dfc3c846a78d4e 0x1cbe54187908e53 0x1e4239ec8530f21 0x18343c84745966a)) (q (w 0x1dbe68287908c1b 0x1e423bbccbd0f21 0x341c3c84787915e 0x1ece6d087908f5b) (w 0x1e423dacd670f21 0x300c3c847f79b22 0x20ce6ae8790905f 0x1e4241ccd350f21)))) (q (q (q (w 0x321c3c848419b6e 0x214e7278790908b 0x1e42435cf4f0f21 0x3d843c846bd8d7a) (w 0x1bc6378879090f7 0x1e4243ecdb90f21 0x12fc3c84881936e 0x12362468790897f)) (q (w 0x1e42449ca170f21 0xa2c25240f181e2 0x225e7c38790894b 0x260a457d0930f21) (w 0xa2c7e248b38516 0x3f607e87909177 0x1e420d6c1ad0f21 0x42b43c844ef89de))) (q (q (w 0x1a3e3478790918b 0x42620ddc28b0375 0xa2c7c148cf8516 0x238647c879091b3) (w 0x2532454c8a90f21 0x220c3c848e98516 0xf161e287909107 0x1420b1c1630f21)) (q (w 0xa2c11540518516 0x60e0c187908457 0x1e42014c0290f21 0xa2c45047ab8f56) (w 0x23c66d187909143 0x1e423dcc7b90f21 0x7743c847338e66 0x1f0e3e1879083bb))))) (q (q (q (q (w 0x1e4247cca4d0f21 0x47c3c84187830e 0x117622e8790823f 0x1e4244fc28b113d) (w 0xfd43c841038206 0x7ee14581fa87eb 0xa2e19388db1bb9 0x540098f0708ad)) (q (w 0x12942968338864f 0xce663e852d0aea 0x39047478d6d06c5 0xd8e5c886390b26) (w 0x19d441883df0589 0x398c14a44a58c72 0x10d62fc84348f23 0x2592033c0671b75))) (q (q (w 0xeb246dc4f905da 0x9243b5490b936a 0x243e52f85f28493 0x15ba09ac4970269) (w 0x34845284497888a 0xa94344456f86ce 0x18ac24285e9012e 0x2cf204bc36708fe)) (q (w 0x23642a64913888a 0x1184234862f01ce 0x34bc7938ee491b3 0x221a48cc14b0e22) (w 0x2f3c508492f888a 0x268c74d4933888a 0x24cc49782c0926b 0x24ce60c8c92925f)))) (q (q (q (w 0x6d20f3c85103cd 0x131c26683ad088a 0x13445bc41b5925e 0x13ec34044c98992) (w 0x33b4740492f8c96 0x24f60da8caf1d06 0x1e6c4a2c0250f25 0x255617087a3129b)) (q (w 0x3a0466f8923209d 0xa409d4957888a 0x25962aa800e92c3 0x19ea4b3c10902c5) (w 0x5a45df467b89ee 0xbec1df8cfa92df 0x15fc2a342fb89ee 0x16922d6c3310b5a))) (q (q (w 0x196432b89838776 0x1bfe37f88a4933b 0x153a0e2c0570389 0xb524cfc58309da) (w 0x128c54949a391de 0x26045178612934f 0x198633085c09303 0x3ad476c816f1305)) (q (w 0x81c016498383be 0x1762016c18b0a9a 0x81e3d787bb109e 0x2914410862311cd) (w 0x15340b38d13051a 0x14c400289150b82 0x90424c428d88a2 0x188c53782e10766)))))) (q (q (q (q (q (w 0x3b444278d251d92 0x1f542e38559048a 0x14c41468805100e 0x128c10387a50946) (w 0xd2c2bf843906fa 0xb47288d03074e 0xfac55c800f0c5e 0xe742ba83ed06ca)) (q (w 0x265c2368335072a 0x81e31584451a22 0x1e6473780051291 0x3c6818445040e) (w 0x265c1ca83651572 0xa7a103c3351a22 0x81c0c681ad0cc2 0x2ae40078d03005a))) (q (q (w 0x18bc31983a706ca 0x265c1ce857f072a 0x23520d6c3351a22 0x6b41bd8a71009a) (w 0xcd41ce83950aea 0x6b66888997088a 0x35f4103c3bf09ad 0x2d72120c447035a)) (q (w 0x2d9c14787550c46 0x1ec44078811051b 0xece3d1898b053f 0x3c2bf8575005e) (w 0x35f41208e5503f6 0x7ee6888447035a 0x111c31783350c91 0x9060d68d11132e)))) (q (q (q (w 0x18bc1cc89172095 0xf0446c84788a9b 0x111c31583ad201e 0x201c08987668783) (w 0x1e9400285f50f5e 0x106c1f38445120e 0x15fc2ba83c107d2 0x265c19a81fb0a9a)) (q (w 0x344422381ad07ee 0x1410341138482 0x35f4089876f0f32 0x44e2238445035a) (w 0x17d43d7828d100d 0xefc21b8949000a 0x7ee2078e08835b 0xa7c4c588250ee2))) (q (q (w 0x6b41ca8365201e 0x2ce20d6c02f0946 0xcd434e84cd1afa 0x344400780791946) (w 0x2cda120c11310e2 0x403c1d9428d8836 0x1e401781ad051a 0xa7e2ba8cf6835b)) (q (w 0xe548078493040d 0x41c1b485c3090a 0x7620d6c1ad00f2 0x13c21b812b017a) (w 0xe644a483bf009a 0x6b42c180b908da 0x90403c829f0676 0x328c4388d11001e))))) (q (q (q (q (w 0xe7205cc3350226 0x68c28940bd9896 0x6b44ae8516835b 0x14c403c83ad0996) (w 0xfdc251845106fa 0x10642188ca3077e 0x3444438857f017a 0xcd4089833b0172)) (q (w 0x34440898871001e 0x1dc46dd878a8173 0x1da46dd8782817b 0x9062f385128227) (w 0x14c05c898b0179 0x10641d684cb0226 0x14c1df842d0862 0x2e419a83990726))) (q (q (w 0x24ec65c40bd8afe 0x135c223849519aa 0x25241bd8f2308ce 0x141405e846b000a) (w 0xcd4678806c8227 0x51447e406d9a52 0x262c036878b053f 0x128c2bf80b9066a)) (q (w 0xd9414f878086cb 0x15fc05c83350226 0x133c18541138946 0xdec7518f22853f) (w 0x44c14f80bd1292 0xe4e365811a86cb 0x57466a801d0121 0x31244d985231142)))) (q (q (q (w 0x10b42bf80b9066a 0x14b47fa43b38eae 0x14c04683928783 0x148c05d86168727) (w 0x312405c83930122 0xcd42bf842d1ade 0x1a7426683c10766 0x24605e83650eae)) (q (w 0x21c00e88a119a9 0x12e43c540bb866a 0xd943ab80bb0122 0x15fc05c8335053e) (w 0x11f426b40918226 0x2ec467899b0926 0x2e40368da70afe 0x266a05dc091036a))) (q (q (w 0x205205ecda701a2 0x1644305892f1d36 0x2f400780270a9e 0x2ec1ce82070926) (w 0x369c0da806d1026 0x15fc19a81130122 0x16b43ab84d6804f 0x34ec44f862f00f6)) (q (w 0x24115805119aa 0x15fc05c8335004e 0x112480d80ec804f 0x9c23084690c5e) (w 0x9e2bf80b9066a 0x1461d6841914b1 0x9c036c8e1001d 0x10941134091866a))))))))) (q (q (q (q (q (q (q (q (w 0x18bc39e405180a2 0x14404840bb912e 0x15fc01380bb066a 0x246120878280a3) (w 0x6b43b48f9d0f61 0x1a7405c83f70122 0x3c11384310946 0x1184470857f0176)) (q (w 0x1442238335004e 0x267c30781d8817b 0x89c021804f017a 0x9c47080bb001e) (w 0x1da2027c3350afe 0x24408d81410346 0xfdc251869d0172 0x111c11384610862))) (q (q (w 0x3c027839900a6 0x23842bf80bb00a2 0x1b32013c335004e 0xa0c31a404f809a) (w 0x24607b8cbe80a3 0xa3205dc98b0f45 0xf14156407580ea 0x3465c5823c817b)) (q (w 0x369c41780e3001d 0xd5c4dd84708227 0x5da0d6c4e10b92 0x19147814227993a) (w 0xa362eb82fe8483 0x129c0f88b4b0dfd 0x5440f98303096e 0xd9631c884f0cae)))) (q (q (q (w 0x364a1c9c4df0c21 0x18ec289812507aa 0xe6625d81258cb2 0x38aa1d9cd7d0a35) (w 0x1594579403b8076 0x106e2b988fe8783 0x3bb2212c4090c05 0x10c62e38651128e)) (q (w 0x1b5c30d87090f91 0x3bb221bca0d0cea 0x2222224cb5f041a 0x35c46bd44678baa) (w 0x317a234c4b30cb6 0x1c9a1e9c38d07a6 0x34c1d9446d89ee 0x10ac0b540d389ee))) (q (q (w 0xece26888c082d7 0x1e5a215c72b0f31 0x41bc14c4471962e 0x60415042998506) (w 0x226c477816288f3 0x2df223ec733162e 0x14f429d80150b2a 0x19945918666892b)) (q (w 0x2e0434b90588973 0x3345c58ab4899b 0x9fc0aa82cf0b4e 0x134651b82a682ab) (w 0x3b8c76482e119dd 0x24dc2e38cff146a 0x2d944c344d78c72 0x13a41ee44e18e2a))))) (q (q (q (q (w 0x1e3a1eec3d70ba6 0x11ec1574517897e 0x14f676c86de88f7 0x15362b58e430ad9) (w 0x1352045c3670115 0x1ba1d5c3a70756 0xa322b2c0ff0006 0x54c20383930e22)) (q (w 0x23b41b48c9282a7 0x2104397873d001e 0x271c003428d888a 0xa342228b1717c6) (w 0x4d43d640078f32 0x20e43bb800f0536 0x324a09acb170706 0x41c09480438086))) (q (q (w 0xd04003428d962e 0x1e641c1828d026a 0x4d60ed878e800f 0x1e1a0edc3c501a1) (w 0x121458189991b62 0xd242e18f448537 0x1e41b4800901fa 0x1ac41e4888a81fb)) (q (w 0x13b43c74349a0de 0x1e8c3e787968707 0x1e003879b004a 0x213c3f88e0b0ee5) (w 0x1d6c70587948727 0x37c14181e28793 0x2540ab8a22880f 0x8f44e6829d0612)))) (q (q (q (w 0x10443543098212 0x1362020c309020e 0x424435823d05d6 0x1e64020808500f2) (w 0x7742c48c088083 0x17e40728b170f72 0x8f40408129078a 0x7763cc837d0212)) (q (w 0x7720c3c29d030d 0x42416a41dd8082 0x12ec3e084708613 0x27541c944d9800e) (w 0xc1c19481570926 0xa341f084bb025a 0x194c2828839088a 0x55c5fc85128653))) (q (q (w 0xca43cb4393827e 0x7264b881c88653 0xf143ca8eb10f39 0x13641948109047a) (w 0x1c3cc804103ba 0x1ee4084829a8083 0x14143cc906f0e52 0x114402087a3000e)) (q (w 0xa6606f829883bb 0xf8214dc3c50479 0x1e5c146cb17051a 0x1043d1879920de) (w 0x144c207875a8653 0x77419443e1896a 0xba40c3886883bb 0xeb46d8892715ea)))))) (q (q (q (q (q (w 0x183435883490756 0x1e8c837828d03ba 0x1c28287990082 0x61e0e485128083) (w 0x21f40c088ab1811 0x40c0478585119a 0x72618487988207 0x25a440e86a50ffd)) (q (w 0x23342c081dd909e 0x12ec0e487990206 0x1c28280410342 0x1e5c62e879c851b) (w 0xa3427684bb0f2a 0x1e6428281a10206 0x1d92146c0070082 0x1e54289840b083e))) (q (q (w 0x68407881030f3a 0x23e40ab813f0a0a 0x3382078c1670f46 0x1e1c08e862b0c8e) (w 0xa041b543099126 0x7440bd82210c5a 0xc3c18484a301e2 0xa343d1906f11f2)) (q (w 0x72400385050f32 0x3a078c04104d6 0xf243d1428d8532 0x14140d08103051a) (w 0x1e64044808300ee 0x3c60788041000e 0x11e4007810718fd 0x1e5a081c29920de)))) (q (q (q (w 0xa3628281a1096a 0xc2623c854b19a1 0x22ac07e89990909 0x55c072811d001e) (w 0x41bc0d087c30612 0x55c0c340fd8532 0x141407e828d027e 0x3c083868e81fb)) (q (w 0xa6407e810301ca 0x1e8c1468e1281fb 0x1040e480f101fa 0x1afa003c0070f32) (w 0x55c75440418212 0x7ac51d830e81e3 0x27ac28740fd85d2 0x61e25d8c888207))) (q (q (w 0x16a20e4c017000d 0xa3625d865b0b36 0x37aa14cc4bb1b8d 0x1a174c4e907ae) (w 0x25ac3ff4309879a 0x1fec040884f0726 0x1c4ba820b051a 0x1ca483787a30976)) (q (w 0xa360038309002e 0xb5407b8a5f1b39 0x25a432c87a50c6e 0xb5625d827f109e) (w 0x1e8c003829d139a 0xc26394897520de 0x37ac37e80a70db9 0xa3400384510e0e))))) (q (q (q (q (w 0x20542e387be814f 0x2e43f383511346 0x59c16d880d10a6 0x93440780070e66) (w 0x204413f828d12ea 0x1ca483787a30612 0x418c3fb88148613 0x273483787a3144a)) (q (w 0x9fc394828d053a 0x203401589e10653 0xd440d08733108a 0xa344ba824d101e) (w 0x17e4040827f0e52 0xca2015c0070612 0x7c418c81bf032a 0x3a6c0348b930712))) (q (q (w 0x12bc17480a716ca 0x205442782290946 0xac29888531346 0x59c3c7880f06a2) (w 0x68483787a30e66 0x1ca41468975049a 0xc242fc808104fe 0x1e8c00382d5000e)) (q (w 0x25d414e89cd20de 0x1234378402b8e52 0x3c08f8e04814f 0x47e0158101020a) (w 0x1e5c70283cf08b9 0x273441986590946 0xac0038017053a 0x1ca483787a30c72)))) (q (q (q (w 0x56c08f81268343 0x6843ff411f8056 0x25d412680a7023e 0x9fc015815b002e) (w 0x1efa003c0070e52 0x1e3a015c5c706a2 0x724238407780ee 0x2b5c3314007800e)) (q (w 0x209c37c8828823f 0x38846368e0b139a 0x337c26d87f1055a 0x205471f8bcf19d2) (w 0x68608380f10ee6 0x3c0838ce91a91 0xbac6c08e18837f 0x388424d82ad05ba))) (q (q (w 0x33a466f84db0a02 0x56c0df81a119ca 0x3c083812b027e 0x75c3c741a19cf2) (w 0x7260838480837f 0x4fc07884db20d5 0x3c60e481070256 0x3c6078810710c9)) (q (w 0x41c73c88ab1925 0xf9430b40f181e2 0x2a742ee831114fe 0x22f41d641078ae6) (w 0x75e08486ba8393 0x111467884a116f1 0x99410441f186d2 0x9361ef8a128413))))))) (q (q (q (q (q (q (w 0x1d4a146c9551e55 0xc417f8671041e 0xb5608d81150606 0x7434f819f09a1) (w 0x60413f86f50b4e 0xbae3e787a285d3 0x1dd2184c1470eb5 0x35e43cd43298286)) (q (w 0x51c03e875a86d3 0x32040968101001e 0xc2203ec13f024e 0x1ed4426812b00e2) (w 0xca409f807d162e 0x4b64ee877c80fb 0xc262cf89531741 0x1e5a1c9ccb709d5))) (q (q (w 0x80416743ab836a 0xb1c46386b51116 0x914440878e8403 0xb743a883010f3e) (w 0x2544435823d032a 0x1e8c10087a500fa 0xba45c588808793 0xf3623589610f1e)) (q (w 0x8f40ca82dd0ea1 0xba43d28b8b10d6 0xf343cf80ab02aa 0x1e8c1e4879b00fa) (w 0x19f2055c7a30856 0x21ac35f86a117c2 0x45408d80f700a6 0x2d443ca842d036a)))) (q (q (q (w 0x44403e82f70402 0x1e843c7872b0f32 0x24a20aac7a30156 0x9c5838797087e) (w 0x4543ca805700be 0x4ec03e8b510236 0x5543cd872b0f1e 0x2ae3d180ab0f42)) (q (w 0x1d6a0aac0270f29 0xa240f543c996da 0xb3c25f80cd0a5e 0x113435f88810d3e) (w 0x229c174800f0216 0x1e8c39587990156 0x38bc44540ab84fe 0xa26463885b0e4e))) (q (q (w 0x3c0f88e830fcd 0xba62228ce508fe 0xf36216857f11a5 0x2bd444584fb1f61) (w 0xf7e35389a1118e 0x11da1f2c6451675 0x2bc408b440b80c2 0x1c5421e897f083f)) (q (w 0x32dc63c843f0636 0x10f66f8845508b2 0x117600b81510575 0x1dd2238c5850f1d) (w 0x13f404b4477800e 0x66e177819a812f 0x3e62177c6451ee9 0x11342db447984fe))))) (q (q (q (q (w 0x124e0038966891b 0x35224dc1b519ad 0x84422440d581ae 0x8462e7851481af) (w 0x6ba224c00708f9 0x18e40f941af9716 0xd5e1ab83dc83e7 0xca1eec5990e69)) (q (w 0x9743c740338a52 0x97e12f878e84bb 0x1e3a130c2610f1d 0x3343c7417d82fa) (w 0x946128878e819b 0x1e3a134c2690f1d 0x16043c7426b84d6 0x12862bb878e88fb))) (q (q (w 0x1e3a25fc5830f1d 0x15f43c744d18af6 0x9b6136878e89b3 0x1e3a12ac2550f1d) (w 0x2243c7425384a6 0x236046878e8113 0x1e3a047c08f0f1d 0x1fc3c740838106)) (q (w 0x1ce039878e80ff 0x1e3a03dc07b0f1d 0x67c3c741818302 0x69e0d3878e833f) (w 0x1e3a0bfc17f0f1d 0x21c3c74185830a 0x72e0e5878e810f 0x1e3a0d2c1a50f1d)))) (q (q (q (w 0x7443c741d383a6 0x7660ec878e83a3 0x6c20eac1d50f1d 0x6cc0c841b18366) (w 0x2560d980948323 0x7620d9c96f1d35 0x69c2b644ed84d6 0x152e0d2800e8a2b)) (q (w 0xb42090c1210269 0x9fc457456d85da 0x15ee0d382ac8aef 0x13322bec45b10ed) (w 0x3c143a644cd9f82 0xd4425481f70882 0x1cac3d141f79bc6 0x45c00982908953))) (q (q (w 0x69c26881d48b03 0x5fc0ea458384da 0x7e00f856883ab 0x32122b4c0830ad1) (w 0x10b45ef45858c4a 0xa9c0be89cc8b13 0x144416a459b837e 0x1a5a288c14305ab)) (q (w 0x194445245a98f52 0x18e425b84e50a0e 0x98412a81ea8b5b 0x67c10d82ac84ab) (w 0x23c238839a8437 0x16de0d38a248737 0x27341ba804d0df5 0xf406145c18a2a)))))) (q (q (q (q (q (w 0x12bc6c7403d818e 0x213c25785608b87 0x176607081268baf 0xf3a2f3c0831cd9) (w 0x182e0178077204a 0x3a2ecc1010bb1 0x176445f8f0f0c16 0xf3c007460b82b6)) (q (w 0x306c3d0460d9e1e 0x371443b460f9112 0x18e449b82711062 0x1a4c237840a8c23) (w 0x33ba205c6390452 0x102c31c89371b8a 0x1e543ba872b0f46 0x57413483148c2f))) (q (q (w 0x84c20689b90eb6 0x2d7c795865105ba 0x1c4444a87930c2e 0x139c708840b0f36) (w 0x18e43ba866d08d6 0x1e541f1872b0f46 0x18e449b85ee8817 0x185e2cc8e9a8bdf)) (q (w 0x17be13883e30bde 0xa542fd80190719 0x1b6c4bf86910cae 0x253c308438d926e) (w 0x17bc82e80fb071a 0x102c43f82710626 0x1dd43d187950c72 0x6ec2fa438d8e56)))) (q (q (q (w 0x18c4505440b88d6 0x3dc15682ab05ba 0x3a2f7c1a7206e 0x17642fdcf0f00ee) (w 0x184635685e78bce 0x2840f982df0bad 0x1e5c3cd86110f26 0x17bc708872b0f46)) (q (w 0xf8e1f1846b0cda 0x16c0e18353085d 0xb7c1228599043a 0x28432b81f3147a) (w 0x1cac3d187930c72 0x182c479879a843b 0x18e449b884f0946 0x87439587970f46))) (q (q (w 0x1e5400b838d07c6 0x3dc536421d8f3e 0xd444de855f0c1e 0x17e439587a30f2a) (w 0x87610e85c70aa2 0x31d21a9c18503a5 0x4241568e3d19d2 0xf8e0be81d0871b)) (q (w 0x283c09480e71195 0x3c2073c1090106 0x434156442f80ee 0x337c07a45d7834a) (w 0x3c3a07ac4451926 0x42407383f303fe 0x7fe3bf87f51196 0xdfa305c0890255))))) (q (q (q (q (w 0x10841ac437f9976 0x15d429685f107d2 0x228a1acc3671762 0x45c13d8e89006e) (w 0x1ac0b78adb1172 0xe408b43e99322 0xbb418a4035806a 0x1b6417806c8073)) (q (w 0x14bc143897316f1 0x2824240800f1926 0x2f3c19b832f1716 0xbcc0d84421888a) (w 0x349c14389c50552 0x2140478079001e 0x72203cc1090252 0x203204bc097186e))) (q (q (w 0x2bac0d841c994ee 0x12060b382da85e7 0x27922bacc1d0361 0x14ac0ca862d14ba) (w 0x3d22f8c2ed1a92 0x6c415340f58212 0x15dc632866f0ac6 0x158e58b800704fe)) (q (w 0x15de0b3822f03a1 0x302307c0831de5 0x7641ce8047078e 0x109c1d3847104da) (w 0x4140d28d4884db 0xe9e6398c92873b 0x128429681851309 0x4d425f81c8830b)))) (q (q (q (w 0xd2c49d88b504ba 0x120c2958195033e 0x42403c839d1a92 0x1f5c07381a08393) (w 0x2802073c44508a2 0x3421e3c4d906ce 0x108403640d185da 0x136c0ca8bdc80db)) (q (w 0xad62e38553056a 0x11140048d5501e1 0x24222842e81e3 0x7ac142859a8013) (w 0x6fc12e82510326 0x64e26c81a703b2 0x42402e81a711a9 0x764142825480bb))) (q (q (w 0x39c478744219cca 0xfae1f58e94884f 0x10be07281810541 0x11145e7811300d9) (w 0xe9e22283a680db 0x15a2021c03f0085 0x8840d84553834e 0xa1c08589c50552)) (q (w 0x166e32088128443 0xab415580a303b1 0xab40cf81ea8147 0x184655a88c7050a) (w 0x76231ac3831065 0x14aa31dc1a709a2 0x20c1f1452b850e 0xa1c480800f04ba)))))))) (q (q (q (q (q (q (q (w 0xe740d386310c66 0xf6423943e38b6e 0x1a6c1d243d988ea 0x11d66c785991d6a) (w 0x473f87010659 0x164c2cc84750e2a 0x15ac26c8a4688eb 0x17ac3168631038e)) (q (w 0xe740d381e503d2 0x71e17683e30b6e 0x23aa0f4c1010a55 0x6fa1f1c1a70942) (w 0x28bc0e9452b8146 0xb842334641854e 0x21fc778877888cf 0x14a44f8867510b2))) (q (q (w 0x5cc29d46478c72 0x72c44841738b42 0x69c3a58e328397 0x1adc1e582ab034a) (w 0x273437c85b30412 0x826084826b061e 0xa744ba819f08f1 0x1a7c1df85e08797)) (q (w 0x19142d883e50cc6 0xeb42f2892e877f 0x11e64d083bf0d3e 0x132c29dc3710fa5) (w 0x11e46e1885f0946 0x308c29d44cb8ebe 0x217c25184cb075a 0x1d7c23c8dc31342)))) (q (q (q (w 0x5bc25a89428997 0xbb42eb453b8f3a 0x175e49783ac8b43 0x18b414e80cd02f5) (w 0x178c27e868117ae 0x66e376819a853b 0x3c4ed83eb1c61 0xfae03b80830ad2)) (q (w 0x2a5445a81cb0411 0x3f420e5c109033e 0x74431689cd060e 0xfac0e582ab1d22) (w 0x11462d810906fa 0x363442541cb84d6 0x2624177900f09f6 0x4044807811e8413))) (q (q (w 0x15a610484450c8a 0xd1228cc4ff0a31 0x9542a38ce71bae 0x227462b82bd0c52) (w 0x2b4a15ec47d0b56 0x943e9434589ea 0x19266f78f148bc3 0x186227fc4f709fe)) (q (w 0x16be23e85af04c2 0x198627b85db1a65 0x162c1c5855703ed 0x14a41a8844f184a) (w 0x2e7c498821883ef 0xbec1d642198bba 0x5741fa42fb924e 0x62c19f8aa687eb))))) (q (q (q (q (w 0x18c17d418b8b76 0x1a1c1f6866080c7 0xbee27b84450372 0x236c306833d0759) (w 0xc8c176815b03d2 0xf6c06c83ac867b 0x43c115832481b3 0xab4316828713be)) (q (w 0x36419e81a70b6e 0x25b41d640d985da 0x1482087c15b11ca 0x185219fc4c709e6) (w 0x1b9a227c4290b6a 0x62c007810d009e 0x1c842da86191a5a 0x277c246862b0c5a))) (q (q (w 0x33341d6842909ee 0xc920c5c32305da 0x179a191c28701da 0x3f8c64c432582b6) (w 0x10a641586250882 0xc3c16780cd1399 0xa9a187c26b0796 0x39b41428053175e)) (q (w 0xc54306822f1772 0x35f2246c15b0bb2 0x1d3c291851f098e 0x18b448744c78f6e) (w 0x2a44ef868706ce 0x1a0a28fc4f705da 0x13cc1d688870c56 0x1522279cccd0d0e)))) (q (q (q (w 0x3a290c5b902fe 0x152a291c0770106 0x148a051c0a302fa 0x334167458b850e) (w 0x40406f81628b6b 0x9fc37485fa8b73 0x21ac072854a8b77 0x78a2a5c5b902c6)) (q (w 0x47400785d98302 0x16e42dd854b020a 0x22b417f411d84fe 0x69403981d08b77) (w 0x1dd422e87948bcf 0x21aa22ec7930f2e 0x16d2086c1a5021a 0x34bc3c942cd859a))) (q (q (w 0x18440f28fbb05ba 0x16d615b879b0212 0x16d43cb8dd30f45 0x145c25c45b58f36) (w 0x47225cc6b5059a 0x4242a5411d8b6a 0x47422e879a8a97 0x117632284b8823b)) (q (w 0x4963d184b30249 0x1e4c22e879700fa 0x16d63e788128973 0x47422e84b90fea) (w 0x33e461e847e823b 0x12e634286870c56 0x49435386b50511 0x1e5c0a5811d1df2)))))) (q (q (q (q (q (w 0x26b208ec79b0f26 0x4ac154812585ba 0x13dc63481090c66 0x1e64144c7cb0a46) (w 0x1e8a2fdc11d002e 0x2642d1442b8856 0x1f7c27b89931e2a 0x393408e85fb082e)) (q (w 0x168e0d482c68133 0xbfa2fdc5110f15 0x17ec16382dd0652 0x1e02306c11d0132) (w 0x26400b860d0a22 0x1d0463c899c8133 0x5dc36086c90dba 0xa5425e81f50c46))) (q (q (w 0x2574111895b051e 0x183675d8b990f22 0xfec11b85d10c0d 0x5dc36086dd0d2a) (w 0x3714111829503ea 0x2e6440f89630f8e 0x26604c87910c1a 0x13dc1b884a31e29)) (q (w 0x24dc63c8226846f 0xa3c14a861f0c46 0x22343e387911732 0x1f6c3ee82370fbe) (w 0x26608e8099082e 0x5c3f282890fa1 0x89c67e877c844f 0x1fbc16382dd0fa2)))) (q (q (q (w 0x26472680170fca 0x11743c54099823a 0x89c2d187a2844f 0x26408e842b0a96) (w 0x145c3ce40998f9e 0x1e5c04c8792844f 0x1a2c02c841e8133 0x188c13d81770d82)) (q (w 0x1dd475d828f052a 0x1c840f687910512 0x3ffc78a42378f3e 0x47411b8098883f) (w 0x8de00b87990f2a 0x26842d98def0cd5 0x7ac15f88d688bb 0xecc22e85e5075a))) (q (q (w 0x117616387391342 0x26408e846d0f45 0x1e5c2e587cf046e 0x47627b841e8133) (w 0x1e4a10ac2151c55 0x89474840998132 0x40446e782ed0be6 0x1a11bc0990f46)) (q (w 0x8de04c82371c9a 0x1e8c5a7814518f5 0x8dc04c879b0eea 0x12cc21e81ce883f) (w 0x1dd43cd87950f42 0x73e20f82370f3e 0x4d211bcdc30ad9 0x1e2a20fc6110146))))) (q (q (q (q (w 0x8dc3d1443d846e 0x73e04c81cf0f9e 0x19b459082c70f45 0x2640e787cf046f) (w 0x73e726843c8133 0x1e5a21ecdc308b9 0x2663cb85cb0132 0xa24236cef90f35)) (q (w 0x264c15180d28a97 0xcac127817681a7 0x2bcc25e81f50a6e 0x25741118791052a) (w 0x34c1be87a303eb 0x93e4d08dee81a7 0x17ea151ce4d0f15 0x330c127837d03ea))) (q (q (w 0x11b42a580d309ee 0x34e3cb87930132 0x7d66e28c410445 0x34e3cb80d30b95) (w 0x371414785971611 0x169c0cf869e8a97 0x2ad44638b8b054e 0x34c2b6c27f059a)) (q (w 0x112a069c7cf0f46 0x32dc431444b84fe 0x172a2cbc51307aa 0x742069c79701a6) (w 0x762152c2a5145e 0x3eec3418251044a 0xeb22d1c64519b2 0x16ce4c4892707ca)))) (q (q (q (w 0x1844051825d0241 0x7a408489f700f2 0x2340b04079811e 0x12fc03c87370b46) (w 0x16445ad87a280f3 0x59c22c83190a9e 0x204a051c9eb1286 0x12fc03c80a31c9a)) (q (w 0x203a03cc09901a6 0x17cc6e781030392 0x337c0cf813f09b6 0x3a4408489f7123e) (w 0xbb404c808f1c7a 0x355c53040a381a6 0x206a081c2ed1f76 0x1dd40818e4d0596))) (q (q (w 0x34c03c80a30f36 0x2a41b0851e80f3 0x172c069809900f2 0x28e83785b280f3) (w 0x1e8c11388431cb1 0xf2c2b685b513d6 0x2a606980790f42 0x2a42b682b90a3d)) (q (w 0x1e606980790132 0x172a054c3cb0a2d 0x45203cc79700f2 0x2b52081c28f158a) (w 0x42420f4121828a 0x11c40e7808f03d2 0x1e404c85cb04d6 0xc5409f810301a6))))))) (q (q (q (q (q (w 0x34c03c826b05da 0x17e404041038f2e 0x34c03c810306fa 0x154c29540798132) (w 0x14b42aa81a70212 0x69c81c40998942 0x2404319847a81a7 0x3f2c2968521118e)) (q (w 0x40e0d384a111d6 0x5863ce85670f45 0x40c25083c10f45 0x3aec3c2410380f2) (w 0x42474241c98512 0x73c0e4877c839f 0x40c81c81a709ee 0x1e4c2368079034e))) (q (q (w 0x28b4026852a8207 0x14b425088eb0a9a 0x73e03c81c9834e 0x1f940e78ebb1005) (w 0x25a081c0170206 0x25e1b384d9011e 0x1dd44a880e9055d 0x69c28a863106d2)) (q (w 0x1e4c04b836709b2 0x25e2e580790206 0x1d2422683bd001d 0x27641b3808b1482) (w 0x1e408184d90f32 0x222a045c097002e 0x25e2ee8f811302 0xbc429182550c75)))) (q (q (q (w 0x20f471282a70202 0x3a62ee84d1034e 0x18a410c82731e7d 0x40e24f84f71992) (w 0x3d1c3a78261089d 0x69c2b586290d02 0x3f20e7c4d10bba 0xa143d18f8d04b2)) (q (w 0x22c03c85b70c5a 0x12844d28b5a81fb 0x9740be81d2844f 0x89c41e85eb1202) (w 0x27148318631001e 0xbb40d385b70b42 0x1e6c07e808b00f2 0xf9427d84d481fb))) (q (q (w 0x89e7c682ef2026 0x9ce2db86310a29 0x418c31882591201 0xbb40d385b71536) (w 0x3f607e85ca84b3 0xab4139804d0a99 0x16dc31881a705da 0x18dc26d8cc8809b)) (q (w 0x1e8c25986550a1a 0x184c5b483f70b22 0x1774268879b173e 0x22c03c80fd04d6) (w 0x16dc31689de81fb 0x22c07e85cb04e7 0x15b43d1407980f2 0x175a03cc7cf00f2))))) (q (q (q (q (w 0x3a045c9a1077e 0x1e1207ec07b010e 0x22c3d1428991ee 0x1e603c85ca8117) (w 0x1e5a15cc4f70c91 0x3a440e3407980f2 0x6c21dec2ed034e 0x13c34482af044a)) (q (w 0x13c7698792809f 0x31a4084862b0c66 0x1e423684f71b2a 0xc02031c46d00c6) (w 0x1e8c16382dd0652 0x11b43c98079048a 0x152c76841b180c6 0x6c43c9866d147a))) (q (q (w 0x8dc23641b180f2 0x1df421a8758844b 0x8de48481170f0a 0xf060ae8af91861) (w 0x35f44c68b270a35 0x17146c583c1046e 0x4434380f71716 0x13dc4ef82ed0c9a)) (q (w 0x89474c846d124e 0x1e8403c80630362 0x264a008c5cb0f3e 0x18f40db40638cf6) (w 0x6de1b48c6c8363 0x1e8c23684ff0021 0x4600b87991c9a 0x9fc03e81091131)))) (w 0x1e4c0088079048a 0x112c011000e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,16980287575),(3,12953264180),(4,7933059324528877953064),(8,1148549860602585141),(11,712789),(13,123708548587632),(15,968365190423847046),(18,16980385985),(19,132506520821961),(20,15504023604),(21,4686036006804967317577),(22,69219341984059481622904965),(25,463926289104052231),(26,4764934151),(28,140200685994144),(29,2619698892536864374823),(30,7674638256168252833927),(32,118209245290548),(33,118211795296391),(34,1144053406525947976),(35,13825794191),(36,5172608729973948614067076291772548),(38,77077581330131986209579048),(39,5172633488472244526774694624542761),(40,1126024165750628404),(45,314474553079705560948094083081),(46,1040449724912705576),(49,77078356133924276428005536),(51,4899151889),(54,118211795820596),(57,79723788034088),(58,932355636938809479),(59,84121834545192),(60,17114497064),(61,110510113611816),(62,4362502177),(63,79723788017704),(64,106110388863028),(65,84121834528808),(67,110510113595432),(68,84122371432488),(69,9408924975958380740660),(70,110510650499112),(71,110511187370024),(72,10134233113),(73,1148550411701772481),(74,7379346223155702169641),(75,1148557009375527143),(76,1040457422433624104),(80,572025878998425662),(81,631425893449107674697244876852),(82,15033565217),(83,1148544361769992244),(84,125907033817128),(85,68174083424281),(86,132504104468532),(87,38388006882156456922431532),(88,16040190086),(91,1013428127551528985),(92,125908377215129),(93,16912228405),(94,1031430428681224244),(95,127008022872199),(98,53332622876737),(100,8993669139),(102,95118829191208),(104,1148536115432554548),(105,1040367251607584793),(106,1017933926738600083),(107,69825900978223),(108,77077544409621690799530024),(109,8892375595753301155976),(110,123708011053128),(111,84122639949876),(113,117107988783156),(114,84122639835188),(115,554662125221656750389438447656),(116,1148550411634024488),(117,117107988668468),(118,684629066775560245),(119,140200283308198),(120,968391030826279047),(121,954845044417790005),(122,8486470664937690087577),(126,110510717607976),(129,9408924972660920426711),(131,77077913371533560258298049),(134,118206560108584),(135,77077913344503165864124569),(137,8449577176790337634356),(142,1148557009375469783),(143,76473782543651419736154322),(144,62128917159961),(146,12819112001),(150,7379382232158222712856),(151,88255274419400942658322436),(152,549710364953505967436479070233),(153,38387564173826530413649952),(154,1044931881580167208),(155,959377231817392261),(157,8412152194057900466201),(166,79169199546393),(169,4686035998007196393489),(170,132506520821832),(176,138553766846517),(177,105563183808564),(181,8302034753246612103313),(185,563005485335617581),(189,103366039732276),(190,95118829854760),(191,125905692565544),(192,90718635196456),(193,1031441424602669108),(194,1040457422299242536),(195,88519075438686),(196,14647106630235101274130),(197,5172611205551648142457281300529193),(198,125905155432500),(199,4686036006255144214590),(200,1026915284114505769),(201,69823878703372083495608360),(205,9408974517202073280565),(207,11745419304),(208,64987622063123753298100356),(209,9664471073),(210,11208286248),(211,15503515688),(212,12818325529),(214,508963389251969103),(215,127008022610052),(216,68725986992187),(217,4686035973815725793288),(218,123709488275657),(219,67705454217577732002881601),(220,122060220833990),(221,1139537709519003701),(223,1044926384022028328),(226,216195324518277127),(227,9408879926766491344936),(228,9408879935014238224424),(229,42208120912557423272603991552304218152),(230,9371954913972309246102),(231,1148550411634614312),(232,792724804889280552),(233,1044931881714614312),(234,70126146939162904421793832),(235,1148536114023440436),(236,1044931881714384936),(237,1031442525120921652),(238,9371972926721148035164),(241,97867541938228),(243,1013428127350202518),(244,140200685805715),(247,562985691106353184),(248,9335052418626105188551),(249,69827377504303),(250,37783064384031420385181740),(251,311998672964313385240023867417),(253,62128917282833),(255,4665486587137224480622652510502936),(256,1148557008301645876),(259,1135030266232520913),(260,9408979014206107590849),(264,38388006967750691788636218),(266,4095438417333848432646),(268,9408970013605063614672),(269,97318524338216),(270,900789752046477365),(272,1035946121661300777),(273,8389492789),(274,77077876405978468858077269),(275,631425893117061775022066663617),(276,572025877320769606),(277,83572884037685),(278,68916594038346598693904425),(286,12751913012),(288,140204712886463),(291,572019281593229374),(292,1026899887461793857),(294,33854018585813373099032620),(295,9408979020803848511703),(296,106114751782952),(297,97318524297256),(298,132503634845736),(299,567514580172357676),(300,1148557008704118824),(302,106114751766568),(303,97318390079528),(304,132503030833192),(307,132503634845841),(308,106114751537192),(309,132504104607784),(310,8892253991962265321512),(311,8892402629996791210129),(312,69827377741871),(313,9408879932815282020392),(314,9372026958920956649616),(318,1085497268072390852),(319,1466420),(320,12550823988),(321,12013690932),(324,8412399913481976643608),(325,55531041890309),(326,4686031508153813434415),(329,1044958823038181577),(331,62126769381401),(332,572025878663061536),(333,125907034619956),(334,77077913299463870181965864),(335,1139532216122646624),(336,103365100077108),(337,1134990674685763608),(338,7047507506656709771304),(345,31133160660868771382616068),(346,968356391780491367),(347,1753300),(348,1148557008301646030),(349,387349703685308441),(350,626470506108656417142373679144),(352,1013428127350202515),(353,37783101264014815430705177),(354,3542202753600629358668),(355,1148557008301646014),(356,139100906020916),(357,55531847458841),(358,139099831173160),(359,12617809972),(360,1085493966987051196),(361,87971199090833),(362,35737684934681),(363,69823350833199),(365,68727060865060),(370,69521536631058227958800521),(371,16980295893),(372,76472749413385050012778568),(373,2064469),(375,1148557008570138817),(377,8486502191232848289833),(381,77077507516134644235436222),(386,16949137663681615527916615584366788612),(388,563017030543646797),(389,139103255052384),(391,132504103583784),(392,77077913371533560258347208),(393,51682885181459),(398,10133643272),(401,7859236311740372254773),(402,1013427027099983912),(403,46732801024005),(404,10201079841),(409,10256777028295567933446),(412,76473081517822177854128181),(413,959382182505422900),(414,1148541614333370521),(415,9408852907918848819360),(417,68725987065873),(418,1085491220020125903),(420,1148557006959288372),(425,8560320671284064198696),(427,572025879065714767),(428,76775645023141755612635282),(431,98531217821736868141146180),(433,572025879736918101),(434,572025878662881305),(436,123155503390753),(437,9335178533707510562868),(439,1013428127551135879),(440,6174711861),(443,1035942826683719814),(444,77076031227103613777657878),(447,990909030103982214),(448,4362412049),(449,125905154768936),(454,1035946125218529433),(455,1148550411030372404),(456,3394583758416938008601),(457,12913153249393488076878),(459,139652339761278),(460,68725986828320),(461,8892267502764704342056),(462,1148524018120319016),(466,224306412503116),(467,8486470664937689759878),(468,8892375605649576943782),(469,123709488177236),(472,1040449725517078660),(473,1139543211977056444),(475,33853944789817235360546820),(478,1148544911525748776),(479,1148557009375305780),(481,70126110248358183530209478),(482,125907034955828),(483,8523364153085175857192),(484,79167588925465),(485,106115556081704),(486,9335137999664482885833),(487,12751806599),(488,15101075580),(489,3726625152293264719880),(491,69827377635407),(492,47834259382294),(493,1148544913673674942),(494,802222928558244474498472001585),(495,9408979020803177152564),(496,648580475258576928),(497,127008962560040),(500,3726571094802138734617),(501,8486470657787709956136),(503,126457260597391),(505,118208238657671),(506,1148541612990799924),(508,4686022487208381456452),(512,53331481927712),(515,90170222338100),(517,1139494275454263349),(520,118207835963539),(521,831929559901807477600748306448),(522,572019282331172911),(523,117661972824128),(525,9408924972111030395086),(528,72846340889396798626529320),(529,7315300397),(530,508967238280945737),(531,117108727029896),(532,2089320948200522316165638569402393),(533,1753212),(535,846760851511083048),(536,572019281995890735),(538,1031386441974095889),(539,2576138397605417973879515526840364),(541,76775645027646455489609894),(542,9408979020803848462529),(548,120960574496820),(549,1139534965237276724),(551,8892402623948134940845),(553,9408924972110761762992),(557,69827377405997),(558,9408979020803848462524),(559,53330676531248),(562,16912474209),(563,572025879065534511),(564,563005485268770869),(566,15033081909),(568,132506789158952),(570,1393950400650569285392232411904550659040813074),(571,12952436760),(572,9408979020803177160756),(574,132506789388328),(576,90718098825317),(582,72846082625987413328207913),(585,118207768854580),(586,2292162378722356362563332591394822),(587,8449599697538193727694),(588,37480722248663321169739820),(589,626470506219336878835113705648),(591,1148550411634614491),(592,128108608659496),(594,38388006891177951707627582),(596,1015895),(600,37936372719621),(604,9408875427566387265726),(607,128108474212392),(611,1148541614333436064),(612,9335065932723656401095),(613,9408979020804116897856),(614,38386604798989819674042386),(616,132506789404712),(619,4686036006804967317569),(620,128108608430120),(622,38387933104204405648506956),(624,18611220419660878860834362446597111824),(630,8892375584755567099944),(631,1139543211641364532),(633,77077913403056558559535294),(639,1148557008704381143),(641,16913268863),(648,4362510361),(650,1044962122311188520),(651,125906698272808),(652,9408979015305619218625),(657,84122438541352),(658,30226466282644251840389124),(659,508967237811183693),(661,1044926383082504232),(665,4501496501875354517541),(666,55531981676597),(669,1026874047059107881),(670,1819522976182550572),(671,563017029201076269),(672,302088200883787143912926838834),(674,13429734148748914237484),(678,631419546256495281921452195974),(681,8523364120095532040232),(682,1044962122311327879),(683,56630687965263),(688,38388006967739144835907630),(689,9298194958172165668905),(690,5639163528150468691660254579073030),(691,68727060865077),(692,9408979020253421543617),(695,8523364150336397279385),(698,69521425950594337068081193),(699,747672308222853157),(701,127006344921128),(702,38388006747047918345560110),(704,238718269719232517),(705,8892371065211611840552),(706,30226281761146573642842116),(708,72846340961486832418758792),(709,98416559464488),(710,802222928558244474498941788230),(711,72544330867513709645332678),(715,311990209856337236487303692320),(717,123153624596567),(718,97868145918004),(723,103366039478324),(724,1824008432324231172),(726,2576175538829316989266697464004652),(727,1085493418237730856),(731,1148544911525953576),(732,105563385126964),(733,97866601734176),(734,572013783632502857),(735,1040457422434017446),(736,4706091024657542326584349107257384),(737,37783101318061311977275438),(741,1753173),(748,801722106458308648),(749,1148541614467727495),(751,1139543211977195725),(752,1139534415010627648),(755,792723704102576168),(759,1040401339219894312),(760,1148524017918730341),(762,139103657705574),(765,1134990677303107637),(766,3542202751401538994252),(767,16979255380),(773,720660063086321704),(775,959350843336859688),(776,140199276494888),(779,69827377897549),(794,125904013918248),(797,1085494515601571880),(800,8560140528398481260584),(801,17593863954439),(803,314474552710833739215743172652),(807,69827377619015),(808,572024230469304367),(814,56629546967087),(815,4685981958108189401125),(816,77077507516134644034158792),(820,97926681115942210632744964),(831,1031442526463230085),(837,213856219611140),(838,53332622876704),(840,218254266122244),(841,4612235519709502054408),(842,213858904293420),(843,222652312633348),(844,3318039),(846,1031448024424554697),(847,139100905914420),(849,3350793),(851,1148557009375043636),(852,140192027934743),(853,3318029),(855,3186967),(857,3252503),(860,3350807),(862,139648044269620),(863,11745280052),(865,3219749),(866,3252517),(868,3350821),(871,3252519),(872,139103322202327),(874,463922444504735797),(875,216057927548972),(876,1787960941393371154),(877,217707194990636),(878,213861052039244),(879,222105241501740),(880,224854020571180),(881,279807697290302658488111005712),(885,360328107062009881),(887,12885696545),(891,69827377356839),(896,3252549),(897,3318085),(898,139101174136884),(901,3252551),(902,3318087),(904,222657145061452),(905,218259904036963),(906,217709342736460),(907,224307217989731),(908,139101174267956),(909,140202699579596),(910,106114818867350),(911,1139543212379906212),(913,3318097),(915,1148557009375445044),(917,2072663),(918,3318111),(921,117108995465268),(929,3800421132488487018521),(930,117107988676660),(931,125347882672165),(933,8486470664937689784454),(935,140202833862860),(938,238716071971201030),(942,70126220946838673094656133),(943,1148557009375502524),(968,5704687621),(979,123325043930958643830816800),(980,6174711827),(981,1013430326977044532),(982,968358592548855860),(985,9335065929424986906676),(986,84122639843380),(988,109411675840564),(990,968384431541919879),(994,123705863905296),(998,1148541614467752086),(999,1024085),(1036,1085491219684565152),(1046,1148540514956067020),(1047,968391031362986036),(1048,69827377741886),(1050,14832082995),(1051,69825297276990),(1052,990910129816936500),(1053,463922444504735766),(1055,572025879736918108),(1059,563009333156831302),(1060,4169401060405856100425),(1063,8523849820),(1064,1013428127551529110),(1065,125904350126132),(1066,69827377799213),(1067,572025878663061551),(1070,905329638242435217),(1071,1148557009375502556),(1072,869299193499558033),(1073,4649007398023202455628),(1075,572025879736737840),(1077,11141300276),(1078,689133215487361088),(1079,1148555360108077246),(1081,82467734593568),(1082,4612122914325856264217),(1083,288265014660677676),(1084,1148550411231813792),(1085,8265010621122144370740),(1087,69827377872990),(1089,140200685658164),(1090,6510256196),(1092,69827377872958),(1095,68726255427657),(1096,9372031484513433788581),(1101,120960574595205),(1106,3320765255823988736044),(1108,117110606028852),(1109,968384434159108228),(1110,11946606655),(1112,120960709206164),(1113,76472675522813320703950901),(1114,106114550431894),(1115,572019282331312175),(1117,864796144500572213),(1121,12013584516),(1122,1139543211641258036),(1123,17114325164),(1124,1040455223410835663),(1127,684630166488514613),(1128,69825498669118),(1130,14161330326),(1133,1148541613930717344),(1134,572019281996005438),(1135,1013427027972497541),(1136,117111142899764),(1137,9371846778641910595609),(1138,1085491219550281888),(1140,564565040962561198814057758773),(1143,10268893316),(1144,116009483796532),(1145,8523849825),(1146,6778429481),(1149,11879587905),(1152,1148542163887702188),(1153,21103969142100037119945102567420575788),(1154,9408979020803647135957),(1156,900803498021822473),(1157,8892402627797298299056),(1158,68727060791341),(1160,178676679950412),(1161,1148536116775346377),(1162,572010484829143110),(1164,38386973846481628467568681),(1165,55531042119757),(1166,463909248888594464),(1168,454892702644117542),(1169,123709756727446),(1170,69827377856604),(1171,1148549861811642583),(1172,6510256210),(1173,8412616123095850721344),(1174,4169401060404647960601),(1177,64987622054120955110260871),(1178,125352849416305),(1179,68727664943149),(1180,3557171245),(1181,98417364869254),(1182,9335137992516717682876),(1183,563003285440143392),(1184,8255144021),(1185,50583239565348),(1186,16980385856),(1188,138553499295951),(1189,328801260268757017),(1190,16979329088),(1192,10133700633),(1194,572025328839942191),(1195,9335083949321189236886),(1196,127008023158919),(1197,1007669),(1198,8389361717),(1199,508960089106333764),(1202,8560329705974398075012),(1205,1148550409083945012),(1210,106115557081140),(1211,69825297104947),(1212,68725987065881),(1213,8560329672983143260247),(1214,122606351818844),(1215,1787969185918369801),(1217,110016861775403971802210345),(1221,8389402677),(1223,109953914503193),(1224,3726571094801937383449),(1226,137454121820307),(1228,139653010940109),(1229,122060220833942),(1232,1148557009375387855),(1235,123701434228769),(1237,4362469401),(1239,1040449725516685447),(1244,328789163828887577),(1248,954846694020915332),(1250,14429765779),(1252,8389304402),(1253,139650863194285),(1254,12953575596),(1256,572019281391935567),(1257,14295203927),(1259,1013431426824708302),(1260,1040455223679312073),(1261,14430027923),(1265,1085491220019675281),(1266,60480052568102),(1267,8389607509),(1268,8523849813),(1269,138552692973661),(1270,13356122247),(1271,1144046262788087982),(1272,38387490413869084560539692),(1273,463922444504735782),(1274,21104030036376312445122396702735024172),(1275,118210990178457),(1276,91819959591047),(1279,67627347927110),(1282,1148555906574876724),(1283,1144046262788145343),(1284,1040449725718405317),(1287,87971199107205),(1294,10134659209),(1295,131400163344478),(1296,14832099453),(1297,106115489857681),(1298,140200686010534),(1300,1148548761762906278),(1301,463918595878494230),(1303,12819341489),(1305,122604070346814),(1306,572025879736934494),(1310,563012079385419817),(1312,1148541614467629206),(1313,1085494519158849702),(1317,4612194980715517452305),(1319,33853944663714794848952324),(1321,495452589698654246),(1325,532374972646880869498979876889),(1331,549493036447866899),(1333,1148541614467727510),(1337,936859236566548615),(1348,307043285955912527111399260236),(1352,1139534415078768788),(1354,139101174472878),(1360,127006546428054),(1361,1148550411030347948),(1365,9298185943824139460677),(1372,117108257235078),(1374,32946549349750620708782124),(1375,250093509938992619872183500836),(1386,62128917159968),(1389,55528894382121),(1394,563012082606710825),(1400,56631425687559),(1401,5704810549),(1402,140204712902846),(1405,1837530776884428881),(1409,138003139313814),(1411,387322213545590788),(1412,567488191557648428),(1413,62126769381408),(1414,69827377897573),(1415,37480722248671019093557292),(1418,53332421550148),(1419,117108257234996),(1420,69825498669088),(1421,572010485097603104),(1423,1085493418036633764),(1424,12953575550),(1426,105559626096665),(1431,68727664844845),(1441,3726625152843020312601),(1443,53332018855968),(1444,8389492833),(1445,69823350923296),(1446,328785314934104086),(1447,140204712902849),(1448,40134926139417),(1450,108312969494662),(1451,8389361723),(1455,69827176046639),(1457,72846488431829686724542526),(1458,33853465129440271045066768),(1459,3557138473),(1461,33853243727977340482420752),(1462,22542136057873),(1465,68726255132717),(1466,1040453574143418569),(1467,563000535318634528),(1468,981902929958609095),(1472,22542136057861),(1477,14429642884),(1479,56631627227183),(1480,68726255427661),(1481,33853944789827131569438764),(1482,59380540940324),(1486,454889953395154949),(1489,1062975420302393508),(1493,96114288681857373589422126),(1494,1148550411634589886),(1498,990910129817288852),(1499,1040449725718405270),(1501,4630945797),(1504,1085495067505197165),(1505,563003286044188704),(1507,1819489987478298665),(1508,571992889958408224),(1511,118211594494087),(1514,563005484866117705),(1519,8560329699926614810760),(1523,1139543212245352635),(1528,1824027674583752780),(1529,1783495277937418316),(1530,563012082606932016),(1536,486444291670548557),(1539,1040453574143320214),(1541,8892375589155761168519),(1549,126452360945775),(1552,77078319244940828349309135),(1553,1148557009375371469),(1558,56631426162767),(1565,77077212210553992518533158),(1567,123709890928846),(1568,33853944789819433645621292),(1569,11140587543),(1574,434195),(1576,9335178524913900683425),(1581,139104395731104),(1582,55531511914569),(1588,122060220809369),(1590,508960090515644448),(1591,118210788901017),(1596,508963389319012425),(1607,508960090515800137),(1609,118211795796118),(1611,1842020078028251140),(1615,1031445275377049801),(1616,140202632167596),(1617,1031445275242807497),(1618,508946894630887441),(1627,6376087637),(1629,120960574963845),(1631,6509764630),(1633,1085491220154384585),(1636,1148555360108077278),(1638,1148550411231813822),(1645,8707908163812835532964),(1646,9335178527112722751676),(1647,118211594543254),(1649,117112082899092),(1650,122060220809351),(1655,38386900045993434027507756),(1656,1139528917520589001),(1657,508960090515251217),(1663,572025879736934462),(1670,8892362091551219982469),(1676,40136536825881),(1682,508967236401635369),(1683,1040449724912705683),(1685,900782054391398432),(1687,6510092350),(1692,120410952876127),(1695,8892375602350102446216),(1700,140200685912214),(1705,108312164221061),(1707,1466421),(1711,463926291520200745),(1713,3557105669),(1717,1144046262788145329),(1722,9298194932881452474438),(1725,68725986992196),(1726,123709689569481),(1731,122060220711065),(1740,4362280982),(1746,131407545245776),(1751,140200484135007),(1753,1004372544080191591),(1757,1677860872),(1761,1148557009375207613),(1762,483381),(1768,53330676416537),(1769,68725986992181),(1771,9335137996365679403184),(1772,1085491220153835665),(1773,1139534415213011092),(1774,55528894382085),(1776,47833453633555),(1777,463918595274121235),(1779,495452590436966473),(1783,139103322218702),(1790,4649011904371877331020),(1797,68725986893841),(1800,139652338819167),(1803,1080917243191697440),(1806,123709689569425),(1808,1144037465621504206),(1823,122060220833945),(1824,572024230469533775),(1830,8389304373),(1834,990909029500002437),(1837,572025878663061566),(1838,963883583378350217),(1840,454892702644117512),(1842,118209446723737),(1844,29017540449518823783596048),(1845,109413353537668),(1850,589329282504707858800415850583),(1852,968391028141875336),(1853,118208238657672),(1856,1139534415213011140),(1857,1139534415213011077),(1862,30225285519868054475153412),(1863,68726725238869),(1864,118210252030105),(1865,328789163828871193),(1869,8523849836),(1870,38387564173822132165812249),(1873,1351733),(1875,34156176249234388490338350),(1880,563005485268770889),(1881,549493033964593171),(1882,3959857188),(1883,572024229798355023),(1885,55531042054197),(1892,69826370871355),(1893,40134926082070),(1894,360328106927792153),(1895,283753167957860360),(1896,62126769553449),(1898,68726725271643),(1900,8389492795),(1902,62129789599789),(1903,53330676531225),(1904,37782363340203724858834988),(1905,563017031214809165),(1910,67627347927078),(1912,56631426015279),(1915,905332389907071057),(1916,6510256181),(1917,47831507476487),(1919,62128782958640),(1925,572025877991931983),(1932,10847144905045612494854),(1935,13429788191944442880044),(1936,9408924975959522279615),(1937,1040457422299799716),(1939,35737148137504),(1941,572024230469156911),(1942,69825632911422),(1946,9335137994716411928752),(1947,1837530776884461600),(1948,508958989997170729),(1949,30226134187202777844858884),(1950,572019281995980887),(1953,132506252427473),(1955,140204511707308),(1960,272377942098461808596523040772),(1961,140199678443543),(1980,53329065615377),(1982,29140145479686),(1995,1044962122512343215),(1996,106114818867366),(1998,2751668241),(2002,10804731926),(2012,6510092336),(2014,2515298598248603998723620597235756),(2016,391835709717291015),(2021,1148545463832322223),(2023,328789163828887559),(2026,40134322102289),(2027,40136536694801),(2033,29140413915141),(2043,15235268758),(2048,3557064723),(2050,10201341985),(2055,139103053717710),(2063,1736791),(2065,139102919499972),(2067,88859811116179601865359365),(2069,62127776047141),(2077,1819524076029878304),(2090,88512363937800),(2097,14161526950),(2103,139101174472756),(2109,53331213230105),(2114,15301255209),(2137,12818587713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8de03c814b1615 0x89411b82970f05 0x28c3c9423780f2 0x8943ba846b0276) (w 0x1e6c11b801100f2 0x89c3c940a38f46 0x1e411b87750276 0x28c112846b0022)) (q (w 0x143a051c7a30f36 0x11ac336893f0b2e 0x89e051814b0966 0x4411bc0070f25) (w 0xe443ba4227844e 0x12cc289840507fa 0x1e6c0518227200a 0xbac27f80628147))) (q (q (w 0x8943ba40638146 0xbae3e787de844f 0x18c3ba813f131d 0x13a112c079044a) (w 0x13dc5358a410c56 0xb7413f8d9901ee 0x1f7a027c2450602 0x89c09f804f0402)) (q (w 0x1e400880a300c6 0x254424240118f9e 0x4fc27b801106ce 0x28c113822500c6) (w 0x5741e482268023 0x28c031813f0022 0x1e5c2e587a100f2 0x13e19584568023)))) (q (q (q (w 0x75a031cfb90f35 0x28e3d187750d4e 0x28c09d84cb0f45 0x1e400880170f32) (w 0x204c23c83de8147 0x4400b87990146 0x1e4265853a8147 0x28c3cd87a30022)) (q (w 0x5c031879903af 0x8063cd8dd300c7 0x3a3c0098385149d 0x218c0de81c3162a) (w 0x143c58483d50426 0x1f42898b77127e 0x442fc866d16ae 0x80423584b300f2))) (q (q (w 0x6f63cd85cb00c6 0x441c7897d0159 0x89e084823c844b 0x80411ec2250f25) (w 0x1e6c03184b3037a 0x26841df882c80c7 0x196a0dec7a315ea 0x8062598d7b0a8a)) (q (w 0x31021c2c4b108b1 0xe4632c8657097a 0x374132837d0315 0x442fc80790fbe) (w 0x1a1431b89e68317 0x1e8c00b879909ee 0x18c00b8799058e 0x13dc551406385ba))))) (q (q (q (q (w 0x18c22f879a84cb 0x128c3a38942858f 0x1e4c6e1875f0cd6 0x268427d83ad0b62) (w 0x1e405187a315ea 0xb1c3c940a38022 0x12cc72682248783 0xb1c05183c10f36)) (q (w 0x18e03182fc8147 0x1e4a112c2ed0fbd 0x28c163866d1642 0x8f2051c0170f32) (w 0x17740c542c78966 0x4457a82650d0e 0x8b423c418b89ee 0x93c22e885f1986))) (q (q (w 0x62a116c4f7087a 0x1e4008822d044a 0x3d42112ce4d0317 0x2d5c1c287a90c42) (w 0x62c3ed84c11392 0x17742e2826503da 0x5c3cc84f70d0e 0x28c03180790022)) (q (w 0x1e6427b8225071e 0x44051801700c6 0x2c8403187928147 0x6f2031c0a30cda) (w 0x1e6c859801108da 0x1a5439d82008147 0x1e6c0c5c4b316ae 0x17e429882310476)))) (q (q (q (w 0x28c03180790022 0x12cc726823c8147 0x1e6c05181d7037b 0xefc22583ac8147) (w 0x1e6c77c87a31342 0x28e051852f0022 0x2f1c391807d0825 0x2d5c2348b911d62)) (q (w 0x8c412184b30316 0x28c3cd818b8476 0x18c00885f900f2 0x75c0de879a8147) (w 0x28e00b87990146 0x28c2ee8ef90115 0x1e6c00b87990022 0x62c1638e4d0117))) (q (q (w 0x18c00885f900f2 0x42031c79b0116 0x10ac3d18063023a 0x6e2031c7970f9e) (w 0x1e6678871b03e2 0x1ce039807f001d 0x22ac007807b0729 0x20bc23088e1040e)) (q (w 0x1ee1d6832f088a 0x22e0318e3f0ee9 0x28e3c481b70ef9 0x3d402181250255) (w 0x10e031874b0212 0x1e0c04584db0146 0x11ac15d40438086 0x1672051c79502a2)))))) (q (q (q (q (q (w 0x9fc0868ca10e8a 0x28e02180630146 0x1e840a884db1a55 0x1e4c3cd80430146) (w 0x120c73c88aa8087 0x1114084808f026e 0x28c4c585fa8147 0x244c493807b0f26)) (q (w 0x1e6c031804300f2 0x2e2c13f85d88087 0x3dc6cc8792823b 0x10c03187cd0116) (w 0x19b459084b8824b 0x2d3c3d14125824a 0x6de65f878a8317 0x1e6c07b80791316))) (q (q (w 0x4944cd81b51c7e 0x14bc02841bd80c6 0x1ec08988ab0c96 0x339423f81bd105e) (w 0x4940da891300f2 0x3f52028c063088a 0x52c1cc407b829e 0x53e6e28b08824b)) (q (w 0x121c15783731185 0x22a0dec1a71716 0x75e3c9805101a6 0x742100c97f0711) (w 0x8b6117822580a6 0x4643c482890f15 0x845da84a3014a 0x7440298073003a)))) (q (q (q (w 0x3dc480825d02fa 0xab431881850bd6 0x16dc0de89c51452 0x11140eb82ed0a32) (w 0x18c71f8051034e 0x1e2c2b387848043 0x34c03181850f12 0x2e2c13987930572)) (q (w 0x38fc01088c90f9a 0x86031844500a2 0x21ac00780eb0239 0x840d3810d138a) (w 0x2ea010c06300a2 0x1e6c0108063120a 0x1ce48287a280a3 0x3b62069c1250f25))) (q (q (w 0x204a08ec1df1726 0x6045c541b7836e 0x9fc3a2816303c6 0x18c028838f021a) (w 0x134408140518042 0x27403f80c08207 0x9542d7815f11d2 0xbc446382ed1c7e)) (q (w 0xfbc17d88190f9a 0x40c0dc85db06ee 0x281203fc1b5088a 0x1a0403f829d0e8a) (w 0x176c08186610bc6 0x11140108051036a 0xda4180402180c6 0x34942e2868905ba))))) (q (q (q (q (w 0x1dec3228409048a 0x18c71f878b0efa 0x2c9409840518042 0x1443ca807f8812) (w 0x62c0108063088a 0x1f740a88b5080a3 0x20943f68789169e 0x14401080631c7e)) (q (w 0x266c07b81b680a3 0x1e60318e3f00f2 0x2d3c3eb836916a1 0x1443f388130f06) (w 0x18c71f802100f2 0x18c039879b1316 0x2d42028c79b1316 0x1dd403f87dd00fa))) (q (q (w 0x840318e3f088a 0x1fb2039c06300e6 0x1f44393807d1616 0x14401080730fde) (w 0x4ec17787a280e7 0x1cc010846b08ee 0x60c5c5407380a2 0x11fc0f887a280f3)) (q (w 0x1ce031844500e6 0x1fe028847701a6 0x4ec069818301a1 0x9fc010846b00fe) (w 0x1e6c028806300e6 0x84765808a80a3 0x14403187cd01ee 0x18c02881b50f2a)))) (q (q (q (w 0x134c104811e8043 0x1e8c22286451846 0x1e6c1b48e1680a3 0x1fe61187a280e7) (w 0x22e084857b01e9 0x32ec5c58323055d 0x9040458043034e 0x111461184d30ad2)) (q (w 0x13ec1d684f700c6 0x1e8c1be802109fa 0x13dc26d80728087 0x13f427d83ad1846) (w 0x20e43c980630042 0x13ec1d6834909a6 0x1e8c031802109fa 0x4943cd40438086))) (q (q (w 0x10c3c9802109ee 0x8427b879a80e7 0x338a045c0431316 0x2763ba8445162e) (w 0x13f427d83ad0116 0x31b2060c0630042 0x136c06087a1028a 0x61c4b540c18042)) (q (w 0x8402184db0182 0x1e6c021c08b00e6 0x385a039c02109ee 0x22e01084db0dde) (w 0x13f427d80510759 0x146045802100c6 0x14425d8c8f0f41 0xeb403f802109b6))))))) (q (q (q (q (q (q (w 0x18c01084fd09f6 0xeb4031809d1316 0x41ec01084fd09f6 0x8427b879b00e6) (w 0x11c404780da80a3 0x146028879480e7 0x1d1445582071265 0xcbc67188e108c2)) (q (w 0x2ea03fc82f19e2 0x13ec1d6805119e2 0x22e031802109fa 0x1114045807f00a1) (w 0x13ec1d684f700c6 0x13dc3cd802109fa 0x1463d280218042 0x15c203fc4b50ffd))) (q (q (w 0x2354318848707e2 0xdb408481a71cca 0x10844e285228117 0x48a04ec4d1034e) (w 0x3cb429c40bb8212 0x2d1c28383708183 0x2a52068c7970d1a 0x9a4748830d033e)) (q (w 0x1e343f087731642 0x5140a581491052 0x36e09f80211c9a 0x1e7454480991835) (w 0x116462e87a10636 0x11943c98e4d18b6 0x137c272813f0eea 0x36c0a585090a16)))) (q (q (q (w 0x22b2081c79501a2 0x11540798837050e 0x22405d80c70046 0x316c3c440238212) (w 0x1bbc13480230546 0x14341fb813f0346 0x40c25a850d0812 0x8a05dc0d101b6)) (q (w 0x1f440a4876304d2 0x14341fb80bb0efa 0x36c09f8103096a 0x3440a280d10296) (w 0x95c76840238f2e 0xd3c4ff40bb9a4a 0x15f2063ceb70ba6 0xcb41fc40d19b8a))) (q (q (w 0x1cfc0b68b930e06 0x3b644c18eb515b6 0x12dc31c81df04f2 0x4243ba40db894e) (w 0xeb429780d481e7 0xe9c66f8cf1193e 0x1114467822b01da 0x3b6250854881ab)) (q (w 0xeb2081c9cb1175 0x47e2ef86d1068a 0x181a091c1590c15 0x282406a41318472) (w 0x111445884611976 0x57e00c832c8293 0x61e27884f5092d 0xdb40078d6b06a5))))) (q (q (q (q (w 0x14542aa89c50ad6 0x62e250852d034e 0xeda0dbc4c10efd 0x116432a86251fc6) (w 0x9ba0dcc94108aa 0x81401e80c30162 0x288c18a89cd0406 0x34fa01ec43302ba)) (q (w 0x3c043813516aa 0x2de424d408788e2 0xf0a058c6d11bae 0xd9c3ae41bd8992) (w 0x386070852283af 0x7346a983e70add 0xd9c08481af180e 0x24ec0e841af9a4e))) (q (q (w 0x148c13a83730252 0x10641b0839a83bf 0x65c06b81c283e3 0x13d44eb81868407) (w 0x802103ce3f040b 0xa3c14a827b02be 0x80626187150e02 0x15ac0f285ed0b81)) (q (w 0x14b425081a70876 0x3b2c6b18c9683cb 0x12bc26183a50413 0x20c413888768457) (w 0x3f40c9423989ce 0x8ee2db82870327 0x15aa076c52d01d9 0x8f629681a70942)))) (q (q (q (w 0x181c2c685c91221 0x162c29542418c12 0x90e26881a70556 0x1e9a080c1010a45) (w 0x3ec07c8c970d22 0x22421340fb95aa 0x1c455c424f82b2 0x408c03a83ac80e3)) (q (w 0x95e0f9875480eb 0x99666685e31e41 0x45c1c5803501fd 0x9ec4bb897f09c6) (w 0x21dc3598409051e 0x19ca137cdc50db6 0x1942139c5cd09ca 0x9d6204826f12b6))) (q (q (w 0x102413a902b0529 0x59c112811a84eb 0x9d43d042258522 0x7960c581e484eb) (w 0x139438683b506bd 0x3a74636903b0266 0x1e840a88409125a 0x9ba13ac7a504ea)) (q (w 0x10242e38edd0862 0xeec099426f8f42 0x171c4968c6d084a 0x1e9413787a102a2) (w 0x4ce3ba879b04ea 0x3b3a137cef90f2d 0x12bc4fa88770466 0x257474d8dc5052e)))))) (q (q (q (q (q (w 0x18e4349893715ca 0x3b3c795427580d6 0x8417342798466 0x4cc3d180110513) (w 0xa7601087988267 0x2082099c98b0265 0x4cc3cd42a38bea 0xd341fd86ea8267)) (q (w 0x8ae115895c8573 0xb1e1a883791075 0x8064ae84af0401 0x14f2177c4a71091) (w 0x1c045c783dd16e6 0x1c5438882410a4a 0x324a00ac38b002a 0xdcc064424192a2))) (q (q (w 0x164030879f160e 0x1e8c741811b022a 0xf443c940c98482 0x32409983290483) (w 0x9409940c98266 0x1894134822485e3 0x2aac7ea84570ee2 0x20843fe81a703ca)) (q (w 0x3241be879305e2 0x90409940c985aa 0x151a064c0c90286 0x14b4250823d1b4a) (w 0x326064879883cb 0x1f52112c9450265 0xd2c64942d5804a 0xc6408b894b01ee)))) (q (q (q (w 0x892178c06b1d02 0x3263d180c91a32 0x21fc5af8eff0589 0x12bc252821110ee) (w 0x3a6c4ae8dc50b32 0x89631c89370c72 0xaec0a187a50a0a 0x2372064c0c90266)) (q (w 0xa341fd840309ba 0xa5217dc43112aa 0x35217ec9390cbe 0x1e8c54884cf1d06) (w 0x17843fe40d5888a 0x37147468294861b 0xc345798321063e 0xbec2a8814301aa))) (q (q (w 0xec2ad40d58a0a 0x188c147403b8ab2 0x35218ac03b0287 0x3b2418a40d585fa) (w 0x3543cc43158b8e 0x35615d80c90266 0x1e9216ac2d51011 0x119c18a40d581aa)) (q (w 0x1e941128639126e 0x32409980d50a0a 0xd540cc855e81ab 0x66417e87548333) (w 0x1e9428282fb0b8e 0x32606a80c90266 0x35406482750f49 0x409c34840c9853a))))) (q (q (q (q (w 0x102c3d140d58d9e 0xdf410e87a48333 0x8ae15c822a84eb 0x33fc22d865d10ed) (w 0x9d406442fb9b8a 0x9d44e9801084eb 0x19c3b643158192 0xc8e00880d90643)) (q (w 0xc8c0ae82690071 0x1f6a01cc13304ea 0x792099c76d1fae 0x1f642068ca50632) (w 0x59c076415d8ec2 0x3f5c14a85910ed6 0x4cc2b3815d0446 0x240412f81d481db))) (q (q (w 0x39740068049088e 0xf8c2a68fcb0bd2 0x14b40c284a1047a 0x159c3ce400d834e) (w 0xe4076879f001a 0x44064846b06fa 0xc54115831504ea 0x31e4100400d8192)) (q (w 0xa3c11186230b26 0xc540648351002e 0x2222006c7a1001a 0x4643b8831049a) (w 0x27c4452865d1111 0xd5c2de822908b6 0x1dd201ccdc506a2 0x2e2c4ab400d801a)))) (q (q (q (w 0xa3401d40499d06 0xee2e3861f0c46 0x1a4c13c8cef015d 0x16e31c893700b6) (w 0x203c41180431009 0x2be02887988087 0x7c2aa8631017d 0x134413584ed03a6)) (q (w 0x2fe3c9801f834e 0x40040b385830eb5 0x14c02c8061160e 0x54403d811b022a) (w 0x343cf80bf0f36 0x40c459407b8f32 0x24f42678e8311d2 0x1114006837d0092))) (q (q (w 0x69c33687a30193 0x3b6006879f003e 0x40e186892b15e5 0xaf43cb8ebb0f39) (w 0x69c1d48def06fa 0x3b43d1800d09a2 0x1ee3cc807b0f3e 0x14440480971015)) (q (w 0x2012021c04309a2 0x207204bc8230042 0x37bc15e87ff1d76 0x20a400f83a90192) (w 0x13440e781a71016 0xdf403d8043012e 0x844044043801a 0x69c4bd407b9052)))))))) (q (q (q (q (q (q (q (w 0xf403387708193 0x664021406784d6 0x6541a58a428087 0x59c18c81c11296) (w 0x1ac2d5871f04fa 0x1ac5c0830481db 0x4ce0b790011322 0x41ec4068b6707d1)) (q (w 0x1e7c021800d01da 0x94288810282bb 0x1e641be82f101da 0x10c006879f02ba) (w 0x39d2021c1990f46 0x18a43168991032a 0x2fc3cc40ed89b6 0x343cd83650f3e))) (q (q (w 0x1bdc0e140bf8086 0x36a081c63916be 0xd940088b570362 0x1e6c03581030366) (w 0x2fc00685f90086 0x7c01e8320817f 0x343cc879304d6 0x25fc18e40bf817e)) (q (w 0x1b6c13b827b055e 0xb7416f845b051e 0x7cc3cf81a70142 0x4205fc043017e) (w 0x40c0d9815d9b8a 0x342fc81b180d6 0x4ca0e0c0bf0086 0xb7c6208e6105f2)))) (q (q (q (w 0x195c050884f0776 0x1ac0d981030382 0x18e400685f9017e 0x116c0ae40bf8086) (w 0x57627185ee8267 0x2fe05f879b0f3e 0x13440d38ea303a5 0x1e4c135803d0642)) (q (w 0x10c0d8800d017e 0x1e6a01ec00d0bf2 0x144401e40bf86ca 0x1f8401087d4807b) (w 0x24c00f880a8363 0xf4057409389a2 0x200401088148383 0x1e94268804c839f))) (q (q (w 0x341be879f0f26 0x1360e0846b007a 0x37440f7820f029d 0x10c3cd81511dbe) (w 0x1e92026c04d007a 0x9847a341d5807a 0x15ac61086291216 0x177424f81a7047a)) (q (w 0x1343cf84d103aa 0x10e0218653001a 0x2eb43ce80ed10dd 0x17743c981071642) (w 0x341be879f0f4a 0x704021846b007a 0x51415d403d8a22 0x9403340438f36))))) (q (q (q (q (w 0x10e021800d009b 0x1e4a033c4cf023d 0x1e6c47980438086 0x16447a18b6281db) (w 0x174c27584891daa 0x1b7c44488310e5a 0x41e282863910ee 0x175444481431de1)) (q (w 0x9ac22d8dc5020e 0x10c01e800d01da 0x1cb42e983928087 0x21dc36f88891062) (w 0x2bc021879281db 0x17fc3d140438a22 0x47e00b8039020f 0x1a2c38180590cd1))) (q (q (w 0x85202cc6c10d8e 0x379c2ae8a2b006e 0x5dc14886230c4a 0x2eec1c4403786a2) (w 0x88a030c35100c2 0x16401b81438846 0xd446e281f700c2 0x17e40838de3002e)) (q (w 0x34021811f002e 0x24e47494037807a 0x188c578404382d2 0x45c0218755051e) (w 0x2bc035820300d6 0x2d9202cc037007a 0x17e42de84e31b76 0x1d0c1d7842900d6)))) (q (q (q (w 0x1861a886eb0aae 0x41e2cd89d30619 0x211c2a282090e81 0x10c00b85f9020e) (w 0x142c1f48dfd0a22 0xebc2148b510086 0xd4437585570e86 0xf401b805900c2)) (q (w 0x1c72006c775001a 0x5ca01bc10b050e 0x14fc48a403d8a52 0x1bdc49040438c72) (w 0x2d5a02cc63916be 0xf5c1c3406181b6 0x2e4c18c80db8c9e 0x16441dd84af04fa))) (q (q (w 0x41e2fc8e9b109e 0xc442b9841d04c9 0x215c03086de823f 0x80c4524061802e) (w 0x8a4270811d00d2 0x5bc75a8646823b 0x8a43888061023a 0xd4400b85bd06ae)) (q (w 0x294c6d789f280c3 0x10c03484e0823b 0x8a4030803d0366 0xd4400b85bd06ae) (w 0x2bec43b88d0807b 0x2fc4679824b0c12 0x1b9437086df0932 0x8f43ce40438dae)))))) (q (q (q (q (q (w 0x3714090804280c3 0x400983328087 0xa54147817704f6 0x2034012881a82d3) (w 0x229431f8baa82e7 0x180c302824b07fe 0x1b5c37986e50932 0xb8c27586788367)) (q (w 0x2084012880e8383 0x7020b9c173047a 0x17140d9839f0742 0x1b5c39886f302e6) (w 0x10e6e280430dc2 0x1844f783e30f39 0x82c33685f90f3e 0x3fc2c040438086))) (q (q (w 0x1b7c5f88f3680c3 0x5140908dc50dc2 0x188c24a833281ff 0x46ee81750516) (w 0x32c34840018006 0x50402a81150272 0xebc304824b1b76 0x13ac06083b50772)) (q (w 0x1b8439888a51d4e 0x371436d86d70dca 0x48632181148183 0x4f20b9c5330521) (w 0x5cc304409b8136 0x1a4405980b504f6 0x36ec0a080550272 0x123c24584910136)))) (q (q (q (w 0x3041d0863f0cee 0x1a6435586db0002 0x371443b8dc50dbe 0x200204dc5cd0003) (w 0x26c02140b585aa 0x4e204dc0ff001a 0x115c34884c50196 0x14dc02a80b3022a)) (q (w 0x92c3018dbb0282 0x3bfc1ea8ddd0522 0x19d433c861f0c3a 0x1b9443b83a3073e) (w 0x1b8436b86db0e4a 0x1fd2000c0011b8a 0x26c0004055861a 0x26e006804301fe))) (q (q (w 0x1ba059c40f0261 0xe9430f86a31bba 0x1592037c2471e56 0x181c57d86a30d72) (w 0x46c090806f041e 0x2cc0a28cbf1632 0x1e52037c5cf0a4e 0x115c02a879f16ea)) (q (w 0x2d41ea86030a6e 0x300430140b389b6 0x2cc16240c18b2a 0x19e406080430522) (w 0x187c30d861d0c7e 0x173c037828d12aa 0x10e00680430136 0x202c3f885bf1039))))) (q (q (q (q (w 0x64a04dc259034e 0x69c40587f1138a 0x2052059c53104b2 0x1ec05a8021004a) (w 0x1ec04d80968183 0x10c03d80970166 0x182021c793001a 0x144402140038006)) (q (w 0x18600f87d08087 0x144c3d480191e75 0x12d444281211286 0x1e4a00cc1450596) (w 0x2ce336809b808a 0x2cc404801f0fbd 0x10c00687a10f3e 0x7e00f87d68167))) (q (q (w 0x2eda059c0b3015d 0x313458340cb92a2 0x46c08a8121064e 0x1e5406587970263) (w 0x32e0a8879f0f32 0x14c046814d0235 0x13644ec8d7d17be 0x2363f688071022)) (q (w 0x3f209cc1b50f35 0x13443cd858913b6 0x1e64046879506ce 0x10c00680cb0f3e) (w 0x8441340438166 0x6d43fd408d900e 0x1143e940b38fda 0xc9c3d48b068197)))) (q (q (q (w 0x32fc08d8031096a 0x276c1ac40fd828a 0x10e0cc8042827b 0xf1a0a6c00d0f29) (w 0x2edc07b811700a6 0x18c47cc879282e7 0x13640f681a70a2a 0x534288879f06ce)) (q (w 0x6ec3cc40438086 0x10e02181758546 0x8ec0778fcb03d5 0x1e8a077c1a709b2) (w 0x24409c40438086 0x2b6c5874091976e 0x181c58383fd04f6 0x2e0411985cf082a))) (q (q (w 0x3fc56a81211632 0x32c090ccbf028a 0x34010846b01fa 0x10c2888091129a) (w 0x246028879f029a 0x10a07ec0450fb1 0x5d43d1809116ce 0xc4c26640438f46)) (q (w 0x3ea048c4e302a2 0x3ee65f81451702 0x35c0378fbd0829 0x2c6417e80ff0862) (w 0x34021814515aa 0x1be00680210136 0x52407b8cdf201d 0x2ba07fc445197e))))))) (q (q (q (q (q (q (w 0x1be395879900de 0x1bc090cb670241 0x1143e84149800a 0x9c47a80fc829b) (w 0xa240a487a1029a 0x1fc207ec00d00de 0x3414480fd01fe 0x48207ec0050f32)) (q (w 0x32a07fc06f08d6 0x3f403180ff0032 0x3ec0904019801a 0x11ac00c80ae8197) (w 0xe5c06580448033 0x3f40318019082e 0x66288800d00de 0x4e43e880250fcd))) (q (q (w 0x32e2c2828e80df 0xbf40d983af0dc5 0xebc58740fb8b8e 0x105430d863f185a) (w 0x3ec06b828d0862 0x83420a40d785fa 0x35c4f280010a6e 0x171c17e803b0522)) (q (w 0x4c457981410136 0x1546e2846b0cda 0x14186400180de 0xee18580b5002e) (w 0xe7c19540018002 0x1b7c43b8703086e 0x65c776828c816b 0x26c3c885c7016a)))) (q (q (q (w 0x2d9c336846b15e6 0xec03780551b8a 0x600088f50002 0x11ac00080c10361) (w 0x3400c85110076 0xc406540018086 0x6608a811b064e 0x1fc440a81b50ffd)) (q (w 0x43d1403b8042 0x10e0b987988003 0x234410885ad1249 0x3c8a02ac8891062) (w 0x1be077823b02fe 0x1ffa04dc98b0001 0x12fc66d40b580c6 0x32e77087968183))) (q (q (w 0x343cf80430f29 0x2c1c13d8eb28087 0x1e5c00c83270a6a 0x45408d80310086) (w 0x3405780010c72 0x411280ae8033 0x1b240b440318136 0x169439d87410d5e)) (q (w 0x1f9403087ea8087 0x7c216851c80c3 0x85c43f84db00c2 0xeec25184af094a) (w 0x2bc74d884f0266 0xc43cc87a10f3e 0x26c0008019027e 0xc0bb4019801a))))) (q (q (q (q (w 0x1c3c14886c30d72 0x3bc41ad86230e12 0xbec068864f006a 0x3a6c2c98cff0286) (w 0x191c0214003815e 0x213c74d84af0986 0x2bc0018dc50286 0xe000800d0032)) (q (w 0x66060857b102d 0x3dc00c857b0ff1 0x1b140bb8013022e 0x18e44fa871505ba) (w 0x130c785859102ce 0x213c74d8b0d0c4a 0x371411c828f052a 0x4e10e80170286))) (q (q (w 0x1f5c40a806f00c5 0x1fc200cc80f0fce 0x7e3f587d101b2 0x30440b80d91039) (w 0x88c0b385910b26 0x2d400f8793052a 0x4e0098019002e 0x1e4a00cc0dd0fa1)) (q (w 0xc63cd801f81ba 0x26c000800d0026 0x160409740138006 0xbec778846f0c46) (w 0xe946e286c50dc2 0x3a6c77185930e2a 0x3cf42e38a35126e 0xc41ab863919fe)))) (q (q (q (w 0xf646fe84728063 0x189425784c31ea6 0xd6147895d04ee 0xd440e40438fe2) (w 0x16442c980430182 0x2d414a822302ce 0x1f9a021c031002e 0xd440a40618032)) (q (w 0x4c0188043003e 0x26c000800d0006 0x1f540da87d28007 0x1444001401381ba) (w 0xc60da87988007 0x9c6618c21187d 0x18c3d2403588e2 0x3401887948087))) (q (q (w 0x3b8412288668063 0xa540f9816f03ea 0x257425e81431b8a 0x4f204dc79700df) (w 0x3400f40c186ce 0x3b8c79c85fc81af 0x18e42e38a3501da 0x1e7a06ccdc50286)) (q (w 0x17e4336879d0182 0x141406b836301b2 0xc43cb809b0f32 0x13aa04dc0010006) (w 0x22243968cb70b9a 0x30643b86df1062 0x219c43f8ee30bf9 0x18406082330b9e)))))) (q (q (q (q (q (w 0x1bc6e281430c72 0x1414018809b0fc6 0xc60008003001a 0x1863d080272109) (w 0x9ec06782fb0a81 0x1c2c348811506b6 0x3b8c26f8bf30a16 0x194402f805710fe)) (q (w 0x15443b81030b9e 0x9cc5728dc50286 0x1843cd80558c72 0x234455e4057817e) (w 0x21dc75b8d5f172a 0x16442a8eb50022 0x6e2008c63902de 0x443cb84b30286))) (q (q (w 0x1e6c1b2805506ca 0x4006800300ae 0x4600687950062 0x1e8401380dd0fb1) (w 0x1560a181f48063 0xc647a85110061 0x299c34b805f01a9 0x1b8436d8cff0e2e)) (q (w 0x95c6e280d10dbe 0x15e31c89371df6 0x13a40328ee31cd1 0x9c413c85cf0ca2) (w 0x371412b823900ae 0x2b9431c89371df6 0x3c2a018c5050062 0x407a02bc4e913a2)))) (q (q (q (w 0xc00887950062 0x396a018c00d0002 0x1e6c42b809101a2 0xc00080110062) (w 0x2d2018c0af0023 0xc43ca801700c2 0x16600680030022 0x128c2c88ba31945)) (q (w 0xa544ae822302ce 0x2d4572879d066a 0xc40018001002e 0x343ca80590022) (w 0x87c2fb40018eea 0x34341ba40038526 0x201c12188ef020a 0xf8c04c83ed0f36))) (q (q (w 0x3322006c001047a 0x27400040118432 0xfcc2a98e7a8063 0x1e6401887a080b3) (w 0x77c15640318f3e 0x27140918e6518de 0x401081a70212 0xc42fc82f700bf)) (q (w 0x162030c7990f3e 0x166000805f02b6 0xc403089350481 0x3a018c79900a2) (w 0x163c0e8837302fa 0x18c4503852304ba 0x399474889c51542 0x69c084805d0116))))) (q (q (q (q (w 0x1e6a02fc0010042 0x13e400840318062 0x340184011883a 0x1643cc400d8f3e) (w 0x1e6c3cf800d0bf2 0x44778242801b 0x418c082837e8063 0x128c00081a70486)) (q (w 0x1e8c050884f05ba 0x1e5c3d0800d000a 0x226a02cc00d002e 0x1f7c04181bf1442) (w 0x69c121832511de 0x1344000879b000a 0x18419287dc80c3 0x13b2030c0010f36))) (q (q (w 0x13440d382430202 0x16403087fb082e 0x34000801708d6 0x4192879280b3) (w 0x1e7458687a280c3 0x1e5c02c800d000a 0x1e9202cc00d002e 0x1e84032c00101d2)) (q (w 0x292c3ca406f80b2 0x20e3ad87a30f3a 0x2d4002816100dd 0x166006801700b2) (w 0xc602c81850061 0xfb472e8f9703b1 0x69c11e83e30876 0xc4037c52d0942)))) (q (q (q (w 0x3402c80b908d6 0x106a018c66d0002 0x4625087a50022 0x44037c1c900dd) (w 0x16405c879b0062 0x46000800d08d6 0x409380e10255 0x5c00887968063)) (q (w 0x1d3c01a4011801a 0x443cf403580e6 0x4242a981288023 0x11144d780599572) (w 0x22e000879900e7 0x22c235806500dd 0x154400884a10192 0x15dc5fa406f8116))) (q (q (w 0x20c20482db0112 0x1e8c3ca879d0f42 0x4403281a70002 0x1bc04580050aa2) (w 0x22c2a8801102ba 0x109c47d81d880cb 0x1364000808f034e 0x1be3c9806580ca)) (q (w 0x403781c70f49 0x62c02f406f88d6 0x6c41de80931016 0x17e032800100de) (w 0x17c2a8815d0021 0x1f52037c79900bf 0x2402c407380e6 0x19402f807300de))))))))) (q (q (q (q (q (q (q (q (w 0x17e15b80598002 0x16402f805d0045 0x16600085510022 0x421381010061) (w 0x17e02c879e80bb 0x7bc17f891d029d 0x1e541a8805d027e 0x143d1879300be)) (q (w 0xd601a87a480cb 0xd43d085670491 0x1e6c12780b9000a 0x40328793024a) (w 0x382c3b6403593a6 0x11f43f440658fd6 0x6540fe811d026a 0x9ac6a488b50be2))) (q (q (w 0xbb416881e90a46 0x1e52037c00100b2 0x1bc039c0f7058e 0xbb40cd886100ca) (w 0x1e94135800100b2 0xd4192879b000a 0xbb403940658002 0xd04016406f80be)) (q (w 0x9740be81350b0e 0x3c03786111fee 0x7a41768ab90a46 0xb60008059073a) (w 0x257c00a85991691 0xd441778409035a 0xb441187f1104e 0x1e6c228805900ca)))) (q (q (q (w 0x1e8c0008035064a 0xdec77b4015800a 0x395425189490a26 0xe740f4800f066e) (w 0xc943cd808f00b2 0xb6000805d027e 0xb470883430ee5 0x1e6c02e8157000a)) (q (w 0x401a8015064a 0x563cc80050f46 0x5402f80390f29 0x17409f8298805b) (w 0xd4030879a806b 0x12bc481405f802a 0x8d411f82df0b3e 0xc0c17f8e9b109e))) (q (q (w 0x17c3ad879d0c72 0xd4008879b049e 0xb405c805d027e 0x143d18001002a) (w 0xc5a008c2b70f32 0x204c412815b04d6 0x9b469c8b78802b 0x1e5c0b281cd0d1a)) (q (w 0x28c084802103e2 0x40478e7b027e 0x1fea016c5050022 0x42402c87f9056a) (w 0xd600080110146 0x136c63484391251 0x4fc01680350d1a 0x4008808f1cf6))))) (q (q (q (q (w 0xb4439886c805b 0x4240478e7b027e 0x179a016c0110002 0xd1c0b282530a86) (w 0xa144cc846105ea 0x6944f68e210a56 0x324c3078cdf07d6 0xc43a580f51c7e)) (q (w 0x1642828023088a 0x4400081090042 0x16417285228063 0xd600880010212) (w 0x42473d813f10e5 0x1e6a02ec0110002 0x21b202fc02d0062 0x42402f803500ba))) (q (q (w 0xb401880110002 0x73c0918772805b 0xb7417f8d2f028e 0xb40d88d570552) (w 0x4084802108d6 0x224445a402d8022 0x11c42108135033e 0xc6084808f04d6)) (q (w 0xc43d083e10f2d 0x84051885d0346 0x44000810900b2 0x243a5405d805a) (w 0x4004c05d0046 0x8e016801100b2 0x7fc0e58e4d0029 0x44473d80e7060e)))) (q (q (q (w 0x2044018838d05ee 0x4400080590042 0x204401883eb005a 0x11ac011800d056a) (w 0x408480590042 0xd2006c02d0022 0x40ad8e7b011e 0x205200ac02d0022)) (q (w 0x400a800d0012 0xb4008802100b2 0x245e48f7c8013 0x395420888aa801b) (w 0x38fc2808e21093a 0x324c0108bcf1572 0x4084844519be 0xbc0a5800c8023))) (q (q (w 0x440008109074e 0x2ae47108462801b 0x8400689590023 0x4242228cdf1c7e) (w 0x1e6c13787930002 0x2411882d6801b 0x360068050802b 0x1e740848923040d)) (q (w 0x1e8c726879711ea 0x8e0048001001a 0x1e82016c3810011 0x37bc0b5879f1b66) (w 0x79c1988339163e 0x1e82017c00110a2 0x3c7c4f188a51c82 0xdc418d84a3095a)))))) (q (q (q (q (q (w 0x1e5c017879515e6 0x187c0b380490e76 0xa3c14a879d0d2a 0x1d6c47a8dc516ce) (w 0x42400a802d0f8a 0x3400480230ca6 0x1e4c23580af0002 0x3c6938220801b)) (q (w 0x6840048001010a 0x3422280f1026e 0x1e7a00ac0010212 0xdf42818045056a) (w 0x840008109001a 0x40ad89f68047 0x11403d402f801a 0x1fc3b9898b03f6))) (q (q (w 0x842358023102a 0x424006885d06fa 0x6bc01780150002 0x560108001005e) (w 0x38fc0788cdf0021 0x14141378109088a 0x1e6c00680210002 0xeb404f80c28023)) (q (w 0x27141b68263008e 0x38744ed8221006e 0x4ac1f98095001e 0x440ad8923141e) (w 0x42400680150012 0x274c3cc400d8002 0x1e6200ac00d0023 0x2e43ce4023801a)))) (q (q (q (w 0x55c169402f8f2a 0x1d3c0ac88e48063 0xcfc1d640359bb2 0x43a01bc87911ca) (w 0x262c00a404591b6 0x130c02a40478f36 0xba028c84f03e6 0xbe000800911ea)) (q (w 0x7cc43382df0b85 0x9147688e9b109e 0x1443d240558012 0x14600a800911ea) (w 0x14401a802d0eb5 0x2732016c001008e 0x1e7c246810703da 0x11c47a802f0f26))) (q (q (w 0xbc01e80090002 0xb40118009002a 0x8c36a802e807b 0x1e7401e87a480a3) (w 0x146a01ec00911ea 0xfdc26d828f106a 0xd44034838b00a2 0x11c00487db0ec2)) (q (w 0x112028c023005e 0x142022c00102b6 0xd402287d9023e 0xdf4006802d007a) (w 0x402388f5005e 0x363d08009002a 0x1a42016c95d0029 0xfec10987151f9e))))) (q (q (q (q (w 0xa3c05d8b0904f6 0x130c14a816d1b8a 0x91402a802d095e 0x3451e802f1da2) (w 0x109a016c009002a 0x1dcc0ad803100e2 0x299c23a40318fc2 0x1c5402d871303c2)) (q (w 0x15c01c8599095e 0x5c31c8e9b109e 0x5447a800d005e 0x5601680230012) (w 0x54018833d0f25 0xb40178009086a 0x36023800d0002 0x343ec833d1039))) (q (q (w 0x11c47a802d002a 0x5c3cb80090002 0x2c6448c40018046 0x3608486bc8013) (w 0x440008b170925 0x8e03c829a802b 0x408687450c69 0x452016c7a305ce)) (q (w 0x1dd2017c2ff1886 0x3de43ad4015802a 0x33c419a811300ea 0x2db2018c7950002) (w 0x44c03a8769014a 0x40da8cf1066a 0x38c0c382e8806b 0xd43f38ddb099e)))) (q (q (q (w 0xb43d180150062 0x3ac0ed40318002 0xb483d8014806b 0x1243eb40398062) (w 0xd443d403d9a32 0xe401e80250002 0x1e8c0168031002a 0x3ac33f40118022)) (q (w 0x1c640c681da802b 0xb245f340258002 0x12c094402d8002 0x7e4007807703a2) (w 0xcec14082d90682 0xa8447881e3080e 0xe0c0088653162e 0x11da018c7750002))) (q (q (w 0xc601880358002 0x8da01cc8f30021 0x38c0f1403d8002 0x5543d040458506) (w 0x1260598806808f 0x11200ac0010029 0x128c52d40458002 0x114401d8c9f0226)) (q (w 0x81201dc001066a 0x3b32025c99b1246 0x41fa40518c02 0x458b800c80ab) (w 0x194c2b1400d8eea 0x4401487750002 0xb0a018c0010062 0x57c0284057828a))))))) (q (q (q (q (q (q (w 0x3bec0ce8f191372 0x158436986fd1db2 0x185c15c87110dba 0x146035863904f2) (w 0x74c0df8a2f079d 0x8b408d4059834a 0x16e000807d1356 0x69402d80a90f25)) (q (w 0x9fc0c18045001e 0x1f4202dc0010706 0x40da801503b6 0x114402482970f32) (w 0x1fb403688068093 0x30ea02ec2970002 0xf144058a25032a 0xe404b81b10076))) (q (q (w 0x51425d827f0052 0x4008897909b6 0x55402d805d0f2a 0xee000806c8073) (w 0xee01d80491001 0xe401d80490fcd 0x6c201cc05b02aa 0x2d3442780f70536)) (q (w 0xee00084bb028a 0x5602580151715 0x9fc00a80230fad 0x4401d87990002) (w 0xc402d80391a32 0x16c14b8046802b 0x9c04087d08047 0x16a013c0010bf2)))) (q (q (q (w 0x9c3d0801100ae 0xc400a879b0046 0x60c539800e804f 0xcd4470827f078a) (w 0x1a746be87930002 0x1e5401380310046 0x9e09f8b508047 0x1e843c98001015a)) (q (w 0x2d5c48682388073 0xe40158051095e 0x8c29884511a32 0x44018805b002a) (w 0x4fc05387a48023 0x1e4c000802916a2 0x16c0118d190022 0x4943d140118062))) (q (q (w 0x52c2008008802b 0x1e5a011c0c70013 0x44021402b8022 0xe6000817a8063) (w 0xa8201dc00103c5 0x406f40438002 0x12600080e2808f 0x3aa025c00101c9)) (q (w 0x413f40518002 0x176000817880b7 0xb3a02fc00120dd 0x44ba40618002) (w 0x1a600080ac80cb 0x1a7a036c0010b39 0x435f406f8002 0x1ce0008a0480e3))))) (q (q (q (q (w 0x1c1203ac0010db1 0x41b540798002 0x20e000813a80ff 0x1eb2042c0010b4d) (w 0x442940898002 0x24600086bc8117 0x13ba049c0010d51 0x446240958002)) (q (w 0x26600088a8812f 0x58a04dc0011105 0x43a2409d8002 0xa60008028813f) (w 0x1ee2050c00110d5 0x439940a38002 0x29e00087b4814b 0x1eca040c0010101))) (q (q (w 0x43d540a98002 0x2ce0008b16815b 0xe0a05cc0010179 0x400340bb8002) (w 0x2ae00080aa800f 0x1f205ec0010301 0x4224407d8002 0x30600080cc817f)) (q (w 0x101a020c0010081 0x428b40c38002 0x3260008634818f 0x16e2066c001085d) (w 0x416640cf8002 0x356000856281a3 0x43206bc001061d 0x41e540d98002)))) (q (q (q (w 0x6000822681bf 0x19dc1d6863719b9 0x3866f784db09e2 0x1e32071c03d0ee9) (w 0x11f402c40e580c6 0x443fd877f014e 0x16606480c70176 0x3994320847d0f11)) (q (w 0x67c02c80170f32 0x2ec02d87a300de 0x67c32040e7818e 0x16ea074c47d00de) (w 0x1f402d811501ee 0x3a073c0e701d7 0x30e05d808b0186 0x30c008884f01c9))) (q (q (w 0x16426080ed81b2 0x3ac02c85cb01ce 0x1940cf81d280b3 0x1fec3e9847d04d6) (w 0x16406380bb0022 0x1f7407487de81cf 0x31c05d805b01be 0x1f3c073405980b2)) (q (w 0x1c4037405980b2 0x3ac3d180e781e6 0x7415240e9818e 0x440db80ec803b) (w 0x3a407580d90186 0x1dc10d81d081d3 0x2ec04580c311de 0xbc3bf4077833e)))))) (q (q (q (q (q (w 0x31c037819f00ee 0x2d2017c01100fa 0x1fe407487f309ae 0x16401787fd0052) (w 0x3a42e5402f8022 0x745c5402f805e 0x16c0cf8071054e 0x7403782ea803b)) (q (w 0x2ec00880df0fa6 0x7601780c70192 0x67c0e88a1d0171 0x443e9806504a2) (w 0xbc06480c70176 0xbc00e85ca805f 0x39ac581807e803b 0x22c47780cf0082))) (q (q (w 0x2c2a016c02d00b6 0x592017c01d00fa 0x3c73587bd1816 0x15fc02d808b019e) (w 0x1663d082f70eea 0x743cd80230f29 0x2ac014879f00b2 0x15fc00140238062)) (q (w 0xe01483cd1e6a 0x2ac17b802d0ee9 0xdbc07040298f46 0xb74007806f1b0e) (w 0x406780411cd6 0x16617b805b0116 0x209402c80ab0f11 0x392014c0230052)))) (q (q (q (w 0x1ec016800311c6 0xbdc0088063011a 0x74011846b00fa 0x13a001c02f0052) (w 0x16a45a8843f097a 0x39ac6c340118d2e 0xb74519805b0116 0xbdc3ba8001019e)) (q (w 0x7429880108047 0x18e429883908023 0xac5e48b4b1e4e 0x42014c01d00fa) (w 0x1740148245038a 0x1b6c36f86c50e02 0x3c9c5a58bc91702 0xac03e85310046))) (q (q (w 0x1e640018031003a 0x4600b802a8007 0x1e8a001c7930006 0x1e64001802513d2) (w 0xe01880110056 0x3a006c66d0019 0xea008c099010a 0x27200ec051017a)) (q (w 0x7400780490216 0x32011c05b01b2 0x1e6c00180230106 0x2462012c7990f2e) (w 0x2e4425240299236 0x29c094402b97aa 0xb606c8109011e 0x10c15f80c103d5))))) (q (q (q (q (w 0x33400780470112 0x1e8c4f581dc805f 0x104016802f00de 0x19b406c87750002) (w 0x1e72018c00308a2 0x15d405040478006 0x144a024c041180e 0x1243c284b50052)) (q (w 0x3cc06284db09ca 0xa6001807d1636 0xc22884b303b9 0x1844e581908093) (w 0x10404e806f0096 0x1df2027c0030002 0x1243d1804f0012 0x3cc01480c509ca))) (q (q (w 0x2aa004c66d0062 0x2daa014c07d1786 0x24fc0a9883f1d62 0x2ac3ce84b310ea) (w 0x1f458d802909ca 0x1e6c01280090006 0x9675887a28013 0x263cc80090f25)) (q (w 0x27c00780bd0085 0x37c00840298132 0x24008c05b01b2 0x2144e0871c8063) (w 0x1c02d807901a2 0xc43cb400780be 0x10e04180348063 0x1e6c00180310012)))) (q (q (q (w 0x1e7441f87a28063 0x11444f580810006 0xc012879c8093 0xc422880070092) (w 0x10a003c79b0012 0x1c004879b0006 0x1bc01740078f32 0x2606c80010082)) (q (w 0x1a012c1090121 0x1c00b879713a6 0x1b40c8400791e6 0x1e003879a805f) (w 0x2e743138441157d 0xc634b807502e2 0x4641ec806b06b9 0x3f0407c84431bc2))) (q (q (w 0x11c40de8cc28087 0x1260018067085a 0x95427a8def0129 0x1e22024c0b10092) (w 0x1c2028c8070152 0x25c3cc8e831716 0x1463d184cf00a2 0x343c08a21017d)) (q (w 0x4b2006c00700a2 0x2140b3800f0582 0x16c3bf83b300c2 0x1e2406c800701ce) (w 0x13a004c0470012 0x1dd417b866d0212 0x343d187990012 0x1e5416e802a8013)))))))) (q (q (q (q (q (q (w 0x1e5c02d802d0552 0x11c003850501e6 0x363cc8009001a 0x63c26d855105e5) (w 0x10415582dd1062 0x2402d81090002 0xf43ba8799001a 0xd2c6ba40098eea)) (q (w 0x11344ed89c50762 0x2c406c80870016 0x2ac004400b88e2 0xb61d58006801b) (w 0x8c3cb403d8f9e 0x36c452404f85ee 0xac18f8bd505c2 0x2cbc00385050f2a))) (q (q (w 0x1f45a58b910c72 0x34023803d009e 0x191c25585a88057 0x2592019cb910066) (w 0xd9c1d889db0c5e 0x1e7a01ec57903ae 0x2e0436f803d0066 0xb403e8b4b1792)) (q (w 0xb631c8b2f000e 0xb4004807d131d 0x3402380090056 0x9ac5e08924801b) (w 0x10b423887930982 0x9c40c402b800e 0xdf4009402d8f2e 0xce01187d28027)))) (q (q (q (w 0xb401980110f2d 0x2400380130032 0x9ac3ef4011801a 0x2e238800b0092) (w 0x2c00c804d0f25 0x18dc26d8a1e8017 0x16c412d86630c2a 0x37bc1d68cc3012e)) (q (w 0x1b447ce80b70ec2 0x2d92009c007085a 0xb67ce8c5d095a 0x1ac5a183d31236) (w 0x4c00c892b0067 0x11c00585050fbe 0x1a009c003000e 0x44009801b8036))) (q (q (w 0xca009c009001a 0x2c0098019063e 0x11c00680070a0a 0x1e4a005c0090022) (w 0x340154013801a 0x62015c0110016 0x34003802b111e 0xae00880470016)) (q (w 0xc7c5a180db0059 0x4c015801b0032 0x1414008800b1722 0x340238009000e) (w 0x8bc31d40098f32 0x1f408c830100a6 0xa9c16e82ab01ee 0x1e82005c05b034e))))) (q (q (q (q (w 0x28843d140098012 0x5c3cb8005017e 0x189a006c7750012 0x1b6c220831300ea) (w 0x119c1ab88a519de 0x2d2c3cf85290612 0x18e4597807d0016 0x2e05580470012)) (q (w 0x3400580d70f25 0x4625480088017 0xd5c67783130061 0x18e402385290612) (w 0x4e36f86db0012 0x1c3c00980430311 0x247e086e10db6 0x2cbc03e8bc91696))) (q (q (w 0x4400680470c72 0x3607180098016 0x1e4c034802701b9 0x2c004800d000e) (w 0xc017803a8013 0x2600487a08017 0x20c442789a705fd 0x2c343c2400d800e)) (q (w 0x2c0c62889f88023 0x12c051800f1b0e 0x9406780a100de 0x1c33681090082) (w 0x4e3ba82f70f32 0x4400082dd0019 0x2400987a30f32 0x32a000c0ab0006)))) (q (q (q (w 0x164c41f8e41116e 0x8c5a58937008e 0x18e403e800905ee 0x1f40048b0b0002) (w 0x90400340018f32 0x2c3400440018002 0x12a40008007808e 0x37c0144001800e)) (q (w 0x2600080ae800f 0x1e92006c7a3000a 0x1cc4ca40118002 0x182009c09f001e) (w 0xfc46380c1054a 0x4c0d282ab054e 0xa92009c05b003a 0x11401c800f007e))) (q (q (w 0x3e94263400f80b6 0x660a08114802f 0xaac46380c1001d 0x16c00e81a7054e) (w 0x4c04d8006801f 0x4405a800f0a5e 0x18a003c0010006 0x1e008800708a2)) (q (w 0x1e6a007c0010169 0xd4007800d01a6 0x231c1ed80d4801b 0x2c036829f11be) (w 0x8402d80a5017e 0x3400885050166 0x2e0078775000e 0x2043c981250156)))))) (q (q (q (q (w 0xacc2ac400d8f36 0x14a41848627095e 0x18f41588b570b8a 0x114c58484f30f3e) (w 0xbfc117823105ba 0x3c9c3ce89ab1702 0x6d400587990156 0x1c008800d00fa)) (q (w 0x7c3d080030002 0x405a8795001a 0xa740028014801b 0x1607180110f36) (w 0x143cd907b000d 0x1600080b5001a 0xdc00383810f89 0x3c3ba80ad1e86))) (q (q (w 0x70a007c0050022 0x113c11782671212 0x39d40ca81ab03d6 0xeb4314864d09b6) (w 0x177424f886f0d0e 0x4e0038ccd00b6 0x1e72007c00f01c5 0x4055879f03ee)) (q (w 0x6a400940158006 0x4441be8009002a 0x14008800d001e 0x1a40499054800b) (w 0x44003806b0f26 0x1e84006800f000a 0x2604181ce800b 0x3600080070006)))) (q (q (q (w 0x1f40028b0b000d 0x344e980b4801f 0x2a006c0010016 0x1c00180010012) (w 0x4e00787928013 0x5604f84810075 0x1c00280570015 0x1f5c04d80148037)) (q (w 0x1400d8815101a 0x16c00680b5001e 0xe00080030012 0x3d4c00b80190ec5) (w 0x3c009801100aa 0x16c001800b016a 0x3d4c08b40018002 0x16c000806b0022))) (w 0x1144003800b001e 0x403180108003 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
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
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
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
  have u27 := (R u91 Z1341 91)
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
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4124,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1109 85),Z2022,Z2875⟩,⟨Z180,(R u121 Z1268 121),(R (R Z2219 u108 108) u123 123),(R (R Z3258 u123 123) u128 128)⟩,⟨(R u91 Z541 91),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2432 u79 79),Z3635⟩,⟨Z923,Z1822,Z2686,Z3930⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4152,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1166 85),Z2047,(R u57 Z2926 57)⟩,⟨Z292,(R (R Z1340 u92 92) u122 122),Z2325,Z3352⟩,⟨Z602,Z1727,(R Z2485 u128 128),Z3691⟩,⟨Z968,(R u37 Z1875 37),Z2771,(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z117 65),Z1197,(R u57 Z2076 57),(R u57 Z3118 57)⟩,⟨Z402,(R u85 Z1488 85),(R u14 Z2348 14),Z3488⟩,⟨(R u14 Z788 14),Z1758,Z2580,Z3817⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1934 101),(R Z2803 u117 117),Z4039⟩⟩,⟨⟨Z156,Z1221,(R (R Z2164 u108 108) u122 122),Z3204⟩,⟨Z489,Z1562,Z2387,Z3525⟩,⟨(R (R Z825 u78 78) u79 79),Z1796,Z2626,Z3903⟩,⟨(R u21 Z1050 21),(R u37 Z1974 37),Z2839,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4131,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1128,Z2028,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z184,(R u121 Z1280 121),Z2276,(R Z3263 u123 123)⟩,⟨(R u91 Z548 91),Z1640,Z2439,Z3644⟩,⟨Z927,(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2695 u124 124),Z3936⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4167,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1170 85),Z2051,(R u121 Z2939 121)⟩,⟨Z333,(R (R (R u91 Z1390 91) u92 92) u123 123),(R u14 Z2333 14),Z3375⟩,⟨(R (R Z615 u92 92) u108 108),(R Z1734 u33 33),(R u57 Z2490 57),Z3752⟩,⟨Z972,(R u101 Z1891 101),(R Z2778 u53 53),Z4019⟩⟩,⟨⟨(R u65 Z127 65),Z1202,(R u121 Z2100 121),(R u121 Z3138 121)⟩,⟨Z406,Z1527,Z2358,Z3496⟩,⟨(R u14 Z792 14),(R Z1763 u97 97),(R Z2589 u122 122),Z3823⟩,⟨Z1018,(R u101 Z1939 101),Z2812,Z4043⟩⟩,⟨⟨Z160,Z1225,(R (R Z2169 u108 108) u122 122),(R Z3209 u122 122)⟩,⟨Z501,Z1583,Z2399,Z3550⟩,⟨Z894,Z1800,(R Z2641 u123 123),Z3909⟩,⟨(R u85 Z1066 85),(R u101 Z1987 101),Z2849,Z4106⟩⟩⟩,⟨⟨⟨⟨Z35,Z4137,Z35,Z35⟩,(R u21 Z1133 21),Z2033,(R Z2906 u128 128)⟩,⟨Z188,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u37 Z2291 37),Z3321⟩,⟨Z565,(R (R Z1655 u92 92) u128 128),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3661⟩,⟨(R Z932 u81 81),Z1860,Z2753,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z90 1),Z1187,Z2056,(R u121 Z2943 121)⟩,⟨(R (R Z352 u69 69) u79 79),(R u21 Z1458 21),Z2340,Z3424⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1750,Z2541,Z3757⟩,⟨(R Z985 u81 81),(R u37 Z1907 37),Z2793,Z4025⟩⟩,⟨⟨Z139,Z1213,Z2117,(R Z3155 u117 117)⟩,⟨(R u65 Z434 65),Z1539,Z2369,Z3503⟩,⟨Z796,Z1773,Z2594,Z3865⟩,⟨(R Z1036 u92 92),Z1958,Z2816,Z4067⟩⟩,⟨⟨Z172,Z1230,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3231⟩,⟨(R Z508 u78 78),(R u91 Z1592 91),Z2409,Z3606⟩,⟨Z899,Z1810,(R Z2646 u123 123),Z3916⟩,⟨(R u21 Z1080 21),(R u101 Z1998 101),(R Z2853 u117 117),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4144,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1156 85),Z2043,(R Z2911 u128 128)⟩,⟨Z193,(R (R Z1336 u92 92) u122 122),(R u101 Z2313 101),Z3326⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1712,Z2476,Z3668⟩,⟨Z946,(R Z1868 u108 108),Z2767,(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z103 1),Z1192,Z2064,(R u57 Z3106 57)⟩,⟨(R Z375 u136 136),(R u85 Z1478 85),(R u14 Z2344 14),Z3430⟩,⟨(R (R u14 (R Z693 u10 10) 14) u142 142),Z1754,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3774⟩,⟨Z995,(R u37 Z1912 37),Z2797,Z4032⟩⟩,⟨⟨Z150,Z1217,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u65 Z443 65),(R Z1550 u78 78),(R Z2380 u78 78),Z3519⟩,⟨Z821,Z1785,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3895⟩,⟨(R Z1040 u92 92),(R u37 Z1969 37),(R Z2830 u53 53),Z4071⟩⟩,⟨⟨Z176,(R u57 Z1242 57),Z2207,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z516,Z1614,Z2416,Z3612⟩,⟨(R Z908 u17 17),(R Z1815 u97 97),Z2679,Z3923⟩,⟨(R u85 Z1104 85),Z2016,Z2859,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4125,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1110 85),Z2023,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z181,(R u121 Z1271 121),(R (R Z2220 u108 108) u123 123),(R (R Z3259 u123 123) u128 128)⟩,⟨Z542,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2434 u79 79),Z3639⟩,⟨Z924,Z1825,Z2689,Z3931⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4153,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1167 85),Z2048,(R u57 Z2927 57)⟩,⟨(R (R Z297 u69 69) u78 78),(R u91 Z1379 91),Z2329,Z3359⟩,⟨(R Z612 u92 92),Z1728,(R (R Z2486 u108 108) u128 128),Z3694⟩,⟨Z969,(R u37 Z1879 37),Z2773,(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z118 65),Z1199,(R u57 Z2080 57),(R Z3129 u53 53)⟩,⟨Z403,(R u85 Z1490 85),(R u14 Z2349 14),Z3489⟩,⟨(R u14 Z789 14),(R Z1759 u97 97),Z2583,Z3818⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1936 101),(R Z2804 u117 117),Z4040⟩⟩,⟨⟨Z157,Z1222,(R (R Z2166 u108 108) u122 122),(R (R Z3205 u122 122) u128 128)⟩,⟨Z495,(R (R Z1574 u15 15) u27 27),Z2388,Z3545⟩,⟨(R (R Z826 u78 78) u79 79),Z1797,Z2630,Z3906⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1983 u167 167),Z2840,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4132,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1129,Z2029,Z2888⟩,⟨Z185,Z1288,(R u37 Z2278 37),Z3317⟩,⟨(R u91 Z554 91),Z1646,Z2444,Z3645⟩,⟨Z928,(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2697 u124 124),Z3938⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1171 85),Z2052,(R u121 Z2940 121)⟩,⟨Z336,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2335,Z3378⟩,⟨(R (R Z616 u92 92) u108 108),(R Z1735 u33 33),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3754⟩,⟨(R u91 Z980 91),(R u101 Z1895 101),Z2790,Z4022⟩⟩,⟨⟨(R u65 Z128 65),Z1203,(R u121 Z2102 121),(R u121 Z3143 121)⟩,⟨(R u1 Z417 1),Z1530,Z2361,Z3498⟩,⟨(R u14 Z793 14),Z1765,(R Z2591 u122 122),Z3824⟩,⟨Z1019,(R u101 Z1940 101),Z2813,Z4046⟩⟩,⟨⟨Z161,Z1226,Z2170,(R (R Z3210 u122 122) u128 128)⟩,⟨Z505,(R u91 Z1584 91),(R Z2404 u15 15),Z3551⟩,⟨Z896,Z1801,(R Z2642 u123 123),Z3910⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1995 101),Z2850,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4139,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1140 21),Z2034,(R Z2907 u128 128)⟩,⟨Z189,(R (R (R (R Z1313 u10 10) u30 30) u58 58) u154 154),(R u101 Z2304 101),Z3322⟩,⟨(R (R (R Z587 u10 10) u44 44) u140 140),(R Z1656 u128 128),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3663⟩,⟨(R Z934 u81 81),(R Z1865 u108 108),Z2764,(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z91 1),Z1189,Z2057,(R u121 Z2944 121)⟩,⟨Z365,(R u21 Z1461 21),Z2341,Z3425⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1751,Z2548,Z3765⟩,⟨Z989,(R u37 Z1908 37),Z2794,Z4026⟩⟩,⟨⟨Z141,Z1214,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3158⟩,⟨(R u65 Z437 65),Z1541,Z2372,Z3505⟩,⟨Z797,Z1774,Z2606,Z3866⟩,⟨(R Z1037 u92 92),(R u37 Z1959 37),Z2823,Z4068⟩⟩,⟨⟨Z173,Z1231,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z510 u78 78),(R u91 Z1597 91),Z2411,Z3608⟩,⟨Z901,Z1811,Z2674,Z3917⟩,⟨(R u21 Z1082 21),(R u101 Z2000 101),(R Z2855 u117 117),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4146,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1157 85),Z2044,(R u57 Z2923 57)⟩,⟨(R Z270 u5 5),(R (R Z1337 u92 92) u122 122),(R u101 Z2316 101),Z3327⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1723,(R (R Z2482 u108 108) u128 128),Z3670⟩,⟨(R (R Z957 u17 17) u27 27),(R Z1869 u108 108),Z2768,(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z104 1),Z1193,(R u57 Z2067 57),(R u57 Z3111 57)⟩,⟨Z396,(R u85 Z1481 85),(R u14 Z2345 14),Z3445⟩,⟨(R (R (R u14 (R Z694 u10 10) 14) u30 30) u142 142),Z1755,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3810⟩,⟨Z1001,(R u37 Z1913 37),Z2798,Z4033⟩⟩,⟨⟨Z151,Z1218,Z2148,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u65 Z447 65),(R Z1551 u78 78),Z2382,Z3521⟩,⟨Z822,(R Z1787 u33 33),(R (R (R Z2616 u52 52) u59 59) u179 179),(R (R Z3897 u15 15) u79 79)⟩,⟨(R Z1041 u92 92),(R u37 Z1970 37),(R Z2832 u53 53),Z4072⟩⟩,⟨⟨Z177,(R u57 Z1245 57),Z2211,Z3251⟩,⟨Z521,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2420,Z3613⟩,⟨Z920,(R Z1817 u97 97),Z2680,Z3925⟩,⟨(R u85 Z1106 85),Z2017,Z2862,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4126,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1111 85),Z2025,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z182,(R u121 (R u91 Z1274 91) 121),(R (R Z2221 u108 108) u123 123),(R (R Z3260 u123 123) u128 128)⟩,⟨(R u91 Z546 91),Z1634,Z2435,Z3641⟩,⟨Z925,Z1831,Z2692,Z3932⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4163,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1168 85),Z2049,(R u57 Z2928 57)⟩,⟨(R (R Z298 u69 69) u78 78),(R u91 Z1384 91),Z2330,Z3372⟩,⟨(R Z613 u108 108),Z1729,(R (R Z2487 u108 108) u128 128),Z3749⟩,⟨(R u91 Z970 91),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2776 u53 53),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z125 65),Z1200,(R u121 Z2093 121),(R u121 Z3132 121)⟩,⟨Z404,(R u85 Z1493 85),Z2350,Z3491⟩,⟨(R u14 Z790 14),(R Z1760 u97 97),Z2586,Z3820⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1937 101),Z2806,Z4041⟩⟩,⟨⟨Z158,Z1223,(R (R Z2167 u108 108) u122 122),(R (R Z3206 u122 122) u128 128)⟩,⟨Z499,(R (R Z1579 u15 15) u27 27),Z2390,Z3546⟩,⟨(R (R Z827 u78 78) u79 79),Z1798,Z2632,Z3907⟩,⟨(R u85 Z1060 85),(R u101 Z1985 101),Z2841,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4133,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1130 21),Z2030,Z2889⟩,⟨Z186,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u37 Z2284 37),Z3318⟩,⟨(R u91 Z558 91),(R Z1653 u92 92),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3649⟩,⟨Z929,(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z2698 u124 124),Z3939⟩⟩,⟨⟨Z87,Z1180,Z2054,(R u121 Z2941 121)⟩,⟨(R (R Z347 u69 69) u79 79),(R (R (R u91 Z1392 91) u92 92) u123 123),(R u14 Z2336 14),Z3384⟩,⟨(R (R Z617 u92 92) u108 108),(R Z1737 u33 33),(R u121 Z2516 121),Z3755⟩,⟨Z981,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2791,Z4023⟩⟩,⟨⟨(R u65 Z129 65),Z1205,(R u121 Z2106 121),(R u121 Z3144 121)⟩,⟨(R u1 Z420 1),Z1533,Z2366,Z3500⟩,⟨Z794,Z1770,(R Z2592 u122 122),Z3825⟩,⟨Z1027,(R u101 Z1941 101),Z2814,Z4048⟩⟩,⟨⟨Z163,Z1227,Z2185,Z3211⟩,⟨(R Z506 u78 78),(R u91 Z1586 91),(R Z2406 u15 15),Z3557⟩,⟨Z897,Z1808,(R Z2644 u123 123),Z3911⟩,⟨Z1076,(R u101 Z1996 101),Z2851,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4140,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1142 21),Z2035,(R Z2909 u128 128)⟩,⟨Z190,(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R u101 Z2310 101),Z3323⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R (R Z1657 u92 92) u128 128),Z2465,Z3665⟩,⟨Z936,(R Z1866 u108 108),Z2765,(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z92 1),Z1190,Z2060,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z366,(R u21 Z1462 21),(R u14 Z2342 14),Z3427⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1752,Z2551,Z3769⟩,⟨Z990,(R u37 Z1910 37),Z2795,Z4027⟩⟩,⟨⟨Z146,Z1215,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z440 65),Z1544,(R Z2377 u78 78),Z3506⟩,⟨(R Z802 u15 15),Z1775,Z2610,Z3868⟩,⟨Z1038,(R u37 Z1960 37),Z2824,Z4069⟩⟩,⟨⟨Z174,Z1232,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z511 u78 78),(R Z1603 u79 79),Z2413,Z3610⟩,⟨Z903,(R Z1813 u97 97),Z2676,(R (R Z3919 u15 15) u79 79)⟩,⟨(R u21 Z1083 21),Z2009,(R Z2856 u117 117),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4147,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1158 85),Z2045,(R u57 Z2924 57)⟩,⟨Z285,(R (R Z1338 u92 92) u122 122),(R u101 Z2317 101),Z3328⟩,⟨Z592,Z1724,(R Z2483 u108 108),Z3689⟩,⟨(R (R Z962 u17 17) u27 27),(R Z1870 u108 108),Z2769,(R (R Z3973 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z115 65),Z1195,(R u57 Z2070 57),(R u57 Z3112 57)⟩,⟨Z399,(R u85 Z1482 85),Z2346,Z3446⟩,⟨(R (R (R u14 (R Z696 u10 10) 14) u30 30) u142 142),Z1756,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3811⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1932 101),Z2799,Z4035⟩⟩,⟨⟨Z152,Z1219,Z2152,Z3192⟩,⟨Z455,Z1553,Z2383,Z3522⟩,⟨Z823,(R Z1788 u33 33),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3900⟩,⟨(R u21 Z1044 21),(R u37 Z1971 37),Z2837,Z4075⟩⟩,⟨⟨Z178,(R (R Z1256 u17 17) u27 27),Z2214,Z3252⟩,⟨(R (R Z533 u15 15) u27 27),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2425,Z3632⟩,⟨Z921,Z1818,Z2683,Z3928⟩,⟨(R u85 Z1107 85),Z2019,Z2863,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4129,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1112 85),Z2026,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z183,(R u121 (R u91 Z1277 91) 121),(R Z2222 u123 123),(R (R Z3262 u123 123) u128 128)⟩,⟨Z547,Z1635,Z2437,Z3642⟩,⟨Z926,(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2694 u124 124),Z3933⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4164,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1169 85),Z2050,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z326 u5 5) u15 15),(R (R (R u91 Z1389 91) u92 92) u123 123),Z2332,Z3373⟩,⟨(R (R Z614 u92 92) u108 108),Z1732,Z2488,Z3750⟩,⟨(R u91 Z971 91),(R u101 Z1889 101),(R Z2777 u53 53),Z4017⟩⟩,⟨⟨(R u65 Z126 65),Z1201,(R u121 Z2096 121),(R u121 Z3137 121)⟩,⟨Z405,Z1496,Z2356,Z3495⟩,⟨(R u14 Z791 14),(R Z1761 u97 97),(R Z2588 u122 122),Z3821⟩,⟨Z1016,(R u101 Z1938 101),Z2811,Z4042⟩⟩,⟨⟨Z159,Z1224,(R Z2168 u122 122),(R (R Z3207 u122 122) u128 128)⟩,⟨Z500,(R u91 Z1580 91),Z2394,Z3547⟩,⟨Z883,Z1799,Z2639,Z3908⟩,⟨(R u85 Z1062 85),(R u101 Z1986 101),Z2842,Z4105⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4134,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1131 21),Z2031,Z2901⟩,⟨Z187,(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R u37 Z2287 37),Z3319⟩,⟨(R Z560 u79 79),(R (R Z1654 u92 92) u128 128),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3651⟩,⟨(R Z930 u81 81),Z1854,(R Z2699 u124 124),(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨Z88,Z1182,Z2055,(R u121 Z2942 121)⟩,⟨(R (R Z348 u69 69) u79 79),(R (R u91 Z1393 91) u123 123),(R u14 Z2339 14),Z3422⟩,⟨(R (R Z644 u5 5) u15 15),Z1749,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3756⟩,⟨(R u91 Z982 91),(R u37 Z1906 37),Z2792,Z4024⟩⟩,⟨⟨(R u65 Z130 65),Z1206,(R Z2112 u97 97),(R u121 Z3150 121)⟩,⟨(R u1 Z421 1),Z1537,Z2367,Z3501⟩,⟨Z795,Z1771,(R Z2593 u122 122),Z3854⟩,⟨Z1031,Z1957,Z2815,Z4049⟩⟩,⟨⟨Z164,Z1228,Z2188,Z3225⟩,⟨(R Z507 u78 78),Z1588,(R Z2408 u15 15),Z3560⟩,⟨Z898,Z1809,(R Z2645 u123 123),Z3914⟩,⟨(R u21 Z1077 21),(R u101 Z1997 101),Z2852,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4141,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1144 21),Z2042,(R Z2910 u128 128)⟩,⟨Z192,Z1331,(R u101 Z2311 101),Z3325⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R (R Z1658 u92 92) u128 128),Z2470,Z3666⟩,⟨Z943,Z1867,Z2766,(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z102 1),Z1191,Z2061,Z3105⟩,⟨Z372,(R u85 Z1475 85),Z2343,Z3428⟩,⟨(R (R (R u14 (R Z692 u10 10) 14) u30 30) u142 142),Z1753,Z2560,Z3773⟩,⟨Z992,(R u37 Z1911 37),Z2796,Z4030⟩⟩,⟨⟨Z149,Z1216,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u65 Z441 65),(R Z1547 u78 78),(R Z2379 u78 78),Z3517⟩,⟨Z820,Z1782,Z2613,Z3871⟩,⟨(R Z1039 u92 92),(R u37 Z1961 37),(R Z2829 u53 53),Z4070⟩⟩,⟨⟨Z175,Z1235,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z512,Z1606,Z2414,Z3611⟩,⟨(R Z906 u17 17),(R Z1814 u97 97),Z2677,Z3922⟩,⟨(R u85 Z1103 85),Z2011,(R Z2858 u117 117),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4150,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1159 85),Z2046,(R u57 Z2925 57)⟩,⟨Z289,(R Z1339 u122 122),(R u101 Z2322 101),Z3351⟩,⟨Z596,Z1726,(R (R Z2484 u108 108) u128 128),Z3690⟩,⟨(R u91 Z967 91),(R u37 Z1873 37),Z2770,(R (R Z3974 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z116 65),Z1196,(R u57 Z2074 57),(R u57 Z3117 57)⟩,⟨Z401,(R u85 Z1487 85),(R u14 Z2347 14),Z3470⟩,⟨Z777,Z1757,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3816⟩,⟨(R (R Z1012 u52 52) u148 148),(R u101 Z1933 101),(R Z2802 u117 117),Z4038⟩⟩,⟨⟨Z155,Z1220,Z2161,Z3193⟩,⟨Z488,Z1557,Z2385,Z3524⟩,⟨(R (R Z824 u78 78) u79 79),(R Z1791 u33 33),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3901⟩,⟨(R u21 Z1046 21),(R u37 Z1972 37),Z2838,Z4077⟩⟩,⟨⟨Z179,(R u121 (R u91 Z1265 91) 121),(R (R Z2217 u108 108) u123 123),Z3257⟩,⟨(R (R Z538 u15 15) u27 27),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2430 u79 79),Z3633⟩,⟨Z922,Z1819,Z2685,Z3929⟩,⟨(R u85 Z1108 85),Z2021,Z2869,Z4123⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
