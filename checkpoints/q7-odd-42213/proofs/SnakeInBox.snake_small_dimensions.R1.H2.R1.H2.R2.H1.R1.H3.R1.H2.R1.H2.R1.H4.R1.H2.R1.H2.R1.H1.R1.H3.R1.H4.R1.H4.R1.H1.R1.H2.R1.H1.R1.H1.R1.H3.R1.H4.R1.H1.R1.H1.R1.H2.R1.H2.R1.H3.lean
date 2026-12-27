import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16912679036) (lf 57349) (lf 57349)) (lf 128105521160359) (lf 3984911095072614285324) (lf 8389501005)) (node (node (lf 11342651529) (lf 123159664394326) (lf 11342651529) (lf 11342651529)) (lf 16040583343) (lf 50583239802900) (lf 16443416757)) (node (lf 14295670933) (lf 4228341787) (lf 14832853205) (lf 3260675)) (node (lf 319523) (lf 125907840311429) (lf 55531981545509) (lf 3244363))) (node (node (node (lf 2483101701) (lf 15435874339) (lf 2483101701) (lf 2483101701)) (lf 483363) (lf 5302181903) (lf 8523735119)) (node (node (lf 13892706439) (lf 138553766936676) (lf 13892706439) (lf 13892706439)) (lf 401425) (lf 9076798002144061571270) (lf 17114816731)) (node (lf 119309428007063) (lf 8389107757) (lf 53332690001999) (lf 3326229)) (node (lf 88253503491431971867082756) (lf 118211393151111) (lf 9003074085041038983332) (lf 3293535))) (node (node (node (lf 2617319431) (lf 126455112319016) (lf 2617319431) (lf 2617319431)) (lf 3020201997) (lf 5436465169) (lf 60480388137008)) (node (lf 3422724115) (lf 1482805) (lf 1008925627905638552) (lf 141304224522429)) (node (lf 12550627475) (lf 8523341871) (lf 17114603743) (lf 3227941)) (node (lf 8412526040113556504708) (lf 14564335753) (lf 9076843046387410583718) (lf 3187075))) (node (node (node (lf 1188972292462395396) (lf 14362894422) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 4228259887) (lf 6107603027) (lf 2056439)) (node (lf 1243039678052057092) (lf 9002857885867424645268) (lf 9224371956933029675162) (lf 141304358756543)) (node (lf 14966546583) (lf 1728707) (lf 53332622835744) (lf 3326269)) (node (lf 783718705347707014) (lf 1925325) (lf 15638257833) (lf 126453501706256)))) (node (node (node (node (lf 1106053) (lf 12080021539) (lf 1106053) (lf 1106053)) (lf 101716168319113) (lf 14832738501) (lf 68726792429613)) (node (node (lf 112709673787525) (lf 15772336214) (lf 112709673787525) (lf 112709673787525)) (lf 3288719401) (lf 9003002018649834406084) (lf 16577781975)) (node (lf 5838659591) (lf 12685107355) (lf 15101305045) (lf 3350935)) (node (lf 1368227) (lf 56630687948871) (lf 486445941139456068) (lf 3178833))) (node (node (node (lf 4630814725) (lf 1335403) (lf 4630814725) (lf 4630814725)) (lf 1925293) (lf 14966989007) (lf 110621361574202983892762670)) (node (node (lf 44532435656713) (lf 138553901154406) (lf 44532435656713) (lf 44532435656713)) (lf 97318457409704) (lf 9076798002144061472918) (lf 68727732019293)) (node (lf 828746454143238280) (lf 139100906021045) (lf 69825364418639) (lf 3326231)) (node (lf 95119098552453) (lf 14027382981) (lf 61029808365639) (lf 3195235))) (node (node (node (lf 4765048839) (lf 139649252048936) (lf 4765048839) (lf 4765048839)) (lf 11879686309) (lf 6510223377) (lf 1007715)) (node (lf 10134659219) (lf 32988906012692) (lf 8255152219) (lf 9445872513900345000124)) (node (lf 14832328845) (lf 17114325167) (lf 140202699579599) (lf 3211559)) (node (lf 56628003282983) (lf 1044953874094915720) (lf 7047274597) (lf 3309947))) (node (node (node (lf 92919001325703) (lf 1597547) (lf 92919001325703) (lf 92919001325703)) (lf 7449468967) (lf 12470404365078758055954) (lf 2056419)) (node (lf 117108257235091) (lf 4228177943) (lf 68725718605909) (lf 9445881521099197104318)) (node (lf 12819030159) (lf 46734412128261) (lf 1013431976714764496) (lf 3227973)) (node (lf 26940786663461) (lf 1794243) (lf 893035) (lf 1245219)))) (node (node (node (node (lf 1204359) (lf 14227767331) (lf 1204359) (lf 1204359)) (lf 128104984289417) (lf 15906480269) (lf 130307497500845)) (node (node (lf 13758472325) (lf 126458870415456) (lf 13758472325) (lf 13758472325)) (lf 3288703017) (lf 9003002017000365523092) (lf 8389615675)) (node (lf 10268893319) (lf 12550824091) (lf 139103053717709) (lf 3293449)) (node (lf 29140078370853) (lf 1468229558850871302) (lf 486445941139210276) (lf 3244381))) (node (node (node (lf 13221568645) (lf 17046683683) (lf 13221568645) (lf 13221568645)) (lf 1532067) (lf 16040714439) (lf 140203773255855)) (node (node (lf 114910844559501) (lf 17046683755) (lf 114910844559501) (lf 114910844559501)) (lf 3959857203) (lf 119311441764505) (lf 68727664902236)) (node (lf 972878684850667656) (lf 16980091061) (lf 123710025195735) (lf 3326235)) (node (lf 125905424130181) (lf 15638077639) (lf 495453140528414790) (lf 3178861))) (node (node (node (lf 11208351879) (lf 123157382692916) (lf 11208351879) (lf 11208351879)) (lf 11611185293) (lf 123709085573265) (lf 811059)) (node (lf 14161207443) (lf 99517816152213) (lf 4501428942933745877018) (lf 2089087)) (node (lf 103364428988556) (lf 4228259873) (lf 9371954918371161194702) (lf 3162411)) (node (lf 6912598055) (lf 745549) (lf 7047274537) (lf 10939924496))) (node (node (node (lf 92918464454789) (lf 117661971955796) (lf 92918464454789) (lf 92918464454789)) (lf 11879702695) (lf 14698602707) (lf 1859763)) (node (lf 10268876933) (lf 4161060886) (lf 68725718556749) (lf 17249059068)) (node (lf 122056126677134) (lf 14295867589) (lf 1153045214430691536) (lf 3162439)) (node (lf 468400752277372936) (lf 5436448837) (lf 1941739) (lf 1597592)))) (node (node (node (node (lf 1597587) (lf 15033172003) (lf 1597587) (lf 1597587)) (lf 8560118005452542083208) (lf 6376005711) (lf 1957999)) (node (node (lf 113809185431687) (lf 139653010145376) (lf 113809185431687) (lf 113809185431687)) (lf 401453) (lf 51682885648454) (lf 114248139091603012690067514)) (node (lf 14429642887) (lf 8389107771) (lf 9298167940976811344076) (lf 3178773)) (node (lf 55528088969221) (lf 15503909063) (lf 9003074085041039229092) (lf 3162463))) (node (node (node (lf 13221666949) (lf 116559507521576) (lf 13221666949) (lf 13221666949)) (lf 3288703013) (lf 8781650092566125265038) (lf 7449976913)) (node (lf 936845489248256136) (lf 12550840499) (lf 15101272277) (lf 139105067180221)) (node (lf 1269907) (lf 516155) (lf 140202833862871) (lf 3277089)) (node (lf 125906229436549) (lf 14564335813) (lf 131407143297191) (lf 3285391))) (node (node (node (lf 7305658333200028598407) (lf 15772057652) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218125) (lf 15101206673) (lf 2056437)) (node (lf 1220629) (lf 9002857885867424759972) (lf 14832853147) (lf 69827176546366)) (node (lf 990895282450497676) (lf 4161142816) (lf 53332689952801) (lf 3309867)) (node (lf 96218610196615) (lf 876635) (lf 7047258153) (lf 116557896908816))) (node (node (node (lf 11342520453) (lf 14227955796) (lf 11342520453) (lf 11342520453)) (lf 12819226791) (lf 1744981) (lf 16980549845)) (node (lf 117108257235077) (lf 12416516248) (lf 123709890978005) (lf 3187075)) (node (lf 6509830161) (lf 14295801989) (lf 15504023779) (lf 3293511)) (node (lf 128104447402149) (lf 7315497029) (lf 1941613) (lf 15302066276))))) (node (node (node (node (node (lf 155653) (lf 17046896766) (lf 155653) (lf 155653)) (lf 101716705222821) (lf 14027432133) (lf 8389500973)) (node (node (lf 1206988890464952324) (lf 125358687682646) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 16040452239) (lf 46734747664404) (lf 1135041811574325428)) (node (lf 117110136283269) (lf 8254906427) (lf 16980353243) (lf 3293443)) (node (lf 417827) (lf 125908377182341) (lf 59930430971973) (lf 3260747))) (node (node (node (lf 4630585349) (lf 15436374118) (lf 4630585349) (lf 4630585349)) (lf 10994736881380318609442) (lf 7449862223) (lf 8523735087)) (node (node (lf 13892968591) (lf 139653278580836) (lf 13892968591) (lf 13892968591)) (lf 97318524493969) (lf 8191327264458147414166) (lf 17114816699)) (node (lf 101715094446217) (lf 68723570810925) (lf 69825498701911) (lf 3211543)) (node (lf 88255274378863047984037892) (lf 127007486173319) (lf 1892455) (lf 3318163))) (node (node (node (lf 4764803079) (lf 11275165736) (lf 4764803079) (lf 4764803079)) (lf 7315234853) (lf 6510223437) (lf 60480387940400)) (node (lf 5570207763) (lf 33538661834773) (lf 1794139) (lf 139104127525053)) (node (lf 14698111123) (lf 8523341883) (lf 140202699612375) (lf 3260709)) (node (lf 1368103) (lf 1044953874766020804) (lf 9076870068535266164902) (lf 3195259))) (node (node (node (lf 84122371432583) (lf 15033983072) (lf 84122371432583) (lf 84122371432583)) (lf 7449485359) (lf 5704933395) (lf 2023651)) (node (lf 1243039680132456452) (lf 4228276263) (lf 1810525) (lf 9445881521099734106334)) (node (lf 12819062927) (lf 1859779) (lf 53332488618016) (lf 3350935)) (node (lf 8486285992611741450374) (lf 1695939) (lf 15638241449) (lf 15771762704)))) (node (node (node (node (lf 1204357) (lf 12080930868) (lf 1204357) (lf 1204357)) (lf 128104447385737) (lf 15906480325) (lf 110016824868412175078228012)) (node (node (lf 11611021453) (lf 138552827412566) (lf 11611021453) (lf 11611021453)) (lf 26941189333009) (lf 8117540287063797563540) (lf 2056315)) (node (lf 1252047976952643590) (lf 12819325107) (lf 139103322218701) (lf 3178761)) (node (lf 1466531) (lf 56630151012359) (lf 486445941139456036) (lf 3211601))) (node (node (node (lf 9463472261) (lf 1925283) (lf 9463472261) (lf 9463472261)) (lf 1433763) (lf 16040730831) (lf 140203773452495)) (node (node (lf 44533509398537) (lf 139653412798566) (lf 44533509398537) (lf 44533509398537)) (lf 97318457409680) (lf 9076798001593970114710) (lf 68727732019261)) (node (lf 972861642219094152) (lf 16980091067) (lf 12913153249393756520526) (lf 3162395)) (node (lf 125905692598437) (lf 14564253893) (lf 61029808365607) (lf 3228003))) (node (node (node (lf 10134560903) (lf 13087703092) (lf 10134560903) (lf 10134560903)) (lf 12685025453) (lf 12396644407632502292496) (lf 1007699)) (node (lf 10403094675) (lf 29140413874196) (lf 6376087635) (lf 9445872513899808129212)) (node (lf 12684796045) (lf 139650796044462) (lf 14967038159) (lf 3227943)) (node (lf 2751782919) (lf 1044953874766020744) (lf 7047274597) (lf 3342715))) (node (node (node (lf 10268778631) (lf 1925315) (lf 10268778631) (lf 10268778631)) (lf 4228243471) (lf 14430150867) (lf 2056403)) (node (lf 12147925139) (lf 4161159206) (lf 53332555767885) (lf 9445881518900173848766)) (node (lf 14966841495) (lf 55531042021381) (lf 1153045214564942040) (lf 3260741)) (node (lf 22542605918217) (lf 1925339) (lf 909419) (lf 1335448)))) (node (node (node (node (lf 1335431) (lf 14228414548) (lf 1335431) (lf 1335431)) (lf 6789194545579406164104) (lf 8707854109071898083468) (lf 139104127393965)) (node (node (lf 13758734477) (lf 15033262176) (lf 13758734477) (lf 13758734477)) (lf 26941055115281) (lf 9003002018649834291348) (lf 8523833435)) (node (lf 14429659287) (lf 9224227824150620029082) (lf 14832804045) (lf 3326217)) (node (lf 55528357437477) (lf 14430101703) (lf 130307766132933) (lf 3277149))) (node (node (node (lf 11074117765) (lf 17046986878) (lf 11074117765) (lf 11074117765)) (lf 1925307) (lf 13893165199) (lf 1144045712696983758)) (node (node (lf 792713258540826760) (lf 17047576702) (lf 792713258540826760) (lf 792713258540826760)) (lf 3557187603) (lf 15101272279) (lf 68727664902204)) (node (lf 972878684850651272) (lf 16980091053) (lf 140202833862875) (lf 3178785)) (node (lf 99517413499013) (lf 14027382921) (lf 495453140528414758) (lf 3309933))) (node (node (node (lf 13355835527) (lf 125356405981236) (lf 13355835527) (lf 13355835527)) (lf 15906218149) (lf 15101206733) (lf 679987)) (node (lf 12013756563) (lf 103916265447589) (lf 14967087323) (lf 69827243663455)) (node (lf 120956615032972) (lf 4094042145) (lf 1843297) (lf 3195179)) (node (lf 56628003266567) (lf 876621) (lf 7047274537) (lf 92368640737296))) (node (node (node (lf 9731907717) (lf 123159530176596) (lf 9731907717) (lf 9731907717)) (lf 12819243183) (lf 14430134419) (lf 1728691)) (node (lf 12147957909) (lf 101716973658265) (lf 12839366271999406669900) (lf 17249059040)) (node (lf 122058542629014) (lf 15369609413) (lf 1859683) (lf 3211591)) (node (lf 468400752277356552) (lf 6241787981) (lf 1958123) (lf 14228324436)))) (node (node (node (node (lf 873787397950718084) (lf 15033720928) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034123400) (lf 7449747535) (lf 8523735143)) (node (node (lf 11745239183) (lf 126459138850916) (lf 11745239183) (lf 11745239183)) (lf 3288670225) (lf 51682885648406) (lf 17114833147)) (node (lf 101715094462613) (lf 68723570860085) (lf 1826911) (lf 3227925)) (node (lf 29140078338053) (lf 14430036103) (lf 8707908163813707907236) (lf 3211615))) (node (node (node (lf 13221798021) (lf 117659019165736) (lf 13221798021) (lf 13221798021)) (lf 4094042157) (lf 1712209) (lf 7449976881)) (node (lf 936845489248239752) (lf 12148170899) (lf 123709622493337) (lf 141304224719069)) (node (lf 1532059) (lf 8523341883) (lf 15101321431) (lf 3293473)) (node (lf 6641602578041397330052) (lf 14027366537) (lf 9076870068535266394310) (lf 3309935))) (node (node (node (lf 1122313) (lf 138550545711156) (lf 1122313) (lf 1122313)) (lf 8707709976289488437388) (lf 1008921229322190992) (lf 2007267)) (node (lf 46732801122323) (lf 9002857885867424759956) (lf 14967070931) (lf 69827176415294)) (node (lf 120958896734348) (lf 4026925088) (lf 53332555735073) (lf 3326251)) (node (lf 127005338443943) (lf 1486246157188972620) (lf 860201) (lf 117657408552976))) (node (node (node (lf 92919001391241) (lf 15772319828) (lf 92919001391241) (lf 92919001391241)) (lf 11745419407) (lf 46734814781461) (lf 16980549813)) (node (lf 117110136316053) (lf 4228358203) (lf 139103322218715) (lf 3195139)) (node (lf 158336117121040) (lf 15369543813) (lf 1876069) (lf 3342663)) (node (lf 101716705222823) (lf 5167947789) (lf 8389501029) (lf 15436284006))))) (node (node (node (node (node (lf 155655) (lf 11274616867) (lf 155655) (lf 155655)) (lf 97318121808009) (lf 14832771277) (lf 7315497005)) (node (node (lf 1207006482650996740) (lf 126458199326806) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 8781505959783715618958) (lf 50583239688212) (lf 17114783975)) (node (lf 1237015) (lf 12819341499) (lf 123709890928845) (lf 3318163)) (node (lf 811043) (lf 8412670172895966150788) (lf 57731139018789) (lf 3293515))) (node (node (node (lf 2483200005) (lf 876579) (lf 2483200005) (lf 2483200005)) (lf 1433773) (lf 6375989263) (lf 69826438291535)) (node (node (lf 927837190414786694) (lf 15435915366) (lf 927837190414786694) (lf 927837190414786694)) (lf 97318390276241) (lf 9076798002144061571222) (lf 16846119099)) (node (lf 119309428007061) (lf 11658900734477227950124) (lf 69825498701903) (lf 3277079)) (node (lf 88255274414894044026257412) (lf 127008023044231) (lf 61029942616135) (lf 3342687))) (node (node (node (lf 2617434119) (lf 15771959336) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 53331750395921) (lf 60480119504944)) (node (lf 3422740499) (lf 33538661720085) (lf 6376104027) (lf 9445872513900345131228)) (node (lf 10403094669) (lf 8523341871) (lf 14967070935) (lf 3309861)) (node (lf 3154452519) (lf 972891882010476680) (lf 9076870067985174806694) (lf 3219847))) (node (node (node (lf 92918464454791) (lf 15302418532) (lf 92918464454791) (lf 92918464454791)) (lf 4228243495) (lf 6107619411) (lf 2023635)) (node (lf 10268876947) (lf 4228276247) (lf 53332555817045) (lf 9445881521099734106302)) (node (lf 14966546575) (lf 1613893) (lf 141302345490649) (lf 3178821)) (node (lf 1035923583015338118) (lf 1794255) (lf 128108541542568) (lf 138548129792016)))) (node (node (node (node (lf 1335429) (lf 1597475) (lf 1335429) (lf 1335429)) (lf 101716705222793) (lf 13758931085) (lf 139104127590605)) (node (node (lf 13758505101) (lf 139652339056726) (lf 13758505101) (lf 13758505101)) (lf 3288719401) (lf 9003002018649834406036) (lf 8523849851)) (node (lf 10268893331) (lf 12819325083) (lf 15101305037) (lf 3211529)) (node (lf 1859747) (lf 56630687883271) (lf 468429893160960036) (lf 3277139))) (node (node (node (lf 10000343173) (lf 16912449571) (lf 10000343173) (lf 10000343173)) (lf 1532079) (lf 14027448463) (lf 140203773452463)) (node (node (lf 2951695233922430500872) (lf 16912449643) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 1466419) (lf 123709622509781) (lf 68727731888189)) (node (lf 972878684850667668) (lf 12685058221) (lf 12913288357932669026382) (lf 3277083)) (node (lf 99517145063557) (lf 15637995717) (lf 56631493189671) (lf 3309923))) (node (node (node (lf 11208302727) (lf 116560312827956) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 15101206735) (lf 1007667)) (node (lf 10403111059) (lf 32988905898004) (lf 8255168603) (lf 9335178535360133824700)) (node (lf 14832279693) (lf 4228358193) (lf 17114587351) (lf 3309863)) (node (lf 6912548903) (lf 1044953874766004360) (lf 57731273498665) (lf 10201726992))) (node (node (node (lf 11342520455) (lf 16913031292) (lf 11342520455) (lf 11342520455)) (lf 7449600047) (lf 14698586323) (lf 2056371)) (node (lf 14295408787) (lf 4161159190) (lf 68725987057749) (lf 9408965512754617893054)) (node (lf 14966841487) (lf 1459212463857246212) (lf 1153045214564942032) (lf 3293509)) (node (lf 468400752277372964) (lf 1053962173398220994) (lf 876643) (lf 11275534376)))) (node (node (node (node (lf 1597575) (lf 14362001443) (lf 1597575) (lf 1597575)) (lf 8560118009301034123428) (lf 1695823) (lf 1067481769849749676)) (node (node (lf 918828891648401540) (lf 15772418144) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288703017) (lf 1761367) (lf 8523833403)) (node (lf 118207768879239) (lf 1548349) (lf 16980353237) (lf 3178765)) (node (lf 29139809902597) (lf 15503843527) (lf 130307497435301) (lf 3293533))) (node (node (node (lf 13221601413) (lf 98967321215016) (lf 13221601413) (lf 13221601413)) (lf 1053944579064430754) (lf 16040845519) (lf 1076488969238724782)) (node (node (lf 936828446616682632) (lf 139654889193596) (lf 936828446616682632) (lf 936828446616682632)) (lf 483379) (lf 123709622509721) (lf 68727664771132)) (node (lf 155035032051730) (lf 1135011022429913260) (lf 15101321435) (lf 3211553)) (node (lf 125906229502117) (lf 15638143175) (lf 468430992672604198) (lf 3342701))) (node (node (node (lf 11208417415) (lf 126455917625396) (lf 11208417415) (lf 11208417415)) (lf 12684992653) (lf 14027432081) (lf 67076786634802)) (node (lf 14161240211) (lf 103915996881045) (lf 14832853203) (lf 69827243532351)) (node (lf 120958896783508) (lf 4161241136) (lf 53332690051153) (lf 3244331)) (node (lf 6912532487) (lf 745551) (lf 860261) (lf 98965710602256))) (node (node (node (lf 92919001325701) (lf 125358553464916) (lf 92919001325701) (lf 92919001325701)) (lf 11879702671) (lf 14698569875) (lf 9224480056518695862450)) (node (lf 14295441557) (lf 12416614568) (lf 12839492374438441861196) (lf 17249042656)) (node (lf 122058542629006) (lf 13758931077) (lf 6913040483) (lf 3227975)) (node (lf 97318121824421) (lf 7315529805) (lf 1925347) (lf 14362542166)))) (node (node (node (node (lf 1089541) (lf 15301640227) (lf 1089541) (lf 1089541)) (lf 8560118009301034107016) (lf 6375989319) (lf 7449927759)) (node (node (lf 13892722831) (lf 15301697636) (lf 13892722831) (lf 13892722831)) (lf 401449) (lf 47834259308566) (lf 16980599003)) (node (lf 119307280507029) (lf 4094074925) (lf 53332690034775) (lf 3277077)) (node (lf 55528894341157) (lf 15503777927) (lf 9003056068993060733092) (lf 3244383))) (node (node (node (lf 7231862348606289805445) (lf 123156577386536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315267629) (lf 6510223439) (lf 7315529777)) (node (lf 1204243) (lf 12550824083) (lf 14564368537) (lf 141304224653533)) (node (lf 1794203) (lf 516143) (lf 140202833862863) (lf 3178789)) (node (lf 8412526040113757855906) (lf 14564237449) (lf 9076870068535266394278) (lf 3342703))) (node (node (node (lf 22541129293829) (lf 139650057355316) (lf 22541129293829) (lf 22541129293829)) (lf 1433647) (lf 1728595) (lf 2007251)) (node (lf 46732801122309) (lf 9002839869819446395028) (lf 14967070875) (lf 69826371108926)) (node (lf 10403111055) (lf 1614019) (lf 53332622934096) (lf 3178813)) (node (lf 127004935774343) (lf 1695949) (lf 15638257893) (lf 123154966773776))) (node (node (node (lf 10268844169) (lf 138552693194836) (lf 10268844169) (lf 10268844169)) (lf 16040452263) (lf 51132995510293) (lf 16443547861)) (node (lf 12147925125) (lf 4094124083) (lf 15101305051) (lf 3227907)) (node (lf 1335331) (lf 125908377247941) (lf 59930162520133) (lf 3162443)) (node (lf 97318121824393) (lf 7315628109) (lf 7315693645) (lf 1245291))))) (node (node (node (node (node (lf 1161947396767268868) (lf 11275624488) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 128104984289445) (lf 15906513101) (lf 68726792429645)) (node (node (lf 9731940485) (lf 14362173526) (lf 9731940485) (lf 9731940485)) (lf 1450033) (lf 121510330785941) (lf 17114783959)) (node (lf 5838659603) (lf 12685107379) (lf 139103322218709) (lf 3326211)) (node (lf 1351843) (lf 1630279) (lf 59930162274341) (lf 3342667))) (node (node (node (lf 4630683653) (lf 1925155) (lf 4630683653) (lf 4630683653)) (lf 1417379) (lf 14027448519) (lf 69826438291503)) (node (node (lf 1187857) (lf 15772467302) (lf 1187857) (lf 1187857)) (lf 797232803100295312) (lf 9076770979996205891734) (lf 2072701)) (node (lf 119309428007049) (lf 12685107381) (lf 69825364451415) (lf 3293463)) (node (lf 99517413531813) (lf 8486466157489704943750) (lf 57731273252903) (lf 3162467))) (node (node (node (lf 4764917767) (lf 138549740404776) (lf 4764917767) (lf 4764917767)) (lf 3984766962290204639244) (lf 5436448785) (lf 59380607877168)) (node (lf 3025491222364862709779) (lf 32988906012708) (lf 6241869907) (lf 9445872513900345131196)) (node (lf 12684845197) (lf 17114325179) (lf 17114587355) (lf 3326245)) (node (lf 25841275035655) (lf 1044949476048404616) (lf 1908841) (lf 3277179))) (node (node (node (lf 9731907719) (lf 15436636262) (lf 9731907719) (lf 9731907719)) (lf 3154436111) (lf 5839151123) (lf 2023603)) (node (lf 99516071190675) (lf 3422871575) (lf 68725987057755) (lf 9445881521099733975230)) (node (lf 14966841499) (lf 55531042086981) (lf 9445746397716005191888) (lf 3195205)) (node (lf 1384489) (lf 1925327) (lf 1925227) (lf 139647641436176)))) (node (node (node (node (lf 1597573) (lf 1597603) (lf 1597573) (lf 1597573)) (lf 128105521225897) (lf 15906611405) (lf 139104127590573)) (node (node (lf 11610988677) (lf 125359358771296) (lf 11610988677) (lf 11610988677)) (lf 401455) (lf 9002984002601856041108) (lf 8389615707)) (node (lf 118207768879251) (lf 16845889723) (lf 16980386013) (lf 3227913)) (node (lf 1351717) (lf 1468220762757849094) (lf 486444291670442020) (lf 3178845))) (node (node (node (lf 11074084997) (lf 16912769148) (lf 11074084997) (lf 11074084997)) (lf 1925295) (lf 14966972615) (lf 131407143362735)) (node (node (lf 114908697043081) (lf 16913358972) (lf 114908697043081) (lf 114908697043081)) (lf 434227) (lf 14564384981) (lf 68726792364093)) (node (lf 7969822186296669536392) (lf 139100905971885) (lf 12913288357382577635406) (lf 3293467)) (node (lf 125906229469349) (lf 13356277897) (lf 61029808136231) (lf 3342691))) (node (node (node (lf 13355786375) (lf 117659824472116) (lf 13355786375) (lf 13355786375)) (lf 12684992677) (lf 14027448465) (lf 811091)) (node (lf 12013723795) (lf 101716973740197) (lf 6376087579) (lf 9445872510601273245884)) (node (lf 14832607373) (lf 4228358177) (lf 17114587343) (lf 3326247)) (node (lf 56627600613383) (lf 647245) (lf 860263) (lf 9663963152))) (node (node (node (lf 84122371432581) (lf 17047249022) (lf 84122371432581) (lf 84122371432581)) (lf 4058562945784431820814) (lf 14295916691) (lf 1859795)) (node (lf 117110136283283) (lf 3355754518) (lf 68725987057741) (lf 141304359002337)) (node (lf 104463940632718) (lf 1459221259950268420) (lf 1153045214564909264) (lf 3342661)) (node (lf 468396903785332744) (lf 1679437) (lf 1007723) (lf 12080840756)))) (node (node (node (node (lf 1335443) (lf 14362632278) (lf 1335443) (lf 1335443)) (lf 8560081976655523119240) (lf 5436465223) (lf 1135037413930401964)) (node (node (lf 9731956871) (lf 138553498501216) (lf 9731956871) (lf 9731956871)) (lf 3288702993) (lf 52232641372183) (lf 8255135803)) (node (lf 14429642899) (lf 4094124085) (lf 16980353229) (lf 3244301)) (node (lf 55528894308389) (lf 13893165191) (lf 9003074085041039229124) (lf 3342685))) (node (node (node (lf 11074183301) (lf 13087604776) (lf 11074183301) (lf 11074183301)) (lf 1417261) (lf 16040714383) (lf 1144045712696787118)) (node (lf 936845489248256140) (lf 417811) (lf 14564384921) (lf 68726725247036)) (node (lf 155037179789339) (lf 1564735) (lf 123710025162959) (lf 3244321)) (node (lf 125905692565637) (lf 15637995657) (lf 495453140528185382) (lf 3211631))) (node (node (node (lf 13355901063) (lf 12080472116) (lf 13355901063) (lf 13355901063)) (lf 15906349229) (lf 123709085556881) (lf 2023669)) (node (lf 7748434236364146507923) (lf 6936804533563976614036) (lf 16846135515) (lf 69827176546398)) (node (lf 120958896783500) (lf 4161241120) (lf 53332690051105) (lf 3260715)) (node (lf 88859811084653856798556166) (lf 876623) (lf 7047258153) (lf 13087408144))) (node (node (node (lf 10268778629) (lf 126458065109076) (lf 10268778629) (lf 10268778629)) (lf 16040468655) (lf 8043744303020015894674) (lf 16980549861)) (node (lf 99516071190661) (lf 12416614552) (lf 12839492372788973043788) (lf 3162371)) (node (lf 122058542596238) (lf 15369674949) (lf 13060772241828668530722) (lf 3260743)) (node (lf 101716168335525) (lf 6241755205) (lf 2056427) (lf 15033630816)))) (node (node (node (node (lf 1409359877) (lf 15302156388) (lf 1409359877) (lf 1409359877)) (lf 483373) (lf 7449731143) (lf 7449927727)) (node (node (lf 11745222791) (lf 15772450916) (lf 11745222791) (lf 11745222791)) (lf 3288670225) (lf 51682885550102) (lf 16980598971)) (node (lf 101715094462601) (lf 8389107765) (lf 69825498701915) (lf 3293461)) (node (lf 55528894275589) (lf 127008023109831) (lf 9003074083391570215076) (lf 3277151))) (node (node (node (lf 1543577607) (lf 125355600674856) (lf 1543577607) (lf 1543577607)) (lf 4094009381) (lf 53331750412305) (lf 60480388137040)) (node (lf 1543675923) (lf 837768498751226002) (lf 15101272217) (lf 141304224653501)) (node (lf 14698111123) (lf 1040447) (lf 15101321423) (lf 3195173)) (node (lf 8412490009117514285188) (lf 15638143185) (lf 8781695141208057757862) (lf 3252619))) (node (node (node (lf 1188959098322862084) (lf 14228676692) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 3288719399) (lf 5839167571) (lf 2007219)) (node (lf 1243022085866012676) (lf 9002857884217955877012) (lf 14698569883) (lf 141304358887615)) (node (lf 12819062935) (lf 1630403) (lf 53332622934048) (lf 3309885)) (node (lf 127005338427527) (lf 1679555) (lf 128108608659625) (lf 125353990062096))) (node (node (node (lf 11342585993) (lf 139652204838996) (lf 11342585993) (lf 11342585993)) (lf 12819226767) (lf 50583239802948) (lf 16443547829)) (node (lf 14295408773) (lf 8254890043) (lf 139103053766869) (lf 3252619)) (node (lf 303139) (lf 117111747289221) (lf 59930162520101) (lf 3195211)) (node (lf 128104984289447) (lf 6241755149) (lf 7315693613) (lf 1925272))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126234cc5ef0d31 0xb8245bc3890a42 0xcb416bc2d70cbe 0xb5a170c0fd0366) (w 0x1b6a45cc0fd035a 0x117c24d48bb8d1a 0x3c407981ba917b 0x1ac4325847e917f)) (q (w 0x230e32586da9183 0x14fc0bb80570871 0xf1a462c27304ee 0x103404a48c78bc2) (w 0x1b3c32c86ca881b 0x1a1c2a484a08d97 0x16d432882ee8d9f 0x166c32d85a09193))) (q (q (w 0x16860e282ea8b37 0x1d540d18223068a 0x1bf437c86ff0e7a 0x16f2465c0070dee) (w 0x1b62466c6670ce2 0x19ac37148cf8c36 0x193417648d18cca 0xfb246ac6db11a7)) (q (w 0x126a46bc53f0a6a 0x197424548d98ca6 0x19ac246448b8926 0x236e33c86c50927) (w 0x1b1246ec2af05d9 0x120246fc6790d36 0x1a1c25248e188be 0x1ad2472c11311c7)))) (q (q (q (w 0x3ac0a848e78d1a 0x44400d48e98272 0x199425448eb821a 0x14dc1c984a38946) (w 0x23be1bc848e91db 0x19ac32c88f18206 0x23d613c81e491e7 0x213247bc5750b61)) (q (w 0x3ec24648f9897a 0x23f622f849891f7 0x1b2247fc7c50efd 0xcbc36449018d36) (w 0x21ca481c6ef0d36 0x1912482c4bf097a 0x12dc44049078b9e 0xe6c02c4909897e))) (q (q (w 0x24362f187f89217 0x1702487c5e30b2d 0xe6425349118732 0x245634686d69227) (w 0x129248bc2af0595 0x192c36b49198a76 0x24761b884889237 0x1b6248fc4bf1131)) (q (w 0x1a6c36349218d1a 0x15341cd84a89247 0x1a0447d44a98d0e 0x6bc44f823491f7) (w 0x128a492c187034e 0xcfc36d49278736 0x240637789009253 0x4a2495c66705b5))))) (q (q (q (q (w 0x99c175492d81e6 0xdc4245426784d6 0x24be19b835884d7 0x24c627185f90d99) (w 0x1c9a499c54d0945 0x70c17547058e0a 0x217407d887e8e4f 0x24de30d8906926b)) (q (w 0xf6c3ac87a30f09 0xaec16d49398446 0x24f61cd801a9277 0x1d6e11187090eb5) (w 0x126249fc46b0919 0x117c24149419186 0x2516328858c9287 0x251e198867b0d91))) (q (q (w 0x2132472c54d11c9 0x12324a4c0f301ea 0xf2a4a5c5150cf2 0x1ca24a6c3c90806) (w 0xe6c25347298e12 0x144c076848a929f 0x17543fc495186e2 0x255634d880292a7)) (q (w 0x35a4abc33f06b1 0x19cc24849598272 0x6bc1bb82df12b7 0x13b4400495d8d02) (w 0x24f61af893c92bf 0x8624b0c5750b19 0x1b2a4b1c1870312 0x14c449349658bf2)))) (q (q (q (w 0x25a629d84a292cf 0x120a4b5c6930db5 0x1d64111496d8ca6 0x25be2a0856e8eb3) (w 0x86a4b8c61b0db9 0x251a4b9c5e103ba 0x10241f649758a1e 0x15bc2b8842f09a6)) (q (w 0x11d409f84e092ef 0x25e630d85b0827f 0x230c24d497b8aea 0x205c43088ea92fb) (w 0x204c475497f8226 0x144c13548eb90be 0x260e03e812a9303 0x4ca4c2c33f05d5))) (q (q (w 0x514059498781e2 0x137626e85509313 0x10be0bb816f085e 0x16724c5c6730625) (w 0x63c0f6498d86ee 0x264634d86e2931f 0x1d544c9c7bf0df9 0x94c30b4995800e)) (q (w 0x8d24cbc5970b3a 0x1e02194c329065e 0x264e1ed80071326 0x1e024ccc2af058d) (w 0xd34175499b8f7e 0x267e324858a933b 0x158a4d0c5230931 0x140c27049a382f2)))))) (q (q (q (q (q (w 0x18342cb49a5827a 0x26a63068598934f 0x26ae15e869f0ce9 0x8d24d6c2af05d5) (w 0x16324d7c32b0666 0xc341a549b1832e 0x1c1a186c17702e2 0xaec06b47078e12)) (q (w 0x26ce35086748e13 0x26d623f864f0b11 0x26de23f83650b2d 0x7b249dc0eb1275) (w 0x26ee2eb89b9832e 0x26b24dec68d0d61 0x1a7433a49bf867e 0x270e35182349383))) (q (q (w 0x1aca4e2c31f06b5 0x18ec35949c78c06 0x1bfc37e80069393 0xb2c32984808dfb) (w 0x272e09d81728dff 0x1ac24e6c31f0d69 0xa1c1ac49cf87f2 0x274e06c848493a3)) (q (w 0x88a4eac1db0469 0x19341644995932a 0x27664e6831f13af 0xbaa3aac7550445) (w 0x192c35849db8ca2 0x19242c449dd8902 0x1e063c083da93bf 0x278619683270469)))) (q (q (q (w 0x11fc4f1c64b0d69 0x279e33682de93cb 0x151c4f4c13d09c1 0x11cc4d549eb8d42) (w 0x26ee14e89ba93db 0x56a069c0d3057d 0x183c2cc42bf810e 0x261432686da93df)) (q (w 0x1be437b800693e3 0x1be629188fc8def 0x1bb24e1c5f71385 0x11d433a49f38a8e) (w 0x27de1b2847e93eb 0x1b924fcc13d07d9 0xcdc17849fb8d36 0x27fe15782ee93fb))) (q (q (w 0x280624e865305dd 0x1ac2501c3830b39 0x4e40aa4a058bf6 0x282604580b6940f) (w 0x1caa505c64d0d69 0x148c424472b8f82 0x1bc05a4a0d9076 0x284628a848c941f)) (q (w 0x1202509c13d02a9 0xc8c3594a1581b2 0x23fc3cd4a178c06 0x14be29788ff87b6) (w 0xcd2507c087141d 0x9ec0524a198612 0x286e040813284f7 0x27e250ec29b06b5))))) (q (q (q (q (w 0x235c0bb81730866 0x14ec2b448d786be 0x287e1b2848a93f3 0xf32510c4270ad1) (w 0x19442c54a23805e 0x16c2513c2cb144b 0x28ae24e8a298c9e 0x1b1c336824905b1)) (q (w 0x28c0ba4a2d849a 0x28c630d86d6945f 0x8d2519c08b02b5 0x14c42504a358c5a) (w 0x36416d4a3788e2 0x28ee2ba85b29473 0xb5a3b3c7c50ecd 0x10c431b4a3d831e))) (q (q (w 0x189431389388863 0x290632785b4947f 0xb72521c4e30acd 0x291607b8133005e) (w 0x15c2523c6490b61 0xb542cf4a4988a6 0x292e27e856a85ab 0x1aca526c077130d)) (q (w 0x17ec2c84a4f8bf6 0x4c4016812c94a3 0x2956271848a94a7 0x127252bc0f305ad) (w 0x138c4734a419482 0x296e09d831294b3 0xb6016802f05ad 0x78252ec13b02a9)))) (q (q (q (w 0x22ba52fc27900aa 0x186c43b4a618d8e 0x299602785c094c7 0x2452533c0fb091d) (w 0x19c416c4a698c36 0x1a142e04a6b8cb6 0x196c33882dc94db 0x29c634485c494df)) (q (w 0x128a383c707000d 0x116405c4a738a72 0x19fc0dc82dc94eb 0xcdc30c86e494ef) (w 0x29ee1c3849894f3 0x238a53ec39d0795 0x186c3204a7f8a72 0x28f618a8a3c9503))) (q (q (w 0x2a0e19b86190dd9 0x16d2542c03302b5 0x27421c4a878aea 0x2a2e14f87e49513) (w 0x123a546c5070919 0xcdc3734a8f8062 0x2a46326868b05da 0xdbc1ed899b0ed1)) (q (w 0x2a4e2fd86011337 0x270c11a83470dcd 0x1ba433086ea952b 0xcc12881be8dd3) (w 0x103601a840c8dd7 0x297a13dc05104f5 0x61c3754a5f8312 0x18ce2f986328dd7))))))) (q (q (q (q (q (q (w 0x18d21d3c35f074d 0xd8423b46358be6 0xe161ae838488ef 0x782476c4b311d9) (w 0x6240f241e18312 0x78e0c481e283cb 0x185231bc5f30c6d 0x17c430b46158be2)) (q (w 0x6fe0c381be8c2f 0x7020ddc1870375 0x61c0de41c1830e 0x23d60c488f4837b) (w 0x10c2069c31101a5 0x17a430543118be6 0x75e0c081d68863 0x682305c187117d))) (q (q (w 0x17ac31441a182fe 0x15de2f685768c53 0x6920d1c17f0345 0x19ec48141a582fe) (w 0x12a608c84a8917f 0x26a2481c06d12e5 0x19f44c649738cee 0x26a633b89ee931b)) (q (w 0x299a4f7c67d1405 0xcbc5164a038d02 0x25de1ae8976865f 0x28fa516c5e91525) (w 0x9d44624a3f8bd6 0x232e0bf88ca918b 0x1a381c703000d 0x1c0400346fb8df6)))) (q (q (q (w 0x1c063a88222800f 0x88a3a8c7530445 0x1df41ed42238eae 0x1d5e3bf83da8ea7) (w 0xf6a3bec78307b5 0x1e1c1ed477f8f0a 0x11a63c6846887b7 0x15da3c1c7ab0aed)) (q (w 0x1ea42bb47858f5e 0x1e363d685768f0f 0x1a622bbc7a70aed 0x1f2c34c47a78f8e) (w 0x1eae3e186988f53 0x1dc234cc7c90d31 0x1f043cc47718f82 0x1c063e087008f33))) (q (q (w 0x15da3a9c7c10ea5 0x1f1439f45778f82 0x1bee3e286fa8e7f 0x1d5a3a8c7c50ea1) (w 0x1f143c347578f8a 0x1eae3e287aa8f0f 0x1c6a387c7bf0e1d 0x1efc3a0471b8f7e)) (q (w 0x1d2e3df874a8e83 0x1dd23b4c7bf0ed1 0x1efc3c147758f7e 0x1d0e3dc87428f07) (w 0x1dda3b5c7b90ed5 0x1ee400347778f72 0x88e3dc8222800f 0x1c423bec7b90ef9))))) (q (q (q (q (w 0x1e8c38f47118f46 0x1cbe3d1872e8e3f 0x1db239dc7a30e75 0x1e8c3bc476d8f46) (w 0x1e563d187948ef3 0x1c0a3d0c7a30f41 0x1e8c3bf47038f46 0x1d1e3b187468eff)) (q (w 0x1d3a398c7630e61 0x1d8c389474f8ec6 0x1c863b187208e27 0x6a3b0c7630ec1) (w 0xf8c00d476390d6 0xd861b0801a87c7 0x6a1aec35d0035 0x21a400d47a3901a))) (q (q (w 0xd7e1af801a8f5b 0x6a1b1c3630035 0xfa400d43df87be 0x1ebe41b801a87d3) (w 0x6a3dcc8650035 0x21b400d47bf90be 0x1f0e437801a8f83 0x6a3e2c8610035)) (q (w 0x1fc400d47c790ce 0x1f2e431801a8f93 0x6a3f8c84b0035 0x641f6401b8fae) (w 0x1f5e40783ec8033 0xfb2007c00f07d9 0x20ac3eb4015802a 0x1d8e415876287db)))) (q (q (q (w 0x1e8a069c18b01a5 0x20a43d647a382fa 0xd8e0c683628f5b 0x1e323c2c1850f09) (w 0x6142bb478d830a 0x1e1e0c287868aef 0x1eba3c1c1850f05 0x207c3dc47af900e)) (q (w 0x1efe40987be8f73 0x1f0a3e0c82f0f81 0x205c3e247c39066 0x1f1e41187c68f8b) (w 0x1f2a3e4c7eb0f91 0x202c3f847cb9036 0x6e3e8801a8faf 0x289a197c67b065d))) (q (q (w 0x17e42cf47d1832e 0x138c33787f18d6e 0x203633e848b091e 0xb1a407c1970b21) (w 0xd8241bc197128a 0x1234245846f06f2 0x2652425c6790a0e 0x5242fc2b30562)) (q (w 0x1b22430c5330a7a 0x19ac431c61504ae 0x19e4246848b0816 0x702432c50711b6) (w 0x178448182190492 0xabc164486783ba 0x6bc15d82dc90d3 0x21b630d885490d7)))))) (q (q (q (q (q (w 0xb72437c2a106b1 0x175442948db835a 0x25162ea88a29207 0x21d2533c5d51141) (w 0x218c3624a938baa 0x2a5e0cb82c690c7 0x2a5a54cc3650921 0x1b6254dca4f0c9a)) (q (w 0x19a434585c50c32 0x9cc13f80b2953b 0x2a863b2836c953f 0x2a8e2c586490d61) (w 0x264e23184611325 0x1852552c4430ac5 0x25b41644aa784a6 0x2aae4eb86b49553))) (q (q (w 0x2ab60e481cf1329 0x1902557c69b0dcd 0x70c0f64ab18c32 0x1d741924ab3831e) (w 0xe64255475d8e02 0xe642e24ab58cd6 0x25ae28f896a956f 0x2ae621e844307b5)) (q (w 0x129a55dc5fd0c7d 0x73451d4abd8cd6 0x158c4988646957f 0x2b0615c8a5a9263) (w 0x1902561c29d06b5 0x7b2562c5e90bd6 0x2692563c18102fe 0x269634e854508e2)))) (q (q (q (w 0x2b26239811701ad 0x2b2e07581390576 0x1ece3bf87b30861 0x1952566c2b705d9) (w 0x139423f4acf8afa 0x1a1c2a68aae95a3 0x2b56207861495a7 0x7ca56bc54d0dd9)) (q (w 0x25c0bb4ad980b6 0x2a962758aa495b7 0x40456ec4af0919 0x1d4c3c784f695bf) (w 0x2b8e28a86cc95c3 0x15d4572c1cd0b69 0x146c08288d495cf 0x1b3a574c4a1094e))) (q (q (w 0x144448e46cf8726 0x2bb62c3864695d7 0x24e2577c64d05d5 0x1574310869509d6) (w 0x2bc64b586dd0db6 0x1f0a579c1cb05dd 0x2bd6459800f002a 0x2bde04380730175)) (q (w 0x1b3457cc4e30901 0x2bf62fc863e95f7 0x1cc007844f0175 0x17ac31f4aff810e) (w 0x108c31f4b018bd2 0x11ac25784a49607 0x2c1e30d863e960b 0x26f2493c119124d))))) (q (q (q (q (w 0x17ec2c44b0989da 0x2c3631d86d89617 0x17a42f786b31159 0x2c463468a4e961f) (w 0x2a8a584c5fb1611 0x2b7a589c5fb09da 0x1ac256fc46b0d02 0x4644a74b158bde)) (q (w 0x2c5e15a8654929f 0x1ad258cc54b0945 0x1a1c3764b1b8d22 0x23c634088f0963b) (w 0x2c7e13082630db1 0x2c862f785eb0db1 0x2c7a591c2f905ad 0x2bbe130825f15de))) (q (q (w 0x1e22592c0270b21 0xe642504b278ea6 0x1c1c3b74b298d12 0x162a595c02706da) (w 0x19442da4b2d8bda 0x98412f82f0965f 0x2c562f48b149663 0x7ba599c5750ca9)) (q (w 0x1ada59ac18102fe 0xd9c4da4b378476 0x2c6a59dc6071673 0xb9c32a4b1b8632) (w 0x2cfe4ef86b0967b 0x16d25a0c60707e2 0x97c51d4b43808e 0x15d42c54b4584c6)))) (q (q (q (w 0x12141b38992968f 0x108c2d84b498902 0x1145a14b4b883a 0x2d361f8836c9687) (w 0xbaa5a7c54d1169 0x15d42c44b51866e 0x2c960cc8b2496a7 0x2d561fb83fd0b21)) (q (w 0x1b225abc3311645 0x1b5a5acc2df0cda 0x26125adc5ef0bd6 0x1b6a5aec1810306) (w 0x2d8619d8b5f8d2a 0x16225b1c47d1655 0x19ec5ac4b6587fa 0x2d9e340887c96b3))) (q (q (w 0x2d0a5b4c3990b75 0xcc45ac4b6b8aea 0x2dbe2fc86c496db 0x1952596c5e91659) (w 0x1aca2bfc6a90afe 0x277e2bf86a993be 0x7ba5b8c03b06b9 0x543dc4b73804a)) (q (w 0x2cda5bac00f0032 0x1a1c55a4b37847a 0x2dde37a86e6956b 0x12bc4894ab5956a) (w 0x19ec5b34b7988d6 0x2dee0e181f096cf 0x128a5b8c18716e1 0x4145bec3870a36)))))))) (q (q (q (q (q (q (q (w 0x2e0629286da96ff 0x2e0e2f485ed0b11 0xf25c2c6950db1 0x4643dc4b878812) (w 0x2e2e00c835e9713 0x2e361f883f51181 0x157a5c7c3211329 0x1a3c35a4b9189da)) (q (w 0xa2414887589727 0x2d5e0808b56972b 0x6400780150f89 0x2e662a78b979112) (w 0x24e25cdc6690dd9 0x118423f4b9d96c2 0x2e8634f86cc973f 0x173455f841f0b69))) (q (q (w 0x2ca25d1c1cd0aea 0xf2a594c4af08d6 0x160c3584ba58732 0x545b84ba788fe) (w 0x1b8c33485ba9753 0x149428f877e9757 0x149428f8780975b 0x2b462308ad0975f)) (q (w 0x2bd6459801915e9 0x1b725d8c54d10fd 0x18a43204bb38c32 0x2ede2fd8646976b) (w 0x22ca222c4450ac5 0xb625dcc5f70dc6 0x2ee25ddc18b030e 0x19b416e4bb98be6)))) (q (q (q (w 0x12ac33785c0977b 0x13b42fd89b4977f 0xe4c1cd8b8a9783 0x2f0e077835e9717) (w 0x1ac25e2c46b11e1 0xc841ad4bc78d1e 0x2f2e1cc84a29793 0x2f361c9854b0941)) (q (w 0x2f3e4a683850791 0x78246ac33f11a9 0x2f462e085bb04fa 0x2f4e1e580310785) (w 0x123a5eac3850785 0x7340f64bd781de 0x18d25edc18f17b3 0x4141784bdd8502))) (q (q (w 0x11cc1b04bdf8946 0x2f8e046815a97c3 0xbba5f2c0970165 0x85a5f3c1810306) (w 0x2d2c2b04be9831e 0x2fae024838e9697 0x2fb630383671181 0x2fbe19e81d105d5)) (q (w 0x16c25f8c1d505dd 0x2d2c5f9c41b082e 0xe2c0ea85b49697 0x2fde2a184a097eb) (w 0x8725fcc1170f71 0x18642d94bfb835a 0x1a2c32486ed17fb 0xc7c3594bff8d6a))))) (q (q (q (q (w 0x6fe1bb81be9803 0xb6a601c10903ad 0x11342b74c0581e6 0x292604c53f180f) (w 0x302e0b9817104fe 0x1eba606c3e50a6a 0x3dc0994c0f80d6 0x4443d74c1180ee)) (q (w 0x94c4914c13821a 0x305e23b8674982b 0x1aa260cc5070915 0x44c48c4c1b8bf6) (w 0x17e42cd4919896a 0x29960268a64983b 0x20fa60fc31f1835 0x11243234c218baa))) (q (q (w 0x309603583609847 0x4c2613c4490ac5 0x30ae0318c298222 0xb6a616c51b124d) (w 0x12c0994c2f8cfe 0xde40df4c31825a 0x2e9e3468ba6837f 0xf1a619ca6f0b39)) (q (w 0x1d941b74c358876 0x183c3664c378dee 0x30ee2e78a809873 0x1a5449c4c3d8bf2) (w 0x1b7436d841f0c46 0x13b447346958932 0x39407887ae987f 0x310e2bc85989883)))) (q (q (q (w 0x3116078806f0251 0x12220dfc1bf0915 0xddc2444c4788d6 0x12e40df4c498972) (w 0x15d42e4858a837f 0x31360b081529897 0x2cde1908b3706b5 0x132e26284cb0901)) (q (w 0x313e0c0818305d5 0x123254dc31f1535 0x261a628c4890072 0xaec5b8498780ea) (w 0x1b625b8c2d705b6 0xabc32a49c99392 0x1ba4141817698a7 0x315e25d88fa98ab))) (q (q (w 0x316607f83790915 0x16ea62dc2230f4d 0x3176342862b072a 0x317e17981af05ad) (w 0x2392630c2ff162d 0x2882631c46b0962 0x1a245b44a218a6e 0x319e33b86c498cb)) (q (w 0x21aa634c1f50b79 0xddc247486b8cfe 0xddc4064c6b8cfa 0x31be040812e98db) (w 0x1242489c6891225 0x15043744c718b2a 0x2b8e33c8ae298e7 0x25d25eacbd317a9)))))) (q (q (q (q (q (w 0x15e44c64c758d36 0x31e61bb859a98ef 0x1672546c6791519 0xac0954c7b8bc6) (w 0x4a263ec0f102b6 0x10242474c7f80f6 0xa6c1ac4c81891a 0x321634689289907)) (q (w 0x10ec643c4e30ad1 0x128402b84a49913 0x323620586149917 0x1622647c3a10945) (w 0x4642554c918d56 0x10ec28d85669927 0x325e0888176992b 0x2f763718bdd0dcd))) (q (q (w 0x321264cc3770b2d 0x3644064c9b8a46 0x203616382c9031e 0x2baa64ec0d90591) (w 0x1b443794aeb8cf2 0x19e407a8a10993f 0x328623584b11423 0x15aa651c06b0255)) (q (w 0x231405c4ca5897e 0x15e40ee8a6c918b 0x12cc4934ca7873a 0x114c2b44ca98a76) (w 0x114c1b983c49957 0x32be30d8920995b 0x122a658c1af05b9 0x32d607d8cb386ee)))) (q (q (q (w 0x259e47689670029 0x323a65bc46f0919 0x32b44b34c8f822a 0x259e03581150736) (w 0x185a656c0d90255 0x11bc6354cb984b2 0x32f62bc859c9977 0x123265fc53f0ad1)) (q (w 0xcfc1aa4cc18a12 0x14cc35084e09987 0x331e08282ec998b 0x55a664c0770789) (w 0xc844e34157811a 0x332e2868568938f 0x3336157833f05d9 0x1912667c2570c2d))) (q (q (w 0xc7c1634cd1853a 0x3356239891299a7 0x4aa66bc18f0b35 0x77410c4cd98226) (w 0x32d625e8cb499b7 0x16ea66ec4ed08fd 0x4141774cdf873a 0x3ec258893e99c3)) (q (w 0x311e1bb8c46927f 0x21ba671c4710949 0x15142524ce582f2 0x3a465d4ce788e2) (w 0x33ae035813099d3 0x33b636685f90c8d 0xd52497c92f0dd9 0x2041e64cef866e))))) (q (q (q (q (w 0x141c33c848899e3 0x141c37788de99e7 0x3ec34082dc99eb 0x33e6143835499ef) (w 0x1b3267dc51b0ad1 0x19fc16e4cfd89c6 0x6bc07382dc99ff 0x2040984d018cfe)) (q (w 0x14e43714d03897e 0x94612881ba9a0b 0x1efa683c8d905dd 0x21ec00a800f0032) (w 0x2b061a38ac09a13 0x342e07380f70f7d 0x128c25283a517c1 0x3c43df4be18d12))) (q (q (w 0x2fc4ca4d0d81ca 0xbac5f782ef0672 0x6bc15c82d89a1f 0x344e22f849c9a23) (w 0xf6a68ac6850b75 0x2de268bc3fd098a 0xd1449c4b798d12 0xec0dd4d198686)) (q (w 0x2a262278a889a37 0x2e8611a89af1741 0x347606d80dd0e0d 0x1f2268fc4ed13c9) (w 0x1ffc00780150032 0x11bc07787089a43 0x113422980149a47 0x19ac16a86cc9a4b)))) (q (q (q (w 0xbb216ac66f0cba 0xc1411a48d991b2 0x1b2436282571a4f 0x943838d169a53) (w 0xb1c35a82c90d66 0xcc01582129a57 0x217e42f82c88057 0x2fda623c67d188d)) (q (w 0x4aa5fbc68708e2 0x12f40994d2d8222 0x1f40944d2f8102 0x34ce23e88689a63) (w 0x1d040848af30345 0x34d63ac87550e06 0x347469bc4cd0f51 0x16b432a82c9117a))) (q (q (w 0x90c35b4d3988be 0xf6c3ac84f11a77 0x37406d8d1d0e06 0x107469c82c9058e) (w 0x344c2d68655099a 0x316a69cc8bd08be 0x133469c831d063e 0x344c22f85ad0caa)) (q (w 0x10dc31a4c5b917a 0x34ec1634d398506 0x8b419a4d3b8646 0x12424e4d3d844a) (w 0xe4269fc10905de 0x148c4be4d41882e 0x60c669497d867e 0x1dfc34c4d4382fe))))))) (q (q (q (q (q (q (w 0x350e6a188089a8b 0x236a6a3c387093d 0x2b1a46dc6810206 0x12bc5e24ac7853a) (w 0x39c07b87a2978b 0x352e2fd8aa29a93 0x126a478c4bd11e1 0x2b1a6a6c6ed0a36)) (q (w 0x33f423f4ac78bb6 0x176c4024cfd88be 0x246e48d849a9a9f 0x4c26a8c67305b9) (w 0xbbc59a810500b6 0x354e0c18181100a 0x20417781050261 0x354e0c181811aa6))) (q (q (w 0x35245b84d558b8e 0x17546a94b718652 0x76c0ee8b709a93 0x2dc62bc82190b3a) (w 0x6bc2e788210102 0x209c0be8d49103a 0x353c6a98d550cf6 0x2b1c4024d499aa6)) (q (w 0x12fc6a48d4f85e6 0x6d44d44d498fd2 0x11ac2578c6a9aa7 0x353e6a787e89aab) (w 0x207404081af16e1 0x173c2ea88051042 0x209c0be85c70bb6 0x248a5b8cd4f0cf6)))) (q (q (q (w 0x5fc2c585f90662 0x20c45b8867b030a 0x2384408492396ba 0x1b2406c80fb09c6) (w 0x2b4c40a833118be 0x2b1c40283370cf6 0x313c5ae88310d36 0x248e3f48923103a)) (q (w 0x2b4e2fc83150d99 0x158c323835b09c6 0x2dc6150844902f2 0x2f9c08280f318fd) (w 0x2dc43e78ac7100a 0x19ec6a488190d36 0xbcc3f447cf8fd2 0x2b1c40287cf17cf))) (q (q (w 0x2da62bc8b688f9f 0x1f3c6a4cb5d1061 0x353e19f88ce8f9f 0x8d431681db1199) (w 0x209c0be8d1105b2 0x26a435f8be7035e 0x20742bc81af0b32 0x173c2ea88051042)) (q (w 0x1f3c2e38d490bb6 0x12aa0bec9230cf6 0x233637687cf8cd6 0x148c36b4923870e) (w 0x13b44704be78d1a 0x36407d88111a93 0x11bc09c87089aaf 0x35661798c7e8e13))))) (q (q (q (q (w 0x4146adc0810251 0xbcc0c0818305de 0x355c3f48ac7100a 0x355e0be882d0fd2) (w 0x4a403a80690f45 0x2b1c402813905e6 0x41419b854102e6 0x2d741778c4f1062)) (q (w 0x355c40c81830302 0x248a6abc7e901e6 0x173c2d985b50c32 0x153434381850302) (w 0xe6425984a29247 0x205449188210a9a 0x5f455a49239aae 0x355c40a854d0d0e))) (q (q (w 0x41462783371246 0x20c40c1818105de 0x2ff43744ab596ba 0x6140c086f50b9e) (w 0x355c40a854d02fa 0x41462783371246 0x20c40c1818105de 0x2ad4410417d96ba)) (q (w 0x10d400a417d82fa 0x2ad60be8d429247 0x2d7633e83770921 0x2ff60ee839d0b81) (w 0x27da6a1c4070b2d 0xc544b24d5789c6 0x20240bf891692cb 0x96430a4d5d82fa)))) (q (q (q (w 0x19dc6b0c4111abf 0xc5436486cb02b6 0x20240bf8183058e 0x12fc50d4d6382fa) (w 0x1bbc4df88309437 0x143c6ae80d91ac6 0x1a2c55a882d0302 0x20240c281830caa)) (q (w 0xe42416c45f02fa 0x10f46a248318ee6 0x157c2b084c909d6 0x1df26b1c8250442) (w 0x148428e87a7154a 0xd3c41282211ac6 0x6041638c4f137e 0x60c32a8ab502fe))) (q (q (w 0x20244168819030a 0x1b220c2c45f02fa 0x206618a82218a2a 0x287a412c66b0921) (w 0x1a6c110482d81b2 0x206633c88188443 0x4aa50fc5410ad5 0x201425e8ab58102)) (q (w 0x4146ae80d9158e 0x20440c1818105de 0x28420c0c7e9030a 0xfcc27b4185897a) (w 0x2b1e25c85709023 0x2a1a627c3870791 0x1dc1e44a878b96 0x43c66a4d5d86f6)))))) (q (q (q (q (q (w 0x2534238892299ab 0x45453289130946 0x16ec6ae8cd50f46 0x209c34485790732) (w 0x20523d1c181102a 0x2072413c1810226 0x244a3d1c5d90f46 0x19e456e481d896e)) (q (w 0x2b7628a892388d6 0x60440a84b70fd1 0x205606c89168303 0x245c41380d91569) (w 0x20240c0817f0fd2 0x1e8c4104d5d82fa 0x20140c085c70ba6 0x209c09547a39aba))) (q (q (w 0x36459a805b0302 0x60c6ae88050596 0x1fa40bf817d1012 0x5f43d187e882fb) (w 0x5fe2088cb882fb 0x311a0c0c0fb1a15 0x12f46744183895e 0x1fa6340893e8f47)) (q (w 0x28ea402c4b719a9 0x172c5b548098b96 0x209e33e8c489043 0x344249fc5e91a2d) (w 0xbcc6804b358cfe 0x212e25c884a988f 0x2fb24bdc5c912f5 0x12dc4b34bed89e2)))) (q (q (q (w 0x219e004886692cf 0x27c23d9c5e90f65 0x17545854c49867e 0x2a763308a9c9617) (w 0x2dda65cc2991791 0x198c2e14b778d0a 0xaec62345bf8b7e 0x2afe2e68abe8b87)) (q (w 0x2cea433c06d10cd 0xfcc5a04b3b89e2 0x2e362788b8c9683 0xe61e48039179d) (w 0x311e2e985d91135 0xf6a66ac197122d 0x26c2674c4e509d6 0x19ac63849b18aea))) (q (q (w 0x145436486cb16b2 0x2ea2638c1010662 0x32342484ba98032 0x2d64365866b04a6) (w 0x14540808331128e 0x172c4d84b598cf2 0x34066b0815a9363 0x2d0c4ca4d0b8d96)) (q (w 0xb1c13082fb017e 0x26b417781ed0596 0x26560be81cd055e 0x26540f6823b058d) (w 0x7b24cac1cd055e 0x7c1654b45968a 0x26560f782af132a 0x65c2ba81cd0b9a))))) (q (q (q (q (w 0x345e55f85eb1a23 0x5f42f585ff0ea9 0x35863c286549abb 0x30da6b1c19f0595) (w 0x1bbc4c84c3782fa 0x359e0e682ee9acb 0x35a634e8503128d 0xbf617d82fd05d5)) (q (w 0x9844edc9db0b65 0x2afc41e426384c6 0x227c5ba4d6b9122 0x30161798c0496eb) (w 0x21226b6c4070c29 0x1e6c2964d6f8bb2 0x40c5e14d718eae 0x1a1c23884aa8207))) (q (q (w 0x41c15b82ee9787 0x13c44e7847e9ae7 0x1ad40138b8e939f 0x2e3e0be848108fe) (w 0x37a6bac2690c51 0x35de0be86f70e32 0x6926bcc2f31ab5 0x39c0964d7b8472)) (q (w 0x18b42df4d7d821e 0x36062fd8c4a9aff 0x293a6c1c62d0dd9 0x1f2a4cfc5fb133e) (w 0x28d26c2c111021a 0x28d634285c50be6 0x361e08381091aed 0x19126c4c50f0d99)))) (q (q (q (w 0x1eca6c5c25f04d2 0x363631f8645047a 0x28ba6c7c3210d69 0x9546934a2f8692) (w 0x5c40a9815504fe 0x114085425582e6 0x128a13fc2ed05d6 0x2f82693c04b009e)) (q (w 0x5c005853b022e 0xfe42ff89388017 0x36460be858d0b16 0x28de3448399146d) (w 0x364e34985270dad 0xe426cac8d30db1 0x14a449c4d978ef6 0x157a6ccc17d0a4e))) (q (q (w 0x26d26cdc56107e6 0x5f451f4d9d8b96 0x2bc60be8af0947f 0x1bda556c17d1559) (w 0x5f400346f782fa 0x1bee0be86fa800f 0x1c1a4c9c17d1325 0x5f437e470782fa)) (q (w 0x1c0e0be87028dfb 0x1d6a3acc17d0eb1 0x5f43aa475b82fa 0x1c060be87008eab) (w 0x88a3a8c17d0ea1 0x5f45a4422382fa 0x2e760be8b9c9693 0x2e5249cc17d1271))))))))) (q (q (q (q (q (q (q (q (w 0x5f43ae4b9582fa 0x2d8e0be8b628ebb 0x1a52595c17d1655 0x5f462d469582fa) (w 0x343e0be8d0e98b7 0x217a68cc17d1a31 0x5f4695485f82fa 0x34760be8d1c9a57)) (q (w 0x1eba0bec17d1a69 0x1d340eb4d3581da 0x1df43c94d9f8e06 0x31dc44248119022) (w 0x17745b44c779106 0x3686381875896d3 0x1c2a6d1cd1d07b5 0x1c0c3a24da58dee))) (q (q (w 0x1b726d4c1a31b4f 0x13246a24dab8a52 0x1f2a6a2c6551692 0x225400c800f002a) (w 0x36be38383da9b5b 0x36c628b85031a41 0xd5c1ad83391729 0xbbc32885b29b67)) (q (w 0x181c49c4db5839a 0x1ad435b86910d1e 0x36e62f085bc9b6f 0x36ee12c825702b5) (w 0x16fc4eac18913a9 0x454693812a9b7b 0x1d4c3c784f29b7f 0xb240128da889e7)))) (q (q (q (w 0x9a44d64da9858e 0x13a468c89391242 0x3706191831b09e2 0x188436b84190c7d) (w 0x37160ce82c69b87 0x1a240ee83a50b81 0x372625b89829b8f 0x1e026e5c0bf1aed)) (q (w 0x122a6e6c5210a3a 0xde407c8dcf897a 0x374e28786ca9ba3 0x32626eac4ed0901) (w 0x17d42f8867d0bba 0x375e07a812c9933 0x4a26ecc5db1089 0x26b408281eb102a))) (q (q (w 0x376e02d82af05da 0x17d42f9820718d1 0x17d42f98cde98d3 0x377e28d8bb89bbb) (w 0x1ffa6f0c1310ffd 0x1dd41c84de381e6 0x19ec3634de58f02 0x37a62f885f71bcf)) (q (w 0x7c26f5c1cd05d5 0xabc6f54ded839a 0x23726f7c3371bd7 0x3940964df1820a) (w 0x4c406481329be7 0x37d60848dae8193 0x17c41bb867d0b2d 0x2c9c2254df78bea))))) (q (q (q (q (w 0x364c291852907ea 0x186c540891b0c8a 0x9c4cd491b8bce 0x2f662e88bd8964f) (w 0xb726fcc6031271 0x3a43b14dfb81e6 0x30d61c38c349bfb 0x37da6ffc1110ec5)) (q (w 0x22f443d8df78bc6 0x380e07d8a1a9c03 0x365a702c6850dc9 0x1a2455b4d978e0e) (w 0x381e57188ae956f 0x346e2cc8d1b0b2d 0x38262fa85f10452 0x21ea705c523093d))) (q (q (w 0x119c32a4e0d81b6 0x384606186549c1f 0x126a709c6d50ca9 0x3dc3b14e15820e) (w 0xe7450d8e1781ce 0x15c02981769c33 0x387602a81e09c37 0xaa270fc0f310b1)) (q (w 0x388611782290bc2 0x117c33a868110f5 0x388e2fa85f708ba 0x14e02b80530619) (w 0x389611782290551 0xd7a713c22f00a5 0x38a609580f101ca 0x24ba715c331115d)))) (q (q (q (w 0xa1c4ab492f8d0a 0x38b449788b29c5b 0x24be2f982870bee 0x216408280f31ab1) (w 0xcdc0e189ad05e2 0x17dc34286ed0b7a 0x2222716c5f50be6 0x38b4459852318ca)) (q (w 0x24bc0bc87e30ffe 0x388471285f50be6 0x24942cc492f912a 0x17c4119822f113e) (w 0x23f443d49258bea 0x382c0828e29097a 0x1a241c38e271112 0x1ec41585bd0b7e))) (q (q (w 0xd640bc87e30ffe 0x3884459833f125e 0x225414385f50be6 0x70c4f84e0b9c4a) (w 0x24bc459833f1c16 0x382e6f182d6925f 0x26b418a8e2790b2 0xcdc0e181fb06aa)) (q (w 0x1a143768c690b7a 0x17cc2fb8e21125e 0x24be71282870bea 0xb5c07e80eb0ec5) (w 0x1bb419b8355062a 0xa1c2f985f70d0a 0x38940fa81fb03ba 0x32c07e835e98d3)))))) (q (q (q (q (q (w 0xb6432b81730b76 0xc54156810505ae 0xcfc661898505e2 0x7d463488b30696) (w 0x17cc0e181dd03f6 0x17d4119822f1056 0x3862065ce25050e 0x32c2df87ff05e6)) (q (w 0x32e4978e250be6 0x22bc2de86571b11 0x26b418a831f0386 0x17c42f985f706aa) (w 0x1bb2634c2870bea 0xcdc19f88b30d0a 0x216270cc5f30bee 0x386449780cb18d2))) (q (q (w 0xcfc4a040cb9c42 0x1d42497c6851166 0x75c6c88749047e 0x188431186490d26) (w 0x2d8436e8929008a 0xcfc4f888d51986 0x79c2d182870bce 0x227c2e380cb0a36)) (q (w 0x22ca4a0ce250bbe 0x25044594c499892 0x17cc11485bf146a 0x25062fa82331056) (w 0x70c0ff8d151891 0x38942fa85f31282 0x37f24a0c0cb0a36 0x21ec25e812f01f2)))) (q (q (q (w 0x1ffc68388fd020a 0x7f444483870a36 0xe641ce81c303f6 0x312671289410196) (w 0x2224624892f0b79 0x25041c38e210732 0x17d42f980cb0a36 0x24be18e8dc48197)) (q (w 0x9145f98bef1271 0x1934324869307ea 0x233c5408645170a 0xa1c2f385cf0c36) (w 0x330c19f80cb114e 0x125c48d4941850e 0x233c36e86490b62 0x229c14385cf0c36))) (q (q (w 0xc54602491b8196 0x63c6c04a818ffe 0x32c45380810432 0x195c49287ff05e6) (w 0x44408687629893 0x3ec46d82050252 0x364246dc2f319ee 0x86444a818f0a3a)) (q (w 0xe2437480810dde 0x22bc45e8d130a36 0x15d42f385f31892 0x21ec179833d0672) (w 0x172c19b87ff11b6 0x199c49280cb114e 0x250445986871112 0x20449648db8cae))))) (q (q (q (q (w 0xbcc46d8105125b 0x2a041aa48db8ffe 0x195c333828711b6 0xc5418f8e0691b7) (w 0x36da624c5f10bee 0x13343d3852d0aae 0x127424d86550712 0xbbc0ea86fd08ce)) (q (w 0x1e6c11187550aea 0x343a634c5e70ea2 0x67c634810905d2 0xb1c1648339033a) (w 0xa1c2f3835506b6 0x32c45382af17de 0x9c06d86fc98d3 0x138c69f88e108fe))) (q (q (w 0x22bc43d86cd08be 0xc7c18b8c490eaa 0x17dc6348315063a 0xabc5f785f10bce) (w 0x11fa6c0c0cb114e 0x33f443d4db789c6 0xc5418f8c49115e 0x165c0c78365058e)) (q (w 0xabc6c0889f0b32 0x1a1c44488db10b2 0x17dc32b89411166 0x1b3246dc5f50be2) (w 0x19dc22f85971aae 0xc7c62488af10f6 0x17d42f885f7062a 0x355e0c7899899fb)))) (q (q (q (w 0xf2c0958057074d 0x1034058807b097e 0x138c44a87ff02b6 0x250c4f28d1f01b2) (w 0xd9443d88af066a 0x16642cd867d0cee 0x8a424a8cfd1aae 0x17d42f883e70466)) (q (w 0x1bc26e2c0cb0582 0x2c42b485710a72 0x1ffc0ad84b5081a 0x347c27180d9112a) (w 0x22bc19a89e51552 0x19f433b836510f6 0x8a46ab85990b36 0xb042fa85f10466))) (q (q (w 0x454087876293cb 0x1ffc25b812f1aaf 0xd94271848501b2 0x1b3410182050362) (w 0x21ec33b85990b2e 0xc5418f8c49115e 0x17dc6e2888913ca 0x36424f2c5f50be2)) (q (w 0x157430e861f099a 0xf341c3843b0b62 0x1ffc25b80810792 0xb0c162847b0caa) (w 0x32c45385750bce 0x138c624887b062e 0x22bc6c488950d9a 0x17dc18a85f1063e))))))) (q (q (q (q (q (q (w 0x10ec32342c386ca 0x2043ff447b850e 0x12dc3ff4dc5879a 0x161c23d8dc51bfb) (w 0x172c1b282c30dfe 0x312443d80cb114e 0xc7c45786cd09c6 0xb0e2fb83150be2)) (q (w 0xb0c2c682c50909 0x17c42fb86cd09c6 0x229c44f85750b96 0xc7c45783150196) (w 0x22ca161cc4910f6 0xd3c5c087ff11ca 0x2e0606588a71696 0x264c30f81d31475))) (q (q (w 0x74e23085e71272 0x22cc3808341119d 0x225427a86ef0f1e 0x1b2c6fe81d31702) (w 0x192c23084e307fa 0xb140cf8483090a 0x17c42f3858d0b12 0x32c45385750b96)) (q (w 0x22bc18b831d062a 0x74e624887b063e 0xaac22c807f0799 0x2e0611782290966) (w 0x3646c884e50dfd 0x161c0ad861d0c3e 0x10ec23d80b1120e 0x8a4155807f079a)))) (q (q (q (w 0x172c14385e7045e 0xd9406588a70aea 0x15744bd8dde88f7 0xf341e4843b070e) (w 0x138c35d82ab00fe 0x229c117822908f6 0x37f423dc3650196 0x74c1b28b81112a)) (q (w 0x22bc43d82c30cba 0xc5418f83171892 0x1aee4f2889f11b6 0x17dc19f8ad71165) (w 0x1bb237fc3370be6 0x2e062f985f70a72 0xd526e2ccc31165 0x236c14386bb0dfe))) (q (q (w 0x377e2a086ec8d77 0x17dc19b833f1166 0x29c48d4e078be6 0x1b2c37788b30556) (w 0xc5418f88af0a1e 0x8bc1148e0706aa 0x358a48dc2870be2 0x1d54703c6fd01ba)) (q (w 0x208408382af17de 0x179c2f985f71a9a 0x388622f80cb114e 0x34fc3aa81071c0d) (w 0x117c1578bef05da 0xc7418b8c4910f6 0x229c14385e706aa 0x388443d4e078196))))) (q (q (q (q (w 0x22cc18e83171892 0x22247038337067e 0x1aec46d89e5113e 0x2224703833f18d2) (w 0x1aee4f2889f0d76 0x4344f2c1ad0ec5 0x356410c81111c43 0x5e43f180f300f6)) (q (w 0x1ffc14382f306b6 0x17dc3768541112a 0x1aec42c88db0be6 0xa1c6e2828719de) (w 0x227c33f892499df 0x24843138d98924b 0x179c346833f1252 0xbc26e2c0cb114e))) (q (q (w 0x38c65438e2f892e 0xe2427684e90a59 0xadc173849d171e 0x7540e885e70caa) (w 0x682719c0cb114e 0x1ab46ce858b06d6 0x1d043cd8e330d56 0x38c40e887550ea2)) (q (w 0x229c2e585750bce 0x1aae18c83210196 0x1ffc496c2f31259 0x79c355849b020a) (w 0x2e4444a46ab90b2 0xd3c376851b0a82 0x17cc2fb86ab066e 0xc6459d8dc51166)))) (q (q (q (w 0x388c457887b0642 0x216432f867b0d02 0x1aae06588a70b96 0x1ffa5c8c3651615) (w 0x21640c7821905e6 0x15042b088949b3b 0xd3c45986ed0a36 0x17cc2fb8337067e)) (q (w 0x4a416882189b8b 0xbb408287ff05e6 0x33bc3558a81055a 0x1aec42c8889124a) (w 0x119424c4e2391b6 0xf1c3bf851b070e 0x22cc21d8bf30dda 0xce419f8dc50eb2))) (q (q (w 0xfe41228e23066e 0x36742c6858b06ca 0x15d42f385f30bee 0x1aac54082ad17de) (w 0x229c49285cb19de 0x236c35d88590196 0x1b43b14d9d9112 0xaec6ce820d005a)) (q (w 0x33bc35583151502 0x216446d8889124a 0x9142c5402d8d76 0x44c09446ab847e) (w 0x1ffc540c2f301e6 0x33be01686bb10b2 0x1bfc1aa83151c15 0xb4677820d040a)))))) (q (q (q (q (q (w 0xa1c46d86bb10b2 0xcfc34388b2805b 0x1a1c68242058dfe 0x1d6a106c5f30bee) (w 0x33a435dc317063a 0x236e18f8cc28dff 0x2cbe0e68b2f1309 0x24e2677c7070ef5)) (q (w 0x3722682c3190642 0x216408287ff01e6 0x367610289ad05e2 0x29026d2cda500bd) (w 0x3694520c38d0212 0x29c6ce88891ae6 0x367601080cb114e 0x8bc114802d0551))) (q (q (w 0x37b46ce81ec805b 0x8a41538287039a 0x79c06588a7045e 0x387a153c02d0b8e) (w 0x5ac4448c7f1c0e 0x17cc2fb86e30a9a 0x8bc11482ab041e 0xb42f1889f0ffe)) (q (w 0x367619b82a7108a 0x37ec4448d8110b1 0x367432b86670d0e 0x83c10386d10ffe) (w 0x211401685e3113e 0x378c16e4d9d854e 0x1a1c4448d8110b2 0x367437286570cce)))) (q (q (q (w 0x17cc2fb85e3113e 0x211410782070da2 0x2222153c02d054e 0x3943b14d818a3a) (w 0x30ac4c387629b3b 0x43463f49878192 0x1b840b84dc581ca 0x2d4094814502de)) (q (w 0x1bd2703c0970222 0x5740a981510d82 0x283c04380f118fe 0xefc6e28e070ec6) (w 0x83c2a987ff130e 0xa9c15582a90422 0x846114822f005a 0x1ac2153c7410ea9))) (q (q (w 0x2d34360c68f09d2 0x112c3c587670eae 0x191c01483f117e6 0xa1c2f3858b0b12) (w 0x17ec06588a70aea 0x29c2e385e3113e 0xcdc6ef4767915e 0xaac3b382a88f17)) (q (w 0xb411782290dde 0x31ca3b3c211112a 0x32b25a6c5f3066e 0x22f42408bf3820a) (w 0xc7c7134c7388be 0x2d341438355062a 0xb4712820f040e 0xb610888950ece))))) (q (q (q (q (w 0x37a432b891b10b1 0x17dc1aa83150d8e 0x22245a682870be2 0x84444a8767041a) (w 0x128a016c02d115e 0x250445942078226 0x146c4f8402d805a 0xc5418f8a608423)) (q (w 0x27c23b3c5f10bee 0x73419f8b2f1c5e 0x1340fe81e29237 0x7fc0fa8598809b) (w 0x78e01685f50be2 0x1ffa0fec75b0f79 0x1540f24941897a 0x32c02689411bc2))) (q (q (w 0xb471281fb045e 0x7fc0fa859a9283 0x1bc4521847e94c3 0x28c433b83650a36) (w 0x193c21d81e314c2 0x16cc322889f0c92 0x8a4154861b1476 0x70c14385f1045e)) (q (w 0x21ec06588a7005a 0x229c2e786d11282 0x12fc3ff4a438196 0xaa2521ca43195b) (w 0x8bc1148ddf83ce 0x4cc2b286ec9bc3 0xd5406c8337169a 0x17dc22f8cfd0906)))) (q (q (q (w 0x8bc02682870be6 0x21ec0658a431166 0x195c0fd81ff1282 0x2114530836503c6) (w 0x15962f8802d1bc2 0x22241aa83371701 0x19dc4578565063e 0x24940f188590cae)) (q (w 0xa1c6f0884503fe 0x227c52188b3005a 0x11640ff83ca8acb 0x13411482ab0552) (w 0x229c5438387045e 0x12fc01681c30196 0xaa22b2c7ff0aca 0xb4117822903fe))) (q (q (w 0x15962b288949487 0x30dc2da838b1335 0x36c1fc86490d1e 0x347c35a86b7004e) (w 0x70c2f3831f1556 0x15ec06588a7005a 0x15944a0887b09da 0x21144c785988717)) (q (w 0x17d42f889250cfe 0x15ec01681c3050e 0x19dc0f18e08931f 0x263c42c838b115e) (w 0xc7c68f438b9486 0x216433b8365115e 0x211449281e314c2 0x15ec521838b0ba6)))))))) (q (q (q (q (q (q (q (w 0x32c453802d0be2 0x78e2b2894110f6 0x74c16289431111 0x15d44a0887b0b1a) (w 0x229c0f1889f0b96 0xa1c32341d38196 0x229c0f1889f0b96 0x24e21c5c43b0196)) (q (w 0x290e2f3898f8c3e 0x13942ae8dfd1b01 0x11ec1e3843b1486 0xc5c0e9836506ce) (w 0x8bc02683150d56 0x28ec20f857510f6 0x15942e58a87070e 0x70c06588a7113e))) (q (q (w 0x1a0c32e8657005a 0x74e4a081e30582 0x12dc444861b18d1 0x5e43f187ff130e) (w 0xa1c0e9847b86b6 0x159451d822f009a 0x32c45381c30b96 0xb40fd81e3113e)) (q (w 0x134143847a83a7 0x172c2b28a3b045e 0x227c06588a70386 0x11ee01681fb03c6) (w 0x1bf421d8dcd0ab9 0xdac1b380db078e 0x138c23f848106ca 0x2224366845f071a)))) (q (q (q (w 0xc5418f82c3115e 0x179c2fb81d308f6 0x21ec117804d0be2 0x159454383871282) (w 0x32c45381e3113e 0x21140ff802d0386 0xb40e182871372 0x229c0f1889f0b96)) (q (w 0x1543b141d38196 0x3714079803d1af2 0x5e43f187ff0162 0xe1c0fa83c703f6) (w 0x78c44f8565150e 0x1340ff81c3114e 0xd9411780cb005a 0xbec2728a428587))) (q (q (w 0xd6c1ac85630d56 0xd941e3843b0586 0xa1c625858d07f2 0x250443d822f009a) (w 0xe1c51d841f0aea 0x227c2b285cb150e 0x70c06588a703c6 0xb40ff81d310b2)) (q (w 0x161c1c583c688f7 0xe1c117804d06ca 0x229c0f1889f150e 0xb40ff81c30196) (w 0x250c6fe88888717 0x8bc02680390716 0x2a1c1c3894110f6 0x32c45381e3113e))))) (q (q (q (q (w 0x36423d81ff0386 0x7d40e9885905ae 0x38aa016c02d03f6 0xc541ad82c31a3e) (w 0x250443d8287005a 0xaa40e988590aca 0x312a016c22f0452 0x1a34359404d832e)) (q (w 0x74e19f8cae8197 0x17cc2de81c3137d 0x148c36d41e38bea 0x1fa443d41f5867e) (w 0x7fe291855c83f7 0x261a154c07b0fc5 0x5e43ff87e300f6 0xe2e15682ea8587))) (q (q (w 0x11ee2ff85fd1271 0x15960898a5317c1 0x167a4a0c36514a9 0xdc0dd4987831e) (w 0x2496492884494c3 0x15a25a6c2b505d5 0x1c0a256c53b095a 0x142425648219042)) (q (w 0x6641b5858c895b 0x73c1c68a8698d3 0x360619d8b84950f 0x36224fcc4b313f1) (w 0x17c42fb867b0662 0x2da63448b689bc3 0x195231cc6391241 0x7342db4de9856e)))) (q (q (q (w 0x381e22c85689bfb 0x1bf2704cde110b1 0xd52705c7550396 0x1a1c5c04e1f853a) (w 0x388e0e688a69703 0x389634784c50d61 0x157c2b084e71571 0x1a4418d86b29c4f)) (q (w 0x38be27789389c57 0x1b2a704c31d1c11 0x832718c4e3062a 0xa641aa420d8dde) (w 0x31944534e338642 0x38de11e863e9c6b 0xd944a14e398c8a 0x38f638787549c77))) (q (q (w 0x38fe3be879309e9 0x38fa720c4b90ad1 0x19dc2cf4e4387ee 0x35c2722c5f50be2) (w 0xc0409b4e478bce 0x39263a887488603 0x28aa725c3f30c8d 0x391c453841d0846)) (q (w 0x18fa515c51b1c32 0x391e30086b107e6 0x75a726c5fb0c7d 0x393e3118e499c92) (w 0x39461a0833b0eb1 0x291e30d8a47119d 0x1ac2729cde1115d 0xc646cc86011c96)))))) (q (q (q (q (q (w 0x188c4e385e706aa 0x21ea72ac68d0db2 0x36642b584f10976 0x1acc358831909c6) (w 0x188c3788e550c76 0x1b443ff85e7138e 0x146c34686d90d4e 0x42401086fc8c77)) (q (w 0x39566b981ed03e2 0x117c4e74e5785e2 0xcfc31d8c84939f 0x1a4052463b9ca6) (w 0xf9c1178d590252 0xc3407987ff05e6 0x2f8272cc22f0ffe 0x294453812b00de))) (q (q (w 0xe1c0298b2f1c2e 0xc3472c84a3108a 0xf9c117882b0226 0x394c642851b0da2) (w 0x1ffc31d8889096a 0x18ee25f812c80a7 0x4c45298d270ec5 0x3c43ff4a538ffe)) (q (w 0x394e65688949c2f 0xc5428780e5140d 0xaa40954e5b8ffe 0x21a466180d90542) (w 0xcfc17681050ffe 0x1a4c27a42a9855e 0x16041fb878f0caa 0x245c47089430dee)))) (q (q (q (w 0x34b444f80d91ac6 0x36243b1867700d2 0x21ec22f850f18fa 0xaa418a8c491cb6) (w 0x1ffc2f885f71ca6 0x41c0848105115e 0x2164157833f05da 0x232a72dc89500a6)) (q (w 0x382418b8195032e 0xa746ed8cc303e6 0x41c72d884505ea 0xabc19f82ed0212) (w 0x14c42c87ff0bce 0x1b726edc8af112a 0x146c4bd8e4f9c9e 0x2ba4252889f070e))) (q (q (w 0x362432b865d0cee 0xaa418a8e09062e 0x17c42f385f703ce 0x11408287ff096a) (w 0x26fc157833f05da 0x229a154c05310b2 0x21146f58ab7956e 0x70c2fa85f30552)) (q (w 0x14c42c833f137e 0x22544578ddb1112 0x11468e84f28553 0x1b6421184c5127e) (w 0x26fc642886905da 0x239c1fe82af067e 0xaa4346831f0d66 0x225402988590bce))))) (q (q (q (q (w 0x1d8c0318d2c80a7 0x56c09c8035081a 0x142407a848b02aa 0x1ffa01ac7ff0452) (w 0xa740f842a98226 0x2ba642281c300b6 0x229c51a83b70b79 0x1f43f1829b1bda)) (q (w 0x8cc41585f30452 0xede02d87ff0bea 0xa6c696cded114d 0x1f41db87e30d0a) (w 0x21143ff805b15d2 0xede6f187ff0256 0x388a574c6651981 0xcdc52f82f10b8a))) (q (q (w 0x17d42f985f70dda 0x28aa660c105108a 0x19345c789cf09d2 0xbc41778339067a) (w 0x229c0e6838d1ae6 0x146c1c38cc10d0a 0x179c22f88bd1a26 0x41442280531166)) (q (w 0x2e3e284848a9457 0x17cc2e285bd075a 0x1e2c1784cc18bea 0x17dc66088a7039a) (w 0x387457481050be6 0xedc515887b0d02 0x22bc6f1822f108a 0x14c4598cad1bc2)))) (q (q (q (w 0xbcc50d43b7912a 0x1ffc6f183b70f17 0xa840bd43b7912a 0x1bb419b835506ae) (w 0x22542a085f30bee 0x287e2878a1e9457 0x38646964ae98dde 0xa74099835500b6)) (q (w 0x3643ff884505ea 0x191a656c85910d2 0x90c69d82391912 0x1d543488a4e9913) (w 0xb1c2f38c891b52 0x1a144538bef1913 0x34fc37e87371456 0xb1c012845f01b6))) (q (q (w 0x150465681e710d2 0x2ba4457831f055e 0x22cc1db8e5310b2 0x3222515c89500a6) (w 0xbb412f80450dfa 0xb1c0128355135a 0x322618f8869055e 0xcd4515803510f5)) (q (w 0x2254119822915d2 0x394c1db80531166 0xb7c0178762806b 0xc540798dbf0256) (w 0xbcc422829d06aa 0x1974339847314a6 0x1ffc25a811311ca 0xede5c083370a72))))))) (q (q (q (q (q (q (w 0x3222515c31f1c3d 0xc7c515886901b6 0x22bc29c83b710b2 0x21ec5c08337041a) (w 0x22243ff84b518c6 0x225402988b3006a 0x17542ed8924806b 0xd2029c0350b8e)) (q (w 0x173c01a420d8bb6 0x36a411c82c6876f 0xbb467e81071986 0x37dc43d845f1a7e) (w 0x216415785d5113e 0x834422833f00a6 0x78a106c0350b8e 0x229c10688890d12))) (q (q (w 0x216401a85c7076e 0x38644d641e380a6 0x14c42c88950a82 0x22cc34285bd0386) (w 0xedc45385f503c6 0xd601a85c70be6 0x330c45783151bcd 0x1bcc2f885f7190a)) (q (w 0xd44598553053a 0x211401a88b30a46 0x23540828e5880a7 0xfac1f385530aa2) (w 0xd44598523092a 0x414496405380a6 0x138c63381bc83c7 0x10ec1dc855d007a)))) (q (q (q (w 0x385c0438af71306 0x4e403e80970ec6 0x17dc11481790fc6 0xd43ff802d0be2) (w 0x157c718835a837b 0x5ca106c0350be2 0x2bc20dec177037a 0xc7443d86950886)) (q (w 0x25ac1aa86231892 0x148c2f388c30dba 0x6f410643b7806a 0x285c3108e2e837b) (w 0xc7c5f388e709ce 0xd040de88af0d1a 0xa7437983b7066e 0xf9c2a985510bce))) (q (q (w 0x14c42c849507d6 0xd4459852316c2 0x148c46a8105108a 0x16ca0dec0351166) (w 0x186c518820d8c92 0xc740cd82c6876f 0x75c3a487510df6 0x1b744d082690b5e)) (q (w 0xcfc08381091186 0x179c15788d5137e 0x66e01a852316c2 0x216445981bd03ce) (w 0x3264706405380a6 0x65c0c8889f02fa 0x179c43482c7004a 0x7346b941bd855e))))) (q (q (q (q (w 0x644453817d0773 0xb1c0de8025032e 0x6f615785e710d2 0x3d47228e3b10f5) (w 0x1ffc11480d90c16 0xb7c5ed88a68aa3 0x3534305c6670d0a 0x238423f80271b0e)) (q (w 0x1b3443d84e308be 0x17dc6f1833115c6 0x19ec02985f10be6 0x1a5614e833710b2) (w 0xbc415b81cb1aed 0x11fc0138d8705da 0x2b8c43d845f11c2 0xd5418a86cd09c6))) (q (q (w 0x17c42fb829d0d2a 0x36ca34ac8590cf6 0x1c0c6d2831502f2 0x7b40c7802105be) (w 0x7345208ded1ae6 0x1b9445386570cce 0x179c2f985f71c0a 0x2e244ac03500a6)) (q (w 0x348c21d876300d6 0x21c27185190aba 0x5b40b5815102aa 0xb41f583e102ce) (w 0x59e01a85530ffe 0x5ae02986570c15 0x5ac5dc851b02cd 0xd6418a81790fc6)))) (q (q (q (w 0xa7444a833706aa 0x14c36885530dea 0x28d20b3c0351bc6 0x8a40e182e91a8e) (w 0x5ae2fa82331056 0xcc46e288b91bfd 0x1ffc1798de31ab2 0x1a545b888450fc6)) (q (w 0xd442c85f70cf6 0x8741df80ba82db 0x4443b181ad010e 0x1f8c6e2807b1ab2) (w 0xd401681790586 0x37ea119c7ff05e6 0x199c086811113ca 0x1f8c3728d590cae))) (q (q (w 0xd6c1ab82a1066e 0x378c02985f30bee 0x21ea161c7ff05e6 0x227c0c78b131a5e) (w 0xb0c18a8c5f05ae 0x378c42282f30466 0x5b445781670dea 0xd442c85530ffe)) (q (w 0x5b6277844482cf 0x3642a88cd5113d 0xcf40de4233908a 0x6f60b383550672) (w 0x1ffc1a78cc71a61 0xd40bc87e3055e 0xb0417a8233037a 0x8ce0b38845053a)))))) (q (q (q (q (q (w 0x59c457831f0379 0x10f467441bd853a 0xd42f3855f0ac2 0x148428e83da8587) (w 0x21ec3ad8aa50586 0x312418e8317067a 0x6f4119835b06b2 0x21140b385e7053a)) (q (w 0x42437e41bd806a 0xb0e6b98d070467 0x26b21f0c3390ea9 0x1d621f5c35503d2) (w 0x3804381889f033a 0x127c4538467071a 0x179c174816b0936 0xb1c01281bd00a6))) (q (q (w 0x5ae0b382af0592 0x110c55c8c3715a1 0x67438c864701c2 0x1bdc38382990486) (w 0x341c16181090eaa 0xce419e816b1ae6 0xb2416380250bce 0x5ae0b382af006a)) (q (w 0x2ae42fe83670801 0x22dc34b878119d2 0x3842ba845f0caa 0x1c643ac81d70106) (w 0x1c0c37e87490e2a 0x36a437d86f70e0e 0xa841478109020e 0xd544d682ed0532)))) (q (q (q (w 0x6f40f385e702d6 0xd416482c7004a 0x1202041c167055e 0x1d64674870301ba) (w 0x179c5f788b70eb6 0x5ae22f82af006a 0x5ac45385e11a29 0x22f469f8387020e)) (q (w 0xc5c43d845f11fa 0x17cc0418c49063a 0x59c15780530bea 0x2ccc0d14083837a) (w 0x1c0c3a087a708ce 0x179c3ac87550446 0xd6c2ac86468803 0x2902222c2990486))) (q (q (w 0x1a9c200855183aa 0x386437488a70dea 0x17cc19b8339067a 0x79c02986d10aa6) (w 0x9428e851b037a 0xabc16384450592 0x100601a81670106 0x1c642fe8b3901c1)) (q (w 0x1bf437b8da91b9a 0xbb42ab8109020e 0x179c222840106ae 0x9404181bd03ce) (w 0xabc01a82c9058e 0x2a9449c440182ce 0xd42f3833d069e 0x229c3428db8888b))))) (q (q (q (q (w 0xbb40e1810702d6 0x17d42f98445135a 0xd428e8521055e 0x312443d8317063a) (w 0x312443d845f1a7e 0x59c15780530802 0x4ba029c083037a 0x44c6e4408381f2)) (q (w 0x5e46f187e302cf 0x81401a87ff06ae 0xb1a0b5c0531112 0xabc1aa89ad03d2) (w 0x8140b58859037b 0x1c920b5c0531112 0x94200c27f000e 0x26b41638045017e))) (q (q (w 0x2164157886911ba 0x5e43f1807b1502 0x81401a87ff06ae 0x2114222c0531112) (w 0x37243f1416b82d6 0x1a5625b8c6e8c17 0x17cc0e181cd156d 0x13b43ae47158bea)) (q (w 0xd642af823b0512 0x1c9642280350bce 0xd43ff81790c15 0x1c9427181fa8c17) (w 0x1c5417e860b0abe 0x81442280350ffe 0x14c44488591bc6 0x22243ff811302d6)))) (q (q (q (w 0x355c34a41fb80a6 0x22246f182d7035a 0xbcc0b5831500a6 0x7ee3ff885903f6) (w 0x17dc32e845d15f5 0x8146f547258be2 0x1c943ff881d114e 0x1e9e422887b01b2)) (q (w 0x15d42d88b4b1485 0x207444f8387114e 0x195c32e8677094e 0x366c27184e50d9a) (w 0x17dc25b860b0abe 0x14c44487ff0be2 0x22bc18b831d062a 0x5ac624887b063e))) (q (q (w 0x22243d381fb006a 0xc7c457831500a6 0xaa40fd816b1892 0x1d9a154c0531112) (w 0x129c32b86870de6 0xd42a984b70736 0x39439287630ffe 0x22243ff80d901e2)) (w 0xc7c457831500a6 0x2f8cc4910f6 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(5,1040455223477985427),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(21,6789194545579405975685),(22,1925297),(26,1925216),(28,70126110225840184721842312),(38,486445391383273513),(41,15771435095),(65,65289853400911829846261893),(100,972878684850643080),(101,69827377856572),(105,12081062043),(129,7859209291242790887558),(159,1126021967399051411),(171,990904630581084305),(179,118207768854673),(181,15771435068),(182,563003284902903825),(190,17614299400529598587940015374877212676),(191,16913375373),(192,815235655193903188),(193,125908847091925),(194,139102516822169),(205,1058415737259335720),(208,10773132750418941878276),(209,10773348923201055662084),(210,10773348927599370608644),(221,810742502202318980),(222,34088887427113),(223,68010194880076613185478804),(224,1026919682631049348),(233,8523849831),(235,10847144907794660253702),(240,95668787273862),(241,99517144965143),(242,126455515504774),(250,69827176439895),(253,129199596355636),(254,1652879341253935148),(255,572010485164728400),(258,15772344383),(259,999917878962077849),(262,554003234286264358),(264,122604069830694),(272,9445881522748867125436),(273,1806001728584532012),(281,1787976882365546500),(296,810740302977540228),(298,70730351792705522560581780),(305,468430989384081446),(307,3355828239),(309,990910679573176468),(317,113260906021007),(319,1252047979570151442),(339,1319612968828518444),(340,129203891404894),(351,990895282047819909),(353,1787980734951374852),(362,626468994951359375908892221589),(363,846777897163456660),(368,101167217877125),(382,4094124070),(384,155037179830299),(390,1144036362820960398),(392,139654017376430),(404,9335106447525834768546),(407,9445872477612233072813),(430,887298196832829572),(431,896305396087570564),(432,950348591616016516),(433,124804368744580),(450,1026937276964839556),(453,12012994598),(467,1035945575865442438),(475,572014334193680422),(476,56630687637523),(493,1837526928123871308),(495,923326993851793540),(496,1783483730783223852),(497,932334193106534532),(500,986377388634980484),(501,279256165802909733),(502,119860593524899),(512,3173119231343938551812),(518,108313439240333),(535,76775054650753708889129102),(536,13429788191944442740780),(546,129203958513724),(564,14757800630218742456338),(571,981902380739747986),(573,32947139749155317058322478),(581,990910679573102740),(585,9261364524272049627284),(593,999917878962077846),(596,140202229817479),(598,123709488275664),(613,52232909922324),(622,9371954918370892693659),(633,32040076413534074370113612),(663,38085074455495893823635532),(680,57181517570055),(690,69823657410009291241570457),(699,213861857525859),(703,37782953708079925550268453),(717,1062977070777794724),(720,34088216289321),(735,1071984270166769830),(737,1031423831812808851),(760,8670645336508190924853),(778,130307430383788),(779,138554371571884),(788,13503584176538181550126),(793,139654017630414),(794,131407076245678),(795,139654017433774),(796,572025879468318782),(797,1013411081497002132),(842,7932928706945544798356),(844,14905536733288342437946),(852,4612172464368527114300),(853,468429893160902701),(861,1842030525804879918),(864,68726725238869),(869,1153060608667254972),(871,1148536666665402575),(884,1153061708313116862),(885,125355601207437),(891,213856219611140),(892,572010484829167686),(893,216055242866692),(894,218254266122244),(895,262472608211103519599451611182),(896,1751958533056086060),(897,222652312633348),(898,3318039),(899,224851335888900),(900,959366236499771539),(903,3252489),(904,3318025),(905,3350793),(906,129207045005351),(909,3252501),(911,3318037),(912,3350805),(915,11207688242),(916,3350807),(917,3186971),(919,3318043),(920,3350811),(925,3318049),(927,3219749),(928,3252517),(929,3285285),(931,3350821),(933,3252519),(935,3350823),(936,1769972931565568044),(937,1751958535203831884),(938,1783483730447679532),(939,1769972933713313868),(940,1819512527466643500),(941,1842030525603495980),(942,37480611392548597437677612),(944,3350845),(945,129202415255684),(948,3252549),(949,3285317),(950,3318085),(952,3187015),(954,3252551),(955,3285319),(956,3318087),(958,1806001730732277836),(959,1824016129241759820),(960,1783483732595425356),(961,218259904036963),(962,224307217989731),(963,216060880781411),(965,1013409433303326868),(966,222108194734179),(970,3318109),(972,3187039),(976,3318111),(977,125908376821907),(980,15053110685878018850874),(981,14499708363666732302394),(982,80273342496875),(983,756685010740740136),(985,37480722248671019093557292),(988,1026900988382969956),(991,954843394345042004),(992,1134987379439861884),(993,1143994578694602878),(994,963850593599782998),(995,1035908187637710950),(996,83572682702980),(997,1008886589873487968),(999,9261373532570748764310),(1000,3984965149811403989012),(1003,810728206269186100),(1012,990910129817165977),(1016,604183958513249628683049336892),(1026,127008022667411),(1028,60480052568102),(1030,567041827846159105529970335794),(1031,3984965149812410720297),(1032,307041169708493863709477290060),(1034,9999654948),(1036,1153060609606721597),(1038,1040449725516685462),(1040,14942326625993236824068),(1042,9261364524271848161428),(1043,1031448024491663570),(1046,990910679572062229),(1048,1765467134257324038),(1051,3837377668281373466665),(1061,9335065928322052685958),(1071,262461424171356899302904479748),(1072,9408893443614701092999),(1073,77380587633871626778149068),(1074,77380587534781988810170516),(1075,8523422683936004055175),(1076,4026966036),(1077,8449437547607555735699),(1078,1035926878865449012),(1079,4161011729),(1115,463924093772251215),(1116,846777897163497605),(1117,69827377741886),(1118,51682885672982),(1119,9408979012007419617453),(1120,563009333223923780),(1121,69825297276990),(1122,557135889458781340596358414471),(1123,8523332619641111781512),(1124,468430990793293846),(1125,21103644616109065685745928690177458180),(1126,631423777755100336306609701014),(1127,69827176489022),(1128,1153061708313116883),(1129,8254898198),(1130,8523595798),(1131,8634089648575770771606),(1132,51682885484566),(1133,69827377406000),(1134,4161183766),(1135,9445881522748330311893),(1136,50583374045204),(1137,9408839395470833500310),(1138,1148536666665402521),(1139,69827377725500),(1140,103366240919692),(1141,954847243776589908),(1142,123709488226454),(1143,9002984002601855647877),(1144,959382181498790021),(1145,1130522268021465221),(1146,126456656355462),(1147,495453140528439366),(1148,977380085454241844),(1149,8117540287063797440665),(1150,51682885673030),(1151,1580821749363753036),(1152,9408979022453115945148),(1153,125356406022196),(1154,119307280056404),(1155,60480052396080),(1156,119307280056406),(1157,7932847631706153353351),(1158,128104447279204),(1159,9003074083391570215081),(1160,9076843046387410722982),(1161,1040450275608510614),(1162,69827377872990),(1163,3557064724),(1164,1108009217821393049),(1165,572014334193623081),(1166,9003002018649834406093),(1167,1144033612632408160),(1168,69827377872958),(1169,1139531666433941652),(1171,122060287959175),(1172,8523825246),(1173,9113790554088039424148),(1174,99517144965270),(1175,55528894382125),(1176,5132068673494926748087891515539488),(1177,1148536666665304214),(1178,9371635122109512581172),(1179,69825901232176),(1180,32039854985043497118449708),(1181,1098981675520925843),(1182,968383332164452484),(1183,1837528577726980174),(1184,972894627433259077),(1185,47834460618772),(1186,139653278580841),(1187,1153060609606779061),(1188,84122639433780),(1189,1139529467276443796),(1190,1044953874564694152),(1191,1108004270019068039),(1192,118761551667347),(1193,15302066281),(1194,139105066483838),(1195,8523218976),(1196,945853788350218387),(1197,9003002016999425859732),(1198,69219120699700039325655188),(1199,1134990675491397717),(1200,468430992873914404),(1201,1044936279962443912),(1202,1153060607592603709),(1203,8634107674520225783943),(1204,1013428677844189334),(1205,69825498669118),(1206,46733808001044),(1207,1153061707440652496),(1208,69825901346878),(1209,9335097462319832735908),(1210,1153060609606820021),(1211,77379886544991440625787077),(1212,572014334193713222),(1213,69825901404230),(1214,69825498636310),(1215,84122774044758),(1216,118761551667348),(1217,972861642219094161),(1218,8523235366),(1219,9003074083391570214949),(1220,6493952053811352813704),(1221,9224322400842373619866),(1222,1044961022799683748),(1223,274854729056008854737420501036),(1224,9445881522749001547998),(1225,32039670540121858879045636),(1226,262474724200281259724616548388),(1227,623995532908949338447685451972),(1228,4026966052),(1229,32040223973969267557703684),(1230,33538460491814),(1231,563007134804443172),(1232,572010484829143110),(1233,53332488618001),(1234,16980336855),(1235,76473561146694288360972484),(1236,9335097462319832473764),(1237,76473634987712128386293907),(1238,4161183782),(1239,1139539361270186146),(1240,463926291520200745),(1241,77078097897519443577815218),(1242,3984965149814021595204),(1243,604186074354943536038968729682),(1244,3837377660034230853670),(1245,55528894308390),(1246,69827377856604),(1247,8523259942),(1248,76473634987712128990462130),(1249,1148555905367113890),(1250,68723033899040),(1251,8389607469),(1252,4686036011750017957937),(1253,122058542899350),(1254,68727664771125),(1255,563017029469773901),(1256,11878776864),(1257,81919790981188),(1258,8634116660276118233255),(1259,67623992074260),(1260,68725651185684),(1261,495453140528119846),(1262,563009333223923732),(1263,2535558722513438571090238933188645),(1264,1053946228801650850),(1265,68725651431484),(1267,9261364506677514371220),(1268,1126021967399051474),(1269,140202498285778),(1270,76473634987712128721838227),(1271,8560320698775009263749),(1272,69825297104934),(1273,9408965512754617868478),(1274,75566940623001157109170323),(1275,108308070047826),(1276,123709823836368),(1277,9445881522749001547966),(1278,12818104342),(1279,3557081110),(1280,47833453740054),(1281,7969952822025031950489),(1282,68727664844892),(1283,120958896734355),(1284,936845491127328910),(1285,68725651243059),(1286,9371909852130196578344),(1287,936832844864536709),(1288,1139529467276443801),(1289,120960977436820),(1290,81919790981202),(1291,68727664451629),(1292,1135011022027194523),(1293,1013411082570768532),(1294,32988100558865),(1295,1153061709319774424),(1296,8302025743849005637831),(1297,8560262142083107954821),(1298,486445941139071012),(1299,3984965149811403948052),(1300,495453140528291910),(1301,68723637919785),(1302,4612176960270029594628),(1303,1148539964663128218),(1304,69827176489054),(1305,990895283725566097),(1306,631419243840446821342454792354),(1307,1040455223679320279),(1308,9002857885867424759829),(1309,495453140528439334),(1310,828761847171096613),(1311,38387490413869084560539692),(1312,468430991934144519),(1314,73752444818694071368491141),(1315,572014334193483838),(1316,1153045214430691533),(1317,1153045214564933848),(1318,118759605084293),(1319,68727664844860),(1320,563007134804508708),(1322,972894630654935133),(1323,846777897163456665),(1324,121504558719036),(1325,1126004373065261234),(1326,120958897053844),(1327,105014636109975),(1328,810742502202318997),(1329,1035944471051493460),(1330,9076843046387410083975),(1331,138553766936681),(1332,69827377815646),(1333,1022420481855627428),(1334,9408884439714182512806),(1335,1022418282630906004),(1336,8781690634858913120422),(1337,9408852906269715513494),(1338,1013406682913554568),(1339,8449437547608159715461),(1340,9445881521099733065791),(1341,109407715909714),(1342,8560329700476370092167),(1343,9408852906269715611798),(1345,9408965512753543241791),(1346,990895283188695173),(1347,463926292795170823),(1348,1071978770998018193),(1349,1134986279256465449),(1350,9335065929974743187604),(1351,73752444949314401467441285),(1352,9445881518899099295766),(1353,125358553505876),(1354,633902378211967181993612247202),(1355,454896551270432809),(1356,9003002017000365129797),(1357,68726255165481),(1358,9261305965378909757502),(1359,860283745827127432),(1360,1747442840008957956),(1361,4612172464368527310884),(1362,53332018831392),(1363,130307430383781),(1364,382843355748802580),(1365,563000534983155732),(1366,262474420308376188456381071364),(1367,9445881522749001416894),(1368,131398888128560),(1369,752191854459879465),(1370,972870438513459348),(1372,1837526928593731665),(1373,495453140394049613),(1374,9261373529272213880982),(1375,60480052568105),(1376,1148555356550946997),(1377,4026867744),(1378,7181500464),(1379,1153045214430666960),(1380,968371786755506323),(1381,14429888659),(1382,4160929811),(1383,4501496501875354673202),(1384,53332421550148),(1385,9335178535359059173437),(1386,130307430523052),(1387,9408965512754617835710),(1388,617050326775963684),(1389,999903580948406407),(1390,139102651064468),(1391,120960709206197),(1392,37480611536681379847323724),(1393,1139548160517644476),(1394,468430992672604201),(1395,468430992873930793),(1397,1139529467276443853),(1398,3837377674879047172133),(1399,8523227183),(1401,27490542338055),(1402,1144034165945630846),(1403,114361021636741),(1404,121501739794452),(1406,130299510718544),(1407,8634058123376835305605),(1408,7181500496),(1409,486445940736655439),(1410,1108007568553975958),(1411,572016533284118608),(1412,572025878931578965),(1413,68726255534148),(1414,572024230200721457),(1415,16912310332),(1416,69827377799228),(1417,4612154448320481894436),(1418,8389484636),(1419,67076786634811),(1420,972895730905170070),(1421,8389361723),(1422,9408965508355497582782),(1423,69827176046639),(1424,8523702334),(1425,6936791015617329299604),(1426,3984965149810598518789),(1427,32040223973969267557703701),(1428,127008492937429),(1429,3099395315889445421062),(1430,58830852235300),(1431,572014334193483817),(1432,3288719382),(1433,549495786166698034),(1434,8449455565305607004329),(1435,68725651120160),(1437,563007134804648013),(1438,549493036112207895),(1439,4612172464368527310916),(1440,563007134804615245),(1441,468430992672219143),(1442,31435871794148946349441060),(1443,486445941273698340),(1444,262473817100029646078455365636),(1445,3837386691975785865248),(1446,4161232934),(1447,1135029716073300092),(1448,12818202662),(1449,486445941273698372),(1450,468429892825489444),(1451,9335011867534740979864),(1452,1153060608130326709),(1453,8523702366),(1454,1031445275242807444),(1455,69825297104955),(1456,8523595835),(1457,3431436709216217350150),(1458,3837377684776262672452),(1459,134702322122836),(1460,130857387729111),(1461,468430992873545735),(1462,9445872497403442266260),(1463,9445872513900345000045),(1464,9335178535351274446865),(1465,3837107435808439205893),(1466,1026940575633997924),(1467,77078319285472674971369662),(1468,127008023158934),(1469,752158315597078536),(1470,972895727079120967),(1471,972895723387936791),(1473,58830852235332),(1474,69826370846779),(1475,66800715437450194964250757),(1476,8412683654554367066212),(1477,70730204196258027511496836),(1478,68725181653069),(1479,1013428677709955220),(1480,108310284771426),(1481,68725651497020),(1482,1819512527466668073),(1483,981902380337037398),(1484,9408843900169905340502),(1485,9408947493957323702462),(1486,314468809981099630207420448812),(1487,50583642480708),(1488,626471413061316077540284399778),(1489,56631627472937),(1490,8560329700476840444040),(1491,38388006931716396070641746),(1492,8634058124478226407589),(1493,633902378211985201893505482950),(1494,14942434715138039472204),(1495,14610393321811267543116),(1496,1004420928631717972),(1497,131400163115070),(1498,906210193905181372407999758382),(1499,563007134804607024),(1501,1098981675520925859),(1502,9261364504478491115668),(1503,609136625549340423124380074134),(1504,4612154448320481894468),(1505,9408839397120100843670),(1506,118211795656837),(1507,68726725247067),(1508,68722698330144),(1509,1040453574210543766),(1510,1108004270019068111),(1511,70126110225840184721735812),(1512,74357498236005667501834374),(1513,1044953874766020741),(1514,70126110225840185393381574),(1515,73752444949314404689027219),(1516,56628070391844),(1518,77380661420849021262217422),(1519,8191327264457340993574),(1520,69823657410009289765077124),(1521,990904630581035153),(1522,792713258406576263),(1523,572025879535558743),(1524,8560081976655522889765),(1525,1468220762757849127),(1526,68726255427661),(1527,6912622639),(1528,56628204453895),(1529,972861641278545941),(1530,468430992672677895),(1531,1148538315999994054),(1532,8412683654553561759844),(1533,70124486754715918167769221),(1534,9076843046387410346119),(1535,42374132388109497791028127430919815206),(1536,68727664902197),(1537,88859811269304740122779671),(1538,9002857884217955917977),(1539,1153045214564909263),(1540,140752589619407),(1541,8191282194922742087814),(1542,8302021206160155213958),(1543,6198795139782940852264),(1544,972878686729740421),(1545,756688860172288040),(1546,77380661434358717813727397),(1547,5071211541165059919798140304507026),(1548,9335065929974743072916),(1549,563007134804508732),(1550,1044961020786016365),(1551,563007134804508725),(1552,125355600715816),(1553,486445940870610961),(1554,7785255666367503343748),(1555,53332488224785),(1556,972878684850552967),(1557,972878684850626695),(1558,118761685311583),(1559,8449455563656138211476),(1560,972878684850651271),(1561,604184865318294815096062640276),(1562,1044942874816946247),(1563,3689691126247949647876),(1564,76473782561666368001245357),(1565,69826236964912),(1566,130300651561008),(1567,572025878663045180),(1568,756688860038086696),(1569,9003074085041173471396),(1570,828746454143213701),(1571,126459138875433),(1573,59380540940324),(1574,1004423673317326988),(1575,1044953873960206407),(1576,9003002018649834406021),(1577,67076786634805),(1578,9445881505702812704918),(1579,8302025742199402438809),(1580,120960776315013),(1581,1405091244346578961658906339452933098419961862),(1582,1148545463832297679),(1583,8449455562006065258644),(1584,53881573187643),(1585,140202162692249),(1586,1071984270166999255),(1588,3837377684775725506565),(1589,1031443076219551892),(1590,69218973125734253294755900),(1592,9445872510600803426485),(1593,65287639575417763100549205),(1594,1153061709319774389),(1595,70125593703468927250366550),(1596,1062977070777933988),(1597,9003042556542897692836),(1598,8117540273316076634245),(1599,6789163011584847675537),(1600,9002984002601856114836),(1601,34087612186641),(1602,8523849822),(1603,1013431976446263389),(1605,9076798002144061571207),(1606,130307430326444),(1607,8191327264457945718919),(1608,37783470230429187420225597),(1609,9076798001593970114695),(1610,9445746396616224137297),(1611,999903581149708423),(1613,69827377766487),(1614,81917643235378),(1615,17248813183),(1616,139102651064473),(1617,972861642219094151),(1618,1153045214564941977),(1619,9408884439714383601799),(1620,15101255815),(1621,1013431976714764493),(1623,69827377815614),(1624,73752924434039987816964244),(1625,1031445275444158612),(1626,1031445275242569881),(1627,9003002018649833898131),(1628,8388976672),(1629,1031443076219043987),(1630,9003056070092773687460),(1631,1013430876934635727),(1633,8523317296),(1634,9408852908469007302810),(1636,7969930297429825101957),(1637,1013431976446263501),(1638,8523259926),(1639,138554371571901),(1640,60480119504937),(1641,68723033915428),(1642,55528894308372),(1643,1062977070777794597),(1644,972895727280881800),(1645,70126220762165797121491079),(1646,563003285440184388),(1647,9076870068535266394247),(1648,10133848102),(1649,9076798003793396162710),(1650,6510067729),(1651,1108005919353659542),(1652,15053020599040051159118),(1653,972878684850667655),(1654,626473226745130336671731679280),(1655,179771359150084),(1656,8560262142083107987609),(1657,9335065929974743187652),(1658,1148557009039925461),(1659,7859141737249454194841),(1660,11878776892),(1661,1013430876934635615),(1662,8671014675656959565877),(1663,8449437547608159846548),(1664,1067478470777864340),(1665,1013411082570768534),(1666,37782842978067640652111918),(1668,981901280825409620),(1669,9445872501804106219668),(1670,954847243642388564),(1671,262474420013228281626552745988),(1672,477438192128532521),(1673,47834460635158),(1674,9408911461862038323398),(1675,56631627259945),(1676,38387305887874955239481388),(1677,604186074354943536044875022504),(1678,1842018980395655174),(1679,563003285440069692),(1680,119860593524888),(1682,1053966022494265479),(1683,999917878961578119),(1684,5192923331761572821935160869372066),(1685,20771662150582959212592493219796893702),(1687,959367887042322580),(1688,828746454143238289),(1689,418881499220639797),(1690,7859069662060277170216),(1691,15053110685878018891834),(1692,16040902799),(1693,563000534513369133),(1694,138551150149807),(1695,47834259144711),(1696,1468229559052197894),(1697,73753035317191154398240964),(1698,94295721447257509439898436353551808658069276392996868),(1700,563003285574426644),(1701,563007134804705316),(1703,8523825255),(1704,9002961468658854166676),(1705,9335097462319832539309),(1706,125908511531156),(1708,6678482547142590365841),(1709,828755250437603476),(1710,14610321265866765189166),(1711,130307430383757),(1712,15053092659383337893938),(1713,454892702778163205),(1714,9408979023553500029150),(1715,56628204609558),(1716,140754468692149),(1717,8486511172589284270176),(1718,130307430424748),(1719,1144006672785416293),(1720,38085074460002242498510924),(1721,5838782483),(1722,13503584176538181550119),(1723,234198726703366148),(1724,815244451555491988),(1725,10773348927599706152964),(1726,7969961814929628668051),(1727,9408884439712303276198),(1728,8523726907),(1729,77078245480481981489201327),(1730,1008890439305035872),(1731,391841756427231236),(1732,9335178535360133865660),(1733,57179973738535),(1734,307042379040186887255003611212),(1735,68727664771117),(1736,2150192940044241336510272697122852),(1737,69826371084375),(1738,69826370846742),(1739,3763487110841554223108),(1740,314468810017979606455237853228),(1741,53332622811168),(1742,1058430035071910020),(1743,30829305680793252013326340),(1744,32038674249289996760563716),(1745,262470492295739762521602695174),(1746,81073589989720068),(1747,161079661477892),(1748,247606143699950350403966746630),(1749,572017631654699070),(1750,1008926177124515936),(1751,32039854985043494433767428),(1752,139103053660312),(1753,1819512527600820256),(1754,495453140527947798),(1755,121501739794500),(1757,130306893258900),(1758,589330189420618157237992784041),(1760,314474552821478172112336691253),(1761,572024230133956687),(1763,8560329705974398263431),(1764,968358042591723665),(1765,234199826416320516),(1766,14610298741271156154444),(1767,990909029164458132),(1768,120960574496901),(1769,1153060608667295932),(1770,563003285440184340),(1771,972894629849669782),(1772,15771959401),(1774,1108014716520554631),(1775,97318457409577),(1778,32040297760945562395926534),(1780,67076786634771),(1781,56629010014249),(1782,468430989316923400),(1783,105010273099817),(1784,10133946421),(1785,972878684850667667),(1786,262470492369526738814427611140),(1787,129207985938601),(1788,309517956961044677848734318638),(1790,495453140528185385),(1793,8301994201057145987225),(1794,9445881521099197178046),(1795,1013431976714764433),(1797,262460819450183666109136388100),(1799,549493036447842323),(1800,549493033964576787),(1801,4685914399718014181426),(1802,51682885648403),(1805,122059146903687),(1807,4161241129),(1808,71031070384913203875471494),(1810,68726725271643),(1811,15053106172381042032672),(1812,65289336792998574176665734),(1813,68726724976693),(1814,631420452987776003434855211153),(1817,8389115949),(1818,8781708652556695822438),(1819,495453138984509485),(1820,60480119504941),(1821,108307734503444),(1822,1193512179262144556),(1823,37480611550193828399530060),(1824,1013431976714739920),(1825,37480611550193828399530053),(1827,563017031013433421),(1828,262474118076930293647676858374),(1829,486445940602413104),(1830,563010433540989008),(1831,21103644621071706618048893465926098950),(1832,1819524075560099884),(1834,119989724911358835788398615),(1835,119989724911366532839579686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ffc2fbc4b71569 0x14c44485f10c17 0x5ae15481fb02d6 0xaa6082820511b9) (w 0x14c44481fb02d6 0x65c2ba899482d7 0x19442da88a683f7 0x128c17583870732)) (q (w 0x22243ff84b70e2a 0x1c560b5851b00a6 0x294392c0f11305 0x8bc25b89270ec6) (w 0x14c44487ff07ce 0x5dc09c816b0a36 0x3c46ce476782e6 0x5e464147a78ffe))) (q (q (w 0x5ac28d87669057 0x5ac19b871482d7 0x3cc34a416b908a 0x222438ac7ff05e6) (w 0x17da3b3c16b00a6 0x1d9c42c84450be2 0x5ac02988890ffe 0x1ffc02988890226)) (q (w 0x229a0b5cdd900a7 0x33f444f44458b9e 0xabc48b82c90b0a 0x364079848310b2) (w 0x117c02985c70ffe 0xe1c68a84448be3 0x171c2fa85f30932 0x33f4163476780a6)))) (q (q (q (w 0x23d410b818f0382 0x4e460581731c5a 0xb41f382290ec6 0x22cc15780530b8e) (w 0x5ac0f388590336 0x38b422241c18ffe 0x1ffc0b580530b8e 0x97c18b8da08453)) (q (w 0xd641ab8107052e 0x5dc19b88dd05d6 0x8a43f180a502f2 0xf9c11781c1003a) (w 0x117c1578d3f0bce 0xd442c819b1166 0x5ac3ff808103ce 0x22cc22f87670a36))) (q (q (w 0x5ac0f388590336 0x22243ff85f11af2 0x1a146ee41c182d6 0x70422280530b8e) (w 0x35e442c819b1166 0x79c02987ff0be2 0x2fa20cdc88902d6 0x3643d3891700d2)) (q (w 0x14c2e387ff005a 0x8a606e86fc8383 0x26b40e181c10c15 0x66c38a8859040a) (w 0x176c029419b82d6 0x8160c789168383 0x17d42f985d31c69 0x3882117c0530b8e))))) (q (q (q (q (w 0xbcc10d821d00aa 0x14c2e387ff005a 0x229a14bc16b0336 0xbbc19c833d18b6) (w 0xabc46e8d151a7e 0xe1c24d85231166 0x17d42f385f31a26 0x66c08280530b8e)) (q (w 0xa5a01ac03508be 0x1ffc01a88590102 0xbcc5fd403582d6 0x1d402985c7005a) (w 0x66c08a810f0ec6 0xd4444822f108a 0xaa4444402d8ffe 0xb442c819b006a))) (q (q (w 0x37dc2ea889e805b 0x2114029802d10f6 0x64c3ac402d8382 0x1240f840358efe) (w 0x1274029c3910086 0x108c20c864482d7 0x7060238dca8337 0x8be22f88bd0932)) (q (w 0x37c02980bf1a25 0xf6c3c087210eea 0xaa601481f2852f 0x11fa1f3c6ef155d) (w 0x13145cf4445986e 0x179e3b783db06de 0xe340f8803f1a25 0x2d9423f41cf839e)))) (q (q (q (w 0x132432a45f186ce 0x107c48a45f389ea 0x13d22fac5290932 0x350424c460b87aa) (w 0x1d8e2748b928e2b 0x157c20b84e50f01 0x117c2b084991b36 0x1e9e30486b28ecf)) (q (w 0x2afc6b985eb1b5d 0x1a9c27a47e3839a 0x211602481ee8fff 0x1aca3c7c78f09e9) (w 0x72c6cb48598d22 0x21ee19f891b05e2 0x17ac444c33f0db1 0x1a6432a48958bde))) (q (q (w 0x127420e887a913f 0x35ec0f8487b88be 0xfdc61b48a783de 0x22ce0118c36915f) (w 0xcfc6ca85af05e1 0x1bec6cb879b0a5a 0x273c1ed48f5883a 0x249629385290d1a)) (q (w 0x265618e819d0599 0x31d23d3c3210f4d 0x200c40089e58dde 0xd52521c7ef0fee) (w 0x2e540f68193064a 0x73432a82e5056a 0x1c0c6cb875f0aea 0x13a424c8047020e)))))) (q (q (q (q (q (w 0x22f422f83d50992 0xd244fd43d586d6 0x1e3a3afc6850c5a 0x11c1fb81070dee) (w 0x120424183d506d6 0x1e3e22f8499117a 0x294e20b841f19a1 0x2a0620b841f1c99)) (q (w 0x2ade0bb8d390dd9 0x2ba602383890fc5 0x1e3c5748a811bc9 0x11c24083f707aa) (w 0x120c1b588bd0932 0x107c31f43d588be 0x2ba603587c08f1f 0x195406287e31b2d))) (q (q (w 0x17bc1eb83d90bda 0x120c1fb836b07aa 0x117c24c80470902 0x41c61b43d5917a) (w 0xa414e81f295e3 0x2ecc2df4afb8046 0x11c1fb8af09673 0x2e063bc878c96cb)) (q (w 0x126445e8afb16c9 0xc6442c4b6588be 0x30dc01481ee9727 0x260a5d9c8b3039a) (w 0x294c6f24bb9897e 0x120a5edc1071766 0xf5422f848116ca 0x1d143b6836e87ab)))) (q (q (q (w 0x29b62bc8a6c96cb 0x24e25fdc29d1589 0x33a2605c3890392 0x11c083870714a6) (w 0xdac45e845f0932 0xaa601182a894a7 0x139402383f717b5 0x22f422f849914a6)) (q (w 0x1e3e20b878e94a7 0x63c59688b303dd 0xab406282df05ce 0x195433d80f30662) (w 0x17b43fe8857115a 0xf542768a530bde 0x120c24c83f7008e 0x31622f88bd0902))) (q (q (w 0x7ca1eac01f16e5 0xa7400fc01f004a 0x316062822f1167 0x1952529c6ef12e9) (w 0x1d525b9c5ef0bda 0x9c0e0428b8516 0x22f423f84990383 0xc741664bdb88be)) (q (w 0x65c61b4c498322 0x12640238107122e 0x120424183f7117a 0x65448b4c6788be) (w 0x1b72633cc6718df 0x6444654c758c46 0x4c2465c197055e 0x25c02c4c83897e))))) (q (q (q (q (w 0x1e4c3b5836e9913 0x1e3227ac3f709ea 0xe242bb476b8efe 0x19541b7899b0eca) (w 0x15de1fb84f50d5a 0x326614a828d0ea9 0x1e02656c3fd0861 0xa2a660c4f109d2)) (q (w 0x36940f7428b8526 0x1bf43aa828b04be 0xa4e1e7860a8517 0x182e556828b03d9) (w 0x2ab60f681c50ea9 0x22be24088af0905 0x1112663c1cd1a1d 0x1ea2222c3cf0526))) (q (q (w 0x31ba264c4c905fe 0x33544574c6f81ba 0x2ab267ecc6f08be 0xb1c18e8317172a) (w 0x1e5c2224d07855e 0x9b432044458e0e 0x2dcc0c88cc69a47 0x117c2228d97055e)) (q (w 0x8ec17e828a9a5b 0x73469681ed058e 0xabc5b984451b2e 0x65c683423b88be) (w 0xabc5b9823b05fb 0x8ee37e870308be 0xd54181833d0ea9 0x5ec3c6829b0caa)))) (q (q (q (w 0xc7c0c88db3198e 0x1cdc1578b731a0e 0x1bf4381845f1a5b 0x1c0c67e823b05fa) (w 0xabc5b98c6f0dfa 0x8ee084810708be 0xbf617583030ca9 0x31267ec64d0d61)) (q (w 0x117c45e84990476 0x319e23e8c668477 0x7c416282e906a9 0x1d9c0bc8da51a0e) (w 0x2fc06e87030dfa 0x22f422f8499008e 0x351c1578b729a8f 0x319c241829d08be))) (q (q (w 0xfc42ae4c6788be 0x11fc05f80dd186e 0x12640238c670902 0x31411d88bd08be) (w 0x26e46a08d8a8477 0x182c3ac828b0ef6 0xacc15887070e06 0xb2c166836b048a)) (q (w 0x65c59684830fa2 0x1c0c37e8d068c17 0x117c24c804718cf 0x182c06e80db117a) (w 0x117c24c88bd008e 0x31411d8197165a 0x8ee0218844818b 0x7ba049c09302b5))))))) (q (q (q (q (q (q (w 0x8ec24e8045007e 0xd5c14d817a8477 0x6441628e5106aa 0x191c2aa8e3e8c17) (w 0x132c62483f70f66 0x66c5fd84810906 0xfe43234845853a 0x38fc1fe8e4a9893)) (q (w 0x94601982509a8f 0x13146a34d4d8b3e 0x31241ed4d478336 0xfe43d94c499572) (w 0xb141ad85590c8e 0x312468e823b0322 0x211414e819b17f6 0x8ea6abc51d08be))) (q (q (w 0x155c68e835b058a 0x2fec6ab847f19d2 0x117c422829d0336 0x355e287856a908b) (w 0x266a6cec107018d 0xfdc27a8daf8a42 0x31bc24084830996 0x13d622f82af16e6)) (q (w 0x13343d284450a59 0x331c3c286550c16 0x34745b98d070322 0x1bdc39986fd0e06) (w 0xabc69f84f501b6 0x358227acc6f08be 0xbbc17681cd0daa 0x211427a80c48c17)))) (q (q (q (w 0x36c63344f5818a 0x34fc27a8197122e 0x117c1578c6f16e6 0xfe40cd83da89eb) (w 0x2c6c5ca87630d6e 0x211622f8b73063e 0x1272633c4cd0ca9 0x13b4278857715e2)) (q (w 0x120424184cb0592 0xabc69f8b7318de 0x13b4696457788be 0x15dc06d86fd0e06) (w 0x31bc22f82af1a7e 0x2bc4422847e95e3 0x15dc06d8d1d0e06 0x34fc63784f5018a))) (q (q (w 0x26b22bbc45f055e 0x1d640e289b904c2 0x36c18d83230e06 0x15dc0cb8917058e) (w 0xabc6378b731a7e 0x351a27ac45f09ea 0x2d944534577853a 0x107424e803f008a)) (q (w 0x44cd88458002 0x1a143168d649373 0x2d9614e819a95e3 0x331e5b28bfb1ae1) (w 0x1c1a566c1071599 0x14a44dc83db15f6 0x331c19f8acd1642 0xadc7098acc95f7))))) (q (q (q (q (w 0xe44173849c9643 0x1c1c014802303de 0x117c3c68b210caa 0x8c0f74cc78a52) (w 0x7be6b987070052 0x120c1fb84cb15f5 0x35c257dc45f0902 0x34b64568d0796ca)) (q (w 0x358614e801f1aed 0x229a6dcc0271b2d 0x36fe0e588a78086 0x4240e588a70939) (w 0x6ea39fc73f0df6 0x72c6b048a78c1e 0xa743234dc585e2 0x376e0e683909bb3))) (q (q (w 0x1d946df81ef0ee2 0xf642f3836f0e8e 0x1ba22f3c02707a2 0x16d430c865116a2) (w 0x12723a3c1cd1bfa 0x117c2f38ddd9b0e 0x179e01384f5018a 0x41c6b98ddb0939)) (q (w 0x1e7c39f8777000a 0x117c2f3852d0f36 0x179e01384f5018a 0x211424e80bf186d) (w 0x9c2f383cf083a 0x31427a8afb08be 0x11fc5fd85768bcf 0x15de06285e708be)))) (q (q (q (w 0x179e19f8acd10f5 0x37123bbc0271b0e 0x4246b0479b867e 0x2bec19f8acd0f36) (w 0x15de06284f50aee 0x25da11ac02d0469 0xb44d74845805a 0x25de01689e090f7)) (q (w 0x235a4cbc02d132d 0xb419448d7805a 0x26be0168a948653 0x52007c02d001d) (w 0xb400c4015805a 0x218601688608033 0x2e2a4f0c02d15fd 0xb44b34a95805a))) (q (q (w 0x2bee0168d2892cf 0x2e8257fc02d1a49 0xb412a4b8b805a 0x2e860168ba884ab) (w 0x27525d4c02d1b79 0x1de41c8402d805a 0xad43a08c9893ab 0x1dcc69f8dbf00a6)) (q (w 0x9c22f873f1b72 0x326635385768e7f 0xbf2692c3d51aed 0x9c6bb42fd856a) (w 0x12726b0c4f51a53 0x117c6b081090e7e 0x31464c852109ea 0x35cc1ea80de8e7f)))))) (q (q (q (q (q (w 0x1e1c3d586549ac3 0x2b3424e83391062 0x1cfc00281070182 0x148c29086a708be) (w 0x1cfe0628c990a3a 0x1a641ac82e30ca9 0x3584171cc61172a 0x1dfc390878d1b66)) (q (w 0x11fc2ab84eb19d2 0x148427a845f0e7e 0x32642918bfb0a3a 0x7ba39fc0c50d4e) (w 0x26e43c68db305c6 0x155c2758ce90efe 0x2fec39f84810906 0x148435384f508be))) (q (q (w 0x3264062851d0a46 0x120c2758bb285c7 0x35cc5208d250902 0x117c64c82e3039a) (w 0x2c5445642e389ea 0x1c743a181a48e7f 0x1eae12181a48f0f 0x1272418cd751b19)) (q (w 0x10746f24a418722 0x326608687c09767 0x3662618cc31025a 0x35dc15a801f052a) (w 0x72c0e28b210caa 0x33043908d610f06 0x117c492868d09e2 0x2c5a14ac0c509ea)))) (q (q (q (w 0x1d0c6bd4b178d22 0x35dc38e823b039e 0xee427a845f01be 0x1ba469c8176839f) (w 0x1dd40e68cc68773 0x3c3eb471d83de 0x1eec0e688308e87 0x1dfc4dc871c9063)) (q (w 0x13d422f89251982 0x1a3406285290a4e 0x72c694471d89e2 0x36ba590cacd05e2) (w 0xd3c35b4cc78a3a 0x331c1f883f90ac6 0x1cfc0138d871642 0x31422f84ed19ba))) (q (q (w 0x37a590c2e309ea 0x1e1e002823b0f0e 0x331e24e841d1ae1 0x1e7c3c18c670a59) (w 0x35cc0e282230eaa 0x10743c38d770182 0x35c23c3cd87093a 0xc843b186b707f2)) (q (w 0x73c58d8b210f0e 0x9c6c3849d083a 0x31422f84f508fe 0x1e1e6c38cc6839f) (w 0x131459084f508be 0x22cc0e784f1018a 0x17ac14a41cf97f6 0x1ddc48d86d908fe))))) (q (q (q (q (w 0x73c294868d067e 0x73e27a80c508be 0x1d6214ac17b06b5 0x1c746834777867a) (w 0x13c46a484cb0906 0x3140e7845f0902 0xd2436c88b08e3b 0x1eb404f8c97066e)) (q (w 0xb7c0da81b9046a 0x3cc0aa813b0272 0x2c3c156867f062a 0x1ff442b8b73113a) (w 0x1c7441485ef0bd6 0x117c0e7848109c6 0xb8c062851b09ea 0x11fc4568b26839f))) (q (q (w 0x1474290845f0902 0x73c1718577018a 0xfc41fc8dd88e3b 0x1c7622f847f0e3a) (w 0x20c6456877f1061 0x358424189b903dd 0x13ac67487211062 0x148c28e871d0aaa)) (q (w 0x73c45685770a42 0x13d4062845f05c6 0x7c401f849c839f 0xb8e51e86b683df) (w 0x24e22bbc5fb1546 0x10746f28c0b168a 0x182411d8dcb093a 0x1ad435b86910b0e)))) (q (q (q (w 0x2cec27a80c50ec6 0x73c22f847f06d6 0x19540608d768e3b 0x38942c3857d0476) (w 0x2fc6634831899a 0x26e601f81f09167 0x20ac02f4a3d808a 0x72451d81f104da)) (q (w 0x37c14b875b000a 0x1c3c38d8b950642 0x1dfc58d836b0e3a 0x33746a48dcd07b6) (w 0x117c290851d09da 0x73c59d84f5018a 0x10740e381ee8393 0x1c7c3a98701172a))) (q (q (w 0x71e06f8d770e32 0x22cc3468acf1379 0xc8441881c70182 0x11fc58d871d06d6) (w 0x13d4062845f11c2 0x7260e481cf1676 0x2eca0f7cd191ae1 0x41c6b9849d039a)) (q (w 0x73c59d845f000a 0x2ab214bc0c5098a 0x182458b828b8516 0xa2a387c6fd0afa) (w 0x8ec387428b8dfa 0xc84145470f8b0e 0x162c32486b30632 0xcf4137428b8476)))))))) (q (q (q (q (q (q (q (w 0x2e542128423038a 0x1bf43818cc10eaa 0x4242f38cc6884b 0x64c2c08b17084a) (w 0x117c1b5870f0516 0x131427681cf1676 0xa2e0e48297018a 0x71a212c5fb039d)) (q (w 0x1aa459283190642 0xa5c1458483084a 0x31422f81c9098a 0x2fec0e78b3b09ea) (w 0x41c3f18a40838f 0x9843ac41c9800a 0xad4178819300a6 0x72c11d8a87093a))) (q (q (w 0x72437e81091a7e 0x14746e6877f0eea 0x31a43f141c98a42 0x15d45d18a870be2) (w 0x185211dc1cf08be 0x56c36684111b76 0xdac1b381c88517 0x73c062845f08fe)) (q (w 0x117c1b581c8852f 0xa5c27581cf018a 0xc9612283248393 0x120c6b08d7519a1) (w 0x1dfc39087bb0392 0xa5c2aa84eb19d2 0x1484291851d0476 0x72627a80c508be)))) (q (q (q (w 0x159c36284530c29 0x19ec377869b117e 0xd9c0e48d708477 0x10740e7845f08fe) (w 0x643e04297818a 0x113457f800f084b 0x2f4677470f88a6 0x7c43e080530396)) (q (w 0x1dc03e8a8b1bda 0x1c3c1e2805b00d6 0xe1c20e82970986 0x11fc1b58365018a) (w 0x20040e7845f097e 0x37740e481c7112e 0x117c240847f06d6 0x1e7a029c1cf09ea))) (q (q (w 0x14b419e83390446 0x120c3288d8705da 0xd9c2f881990326 0x13d422f8e3f16aa) (w 0x13140e481c7039e 0xf3c696470f818a 0x31402984c50e1e 0x1fea029c1c9038e)) (q (w 0x1ba43428619157e 0x3054591471d955e 0xd241a38329046a 0x200c33d86ef0e3a) (w 0x13d43f587ef0fee 0x7240e780c50a36 0x117c24080d900a6 0x341c062471d83ce))))) (q (q (q (q (w 0x73c22f847f06ce 0x19ec145479f8392 0x35da145c3310d36 0x1f8e0e68a871ae6) (w 0x1bb419b8acd1b89 0x1f8c44886850c56 0x361c14585171b5a 0x1a6c42880d90af6)) (q (w 0x13d444c879f0986 0x14c0e480c50a36 0x117c23f836b0902 0x113457a479f839e) (w 0x247c287856908a6 0x1bbc25f8d568fc7 0xa5c26187e31063 0x146c27a8d87093a))) (q (q (w 0x120402981c9018a 0x73c22f847f06d6 0x1f1a029c79f0e3a 0xa5e0078019002a) (w 0x218a38ec0f30515 0x2d94387479f880e 0x179a029c0c500a6 0x73c1b583671bea)) (q (w 0x2b3406285290a4e 0x2d522f3c053067e 0x1e6c71f8d87004a 0x2b342f3847f0906) (w 0x14c2938529067e 0x13d4062845f0392 0x14e5fd81c7039e 0x1fc1e240c58fda)))) (q (q (q (w 0x7262f083c2838f 0x368a0e7c3870939 0x352415783671a7e 0x117c40087ef19ba) (w 0x179e1578d3e89eb 0x1064581470f9a3a 0x1e6e2fd8e251ae2 0x266a459ca1b112d)) (q (w 0x19fc619491f954a 0x1d0e00a87429337 0x30743204a418032 0x2a2e143820f0406) (w 0x62c0c38cff103d 0x2afe69d8da8955b 0x34746d482391891 0x117c15785e7058e))) (q (q (w 0x1fc2567c0db00a6 0x19fc16b8a6f062a 0xf4429647f1835e 0x643d74b03879e) (w 0x2c8657f8b0f801e 0xaec08881ad0f85 0x2c8e16d8d7905ae 0x8d22d5c5ab18c1)) (q (w 0x195c4954b258692 0x1c3e22f870e9257 0x4245984b458fde 0xcf456683590dfa) (w 0x2d9659b87589663 0x14841f88b4507b5 0xabc55f4b458a3a 0x1fbc18f85e701b6)))))) (q (q (q (q (q (w 0x1484029880109ea 0x13d622f88e10a3a 0x2cc455fcb1b16c9 0x34a25d9c84716cb) (w 0x305624e80bf0212 0x195434c86090d6d 0x75c2d68759164e 0x35cc19e8339069e)) (q (w 0x37c00282b7159a 0x37343bf871b0e96 0x1826013851d0a42 0x6b434cc0870079) (w 0x1d042c381a2983b 0x19346e682c71a76 0xc7c35b86b507f2 0x216a619c847106a))) (q (q (w 0x9c3878b31157e 0x2afe470845f08fe 0x15646e683db0efe 0x11fc28e852107e2) (w 0x182424e4b3188be 0x33be3878c679b0e 0x234a67fc31f0d6d 0x341e4e786b7069e)) (q (w 0xfe4013885b1b0e 0x2eca692c45f08fe 0x14846e6877f18ce 0x234a5d9c0270a3a) (w 0x158c35b834f1b0e 0x2ecc1f883f9139e 0xb041798bb3908e 0x34b622f847f004e)))) (q (q (q (w 0x11fc01380531765 0x2d925d9c8e108be 0x37343bf880118ce 0x11fc013851d0a42) (w 0x1fc43fc4d5788be 0x355c1b283671002 0x117c23f80d900a6 0x1fc61608bb311c2)) (q (w 0x4340888c1d0f81 0x11243f2807b1ab2 0xd9406c856316ca 0x238422f847f004e) (w 0x14c6e6877f18ce 0x11fc013851d0a42 0xb045d988e108be 0xfe46834c1d8fe2))) (q (q (w 0x266a633c45f08fe 0x22844cdc1af0bc6 0x35e40828c671a0f 0x30741b383f10ac6) (w 0x11fc1b288e101b2 0x1fc41608bb308be 0x2ece32682c68fe3 0x14742908cef07b5)) (q (w 0x307622f847f004e 0x36e419e833918b5 0x41424e88dd05de 0xabc67f87e518fe) (w 0xfe469280db0bce 0x2cc42b18179183a 0x30cc06c852109ea 0x11fc47080270fe2))))) (q (q (q (q (w 0x319a27ac05308be 0xfc42b188011b0e 0x14c1608d2d1aae 0x238422f847f004e) (w 0x1dfc6778abe8fe3 0x14840298dcd07b6 0x117c23f80270a3a 0x2b3a55fc7f111c2)) (q (w 0x2b3e3878c4906a6 0xd9c1f885631a4a 0x147429087f1157e 0x13d4470845f08fe) (w 0x1fc60bc87e689eb 0x1e1a55fc41d1bb9 0x13d4160847f004e 0x1fe23c3c8e108be))) (q (q (w 0x2cc647080d90aee 0x2cc260ec34714b5 0x1ad418a82d7035e 0x133406288e101b2) (w 0x29bc63d47878f0e 0x1e1e3c388009663 0x11fc01382c1157d 0xbc2619c8e108be)) (q (w 0x1c640248701067a 0x1e12624c0df1aee 0x15f42d68c5b8eb6 0x2b346b98655067a) (w 0x361c24e8c490182 0x35c42668e251b1e 0x13d458d8c331893 0x117c23f80270582)))) (q (q (q (w 0x22cc4234c3391c2 0x13d402987871866 0x2d923c3c8e101b2 0x14b4633879d0f42) (w 0xf441e780271b0e 0x341c3cec45f08fe 0xd9c1b280d90582 0x211a459c45f08fe)) (q (w 0x1e1c16088b30f3a 0x1e1e47084f500a6 0x117c23f8027157d 0x30ca459cc4911c2) (w 0x238416084f50f3a 0x2d962ef8cbc957f 0x2afc42382f31001 0x10923c3c0530f0e))) (q (q (w 0x36a2212c00f002a 0xc7c69d82c70b0e 0x36c2f382af19fe 0x2afe22f847f0902) (w 0x9c27a80531166 0x2c6c22f848108fe 0xfe467f879c9167 0x11fc24084f51166)) (q (w 0x12fc55a479d88be 0x36a411c83549167 0x4144594ab5858e 0x1074624c49d1867) (w 0x14c423845f1ae2 0x319e3d28b03112e 0xcf463dc5ad03ad 0x31fe24b82ed05de))))))) (q (q (q (q (q (q (w 0x33be18b831d0eb1 0x133432a8c7f1891 0x2004381874d18ce 0x36c38785e7055e) (w 0x1e74423885b112e 0x9c06c84f500a6 0x117c3c3848108fe 0x1e1e5d986b489eb)) (q (w 0x2dc43e6479d8b0e 0x10ec1e2807f18cf 0xb041c386090ac6 0xd94401869b0cf6) (w 0x12542a984c1182a 0x14c23c8a430582 0x31427a82c10d4e 0x117c23f83670902))) (q (q (w 0xbb41a88646982b 0xb7c30482ad07f2 0x15646c38331093a 0x19ec1608053123e) (w 0x30543fc81af09ea 0x120401380d9018a 0x1474290845f08fe 0xb0427a86a71486)) (q (w 0x31fc19c889e982b 0x140608acd093a 0x14c060c0df1b0e 0x9c16084f50d4e) (w 0x1474290877f11c2 0xd9c6e6874b0e36 0x34a244fc45f08fe 0xd4456682f10092)))) (q (q (q (w 0x156430483f90c8e 0xb046c3849d123e 0x11fc013851d0a42 0x227c02988e108be) (w 0x227e1988c5e8c13 0x12fc4b78c091641 0x8ec48fc4fb0a16 0x212441e86ef097e)) (q (w 0x305427a851b00a6 0xa843ee423b8c12 0x4143c58d590336 0x2c8622f841d093a) (w 0x35e415d81110f95 0x19ec1988c051172 0xb46bf47cb85e6 0x1f2e06c87ca98ff))) (q (q (w 0x341e0c5818705b9 0x1f2e34d8a530f95 0x130c3e587e31131 0x146c06c8b211ae2) (w 0xd9c11d860909ea 0x11fc4708c150af6 0xd24557423b88be 0x317c16e83290cce)) (q (w 0x1f2e0d7867b1a0e 0x8d434283470771 0xd2462a43b9935e 0x294e1a486e88fc7) (w 0x14c42489e51079 0x29bc35f859e93cb 0x19ec0d78c5f0f96 0x286c44747cb85e6))))) (q (q (q (q (w 0x2cc23e5c2f30f96 0xbcc3e588a3035e 0x36433d851b13ca 0x8ec240847f06ca) (w 0x305427a845f0c12 0xf6c1b38ace8477 0x2d142b187ef0e1e 0x120423f85210a3a)) (q (w 0x101c2b6460988be 0x1a6c3e5c6c510c6 0xfb24f2c50f0dde 0x15b443d844d08a6) (w 0x143c37789eb1a16 0x19746b28aaf0502 0x146c2bd89e50cae 0x27963fb86ef01b2))) (q (q (w 0x258c30c8a5310f5 0x10ec1df83c10c7e 0x143c377856b0ada 0x19dc48086c50bf2) (w 0x31428d89e50ff2 0x143c377869b05ee 0x120440186090fee 0xefe27a845f0476)) (q (w 0x1b34045808d0c29 0x313c24e43c182b6 0x231a090c1050242 0x360a304c44f072a) (w 0x3024f2c6850692 0xf6c38d874b0e1e 0x148422f8dcd0efe 0x2b3c2b14a538a3a)))) (q (q (q (w 0x294c1b383f110a6 0x11fc01386a700a6 0x1474290845f0902 0x35da590c4f50476) (w 0xd4456682f10092 0x2b3c6c3849d0c8e 0x294c1f883f90ac6 0x11fc01386a700a6)) (q (w 0x1474290845f0902 0x2b3e590857b09ea 0x20f2590c83110a1 0xbf43aa48319062) (w 0xa3c14c857d03ae 0x108c0cd863f11ee 0x1902598c41d0832 0xcf414789ad04d2))) (q (q (w 0xb1c18b831d0eaa 0x133432a857d0b02 0x2cc61578b311ae2 0x1e9458186fd00a6) (w 0x179c381874d0e1e 0x120406d847f004e 0x2c0c1b78acf08be 0x2c84387876f0f4a)) (q (w 0x120423f80270a36 0x13d41df845f0476 0x48450d43bf959e 0x13d604085e31166) (w 0x2cc21dcc7e30771 0x9c381874d0dfa 0x30dc24080db08fe 0x36c3d28acf1606)))))) (q (q (q (q (q (w 0xefc42e870f0bce 0x117c240847f004e 0x85a11dc23b00a6 0xad419c807f0e4e) (w 0xf043ad81af0bc6 0x1f34143828f0532 0x19ec198893116e2 0x138c06288010d36)) (q (w 0x33a42ab855509da 0xefe11d80d90a42 0x4443e0801d0181 0x3644238d79021a) (w 0x1ebc1a48c96959f 0x1f4c00e82350136 0x2dc4060813b0272 0x55462f860f100e))) (q (q (w 0x1a6c198828b0d9a 0x2b3c28d80d90cf6 0x138c029845f077e 0x13ac262877f09da) (w 0x8ec67487210e9e 0x16ac17540c18a42 0xad419c862906ae 0xa642fc875b0c7e)) (q (w 0xcc449886cd051e 0x117c400869b0cf6 0x155c2aa84ed09c6 0x14843bf87bb19d2) (w 0xefe11d84eb098a 0x5d413a827b0055 0x51c0438349145e 0x6b445c803d12ee)))) (q (q (q (w 0x4443e0800d00ea 0xbcc0798d79021a 0x1c9c142402b908e 0xd2404d82b50672) (w 0xa3c3e9875b0c32 0xa6431f8235050e 0x201c09d893116e2 0xa2c2fc8dbb18be)) (q (w 0xcc407986cd02aa 0xefc015867b0d36 0x33a4060848306ca 0x138c28d805308be) (w 0x155c2aa84ed0a42 0x27ac690402b8476 0x166c2cc83730cde 0x17e433f81af0bc6))) (q (q (w 0x138c3cd863f0ff2 0x108c20c8415018a 0x8ec27884c51ae2 0xac52140c19002) (w 0x30601580c10d4e 0x225a13dc0f31435 0xa2a1dfc8470f16 0x3641df8831113e)) (q (w 0x35c427883f70906 0x138c28d805308be 0x304015823b098a 0x16ae6bc883c877f) (w 0x4ac57f80770f5d 0x4e409e84bf0ad2 0x14c403872184aa 0x344c08284e30a36))))) (q (q (q (q (w 0x3cc2d5878b083a 0x1074689810500a6 0x304015823b077e 0x1bbc45f83b88057) (w 0x2d92060c807108e 0x84a1dfc67f035e 0x13c46b845ab93a2 0x1c9e11d84c509da)) (q (w 0x20d23c5c02b0fdd 0x13b442880531436 0x4443eb48318476 0x1a464180f101ca) (w 0x20c407280f10fae 0x21443c58053106a 0x20c6015823b09da 0x131422f8105198d))) (q (q (w 0x227e11d84ed09e2 0x2144567c8b31069 0x227c029823b09da 0x5c2590c02b0f16) (w 0xa843ea80971312 0x108c0cd88531516 0xd9428d8d710f36 0x3c409184830fae)) (q (w 0x227c59080d901ca 0x117c27684f11062 0xac41a823b098a 0xc923cdc78b00a6) (w 0x21bc1ad86470672 0xa8c05943258542 0x54c0ad815d10f6 0xc943ea415d810e)))) (q (q (q (w 0x1f5c03a815d82ba 0x202c271810d0222 0x33a43b085570aaa 0x216c02988350a42) (w 0xac428878b0f36 0x14c41a8d5b0476 0x2ca418c02b0f16 0x5dc0a2833713a2)) (q (w 0xc943ea809702e2 0x3c43eb80690222 0x155c2aa851b01ca 0x20d42908ce90ec2) (w 0xac3c5879b00a6 0x5743eb41458476 0x138c08f810d0222 0x1d842ab85551016))) (q (q (w 0x14c41a852119d2 0x8ec3c5879b10b6 0xac42881451062 0x21be04d80b282bb) (w 0x56c01e887b0406 0xd9419287d5010e 0x7403a8a530906 0x155440584e308be)) (q (w 0x33a43b084eb0aae 0x216c02988350a42 0x20c411d878b0f36 0x80e0158851028a) (w 0xd2443d8a330469 0xc943ea809702ee 0x4ec09c82030fae 0x1d840a2815d04aa))))))))) (q (q (q (q (q (q (q (q (w 0x14842aa855719d2 0x8ec271851b10a2 0xac3cd885b1016 0x5143778ca4828b) (w 0x146c3c5879b10b6 0xae015823b09c6 0x307c0cd82990345 0xb1c06e86f70e7a)) (q (w 0xabc08388691a66 0x127418f80530bce 0x8ec393845f083a 0xc046ce41458056) (w 0x120c01486fd159a 0x179c157870f0596 0x33a40aec73108be 0x131429084eb1b9a))) (q (q (w 0x3512101c02b0476 0x1bf415982c9062e 0xc06241836b0aea 0x554045813b0469) (w 0x120a192c87b02b6 0x14b41fb87a51a3a 0x1e42393c4c51ae2 0x1c9c149879702ba)) (q (w 0x1c9e22f85e7098a 0xac11d81450406 0x51639e81a28057 0x381a101c0d91165) (w 0x31ec32a4731897e 0x9ee179827a8ec3 0x226440180531092 0x1e2e015823b09da)))) (q (q (q (w 0x21a420e80d91891 0x1e2c42e831f1ae2 0x13b427888991006 0x212411d84c508be) (w 0x200a3c5c02b00a6 0x3cc59147918056 0x2174179867b0662 0x13ac6748dcd02ba)) (q (w 0x212411d84c50a42 0xac3c588b500a6 0x104404a415d8f22 0x19b40d383c10d9a) (w 0x301462f815b05ae 0xbcc19880f31172 0x1e4411d84e30cf6 0x14c424878b116a))) (q (q (w 0x1c9c42e43c18056 0xac3c5815d0782 0xc04486402b8476 0x250c1b28de50786) (w 0x10ec20b8ce91a3a 0x125426085610ece 0x12641c3855308f2 0x57627584e508be)) (q (w 0xf242f18aed0ff1 0x120211dc36500fe 0x2a22180c45f17b6 0x8d4690854f0c62) (w 0x36ec208813b027a 0x1fac06c815b02aa 0x1a6c271867b0d9a 0x1fbc27688010662))))) (q (q (q (q (w 0xdac16187808783 0x1fe43fd861d0b5e 0x10ec2f185e10c7e 0xd9403f83c50792) (w 0x17e43e683c11286 0x19ec19886cd16e2 0x13b427588010d36 0x1fbc18084e309ca)) (q (w 0x11e424a84c1018a 0x117c24c83870aa6 0x71c3e642c38056 0x15741b281790876) (w 0x130422f847f0abe 0xe1c2a98479092a 0x279443d8154838f 0x25346908547027a))) (q (q (w 0x22dc3fd85e100fe 0x3643878ce9082a 0x11e424a84c108be 0x138c1c387eb0aa6) (w 0xf0627688010d36 0x21a44a183530475 0x5e43e683c1122e 0x71c276815d0ab6)) (q (w 0x42424c83870586 0x11e406284c1117a 0x154c015845f092a 0x1604264865482bb) (w 0xa445781c78e0e 0xabc48b88690906 0xb246b181c68477 0x91a0e3c4830596)))) (q (q (q (w 0xc742ff819d0532 0x21432a86970eaa 0xabc38b8bef0aea 0x1bf461b8d9707b6) (w 0x9c68e83f1082e 0x11fc1808179017e 0x11c2af88e10aba 0x21645e845f0932)) (q (w 0x414423892d10b5 0x5dc2a78014848f 0x1f4c043809b0f5e 0x4f411a8b710692) (w 0x18346dd813b0272 0x1c74366815502b6 0x20d433d833101e6 0x1e02161c69b100e))) (q (q (w 0x219c37e8855116e 0xf0622f857b06d6 0x542a3813d02e1 0x1f542278455012e) (w 0x19dc2f18b71078e 0xd9403483c110a6 0x3c407284830fae 0x11c1c38d5b01b2)) (q (w 0x13ac272845f0932 0xb0c496869b020e 0x138c2768105048e 0xac45e8053010a) (w 0xd4417543c182ba 0x17042b086450386 0x1a142f08417083e 0x15cc2ba88551bca)))))) (q (q (q (q (q (w 0x10461c3858d0ca2 0x1b84260c09b02dd 0x1b860aa825510f6 0x1c5e0ec809f00b1) (w 0x21ec11a8dbb0d99 0x4ec09c87d70e2e 0xd24260471d9016 0x1f5438e815510f6)) (q (w 0x1044429867716e2 0x35dc012801d0102 0x11c1c380d908fa 0x13ac272845f0932) (w 0x24b4405869b020e 0x13b408282470586 0x22f4029808509c6 0x278400a87d68823))) (q (q (w 0xa1c09c813d08aa 0x215432286e1118e 0x105445b841f0faa 0x1d9c3c08ab902f2) (w 0x11c1c386fd0e0e 0x2041b2880b09d6 0x139408384110906 0xb0c496845f0932)) (q (w 0x21427184ed048e 0x130602988bd020a 0x2dc438e86e10fa9 0x741b588530cee) (w 0x202c34d83870982 0x126420884830102 0x91c161892d08be 0x41404284e309da)))) (q (q (q (w 0x1f52260c053117a 0x158402c8179012e 0xf243eb843b0402 0x49407880e5078a) (w 0x178463f46e18102 0x21ec3c088b710aa 0x342c37e832b0666 0x202c22f857b06d6)) (q (w 0x5bc00e871c8e4f 0x1f5443d809b0692 0x22bc33b8b710d92 0x1b84260872710a6) (w 0x104424183650102 0xe1c496880b0782 0x139422f8499008e 0xb0c34d810709d6))) (q (q (w 0x21427184ed048e 0x57401588bd020a 0x75c4d6415d80a6 0x91e322828f06a2) (w 0x2ec0ad82a310f5 0x91a161c455011a 0x1d9c3a488b7083e 0x1bf437d8ce91572)) (q (w 0x41c11d80dd1a3a 0x11c27684e500a6 0x57422f8499117a 0x22f20aec02b010a) (w 0x63c2c5423b8056 0xf0609c8254848f 0x104607580fd0f91 0x3302260c68f09a1))))) (q (q (q (q (w 0x13461b586fd1502 0x101c1ef806d078d 0x36ec0a986170272 0x1b862f1859b02fe) (w 0xb7c0b9834912ed 0x166238ec2bb0272 0x56c16f817f0ce2 0x178c036871712ee)) (q (w 0x1c743e481af0cfe 0x29443fc867f035e 0x11f46e5801d004a 0x4143f787eb01b2) (w 0x1c7627185410d4e 0x27ac0368aff078d 0x1674370866f0822 0x178c33f81af003a))) (q (q (w 0xd9426887f9115e 0xc04271871d0906 0x1fbc3f580c50d4e 0x1fdc45e8109020e) (w 0x117c24c838702ba 0x10460ae8a430056 0x18ea38ec92d1079 0x1c82393c10501e6)) (q (w 0xbcc40380f30a82 0x414029871d0e4e 0x1c8618084e3117a 0x1d403481390fad) (w 0x956405812904aa 0x3c43eb80691905 0x2b3a12ac25501ca 0x178c429472780a6)))) (q (q (q (w 0x120c1b283c909a2 0x1c9c06c8123024a 0x2144083854104aa 0xc042718721106a) (w 0x41424c8387008e 0x48e029845f117a 0x9562a3854f1b59 0x14c45e81050e39)) (q (w 0x150448f80c08603 0x3646bc88470dde 0xc0445e81050902 0x1044091805308be) (w 0x1202060c02b02ba 0x214445e81050406 0x14c22f80c1106a 0x306015815d0822))) (q (q (w 0x1bbc45f85410771 0x4146bc8807108e 0x80e079805309c6 0xf241e285e31ad9) (w 0x22f2268c081097e 0x104409183010406 0x80e060802b02ba 0xc0637785411949)) (q (w 0x138c101885110b6 0xac20881230182 0xa445740c182ba 0x22ba091c2cb038e) (w 0xacc01486b30b0e 0xb2416684830c9a 0x2b414a41c788be 0x36a403082410472))))))) (q (q (q (q (q (q (w 0x33044ef84170842 0xabc55f82c71a66 0x1bec37e870d0e6a 0xc7c0e380bf01ba) (w 0x71e023805308be 0x48e24181230901 0xf6c32a86970eb1 0x80e1c4857517de)) (q (w 0x195416382ff0eb1 0x19142be8587051e 0x365c6a0841f0f1e 0x1dec38182af0406) (w 0xabc22f8367125e 0x36b2120c0dd1a3a 0xa6468742958a8e 0x365c31f86470b5e))) (q (q (w 0x30dc22283f107f2 0x374157845f0482 0x15d42f882028483 0x80e157845f125e) (w 0xbfe6d483170eb1 0x19041f985a90be5 0xa6416382430c8e 0x2fbc10182ff063a)) (q (w 0x90423f82931b2e 0x1c0c157805308be 0x48c68e879701ba 0x11c0e382af020e) (w 0xac22f88bd0932 0x5ea060c0c102ba 0xcf44d640ad815a 0x2c3a0aec6291aea)))) (q (q (q (w 0x30440141c7802a 0x80c0f1823a8407 0x2d20f1c0531092 0x3040f1423b8136) (w 0x76c1518be883c7 0x55418a887b058e 0x17841618af5027a 0x22dc0bc88ab0fce)) (q (w 0x1d9c27188b5082a 0x226404284ed19d2 0x14c42480811166 0x347406c81051066) (w 0x126402380dd0dfa 0x22f415780db08be 0x78c42e82030056 0xa3c1ac40858182))) (q (q (w 0x297411a4203867a 0xa4e12e824190f6 0x41c164831f0245 0x117c24c8047055e) (w 0x3040f1885d117a 0x75a015c0850056 0x35cc566808584ca 0x1b541a287608183)) (q (w 0xf02091c2ed05de 0x9a40eb41e3821a 0x11fc14c8d468783 0x1bec3a8892506d2) (w 0x75c3a4874f0eae 0x16bc13482b50092 0x12746ca82ed05e2 0x14a4293852308be))))) (q (q (q (q (w 0x14c015833f159a 0x104627181e286d3 0x314029880711c2 0x9c208847e8843) (w 0x14c403845f0842 0x12fc6514411818a 0x7420887af0843 0x31428d89250e0e)) (q (w 0x14c0158523107a 0x111628781e28823 0x108409580770f5e 0x10444238807097e) (w 0x148c41e851b018a 0x42407980530056 0xcfc5668369020a 0x1d32062c0c50056))) (q (q (w 0x16bc13481d713aa 0xcfc36e89f1083e 0x117c24c804700a6 0x314208c02b117a) (w 0x26c1518a74818b 0x8e41ad441f80fe 0x17ce52887f88afb 0xc84359823d1985)) (q (w 0x25dc16f46978d1a 0x19546cc82ad04ba 0x6bc657878d162e 0x942f9857b0cfe) (w 0x1fac062845f004e 0xcfc56689250e0e 0x273c3bf83690212 0x1a5c29485270d1a)))) (q (q (q (w 0x15e43fd45f38056 0x19fc0d785e30b3a 0xd941b587f9195e 0x249438385f30906) (w 0xcfc56680c508be 0x17ce1b481090056 0x16742bc8b070ff5 0xfe43fc81af0bc6)) (q (w 0x1c1c1ed836707e2 0x1c3633d8365004e 0xe5c03687170619 0x4e469087c90142) (w 0xfbc00e8155027a 0x138c71f8d870662 0x1b4422f870d08fe 0x149c291851b018a))) (q (q (w 0x41419f8acd0a52 0x17cc400802b0212 0x25e43fd470d86d2 0x178c2ce85730af2) (w 0x1c1c1b587f9035e 0x120c1b283f707b6 0x200433d870d11c2 0xda424b81090be6)) (q (w 0x31422f833f159a 0x17ce01585290a4e 0x16c42da86d31679 0x16742b985790ff6) (w 0x1fe42f1867f035e 0x125c084870706d6 0xf6c19f8369159a 0x2384241836507ee)))))) (q (q (q (q (q (w 0x31422f85f301b2 0x17ce01585290a4e 0x37a369c6230db1 0x5c0f140df8002) (w 0x1c360828d7883c7 0x3cc2f98369018a 0x15d42f840c58be6 0x17ce0d78cbc8be3)) (q (w 0x1ffa062c0c50821 0x15ac3be86f10f26 0x238424184e307ee 0x1fbc25f88b301b2) (w 0x14a41b48851020a 0x104428d85230a4e 0x14c22f80c5106a 0x4a2062c02b0da2))) (q (q (w 0x2c7c1aa436981b2 0x14a42938e428e3b 0x1902390c02b0a46 0x1bf466047278c46) (w 0x120c23f80db01ba 0x19542d683908ec3 0xbb43a686d50ef2 0x14a424b812305de)) (q (w 0x99c05683588247 0xbfa056c33f15de 0x17c417fcab5063a 0x1d2403080ad03ae) (w 0xfcc1ff87370e16 0x1bf437b86fb0e06 0x120c3b080dd1c7e 0xffe157833f137e)))) (q (q (q (w 0xffc3908dc11a65 0x127408385290a4e 0xac15785e70246 0x48e22f80c500a6) (w 0xf064d683c10db9 0x104401585230245 0xcfc05682fe8247 0xd9c1fd83f1055e)) (q (w 0x149c29483db00c2 0x11fc01580530a46 0x1bf439b87030e1e 0x179c06e86f70e16) (w 0x117c091848101b6 0x2254015c411018a 0x227406c8c2e80c3 0x13d2056cb830906))) (q (q (w 0xdac44e87fd01e6 0x195415b83d911ea 0x117c24e85ed0bde 0xc5405683651126) (w 0x17a435886b309da 0xab442b80531086 0x17b422f85ef0caa 0x36465840ad8056)) (q (w 0x3165c18483113a 0x9c16e8247186d 0x1e643c4412381b2 0xa842aa844b0a5a) (w 0xf5c2f48ac50c7e 0x91e2f583d907a6 0x19ec062812311c2 0xf4c2f480ad115a))))) (q (q (q (q (w 0x18442b80531086 0x17bc32a82b7055a 0x2b622f802b0bda 0x2e0c062867f1139) (w 0x224c07988b2818b 0x17bc2f486b109da 0x91c091848085ff 0x1ff417f88ad0cf6)) (q (w 0xf4c2f480ad020a 0xab406282b700c2 0x210c2f685ef0caa 0xac42b845f00a6) (w 0x1acc1a68ac4815b 0x48e01585ef0bd2 0x279424083291471 0x22b434d867b048e))) (q (q (w 0x12445282f10246 0x2b4084849d071a 0x146c03088b11052 0x17b42f78655055a) (w 0x186015885708be 0x210c42b82f30ff9 0x186015806100a6 0x22b444e867b0be5)) (q (w 0x365c2f082ff06d6 0x3142d98365114a 0x195415682e70932 0x22f408281070212) (w 0x17ac1eb85ef08be 0x1843fe82f30bda 0x14c015884310ae 0x17bc22f8c5280a7)))) (q (q (q (w 0xae029802b0bda 0xf2029c3110b79 0x2b62cd806182fe 0x26a2062c08f02a1) (w 0x270c56041238356 0x15043e54247846a 0x3032173c69b0dde 0x148c45e41438286)) (q (w 0xc461988a5685ff 0x8d21c6c60f0469 0x178466d43d39352 0x17841ce803887af) (w 0x2cd453583d287b3 0x86410e82710652 0x6bc04085e307a7 0xffe03487c287f7))) (q (q (w 0x104603a80690f81 0xb5a27ac10d0f71 0x15c2296c0f312ee 0x17b643186c5080e) (w 0x17c636c86190b79 0xb5c53786bf0b31 0x6bc4b183d28be7 0x1c8658f872687a7)) (q (w 0xf5a3b0c0491b2d 0x97411a43d780da 0xae40d382348ecf 0x25dc3c5c2db05ae) (w 0x187c0e885b28f1f 0x1e4e3008df88f23 0x623cbc10d0fad 0x1f5a3ccc4fd0a1a)))))))) (q (q (q (q (q (q (w 0x1902064ca4d0192 0x1bb23cdc6470836 0xa0443d47cb8c62 0x18ac3428d648fff) (w 0x13f43cc87429063 0x1c761a0871c8e87 0xe9a44ec1111931 0x227e1e483cd084e)) (q (w 0x166a45cc6190b7d 0x1842f181b106f6 0x2aa2030c1b106f6 0x198c2ce48bf8052) (w 0x4343e148c78cae 0x10743b048e18222 0x117c24e88bd05de 0x79613881e48ec3))) (q (q (w 0x11fa486c1c305dd 0x10cc1e2491f99d2 0x13c42748938924b 0x25e61a389ca925b) (w 0xda238ac7150ab9 0x4f40a9436980b6 0x26a60ea8da09313 0x28fa45cc3871171)) (q (w 0x112432249c389d6 0x22bc01484829397 0x178c65348af8596 0x4dc395873c93a3) (w 0xc7418b81a309ca 0x12040018107018e 0xabc45782c90596 0x27405c40c788be)))) (q (q (q (w 0xb2c18e81a28e57 0xa8c11a49d58592 0x16bc1e049df854a 0xf064df86f90dba) (w 0x36824f0c2a70345 0x308a51cc339067a 0x145c1614a438542 0x1dde19c87768587)) (q (w 0x294e287887b1201 0x295e0c7836516c9 0x294a535c66701ad 0x305a53ac7f70fd6) (w 0x232a069c0d30272 0xe542e048cb832a 0x10d421b830c9503 0x25943e84a8b8c5e))) (q (q (w 0x1bac4f34965859a 0x279e52d82348dd7 0x56a554c24f0375 0x16742cb80330d7a) (w 0x2afe33b837b01e2 0x16fa560c06b0251 0x229c2ce4acf84e2 0x1672453c6770b2e)) (q (w 0x1702576c37b0372 0x176c3f64b0f80aa 0x1c5468e877a962f 0x223a38ac45f0902) (w 0x3082590c83d0bb2 0x176c4204b238bb6 0x2cd66b788a29663 0x2cf62818517038d))))) (q (q (q (q (w 0x201a5a2c5db1091 0x17544474bdb8bb6 0x258e040896297d3 0x20d260ac62d0b79) (w 0x6c45b24c178bb6 0x176c4214c2186f6 0x30be2e7802a9847 0xaa029c0530b81)) (q (w 0x16144a14c498bb6 0xaa62ac02b122e 0x173c44d4c7b8baa 0x250c52b891698ff) (w 0x8d40168c1494af 0xdcc4d34c158d0a 0xf6603683d8934f 0x17a5a3c5cd168d))) (q (q (w 0x140c3664c8382f2 0x70c45c4c978d3a 0x2c961a38b249173 0x2d264cc50f1201) (w 0x10fc2b04ca3889e 0x32963818cee887f 0xe32653c1c51375 0x151c0e3438d8d3e)) (q (w 0x32f646582c69963 0x21ec364838d0d95 0x1e7e3cf86c4871b 0xe32267c4cf026d) (w 0x18744c74cc78a1e 0x11540468412931f 0x336e30683730a2e 0xafa692c191058d)))) (q (q (q (w 0x137c23b42bf81e2 0x19dc64c40d581aa 0x137e07a8d0c88ef 0x2f0a51bc4b3146d) (w 0x1ab42644bc38a86 0x1ab61fb8b628993 0x31c2517c54f145d 0x176c5fd4b638cfe)) (q (w 0x182603f860897f7 0x380a576c67f15d9 0x174c6f64c7185e6 0x2efe3448bbe9a1b) (w 0x91a694c2b71b39 0x440a1424792ee 0xfee17983fa8287 0x1823c7cd070f1d))) (q (q (w 0x2eec3c5406180f2 0xe3633b838c8f17 0x7b25ddc677198d 0x14ec2b24cc78bb2) (w 0x111600b84448acb 0x1e4a545c62b1515 0x17a423d47938bd2 0x263e2f5898e88f7)) (q (w 0x302131c1d104c5 0x1fc16140c1800a 0x48608f81208587 0x1b82683cb2d1b21) (w 0xcc449d46e180c2 0x94c646493b8cf6 0x1b3433984910b2a 0x19ec28a82db0cda)))))) (q (q (q (q (w 0x1656198810105ae 0x34a25accb6316b1 0x12d42b24b6388ce 0x78e07281e28acb) (w 0x15da222c0e50889 0x2bc457d45778baa 0x3cc4954af1955e 0x138c4a3492b8662)) (q (w 0x32366d381a0928f 0x17b2069c13d01a5 0x3052694c69d09f6 0x19a43664d2d92f2) (w 0x16fc21686369a67 0x77402c87170796 0x1ac1e5442d873a 0x114c226800e8e2f))) (q (q (w 0x153c3158a889a83 0x351e2e881ec9a8b 0x30520fec1fd0c51 0x30140d386710572) (w 0x301633d83310622 0x1f2a6abc13d02e5 0x4aa3e5c54f0692 0x2746514d6180de)) (q (w 0x36226b6c08b1947 0x19ec680815b0dd6 0xd72375c3310a1e 0x21ac1e9837b00da) (w 0xca43c5486b9336 0x266e6cf89be8f17 0x21026b7c22d1829 0x311e623883f0b96)))) (q (w 0x1b726bbc5db1079 0x148c4d089f11172 0x146c53d8d149173 0x117c12389e50c5a) (w 0x15e417a8d5317b6 0x171c59185cf1662 0x26860158b450d36 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(5,1040455223477985427),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,468400752277233669),(21,6980034645),(22,1040433780048076967),(26,2150185509078721687464053985058853),(28,70126110225840184721842312),(38,486445391383273513),(41,76775866388575340004229286),(48,1135033011521355909),(65,65289853400911829846261893),(66,10847144917140509089798),(73,990904630581239956),(86,623991905946860888497117528197),(96,1324114371378741267),(98,846771848037433477),(99,247617327518318013670842597382),(100,65288783471741155243245620),(101,69827377856572),(105,619044377583625476291826188443),(106,117661972979867),(111,1243022085866012679),(129,7859209291242790887558),(144,70124929494575440114409554),(145,9335097462319832473769),(159,1126021967399051411),(161,1013430322749137040),(162,14315123785353289572356),(171,990904630581084305),(174,13503584176538181550133),(179,118207768854673),(181,6612323053149434420283905973493782),(182,563003284902903825),(190,17614299400529598587940015374877212676),(191,16913375373),(192,815235655193903188),(193,125908847091925),(194,139102516822169),(205,57180980633648),(208,10773132750418941878276),(209,10773348923201055662084),(210,10773348927599370608644),(221,810742502202318980),(222,34088887427113),(223,68010194880076613185478804),(224,319793510184312853),(227,981897982156013608),(228,8523368653935823323305),(231,109407246106646),(233,8523849831),(235,10847144907794660253702),(240,95668787273862),(241,122060555886739),(242,126455716831366),(247,262472306053458110236139708460),(250,69827176439895),(253,32040371606481295229919270),(254,311994441502579288907440308268),(255,572010485164728400),(257,385056),(258,11073396756),(259,999917878962077849),(262,554003234286264358),(264,122604069830694),(272,9445881522748867125436),(273,1806001728584532012),(276,14647097629632178044934),(279,3468379745757710950404),(281,1787976882365546500),(282,102266259734690),(285,936844939492425864),(288,9335043388884110295188),(291,1148517422460141730),(296,98967322140813),(298,1148541065248735328),(305,57181517258799),(307,3355828239),(309,990910679573176468),(317,123707206213785),(319,1252047979570151442),(325,9408979013656687059092),(329,9335043387783927463983),(330,9408848406517774909536),(331,1035947774888738918),(339,1319612968828518444),(340,468412297619251205),(351,990895282383364229),(353,9334975832140249464977),(362,626468994951359375908892221589),(363,846777897163456660),(368,101167217877125),(369,55617266090229096470249509),(371,9408979022453317312732),(382,53881573171238),(383,572010484829167638),(384,1148557008301686937),(390,1144036362820960398),(392,1139511872942538905),(402,9335043388883439091857),(404,1139514621721690274),(407,9445872477612233072813),(430,887298196832829572),(431,896305396087570564),(432,950348591616016516),(433,124804368744580),(436,828746454142197769),(450,1026937276964839556),(453,12012994598),(454,9445872502353861918882),(467,1035945575865442438),(475,572014334193680422),(476,9445881505701604638870),(479,1040457421158785193),(480,48851704951304102679599776764457713670),(489,76473118411300978417803400),(490,468396903785209861),(491,1040432680335081607),(492,69823878770936525482008711),(493,1837526928123871308),(495,923326993851793540),(496,1783483730783223852),(497,932334193106534532),(499,9408979023552627589310),(500,986377388634980484),(501,279256165802909733),(502,119860593524899),(509,9335083925128846000281),(511,76773025234156882953797758),(512,3173119231343938551812),(518,108313439240333),(520,9297920205609078169724),(527,123706803560593),(528,1013394038865428615),(530,1135026966690889852),(534,628943666177879460633012928647),(535,76775054650753708889129102),(536,13429788191944442740780),(543,436900846203306001),(546,1139534415682281619),(564,14757800630218742456338),(571,1148557008570163388),(573,4021845121114304888878),(581,990910679573102740),(585,9261364524272049627284),(593,999917878962077846),(596,140202229817479),(598,123709488275664),(608,4612109407376003186714),(612,1837537925454864445),(613,52232909922324),(615,155037515333659),(616,71637156738820437802557593),(622,9371954918370892693659),(623,84122639843412),(633,32040076413534074370113612),(634,8412404431376664789092),(662,6789217066326187851929),(663,38085074455495893823635532),(680,57181517570055),(690,8523409190179820552345),(699,6789217052029918945372),(702,32988369035296),(703,37782953708079925550268453),(714,139102516609205),(717,1062977070777794724),(720,34088216289321),(725,55616823449457563089223712),(735,1071984270166769830),(737,1031423831812808851),(755,47834259169287),(758,633901773896676366566932840664),(760,609136625549358410580089585726),(761,5213205739551393018541605312037012),(762,572025877991931983),(763,968366838886088852),(772,1040445326530781329),(773,1010197459141419770583825326102),(778,130307430383788),(779,138554371571884),(788,13503584176538181550126),(793,139654017630414),(794,131407076245678),(795,139654017433774),(796,572025879468318782),(797,1013411081497002132),(842,7932928706945544798356),(843,8523849773),(844,7231862348606625349765),(852,4612172464368527114300),(853,468429893160902701),(854,418872699906048006),(861,1842030525804879918),(864,68726725238869),(869,1153060608667254972),(871,1148536666665402575),(873,69827176153135),(880,5111734263156439523256851418595476),(884,1153061708313116862),(885,9335079445719279796372),(891,213856219611140),(892,572010484829167686),(893,216055242866692),(894,218254266122244),(895,262472608211103519599451611182),(896,1751958533056086060),(897,222652312633348),(898,3318039),(899,224851335888900),(900,959366236499771539),(902,815244451555475479),(903,1842020082055028757),(904,3318025),(905,3350793),(906,252569087933745495694482251782),(907,8560262142083242074247),(909,3252501),(910,69827176136751),(911,3318037),(912,572024230133956655),(914,972861642219069573),(915,572016533283668015),(916,3350807),(917,936862533758886024),(919,3318043),(920,1013431976714248337),(925,3318049),(927,16912310364),(928,3252517),(929,8302030241950336450612),(931,77380661294670157846200361),(933,3252519),(935,3350823),(936,1769972931565568044),(937,1751958535203831884),(938,1783483730447679532),(939,1769972933713313868),(940,1819512527466643500),(941,1842030525603495980),(942,37480611392548597437677612),(943,1153061709319823535),(944,30830818516475327010717700),(945,68725584339004),(947,102266125434927),(948,3252549),(949,32040297805993104481304652),(950,3318085),(952,3187015),(954,3252551),(955,222108462866476),(956,3318087),(958,1806001730732277836),(959,1824016129241759820),(960,1783483732595425356),(961,218259904036963),(962,224307217989731),(963,563000534983155748),(965,626471411142615977805137330324),(966,222108194734179),(967,9002839869819178000532),(968,57181517660207),(969,4612176960270029504558),(970,3318109),(971,6641517000300547833908),(972,123709890871443),(973,59380607868976),(974,37782953708079374922121269),(975,77380587633871626778149073),(976,3318111),(977,125908376821907),(979,68727664844845),(980,15053110685878018850874),(981,10773389486384832880644),(982,80273342496875),(983,756685010740740136),(985,37480722248671019093557292),(988,1026900988382969956),(991,954843394345042004),(992,1134987379439861884),(993,1143994578694602878),(994,963850593599782998),(995,1035908187637710950),(996,83572682702980),(997,1148555360443424943),(999,9261373532570748764310),(1000,3984965149811403989012),(1003,810728206269186100),(1009,1153061707238989974),(1012,990910129817165977),(1016,1143993478645817377),(1023,1139542110183596194),(1026,127008022667411),(1028,60480052568102),(1030,567041827846159105529970335794),(1031,3984965149812410720297),(1032,307041169708493863709477290060),(1034,9999654948),(1036,1153060609606721597),(1038,1040449725516685462),(1040,14942326625993236824068),(1042,9261364524271848161428),(1043,1031448024491663570),(1045,53330475032593),(1046,990910679572062229),(1048,9408979015306290381007),(1051,3837377668281373466665),(1058,9445746394416664862917),(1061,9335065928322052685958),(1068,68726724984891),(1071,262461424171356899302904479748),(1072,1148541615004549255),(1073,77380587633871626778149068),(1074,77380587534781988810170516),(1075,8523422683936004055175),(1076,4026966036),(1077,626467786025377615198645665940),(1078,1035926878865449012),(1079,792729751416569992),(1085,139100905914530),(1092,8523825262),(1098,1040491),(1102,1134991228871409788),(1103,70126184012817578937352326),(1107,626467786025566774630070681732),(1111,247613700556247612207537471494),(1113,1013402835159793812),(1115,463924093772251215),(1116,70126220505421030774947902),(1117,69827377741886),(1118,51682885672982),(1119,3136216737647807332357),(1120,563009333223923780),(1121,69825297276990),(1122,557135889458781340596358414471),(1123,1112516666678870180),(1124,468430990793293846),(1125,314468808652767403370537435142),(1126,631423777755100336306609701014),(1127,69827176489022),(1128,1153061708313116883),(1129,8254898198),(1130,8523595798),(1131,1013422079700615318),(1132,51682885484566),(1133,69827377406000),(1134,4161183766),(1135,9445881522748330311893),(1136,1143998428126150782),(1137,9408839395470833500310),(1138,1148536666665402521),(1139,69827377725500),(1140,103366240919692),(1141,954847243776589908),(1142,123709488226454),(1143,9002984002601855647877),(1144,959382181498790021),(1145,1130522268021465221),(1146,237713202851742561160629633028),(1147,495453140528439366),(1148,977380085454241844),(1149,8117540287063797440665),(1150,51682885673030),(1151,1580821749363753036),(1152,9408979022453115945148),(1153,125356406022196),(1154,119307280056404),(1155,60480052396080),(1156,119307280056406),(1157,7932847631706153353351),(1158,11207589910),(1159,9003074083391570215081),(1160,9076843046387410722982),(1161,1040450275608510614),(1162,69827377872990),(1163,3557064724),(1164,1108009217821393049),(1165,572014334193623081),(1166,9003002018649834406093),(1167,123314344747331700847657028),(1168,69827377872958),(1169,1139531666433941652),(1170,7969930302377627345032),(1171,122060287959175),(1172,8523825246),(1173,1139546507760279705),(1174,309517049787042102961060036652),(1175,55528894382125),(1176,5132068673494926748087891515539488),(1177,1148536666665304214),(1178,9371635122109512581172),(1179,69825901232176),(1180,32039854985043497118449708),(1181,139100570427539),(1182,968383332164452484),(1183,1837528577726980174),(1184,972894627433259077),(1185,47834460618772),(1186,139653278580841),(1187,1153060609606459485),(1188,84122639433780),(1189,1139529467276443796),(1190,1044953874564694152),(1191,1108004270019068039),(1192,118761551667347),(1193,15302066281),(1194,139105066483838),(1195,8523218976),(1196,945853788350218387),(1197,9003002016999425859732),(1198,69219120699700039325655188),(1199,1134990675491397717),(1200,468430992873914404),(1201,1044936279962443929),(1202,5192923322689463487414233655967764),(1203,1031448024155627655),(1204,1013428677844189334),(1205,69825498669118),(1206,46733808001044),(1207,1153061707440652496),(1208,69825901346878),(1209,9335097462319832735908),(1210,1153060609606820021),(1211,103915996954786),(1212,140202632241302),(1213,69825901404230),(1214,69825498636310),(1215,84122774044758),(1216,118761551667348),(1217,972861642219094161),(1218,8523235366),(1219,9003074083391570214949),(1220,120960977109132),(1221,9224322400842373619866),(1222,1044961022799683748),(1223,4095641104608263618604),(1224,9445881522749001547998),(1225,32039670540121858879045636),(1226,55528894341140),(1227,76171329691790631067287748),(1228,4026966052),(1229,314467599542448822255844638724),(1230,33538460491814),(1231,563007134804443172),(1232,9334885759595529822293),(1233,53332488618001),(1234,16980336855),(1235,9335151507164830122189),(1236,262474420308385197304903254020),(1237,76473634987712128386293907),(1238,4161183782),(1239,77380661402821424854696098),(1240,463926291520200745),(1241,77078097897519443577815218),(1242,3984965149814021595204),(1243,604186074354943536038968729682),(1244,3837138962656239214599),(1245,55528894308390),(1246,69827377856604),(1247,8523259942),(1248,76473634987712128990462130),(1249,2576140873485902440573578494033964),(1250,68723033899040),(1251,8389607469),(1252,4686036011750017957937),(1253,495453140125351953),(1254,68727664771125),(1255,563017029469773901),(1256,1148544913941799047),(1257,81919790981188),(1258,88255274419400942389723140),(1259,67623992074260),(1260,68725651185684),(1261,495453140528119846),(1262,563009333223923732),(1263,837766848812695697),(1264,262473513614020486333089488900),(1265,68725651431484),(1266,1148555359436914863),(1267,75564874335436931207626914),(1268,1126021967399051474),(1269,140202498285778),(1270,76473634987712128721838227),(1271,8560320698775009263749),(1272,69825297104934),(1273,9408965512754617868478),(1274,75566940623001157109170323),(1275,108308070047826),(1276,123709823836368),(1277,9445881522749001547966),(1278,12818104342),(1279,3557081110),(1280,47833453740054),(1281,7969952822025031950489),(1282,68727664844892),(1283,120958896734355),(1284,936845491127328910),(1285,68725651243059),(1286,9371909852130196578344),(1287,936832844864536709),(1288,1139529467276443801),(1289,120960977436820),(1290,81919790981202),(1291,68727664451629),(1292,1135011022027194523),(1293,1013411082570768532),(1294,32988100558865),(1295,1153061709319774424),(1296,8302025743849005637831),(1297,8560262142083107954821),(1298,486445941139071012),(1299,3984965149811403948052),(1300,495453140528291910),(1301,68723637919785),(1302,4612176960270029594628),(1303,140201625510042),(1304,69827176489054),(1305,990895283725566097),(1306,631419243840446821342454792354),(1307,127008694296791),(1308,3910993494593413103620),(1309,495453140528439334),(1310,468400752277250055),(1311,38387490413869084560539692),(1312,981897982156111924),(1313,59380608016401),(1314,73752444818694071368491141),(1315,572014334193483838),(1316,1153045214430691533),(1317,1153045214564933848),(1318,118759605084293),(1319,68727664844860),(1320,563007134804508708),(1321,9408979022453115568290),(1322,972894630654935133),(1323,604184563086718260916072652820),(1324,121504558719036),(1325,1126004373065261234),(1326,120958897053844),(1327,105014636109975),(1328,810742502202318997),(1329,1035944471051493460),(1330,9076843046387410083975),(1331,138553766936681),(1332,69827377815646),(1333,9113637413006729183379),(1334,9408884439714383839398),(1335,1022418282630906004),(1336,8781690634858913120422),(1337,9408852906269715513494),(1338,9408979022449692835936),(1339,8449437547608159715461),(1340,9445881521099733065791),(1341,109407715909714),(1342,8560329700476370092167),(1343,9408852906269715611798),(1344,9076843046387410657446),(1345,9408965512753543241791),(1346,990895283188695173),(1347,463926292795170823),(1348,1071978770998018193),(1349,131407143362710),(1350,9335065929974743187604),(1351,73752444949314401467441285),(1352,9445881518899099295766),(1353,125358553505876),(1354,8043748802220791185540),(1355,454896551270432809),(1356,9003002017000365129797),(1357,68726255165481),(1358,9261305965378909757502),(1359,860283745827127432),(1360,1747442840008957956),(1361,4612172464368527310884),(1362,53332018831392),(1363,130307430383781),(1364,851279296895164548),(1365,563000534983155732),(1366,828761848178442340),(1367,9445881522749001416894),(1368,131398888128560),(1369,752191854459879465),(1370,247606748421128088847904817158),(1371,77078245480481431733387414),(1372,1837526928593731665),(1373,495453140394049613),(1374,9261373529272213880982),(1375,636377653311096785366781468805),(1376,828746454143238279),(1377,4026867744),(1378,7181500464),(1379,1153045214430666960),(1380,968371786755506323),(1381,14429888659),(1382,5838979091),(1383,8781695141206178537647),(1384,53332421550148),(1385,9335178535359059173437),(1386,130307430523052),(1387,9408965512754617835710),(1388,617050326775963684),(1389,999903580948406407),(1390,139102651064468),(1391,120960709206197),(1392,37480611536681379847323724),(1393,1139548160517644476),(1394,468430992672604201),(1395,468430992873930793),(1396,9297848144166145523836),(1397,1139529467276443853),(1398,1044961022799421573),(1399,8523227183),(1400,348491518001475304881400672119169608286370),(1401,27490542338055),(1402,1144034165945630846),(1403,114361021636741),(1404,121501739794452),(1405,633901773896676362166604251298),(1406,130299510718544),(1407,123709689569415),(1408,7181500496),(1409,1576329145255452749),(1410,1108007568553975958),(1411,572016533284118608),(1412,572025878931578965),(1413,68726255534148),(1414,572024230200721457),(1415,74357498236005667501695111),(1416,69827377799228),(1417,4612154448320481894436),(1418,8389484636),(1419,11275534441),(1420,972895730905170070),(1421,8389361723),(1422,9408965508355497582782),(1423,69827176046639),(1424,1026943871617933408),(1425,15302197353),(1426,140200551743650),(1427,32040223973969267557703701),(1428,127008492937429),(1429,3099395315889445421062),(1430,58830852235300),(1431,572014334193483817),(1432,126455112343654),(1433,549495786166698034),(1434,1144039660952993897),(1435,68725651120160),(1436,70126220825214540153864254),(1437,563007134804648013),(1438,1139532215585407016),(1439,4612172464368527310916),(1440,563007134804615245),(1441,468430992672219143),(1442,139649252049001),(1443,486445391383175204),(1444,262473817100029646078455365636),(1445,3837386691975785865248),(1446,4161232934),(1447,1135029716073300092),(1448,12818202662),(1449,486445941273698372),(1450,468429892825489444),(1451,9335011867534740979864),(1452,140754468642997),(1453,8523702366),(1454,1031445275242807444),(1455,69825297104955),(1456,8523595835),(1457,47830500802579),(1458,9003051565391419875492),(1459,134702322122836),(1460,130857387729111),(1461,468430992873545735),(1462,9445872497403442266260),(1463,9445872513900345000045),(1464,9335178535351274446865),(1465,7181320242),(1466,1026940575633997924),(1467,77078319285472674971369662),(1468,127008023158934),(1469,752158315597078536),(1470,972895727079120967),(1471,972895723387936791),(1472,179776997064803),(1473,58830852235332),(1474,69826370846779),(1475,66800715437450194964250757),(1476,8412683654554367066212),(1477,76473561164703735578198178),(1478,68725181653069),(1479,1013428677709955220),(1480,108310284771426),(1481,8389492795),(1482,1819512527466668073),(1483,981902380337037398),(1484,9408843900169905340502),(1485,9408947493957323702462),(1486,314468809981099630207420448812),(1487,50583642480708),(1488,981897982156251301),(1489,56631627472937),(1490,8560329700476840444040),(1491,38388006931716396070641746),(1492,71939646596761015184359593),(1493,633902378211985201893505482950),(1494,14942434715138039472204),(1495,14610393321811267543116),(1496,1004420928631717972),(1497,67623992074276),(1498,906210193905181372407999758382),(1499,563007134804607024),(1500,1013394038865428625),(1501,9445872502354197463202),(1502,9261364504478491115668),(1503,70126220933327874010955926),(1504,4612154448320481894468),(1505,1148538315932745878),(1506,118211795656837),(1507,68726725247067),(1508,68722698330144),(1509,1040453574210543766),(1510,1108004270019068111),(1511,70126110225840184721735812),(1512,74357498236005667501834374),(1513,1044953874766020741),(1514,70126110225840185393381574),(1515,73752444949314404689027219),(1516,56628070391844),(1517,11275624553),(1518,77380661420849021262217422),(1519,8191327264457340993574),(1520,69823657410009289765077124),(1521,990904630581035153),(1522,792713258406576263),(1523,572025879535558743),(1524,125359358812256),(1525,1468220762757849127),(1526,68726255427661),(1527,6912622639),(1528,56628204453895),(1529,972861641278545941),(1530,468430992672677895),(1531,1148538315999994054),(1532,8412683654553561759844),(1533,876585),(1534,9076843046387410346119),(1535,42374132388109497791028127430919815206),(1536,68727664902197),(1537,88859811269304740122779671),(1538,5172640916717275122698042561806489),(1539,1153045214564909263),(1540,140752589619407),(1541,17614360255194815450199064448174727207),(1542,8302021206160155213958),(1543,6198795139782940852264),(1544,972878686729740421),(1545,756688860172288040),(1546,631419546256495266526410383522),(1547,98967321649204),(1548,9335065929974743072916),(1549,563007134804508732),(1550,1148555356550946994),(1551,563007134804508725),(1552,1099005318040723589),(1553,11275165801),(1554,7785255666367503343748),(1555,53332488224785),(1556,972878684850552967),(1557,972878684850626695),(1558,118761685311583),(1559,6912925781),(1560,76170296457907934541676668),(1561,1013402835159777303),(1562,1044942874816946247),(1563,3689691126247949647876),(1564,76473782561666368001245357),(1565,69826236964912),(1566,130300651561008),(1567,572025878663045180),(1568,756688860038086696),(1569,9003074085041173471396),(1570,828746454143213701),(1571,126459139391593),(1572,5839167529),(1573,59380540940324),(1574,1004423673317326988),(1575,1044953873960206407),(1576,9003002018649834406021),(1577,67076786634805),(1578,454911396824915988),(1579,8302025742199402438809),(1580,120960776315013),(1581,32040297805993102333558828),(1582,1148545463832297679),(1583,8449455562006065258644),(1584,53881573187643),(1585,140202162692249),(1586,1071984270166999255),(1587,76473782561624031702614113),(1588,3837377684775725506565),(1589,1031443076219551892),(1590,69218973125734253294755900),(1591,46732801286149),(1592,1013427026294808729),(1593,65287639575417763100549205),(1594,69825297104943),(1595,70125593703468927250366550),(1596,1062977070777933988),(1597,6778708053),(1598,8117540273316076634245),(1599,126459138875492),(1600,9002984002601856114836),(1601,9740317738225044078596),(1602,8523849822),(1603,1013431976446263389),(1604,7305658333200229924999),(1605,9076798002144061571207),(1606,15717659148632992979664900),(1607,8191327264457945718919),(1608,37783470230429187420225597),(1609,9076798001593970114695),(1610,9445746396616224137297),(1611,1139544861982810300),(1612,1148557009576796348),(1613,69827377766487),(1614,81917643235378),(1615,17248813183),(1616,139102651064473),(1617,113809185407112),(1618,32038784961280735921094660),(1619,55528894357545),(1620,15101255815),(1621,1013431976714764493),(1622,13429788191944442880044),(1623,69827377815614),(1624,9408843893572164190248),(1625,1031445275444158612),(1626,1031445275242569881),(1627,9003002018649833898131),(1628,8388976672),(1629,1031443076219043987),(1630,2576128481088117999709838249181190),(1631,1013430876934635727),(1632,14610384314611744284750),(1633,8523317296),(1634,9408852908469007302810),(1635,454889953395261476),(1636,7969930297429825101957),(1637,1013431976446263501),(1638,8523259926),(1639,138554371571901),(1640,60480119504937),(1641,68723033915428),(1642,55528894308372),(1643,1062977070777794597),(1644,972895727280881800),(1645,139103590523025),(1646,563003285440184388),(1647,9076870068535266394247),(1648,10133848102),(1649,9076798003793396162710),(1650,6510067729),(1651,1108005919353659542),(1652,15053020599040051159118),(1653,972878684850667655),(1654,626473226745130336671731679280),(1655,1819512527668027438),(1656,8560262142083107987609),(1657,9335065929974743187652),(1658,1148557009039925461),(1659,7859141737249454194841),(1660,11878776892),(1661,1013430876934635615),(1662,68726725247027),(1663,68726725247029),(1664,1067478470777864340),(1665,1013411082570768534),(1666,37782842978067640652111918),(1667,257522057164271571864060805156),(1668,981901280825409620),(1669,9445872501804106219668),(1670,56628070391816),(1671,262474420013228281626552745988),(1672,477438192128532521),(1673,47834460635158),(1674,9408911461862038323398),(1675,56631627259945),(1676,38387305887874955239481388),(1677,604186074354943536044875022504),(1678,1842018980395655174),(1679,563003285440069692),(1680,119860593524888),(1681,486445938588909615),(1682,270245118056177705),(1683,999917878961578119),(1684,77380587606841232719569112),(1685,20771662150582959212592493219796893702),(1686,5172588922933209385513940447150230),(1687,959367887042322580),(1688,828746454143238289),(1689,9335151509363719110844),(1690,7859069662060277170216),(1691,15053110685878018891834),(1692,16040902799),(1693,563000534513369133),(1694,138551150149807),(1695,47834259144711),(1696,123709689569413),(1697,73753035317191154398240964),(1698,1148544912465641617),(1699,463897152650002468),(1700,563003285574426644),(1701,563007134804705316),(1702,604186074244249544311061151885),(1703,8523825255),(1704,9002961468658854166676),(1705,9335097462319832539309),(1706,125908511531156),(1707,122060489080982),(1708,6678482547142590365841),(1709,828755250437603476),(1710,14610321265866765189166),(1711,130307430383757),(1712,7969682573058819367045),(1713,454892702778163205),(1714,9408979023553500029150),(1715,56628204609558),(1716,140754468692149),(1717,8486511172589284270176),(1718,113811064496264),(1719,631419546256495260479096430754),(1720,38085074460002242498510924),(1721,5838782483),(1722,13503584176538181550119),(1723,123156577460320),(1726,7969961814929628668051),(1727,9408884439712303276198),(1728,8523726907),(1730,1008890439305035872),(1731,391841756427231236),(1733,57179973738535),(1737,69826371084375),(1738,69826370846742),(1739,3763487110841554223108),(1740,314468810017979606455237853228),(1741,53332622811168),(1743,30829305680793252013326340),(1746,81073589989720068),(1748,247606143699950350403966746630),(1749,572017631654699070),(1750,1008926177124515936),(1752,139103053660312),(1754,495453140527947798),(1755,121501739794500),(1757,130306893258900),(1761,572024230133956687),(1763,8560329705974398263431),(1764,968358042591723665),(1765,234199826416320516),(1766,14610298741271156154444),(1767,990909029164458132),(1768,120960574496901),(1769,1153060608667295932),(1770,563003285440184340),(1771,972894629849669782),(1772,59380607877161),(1775,97318457409577),(1778,32040297760945562395926534),(1780,67076786634771),(1781,56629010014249),(1783,105010273099817),(1784,10133946421),(1785,972878684850667667),(1790,495453140528185385),(1794,9445881521099197178046),(1795,1013431976714764433),(1797,262460819450183666109136388100),(1799,549493036447842323),(1800,549493033964576787),(1802,51682885648403),(1805,122059146903687),(1807,4161241129),(1811,15053106172381042032672),(1812,65289336792998574176665734),(1813,68726724976693),(1817,8389115949),(1819,495453138984509485),(1820,60480119504941),(1821,108307734503444),(1822,1193512179262144556),(1824,1013431976714739920),(1827,563017031013433421),(1828,262474118076930293647676858374),(1831,21103644621071706618048893465926098950),(1834,119989724911358835788398615),(1835,119989724911366532839579686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25439881611771 0xcc4287815502b6 0x1af44db4d7981e6 0x32fa4dbc67709c6) (w 0x35e46bb4cbf889a 0x354c4d0833f1172 0x15e44d382f515da 0x2c8c2e786771662)) (q (w 0xac2e3845f05f2 0x35ee19f88b89343 0xe3428d84e30e29 0x2c8c5ed875f135e) (w 0xac2e78b310d0a 0x36471d88a69b07 0x26dc35f8155157e 0x179c2e3860f1b06))) (q (q (w 0x1a6c0698b1708be 0x2cc42bc86850cee 0xac60b8b230b9e 0x325a4dbc479092a) (w 0x166468d8ba1049e 0x19dc4d389b70b2e 0x2cc42bc85c718ba 0x26de0158b230b9e)) (q (w 0x19dc5ed875f14a5 0xac2e78b311646 0xac4db8d770dde 0x171c22f8d7a936f) (w 0x18ea55fc02b14a7 0x4144578b1701b2 0xabc66685e7159a 0x2d1455f8d77067e)))) (q (q (q (w 0x268422f8c17136e 0x2c8c2e78b310af6 0xe741af463b8056 0x91c3168d15136f) (w 0x354c4d08bdb1276 0x171c591857915da 0x18ec2e78b31168a 0x294c59849a18056)) (q (w 0x26864d0802b0b9e 0x26846bb8d79162d 0x269c31d8d5315da 0x173c33b8b310af2) (w 0x18ee01585c71646 0x268645185cb1155 0xd9c23f893f0b1d 0x1b6416283db0c92))) (q (q (w 0x330c6c986dd1b56 0x34746cf8aef04d2 0x31542f38acd01ba 0x2afc449833f137e) (w 0x21422c7c5a308be 0x35ec4474a539af6 0x171c22f8a530b1e 0x1324629458f8056)) (q (w 0x16962d28498957f 0xcfc15785e71569 0x1e3e079878e9a37 0x208a3c5c67b0f15) (w 0x258a6c1c81f0b96 0x3c1b14d898b8e 0x31fa6c6c0150032 0x196c3644c7f8baa))))) (q (q (q (q (w 0x254c0154d8f8cd2 0x31542f380c69b23 0x41c0e740c788be 0x179c1b288af0792) (w 0x171c22f894318aa 0x2fa425f82af0056 0x2040f38903018e 0x73e0158d910c76)) (q (w 0x117c6bd8c051289 0xbcc6c48c7f0b8e 0xac31d8d91039e 0x31560828d02980b) (w 0x250c6898365189d 0x3154627c02b0b8e 0xbcc6028be9097e 0xac6c88081039e))) (q (q (w 0x175440f41cf8c76 0x2a940bc87de980b 0x2dd41b28c370c12 0x138c281851708fe) (w 0x90451987de8c13 0x2a944f2817910f6 0x11fc38a8c370a36 0x1a6c60280d90b46)) (q (w 0x73c06d80dd0c12 0x117c31d802b18fe 0x1ea410f8da88c13 0x314c30484e50992) (w 0x179c3878c7b0f0a 0x1a9c5f4858f128a 0x31fc2d181e708be 0x18ec15781cf01b6)))) (q (q (q (w 0x1d822c7c02b1206 0xabc2c786099866 0x18ec48180db01ba 0x36440158c7f0b46) (w 0x344a2c7c1cf01b2 0x9dc5d483870e1a 0x89411681db0436 0x30142c782f30f16)) (q (w 0x364404081cf01b2 0x18ec01585c718fe 0x86e2e78854839f 0x1fea2c7c5cf1121) (w 0x8145b2470d8b9e 0x19dc4a183650c76 0xaf41894205839e 0x34c1a3832b0fae))) (q (q (w 0x1a6c3428c1513a2 0x6c41028a5310ba 0x250c1b28b65030e 0x19dc22f8479092a) (w 0x73c31d85790246 0x36a2189c02b0b8e 0x2e7a10fc21f062e 0x1ea41e884e506de)) (q (w 0x1e14629821f0657 0xabc2f3870f0ede 0x1a9c06d80dd1af6 0x79c01585c708be) (w 0x168c0e7857b0c76 0x27d400c43138626 0x31744e887d7057a 0x1a1460a8c21134e)))))) (q (q (q (q (q (w 0x202c529885d0d36 0x15e4091867708be 0xac2e381cf0c76 0x11fc1f88642868f) (w 0x36ac27185f907b6 0x188c14786c90d8e 0x346c4cd8693062a 0x79c44c86f3067e)) (q (w 0x179c44986770c76 0x15ec3c28c530d16 0x25e21f8c45f039e 0xfc460a8c5d052a) (w 0x3743b089a7020a 0x295c157870f01b6 0x48c1a383131036 0xac2e385a30af2))) (q (q (w 0xa560e786770c76 0x16743d4857318a5 0xd9461b818f07a2 0x33bc23f8d1b058e) (w 0x117c45b8bef19d2 0xabc10f802b0b8e 0x36c06e87030af6 0x148c1e04313818e)) (q (w 0x1e14629832b067e 0x1bec3b787490626 0x36c06e870f043e 0x2dcc2f3857b018e) (w 0x86c2c7845f055e 0x79c01586a7052a 0x31e0e786770c76 0x179c28782931335)))) (q (q (q (w 0x79c22f87eb1006 0x15e409185a3018e 0xac2e381cf0c76 0x81406e80db01b2) (w 0xa4e1578608843f 0x18ec2d180c7043e 0x81406e80db01b2 0x1fac6b78a74843f)) (q (w 0x36c06e821f0526 0x154c33b820501b2 0x15e409185a3018e 0xac2e381cf0c76) (w 0x1f5c0a18018840b 0xe741ca810508b2 0x2042688c4f079a 0xd943f78597097e))) (q (q (w 0x15e401585c71286 0x4443cb41439842 0x3643f788b3043f 0x81461089a70286) (w 0xac2e385790246 0x31c0e786770c76 0xdbc3b687768287 0xa418e83f7159a)) (q (w 0x245c4348481115e 0xabc5b985e71286 0x414666420588be 0xa5630487fa8527) (w 0xa52180c50f0601 0x36406d80dd0b9e 0x50c10d82af040a 0x73c2bd863b0056))))) (q (q (q (q (w 0x38ec1df40c7818e 0x50e31d81cf018e 0x6342e783fb0ff5 0x50c4a183650b3a) (w 0x6bc33b802b0b8e 0x81631d81cf018e 0x138c0d786f316d9 0xefc1b2845f08fe)) (q (w 0x18ec06381cf01b2 0xaec60e4295840a 0x251c3e48c150d7e 0x166461089d10fd6) (w 0xa5434d81af0cee 0xefc1b2845f08fe 0x31c0e785790246 0xa5601585c70c76))) (q (q (w 0x317c2f986b9128d 0x117c23f829505e6 0x15e42cc820501b2 0x6bc33b802b0b8e) (w 0x31c31d83bf06ca 0x1c340154295839e 0xbcc4b1886a8627 0x81406c82950626)) (q (w 0x73c063802b0b8e 0x107c04a42058c76 0x814120833102b6 0x171c2bc89730246) (w 0x36423f84e3035e 0x50c1df836508be 0x30843f5802b018e 0x25631d81cf0cee)))) (q (q (q (w 0x2ab403a806906b9 0x2542e182f307a6 0x171c1df814301b2 0x73c2bd863b0056) (w 0xfea04ac313018e 0x171c04a82f312c6 0x31c0e7863b0056 0x31e0cb8964812b)) (q (w 0x217a0a1c46f12b1 0x73e4ca82cd033e 0x12e445380371831 0x15e42ee8377131a) (w 0xde01b848a840b 0x1c0a14ac5d90fa1 0x2740bb4313832a 0x15e42ee898c8657))) (q (q (w 0x5dc21480b8868f 0xdf42cf43c1813a 0x191a1e9c6790c1a 0x1d9a1f8c2430472) (w 0x56c677813b011e 0x7407f870302aa 0x94c126821687f7 0x15e40d889ee849b)) (q (w 0x73e67781ce883f 0x1a14377854115e1 0x1ce40bd44d18d36 0xd4c676458f8efa) (w 0xac416445f3862a 0x18ee07687d68c13 0x2e2c09d81570c29 0x55e15282a3046a))))))) (q (q (q (q (q (q (w 0x342235cc0ed140d 0x15f416646bf88a2 0x2ae4321457d863a 0x1ef4290851d02ba) (w 0x1f241eb87ec8e1f 0x42408383fb1196 0x326440186b9199a 0x63c33c87fd0fd6)) (q (w 0x1fcc28a8317062a 0x7d440143d7812a 0x8720fac68b0d36 0x2dc43e6807f02ae) (w 0x1fac2f0834712a6 0xc5428a87f703ea 0x55e04a87f30cf2 0x335438ac3470ff1))) (q (q (w 0x21a41eb81570fda 0x2543f98917031e 0xf5e5b08e4e82af 0x55e3f782f702ad) (w 0x1ce629188c31171 0x4241778049093d 0x333460189be893f 0x19a434585f08ecf)) (q (w 0x12e465945f18cc2 0x5400c835c8edf 0xdf61c1837d07da 0x145434e846d13d1) (w 0x1e2e19f87388d3b 0x5f60cb819102f9 0x5f2268c51509a1 0x4fc00c417d855e)))) (q (q (q (w 0x26c1a482848f2f 0xc9431681db0546 0x2b8c126861490d7 0xeac1b88d7f10f6) (w 0x19e4248894b16ba 0xef42f085150d36 0x145433c84911296 0x2b8c6af8158849b)) (q (w 0x76c1ae887b0272 0x9341bc837110ce 0x1a6c33c849116ba 0x184c11a41598a2a) (w 0x113c21c424d94b6 0x29021dec09d072a 0x367a288c4ff0a22 0x26fc084829d051e))) (q (q (w 0x16ea433cccd1986 0x126a100c5c50402 0x1d2c3b348b788ca 0x32fc00a474b8eaa) (w 0x123460c846d06e2 0x55c06c84b91096 0x1fdc28386790fd6 0x3823b3c0950fe6)) (q (w 0xb1a45cc6f70e32 0x20644a3c8b9004a 0xcfc56681f5093e 0x1fcc0ab86f3055e) (w 0x148c2a987ef012a 0x1c520fac8030ece 0x385238ac18f032e 0x7144d6476788ce))))) (q (q (q (q (w 0x1fac2684819868a 0x7d404a87f30cf2 0x21ae28a886a89a3 0x126c24e85210721) (w 0x1c2c23380bf0ee2 0x7cc020805f1b4a 0x2dc414e801f03da 0x1c2e3f68b170e2a)) (q (w 0x31744a989a71a41 0x1f34337846d16e2 0x19e43f5886b02b2 0xbdc38585e10d36) (w 0x19e40ab80d90b46 0x7d434d80950fe6 0x55e3f784d10fee 0x15c42fc843b1bb1))) (q (q (w 0x3d40ab41598d8a 0xa7415087d283eb 0x134604b80b485ef 0xbd40fa88b302ad) (w 0x7d60ab84bb1bae 0xbd2385cccd0f85 0x3c099842b0402 0x15a4201870b0062)) (q (w 0x126c24e851b070e 0x199460c81050a0e 0x11b4237866f08ba 0x55c25d80f5151a) (w 0x100c21580148063 0x80467d849a8403 0xc402b80550b8a 0x199422e866f08da)))) (q (q (q (w 0x141c07a8a8d1832 0x7d408281570976 0x4446e887d68063 0x7d40188507021a) (w 0x94433403182ae 0x41c1578869058e 0x164c24841f5999a 0x1b2c685866b0be2)) (q (w 0x14540fa83150d92 0xcfc37981c301ea 0x226433c85a3137e 0x182c132875a83eb) (w 0x41c6b98acd0ece 0xabc66a88cb08ce 0x17c648b8869047e 0x17c4305c10915e5))) (q (q (w 0x7d442845f1855e 0x2a5a018c1570062 0x2a620fac197144a 0x31c41b870b81b2) (w 0x20b416647158cf2 0x2c843b8c197106e 0x21a2416c83d111e 0x1efa433c2af128e)) (q (w 0x241463e88b307b2 0xf6618a810510e6 0x137c48280690859 0x48c3a5825d0482) (w 0x11141ec85790bbe 0x21e441c83d70a36 0xc5c4df81051026 0x219c439850f063a)))))) (q (q (q (q (q (w 0xcfc5668ccd0212 0xf5e04a85a310fe 0xa742f8801f1171 0xc5c43c83d70bb6) (w 0x2b34666810910ce 0x55c04a887f067e 0xf5e04a8031109a 0xf6607a85151a15)) (q (w 0x2caa216c2af152d 0x1222222c2cd0566 0x13fe33c84ff08da 0x203a2f8c2af1acd) (w 0x13740bb470b8e16 0xf0604d83c102de 0x19d226ecb5910b9 0x62c0c683ed08da))) (q (q (w 0x21ae48685c08e97 0x1242407c365101d 0x2baa4a3c59f14c2 0x1343fc494b897a) (w 0xe8c2e2404d8fda 0x25ba0efc62f03be 0x19e434d879f0976 0x19e417343a38a0e)) (q (w 0x114c2b342e78a0e 0xfb41b0479f8972 0x20c629e883092b3 0x65c59681cd03f5) (w 0x2596134893883f7 0x1234095846f1849 0xd724b7c4bd1ba2 0x25bc2458111021a)))) (q (q (q (w 0x1c5a4b9cdd1097a 0x7a44044717897a 0x3d44b94809968e 0x25ca4cac7ed12f3) (w 0x2d6440587ef1292 0x14544b9499b8cf2 0x1fe44f4c0f513a3 0x251a4fac81f0cf2)) (q (w 0xd0c65e4a0786ee 0x2896157860b0ece 0xb1c3058b5f1195 0x2d6c1578767144a) (w 0x212438a885c944b 0x18c43744a539146 0x19e438580c694af 0x29ec1e244dd89ba))) (q (q (w 0x252c25e807d08ba 0x19e440389948e17 0x29d607a8490932b 0x7d442e4a998cf2) (w 0x2a6433289fb1146 0x1854320840b0c32 0x185618a85f904ae 0x237c362866b14a5)) (q (w 0x1343fd49fb8cf2 0x17e430a81570fde 0xa741aa833713f6 0x26545ac83151646) (w 0x110c19c8938809b 0x185613088430532 0x1fb2026c5150099 0x265633c880713d2))))) (q (q (q (q (w 0x148c04a8a251335 0x145418a89951337 0x1a2c494404d809a 0x157c27189fb8d92) (w 0xf661ec87ec944b 0x19ac34d84dd1145 0x19e436586c90bf2 0x1ecc691893889bb)) (q (w 0x2c8c28a84dc94a7 0x19e451244dd87b2 0x266a512c4dd0a46 0x1b2434586db069e) (w 0x289428a85230cf2 0x13602683d909ba 0x182c0e68d731171 0x73443483d5055e))) (q (q (w 0x13763b388b887b3 0x29d24cdc68b16dd 0x17e42cb4a2586ee 0x112414f864694eb) (w 0x77e0ef8014853f 0xb1a1dbc1cd076d 0x1d9c157849f0626 0xe5c0e343138eee)) (q (w 0x1c2c27f87af078a 0x12f43d18dd100fa 0x1584271843b06ee 0x2bf446f470b8abe) (w 0x158c42084e30b9e 0x1ba430a86850c32 0x146c290851d0dce 0xbdc1ab83370e16)))) (q (q (q (w 0x134424869b06b6 0xbda30ac7ed062a 0x148c561835b0e16 0x2b0c3f6470b862a) (w 0x13456186150e16 0xabc6924615862a 0x20cc4bc43138626 0xd5456283128e17)) (q (w 0x2742189c29d0bb6 0x25418989491016 0xe0c3e143138cf2 0x19a43358111128e) (w 0x78c362809b02ee 0x1f9c28a8333071a 0x18642fc86e91066 0x146c2ac8cd10c8e))) (q (q (w 0xcdc0bc86790626 0xc5414e85db06aa 0x55c1ec87fa8627 0x176c04a83130fde) (w 0xa746618b59062a 0x13418a8615132a 0xc4e25e8c6a809b 0x19e4364869b0e15)) (q (w 0x19e428a86c912aa 0xa744ab438d809a 0x19e429189fa8c2b 0x136026838d0a2a) (w 0x186470283d91121 0x21441aa8641066e 0x25446f85f916b2 0xa7434d83151aee)))))))) (q (q (q (q (q (q (q (w 0x1454026883d1132 0x28c44cd8c3a871b 0x19a43358a068e17 0x19e461d85f90d8a) (w 0x7d43358b6e8d8b 0x22420fac6790e2a 0x7d444780310d8a 0x35dc5ac833310a2)) (q (w 0xa741c686d1062a 0x22420fac04d107a 0x14540fa43338062 0x1d0401081a483eb) (w 0x734686875503da 0x88444c438d8c3e 0x88602681f50cf2 0x1b442fc8c3b0665))) (q (q (w 0x1b2c41e829d0442 0x7d4026851516b2 0xd5c14c8776809b 0x40414541f586b6) (w 0x2d5457042218a2a 0x2a5c22288368667 0xac454b4445832e 0x1b1603181288563)) (q (w 0x1c5628a8d0115c5 0x20de30e838911ed 0x237e145880b12e5 0x17cc22289479292) (w 0x119424c849b008e 0x19e404a86a715c2 0x138c2b0869b0bb2 0xff46ec49558aba)))) (q (q (q (w 0x2fec2ec855d12aa 0x17e406c87d092ab 0x111418a86cd0e2a 0x26ec0cb81f30082) (w 0x251c14e8679012a 0x111634d8679012a 0x13437985d90a2a 0x1c5622189950aa6)) (q (w 0x134379899512aa 0x138c22249478aa6 0x11161e785d90aba 0x105c24c845d0309) (w 0x1343798947088a 0xac20c2c9950aa6 0x26ec6c5847b19de 0x145446f42b19bb2))) (q (q (w 0x2543bf82b11292 0x1bcc28e85210cf2 0x1342ec818517f6 0x37620c2c9950aa6) (w 0x26542ec81850bfa 0x7ec3fd41858e2a 0x176411081570fde 0x1343798995030a)) (q (w 0x229a0c2c9f50aa6 0x7ee1bb8cb51ba2 0x12f4158c0f50915 0xf1a38ac377088b) (w 0xd1c2ee818f15b2 0x113c0e348a786ee 0x145415848df88aa 0x614158c377097a))))) (q (q (q (q (w 0x17a4aac7ed128f 0x7b4010823f1c7a 0x229c3fd85af03e2 0x11c320826d070e) (w 0x1b3424d84990bf2 0x204418a82fb08ca 0xa745fd8ac306b2 0x10f4379869b12aa)) (q (w 0x366c271843b0892 0x254353855f0ac2 0x6142a9804d0cf2 0x7346ba4811928e) (w 0x9143dd81ed0c82 0xbec529877f047e 0xc5434d89310886 0x2fec56186f306b2))) (q (q (w 0x148428e8955053a 0x19e435388110a46 0x6142bd8553009a 0x20461bb8dce847f) (w 0x199423687cb1a41 0x14543f58b5d064a 0x37aa453ccdb0d36 0x1fbc3fd83d9069e)) (q (w 0x1bcc453810102ae 0x2544a387ed0f9a 0x5e40c28553009a 0x70c4fe423f847e) (w 0x19d41688b5c87b3 0x11b400a836085a3 0x2bb435e82d108de 0x55c4d3859718ba)))) (q (q (q (w 0x1a6c2bc8685068e 0x173c3798b3106ee 0x154c0268679128e 0x8fc5ed85c7030a) (w 0x8fe30d8d92830b 0x1c0c6d48b830eb1 0x9413082390672 0xb1c1ad83570d5a)) (q (w 0x27a2168c2af10d2 0x117450846ad8cf2 0x20409581050936 0x229e07a8185097a) (w 0xf32498c6f30d95 0xddc25e80810bc6 0x8ce0838232928f 0xbbc19e83391c91))) (q (q (w 0x125c435495591ba 0x19bc4d3486b870e 0x1bec3a780c092af 0x179c0ae87b70f7a) (w 0x16240cf864f0aea 0x2b841fb83fd0666 0x30440f86ac8183 0x2c0457083fd0c7e)) (q (w 0x6140f380950d4e 0x229c28e85210a46 0x158c27187150ac6 0x1dfc67781f48183) (w 0x57441486ac82bb 0x148406084430406 0x191a060c8a70a3a 0xd4419e833908f6)))))) (q (q (q (q (q (w 0x73c6b187028667 0x414084812b01b2 0x26b41768acd1b16 0x12f404089f50666) (w 0x15641588b01055e 0x147429081850182 0x202c35640c1914e 0x2544a48d2f05e6)) (q (w 0x1ab2060c0c1030a 0x257414541cf9066 0x16b44ce86408667 0x119424c86550b52) (w 0x1e542fc84c909ee 0xc746778ae30eb6 0x366c1688315062e 0x25435387670abe))) (q (q (w 0x1a6c368818503ce 0x1fec5f785510ffa 0x3041608157055e 0x1326227872a85a3) (w 0x2dc414387cd00fe 0xfbc1fe8d210c8e 0x254353856315c2 0x57227bc7fd0d36)) (q (w 0x147434e84f70886 0x2fbc168851b0a42 0x61433c87fd0ff6 0x3041608157055e) (w 0x119453d8c8882bb 0x2ae43e481c3020a 0x1ae44d688d90eb6 0xc5c18e85f307f6)))) (q (q (q (w 0x1fc4338315069e 0x61433c80950ece 0x1f343fe87eb0d36 0x1fec5f7855102f2) (w 0x55c0ae8515055e 0xa12168c0c10582 0x3484151809b0c62 0xb0c19281c3066e)) (q (w 0x219c06c8d73159a 0x156434e85f310d2 0x154428a82d10a36 0x5e43f587fb0f9a) (w 0x254160815702ba 0x30434d81850cf2 0x404198833282bb 0x3040c287ef0a2a))) (q (q (w 0x2ac1ad415d82ba 0xb0e3bc874c8157 0x1fec0ab8c9f16b1 0x230c36e84990b5e) (w 0x200c291833f13e2 0x306060815d0aa6 0xf220aec1af068d 0x2043d18377136e)) (q (w 0xd1c0c3841f097a 0x544ab894a85a3 0x13fc1e48427074e 0x19e425e8081128e) (w 0x31fc386833386ee 0x17544fa43fb8b8e 0x3041fd85c705a2 0x254a27bc495030a))))) (q (q (q (q (w 0xfec27b815702ba 0x3060608185092a 0x55a0aec00f06c1 0x6161a382d1035e) (w 0xb4607d84bb10c9 0x302a1fdc69b02b1 0x1bbc2f644f79b02 0x16a628386790d36)) (q (w 0x65c4168ad3168d 0x35722d6c88f0cf2 0x7b45a980210dfa 0x1e4417e83651ae6) (w 0x122c22e81cd1a1a 0x214407d88fb1ad6 0x2a1c2ba84bd0b5a 0x1a6c4ca829d0b9e))) (q (q (w 0x134060888f0de6 0xac406087f70a2a 0x27aa17ec0c10fee 0x2bfc38b45ad88da) (w 0x34a44bd87d7070e 0x3744168893501d2 0x21942838679012a 0x325466842d18972)) (q (w 0xb44401861b0e16 0x36433c80c707f6 0x141c25c8865053a 0xb4607a87f8818f) (w 0x12e42e78865018e 0x31e4ca82fd0bca 0xf242268aff074d 0xd9402d84ff079a)))) (q (q (q (w 0x12e40cb89b103e6 0x17fc2fe84f6874f 0x30ec4bd8a3b1b26 0xa7442e886d07f7) (w 0x20cc4b944f797f6 0x28ec6c98c0a8bdb 0x17b430d897b0676 0x17f4366831506aa)) (q (w 0xd945a985f90bfe 0x3ec62b8c190cd6 0x1bbc25c85070cf2 0x186c1fd433b853a) (w 0xe9c27b833b1006 0x1bbc2e7849517f6 0xcee4ca829d05fa 0x1bbc19d891b1145))) (q (q (w 0xbf44ca85cf018e 0x13c1e140c78bca 0x19e40ac433b879a 0x209c33584b90b9e) (w 0x265417e80c70a0e 0xac6158880282b3 0x167c366824f14c1 0xb041588c3b0bf2)) (q (w 0xac614e83770cf2 0x1b321d3c9351005 0x5430683d31552 0x1ac57f83c5072e) (w 0x19e46e88cb50fae 0x19ac25c837709fe 0x141c413846f0cde 0x1fbc61e82d487a7))))))) (q (q (q (q (q (q (w 0xa7415883a707a6 0x19ac1bb876f012a 0x1bbc28388270cde 0x265417e80c702b2) (w 0x1c5c1cb8296818f 0x212c236837115fe 0x12e44118a8d1832 0x22442f287fb01ea)) (q (w 0x1c520acc0c1018e 0x22440ac87fb0a0e 0x1ab2063c0c70182 0x1fdc0acc0c11036) (w 0x125c6ca42b18182 0x1c0c1198bf085ab 0xbf619c87770eaa 0xe9e4bd849712e1))) (q (q (w 0x333408280f51165 0xb544b841cf839e 0xf4e30d82d592f6 0xcfc1fdcc7110b9) (w 0x31c443682d489ef 0x16a40e784f707f6 0x73e15884bb018e 0x1b7432484970b61)) (q (w 0x186c19f8d950db2 0x12ec0e785a91146 0xe9c66641cf8562 0x1fe41738803067e) (w 0x15043cf886285ab 0xcfc401869b0dde 0x3232173c5070cf2 0x2d4c1aa82390052)))) (q (q (q (w 0x24042fc83151896 0xe9e283867919ea 0x2b341d383d31005 0x73c3fc82d505ce) (w 0xac406381e70aa2 0xb5607483fe839f 0xcca0e7cc7f039d 0x12543fb82e78bc6)) (q (w 0xcce06381cf0182 0x31c0e7849505cd 0x269c65f8d2085cf 0x178c41384ff0cde) (w 0x141c33c84b906ee 0x73c063833305ce 0x73e37783a2818f 0x31c3fd88230d59))) (q (q (w 0x199c3388bd0818f 0xcce355875c85cf 0x566063815902ad 0x3040ac82211131) (w 0x5660ac8b59193e 0x55c06081cf0061 0x2ff2018c159018e 0x30633786650bc2)) (q (w 0x56401880fb0dd5 0x1b3455382de839f 0x212c0ef83288443 0xca620586cc83bf) (w 0x11b41b881df0441 0x199433586730cde 0x141c33c8a8d1832 0x61c5ab41df8972))))) (q (q (q (q (w 0xc4063810103be 0x1d2a0e7c159039e 0xdc442581891502 0x1994335866f0182) (w 0x178433c8a8d1832 0xc40e781010972 0x2f92018c159018e 0x2fc45c40c180c6)) (q (w 0x73e1c1859e82b3 0x77e1c1895b14ed 0x1320e7c1b9039d 0x55c10281fb0d7a) (w 0x15e433c83770b2e 0xc406385dd030a 0x2bfc1ce83c2809b 0x209c27f80ef06c2))) (q (q (w 0xac428384b9037e 0x614307804d0372 0xddc2ee81870b2e 0x31c0188579068e) (w 0xcfc42440318cf2 0x1d4418b82c6809b 0x75c6cf8749033e 0x2b341768109125e)) (q (w 0x1462063c2af135a 0x12cc250418589b2 0x17842e041bf8a72 0x1dc04141d78732) (w 0x7ee27686b48107 0x2872102cc0110ad 0x1974250422182f2 0xe8e0e28e0a8563)))) (q (q (q (w 0x19021d3c5f91801 0x30021e9c5fb0bae 0x198c4cb43fb8d1a 0x13ec2b543ff8cae) (w 0x13fe140834a89ef 0x16a60c5818d0ce9 0x17b64268095109d 0x17f601880950f7d)) (q (w 0x1b622ffc3930941 0x12cc2ff469d841a 0x14dc60345ff8a6e 0x25468446bd8966) (w 0x19bc2e246eb972e 0x3592385c6890942 0x195c15847158d0e 0x1c5e08981308563))) (q (q (w 0x2af20dfc687037d 0x188436e472b8cc2 0x14042d647498a4a 0x18ac1cf8d148b5b) (w 0x180c2fd8da8873f 0xc8418c8d988e97 0x2cdc58d87548e9b 0x1a1c29c83e68e9f)) (q (w 0x1b3434d86f287cf 0x1f43ea47958d96 0xdf428284888f3f 0x20b61918d248f6f) (w 0x138c18a85f90d6d 0x77c53782d70b3e 0x77e34081b90706 0x1282425c4e707b5)))))) (q (q (q (q (q (w 0x1282431c6670ce6 0x1f0a433c35f06c2 0x229e19b833f07ce 0x318c33a84710a31) (w 0x1ad43e1868b0d0e 0x1f04271836311ce 0x10242a983150662 0x347c19887c09187)) (q (w 0xc5446187e90f7e 0x2c8a461c3650f8a 0x1ed421848d986e6 0x110c55d44318eb6) (w 0x1a4434787928f6b 0x19341d3859a91f7 0xc7c16682c9031e 0x2540188872874f))) (q (q (w 0x19bc4c382cc9203 0x17e44088a2501b2 0x19f435a86b309c6 0x6342e0493586ee) (w 0x205c34483990312 0x15242a18a409297 0x213c01885ec92af 0x2d1c11e81ec8bdb)) (q (w 0x624538495b8326 0xc7c1aa495d831a 0x252434082de92f3 0x62c18a831f1016) (w 0x5c00687bf030e 0x328441749878026 0x266e63187c2932b 0x1c5247fc8ff0a55)))) (q (q (q (w 0xcfc6ca47158a72 0xf4a4d8c105133b 0x1ee43d789b7853a 0x3400b85dd0bc2) (w 0x33c440349d18026 0x18fc1b2829d0876 0x1ee42fd86a90c82 0x1efc4c384bd068e)) (q (w 0x5c4e8894b0056 0x27460c38013001a 0x5c3df83471809 0x27440c38013001a) (w 0xa1c4bc87d693d3 0x2044b1821705e6 0x4c006801717b6 0x27442e38189030e))) (q (q (w 0x1c3c40d49f59046 0x36468e874b1772 0xb242f38105020e 0x127424c831f055e) (w 0xe1c14382ab0fae 0x258c2e0821705e6 0x2f6c34281e70102 0x117c4fa833f0f86)) (q (w 0x27442e3894b13d2 0x6340c48187044e 0x3400b88290456 0x24ca113c8230026) (w 0xcfc3e182ab92fe 0x4c00b800d0f8a 0x3415587c48e1f 0x5c2fe8013002e))))) (q (q (q (q (w 0x3652155c013001a 0x18dc21a84a3020a 0xe6438782ab1066 0x20bc2fe87c5096e) (w 0x5c1158619044e 0x89e4118013001a 0x2c42155c39912b9 0x177401587b9130e)) (q (w 0x4c2fe882f0b8e 0x1ee221ac00d002e 0x261c1a3874b949e 0x208c0c3802b0f7e) (w 0x4c2fe882f0d1a 0x1f5a499c00d002e 0x85c179828711b6 0x6240c3808112c6))) (q (q (w 0x5c00985fd105e 0x2fcc4a148db801a 0x204c1b283af1a26 0x176440f8347118e) (w 0x16f449988db0f5e 0x6340c48187086a 0x5c00982ab102e 0xebe1c38823001a)) (q (w 0x206a21ac5c71265 0x16fa46dc4bf0e72 0xcfc21a88db075e 0x208c15588170312) (w 0x122c27186b6875f 0x17ec4058181086b 0x1ebc3df89871536 0xeb41da802b0f72)))) (q (q (q (w 0x17142e385dd0bc2 0xebc3e186850b7a 0xaac40b85fd105e 0x6340c48823044e) (w 0x626009800d002e 0xb2432689350e95 0x5c06c80fb0fae 0x1d2a113c013001a)) (q (w 0x5c35a84e31022 0x3432155c013001a 0x6c095829b00b6 0x73417781051306) (w 0x62c67b82f30f5e 0x5c0098189030e 0x1ada00dc4bd001a 0x1ee42fd8c1f1282))) (q (q (w 0x193400d87d718da 0x261c25e82270556 0x61c2e3802b0f7e 0x3400b85fd105e) (w 0x2a5c3eb42278026 0x1ebc35a864d0036 0x227c245808109c6 0x11e44c384bd092a)) (q (w 0x6340c3898d0f72 0x17f441781890b46 0x6e00680170026 0x6c1b285fb16a5) (w 0x61c4c687b91b06 0x20bc0c485a3031a 0x4c00680170bfa 0x30bc409401b844e))))))))) (q (q (q (q (q (q (q (q (w 0x227a00dc1890036 0x201c0408963024a 0xac4a185d306ca 0x36424a85a30026) (w 0x60443487d68557 0x6c06c82ab130e 0x17f44178189044e 0x1fac009800d002e)) (q (w 0xd942c384348037 0x1c5fa877c844f 0x15fc26380c308d2 0x266a003c5751052) (w 0x1aa4303800711ce 0xabc4cc819f044e 0x172c4c387bf0962 0x4c00b800d0f8a))) (q (q (w 0x26544c3886901b2 0x343e287bf0312 0x2652003c013002e 0xaae2fc868b1802) (w 0x20cc65083fb105d 0x17e415585a90d0e 0x167c40f867d08d6 0x1c40f867d06ee)) (q (w 0x1f143df818d030e 0x1e009800d002e 0xb7c46185091035 0x60434087e91406) (w 0x11ac25880071016 0x1f140c3818b0f7e 0x1e009800d002e 0x9c1778b431b95)))) (q (q (q (w 0x347c240864d0c92 0x60627689e30d6a 0x33441c6833906a9 0x10ec2fd89c7053a) (w 0x1acc35a84e30ad2 0x1c3a0c6c5d31052 0x192417585b5070e 0x73429c818d0c9a)) (q (w 0x343e284b50ba6 0x24e20c6c013002e 0x13c41448291056a 0x26144908423098a) (w 0xcfc64288e71986 0x60440d818d1066 0x174c0e68331105e 0xb7418a82f30f5e))) (q (q (w 0x20a40c3818b05be 0x1fac00d80070312 0x5c009800d1016 0x61e079880a8303) (w 0x12dc0e988e50f85 0x20bc009800d002e 0x60432e867b0312 0x3400b87c5030e)) (q (w 0x1fac405801b0026 0x61e306859e8303 0x62e2a1854907d9 0x2ada0c6c31f187d) (w 0x1a1c34d82ab8a9a 0x168c4df87c312fe 0x4c00b800d0f8a 0xc7c4178def039a))))) (q (q (q (q (w 0x3724052438d8312 0x1f0c4bf854d02ee 0x8ac43480d9137e 0x4c00b800d0f8a) (w 0xe346f781cd07ba 0x4c00681890f5e 0x143465540a5802e 0x1ea4599836e871b)) (q (w 0xa4272876d0eb6 0x33bc18f8317063a 0x2fbc43484830902 0x3641c6881b122e) (w 0x20a4471845d0bee 0xeb636883ef055e 0x145c366860d1a01 0x36c06e8400875f))) (q (q (w 0x12dc1d643b5855e 0x44c05280070312 0x604118834b0a9a 0x5c00d87c50456) (w 0x8c63f58013001a 0x1a4c2d8841d1271 0x233c30d89710c92 0x2b5a1d6c829067e)) (q (w 0xeb43e186870d36 0xc5c18e882f0c6a 0x168c1158869063e 0x173c5f783ef07ba) (w 0x5c009800d055e 0x1f144bf85f68457 0xeb60098017001a 0xfee4d681d50769)))) (q (q (q (w 0x8ac06c83ad0149 0x6c3e281810462 0x3400b87eb0312 0x10dc46640a58026) (w 0x338a115c6870866 0x62c34383ed096e 0x8c411581768463 0xcdc19f87c30316)) (q (w 0x62e009800d002e 0x62c00383fb10d1 0x1f140c080a512fe 0x3400b81890036) (w 0xbd2115c7eb0026 0xfb2118c12d0bee 0x37c425143ad934a 0x143c1d685371442))) (q (q (w 0x4c00684b5114e 0x36c11443ed802e 0xc7c1d6882e8453 0x1f1405281810456) (w 0x4c00680170036 0xc5a489d4875b 0x26b40ea827f076a 0x1d0467787051bd6)) (q (w 0x20a43ad8ce90eaa 0xabc5f783ad082a 0x20bc1f6881b0312 0x8ac18b831d063e) (w 0x1c3e280a50302 0x3400b87eb0036 0x25fc0c540078026 0x6c3e280a5000e)))))) (q (q (q (q (q (w 0x1fac009800d002e 0x362318480800f 0x16c2009c5051491 0x111200dc5b317d6) (w 0x296551836509c6 0x27720c0c4e7178d 0x13e42b5418989da 0x8ae0f382f88317)) (q (w 0x1a3419f89c91985 0x25a21d6c31f05f3 0x34841f6c4b50226 0xf7c1f1835f07d2) (w 0x12dc25343fb800e 0x1006003836106be 0x11fc01383b51b95 0x19243258b430902))) (q (q (w 0x25c44678d950aae 0x24843e08ca10f7e 0x1f1c3e185cf0c36 0x25fc20086890d0e) (w 0xfa41fd8dad1a42 0x125400383df07c6 0x100619f87c287f7 0x12dc69044338d0e)) (q (w 0x100620083fa886b 0x11a64bf854d0955 0x10cc20084951a42 0xf8c1af83e907f6) (w 0xfee003836107be 0x1ac2200c97f0955 0x17043e344838c02 0xd7c1b185c70b9e)))) (q (q (q (w 0xd7c23444c7800e 0x1c343849506c2 0xf7c21a44698f92 0x10d600383e907c6) (w 0x41423488d50f85 0x1c1b0835f094e 0x1f1a2bfc51b086a 0x15fc2c3c68912e2)) (q (w 0x15fe23487c30a36 0xd7c21a85870941 0x11a43e1800706c2 0x2a946d645878afe) (w 0x128c49c87bf096a 0x41420e8ca10532 0x2fbc17685b106b2 0x2e143268649099a))) (q (q (w 0x186c49087c1119e 0xfec1af87ad0b9e 0xfa41f183df1a42 0x1f0c2c3857f000e) (w 0xd7c20043fb88d2 0x1f1a200c49506c2 0x15fc200868907f6 0xfa41f183df1a42)) (q (w 0x10d425343fb800e 0x34841fd843312fe 0xf7c1f1835f07d2 0xfee24a800706c2) (w 0x17042dd827d0c6d 0x10ce3468a048803 0x2dd21dbc5d1076d 0x10d62e385d5132e))))) (q (q (q (q (w 0x175421a867f16e9 0x15fe045815088d3 0x161e3df84df18d5 0xa5455180d914a9) (w 0x161c3dc85fb032e 0xd742ed802b0f7e 0xf8c1fd8b9706c2 0x12f400383e907be)) (q (w 0xac3df85fd0f82 0xf8c1fd8b970bb6 0x1f2400383e907be 0x178c2fe8996852b) (w 0x2eca2c3c3630cfa 0x16a650b8323033a 0x293a2d9c4bd0f91 0x1f0406c831f13ae))) (q (q (w 0x16cc244848b0cf2 0xd841ae85870f72 0xf8c1f483fb172e 0xa543d7800707be) (w 0x16ee2fd8cfe8b0f 0x19f433c87b90f82 0x1f222c3c58709c6 0xd841ae848f01ea)) (q (w 0x161e2d980070b0e 0x356c28c81f70dc1 0x22bc69080d9097e 0x34fc1778d73020a) (w 0xac26381c3055e 0xd7c1ae8b7507fe 0x1efc22f82950f5e 0xfec2c386eb172e)))) (q (q (q (w 0x1c1f183df07d2 0xac341843483ef 0x1efc5cb835d06c6 0xf7c1f483fb0dd6) (w 0x7dc2bd800707c6 0xaa0fbc5870582 0xfec5cb81f70b8e 0x1c1ef83e307d2)) (q (w 0x1f220fbc5870f7e 0xac2e383c90102 0xfec5cb835f06ba 0x1c1ef83e307d2) (w 0x161c3df82950f5e 0x16cc3df41f783ee 0x7dc3eb84690056 0x2e5c2fe836306ba))) (q (q (w 0xf7c1f183e907f6 0x1e443804295800e 0xa435581a10e7a 0xa54080848e87ff) (w 0x11a401587bf0d02 0xd841ae83630bfa 0xf8c1f483fb172e 0x7dc3eb800707be)) (q (w 0xa5625d8b8e83ef 0x322a1b1c5371915 0x1bbc27b44358a62 0x131e6a1899688d3) (w 0xbc1e344f78786 0x165c12984070376 0x188448a4587932e 0x231c2e045b38336))))))) (q (q (q (q (q (q (w 0x1ddc1ac45d18af2 0x19a420483288bfb 0x3dc3e243298cb6 0x18c3e2468381ce) (w 0x1d43e246e180de 0x19c268470f80d2 0x1df65058a968e97 0x2543d6c4ed1169)) (q (w 0x1f1e27785628f7f 0x351a01bc03b006d 0xb5409647c9853a 0x4ca16ac8e10262) (w 0xb5616a80f9005e 0x1f0a3f4c64d149d 0x334a3f5c1170232 0x25144cf4823855e))) (q (q (w 0x40442e48299146 0x21fc6aa818f102a 0x229e5878bd0902b 0x230e2898501001d) (w 0x1a5201bc509006d 0x26844b0469585e6 0x11ac0c789131156 0xec3f583651146)) (q (w 0xa0e14186368077 0x21fc40a84af0075 0x1fae3408bd68077 0x19e4466cd4b1169) (w 0x233e245848f09c6 0x122427185151199 0x289a466c46b031e 0x22d42fd88cf01b2)))) (q (q (q (w 0x2334340867910ba 0xec4a2846b031e 0x12bc43f88151146 0x8f41ad403b90fe) (w 0x11bc3f54815848a 0x226425d82d48fd7 0x233603587c285ab 0x2332467c13902a5)) (q (w 0xa6c0f98b350f46 0x204466c05b1092 0x63c017807d0fce 0x12f4470812a91b7) (w 0x208c42e491381ea 0x22d40c78933835a 0x21fc01d888d0062 0xbcc4708128926b))) (q (q (w 0xc445a882310ba 0x22340c789351283 0xec40188db01ea 0x21bc3f3493590fe) (w 0xd6c1108235050e 0x56c1848315049e 0x1f9a4a5c83302a6 0x28c49c80b502da)) (q (w 0x1df24aec8b104ba 0x6dc42e88a3063e 0x1e1c42e49638366 0x4ec0a88315064e) (w 0x10ec4ae8963046a 0x158c57a851d0a42 0x14042af8b371636 0x20cc4a584e30a26))))) (q (q (q (q (w 0xcc01888b5031e 0x226425d80369067 0x24d442489131066 0x223440180f511b6) (w 0x20a201bc87f0076 0x93c19a82d303be 0x54c0ad8309062a 0xcc07a88b5031e)) (q (w 0x362c28e879283bf 0x10ec0f6855d1bb2 0x2745a280b5053a 0x2bd40bc84150fce) (w 0x144c2808b1b1132 0xcc0ef84e30a12 0x22d4424818f005e 0x223448980338062))) (q (q (w 0x233403e87e683bf 0x200c0c7803303be 0xdc43f803b111a 0x54c50c815a8067) (w 0x63c499894083bf 0xb4e07a8031116a 0x1ec3f3817905a9 0xdc01982d30412)) (q (w 0x200c01d888d10fe 0x200c07a887e8067 0x7ac670812a806f 0x14c4671403b80b6) (w 0x826280848c83d7 0x1a62169c6491921 0x3d414a42d58706 0xf041388c88852b)))) (q (q (q (w 0x3902184c097085e 0x3bc24643c18a12 0x158a217c68108de 0x129a414c4ed171a) (w 0x1e7c3f74833821e 0x2a541c9800e919b 0x1f5c4f6802c91b7 0x371c344812303ae)) (q (w 0x86c33b85791842 0xb62e38903182e 0x134c21484051481 0x75e078812a8247) (w 0x283a489c6211259 0x249603b844f124a 0x28c2499c5031481 0x1dd43ab8baf0d26))) (q (q (w 0xcfc4b847578ee6 0x46408b88668eeb 0x155c1ac486797c2 0x29642b649358dba) (w 0x252e69383609283 0xe1c1cc897b10a9 0x258e15a83a292bb 0x6a4b4c0290e05)) (q (w 0x19ac373401b8eae 0x25ee2a6885c8eaf 0x29024c3c2bd01ad 0xf0a3dbc67d0f6e) (w 0x86c59483990246 0x240c2e383770306 0x12460768490932b 0x12224cac4af1329)))))) (q (q (q (q (q (w 0x255c47144898a26 0x213c015884c91c7 0x1fbc25b82069337 0x24cc21385ed0246) (w 0x70445e4933880a 0x207410d41c18932 0x10ec0ff884f0226 0x13543f7885109c6)) (q (w 0x268649984050a32 0x12dc5fb83990435 0x24cc20285190fde 0x166a4e4c9a110ba) (w 0x3641b28151199e 0x120423f808b0356 0x2ddc3718281135e 0x86c48186850dea))) (q (q (w 0x213c22f845b182e 0x13644d0885d1392 0x202c28c83e509ae 0x24cc202812309c6) (w 0x1d0a26bc84d0b8e 0x135e26b8405089a 0x1d0e2268a371481 0xddc33e8579132d)) (q (w 0x86c4d0c5c71206 0x135e499840509ae 0x214a4e4c86d1241 0x26f42fc85970bf6) (w 0x338c42e86570cc6 0x135408984b711c6 0x202c46d83a90762 0x216c202812309c6)))) (q (q (q (w 0x48c25b82071266 0x113c52041238fde 0x10ec4d187d50b5a 0x213c015884d080a) (w 0xec627184d70246 0xec426ac50910a1 0x48c427802b109a 0x7fc26a43b189ae)) (q (w 0xac42683b110ba 0x10ec26b8123109e 0x17ec6ec412389c6 0x13564a487ee8763) (w 0x2fc226bc5ad1099 0x152c52049339686 0x45c3eb49a38a8a 0xb601685ec93a3))) (q (q (w 0x21b24eecab30b31 0x7da4f1c61916d2 0x2f4c2518067022e 0x12024f4c5ed0796) (w 0x7da4f6c47f164e 0x15406782e71842 0x29042388bc30cea 0x17742e0862b134e)) (q (w 0x19dc1cc8b690af2 0x33e34d85ed0d0e 0x17b4173c4b70fdd 0x336c46d84a293eb) (w 0x1fbc2a689a50226 0x19dc4058b710faa 0x1c54428869b13ea 0x17b430c89e310ba))))) (q (q (q (q (w 0x1b3c28849fb805a 0x27d42f6846b0306 0x140c66d8a408307 0x1a6c33b8b710faa) (w 0x27d42f686cf005a 0x16c432882ec8a23 0x12840828337070e 0x336c4ab88e30dda)) (q (w 0x17b434389fb13ea 0x1a6c33b8b710faa 0x238e01680cf10aa 0x255c52088db1511) (w 0x19dc5b887d51016 0x238c238802d0d36 0x2dc43ea8cdb0bda 0x238e016869b0cee))) (q (q (w 0x252a4feccdb0fa9 0x255c46d83c500e6 0x11cc23f836513fa 0x48c281851108ba) (w 0x27d42f6880b09c6 0x19dc5b887d5109a 0x1ce01681830d36 0x1a6c33b8b711199)) (q (w 0x9dc05c4183805a 0x27d41e283930c6a 0x1a6c33b8b710faa 0x33c4718d39005a) (w 0x27aa067c5ed0306 0x1cc40588db08e2 0x164c3ca41838bda 0x18c406789e910f6)))) (q (q (q (w 0x60c5fb8a41089e 0x17b44fa880b12ae 0x19dc5b887d50aa6 0x1cc471802d0d36) (w 0x19dc5b887d519b6 0x2eea039c02d0d36 0x1c541f386ef0502 0x17b4405807310a2)) (q (w 0x177413e85c080e7 0x18dc34483990af2 0x26c425140cf8c66 0x144619f86dc8307) (w 0xe6442a833f148d 0x144428d8183070e 0x27d44fd807310ba 0x17b2039c02d0bda))) (q (q (w 0x146c2f682e70306 0x1cc42985ed12ba 0xd9c01a41838a22 0x17844268589106a) (w 0x16fc5bc8d0708f6 0x70c08286490d26 0x27c446a8b611252 0x188c30c885310ae)) (q (w 0x60c43683990c42 0x1cc016833f0bda 0xe6417384a2805b 0x146c2f6818310da) (w 0xb9c3854073805a 0x1cc08282f10386 0x186419f802d0a36 0x17b40c1886d0732)))))))) (q (q (q (q (q (q (w 0x17b408987ee805b 0x60e03b8c2480e7 0x128c239839b1c52 0x12dc343880b094a) (w 0xb442e80730bda 0xb44bd40738fde 0x128a016c5ed00e6 0x2742039c1131346)) (q (w 0x1342173c4a3124e 0x48c2b5447b80c6 0x14744f644d18ade 0x11bc248451188be) (w 0x1222248c67d06ee 0x128c32b89a306e2 0x11ac257839b094e 0x3e454744898232))) (q (q (w 0x1cc32b8c808b27 0x15d42da83871066 0x1e8c07481cd10a6 0x207441a87d710aa) (w 0x11ac244808100ee 0x1ce4ca81130962 0x11e42dac9490255 0x1ce258811300e6)) (q (w 0x18ea319c6890949 0x144c4d1463581fe 0x18ee2828a408c6f 0x2b22466c11913a1) (w 0x9ac4d141418282 0x136453546378c6e 0xb9c46688db094a 0x202c24483790fae)))) (q (q (q (w 0x2332173c63708d6 0x123432b84a506f2 0xb9e31b846b05ce 0xbb417882b512c9) (w 0x321428f8d191242 0x9143038c850a4a 0x214c47389bd020a 0x19f427184a510b6)) (q (w 0x123c24586570cf2 0x11ac42b885105ce 0xfa2173c5090c6e 0x236c1bc84e1019a) (w 0xac42528c8b08d6 0x123424586570cb2 0x18dc235880b05ce 0x122c1bf88cc85cf))) (q (q (w 0x320431b8657094a 0xb9c289846b05ce 0xb9c244863485cf 0xfa60d4803c85cf) (w 0x8d2244c5011311 0x25c04d87d707d2 0x277c05d80b30806 0x23440581530276)) (q (w 0x2de04b80b687d3 0x2f72173c4af05cd 0xa044c8448f8d42 0x18de34d86e715f6) (w 0x18ea466c02d10b5 0xcfc415463b89f2 0xcfc30d869c91c7 0x271c326882c8d3b))))) (q (q (q (q (w 0x1d2e22a874a9297 0xdb24abcd4d0825 0x22420940238046 0x95c16f408986fe) (w 0xdfe33f81b50b32 0xd762ce89ef06b9 0x19fc1ae81b903ed 0x104e23889c086bb)) (q (w 0x6e40078381030d 0x3f401e41878cfe 0x257607e81f68703 0x25724b2c3151585) (w 0x25441d495d81d6 0x13a4260497b9072 0x2c341aa44c188c2 0x262618f868d1802))) (q (q (w 0x3e607480f907c5 0xf8e27c8505038d 0x293c3118b410e99 0x20a1d8c68d0762) (w 0xfd449c4083897a 0xd6c1ab86b704c2 0x2802130cb371636 0x212020c0430082)) (q (w 0x2612042c3910586 0x44436242c38c9a 0xb6c15d81f68d8b 0x264616b867f0372) (w 0x1aca4cac4730fad 0x1ace1908355047a 0x268e45d826d1229 0x2cc24d8c13b02e9)))) (q (q (q (w 0x177c20f49c18b9e 0x9562a08254883f 0x18d2234c53308d1 0xaf40a046358202) (w 0x274625f8c088283 0x73a4d3c677134d 0x11c421a41cf8cfe 0x20ce2398832886b)) (q (w 0xb52218c5e90861 0x1a2443342d581fe 0x1d0e229874290cf 0xee2042c0490109) (w 0x1a6c1d743b9800e 0x17362e6895a875f 0x1d3a118c4b70461 0x2c54130474f962a))) (q (q (w 0x256e661888c84c3 0x27a604084bf0795 0x211a4f6c11103ed 0x4346f949f58bb6) (w 0x173c45449fb83ee 0x280604a880093fb 0x37a501ce3b074d 0x33046f2871b000a)) (q (w 0xd9423f84f109d2 0x22f41c3841d09ee 0x171c22f80951a26 0x9c6db40df8056) (w 0x78e58b8dcb03c6 0x2d121fcc3f9186d 0x78c28d8541190a 0x414084842103ee)))))) (q (q (q (q (w 0x308c22f80d901be 0x12fc04a89f50b9e 0x15e4576867f162e 0x27045918c170b8e) (w 0x146c47e40df8056 0x265c27b838d070e 0x19fc06f894306ca 0x15e404a85c7182e)) (q (w 0x2c5c25f8b231382 0x171c50140df8056 0x17e466b41e38056 0xd9423e8cff0f0e) (w 0x93c0ad44e9863e 0x77a128c25103be 0x77a27bc17f1b76 0x229c095440d881a))) (q (q (w 0x7da1ddc3bb0752 0x317443085330032 0xeec2b885690de2 0x166446c837b0cae) (w 0x138c12884f70b36 0x78c06c84e908fe 0x2c5c25f80df0582 0x2c8c4e089f50af2)) (q (w 0x25401585c708be 0x19643cb89ec81bf 0x3742f388f484a3 0xac10d83bb81b6) (w 0x310a299c8bd08be 0x94603081ab04a2 0x14cc12883bb1205 0x113422c84f7081a)))) (q (w 0x27a44a684e3098a 0xe1c28d894308fe 0x48468988bd06ca 0x154c50d88b3020a) (w 0x25401585c708be 0x37c13d8081097e 0x4a3 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,163),(5,1040455223477985427),(6,50583239294995),(7,119860593524869),(9,1153045214162231501),(10,119860593524871),(12,119860593524883),(13,21103725760616665366375855196484517964),(15,468400752277233669),(17,1459212463857246217),(21,6980034645),(22,16980017204),(24,16980287575),(25,139649050722388),(26,2150185509078721687464053985058853),(27,139647976980564),(28,70126110225840184721842312),(29,65287639629436765950222345),(32,47830232276999),(38,139649251532840),(41,76775866388575340004229286),(48,1135033011521355909),(57,968391029953863732),(65,959367885968556165),(66,3763487110844574400551),(68,71334740884036637108084869),(73,990904630581239956),(74,16979255381),(82,527408702760344721041486553124),(85,364824557313466377),(86,623991905946860888497117528197),(91,936845489248239751),(96,792717656788664455),(98,846771848037433477),(99,262474119663534941467897610280),(100,65288783471741155243245620),(101,69827377856572),(103,1144045712361316558),(105,619044377583625476291826188443),(106,117661972979867),(111,123706333126741),(124,7859245309593845407878),(129,7859209291242790887558),(144,70124929494575440114409554),(145,121510062096436),(159,1126021967399051411),(160,118210050556051),(161,959364587232329875),(162,14315123785353289572356),(171,1139537711398584407),(172,378315014492176388),(174,65894242622850079749456006),(179,118207768854673),(181,6612323053149434420283905973493782),(182,563003284902903825),(190,2150150837085292667578302660231172),(191,16913375373),(192,68726725288027),(193,950348592085876873),(194,9298167940976408625307),(195,76473007717344430653874309),(196,563009333559468052),(197,9445746397715938083029),(198,572025878663045173),(205,57180980633648),(208,10773132750418941878276),(209,10773348923201055662084),(210,10773348927599370608644),(221,810742502202318980),(222,34088887427113),(223,1148541614467727558),(224,28412966877263664001744917),(227,981897982156013608),(228,8523368653935823323305),(231,8707894651364685815941),(233,8523849831),(235,972861642218995845),(239,9298149904035225960588),(240,95668787273862),(241,8449171783546856448020),(242,126455716831366),(245,9076811514592278274198),(247,262472306053458110236139708460),(250,222108462841888),(251,9798992004),(253,563017030140862524),(254,311994441502579288907440308268),(255,572010485164728400),(256,1076480171736342663),(257,385056),(258,810716660591591531),(259,999917878962077849),(260,9002997515050207035540),(262,554003234286264358),(264,122604069830694),(269,126455917649972),(271,810732055700734004),(272,53330340814865),(273,1806001728584532012),(275,534854477731978009061391564837),(276,1787975784867209222),(277,12416385065),(279,3468379745757710950404),(280,968372886200041620),(281,218258896773124),(282,102266259734690),(285,936844939492425864),(287,69825901322327),(288,9335043388884110295188),(291,1148517422460141730),(294,5132068671379934140420398895186082),(296,1013394038730711125),(298,140202699489376),(304,37782326469235226186317856),(305,57181517258799),(307,3355828239),(309,990910679573176468),(317,123707206213785),(319,1252047979570151442),(321,139654017433743),(325,9408979013656687059092),(329,10134478901),(330,123709353918617),(331,1035947774888738918),(335,486445940870553617),(339,1319612968828518444),(340,468412297619251205),(341,77078245480481431263625366),(344,1103503968993730758),(351,990895282383364229),(353,8523833382),(360,125358620975204),(361,4612240018362937671741),(362,8449568142649289932933),(363,846777897163456660),(368,101167217877125),(369,55617266090229096470249509),(371,968391029953650740),(379,11275468849),(380,8523849788),(382,2150190459931630944851782898171908),(383,572010484829167638),(384,140204712927385),(388,5152286701149666038388835004514439),(390,1144036362820960398),(392,1139511872942538905),(393,1031441426750316692),(402,9335043388883439091857),(404,1139535514053419196),(405,999912929481638033),(407,9445872477612233072813),(409,2515281265576933626857288125284398),(413,1044953874766004359),(419,127008962683044),(430,574473397570477072627467960454),(431,896305396087570564),(432,950348591616016516),(433,74357239914028594649227399),(436,828746454142197769),(446,1031444175731146949),(447,70126147164347284642439316),(448,7231938918596048126085),(450,1026937276964839556),(453,12012994598),(454,123709958062285),(463,9408884439714182652111),(465,32038674240281149647765508),(467,8560320682276428357652),(470,8523849781),(471,9408979022451773505684),(472,2576175538225186161389504677208105),(474,3173222820734786772998),(475,69825901346857),(476,1153061707238965398),(478,1071983719807049873),(479,1040457421158785193),(480,123709958037712),(489,563010433339228201),(490,468396903785209861),(491,9372085527155850346583),(492,12819161110),(493,1837526928123871308),(495,923326993851793540),(496,1783483730783223852),(497,8302030245798761267240),(499,1148557008301646014),(500,4462637722627372047949349545639988),(501,279256165802909733),(502,123709488152729),(504,57179973722149),(508,4021840605965778468868),(509,118207298977924),(511,144297005627761395100104789517003166908453),(512,76775866388575340004491462),(518,76170444090422164391624848),(520,9297920205609078169724),(521,76473634987712128990503090),(527,1040457422299537541),(528,1013394038865428615),(530,1135026966690889852),(534,55529364168745),(535,990910679572979859),(536,37480722248663321169739820),(537,69827377799260),(538,9076811514592278274183),(543,436900846203306001),(546,120960574849177),(564,1148557008301678808),(571,1148557008570163388),(573,936832844864520327),(577,68727664771149),(580,120410818642060),(581,990910679573102740),(583,77380661402825826122817742),(584,125908847075475),(585,9261364524272049627284),(591,51682885386247),(593,999917878962077846),(596,140202229817479),(598,123709488275664),(608,563001636575420442),(611,76171329691790631067328708),(612,113811265822856),(613,52232909922324),(615,155037515333659),(616,9445746397715736461364),(618,98966046408756),(619,1148538313583001652),(622,3468379745205874638852),(623,84122639843412),(628,70126146709430938404036629),(633,32040076413534074370113612),(634,8412404431376664789092),(635,1135037412990681236),(639,139654017310906),(648,2150183035314890562401150941380684),(662,6789217066326187851929),(663,38085074455495893823635532),(680,57181517570055),(690,8523409190179820552345),(699,6789217052029918945372),(702,29140078297108),(703,846771848037433489),(707,41875631349641538574462892408747393189),(711,32040076400016677880995856),(713,73752444949314401802985605),(714,139102516609205),(717,1062977070777794724),(720,34088216289321),(722,4095650118955552137298),(724,68726255165485),(725,55616823449457563089223712),(726,17114554581),(729,572025879132758064),(730,7969682573058013560884),(733,68726255484981),(735,1071984270166769830),(737,1031423831812808851),(742,463926289976598566),(744,70126220964843725419495588),(755,47834259169287),(758,139102583685172),(760,56628405936150),(761,626473226745130290490632544289),(762,572025877991931983),(763,968366838886088852),(766,1819512526795538464),(767,1108009217821393103),(772,32989308690452),(773,47832111587335),(778,8523161632),(779,138554371571884),(788,13503584176538181550126),(793,8523395679932775022742),(794,117107988676660),(795,633902378470275654318923940002),(796,572025879468318782),(797,8302030245798761365556),(833,7896021699202881994838),(842,7932915196146662686868),(843,8523849773),(844,7231862348606625349765),(846,69825968529446),(852,4612172464368527114300),(853,468429893160902701),(854,139102516428953),(857,68727664525357),(860,120960574783635),(861,1842030525804879918),(862,140752589611215),(863,68010121088617062100770900),(864,68726725238869),(866,828746454008995975),(869,1153060608667254972),(871,1148536666665402575),(873,69827176153135),(880,7895895594564756512854),(884,1153061708313116862),(885,9335034403677772824780),(891,213856219611140),(892,572010484829167686),(893,216055242866692),(894,218254266122244),(895,262472608211103519599451611182),(896,1751958533056086060),(897,222652312633348),(898,3318039),(899,224851335888900),(900,959366236499771539),(901,71939609662750368669941926),(902,15436284009),(903,7895967656007152246870),(904,3318025),(905,3350793),(906,1148557009174143191),(907,972895729361297544),(910,69827176136751),(911,3318037),(912,572024230133956655),(914,972861642219069573),(915,572016533283668015),(916,3350807),(917,1130522268155822230),(919,3318043),(920,1013431976714248337),(924,8560329651540653170750),(925,3318049),(927,16912310364),(928,3252517),(929,8523409190181498421300),(931,77380661294670157846200361),(932,69825498570814),(933,112709673779335),(934,314474552821487180410968842286),(935,1783494178089844768),(936,1769972931565568044),(937,1751958535203831884),(938,1783483730447679532),(939,9445881518899100016830),(940,1819512527466643500),(941,1842030525603495980),(942,37480611392548597437677612),(943,1153061709319823535),(944,30830818516475327010717700),(945,68725584339004),(947,6308945939),(948,3252549),(949,32040297805993104481304652),(950,3318085),(951,1031448024491663508),(952,544758907138607916221928480809),(954,8523669598),(955,222108462866476),(956,3318087),(958,4612140932571314167849),(959,1824016129241759820),(960,1783483732595425356),(961,218259904036963),(962,224307217989731),(965,1044962115666583639),(966,222108194734179),(967,9002839869819178000537),(968,57181517660207),(969,4612176960270029504558),(970,9335151509363517784252),(971,9224371956932157210771),(972,123709890871443),(973,59380607868976),(974,37782953708079374922121269),(975,810732054760554512),(976,3318111),(977,125908376821907),(979,68727664844845),(980,15053110685878018850874),(981,10773389486384832880644),(982,9372080965826292457557),(983,756685010740740136),(985,37480722248671019093557292),(986,495453140394188877),(987,4645228938148338070026940874915892),(988,1026900988382969956),(991,9371513496330056687701),(992,1134987379439861884),(993,1143994578694602878),(994,963850593599782998),(995,563003285104599072),(996,56627600605220),(997,1148555360443424943),(999,9261373532570748764310),(1000,3984965149811403989012),(1003,810728206269186100),(1009,1153061707238989974),(1012,68726255222835),(1013,972894630655205523),(1016,1143993478645817377),(1023,1139542110183596194),(1026,127008022667411),(1028,4058770141607484596265),(1030,567041827846159105529970335794),(1031,7268503610982702424105),(1032,1031445275242340500),(1034,7315234848),(1036,69822545518633),(1038,1040449725516685462),(1040,14942326625993236824068),(1041,8389042212),(1042,9261364524271848161428),(1043,1031448024491663570),(1044,563003285440143392),(1045,53330475032593),(1046,562979093835259945),(1048,1148557008704381135),(1049,9076770979995400216723),(1051,468430992874070095),(1058,9445746394416664862917),(1061,123315045764145496264917068),(1068,68726724984891),(1071,262461424171356899302904479748),(1073,999917878962077875),(1074,77380587534781988810170516),(1075,8523395679932774629508),(1076,4026966036),(1077,609136625549358371544742027314),(1078,1035926878865449012),(1079,792729751416569992),(1085,139100905914530),(1092,8523825262),(1098,1040491),(1102,1134991228871409788),(1103,70126184012817578937352326),(1107,74357498236005667501834391),(1111,247613700556247612207537471494),(1115,51683154124822),(1116,378313914779222020),(1117,69827377741886),(1118,51682885672982),(1119,3136216737647807332357),(1120,563009333223923780),(1121,121510330744965),(1122,557135889458781340596358414471),(1123,1112516666678870180),(1124,468430990793293846),(1125,314468808652767403370537435142),(1126,12080611380),(1127,120956212371596),(1128,1153061708313116883),(1129,8254898198),(1130,8523595798),(1131,1013422079700615318),(1133,981902929958592674),(1134,4161183766),(1135,981899629007347752),(1136,1143998428126150782),(1137,69825498259473),(1138,1148536666665402521),(1139,69827377725500),(1140,103366240919692),(1141,954847243776589908),(1142,123709488226454),(1143,9002984002601855647877),(1144,959382181498790021),(1145,1130522268021465221),(1147,495453140528439366),(1148,977380085454241844),(1149,563017580701925422),(1151,32040076422541273759072332),(1152,139103254085719),(1153,125356406022196),(1154,119307280056404),(1155,60480052396080),(1156,119307280056406),(1157,7932847631706153353351),(1158,11207589910),(1159,9003074083391570215081),(1160,9076843046387410722982),(1161,2576175538225186111841110199746604),(1162,69827377872990),(1163,3557064724),(1164,1108009217821393049),(1165,572014334193623081),(1166,9003002018649834406093),(1167,123314344747331700847657028),(1168,69827377872958),(1169,1139531666433941652),(1170,7969925792727800356997),(1171,122060287959175),(1172,8523825246),(1173,1139546507760279705),(1174,309517049787042102961060036652),(1175,55528894382125),(1176,9372085529907583221948),(1177,468430992672440327),(1178,4685968444013792444464),(1179,69825901232176),(1180,32039854985043497118449708),(1181,139100570427539),(1182,968383332164452484),(1183,1837528577726980174),(1184,77379554490082911488811068),(1185,47834460618772),(1186,139653278580841),(1187,1031441426616230041),(1188,84122639433780),(1189,68723033874473),(1190,1044953874564694152),(1191,1108004270019068039),(1192,118761551667347),(1193,15302066281),(1194,262474117892480867309090684934),(1195,40546241087151246336802813209816236200),(1196,65894242622850078675615876),(1197,1144031958868131888),(1198,12147925126),(1199,1134990675491397717),(1200,468430992873914404),(1201,32038415985864117714042884),(1202,12683911200),(1203,1031448024155627655),(1204,1823995784719384582),(1205,69825498669118),(1206,46733808001044),(1207,73752592523240603200438420),(1208,69825901346878),(1209,9003002016997143945364),(1210,1153060609606820021),(1211,103915996954786),(1212,68723637919792),(1213,1139528367697362984),(1214,69825498636310),(1215,84122774044758),(1216,118761551667348),(1217,972861642219094161),(1218,8523235366),(1219,7748474768760792842387),(1220,69827377479733),(1221,9224322400842373619866),(1222,1044961022799683748),(1223,4095641104608263618604),(1224,8449455563656137965702),(1225,32039670540121858879045636),(1226,7933050310181522538548),(1227,76171329691790631067287748),(1228,4026966052),(1229,963886880570277940),(1230,8523726870),(1231,563007134804443172),(1232,76170849990862574715740212),(1233,69827377741871),(1234,16980336855),(1235,1139538264443338957),(1236,262474420308385197304903254020),(1237,76473634987712128386293907),(1238,4161183782),(1239,77380661402821424854696098),(1240,122058542899342),(1241,77078097897519443577815218),(1242,3984965149814021595204),(1243,68726859538473),(1244,3837138962656239214599),(1245,55528894308390),(1246,69827377856604),(1247,8523259942),(1248,15436415081),(1249,2576140873485902440573578494033964),(1250,68723033899040),(1251,8389607469),(1252,8486312991666697912372),(1253,495453140125351953),(1254,68727664771125),(1255,563017029469773901),(1256,140752589545625),(1257,81919790981188),(1258,88255274419400942389723140),(1259,67623992074260),(1260,68725651185684),(1261,495453140528119846),(1262,4949492321115697447272464794386473),(1263,837766848812695697),(1264,262473513614020486333089488900),(1265,8449577158643429531700),(1266,1148555359436914863),(1267,75564874335436931207626914),(1269,140202498285778),(1271,8560320698775009263749),(1272,69825297104934),(1273,9408965512754617868478),(1274,138549740404841),(1275,108308070047826),(1276,123709823836368),(1277,972878684850536580),(1278,138553901154409),(1279,3557081110),(1280,83571205922901),(1282,68727664844892),(1284,936845491127328910),(1286,9371909852130196578344),(1287,936832844864536709),(1288,1139529467276443801),(1289,120960977436820),(1290,81919790981202),(1291,68727664451629),(1295,1153061709319774424),(1297,8560262142083107954821),(1300,495453140528291910),(1301,68723637919785),(1302,4612176960270029594628),(1303,140201625510042),(1305,990895283725566097),(1306,631419243840446821342454792354),(1307,127008694296791),(1308,3910993494593413103620),(1310,468400752277250055),(1311,38387490413869084560539692),(1312,981897982156111924),(1313,59380608016401),(1314,73752444818694071368491141),(1315,572014334193483838),(1317,1153045214564933848),(1318,118759605084293),(1319,68727664844860),(1320,563007134804508708),(1323,9445881505703953678511),(1325,1126004373065261234),(1326,120958897053844),(1327,105014636109975),(1329,1035944471051493460),(1330,9076843046387410083975),(1331,138553766936681),(1332,69827377815646),(1334,9408884439714383839398),(1335,1022418282630906004),(1337,9408852906269715513494),(1338,9003056068993060733037),(1340,9445881521099733065791),(1342,8560329700476370092167),(1343,9408852906269715611798),(1345,9408965512753543241791),(1346,990895283188695173),(1349,131407143362710),(1352,9445881518899099295766),(1353,125358553505876),(1355,454896551270432809),(1357,68726255165481),(1358,9261305965378909757502),(1359,860283745827127432),(1360,1747442840008957956),(1361,4612172464368527310884),(1362,53332018831392),(1365,563000534983155732),(1367,9445881522749001416894),(1368,131398888128560),(1370,247606748421128088847904817158),(1371,77078245480481431733387414),(1372,1837526928593731665),(1375,123315082621602646903463989),(1376,828746454143238279),(1377,4026867744),(1379,1153045214430666960),(1380,968371786755506323),(1381,14429888659),(1382,5838979091),(1383,8781695141206178537647),(1384,53332421550148),(1386,130307430523052),(1389,999903580948406407),(1390,139102651064468),(1391,120960709206197),(1394,468430992672604201),(1395,468430992873930793),(1396,9297848144166145523836),(1397,1139529467276443853),(1398,1044961022799421573),(1399,8523227183),(1403,114361021636741),(1404,121501739794452),(1407,123709689569415),(1409,1576329145255452749),(1410,1108007568553975958),(1411,572016533284118608),(1412,572025878931578965),(1413,68726255534148),(1416,69827377799228),(1417,4612154448320481894436),(1418,8389484636),(1420,972895730905170070),(1421,8389361723),(1422,9408965508355497582782),(1423,69827176046639),(1425,15302197353),(1426,140200551743650),(1427,32040223973969267557703701),(1431,572014334193483817),(1436,70126220825214540153864254),(1437,563007134804648013),(1438,1139532215585407016),(1439,4612172464368527310916),(1440,563007134804615245),(1444,262473817100029646078455365636),(1445,3837386691975785865248),(1446,4161232934),(1447,1135029716073300092),(1448,12818202662),(1449,486445941273698372),(1450,468429892825489444),(1452,140754468642997),(1456,8523595835),(1457,47830500802579),(1459,134702322122836),(1460,130857387729111),(1461,468430992873545735),(1464,9335178535351274446865),(1465,7181320242),(1466,1026940575633997924),(1467,77078319285472674971369662),(1468,127008023158934),(1469,752158315597078536),(1470,972895727079120967),(1471,972895723387936791),(1472,179776997064803),(1474,69826370846779),(1475,66800715437450194964250757),(1476,8412683654554367066212),(1478,68725181653069),(1480,108310284771426),(1481,8389492795),(1482,1819512527466668073),(1483,981902380337037398),(1484,9408843900169905340502),(1485,9408947493957323702462),(1486,314468809981099630207420448812),(1487,50583642480708),(1488,981897982156251301),(1489,56631627472937),(1490,8560329700476840444040),(1491,38388006931716396070641746),(1493,633902378211985201893505482950),(1494,14942434715138039472204),(1495,14610393321811267543116),(1496,1004420928631717972),(1497,67623992074276),(1498,906210193905181372407999758382),(1499,563007134804607024),(1502,9261364504478491115668),(1503,70126220933327874010955926),(1504,4612154448320481894468),(1505,1148538315932745878),(1506,118211795656837),(1508,68722698330144),(1509,1040453574210543766),(1510,1108004270019068111),(1511,70126110225840184721735812),(1512,74357498236005667501834374),(1513,1044953874766020741),(1514,70126110225840185393381574),(1516,56628070391844),(1518,77380661420849021262217422),(1519,8191327264457340993574),(1521,990904630581035153),(1522,792713258406576263),(1523,572025879535558743),(1524,125359358812256),(1525,1468220762757849127),(1526,68726255427661),(1527,6912622639),(1530,468430992672677895),(1531,1148538315999994054),(1532,8412683654553561759844),(1533,876585),(1535,42374132388109497791028127430919815206),(1536,68727664902197),(1539,1153045214564909263),(1542,8302021206160155213958),(1543,6198795139782940852264),(1544,972878686729740421),(1545,756688860172288040),(1547,98967321649204),(1549,563007134804508732),(1551,563007134804508725),(1555,53332488224785),(1556,972878684850552967),(1557,972878684850626695),(1558,118761685311583),(1559,6912925781),(1560,76170296457907934541676668),(1562,1044942874816946247),(1563,3689691126247949647876),(1564,76473782561666368001245357),(1565,69826236964912),(1568,756688860038086696),(1570,828746454143213701),(1571,126459139391593),(1572,5839167529),(1573,59380540940324),(1574,1004423673317326988),(1576,9003002018649834406021),(1577,67076786634805),(1579,8302025742199402438809),(1580,120960776315013),(1581,32040297805993102333558828),(1582,1148545463832297679),(1584,53881573187643),(1585,140202162692249),(1586,1071984270166999255),(1587,76473782561624031702614113),(1588,3837377684775725506565),(1589,1031443076219551892),(1591,46732801286149),(1593,65287639575417763100549205),(1594,69825297104943),(1595,70125593703468927250366550),(1596,1062977070777933988),(1597,6778708053),(1599,15436906601),(1601,9740317738225044078596),(1602,8523849822),(1603,1013431976446263389),(1604,7305658333200229924999),(1607,8191327264457945718919),(1609,9076798001593970114695),(1611,1139544861982810300),(1613,69827377766487),(1614,81917643235378),(1617,113809185407112),(1618,32038784961280735921094660),(1619,55528894357545),(1620,15101255815),(1622,13429788191944442880044),(1623,69827377815614),(1624,9408843893572164190248),(1626,1031445275242569881),(1627,9003002018649833898131),(1628,8388976672),(1629,1031443076219043987),(1631,123709823844559),(1633,8523317296),(1634,9408852908469007302810),(1635,454889953395261476),(1636,7969930297429825101957),(1637,1013431976446263501),(1638,8523259926),(1640,60480119504937),(1641,68723033915428),(1642,55528894308372),(1644,972895727280881800),(1645,139103590523025),(1646,563003285440184388),(1647,9076870068535266394247),(1648,10133848102),(1649,9076798003793396162710),(1650,6510067729),(1651,1108005919353659542),(1652,15053020599040051159118),(1653,972878684850667655),(1655,1819512527668027438),(1657,9335065929974743187652),(1660,11878776892),(1662,68726725247027),(1663,68726725247029),(1664,1067478470777864340),(1666,37782842978067640652111918),(1667,257522057164271571864060805156),(1668,981901280825409620),(1669,9445872501804106219668),(1670,56628070391816),(1671,262474420013228281626552745988),(1672,477438192128532521),(1673,47834460635158),(1675,56631627259945),(1676,38387305887874955239481388),(1677,314466996334079752537557499922),(1678,1842018980395655174),(1679,563003285440069692),(1685,20771662150582959212592493219796893702),(1686,5172588922933209385513940447150230),(1688,828746454143238289),(1689,9335151509363719110844),(1690,7859069662060277170216),(1691,15053110685878018891834),(1692,16040902799),(1693,563000534513369133),(1694,138551150149807),(1696,123709689569413),(1698,1148544912465641617),(1700,563003285574426644),(1701,563007134804705316),(1703,8523825255),(1704,9002961468658854166676),(1705,9335097462319832539309),(1706,125908511531156),(1707,122060489080982),(1708,6678482547142590365841),(1709,828755250437603476),(1712,7969682573058819367045),(1713,454892702778163205),(1714,9408979023553500029150),(1715,56628204609558),(1716,140754468692149),(1718,113811064496264),(1720,38085074460002242498510924),(1721,5838782483),(1722,13503584176538181550119),(1724,76472860044292305928265860),(1726,7969961814929628668051),(1728,8523726907),(1730,1008890439305035872),(1731,391841756427231236),(1733,57179973738535),(1734,124809201172684),(1735,1153060608063275196),(1736,125354526826581),(1739,3763487110841554223108),(1740,314468810017979606455237853228),(1743,30829305680793252013326340),(1746,81073589989720068),(1748,247606143699950350403966746630),(1752,139103053660312),(1754,495453140527947798),(1757,130306893258900),(1761,572024230133956687),(1763,8560329705974398263431),(1764,968358042591723665),(1765,234199826416320516),(1766,14610298741271156154444),(1768,120960574496901),(1769,1153060608667295932),(1770,563003285440184340),(1772,59380607877161),(1775,97318457409577),(1780,67076786634771),(1781,56629010014249),(1784,10133946421),(1790,495453140528185385),(1794,9445881521099197178046),(1795,1013431976714764433),(1799,549493036447842323),(1800,549493033964576787),(1805,122059146903687),(1807,4161241129),(1811,15053106172381042032672),(1812,65289336792998574176665734),(1813,68726724976693),(1817,8389115949),(1819,495453138984509485),(1820,60480119504941),(1827,563017031013433421),(1828,262474118076930293647676858374),(1834,119989724911358835788398615),(1835,119989724911366532839579686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86c63f81e313f9 0x7dc1b283c9073a 0x36407280f11286 0xac2e3827b04a2) (w 0x37c04084bf012a 0x8dc2a08d2c84a3 0x1d846d48803020a 0xc7c2f382af1a36)) (q (w 0x15e40f180db01ba 0xac2e3845f0b46 0x94450081e7000e 0xac386857b01be) (w 0x944015895304a2 0x9ee1288d9083c7 0x185c06c84e31b75 0xd941b9894308fe))) (q (q (w 0x19fc0d783bf0b32 0x117c38687ef0af2 0x94404a802b0b8e 0x37e13d81e301be) (w 0x11fc2408b15164d 0x8162f4820483c7 0x2452128c4bf0ad1 0x3c0fb427b8b4a)) (q (w 0xefe09e81390777 0x14ce5b9876b0ca9 0xc8c06582431331 0x1a3c26286b48647) (w 0x1c6e04a88748b4b 0x93c01e476b9106 0x101420181df02b6 0x17741bd859c849f)))) (q (q (q (w 0x15e42ee89108f0f 0xdd40c248618d12 0xe040ad815106f2 0x1d2a0c2c0fd010e) (w 0x3b465b4375811a 0x1d862d387608703 0x22ce04a803110ed 0x23d629d88d9910a)) (q (w 0xa5c21383ed0ff5 0x236428789a50ad2 0x14dc298829691fb 0xe3247ec8d911fa) (w 0x236247ac8fd11ea 0x120a47ac8f50966 0x106448a43f787ee 0xc441c44838836))) (q (q (w 0x151c6ab48fd908e 0xac251888a9223 0x3d43e0887d1c36 0x5cc09c812b01e2) (w 0x12ac37a8756922b 0xac445868707da 0x3d43e0887d1c36 0x12f443e475781e2)) (q (w 0x12dc4f4c88b0056 0x8c44f449ed922a 0xf41bd89e994ce 0x20bc11a808f0352) (w 0x4a4179812b0276 0x23e0b981390822 0x102401e81b113d1 0x28c212809103be))))) (q (q (q (q (w 0x355c0bb808f044a 0x1044094812b05e6 0x222a047c1730272 0x10444f6409181be) (w 0x1742051c1730272 0x299c4fe81ab06e6 0x8d405181a98b8e 0x28404f8051002a)) (q (w 0x20bc04787c11c36 0x4e409d8d5702ee 0xcfc2d5408f82e6 0xb2c0bc88b5031e) (w 0x6a448a81250eae 0x14470d80d90822 0x1f946ab80a1002a 0x5dc04f8235012e))) (q (q (w 0x1f04157813b105e 0x216c0b9813901e2 0x242028c08f01e6 0x386c028889707da) (w 0x3c407a87c110fa 0x1460b98139011e 0x1a72047c5350315 0x1dc0eb4091839a)) (q (w 0xf0c2048bd4813f 0x28e2848c588143 0x4962e981cd1191 0x13820c5c38d11b5) (w 0x209a0d4c13d09fa 0x34da112c46d09f2 0x12dc5e544118606 0x17462a685ab8226)))) (q (q (q (w 0x8d421281b3170d 0x56c3e0813b027a 0x20bc4bb88e902a2 0x58c0b280508d3b) (w 0x83c2cd89e88eaf 0x101420784090176 0x54c09482f50256 0xed42e5802a841f)) (q (w 0x8e40228d9f1b52 0xd5446e89ad04be 0x21f402880db066e 0x83c212848909a6) (w 0x21a44cc8025031e 0x1d5c0a88153062a 0x216c17a82af03ce 0x27404d81290d3a))) (q (q (w 0x2d3c445420f812e 0xce419f817302fa 0x941f58337067a 0x25dc42d88691332) (w 0x2f409c8151062a 0x1bc03d87c1108e 0x26c41788ad041e 0x1e2c4fe420f812e)) (q (w 0xac2e380df112e 0x70c6b943eb916a 0x63c2f38219115e 0x117c2ea89170102) (w 0xabc400802b0b8e 0x1224079885a8913 0x1d9a244c0d91002 0x1d0427586f71b9a)))))) (q (q (q (q (q (w 0xa44ea84810e7a 0x250c15785e70b0a 0x1224179885b122e 0x225c22f88ad01b2) (w 0x79c400802b01be 0x250c2c288ae8913 0xabc015845f122e 0x77c20280b489a7)) (q (w 0x1f94046807b041e 0xd6c2a78179084a 0x8dc11c891100a2 0x79c55a81a3066e) (w 0x1bdc39e885b055e 0x29b2028c85b058a 0x2fbc4d688a90386 0x266418e8cef0eee))) (q (q (w 0x1c0c2ea88a100a2 0xe1c08284d301ba 0x22b424c88bd0ece 0x12241f5802b0b8e) (w 0x37c44b845f0bce 0x2004179885b055e 0x314c5f7878c841f 0x1ea43aa847f06ce)) (q (w 0x1bf43818ce907b6 0x37468e8317063a 0x22b448b899901b6 0xd940904367855e) (w 0x33a4240847f00a2 0xac2e388ad0e0e 0x148428e83670912 0xbcc42d85e7041e)))) (q (q (q (w 0x225c1f586d11002 0x250a028c45f01be 0x212090c0dd0052 0x35cc5668d130b4e) (w 0x247a042c02b020e 0x21402887070b0a 0x148428e83670242 0xbcc42d85e7041e)) (q (w 0x37c44b845f115a 0xfac36888010056 0x299c015405183ce 0x12246ad8800820f) (w 0x18444e405180a2 0x1224400810700a2 0xbf2028c02b13ea 0x1dc574406197de))) (q (q (w 0x164c3398a44820f 0x102090c133113a 0x229c2554041807e 0x83e23886890a8a) (w 0xddc2c342fd8af2 0xd9e33e8579068e 0x3ec417850912e5 0x13e462b43eb8d02)) (q (w 0xe1c5ef448988da 0xfac44b44d3965e 0x3ec090812c87d7 0x1c2408341218d02) (w 0x234227cc0fb0256 0x101437a84250856 0x22d41c3851b078a 0x11b44be849d0936))))) (q (q (q (q (w 0xde4478888b08ba 0x41408f889d0226 0x3ec417897309f2 0x4841f585530d02) (w 0x4862a78308823f 0x222a08fc4bd023d 0x47c43e80510226 0x222c08986948613)) (q (w 0x3cc08f887d00a2 0x109632c8bbc87d7 0x33aa27cc65d1aa1 0x22a22c2c115096e) (w 0x41c14d88051a1a 0x372409587e500b6 0x222c25b830901e6 0x47c43e884700a2))) (q (q (w 0x11cc53f410787d6 0xf2a08fc4b5021e 0x172c5a94309872e 0x3464394827e87d7) (w 0x194c230846307b6 0x164e1488bc88b0f 0x14741ed8ab90f8d 0x16d22d3ce270a42)) (q (w 0x138c6e88695843e 0x1a7641a8081109a 0x1ac3eb80e90259 0x23e442685b50106) (w 0x3a607a81328107 0x355237bc5231345 0x161406446358c6a 0x2812064c79f096e)))) (q (q (q (w 0xd641aa82d30ab6 0x18a40f8826d0046 0x1d4c3dd87651aea 0x17ec42b81810efe) (w 0x23345a0841b053a 0x1d4c55040238bae 0x66434782d30c53 0x175c5518a050d6e)) (q (w 0xd42c541998bf6 0xd54324868f04da 0xf4c20d8859149e 0x17ec6ec8b41053a) (w 0x14f41e040358bae 0x10ec26a89811482 0x13cc26188510972 0x106c36880230332))) (q (q (w 0x37645a0829d07a6 0x175c46685fb109a 0x12cc2b4402390ae 0x214429c87430333) (w 0x11e44cd84e309da 0x16c5bd870a85a7 0xd941e983c50c32 0xa742fd85d7136a)) (q (w 0x14e43a184b30732 0x233416984791336 0x153437144f38bae 0x28141e9868b0c32) (w 0x266c16984f30dea 0x175c342802308f2 0xa7446688550d4e 0x213456388508047))))))) (q (q (q (q (q (q (w 0x2d0449c892d09ce 0x376439384e30876 0x1a5c5c98dc30866 0x8c42e86f10d1a) (w 0x17ec35385d710ae 0xf4a011c29d119a 0x2142169c5fb1012 0x1b040c0884d052a)) (q (w 0x37641698b41131e 0xd41b283190642 0x17ec2eb885707d6 0x2ae2011c8cd0046) (w 0x1fba01ac5fb0302 0xa5642980238046 0xb4e1bd80790799 0x38a21e9c4070b35))) (q (q (w 0x13ce251839b00fa 0x1bb229ec6771871 0x1bd22c5c4ab0b72 0x12dc27945b98d36) (w 0x1a5e32f86cc89e7 0x28a383c86d17cd 0x9842b140a38972 0xde409183c484c3)) (q (w 0xfd435841239ba2 0x1c02384c4ef0aba 0x3243f74729867a 0x9c1b740c982f2) (w 0x2ae45cf84cb0eaf 0x32e43a7875b0ed2 0x80c552855f0ac6 0x13b458d80c90e9f)))) (q (q (q (w 0x8c42b802d10b6 0x21344cd82f510a2 0xd9a011c835182e 0x293410f40c98bba) (w 0x11e43f788f90106 0x213a011c02305ea 0x178442882e70f16 0x2144016885b0e0e)) (q (w 0x20e01182e7109e 0xe4432a8ba71701 0x17d445d810905ca 0x148c37c827b0936) (w 0x13b4346802b08be 0x216c4288083109a 0x278c429421f805a 0x9ee016885b0866))) (q (q (w 0x87c427833f1242 0x216c041884d09da 0x1572041c851005a 0x87e428843d0a42) (w 0x1ec04688cf07d1 0x5e42d687d51482 0x13b42b0884d1292 0x8c10f843d09c6)) (q (w 0x216c20a808310ba 0x214429084950bda 0x23e434e407b8fde 0x2144276802303ce) (w 0x1fbc24a85ed10b6 0x1ac419e8792843f 0x194c325846505da 0x48c34a42e79636))))) (q (q (q (q (w 0x216c173849d070e 0x23e442684950bda 0x48c08285b48247 0x361c548412391f2) (w 0x8bc28d851107ee 0x86c2ea80270d0a 0xac22f848108fe 0x8c42b80810246)) (q (w 0x1fbc03d808310ba 0x17b442d86f5043e 0x17da03dc851092a 0x2394089845d142a) (w 0x12dc041885d0046 0x2144016885b09da 0x1ec4278073109a 0x37c42740238fde))) (q (q (w 0x8c25d84b5109a 0x7342e984d2805b 0x37c26b4073867e 0x290203dc023109e) (w 0x8c229807b089a 0x20e2a083c080f7 0x213428485410ad1 0x1ec011884f01be)) (q (w 0x213c06f884d0972 0x1d0c03dc85d0046 0x1d40eb41238046 0x1594089886705ea) (w 0x87e22c802283af 0x2c9441a81ab0b3d 0x290455b81cd0806 0x19ac32e866f1192)))) (q (q (q (w 0x214c1c3842719c6 0x17ec1f681131232 0x1f5415086470bf2 0x14e4405802d043e) (w 0x217403d86870046 0x48c10d88550876 0xf94247402d8fde 0x1ec01689f88247)) (q (w 0x236c1f6402d8046 0xb4405850d09fa 0x23343f7807b0046 0x86e259818a805b) (w 0x12cc671818b14e5 0x1a1c01185391016 0xb4082885d00f6 0x1d0c643827a805b))) (q (q (w 0x14ec01680230966 0x32414a407b8046 0x12e41b881c9106a 0x2334353802308a6) (w 0x32646686a71342 0x100416989950bfd 0x1a246e384b30e86 0x32442680df109e)) (q (w 0x171c60b89030af2 0x32601686d10046 0x62e19f89c91199 0x12e426841c9805a) (w 0x22ec03d851b1336 0x1bc40e480c91242 0x8c46686a7067e 0x122a03dc02d0da2)))))) (q (q (q (q (q (w 0x18ec2b483a909aa 0x37c03d84b9072a 0x146c427899b0046 0x1ec1cc802d1176) (w 0x1f5a064c02d067e 0x107c11287b708de 0x213c06f884d0972 0x240c1cc8395073a)) (q (w 0x32403d8023182e 0x8e016818b119a 0x1b62016c41d0b61 0x1ee19f81cd0586) (w 0x2a5c67787111905 0x72c0f98ca7055e 0x65c2eb829d03da 0x324001827e8193))) (q (q (w 0xabc54b8cef0e0a 0xd646538887067e 0x52064c33f053a 0x28d20c5c43506c6) (w 0x18641de41c9874a 0x1b543ad8410843f 0xcf41f0422f8606 0x1d0438f80e1159a)) (q (w 0x9ee01281a30e8a 0x1c6a14ac49f09b9 0x44427a42d38062 0x2dd409087b885cf) (w 0x4ec09e8139046a 0xb9c40f816f02ee 0x228a090c08d0116 0x207c59283039936)))) (q (q (q (w 0x11b418380d686c7 0x25c5ba82350f72 0x207c0b7809d0136 0x16b42a78b74860f) (w 0xe4617387f886cf 0x22c043814b060e 0x2dd20a5c08d028e 0x2fe2183c5350a7e)) (q (w 0x15145ba43a58232 0x326c45043a98a96 0xea444183bd85a6 0x5c21e0c307111e) (w 0x26c1e083e18722 0x2c94182834b1146 0x22c40f81470296 0x10e20a3c087011a))) (q (q (w 0xa0402c80af815e 0x540bb83a104f2 0x5543dc813d0232 0x26c0a380870d72) (w 0x5c20a5c08d0752 0xea40a58149074a 0x52e04d8087011a 0x2dd44478a2f0605)) (q (w 0x140428481491142 0x114446243038a2a 0xa140588438860b 0xe42058c8a30c62) (w 0x13c057434b810e 0x16421380b8815f 0x9e41408273015e 0x4f400a834b02ee))))) (q (q (q (q (w 0xc0c35c81550f72 0x26c0a38087011a 0x284a140c14b1106 0xef444743038a02) (w 0xa041b383071146 0x52e046814b1106 0xa06592854f02e9 0x326c44181411711)) (q (w 0x220a0a0c13b02e2 0x228c0a083a91936 0x1424450888f0502 0x8d409d81550a2a) (w 0x21c045881f0296 0x51c1818b75013a 0x1ee20a0c2d1011a 0x5bc090813900c6))) (q (q (w 0xb9c04683a9060e 0x261a090c0870ff2 0x8d43dc84db01ca 0x26c04b816516ea) (w 0x234045881f013a 0x51e04387f905ce 0x22c0a383630241 0xc1c44780951142)) (q (w 0xea4441814110ea 0x53c52d4121811a 0x1ee4352813f057a 0x26c04b8b75046a) (w 0x234045881f013a 0x2c20a3c121010e 0x220c182888f05fe 0x464025805700aa)))) (q (q (q (w 0x8d40828b750f72 0x26c40bb813d0272 0x22c40f814702ea 0x50443a8087011a) (w 0xe4402c40b18242 0x9cc05780b9084e 0x2c9411a84ff04f2 0xe4418640af903e)) (q (w 0x207c59280af045a 0x2dd409e83e0815f 0x484043808d015e 0xf82057c08b0162) (w 0x21c05787b90272 0x53427040af8242 0x11d4187830b01ae 0x58c5ba82350f72))) (q (q (w 0x5a404e809b012e 0x21c09080b1015e 0x2be40f808b011a 0x1b6421186d31271) (w 0xadc4b140b19176 0x5060358c288243 0x21f20a3c10d03ed 0x7da0a5c88b00a2)) (q (w 0x23ba0a6c0ff01da 0x32a40fb40ff81fe 0x58e29a81a8829f 0x4e458286671591) (w 0x230a0b2c11701da 0x3fc62c8657179a 0x11ac493816503ee 0x98c13740ff895e)))))))) (q (q (q (q (q (q (q (w 0xd14133862703a2 0x744577826e82cb 0x5a61a282670c4e 0x1a842a1813f1279) (w 0x5be284856a827f 0x122a0d4c4e30ef9 0x74627186af101e 0x237417782651351)) (q (w 0x1ac0fb422d855e 0x338a131c09f0256 0x7da132c6870a86 0x142465f426781ca) (w 0x9ae282826a84df 0x7da139c4bf01f6 0x9e66088d7d0b0a 0x383a140c9c10055))) (q (q (w 0x37c3fa42b38566 0x37c43f42b78fe6 0x37c68442bd911a 0x12e413542d1972e) (w 0x221406f887684d7 0xbfe715893885cf 0x2202182c1071001 0xb4c44143079202)) (q (w 0x1f4406c81d085a7 0x1d6a0e8c1971546 0x6a43b8430b8642 0x140c28b8d088353) (w 0xd2e0238d96861f 0x1421b1cb8d1271 0x22da1b3c0951a92 0x17ec59f43918a3a)))) (q (q (q (w 0xe963ad85a68743 0xf2a1d4c31503e9 0xef61e485bf0402 0x1c0a063c25f018d) (w 0x24bc3bb8109004a 0xbbc6b982c70592 0xbfa084c2af135a 0x1141da42ff942e)) (q (w 0x33344df82cb076b 0xbaa1e0c2af067e 0xed615782ed076a 0x26fc08281c3177d) (w 0xcf40fe43e1999a 0x48417843e5867e 0xfec375412185da 0x141c00780150032))) (q (q (w 0x44c58c43e98a16 0x826236820887f7 0x267a200c3951a89 0x89e2fd86a9044e) (w 0x2c4a201ca6514f9 0xb8e27685fb05c6 0x107e04d834902e9 0x107c12389770afd)) (q (w 0x91a219c0eb0272 0x54620f81510116 0x57221acd4117a5 0x576229844d15fe) (w 0x10e61ce8a650791 0xef2007c00f12b1 0xeea025c04b00aa 0x1e6427e8055802a))))) (q (q (q (q (w 0x6402a43bb8a1a 0x3e00a800e80ab 0xbb4090860319f9 0xef63108792802b) (w 0x1146281851700a9 0x70c724825d00a5 0x114c02a40538b46 0x11d618f886888cb)) (q (w 0x1aa4164847d0d6d 0x191c1f9898e88fb 0x14241c0448f8c82 0x17ec3f4847c8703) (w 0x15457f830888fb 0x127e22f8cdc8613 0x1ca2268c1cd0f91 0xde444f44d38672))) (q (q (w 0x48e343812289ab 0x260226bc9331325 0x160c0f144db81ea 0x138622f89cf0d62) (w 0x1384326876105dd 0xd9c0428d13004e 0x216276802b093e 0x32c2270c549038d)) (q (w 0x153c19544f58a9e 0x37c25c883889ff 0x113411281c68a0f 0x2092285cb2308a6) (w 0x37c41c45118cb2 0xe4c25b83fa8a6b 0xfee1c983fa8a87 0x249c25181170f5d)))) (q (q (q (w 0x157208bc4af178a 0x1eba241c4830a4a 0x197c035813d01ae 0x25bc09581c70cba) (w 0x111407a8c1306e2 0x35e40384bd1ba2 0x14143d7842f0375 0x165c4cb802f0c22)) (q (w 0xddc1a38579079a 0x2c8c4e0850b0cfa 0x20ea1b8c4b90b8e 0xa02217c8390056) (w 0x12f43f6456b8b46 0x2fc20b834a8aff 0x375424c849b004e 0x15ac22f8847093e))) (q (q (w 0x20f42bf883912f6 0x4ca1a5c4950a0e 0x404011441785ea 0x141e06f883a8203) (w 0x2c62079c0f30045 0x201c67381c711b6 0x1b3c33587ca8ad7 0x160e2a581c68aff)) (q (w 0x1eba15dc2bb0045 0x95c5048089012e 0x4e409d83350496 0x201c0a9815b064a) (w 0x2c7c3224089811a 0xc443c40978c46 0x8e45d94257915a 0xc7440a835b1802)))))) (q (q (q (q (q (w 0x115e22b86be866b 0x8a2c2c11516f1 0x6cc011432d865a 0x69e0d380228367) (w 0x8a16cc2d90045 0xb8401142dd85ba 0xb6e16d802285c3 0x8a07dc0fb0045)) (q (w 0xb5c01142df85be 0x169e474802285af 0x8a07ec0fd0045 0x39c01140eb81d6) (w 0x3be077802281cf 0x8a07bc0f70045 0x1a0401145b58cf6 0x17de33f80228bdb))) (q (q (w 0x8a179c2f30045 0xb3c01141ad835a 0xae615c8022859f 0x8a193c3270045) (w 0x6d401141af835e 0x6e60dc8022836b 0xbd2308c8f30045 0xb040dd42f58582)) (q (w 0xcc619880228377 0x8a313c9770045 0x29bc011432f865e 0x193656580228c77) (w 0x8a329cb670045 0x2b7c011465f92ea 0x19fe65a80228cf7 0x8a340c2c11a79)))) (q (q (q (w 0x170c011469591e2 0x1a766ac80228b87 0x8a352cd690045 0x40c01146a996b2) (w 0x15de2bb80228207 0x8a123c2470045 0x14b4011428b8516 0xc4618880228a5b)) (q (w 0x8a2cac5950045 0x24ac01146af9aa6 0x1afe49d80228d73 0x8a37ccaed0045) (w 0xb041eb47079af2 0x73e0e7802287af 0x8c20abc2c102ad 0xb040ef42318582))) (q (q (w 0x1c6e3f5802283bf 0x8a102c2c10409 0x61c011435d86ba 0x1036160840c830f) (w 0x255a1bfc37f0045 0xb0412747298582 0x1d0e4ae8022849f 0x13da3a2c9910045)) (q (w 0x122401144f78582 0x41e08380228913 0x8a212c4250045 0x61401144f989f2) (w 0x34e16080d2830b 0x8a182c3050045 0x1a0c011427984f2 0x75e16081d68d07))))) (q (q (q (q (w 0x8a3b0c78f0045 0xb8c011427384e6 0x10ce219802285c7 0x8a0a8c1510045) (w 0xb0420b4023822e 0x2261608088822f 0xb061b5896d1ac5 0xbfa1b5c5790f0d)) (q (w 0x17ec6e186c10e42 0xbfe2ea8bed0d1a 0xb32154c2a91459 0x1a62166c0dd117e) (w 0x144c02a441781e2 0x16e437447218a02 0x306a2dcc6850dda 0x19d23b2c7f912a6))) (q (q (w 0x119233ac6a30572 0x2d0449c4465889a 0x26dc6ec826d0836 0x28cc123441b8bf6) (w 0x12cc5d246a38c4e 0xae419382de8ee3 0x1df6326814e864f 0x15bc2328a370245)) (q (w 0x19bc63541238a72 0xf34027810306ba 0xc2a027c71b0786 0x153410341038632) (w 0x1c2c52f86ec840f 0x128c62e862b0bc2 0x1a24250866f0cd6 0x107c313430b8732)))) (q (q (q (w 0xa9c3d5415182a2 0x1b3a153c5fb0c06 0x12b21aec46b095e 0x31640a743c388a6) (w 0x62076c0ed0966 0xde40fb87970a62 0x62c2ff86590916 0x11ac076848d0cae)) (q (w 0x6628484b30786 0x1a3445d86b31b31 0x53e4b0887481db 0x2da2028c09500a1) (w 0x11c40b1418b819e 0x12d429d81d68787 0x195c33382dc83af 0x114e0898230883f))) (q (q (w 0x1ac25b81150255 0x3c407283de895b 0x14c60e689be87bf 0xc5418f8dd31115) (w 0x51626981448bff 0x1b3e06e83b51332 0x276418f84e91a3d 0xab46b344e989da)) (q (w 0x3cc16d470b9076 0x9b44d6471b8662 0x17ec4f0426d84d2 0x1ad469d86b70d22) (w 0x50e15d81428f0f 0x4ca30bc6c30c2d 0x2b043e246c381e6 0xb6c0dc82bb12fe))))))) (q (q (q (q (q (q (w 0xc542fb80f305ae 0x1e360dc897e8f17 0x1f6c0e18ce10d39 0x1c3c14382a10426) (w 0x3cc16e82ad0b86 0x84a34ec1af0bee 0x1bb23c7c9df121a 0x84c3b0854104ee)) (q (w 0x5e419b81c31102 0xd6c1aa895b05de 0x205c082878f0fb6 0x10942e1870f0f16) (w 0xb7415c82ad083e 0x1a740d785f701e6 0x170c38780f30252 0x1a76004897e8b87))) (q (q (w 0x1f14385836b1109 0x1a7434182dd020a 0xb7415d85f70b86 0x1e342fb869d0d06) (w 0x1c2e07986c48d3b 0x1a0a387c69d1a61 0x4b2341c70f0e16 0x1f6c11080f31212)) (q (w 0x170c41d878b0d06 0x25fc09445c38d3a 0xc4e07a83128d07 0x6dc2cf82590079) (w 0xe5c07c8116807b 0x60c4a38377078a 0x6de00384bd0f46 0x6e40e7861705bd)))) (q (q (q (w 0xd7c408803d036e 0x19f41ee839701f2 0x12f41e2866f0ce6 0xddc3d180070306) (w 0xf4289800e807b 0xddc22287a308da 0x60c25e8116807b 0x11143d18007090e)) (q (w 0x109c00740f986ee 0x178c48783c9080e 0x19bc25e83770cfa 0x1e8c003818308da) (w 0x3e607c81b7807a 0x224444c829d126d 0x7fc3f841cf907a 0x138c21d81cf0ac6))) (q (q (w 0x223430d807a839f 0x73e0e7883b110a 0xc1c41d882b0fb5 0x1bb419b86f50062) (w 0xf242ee81cf0dc6 0x10ac22784270852 0x3e433f8405001e 0x60c01e815d036e)) (q (w 0x1994335846d08d6 0x12f43d18377000e 0x11b4007403d8626 0xe741e3400f88de) (w 0x153c3318b9a81f3 0x15840b68dcc82bb 0x28a424c41838dfa 0x6de290861d0712))))) (q (q (q (q (w 0x23f20e7c44f00a9 0xddc19d41ff80a2 0xc41b88b230a16 0x9662e380191076) (w 0x20fc2468c1f0bd9 0x122c3b7800f06ca 0x1fb2189c3e304d6 0x964137831301ea)) (q (w 0x12e400c883b03fe 0x9be0da82de84b3 0x5e42af84e312e5 0x1fb407d85ed100e) (w 0x25ca189c259107a 0x3ec2f688070a26 0x13d452b435f8fda 0x16b41a4835f00aa))) (q (q (w 0x7fc64d88490dea 0xdc60188259107a 0x10ec507847b0f5d 0x138c390855d013a) (w 0x189c351808b0b4e 0xc4c3e98371048e 0x326c42480fb100e 0x96441e87ed03fe)) (q (w 0xb7c0e1838a8627 0x109c19b82491912 0x18c23d84ff0166 0x2ce04e87af1826) (w 0x2cc03781b30309 0x3ec2f684330116 0x91c189851b0fda 0x189c0ff8c9b1092)))) (q (q (q (w 0xc412c883d100e 0xcf419c83a48167 0x1c820c2cce502f2 0x6143e986a30166) (w 0x201c4218247046e 0x7fc64d884901f6 0x2ce12c883d0fda 0x304c31888c31ba1)) (q (w 0x2cc1a487e30dd2 0x7fc64d88490dea 0x96441e87ed0062 0x2822059c3130a36) (w 0x13fc1dc833719f2 0x113c04e8a0f1826 0xc7c3f6805509ea 0x93a0c2c7d303fe))) (q (q (w 0x1eba0d9c08d00de 0x4e404481b30182 0x54c0ef86810496 0x614289808d02b6) (w 0x1fb407a80b30fa6 0xc412c86f50b5a 0xa840bc89c48113 0x96441e81ff0112)) (q (w 0x204441f40898166 0x1fb44218b9d0f4e 0x239c27384e30e12 0x1bdc059868d063e) (w 0x3060ff8259107a 0x138c060841501ad 0x2124506831f11ce 0x20f40ff84950112)))))) (q (q (q (q (q (w 0x1fb407a80b304b2 0x224631883a8113 0x1b62059c8490fda 0x15142c140c184da) (w 0x19f4588883e81af 0x3d423584e3091a 0x20ec3f684b10166 0x1a344e6831f0112)) (q (w 0x144c5f140b38166 0x35c46d802282a7 0x22441d880706be 0x140433d40238166) (w 0x2cc044883b0046 0x8c28a88468047 0x35c4938d348167 0x2bac059892318a2))) (q (q (w 0x8c4238679095e 0x8e044883b08d6 0x2ad2044c4650acd 0x13436e40b3959a) (w 0x190206bc61b0da2 0xc7414c82c70486 0x6ce08984f2830b 0x201c0bc87d30a9a)) (q (w 0x20e42d182811076 0x7fe06b88490046 0x92e25b81130ad5 0x201c279826509c1) (w 0xea415f424f896e 0x93c08a810f0f5e 0x211c3bf87d319b6 0x13b4272843d0892)))) (q (q (q (w 0x7fc552855f0ac2 0x20ec06b88491086 0x8c41c85a30502 0x12cc1c641158fda) (w 0x212408a883d0a72 0x14e40cc41ff81ae 0x92c3f6419988b2 0x35c424868703fe)) (q (w 0x20e408a883d0a0e 0x1a841e141158046 0x93e1a08c7483ff 0x96604380fd02b5) (w 0x3752140c2391331 0x20f4274849f0382 0x20ec028845f01be 0x2f420e0c0231072))) (q (q (w 0x28dc25984650806 0xe6434485dd0af2 0x1a240088bd08533 0xbc1e9845a8023) (w 0x2f4c1e488df0856 0x804201402f86f6 0x4401787af0872 0x2da434485dd0af2)) (q (w 0x1fb2008c2990732 0x46008802f896e 0x45442085dd0382 0x17740e08399041e) (w 0x45608a88410af2 0x441cc85dd05f9 0x7062318de88023 0x186c04b8d8b0419))))) (q (q (q (q (w 0x303408987ec8403 0x32a41c681c7077e 0x146c2598e07082a 0x131441e88ff022a) (w 0x45442184ed09e2 0x83e0118839092a 0x11943f681131aad 0x20f419b851b13f2)) (q (w 0xbec1a28759175a 0x210c30d8e47195e 0x26f434686b5048a 0x444208115041e) (w 0x1dcc5f5820c841f 0x2e143a886d9148e 0x2c7c12f820c848b 0xbee4fc883c8533))) (q (q (w 0x1254421804d0489 0x10c2026c61b0da2 0xf3c20c863f1b02 0x66a026c61b009a) (w 0x120217ec4191c6e 0x1da4327847f0eae 0x186c2aa8baf0036 0x241c21d82fb0627)) (q (w 0x12544218605047a 0x8c41c861b05fa 0x20f42218312847b 0x8f431f843b13f2) (w 0x20e424a884305fa 0x1b6211ec61b0046 0xfd43d984cd068a 0x80414c84191876)))) (q (q (q (w 0x13630d823d009a 0x5e43f681b30fa5 0x15ec0264201900e 0x83c0088841022a) (w 0xd62026c0111382 0x20f40bc89071506 0x237c23287d305ee 0x1ca40c3420f8876)) (q (w 0x332c37a41878c1a 0xe4c46d8bdd030e 0x201c107837b0cde 0x1a1c33584710cba) (w 0x44420804d1092 0x1fb20c3c1150a36 0x83c0c383c500ee 0x1a1c08a851b06f6))) (q (q (w 0x134238866b1092 0xd82008c0111082 0x201c2398011124e 0x1fb2008c1150a36) (w 0x134424801111ca 0x173c2174011805e 0x21ac689402f8046 0x165c2fc8d8719fa)) (q (w 0xbc42085790d0a 0x13a41b280270bee 0x2834276849f06ce 0x10bc06f85c7107a) (w 0x4441d8051022a 0x14d2008c0231072 0x6e416f402f8046 0x26b402288dc809b))))))))) (q (q (q (q (q (q (q (q (w 0xabc69d86ce822b 0x1420c3c31f13b2 0x12b43d741b99936 0x12dc04f80f30c9a) (w 0x2cf4423420f8226 0x441fd820f031a 0x20e40dc883b096e 0x1eba0c6c7ed0046)) (q (w 0x20cc4318c8f009a 0x1a1c25b88db038e 0x25ec28185170662 0x17dc0088023100e) (w 0x14740f1404d81e6 0x20a4107883b08be 0x10642ac804d108e 0x44271857b0a36))) (q (q (w 0x8c41c818d1092 0x20ec1a58c728373 0x5e43e9807d041e 0x4427181b90abe) (w 0x6e63f680231072 0x147428c83ef03c5 0x211c26c845f0a42 0x13407981511076)) (q (w 0x146c3f687d30402 0x6e42b1855d02f2 0x44271857b100e 0x20e40c688490aa6) (w 0x171c274404d8046 0x20e441d842f00a2 0x236a0dcc04d0046 0x211c13284a30a2e)))) (q (q (q (w 0x1fb40c384b70226 0x138c2bd88071086 0x20e40c688490022 0x6e424a804d0046) (w 0x1534100404d8a36 0x138c0dc804d0abe 0x1360c688490022 0x20f20c6c9d305bd)) (q (w 0x71a017c04d005e 0x20f4008850d09fa 0xdec66441b9809a 0x1134476810f0f5e) (w 0x143427e81b911b6 0x20ec25987ed12ce 0x44026883d005e 0xd941d04011900e))) (q (q (w 0x171c3d78077078a 0x14dc64780a1021e 0x71c46d844d11da 0x143c28684fd108e) (w 0x20fc011880709c6 0x27e2017c4b70022 0x44c09583ed0766 0x32a401784b71882)) (q (w 0xdd45b887d2805f 0x207439587af0cba 0x12dc089824b013e 0x2c8c40283990d12) (w 0x136017883d0022 0x20fc0268b09108d 0x20e4017883d0022 0xbd4145404d8046))))) (q (q (q (q (w 0x28625b80f1149a 0x12dc02682071091 0x149406b404d8732 0x210c30d87b50036) (w 0x210441f8575092a 0x20f4008804d188e 0x303c5e7401b805e 0x12dc00880231066)) (q (w 0x1ebc23988e481af 0x211c05080d70736 0x1a1c25b883f0bf6 0x442f2801b1092) (w 0x310408b401b809a 0x1f4c03e83c90736 0x20fc1f58a4306ca 0xbc41e84b70022))) (q (q (w 0x179462388410036 0x6e107804d0022 0xc7c67f879d1a3d 0x16ec423402f89da) (w 0x20fc10783fb08a2 0x6c27184b70022 0x13623289f88037 0x1b2a00dc01b0fd9)) (q (w 0x1bbc38a83e70ffe 0x37416040a18a1e 0x2ae05480aa81af 0x361c45e85210109) (w 0x10ba042c05106ce 0x8c008801b1646 0x1bbc23480888023 0xfa200dc4b30a72)))) (q (q (q (w 0x11942b8402389f6 0x1405f89548113 0xc5c1d14005855e 0x1b1c56a86c8817f) (w 0x3061a280c0822f 0x391c6c083411b31 0x271c30d8caf14d2 0xc7c23e41b98d1a)) (q (w 0x1fdc1dd8198838f 0x1d6c49c8ab9082a 0x18fc150828f0f9a 0x6663fe898f0c82) (w 0x83411480490b61 0x1ad455587550c92 0x2da2024c31f1636 0x25444641e38c32))) (q (q (w 0xe640df420190fe 0x1f6404a87da841b 0x27cc5cc86ec812b 0x87610e8010841f) (w 0x8f620584070789 0x92e32d867105b5 0xb720d7c1af0021 0x161a073c0e70576)) (q (w 0x1dc097428b8906 0x127c028429981ee 0xbde2ec802a8583 0xb6e32c866d05b5) (w 0x7ba034c0690021 0x86400842fb8a52 0xbf640281f68433 0x195434688fb1769)))))) (q (q (q (q (q (w 0x35cc3c187bd03d2 0xabc0be87550eb6 0xb7a0cbc197032a 0x31c4d6431381fa) (w 0xd063008b06818f 0x4540acc02502b1 0x12e41c0434b91ba 0x1f6c06f87d886bf)) (q (w 0xe260bc87f686e3 0x3ae09c80eb02a9 0x138c1a786391379 0xe2e21d856d1282) (w 0x632187c515061d 0x6362768d1f062a 0x104212bc05104ad 0xe243e643938daa))) (q (q (w 0xe5e2e488368713 0x8ba102c5ef0409 0x12e4009422f8bde 0xc2e2a4830a8027) (w 0x48a037c06f082d 0x16d438d41238966 0xe964e780508743 0x15fa13cc4b704f1)) (q (w 0x17ac0fe43a98d0e 0xece2f583e483fb 0xef200bc0170865 0x17a415343bd8c46) (w 0xf0e342858a854f 0x352a1e2c68d0e39 0x6540be43cf8baa 0x6a60e881a882fb)))) (q (q (q (w 0x420e8c2a50021 0x177c00841a7834e 0xf4e2f18010854b 0x421eec5e10021) (w 0x1fc00842a38546 0x206040801080ff 0x4203ac0750021 0x194008407180e2)) (q (w 0x1b6036801080cb 0x420d6c1ad0021 0x76c00841d983b2 0x7760ee801083b7) (w 0x420d5c1ab0021 0x1e400841b18362 0x82e105801080f3 0x420fcc1f90021))) (q (q (w 0x85400842f385e6 0x84e1098010842b 0x782008c2170021 0x79c0dd41e183ce) (w 0x85e0f385e48377 0x2c20f3c1e705e9 0x6bc2ce40b18bd2 0x94c0dd42f58bee)) (q (w 0xf220ddc59d0b2e 0x23aa129c4b70102 0x22e21e4c1b1007a 0x169413040c38186) (w 0x9862af85630832 0x16e21f1c5ed05bd 0x3121f2c3490c5a 0x3f4592815f065a))))) (q (q (q (q (w 0x57e3e58246818b 0xfa625583ab0949 0x14942aa80971271 0x68a04bc68d09de) (w 0x1c04085873d0006 0x33bc18b831d0e0a 0xbb40ea82c90596 0xe15782eb076a)) (q (w 0x202085c4ed19fd 0xb2e096812b03ce 0x2b60d8837b0159 0x2600484bd09a9) (w 0xbbc4d680471471 0xfd629d887087db 0xfee40080310fe5 0x55e24a815711b1))) (q (q (w 0x6a2202c06903ed 0x2f4c0fb41a98bf6 0x15e4067842b0806 0xe643448b690bba) (w 0x100e4618c58819f 0x100c5fb8501027d 0x4440a3413f86ba 0x51e2ec81a88223)) (q (w 0x6a62a681130771 0x223a203c4510f29 0x2d4458e440b828e 0x37f457286190ca2) (w 0x275c07d4411839a 0x10561138a4f01b2 0x105e1ce81dd0b7d 0x89e43480d9044d)))) (q (q (q (w 0xa942bc81b113dd 0x25c45be8a468833 0x10a640280ce884f 0xbcc16b442b9122) (w 0x4c40f380f6885f 0x84403944338256 0x6b416b4211839a 0x11cc49e443981ee)) (q (w 0x8740f28218888b 0x8761f98d7083cb 0xc1c44b88930371 0x34aa0dcc5cf092a) (w 0x2d841a1831b159a 0x21ca1a1c2af0d1a 0x138c52e4459807a 0xf143588235062a))) (q (q (w 0x1d6c1bf80b104ba 0x14cc1ed82ad056a 0x24a435980f30a4e 0x15ec449881b067e) (w 0xe940dc88910af2 0x17d401585c70d1a 0xc1c44b845908be 0xd0c62d40b1892a)) (q (w 0xc8c06085e718a6 0x116422f85f50162 0x6e434688930af6 0x2c624a8307112e) (w 0x125418383ad112d 0xd0e18c82f88373 0x16441d8818f085d 0x3b42fd83f70baa))))))) (q (q (q (q (q (q (w 0xc5407986230d1a 0x24a4444834305f2 0x2c444781b9067e 0xc1c44b88930d1a) (w 0xbdc44740b1892a 0xb7c1f185f710e6 0xbcc0e282eb055a 0x331c44740ed85ae)) (q (w 0x69c0da8289038a 0xcf40768247031e 0x97405888991036 0x97440d80f30c4e) (w 0x2fbc0638ab481db 0x6f408a8355159a 0x1162063c33d055e 0x31a0dac5db0056))) (q (q (w 0x225c44980ed063e 0x245a076c495060e 0x4aa0dcc029004e 0x107424d4289920a) (w 0xf420542f7893a 0xd0e6248873120a 0x1d410580e703ed 0x1ddc5a6420b80d2)) (q (w 0x5ea148c291172a 0x225a1bfc7510e6a 0xd0e24a83070686 0x12541838823112d) (w 0x134c08a80b2874b 0x11d401281a30e7a 0xc7c4498239055e 0xe9424a8307112e)))) (q (q (q (w 0xf4c2cd40b38686 0xee2053c0a7081a 0x21c0468d8504aa 0x8dc0ef80a70fba) (w 0x1e1c27184f7028a 0xabc23a80d9004a 0x3b405888991126 0xe940c7831f0dea)) (q (w 0x2cc4bc888f0686 0x29e24a8307112e 0x6bc179832d05ad 0x84c10582148167) (w 0x8d4372827704fa 0x18ec33a80b3164a 0xbcc27c841f084a 0x2c444c881b035e))) (q (q (w 0x3cc24a83070dea 0x6d444780a70bee 0xc641bf40a7911e 0xfac4b48c4a8167) (w 0x19043cd81fd0aa2 0xd3c1a98759159a 0x17ec2ea8b930642 0x21cc4828414828b)) (q (w 0x225c05385d50056 0xd620d1c495060e 0x19b414e89b714f2 0xb5c1f182f30cce) (w 0x63c0528a50836b 0xc7c0a280f3036a 0x226444981a3062a 0x21cc37a80ed0162))))) (q (q (q (q (w 0x29c2fd85d50056 0x29624a8307112e 0x276a032c06517c9 0x14fc02a40a7839a) (w 0x12e40b7408f811e 0x22c0e8825a8163 0x16620b7c1ab01db 0x68e33b860f0356)) (q (w 0x1a6034807503ed 0x61a0d5c0a51101 0x14b20c3c02f09da 0x6b416f41b5834e) (w 0xbb43a181f7055a 0x77e32681050232 0xd3c373868b03f5 0x107447b420b866e))) (q (q (w 0x38e41fe84311272 0xcf437686190c7e 0x131428d83370672 0x21c03880b48427) (w 0x46432281f70876 0x1bb455b86191a72 0x1534343833706a2 0xc7c276826080e3)) (q (w 0xd6c11c86ce842b 0x8e6015899910d2 0x200212ac2051159 0x8b2130c02b030e) (w 0x23d445442779042 0xbb606c8cd884fb 0x1260248601131d 0xd0e377869b0cbd)))) (q (q (q (w 0x1521a9c2f30b85 0x2dc05c808d0132 0x2de360848e8133 0x12d403482ed10d1) (w 0x8c31b411f823e 0xbcc0da824685db 0xdfe30c8b1c836b 0x154228823d0f29)) (q (w 0x128c25385490cba 0x21a4132893d062a 0x36408d80e501e2 0x46e25b8687000e) (w 0xb2c13283df00a9 0x1c2a184a90226 0x99402a43a5896e 0x99625b85430226))) (q (q (w 0x2d221d8c2a11395 0x15d44998b4b19d2 0x6621dcc2af13aa 0x6e406b8ad10862) (w 0x1aec3aa87410772 0x61c434857d062e 0xabc5f784950ffa 0x41455b4199954a)) (q (w 0x2c7430c8185045a 0x3741da83370672 0xabc343849501b6 0xf162a687fb0ffa) (w 0x15d42318abf0019 0x1c141edc00304fe 0x66467786bb069e 0x2fbc34d83c510d2)))))) (q (q (q (q (q (w 0x1b443fe87fb04c2 0x1fdc38682af092a 0x1bbc0914199874a 0x138c0ff804c8247) (w 0xc7c41182cd0f0e 0x48c3fd880117de 0xe940918255055e 0x36411841998332)) (q (w 0xb2a130c11310d2 0x46e25b81310236 0x46c098c31f10f9 0x1fcc040811304c2) (w 0x4c408f411b8332 0x66408d87f30246 0x15d449987028237 0x36c157823903ea))) (q (q (w 0x9dc367412390d2 0xed419c80db0eee 0x11fc32784d68263 0x110c10788c706ca) (w 0x191c1e98cdb0ab6 0x90c30c861d1106 0x2540988185125e 0x1a6c091817906a2)) (q (w 0xed40c7814b066e 0xabc4348999030e 0x48e166802b110e 0x10c4568848f0909) (w 0x245c1dc819f0372 0xabc5f787550e82 0x2b444c74131954a 0x754023836f0b6e)))) (q (q (q (w 0x374114822d16d6 0xd34001404781b6 0x245c1dc8131033e 0xc7c0158aa5008e) (w 0x1d04677876d0d76 0xc741578bef0eaa 0xed41ed4047862e 0x1aec3828047069e)) (q (w 0x1b441578bef19de 0x2214091802b110e 0x22a2023c02b1102 0x173c44888d909d2) (w 0x11e02385c718fe 0x11a091c1ab0fed 0x21141e540478236 0x1bbc2348465079a))) (q (q (w 0x25fc0954131897e 0x4c41578c9d015a 0x220c1e984bf0102 0x4c606f87f501be) (w 0xc7c0ccc4770295 0x37c4418131062a 0x52c18087f48263 0x173c06f8131038e)) (q (w 0x11e08d804705ce 0x27fc23385af0939 0x9ec0ac88b9030a 0xabc4348999004a) (w 0x13fc02a41318aa2 0x183c07641859222 0x744758185164a 0x1c48b89d5031e))))) (q (q (q (q (w 0x5ba076c2af10ea 0xdec34c416f8c1e 0x2c940c288eb0792 0x1d0407680d902de) (w 0xc5418e83170eaa 0x21e40038cdb0262 0xabc5f788750102 0x1a6c43b8b710fb2)) (q (w 0x3b643e88750cee 0x137445c822f0565 0x21a44cc80250696 0x2d8c1c881368263) (w 0xabc6b187030466 0x9c1b641378e5e 0xb14683814f07a2 0x33bc3aa876d026e))) (q (q (w 0x15ec43c8131062e 0x15445f781b70aea 0x3b443982af125e 0x34ea076c87310ee) (w 0x33fa098c3350aae 0x9ec27781378c0e 0xe4417b81311272 0x56406184dd0672)) (q (w 0x2fbc2a880250696 0x3b4157882308ea 0x46c438887710f2 0x11c3f9804710e6) (w 0x191c30e879281db 0xdc426182a10c8a 0x15a4398843b08ca 0x1e1c46e84e30672)))) (q (q (q (w 0x3642a082cb020a 0x208c23a8bef004a 0xc0443e831f055e 0x11c43b8879097e) (w 0x11c3f980ed0236 0x46e1e980ac81db 0xabc13d81310529 0x4c623a8823004a)) (q (w 0x11c43b85cf01d9 0x91c3e58054808f 0xcc466d816f134a 0xefa076c69b0d0e) (w 0x2e40ba844f08aa 0x2c7455b8d390232 0xd5c1ad8337050e 0xa6422240b98d0e))) (q (q (w 0x12dc089820711ca 0x1c023814f85e6 0x1d0c1cd8c9282df 0x67e16c82d70ce6) (w 0x3b63e680ed0ff1 0x1541d783750e85 0x1f7c057807f1946 0x3b2057c3310b6a)) (q (w 0x16d434d8b71000e 0x7561b282f481db 0x1be40fb811907d1 0x19c433982bb05ea) (w 0x7449e41f587a6 0x24cc22e89930956 0xce415a8c6103be 0x2a945a580b90666)))))))) (q (q (q (q (q (q (w 0x16d434d80070d0e 0xcc42a685750f22 0x15205cc07f0c9a 0x96c65182078c26) (w 0x2c940d381d10116 0x2e403881df156e 0x1a6c003868700fe 0x1934198854d0b6a)) (q (w 0x5bc07687cd134a 0x11c2da869b16e2 0x2f746b68b2480e3 0xc1205cc0070dce) (w 0x5bc02387fd00e2 0x5bc3fd816f0fee 0x3b6179827880e3 0x1d3a0b7c179184d))) (q (q (w 0x13b458d86a70e7e 0x63433481d4845b 0x6bc2fb81f50172 0x1fe42a6807f07a6) (w 0x3b4343822d0712 0x15d41ff8b0a8173 0x2c4c2fd86b70ff6 0x1cfc58d80ed0172)) (q (w 0x53a05cc6a709da 0x1bd405c87f7000e 0x1c602380710d4e 0x91c2fc87cb080d) (w 0x1a6c0c781a71896 0xc4435c83310b6a 0x220c40b80b985e6 0x6220a7c02b06a6)))) (q (q (q (w 0xb8c2fd818d81b2 0xd4c441814f0296 0x1fd4015888105e6 0x1c40158885008e) (w 0x1e6c1b1864680e3 0x189c16f414f8d82 0x6b415888630752 0x1df43a1821b00aa)) (q (w 0x14e41c68ca903fe 0x1c402384b3000e 0x20417986c283ab 0xac3fa41f5897e) (w 0x11c03881d503ea 0x8640ec81e480e3 0x75604082f30a5a 0x6bc00385c70e1a))) (q (q (w 0x1c6038804718fe 0x1c402380ed0fe5 0xf4c0d781d481db 0x13bc00e862883ab) (w 0x15dc58588eb09ce 0x204c05c887d0252 0x3cc179887310f2 0x75443a81b70aea)) (q (w 0x21c440980470102 0x1c443988770b9e 0x2e603887f301da 0x2e4076c1f50fe5) (w 0x622023c071008e 0x11f42fd8b13058a 0x73a038c8010ff2 0x2fd461b40b988aa))))) (q (q (q (q (w 0x1ad43008a2d0c92 0x13b468f87630d6e 0x2f0c1568ce0836f 0x269c33b80550826) (w 0x94c1bd82fc839f 0x21840ee839907ba 0x13a40e7880083ab 0x6c41b541cf8fee)) (q (w 0x8d423889ab03ee 0x269c33b81a300aa 0x76c0ee857907ba 0x7540e741b190c2) (w 0x15e44308c5d0386 0x73e1cc83dd0d0a 0x2fdc185894d00a9 0xe641ee8081096e))) (q (q (w 0x1b3436f824c83b3 0x16fc32d86711b1e 0x21ec34d86850b82 0x19cc12686cc8433) (w 0xcdc08283c30cba 0x8640e189ad13fe 0x153434d845100aa 0x319a10cc9a510f6)) (q (w 0x8641cf84010cb6 0x1c434d854d07ca 0xe641ee87f712a6 0x11c00381cf03b2) (w 0x19cc43d89e680e3 0x27ac2a383e5164a 0x68c4d3845100aa 0x13a462e814b0d36)))) (q (q (q (w 0x11c1ee80070af2 0xc920d1c0710246 0x21ec3ed82bf04ce 0xe7430c862d0762) (w 0x31742e085bd08a2 0x9020e7c3dd0d0a 0x2ec1ef82a303a2 0x363422a808d06ea)) (q (w 0x1f6c200845113d6 0x20432d866f16e2 0x24c120422f8d36 0x414488805507be) (w 0x26b44ff887b066e 0x11440e181dd03b6 0x52c1178c5d039e 0x1c0158887030e))) (q (q (w 0xfe2049c04707ba 0x42c2f380db01ba 0x14422f83670582 0x1fd20c3c5d51106) (w 0x68c0c3802b0126 0xd82038c0710246 0x29cc21a84730096 0x12cc51b8399041a)) (q (w 0x11a44d382d08097 0xdcc66282d08127 0x7dc2cd80d1019a 0xeec05684f70256) (w 0x11d416380d9031e 0x52c18f82af0102 0x12fc2bc8c5d0126 0x11c1ee80710096)))))) (q (q (q (q (q (w 0x17041ce8093800e 0x11c1ee85790d0a 0x3340ee8092819b 0x11a40444093808e) (w 0x52c37788310046 0x24c44185d5038e 0x11c1ee804b097e 0x1fd403880df000e)) (q (w 0x1c02383dd0096 0x1a2038c07101be 0x2260968133021a 0x24e00383dd0095) (w 0x69c0fc81c903ed 0xc4421c824b0572 0xcc407983a10d7e 0x1c4003804705e6))) (q (q (w 0x8d43168cde819b 0x92c15c81a703ee 0xe8435f83110872 0xbcc342833101e6) (w 0x1c08380cd01a3 0x6c2066c071008e 0xf74342857918ba 0x7743a186a2821b)) (q (w 0x31742e0862d08a2 0xe641ee868518ca 0x17e41b288c0830f 0x17dc0d1c5990b3a) (w 0x2ba0d8c579035e 0x269402a40af934a 0xc4a0e3c44f08aa 0xca42c68385031e)))) (q (q (q (w 0x15cc0e383c706ca 0xf7403f81870ce2 0x11c08685b50732 0x61e0388331000e) (w 0x71e036807903ed 0x2dc405781870f99 0x11c08685b50d36 0x254c03880cd000e)) (q (w 0x3340038047021a 0x22c0e880ba815f 0x2bc06687f6821b 0xdac0ee81f6815f) (w 0xc12066c8610bee 0x6c2057c071015e 0xa3c3cd4187854a 0x68439e87530e02))) (q (q (w 0xa436086b70d56 0x2c4c5e085fb0b02 0x2c6c3fc89531676 0x6c635384ed0e7e) (w 0x1c4023818703b2 0x3320e4c0af09da 0x1a145d540cd8c9a 0xa8408687dc839f)) (q (w 0x186431f86410876 0x17ec32681c7039e 0x69c066888f17d2 0xe642a683e5135e) (w 0x1a9c37a81c907ba 0x11c3428007015e 0xf7406840af80e2 0x1c028814b0fea))))) (q (q (q (q (w 0x3360578071008e 0x9c6c383910109 0x21644182c106ce 0x13b42fd818d0aed) (w 0x61c04281b105e6 0x1c402380cd09da 0x2160578123015e 0x1bbc2da883105d9)) (q (w 0x11a057c5390d0a 0xada049c0850126 0x214049807103ea 0xd2c269871880e3) (w 0x1fca042c02501c2 0x24e038804703b2 0x274475830f057d 0xf940ba817310f6))) (q (q (w 0x137c09940cd800e 0x4ec06641339856 0xf940038b25046a 0xce440a83b2819b) (w 0x290c1d885610336 0x5e4150844919ca 0x22c03284de8277 0xf94066832503a2)) (q (w 0xa8c1204065800e 0x1d2c08680bb09be 0x151c02a8455011a 0x204003830f00ca) (w 0x21c42d181570802 0x19602380710126 0x14840fe893f0c85 0x158c19c831d0d76)))) (q (w 0x3394101835b0ac2 0x1f640bc82a10892 0x11c2d186d100ca 0x21cc049887110f2) (w 0x6580e2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,2150190463861488566461502010540072),(2,32040297594293682069217299),(3,163),(4,70126184003809827041116293),(5,1040455223477985427),(6,50583239294995),(7,117112150016204),(8,8560081975006121230376),(9,140752589594829),(10,37782842987066041464700932),(11,1148539960636350516),(12,15101255893),(13,1148557008301686999),(15,468400752277233669),(17,139103322218702),(21,6980034645),(22,4058752127208774164559),(23,563005485268770869),(24,16980287575),(25,139649050722388),(26,15053106172381310492753),(27,139647976980564),(28,70126110225840184721842312),(29,65287639629436765950222345),(30,15369674905),(32,5838544903),(35,140203169316904),(36,1393944955634522045308424220505141133590249516),(37,9408884439714115543202),(38,123709823860951),(39,574473397201542205998965735476),(40,8322211925),(41,345767763258634889695437556463690940997638),(42,14631420108),(48,262474421378372918072592973828),(50,9408979011457125883944),(52,84122438541352),(54,9195020328),(55,882795697186939013),(56,140201960316968),(57,8191327264452576600105),(58,84121834528808),(60,9195003944),(61,69826371182633),(63,9731907624),(64,10268778536),(65,140202833780944),(66,32039633511507028324032530),(68,972878684850651176),(71,9445746398265492545740),(72,69825968529449),(73,140202162683944),(74,1139528367697166352),(75,21104029996760719920057772523102093356),(76,8043717261626612711559),(79,118757524684933),(80,9408979018055069393058),(81,15101239429),(82,123155570753623),(83,495453140528119849),(85,44534247596041),(86,76170886956377526894633000),(87,77078356093389130331078708),(88,140752589668565),(89,309517049897614463419134779408),(91,2535568626940816203273825813921836),(92,14631444625),(95,262461726402802794112951140356),(96,69827176079407),(97,378347999841009668),(98,9408699754191275466804),(99,477429393284046895),(100,64682217277294277523054633),(101,69827377856572),(103,9371986446866953461906),(104,631425893153964236279717986344),(105,619044377583625476291825983541),(106,117661972979867),(107,55531041890309),(111,15100207189),(115,9002839860471919697972),(116,972894629849669768),(117,120958896726068),(118,1013426470028476456),(119,117107988783156),(121,10268876852),(123,84122639835188),(124,8560329696077518274695),(125,117108257234996),(126,10000310324),(127,14899929301),(128,14295408692),(129,1842040974185308206),(131,138548733771828),(132,3911164655021572136998),(133,563009333559468085),(134,936843839980765224),(136,10268893316),(138,4161183751),(139,77380587633871626777886892),(141,9298190418837270208552),(143,77077323003623815736893480),(144,3910988990995329368068),(145,15034138720),(146,56629546786838),(152,309517050045350568138069418024),(153,7969822186296333893716),(155,563005484933161013),(157,57181450543121),(159,9408825884671951413410),(160,118759605084295),(161,959349193935314996),(162,311998672742943441457928060961),(163,7969952775289411379241),(165,138552828133500),(166,14295408774),(167,2535568627545315970525646723334188),(168,77077212084469148891095092),(169,959379433189441681),(171,1139494275454263349),(172,378322711207911430),(174,1148548762098589886),(175,77078245480468783993995316),(177,137454054760658),(178,572014334193319983),(179,118207768854673),(180,69825900986415),(181,6612323053149434420283905973493782),(182,563003284902903825),(183,6510313489),(190,262469584605138265085242023954),(191,16913375373),(192,68726725288027),(193,20771337609743962300750492118846324740),(194,1148530067917422737),(195,69823915254531130474790952),(196,563009333559468052),(197,1144041314314805454),(203,11419163622717615232322128887139444448241444528165),(204,77077470622645946993311868),(205,57180980633648),(207,609140251994726333643394154548),(208,10773132750418941878276),(209,604184865318429912086008791125),(210,10773348927599370608644),(211,95118829191208),(212,1153061706769203353),(213,123159664861280),(214,90718635196456),(215,125905154768936),(217,999917325649125521),(218,9408623192997743722536),(219,2535558723118159802877925713395716),(220,4630945797),(221,604184865318429929678664278057),(222,34088887427113),(223,1148541614467727558),(224,67076786659347),(227,9799016488),(232,97318390079528),(233,8523849831),(234,1040457422433624104),(235,8523409190178344083509),(237,127005338427432),(238,127004801294376),(239,73752407943203821998997544),(240,95668719894569),(241,127008962699375),(242,70126183868674899044253736),(243,12415574057),(245,9076811514592278274198),(247,262472306053458110236139708460),(250,123705326207016),(251,9798992004),(253,563017030140862524),(254,38085258954455229361668140),(255,140202833830103),(256,1144053407936053374),(257,385056),(258,8389484597),(259,1139541012484047021),(260,1098998720098902164),(261,5192928282311991996142401607950369),(262,1148544913673740498),(263,631424986976139913159822000214),(264,7969961783588312039465),(265,347129557624005315022095648628235515330623),(266,563003285439946784),(267,128108541542441),(268,42374274389747918948953103170719203381),(269,8302034752147771941026),(270,311992929976338372197874278478),(271,1040453573605990511),(272,53330340814865),(273,1806001728584532012),(274,125909182669013),(275,65289853135172510507565109),(276,1787975784867209222),(277,12416385065),(278,563004935512956960),(280,968358042591723573),(282,102266259734690),(285,936844939492425864),(286,1067471872701546632),(287,69825901322327),(290,21103725760616665366321801553984733228),(291,1148513574035144756),(295,8523595823),(296,1013431976714698905),(297,8560257632985922347048),(298,16912310325),(299,8322375767),(300,990895281846394932),(305,972861642219094162),(306,140202162618521),(307,84122639843460),(309,123709353992340),(310,7449518127),(311,73752924452052736723288116),(313,1013427027905290292),(316,118209849270324),(318,126458937704550),(319,1252047979570151442),(320,32988906004525),(321,139654017433743),(324,5645379307872216416340),(325,21104029996758604115365469389788381228),(328,1819512526862622758),(329,10134478901),(330,3468379745207820918788),(331,1035947774888738918),(335,486445940870553617),(337,97318524297256),(338,128108608659496),(339,37782953514402599168942084),(340,309517956887257701553426268201),(341,77078245480481431263625366),(345,549493036447866899),(347,123709421158552),(349,12013690932),(350,1144038014773264510),(353,8523833382),(357,972861642219094069),(358,46733271146501),(359,101716839407668),(360,8302016735550037934284),(361,139103523487844),(362,8449568142649289932933),(365,1130506872912248884),(366,9002839868169239298100),(367,9002857882567748780084),(368,101166680678452),(371,1035951623716372582),(377,101715093651496),(379,47834259382294),(380,8523849788),(381,2576128491969815601956484855357484),(382,1040449721691324548),(383,4686036002956542386229),(385,120410818969748),(386,16912449588),(387,139103255052384),(388,70125999554385141145075847),(390,1144036362820960398),(391,139103053660244),(392,1139511871801598004),(401,69827377405997),(402,9335043388883439091857),(403,1098981124422664244),(405,999912929481638033),(406,12684992564),(407,9445872477611964604468),(408,16980090932),(413,1044953874766004359),(416,4686036001857164935245),(417,140204712927284),(419,127008962683044),(421,378336457116655637),(425,8449572640197643239464),(430,140202162692303),(431,134155519828115),(432,950348591616016516),(436,828746454142197769),(442,13758505095),(446,1031444175731146949),(447,9408965499558934593647),(448,1099002018633785491),(452,123155504037921),(453,77379554490038381133307937),(454,123709958062285),(456,53332421566486),(457,1837536825943253055),(459,56631627538511),(465,32038674240281149647765508),(466,140202162200629),(467,8560320682276428357652),(470,8523849781),(471,9408979022451773505684),(473,4095636594410694066220),(474,387356301359226901),(475,69825901346857),(477,15101305038),(478,4686036005705858367546),(480,572004437380735012),(487,68726255484964),(489,15638241320),(490,468396903785209861),(491,9372085527150213128245),(492,12819161110),(494,15638257704),(495,923326994321678470),(496,70126220933327874010636341),(498,1148544913606688943),(499,1148557008301646014),(502,262464748717378853932852461572),(504,57179973722149),(506,1013432525932642388),(507,68727664648261),(509,83571205922900),(512,140203236384913),(513,118761551675525),(514,689131016531509288),(520,631424986090592554350415495209),(523,1071984270166253608),(524,1040457422299242536),(525,2535563675180585261253537869168681),(527,1112490274037334068),(528,1013394038865428615),(531,65289927034751440615432254),(532,9371986446866953461913),(533,628942759225260357918166663264),(534,55529364168745),(537,7969682573058013962281),(540,6936804518167793008680),(543,436900846203306001),(552,16980353230),(553,118207768854581),(555,8302016734450324480084),(562,15101280465),(570,8389042196),(580,1013430326977044532),(581,990910679573102740),(583,267426484357400283168182239276),(584,125908847075475),(585,9261364524272049627284),(593,999917878962077846),(608,563001636575420442),(611,76171329691790631067328708),(612,113811265822856),(613,52232909922324),(615,155037515333659),(616,6912548900),(617,213862125658156),(621,118761551667353),(622,3468379745205874638852),(628,8560320643241886785589),(633,8191322731717636309137),(636,950360687451996212),(639,1148531717184864401),(648,1130524467044843668),(663,38085074455495893823635532),(664,69825901010985),(670,9335178527112722612397),(673,14430101657),(680,57181517570055),(690,8523409190179820552345),(699,6789068420596221313076),(706,1040449725718012039),(711,32040076400016677880995856),(713,68722496970784),(714,139102516609076),(720,34088216289321),(722,68725852823612),(723,103363959160884),(724,68726255165485),(725,127008492937369),(726,17114554581),(729,572025879132758064),(730,16980549684),(732,9408911461311812714686),(737,8449572657244570042420),(742,463926289976598566),(744,140203236450457),(755,47834259169287),(758,16443416628),(760,56628405936150),(761,626473226745130290490632544289),(763,16443547700),(766,1819512526795538464),(767,77379960331966627763953717),(772,32989308690452),(773,47832111587335),(776,1130522268021071924),(778,8523161632),(787,103915527094324),(788,32039855012066195602448388),(793,8523395679932775022742),(794,1031442526463115316),(797,1022418281489924148),(806,14429610036),(809,134698496589876),(833,6789090951241091022934),(842,959382179619577908),(843,9335178530961013309619),(849,77077138351540447627845684),(850,140754468692020),(852,140754468642868),(854,139102516428953),(855,9335097462319832473652),(861,1842030525804879918),(862,140752589611215),(863,139100570148916),(864,68726725238869),(866,828746454008995975),(873,69827176153135),(880,7895895594564756512854),(885,9335034403677772824780),(892,1044961022799028276),(893,216055242866692),(895,262472608211103519599451611182),(896,1751958533056086060),(897,222652312633348),(899,76472860044287356850700340),(902,15436284009),(904,3318025),(905,3350793),(906,1148557009174143191),(907,972895729361297544),(911,3318037),(912,14832804046),(914,972861642219069573),(915,572016533283668015),(919,3318043),(924,8560329651540653170750),(925,3318049),(929,10000318516),(930,8449455563653923258420),(931,77380661294670157846200361),(932,69825498570814),(934,314474552821487180410968842286),(937,1751958535203831884),(938,1783483730447679532),(940,1819512527466643500),(941,1842030525603495980),(942,37480611392548597437677612),(943,1153061709319823535),(945,68725584339004),(946,1026904286313349180),(947,6308945939),(949,1139536064413335652),(952,8560329705424642769032),(954,8523669598),(955,222108462866476),(956,3318087),(958,123709487611956),(959,1824016129241759820),(960,1783483732595425356),(962,224307217989731),(968,57181517660207),(969,4612176960270029504558),(973,59380607868976),(976,3318111),(982,9372080965826292457557),(985,37480722248671019093557292),(991,9371513496330056687701),(993,1143994578694602878),(994,963850593599782998),(999,9261373532570748764310),(1030,567041827846159105529970335794),(1036,69822545518633),(1041,8389042212),(1045,53330475032593),(1046,562979093835259945),(1048,1148557008704381135),(1061,123315045764145496264917068),(1071,262461424171356899302904479748),(1072,127008962699430),(1074,77380587534781988810170516),(1076,4026966036),(1079,792729751416569992),(1085,139100905914530),(1092,8523825262),(1098,1040491),(1113,139103656788055),(1117,69827377741886),(1123,1112516666678870180),(1125,314468808652767403370537435142),(1129,8254898198),(1130,8523595798),(1131,1013422079700615318),(1132,139103657705574),(1133,981902929958592674),(1134,4161183766),(1136,1143998428126150782),(1137,69825498259473),(1138,1148536666665402521),(1141,954847243776589908),(1146,139103657795686),(1154,119307280056404),(1156,119307280056406),(1157,7932847631706153353351),(1160,140202430939286),(1161,2576175538225186111841110199746604),(1163,3557064724),(1165,572014334193623081),(1166,9003002018649834406093),(1168,69827377872958),(1170,7969925792727800356997),(1171,122060287959175),(1172,8523825246),(1175,55528894382125),(1176,9372085529907583221948),(1178,4685968444013792444464),(1180,32039854985043497118449708),(1182,968383332164452484),(1186,139653278580841),(1188,84122639433780),(1189,68723033874473),(1190,1044953874564694152),(1191,1108004270019068039),(1192,118761551667347),(1193,15302066281),(1199,1134990675491397717),(1202,12683911200),(1203,1031448024155627655),(1205,69825498669118),(1208,69825901346878),(1209,9003002016997143945364),(1215,84122774044758),(1216,118761551667348),(1217,972861642219094161),(1218,8523235366),(1220,69827377479733),(1221,9224322400842373619866),(1222,1044961022799683748),(1227,76171329691790631067287748),(1228,4026966052),(1230,8523726870),(1231,563007134804443172),(1234,16980336855),(1235,1139538264443338957),(1238,4161183782),(1239,77380661402821424854696098),(1241,77078097897519443577815218),(1243,68726859538473),(1244,3837138962656239214599),(1245,55528894308390),(1246,69827377856604),(1247,8523259942),(1249,2576140873485902440573578494033964),(1251,8389607469),(1256,140752589545625),(1262,4949492321115697447272464794386473),(1266,1148555359436914863),(1269,140202498285778),(1272,69825297104934),(1275,108308070047826),(1277,972878684850536580),(1279,3557081110),(1282,68727664844892),(1287,936832844864536709),(1288,1139529467276443801),(1289,120960977436820),(1295,1153061709319774424),(1297,8560262142083107954821),(1301,68723637919785),(1307,127008694296791),(1310,468400752277250055),(1311,38387490413869084560539692),(1313,59380608016401),(1315,572014334193483838),(1317,1153045214564933848),(1318,118759605084293),(1319,68727664844860),(1329,1035944471051493460),(1332,69827377815646),(1337,9408852906269715513494),(1338,9003056068993060733037),(1346,990895283188695173),(1349,131407143362710),(1353,125358553505876),(1357,68726255165481),(1358,9261305965378909757502),(1359,860283745827127432),(1367,9445881522749001416894),(1368,131398888128560),(1372,1837526928593731665),(1377,4026867744),(1382,5838979091),(1383,8781695141206178537647),(1389,999903580948406407),(1390,139102651064468),(1395,468430992873930793),(1403,114361021636741),(1404,121501739794452),(1409,1576329145255452749),(1412,572025878931578965),(1413,68726255534148),(1418,8389484636),(1421,8389361723),(1422,9408965508355497582782),(1426,140200551743650),(1436,70126220825214540153864254),(1437,563007134804648013),(1450,468429892825489444),(1456,8523595835),(1457,47830500802579),(1460,130857387729111),(1464,9335178535351274446865),(1467,77078319285472674971369662),(1471,972895723387936791),(1478,68725181653069),(1480,108310284771426),(1481,8389492795),(1488,981897982156251301),(1489,56631627472937),(1494,14942434715138039472204),(1496,1004420928631717972),(1499,563007134804607024),(1516,56628070391844),(1521,990904630581035153),(1524,125359358812256),(1527,6912622639),(1533,876585),(1535,42374132388109497791028127430919815206),(1536,68727664902197),(1539,1153045214564909263),(1558,118761685311583),(1559,6912925781),(1560,76170296457907934541676668),(1562,1044942874816946247),(1570,828746454143213701),(1572,5839167529),(1573,59380540940324),(1574,1004423673317326988),(1577,67076786634805),(1582,1148545463832297679),(1588,3837377684775725506565),(1591,46732801286149),(1595,70125593703468927250366550),(1596,1062977070777933988),(1597,6778708053),(1599,15436906601),(1601,9740317738225044078596),(1602,8523849822),(1611,1139544861982810300),(1613,69827377766487),(1617,113809185407112),(1618,32038784961280735921094660),(1622,13429788191944442880044),(1623,69827377815614),(1629,1031443076219043987),(1631,123709823844559),(1633,8523317296),(1638,8523259926),(1640,60480119504937),(1641,68723033915428),(1642,55528894308372),(1645,139103590523025),(1650,6510067729),(1651,1108005919353659542),(1655,1819512527668027438),(1657,9335065929974743187652),(1662,68726725247027),(1664,1067478470777864340),(1666,37782842978067640652111918),(1667,257522057164271571864060805156),(1668,981901280825409620),(1669,9445872501804106219668),(1670,56628070391816),(1671,262474420013228281626552745988),(1672,477438192128532521),(1675,56631627259945),(1688,828746454143238289),(1689,9335151509363719110844),(1703,8523825255),(1706,125908511531156),(1712,7969682573058819367045),(1714,9408979023553500029150),(1721,5838782483),(1728,8523726907),(1740,314468810017979606455237853228),(1746,81073589989720068),(1752,139103053660312),(1754,495453140527947798),(1765,234199826416320516),(1770,563003285440184340),(1772,59380607877161),(1775,97318457409577),(1781,56629010014249),(1784,10133946421),(1790,495453140528185385),(1794,9445881521099197178046),(1800,549493033964576787),(1807,4161241129),(1813,68726724976693),(1817,8389115949),(1827,563017031013433421),(1828,262474118076930293647676858374),(1834,119989724911358835788398615),(1835,119989724911366532839579686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x674002c0050109 0xc7c41188690262 0x21c4032814b0117 0x21e402385a30126) (w 0x287a032c07110e6 0x24e3778553120a 0x26ba066c07100ca 0x2844d2875f040e)) (q (w 0x3340ab887107ea 0x168c00386ef1062 0x1c403280470d0a 0x19418f811e8143) (w 0x192c2f38e48819b 0x16a452781091c56 0x23aa084c31f0bf6 0x12fc040812b015a))) (q (q (w 0x3640848875054a 0x168c18f8475018e 0x334438887d10f2 0x28443e8065008e) (w 0x19603887f300e2 0x1b445d883e50369 0x1c40328047000e 0x1fca050c0710fe6)) (q (w 0x1c4032800701a2 0xa12056c04707ba 0x76c1a4809b0546 0x6d43f9409b8c5a) (w 0x19402380070136 0x147468240cd80e2 0x80c2b0835b0a42 0x5e4150844902da)))) (q (q (q (w 0x21cc43c80cd0fb2 0x2b443e80a110e2 0x19407640a180e2 0x123a032c0710142) (w 0x343d884e5195a 0xfb426987550452 0xce40c88195007e 0x17c42688d0d0822)) (q (w 0x7346888bef1bd6 0xa7434d86a7055e 0xe943fd40718bb6 0x1945fd854d00e2) (w 0x2dc4388805e80e3 0x65401f86770eee 0x1344686876b0322 0x23646888deb0be2))) (q (q (w 0x2fec14e85db00e2 0xaaa02fc0650d36 0x17c43438337020a 0x17c44883071bd6) (w 0x1b9a02fc0650d36 0xcdc08283870f9e 0x1a1c6f585f10e8e 0x28ac1058ac280e3)) (q (w 0x153403888a9063e 0x176c02f86f50d0e 0x2c6c02440a180ca 0x20b43b1810b17de) (w 0x52c44284ed063e 0xabc2ed8c490142 0x12602f806517f6 0x41468683690fed))))) (q (q (q (q (w 0x225c2f8829d08ea 0x79c02f80491122 0xe1c208404980ca 0x1a1c25284a30cd6) (w 0x3606d800c80bf 0x17c408284b300bd 0x1942e980490a72 0x17c4082805e8143)) (q (w 0x364089812c815b 0x79c47a88a908ea 0x19405087fb096a 0x17e42ff40a18092) (w 0x186419b86411c3e 0x1bbc14e8d65155e 0x11d418a8198819b 0x840c88d0f10be))) (q (q (w 0x34342688883007e 0x7342f88d1717de 0xb9c443829d055e 0x19402480df0142) (w 0xc92050c5d10093 0x346228818507be 0x2fa076c22910bd 0x35c4dd892f01b6)) (q (w 0x2fe1578cd5085a 0x35e18d869103f5 0xe642ee84010431 0x279433b8b710f9a) (w 0x2fec05f854d0ff2 0x1942ed8049000e 0x284400869b0142 0x85437a820a8213)))) (q (q (q (w 0xe8c2a689ad0d4e 0x35c4168b15001a 0x124342810909da 0x1fdc0328c6f055e) (w 0x79c2b241098142 0x20c4011801a8217 0x28440081090092 0x8e4dc89fe8037)) (q (w 0xce43bb83a30e06 0x28ac5fd82cd01b6 0x20b414e831f08ea 0x1942ed82af0036) (w 0x15e42ee89a68037 0x2c944c582348143 0x114402a853d13d6 0xf9443d84010142))) (q (q (w 0x19dc5b88095000e 0x1a6c44080650bb6 0x151c0508054812b 0x19dc06980950a9e) (w 0x1a6c05f88830af2 0x6c44380490d0a 0x13a204ac0651892 0x52c54d88830bba)) (q (w 0x6c4408049012a 0x33204ac0651892 0x31242ed86850a82 0x8c07640bf80ca) (w 0xce419e83a30eaa 0x36c06e894b037a 0x2fc0a5831f10d2 0xa7444385db0092)))))) (q (q (q (q (q (w 0x19400d8c49012a 0x1f8407b8d608037 0x249c02f847306c2 0x12dc2a6811311ca) (w 0x16d434d800716e2 0x19400d85db020e 0x44c484805e8047 0x125401188910a9a)) (q (w 0x8e2e880650bb6 0xbc46da833706fd 0x63c2684049839a 0x8ac3fd8331033e) (w 0x19401186870b6a 0x8c400854d0036 0x17e422886cc812b 0x16e430c862b0c82))) (q (q (w 0x2b0c1ac8315066e 0x1942ed829d012a 0x2fe34d801b0b6a 0xdd4066c40100a9) (w 0x269412382e103ee 0xe2411583e50c9a 0x6c0328007017e 0x20042a680950046)) (q (w 0x281411640238046 0xcdc28d86e70d16 0xa7434383590abe 0xa9c0a7409589da) (w 0x343430f8021017f 0x38cc14e80a709a2 0x13cc3f040d38bb6 0x2c54003811301a6)))) (q (q (q (w 0x82c0bc84ed1636 0x1a9c37a80950d0e 0x3b6032801b0046 0x82c07680d30ff5) (w 0x13b458d8b150d0e 0x8c35386f5012a 0x3b62a6801b00ca 0x1a9c03286f50129)) (q (w 0x18f415440958046 0x176c2768189090a 0xbc401f8dca81ef 0x71426583d503e2) (w 0x108c0fe86010a5e 0x13b46688dd90aba 0x118407b403f853a 0x372a07bc43d1baa))) (q (q (w 0x3dc00f8015147a 0x2c6c1058e33007e 0x1a1c24a86d1053a 0x1bd427685db162a) (w 0x19401185a30d4e 0x153400d80ed012a 0xc8418c80be802b 0xa742ed8ac30406)) (q (w 0x387c18c80d2807f 0x8dc05b8bfe812b 0xce419e81a9054e 0xfc04a8337069e) (w 0x7342688d0d0042 0x1a9c34386f5053a 0x134205bc5db1126 0x2a1416f40bf807e))))) (q (q (q (q (w 0x2dc3fb40d381fa 0x8c032801b1122 0x543fb85ab002a 0x2c741ec85c4802b) (w 0x8e337866b0d0e 0x6fa00ac54d0029 0x49402483870cd6 0x14e402f81050a72)) (q (w 0x14e41c682648093 0x9ba02fc015096a 0x6fa05bc5f7065a 0x14e433586a10436) (w 0x154170815e81db 0x1a1c11581ff0efa 0x1c259838d01da 0x5429c80650036))) (q (q (w 0x1d0c3a2401580be 0x3b61c6805480bf 0xbbc19b81050309 0xb7c3ed82ad05d6) (w 0x16d419883af16e2 0x1ada07bc0f30d36 0x2c6c1a7833d054e 0x84276803f012a)) (q (w 0xfe268829d1a1a 0x63c0e680f70fe9 0x312444085db09a2 0x221c00d803f0296) (w 0x19462480151102 0x1946248015110a 0x3de5098054807f 0x2dc43ed840108a2)))) (q (q (q (w 0x1a6c2da8331075e 0x176c00d80f3007e 0x540328c491102 0xeac53a8640820f) (w 0x15e42de85c10c32 0x63c0d141098bba 0x260c08481c303da 0x15e42ee86f912fe)) (q (w 0x4262ed8c490bee 0x40c0c9841b0b41 0xf3c0c086b719fa 0x220c2fd8bb7006a) (w 0x5bc58d87db0212 0x3cc083814b09da 0xfc34288870036 0x1fd444085db053a))) (q (q (w 0xd60328c49002a 0x7dc01fc2bb016d 0x18b41ce82470e86 0x1be434285bd0b82) (w 0x2fa083c5790bba 0xa742688d0d0042 0x41c2ee89dc817f 0x17dc05f88850af2)) (q (w 0x53c2fc85fb1106 0x80c1ad83210632 0x312414e8887000e 0xd0c0a580650bb6) (w 0x2fe00a801b006a 0x1e6c5c680ab0b1d 0xd3c15387631bb2 0x2540108339067a))))))) (q (q (q (q (q (q (w 0x176c14e84d11a1a 0xb444bf8910812b 0x15e42ee8c5d0df2 0x106c0c9899e8157) (w 0x15041c680ab1106 0x387c3b183370672 0x19462485db110e 0x2e82055c3430296)) (q (w 0x165c16783731366 0x5540bf80d50b32 0x177462e83bb02b6 0xd0c2fb85c30af2) (w 0x112a06ac68501e6 0x7143c481f10152 0x37643cd814f0ea6 0x220c2fd8b3b0d82))) (q (q (w 0xc54190831901aa 0x25444289090156 0x6c1a1814b017e 0x176c3fa8553110e) (w 0x546248035053a 0x6cc3ec401580ca 0x1c3688b711762 0x21f434d80650bb6)) (q (w 0x5443983a50ca6 0x384200dc0150fe6 0x1d6c070868b0f0a 0xcf400f871f0dce) (w 0x1c43bb83370672 0xabc4a58a2b08ea 0xd614e86871536 0x3cc32684b704c5)))) (q (q (q (w 0x21e4089803500e3 0x543688bb10bb6 0x1a9c37a87f300ca 0x21da00dc0150036) (w 0x1c25a80ad0216 0x542ed801b0a72 0xd600a87f300ca 0x186419b80a710ed)) (q (w 0x21f438a83e7015e 0x19400a85db000e 0x2ac201ac0350036 0x21d401185fb053a) (w 0x83453985dd020a 0x12443b83990096 0x14e42ed80070966 0x19400a80350036))) (q (q (w 0x115411d80d08037 0x1f40c28375011a 0x195c109402389fe 0x2dc4415816f0ac2) (w 0x176c0bc84490276 0xc5c0be40358d36 0x26b40de8917038a 0x34c419b80d9159a)) (q (w 0x21e40f380070046 0x54032801b10e2 0xc9462689e48047 0x21c43b8ca3061e) (w 0x414475811d0be2 0x1f6403e81330046 0x21e400381e7006a 0x21f434d806510e6))))) (q (q (q (q (w 0x17c40cb4023802a 0x56406383390a42 0x28ac01284dd0186 0x176c23a8823063e) (w 0xd6157882d0c16 0x6c43888730046 0x1fcc00a806510f2 0x846d24023802a)) (q (w 0x15442688d0d1ae6 0x1262ed829d039a 0x21dc200830f01ed 0x252419883af0092) (w 0x194c34d8b710fb2 0x8c439887110fa 0x19400a85db0036 0x5e422481828097))) (q (q (w 0x34340248d730042 0xa740e6855109a2 0x1bc0fb40498bb6 0x189c35185a70812) (w 0xdd405d80b504ea 0x1be03e80f3011a 0x21e2a3813d02a1 0x1bc13a82491bbd)) (q (w 0x23422a80bb016a 0x1f4200808700aa 0x12443b813b0fb2 0x21e4003804b01e6) (w 0x21cc43880650bb6 0x1fcc011801b002a 0x540498023802a 0x5443e80150fe6)))) (q (q (q (w 0x16940cd81ee8097 0x5f43d087671606 0x208c06383390eee 0x20b42ed831f1456) (w 0x154c43c86d1055e 0x6c43880230096 0x19414e8065002a 0x7b4482803a80df)) (q (w 0xee17482e503e2 0x742e088eb11ad 0x21d40d285790bba 0x26dc3cd83b2811b) (w 0x21dc342808d0bf6 0xce414e81c3039a 0x23643c84d30e7a 0x7c4020805d0e05))) (q (q (w 0x176c3bb808d1ae6 0x21e42a98905071a 0x12c037829d0a82 0x54032801b10e2) (w 0x87424d40418046 0x1a3c6ec879b0d6e 0xc844e386030c96 0x133c5b1408d853a)) (q (w 0x17438180e30ece 0x1cbc0f681f30396 0x134c3bb80410e32 0x21e419c803b011a) (w 0x252436885530bb6 0x21c4011804b053a 0x1fcc03780650036 0x10840fb403b802a)))))) (q (q (q (q (q (w 0x16c1444041803a 0x1041d1805d83e2 0x176c43c81730272 0x7409040938aa6) (w 0xc64049810511d6 0xec7198355159a 0xa744a4854110f2 0x6c43880230096)) (q (w 0x543f9806f00ca 0x10401f88748077 0x21e40e283a3028a 0x176c02e83191292) (w 0xfe14e89490aa6 0x2b3401f80c511d5 0x2c94719835906aa 0xa74003803b066e))) (q (q (w 0x8c025806f0fe6 0x1b44032801b10e2 0xba472a403b802a 0x23ac56d81f6807f) (w 0x96404e83ba8083 0x115c18a8041141e 0x5ec00b80871586 0x15042a980071292)) (q (w 0x134c39987d90fe6 0xec011806510f2 0x5e00a806f066e 0x1adc01f83f30f01) (w 0x2343478dd90f36 0x5c19089c70c06 0xa742a985db10f2 0x6c43880230096)))) (q (q (q (w 0x5e3688065002a 0x5ec0e28e570e6d 0x38cc1ac83550166 0x21e414e803b002e) (w 0x8c02585530bb6 0x19400a801b10e2 0x1fd407982de802b 0xbac0f682ad031e)) (q (w 0xa442fe4017839a 0x1dfc290843e8037 0x1ddc3aa803f0722 0x20ac0b68319067a) (w 0x5e42c9829b0442 0x11d41a588228047 0x24f44a888da8077 0xd742578403027e))) (q (q (w 0xfe25784a1000e 0x16411800508e9 0x542358687007d 0x1061158594807f) (w 0x1f0a01fc54d007d 0x1a2025c0e501e2 0x9b436e405d8272 0x1740b94065868a)) (q (w 0x12140dc86fa80bb 0x45413f83b50e46 0x3292037c00d055e 0x206419f81bd022a) (w 0x2363368696810f 0x24e3068d33134d 0x2563628c4503ed 0x29e19f8293084d))))) (q (q (q (q (w 0x11c40f5866102c5 0x2ae151886e8153 0x21fa056c95f0fe5 0x188c48940af8f5a) (w 0x44c054804c8167 0x2d667380548153 0x8d203cc0790235 0x1c31340bb800e)) (q (w 0x31e0038246817f 0x1ab2068c0070649 0x1c4b940d5800e 0x38e0038b2481c3) (w 0xf7a027c007009d 0x1c0eb40f1800e 0x41e003893c81ef 0xd02003c0070189))) (q (q (w 0x31628f8bad1572 0x20a084c6590925 0x12f4074408388ca 0x34628a80d081d3) (w 0x2492055c0ab0175 0x174095410b86f2 0x46e0b0826280bb 0x476400803d1141)) (q (w 0x47e3d9828d0e4d 0x29a2090c1151c91 0x149436b40c5818a 0x236445441258c42) (w 0x47e08f8938825b 0x4ce455803f1109 0x4e645a803f1115 0x226209ec27d1121)))) (q (q (q (w 0x182209fc881007e 0xfc4584145862e 0xcfc1da414f910e 0xc741408cc282a3) (w 0x4540a8815882af 0xcfc66684751332 0x4844df4151863e 0x11943b84121867e)) (q (w 0xfc441415b946e 0x12440fb415f9146 0x260402a41618832 0x2ce20b6c54b0a8a) (w 0x26fc1f081c30a36 0x1620b9c399067e 0x1661ce84170506 0x57662e862b02b9))) (q (q (w 0xcaa041c5ad0105 0x152c0bb41758a96 0x5de5b4818b086e 0x8020c1c257110d) (w 0x19240164185802a 0x225444482450dba 0x62630d802d867e 0xabc0b2c15702ca)) (q (w 0x6260ab8188831b 0x13628789a50099 0xfc44c801910fd 0x2c4009808e8323) (w 0x1b4437880138972 0x7dc0338098811f 0x25c4de409995ee 0x248445d896b077a)))))))) (q (q (q (q (q (q (q (w 0x12bc0b680fe812f 0x5b600a887e8163 0x5760ae85ad00a9 0x31e2062c5cf0189) (w 0x13bc425419787a6 0x2e00580ce8333 0x424007816300a9 0x142425c826b197e)) (q (w 0x177451181ba819f 0x262084c3470af2 0x195c48e40998172 0x15144a7872100aa) (w 0x2c407f814d0a96 0x1302058c4af08d6 0x1e4c3968bad026a 0x3411186010eb2))) (q (q (w 0xc8c4de80c1024a 0x1ff434684ed01ae 0x3fe1ee81728183 0x4963fa803f1006) (w 0x152016c1570059 0x24e33b8db10126 0x4943fd870d02c9 0x1fd401f8803055e)) (q (w 0x1ff44978004824b 0xc7c1134005855e 0xf3465d81c6826b 0x8941d3846501b2) (w 0x12e409a87f906ee 0x37c1fd8495056e 0xcec0b0414d824a 0x19f44cb84650a0a)))) (q (q (q (w 0x12e42bc8377044a 0x49424a82b70062 0x254c0a6416387ba 0xbea0b1c3dd02c6) (w 0x29a411f83231c8e 0x1ff4657868d0c36 0x5963fb80df07f6 0x1fdc0b1870d0299)) (q (w 0xf4c09a87f8829b 0xfec0b1870d029a 0x1fdc15b80df0972 0x3e20a6c125092a) (w 0x131c207816100da 0xddc33e8597132e 0x1b61ee86a70af2 0x18a42f3815905ed))) (q (q (w 0x1d94013864b09de 0x21a44cc8a4f0d6e 0x1fe42fd81810ffa 0x1b400287f8804f) (w 0x200a002c5a308f2 0x1400a87f30182 0xc7c0134005829a 0x4c2013cc2f0af6)) (q (w 0x1fec0138c2f0ffa 0x16092814d000a 0x14013c05107f5 0x3740434005824a) (w 0x1b63fe8cd501b6 0x12cc00540db800a 0x17c45bf8dfc8017 0x2c3fd861b076e))))) (q (q (q (q (w 0x1fcc2ed80db0ff2 0xfc00c84b31006 0x42200cc7f7000a 0x894232867d06ee) (w 0x1425c81470ff2 0x6415b87f5004e 0x20c40140db8fee 0x36c3fd816501bb)) (q (w 0x643fa82b70bb6 0x1fca00cc0050fee 0x200c00c80b10182 0x2b7440040c1807e) (w 0x200a060c7f50182 0x143fa803f00da 0x335406c80c10fe6 0xcdc0bb406d800a))) (q (q (w 0x70c0f089ad0232 0x2da4430818b0c5e 0x1fd401f806d0ff2 0x14c43fd406d800a) (w 0x1fd401f880300da 0x312401a406d800a 0x1400c806d004e 0xeb409e40058ffa)) (q (w 0x16f430c8d808033 0x26fc08a81c300a6 0x56a01ac33f02ae 0x145f488830102) (w 0xf2a029c5d50b8e 0x7da036c395089a 0x27c16580e500b2 0x26fc66681c3020a)))) (q (q (q (w 0x16603680050102 0xf40408015057a 0x1448485c70356 0x1402981d500a6) (w 0x6600c813280a7 0x3dc002405380a6 0x1a342fd8c0080db 0x2041ee80588183)) (q (w 0x140d586d11212 0x1425d813481b7 0x1bbc07a886481f3 0x12ec44180f91116) (w 0x6ac06d888d002a 0x14e0298885000a 0x14c00280f70031 0x224407f805281b7))) (q (q (w 0x162029c0db027e 0x143688081097e 0x1660298885054a 0x164446803d0029) (w 0xd202cc053000a 0x1a24152803f112a 0x6402980590af2 0x6403681328033)) (q (w 0x754448401980b2 0x6402980050356 0xd61eb814a8033 0x640528031011d) (w 0x30401a4053800a 0x21d400c86d1092a 0x1405280df00a6 0x20c37840358032)))))) (q (q (q (q (q (w 0x3d400240138026 0x5b4018801280a7 0x1405280df006a 0x4e002803d0032) (w 0xd6095838100d1 0x15e0ee80570b81 0xcfc1eb89890295 0x37c009801510fe)) (q (w 0x6424a8005014a 0x12ec63f82268027 0xc7c00280a505ce 0x226c00c8495025a) (w 0x44401a40598026 0x11d440680d90706 0xc7c02c867d055e 0x4c17384bb025a))) (q (q (w 0x1400c80a5092a 0x94c1bc82fc8027 0xd61ee83990b0a 0xb2202cc08b0025) (w 0x342034c2c702b2 0x1b600287db01ea 0x22e258846b0c65 0x146c045806d1115)) (q (w 0x9a41ac86dd02f2 0xc5c090825d04be 0x261408a889500d2 0x1446e810502ae) (w 0xabc23c85a30026 0x3a036c3ad067e 0x136c508866f18ba 0xd444683dd097a)))) (q (q (q (w 0x1754113400f800a 0x220c007888b063e 0x1401a803d097a 0xcdc6f882ca801f) (w 0x22d426d80f502ba 0x3c018825500b2 0x1425e84790b46 0x1ce4036800f87ba)) (q (w 0x4c1ee800f067e 0x9414a400f8b46 0x9615782c9058e 0x223401584e91289) (w 0xd61d6801510fe 0x48414382691269 0x1bc0c781450022 0x70c43883c1076a))) (q (q (w 0xcfc0ab89850e72 0xd40a581830402 0x4c002808107ba 0xabc00780150b46) (w 0x20401c84528023 0x141cc84b703aa 0x3e007801107ba 0x12dc08985430169)) (q (w 0x2041ee8399129a 0x66409b4011896e 0x148428e875b0efe 0xec01283390eee) (w 0x2fbc098892f063e 0x229402c4013855e 0x4a01ac00f1152 0x11e4018803504aa))))) (q (q (q (q (w 0x6ac02980ce8027 0x4e00280130073 0x1d6c3b383930565 0x237400e833900c2) (w 0x2fbc00281050222 0x15d400282cb055e 0x47402982af125e 0x11e401a80130306)) (q (w 0x4e0188005097a 0x57c2e584bd0269 0x4c0998005007a 0x354445401d801e) (w 0x4c002801d006b 0x5a42e58188803b 0x220c442801d055e 0x3c0098005007a))) (q (q (w 0x21fc61788aa8027 0x760078013008e 0x125c523403b875a 0x173c19f8ccd12e2) (w 0x74007803b025a 0x22340c68884803b 0x4c00e800f008e 0xec2e580028077)) (q (w 0x2214443887102d2 0x74446833f055e 0xe0078013008e 0xc002805308a5) (w 0xb40a289c28027 0x22a41da806f02d2 0x55c157849510fa 0x3c001833f12d6)))) (q (q (q (w 0x34241f78a3e803b 0x1a44d283170a86 0x1bfc434403b800a 0x189401d83b500de) (w 0xabc44a8169005a 0x4546668157092a 0xb6001833f12d6 0x4840788c2d00c9)) (q (w 0x26940a28231052e 0xb443b83b50a86 0x55c6668105003a 0x1400984b7067e) (w 0xc24a800f112a 0xc5411e8930803b 0x12c28b88690736 0x2694118805501b2))) (q (q (w 0x7409c81130a86 0x12dc2a9803f092a 0x7600280030102 0xbc166800d036d) (w 0x54443f88ab015e 0x125400e86a7063e 0x4c001800f007e 0x6425b80a6801b)) (q (w 0x140018495001a 0x12d428780a88033 0x1400c8139027e 0x760018495001a) (w 0x44c29d833700b9 0x11d425a80d9076a 0x7400c887f027e 0x12540028013001a))))))) (q (q (q (q (q (q (w 0x2532006c003007e 0x8c414b80e5020e 0x12dc0408543013e 0x173c4548113134a) (w 0x171c001800f000a 0x99c1654013801a 0x4a00cc005013e 0x173c4554013875a)) (q (w 0xfc007800d0026 0x1c5c00240038006 0x8c2006c00303ce 0x7dc002810f01ca) (w 0x14006807700d6 0xd4006c005096e 0x2934618400f800a 0x12f4007803100a6))) (q (q (w 0x3e00181e7000a 0x2f437082d50f89 0x220c0c786c5010a 0x88421689990fb6) (w 0x1407a831f08ea 0x252c1028479001a 0x7a40b540138006 0x14842f889ff0186)) (q (w 0x940ac81950ef2 0xc7c23a8cd30eee 0xabc305894b1456 0x8140f380130006) (w 0xe423c800f0006 0x47a007c005001a 0x1d24037831709d6 0xcfc06481bd12d6)))) (q (q (q (w 0x140d5800302ae 0x544468871110e 0x314a009c00d001e 0x3143c286010516) (w 0xbfc3ac875b137a 0x252c34684ed01ae 0x21c444688190026 0x6ac00a8003110e)) (q (w 0x4e006800f000a 0xa74043801f122d 0x148c5b0876702fa 0x312443f88791032) (w 0xc00281ab0026 0x4e006800f002a 0x17cc2238441023d 0x7040bd868b0d26))) (q (q (w 0x232c16987850cee 0x1cec114891719aa 0x1aec677850f0eaa 0x72c0de8359062e) (w 0x26fc19f829d0296 0x21c40a881570a62 0xaf440c8553110e 0x3400780150026)) (q (w 0x50400c401d8006 0x33340f38905020a 0x5415e85530006 0x746248005001a) (w 0x16001800f0026 0x36181815300a9 0x12007c06303ed 0x1ca001c0030bb6))))) (q (q (q (q (w 0xcfc10840058a36 0x1b4437986a88027 0x355200cc0030aa6 0x131c027401d8202) (w 0x17dc1bb84b90bba 0x200200fc0030af2 0x231c4a74025807a 0xddc31a84af07a6)) (q (w 0xb600181af08d6 0x109a00ec0030039 0x186c19f899d020a 0xd625c8cf2805f) (w 0x18642d88c350c7d 0x1f6c071807f041e 0x173c00c888d1486 0x15cc01a88810062))) (q (q (w 0x183c30686690cde 0x231c63b898d0bf2 0x15ec1bb83d3032e 0x94018802d035e) (w 0xc02040198006 0x66012803d0032 0x9600183530fe9 0x89425c8465009d)) (q (w 0xb6001837707a6 0x1fd201ac0030285 0x7c3fd401d803a 0x7464d87f71a9e) (w 0x6434686a7007a 0x18b41a48e04803b 0xdf439080bf0a22 0x7e00185ad001a)))) (q (q (q (w 0xc9c05b807f0155 0x17dc52187cd0202 0x5fc2fc83470e1a 0x19c400c86a7032e) (w 0xc1e981af131a 0xb6016803d0fee 0x1fec2008101003d 0x8c02486f50f9a)) (q (w 0x1fd43fb87fd0d4e 0x6400e8803007e 0xc01e802d0bb6 0x6600e803d01ba) (w 0xc15d80ef05b9 0x7e3c98dd8803b 0xb60fb807503c9 0x152c04e82a30619))) (q (q (w 0x19340ef80930132 0xf4c2fb8331134a 0x54401833f0006 0x32bc3fd40398032) (w 0xe418280ad030e 0x200c19f8ce50f9a 0xbcc01cc7f3002a 0x9e201dc0030032)) (q (w 0xe4012803b0006 0x960018019004a 0x21dc19f80051175 0x59c3f3400590fe) (w 0xc08980708073 0xf600183108077 0xc07986bf0129 0x24844b583bc8083)))))) (q (q (q (q (q (w 0x11e58d833f137a 0x11c0b780f30071 0x12dc214800509da 0x160018019002a) (w 0x1440180ad008d 0xc00c8015060a 0x464033890a800b 0xcbc6ef827104ea)) (q (w 0x2694198809900be 0xcfc1ac83890d7e 0xec1158803053a 0x543798025000a) (w 0x1600185530032 0x26f44908b1b0779 0x2b3c6ef403989da 0x1bac26483951516))) (q (q (w 0x52c3528cdb0d5e 0x177437c897f0072 0xc5400b88850af2 0x1f6c661896b00fa) (w 0xa7419f835902f2 0x1fd4438888d0bb6 0x1bcc01285f7000a 0xc2a98019002a)) (q (w 0x246c39c88b2800b 0xc440a54025867e 0xbcc0d784950032 0x22aa023cc9b0006) (w 0x1efc1828c2f030e 0x1254023818510fe 0x11e0018019002a 0x176c45985dd0049)))) (q (q (q (w 0x6464d814b0eea 0x21fa012c523092a 0x1402380251892 0x9a012c019002a) (w 0x5401288031936 0x402002c0050032 0xc0d040258006 0x12e00185b4808f)) (q (w 0x17da027c0030bd9 0xc30840538006 0x176001833080b3 0xcba02fc0031291) (w 0xc31d40618006 0x196001864c80c7 0x1d72033c0030ca5 0xc34a40698006))) (q (q (w 0x1be00186a880db 0x15da038c0031b95 0xc06340738006 0x1de00186ae80eb) (w 0x1be2042c0030d7d 0xc38340878006 0x23e00184f88117 0x9ca049c0030609)) (q (w 0xc2ca40958006 0x2a60018488814f 0x3ea055c00301e5 0xc07e40ad8006) (w 0x2d6001877c815f 0x6ba05bc003083d 0xc17940bd8006 0x30600182da817f))))) (q (q (q (q (w 0x3aa061c0030359 0xc0d340c58006 0x32600180e6818f 0x7d2067c0030871) (w 0xc00340d18006 0x5e0018016800f 0xb2001c00301a5 0x2fc06483d312ce)) (q (w 0xf2016c0bd00a6 0x4c09f40c9817e 0x1c940074013896e 0x27ea007c0ab0256) (w 0x322069c141149a 0x4c21540bd817a 0x4e24a80051212 0x234c364807115f1))) (q (q (w 0x1c602e868b0c96 0x24c05e86d10025 0x2242009c0050fee 0x4c657892103c6) (w 0x140918005067e 0x1fec386802e8027 0x2c009802d0966 0xba016c0130da2)) (q (w 0x4c259813d0b9e 0x298c03d402f800a 0x1b44005407b90ee 0x1b4a017c02f0026) (w 0x2f619f81c50586 0x1bc425986bd01d9 0x37641de84c30a36 0x387c1ac83190716)))) (q (q (q (w 0x248437888bb0a36 0x1a9c00986d10bb6 0xbc016829d067e 0x6406882b6805b) (w 0x22a017c02d0026 0x177403b8087810e 0x1ec3f985790142 0xb401780130296)) (q (w 0x292c168407b8032 0x1d3428d8c0707de 0x241470f8c850de2 0x1a9c3f980bd067e) (w 0x6443c887100f6 0xb400986d1000a 0x284043407b805e 0x177400c814b00ee))) (q (q (w 0x24444282b70af2 0x37c00c802f0bb6 0x1de016801300f6 0x1e4c2cb846113ed) (w 0xc6405986b10bf2 0x1a3449085b31c66 0x22142bc85dd00ee 0xa7404880bd1c3e)) (q (w 0x1ec06f8887067e 0xb400980530bb6 0x13409c4013805e 0x2d40578078805b) (w 0x4fc009802d0d4e 0x2232016c013000a 0x64016802f802a 0x37c44c402d8026))))))))) (q (q (q (q (q (q (w 0x140168053802a 0xb600c801302da 0x1de3fb80a5027d 0x16c21982670255) (w 0x259c0998d0d0226 0x6400980150016 0x1dc25a802d053a 0x200a005c0050026)) (q (w 0x5415e402d802a 0xb400280770016 0x1402980190026 0x1600c801302da) (w 0x3422005c1850295 0x1744d2830f17c6 0x6620281288027 0xf403280ab0186))) (q (q (w 0x21ca029c0bf0226 0x25a02dc8810162 0x1e62fd8e331726 0xc340b88149153d) (w 0x152c0ba809d024e 0x342c0328041001e 0x21f402f801300ba 0x1f64368811300f2)) (q (w 0x21e4549833f19ca 0x2c43f9800510ea 0x24a007c6d10de6 0x1754443807900de) (w 0x21c4002833f1106 0x16c36886f3001e 0x4e0298092801f 0x2ea020c03b0fed)))) (q (q (q (w 0x74415181170d3e 0x19404c80050096 0x2a72029c9a500ba 0x18408b8ddf04e2) (w 0x17402580990732 0x24411587fb000a 0x19404989a500a6 0xec4a987cd0072)) (q (w 0x1bcc19f8ce512d6 0x104002800f0da2 0x30406381168073 0x17405580bf007a) (w 0x25fc00c403d800a 0x2fc02e8085019e 0x33c34140198156 0x1a340fd83150102))) (q (q (w 0x11e405580190296 0x1c200cc881017e 0x19240228c690de6 0xcfc36d88d513e2) (w 0x1b4400c88830bb2 0x12c01c87f5001e 0x87c2284041800a 0x22143798d0b19a2)) (q (w 0x12c44185d9002e 0x2ac14e800500ba 0x10428d86150ab2 0x238c3ed833f0126) (w 0x3c44086d10032 0x220c58480390fea 0x1401c8881001e 0x3c0188092801f))))) (q (q (q (q (w 0x64c0348e1e802f 0x25ac3248d07007a 0x93c3a48b611252 0x21e419f80270baa) (w 0x125400b814b10ea 0x19c36886f30a46 0x5e002800f00a2 0x6600282d31141)) (q (w 0x5e00b8c9b001d 0x5c00784950245 0x12ec05f8088801f 0x143fc80ad001e) (w 0xe648280d2802f 0xf625984bf0fe9 0x98c04680030221 0x143c05580c51a02))) (q (q (w 0x14025800f00ba 0xc02687f48007 0xe049800f007a 0x15bc23284c30a55) (w 0x146c17c81030f4a 0x22ec2f586230c42 0x3c19f85531242 0xc36886a70de2)) (q (w 0x11a001c00f007a 0x55201ec7010e7a 0x2ac06282510236 0x10ec020c00f0a1e) (w 0x387c18a89051bb2 0x24c06f8039017e 0x1754013800f0aa6 0xcfc00184950032)))) (q (q (q (w 0x10464b84648033 0x2fc01c4041801e 0x3c06f8553004e 0x241402040398006) (w 0x9c00c83150bf2 0xcfc01c8e1f0126 0x3c06f80670aa6 0x5c43a40198006)) (q (w 0x14001800f01be 0x47248984802f 0x2d542c4803d0ca2 0x17ac3118d9907ee) (w 0x248445d83190642 0x17ec2ea89bd0196 0x640e9868d0006 0x7a000c017067e))) (q (q (w 0x387c1ac83190716 0x16cc311851b0a4e 0x176c14e89211176 0xc007833f0002) (w 0x1b4400c86a70de2 0x2fc04080e88003 0x228c00a87f90007 0x200a007c001000a)) (q (w 0x2fc00bc7f5007e 0x400b40198002 0x30c047806c802f 0x20425e812f12fe) (w 0x64053401f815a 0x2a013c0930062 0x4013802d0026 0x5c00c801e8017)))))) (q (q (q (q (q (w 0x4c01d802e8027 0xfc2009c001002e 0xa4314803d0886 0x6400187fc8033) (w 0x312c3c881811726 0x15d42fd83971616 0x122a00cc5cb0056 0x1dc25c85091722)) (q (w 0x9400585750032 0x3c2e5802b02da 0x42005c0010026 0x223400588ab0d12) (w 0x7da007c001002e 0xf74036812f00ae 0x18c05f8081097a 0x13c00e80b7011e))) (q (q (w 0x22ac0b68033006e 0x440180bf0016 0x463d88a28023 0x3e0078011000a) (w 0x28c0e3830903ed 0x941af82091302 0x4602787fb07ba 0x2e404d810d00e9)) (q (w 0x4ec3e6401380fe 0x1dc25c8010802f 0x2c00187fa8023 0x16b400980168033) (w 0xc4a98011002a 0x400a800b0032 0x5b2001c00f000a 0xd40fb400b8002)))) (q (q (q (w 0x9404f812b00d6 0x42c02a400f897a 0x401d88028023 0x1f9c00888e08027) (w 0x8c007820909b6 0x4c44680310126 0x13c4018037097a 0x445185d71162)) (q (w 0x444c80050006 0x1c4c641801a8023 0x10c1c7877b0ef2 0x34345738ba30042) (w 0x53c0e68bd90b9a 0x14000800302be 0x1fd406a8092802f 0x3343ed4019807e))) (q (q (w 0x17ec14f85ad09b6 0x12f400b81330032 0x176c14e87f502be 0x140008003007e) (w 0x1f40048110802f 0x1fec10b87e1001e 0x2dda004c0050006 0x4442a78059000e)) (q (w 0x38425e800f0e42 0x1e018804f015a 0x1cc006855b12c9 0x1f345db80250802) (w 0x2400387f90456 0x124011803f053a 0x176c5fd80310126 0x4002800300ee))))) (q (q (w 0x440008077002e 0x2742003c00102da 0x25401880550de2 0x644401888d0152) (w 0x20c00080070aa6 0x11e4003c00b000e 0xac009802e8013 0x2400388a30bb2)) (q (w 0x5400280030002 0x12 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h27 h28 h32 h33 h44 h56 h58 h59 h60 h64 h78 h79 h80 h91 h100 h120 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3938 u12 12),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1024,(R Z1931 u166 166),(R u56 Z2767 56)⟩,⟨⟨(R u100 Z187 100),Z4124,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1170 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2982 121)⟩,⟨(R u78 Z504 78),(R u21 Z1461 21),(R u78 Z2362 78),Z3323⟩,⟨(R u21 (R u1 Z842 1) 21),Z1757,Z2551,Z3665⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4003,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1053 21),(R u37 Z1971 37),(R u56 Z2814 56)⟩,⟨⟨(R u79 Z344 79),Z4146,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u56 (R u32 Z1202 32) 56),Z2217,(R u121 Z3143 121)⟩,⟨Z601,(R u32 Z1515 32),Z2387,Z3420⟩,⟨Z904,Z1809,Z2593,Z3755⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4027,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1082 21),(R u56 Z2021 56),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨(R u1 Z414 1),Z1288,(R Z2272 u124 124),Z3200⟩,⟨(R u79 Z656 79),(R u32 Z1562 32),(R u79 Z2418 79),Z3491⟩,⟨Z934,(R u100 Z1862 100),Z2644,Z3866⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4084,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,(R u21 Z1131 21),(R u57 Z2070 57),(R u121 Z2935 121)⟩,⟨(R (R Z481 u12 12) u14 14),Z1340,Z2325,Z3247⟩,⟨(R u79 Z763 79),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3604⟩,⟨(R Z983 u91 91),(R u101 Z1892 101),(R u100 Z2683 100),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3983,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1029,(R u101 Z1936 101),Z2771⟩,⟨⟨Z286,Z4128,Z286,Z286⟩,(R u32 Z1187 32),Z2164,(R u121 Z3039 121)⟩,⟨(R u27 Z532 27),(R u85 Z1481 85),(R u78 Z2368 78),Z3328⟩,⟨(R u85 (R u65 Z868 65) 85),Z1782,(R (R Z2562 u58 58) u178 178),Z3689⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4007,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1064 85),(R u101 Z1986 101),Z2832⟩,⟨⟨Z371,Z4152,Z371,Z371⟩,(R (R Z1230 u96 96) u120 120),Z2221,Z3166⟩,⟨(R Z612 u80 80),Z1533,Z2399,Z3430⟩,⟨Z921,(R u100 Z1845 100),Z2606,Z3767⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4033,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1103 85),(R u56 Z2031 56),(R u57 Z2923 57)⟩,⟨(R u65 Z434 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2284 37),Z3207⟩,⟨(R u78 Z706 78),(R u79 Z1599 79),Z2425,Z3500⟩,⟨Z943,(R u100 Z1868 100),(R u56 Z2648 56),Z3871⟩⟩,⟨⟨⟨Z175,Z4093,Z175,Z175⟩,(R u21 Z1142 21),(R Z2086 u33 33),(R u121 Z2939 121)⟩,⟨Z489,(R u27 Z1358 27),Z2335,Z3261⟩,⟨(R u79 Z767 79),Z1730,(R Z2483 u80 80),Z3635⟩,⟨Z990,(R u101 Z1898 101),(R u37 (R u21 Z2710 21) 37),(R Z3920 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3995,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1034,(R u101 Z1941 101),Z2798⟩,⟨⟨(R u78 Z291 78),Z4134,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u32 Z1193 32),Z2168,(R u57 Z3112 57)⟩,⟨(R u79 Z543 79),(R u85 Z1490 85),Z2372,Z3357⟩,⟨Z894,(R (R Z1788 u33 33) u36 36),(R (R Z2567 u58 58) u178 178),Z3745⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4015,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1069 85),(R u101 Z1996 101),Z2852⟩,⟨⟨Z395,Z4160,Z395,Z395⟩,(R u57 Z1242 57),Z2253,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z616 u80 80),(R u78 Z1545 78),Z2409,Z3449⟩,⟨Z925,(R u100 Z1850 100),(R (R Z2615 u59 59) u179 179),Z3810⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4041,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1108 85),Z2046,(R u57 Z2927 57)⟩,⟨(R u65 Z447 65),Z1322,(R Z2299 u173 173),Z3211⟩,⟨(R (R u78 Z718 78) u80 80),(R u32 Z1614 32),Z2429,Z3517⟩,⟨(R u27 Z954 27),(R u37 Z1875 37),(R u56 Z2654 56),Z3899⟩⟩,⟨⟨⟨Z179,Z4114,Z179,Z179⟩,(R u85 Z1156 85),(R u121 Z2102 121),(R u121 Z2943 121)⟩,⟨(R u78 Z496 78),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2346,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨(R (R u79 Z772 79) u80 80),(R u100 Z1749 100),(R Z2487 u80 80),Z3642⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1906 37),(R u101 (R u85 Z2736 85) 101),(R Z3927 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3999,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1039,(R u37 Z1960 37),Z2806⟩,⟨⟨Z333,Z4140,Z333,Z333⟩,(R u56 (R u32 Z1197 32) 56),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3129⟩,⟨(R u79 Z556 79),(R u32 Z1504 32),Z2376,Z3412⟩,⟨Z899,(R u100 Z1799 100),Z2589,Z3750⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4023,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1077 21),Z2009,(R u56 Z2862 56)⟩,⟨(R Z404 u80 80),(R u121 Z1268 121),(R u100 Z2260 100),Z3193⟩,⟨(R u79 (R u78 Z645 78) 79),(R u32 (R u27 Z1554 27) 32),Z2414,Z3472⟩,⟨Z929,(R u100 Z1855 100),Z2639,Z3823⟩⟩,⟨⟨⟨Z139,Z4045,Z139,Z139⟩,(R u85 Z1112 85),(R u100 Z2055 100),(R u121 Z2931 121)⟩,⟨Z459,Z1336,(R u101 Z2311 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z722 78),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2444,Z3524⟩,⟨Z968,(R u37 Z1885 37),(R u60 Z2662 60),Z3907⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4118,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1166 85),Z2117,(R u121 Z2978 121)⟩,⟨Z500,(R (R (R Z1445 u91 91) u96 96) u124 124),Z2356,Z3318⟩,⟨(R u32 Z797 32),(R u100 Z1753 100),(R u121 Z2516 121),Z3649⟩,⟨Z1019,(R u37 Z1911 37),Z2753,(R Z3932 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3939 u12 12),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1026,(R u101 Z1932 101),(R u56 Z2768 56)⟩,⟨⟨(R (R Z268 u5 5) u14 14),Z4125,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,(R u85 Z1171 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z2998 u124 124)⟩,⟨Z505,(R u21 Z1462 21),(R u78 Z2365 78),Z3325⟩,⟨(R u21 (R u1 Z847 1) 21),Z1758,Z2553,Z3666⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4004,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),(R u56 Z2815 56)⟩,⟨⟨(R u79 Z346 79),Z4147,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1214,Z2218,(R u121 Z3144 121)⟩,⟨Z605,Z1518,Z2388,Z3424⟩,⟨Z906,Z1810,Z2594,Z3756⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4028,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1083 21),(R u56 Z2025 56),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨(R u1 Z415 1),Z1294,Z2276,Z3204⟩,⟨(R u79 Z657 79),(R u27 Z1566 27),Z2420,Z3493⟩,⟨Z936,(R u100 Z1865 100),Z2645,Z3867⟩⟩,⟨⟨⟨Z172,Z4086,Z172,Z172⟩,(R u21 Z1133 21),(R u57 Z2074 57),(R u121 Z2936 121)⟩,⟨(R (R Z485 u12 12) u14 14),(R u27 Z1352 27),Z2329,Z3258⟩,⟨(R u79 Z764 79),(R u101 (R u65 Z1704 65) 101),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3613⟩,⟨Z985,(R u101 Z1894 101),(R u100 Z2689 100),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3984,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1031,(R u101 Z1937 101),Z2778⟩,⟨⟨(R u78 Z287 78),Z4131,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1188,Z2165,Z3105⟩,⟨(R (R Z534 u12 12) u15 15),(R u85 Z1484 85),Z2369,Z3351⟩,⟨(R u85 (R u65 Z873 65) 85),Z1784,(R (R Z2563 u58 58) u178 178),Z3690⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4008,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1065 85),(R u101 Z1987 101),Z2849⟩,⟨⟨Z372,Z4153,Z372,Z372⟩,(R (R Z1232 u96 96) u120 120),Z2222,Z3167⟩,⟨(R Z613 u80 80),(R u78 Z1536 78),(R Z2404 u15 15),Z3441⟩,⟨Z922,(R u100 Z1846 100),Z2607,Z3769⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4037,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1104 85),(R Z2033 u36 36),(R u57 Z2924 57)⟩,⟨(R u65 Z437 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3208⟩,⟨(R u78 Z714 78),(R (R Z1601 u91 91) u96 96),(R u79 Z2426 79),Z3501⟩,⟨(R u27 Z944 27),(R u100 Z1869 100),(R u60 Z2649 60),Z3872⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4094,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u21 Z1143 21),(R u121 Z2093 121),(R u121 Z2940 121)⟩,⟨(R u78 Z491 78),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2340,Z3262⟩,⟨(R u79 Z769 79),Z1732,(R Z2484 u80 80),Z3637⟩,⟨Z992,(R u101 Z1901 101),(R u37 (R u21 Z2716 21) 37),(R Z3921 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3996,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1036,Z1957,Z2799⟩,⟨⟨(R u78 Z293 78),Z4135,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1194,Z2169,(R u57 Z3117 57)⟩,⟨(R u79 Z545 79),Z1496,(R u78 Z2373 78),Z3359⟩,⟨Z896,(R u100 Z1796 100),Z2579,Z3746⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4016,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1073 85),(R u101 Z1997 101),(R Z2853 u120 120)⟩,⟨⟨(R Z400 u80 80),Z4161,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u57 Z1245 57),(R u100 Z2254 100),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z617 u80 80),(R u78 Z1546 78),Z2411,Z3469⟩,⟨Z926,(R u100 Z1851 100),(R (R Z2616 u59 59) u179 179),Z3816⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4042,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1109 85),(R u100 Z2048 100),(R u57 Z2928 57)⟩,⟨(R u65 Z449 65),Z1325,(R u101 Z2304 101),Z3225⟩,⟨(R (R u78 Z719 78) u80 80),(R u32 Z1620 32),Z2435,Z3519⟩,⟨Z955,(R u37 Z1876 37),(R u60 Z2656 60),Z3900⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4115,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1157 85),(R u121 Z2106 121),(R u121 Z2944 121)⟩,⟨(R u78 Z497 78),Z1434,(R Z2351 u14 14),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨(R (R u79 Z773 79) u80 80),(R u100 Z1750 100),Z2488,Z3644⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1907 37),(R u101 (R u85 Z2742 85) 101),(R Z3929 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4000,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1040,(R u37 Z1961 37),(R u56 Z2811 56)⟩,⟨⟨(R u79 Z334 79),Z4141,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u32 Z1199 32),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3132 121)⟩,⟨Z594,Z1507,Z2382,Z3415⟩,⟨Z900,(R u100 Z1800 100),Z2590,Z3752⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4024,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1078 21),Z2011,(R u56 Z2863 56)⟩,⟨(R Z405 u80 80),(R u121 Z1271 121),Z2262,Z3196⟩,⟨(R u79 (R u78 Z647 78) 79),(R u32 Z1557 32),(R u79 Z2415 79),Z3473⟩,⟨Z930,(R u100 Z1857 100),Z2641,Z3824⟩⟩,⟨⟨⟨Z141,Z4048,Z141,Z141⟩,Z1128,(R Z2061 u120 120),(R u121 Z2932 121)⟩,⟨Z469,Z1337,(R u101 Z2313 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R u78 Z723 78) u80 80),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2450,Z3525⟩,⟨Z969,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u60 (R u56 Z2665 56) 60),Z3908⟩⟩,⟨⟨⟨Z184,Z4119,Z184,Z184⟩,(R u85 Z1167 85),Z2126,(R u121 Z2979 121)⟩,⟨Z501,(R u21 Z1449 21),Z2358,Z3319⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R u100 Z1754 100),Z2541,Z3651⟩,⟨Z1020,(R u37 Z1912 37),(R u56 Z2764 56),(R Z3933 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3981,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1027,(R u101 Z1933 101),(R u56 Z2769 56)⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z4126,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1180,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3036 121)⟩,⟨Z512,(R u85 Z1475 85),Z2366,Z3326⟩,⟨(R u21 (R u1 Z849 1) 21),Z1763,Z2557,Z3668⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4005,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1060 85),(R u37 Z1973 37),Z2823⟩,⟨⟨(R Z349 u69 69),Z4148,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1220,Z2219,(R u121 Z3150 121)⟩,⟨Z607,(R Z1525 u14 14),Z2390,Z3427⟩,⟨Z908,Z1811,Z2600,Z3757⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4029,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1085 21),Z2026,(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨(R u1 Z420 1),Z1305,(R u37 Z2278 37),Z3205⟩,⟨(R u78 Z702 78),(R u27 Z1571 27),(R u79 Z2421 79),Z3495⟩,⟨(R u27 Z941 27),(R u100 Z1866 100),Z2646,Z3868⟩⟩,⟨⟨⟨Z173,Z4088,Z173,Z173⟩,(R u21 Z1140 21),(R u57 Z2076 57),(R u121 Z2937 121)⟩,⟨(R u78 Z486 78),(R u27 Z1353 27),Z2330,Z3259⟩,⟨(R u79 Z765 79),Z1712,Z2467,Z3632⟩,⟨(R Z988 u91 91),(R u101 Z1895 101),(R (R Z2695 u120 120) u124 124),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3990,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1032,(R u101 Z1938 101),Z2796⟩,⟨⟨(R u78 Z288 78),Z4132,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u56 Z1189 56),Z2166,(R u57 Z3106 57)⟩,⟨(R u79 Z539 79),(R u85 Z1487 85),(R u78 Z2370 78),Z3352⟩,⟨(R u85 (R u65 Z875 65) 85),Z1785,(R (R Z2565 u58 58) u178 178),Z3703⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4013,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1066 85),(R u101 Z1988 101),Z2850⟩,⟨⟨(R Z376 u136 136),Z4158,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1235,Z2250,Z3168⟩,⟨(R Z614 u80 80),(R u78 Z1543 78),(R Z2406 u15 15),Z3446⟩,⟨Z923,(R u100 Z1847 100),Z2610,Z3773⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4039,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1106 85),(R u100 Z2042 100),(R u57 Z2925 57)⟩,⟨(R u65 Z443 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2290 37),Z3209⟩,⟨(R u78 Z715 78),(R u32 Z1608 32),(R u79 Z2427 79),Z3505⟩,⟨(R u27 Z945 27),(R u100 Z1870 100),Z2651,(R Z3895 u12 12)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4100,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1144 21),(R u121 Z2096 121),(R u121 Z2941 121)⟩,⟨(R u78 Z492 78),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2341,Z3263⟩,⟨(R u79 Z770 79),(R (R Z1734 u33 33) u36 36),(R Z2485 u80 80),Z3639⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2719 21) 37),(R Z3922 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3997,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1037,Z1958,(R Z2802 u120 120)⟩,⟨⟨(R Z296 u69 69),Z4136,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u56 Z1195 56),Z2170,(R u57 Z3118 57)⟩,⟨Z547,Z1500,(R u78 Z2374 78),Z3372⟩,⟨Z897,(R u100 Z1797 100),Z2586,Z3747⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4017,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1998 101),(R Z2855 u120 120)⟩,⟨⟨(R Z401 u80 80),Z4167,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u57 (R u27 Z1248 27) 57),Z2256,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R Z1548 u96 96),(R u79 Z2412 79),Z3470⟩,⟨Z927,(R u100 Z1852 100),(R (R Z2618 u59 59) u179 179),Z3817⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4043,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1110 85),(R u100 Z2050 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u65 Z450 65),Z1331,(R u101 Z2307 101),Z3227⟩,⟨(R (R u78 Z720 78) u80 80),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2437,Z3521⟩,⟨(R u27 Z956 27),(R u37 Z1879 37),(R u60 (R u56 Z2658 56) 60),Z3901⟩⟩,⟨⟨⟨Z181,Z4116,Z181,Z181⟩,(R u85 Z1158 85),(R u121 Z2109 121),(R u121 Z2945 121)⟩,⟨(R u78 Z498 78),(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z2353 u14 14),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨(R (R u79 Z774 79) u80 80),(R u100 Z1751 100),(R u57 Z2490 57),Z3645⟩,⟨Z1016,(R u37 Z1908 37),(R u101 (R u85 Z2745 85) 101),(R Z3930 u12 12)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4001,Z35,Z35⟩,Z1041,(R u37 Z1969 37),(R u56 Z2812 56)⟩,⟨⟨(R u79 Z335 79),Z4142,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u56 (R u32 Z1200 32) 56),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3137 121)⟩,⟨Z595,(R u32 Z1511 32),Z2383,Z3417⟩,⟨Z901,(R u100 Z1801 100),Z2591,Z3753⟩⟩,⟨⟨⟨Z87,Z4025,Z87,Z87⟩,(R u21 Z1080 21),(R u56 Z2019 56),(R u56 Z2875 56)⟩,⟨Z406,(R u121 Z1280 121),(R u100 Z2264 100),Z3198⟩,⟨(R u79 (R u78 Z648 78) 79),(R u32 (R u27 Z1558 27) 32),Z2416,Z3488⟩,⟨Z931,(R u100 Z1859 100),Z2642,Z3825⟩⟩,⟨⟨⟨Z153,Z4049,Z153,Z153⟩,Z1129,Z2064,(R u121 Z2933 121)⟩,⟨Z479,Z1338,(R u101 Z2317 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z761 79),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3598⟩,⟨Z972,(R u101 Z1889 101),(R u100 Z2676 100),Z3909⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4122,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1168 85),Z2135,(R u121 Z2980 121)⟩,⟨(R u78 Z502 78),(R u21 Z1452 21),(R u78 Z2359 78),Z3321⟩,⟨Z830,Z1755,Z2547,Z3661⟩,⟨Z1021,(R u37 Z1913 37),(R u56 Z2765 56),(R Z3934 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3982,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z1028,(R u101 Z1934 101),Z2770⟩,⟨⟨(R u78 Z284 78),Z4127,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1182,Z2150,(R u121 Z3037 121)⟩,⟨(R u27 Z528 27),(R u85 Z1478 85),Z2367,Z3327⟩,⟨(R u85 (R u65 Z862 65) 85),Z1765,Z2560,Z3670⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4006,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1061 85),(R u101 Z1985 101),Z2824⟩,⟨⟨Z353,Z4149,Z353,Z353⟩,(R Z1229 u96 96),Z2220,Z3158⟩,⟨Z611,(R u78 Z1532 78),Z2394,Z3428⟩,⟨Z920,Z1817,Z2604,Z3765⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4032,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1102 u150 150),(R u56 Z2027 56),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨(R Z429 u137 137),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2281 37),Z3206⟩,⟨(R u78 Z705 78),(R u79 Z1595 79),(R u79 Z2424 79),Z3496⟩,⟨Z942,(R u100 Z1867 100),Z2647,Z3870⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4090,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1141 21),(R u57 Z2080 57),(R u121 Z2938 121)⟩,⟨Z488,(R u27 Z1355 27),Z2332,Z3260⟩,⟨(R u79 Z766 79),Z1729,Z2482,Z3633⟩,⟨Z989,(R u101 Z1896 101),Z2700,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3992,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1033,(R u101 Z1939 101),Z2797⟩,⟨⟨(R u78 Z290 78),Z4133,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u56 (R u32 Z1191 32) 56),Z2167,(R u57 Z3111 57)⟩,⟨Z542,(R u85 Z1488 85),(R u78 Z2371 78),Z3353⟩,⟨Z883,(R (R Z1787 u33 33) u36 36),(R (R Z2566 u58 58) u178 178),Z3742⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4014,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1068 85),(R u101 Z1995 101),Z2851⟩,⟨⟨Z392,Z4159,Z392,Z392⟩,(R u57 (R u27 Z1239 27) 57),(R u100 Z2251 100),Z3178⟩,⟨Z615,Z1544,(R Z2408 u15 15),Z3447⟩,⟨Z924,(R u100 Z1848 100),Z2613,Z3774⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4040,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1107 85),(R u100 Z2044 100),(R u57 Z2926 57)⟩,⟨(R u65 Z446 65),Z1316,(R u37 Z2291 37),Z3210⟩,⟨(R u78 Z717 78),(R u32 Z1609 32),(R u79 Z2428 79),Z3506⟩,⟨Z946,(R u37 Z1873 37),(R u60 (R u56 Z2652 56) 60),Z3898⟩⟩,⟨⟨⟨Z178,Z4102,Z178,Z178⟩,(R Z1154 u151 151),(R u121 Z2100 121),(R u121 Z2942 121)⟩,⟨Z495,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2343,Z3293⟩,⟨(R (R u79 Z771 79) u80 80),(R (R Z1735 u33 33) u36 36),(R Z2486 u80 80),Z3641⟩,⟨(R (R Z1013 u28 28) u148 148),Z1905,(R u37 (R u21 Z2720 21) 37),(R Z3923 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3998,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1038,(R u37 Z1959 37),(R Z2803 u120 120)⟩,⟨⟨(R u79 Z331 79),Z4139,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u32 Z1196 32),Z2188,(R u57 Z3124 57)⟩,⟨(R u79 Z551 79),(R u32 Z1501 32),(R u78 Z2375 78),Z3375⟩,⟨Z898,(R u100 Z1798 100),Z2588,Z3749⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4021,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1076,(R u101 Z2000 101),(R Z2856 u120 120)⟩,⟨(R Z403 u80 80),(R u57 (R u27 Z1251 27) 57),(R u100 Z2258 100),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1553,Z2413,Z3471⟩,⟨Z928,(R u100 Z1854 100),(R (R Z2619 u59 59) u179 179),Z3820⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4044,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1111 85),Z2052,(R u121 Z2930 121)⟩,⟨Z455,Z1335,(R u101 Z2310 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R u78 Z721 78) u80 80),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2439,Z3522⟩,⟨Z959,(R u37 Z1880 37),(R u56 Z2660 56),Z3905⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4117,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1159 85),Z2112,(R u121 Z2977 121)⟩,⟨Z499,(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z2354 u14 14),Z3317⟩,⟨(R (R u79 Z775 79) u80 80),(R u100 Z1752 100),(R Z2511 u33 33),Z3647⟩,⟨Z1017,(R u37 Z1910 37),(R u101 (R u85 Z2746 85) 101),(R Z3931 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4002,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1046 21),(R u37 Z1970 37),(R u56 Z2813 56)⟩,⟨⟨(R u79 Z343 79),Z4143,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u56 Z1201 56),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3138 121)⟩,⟨Z599,(R u32 Z1513 32),Z2385,Z3418⟩,⟨Z903,Z1808,Z2592,Z3754⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4026,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1081 21),Z2020,(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨(R u1 Z408 1),(R Z1282 u91 91),(R u100 Z2267 100),Z3199⟩,⟨(R u78 Z651 78),(R u32 (R u27 Z1560 27) 32),(R u79 Z2417 79),Z3489⟩,⟨Z932,(R u100 Z1861 100),Z2643,Z3854⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4082,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u21 Z1130 21),(R u57 Z2067 57),(R u121 Z2934 121)⟩,⟨(R (R Z480 u12 12) u14 14),Z1339,(R u101 Z2320 101),Z3246⟩,⟨(R u79 Z762 79),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3603⟩,⟨Z981,(R u101 Z1890 101),Z2677,Z3910⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4123,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1169 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2981 121)⟩,⟨(R u78 Z503 78),(R u21 Z1456 21),Z2361,Z3322⟩,⟨(R u21 (R u1 Z836 1) 21),Z1756,Z2548,Z3663⟩,⟨Z1022,(R u37 Z1914 37),(R u56 Z2766 56),(R Z3935 u12 12)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
