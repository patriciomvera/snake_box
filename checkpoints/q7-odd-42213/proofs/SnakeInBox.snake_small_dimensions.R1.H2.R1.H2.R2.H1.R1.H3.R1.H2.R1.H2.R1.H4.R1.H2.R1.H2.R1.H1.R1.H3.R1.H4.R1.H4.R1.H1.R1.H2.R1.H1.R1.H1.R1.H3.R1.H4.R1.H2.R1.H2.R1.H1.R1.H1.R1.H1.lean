import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 11879653521) (lf 17114587351) (lf 116557896908816)) (node (lf 7674638256168252850316) (lf 140200686117051) (lf 130307430383788) (lf 7674638256168252850316)) (node (lf 120957017735308) (lf 181425459019852) (lf 69826438225983) (lf 120957017735308)) (node (lf 26940786647049) (lf 9002984002601856041108) (lf 3178813) (lf 26940786647049))) (node (node (lf 11074117765) (lf 32988905898004) (lf 194620404039779) (lf 1376296)) (node (lf 46730922074117) (lf 35738356260897) (lf 17248936169) (lf 46730922074117)) (node (lf 10805780625) (lf 5436465223) (lf 17248821441) (lf 10805780625)) (node (lf 8560118009301034107016) (lf 14564384981) (lf 3211591) (lf 8560118009301034107016))) (node (node (lf 1122313) (lf 12953526453) (lf 61029808365639) (lf 1736788)) (node (lf 12147925125) (lf 55531042021381) (lf 2007267) (lf 12147925125)) (node (lf 29139809902597) (lf 15101206735) (lf 3178773) (lf 29139809902597)) (node (lf 11611185293) (lf 1567305453124927564) (lf 3178845) (lf 11611185293))) (node (node (lf 10268844169) (lf 4501284810151336230938) (lf 7047258153) (lf 10268844169)) (node (lf 17593863929864) (lf 13893165191) (lf 16443416757) (lf 17593863929864)) (node (lf 1026915284316102788) (lf 14698602707) (lf 3260711) (lf 1026915284316102788)) (node (lf 1450033) (lf 69825364418639) (lf 3309933) (lf 1450033)))) (node (node (node (lf 1106053) (lf 3557187603) (lf 53332690051105) (lf 92369177608216)) (node (lf 1543675923) (lf 12953575599) (lf 1648378493358686254) (lf 1543675923)) (node (lf 999903581619568782) (lf 1679437) (lf 69826371108926) (lf 999903581619568782)) (node (lf 468400752277356552) (lf 52232641372183) (lf 3326269) (lf 468400752277356552))) (node (node (lf 1543577607) (lf 1098979476296319124) (lf 486445941139456068) (lf 126455917625396)) (node (lf 10182981059645083369476) (lf 35738289143856) (lf 1153052362330144976) (lf 10182981059645083369476)) (node (lf 15100813457) (lf 7449731143) (lf 3195139) (lf 15100813457)) (node (lf 163831125229612) (lf 14564368537) (lf 3162443) (lf 163831125229612))) (node (node (lf 22541666230281) (lf 12953526425) (lf 495453140528414790) (lf 1753174)) (node (lf 47830433718291) (lf 15369609413) (lf 2023651) (lf 47830433718291)) (node (lf 55528894341157) (lf 15101206733) (lf 3293463) (lf 55528894341157)) (node (lf 4228259887) (lf 14832853205) (lf 3293533) (lf 4228259887))) (node (node (lf 9731940485) (lf 1126004372998078618) (lf 15638257833) (lf 9731940485)) (node (lf 972878685320454280) (lf 1035945575865442438) (lf 16577781975) (lf 972878685320454280)) (node (lf 1324083581899038726) (lf 1744981) (lf 3195179) (lf 1324083581899038726)) (node (lf 35737416572945) (lf 123710025195735) (lf 3244399) (lf 35737416572945)))) (node (node (node (lf 4630585349) (lf 12148170899) (lf 53332488618016) (lf 123155503644696)) (node (lf 14161191059) (lf 17114325179) (lf 16040911023) (lf 14161191059)) (node (lf 53328528744465) (lf 6241755205) (lf 9445881521099734106302) (lf 53328528744465)) (node (lf 128104447402149) (lf 51682885550102) (lf 3350935) (lf 128104447402149))) (node (node (lf 2617434119) (lf 12819308723) (lf 130307497681061) (lf 117660629778496)) (node (lf 12147925139) (lf 869299194036617376) (lf 1153052362061512880) (lf 12147925139)) (node (lf 15100813465) (lf 14966972615) (lf 3293443) (lf 15100813465)) (node (lf 3288703013) (lf 8255152219) (lf 3293515) (lf 3288703013))) (node (node (lf 92919001325703) (lf 101716973658265) (lf 9076870068535266394310) (lf 1835104)) (node (lf 1253401) (lf 125908377182341) (lf 2056403) (lf 1253401)) (node (lf 125905692598437) (lf 14027432081) (lf 3326241) (lf 125905692598437)) (node (lf 7449600047) (lf 14832804045) (lf 3244383) (lf 7449600047))) (node (node (lf 9731956871) (lf 1423171021246464044) (lf 15638241449) (lf 9731956871)) (node (lf 1269907) (lf 972891882010476680) (lf 8523833403) (lf 1269907)) (node (lf 15503532199) (lf 5704810516) (lf 3326251) (lf 15503532199)) (node (lf 12953460911) (lf 140202833862871) (lf 3252619) (lf 12953460911)))) (node (node (node (lf 4630814725) (lf 33538661720085) (lf 9445746397715736690848) (lf 139648178307096)) (node (lf 29138736029715) (lf 2089151) (lf 140203773255855) (lf 29138736029715)) (node (lf 1319065) (lf 14832771277) (lf 9408965512754617893054) (lf 1319065)) (node (lf 101716705222821) (lf 1108004270019068102) (lf 3260741) (lf 101716705222821))) (node (node (lf 13355786375) (lf 135252682408114) (lf 9003056068993060733092) (lf 1572928)) (node (lf 12147957909) (lf 9445602264933327044768) (lf 811059) (lf 12147957909)) (node (lf 123708011454617) (lf 8781650092566125265038) (lf 3178761) (lf 123708011454617)) (node (lf 7315365933) (lf 9224371956933029675162) (lf 3244369) (lf 7315365933))) (node (node (lf 92919001325701) (lf 4094124083) (lf 1908841) (lf 139653278580836)) (node (lf 18143619751945) (lf 1468220762757849094) (lf 1728691) (lf 18143619751945)) (node (lf 99517413499013) (lf 15101206673) (lf 3326245) (lf 99517413499013)) (node (lf 11745419407) (lf 53332690001999) (lf 3309923) (lf 11745419407))) (node (node (lf 927837190414786694) (lf 1432179870104240174) (lf 200118431744044) (lf 927837190414786694)) (node (lf 10403094669) (lf 1044953874766004360) (lf 16846119099) (lf 10403094669)) (node (lf 1035923583082487942) (lf 121510599237781) (lf 3162419) (lf 1035923583082487942)) (node (lf 12953460909) (lf 17114603743) (lf 3309947) (lf 12953460909))))) (node (node (node (node (lf 155653) (lf 12953460881) (lf 17114587343) (lf 117657408552976)) (node (lf 7674638256168252850312) (lf 12953575599) (lf 1957999) (lf 7674638256168252850312)) (node (lf 120957017686156) (lf 1695949) (lf 69827176546398) (lf 120957017686156)) (node (lf 468400752277372964) (lf 9003002017000365523092) (lf 3244349) (lf 468400752277372964))) (node (node (lf 11074183301) (lf 101716973625493) (lf 15504023779) (lf 139649252048936)) (node (lf 46732801155093) (lf 35738356162593) (lf 16040927409) (lf 46732801155093)) (node (lf 12953329817) (lf 6376005711) (lf 141304291655872) (lf 12953329817)) (node (lf 385069) (lf 15101272279) (lf 3227975) (lf 385069))) (node (node (lf 22541666164743) (lf 12416622761) (lf 61029808365607) (lf 139652204838996)) (node (lf 14295408773) (lf 1459212463857246212) (lf 2007251) (lf 14295408773)) (node (lf 55528894308389) (lf 1712335) (lf 3195157) (lf 55528894308389)) (node (lf 15906218149) (lf 1567303803656110156) (lf 3195229) (lf 15906218149))) (node (node (lf 11342585993) (lf 16845889723) (lf 15638257893) (lf 11342585993)) (node (lf 828750302635262088) (lf 15503909063) (lf 17114783975) (lf 828750302635262088)) (node (lf 1368103) (lf 14430134419) (lf 3309863) (lf 1368103)) (node (lf 35737416622121) (lf 12913153249393756520526) (lf 3342701) (lf 35737416622121)))) (node (node (node (lf 9798992004) (lf 1378133375302656018) (lf 53332622934096) (lf 98966247473176)) (node (lf 3422724115) (lf 140200686117039) (lf 1648386740299874350) (lf 3422724115)) (node (lf 122058542678158) (lf 5436448837) (lf 141304358887615) (lf 122058542678158)) (node (lf 97318121824421) (lf 6308945990) (lf 3211583) (lf 97318121824421))) (node (node (lf 2617319431) (lf 9002839869819446395028) (lf 486445941139456036) (lf 1474612)) (node (lf 10268876947) (lf 35738289143840) (lf 1153052362330144944) (lf 10268876947)) (node (lf 15101075617) (lf 7449862223) (lf 3227907) (lf 15101075617)) (node (lf 1433773) (lf 15101272217) (lf 3195211) (lf 1433773))) (node (node (lf 9739988966106397196292) (lf 12416524441) (lf 495453140528414758) (lf 139652339056726)) (node (lf 47830433718279) (lf 15369674949) (lf 2023635) (lf 47830433718279)) (node (lf 10773348923201055662084) (lf 1712333) (lf 3326231) (lf 10773348923201055662084)) (node (lf 7449485359) (lf 123709890928845) (lf 3342685) (lf 7449485359))) (node (node (lf 112709673787525) (lf 35738222026805) (lf 15638257833) (lf 112709673787525)) (node (lf 7969822190145161560200) (lf 14564253893) (lf 2023655) (lf 7969822190145161560200)) (node (lf 1324114368627269638) (lf 51132995510293) (lf 3244331) (lf 1324114368627269638)) (node (lf 11215908654132681342992) (lf 140202833862875) (lf 3285391) (lf 11215908654132681342992)))) (node (node (node (lf 4630618117) (lf 1532083) (lf 8302034753247350751392) (lf 125354526933016)) (node (lf 14161240211) (lf 17114325179) (lf 17114718415) (lf 14161240211)) (node (lf 53330676293657) (lf 7315497029) (lf 9445881521099733975230) (lf 53330676293657)) (node (lf 97318121824393) (lf 9076798002144061571270) (lf 3178821) (lf 97318121824393))) (node (node (lf 4764917767) (lf 12819308711) (lf 9003074085041039229124) (lf 123158187999296)) (node (lf 14295408787) (lf 1153027620231119024) (lf 1153051262549885104) (lf 14295408787)) (node (lf 12953329809) (lf 16040714439) (lf 3318163) (lf 12953329809)) (node (lf 4094042157) (lf 8255168603) (lf 3342667) (lf 4094042157))) (node (node (lf 10268778631) (lf 106115288604825) (lf 9076870068535266394278) (lf 139653010145376)) (node (lf 18143619768341) (lf 1630279) (lf 2056371) (lf 18143619768341)) (node (lf 99517145063557) (lf 1843409) (lf 3178789) (lf 99517145063557)) (node (lf 11879702695) (lf 1826911) (lf 3318163) (lf 11879702695))) (node (node (lf 11745239183) (lf 1564735) (lf 1908905) (lf 11745239183)) (node (lf 1532059) (lf 1044949476048404616) (lf 1702429936633724986) (lf 1532059)) (node (lf 127004935774343) (lf 50583239688212) (lf 3178801) (lf 127004935774343)) (node (lf 11879702673) (lf 15101321431) (lf 3187075) (lf 11879702673)))) (node (node (node (lf 10000343173) (lf 32988906012708) (lf 9445746396616225063072) (lf 105564391079976)) (node (lf 46730922074131) (lf 17114325167) (lf 1144045712428351662) (lf 46730922074131)) (node (lf 1319057) (lf 15906480325) (lf 17249067233) (lf 1319057)) (node (lf 97318121808009) (lf 1108007568621101254) (lf 3293509) (lf 97318121808009))) (node (node (lf 11208351879) (lf 135252279705766) (lf 9003074085041038983332) (lf 139650862661696)) (node (lf 14295441557) (lf 1153027619828400288) (lf 8188084274) (lf 14295441557)) (node (lf 1351717) (lf 1712209) (lf 3293449) (lf 1351717)) (node (lf 3984766962290204639244) (lf 1810525) (lf 3260753) (lf 3984766962290204639244))) (node (node (lf 10268778629) (lf 8254890043) (lf 7047274597) (lf 1884262)) (node (lf 17593863946260) (lf 1468229558850871302) (lf 9224480056518695862450) (lf 17593863946260)) (node (lf 125906229502117) (lf 14430150867) (lf 3162407) (lf 125906229502117)) (node (lf 16040452263) (lf 69825498701911) (lf 3342691) (lf 16040452263))) (node (node (lf 2951623176328392572936) (lf 1432213954964701230) (lf 15906676941) (lf 2951623176328392572936)) (node (lf 14832328845) (lf 647245) (lf 2089087) (lf 14832328845)) (node (lf 1384489) (lf 9003002018649834406084) (lf 3195187) (lf 1384489)) (node (lf 11879686289) (lf 14967070935) (lf 83572547584016) (lf 11879686289))))) (node (node (node (node (lf 155655) (lf 1466419) (lf 1843297) (lf 123154966773776)) (node (lf 7674638256168252833928) (lf 1581247) (lf 69826438291535) (lf 7674638256168252833928)) (node (lf 104464343318670) (lf 1794255) (lf 69827176546366) (lf 104464343318670)) (node (lf 468396903785332744) (lf 9003002018649834291348) (lf 3277117) (lf 468396903785332744))) (node (node (lf 7231862348606289805445) (lf 828761849185206420) (lf 1876069) (lf 105565196386356)) (node (lf 46732801122309) (lf 35738221944865) (lf 17248936145) (lf 46732801122309)) (node (lf 15100813465) (lf 7449747535) (lf 3162371) (lf 15100813465)) (node (lf 483373) (lf 14564384921) (lf 3293511) (lf 483373))) (node (node (lf 13745036271621) (lf 12416622745) (lf 56631493189671) (lf 123159664394326)) (node (lf 14295670933) (lf 1459221259950268420) (lf 2007219) (lf 14295670933)) (node (lf 55528088969221) (lf 14027448465) (lf 3211543) (lf 55528088969221)) (node (lf 15906218125) (lf 123709890978005) (lf 3244381) (lf 15906218125))) (node (node (lf 11342651529) (lf 12550824091) (lf 15638257893) (lf 11342651529)) (node (lf 972865490711117960) (lf 14430036103) (lf 17114783959) (lf 972865490711117960)) (node (lf 56628003282983) (lf 14698569875) (lf 3326247) (lf 56628003282983)) (node (lf 35737416605737) (lf 12913288357932669026382) (lf 3162479) (lf 35737416605737)))) (node (node (node (lf 1409359877) (lf 1482931) (lf 53332622934048) (lf 105563317338136)) (node (lf 3422740499) (lf 17114341567) (lf 17114718439) (lf 3422740499)) (node (lf 1318945) (lf 6241787981) (lf 140203773386943) (lf 1318945)) (node (lf 101716168335525) (lf 6308945942) (lf 3277119) (lf 101716168335525))) (node (node (lf 4764803079) (lf 1098977826827436180) (lf 468429893160960036) (lf 139650057355316)) (node (lf 99516071190675) (lf 35738289045536) (lf 1071986469257216176) (lf 99516071190675)) (node (lf 10805780625) (lf 14027448519) (lf 3252619) (lf 10805780625)) (node (lf 12483674284) (lf 1008925627905638552) (lf 3244363) (lf 12483674284))) (node (node (lf 9740061023700435124228) (lf 106115288703145) (lf 468430992672604198) (lf 125359358771296)) (node (lf 1252013892092182534) (lf 14295801989) (lf 2023603) (lf 1252013892092182534)) (node (lf 10773348927599370608644) (lf 14027432081) (lf 3195163) (lf 10773348927599370608644)) (node (lf 4228243495) (lf 15101305045) (lf 3162463) (lf 4228243495))) (node (node (lf 11611021453) (lf 35738221977645) (lf 1908965) (lf 11611021453)) (node (lf 155037179535378) (lf 14564253833) (lf 2023639) (lf 155037179535378)) (node (lf 11745435815) (lf 6174711876) (lf 3260715) (lf 11745435815)) (node (lf 106114751783081) (lf 15101321435) (lf 3309935) (lf 106114751783081)))) (node (node (node (lf 2483200005) (lf 1466515) (lf 9445746397716005191840) (lf 126454038577176)) (node (lf 945853788618653843) (lf 1564847) (lf 17114718383) (lf 945853788618653843)) (node (lf 53330676293649) (lf 7315628109) (lf 9445881521099197104318) (lf 53330676293649)) (node (lf 128104984289447) (lf 999917878962176198) (lf 3195205) (lf 128104984289447))) (node (node (lf 4765048839) (lf 104465954128038) (lf 9003074085041039229092) (lf 125357211287616)) (node (lf 117110136283283) (lf 1153027620231119008) (lf 1007715) (lf 117110136283283)) (node (lf 15100813457) (lf 13893165199) (lf 3326211) (lf 15100813457)) (node (lf 7315267629) (lf 16846135515) (lf 3178833) (lf 7315267629))) (node (node (lf 11342520455) (lf 864792845361676440) (lf 9076843046387410583718) (lf 126459138850916)) (node (lf 13745439023113) (lf 56630687948871) (lf 1859795) (lf 13745439023113)) (node (lf 125906229469349) (lf 15101206673) (lf 3227941) (lf 125906229469349)) (node (lf 12819243183) (lf 53332690034775) (lf 3342687) (lf 12819243183))) (node (node (lf 13892722831) (lf 69823350956091) (lf 1941613) (lf 13892722831)) (node (lf 1794203) (lf 1044953874094915720) (lf 17114816731) (lf 1794203)) (node (lf 15503581351) (lf 121510599237843) (lf 3211569) (lf 15503581351)) (node (lf 106114751766697) (lf 140202833862863) (lf 3219847) (lf 106114751766697)))) (node (node (node (lf 11074084997) (lf 32988906012692) (lf 1859683) (lf 123156577386536)) (node (lf 46732801122323) (lf 1581121) (lf 17248936173) (lf 46732801122323)) (node (lf 1581217) (lf 8707854109071898083468) (lf 17249067201) (lf 1581217)) (node (lf 8560118005452542083208) (lf 1108007568553951430) (lf 3342661) (lf 8560118005452542083208))) (node (node (lf 13356032135) (lf 135252682408102) (lf 1892455) (lf 123159530176596)) (node (lf 99516071190661) (lf 1613893) (lf 2023669) (lf 99516071190661)) (node (lf 29140078370853) (lf 53331750412305) (lf 3326217) (lf 29140078370853)) (node (lf 11879686309) (lf 53332555817045) (lf 3293521) (lf 11879686309))) (node (node (lf 11342520453) (lf 4228341811) (lf 57731273498665) (lf 139653412798566)) (node (lf 13745371906056) (lf 14430101703) (lf 16443547861) (lf 13745371906056)) (node (lf 125906229436549) (lf 14698586323) (lf 3211559) (lf 125906229436549)) (node (lf 16040583343) (lf 69825498701903) (lf 3178861) (lf 16040583343))) (node (node (lf 79724190736521) (lf 12953575611) (lf 15906676909) (lf 79724190736521)) (node (lf 14832377997) (lf 745549) (lf 69827243663455) (lf 14832377997)) (node (lf 26940786663461) (lf 8117540287063797563540) (lf 3227955) (lf 26940786663461)) (node (lf 106114751733905) (lf 17114587355) (lf 98965710602256) (lf 106114751733905))))) (node (node (node (node (lf 141838207991812) (lf 3959857203) (lf 53332690051153) (lf 1179664)) (node (lf 1204243) (lf 17114341567) (lf 69826438291503) (lf 1204243)) (node (lf 122058542678170) (lf 14631420108) (lf 69827176415294) (lf 122058542678170)) (node (lf 468400752277372936) (lf 1761367) (lf 3309885) (lf 468400752277372936))) (node (node (lf 1105927) (lf 1098979476296319140) (lf 57731139018789) (lf 123157382692916)) (node (lf 10182836929063844724740) (lf 292768064666468384) (lf 17248936113) (lf 10182836929063844724740)) (node (lf 12953329809) (lf 6375989319) (lf 3187075) (lf 12953329809)) (node (lf 483375) (lf 15101272277) (lf 3342663) (lf 483375))) (node (node (lf 22541666164741) (lf 12953526441) (lf 61029808136231) (lf 126458199326806)) (node (lf 117110136283269) (lf 14295867589) (lf 2056439) (lf 117110136283269)) (node (lf 29140078338053) (lf 14027448465) (lf 3277079) (lf 29140078338053)) (node (lf 3288719399) (lf 15101305051) (lf 3277149) (lf 3288719399))) (node (node (lf 1207006484530044932) (lf 16845856923) (lf 1908967) (lf 1207006484530044932)) (node (lf 972878685320454292) (lf 15503777927) (lf 2089207) (lf 972878685320454292)) (node (lf 56627600613383) (lf 981902380739747986) (lf 3162411) (lf 56627600613383)) (node (lf 26941055115281) (lf 12913288357382577635406) (lf 3211631) (lf 26941055115281)))) (node (node (node (lf 2483101701) (lf 12550840499) (lf 53332622835744) (lf 116558433779736)) (node (lf 225194276496244755) (lf 1564859) (lf 16040911055) (lf 225194276496244755)) (node (lf 35736342700049) (lf 7315529805) (lf 9445881521099734106334) (lf 35736342700049)) (node (lf 92919941079177) (lf 5839044630) (lf 3326271) (lf 92919941079177))) (node (node (lf 1543626759) (lf 1098979476296204436) (lf 486445941139210276) (lf 116561118134336)) (node (lf 117108257235091) (lf 35738154827808) (lf 1153052362329948336) (lf 117108257235091)) (node (lf 12953329817) (lf 14966989007) (lf 3260675) (lf 12953329817)) (node (lf 1417261) (lf 6376104027) (lf 3260747) (lf 1417261))) (node (node (lf 9731907719) (lf 106115288703129) (lf 131407143297191) (lf 126458870415456)) (node (lf 1252047976952643590) (lf 15369543813) (lf 2056419) (lf 1252047976952643590)) (node (lf 99517413531813) (lf 15101206733) (lf 3326235) (lf 99517413531813)) (node (lf 7449468967) (lf 15101305037) (lf 3211615) (lf 7449468967))) (node (node (lf 13758505101) (lf 1423172670715281452) (lf 15638241449) (lf 13758505101)) (node (lf 155037179789339) (lf 1044953874766020804) (lf 8523833435) (lf 155037179789339)) (node (lf 11342766215) (lf 6174711828) (lf 3309867) (lf 11342766215)) (node (lf 11879702697) (lf 123710025162959) (lf 3342703) (lf 11879702697)))) (node (node (node (lf 4630683653) (lf 1482805) (lf 9445746397716005126304) (lf 1245208)) (node (lf 1220629) (lf 17114325167) (lf 140203773452495) (lf 1220629)) (node (lf 1297089473536073744) (lf 6241755149) (lf 9445881518900173848766) (lf 1297089473536073744)) (node (lf 101716168335497) (lf 1108007568621101266) (lf 3227973) (lf 101716168335497))) (node (node (lf 11208302727) (lf 1107989974287270054) (lf 8707908163813707907236) (lf 126456722931776)) (node (lf 10268876933) (lf 1153027620231053472) (lf 1007667) (lf 10268876933)) (node (lf 15101075617) (lf 16040714383) (lf 3350935) (lf 15101075617)) (node (lf 4094009381) (lf 14698569883) (lf 3211601) (lf 4094009381))) (node (node (lf 9731907717) (lf 4228358203) (lf 9076870068535266164902) (lf 1867876)) (node (lf 18143619768329) (lf 56630687883271) (lf 1859763) (lf 18143619768329)) (node (lf 125905424130181) (lf 1712273) (lf 3309861) (lf 125905424130181)) (node (lf 12819226791) (lf 69825498701915) (lf 3162467) (lf 12819226791))) (node (node (lf 13892968591) (lf 69823350956079) (lf 200118431940684) (lf 13892968591)) (node (lf 14698373275) (lf 1044953874766020744) (lf 17114816699) (lf 14698373275)) (node (lf 15503515783) (lf 119311307530389) (lf 3326257) (lf 15503515783)) (node (lf 11879686313) (lf 15101321423) (lf 3277179) (lf 11879686313)))) (node (node (node (lf 13221568645) (lf 29140413874196) (lf 6913040483) (lf 125355600674856)) (node (lf 29138736029701) (lf 35738356260913) (lf 16040960177) (lf 29138736029701)) (node (lf 1843361) (lf 1695823) (lf 141304358772929) (lf 1843361)) (node (lf 8560118009301034123400) (lf 123709622509781) (lf 3162439) (lf 8560118009301034123400))) (node (node (lf 891803995215036551) (lf 135252682358950) (lf 61029942616135) (lf 126458065109076)) (node (lf 117110136316053) (lf 55531042086981) (lf 2056437) (lf 117110136316053)) (node (lf 55528357437477) (lf 1513254010252525584) (lf 3178765) (lf 55528357437477)) (node (lf 15906250925) (lf 53332555767885) (lf 3342673) (lf 15906250925))) (node (node (lf 92919001391241) (lf 4228341787) (lf 7047274537) (lf 2080894)) (node (lf 17593863946248) (lf 15503843527) (lf 16443547829) (lf 17593863946248)) (node (lf 810742502202318980) (lf 14295916691) (lf 3227943) (lf 810742502202318980)) (node (lf 16040452239) (lf 69825364451415) (lf 3195245) (lf 16040452239))) (node (node (lf 7674566190327676371080) (lf 12953575611) (lf 15906480301) (lf 7674566190327676371080)) (node (lf 120957017735316) (lf 745551) (lf 69827243532351) (lf 120957017735316)) (node (lf 26940786663433) (lf 9003002018649834406036) (lf 3309875) (lf 26940786663433)) (node (lf 12953460905) (lf 14967038159) (lf 105562780467216) (lf 12953460905))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198616a83d90715 0x8d611a84cd0479 0x8ba11ec0a301b5 0x564112c225098a) (w 0x83411c422f8182 0xa0414581ac8cc7 0x1996051821c8503 0x10de21b84c10875)) (q (w 0x64e0cb81930561 0x114a0cbc1df00f1 0xc1a0efc4cd09ae 0x199e1fb843b87da) (w 0xdf61c284c306f9 0xe6a1c2c4d106fd 0xb741cac3950996 0x17ac2b0439b87de))) (q (q (w 0x1944095863887df 0x9fc14481ac8ac3 0xa2609180e884ff 0x16aa334c41f0891) (w 0x147c20a466b8bea 0xa6411a466d87f2 0x139c14c82388cdf 0x186c23886348ce3)) (q (w 0x19d623886128ce7 0x186a33bc3a90c5d 0x183233cc2490496 0x182633c8609048e) (w 0xe6233cc6710c75 0xeac319467b85c6 0x19fe1d586528cfb 0x38a2a6c5f50a99)))) (q (q (q (w 0x46407146818172 0x7d60fa81ac8d07 0x106a342c2c706f9 0x14cc2a4468786a6) (w 0x15bc2e985b08a67 0x6b22a4c1a90602 0xb940054689892a 0x48c14682b88d17)) (q (w 0x6a429b85708d1b 0x1a3e27382388ae3 0x10b2348c16f0469 0x14dc2a546938972) (w 0x1a560de81ac8a97 0x25234bc2e50731 0x1a6e10a869981e2 0x13ac22b469d8166))) (q (q (w 0x1a860b682348d3f 0x314351c20d0451 0x1a9e14881ac8d4b 0x1892354c2850471) (w 0x10b2355c6270272 0x13bc28346ad883e 0x1ac6273823a8d5f 0x126a2b7c56f0351)) (q (w 0xc6c25446b38666 0x1ade0ff82b88d6b 0x1a1235cc4ed0475 0x18407246bb87a2) (w 0x1afe05b80ea8d7b 0x14aa360c2cb0871 0x1c2b586c38be2 0x1c36185ac8d8b))))) (q (q (q (q (w 0x17c42d646c38602 0x1b261ed838a8d8f 0x25229ac5370a69 0x17cc2d445378422) (w 0x19e03383010a7e 0x60a29fc21309b5 0x84c0d646cb8286 0x1b3e13e82b48d9b)) (q (w 0x12ac196847f060d 0x6fc254432d8962 0x12a424081bf8962 0x120627b81ac88ff) (w 0x12ae296852b000d 0x37a295c0f3020d 0x15c42f7452d8092 0x1b4e36682388da3))) (q (q (w 0x83411346d582ea 0x1b1636281a8844f 0xc022b5c56b0351 0x3d41dc45ad8b5a) (w 0x1b6627a83fd0daf 0xdc236dc0a3043d 0x12dc28346dd857a 0x149c29280068dbf)) (q (w 0x149e14282b08a4b 0xc1a370c3fd0a31 0x9d436846e381ea 0x140c28381d10912) (w 0x1b9614c85188da3 0x202373c09f01c1 0xb441be46e983f6 0xd7c10a84da85a3)))) (q (q (q (w 0x1a761af869c8dd7 0x186a376c2930a31 0xd6c1cb46ef82e2 0x99c13284da8de3) (w 0xc0433585ce84cb 0x13dc376426787ce 0x1e60ec80788cd7 0x1b8a376c1e9055d)) (q (w 0x199c0858107066a 0x1b8e15e837c8ccf 0x1bce10f84b90855 0xe6237ac0730105) (w 0x144a1ccc4ed06c6 0x107c22546f787f2 0x16562fa85948df3 0x121c2a446fb8b6e))) (q (q (w 0x108c22946fd890a 0x7c436781ac8dff 0x1afa367c2bb03f2 0x3cc13446bf80b6) (w 0x139c14382368e03 0xe7e1cf86f08e07 0x1a52378c0f301fd 0x14d400341d583aa)) (q (w 0x1a561f883948a6b 0x20a039c0730215 0xa5c353470580e2 0x198c0eb823a852f) (w 0x13ac33141d7841a 0x1c1e169838a8d4f 0x198a384c41f0899 0x1442385c28709ce)))))) (q (q (q (q (q (w 0x119c17b470d8902 0xb24219470f86a6 0xa1411a471188f6 0x1c3e173870e8e27) (w 0x145c28984950901 0xc0436385968e2b 0x83433846c7858a 0x145426385168e2f)) (q (w 0x840e081608a2b 0x65e19b819682c3 0xe6a03cc03b00f1 0x90438543378746) (w 0x145e12287168737 0x1b52360c4dd0d81 0x47c33346d589d6 0x14c629880068ccf))) (q (q (w 0x1a294c529000d 0x159c0d440078a5e 0x159e2b481a88a5f 0x82a0d4c56d0351) (w 0x15ec10545698afa 0x15ee2bf820a8adb 0xc02105c5790415 0x16ac18045798b52)) (q (w 0x15fe2d783008afb 0xc022d4c5b10601 0x176c21043018b66 0x16be2ec84208b57) (w 0x13ca210c5d70841 0x17e427945b18bee 0x156e2f9855a89e7 0x17322cfc5f30b3d)))) (q (q (q (w 0x17cc2f245b38be6 0x14be2f9852e8b9b 0x15e2105c5f30415 0x17cc21045798be6) (w 0x150e2fa85428843 0x177a2e1c5f50b85 0x17d429445d78bea 0x159e2fa85668a53)) (q (w 0x15f22b6c5f50ad9 0x17c42aa457d8bea 0x157e2f8855e8aab 0x168a2cbc5f10b2d) (w 0x17c42b445a38be2 0x16662f585988ad3 0x1a2ddc5eb0b75 0x17ac0d440078bd6))) (q (q (w 0x15fe2f5857e8353 0x166a29dc5d30a75 0x174c2d2459b8ba6 0x16f62e985bc8b4b) (w 0x14c22e4c5d30b91 0x174c2d445318ba6 0x163e2c8858e8b53 0x153a2acc5910ab1)) (q (w 0x16442b2454f8b22 0x14f62c8853c8acb 0x15422c4c5910b11 0x16442bb45518b22) (w 0x164636a82348aef 0x10ba2e9c1430de5 0x1a4c10d45d98286 0x14c38745db8286))))) (q (q (q (q (w 0x82410386c48bbf 0x88410e81410bcb 0xd4c16782f88bd7 0x13ac22a45f188da) (w 0x1a3a2fac1710be7 0xc4c2a445f7852e 0x17e6215842d036a 0x67411b829103a9)) (q (w 0x123423481df033e 0x114a0efc17109ce 0x86a148c48d02e2 0x584081468f8286) (w 0x16041384161844a 0x9cc15846938a5e 0x1b5603681ac8d8b 0x2a357c3d70d5d))) (q (q (w 0x151c06746f38162 0x83c380470b800e 0x1c6609f8692841f 0x3c410883630129) (w 0xc438540958162 0x37c0c380a10136 0x904354421181c2 0xdb2354c4ed041a)) (q (w 0xf5c206471b877a 0x4ec116471d877a 0xdfa38fc20d012e 0x51416147218742) (w 0xf0a391c4290856 0x1a4a392c5790b82 0x15c04247278372 0x13c382472980d2)))) (q (q (q (w 0x1cae14682b68e0b 0x1cb62c784f104f1 0x212397c2410561 0x1a402b8307068a) (w 0x1cc61208238868b 0x212397c2850e5d 0x15c183834d00d6 0xe741b183610016)) (q (w 0x1d40ec8179089e 0x8fc085851900e2 0x1ae27284010532 0x1cce1ad83a1072d) (w 0x196a0acc1590049 0x1cd616982e30cd2 0x62421780470585 0xe561ff83948e6f))) (q (q (w 0x141239cc3570e51 0x142239dc1c90396 0x2a39ec1c90396 0x1cfe1ab87290e0a) (w 0x1cba3a0c607012a 0x25c0704743823a 0x83409d8181045a 0x1d1e106822c8e8b)) (q (w 0x10c06f80310309 0x43408887408e93 0x147408e872a8e83 0xe74268806a8e97) (w 0x1cd4276820d0236 0x173438e848b0cbe 0xcfc2db85b50afa 0x18e40f481e30c0e))))))) (q (q (q (q (q (q (w 0x10341e983230d52 0xdb415f87410822 0x15d2035c1e102f6 0x16d60f584790bae) (w 0x11e2187c1b5061e 0x6123a6c5790bba 0x6d43a6474f808e 0x1cae28e872a8ea3)) (q (w 0x12d420f84890a05 0x7ac0d281b10bf2 0x1d4e2be85750bce 0x1d560f5852f0ae5) (w 0x11e23abc1e10e81 0x14d42ce4759836a 0x1d7600b875b8586 0x1d7e10682410451))) (q (q (w 0x1d8629285410151 0x3823b1c4ed0e65 0x13943994765802e 0x33c2a583008e67) (w 0x15a42b547678e92 0x1224282476984ba 0x19041e987628ed7 0x90414382b28ec7)) (q (w 0x1d8c206476d8a3a 0x12ea035c06b0eae 0x107c25d475784b2 0xafc1b647638912) (w 0x1bee37d833e8edf 0x33a3b8c0330899 0x71c37c47738086 0x28407047758396)))) (q (q (q (w 0x107c2154777808e 0x1dee12082248ef3 0xc9c3bec32b0891 0x1d9602387648eff) (w 0x38406f80890a69 0x1dc23c0c181028a 0xc2c16147718062 0x1e16200865e8f07)) (q (w 0x1d3a3c3c48d0961 0x17742f185250f02 0x25c3bd86388e9f 0xbf419f478181c2) (w 0x6043c0478985fe 0xc543a6478b8276 0x17e62fc842b034a 0x1e361888315085d))) (q (q (w 0x171c3c7c09b0785 0x1e462d6857f0956 0x12240d282790a09 0x15dc2f6873b03d6) (w 0xc042d484b50b1a 0x1d443bc842b0afe 0xebc204878b0f1a 0xc5c033457787ba)) (q (w 0x514385802f00f6 0x1e343b3402f8112 0x37c0708089005e 0xf742bb804903ce) (w 0xbe2048407075e 0x9cc33182410c71 0x6c43aa84f10a0e 0x16d2033c73d09da))))) (q (q (q (q (w 0x13b411f407b836a 0x14a218bc20d03cf 0x1d542ba825f011e 0xef4077425f83d6) (w 0x165429482c3011e 0x69413c858b0a9a 0x10c06c80d704be 0xc5c0b18185008e)) (q (w 0x12e425a850704e6 0x1e3403d842b085e 0x19e39e811100ce 0x140c3b483250ec5) (w 0x13c404485cd0a0e 0x1d5406f80e10ae6 0x85c0d8818103d6 0x16543c1407b8e7a))) (q (q (w 0x12243a985e7077a 0x12d43b28503064a 0x1ec3bc842b085e 0x103c186873d061e) (w 0x23e1ad872080f7 0x17e2077c0490f01 0x9cc3578507096a 0x4ec0c28163047e)) (q (w 0x1ec024833d01de 0xbc39e8067081e 0xbe03584ed041a 0xf0c2e385990585) (w 0x1c8c1b5842880cf 0x3be18a875080f7 0x1daa0f5c1130e89 0x15242be82750bce)))) (q (q (q (w 0x1e342158779096a 0x1d642b885e284bf 0x2a61de80a8861f 0x1aba18bc4b50a05) (w 0xcf618780ef04ea 0x10ac3bc84b50da1 0xc3c215433d867a 0x14242818275096a)) (q (w 0xcf6186833d064a 0x1414244841f00f5 0x179c2cb827509e2 0x1ee2be85ad0a92) (w 0x23e32084e1011d 0x38404b807b077e 0xf74077825f0302 0x78c08983bb075e))) (q (q (w 0x13c4283407b83ca 0xc9418b425f84ea 0x97c18785490852 0x1384320871d06d6) (w 0xcf40c081eb01c2 0x1ac03d840f061a 0xbc0f281e30226 0x1ee1d78266805f)) (q (w 0x7ae31c851d0cbd 0x10a2133c6a90c71 0x13843204317862a 0x19e1b58066867b) (w 0x123423383570959 0x101e32f86070cb6 0x11422a6c1e108ea 0x15ce246846705c6)))))) (q (q (q (q (q (w 0x10a432f865b083a 0x13b42a6808f06d6 0x1dc2047c0970776 0x2a42be454d883e) (w 0x2a619f85b70a86 0x224385854d011d 0x5140f4802f00d6 0x44c0c080df01c2)) (q (w 0x1e3403d408f84ce 0xb0c3ac842e80f7 0x26c2db85950bae 0x1ec20780a9067e) (w 0x37c02380db0f1a 0x1d3c2e4878e8153 0x19c21787590bc2 0x11c0bf80a905fe))) (q (q (w 0x1e343a480df01b6 0x1e0c1de857c80cf 0x16542eb8759085e 0x2a63c6833f0b6e) (w 0x1d642a1c77902d5 0x14d429485e30aba 0x15d60c280e10112 0x1ee03d80a9081d)) (q (w 0x11d4228841d0855 0x101c246846705c6 0x784276865f0cb6 0x101e19380a98e12) (w 0x101c20783210151 0x1d242ba817f00f6 0x7a40f180670f1a 0x5aa033c2170226)))) (q (q (q (w 0x1d6420f85dd0ab6 0x1d940c2842f085a 0x1d243c68067008e 0x44c017806b011e) (w 0x140a017c26703c6 0x19e1ee840f064a 0x1d82035c20d0e61 0xbc32b407b8112)) (q (w 0x23e00a8184805f 0x9ea054c30b06d9 0x123428c417f80ce 0x60c3a4854284cf) (w 0x159c1f7813f0372 0x1a4a203c58b0b1a 0x107615682af04ae 0x1cdc0b585650b39))) (q (q (w 0x60c3c687490ef2 0xabc20e813f0372 0x5140238188883b 0xebc3c4840e88eb) (w 0xc341f3840e8a87 0x17242a183c305f6 0x16142c385b30b76 0x19ea2a1c2710b02)) (q (w 0x150a2bac35b0742 0x9dc0e681870092 0xab412b82170346 0x107610b841d055e) (w 0x5ac2ae817f0af9 0x1de421584b50e92 0x1a4c09f81b90306 0xef41df8257080e))))) (q (q (q (q (w 0x119c179417f842e 0x181c32d873506ae 0x149404d8371057a 0x160402080430092) (w 0x73413882110df2 0x85c0bf81a303a2 0x11d415782ad04ae 0x61a0bfc02f083a)) (q (w 0x4ec0c4421182c6 0x1076038800a880f 0x150e070871f0311 0x214141827d0da9) (w 0x4cc1ab82030562 0x10402482410c0e 0x25c203877a84fb 0xbc31c827d01c2))) (q (q (w 0x7c40d6417f82fe 0xa0e089863884fb 0x44430382030e81 0x16e20bfc17f0506) (w 0xdbc19f809b0956 0x1c62203c0430092 0x6240c38257039a 0x18e420382af055a)) (q (w 0x104420680a90646 0x5fc01782170eee 0x1e0c18586fa880f 0x10bc0e687268aef) (w 0x1a4a217c2570306 0x16ec3c483e704ee 0x9c42c085850b66 0x95c191842f027e)))) (q (q (q (w 0xab42a180490aee 0xc8c23a8217055e 0x18e419e8411081a 0x1412017c17f005e) (w 0x1aa4017417f89e2 0x1aa414186a9080e 0x7e415b402f8cae 0x1474146811d0e2a)) (q (w 0xc8e2f784888507 0x195a19ec2030e7d 0x114a017c02f08c2 0x15ba1f3c467091a) (w 0xab2203c1e303ca 0x5d4229442f84ee 0xbc32445438922 0x1db40fc8714805f))) (q (q (w 0x15de28e84e7050e 0x11422c6c58d04f5 0xb8c246839d09aa 0x133c28c459588ce) (w 0x165627485948b67 0x1c522dac4ed0d2d 0x1c322dbc51d0502 0x14740fc81f10502)) (q (w 0x16e62f684888503 0xade1018127056d 0x1d41a3811b00fd 0xf741eb85ac8b77) (w 0x9f60fc827c87af 0x17361ce84d508a9 0xe4a2ebc2dd060d 0xbba1c9c2dd07fe)))))))) (q (q (q (q (q (q (q (w 0xe0200fc2f7003e 0x31411443ff816a 0x1a4e3ba82ac8bf3 0xb6234bc77f081d) (w 0xc8422446a9806a 0x8da192c697064a 0x13942b9469782da 0xa4623482908ae7)) (q (w 0xdce16080a106e5 0x1b4600385470199 0x1b561fb83410831 0x3aa37dc33105d1) (w 0xad2075c05b017a 0x1234140470d850e 0x11ec259428189c6 0x76c22781788e33))) (q (q (w 0x14c00541db807a 0x14942c982c4889f 0x65e0cb85188e3f 0x65a390c06d0109) (w 0x28c1b7419789a6 0x1c3608e870c8e47 0x1bca393c3530965 0xd4c20c46f38182)) (q (w 0xebc1b747318746 0x1cde05183708e6b 0x148409b83f30e61 0x30c166837c8e63) (w 0x1cf61ac8416859b 0x1142133c4e304cd 0x138c24b873f85be 0x138c246850e892f)))) (q (q (q (w 0x124c1fa85148e83 0x137416583808e8b 0x1d260e1815e8703 0x1a3628e81ff0d19) (w 0x145233dc4e90cf5 0x104a3a7c4930806 0x44c206475386a6 0x1d9609086bc8ec7)) (q (w 0x17e090805f01c5 0xac23b3c1e90559 0xd0c17c476b84fe 0x1dfe1a484128edb) (w 0x3823c0c353082d 0xd7c1bf47838092 0x17c602d85f08f13 0x104a3c5c35f0701))) (q (q (w 0xb8c22b478f87ee 0x47c209479389d2 0xd841cb4795879e 0x19ee1b1867a8f2f) (w 0x2161a8806f0109 0xbe21a8c3430961 0xfec1cb47998696 0x1d24219436186c2)) (q (w 0x1d2626184d50872 0x1e2a3cdc35305f1 0x14c07440af815e 0x1e7609880e68f17) (w 0xaba3cfc299047d 0x131421c47a1822a 0x1b9627386e48f47 0x8aa3d2c1710475))))) (q (q (q (q (w 0x3a23d3c20d09be 0x1e723d4c3ab00ca 0x157c0b5479d8756 0x7060e0815e8f57) (w 0x1e9a3cfc4e70f3d 0x83a3d3c24302aa 0x83e0d684810526 0x7d2149c1fb03e6)) (q (w 0xe417441ed83da 0xe617782f90666 0xc020fac4e308a1 0x15d218ac315075e) (w 0x13ac29f457589d2 0x123427184568a7f 0x11340e7816888af 0x35c20747ad8892))) (q (q (w 0x274052853481af 0xd041a483068f5f 0x17962f2821c8693 0x88410480190da1) (w 0xad23d8c36b043a 0x1ece14382b58a3e 0x13ca3dac32105b5 0x12f411444f38b52)) (q (w 0x5d437f47b7841a 0xcfc2de85ec8dff 0xc3428180670912 0xf6c089840f081a) (w 0x16f6211857280cf 0xab22f6c53d0095 0x3c429b47b9821a 0x19434147bb86be)))) (q (q (q (w 0x1dae091876a8f7b 0x38a3dfc2870d6d 0xb2c1c147c180a2 0x124c1a847c389ba) (w 0x1f16109823686a3 0x1a1e09883ab0d0d 0x16123e3c06501c5 0x161613782c50b32)) (q (w 0x392371c0970dc5 0x13bc25d47c980ca 0x1f3618683c28f97 0x106a3b1c3db0ec5) (w 0x1b2220dc353074e 0x13ac37f47cf8642 0x1f4608982ae8dff 0xaea384c45b0e11))) (q (q (w 0x1b3a3e9c1ff048e 0xea405747d58492 0x19ee1d2867a815f 0x1be22efc3ab0bbd) (w 0x116c2a647d788b6 0xa4627182908a9b 0x1f022f8c3ab0be1 0x116c3bc47c18496)) (q (w 0x1f6e12086ce8fb3 0x1d9a2fcc4e10bf1 0xc3405447dd821e 0x117c23086548153) (w 0xef41df83008fbf 0x107c0a1842c8fc3 0x6123f2c45b0fc7 0x1cf23f3c1670086)))))) (q (q (q (q (q (w 0x7ec259473d8a36 0x1fae27384da8fd3 0x18ac30b85170cbd 0x1fbe064838c8fdb) (w 0x1fc6028816f0339 0xe2c06482d50d85 0x173c1f246c3871a 0xbac1bf47f38afa)) (q (w 0x14942a080a685d7 0x150612887c6814f 0x105a3fac1b10299 0x8d21a7c34f079e) (w 0x1c0a3fbc285048e 0x174a381c24702e2 0xf7c28147f98146 0x169c16d47fb89de))) (q (q (w 0x199610386648ffb 0xe0e26084d50705 0xc36207830d0819 0x1ffe028816f033d) (w 0x11e2400c24b0c2d 0x107c3f1842b0626 0x6f425647e38286 0x149429c41c38386)) (q (w 0x157c0b44539809a 0xf8428448038ad6 0xdbc1d884f2900b 0xf6c28444f38976) (w 0x16c625d85b1100f 0xd8c1cbc4ed072d 0x202e0a1821e9013 0x3aa0e2c1c50205)))) (q (q (q (w 0x6a42c640eb849e 0x89e12182268353 0x16b2053c089014d 0x12222c6c3d907aa) (w 0x5b4366480d8396 0x14620b6c2350bee 0x13ac3d245f7852e 0x203e05d80e68f4b)) (q (w 0x20462d685a305b5 0x10ca409c0ab01cd 0x28c06e481588da 0x14462718510902f) (w 0x38a3fec5350ff9 0x13ac0354819816e 0x2a40ec2851037 0x208605b881f8156))) (q (q (w 0x8d2411c12d01ca 0x19434048258496 0x209e1dd836c8d03 0x10aa128c2510d01) (w 0x15c2340c1b70372 0xbda414c26b04da 0x914073482b80c2 0x1c401f482d8172)) (q (w 0xe94415403f809e 0x20be0a081889057 0xab2418c1b7055d 0x15542b548338226) (w 0x20de04e86d0906b 0x20e60ca818b086d 0xf761ee84850a05 0x20ee09f81e50311))))) (q (q (q (q (w 0x107c2a683890f59 0x32404d80dc907b 0x514160842c907f 0x10b616b8708828b) (w 0x154408b484182ce 0xd5420941178602 0xe34069836e8aa3 0x32406585349087)) (q (w 0x15fc2e383c0908b 0x171e1d384128aff 0xe7a423c3110afd 0x9d42b7439f89da) (w 0x15341c7484984ee 0x21361d580e69097 0xb42427c3290601 0x12d422542d18186))) (q (q (w 0x14bc2c0826e90a3 0x214e02c88188b03 0x21560e681d10895 0x1a6a42bc3a501cd) (w 0xcec178485986c6 0x1d9e08a876690b7 0x217602180cb01b9 0xb442fc035030d)) (q (w 0xcc053486185b6 0x21961c6838b10c7 0x15ba433c0190311 0x14c40e68257036e) (w 0xab415781870312 0x21a606980d50196 0x60c06c88310299 0xb5c1c74831830e)))) (q (q (q (w 0xdb2435c8450a6a 0x167418082c5075e 0x61c014838e90db 0x20120b3c16705ae) (w 0xb14363859b1092 0x97412c82a890df 0xc54214425d8af6 0xecc2d682bf06da)) (q (w 0x21a41c6838f064e 0x97425d809b0142 0x28443585310956 0x59e20f81670136) (w 0x95c340858704e1 0x153415682af0a62 0xdb218ac41f01a6 0x122a18bc2bf062e))) (q (q (w 0x5f437c87090652 0x178c2f787590fb2 0xf7c12f47758eea 0x1be4242856f0602) (w 0x1dd43ac87d902fa 0x79443585310bc6 0x2840bec84103c6 0x1d6620f83170136)) (q (w 0xf043bac3b10975 0x21ac29885cb04ba 0x1cd4193857e90e3 0x21c4064838d071e) (w 0xb041b78311042e 0x21c6420841f06e2 0x1df636182d50ef9 0x1be40c1813f0df9))))))) (q (q (q (q (q (q (w 0x212e16b884a8df3 0x1f62439c10f0099 0x60439a83270ea2 0x32441f838d071e) (w 0xb041b7831102fa 0x1df42d6475186e2 0x21c432d477d8956 0xcd403882e890e3)) (q (w 0x196a43ac2f30106 0xf02438c8710ea2 0xe2c42287350b96 0xdbc1b88311071e) (w 0xbcc1a983ac90ef 0xbfc1e0487985ea 0xf0417f82da90f7 0x21142d385cb10fb))) (q (q (w 0x21e402080dd0196 0x21dc068838705a6 0xdbc18882bd06d2 0x119c21e83710582) (w 0x107c033487190e2 0x68c340827b096a 0x20cc157825704e2 0x1ed41c540678226)) (q (w 0x19c3a8858d081e 0x384024836f0622 0x162c42285a70956 0x32429885870a52) (w 0xb0408980db0196 0x188410b887106e2 0x1d6410b816700cf 0x10c42f475180ce)))) (q (q (q (w 0x1d664228535071e 0xe341c7832710c1 0x2843ac85a710d2 0x146c28a485f8136) (w 0x197c24683f90532 0x97c438c6510cb6 0x20340bf487f8ad6 0x15ac42483e11103)) (q (w 0x14c42f7887f10e2 0x26c05085350956 0x15aa43fc1e303ca 0x1412440c5e91102) (w 0xc044068317096a 0xc5c2be480d8bde 0x122413085e70972 0x15c4076817f09e2))) (q (q (w 0x21c41ef880d0a9e 0x37c19382a3054a 0x32c021838d071e 0x78c0f2809b10fe) (w 0x3b6033875110be 0x107c0b3831702f9 0x16b20b3c09b0142 0xc342068321077a)) (q (w 0x10420bec40f0716 0x1634054c7e10152 0x2114255817d07b2 0x1ff2130c1130196) (w 0xe3c06f83d90086 0x59c0898261071a 0x26c050821701da 0x1ff2033c62100ce))))) (q (q (q (q (w 0x3b604d80a1064e 0xa1411a81e10421 0x59e31c82410e5e 0x1cba108c0e1021a) (w 0x158431c86070406 0xdbc1de82110092 0x4740b3421180ce 0x1df410880d50c72)) (q (w 0x19c20f8145062e 0x59e1c680cb0192 0x8461cd881b0cb9 0x41c20b80f50691) (w 0xd2609583f90a3e 0x153e32d881d0c71 0x5aa108c2850421 0x16b60c28189038e))) (q (q (w 0x59e03381670a9d 0x1241938409022d 0x32441f838f01b6 0x19c1b787350efa) (w 0xc5c0a2884102ce 0xad432f4117883e 0x90411a42b58ac2 0x90415a86508e5f)) (q (w 0xf541ef8639050a 0xc5c08b809b0efa 0x19c20f8841028a 0xc9c2bc411782ce) (w 0x1cd41e088770b82 0x5161b783710622 0xf6406d88450fc1 0x37215ac36f0812)))) (q (q (q (w 0x15e642285350086 0x16841c7800505b5 0xc042be88450af2 0x30402b8158800b) (w 0x3cc00581ad00d2 0xec0ec807901e2 0x47c0858107047e 0xc7c1f0863b0532)) (q (w 0x1410684eb0c66 0x1cd41e98637056a 0xdbc1b88311057a 0x141f0821080f3) (w 0x1cd418882c100f2 0x612002c36f06e2 0x10c1c78079806a 0x3542d640c18196))) (q (q (w 0x3b4294838f0aba 0x3b604d80a10182 0x4ec3bd80670c71 0x45c002809701da) (w 0x16310806702ce 0x1422033c7fb0afd 0x19c3f085030e5a 0x594223879f0c76)) (q (w 0x4400c818502c6 0x32c06482d50e3e 0xdbc1b883110716 0x32438f4067871a) (w 0xc4408bc0cb01db 0x11940b1845482b3 0x5640088019030a 0xb4c31b84eb0846)))))) (q (q (q (q (q (w 0x19a0b3c6350716 0xdbc1b88167041a 0x169443e4067871a 0x44c2ae85630b86) (w 0x4400c87770b5a 0x8343cf416782b2 0x1424108c65f03b3 0x6240b184470546)) (q (w 0x4400c8777030a 0x19c0b383110e3e 0xe2c1b783710622 0x19e1c680cb0192) (w 0x5340c381a302d5 0x21a20b3c5ad0fea 0x32c298825f080e 0x9ec153431f8192))) (q (q (w 0x5340d281a3036e 0x58c10841a38fea 0x18e418f81a3030a 0x14a4298858b0aae) (w 0x19c05080d301aa 0x32c0648005042e 0x9043894067871a 0x640d1c18502c6)) (q (w 0xdbc1b881590022 0x4ec3bd41a5871a 0x25c06a81a38346 0x141c68067034a) (w 0x5fc22184ba80cf 0xf8410841a584b2 0x6140b184090afe 0x3b43bb80110032)))) (q (q (q (w 0xdc439a885d0622 0x3b6033836f000a 0x1b1a0ecc1d90c75 0xe3c06e8327008e) (w 0xdc439a831101da 0x3b6033800506de 0x1704255858d0781 0x32c050809b0a4a)) (q (w 0x6941554211875e 0x101c0c2827509e2 0xf9431c88690fea 0x84417d83bf034b) (w 0x173c0698067075e 0x1574298855702ce 0x28406a809b0a52 0x85c00280cb01da))) (q (q (w 0x173c06981a48423 0x1574298855702ce 0x85c06580d50a52 0xbec17e830b0822) (w 0x14108836d022e 0x34c04d80a100ce 0x35404b81a301da 0x1fd406041a381da)) (q (w 0x6962ac87590a6a 0x61427884470a09 0x155c3fa84070546 0x6dc27f82a88423) (w 0x974222814d0976 0x155c10881870312 0x84619385310ffa 0x1fd415185551101))))) (q (q (q (q (w 0x30443081b103c6 0xc9c06f821105ae 0x3060d285a7071e 0x5fc15584410ead) (w 0x794203884909e2 0x13fc22284ba82ff 0x5fc156883104ba 0x36429887fd0aae)) (q (w 0x18e4060c0c10086 0x26c0d285d507ca 0xc9c10b80050142 0x19c1d781a3071e) (w 0xe3c19387e101da 0x26c0d181a500ce 0x85c00280ed0142 0xf9417e886c82ff))) (q (q (w 0xe3c19380c08423 0xc9c10880a10136 0x26c0d285d5071e 0x68c03386390142) (w 0x19e10b800501da 0x44c208830b0589 0x6942ce80670c72 0x1407680a10136)) (q (w 0x19e0bf836d042e 0x1eca060c4df0ebd 0x1fd40c34137826e 0x30432b417f830a) (w 0x140768067012e 0x19e188871e800b 0x1b1a076c0110e3d 0xe3c06e83270022)))) (q (q (q (w 0x69600880e08347 0xdc41b782b50812 0x1600286208423 0x9ba054c0a90601) (w 0x88410382418d02 0x1b2a12ec6250286 0x101c2bd87fb088e 0x9b43f142a784be)) (q (w 0x18b2154c1430442 0xa9c15482b58ce2 0x107c25d820504ba 0xf0417f83b10ffa) (w 0x1e0212ec5310b0e 0x972153c51b07f2 0xdbc1b883110196 0xe2c2bc85e30b96))) (q (q (w 0xe340ac838d0192 0x160212ec36f06e2 0x1b6c11082070366 0x142217ec6250553) (w 0x88431543e5888e 0x6240e382fd054a 0x4400c8777030a 0x1bda12ec37104ba)) (q (w 0x133426982990a36 0x189c18f82b50c5a 0x97405180a10c4a 0x344002838d04aa) (w 0x6e4103826e84bb 0x1fe40a186db0442 0x14c42c3829d0c56 0x5641c680cb0192))))))))) (q (q (q (q (q (q (q (q (w 0x5661b78371071a 0x56415ac0a30c55 0xa74154862a82b3 0xbf616a85488553) (w 0x6140c481c70551 0x28402383710032 0x566002825d02b2 0x14c42bd4145828a)) (q (w 0x51400282b484bb 0xaa6002862a828b 0xcac2ae84490b59 0x6240e385490ace) (w 0x12e410381b3030a 0x62415486db0442 0x37418880190712 0x11c1b783710e6a))) (q (q (w 0x5640a280010142 0x566190840e828b 0x1b0c19080d70b59 0x211429487e10aba) (w 0x32c06482c10286 0xef41b8838b071a 0x35e051836f077e 0x81c0d981c70b01)) (q (w 0xc7e11081850312 0x44c08b80190db6 0xefc06b80ed01c2 0x18ac051836f06e2) (w 0x35e1c680c90196 0x84208bc1130821 0x35c15484098146 0x882002c005028a)))) (q (q (q (w 0x213a06bc26d0292 0x212428385090762 0x2114154c531028b 0xc4405182c101ae) (w 0x1882221c0cb0192 0xb44394525800a 0x21141c780dd01b6 0x16942dc45798a7a)) (q (w 0x23425d841f05b6 0x141c3fd82770da2 0x18e417f838b0066 0xb041c685250762) (w 0x1afc3c5800a8af7 0x161e12281250756 0x101c0b5813f0305 0x51612f8563028a))) (q (q (w 0x161c32782450d4d 0x201413986d1010e 0x14942bf832905aa 0xe341c580330622) (w 0x15ec30b862b0582 0x21e1b8836f0a4a 0xa9a2bdc51b0f01 0x145c32942a7823e)) (q (w 0xeac092882c8b0f 0x21c29287ec8b73 0x170628d8686810f 0x39c07480ad089d) (w 0x93c09c83ab01d6 0x185c31580eb8ca2 0xa341a445c38a4a 0x5821a4c6110c32))))) (q (q (q (q (w 0x19b20b0c24f0172 0x170c04345cf8756 0xb6c22084ba810f 0xb6e17f83b10ff6) (w 0x167c2e285c38782 0xb1404685930b2e 0xe2c01983110e3e 0xf9431b459f871a)) (q (w 0x8d411d827309d6 0x18940b18245041a 0xb6c17e43e58716 0x15742b5856902d6) (w 0x79420385a50ace 0x6140e383e504be 0xc00880190312 0xe2c01983110b3e))) (q (q (w 0x16e431542fd871a 0x1ac22b4c62b0b0e 0x14cc0664587848a 0xbf617e85688b3f) (w 0xdc22b4c3ab0ec9 0x21c30b836f05fa 0x11140bf42fd8a4a 0xec42ce84bb0ab2)) (q (w 0x1c7c36382c5011a 0xaea222c0330622 0x194412781390a42 0x640c481e10c56) (w 0xb541c68445049f 0x11043fd42bb8716 0x1b1c04683b10976 0xb5415d801101da)))) (q (q (q (w 0xe341c580330622 0x156c2ac8166811b 0x59e16285930b3a 0x93e0198311049e) (w 0xa2215dc29d0a9d 0xaec31383ab0492 0xe2c046824f0082 0x166c162408d871a)) (q (w 0x1fb2144c557049f 0x2e4060408d811a 0x185c04682fc8577 0x21c1b783710a4a) (w 0x23629a82a8810f 0x2012154c5250c2d 0xc84194840f0546 0xbf612f81e30a92))) (q (q (w 0xec616a81650a91 0x9dc222c7ab0ad5 0xec44088329100a 0x97c41d82fd030e) (w 0xe341c580330c72 0x79417e4559877a 0x1a043d0804a85fb 0x1be43f083b10a7a)) (q (w 0x156e1de841f05aa 0x12c29e853b0289 0x103c402811504ee 0x156c40883210652) (w 0xcc31c825f05fa 0x15641de838d0716 0x14943f682c10622 0x152c00180cc8097)))))) (q (q (q (q (q (w 0xef418887e10d8e 0x59c2f6859c828b 0x444334167858a 0xc84207811502ce) (w 0xcc17e81450cc2 0xe341c58311077a 0x149402587ed0c72 0x58609781608097)) (q (w 0x185c31583bb0576 0xdc404385250096 0x5dc22a404b86de 0x59e13f8238810f) (w 0x3400a83e50309 0xe341c58033014e 0x29e292804b0c1a 0x622047c00d011d))) (q (q (w 0x185a15dc00d002a 0x167c20342fd848a 0xcc04482bb07cb 0x29c12f853d8da2) (w 0xcc02580890a4a 0x1052053c38d0716 0xfe428d86330cfa 0x18cc306863b024a)) (q (w 0x8342c344158776 0xa5c0e284ae8a97 0x1cf428d823f0a1a 0x8342738359026a) (w 0x71630886190bf6 0x714257c54b0cbd 0x6140f081e902c6 0x219400680150576)))) (q (q (q (w 0x115a0e2c3bb012e 0x71420a445788ce 0x29e0258525014e 0x582257c4af0c2d) (w 0x185c1dd80970182 0x29c29282170096 0xcc36840a7842e 0x5861c6838b0183)) (q (w 0xdb41c5801710c5 0x12c292850d871a 0x882053c0a7042e 0x1b7a2a5c13d04da) (w 0x87c1108189053e 0x20da2acc0110032 0x1564046455b814a 0x2361b8854b0622))) (q (q (w 0x97c04480330a79 0x29c292804b0c4a 0x88229ec38d0716 0x15fa2acc13d0366) (w 0x141c28484ef0652 0x161c12788488b0f 0x167e0a1871e849f 0xeac1a9846d05dd)) (q (w 0x8840dc84788b73 0x1b420dcc1430ba6 0x8240b045c5814a 0xdc40a182c1043e) (w 0x27405281608bab 0x25c124884c8bdb 0x182c313853d0272 0x29e05385250096))))) (q (q (q (q (w 0xc441c5824f0c71 0x50c09e836f06e2 0x23431c424f8282 0xcc127821f0412) (w 0x93e1b7838d0716 0x61c02083ab01d1 0xac411a81e102c6 0x185c2b08249050a)) (q (w 0x1602127c24f053a 0x87a29ec1c70ab2 0xdc40a08011063e 0x156c1278650863f) (w 0x29c1c6838b0066 0x19842d640a78a4a 0x15142a3857d07de 0xec42af85ac849f))) (q (q (w 0x3321d8c1850ad6 0xdb438d83bf049e 0x21940068017002a 0xe34044838b0066) (w 0x93e05385250096 0x141a1f7c6610d8d 0x2042278c4f104ae 0x16122a2c3bf077a)) (q (w 0x13c42a2832910de 0x584104821d07de 0xe2c0198141027a 0xefc1de8371071a) (w 0x5822a2c36f0baa 0x87c104808d063e 0xe2c019836f0a8a 0xe2c019855b071a)))) (q (q (q (w 0x29c292824f071a 0x29e21181f4811b 0x1b420b0c463091a 0x622127c0330282) (w 0x81c060801107ca 0x306019824f043e 0x93e18881410b3d 0x12ac2c182410e3d)) (q (w 0xcc1b783710622 0x12e4110838d0716 0x622120c21f040e 0x90400881850a7a) (w 0x93c10f8221040e 0xcc1b783710182 0x195a120c38d0716 0xaf432886170b72))) (q (q (w 0x82410f814305a6 0x12c1c583710482 0x139c11f42418a4a 0x4e412480e6849f) (w 0x186431d86530cfe 0xbee17d887a8273 0x17120ddc4770375 0xcc12080890a4a)) (q (w 0x1b4218fc38d0716 0xe2c01983e58112 0x15a42fe4477871a 0x7a40e286270c16) (w 0x11dc00b82bb06da 0x90404b808d0a4a 0x1aac2e741c5863e 0x4e41a480eb0c4e))))))) (q (q (q (q (q (q (w 0x5c1b683bb082a 0x25c046852508ee 0x3ae0e2831f0482 0x19e1b7806706e1) (w 0x9ac15084210b61 0x87420785930b32 0x19841908329058a 0x3040a280030412)) (q (w 0xef41c6838b0066 0x20ba060c36b077e 0x16ba09cc71f01da 0x9bc12d84bb07de) (w 0x16742cd813d0b12 0x824162821d043e 0x71c1d841458006 0x156410f8185040e))) (q (q (w 0x1c7c07681390282 0xcc1b580c1028a 0xefc1de838d0716 0x516019855a8183) (w 0x30606085ed06e1 0x29438f830b0815 0x3041b7836d0112 0x3ac1c6838b0066)) (q (w 0x12bc31540c18a4a 0x3400a818502c6 0x12c046852510ca 0x6e200ac0c1001b) (w 0xb0410485350bc6 0xdbc1b8821f077e 0x4bc3ea404b8286 0x12a060c619011b)))) (q (q (q (w 0xe2c1c68033028a 0x5600a852501d6 0x12e31d84570c6d 0x185a006c0150019) (w 0x561dd86510b82 0xdba075c207080d 0xec0bc4015802a 0x134c24a848d049e)) (q (w 0x51627385130a2a 0x50409c80eb043d 0x16a436380030002 0xc4439a801507b2) (w 0x5632f837106de 0x4e614c81450215 0x5161e9851b0262 0x181c0dcc075060d))) (q (q (w 0xc241858411022a 0x716328836b0d8e 0xbcc32d84a5014d 0x29e23682d305ae) (w 0x7840f487390c0d 0xe3c0188029030e 0x2c167805b014e 0xdb43f087af004e)) (q (w 0x4e407a80f1038a 0xa6408c81070216 0x51432883d907aa 0x2941e986170cae) (w 0x197c292800d002a 0xf642e482fa802b 0x1e3423c874d0bc2 0xdbc2e987350a96))))) (q (q (q (q (w 0xb403c40a78286 0x716014818480f3 0x114c1698163071e 0x99c23384cf03ea) (w 0x12ac420865b091a 0x19441e982bf0b1a 0x1e34136874c83eb 0x7d41b685d90bb6)) (q (w 0x19441ec83d50532 0x50c30b84e7028a 0x34053809d014a 0xc40e241458a4a) (w 0x197a018c079071e 0xdc200ac015028a 0x1b1a03cc36f108e 0x1a640054145814a))) (q (q (w 0x199c3a480530462 0x16e42f880e501ce 0x514184846d0756 0x195c04b8217057a) (w 0x1d4a073c651024a 0x5161b683bb0756 0x185c328812501ce 0xf6c1e9852500f2)) (q (w 0x5400683e107be 0xc043c6876e81cf 0xc4052809d0a6a 0xf840738143014e) (w 0x56006801507be 0x18ea018c1230271 0xc430b40a78182 0xf4c0f580a70c72)))) (q (q (q (w 0x158429087d48063 0xf6c31c86170ca2 0x3429280150062 0x8601081c0802b) (w 0x144a018c48d0a21 0xe3a053c4e7050e 0xc042a38327019a 0x27405287af000e)) (q (w 0x30628b8610800f 0x1e72066c2450d45 0x18ac30b865105fa 0x108c231843281cf) (w 0x48c09586108273 0x71629087da8383 0x30631380c10ca5 0x189c31985770ca5))) (q (q (w 0x5400287ec83d7 0x360bd800d07b6 0x185c31580b901cd 0x5ec0068005002a) (w 0x361cd860c800b 0x26c15f886b0601 0x561b9836f06da 0x1c0a073c5770c6d)) (q (w 0x1bbc02541f5841a 0xe3c16980e703ea 0x5415f8301108a 0xf4c002837306da) (w 0xaa400683d507b2 0x5c400a865c801b 0x186431d82850e5e 0xf541ec82a9001a)))))) (q (q (q (q (q (w 0x3040e087b2801b 0x85c304860d0c32 0xc9c19586688097 0x3061b682bf0fe6) (w 0x4da0fac6ef03b1 0x7ac07381f5049a 0x30400280e7842e 0x69c0b440c187a6)) (q (w 0xb5c298825d0ac6 0x7ae20f86690896 0x69c0e7842d04b9 0x21ac2f781eb0916) (w 0x12ec1b9836f0116 0x39c10b841f000a 0x1406082ff0766 0x4ac0e2408b87a6))) (q (q (w 0x12c04586530c76 0x3600682a9000a 0x1c32025c51d0d6d 0x91c025408b8a3a) (w 0x12e1548285023a 0x12c31284090c19 0x13dc0f640c1801a 0x70428f80a70572)) (q (w 0x4da073c6110c12 0xdbc0518627048e 0xaa4002828501ce 0x306060800d07a6) (w 0x39e31287230c19 0x4de31687230c31 0x3600680e70182 0x34400286090115)))) (q (q (q (w 0x197c31c800d0117 0x30628e87be801b 0x39e03284730f35 0x93428e811d0f7d) (w 0x4da0d3c65f0552 0x10d2025c1a70096 0x11bc0a8813788fa 0x127c2518432834f)) (q (w 0x145425e84c90e56 0xf4c28e828d0506 0x187c1b6812f057a 0x12c00680050c46) (w 0x34129868c801b 0x11f421b400d8096 0x197a025c46f02a2 0x5b2006c639001a))) (q (q (w 0x134c289416d8532 0x70627382990ce2 0x42a0e7c2970e29 0xa64338805f032e) (w 0x68202fc4e70f82 0x65e129876b02a2 0x18520f5c11900bd 0x1ebc0f6c6131096)) (q (w 0x128401c41f58146 0xeb415e82670a32 0x21aa01cc369070e 0x8c630586290136) (w 0x18c1ab847305f1 0x45c20881150bf6 0xbe2120c36d057a 0xa5c11b818f0322))))) (q (q (q (q (w 0x53c120833b041a 0xaf404b82250f6e 0xeb4154836f06da 0x63e2028369070e) (w 0xe426986970901 0x8c20c8c33b09ce 0xe4267829103ea 0xc2c18081910096)) (q (w 0x139c00b82bd0676 0xf641e982990482 0xaa41b7836d07aa 0x10141b48387075a) (w 0x90c154418f831e 0x28c0f680068323 0xe426782910462 0x1e273801707a6))) (q (q (w 0xc0400384250d8d 0xf541ec833b0616 0xa64154836d002e 0x63c202819106de) (w 0xda415483ad0482 0x7aa003c405070e 0xdbc310809707a6 0xe60068007000a)) (q (w 0xe40c7c24b0c41 0x1e0068005000e 0x37c29a802d071d 0xe6089809b108a) (w 0x1e00383d30381 0xc020c8c2450321 0x5c08b80390616 0x150208bc36f06da)))) (q (q (q (w 0x1c32f41c18232 0xf5408b8616800f 0x1a006c00d07b2 0x14310800d0496) (w 0x3623982f2800f 0x15ba08bc3ab0f91 0x197a0f5c26b04da 0x17a0f6c1910e2e)) (q (w 0x28c30b88010262 0x7b4315836f012e 0x1c310865f0ca2 0x39a003c3d3000a) (w 0x28401c40e78756 0x4c60c887168073 0xeec1e9811f0af5 0x4c6098862a83db))) (q (q (w 0x6b20fac0b70015 0x185a118c1ef03ee 0x84430b42418146 0x84632881310482) (w 0x1884400805f0c41 0x9ac279405f81a2 0x107c2558209043a 0x7d2126c3710582)) (q (w 0x19c402f8691042a 0x188440081190532 0x141e9821101a2 0x89a003c00703da) (w 0x6b202fc4df02aa 0x197a0aac295051e 0x210c3684007800e 0xe2c20680170066)))))))) (q (q (q (q (q (q (q (w 0xe341b7808906da 0x7d638b862a83db 0x8460c882470c49 0xdc210ac2a903ea) (w 0xe601c8845034a 0xe420783210fc1 0xe2c30b8113034b 0x1c0f68215071a)) (q (w 0x856391861683db 0x1b0c2d387b5081d 0x4340708011108a 0x1b0a113c38b0196) (w 0x5c436d86370032 0x30433c866f040a 0xe340658371044e 0xef415486170146))) (q (q (w 0x1c0f68215077e 0x103c020885a8183 0x1b0c31b420581c2 0x89e339846b0582) (w 0x18c07081110bfd 0x91c11382f50082 0xdc41c582bd05a6 0x18241c680a30196)) (q (w 0x8541de83bf0182 0xeb41548007000a 0x7b42028369070e 0xcc2ad836e8183) (w 0x19d2127c38d0716 0xaf440882ef049a 0xc843f087af06e2 0xeb4207817d0676)))) (q (q (q (w 0xb4c2028369070e 0x5f61df83bd0716 0xaf4031847305e9 0x4542fd855b06e2) (w 0xeb4154824f02fa 0xb4c2028369070e 0x3041c6838b0066 0x1c8a0bec00703da)) (q (w 0xe2c0be8113034a 0x1c0f680c1071a 0x5f6286836e8183 0xaf416980650019) (w 0x22c31c400d8676 0x464128408b8182 0xc842df833e834b 0x5f408a87af0616))) (q (q (w 0x10341b7840b06da 0x5f61c6838b0066 0x5443a687d90cad 0x196c0d086610276) (w 0x6bc0ef847303ee 0x194068880102da 0xefc1de80050c42 0x344003808b02fa)) (q (w 0xeec153408b8182 0x54641087c68183 0xdba045c08b0ca1 0x28c2ad40c18182) (w 0x5f61c5803302db 0x3040988007071a 0x65417a40078116 0x1fdc08e82b10326))))) (q (q (q (q (w 0x1e003865e8117 0x44c20680390fc1 0x30610687a48073 0x11ac3d284d70be9) (w 0x64e00286208263 0xc3442283210601 0x34c050840f0e3a 0xe3430b819587b6)) (q (w 0x77e00386c907b6 0x195c16086c30a9d 0x1b24019805f0c2e 0xdc418883db071a) (w 0x1c0ef836f077a 0xa1404541ed8326 0x64c10881ed0c4a 0xda41c38405075a))) (q (q (w 0xdc415e86c905a6 0x1942045c00703be 0x18e4045811d038a 0x6940c9408b8c56) (w 0x22e315808b034b 0x141b582c10af1 0x26c0508534838b 0x68e0e281a283bf)) (q (w 0x21ac0e2c0c10cb5 0x107c0e241ed8136 0x2840f68301062e 0xf841ef86170cae) (w 0x7b63d38191000e 0xdbc18881a30601 0x1c1f083df06e2 0x8460d882ae8347)))) (q (q (q (w 0x185c0d181ed0325 0x9642b641a38116 0x140427e84bb0556 0x20f4334841f0aba) (w 0x1406986570cb6 0x185c03c80c90712 0x68c0c887a70182 0xf7c1ed81930116)) (q (w 0x15fa069c00707c2 0xf7c1b7831107b6 0x1c04b837107c2 0x7040c940d381a6) (w 0x17c32a41a381a6 0x34c05c81a28383 0xb6c077842881a7 0x169c16a8315083e))) (q (q (w 0x77c32d825d0cae 0x1e9c30b80c10142 0xdb41c5803304be 0xe341b88089012e) (w 0x1c0d281930322 0x52077c08b01a6 0x195c16a841f0f96 0xcc1f287a7038a)) (q (w 0x5c1b58191012e 0x974003838d0716 0x97c0c98089002e 0x22c1c6838b0066) (w 0x5606980ef000e 0x184a00bc0c10381 0x6ea0d1c2c100be 0x12ec10587690bba)))))) (q (q (q (q (q (w 0xa8c27787fb0882 0x161c2bf82770542 0x5c16a81a301c2 0x4416080190026) (w 0x170a009c31104be 0x14d412e85a70b96 0x5e1c5803304be 0x6941c580130325)) (q (w 0x541b78311002e 0x1c04580d3071a 0x185a009c19101de 0x6941c680130192) (w 0x984368401381a6 0x185c08980e0802f 0x185c06480170022 0x69407780150026))) (q (q (w 0x34c1c6838b0066 0x562009c62b0116 0x561c580390226 0x1941b880970d05) (w 0x9041b840178496 0x51200bc0170026 0x5c154861d024a 0x1c1ed83d3000a)) (q (w 0x55429581ac802f 0x22e29086388073 0x34e092824b0f51 0xf6c1f083df108d) (w 0x25c3de40ef800e 0x5c12580ef06de 0x8540778016828b 0x1431081450026)))) (q (q (q (w 0xe340be8370802f 0x882077c0170026 0x19c07080190542 0xdac22180c901da) (w 0x185c076c0330622 0x1c20283110b0e 0x5c1c6838b0026 0x47c04586ce828b)) (q (w 0x3bc0a28639048e 0x103c327408b81a6 0x212437e8508828b 0x56413687b082b3) (w 0x5420acc3110b52 0x54613981190d22 0x5f612583bd0b0e 0x56601982d502b1))) (q (q (w 0x8d415081710289 0x142425b8273043a 0x204419083290a06 0xdac12f817d02b2) (w 0xcc12580d10622 0x92c098865a828b 0x64614781d482fb 0x2c34887f10ffe)) (q (w 0x4343e380b70156 0x18cc0068473081e 0x8c40f400d8496 0xcec207810d0f8e) (w 0x11cc0d087ff05e6 0x15fc032824b03fe 0x6841de86508343 0xaf40be82d5001a))))) (q (q (q (q (w 0xe2c0a282d30622 0x5c0098007071a 0x161a006c08b01de 0x3b6188861101da) (w 0x103c28482a10f61 0x56440883210652 0x97c07683bd002a 0xe341c580330622)) (q (w 0x44403185fe802b 0x1834113820510f2 0xb4c15e838706d2 0x3b61c6838b0066) (w 0x81c36f885504f1 0x1b0c00c86db0972 0xb543f0858f0c2e 0xef401981310cb6))) (q (q (w 0xe341c582d30ca2 0x340458007002a 0x4c00b80ef0622 0xdac00280ed048e) (w 0xda41c383ad0622 0x3bc00a8651077a 0x5c045800d0026 0x5c2f64005800e)) (q (w 0x4c002836f0e46 0x6dc0a540058326 0x6541c54007843a 0x1244229400d871a) (w 0x164028800a8027 0x5e05c8224802b 0x1461e383cf060d 0x10da02cc4990a31)))) (q (q (q (w 0xbd2045c47b0592 0x641b840ed8e0e 0x4c60fb84ac81df 0x87410f826d0295) (w 0x84c00981ac828b 0x13ac0aa823f09ae 0x52e0db85808027 0x14b20acc06310e9)) (q (w 0x4443c1417d8222 0x656247869e8327 0x20620d0c42706e1 0x57421c41a380b6) (w 0x824033415d859e 0x65616f819480cf 0x1bd2060c2430181 0x123c39f41a583e6))) (q (q (w 0x70622e87788377 0x3820e2c1550b21 0x37a0eac049021e 0xedc1b341ed8086) (w 0x84c29f82690126 0x22e236808a8127 0x5720cac4670329 0x13ac2a1415d89be)) (q (w 0x6ee23381ba840b 0x17da105c1b5061d 0x13a42e6421589ce 0x93617082f2844f) (w 0xe60aa80730071 0xbca039c141043d 0x43c06f424f806e 0x10417940498092))))))) (q (q (q (q (q (q (w 0x100c14d805884a3 0x9661a0878e80b3 0x96e26484d70471 0x97632c845b0cb9) (w 0x98611f82730a11 0x115434f84d70906 0xf6c27586c905a6 0x9be21f838a84cf)) (q (w 0x5c4002845904cd 0x45e08c811684f3 0x5aa147c209043d 0xb9c01f416b8056) (w 0x9ac203403f82ee 0xa6e0f1842e8523 0x1a603480c30205 0xfdc151c0750215))) (q (q (w 0x108c23286c0854f 0x42c19780828553 0x82c215407580ea 0xac601687fc8417) (w 0x52611081490bc9 0x88215cc2070439 0xe0a108c26d0422 0x99a167c4d505d6)) (q (w 0x32c0f642db82e2 0xaac13a840683db 0xf6415842df855e 0xac606f838d071e) (w 0x1fa175c3df0719 0x1b8c110407f80e2 0xc8a17ac1430bb6 0x5c441242fb8ae2)))) (q (q (q (w 0xc06146874e85ff 0x20ea185c3ed0dad 0x7cc0d6430f808e 0xc561d4838083e7) (w 0x103a18bc0470dcd 0x122218fc3db0f9e 0x20420e8c50303a2 0xc8e1c5838d0066)) (q (w 0xca61d480bb06f9 0xbfa075c0eb0435 0x26429a421b8532 0xb2c17942ff813e) (w 0x9bc3fd432b88e2 0x1034186872484df 0x96c0c6823e865f 0x1b620c6c4d70992))) (q (q (w 0x4ac20d433f86ba 0xd0c1a583068683 0x32c16b83908693 0xd9e09a855085af) (w 0x42619883350211 0x814228832d0359 0x144426784f509ee 0xa1c28e848d0502)) (q (w 0x45608a86ec8503 0x1c02196c5210fa5 0x38219ac4c7099a 0xf411f436b8052) (w 0x29e1f580a6807b 0x113219fc3c9067d 0x153406f802b005a 0xcb6095832c81bf))))) (q (q (q (q (w 0x4fc0e081b50305 0x6d61e7877e827f 0xdb622586a90891 0x8fa1b9c02b01b9) (w 0x284298437d850a 0x8343f543898136 0xe6e04c85288723 0xec620f88550d25)) (q (w 0x152203fc04f00fd 0x1b340b343b38762 0xede059800a82cf 0xf441e7c3c9060d) (w 0xd7c27083fe87cb 0xb5616a838a87df 0xdfa1f4c3e90f2d 0xf342e3437f8792))) (q (q (w 0x6cc0d8822087ff 0xcdc3ca83068363 0xfa627681b387d2 0xd4c1d580050c92) (w 0x13ac0dd80508813 0x117c32b865b0846 0x494209840908c2 0xd4c1d5862107a6)) (q (w 0x16e40b686dc80a3 0xe2c1c682d30066 0x17c4005867b0c92 0xfcc32441258bbe) (w 0x196a1d5c0050812 0x118422f8657024a 0x14631080510756 0x392092c51b0f0d)))) (q (q (q (w 0x100414143ab816e 0xd2c38c428389ca 0x102e23d81388813 0x41a1cec4ed0739) (w 0xe941cb4411823a 0x104e27385b6872f 0x8fa20ac47d0271 0x16c22741dd83ba)) (q (w 0xe761b1839c8837 0xe20e8c1d10a0d 0xb8419540398236 0x1c4040432b80aa) (w 0x108634482148103 0x8c21cdc09f0735 0x10a6258850f09ee 0xf9e26084bd07cd))) (q (q (w 0xb0a03fc34d00fd 0x96421d42c38022 0x13ac17380868857 0x5d40ee86fe810f) (w 0x1c4418341dd89d6 0x137c21185f30666 0x8cc114436586ca 0x6ec1834233841a)) (q (w 0xc6e21c84350636 0x134426f84230125 0x114a049c36306be 0x244049823306ca) (w 0x24626f842309d6 0x14dc35382230635 0x136c13284f904c6 0x83421184eb0122)))))) (q (q (q (q (w 0x2c4116409189be 0x8340ba81ad02b6 0x4da049c09109be 0x77411d81ad0446) (w 0x24c04884df041a 0x8b2049c4eb0846 0x6b2058c4df02b6 0x24404980b103ba)) (q (w 0x108c0434091841a 0x108c0ae80910016 0x8418e408788ca 0x24e1d4880e8123) (w 0x2c626e82cb0829 0xc0209bc2c70f31 0xfcc1cf41758a3a 0x4a609482a683bb))) (q (q (w 0x1022053c4f5014d 0x139c140422388da 0x8ce1428410845b 0xa3a09fc45d027d) (w 0x116c06f42638132 0x196c22d865681bf 0xa061a9812484cb 0x45a147c2b50c2d)) (q (w 0x39c15e8371012e 0x12c00940e78c2e 0x1422c8371057a 0x39c068828f02e2) (w 0x2440454117810e 0xc2c183409188f6 0x10cc04884bf0986 0xdc41b782bd0776)))) (q (q (q (w 0x1422c8051051e 0x108c27581bb06a6 0xa9e043862b022e 0x18ac02882550389) (w 0x3dc27c826880a3 0x21c08b805104fe 0x13ac0dd847b060e 0xa9c23e81ad0426)) (q (w 0x1422c8423040a 0x45e164840a80a3 0xab40868827082d 0x18dc22f861a838b) (w 0x6f421b82bd038a 0x11f439381e103ee 0xfac2898273052e 0x146c27380a709ea))) (w 0x14f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,6980034645),(3,722987208043732520057752944644),(6,38386973864500975383027733),(9,127558852378790),(10,92919001399433),(11,101167217803417),(15,1044953874766020741),(16,98967322140813),(23,8412530502476195242009),(24,1153061709118496958),(28,14899576977),(30,1107994922492248199),(31,15503335559),(36,292756517445353489),(37,125907236135081),(40,1040457423104172117),(44,1148555360443424943),(47,15369412777),(51,30226281675577079130800132),(52,990909026748473477),(53,135252883783861),(57,238718270792957957),(58,7637807827212716613768),(60,432395047955709972),(61,3099287204209620992004),(63,923325894273106055),(64,7674638256168252833927),(66,923334691372802184),(67,15504023733),(69,15369609380),(70,17181450393),(71,468396903785209861),(72,69219120677191388044361896),(73,117110337699993),(74,14429888659),(83,5172588922631088624611365432926293),(84,15052980062794577199136),(87,125908376821907),(88,127008962683053),(96,15503630505),(102,134152566546580),(105,15100879001),(107,454899300049461268),(111,3800484196624749502471),(115,123706400219160),(117,122103906128052246876069924),(118,8560262135482011074647),(119,46731727372293),(132,932354537024651418),(138,436884902009708561),(139,134155922612429),(146,9408884439714115485872),(148,123708951216273),(152,8781713156155114889385),(155,1044953875101622408),(156,1099008066954502340),(159,463926289976598566),(162,722987208486467894123423760388),(164,30527590793274302167826436),(165,288263915149049893),(168,101166412406847),(170,1564844),(172,4706088545150464891001835246321809),(174,1044961022799421573),(176,140203236565190),(179,1107991623554678956),(181,1324114368627269641),(182,382835106928304134),(186,17114456257),(190,436871705521209361),(191,722988418703555085364703068164),(198,124807321821349),(199,12416393256),(200,12819243173),(201,436871705521192977),(202,15503843494),(203,70126147015725747555999880),(208,472933491915661332),(209,101165808427141),(210,936844940499099784),(211,1099004218327802025),(212,567488191557648428),(216,29140346839060),(217,9076811516241545715920),(218,1013431976446238880),(220,119860458823823),(221,135255434215631),(223,1153052362061512877),(224,486445391383175204),(225,1071984268623061157),(231,1153061708849987756),(232,13503588686185123004494),(234,292756517445337105),(235,135252279730351),(236,864790645398552640),(237,131404995559591),(238,15101255893),(239,1842018978516606982),(243,118210252128422),(245,1819489987679658030),(246,391835709717291015),(249,102266461061265),(250,17114267700),(261,257522057164208510473557360676),(263,140199880671404),(264,292763115857379348),(266,1148555359906676908),(269,140203236073625),(273,140752857964720),(274,101167217803412),(275,8560329703775375245478),(278,140203303690433),(279,101167217877125),(280,12483698857),(281,14899749018),(282,12752191654),(286,382835107532316694),(288,83568588398613),(294,8560226112736332939399),(295,8560226107788530868359),(296,1044949476048404489),(300,1013430876934627488),(301,15235268792),(302,1144040764491153513),(303,69825297129531),(304,9076599816266760175710),(305,29139474259987),(306,15436906601),(307,8560329672983143260247),(311,4685945929314257821783),(316,8523156940216337096789),(318,12953534641),(320,1148545463832289456),(321,17114521793),(324,1319609671501783044),(327,98966247743509),(328,14905261979071758606377),(329,140199880695953),(331,17114325164),(333,571992889958408224),(337,999912929481719953),(340,127008962683044),(344,252569087675220828595817693188),(347,140750441922705),(348,32989308690452),(349,468400752277233669),(353,1459212463857246217),(358,120960776315013),(359,9003033546046249164948),(360,1031445275444158597),(362,56631157776463),(363,463922444504342535),(365,8560329674632410701911),(367,14905541204448148529184),(373,69825095983126),(378,544758907138607916221928480809),(381,4095636594410358423596),(382,12416622616),(383,1842001386330562566),(390,53332622811168),(391,31435797845041965414162437),(394,1031441426750316692),(395,238713322386694149),(399,572010484829118496),(401,3763559178885583716428),(402,3837386691975785865248),(404,120960574849177),(405,8449568166842706763911),(406,15101075625),(407,3579091738148286873632),(410,16577446075),(411,15101255887),(414,106113610694801),(415,17114554581),(416,1153045214430666945),(418,8043699247229109936261),(420,1786065),(423,1153045214564819104),(424,1153061707910340784),(432,135254628827351),(435,1013431976714764433),(437,144128933514870791),(438,98531513050719486512644174),(441,175654130839355399),(446,135252883685542),(447,9002997515050207035540),(448,1031443076219551892),(449,1022438075987951764),(450,9261364524272049627284),(452,1824004580007124998),(456,9408965511654300860597),(457,1108004270019068111),(458,118761685901510),(459,122060220809369),(460,118761685827731),(461,1769943792292634630),(462,122060220711059),(469,972865490711019653),(472,3837386693622905561120),(473,17282053283484174114425687844971708448),(475,117107988676740),(487,121510330745036),(491,1783495277937418316),(494,572024229798355023),(498,14832804046),(499,140204176105638),(500,1013431976446320848),(503,972894630655205523),(511,1013431976244936864),(515,1819489987478298665),(521,140202632290476),(525,10268852361),(526,80274080784516),(528,1148555358832640172),(532,633902378211985201892901388457),(533,8302039256846978089120),(539,1062977070777794724),(546,3763397025106856566790),(551,84122438541444),(555,140203236311206),(570,3837377657284981891077),(575,9445804950009255952588),(576,140204578291884),(587,1148545463832297679),(597,218254266122244),(632,69825297096763),(659,106115221553312),(663,213858904293420),(664,222652312633348),(665,3318039),(668,1475820599486753849348),(669,3318025),(677,292763115857453076),(678,56631627014151),(682,3252517),(687,3252519),(690,3350823),(691,216057927548972),(693,217707194990636),(695,222105241501740),(696,224854020571180),(697,140203236540631),(698,15503909077),(702,216060075294796),(704,288263915149049900),(710,1783478785128718412),(714,140203236507863),(715,3252549),(717,3318085),(721,3252551),(722,3318087),(725,224307217989731),(729,9408947493957323702462),(730,118761685926023),(733,113809185407112),(734,140203236565207),(740,3318109),(747,119861197504711),(749,3837377668281373466665),(757,18135842856281025699545094),(764,117110337872050),(817,135252682408117),(818,382838957635182617),(821,1148553160883421371),(824,17114267826),(827,977386682524008512),(832,468429893160902701),(834,990910679573176468),(837,118210855846020),(839,454896551270432809),(842,1148541614534877382),(845,14094074003),(846,1745043),(847,1071984270166769830),(848,104465954103465),(849,134152768102548),(850,134154714284213),(854,468430992873914404),(855,69825498669118),(857,1144045712428294318),(858,9445804950007913750725),(860,118209849475238),(861,118761551667348),(862,972865490711117969),(863,972878685320454277),(864,1044961022799683748),(866,869295894964731967),(868,69825498636358),(869,3837377660034230853670),(873,1107989974287237292),(874,1153045214162182304),(877,382835108740366361),(879,69825297104947),(880,9408965512754617868478),(882,140204511707358),(884,7674624745369370738828),(885,9224480056518695886995),(888,120958829723796),(889,12147925126),(893,1035950524204638342),(896,137451705688242),(898,936845490254913671),(900,56631627399206),(901,387322213545590788),(903,1040455223477338247),(910,572010485097603104),(912,7674638263316085088392),(913,50583239565337),(916,936845490254913669),(917,140200685994144),(920,15101255873),(921,140202632470741),(923,46733808017433),(925,69827176046639),(928,1153061709118496990),(929,12953493680),(930,1153061707440578750),(931,134152566636692),(932,70126147096801536703266948),(933,17114341552),(938,2361444477154332344336),(941,3099395315889243996164),(942,3099395315889445421062),(944,3099287203109908037636),(945,4685909894469454929945),(947,436884902143926289),(948,2324523968508660645906),(950,1044953874698895496),(952,468430992672219143),(953,84023517487858735846146057),(954,53882311630898),(955,382828510462550021),(962,14967038078),(964,9003002018649833898131),(965,972878685320454279),(968,230284051016056423103342886916),(969,1071984270166909094),(975,17114218662),(977,8560320698773868535972),(979,125906229469332),(982,88859885128367218314510342),(988,88515048620080),(989,117110136275091),(993,1031445275242807444),(994,1107989974488645798),(995,828755250907390100),(998,1567303803656110161),(1000,436884902009765913),(1003,60480052568102),(1004,59380540940324),(1006,292768063391211537),(1007,126459138875433),(1008,1837521980522930254),(1010,463926291520200745),(1011,3837386660635610390535),(1012,9445795942808658747537),(1015,51682885181459),(1021,69826371084375),(1024,12416524312),(1025,2140029502325107515398),(1027,572017632325853246),(1028,122060287959187),(1029,454892702778335252),(1033,972878685320454291),(1034,1099008066820260036),(1035,382835107062530056),(1040,10268876934),(1041,972861641883451526),(1044,1842007985816510510),(1045,8560257638483614703761),(1049,436884902143983641),(1050,161082346160172),(1052,8707894634869595381927),(1058,1842020078028251140),(1060,1819524072808636460),(1064,554003234286264358),(1065,828755250907390085),(1067,968375085693083796),(1068,14429618323),(1077,15089900570886466060292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x55424d847d0261 0x47c07a8107052a 0x196c22f862107da 0x1441a9800508b2) (w 0x1422c80a7060a 0x73a053c05106a6 0x124c18382c90096 0x1f12083c4e70852)) (q (w 0x8c40cc818b052e 0xb2404582230096 0x139c08383f5060e 0x9ba083c3530a36) (w 0x1e9c147413187be 0xf8416a418b812e 0x34c098818b00f2 0x116420281070cbe))) (q (q (w 0x196c22f8621014e 0x942028c00500a2 0x11641b880dd057a 0x1e61c782d3000a) (w 0x29e002805104c9 0x34e32b84610c41 0x39e028800501ce 0x34a083c6b508fd)) (q (w 0x4c60288005065a 0x62e02880d30009 0x77c0e2c2c106e1 0x1b7a0e7c0cb108a) (w 0xf0436d8849075e 0x14c42e5862b035e 0x32c0e780c10026 0xb0421382bf0192)))) (q (q (q (w 0x5c41b8807906de 0xa3a009c00508b2 0x101431c80130182 0x39c06880a706a6) (w 0x14432b818b0262 0x12040e984528027 0x1d02028c4e3099e 0x146c092805107f2)) (q (w 0xd4c0028459091a 0x1e6009865f014e 0x6fa009c0130cbd 0x1e4009848d0a36) (w 0x1422c8353014e 0x1e6037807e8027 0x6b203fc0b30f11 0x84c12d86a1034e))) (q (q (w 0x45c18340a78472 0xeaa060c4bf09ea 0xf34166405b80b6 0x4960da85d681cf) (w 0x4c607a83c70771 0x320c5c1110c0d 0x36009865107b6 0xefc255858d01d9)) (q (w 0x32406580410022 0xaf406d80e106de 0x3441d6845906e2 0x1944002838706d2) (w 0xef43c840418026 0xe3420680330642 0x19441c5830d081e 0xac2076c0a10026))))) (q (q (q (q (w 0xf54054884510d6 0x28404d80ed07b2 0x10600986510082 0xada04dc4c5014d) (w 0x18e40888607051a 0x4c32880410226 0x10408986390a3a 0xbba053c0130ca2)) (q (w 0xaf436482d306ae 0xeb4002845906e2 0x181c1c3836901a2 0x4c32880410222) (w 0x36053865f001a 0x10600982790ca1 0x9dc18f82a10bd5 0xef41df88070646))) (q (q (w 0x11441b7854b0906 0xe34169803302da 0x108c043862b0d92 0x13ac020862101a6) (w 0xf6c0028459087a 0x10600986510cbe 0x1b2421f8151100d 0x188412580130ca2)) (q (w 0x3430b800508be 0x10632f80410cb6 0x185c020808d0c71 0x1b144034041801a) (w 0x4bc2288483094e 0x92427586c905a6 0x197c006861708b2 0x4c02085230ca2)))) (q (q (q (w 0x188422f865b0846 0x992046c00501a6 0x2c0cf8173032e 0x214c3e380ab002a) (w 0x2340ff8253025e 0x116400980410a46 0x560068617000a 0x10605e80ad0015)) (q (w 0x992046c00d1001 0x86c14c86710136 0x3430b800509ce 0x1b92006c08d002a) (w 0xb4c1c583d30182 0x12342118161092e 0x1884069845f0cb6 0x1422c8015001a))) (q (q (w 0x13d41fe8512801b 0x76c1278178802b 0x3943dd841a811b 0x26e1d48119017e) (w 0x1ae2053c3a50f15 0x29c32440a9841a 0xbf404d8641001a 0xbf442b40a781a2)) (q (w 0x192406880a70082 0x46404d8641001a 0x92409180928083 0x26e0fd81f28127) (w 0x18617280611045 0x13543a4801d0d81 0x2b623e87e8814f 0x1ba205fc5210681)))))) (q (q (q (q (q (w 0x119c11640c180da 0x3b608f83fe81a7 0x1c12073c3a701cd 0x3b2088c20306ae) (w 0xe8c09240ed87f2 0x23e04787608247 0x1902066c4c30199 0x1d52092c649001a)) (q (w 0xfb4098412f8362 0x5461e586848263 0x7a0b0c2e105dd 0x2fa00fc46705c6) (w 0x148436a416d8796 0x494183812b074e 0x4ac1e280be8257 0x54205fc731024a))) (q (q (w 0x4c31f412b874e 0x5b409241518c8e 0x9f205fc0bf0e62 0x1aa0b6c11d0de2) (w 0xa143a1827d066a 0x10430b406b8c56 0x1ab418982c28083 0xc4c3ae41978fb2)) (q (w 0x6be1358664834f 0x73e14d81eb05bd 0xdfa017c02f0c55 0x100c15141d386ba) (w 0xb741d2839483b7 0x7ce233879283bf 0x18aa0fbc4670501 0x2e431540c5818a)))) (q (q (q (w 0x53e0a7862a8173 0x18aa102c22b0c55 0x198c315421b845e 0x8a6114862a8457) (w 0x18aa112c2250c55 0x2f431540b5816a 0x31e063862a817b 0x18aa116c4e10c55)) (q (w 0x90c315415382a6 0x8c6122862a845f 0x18aa106c20d0c55 0x85c12a415b82b6) (w 0x57e10b815e8487 0x18aa122c6a30c55 0x25431541d783ae 0x9263a3862a812b))) (q (q (w 0x1d22125c5f90c55 0xa4c315424f842e 0x7660ec862a84a3 0x18aa107c20f0c55) (w 0x5c315405f80be 0x5760ae862a802f 0x18aa129c3910c55 0x85c010425587de)) (q (w 0x24610b80908043 0x18aa043c0870c55 0x85c05340a98152 0x106020862a814f) (w 0x18aa10bc6a50c55 0x1bcc31540cd819a 0x46008837084d3 0x3be05280ef0441))))) (q (q (q (q (w 0x8aa039c09f00e5 0x47c1a7422b8462 0x9e605f865084df 0x11ec40a427f8c72) (w 0xe9407242818592 0x7c4159428d80a6 0xd2417c41f18a3a 0x13dc380428f88da)) (q (w 0xa1c3a5827d0426 0x2ec18a42138c62 0xea423682f884fb 0x2be16580af0836) (w 0xd7418c8343060d 0x9f41658329015e 0x6c0538380815f 0xba2053c2cb00ba))) (q (q (w 0xc1a08bc303022e 0x2c14080550eda 0x1fc26a835d049e 0xb2c26e837b05a2) (w 0xd0c195407f88da 0xd7c183824f0016 0x582127c46d0596 0xe020b0c3070686)) (q (w 0xf240b0824f076e 0xb2c236807f07a2 0x9f4053828e84fb 0x11b4165807f0792) (w 0x5840ae800a80ff 0x1aec1c081d309aa 0x95423684dd018a 0x185a03fc2cb00fe)))) (q (q (q (w 0xcfc32f40a78316 0x103c324830707b6 0x29c1a1834b0676 0x2bc03f83a106ae) (w 0x62e1ae830682c3 0x1fc1d381610ca1 0x74e02a824c82c3 0x1474111424d8016)) (q (w 0xe9c328422383fe 0x1274370425580fe 0xdc11f427d802a 0x1dc0d6423f85e6) (w 0x124c20183390cd6 0x11f40ad843680ef 0x6b626485b282b7 0x185a127c35d049d))) (q (q (w 0x564053428f815e 0xf6c16d840d021a 0x2bc32f81ff0c92 0x58403f83a108da) (w 0xf3a0acc2cb04aa 0x56428e822306a2 0x5660ff83bb08da 0x66c0f786b305e5)) (q (w 0x66e29184b30952 0x66641c8199046d 0x12b424983d1060d 0x66c14b83c90332) (w 0x4e421b84c909ae 0xe9c23684dd0866 0x564165804b02c2 0x1a74005413980fe))))))) (q (q (q (q (q (q (w 0xed418381d30333 0x1bac12683ce8337 0x55c0cd843109ba 0x11b40b0813908f6) (w 0x1d8c31c41578596 0x139c32f819b8c92 0x1fc1dd83a102ae 0x55e0ac8255051e)) (q (w 0xbcc07d80fd0211 0x1a74005805d004a 0xde40aa83cf03a6 0x12c09c847b02ae) (w 0x58403f846d0596 0x124c2018214804b 0x2a07dc3c9060e 0x4441e4869d068a))) (q (q (w 0x18e408680a70406 0xeec1ed8763081a 0x3f407d865e81fb 0x185c26783a10c92) (w 0x22c360843708fa 0x2bc12a846d0596 0x29c20640fb80fe 0x8432483db0b76)) (q (w 0x941d0815f003a 0x3ec32f83bb015e 0x861f2807f04aa 0x146412184d30471) (w 0xc1c19983310826 0x8414b84e70792 0x2400e82f3022e 0x11b416584dd02be)))) (q (q (q (w 0x1fc05781610742 0x8e2010c02501f6 0x3f628e850b0486 0x135c07e837d0a45) (w 0x23421984b30992 0x2c423e81bd0386 0xb2c26e80210356 0x2bc0b083a708da)) (q (w 0x8601280fb00fe 0x197c1dd819b0c2d 0x9541d080af00d6 0x2a012c02100fe) (w 0xc1c34e8077007a 0x1374129815d076a 0xa5c106807f06ea 0x139c165846d02b6))) (q (q (w 0x11ec0b080250042 0x2342188248811b 0x137403f802106f2 0xf2402c8306811b) (w 0x10cc267820f07a2 0x11b40ad84dd011a 0x9401084e70596 0x80c09380748043)) (q (w 0x9f43038243060e 0x10dc0c984cf04b6 0xb2c0af86210d82 0x139c12a846d015e) (w 0x93418340258532 0xb2c012869d067e 0xbb404b816108da 0x96057861700fe))))) (q (q (q (q (w 0xff41dc80f70841 0x1dc183405989ea 0xddc02c8161004a 0x96273802100fe) (w 0xa04045818d0121 0x58416584dd004a 0x6b2012c2990042 0xbcc18386fb0926)) (q (w 0x6c154808b0d82 0x16401280090046 0x5841d0846d0596 0xa6403f83770042) (w 0x70c07e84b28037 0x10cc21b84d7037a 0xb2c26e804b08fa 0x139c0b0846d015e))) (q (q (w 0xf411f401b8036 0x1b0401183b6804b 0x1b24324403d88da 0x15417982d30097) (w 0x197c23e815f007a 0x137436084330046 0x9540b0846d0596 0xf603f83a10036)) (q (w 0x16603f83a10c91 0x9cc0e1818d02bd 0xf6c28185070906 0x11b410f84b700b2) (w 0x4ec01e809702c2 0x95400d865f0046 0x2c0aa80248037 0x135c26480b30047)))) (q (q (q (w 0x6c21b847d0186 0x58423682cb007a 0x854025865e8037 0xbcc16986fb0666) (w 0x11f40dd8009003a 0x132c268818b049e 0x1f0c36084330502 0xb2c26e801b0706)) (q (w 0x58403f83a108da 0x8a004c02104aa 0x1f0c0ae84cb06be 0x56c01081610706) (w 0x2410682cb08da 0xffa00dc009018a 0x146c3a2402186a6 0x8b411882168047))) (q (q (w 0xd601a8802804b 0xf639d81c710a1 0x12e1d183f307d1 0x2940e2405986a6) (w 0xc5c29881ce80eb 0x17e02f862080ef 0x13203fc7e700ed 0x83a026c0cf0006)) (q (w 0x22e0d282510e42 0x1a02046c19d0c41 0x52c2c0821f0972 0x9d40f285708123) (w 0xa6c41482ab055e 0x180c0098600814b 0x8ec25e82288027 0x5a01bc20d006e)))))) (q (q (q (q (q (w 0x43405e80e3003a 0x1a6c005401d8462 0x2e407180cd006e 0x185c00e810d0462) (w 0xde1b08306803b 0xfcc19b83a3036a 0x412058c10d09da 0x1c607f826900e2)) (q (w 0x20613480f90101 0x40c0378129060d 0x3d4079809b0102 0x402037c35900e2) (w 0x1b40fd81030102 0x1b61ac806f02aa 0x43403683cd0249 0xfdc010406d8162))) (q (q (w 0x3d4095830680df 0x3141e6810d01fe 0x434036801300de 0x1944058801d021e) (w 0x1882009c01d0226 0x11cc310401d85b6 0x1be093811080db 0x7c2038c11b00f1)) (q (w 0xe9403040798516 0xf60e5803c80c3 0x37a008c0a10021 0x53c3104081883e) (w 0x2860fe86208137 0x1882058c1ff0c41 0x91c31040b388d2 0x2f610086208173)))) (q (q (q (w 0x1882031c0630c41 0x154310406580ca 0x3360a9862080ab 0x188206fc22f0c41) (w 0x5c431040f382e6 0x17602e862081ef 0x188207cc16f0c41 0x5ec0bc40fb833e)) (q (w 0x3fe0bd824281fb 0x40e27580f708a9 0x1da084c0b90a4d 0x1f5c32b411183da) (w 0x374007821e822f 0x5540f3400f813e 0x4a618882c4813f 0xac40b413986e2))) (q (q (w 0xc941d9414b8a9a 0x44c1b783bf077a 0x284084414f883e 0x54e1c4836e8143) (w 0x1d6a061c0c3076d 0x3720abc46108ea 0xb32016c02d0066 0x3cc34f403387ca)) (q (w 0x118436540f385ce 0x1934043864e82b3 0xb5a0adc46108be 0x7e40b3415d87b6) (w 0x2e414382b300f2 0x1b424680f280f3 0x3ce00d86568173 0x57e1b482830249))))) (q (q (q (q (w 0x1420b0c01b04c9 0x90406d4051837e 0xc1a0b3c6410c2e 0xfc4011851309ea) (w 0x3e4054416f89ca 0x37c0fa40a981be 0x3a60c780e882e3 0x146c0118015060d)) (q (w 0x19408c80e8802b 0xa240a240e9874a 0xefc32d814f02e7 0x1c2c104836f06e2) (w 0x38410880110052 0x44c05181af047a 0x194431c83870c2e 0x640b9414f81d2))) (q (q (w 0x661b78371077e 0xa400880670db6 0x196c22d80e101b6 0x18e430b81130146) (w 0x3a6074814f0ca2 0xd4c28d811f0831 0x3a40a7c3a307e2 0x1eb2074c1250c82)) (q (w 0x5ce20f808105b2 0x48a074c0e902e1 0xd9c09a82f7078e 0x48e1d1835500c6) (w 0x3a428e84e700f1 0x660d0801880f3 0x3a61d182e30d29 0x1e424680f703e5)))) (q (q (q (w 0xa441554079824a 0xbb44044135855a 0x15c027800b073a 0x5e604e836e82e3) (w 0xdc440583bf0589 0xc04e81790412 0x5e61628370813b 0x5ee09285bd0cb5)) (q (w 0x1e7c24a803b01f9 0x139426884d90a32 0x4640858595072e 0x49427d87850c2e) (w 0x96c23687a28077 0xaf427286570472 0x5641b8813b024a 0xa438581cd04c6))) (q (q (w 0x8f407080ff0352 0x28c08982110eee 0x194401d80d1035e 0xa74006827309f6) (w 0xec03c40fd80f2 0x15542c182708217 0x58c0c181b7029a 0x1ddc12b820d0f3e)) (q (w 0xbc08987d1084a 0x5ea09dc079001a 0x1944017813b08be 0x9cc03c80fd0216) (w 0x57c31c40fd801a 0xc1a07ec0fd0217 0x7340b5413b8502 0x57e0a186cb0312)))))))) (q (q (q (q (q (q (q (w 0x144c27a826f060d 0x8c28d84e507e2 0xfe4137801482d7 0x139c07e851b04e6) (w 0x7dc2338050802b 0xd4c28d848d0062 0x133c27a813a8063 0x3a428987df097e)) (q (w 0x146c03c84e507e2 0xc40a840238046 0x8e03c845f0046 0x1e432888330075) (w 0xc614c810b002a 0x146c0b787b9069d 0xc400a829907e2 0x5ac1094015824a))) (q (q (w 0xa640188015000a 0x5414c8022802b 0x6bc01d40158062 0x7940f184fb0352) (w 0xc6089803a8047 0x382028c0611055 0x185c12081670ee6 0x274236835700a2)) (q (w 0xc409a85330b36 0x1432880230c0e 0xa6403c801503d2 0x304394841c8047) (w 0xd5c04a811b0072 0x78427d86070f0a 0x1e4011801503d2 0xafc10540238216)))) (q (q (q (w 0x1a3c2ed84b9040e 0x1f9c32d40318286 0x1d404e85310076 0x20a42ce81eb0286) (w 0x5403c81e30062 0x10200ac6570532 0x1e43288015005e 0x4940858023000a)) (q (w 0x5422f865a802b 0x1e140d6401580f2 0x5424684fb0ae6 0x4940a781250532) (w 0x100439980158c82 0x2140dc80828047 0xd1c18340318236 0x2f404280310073))) (q (q (w 0x14627886648077 0x1b4a01dc11b0075 0x284053406182aa 0x4740844075821a) (w 0xe4c019800a80f3 0xd6c276869d0b6a 0xf40c340338742 0x12fc1c2408382ca)) (q (w 0x2761a980ec810b 0x662050c0450a61 0xb3c22940a781ce 0x123407b845707ce) (w 0x5b205ec06d09ce 0x306395817507ca 0x2be30b80af0cad 0x15602e80550015))))) (q (q (q (q (w 0xd622480350895 0x192202ec1770469 0x196a073c65f0046 0xf5c0e8401d803a) (w 0x8c32940e98bd2 0x9dc41940238c8a 0x9ac15c403d807a 0x3f60d8858081db)) (q (w 0x134084c36b01b5 0xea026c0db01c2 0xf4c130403b80c6 0x7cc11384d70906) (w 0x13a405980f70206 0x39c32d864905c6 0x82400c826280c7 0x38401480110e16))) (q (q (w 0x6608980a3047a 0x18e2081c0550e1d 0x40c05340bf817e 0x7432883a70d3a) (w 0xe1c32d80b3024a 0xf9406180bc803b 0x2ce07b81950172 0x197a05cc09d0ca1)) (q (w 0x196c092801d0166 0xe200ec063070e 0x5e43e64039869a 0x13fc207830d081a) (w 0x16ac41984bb09de 0x824131880b0302 0x36c070802900ee 0x17242cd80a5062e)))) (q (q (q (w 0x1c8a031c113039e 0xc403e81010776 0xe7407883fb020a 0xb8c142803f0016) (w 0xd5c39485750c82 0x64c30381330406 0x18e42ba86410146 0x18e400e865b04f2)) (q (w 0x7c01f800a80ef 0x181c1d183550732 0x1dc03181d50ca2 0xb8c2ba86410146) (w 0x741c3865b01ce 0x1b7c0e4812e803f 0x58c4058159040e 0x119c00d82670cae))) (q (q (w 0x19241ed81250326 0xc342e583c280c7 0x36417f82eb081a 0x11840c2804301aa) (w 0x99c32b81630286 0xf6c03184670036 0x34092865b003a 0x18e413c801f0c92)) (q (w 0x44c3f7811080c7 0x9cc3ee407787b6 0x29c01f805d0c0e 0xa7407f80770ca2) (w 0x49432d801d00c6 0x196a01fc01f0c92 0x18e401f865f01a6 0x57c14f80ea80bb)))))) (q (q (q (q (q (w 0x98c2988563026a 0x6c32b814308c2 0x7408981ed062e 0x17400f8649024a) (w 0x49401f865f0172 0x16840b9401f803e 0xefc3f0857d0aca 0x107c38e832506de)) (q (w 0x107c1928172807f 0x33c0228209028a 0x16942aa855f009a 0x15bc2b5853b0a66) (w 0x84406d80e10212 0x1fa022c11301da 0x1b6a026c45f04c6 0x1e0518067000e))) (q (q (w 0x155c2cd813902a5 0x1c22003c0a3000e 0x176051802d0296 0x20c0c4820701f9) (w 0x11c0a0807301de 0x4a2023c0a308be 0x15bc1b787370b36 0x19c36d40638146)) (q (w 0x19e051845f0fce 0xd43d6848505b1 0x33c00784b9006b 0x169429980030002) (w 0x3b42b3855d0ade 0x1dc41b9844c8003 0x8242988003805a 0x154c00081450972)))) (q (q (q (w 0x6076856f0a5e 0xc385853901b9 0x88425c8209028e 0x844136810f043a) (w 0x169401a40018002 0xe2b3855d0ade 0xdb41f185a30ba1 0x12d42778449064e)) (q (w 0x121c13b85050a12 0x17406b8002801f 0x60d78001083e 0x38408480c90141) (w 0x3c000400381b6 0xa400340018146 0x28c06d80e10022 0x3e0198640800f))) (q (q (w 0x18e405880790c71 0x6c08382f28023 0x120c02a82d300da 0xcec3fd869d0d92) (w 0x148c18f840f065e 0x13ec008829d0226 0x19241ed8641080a 0x1ca40054029801e)) (q (w 0x64c19e8606805b 0xd603b8639023a 0x50c3f281a70381 0x1a7401a801b0cae) (w 0xf6c0ae87ef0052 0x7c320800f0c92 0x1c22d803e801f 0x34051863900ea))))) (q (q (q (q (w 0x112014c00f003e 0x28c0148019007a 0x6600f800f001a 0x5c411980f50061) (w 0x80c1b4812507a6 0x2144281402986ae 0x18a018c48702ca 0x52201ac067027a)) (q (w 0xc401a805d0122 0x18e4023802900a2 0x28c0c9860708be 0x50c1df81788053) (w 0x134084859b02a6 0xa40898777039e 0x7c00780a30032 0x8409b842a801f))) (q (q (w 0x47c34e805500da 0x6632883a7079a 0xc2402682a502ad 0x50c3f282f50fde) (w 0x8432b83d30856 0x29c08f80270036 0x58400c827f079a 0x19040ee83a70c92)) (q (w 0x3c328801f087a 0xda439881248033 0x48a010c6510c72 0x1c087860707e6) (w 0x84000845908b6 0xda4092800d0ca2 0xd541f981b28003 0x13b405f81d50c0e)))) (q (q (q (w 0x28c09283a30002 0x3c328801906d2 0xc2b74001803e 0xec32b86070762) (w 0x58407682110036 0x39c19f8113087a 0x45a001c65f002a 0x15742f381690916)) (q (w 0x2041d883250736 0xc00d8657083e 0x540b080110226 0x7c000843d0cbe) (w 0x432f80150172 0x80c037802c8007 0xcfc34e8039024e 0x18e400a81930c0e))) (q (q (w 0x4740608014800f 0x197c31c8007012e 0x2a003c0010006 0xf94183806900e2) (w 0x64c303811b03b6 0x3e00a869d067e 0x9ec103868f01e5 0x4632f801503d6)) (q (w 0x78c3e882190305 0x162c09a801102ca 0x3c04c839b0a62 0x1c08981ed062e) (w 0x197c00a81610532 0x39c00f8003087a 0x197c00a80b90002 0x5432140018002))))))) (q (q (q (q (q (q (w 0x62c09883068007 0xe9c0958259010a 0x18f2003c11f079a 0x185a007c6450066) (w 0x4605d80018002 0x661d281df006d 0x3ea008c011000d 0x1b411a808d0322)) (q (w 0x38c055800b01f2 0x63c08c80650346 0x2164005401f8002 0x408c805b051a) (w 0xaf41a582f08043 0x1a2c029864106e2 0x6405580b71042 0x8404b800109da))) (q (q (w 0x6600083a50066 0xea435e40218c92 0x65a013c12d0176 0xac2b584450b2e) (w 0x624136826b039a 0x7a408a87670d96 0x7c0a18021000a 0xa401386068053)) (q (w 0x432880090cae 0x113c07240098022 0x2ec33b869d00b6 0x1400080930232) (w 0x1432080090042 0x118405740098042 0x2400f800101a2 0x400c81248003)))) (q (q (q (w 0x92004c08f0003 0x58c00440118002 0x408d808a8013 0x13c02b800a8033) (w 0x860008204803f 0x892012c0010435 0x406240278002 0xae00080b48053)) (q (w 0x8b2016c001018d 0x410640318002 0xde000814c806b 0x75a01cc0010489) (w 0x404a403b8002 0xfe0008768807b 0xba022c00100f5 0x4125402f8002))) (q (q (w 0x136000817e808f 0x5a027c00103b1 0x404340178002 0x106000804080a3) (w 0x9a2029c00100d5 0x411840558002 0x16e00080cc80af 0x37a009c0010025)) (q (w 0x404d405d8002 0x17e000805e80c7 0x56a032c0010151 0x411540678002) (w 0x1afc409800a8003 0x6c32040698f16 0x14140b1885080d7 0x12c40568483013e))))) (q (q (q (q (w 0x1d9c0f0860706ae 0x17c22f80351066 0xf743f0406d88da 0x10c241815310a2) (w 0x15541ab804d0962 0x101c2b8856b0c0e 0x10940f081e503d2 0x10e236806b00be)) (q (w 0x60c0db8835006d 0x79c0b18043055e 0x1094036827304ea 0x1ac3bb829b006a) (w 0x148c02f845f0026 0x10427d829d0ca2 0xdc028865a806f 0x49402c838701ce))) (q (q (w 0x6e02986390036 0x5e02b8063002d 0x180409083a500d1 0x9cc0aa80170ece) (w 0x627680570002 0x1840318055004d 0xbc02e80650076 0x13b401980010c1e)) (q (w 0x16c01040018036 0x192200bc031005a 0xac01c40018002 0x17403280170016) (w 0x3a00bc031006a 0xbc30640018002 0x18cc3188011002e 0x600d80010c5e)))) (q (q (q (w 0x8e4005802502a9 0x1742768035007a 0x104017800b80ca 0xda409286510036) (w 0x11a000c0530002 0x494007c05d006a 0xfa008c001070e 0x1dd41c58447027e)) (q (w 0x107c1ed86af0ff6 0x44c006832e802f 0xbec18784aa801b 0x13bc3fd801701d2) (w 0xc7c3b1830d001a 0xa6c0f687ef04be 0x44c1ed865708c2 0x402086390036))) (q (q (w 0x195a000c0530022 0x4328400d8036 0x1e01480068003 0x41a9804b0001) (w 0x1c00040118c92 0x60088387024a 0x974002800b0c95 0x10f40078003002a)) (q (w 0x1600e801b0002 0x62003c0010cbd 0x112005c357003e 0x64c0be81e90576) (w 0x124002400f800a 0x3c00586068023 0x7b400684610d3a 0x6c002802f0226)))))) (q (q (w 0x13a006c041000e 0x5f404480cb0012 0x1a7400585ff0326 0x18d42308001000a) (w 0xbc0298007001a 0x2600d80050082 0x7a400884750089 0x1a74005860503aa)) (q (w 0x193403381ed000e 0x8c02986330026 0x400280410012 0xc003809d0036) (w 0x1a000c3690002 0x1002a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h41 h44 h58 h59 h60 h62 h64 h75 h78 h79 h81 h91 h94 h100 h120 h126 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u120 Z1227 120),(R u79 Z2427 79),Z3907⟩,⟨Z403,Z1583,(R (R Z2804 u117 117) u126 126),Z403⟩,⟨(R (R u78 Z721 78) u94 94),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3231,(R (R u78 Z721 78) u94 94)⟩,⟨Z1001,Z2167,Z3598,Z1001⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R Z4032 u62 62) u126 126)⟩,⟨Z474,Z1609,(R u120 Z2890 120),Z474⟩,⟨(R u79 Z808 79),(R u37 Z1959 37),(R u120 Z3310 120),(R u79 Z808 79)⟩,⟨Z1041,(R u100 Z2251 100),Z3644,Z1041⟩⟩,⟨⟨Z141,(R u91 Z1421 91),Z2606,(R (R Z4122 u62 62) u126 126)⟩,⟨(R u78 Z502 78),Z1732,(R u121 Z2932 121),(R u78 Z502 78)⟩,⟨Z897,(R u100 Z2042 100),Z3412,Z897⟩,⟨(R u85 Z1108 85),(R (R Z2353 u14 14) u62 62),Z3742,(R u85 Z1108 85)⟩⟩,⟨⟨(R u100 Z185 100),(R Z1470 u157 157),(R u60 Z2662 60),(R u100 Z185 100)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u100 Z1798 100),(R u121 Z2982 121),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R Z932 u81 81),(R u121 Z2102 121),Z3503,(R Z932 u81 81)⟩,⟨Z1182,Z2399,Z3816,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u57 Z1245 57),Z2439,Z3922⟩,⟨(R u1 Z408 1),(R u79 Z1587 79),(R (R Z2829 u53 53) u56 56),(R u1 Z408 1)⟩,⟨(R u79 Z774 79),Z1905,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u79 Z774 79)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2188,Z3604,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1337 u94 94),(R (R Z2562 u58 58) u178 178),Z4043⟩,⟨(R Z484 u14 14),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2906 120),(R Z484 u14 14)⟩,⟨(R u79 Z812 79),(R u37 Z1970 37),Z3319,(R u79 Z812 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u100 Z2264 100),Z3661,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z158,(R u91 Z1426 91),(R (R Z2615 u59 59) u179 179),(R (R Z4131 u62 62) u126 126)⟩,⟨Z516,(R u100 Z1750 100),(R u121 Z2936 121),Z516⟩,⟨Z901,(R u100 Z2048 100),Z3428,Z901⟩,⟨(R u21 Z1131 21),(R u78 Z2362 78),Z3747,(R u21 Z1131 21)⟩⟩,⟨⟨(R u78 Z284 78),(R Z1496 u94 94),(R u120 Z2680 120),(R u78 Z284 78)⟩,⟨(R Z616 u75 75),(R Z1817 u97 97),(R u121 Z3039 121),(R Z616 u75 75)⟩,⟨(R (R Z957 u17 17) u27 27),Z2117,Z3519,(R (R Z957 u17 17) u27 27)⟩,⟨Z1199,Z2409,Z3821,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1271 121),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3931⟩,⟨(R u65 Z441 65),(R u91 Z1592 91),(R u120 Z2839 120),(R u65 Z441 65)⟩,⟨Z795,(R u37 Z1910 37),Z3259,Z795⟩,⟨Z1019,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3613,Z1019⟩⟩,⟨⟨(R u1 Z102 1),(R u91 Z1368 91),Z2574,Z4069⟩,⟨(R u78 Z491 78),(R Z1653 u94 94),(R u120 Z2910 120),(R u78 Z491 78)⟩,⟨(R u78 Z816 78),(R u101 Z1995 101),Z3325,(R u78 Z816 78)⟩,⟨(R u21 Z1077 21),(R u37 Z2284 37),Z3668,(R u21 Z1077 21)⟩⟩,⟨⟨Z175,Z1434,Z2641,(R (R Z4139 u62 62) u126 126)⟩,⟨Z565,Z1758,(R u121 Z2940 121),Z565⟩,⟨Z922,(R u120 Z2053 120),Z3475,Z922⟩,⟨(R u21 Z1144 21),(R u78 Z2373 78),Z3753,(R u21 Z1144 21)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1525 u14 14) u62 62),(R u100 Z2689 100),(R u79 Z331 79)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u100 Z1866 100),(R u57 Z3118 57),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u91 Z971 91),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3525,(R u91 Z971 91)⟩,⟨(R u120 Z1217 120),Z2414,Z3854,(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1305,Z2486,Z3939⟩,⟨Z462,(R u91 (R u79 Z1598 79) 91),Z2852,Z462⟩,⟨(R u79 (R u78 Z804 78) 79),(R u101 Z1933 101),Z3263,(R u79 (R u78 Z804 78) 79)⟩,⟨Z1026,(R Z2220 u75 75),Z3637,Z1026⟩⟩,⟨⟨(R u65 Z118 65),(R u91 (R Z1390 u75 75) 91),Z2591,(R (R Z4077 u62 62) u126 126)⟩,⟨(R u78 Z497 78),Z1657,(R u57 Z2927 57),(R u78 Z497 78)⟩,⟨Z822,Z2009,Z3351,Z822⟩,⟨(R u21 Z1085 21),Z2325,Z3691,(R u21 Z1085 21)⟩⟩,⟨⟨Z181,(R u21 Z1452 21),Z2647,Z4147⟩,⟨Z576,(R (R Z1787 u33 33) u36 36),(R u121 Z2944 121),Z576⟩,⟨Z926,(R u120 Z2057 120),Z3496,Z926⟩,⟨(R u85 Z1167 85),Z2387,Z3773,(R u85 Z1167 85)⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z1574 u15 15) u27 27),(R (R (R Z2777 u53 53) u56 56) u62 62),(R Z349 u69 69)⟩,⟨(R u78 Z702 78),(R u100 Z1870 100),(R u121 Z3150 121),(R u78 Z702 78)⟩,⟨(R Z985 u81 81),Z2156,Z3553,(R Z985 u81 81)⟩,⟨(R u120 Z1223 120),(R u79 Z2418 79),Z3871,(R u120 Z1223 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z1228 120),(R u79 Z2428 79),Z3908⟩,⟨Z404,(R u91 Z1584 91),Z2806,Z404⟩,⟨(R (R u78 Z723 78) u94 94),(R u101 Z1889 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R u78 Z723 78) u94 94)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2168,Z3601,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z69 65),Z1328,(R u121 Z2516 121),Z4033⟩,⟨Z475,Z1614,(R u120 Z2892 120),Z475⟩,⟨(R u79 Z809 79),(R u37 Z1960 37),(R (R Z3313 u124 124) u126 126),(R u79 Z809 79)⟩,⟨(R u21 Z1044 21),(R u100 Z2254 100),Z3645,(R u21 Z1044 21)⟩⟩,⟨⟨Z149,(R u91 Z1422 91),Z2607,Z4123⟩,⟨(R u78 Z503 78),(R (R Z1734 u33 33) u36 36),(R u121 Z2933 121),(R u78 Z503 78)⟩,⟨Z898,(R u120 (R u100 Z2043 100) 120),Z3413,Z898⟩,⟨(R u85 Z1109 85),(R (R Z2354 u14 14) u62 62),Z3743,(R u85 Z1109 85)⟩⟩,⟨⟨(R u100 Z186 100),(R u85 Z1488 85),(R u120 Z2674 120),(R u100 Z186 100)⟩,⟨(R Z612 u75 75),(R u100 Z1799 100),(R u121 Z3036 121),(R Z612 u75 75)⟩,⟨Z936,(R u121 Z2106 121),Z3505,Z936⟩,⟨Z1187,(R Z2404 u15 15),Z3817,Z1187⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z1256 u17 17) u27 27),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3923⟩,⟨(R u1 Z414 1),Z1588,(R (R Z2830 u53 53) u56 56),(R u1 Z414 1)⟩,⟨(R u79 (R Z775 u75 75) 79),(R u37 Z1906 37),Z3246,(R u79 (R Z775 u75 75) 79)⟩,⟨Z1016,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3608,Z1016⟩⟩,⟨⟨(R u1 Z91 1),Z1338,(R (R Z2563 u58 58) u178 178),(R (R Z4048 u62 62) u126 126)⟩,⟨(R u78 Z486 78),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2907 120),(R u78 Z486 78)⟩,⟨(R u79 Z813 79),(R u37 Z1972 37),Z3321,(R u79 Z813 79)⟩,⟨(R u85 Z1060 85),(R u100 Z2267 100),Z3663,(R u85 Z1060 85)⟩⟩,⟨⟨(R Z163 u36 36),(R u91 Z1428 91),(R (R Z2616 u59 59) u179 179),Z4132⟩,⟨Z521,(R u100 Z1752 100),(R u121 Z2937 121),Z521⟩,⟨(R Z906 u17 17),(R u120 (R u100 Z2049 100) 120),Z3430,(R Z906 u17 17)⟩,⟨(R u21 Z1133 21),Z2366,Z3749,(R u21 Z1133 21)⟩⟩,⟨⟨Z286,Z1501,(R u100 Z2683 100),Z286⟩,⟨Z617,(R u100 Z1846 100),(R u121 (R u91 Z3040 91) 121),Z617⟩,⟨(R (R Z962 u17 17) u27 27),Z2135,Z3521,(R (R Z962 u17 17) u27 27)⟩,⟨(R Z1206 u56 56),Z2411,Z3823,(R Z1206 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u121 (R u91 Z1274 91) 121),Z2483,Z3932⟩,⟨(R u65 Z450 65),(R u79 Z1595 79),(R u120 Z2840 120),(R u65 Z450 65)⟩,⟨Z796,(R u37 Z1911 37),Z3260,Z796⟩,⟨Z1021,Z2217,Z3632,Z1021⟩⟩,⟨⟨(R u1 Z103 1),(R u91 Z1372 91),Z2588,Z4070⟩,⟨(R u78 Z492 78),(R Z1654 u94 94),(R u120 Z2911 120),(R u78 Z492 78)⟩,⟨(R u78 Z817 78),(R u101 Z1996 101),Z3326,(R u78 Z817 78)⟩,⟨(R u21 Z1078 21),(R u37 Z2290 37),Z3670,(R u21 Z1078 21)⟩⟩,⟨⟨(R u100 Z176 100),Z1437,Z2642,Z4140⟩,⟨Z566,Z1765,(R u121 Z2941 121),Z566⟩,⟨Z923,(R u120 (R u100 Z2054 100) 120),Z3488,Z923⟩,⟨(R u85 Z1156 85),Z2382,Z3756,(R u85 Z1156 85)⟩⟩,⟨⟨(R u79 Z334 79),Z1553,(R u120 (R u100 Z2692 100) 120),(R u79 Z334 79)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u100 Z1867 100),(R (R Z3129 u53 53) u62 62),(R u79 (R u78 Z647 78) 79)⟩,⟨Z972,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3545,Z972⟩,⟨(R u120 Z1218 120),(R u79 Z2415 79),Z3866,(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2487,Z4019⟩,⟨Z463,(R u79 Z1599 79),(R Z2858 u117 117),Z463⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1937 101),(R u120 Z3298 120),(R u79 (R u78 Z805 78) 79)⟩,⟨Z1027,(R Z2221 u75 75),Z3639,Z1027⟩⟩,⟨⟨(R u65 Z126 65),(R u91 (R Z1391 u75 75) 91),Z2593,Z4078⟩,⟨(R u78 Z498 78),(R Z1658 u94 94),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),(R u78 Z498 78)⟩,⟨Z883,Z2011,Z3357,Z883⟩,⟨(R Z1102 u150 150),Z2329,Z3692,(R Z1102 u150 150)⟩⟩,⟨⟨(R u100 Z182 100),(R u21 Z1456 21),(R u60 Z2649 60),(R (R Z4152 u62 62) u126 126)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R Z1788 u33 33) u36 36),(R u121 Z2945 121),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z927,(R u121 Z2093 121),Z3498,Z927⟩,⟨(R u85 Z1168 85),Z2388,Z3774,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z375 u136 136),(R (R Z1579 u15 15) u27 27),(R u120 Z2791 120),(R Z375 u136 136)⟩,⟨(R u78 Z706 78),(R u37 Z1873 37),Z3211,(R u78 Z706 78)⟩,⟨Z989,Z2164,Z3555,Z989⟩,⟨(R u120 Z1224 120),(R u79 Z2421 79),Z3895,(R u120 Z1224 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1235,Z2435,Z3909⟩,⟨Z405,(R u91 (R u79 Z1585 79) 91),Z2823,Z405⟩,⟨(R u79 (R Z771 u75 75) 79),(R u101 Z1895 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u79 (R Z771 u75 75) 79)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2169,Z3602,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨Z87,(R Z1335 u94 94),Z2541,Z4035⟩,⟨Z479,Z1620,(R u120 Z2893 120),Z479⟩,⟨(R u79 Z810 79),(R u37 Z1961 37),Z3317,(R u79 Z810 79)⟩,⟨(R u21 Z1046 21),(R u100 Z2258 100),Z3649,(R u21 Z1046 21)⟩⟩,⟨⟨Z152,(R u91 Z1423 91),Z2610,Z4124⟩,⟨(R u78 Z504 78),(R (R Z1735 u33 33) u36 36),(R u121 Z2934 121),(R u78 Z504 78)⟩,⟨Z899,(R u100 Z2044 100),Z3424,Z899⟩,⟨(R u85 Z1112 85),Z2356,Z3745,(R u85 Z1112 85)⟩⟩,⟨⟨(R u100 Z187 100),(R u85 Z1490 85),(R u100 Z2676 100),(R u100 Z187 100)⟩,⟨(R Z613 u75 75),(R u100 Z1800 100),(R u121 Z3037 121),(R Z613 u75 75)⟩,⟨Z943,(R u121 Z2109 121),Z3506,Z943⟩,⟨Z1193,(R Z2406 u15 15),Z3818,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 (R u91 Z1265 91) 121),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3925⟩,⟨(R u1 Z420 1),(R u79 Z1589 79),(R u120 Z2837 120),(R u1 Z420 1)⟩,⟨Z777,(R u37 Z1907 37),Z3257,Z777⟩,⟨Z1017,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3610,Z1017⟩⟩,⟨⟨(R u1 Z92 1),(R Z1339 u94 94),(R (R Z2565 u58 58) u178 178),Z4049⟩,⟨Z488,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2908 120),Z488⟩,⟨(R u78 Z814 78),(R u101 Z1985 101),Z3322,(R u78 Z814 78)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2272 u124 124),Z3665,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R Z164 u36 36),Z1431,(R (R Z2618 u59 59) u179 179),Z4133⟩,⟨(R (R Z533 u15 15) u27 27),(R u100 Z1753 100),(R u121 Z2938 121),(R (R Z533 u15 15) u27 27)⟩,⟨(R Z908 u17 17),(R u100 Z2050 100),Z3443,(R Z908 u17 17)⟩,⟨(R u21 Z1140 21),(R u78 Z2368 78),Z3750,(R u21 Z1140 21)⟩⟩,⟨⟨(R u78 Z287 78),Z1511,(R u120 (R u100 Z2685 100) 120),(R u78 Z287 78)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u100 Z1853 100),(R u121 (R u91 Z3041 91) 121),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u91 Z967 91),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3522,(R u91 Z967 91)⟩,⟨Z1213,(R u79 Z2412 79),Z3824,Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 (R u91 Z1277 91) 121),Z2484,Z3933⟩,⟨(R Z455 u75 75),(R u91 (R u79 Z1596 79) 91),(R u120 Z2841 120),(R Z455 u75 75)⟩,⟨Z797,(R u37 Z1913 37),Z3261,Z797⟩,⟨Z1022,(R Z2218 u75 75),Z3633,Z1022⟩⟩,⟨⟨(R u1 Z104 1),(R u91 (R Z1388 u75 75) 91),Z2589,Z4071⟩,⟨Z495,(R Z1655 u94 94),(R u57 Z2923 57),Z495⟩,⟨(R u78 Z818 78),(R u101 Z1997 101),Z3327,(R u78 Z818 78)⟩,⟨(R u21 Z1080 21),(R u101 Z2310 101),Z3689,(R u21 Z1080 21)⟩⟩,⟨⟨(R u100 Z177 100),(R Z1446 u124 124),Z2644,Z4141⟩,⟨Z567,Z1782,(R u121 Z2942 121),Z567⟩,⟨Z924,(R u100 Z2055 100),Z3491,Z924⟩,⟨(R u85 Z1157 85),Z2383,Z3757,(R u85 Z1157 85)⟩⟩,⟨⟨(R u79 Z335 79),Z1557,Z2753,(R u79 Z335 79)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u100 Z1868 100),(R u121 Z3143 121),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u91 Z980 91),Z2144,Z3546,(R u91 Z980 91)⟩,⟨Z1219,Z2416,Z3868,Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2488,Z4025⟩,⟨Z469,Z1606,(R u120 Z2887 120),Z469⟩,⟨(R u79 (R u78 Z806 78) 79),Z1957,(R u120 Z3299 120),(R u79 (R u78 Z806 78) 79)⟩,⟨Z1039,(R Z2222 u75 75),Z3641,Z1039⟩⟩,⟨⟨(R u65 Z130 65),(R u91 (R Z1392 u75 75) 91),Z2594,Z4115⟩,⟨Z499,Z1712,(R u121 Z2930 121),Z499⟩,⟨Z894,Z2020,Z3359,Z894⟩,⟨(R u85 Z1103 85),Z2330,Z3694,(R u85 Z1103 85)⟩⟩,⟨⟨(R u100 Z183 100),(R u21 Z1458 21),Z2651,Z4153⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u100 Z1796 100),(R u121 Z2980 121),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z929,(R u121 Z2096 121),Z3500,Z929⟩,⟨(R u85 Z1170 85),Z2390,Z3810,(R u85 Z1170 85)⟩⟩,⟨⟨Z380,(R u91 Z1580 91),(R u120 Z2792 120),Z380⟩,⟨(R u78 Z712 78),(R u37 Z1875 37),Z3225,(R u78 Z712 78)⟩,⟨Z990,Z2165,Z3557,Z990⟩,⟨Z1225,(R u79 Z2424 79),Z3901,Z1225⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u57 Z1242 57),Z2437,(R (R Z3916 u62 62) u126 126)⟩,⟨Z406,(R u91 Z1586 91),Z2824,Z406⟩,⟨(R u79 (R Z773 u75 75) 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u79 (R Z773 u75 75) 79)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2170,Z3603,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨Z88,(R Z1336 u94 94),Z2557,Z4041⟩,⟨(R Z480 u14 14),(R (R Z1627 u28 28) u160 160),(R u120 Z2894 120),(R Z480 u14 14)⟩,⟨(R u79 Z811 79),(R u37 Z1969 37),Z3318,(R u79 Z811 79)⟩,⟨(R u21 Z1050 21),(R u100 Z2260 100),Z3651,(R u21 Z1050 21)⟩⟩,⟨⟨Z155,(R u91 Z1425 91),Z2613,Z4126⟩,⟨Z505,(R u100 Z1749 100),(R u121 Z2935 121),Z505⟩,⟨Z900,(R u120 Z2047 120),Z3427,Z900⟩,⟨(R u21 Z1130 21),(R u78 Z2359 78),Z3746,(R u21 Z1130 21)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u85 Z1493 85),(R u120 (R u100 Z2679 100) 120),(R (R Z272 u5 5) u14 14)⟩,⟨(R Z614 u75 75),(R u100 Z1801 100),(R u121 (R u91 Z3038 91) 121),(R Z614 u75 75)⟩,⟨Z946,(R Z2112 u97 97),Z3517,Z946⟩,⟨Z1194,(R Z2408 u15 15),Z3820,Z1194⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1268 121),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3929⟩,⟨(R (R Z429 u41 41) u137 137),(R u91 (R u79 Z1591 79) 91),(R u120 Z2838 120),(R (R Z429 u41 41) u137 137)⟩,⟨Z794,(R u37 Z1908 37),Z3258,Z794⟩,⟨Z1018,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3612,Z1018⟩⟩,⟨⟨(R u1 Z99 1),(R Z1340 u94 94),(R (R Z2567 u58 58) u178 178),Z4068⟩,⟨Z489,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2909 120),Z489⟩,⟨(R u78 Z815 78),(R u101 Z1986 101),Z3323,(R u78 Z815 78)⟩,⟨Z1076,(R u37 Z2278 37),Z3666,Z1076⟩⟩,⟨⟨(R u100 Z174 100),Z1432,Z2639,Z4134⟩,⟨(R (R Z538 u15 15) u27 27),(R u100 Z1754 100),(R u121 Z2939 121),(R (R Z538 u15 15) u27 27)⟩,⟨Z920,(R u120 Z2051 120),Z3449,Z920⟩,⟨(R u21 Z1142 21),(R u78 Z2370 78),Z3752,(R u21 Z1142 21)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z1524 u14 14) u62 62),(R u120 Z2686 120),(R u78 Z288 78)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u100 Z1865 100),(R u57 Z3117 57),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R u91 Z970 91),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3524,(R u91 Z970 91)⟩,⟨(R u120 Z1215 120),Z2413,Z3825,(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1288,Z2485,(R (R Z3938 u62 62) u126 126)⟩,⟨Z459,(R u91 Z1597 91),Z2849,Z459⟩,⟨(R (R Z801 u14 14) u15 15),(R u37 Z1914 37),Z3262,(R (R Z801 u14 14) u15 15)⟩,⟨Z1023,(R Z2219 u75 75),Z3635,Z1023⟩⟩,⟨⟨(R u65 Z117 65),(R u91 Z1389 91),Z2590,Z4072⟩,⟨(R u78 Z496 78),(R Z1656 u94 94),(R u57 Z2925 57),(R u78 Z496 78)⟩,⟨(R u78 Z819 78),(R u101 Z2000 101),Z3328,(R u78 Z819 78)⟩,⟨(R u21 Z1081 21),(R u101 Z2320 101),Z3690,(R u21 Z1081 21)⟩⟩,⟨⟨(R u100 Z180 100),(R u21 Z1449 21),Z2645,(R (R Z4146 u62 62) u126 126)⟩,⟨Z570,Z1785,(R u121 Z2943 121),Z570⟩,⟨Z925,(R u120 (R u100 Z2056 100) 120),Z3495,Z925⟩,⟨(R u85 Z1166 85),Z2385,Z3765,(R u85 Z1166 85)⟩⟩,⟨⟨(R u79 Z346 79),Z1562,(R (R (R Z2774 u53 53) u56 56) u62 62),(R u79 Z346 79)⟩,⟨(R u79 Z660 79),(R u100 Z1869 100),(R u121 Z3144 121),(R u79 Z660 79)⟩,⟨(R u91 Z982 91),Z2147,Z3551,(R u91 Z982 91)⟩,⟨(R u120 Z1221 120),(R u79 Z2417 79),Z3870,(R u120 Z1221 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z2490 57),Z4026⟩,⟨Z473,Z1608,(R u120 Z2889 120),Z473⟩,⟨(R u79 (R u78 Z807 78) 79),Z1958,Z3300,(R u79 (R u78 Z807 78) 79)⟩,⟨Z1040,Z2250,Z3642,Z1040⟩⟩,⟨⟨(R Z139 u75 75),(R u91 (R Z1393 u75 75) 91),Z2600,Z4117⟩,⟨Z501,Z1729,(R u121 Z2931 121),Z501⟩,⟨Z896,(R (R Z2034 u36 36) u56 56),Z3372,Z896⟩,⟨(R u85 Z1106 85),Z2340,Z3696,(R u85 Z1106 85)⟩⟩,⟨⟨Z184,(R u21 Z1461 21),(R u60 Z2656 60),(R (R Z4167 u62 62) u126 126)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u100 Z1797 100),(R u121 Z2981 121),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R Z930 u81 81),(R u121 Z2100 121),Z3501,(R Z930 u81 81)⟩,⟨(R u85 Z1171 85),Z2394,Z3811,(R u85 Z1171 85)⟩⟩,⟨⟨Z401,(R u79 Z1582 79),(R u120 Z2795 120),Z401⟩,⟨(R (R u78 Z720 78) u94 94),(R u37 Z1879 37),Z3227,(R (R u78 Z720 78) u94 94)⟩,⟨Z995,Z2166,Z3560,Z995⟩,⟨(R u120 Z1226 120),(R u79 Z2426 79),Z3903,(R u120 Z1226 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
