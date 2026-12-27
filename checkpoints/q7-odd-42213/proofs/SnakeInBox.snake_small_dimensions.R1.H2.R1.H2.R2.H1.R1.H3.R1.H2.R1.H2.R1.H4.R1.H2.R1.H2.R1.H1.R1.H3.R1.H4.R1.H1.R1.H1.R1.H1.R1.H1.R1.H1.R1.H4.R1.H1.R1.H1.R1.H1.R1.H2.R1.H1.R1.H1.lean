import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2756143 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 123157382692916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104447385737) (lf 15906611405) (lf 139104060407996)) (node (node (lf 112709673787525) (lf 1925220) (lf 112709673787525) (lf 112709673787525)) (lf 106114751783081) (lf 999917328870719638) (lf 3522857)) (node (lf 1677910035) (lf 68723570860085) (lf 123709622460577) (lf 3318163)) (node (lf 4228079639) (lf 106115624206496) (lf 17114718439) (lf 85772107743256))) (node (node (node (lf 11074084997) (lf 15772155968) (lf 11074084997) (lf 11074084997)) (lf 128655344124076) (lf 16040845519) (lf 3227907)) (node (node (lf 10035389073414974177288) (lf 17047683198) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 3959857203) (lf 14967070875) (lf 3522869)) (node (lf 13745439023113) (lf 139100906021045) (lf 61029808365639) (lf 3424615)) (node (lf 864779649611399312) (lf 55531042086981) (lf 1071986469257216176) (lf 139648178307096))) (node (node (node (lf 11208351879) (lf 2031683) (lf 11208351879) (lf 11208351879)) (lf 15906349229) (lf 1008921229322190992) (lf 3326221)) (node (lf 7748434236364146507923) (lf 11363464594523139899412) (lf 68725718491165) (lf 3457353)) (node (lf 972865490711117960) (lf 1564735) (lf 57731273498665) (lf 3506547)) (node (lf 95119098552453) (lf 1035941177349128326) (lf 137454121795762) (lf 11274616867))) (node (node (node (lf 84122371432583) (lf 14362116182) (lf 84122371432583) (lf 84122371432583)) (lf 12819226791) (lf 12544200348022960848916) (lf 3440925)) (node (lf 46732801122309) (lf 4228358203) (lf 123710025162959) (lf 3391829)) (node (lf 33537050976269) (lf 1581121) (lf 1941613) (lf 3473791)) (node (lf 11745419399) (lf 1794255) (lf 17114816699) (lf 13087604776)))) (node (node (node (node (lf 1204359) (lf 15772057652) (lf 1204359) (lf 1204359)) (lf 1044928033423917192) (lf 7449747535) (lf 210015244632126)) (node (node (lf 95118293049477) (lf 15435915366) (lf 95118293049477) (lf 95118293049477)) (lf 11879702673) (lf 136904298930329) (lf 3260715)) (node (lf 47830433718279) (lf 68723839311925) (lf 1013431976714698912) (lf 3473761)) (node (lf 157234323734542) (lf 680003) (lf 17114718383) (lf 105563317338136))) (node (node (node (lf 1006706695) (lf 688195) (lf 1006706695) (lf 1006706695)) (lf 3288702989) (lf 6510223439) (lf 3326211)) (node (lf 7674638247921714299016) (lf 1482931) (lf 68725987057755) (lf 3350935)) (node (lf 1261021641035644936) (lf 139101174472885) (lf 13208337187768711561254) (lf 3178861)) (node (lf 417827) (lf 5839118407) (lf 1007715) (lf 105563585773596))) (node (node (node (lf 13356032135) (lf 17046683715) (lf 13356032135) (lf 13356032135)) (lf 3288719399) (lf 5704933395) (lf 3178773)) (node (lf 46730922074131) (lf 103366241173652) (lf 123709890977949) (lf 3195211)) (node (lf 50029725442067) (lf 69823350956079) (lf 15638257833) (lf 3219847)) (node (lf 1368103) (lf 7047094281) (lf 16712007896) (lf 688163))) (node (node (node (lf 92918464454789) (lf 16644751446) (lf 92918464454789) (lf 92918464454789)) (lf 16040583343) (lf 188022327492630) (lf 3440927)) (node (lf 86321931657363) (lf 94905178124558541550665754) (lf 140202699579599) (lf 3539285)) (node (lf 103914654638235) (lf 175926223028284) (lf 13429788191944845393964) (lf 9663963152)) (node (lf 1384489) (lf 1053962173398220994) (lf 68726792364093) (lf 11275108392)))) (node (node (node (node (lf 1089541) (lf 12885450816) (lf 1089541) (lf 1089541)) (lf 483373) (lf 7449731087) (lf 140204511707358)) (node (node (lf 3154255887) (lf 139653412798566) (lf 3154255887) (lf 3154255887)) (lf 12953460909) (lf 136354476007576) (lf 3178801)) (node (lf 118207768879251) (lf 68723570810925) (lf 6913040483) (lf 3375461)) (node (lf 123705863938201) (lf 1728707) (lf 16040960233) (lf 117657945423896))) (node (node (node (lf 4764917767) (lf 15033172035) (lf 4764917767) (lf 4764917767)) (lf 7315234829) (lf 6510223377) (lf 3514795)) (node (lf 1543675923) (lf 1466515) (lf 53332555767885) (lf 3473729)) (node (lf 119307817394327) (lf 103915996946589) (lf 128108608413863) (lf 3211631)) (node (lf 55528357437477) (lf 6912794631) (lf 811059) (lf 123155772080156))) (node (node (node (lf 2751537159) (lf 819284) (lf 2751537159) (lf 2751537159)) (lf 7449468967) (lf 14430134419) (lf 3424537)) (node (lf 29139004497941) (lf 12819259559) (lf 139103322218653) (lf 3342667)) (node (lf 120409073885339) (lf 12953575611) (lf 893035) (lf 3441021)) (node (lf 56628003266567) (lf 1477237857751433224) (lf 8389615707) (lf 15435874339))) (node (node (node (lf 756683911430455428) (lf 126458870415456) (lf 756683911430455428) (lf 756683911430455428)) (lf 35737416622121) (lf 119311441748119) (lf 3211559)) (node (lf 99516339658901) (lf 16845873339) (lf 193520556802128) (lf 3473751)) (node (lf 121506840682637) (lf 106115691421873) (lf 1135037413930401964) (lf 9664364560)) (node (lf 89464347790445215167578120) (lf 7315529805) (lf 14020088513050138345532) (lf 16644374568)))) (node (node (node (node (lf 2483200005) (lf 123158187999296) (lf 2483200005) (lf 2483200005)) (lf 1532077) (lf 14027448463) (lf 1148555359906676926)) (node (node (lf 113261375774854) (lf 16913358972) (lf 113261375774854) (lf 113261375774854)) (lf 11879653521) (lf 14967087323) (lf 3391797)) (node (lf 14429642899) (lf 106115557187765) (lf 13134568226422340206628) (lf 3506533)) (node (lf 106113677861009) (lf 6778626117) (lf 15906709713) (lf 10201423896))) (node (node (node (lf 10134560903) (lf 15435874371) (lf 10134560903) (lf 10134560903)) (lf 12684992677) (lf 15101206733) (lf 3383707)) (node (lf 14161191059) (lf 33538661720085) (lf 68725987057693) (lf 3342663)) (node (lf 7969714099905612644488) (lf 7084401006900703232156) (lf 1071984270166769830) (lf 3342703)) (node (lf 55528894341157) (lf 127008023109831) (lf 2056403) (lf 15771861020))) (node (node (node (lf 1677860873) (lf 2031700) (lf 1677860873) (lf 1677860873)) (lf 91277957943850287122137102) (lf 1531274456545771588) (lf 3244315)) (node (lf 46732801155093) (lf 12752142486) (lf 1135028616763637916) (lf 3178833)) (node (lf 119859250954395) (lf 140200686117039) (lf 1941739) (lf 3359103)) (node (lf 96218610196615) (lf 1679555) (lf 17114833147) (lf 17046683683))) (node (node (node (lf 9887797121270329483268) (lf 138553498501216) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26941055115281) (lf 999917878962176198) (lf 3408169)) (node (lf 810733705035423890) (lf 1548349) (lf 123710025212065) (lf 3391835)) (node (lf 8117414157133615939724) (lf 869299194305052832) (lf 61029808201775) (lf 126453501706256)) (node (lf 128104447402149) (lf 7315496973) (lf 139105000063196) (lf 12080144436))))) (node (node (node (node (node (lf 1106053) (lf 12080414772) (lf 1106053) (lf 1106053)) (lf 792726454291169416) (lf 8707854109071898083468) (lf 2089087)) (node (node (lf 95118293082253) (lf 2031716) (lf 95118293082253) (lf 95118293082253)) (lf 11879702697) (lf 136904298930391) (lf 3162411)) (node (lf 47830433718291) (lf 68723570860061) (lf 1013431976714764496) (lf 3375457)) (node (lf 1288063580033433614) (lf 106115489988768) (lf 16040911055) (lf 10200834072))) (node (node (node (lf 11074117765) (lf 16644571200) (lf 11074117765) (lf 11074117765)) (lf 1417261) (lf 14966972559) (lf 3252619)) (node (node (lf 10035389090457605750792) (lf 139654889193596) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 3557187603) (lf 9224371956933029675162) (lf 3359035)) (node (lf 1261021641035644936) (lf 139100906021021) (lf 13208364209916567371846) (lf 3457383)) (node (lf 1008894837687255184) (lf 55531042021381) (lf 130857723101360) (lf 10469269532))) (node (node (node (lf 13355835527) (lf 2031811) (lf 13355835527) (lf 13355835527)) (lf 15906218125) (lf 1728595) (lf 3211535)) (node (lf 1220629) (lf 1387141674136010772) (lf 105181121531399715726917660) (lf 3490121)) (node (lf 1946378259) (lf 4362592315) (lf 7047274537) (lf 3252619)) (node (lf 99517145063557) (lf 5436399685) (lf 16712007896) (lf 12080021539))) (node (node (node (lf 92918464454791) (lf 126458199326806) (lf 92918464454791) (lf 92918464454791)) (lf 11745419407) (lf 1531274456545656852) (lf 3490077)) (node (lf 83417800140907063963435012) (lf 4094124059) (lf 140202833862871) (lf 3424597)) (node (lf 10478164980977407000588) (lf 35738356260913) (lf 68726792429645) (lf 3506559)) (node (lf 15503581351) (lf 1925327) (lf 9372081034554964132026) (lf 11274977320)))) (node (node (node (node (lf 1597575) (lf 16644472884) (lf 1597575) (lf 1597575)) (lf 1044931881915957384) (lf 5436465167) (lf 1720444884832075838)) (node (node (lf 112710479093893) (lf 15772467302) (lf 112710479093893) (lf 112710479093893)) (lf 106114751766697) (lf 136354476007638) (lf 3309867)) (node (lf 5838659603) (lf 68723839311917) (lf 1013431976446263456) (lf 3490145)) (node (lf 157234323701774) (lf 811075) (lf 140203773452495) (lf 10201096216))) (node (node (node (lf 4764803079) (lf 1597524) (lf 4764803079) (lf 4764803079)) (lf 7315267629) (lf 5436465169) (lf 3350935)) (node (lf 7674638256168252850316) (lf 12550840499) (lf 68725718605909) (lf 3375425)) (node (lf 153933305790472) (lf 106115557073053) (lf 13208364209916567142438) (lf 3244397)) (node (lf 811043) (lf 6912860231) (lf 1007699) (lf 13087506460))) (node (node (node (lf 1122313) (lf 17047249022) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 6107619411) (lf 3277077)) (node (lf 29139004465171) (lf 99517749035156) (lf 139103053766813) (lf 3244363)) (node (lf 10404369013426366930962) (lf 8523358271) (lf 136904835915945) (lf 3375485)) (node (lf 25841275035655) (lf 1477237857751449668) (lf 16712007896) (lf 14362001443))) (node (node (node (lf 92919001325701) (lf 138552827412566) (lf 92919001325701) (lf 92919001325701)) (lf 16040452239) (lf 1540278906820018198) (lf 3522847)) (node (lf 99516071190675) (lf 12819341499) (lf 1008928926708973774) (lf 3359063)) (node (lf 121506840682651) (lf 1441187619047702576) (lf 16980484301) (lf 92368640737296)) (node (lf 26940786663461) (lf 1679437) (lf 1711436586065690716) (lf 126455112319016)))) (node (node (node (node (lf 4630585349) (lf 13087801408) (lf 4630585349) (lf 4630585349)) (lf 483375) (lf 12322920481182758518798) (lf 140204511707326)) (node (node (lf 5301739535) (lf 2031723) (lf 5301739535) (lf 5301739535)) (lf 11879686289) (lf 1794139) (lf 3211569)) (node (lf 10268893319) (lf 68723570810909) (lf 128658297348290) (lf 3391845)) (node (lf 106113677893777) (lf 1859779) (lf 16040960177) (lf 123155503644696))) (node (node (node (lf 4765048839) (lf 15033983072) (lf 4765048839) (lf 4765048839)) (lf 11879686309) (lf 12396644407632502292496) (lf 3522821)) (node (lf 1812127763) (lf 12550824083) (lf 68725987057749) (lf 3506497)) (node (lf 119307817394325) (lf 139100905971885) (lf 1071984270166999238) (lf 3244399)) (node (lf 29139809902597) (lf 56630687948871) (lf 679987) (lf 10469802012))) (node (node (node (lf 22541666164741) (lf 15435874388) (lf 22541666164741) (lf 22541666164741)) (lf 4228243471) (lf 14698569875) (lf 3473689)) (node (lf 46731190542357) (lf 12819259543) (lf 139103053652125) (lf 3391821)) (node (lf 120409073868947) (lf 140200686117051) (lf 909419) (lf 3473789)) (node (lf 10846892702916925472774) (lf 647245) (lf 8389615675) (lf 1925155))) (node (node (node (lf 15944059559941) (lf 15033262176) (lf 15944059559941) (lf 15944059559941)) (lf 26941189333009) (lf 122610110881943) (lf 3227943)) (node (lf 99516071190661) (lf 12819325083) (lf 23623114844) (lf 3490135)) (node (lf 6936696433977169445004) (lf 106115691421857) (lf 1957999) (lf 117657408552976)) (node (lf 10920940888539839889416) (lf 6241755205) (lf 1711436585126035516) (lf 138549740404776)))) (node (node (node (node (lf 78582687194285503361908741) (lf 12885721152) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1925293) (lf 14966972615) (lf 3162371)) (node (node (lf 1187857) (lf 17046683755) (lf 1187857) (lf 1187857)) (lf 12953460881) (lf 14832853147) (lf 3424565)) (node (lf 14429642887) (lf 106115557187741) (lf 13134550210374361710628) (lf 3539301)) (node (lf 123705863905425) (lf 6778691653) (lf 15906513073) (lf 15771828248))) (node (node (node (lf 11208302727) (lf 15436636262) (lf 11208302727) (lf 11208302727)) (lf 11611185293) (lf 123709085556881) (lf 3178761)) (node (lf 10403111059) (lf 1387141674136125476) (lf 68725718556749) (lf 3375433)) (node (lf 972865490711134356) (lf 9298023808194401697964) (lf 1071983720075411622) (lf 3482023)) (node (lf 55528894275589) (lf 118211393151111) (lf 2056371) (lf 16644276252))) (node (node (node (lf 2751602697) (lf 16912449620) (lf 2751602697) (lf 2751602697)) (lf 11879702695) (lf 12544200348022960848916) (lf 3277083)) (node (lf 29139004465157) (lf 11946737814) (lf 1135030266232406172) (lf 3211601)) (node (lf 119859250946194) (lf 17114325179) (lf 1958123) (lf 3383707)) (node (lf 127005338443943) (lf 1794253) (lf 16980599003) (lf 98967321215016))) (node (node (node (lf 9887797121271134814221) (lf 139653010145376) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 35737416572945) (lf 999917878962176150) (lf 3424553)) (node (lf 810733704834072708) (lf 35738222026805) (lf 123710025179297) (lf 3178845)) (node (lf 8117414155484147122316) (lf 106115624304816) (lf 69826438094895) (lf 15771762704)) (node (lf 128104984289447) (lf 100344827939109294114897932) (lf 139105000063164) (lf 13087703092))))) (node (node (node (node (node (lf 1204357) (lf 126455917625396) (lf 1204357) (lf 1204357)) (lf 1044931881915957412) (lf 1695823) (lf 210015244730478)) (node (node (lf 112710479126669) (lf 16912449636) (lf 112710479126669) (lf 112710479126669)) (lf 106114751783057) (lf 123709622509721) (lf 3195179)) (node (lf 1677910023) (lf 35738221977645) (lf 8302034753247350751392) (lf 3408225)) (node (lf 157231907782670) (lf 565315) (lf 16040911023) (lf 92369177608216))) (node (node (node (lf 11074183301) (lf 138551351017536) (lf 11074183301) (lf 11074183301)) (lf 3288703013) (lf 16040714383) (lf 3260675)) (node (lf 6493974569610265067656) (lf 3959840787) (lf 1810525) (lf 3178813)) (node (lf 1261021641035644936) (lf 106115557138605) (lf 13208364209916567371814) (lf 3506535)) (node (lf 303139) (lf 13222035588) (lf 130857454665904) (lf 92369446043676))) (node (node (node (lf 11208417415) (lf 16912449603) (lf 11208417415) (lf 11208417415)) (lf 8707709976289488437388) (lf 5839167571) (lf 3457297)) (node (lf 15944596496403) (lf 103915996881045) (lf 105181121517887267174711324) (lf 3539273)) (node (lf 3959660571) (lf 69823350956091) (lf 7047258153) (lf 3449251)) (node (lf 99517413499013) (lf 5436399625) (lf 2040040) (lf 12885426211))) (node (node (node (lf 92919001325703) (lf 14362173526) (lf 92919001325703) (lf 92919001325703)) (lf 16040452263) (lf 1761367) (lf 3522845)) (node (lf 83418980732527781374738436) (lf 4228341811) (lf 140202833862863) (lf 3473749)) (node (lf 10478164998020038606868) (lf 1441187619047702576) (lf 68726792429613) (lf 3539327)) (node (lf 15503515783) (lf 1794243) (lf 2072701) (lf 117659019165736)))) (node (node (node (node (lf 1597587) (lf 138550545711156) (lf 1597587) (lf 1597587)) (lf 1044931881915941000) (lf 7449731143) (lf 140204578824415)) (node (node (lf 112711552966797) (lf 16644882534) (lf 112711552966797) (lf 112711552966797)) (lf 11879686313) (lf 123159866687640) (lf 3326251)) (node (lf 5838659591) (lf 68723839311901) (lf 1013430876934635680) (lf 3514795)) (node (lf 88521223381137) (lf 1614019) (lf 140203773452463) (lf 13087473688))) (node (node (node (lf 1543626759) (lf 14362001475) (lf 1543626759) (lf 1543626759)) (lf 7315234853) (lf 6510223437) (lf 3416479)) (node (lf 7674638256168252850312) (lf 12148170899) (lf 51133398294557) (lf 3408193)) (node (lf 153933305774088) (lf 139101174472877) (lf 128108608643271) (lf 3309933)) (node (lf 1351717) (lf 6912925767) (lf 1007667) (lf 10469670940))) (node (node (node (lf 22541666164743) (lf 14362001492) (lf 22541666164743) (lf 22541666164743)) (lf 3288719375) (lf 5839151123) (lf 3375385)) (node (lf 46731190509587) (lf 846776247694688404) (lf 139103322218701) (lf 3260747)) (node (lf 102814874558611) (lf 8523341883) (lf 16712016041) (lf 3391869)) (node (lf 56628003282983) (lf 1477237857080344584) (lf 2056315) (lf 15033172003))) (node (node (node (lf 92919001391241) (lf 139652339056726) (lf 92919001391241) (lf 92919001391241)) (lf 8781505959783715618958) (lf 188022327394326) (lf 3178789)) (node (lf 99516339626131) (lf 12685107379) (lf 1843297) (lf 3408215)) (node (lf 121506840682645) (lf 175926223028272) (lf 16980484269) (lf 98965710602256)) (node (lf 22542605918217) (lf 5436448837) (lf 1711436586065690684) (lf 11275165736)))) (node (node (node (node (lf 1409392645) (lf 12885590080) (lf 1409392645) (lf 1409392645)) (lf 10994736881380318609442) (lf 14027448519) (lf 140204511576254)) (node (node (lf 5301985295) (lf 2031851) (lf 5301985295) (lf 5301985295)) (lf 106114751733905) (lf 6241869851) (lf 3227955)) (node (lf 118207768879239) (lf 95507501207548606221221916) (lf 59930162274341) (lf 3424613)) (node (lf 123705863938193) (lf 1613893) (lf 16040927441) (lf 10201366552))) (node (node (node (lf 79187223900077411688054791) (lf 819267) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 12685025453) (lf 15101206735) (lf 3547567)) (node (lf 3422740499) (lf 1482805) (lf 53332555767837) (lf 3522881)) (node (lf 119307280490633) (lf 139100905971869) (lf 1071984270166999206) (lf 3285391)) (node (lf 55528894308389) (lf 56630687883271) (lf 1666398938913718322) (lf 126454307012636))) (node (node (node (lf 1677795333) (lf 876628) (lf 1677795333) (lf 1677795333)) (lf 7449600047) (lf 981902380672499858) (lf 3490073)) (node (lf 29138736029701) (lf 12819161239) (lf 1008927827197264028) (lf 3490125)) (node (lf 102265051635858) (lf 12953575599) (lf 876643) (lf 3506557)) (node (lf 10847144907794593103878) (lf 12175328519692063703106) (lf 8523833435) (lf 2031651))) (node (node (node (lf 24740957921293) (lf 15772418144) (lf 24740957921293) (lf 24740957921293)) (lf 35737416622097) (lf 119311441649815) (lf 3309863)) (node (lf 99516339626117) (lf 16845889723) (lf 23623114832) (lf 3539287)) (node (lf 8117288054694580748428) (lf 106115691323553) (lf 69826438291535) (lf 123154966773776)) (node (lf 10920940892388331929608) (lf 7315497029) (lf 139105067180253) (lf 139649252048936)))) (node (node (node (node (lf 9463472261) (lf 126456722931776) (lf 9463472261) (lf 9463472261)) (lf 1532079) (lf 16040714439) (lf 3187075)) (node (node (lf 26939175854089) (lf 17047576702) (lf 26939175854089) (lf 26939175854089)) (lf 7084346957107568115856) (lf 14967070931) (lf 3473717)) (node (lf 963853893275631750) (lf 139101174472891) (lf 13134568226422339960868) (lf 3359079)) (node (lf 123708011454617) (lf 5704818693) (lf 130857723298000) (lf 16644243480))) (node (node (node (lf 13355786375) (lf 1597547) (lf 13355786375) (lf 13355786375)) (lf 15906218149) (lf 14027432081) (lf 3178765)) (node (lf 14161207443) (lf 1387141674136125460) (lf 51132995575837) (lf 3408201)) (node (lf 972861642219094152) (lf 9298023808194401632412) (lf 1908841) (lf 3359091)) (node (lf 88253503491431971867082756) (lf 127008023044231) (lf 1859763) (lf 138548935098396))) (node (node (node (lf 2751668233) (lf 17046683732) (lf 2751668233) (lf 2751668233)) (lf 12819243183) (lf 1531274456545771540) (lf 3326235)) (node (lf 46731190509573) (lf 12752044182) (lf 123710025195735) (lf 3244369)) (node (lf 1286173) (lf 17114325167) (lf 1925347) (lf 3408255)) (node (lf 11342766215) (lf 1925325) (lf 16980598971) (lf 105564391079976))) (node (node (node (lf 9887797121271134789636) (lf 15435874404) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11215841098488869093392) (lf 972895731106496662) (lf 3457321)) (node (lf 810733705035423876) (lf 68723839311931) (lf 123709890961569) (lf 3277149)) (node (lf 8117414157133615890572) (lf 106115624304800) (lf 13503516619794991923246) (lf 16644177936)) (node (lf 128104447402121) (lf 14832771277) (lf 139104999932092) (lf 12080283700))))) (node (node (node (node (node (lf 1597573) (lf 12080472116) (lf 1597573) (lf 1597573)) (lf 8560081976655523119240) (lf 5436465223) (lf 210015244730430)) (node (node (lf 112711552868493) (lf 17046683748) (lf 112711552868493) (lf 112711552868493)) (lf 12953460911) (lf 136903762043033) (lf 3244331)) (node (lf 5838675991) (lf 35738221977629) (lf 1013431976714764448) (lf 3440993)) (node (lf 157234323734550) (lf 581699) (lf 17114718415) (lf 98966247473176))) (node (node (node (lf 1105927) (lf 139650862661696) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 1712209) (lf 3293443)) (node (lf 7674566190327676371080) (lf 11289668610479358230546) (lf 53332555817045) (lf 3277117)) (node (lf 153933305790484) (lf 106115557138589) (lf 108202919607636519910162470) (lf 3539303)) (node (lf 319523) (lf 1630279) (lf 129757943038128) (lf 98966515908636))) (node (node (node (lf 13355901063) (lf 16913031292) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 6107603027) (lf 3522833)) (node (lf 29138736029715) (lf 103366241173668) (lf 139103322218715) (lf 3162443)) (node (lf 6107144219) (lf 4362592303) (lf 16712016103) (lf 3187075)) (node (lf 94569275629700) (lf 5436383241) (lf 2040024) (lf 1597475))) (node (node (node (lf 84122371432581) (lf 15772336214) (lf 84122371432581) (lf 84122371432581)) (lf 12819226767) (lf 188022327492678) (lf 3359007)) (node (lf 83418980840616371454885892) (lf 3959840795) (lf 140202699612375) (lf 3490133)) (node (lf 10478164998020038557708) (lf 1441187619047702576) (lf 13429720636300764741676) (lf 83572547584016)) (node (lf 1035923583082487942) (lf 1925339) (lf 68727732019293) (lf 123156577386536)))) (node (node (node (node (lf 106662426886276) (lf 139650057355316) (lf 106662426886276) (lf 106662426886276)) (lf 385069) (lf 5302181903) (lf 140204578693311)) (node (node (lf 1171471) (lf 138553901154406) (lf 1171471) (lf 1171471)) (lf 106114751766673) (lf 136354006220952) (lf 3440943)) (node (lf 10268893331) (lf 33538661785629) (lf 1859683) (lf 3539297)) (node (lf 106113677893785) (lf 1630403) (lf 9372022478413690945710) (lf 10201235480))) (node (node (node (lf 2617434119) (lf 14362894422) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 5436448785) (lf 3449251)) (node (lf 7674638256168252833928) (lf 1532083) (lf 68725718605853) (lf 3440961)) (node (lf 119307280507029) (lf 139101174472861) (lf 131407277777063) (lf 3342701)) (node (lf 29140078370853) (lf 5839052807) (lf 811091) (lf 117658213859356))) (node (node (node (lf 1677795335) (lf 15033172052) (lf 1677795335) (lf 1677795335)) (lf 7449485359) (lf 14698602707) (lf 3408153)) (node (lf 46732801122323) (lf 103366241058964) (lf 123709890863261) (lf 3293515)) (node (lf 120407060603027) (lf 8523341871) (lf 136355080093864) (lf 3416479)) (node (lf 56627600613383) (lf 1477237857751449608) (lf 8523849851) (lf 819235))) (node (node (node (lf 684626317392527492) (lf 15033204832) (lf 684626317392527492) (lf 684626317392527492)) (lf 1450033) (lf 122610110882003) (lf 3227941)) (node (lf 86321931657349) (lf 12685107355) (lf 193520556802128) (lf 3424599)) (node (lf 103914654638221) (lf 175926223011888) (lf 15906480301) (lf 13087408144)) (node (lf 10920940892388331929636) (lf 6241787981) (lf 1711436586065559612) (lf 15771959336)))) (node (node (node (node (lf 2483134469) (lf 117660629778496) (lf 2483134469) (lf 2483134469)) (lf 1433773) (lf 14966989007) (lf 140203706269886)) (node (node (lf 9961593105863934074886) (lf 16912449643) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12953460905) (lf 12765696388745191374874) (lf 3375413)) (node (lf 14429659287) (lf 95509714816837451367415836) (lf 13134568226422340206660) (lf 3457381)) (node (lf 123708011454621) (lf 5704884293) (lf 16040927409) (lf 126454038577176))) (node (node (node (lf 9597689991) (lf 1597540) (lf 9597689991) (lf 9597689991)) (lf 15906250925) (lf 123709085573265) (lf 3358983)) (node (lf 10134659219) (lf 29140480991253) (lf 68725987057741) (lf 3547567)) (node (lf 720660063086346376) (lf 139100905906333) (lf 1044962122311188646) (lf 3309935)) (node (lf 55528088969221) (lf 98531217821735768159698950) (lf 2056419) (lf 10469859356))) (node (node (node (lf 22541666230281) (lf 1925204) (lf 22541666230281) (lf 22541666230281)) (lf 7449468943) (lf 51132995510293) (lf 3522841)) (node (lf 46730922074117) (lf 12752142502) (lf 1135030266232520860) (lf 3359055)) (node (lf 119857237680274) (lf 17114341567) (lf 1007723) (lf 3539325)) (node (lf 11745435815) (lf 1695949) (lf 8523833403) (lf 16912449571))) (node (node (node (lf 42333143965709) (lf 16644833376) (lf 42333143965709) (lf 42333143965709)) (lf 35737416605737) (lf 122609976533143) (lf 3375401)) (node (lf 702645114753925252) (lf 9224227824150620029082) (lf 193520556802128) (lf 3359067)) (node (lf 8117414157133615939732) (lf 106115557105825) (lf 69826438291503) (lf 9664495632)) (node (lf 10920940892388331913224) (lf 7315628109) (lf 139105067180221) (lf 105565196386356)))) (node (node (node (node (lf 10000343173) (lf 12885778496) (lf 10000343173) (lf 10000343173)) (lf 1925295) (lf 13893165199) (lf 3195139)) (node (node (lf 44533509398541) (lf 16913465468) (lf 44533509398541) (lf 44533509398541)) (lf 1466419) (lf 16846151899) (lf 3506485)) (node (lf 1253401) (lf 103916399665309) (lf 1892455) (lf 3408231)) (node (lf 123708011454609) (lf 6778560517) (lf 130857723297968) (lf 138548666662936))) (node (node (node (lf 10134610055) (lf 1925315) (lf 10134610055) (lf 10134610055)) (lf 12684992653) (lf 15101206673) (lf 3244301)) (node (lf 12013756563) (lf 1387137825643986964) (lf 68725718556701) (lf 3424585)) (node (lf 972865490711134344) (lf 9298010295745849426076) (lf 7047274597) (lf 3391859)) (node (lf 99517413531813) (lf 963883583311200390) (lf 1728691) (lf 139648446742556))) (node (node (node (lf 79790579942186610048679940) (lf 123159664394326) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040468655) (lf 1531270608053633044) (lf 3391773)) (node (lf 46732801187861) (lf 104465551376534) (lf 140202833862875) (lf 3375445)) (node (lf 51129237069845) (lf 1144019871287689390) (lf 2056427) (lf 3441023)) (node (lf 15503532199) (lf 1695939) (lf 17114816731) (lf 11274838056))) (node (node (node (lf 86321394720901) (lf 876644) (lf 86321394720901) (lf 86321394720901)) (lf 11215908654132681342992) (lf 999917878962077846) (lf 3506473)) (node (lf 1237015) (lf 33539064504349) (lf 123709890896033) (lf 3293533)) (node (lf 1812127759) (lf 869299194305052832) (lf 13503584176538449985582) (lf 139647641436176)) (node (lf 128104984289445) (lf 15906513101) (lf 1139548160517701820) (lf 117659824472116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x119a452c3ad08cd 0x1d1438348a78766 0x22ae27988a98ca2 0x3d40e28331059d) (w 0x22be15482d8915b 0x22c607a81c3059d 0x11a2459c5cf0c0d 0xd6411048b5888a)) (q (w 0x16ac303435386a6 0x22e63a78712916f 0x193431c86eb08d9 0xaf245ec12b1177) (w 0x1d6c37548bf81b2 0x1d32461c6bb1183 0x231e38288c58e9e 0x232e27988c98bd6))) (q (q (w 0x14d2466c563096e 0x16e430848cf8b7a 0x5f4177815a91a3 0x230432648d382ea) (w 0x11a246bc46911ab 0x17642fc48d98b66 0x2376222845c91b7 0x1d2c46fc75b0eb1)) (q (w 0x23862e785ef0c0e 0xc1c471c0d10579 0x41c23648e58b66 0x23a6288852291cf) (w 0x17f232fc74f0cbd 0x1d6c36f48eb8bb2 0x119c22d88ed8dd6 0x1d3c35648ef888a)))) (q (q (q (w 0x23ce19488ea91e3 0x1d6447ac75b0e05 0x117a47cc4f511ef 0x1cf42da48fb91da) (w 0x1cec378473d8c72 0x16bc28d48fd8e46 0x24063a786e091ff 0x13c422d89038e0a)) (q (w 0x23d4375445b888a 0x1c2e386870a91eb 0x241e27a89058d66 0x1b8a484c8f10d31) (w 0x16ac302490b8e8a 0x243e48184f0921b 0x1aaa488c5d90bf5 0xa2c11049138eb6))) (q (q (w 0x245614b83828517 0x198a48bc5bb0bf5 0x1c0436746638c62 0x246610a83d50d16) (w 0x11f248dc1dd05b5 0xab4164491d8886 0x248614b837a923f 0x17f2491c1bf059d)) (q (w 0x1b8c23149258652 0x12d40b186610c5e 0x854315868c82c7 0x1a361ab82d88cc3) (w 0x146a493c1dd05b9 0xcd42fe49298b62 0x24b62ee82209257 0x24be3d680f10ff9))))) (q (q (q (q (w 0x882498c2a90591 0x1d3c34c49338466 0x210e421800e926b 0x134c49bc56b0c01) (w 0x1b9c386869e9273 0x24f622f82bf1277 0x24fe38b873b0dc9 0xb224a0c51b08be)) (q (w 0x75c16e4943866a 0x251e1ad8220928b 0x1182489c9130eb1 0x118a4a4c2c10b66) (w 0x1c34373494b921e 0x253e259879e929b 0x1c724a8c5610c01 0x255638889538eb6))) (q (q (w 0xb6a4abc5d50c0d 0x255429449598b7e 0x128e2ed84a292b7 0x117a4aec4cd0a05) (w 0x1a2c10a495f8b66 0x2586268892a8d17 0x11a24b1c2970701 0x18e43758759116e)) (q (w 0x259615489428eb3 0x259e089810f001d 0x259a4b4c2970415 0xcbc1c1484b9096) (w 0x1d143a84967831e 0x25b625c85ee92d7 0xde24b7c6ab06d1 0x1d324b8c26104b6)))) (q (q (q (w 0x25ce1b488f191e2 0x1a644bac74f0cf1 0x25e6077814092ef 0x25ee33d87450d5d) (w 0x1bba4bec5b30579 0x26063af897f8e8a 0x1afa4c1c34b06d9 0x261638386bf8e8a)) (q (w 0x262627a8987879e 0x1d9a4c5c5d90c21 0x1d0c310498d80b6 0x26460008687131f) (w 0x19ea4c9c3330441 0xc844c9467b8e8a 0x22ca4cac2c91327 0x263c36549978696))) (q (q (w 0x13ba4c7c3d50002 0x1d342f748c99192 0x231c2f749998c5a 0x14624cec4f71337) (w 0xaa4165499f8b52 0x1b843a786bc9343 0xc8c19b82209347 0x26960da851a8647)) (q (w 0x13d44d3c8f70c0d 0x18ac31449a98696 0x18f43a386c68c53 0x16bc28b462b87aa) (w 0x1b8438984590c7b 0x1c3437947138c5a 0x247e076891e8de7 0x8824d5c1b503dd)))))) (q (q (q (q (q (w 0x3d44b249ad855e 0x18e438184f2935f 0x111431cc4670dd6 0x176c2e049b18966) (w 0x12d406f845c9367 0x14c629885c4936b 0x13da4dbc5cf0bdd 0x151428d48c7918e)) (q (w 0xd441be49b9836a 0x13cc48283689377 0x26fe1cd881a937b 0x17ba4e0c44508cd) (w 0x24241b449c392e6 0x13ca4e3c2bd138b 0x8dc2ce499b9336 0x16742b889c98b4a))) (q (q (w 0x272e2f082208ae3 0x1744e6c1071179 0x1b0e38686c2939f 0x4b432bc6350cad) (w 0x274e1cd845893a3 0x1d424eac0d30f4d 0x16ac22e490b9216 0x18c43a886e70bde)) (q (w 0x18c634d869f0c5e 0x188631186210001 0x16cc31786e308b9 0x18c42f782bd0ea2) (w 0x18be327812c8c47 0x117434dc8ed08cd 0x25d437046e3888a 0xe6c2a2846303e6)))) (q (q (q (w 0xa6c0c983828ea3 0x98412d837a92eb 0x1106220859c93af 0x276602e88ab0259) (w 0x4aa4edc5450799 0x1744ed49dd80ae 0x277e1cd880293b7 0x278606c83090c45)) (q (w 0x17024f1c2a9058d 0x18d434049e585ea 0x279e0ed82208d03 0x85231ac6350d41) (w 0x261427b46a19322 0x18c631882bc9323 0xc2406c89e98b5a 0x1f743ed89e193c2))) (q (q (w 0x1a1e343821493d7 0xf524f6c05d0799 0xc6411046cb8d96 0xcc418f822093df) (w 0x27c641087a9063f 0x11644f9c5ab0bdd 0x27d631686e10e9a 0x27de27b89850795)) (q (w 0xcd449585bb0599 0x27ee025812c93f3 0x27f634c874f0c9d 0x19e24ffc8b90d79) (w 0x941644a019172 0x281611c82c89407 0x1b02503c0d9057d 0x282632986c18e76))))) (q (q (q (q (w 0x4b24eac0d913a9 0x268c22f4a099412 0x2836357836c9417 0x283e02e80590ed5) (w 0x284609688a909ed 0x193a509c5ad0c0d 0x12c422c4a159202 0x187430d8000942f)) (q (w 0x187639d867c8c37 0x41c093467d8ca6 0x286e25a84f29433 0x281a50ec0ff08d9) (w 0x157c4e54a1f8c6a 0x288650a81269397 0x285422e4a2388ba 0x6940d48a06944b))) (q (q (w 0x19463a28650940f 0xabc17b4a278d5e 0x28ae2ec86129453 0x28b609689fd057d) (w 0x4aa4cac2a91329 0x1741b78a2f944e 0x28ce02e812a9463 0x17aa056c0ad0ee1)) (q (w 0x4b251ac62d0e9a 0x15140f94a3781aa 0x20c0554a39836a 0x28f62d685ee9477) (w 0x18b434c874d057a 0x1a6602e88bc8c5b 0x1d3623688f509e9 0x1aea51fc05d1471)))) (q (q (q (w 0x12d43714a418eb6 0x1c6428e4a4381be 0x121c2e44a458e1a 0xc4c06f86308b93) (w 0x27164e282ba8c63 0x119a523c3131335 0xbbc19d4a4992fe 0x293613d836e9497)) (q (w 0x27ba527c8b708b1 0x8e419e49ef864a 0x294e05e845494a3 0xe6c2f9890b08b1) (w 0x18c625f863094ab 0x181a52bc75b0e21 0x16c428c4a598696 0x242c2f74a5b857e))) (q (q (w 0xc4c06f84bf11ba 0x16941ff859e94bb 0x98e131809887ff 0x157441f8a530b81) (w 0x11b241fc55f07ce 0x12fc46e4a53875a 0x171a530c0d314bf 0x8cc1634a638906)) (q (w 0x299611b85fb0b76 0xe02533c8d50249 0x12fc22e4a69850e 0x5140a3891894d7) (w 0x29be50a812494db 0x1712538c7450ebd 0x8641af4a738a8e 0xc08e4a75842e))))))) (q (q (q (q (q (q (w 0x268c1e84a77800a 0x29e6537845e9347 0x25ac38a4a7b81a6 0x7c634081f08e2b) (w 0xaa44b5ca0313c5 0x113c26e84789407 0x464228847c94fb 0x2a0647f845e94ff)) (q (w 0x4644214a838736 0xd5c2718614950b 0x120427d847c950f 0x22d4476845c9513) (w 0xca444c89ee9517 0xc6c1958220951b 0x2a3e14882208637 0x492548c2910705))) (q (q (w 0x26fc22f4a25944a 0x2a5647e846a9527 0x86415581c7058d 0x2a663a7871e952f) (w 0x2a6e023804905b5 0x278c05b80251085 0xf3254ec2a90592 0x15dc48c4a9f93fe)) (q (w 0x16bc2944aa18aea 0x2a962a385ca9547 0x2522553c8c30799 0x252606f8313097e) (w 0xe041c183550635 0x88418d89ba9553 0x26ee5548291050e 0x2a42555c28713dd)))) (q (q (q (w 0x242c2f84a91864a 0x1c3438c4aad88c2 0x2ac649f8516955f 0x17ea559c14702c9) (w 0x29c43904ab58ac2 0x1c8e39d872294e3 0x117a370ca990dc1 0x142a54cc44513be)) (q (w 0x13842854ab7886a 0x13242834ab9886a 0xe9c29d4abb89ba 0xb5a55fc573157b) (w 0x2b061ab86130a5e 0x2522522ca450dcd 0xb6a4a4c6e50d3a 0x1c5a561c1c901fe))) (q (q (w 0x7c09d4ac58e76 0xbac5284ac7827e 0xe02528c2cb0592 0x16ec1644ac984b6) (w 0x117c25280c30bfa 0x2ad428e4acb88b2 0xb3c16481ad0b76 0xd441aa8a8e956b)) (q (w 0xb02547c37d0706 0x26e438685b10d3e 0x1cec22c87170dce 0xe6c4a484bf01be) (w 0x78c16b46e7836a 0x2b361a882208e2f 0x11ea567c35705ad 0x295c3754ad189fa))))) (q (q (q (q (w 0xe6c235851b14af 0xb1a569c511075a 0x9744994ad5922e 0x2b5e01e85369267) (w 0xb2416782ab1265 0x16dc3094ad98706 0xd4c5344adb8a76 0x2b7e2c0861095bb)) (q (w 0x29b2314c6290001 0x1d60b2816700ea 0xb5a570c05b07a1 0xb6a564c3551592) (w 0xd544f74ae383ca 0x14aa572c3830702 0xbac1af4ae7875a 0x16242c081e695d3))) (q (q (w 0x2382575c61305ae 0xd744a348e18696 0x11640af8186928f 0x1d1436f866908be) (w 0x11a437586ef0eb6 0xb5a334c4450736 0xd7430986eb84ca 0x98416d46ef8bb2)) (q (w 0x884576c2a9115e 0x1492578c5dd15df 0x2bb457445258a22 0x28141654af3915e) (w 0x282e50583cc940b 0x2bd618684bf11c1 0xb7235ac6b70d69 0x251c4574af784b6)))) (q (q (q (w 0x2bee21f80ae95f3 0x2bf61d685110a51 0x2bfe52c898108d1 0x2bcc1644b018b9e) (w 0xd5c4574b038552 0xaa43778992960b 0x2c1e4e586128ddf 0x118a584caaf0ca9)) (q (w 0x2e42e04a6f94de 0x1954557851a9617 0x2abe53d81250b5e 0x1c7638e8a410799) (w 0x3da520cafd0736 0xb5a586c0090006 0x1d143904b0f808a 0x8841aa8a688e43))) (q (q (w 0x8823a2c32d063a 0x29aa534c32d063a 0x87419f4b1181be 0x97c515433f842e) (w 0x16ec309425f94d2 0xd5457b83809627 0x2a2e2228a8a95ef 0x1d7a58ac3ad1119)) (q (w 0x1adc3354a499492 0x291652284588cd7 0x185c30a85891395 0x2b945558a8e962f) (w 0x16ec2ac85fa9557 0xca41be82c915b2 0x2b961cd888495b3 0x2c66011823b038d)))))) (q (q (q (q (q (w 0x178a131c04104c5 0x156c2c745e38abe 0xf061c783c08b1f 0xefa1c9c3930a25) (w 0xe4422a43bf871e 0xe361c683a488ab 0x159a1d2c5510ad1 0x69c0e945138aa2)) (q (w 0x7560d381d483a7 0xeda0d4c1a9054d 0x6940de42a7870e 0xede2a9857e837b) (w 0x2bf22b3c5530af9 0x41c52945698a7e 0x15fe1998a648afb 0x2a82523c4b9148d))) (q (q (w 0x34c5574a658aa6 0x189e31380009543 0x230fc61f0001 0x18cc00d40018c4a) (w 0xd631b80348037 0x852312c6830429 0x1a2410a46338d0a 0x9663478258842b)) (q (w 0xba20d4c6950351 0x1b1c1ea42e98d46 0x1a0e36483d48c6f 0xf52342c6cd07a9) (w 0x1b441ea46898d9e 0x1a3e36983fa87ab 0x104a1fdc6d507f5 0x1bdc24b44138dae)))) (q (q (q (w 0x125e37c84968d2b 0x16d2351c73f0b69 0x1d6c33345b58e82 0xd63ad80348ccf) (w 0x104a174c75b05d1 0x1d6c34a44138eb6 0x1a3e3a7868e8d2b 0x1a8a24bc74f092d)) (q (w 0x1cec32246a38e9e 0x195638686548c8b 0x19921fdc70d07f5 0x1adc32346658d6e) (w 0x6e35b801a8c8f 0x18da312c7470c49 0x1d2430f46378e8e 0x18ce3a486328c3f))) (q (q (w 0x19ba341c7490d05 0x1d0c339466f8e86 0x6a63a181a88ce7 0x852000c7350001) (w 0x1cd434242158e6a 0x1ade38086fe8d0b 0x1a22313c7010c4d 0x1aa432e46898e02)) (q (w 0x190635486408cbb 0x3a1efc3df001d 0x1f1c00743918722 0x1b1e41e800e8d53) (w 0x3a1c7c38f001d 0xf9400743d987b2 0x1b263f0800e87cb 0x3a366c837001d))))) (q (q (q (q (w 0x204c00746cf9056 0x1b4e423800e8da3 0x3a36ac82f001d 0x1e3400746d79076) (w 0x1be6419800e8def 0x3a37fc7fb001d 0x1eac00747018ede 0x3600683e8801f)) (q (w 0xfa2003c00707d1 0xdc412f400b8016 0xfa618986e684bf 0x296a373c53f15a5) (w 0x43c368470d836a 0x6d428e47358226 0x6d449482ba8e77 0xc1c18487bc8e7f))) (q (q (w 0xa8c15086a08e83 0xb0c15e81b30e87 0x281401081c68e8f 0x22e439f47498596) (w 0x34421473f926a 0x1d3e44a80070016 0x1d6e089810f1085 0x2c423b7c1df0a6d)) (q (w 0x1a6e1d684450d36 0x1784502833d0591 0x251c16c433d8b76 0x8ac1fa89188bc3) (w 0x1e3628c851b0aa2 0x18823d5c3ad1009 0x11a4236844d075e 0x1dc217868e889b)))) (q (q (q (w 0x10be2b184c10732 0xb2a347c39b110d 0x140a3e3c2a90386 0x1fee27287e1886a) (w 0x82416b835b1265 0x16042a488cf0416 0xd641c0481383be 0x2b3212fca6904be)) (q (w 0xe0c1be8285051e 0x20be1aa83809057 0x20ae4158a69050a 0xdba12fc25f06f9) (w 0x99c052483385f2 0x94163483784ba 0x88441dca970556 0xe0c1be857f04ba))) (q (q (w 0x2c640be483d95b2 0x111c4c74847859e 0x34c23149298892 0x296e50a8462931f) (w 0x2abe0698a97825a 0x26441e84acd896a 0xb3c0d6851a95a7 0x118c22c80c30b5e)) (q (w 0xaf257ec9011172 0x257e49a890112be 0x18042fe82371259 0x188e4f48622846f) (w 0x24b60e681cf0d41 0x20f24f4c5d90c29 0x8f40e3483d8652 0x16ec16382c9004a)))))))) (q (q (q (q (q (q (q (w 0xb2258dc6010bfa 0x88258ec2ab1076 0x11f2147c28f050a 0x6940f74b1f8b72) (w 0x129c1ea4b21834e 0x2254147877c9647 0x2c9e08d8a9c964b 0x255c594c8f709e5)) (q (w 0x129c22c4b2b894e 0x2cbe25384f2965b 0x2cc60648101024d 0x240446f88b708b9) (w 0x2cce27987050e06 0x108459ac4e70e9d 0xb3259bca2b13d2 0xaa459cc0c3035a))) (q (q (w 0x2cf62ee85fc9677 0x85618b82150d4d 0x19440968b3903ed 0x432546a78cf6) (w 0x2cdc20085fc8c97 0x1b42200c5d91222 0x2cde003800b001a 0x2cfe02e839b07a1)) (q (w 0x181a5a0c0830149 0x109404c4b43869a 0x134082812a968b 0x2d260d689e2968f) (w 0x2d2e3b2866b030d 0xc525a6c4b309ed 0x155c2f543158d4a 0x174e2e985ee969f)))) (q (q (q (w 0x1162542c11b1509 0x7ca5a8c389070a 0x195c026812b005e 0x1ca41d24b538d02) (w 0x111c4e94b558c6e 0x2d562a88b5496af 0x1a425acc1ad03e5 0x1b6213fc27f0c4a)) (q (w 0x8ac1d246918c6e 0xe1c1c289da8db3 0x2d762aa851896b7 0x6a617281a90d0d) (w 0xd5c1bd8325162d 0x2d3e2a88b4e85cb 0x2d7e0d381a503e5 0x1c4a5b0c2270be5))) (q (q (w 0x174a5b1c5630742 0x192c07345d385fa 0x192e018852881cf 0x2d9602980d70259) (w 0x2d9e19483270f79 0x192a5b4c3291261 0x16042d2464b805e 0x2db6288851696d7)) (q (w 0x278a5b7c14b0311 0x3142624b718652 0x1a1431086fd0192 0x16ec2fe40c58d96) (w 0x19843974b73859a 0x18125bac5510db2 0x181a5bbc5570aa6 0x17f25bcc3450bae))))) (q (q (q (q (w 0xfdc28b4b7b8dde 0x1b6639586d896fb 0xd0c1b482e30311 0xb8e5a386210d0e) (w 0x17e25bfc2f906d1 0x10243024b818ac2 0x15445ae4b8389ea 0x159411385ec96bb)) (q (w 0x2e1e1a28368970b 0x1472073c0b101cd 0x1740964b898bd2 0xbf41a183689717) (w 0x2dbe1268b6e971b 0x2e125c7c43107a1 0xb7a4cfc565133e 0x2ce40964b8583c6))) (q (q (w 0x13632b804d16a6 0x1c006800b0d99 0x2d4e1158b609673 0x2d860db805303ed) (w 0x39a5c8c34706d9 0x7d4095812d005e 0x19f40fb40e79642 0x160429c4b21825a)) (q (w 0x2e0e2d48b829727 0x2cee0968b3b03ed 0x71c0bd800502b5 0xd043034b959632) (w 0x195c3408b3a972f 0x2cde4108b369677 0xfb61f683f10e25 0x752399c7330acd)))) (q (q (q (w 0x155428b46738ce6 0x161c4c54b998aa2 0x2e762b689109737 0x2c741104b9f8666) (w 0x1a2439685129743 0x2d1c59886a09747 0x1ad432b8b8d16ca 0x13ca5d2c27704e2)) (q (w 0x2e962598ba50e1e 0x2cc41a3830b0d41 0xdbc5c68b65168e 0x1c3c35a865706da) (w 0x4aa350c4b309e6 0x2ea62798ba79152 0x2e1a5d5c5891325 0x9dc3454b8785fa))) (q (q (w 0x78c29a4bad84e2 0xa4458b4baf8b0a 0x1b52172c35705ca 0x219c00680070016) (w 0x13d44c283d09763 0x2ece46f8606930b 0x21625dac4b310b1 0x1f544498841174a)) (q (w 0x17435080e6976f 0x2edc1b78b61061a 0x1c3c35a86570d02 0x224c3ea82b509e6) (w 0x7d2073c8831082 0x22ca350c36d12f6 0x1ad446f898306c6 0x13cc4cd870f0e06)))))) (q (q (q (q (q (w 0x2ed407343638b9e 0x151444140e79046 0x1852073c0e7176f 0x2ee62ec8b9f128e) (w 0x2cea5ddc6b506d1 0x13da419c6b51066 0x73c2944987930e 0x28ac5d584009677)) (q (w 0x227c44a8b9f128e 0x2eae0e481f28803 0x1340968b650189 0x1d94303404d8cae) (w 0x24641a285d7009a 0x1eec4c283350852 0x12c425a84a70736 0x1f54138827710b2))) (q (q (w 0x151444f88411126 0x2284154805d1106 0x1472026c8230802 0xd1418b81b1045e) (w 0x1a9c357836d06de 0x1eec31b83350d4a 0x216425a84a70736 0x1c6c27a83ef0852)) (q (w 0xad402688330e1e 0x151444f88411126 0x2284154805d1106 0x25a026c8230802) (w 0x187c1718643081e 0x2b4c4c3839f0062 0x2c433586b50a8a 0x1c3c32b812b025a)))) (q (q (q (w 0x2462062c05d09e6 0x111c22c42e396f2 0xb8c5ab8858862f 0x9dc0628429085a) (w 0x240446f827b04e2 0x1c3c38287031066 0x1004450804d09e6 0x21a442088930faa)) (q (w 0x220c2a280e71046 0x264c5d0404d80ba 0x19443578368818b 0x1006513812c81cf) (w 0x1822207c8df0c11 0x17fa352c36d1226 0xd2c35246a78bba 0x78c2a783fe9067))) (q (q (w 0x183454e89ef06ee 0x139c2748aeb0e9e 0xb945558acf0236 0x22541548357160a) (w 0x289e1a98b168c1b 0x228443481e90c19 0x1b041e8460d809a 0x16a42f84aeb8ca6)) (q (w 0x8ac11282270a32 0x2c1a5abc8c51172 0x2de6148828706a6 0x2eaa5d0ca0103e5) (w 0x3fc16782db035a 0x1a04096812b0186 0x266c38782f90cae 0x173c1548bb509e6))))) (q (q (q (q (w 0x183402e88830a8a 0x72459382da8c1b 0x4b4329861d03e6 0x2da45b880c3035a) (w 0x183444f83290552 0x21a4441854500ba 0xd7458b404d809a 0x26da306c31f0662)) (q (w 0x2ca4459497392e6 0x162408d81e6964f 0xaa430b88af05ae 0xda44fa86ac9653) (w 0x30c16482f9177b 0x4b25dfc4b3152e 0x30c28d8bc19612 0x278c1648bc3835a))) (q (q (w 0x2264447860d0a22 0x2ee25e2c2a90f7a 0x2f165e2898b0ab6 0x26bc19a81c713c5) (w 0x280c3578b7e978f 0x46409586cf0ca2 0xd7a5e4c0ff0236 0x2bb45818af31076)) (q (w 0xd2c5e4883b915e 0x2d240f94bcb90ba 0x194c07b861d0c1a 0x79c09680090006) (w 0x281416d80c30392 0xd041ae89471792 0xaa40f4811f1652 0x2f2c2e2854710ae)))) (q (q (q (w 0x280c0e3460d83d2 0x3fc5174b4993c6 0xbe457983691793 0x2efa579ca751692) (w 0xaa45948bc50682 0xb8c4514bbf959a 0x168c25384b30bee 0x109c214842d09e6)) (q (w 0x2cfc5ad85c104ee 0xe4c5cc8b5f03ea 0x187436087071692 0x99412d88b911be) (w 0x194410b821f048e 0x79c327864d0ca6 0x46c23881c90256 0xd0445782d701fe))) (q (q (w 0xe6c2a282a903d2 0x9962e285470b8e 0x85c3578b7f1691 0x46c09581e70ca2) (w 0x7a445782d701fe 0x2bcc15485c50a8e 0x17142a38bbf04ca 0x7a42a2860d0736)) (q (w 0x17de200836c84cb 0x22145028ba50186 0x2ca45dc89470682 0x21fc44082a903d2) (w 0x2eca306c8350f9e 0x4ac2e0864d0b9a 0x20ec579c0ff08e2 0xe4c30688870696))))))) (q (q (q (q (q (q (w 0x21442e285c70a8e 0xaa40f482651102 0x4b433e81f284cb 0x1882306c0c3035a) (w 0x2d1e5a38b3116ca 0x996026805d04c9 0x26820e5c1cb03e9 0x194c07a861d16b2)) (q (w 0x4640e4812b0da2 0x22bc16b80ff0236 0x173c4cd4b598552 0xbe44a3882716b7) (w 0x2a5c06182c9140a 0x2e9615488210966 0x20945dc8a75178d 0x2b343d48821174a))) (q (q (w 0x18360e4860c974b 0x2b343d48ba516b1 0x206c2a28815137e 0x99602e81e904ca) (w 0xe4c457860f0b81 0x171c2a3846f08e6 0x1702307c2a90b8a 0x171c2af855d08de)) (q (w 0x20ea307c2a90c1e 0x183c0f485c708e6 0x270a132c04d04ca 0x2cca4e1c4b9061a) (w 0x2cb25acc4b501a6 0x25ec1b24b2d888e 0x2d7c500851a974b 0x1c0a5d9c1a50356)))) (q (q (q (w 0x12945694bb9881e 0x241648284f2977f 0x4aa5e2c3351271 0x2f360fa8bcb8cfa) (w 0xb5c45781c901fe 0x12cc2794bcf8552 0x2f4e2598b3297a3 0x2ca25eac2e510b9)) (q (w 0x24c2594c1e906ae 0x1efc19389e31786 0x1a3c4488acd0a22 0x14f45ea8b29110e) (w 0x12e42794b2980ba 0x1c1c42d87ad1787 0xdec3288329064e 0x2f3c07f826f0256))) (q (q (w 0x183416d4bd5915e 0xdcc57989e31262 0xe4c1548bd50682 0x14f42e388571556) (w 0x2d6a306c5c50a8e 0xbe45b38bd58966 0x14f45e7826f06f6 0x1741cd8acd0b8a)) (q (w 0x240445c8a80979f 0x6b4061812d0c9e 0x882540c9e31262 0x2a0419383250f72) (w 0x14f45e7835506a2 0x1741cd8acd0b8a 0xa441438220979f 0x18745d582da97af))))) (q (q (q (q (w 0x4b41a0865315e6 0x2f5c0d680c306f6 0x7a458e89e31262 0x2f544424af38552) (w 0x220457982f90652 0x18345e788810726 0x151c29e85c71652 0x134132805d0b8a)) (q (w 0x2ca6307885c95e7 0x2a0602e839b1501 0xc943df87b915f1 0xe6c5668a81064e) (w 0x183c4434a8180ba 0x171429e8b291502 0x13413285c708e6 0x5b407b4a8195e6))) (q (q (w 0x15b400486011653 0x127c2f18a031262 0xd444f7822103ce 0x2bb416d8aab0b82) (w 0x22041c982a9115e 0x47c02e860d179e 0x11bc2e2854703d2 0x2a0430185c708e6)) (q (w 0x996026826515e6 0x11be09688a909e9 0x183657e82f913e9 0x1dea540c29b0705) (w 0x23c41b74af38536 0x28363288a0c91e3 0x11721c9c55d0725 0x2f3e2798bab9206)))) (q (q (q (w 0x23de27988f70c09 0x15c25ecc5cf0c09 0x12342e345718b0e 0x13b45eec11f17b7) (w 0x2d22026c04d04ca 0x2c9a132cb9f0dde 0x1ae41534bdf8682 0x2e3e02c8b8e97c3)) (q (w 0x2e425f1c42909e9 0x158c28b427584ea 0x101c2914be58732 0x2fa627a8be78812) (w 0xb5a1dbc731076d 0x139c23c473183ae 0x23144f98a6a97d7 0x8b40de49f39202))) (q (q (w 0xe8c06b8462837b 0x14cc298853497db 0x106c23b83be97df 0x2f422a4477808e) (w 0x2fce24385c697e3 0x135e26d83db09ad 0x26226dc43109e9 0x17f201fc423007e)) (q (w 0x12242e34bf589f2 0x97e1ab825e97ef 0x1faa3a2c745151d 0x16bc5564bf98a8e) (w 0x25342304aad8b52 0x145c2d5871908c3 0xefa556caad0be2 0x16045bc4bfb882a)))))) (q (q (q (q (q (w 0x2ffe01e83c097fb 0x262256bc03b15ad 0x23d42344c01875a 0x45c23d4c0389e6) (w 0xdec2c98910980b 0x301e515858914d2 0x1802604c5cf148d 0x16ac4cd4c0b8ada)) (q (w 0x1c144808b110626 0x11f2606c4b309e6 0xdf2607c11712b2 0x17ca608ca9106a6) (w 0x28140e34c13918e 0x2a8c4524c158596 0x305e46088b49547 0x274a522c39b1489))) (q (q (w 0x146a60cc8a511da 0x11a260dc6e5158a 0x9a43754c1d9182 0xaa458788ae8dd7) (w 0x2dee2ec8b7a961f 0x26a438185ab1839 0xe40544c1d89ea 0x11cc0d1803f023a)) (q (w 0x30864a98568983f 0x263a611c4270b45 0x2c4c567498f8736 0x79a2c6c1e30b1a) (w 0x72416e4c25808a 0x269e4d384f2984f 0x18a2614c22d16a9 0xf5422681030212)))) (q (q (q (w 0x19bc3654c2b8d96 0x30be47e8528985b 0x1af2611c5731845 0x1bac4e54c3195fa) (w 0x30ce4a386170c2a 0x14fc61ac39b1281 0xa1c1bd4c378a22 0x177411e8aee850f)) (q (w 0x2bbe4f185fd0c02 0x79a61cc3511265 0x30e44f14c3b84b6 0x30f635d83ce9873) (w 0x117a415c19f1055 0xe6c2314c3f8c7a 0x12a42258c029883 0x2d4e5a9836e9887))) (q (q (w 0x296c0934c458616 0x312606984b5188f 0x2d424bcc06b12f1 0x3440934c4b8966) (w 0x34c25a8462989b 0x314625a8638989f 0x25ca629c43f0a11 0x234a62ac30d097e)) (q (w 0x139430b408b8116 0x37c15e48d38b0e 0x3166197860098af 0x17f24b3c29712cd) (w 0x18d438d4c5b865e 0x11ec20d847c98bb 0x318613d836c98bf 0x276a631c4890b95))))) (q (q (q (q (w 0x11ea392c7250d86 0x11fa632c479008e 0x120c2e143bb8776 0xe2406c845e98cf) (w 0x16045f74c69870a 0x31b602c812a98d7 0x17f2637c53d0b89 0xca448a4c718b72)) (q (w 0xab422880c098e7 0x140a088c11101d6 0x9742d14c7589c6 0xeee08a83ba98ef) (w 0x172a251c4dd0945 0x113c6324c798a9a 0x23e647c860898f7 0x31f621e8085015d))) (q (q (w 0x11ea63fc1e90a9d 0x17645434c81889e 0x320e15882da950f 0x4ea642c8c108cd) (w 0xe1c2334c878322 0x12945c04c898712 0xadc3514c8b8a2e 0x17e43fc85cd191b)) (q (w 0x21142b081ad1342 0x145c28d84a50186 0x20a45a8845f1896 0x1bb41c583850712) (w 0xe1c36f871108ce 0xe241c38c850712 0x29cc41c438b8a7e 0xe2e41a88410716)))) (q (q (q (w 0x21025a8c35705b9 0xe2e1c5882d17e6 0x21041c58bf71061 0x312e0ef82da8717) (w 0x303e01d803d181d 0x32161a0826f06cd 0x1842647c5bd05b5 0x13945cd4c9189c6)) (q (w 0x53e0a780c09737 0xc241b4445388a6 0xf5c21a85709927 0x1c00686ce8ae3) (w 0x1b3a64ac8570016 0xa2a64bc0eb01e6 0xa0c2cf428b8502 0x326630083230b0a))) (q (q (w 0x326e0ed82830415 0x15a41d681ed0799 0x1ea449587f6993b 0x232a64fc0d301b2) (w 0x1ea2650c4b30b9e 0x9440e94ca3866a 0x23da0e9c5230a52 0x1a9a47bc4b30b9e)) (q (w 0x18a2353c2210646 0x27d2652c0cf01c2 0x3437b4ca78966 0x32a63cd80070016) (w 0x128e263844f0945 0x882655c9471455 0x17f42fc824105d6 0x8c00e8202995b))))))))) (q (q (q (q (q (q (q (q (w 0x9400f8202995f 0x1d0e3a182bc803f 0x25b25f5c44f17d5 0x11fa4b6c5cf0626) (w 0x17ea658c117090a 0xcea659c5b7065e 0x1f219dc217043a 0x298c3e6407d87f2)) (q (w 0x1aa40e187c1009a 0x26843e5811b0232 0x1b9e22286e6996b 0xeb42b488fd08d9) (w 0x30c07f8b02996f 0x19fc32a812d0256 0x1f0402e81f31973 0x6940d3853d0a9a))) (q (q (w 0xc344cd4cbb8c06 0x32ec2e24cbd8972 0x2dc3544cbb86c2 0x75c4c98a030592) (w 0x1f4c4578b0f05ae 0x7c3e34cbf8552 0x330665b87d0803f 0x82c3e5854b0f9e)) (q (w 0x3fc0d380390236 0x69c2a58cc09987 0x1f2c3e78cc18b8a 0x7c66186a90232) (w 0x19a43e5401f81fe 0x1da2662ca630f92 0x1d2401180a90862 0x307407984271342)))) (q (q (q (w 0x44c08787cb0d52 0x1f3465d8783022e 0x1f3c5e387a3198a 0x1f1407f87d9003e) (w 0x984133825d06ba 0xaa410b835515da 0x330458e401f8682 0x3fc3e7836106be)) (q (w 0x2dc354811b0f96 0x264c50182a90592 0x1da630187d3003e 0x3dc661816d1635) (w 0x1da43e28c390706 0x2dc354811305aa 0x264c50182a90592 0x9923b4c7d3003e))) (q (q (w 0x264c1638947037e 0x2f1e15487d3003e 0x1aa41c982f51615 0x6fc0ee81df0442) (w 0x79a17ac2a90fa6 0x1da416d82f514e6 0x280c1638bc70fb2 0x1f4c00f89930592)) (q (w 0x4cc5944b0b8552 0x1f4c2e3838315de 0x2bbe15482c91406 0x2cca594ccbb0f05) (w 0x1f343e48cbb896a 0xd043d18b2917ee 0x2457787c50186 0xbd406282331616))))) (q (q (q (q (w 0xb1c3ec876905b6 0x7c4c982c91406 0x33065e382a90fa6 0x1f1466080f11651) (w 0x8cc585800915de 0x1da416d82f5018a 0xb245018bc70fb2 0x1f4c00f8993058e)) (q (w 0x32e45af401f8552 0x1f4c13287c100ba 0x171429e801f197e 0x45c65b87ca818b) (w 0x1e0a17ac0ff034e 0x78c3e882f5018a 0xb5c4578b69132a 0x7c3e987cf0552))) (q (q (w 0x280c19480c485eb 0x2dc09786a90f06 0x22bc58785c705ea 0xe6c22f401f803e) (w 0x193c17ac901018b 0x1f2c22287cf024e 0x3d43e486a90236 0x1da605b80c301fe)) (q (w 0x330a073c0e7024d 0x193a0ffc04503fe 0x12fc186812713e6 0x30c3b487a30f92) (w 0x1da607f801f0fae 0x1f3c02e839b1765 0x152e29e854b0f82 0x1f441d68a950a51)))) (q (q (q (w 0x1f2c3e484450a96 0x69c2e28a630a7a 0x119465a454b8356 0x1da42a5811f091a) (w 0x2d7a2a5c5c701fe 0x2d7a3b4c05d1796 0x14f43b447d98cfa 0x1741d689cc8ed3)) (q (w 0x3fc3b485c4932b 0x7fc61c820a8ed3 0x1aa45878039008a 0x280c16482c7016e) (w 0x1cc20ffc2a90fa6 0x7fc4f786a986aa 0x152c3e287690f82 0x17120ffc2a90fa6))) (q (q (w 0x1d443e7454b8a9a 0x6940d384bf00ba 0x294406187a30fae 0x7c45782a9063e) (w 0x1f4c4f7854b0f82 0x4b23a8c1ff15da 0x1f223b4c05d0fb2 0x30c3b447518ea2)) (q (w 0x7e60fc87c10a7a 0x17de02b827b0bed 0xb1c16d81f90b89 0x7fc15487510592) (w 0xe6c30686ec83f3 0x151c3e887cf114a 0x1f2c22284b30a7a 0x1f5c2e28bf30f92)))))) (q (q (q (q (q (w 0x7e0fc8783003e 0x1f320ffc3ad0a51 0x7e43c1801f17ee 0x7e608b847c803f) (w 0x1f52306c11b1235 0x138c658401f803e 0x1da61cd851a8ea3 0x1f1a0d2c1ab034a)) (q (w 0xd544a241ab81e6 0x1f1648684688f47 0x4fa3e3c0570259 0x15ac48847cd981e) (w 0x1f5e0df82048fa7 0x13da3ecc4b311b9 0x2b744f7490d8862 0x258a4f9cc111522))) (q (q (w 0x19409b496386ae 0x7041064a918226 0x25540d24a9580d6 0x151c3e787d10ad2) (w 0xb5a0d3c53d034e 0x69c2e247d1855e 0x25420d3c7d50f92 0x122c09d4add85f2)) (q (w 0x2c2e26885fc95df 0x1312594c4170a19 0x151c6354b5f87de 0x6962a281a49767) (w 0x1f0a3c1cbf30f05 0x18d43c1801f140e 0x1f2c3e781a50e36 0x1f242a587c1034e)))) (q (q (q (w 0x69608b813a803f 0x28aa0d3c32f1271 0x121409d47838b12 0x7e00f87d48f83) (w 0x31a41c5c38b0f15 0x1f0e2a48c9a8f17 0x15c219ec5d90679 0x151459f457187c6)) (q (w 0x1f2e112899e8f93 0x307a3e7c5491931 0x1407e47d589f6 0x12ec5b140f981f2) (w 0xfb61f783ec81fb 0x1f522c6c35d0b19 0x6fc5b847d58262 0x32945918458933f))) (q (q (w 0x10b421480511252 0x7c07083cb079a 0x129c25883d4940f 0x269628889a49457) (w 0x117a4c6c05d1319 0x268c22c4b23991a 0xb0a59fc4450736 0x129417c845d1276)) (q (w 0x250a49dc5f90bf6 0x34c64f87a90b76 0x2fdc40c49438186 0x250c26887a896c7) (w 0x20645b1878901a6 0x176c265892a9287 0xcd42a58b1a96c7 0x6b460d8462978f))))) (q (q (q (q (w 0x14444b289e30186 0x151c40e881b137e 0x303e2e283350a7a 0x2052608c3930b81) (w 0x2f1e5e384a5181e 0x15a2607c05d152d 0x2fdc3c44c1b8dc2 0x13542768943181e)) (q (w 0x1f745e383d707c2 0x129440a89bf0a9a 0x307e64e851a981f 0x1b944a986c1158a) (w 0x144422289d30dbe 0x2e3c03c816298d3 0x190426681491032 0x1ca43978b370c36))) (q (q (w 0x6c45aa83a50926 0xfc420383b1036e 0x1f244ed851b0a2e 0x34c37286c1158a) (w 0x205c5f98789131e 0x20442528c0f18d2 0x14f45e387a90bca 0x2074288854d0fba)) (q (w 0x206c40a89bf0a8e 0xa942da4149803e 0x264c30d82470c4a 0x17e430087290b9a) (w 0x6c42b083a51252 0xfc420383b1036e 0x1f244ed851b0a2e 0x1b944a686c1158a)))) (q (q (q (w 0x205c5f98789131e 0x204440f882118d2 0x58e00f85110bca 0x176441385750a45) (w 0x15845aa85f90756 0x1c8c28d85170362 0x14442f28811158a 0x11145318816854b)) (q (w 0x250c15286e51526 0x12b425a84bd1032 0x20544df814902c6 0x1f7429e8bc70f52) (w 0x206c2a3881d0a9a 0x329451541498b8a 0x58e00f89d308be 0xa9615f8c5d0a35))) (q (q (w 0x124e09388d51169 0x1444291c3ad0a45 0x250e4408b3891ab 0x26fe2b683330c01) (w 0x120259bc3ad08d5 0x19240714b39889e 0x32da071c01f0c36 0x23d42364bc781fe)) (q (w 0x145c11683a491eb 0x1c02607c5af0a36 0x1dec0058007001a 0x2ca659485068e03) (w 0x1422635c4e30901 0x17ba64cc439099e 0x41c2344c9b8616 0x22fe15088be993f))))))) (q (q (q (q (q (q (w 0x13ca65ac1070255 0x29b265bc4f507de 0x7c03a4a6d803e 0x299600f8a6480eb) (w 0x24b23a3c01f0e8d 0x7c3c6492d803e 0x186e00f861a8f1b 0x187a000c01f0001)) (q (w 0x7c494461f803e 0x18a600f86289253 0x189a310c01f0c41 0x7c3454627803e) (w 0x198600f86608d17 0x1892343c01f0d0d 0x7c3194625803e 0x113600f844c8c67))) (q (q (w 0x2462171c01f05c5 0x7c0d44919803e 0x2eb600f8bac8353 0x85213fc01f04fd) (w 0x7c5a34215803e 0x2dd600f8b74968f 0x1d0a615c01f1855 0x7c6524743803e)) (q (w 0x329624c84ea803f 0x24622d3c4270b4d 0xd2c1b44cb98852 0x1940ee820a997f) (w 0x2134243878e9983 0x3a407788429987 0xd2c50989c6998b 0x332634286fc998f)))) (q (q (q (w 0xb43144ccb96be 0x57c06581870312 0xb40c44ccd81b6 0x7c0a5802d830e) (w 0x1bec6668b5f019e 0x10241ea86370cba 0x154c27984f5196e 0x1acc38586ab0cce)) (q (w 0x2d7e313868a8df7 0x1bec480878b1051 0x175c66383690d5a 0x182445989570c0e) (w 0x233c16d46fb8696 0x21840da87e48f17 0x1bec5dd8764998f 0x75c16d46fb8696))) (q (q (w 0x17fe2ff86a70b76 0x177416d81d70441 0x56c0bd46a78b76 0x8e00280250046) (w 0x5ee11e82330b41 0x1884345865916dd 0x19409f42338c4e 0x16864bc875b1086)) (q (w 0x1be24bcc5111869 0x21d400680070016 0x2eee31483d496df 0x30d626984cb1951) (w 0x333621483a90795 0x11ea667c19306fd 0x1352668c4510232 0x334e2fd86010bb6))))) (q (q (q (q (w 0x81266ac1b5057d 0x17e266bc20b0042 0x3443d64cd98b76 0x12142864cdb81b2) (w 0x16b43184cdd833a 0x9040be463194ba 0x279c29c42438486 0x2a7e54f851693cf)) (q (w 0xce2249c1070925 0x188266fc217043a 0x2c40714ce1820a 0x338e127856681c7) (w 0xb644d6c1d71359 0x26b42f04ce585ba 0x251c30c49ad85ba 0x315e1838c568c33))) (q (q (w 0x327a673c3971775 0x26e264fc6df1182 0xa5c3f74ce98b62 0x12cc300889899d7) (w 0xefa676c559094a 0x6d40fb4cef807a 0x33ce539889499e3 0xb6a67ac6e710ad)) (q (w 0x157c2fd4cf7822e 0x171444a4cf98ab2 0x1f3267ec53d19f7 0x171c44a47cd822a) (w 0x156c14d844099ff 0x12242ac83e307ba 0x2cfa220c89519fe 0x16c4a18ced0862)))) (q (q (q (w 0x121c42b8b6f10ce 0x1c043f788950912 0xf8c1ee829b052e 0x14f467f837107ce) (w 0x15c57944418882 0x26941cd88569287 0x7dc33c8af39172 0x86c5a48809036a)) (q (w 0xa5c38087ef00ae 0x1104654826f0536 0x222c1ee83e307ce 0x33aa10dc37119e6) (w 0x33cc445821b0a82 0x79c16b421b9102 0x32a406c87c68883 0x1c041be8857031e))) (q (q (w 0x226418987b90536 0xf8c1ee82f919f2 0xb623e3c21b07ce 0xa7c59fc2d7184a) (w 0x24d432a87c70576 0x86c10f86790cfe 0x22043f781b50a3e 0x45c4a18ca88f8f)) (q (w 0x7dc0f781c905ba 0x86c13781b50f8e 0x2ec43f788810a82 0x7be1ee83e307ce) (w 0x298c654804d16dd 0xf8c1f38bb117e6 0x7bc40447c787ba 0x7be44a87ef0f8e)))))) (q (q (q (q (q (w 0x110658782a90881 0x11023e3c39b18d1 0x110628f821b043e 0x33d234cc3ad0d31) (w 0x7c24a1c1b501fe 0x15a4380872700b6 0xf8c1ee826f0536 0x1fbc440854107ce)) (q (w 0x250c16e81c903de 0x20240da81ef0436 0xa5c44087ef0882 0x7c60cf850c83df) (w 0x2fbc0f785471115 0x7bc445855d0ab6 0xb7c1d38a1c83df 0x7be0f788948437))) (q (q (w 0x11062ac855f0bf1 0x260a380c0ef026d 0x17465a49438d6a 0x2dbe4ac847a943b) (w 0x3242612c2a905ad 0xb6a648c55b0abe 0x198241fc2a9107e 0x28ac65ac2fb060a)) (q (w 0x1106220889899d7 0x33b615082a31259 0x1a8267ac4b313c1 0xe6c4d24cff80ba) (w 0x2a8e1d68aa29a03 0x110625284b30881 0xf9c1f18bf309d5 0x13b42ad855f0c22)))) (q (q (q (w 0x6d430788089a07 0x1abc33d81f709d6 0x13b413783e707c6 0x9bc1b6805d1102) (w 0xf8e1a081ef1042 0x18441f18d030f35 0x14f42ad855f0c26 0x22521f1c89519f6)) (q (w 0x33ec1f187ef0a9a 0x119c52b8d0087c7 0x20fc222880909d7 0x220443383ad10ae) (w 0x324444a854d0fde 0x33cc44583e310ea 0x215a1f1ccfb0a7a 0x2bcc376467b9382))) (q (q (w 0xb6c15488090cf6 0x222c1d68cfb0a7a 0x250c37a4a5799e6 0x9bc52b80ff08da) (w 0x222c1f1889d075a 0x22040f7882119e6 0x36454b43e38fde 0xe6c026805d1012)) (q (w 0x2fcc3cd489d9102 0x215c44ec441113a 0x250e1f188670fde 0x250c52bca6310e9) (w 0x33ec2a683e310ce 0x250e02e81f687c7 0x2bce23e8bff0271 0x2a8a1f1c3e31129))))) (q (q (q (q (w 0xf02551c8c112a6 0xae41b740498092 0xf8c0fd8cfa8573 0x340450089aa83f7) (w 0x222c137853d1102 0x1fbc1f181c919e6 0x150c6344bff83f6 0x22545ff85c49923)) (q (w 0x33f467f879a97ff 0x724410826f17e6 0x2c3c1a081ef0fde 0x157c15485c108aa) (w 0x22545ff88090aba 0x87c0fd81e70012 0x215c1f38cf307c6 0x7ee18486fa83df))) (q (q (w 0x19d210fc8c1166d 0x122426a43e38c4e 0x135222ac3e707ba 0xf761f383dd09da) (w 0x219c2228c9f131d 0xf7443a848310ae 0x11543cd87b9094a 0x17e467c832f0b8e)) (q (w 0xf76440855f0ab2 0x27021f3c54719f5 0x11144e986df1182 0x219c42b83ad0882) (w 0x174600444197e6 0x15342d187ef084e 0x14f40f785590ab6 0x22e4680445599f6)))) (q (q (q (w 0x1f2402686bd1012 0x15342d187ef084e 0x11043cd845510ae 0x14f40f785590ab6) (w 0x11061f3888b19f6 0x1ee439f83271011 0xe0c25f86bd05f2 0x1fbc2808c6913b6)) (q (w 0x15642ad854d0b46 0x1e6c67d853d03de 0xeb442b839b0912 0xf7444c83e71116) (w 0x21d42e38a6310ce 0x16bc29143dd8882 0x1d7c4bf8721114a 0xf7444043e797b2))) (q (q (w 0x1106222845887bb 0xf2a22ac0d912bd 0x1fba280c51713fe 0x19ea2aeccfb0a9a) (w 0x109c27a87031182 0x7bc2ac855b0b46 0x151c4458867075a 0x20fc404455f99f6)) (q (w 0x22e40fa8d010392 0xf2c36286bd0d02 0x16c13d88570736 0x157c43a843f0ef6) (w 0x208429e8867075a 0x151c445855d07ba 0x168c2138cfb1102 0x7be0f785590ab6)))))))) (q (q (q (q (q (q (q (w 0x215c2ae84651139 0x7be0f78a5703de 0x274a1eec90506dd 0x6d415d45599216) (w 0xdbc4bd81f68ab7 0x157e02183c08abb 0x145a33dc39b152d 0xaea0dec51b037a)) (q (w 0xe6c4af477b8542 0x1f2c5af479b81b2 0xe6c25583168f73 0x1ca631287288f97) (w 0x2eb23f7c92d0a51 0x2eb41b748098c4e 0x6c413b81f69043 0x1a4634884328363))) (q (q (w 0x20fe0db83a30a35 0x10b41cc8b7d09ed 0x13c30f869290af 0x2252433c27d00aa) (w 0x1741e841ef83de 0x40c084862890eb 0x220625884f68207 0x222e1a483450d15)) (q (w 0x168a44ac4d118b1 0x1ac3804899887e 0x7240d682028e03 0x23fe1cd88fe913b) (w 0x384310490593a6 0xe845be84589217 0x25ee26889f88743 0x130e34286fd0985)))) (q (q (q (w 0x328a2f6c5650bd9 0x9240ea46858652 0x3da37ec1f303ee 0x965b48b71004a) (w 0x2c6a4fcc03303e5 0xc9c49849ff8652 0x2d7e5b4888494af 0x2df60da83070585)) (q (w 0x144a5ffc72f0749 0xea41ea4c019936 0x17b618585ec9937 0x211a64fcbad06c9) (w 0x2592423c0f1064e 0xea45dd4ca381e2 0x19cc3434cf3873a 0x211e0c788468ce7))) (q (q (w 0x14da578c1ef15e1 0x2e5c16c4cf983ca 0xd541104b978b9a 0x33ee0f782d906a2) (w 0x1bf267ec2a905b5 0x9cc34346fd8ce2 0x340e0618b6899ff 0x34160d783050585)) (q (w 0xf525a1c5d71685 0x1824303840d0baa 0x1d160f787449a0f 0x181a684cb690f0d) (w 0x32aa685c5d705c2 0x7bc4a34cab83de 0x12ec25586ca928f 0x9e613c8cfe9a1b))))) (q (q (q (q (w 0x33fe43784d10f65 0x1a1a3bdc3010ef5 0x752687c343068e 0x206a1b3c367068e) (w 0xebc6794d118e8a 0xac4fc4cf3872e 0x11aa4fcc10d08d6 0xc3c161446b821a)) (q (w 0xfd42894d13835e 0xd5c30a4d158be6 0xebc02883cc9a2f 0x11ae1d7846a9a33) (w 0x8821a9c1ef06a5 0x7bc191422183de 0xc7e0f7831e8647 0xc6a4f7c1ef13dd))) (q (q (w 0x7bc554431b83de 0x2aae0f78aaa9553 0x2a3a499c1ef1265 0x7bc5344a8f83de) (w 0x264e0f7899294d3 0x2be2377c1ef0ddd 0x7bc2f04af983de 0x204e0f788128bc3)) (q (w 0x20f2003c1ef000d 0x7bc11b483d83de 0xa3e0f7828e846f 0x32005c1ef0015) (w 0x7bc5bc400d83de 0x289e0f78a2696f3 0x2f5a603c1ef180d 0x7bc1324bd783de)))) (q (q (q (w 0x2dee0f78b7a84cb 0x2ff24f9c1ef13e5 0x7bc12f4bfd83de 0x26ee0f789ba84bf) (w 0x20aa619c1ef1865 0x7bc61c482b83de 0x32b60f78cac9873 0x1f3a145c1ef0515)) (q (w 0x7bc67247cf83de 0x17fe0f785fe99cb 0x279a30cc1ef0c31 0x7bc4d649e783de) (w 0x7be0f786a6935b 0x1ec2353c9ef059d 0x1ec268dc18f033a 0x1c37f4d1d94ae))) (q (q (w 0xe2c08680e28dff 0xc5631283149a3f 0x274a30cc6eb0c31 0x23b459b46259202) (w 0x34861ab838091db 0x27ba691c04b1449 0x2c37f4d2583ae 0x251c58b46ff801a)) (q (w 0x1c00686c8962f 0x29a4145882e9a4f 0x146218ec915063a 0x192c0e945198a22) (w 0x20be18485f28c97 0x1a2a694c5ad0575 0x1e92695c2fb060a 0x3644004d2d861a)))))) (q (q (q (q (q (w 0x34a42f74d2f8f26 0x34c62c489929a53 0x1862699c5110a35 0x37c3c346198bb2) (w 0x1e5269ac9d50f02 0x34e64018d3781b2 0x24c450286191325 0x251c39846198552)) (q (w 0x27c6154833113e2 0x251c0df828d0405 0x248a69dc03905ae 0x248e1ae8947063e) (w 0x18541ae832311d5 0x44c49348eb8bb2 0xa0c1468220924f 0x34fe0838c4c9a7b))) (q (q (w 0x33ea6a0c3471231 0x14440e94d43837e 0x65c197891483a7 0x25862dd89609a8b) (w 0x26b26a3c1071515 0x174424b49ad928e 0xc140dc82ba9a93 0x353601c82029a97)) (q (w 0x90e268824311b5 0x15242c0828d0b3d 0x349e0058d269a9f 0x1efa6a8c3510441) (w 0x15243b74d53896a 0x29a23b7cc4b0b7a 0x312a6aac91515ee 0x34243cf4d578552)))) (q (q (q (w 0x101c1ea4d098f12 0x13d45978cb70206 0xb22081c38701ae 0xd546a8496192c2) (w 0x339e1ce8ce69aa3 0x356606480d70c51 0x356e44789650f69 0x35764c9825d0405)) (q (w 0xe826afc2550acd 0xe8645c89010a22 0xb024b0c33512c1 0x14742d88b55061e) (w 0x2b1437486351282 0x14226b0c45f0dca 0x18846864d63886a 0x117c22c80cf01c2))) (q (q (w 0xeb455384669acb 0x1e7c6a28780954f 0x1ed40c787449a8b 0x35a60cb89ba9acf) (w 0xc6a475c4d111d5 0xa0648a8aa90502 0x90c4d64d6b831e 0x26dc2ac88828487)) (q (w 0x12243dd84bf061a 0x2cdc47e85689adb 0x1eec069879c9adf 0x35ce2a5880a9ae3) (w 0xb5c0eb831f1261 0x248e15488a11246 0x221c3738a731121 0x2bb416b80ff06ba))))) (q (q (q (q (w 0xb240d6831f03ae 0x35d615489231342 0xb5c1018235128d 0x1efc06987a09aef) (w 0x30c581884b1af3 0x22e4699888c9097 0x1d746ab83a30032 0x296407f81071a3e)) (q (w 0x57444184451602 0x30c4b2889f0b9e 0x6ae0d5875a8747 0x145c5cb8b81113d) (w 0x22e43b18d6d09fa 0x1bb43798137027a 0xe6c55384670096 0x223428882a9075a))) (q (q (w 0x220c22281ab1aae 0x18a41a58d06827b 0x18e401883a111be 0x12d460187050e06) (w 0x223409e88771436 0x37406681ab1aae 0x220c1d187bb1ae2 0xe8e06184451082)) (q (w 0x2e063d880d30f25 0xe8e6b9854b0745 0x1c2c45a810308cd 0x26b2081c4450de6) (w 0x2f41c84b97940a 0xb5c0ef83930b82 0xcf457c8947161e 0x268450281c31096)))) (q (q (q (w 0xd8406182a91aea 0x212e5398804817b 0x2f61d180bd1ae5 0x2aaa1d1c48918f1) (w 0x3fc6014d07833a 0x2bb40df86a69a3f 0x21dc68f82a919f6 0x1eec6b884bf1a0e)) (q (w 0x208c5b4889f14ae 0x181a52bc0c3088a 0x22d41a086f30ec6 0x75c2e780ff05ae) (w 0xc9c18f88251606 0xaa4164860312ca 0x3c25a8b5a9a0f 0x43c5b486f90da6))) (q (q (w 0x2c0a007c7350226 0x347e1548a0519f6 0x26840e18bf7001d 0x3e15482c905f2) (w 0xd043d48d2505ad 0x173c2f788b3097e 0x1ea2692c2f90552 0x349468480d316ce)) (q (w 0x1bcc4628763001e 0x347c07f88b50dda 0xaa452b82c91a0e 0xa02007c6030186) (w 0x8bc18a4281832e 0x3e0078d72862b 0x57419389f1104d 0x34c39a878893e3))))))) (q (q (q (q (q (q (w 0x1cd641387a915f2 0x1cd452bc6a913dd 0xb2450281c313e2 0x35cc06182a91342) (w 0x2a9a007c0bd001e 0x64409b804b0736 0x355c4468883088a 0x12cc1a58b32817b)) (q (w 0x227c0d580bd10ee 0x41c58040bd92ca 0x227c05e879d0e6b 0x2f6007844512ca) (w 0x104424a83f30985 0x62c0c3845f0c12 0xd2c33589010ec6 0x1bd437686f31602))) (q (q (w 0x111407f8a8b116a 0xaa427682db1082 0x117a261c1dd02ba 0x195c4808125078e) (w 0x22d437a86ed183a 0x1462684c44501fe 0x1bb444181ad1172 0x17fc45a89e30ac2)) (q (w 0x227c2528107066a 0xd045e98b3314ea 0x34246ab82dd111a 0x210c0ee84c310ee) (w 0x3c407680f50f3a 0x180c1b0800f017a 0x286c25a8baa817b 0x16a43c644c3888a)))) (q (q (q (w 0x29645a186090822 0x22e43b1836b0316 0x6b412386b50cd6 0x1bd437686f305f2) (w 0xb241658993095a 0x41c44f8a8b116a 0x4f43ce834b15ea 0x21dc42082a91106)) (q (w 0x357209ec7bb0986 0x6b44bc436b858a 0xdac4f185ff9106 0x249c0ee8af5113e) (w 0x355c421888d00ca 0x11140d580f301d6 0x10440148bba86d7 0x117c30480130286))) (q (q (w 0x1d8c09281870316 0x1bcc32b866b1202 0x12f425686f50dda 0xd2c0838a8b116a) (w 0x1eec09e836b0f3a 0x21040078445017a 0x77469d82da8053 0x248c07680f51086)) (q (w 0x2f601488a10552 0x4f615481ab172d 0x3ac3ad891b1085 0x4f6154813d01e6) (w 0x2fc20d5c4bf1515 0x227c2e08619093a 0xaa423283930356 0x12fc691436b81fe))))) (q (q (q (q (w 0x264c0df889f1aee 0x77c16b835d128e 0xaa422280ff06d6 0xcf449882a9172e) (w 0x3da19ec7bb06c2 0xdae23280b714ee 0x41c4c981ab113d 0x26b457681bf058e)) (q (w 0x4f43ce833d06d6 0xa445080bd0f76 0x472014c2a9001e 0x75c16b825d1a9a) (w 0xa205ec2a9063e 0xb1405e40298a96 0x4bc2e340bd81da 0x6ae0798a76827b))) (q (q (w 0x2dc001811301ed 0xb244c98a50858b 0x22d417a86ec867b 0xdae0df8d5085eb) (w 0xaa41648d0713e1 0x1bb44808a92893b 0x186607f8445116a 0x18646a88b0f0239)) (q (w 0x2f44f181bf08ca 0x2f607680f108ca 0x7744f1836b0da1 0x22bc57682db063e) (w 0x127407680f5017a 0x2f601482a9001e 0x75c2e78acf1141 0xaa417c89ef0bde)))) (q (q (q (w 0x29ac4a687551262 0xdae5b4889f097e 0x2dc16281ab1085 0x208c3dd836b08ca) (w 0x35444a241ab888a 0x278a162c32513de 0x6ac162c2c51a86 0x1cc20d5c2a91046)) (q (w 0xb2450289ef1aa2 0xaa452b436b8552 0x280c09e80f6893b 0x18641b580b7093a) (w 0x16a40ff413d8356 0x25344a987550bde 0x209425f8a6b0dbe 0x6ae22282f91326))) (q (q (w 0xe4c05c89e50441 0x280c4f186d1037e 0x1ea440e833d0356 0x72457688af1aae) (w 0xb1415482db03ba 0xaa401480bd027a 0x82a007cd73001e 0x29244cb402999de)) (q (w 0x2f62c285348173 0x82a09ec4c90e9d 0x29aa0d5c28303b2 0x10fc28641d99442) (w 0x1b9c44e8d6e83ff 0xa0c22287c3111a 0x279c5fd85a4858b 0x804373888d0b0a)))))) (q (q (q (q (q (w 0xab407582cb035a 0xb1403580651086 0x11944c983210506 0xb1603288428403) (w 0xcf622288ed13a5 0x17ba1b5c19d18e5 0xc7c16745598ab2 0x24fc565461981e2)) (q (w 0x240c4e9478d956a 0x23523d4c4b51436 0x35641ea47c391fa 0xaac0df8220913b) (w 0x288a155c2c9059e 0x2ac422c48ed8966 0x246e645845891fb 0x248e3d3832f0fed))) (q (q (w 0x4aa49fca0d0255 0x65462949e595d6 0x262c1348cac93cf 0x87c326426993d2) (w 0x2b2c1998200843f 0x111445a86ed1202 0x27c64a689d28403 0x1d3a09ec4cf0279)) (q (w 0x2b2a506c4df09ca 0xca44418a218736 0x23f61cd88fc9493 0x1b9c37689011645) (w 0x14441cd8445166e 0x117c15b851a94a3 0xade48088b90d46 0x233c20e8d3d0051)))) (q (q (q (w 0x77c625876f055e 0xefe2c583be8053 0x7240ef85691119 0x2a4e3828bd094af) (w 0x2292558c39b194e 0x2a6c1c747c38f86 0x2bae06f84c2956b 0x22d2591c4451831)) (q (w 0x7c5158ccd1186 0xe6c47d88a4972f 0x111405c4bab888a 0x12ec255891897a7) (w 0x2fee158884297e3 0x3592289c7290a25 0x25fc23383a919e6 0x1d743af84ab1202))) (q (q (w 0x265c470810b021a 0x210422287299602 0x31ce007889f0612 0x294419e85e70a2d) (w 0x1bb445c85110736 0x22344418445166e 0x1ac00780ff1026 0x31cc450889f0eb6)) (q (w 0x80a528c8230f3a 0x3a442181dd0bfe 0x64438081370186 0x204c446869b0f76) (w 0x17fe4d6828d088a 0x220c1cd871d14ad 0x312c16d888d075a 0x1ac03288430562))))) (q (q (q (q (w 0x227c00785ff0096 0x21dc4118c731142 0x220a2ffc79d14a2 0x1c7600783091562) (w 0x17fa528c6211a1d 0x17fe44f88230e3a 0x220a38ec4450e69 0x49c3278a578f36)) (q (w 0x3c08380d90612 0x17fe41185ff113e 0xe9c1d6876f1119 0x230407f876f88ce) (w 0x2c4425f86df1516 0x11144dd87bb01be 0x1eea545c79d033a 0x173c52e8ab19ad6))) (q (q (w 0x10c44874b118f3a 0x6643dd877d136a 0x22844b1890f831e 0x2a2c43b84b31622) (w 0x227c007879d088a 0x36424945ff8bfe 0x17fe2ff800f1517 0x17fa200c40106d1)) (q (w 0x274437445ff8a96 0x31ce38284f29623 0xeb431c4c8b994e 0x33be25f8780995b) (w 0x2eea2d3c5610b4d 0x312a1d9c3b50766 0xb8a1dac70117f6 0x62c304840b04ae)))) (q (q (q (w 0x1bd4379866b0ec6 0x307460188b507de 0x102e1a58b2b088a 0x1c064a085b10581) (w 0x2eee26384cd0e9d 0x12540a582fb06c9 0xd2c0c58187013a 0x431d865b00be)) (q (w 0xf2c1e883af0c36 0x19ac48086c113a6 0x1bd437686f10d6a 0x7a422288a1116a) (w 0x109c07080cf1082 0x17fc268839b0a12 0x3c06f87bb0322 0x17fc47588770f3a))) (q (q (w 0x21dc00780df0f76 0xed4553888c80bf 0x16a448d409d8096 0xe6c2ff8a590b9a) (w 0x164c29c463b888a 0x1f3c3ad847719ae 0x18ea1dac3b50a92 0x1bcc48088b90ec6)) (q (w 0x11de45088b50dda 0x90c087808b0eb5 0x137c3a7819109a2 0x1eec02f847709ca) (w 0x17fc00780c301be 0xbd202fc8770f3a 0x17e02f8243888a 0x31406f89670f75)))))))))) (q (q (q (q (q (w 0x208c45a86ed1202 0x17fc007844500be 0x27409b405f8f3a 0x64406184451522) (w 0x3fc1cd80df0f76 0x3c3ce887700be 0x1b7c460876e813b 0xbd6222839b08be)) (q (w 0x17e04e805f01fe 0x180404ec56d0441 0x1bec182840a88ef 0x43c24585a08817) (w 0x30c276846515de 0x122e00780df0f76 0x2e5c1e8802b0795 0x11141cd89d30862))) (q (q (w 0x1bb437889010d82 0x6343be8841116a 0x122c00780df0f76 0x164e00f8a2a8917) (w 0x16863ad806b1025 0x17c3ce848b0485 0x1aac33381888487 0x24413a848b8296)) (q (w 0x189c310868b0cb2 0x43418282fb1656 0x6343be86fb0696 0x228457587bb1082) (w 0x18ee57780e1019e 0x3fc27684650186 0x85c1af4659801e 0x16ec2ee81ef05b2)))) (q (q (q (w 0xbe459984a50bfa 0x228432c86fb0696 0xd8407f85ff001e 0x26b419b8b9c83df) (w 0x17fc00780df0f76 0x223232cc1ef01fe 0x26b42b68d4f1756 0x19640f780ff0bfe)) (q (w 0x1eec25a890e83df 0x208c2228d6b1aaa 0x17c12180ff03de 0x220c3ce85ff001e) (w 0xdea02fc00f1516 0xa5c2b681ef9aa2 0x21c22ffc6010487 0x173448d465997ee))) (q (q (w 0xade48088b9056e 0xe6c15b86ed1381 0x1dbe1d684450a22 0xade288839b056d) (w 0xadc409c6ed1149 0xdf412e823691d7 0x24f24b3c3831237 0x1cea4e0c1b50736)) (q (w 0x129422b86010ac2 0x17142a3879695df 0x2fee276848c972f 0x246c5544cf388ca) (w 0x34bc48dc19709a2 0xad469a832f19e6 0x2fec2e34cf38b8e 0x6d44bc4bfb88ca))))) (q (q (q (w 0x2e5c679879512f3 0x359a5cbc4450f0a 0x37c679c5c50a8e 0x2b82683c54b172e) (w 0x51c34a4d098862 0x57466983eb1ac2 0xbe430084a519e6 0x26e438085610b52)) (q (w 0xe2c2f281b50e76 0x1b7c374863509da 0xe6c22f86e5158a 0x1b943608ccd17f2) (w 0x1714222839b08be 0x1c062a3887c8d2b 0x196234ac5c50d2a 0x171468386950a8e))) (w 0x34ac54b172e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,6235476935654773530676),(13,130868728892618215167950853),(15,15089819494550180372486),(17,66498963705999737574629509),(18,9334921795541388165266),(20,1044962121505644694),(22,157234323734535),(26,124824173590529663033212935),(31,122607224676495),(36,126457663250599),(38,815204864639705113),(47,9150346227178059522133),(58,386578382959305069783817540949021120692241),(62,9887945740058838016004),(69,544759511306622050728527675525),(78,139104127238318),(86,62870636594528677679235088),(92,4686035992509906731073),(94,1044962122311000230),(98,1531279404348096532),(113,163423802254450953630540414980),(115,2398355985746165415956),(124,98966516727957),(126,15385147564608570695757),(129,129661205300309603727384597),(136,968373436022988947),(158,1117016417478754461),(164,1139547607808778304),(167,66196437058138960729112723),(177,462801633332184016474644802299873380966406),(189,1071984268623061157),(210,972895727750684820),(211,139101979811997),(212,32038858743756181790359570),(213,1044931332159897735),(216,89464348029149190027550728),(222,7221260807318735326679160785797124),(229,89464347790448513903558663),(233,886453928013460645695354896390),(234,1324114368627269638),(236,37782068178760806374227988),(247,106115489988780),(248,8302025743848535761041),(252,972895731106496665),(253,572025878662881333),(255,1013430876934242449),(256,42041865852465047077193012747746967574),(266,307041168527758110209454997532),(269,12618469267208731410519),(271,1265568125979082774),(272,12483674284),(281,3189150858068607332284356867988735923851411460),(283,1139531664621707438),(289,1139541010806177961),(300,126941269622481847775969294),(303,140204712665248),(305,13825794191),(306,140204712566952),(308,1148557009979424988),(314,175926222905361),(316,14610298719827592028177),(319,32038895664264827462058000),(320,123708011520157),(323,106115624304815),(325,106115355779241),(327,106115355779217),(338,257522057164172478927826354196),(339,12027736550504854511622),(341,846776247426293908),(347,1032518461159484468185417793589),(348,11806208970290171781141),(354,9150346253019401756804),(369,63473212927219888730776961222961381420),(370,140202632290485),(372,124826092160020613624643610),(378,74959636491199397942173716),(394,269902967459890680502558244892),(395,1531274456948449348),(397,106115557081245),(398,139101174309024),(399,103915996954781),(401,139100905914525),(413,1135012671898681519),(414,3800484193329906098198),(415,1135011022027219100),(425,140200686117036),(433,572025878663102529),(435,792370484953813609180878397446),(437,9335065917328211648665),(453,548888),(454,1613956),(455,109411205955716),(456,116008275722372),(457,1884387),(464,126034354081518715711144013),(465,136904298537113),(466,1639378441399271468),(473,2150190460839210870385628521054212),(474,344406966077647863615208094261266225504390),(475,1765480330611507246),(477,8191327264457945718919),(479,9408915964910768808070),(480,126457663250566),(490,15053020595190753755202),(492,112709740839044),(494,436899745752383536),(495,113809252466820),(497,1328598175166021636),(498,120406322233476),(499,4686036005155767115863),(500,37782658488111102899331101),(502,15385052987366054699085),(509,129661279064764051601522700),(511,130857454641328),(512,2398355985746165399560),(517,2576128492271751886425419048984598),(519,227057674862654),(521,15237506044828867674126),(535,15385147562957692182545),(544,1531274456680013892),(550,14648255073431129866244),(553,8080475631340185878675),(554,15384967400829514850329),(557,29319845718424222238801940),(560,15827720793143261036564),(565,188022327492615),(567,436893145997934600),(571,1139531664621781166),(581,794842737812190156174387200014),(585,47834460266516),(587,15385134047211947704346),(590,106115557138601),(593,1139534415481462938),(609,436896998315237396),(619,138553499295900),(621,23623114769),(629,2109625644956453574016408477933609),(640,32644834507279763107266628),(649,32947139744644019507281964),(652,13134568226422474448932),(657,13208364209916567371863),(658,13208364209916567396390),(664,136904701436071),(677,2039977),(684,37783433323425292444385340),(685,11363649245956354228265),(686,31434469656952309457125384),(687,126457663250575),(691,1648378493358686254),(692,1612345298226176038),(696,1148556459015676111),(702,188023401275417),(703,139100369068205),(710,140203236270255),(711,1144045712428351662),(713,2150175606465360032561456377667590),(720,9408956497304394866839),(723,127555160875089),(730,1927607717301207090),(740,136904768675993),(745,1711436584052072507),(752,140199679328406),(753,1144052860663316666),(758,14020088513049668362285),(763,2398355975300804935697),(767,1139531664957341865),(774,118209446748295),(775,1148554809144172725),(780,815247201072816281),(781,1751936540138848260),(782,3481897),(783,1769950938648330244),(784,1787965337157812228),(785,4612100396326377136148),(786,1878056576125411410),(787,1823994134176776196),(788,1842008532686258180),(789,9924825742699498405954),(790,15385147558008749203476),(791,228700096462856),(792,562997787881807901),(793,1769972931565568044),(794,3547445),(795,14352044320389790793794),(796,436899747228958790),(797,1557201065615054119467640624792165853831649888076478734357),(798,13134568226422340083780),(800,3350797),(802,3481873),(803,3547409),(805,886453928013460644046087454743),(808,3449113),(810,3514649),(811,3547417),(812,1121522761320939616),(814,3350811),(815,3416349),(816,1842030525603495980),(817,3514653),(818,3547421),(819,3383583),(820,3726634162790315827222),(821,3547423),(823,3252517),(825,32040297616812779986280454),(829,3726656680785969577992),(830,2433305),(832,3547433),(833,14499618272979467206722),(834,1139514621720789020),(835,1783483730447679532),(836,14942340130748496445506),(837,1819512527466643500),(838,140200686010518),(839,139646433140805),(840,262472305868950137102397882384),(842,5132066182197944915223740057821208),(844,463918593126637590),(845,4612149937023467560989),(848,31434469665959508711882760),(849,1878068121400131634),(850,572017630178164784),(851,869294245563105428),(852,106114818891945),(858,3547457),(859,3318109),(863,3449161),(864,3481929),(865,3514697),(867,80273342496875),(868,756685010740740136),(869,14610298737421724516418),(870,80273342496868),(871,80273342496852),(872,864771401797632064),(873,1134987379439861884),(874,963850593599782998),(875,1035908187637710950),(876,1783493629475127345),(880,2941269),(881,414379000178720788),(883,3800484190580992409622),(885,16040476847),(887,140204712632501),(889,3514711),(891,684627416702812184),(892,1008886589873487968),(893,572010483352567861),(894,970634455147771775115824529414),(895,981897982156111924),(896,136904834859108),(901,3514721),(902,881506399244266231986032812052),(905,126034501659974905484714052),(906,3121509),(907,127006345150639),(910,4686035992510108016665),(912,3449191),(913,3481959),(914,13245217146973293191193),(916,21104029996755581542543990939839856693),(920,104465551450281),(921,1783486482179801134),(922,4686035992509906690073),(925,107598382910851808959569961),(926,1860053722890649650),(927,126034354072493372836585513),(928,1134992872366907445),(929,51177427936563469212387987540404125700),(930,16980123808),(931,51177427936563469212387987541813526534),(932,815249400364433545),(934,436896997980028950),(935,136354073264332),(936,1148541614467629209),(940,1860056470931357718),(941,136349710737540),(948,13134550210374361849892),(951,76468395477318919682433077),(957,1387177408666705956),(961,140204712640687),(965,1071984270166507670),(966,5131915149887997962479697117462596),(973,15385039467769401614361),(977,106114617516182),(980,454916894383292445),(981,1035926876180766772),(988,34714633589413080599290772618992969846256446783492),(992,8302003195060381991060),(993,4058752127208975425618),(994,14094852773213029195798),(995,31435871794173688448458793),(996,12101519022650443505689),(997,1531292599561445461),(998,972895727750684807),(999,9335115477817450897565),(1000,12752216230),(1001,140204712763580),(1002,37056632180424777868648959363538632844),(1003,8560104498502420471974),(1004,12544348973408069525524),(1008,1013431976714764495),(1015,3991977687542609296293890848450006720660520964),(1021,1148541614803321039),(1028,2150098845719447346883892655210500),(1033,228705331503186),(1040,122113314174702019414540329),(1045,139103321989265),(1047,14020088505352482988085),(1049,69826370871344),(1051,7047444454062500708488),(1053,1144019870616453270),(1054,1139516820744896672),(1055,107598235323386772274356229),(1057,136349240836228),(1059,8117436686677363105945),(1061,136901278089268),(1067,107607384921959781234384973),(1075,1338760365869130634451910846971913),(1082,12101532530699741241369),(1088,1585320400853270605),(1093,14905541226988472623148),(1098,1139540463197888669),(1100,1071986468787191953),(1102,2150158272886700134584116373004294),(1106,188023401275474),(1107,1540287703248683087),(1108,2892057),(1109,18858385500),(1110,99517413433477),(1111,12752167062),(1112,846776247090651269),(1113,210015244755006),(1114,188022327517206),(1115,210015244410942),(1116,3416421),(1117,154487222747158),(1118,391851652166107144),(1119,11363577188362718978073),(1120,3383639),(1121,2810185),(1122,3416445),(1123,209463475404880),(1124,4612235516962065317968),(1125,563017030879158364),(1126,563017030409396301),(1127,1071984270166614182),(1128,140203706269907),(1129,140202833731774),(1130,13208364209916567396439),(1131,154487222845462),(1132,188022327238678),(1133,140204713017564),(1134,1531274456680013844),(1135,3383679),(1136,572025878327337020),(1137,11363464594523139842073),(1138,11363568183911840456729),(1139,188022327394329),(1140,13208364209916567396422),(1141,626429095750196590038492004405),(1142,37782510914158511343714324),(1143,3394592769464081088532),(1144,209461327659056),(1145,1148557007965921461),(1146,194069641347094),(1147,572025879535558741),(1148,572017632325795902),(1149,1544781406935744532),(1150,32644834507279763912695890),(1151,13134550210373489418276),(1152,3416405),(1153,2892117),(1154,107606942200102011802394660),(1155,21542740048),(1156,2629941),(1157,119989023840511190087385094),(1158,193520556802065),(1159,5030515475225687802000155880341557),(1160,140204713017532),(1161,3137857),(1162,106115489931424),(1163,139104060145843),(1164,262470492037476332793191841836),(1165,1139534413736411293),(1166,972895730300797011),(1167,103366241001619),(1168,106115624304809),(1169,9334903780586948034588),(1170,1139548159443738805),(1171,104464947290247),(1172,262468981064678267941168398340),(1173,1139548159443640477),(1174,2150190453584585897409895756611588),(1175,689132662241525788),(1176,12617949332),(1177,105015844151461),(1178,3416373),(1179,139102986543292),(1180,139101979771037),(1181,626473226449374387265144651796),(1182,25692699239112873404039188),(1183,2398355979149095649288),(1184,257522057164249056065618214932),(1185,10920940892388331913241),(1186,104465350074518),(1187,17114325164),(1188,128150748948012475185659933),(1189,3579082728199984545812),(1190,3514709),(1191,9297843613625530097688),(1192,139102986403949),(1193,3383655),(1194,2941285),(1195,210015244476478),(1196,14161330326),(1197,13171443699621292458022),(1198,9335065933273479381197),(1199,15384967400829514850324),(1200,1139534412930850964),(1201,140200685936800),(1202,139100368904340),(1203,1139531664957341856),(1204,1044941227764793480),(1205,103366241173637),(1206,14020097521897922011165),(1207,226503757905980),(1208,869298093920936096),(1209,4686035995257544884284),(1210,106115489833105),(1211,2531625),(1212,257522661737839327821456285716),(1213,9335065910730000933012),(1214,1387154318989631508),(1215,3449175),(1216,3137879),(1217,175930383802416),(1218,468427692929744904),(1219,3837359667078345834504),(1220,468427692929761288),(1221,140204713033950),(1222,83572547723273),(1223,12544240884268098887705),(1224,180876173082704),(1225,139100905971886),(1226,56630687637529),(1227,210015244755009),(1228,1878069772278267964),(1229,563017030140919868),(1230,4612235510914415722556),(1231,1139516820744937641),(1232,12148048020),(1233,1535784652907249672),(1234,107598235332395619655786537),(1235,572024229395660862),(1236,572024229395562561),(1237,89464348029142593159110694),(1238,140199276650646),(1239,139100368904325),(1240,563003285574426694),(1241,1139534965237235890),(1242,12544222866021097578525),(1243,1711437685778513980),(1244,13134536697924198768681),(1245,12953321629),(1246,436899745752399932),(1247,139102986346669),(1248,30528513261086227143401492),(1249,4612235510912603635741),(1250,2398355985748044693540),(1251,2398355985748044693524),(1252,130857454665901),(1253,140204578291884),(1254,47833453633544),(1255,47833453764633),(1256,238045945298952),(1257,1531279404817883218),(1258,810733700538114069),(1259,106115489980583),(1260,436899744141484052),(1261,12101519014403300991001),(1262,1261030437330010129),(1263,98961751318580),(1264,4612100396326712680473),(1265,12617949348),(1266,3837283092686849622024),(1267,1013431976714281105),(1268,140204712902846),(1269,475423382946137693177195593753),(1270,12101532525202183102489),(1271,106115557138606),(1272,1932099771653857362),(1273,140200686035104),(1274,15385147558010427047996),(1275,3837359667078345834564),(1276,846840451219166216171825692679),(1277,153940822007828),(1278,2531609),(1279,1139531664957284520),(1280,2924841),(1281,12617949317),(1282,99517749108884),(1283,3791573151829986760260111021415741580590260245),(1284,180871340654600),(1285,31435207625806546081054728),(1286,1148554259522642124),(1287,92368640614409),(1288,3579082725447514095624),(1289,210015244238899),(1290,2793753),(1291,12544222866021097775172),(1292,153937466564628),(1293,193520556744733),(1294,153937466695705),(1295,15975263202941212065817),(1296,102768029566521019409801298),(1297,3394583760612538630164),(1298,27808430166937916458303496),(1299,140202632290476),(1300,1126004373065261210),(1301,123314344747336099095494722),(1302,1955580071587468181512),(1303,176473294159880),(1304,2398346971950914674710),(1305,153934379556886),(1306,1878069772278399068),(1307,1261037034399662085),(1308,10920927384338228887560),(1309,62870636653085369849487502),(1310,1711436584052031539),(1311,10920927384338228887577),(1312,257522661737848336671119294472),(1313,3579060210201176481821),(1314,32644834507276464908025892),(1315,563017030140600349),(1316,102768029836743599490506834),(1317,9298023808193998979227),(1318,1441187618913329169),(1319,115464960131174944595279934),(1320,262463238002884740209226858500),(1321,188023401275414),(1322,37782916814591228576940092),(1323,15385701496914625077273),(1324,210015244730433),(1325,1265562078530797588),(1326,4612235505416387600413),(1327,12544348967910376710164),(1328,12544348967910376710169),(1329,16711950551),(1330,314470321470415540720478142508),(1331,1544748417559986184),(1332,139101174472878),(1333,12544348966810663755796),(1334,262466865186185465618499870747),(1335,27808430103887521675116552),(1336,3137895),(1337,2040039),(1338,139650863194285),(1339,117657945956485),(1340,25692699239097478362071048),(1341,25692699239099677586669576),(1342,1013430327178879174),(1343,118761685827731),(1344,106115489857681),(1345,107606942200102011332231188),(1346,136353871487108),(1347,1148557008301646017),(1348,8302003222551192674454),(1349,47834460495897),(1350,869298644079460476),(1351,12953551008),(1352,761196308224704647),(1353,228706807980117),(1354,8560081978854747611269),(1355,3394583752915957219336),(1356,12544596665889882275860),(1357,13356122247),(1358,1116996073828835462),(1359,32644834507279762436161544),(1360,2109620688359891957056469400207368),(1361,1860043827621584934),(1362,16711999704),(1363,3837386685927465189384),(1364,106114684551325),(1365,12953493664),(1366,63140865368410444705342629295335899156),(1367,3394583752916225695752),(1368,1116998821802614812),(1369,10478165015064549236756),(1370,109413353537668),(1371,1013431976446255264),(1372,1013428677844263072),(1373,8302021240249377882269),(1374,1071983720075149383),(1375,1040455769877504071),(1376,9408965505607322312882),(1377,11945697303),(1378,3481957),(1379,972865490711134341),(1380,106114818891936),(1381,102768029566521018336034884),(1382,3579051193653321211912),(1383,140200686010534),(1384,68010268703105347361185942),(1385,3837359667078345818120),(1386,1139540460714762404),(1387,1044962122310688903),(1388,1139516820744831124),(1389,9408911461310067622054),(1390,139102985756733),(1391,140204511650014),(1392,12101532530699741241361),(1393,127005539614855),(1394,138546787295301),(1395,13208364209916567281702),(1396,1144019871287713966),(1397,436896998315434013),(1398,12148138134),(1399,59155777727555370786110820945139933205),(1400,1139548706582134934),(1401,4665489063924366846413394807013524),(1402,572025877857574941),(1403,106114617442454),(1404,140199880654998),(1405,8301827554674377588872),(1406,1032498818955718821412696924228),(1407,4686022481711024578582),(1408,4686035992509906690070),(1409,1144019870616305812),(1410,140200686035094),(1411,1148548759615291564),(1412,2924825),(1413,1139548159779242141),(1414,85772108734599),(1415,12752167047),(1416,187468410421256),(1417,140203706007731),(1418,136354877595719),(1419,17114579116),(1420,11275640973),(1421,1139531664621740200),(1422,103366643851432),(1423,1130522268155822230),(1424,31433842382078812268691464),(1425,463926293131092053),(1426,1116998822943662096),(1427,572025878663102526),(1428,1013430876934627488),(1429,572010485097603134),(1430,1531277205727518788),(1431,193520556793941),(1432,153937332346899),(1433,4685909894469320687636),(1434,9408956492909435797708),(1435,1540287703248683030),(1436,999919528229519510),(1437,108202698242201285109817351),(1438,139102986404027),(1439,1035932379846656168),(1440,53199119357155448965939336),(1441,25636626491),(1442,131403317633158),(1443,14647975849154721423385),(1444,103366241124520),(1445,210560637681686),(1446,1585335794821406800),(1447,208915598762076),(1448,140200685912214),(1449,114859759342597481028878381),(1450,37480722203628425615786028),(1451,126035128849273411609174061),(1452,4685909890619486216217),(1453,572025878663102524),(1454,1603340298196131876),(1455,869294243817947236),(1456,89464348029139843910148101),(1457,139102919237789),(1458,1261054627659587589),(1459,869298644079050780),(1460,139101174407316),(1461,1148545463832150192),(1462,13134568226422474448964),(1463,999917878961815702),(1464,139101174407332),(1465,9335043396581295685780),(1466,37480722140567033904218156),(1467,25636626539),(1468,140203706032305),(1469,140204712886453),(1470,93091014645392451370721300),(1471,175934544551998),(1472,8264843990133075779605),(1473,14094897809208564785231),(1474,1040435979474034838),(1475,1441221708136063035),(1476,881451090740431394915691765796),(1477,153934379556884),(1478,175930249584699),(1479,12101532540045589946385),(1480,175926222913583),(1481,1148545463832068262),(1482,4462669911486872404462748424183956),(1483,42041886164584909403377682286746443800),(1484,1603340298196131908),(1485,140204712927439),(1486,140204712624301),(1487,140204712566957),(1488,13171443665532405186568),(1489,269902968788186869195566759980),(1490,1337604827618181168),(1491,194065480204296),(1492,436899743067717640),(1493,463926292795531284),(1494,14905446628855839596585),(1495,127558852821167),(1496,981902380337037398),(1497,140204444541154),(1498,136347831246941),(1499,16643858473),(1500,194072326029374),(1501,1139547060267884750),(1502,37782326446710080351486012),(1503,8153929308272551559176),(1504,196264503443464),(1505,193522435891229),(1506,139101979713693),(1507,680100175360483366),(1508,176481749901320),(1509,163279154626568),(1510,31433842382079911780335624),(1511,436899747094741012),(1512,193522435891285),(1513,4686035992510108057665),(1514,572025878663045180),(1515,12953534641),(1516,210015244755054),(1517,136904231796888),(1518,136904231796761),(1519,860257356205531228),(1520,15053002578593220976646),(1521,23623114831),(1522,13134644787616005505101),(1523,13208337187768711651407),(1524,108211847831768195333365839),(1525,1148538315999994054),(1526,12544240884268098854917),(1527,1121527164670107874),(1528,2535563671855448907461402672087084),(1529,16711868569),(1530,9335178524913900683425),(1531,16711950489),(1533,136899399000151),(1534,140203236270257),(1535,1837536825003573292),(1536,7708216907519667877398570030694465),(1537,436899747228958742),(1538,999917878962176153),(1539,140204712665278),(1540,572025878662783005),(1541,139102986404013),(1542,563003285439946781),(1543,901327947572963502295234478148),(1544,137454390231218),(1545,4612172460519632535612),(1546,815249400364433540),(1547,227054990303254),(1548,3800484193329906098258),(1549,1535784104560877606),(1550,4685909891720206098454),(1551,59490174161313986950119928489811935273),(1552,1860043277731553318),(1553,129754184147025),(1554,12752167078),(1555,12751912999),(1556,37480722203628425615786021),(1557,6936846554941240811728777253167108),(1558,10810269458237556883522),(1559,12654934865557425012774),(1560,814621372041491893030451060804),(1561,140202632167596),(1562,9335047910074916995096),(1563,3800484189481279455252),(1564,869299744060907697),(1565,1035925232349929606),(1566,1855540226450571272),(1567,881516070650823149021578166292),(1568,1531279404817883156),(1569,563003285842878486),(1570,14020966716625669070893),(1571,3394583752915957235732),(1572,3579051193653321211926),(1573,127005539770518),(1574,1261037034668236822),(1575,12544222866020157857817),(1576,3579060210201981927453),(1577,1013431976714305681),(1578,4686035991409254187037),(1579,11363577191111095369757),(1580,1139540462862344349),(1581,1139548159443738781),(1582,2924853),(1583,972895731106570390),(1584,1441187619047546897),(1585,136904768757913),(1586,999917878962176135),(1587,136904768757975),(1588,257522661737870855769774653481),(1589,9408852905719624155286),(1590,153933305790481),(1591,2039913),(1592,139102986592444),(1593,27918082140),(1594,9408852908468806017232),(1595,1071986467646464175),(1596,16711876777),(1597,999919528296767623),(1598,7563957791726800871560),(1599,136355080093737),(1600,999919528296767638),(1601,11141300371),(1602,1441256895997812796),(1603,8302007697010741919892),(1604,22951944259),(1605,4612122918174482530364),(1606,126035018141776923609833493),(1607,15235072150),(1608,31133566511758590756814889),(1609,1441220604597878837),(1610,119860593524820),(1611,815235655193903188),(1612,1013431975707672733),(1613,123314344715807602564980802),(1614,7261914758208941015404388179845157),(1615,1000352269719158944143560359977),(1616,572025879401341013),(1617,139100368904345),(1618,1008928926910300366),(1619,15385147560759206117436),(1620,981897982155882520),(1621,140204713033900),(1622,463924094107836498),(1623,792726454290980997),(1624,1013431976379072665),(1625,1139540463332106397),(1626,15089914069593136472110),(1627,23623114829),(1628,2150175605558518084890695901233196),(1629,4685909890619486216212),(1630,563017030140698653),(1631,175930383802428),(1632,1044931881915850887),(1633,1121515609998917656),(1634,1116979029519540358),(1635,963862685005815845),(1636,12876304794493026664514),(1637,20605184100368234344513846969725632540),(1638,12101532540046865457220),(1639,7121298999746992775313),(1640,122060287959187),(1641,9335115473968086614172),(1642,11363649242107862130708),(1643,1044931881915957381),(1644,139104060407987),(1645,85765463941141),(1646,8302025743298779947161),(1647,864795044384989340),(1648,14647012045846229434372),(1649,1648378493358686257),(1650,104465148747926),(1651,262470492295739758674184388614),(1652,13134536681430517702697),(1653,17614238568164229386743457245607403566),(1654,2150190453584401461496005454520324),(1655,5756068766866458976280),(1656,89464348029142593159110664),(1658,4612122914324849532953),(1659,118209446723737),(1660,1044962122311188615),(1661,106114818867350),(1662,12148064406),(1663,1139532208471277596),(1664,107598235332395620796637225),(1665,139101174407189),(1666,11363487112520941248532),(1668,12101532540045590077457),(1669,210015244230715),(1670,119688268305299409180672066),(1671,1783483730917580844),(1672,139098959151168),(1673,11363433064927097757716),(1674,940944446718610369150523506732),(1675,140204511576257),(1676,12101532534548031938567),(1677,869283249036984348),(1678,8265010639265696841756),(1679,139650124660884),(1680,140200685994144),(1683,981897982156013608),(1684,114859316620739711664037924),(1685,14905446628856040955950),(1686,6198808639032118452264),(1687,8264952076524132671509),(1688,1148557009240957109),(1689,13134550211474074664996),(1690,810733705034899477),(1691,684602124646391829),(1692,810731502521982997),(1694,12483698857),(1695,1261055727976554521),(1696,2150158270771006118245676999983148),(1698,68009198557727251195199512),(1699,414379000178352148),(1700,15385147558010829815834),(1701,11363649248705133297709),(1704,12953575596),(1705,9371648620262064889941),(1707,127005741097110),(1708,15089819494548301324294),(1709,8486317506811130593308),(1711,1648378493358686271),(1713,1013431976714690720),(1716,15101075613),(1717,106114214764697),(1720,1116978479696093205),(1721,12080980020),(1724,9371648634557662142485)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756143,get4 s2756143 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756143 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fe63d9818f1a21 0x1a542a58b970ede 0x290c5fc476f81be 0x152c5cb83ad1756) (w 0x21ba521c76f0d2a 0x290c5fb87e712f2 0x11145cb86950ede 0xadc40d46958a96)) (q (w 0x1dbe22288a50dda 0x17143b785471039 0x2de234ac6950edf 0xd4c60345978b2e) (w 0x251c3c14979865a 0x1e3219bc3370646 0x1c0440287838736 0x1c8c60f478d8a8e))) (q (q (w 0x1bb437888b90d82 0x200c4ef84670a22 0x290e1d684450fb6 0x1e34521878316bd) (w 0x1e0e2e285e5088a 0x1e3652185471009 0x1e0e2e287830652 0x2d7e40189df18d1)) (q (w 0xca441e84fd1635 0x11942e3848d16f3 0x20f43c64b978f0e 0x2e5c2e381330b8a) (w 0x1e0e34a854b0f06 0x1e0c0a4c1490fed 0x2dc16d46958d2a 0x47c5fd478383ce)))) (q (q (q (w 0x16c44a0478d8d2a 0x22d24e0c9c1172f 0xe6c4e04bf994ce 0x299c59b49c1836a) (w 0x2fe60838bf894cf 0x2fe25fdc38519cd 0x31a606c8c1f80ba 0x20ac3b5805917f1)) (q (w 0x31a606c8c690fce 0x2da43d3832f1235 0x246e60f80c301a6 0x246c2e38b790fb5) (w 0x11943c68c6917b6 0x1a5634a811f0a96 0x2cfa3c6c0d30925 0x301a48dc2d713ae))) (q (q (w 0x2b743864c0786ae 0x1a543b7470d8586 0x1a5663786950292 0x4a23b7c5db0bf9) (w 0x12643a74add93fa 0x31a60f28842983f 0x243c0c784b50f75 0x339e2228745121f)) (q (w 0x1b943be86c11a11 0xca441e8a210332 0x11141cd8ce71016 0x1a5402f87f10f3a) (w 0x28860ce8744907b 0x1a5441e879d10ee 0x63c0788ad8907b 0x1a5441e888295b3))))) (q (q (q (q (w 0xc745db87f0907b 0x1e72487c445121e 0x243c43b86951442 0x243e41e86950f3a) (w 0x664382890d0ef9 0x12d452489151202 0x2edc3f8836b10ee 0xca42228ad90f76)) (q (w 0x1a543ce890f1016 0xdae34a8893107a 0x1d60b3807700e9 0x28a203bc53f1105) (w 0x41c511483d8bba 0x2c6c2528d46921f 0x28a66a882d69447 0x292615481df133e))) (q (q (w 0x202a56cc1b51105 0x339e34a836b1516 0xdec679c99f1aa1 0x27f41614d07852e) (w 0x34462a289c093fb 0xdac0f48d031445 0x22321b5cce70652 0x17c441853f1492)) (q (w 0x224c673836b0fe2 0x1a54411436b8d2a 0x2ebc23b436b86d6 0x17f423bc5b70bba) (w 0x288e2bd86a48d2b 0x20cc4c182570915 0x45d6868b0cb6 0xbec595810d0c4e)))) (q (q (q (w 0xd2c37d840b060a 0x606780e115d6 0x32aa12bc2f90df5 0x2444245c56d0b22) (w 0x14662a085188cb7 0x1852419c9131425 0x32ac4a38587183e 0x24442fe856d0ad6)) (q (w 0x1bec4504a138bb2 0xa8c15087ee9493 0x18d44a982bd0b62 0x6cc46e86e90dbe) (w 0x24ec25282f9035e 0x176424585f91222 0x20d43808887075a 0x14f42228d1110fe))) (q (q (w 0x1af44a68a068fdf 0x340415b83ad0e32 0x221c448889b0d1e 0xade06c838b088a) (w 0x1eca46ec65b0b89 0x129419b87b50f8e 0x176446e848b0bf2 0x14f43f780df056e)) (q (w 0x299215bc5c50a8e 0x1f1e3038605068a 0x16a42eb8a650a45 0x1c8c3b18d050f8e) (w 0x1bcc25884a70c6a 0x229437186f50de2 0x344441a8701075a 0x29123f7c53d088a)))))) (q (q (q (q (q (w 0x21fc00048dd836a 0x14f422284a511ba 0xadc3f780d90716 0x24ee2b0836b0b8a) (w 0x3641c588890001 0x1bcc3b18a588003 0x17f42e68001114a 0x1fbc2a384451276)) (q (w 0x24ee1b585c5056e 0x18042528cad0001 0x1fbc2a384451276 0x95c1b585c5056e) (w 0x2012000c36b056e 0x14f42a380011486 0xe9c28040018b8a 0x1e5a12bc4270ac2))) (q (q (w 0x151c47582b78cb2 0x15144e080d90b8a 0x34e42494501888a 0x14044378bf70f2a) (w 0x14e41d384668927 0x124e00084928a03 0x2c2a3f7cb111531 0x1fbc4ea84d108ee)) (q (w 0x11de5fb87870a8e 0x14442528951153d 0x11dc40287ab16be 0x174401854513be) (w 0x22f223bcbf70f0e 0x161429c8107074e 0x2fe44ea832303c6 0x1fbe5fb87870a8e)))) (q (q (q (w 0x11dc3f78aa71009 0x11145fb878700ba 0x200c2a2880113be 0x2292000c0010926) (w 0x1faa23bc6df1182 0x171429e854711d6 0x43f487db088a 0x333468c81628003)) (q (w 0x151422286c3129a 0x2af41e541638736 0xe944d5842d0392 0x7c313872f175a) (w 0x2304360858313f2 0x132c36f86e50e9e 0x24e4577860113a6 0x1eec06780e10bca))) (q (q (w 0x19fc2228d1101be 0x1584680888d0a1e 0xbe46a585450a3a 0x26e42d882bb05f6) (w 0x58c34f839b0e32 0xdac0da88931082 0x1614376850082c7 0xbe4191873f03c6)) (q (w 0x14ea249c4d10d2a 0x1d3c110841b03c6 0x16dc2ed85dd0a12 0x17f42b685990b22) (w 0x140626889390c02 0x182c23383a90acd 0x9dc5d6888b0bae 0x1ce433a81d51356))))) (q (q (q (q (w 0x1d7468c801f0c4e 0x228433c86bd0dda 0xc8c19b873f048e 0x1514420889305f2) (w 0x1eec06780e10736 0x11141b58d1101be 0xe6c2a284930a02 0x1eec0b188770322)) (q (w 0x344406c879d01be 0x13aa0b1c51f088a 0x15140b1888d075a 0x202c3f88883088a) (w 0x15c59040018002 0x12240c8850c82c7 0xce6175833883ab 0x271a249c1af0575))) (q (q (w 0x12840ad44eb9066 0x14062738b388943 0x24a228ec5411349 0x8ac5ba43898712) (w 0xdc61b88c388457 0x38a2b3c5451a01 0xe1c1d940e38716 0xa62a48028870f)) (q (w 0x247a1d9c53f1939 0x14fc46a45d7866a 0x1cbe1cd8c908d2b 0x2bb239cc1071805) (w 0x7b461047ef81fe 0x31461b8a0b0dbe 0x111460d80c49067 0xcd42688b1a9117)))) (q (q (q (w 0x85c004878291ab 0x280c1648b4901ee 0x130c3da47838552 0x11945ed44c390e2) (w 0x29e2494c11f11d7 0x1c041cd89930fde 0x2bb44c947ef8b8a 0x1e0c3f78a6701fe)) (q (w 0x47c2228a7311aa 0x222a3f7c05d1252 0x222e2228c3703da 0x11144378c510f65) (w 0x24a41cd88329253 0x14f465184c3075a 0x11942e385c5091a 0x282a261ca73088a))) (q (q (w 0xadc1cd888b075a 0x14f42228a730f2a 0x13b43f78bf70b8a 0x3143f442b78986) (w 0x111445286ed1202 0x415b8a730fd6 0x177404e42b78a96 0xc8c04ec5fd0c02)) (q (w 0x130e02c812c8647 0x220a3f7c4d10645 0x3fc60b4833818a 0x111406282f50dbe) (w 0x220c15b800105eb 0x2e2c3f8488b856e 0xbd615b82f49253 0x31a2494c9290f39))))))) (q (q (q (q (q (q (w 0x2c0c16d896b01d6 0x3fc4468aed1326 0x24a41548469114a 0x1b7c32b88c105ea) (w 0xd8422280c50dd2 0x220c15b888b06d6 0x6ac42142f5856e 0xcd4458891f0556)) (q (w 0x284c6988caa8357 0x11145e742ab973e 0x222c15582f49253 0x1dc44642b7856e) (w 0x6ce0d982be80ef 0x24fa15fc4eb06d1 0x1cfc33c42f580ae 0x356c37387b289d7))) (q (q (w 0x11a446087031436 0x6b422285e514e6 0xd8458180ff1342 0x222e0618ca306d6) (w 0x1ec41a5866910dd 0x2c0c07f888b10f6 0xdac00083611946 0x222e47582b70186)) (q (w 0x9c413b8d0b0429 0x1d8c1a5836d06d2 0x36406981030d66 0x224c15b85e50f3a) (w 0x327a10ac36b0fe2 0xc4313834b1686 0x18e460186b511be 0x12d417c870f0e06)))) (q (q (q (w 0xb2406e80cd1436 0x111465182a90f76 0x210444982b70186 0x228410a800106d6) (w 0x33644588770fe2 0x210ac3211639 0x336066832184ca 0x71a445c0670271)) (q (w 0x268468f8a0514ee 0xadc06184650552 0x8f45ca493b8002 0x2d8c3008b730bba) (w 0x1e1406987a4927f 0x3345fb893a934b 0x1ed249dc00104ca 0x24fc49549c181be))) (q (q (w 0x30c495c33509a2 0x33600080cd056e 0xd2c33480ff1a3d 0x1eec00088830186) (w 0x22841b582b7019a 0x2bfa000c93b0642 0x152c00040cd820e 0x119407f863a8643)) (q (w 0x3643ce88930186 0x102e450840b10ee 0xadc06189651ae1 0x224c205463b8642) (w 0xa2205c8771082 0x3643ce84650b42 0x102c441853f111a 0x402f82b706d6))))) (q (q (q (q (w 0xb121b5c3211126 0xcd40d585d71162 0x6ac3d487ba8357 0x30c222863b1106) (w 0x402f853d056e 0xdac40588771126 0x166c28441ab8642 0x77c3ad83b519ae)) (q (w 0x13440c887cf0052 0x64429e8a9100ee 0x1eec449805f08ca 0x30c00081ab01be) (w 0xc8415b80d90f3a 0x2582014c3211016 0xa40d582b70186 0x80407f8d568357))) (q (q (w 0x17c29f888d0736 0x35c400088831126 0xc8401482b70356 0xa61a586088003) (w 0x15cc16f83410c11 0x3fc29b85390b7a 0x237c2338469074e 0x2cf411041ab9182)) (q (w 0x16dc2fe42019326 0xc8618386fa856f 0x235a1b5c34b057d 0x200a1daca19020e) (w 0x28b2205c7db0a8a 0x1c32284c05d036a 0x16860da89351172 0x246231dc8bb024d)))) (q (q (q (w 0x22a4093466984e2 0x1ea60c98aa88e1b 0x29cc3e7c00110b1 0xa3e14780aa9153) (w 0x3252458cbad06d9 0xed245dc4c7099a 0x88246bc2bd0b66 0x24d446b493b84ba)) (q (w 0x86a46bc1270c9e 0xd042b98539119e 0x6ac2d588b70c0a 0x1eb20d5c8df1182) (w 0xc3c345421b89a2 0xabc16f430f85fe 0x258615082bc927f 0xd0429d85bd05ad))) (q (q (w 0x1f1445b83a70ae6 0x230446f846908da 0xb0c112836e8a77 0x9ec0fb49f9860a) (w 0x282e0f18322940f 0x1cca509c64d1439 0x11b43e2844d081a 0x13c1d788bc881b)) (q (w 0x259e0cb89668e67 0x1cca37ec61f0df9 0x95445b41098212 0x103620687c508d2) (w 0x7da399c32f12cd 0x237c20642b98572 0xd145d6440d9182 0x24e23e2c36f06d2)))))) (q (q (q (q (q (w 0x1a0415c4967866e 0x192407242b98d6a 0xaea072c38b0c36 0x2afc23346498b66) (w 0xb1250cc8b70c12 0xbe439f42c580d6 0x32c06d86269437 0x25de4bb82c2945b)) (q (w 0x2392187ca2d061d 0x34fc1da864f126a 0x236415e43b581a2 0x193c32689351182) (w 0x239608380d1189a 0x1de2516c5af08cd 0x168432747798862 0x29160df82c69487))) (q (q (w 0x1df2155c2ab1015 0x2e741a94a6780b2 0x41c46b435392f2 0x15b411a85a294f3) (w 0x2f1a553c4171533 0x2af616b82d90392 0x4b255fc6350ab5 0xc1c06889fd93fa)) (q (w 0x2bbe62e82c295d7 0x161c6558aa71315 0x2bfe26f8ade954f 0xaa45b8896b038d) (w 0xe7c28d4b0b8652 0x2ce62a28b1b836e 0x15a204eca690139 0x23044a9846d1586)))) (q (q (q (w 0x2afc3934b3d875a 0x15cc3e186950b66 0x15142328ca51316 0x8064df8200957f) (w 0xf525a1c9c9128d 0x1d125afc42d0852 0x10a43444b738332 0x2e56138836c96eb)) (q (w 0x2e52503c05b140d 0xa241104b958692 0x1a1634289228513 0x28da491ccc90989) (w 0x16cc2ad405380a6 0x18166af8604973b 0x18225cfc23f0441 0x1a544444baf869e))) (q (q (w 0x9441db4bc78aa6 0x2f1c34a85690d06 0x3540638628876f 0x2f1e1948d068d2b) (w 0x22924f6c3ad13d9 0x237c4608a590b56 0x29a41b9873094b3 0xc1c1b447318b7e)) (q (w 0xf8e1f1864a97f3 0x309210ec21d0401 0xc3c2ad464b83be 0x73c0e685b319aa) (w 0x18d44608aa3114a 0x7362a0871b0e22 0x2a8a187ca590e21 0x306e34b8341184e))))) (q (q (q (q (w 0x2af459e834112dd 0x335458d80e492df 0x16b42d486351172 0x1c3c382810d0216) (w 0x151427a8c1d1352 0xdbc484855a9353 0x16cc4a04909860e 0x6d42a2839b054a)) (q (w 0x11c623889589283 0x152c3f6894110fd 0x15562aa885501b2 0x12942598b7b112d) (w 0x155c2a888ca92b3 0x1bbc32d455792b2 0x155c44b46ef8b8a 0x155440388550dde))) (q (q (w 0x21944498a6310e6 0x224a2abc7991136 0x21942ab889b97e6 0x256624188928aaf) (w 0x224a5bdc39b1731 0x256643289590b8e 0x1b1e08c811b0d8d 0x21543db839b1891)) (q (w 0x1b1e07f86c7135e 0x14fc2928a7116ed 0x312c16d88890392 0x21fc02687ed0d8e) (w 0x219443982a90aa6 0x328442a45258f32 0x21cc29288970aa2 0x224c2aa88068a4b)))) (q (q (q (w 0x1b1e4be845c8aab 0x6d4474895516b9 0x15522a9c5530a82 0x226c3cc89590a4a) (w 0x392292c8650aae 0x18843658d0d095e 0xfe403c40e58716 0x155e5168be680f3)) (q (w 0x55218cc31917ad 0x1ede05d82ef02d2 0x17f244dc1171901 0x176c28384a302d2) (w 0x166c1bd4169898e 0x1edc0aa860106a2 0x140c2518c810176 0x6842638507032e))) (q (q (w 0x131c2818507087e 0x16642e5416982d2 0x176c26385f90343 0x131c281816910d2) (w 0x171c43441698002 0x40b4889b0b33 0x17e40d0850282d3 0x5a426385db10b2)) (q (w 0x277c61f880282d3 0x55417785fc8343 0x2e1411041558bb6 0xcb460542ef9aa2) (w 0x12041e082ef0b37 0x2405d8153017e 0xf840cb80bf82aa 0x137422784a3098e)))))))) (q (q (q (q (q (q (q (w 0x113c1f080be82a7 0x2fe26e84c70946 0x2f5c2b68d5106fd 0x2fc197889502a2) (w 0x1ffa05fc1530946 0x21820a8c7fd0002 0xbe4096864f0f36 0x34402c85fd109a)) (q (w 0x1ffc3d787730f22 0x176c05f84c7124a 0x1ff205fc19d033e 0xbe43d6878f11ca) (w 0x176c26389250bfa 0x1d1405f8001033a 0x2fe2ed84c718b6 0x17740a9c28b06f5))) (q (q (w 0x24944ff832919e6 0x2de42e3885882ab 0x13f452142ef978e 0x15c2a085c70246) (w 0x67c3b887e310b2 0x22a44298851020e 0x1eb417787fd01a2 0xbbe3c78745032e)) (q (w 0xbbe177854b10b1 0xdfe4268a6310b1 0x17451c824903ed 0x46467d44a3836a) (w 0x96154899f004a 0x562177c2ef06fd 0x46416c80c106a2 0x17fa0acc2b108a2)))) (q (q (q (w 0x124270847b09fa 0x17ea1bfc31d1512 0xdcc1bf85b90486 0xc7462582d905b6) (w 0xdcc4a28a6886ff 0x2fd456885fc88f7 0xdfc2dd85bf08f6 0xb4c0a9437f863a)) (q (w 0xbdc1454153855e 0x14b41c942d386f6 0x289217bc4790b82 0x80c02582f70886) (w 0xdd416a823d040a 0x129427e82d31aa2 0xc742fd8bf50bfa 0x3fc05f828102ae))) (q (q (w 0x32bc122415382a6 0x17d423c838f0382 0x2742dc84f909fa 0xdec1aa8d5105aa) (w 0xc740a985dd0516 0x56408d828113aa 0x54e1bf80bf0502 0x1c20f841d04d9)) (q (w 0x13e427e8479071e 0x335c42142d3899a 0x15840d042f78a7a 0xe6c5b641a1857a) (w 0x240445c81a08a5b 0x299c092864f126a 0xa7c1698cd905ee 0x29a439881d705ae))))) (q (q (q (q (w 0x54c17c837306ee 0x5641bf80ff0236 0x20ac01280f913aa 0xbbc05f8281063a) (w 0xddc41e415394c6 0x2dba0d0c3750516 0x16ec5fa85fd09fa 0x46c30681dd08f6)) (q (w 0x90c1224281863a 0x168a17bc1c1195e 0x32a423f8375883a 0x133427c84fd09fe) (w 0x55c0d082430c02 0x57401280f902b2 0xc7405f85e51a8a 0x354417b82d502a6))) (q (q (w 0xc740ab81a106f6 0x3e40ac82810dee 0x54c6a2815d004a 0x60a16ac0bf0bca) (w 0x12b45368919069a 0xb0403a81b9097a 0x1c6c33586350cca 0x9b42968405011e)) (q (w 0x16443ca87971952 0x14f42b085490ad6 0xb5c66b8cd9053e 0x91c0eb82d301fe) (w 0xdcc534873108f6 0x44ac82d505f2 0x34d454387a10716 0x6843c3882b0ece)))) (q (q (q (w 0xa0437b831d02ae 0xbbc01280f902b2 0x17940a98d4502ba 0x152c4344025817e) (w 0x94177800100eb 0x23e2d08860804b 0x1ffa05fc4fd0e89 0x2fc3f2808f13fe)) (q (w 0x171429e812d0c9e 0x943c887e500ba 0x23e17780010b8e 0x30c06c8b690ffd) (w 0x23c43440bf8002 0xbbc0008791017e 0x2fe1aa809c811f 0x129454b839b1105))) (q (q (w 0x298c3f78d71017e 0x15c1aa808f05de 0x246413981ca817f 0xaf417f839717f6) (w 0x11742d98449088e 0x24d4480861d1a26 0x4b454b864f0ca6 0x13445dd87bb080a)) (q (w 0x36402b8841094a 0x8dc4eb82d681f3 0x54e2fe837b0b76 0x23c53185a11105) (w 0x55e02b812d0c9e 0x54c0ab83291015 0x298c17787331ae2 0xdea0a9c0bf011e)))))) (q (q (q (q (q (w 0x202c1948b0b0afe 0x44ac815301f2 0x1df405f802505de 0x1fc4415808f14c6) (w 0x2edc0478a63004a 0x298c01287f10f3a 0x158431e4025811e 0x240445c860108be)) (q (w 0x2ec40008c94811f 0x965108024817f 0x325207cc4390dfd 0x10e466e41538876) (w 0x56626e816882af 0x118a0c1c05d174d 0x195c06b812d0026 0x4e38289010e1e))) (q (q (w 0x6862c583b90a65 0x72e13b830b0ab9 0x974157828b06bd 0x27a211bc2dd05b6) (w 0xc44249426d89c6 0xac408c80c084e7 0x1ab465f428188a2 0x1d2409880ac85a7)) (q (w 0x136c12e8267084e 0xd7c60e8c970b8e 0x2af407f81130e06 0x213c42e883b14b2) (w 0x214c5fb8265042a 0x2b642882a906c2 0x1d2458c8837063d 0x24bc0c682cb0592)))) (q (q (q (w 0x136c5e187710f5a 0xad455e8b3d0e06 0x213a10ac8510552 0x216c10a825d97ee) (w 0x2132056c853015a 0x4bc502421597e6 0xaa416b82db128e 0x28144a38b06825f)) (q (w 0x7940f1852f192e 0xd5c40a41e38552 0x153442880ad157a 0x4bc2e281e310a6) (w 0x4be2e382150552 0x78e09881331a3d 0x2aac40a854b0159 0x171c09781e3042a))) (q (q (w 0xbb456040ad94e6 0xdf411a82211396 0x4be1ab858d0702 0x18e2132cc8f15ad) (w 0x22dc214842d1996 0xd2c4cb8c1d12ae 0x99e23686f30ec6 0x171416ac3370cb5)) (q (w 0x310c5f483b685db 0x1444176885b17ca 0x99c42e88510a7e 0x230445c87230e06) (w 0xeb423686ed0de2 0x21544148489109e 0x214c08b884d01fe 0xbbe2e387ad14e6))))) (q (q (q (q (w 0x9ec02d8ba503ed 0xeb447a8bc285ef 0x214c2e38489109e 0x45c42680ff14e6) (w 0x2a9c55f431d85de 0x122c3f189110bf2 0x2fdc2ec85c50a96 0x214c428831d10b6)) (q (w 0xc1c08b884d14e6 0xc7605687fd05de 0xc7442e86fb04b9 0x2b43fe82ef060e) (w 0xbbe0c789ba84bb 0x173c5fb8a47109d 0xbbc3d680ad0ffa 0x2f5a18ec25d102a))) (q (q (w 0x2cfc1c08377855e 0xd5c547833f12c6 0xdfc09885c686ff 0x2b42f2831d10ba) (w 0x97440a82ef14e6 0x171c0988744863b 0x97440a831d10b6 0x16c218898884bb)) (q (w 0x8aa18ecb730ee2 0x24244e2824b0686 0x147428c829f0732 0x6d418381cd12de) (w 0xf1c49681f2839b 0x147458d86770216 0x99c4d4830505f6 0x217437d830f14b2)))) (q (q (q (w 0x20a40e687ad05da 0x214428881b510aa 0x214c1d6831d102a 0x171429e8cc314e6) (w 0x213c2e3811f0fc6 0x152c05687fd17ee 0x10c461e41cd90b6 0x7243b88aa300b6)) (q (w 0xd5c1bf82dd0332 0xbbc3d68c0910ba 0x179412e80ad0ffa 0x214c2a183ad039a) (w 0x306c2ad422b94e6 0x6d44b7829f138a 0x8ac40a830910a2 0x97453988530a86))) (q (q (w 0x8ae05687fd039a 0xac41468a950d9d 0x97449382d919ca 0x335c36742678a9a) (w 0xabc1688d3d1982 0x2d1405442d18562 0x1b4106817b0476 0x5ee21384310ee2)) (q (w 0x13d43818b3d10a1 0x75c0bd8a7310a6 0x99c16882db03ba 0x8ac3f1854d04ba) (w 0x26b437d885c82f7 0x5ea11dc0ad0ffa 0x1ff4184823b051a 0x1f8c12e81cd015a))))))) (q (q (q (q (q (q (w 0x302442e417b8456 0x205417783570f5a 0x8ac3f1826702f6 0x213c0e680ad0ffa) (w 0x1f8a056c21517ee 0x2b43c7854b0d32 0x5ee056878f020e 0x4720e6c31b06f9)) (q (w 0x29cc4294215816e 0x31e20bdc17b0457 0x29146a8423b8906 0x97645782a9093a) (w 0x277c3ed840b10e9 0x16bc06242678ffa 0xeac1e542d19282 0x242a187cbe705db))) (q (q (w 0xf04240431d819e 0x185c2dc858706ff 0x10541e043c78c2a 0xb4606c82d0883b) (w 0x129423dc9510a2d 0x35c313447f8b5e 0x1374632448b8192 0x7c621f81f08927)) (q (w 0x13e62d585a911f9 0xaa45828045159d 0x19c03086d4808b 0x13f6063861e80cf) (w 0x34a227fc0d914f1 0x28f42ad452f918a 0x14ba2aec935118a 0x15045f4452f926a)))) (q (q (q (w 0x12cc451457f8a22 0x22e447f84588b17 0x2f2c0fb458d9202 0x2bc20c80a48b23) (w 0xc6a2d4c1930833 0x10a43a64285850a 0x33ec15782208bb7 0x14cc21084788beb)) (q (w 0x1745e58a3888f3 0x2dc05d81728a67 0x34418982c2816f 0x5f424d815a8177) (w 0x5d4525817c82b7 0xbe42d7847a82eb 0x240445c845508be 0x126e26e8c8088f7))) (q (q (w 0x2ffa2ffc2970409 0x2eb45c8463d8cc2 0x10b421486891232 0x174c62284f7165e) (w 0x195c46286b30e1e 0x196e259864f0caa 0x1f2c2e88c010bd5 0x12cc21684290d96)) (q (w 0x19de46289010e56 0x1ad46228d0f06d9 0x2eb433b84f70e1e 0x19de25988c50ba6) (w 0x1c1427b8b2f16bd 0x41431386290cee 0x2d1c5988b651466 0x13d2314c4b30cb6))))) (q (q (q (q (w 0x1cbc40241838306 0x22a33bc8030cb7 0x262045c3db099e 0xc34470426b84d6) (w 0x196e2a3865a87b7 0x2b320cdc19b03fd 0x298c0a841ff80ba 0x1bce2d989d28d33)) (q (w 0x1bfa398cbf30f0d 0x64c3b646ff8996 0x203423281508e67 0x1f6c02e8b1082a3) (w 0x277c627474d8a96 0x1e9c08f8d350e9a 0x5443ff87310ffa 0x145c50081f48e63))) (q (q (w 0x1584287826f0392 0x16745f785a50a72 0x134c37f41f58a8e 0x134e2c185850646) (w 0x14e42138bbf1415 0x17ea2cec54703ea 0x15841a086b516fe 0x276c54f82df0d8a)) (q (w 0x16741d384750a62 0x1ff4401840b13be 0x1e1c2a587db00ba 0x16f42db8aa5090e) (w 0x151c2698bef0a1e 0x20340a887ff0e62 0x7d4213826685bf 0x2a7c38983a70d7a)))) (q (q (q (w 0x32cc15b8561094a 0x102c4ef8bef0a1e 0x151c26987fd1006 0x174398815d0d0a) (w 0xb7c3fb8bf30f0e 0x1f6c0a887ff101a 0x129427841f58a96 0x1c2429685610c02)) (q (w 0x342435e86c11172 0x1a144ba876d0862 0x150c398815d0fee 0x152c3ed81f5100a) (w 0x200c3fe89df101a 0x15fc42b8b5485bf 0x1c240d88b2d0a5a 0x1a0448088b912a6))) (q (q (w 0x1b1435e86bb0d82 0x31223ac5110a86 0x193c48088b9181e 0xf543968d59025a) (w 0x240c59644d38d12 0x10b41d884d3165e 0x11d413389db0852 0x1e1c4ef805d05be)) (q (w 0x201c3fc84870ffa 0x20142a181510ffe 0x200c2a587db03ea 0x150c392852882a3) (w 0x5442e341f58a22 0x3e621a80f882a3 0x54440086991019 0x1ff425f865a82a3)))))) (q (q (q (q (q (w 0x1f6c4018d690f4e 0x298c3ff81510a9a 0xec41e642678b8a 0x98c01d80a885bf) (w 0x8fc3ea82dd03ce 0x171411084210b2a 0xac430a86130b8e 0xcfc59f85bb055e)) (q (w 0xa6c3d4838106f6 0x24a2210c35714e6 0xddc1bd44758966 0x200c29f884a86ef) (w 0x19da269c807001e 0x171c405453194e6 0x165622287388aff 0x1e9c21887331375))) (q (q (w 0x1f6c02e81ff15a6 0x35cc20581510966 0x7fe3fe880b13be 0x121c3ff872f1095) (w 0x12cc40181ff0f0e 0x15fc40581510ffa 0x20020ffcd730fb6 0x7fe40581ff04ce)) (q (w 0x99e55482851501 0x302142c351127d 0x31ec1e040c18566 0x109413542b397d6) (w 0x154027862084d7 0x8ce119836c8817 0x10962c384e91315 0x1da429683a11851)))) (q (q (q (w 0xe5c50b43a19172 0x167630286068aff 0xf2c1e8802b054d 0x35c1c484588057) (w 0xac408c82da8c0b 0x165625985948cb7 0x9a233bc29b1131 0x3bc04542698bb2)) (q (w 0x13f2045c191000a 0x101c2ab44fd81aa 0xbac11a893a8aaf 0xede28f83b685d7) (w 0x1a16080810514a1 0xa9234cc10119c1 0xa9622f85b30b5e 0x26ca1dec3bd19f1))) (q (q (w 0x44c57146ff889e 0x1cc608d8ae28e13 0xaa450285e11605 0x1ce651789828e67) (w 0x1d363f180010fc9 0x21a21bcc35706f1 0x24ca3b6c8590002 0xfc448c47a7855e)) (q (w 0xdbc1b485f30496 0xc522f9cc450ba6 0x12a465c42e185c2 0xc5665b84f309ea) (w 0x183462583c108f9 0x1816302846288fb 0x956459825517b1 0x279a03cc23100f1))))) (q (q (q (q (w 0x113c24947a989a2 0x54e21b81528927 0x27b221bc3b908f1 0x154417044798a86) (w 0x176e1d485da85c3 0x11322c6c39b0b19 0x9ec0b1444d9912 0xbd613d82f482c7)) (q (w 0x2bca3dbc3ef1995 0x36423d47d598be 0x17ce5a785f288f7 0xd446a8828b0fad) (w 0x2032145c1df0c96 0x2bfa325c79f01b2 0xac422947d78bbe 0x1f464a387d088a7))) (q (q (w 0x16dc4e5825b0a69 0xe3c1c881f884b7 0x21bc28e887083f3 0x1fbe0008850871f) (w 0x200e4cb8913197d 0x100a402c42d1101 0x20ae046880d8ade 0xdfe004811906fd)) (q (w 0xb3a41dc31311c5 0xc9c1be483d81e6 0x143455d81529097 0x1f820a9c19509a2) (w 0x102c16f485789c2 0x112418786cb0712 0x23ec59b4875888e 0x11140624881888a)))) (q (q (q (w 0x22662a587f2912b 0x2b3a44dc54519e1 0x44c0978ac903ce 0x25042d8893c8227) (w 0x11862d78460825f 0xe0c58e8933059d 0x474399484b9096 0xb24002800316ce)) (q (w 0x1e7c06180d3182a 0x223a08ec1510552 0x1b0423c88a394e6 0x2b9408e88950dca) (w 0x1e7c44c81e9110a 0x216c241886b17ee 0x2b940da812e823b 0x111408e80d9110a))) (q (q (w 0x2264241886b10b6 0x287a08ecbf70f3e 0xb444a086e90b62 0x2a0a097c0d9036a) (w 0x171a168c9011172 0x2e5c49e411d823a 0x238e08e889e9133 0x3052472cc6f113d)) (q (w 0x9ec35048fb94ee 0x2c14098811291fb 0x44e2e285c70552 0x1ef425a872f1145) (w 0x1fcc471887905de 0x2f6c412889f110a 0x228e44f88e308ca 0x268407f81ad0dcd))))))))) (q (q (q (q (q (q (q (q (w 0x12d43de80f10e66 0x2214447848d0e5e 0x21e423285c714e6 0x228c1b087f311c6) (w 0xe82373c89f02a2 0x1cbc3768575094e 0x221428888a50f86 0x11144228547111e)) (q (w 0x21e447287f3113e 0x171444f43a191c6 0x254c45383b68f87 0x1c4425384b11182) (w 0x223c44285670e5e 0x1b9c3e185470742 0x238c43c8445108a 0x227c2a587f3113e))) (q (q (w 0xede54689e28743 0x2ad2373c8e310f1 0x1f0e15480f301d6 0x1174223844917f5) (w 0x2fcc43548a388c6 0x229e44f885b0742 0x118c06283ef10e9 0x254c361894d0f92)) (q (w 0xe6c28887110e32 0x3141fb838887df 0x2a5a1fbc39b08c6 0x2c3c36a48e3897e) (w 0xc7c07a80ed06ba 0x30c43588e30f5e 0xe6c4d089e30dde 0x153c0da87ff035a)))) (q (q (q (w 0x153e0f4805d0a3e 0x188417c8d0d136d 0x4a414f80b5058e 0x253432b873d0eaa) (w 0xfdc1c486e90dbe 0x173c2888865105a 0xeac39288e8816b 0x2d21fbc5450aea)) (q (w 0x20b41f7852d17ca 0x1ffc02e854510ca 0xe6c1fb8511025e 0x101c5aa8516816b) (w 0x6c43e489db0b5e 0x22e430e86c1018a 0x194c25e84ad1202 0x205c0968a970c9e))) (q (q (w 0x1514416886b16f2 0x4bc3ff805d0736 0x238c0f4811f091a 0xe0a1fbc05d0736) (w 0x65c1938b1d17ae 0x21b42a785c48a2f 0x34cc41f81ad016a 0x144408f848f0a8a)) (q (w 0x2d61cd89db0762 0x58c114864100f5 0x12ec1ea868116c2 0x6dc23187cb0036) (w 0x1c6c38c83ef129a 0x1f244ed8407016a 0x57402e839b0a8a 0x20b44328a7310c6))))) (q (q (q (q (w 0x174504811f091e 0x6c28b88168037 0x7a4246812f0ffe 0x2354435401b823e) (w 0x123409787ff0036 0x1eba00dc1e9023e 0xe2200dc01b07ee 0x12ec348407b907e)) (q (w 0xc9c42540b58956 0x7a4026885f032e 0x1ebc06c87ff0186 0x1cca0dbc81701a6) (w 0xd840f482a911f6 0x30c09787ff023e 0x8a632b805d025a 0x1ebc026892b10bd))) (q (q (w 0x30c06c80d30ffe 0x6c2cc43ef83d2 0xfbe43583ef0037 0x15142d78be500f5) (w 0x188468689d280f7 0x276c203803100f6 0x1b14374871b0f92 0x32406b81b70452)) (q (w 0xfbc1cd8865105a 0xec45f2889c8063 0x35645f0407b8a22 0x12ec2d789d287ef) (w 0x9ec5e6448d97ca 0x123434186db0866 0x101c03d83f70066 0x1c6c3e489db0f96)))) (q (q (q (w 0x8a402686c50dd2 0xfbc00d81b70062 0x20b402e812f0ffe 0x6e1cd854510ca) (w 0x2b4a018c1df12d1 0x10c41cd805b0a8a 0x17342f7407b90c2 0x8a65a38d0e836f)) (q (w 0x16dc07c8b430c25 0x3e65d985810fae 0xa221f7c6eb167d 0x111406642898526) (w 0x203c38e87fc819b 0x1fdc0a8854701f2 0x3e65fb878703fe 0x1f6c5fb89cf0f0d))) (q (q (w 0x3e607c87ab0a96 0x3e607c8a630ffd 0x17b21fbc34b134d 0x1236185827711e2) (w 0x145e5ca891304a9 0x13ca220c4b30881 0x16ac4cc454791ea 0x153e27986390e0a)) (q (w 0x20040a884b30a61 0x121c3ff87fd01f2 0x134c3ed45318b8e 0x121c3ff87fd0a62) (w 0x12cc1fb44d38b8e 0x10a41d589f68a63 0x18a631487da8bdb 0x18a231cc44b0c71)))))) (q (q (q (q (q (w 0x1e1c3fc88070a96 0x1fdc07c880109a6 0x3e60a887fd03fe 0xee40a8c4e11961) (w 0x134e2e7853083ff 0xf4435c8407054d 0x4860908d59079a 0x3562314c2710d0d)) (q (w 0x102c096812b020a 0x2f8c59883d50d96 0x222a320cb2f100a 0xe9c2a340ef81de) (w 0x924127852a8d07 0x13bc1f885ea8db7 0x3e440543f1896e 0x107e20f855e81f3))) (q (q (w 0xc661be83190701 0x3e2277c4e5156d 0x13946b1455f93e6 0x17ae4f780f889cb) (w 0x2132375c32901f1 0x12d442d471d8036 0xbc617882208e4b 0x8bc0b0801500f9)) (q (w 0x1f62748b34802b 0xc4c4da85ab1339 0x12cc27b87051202 0x2aac08981e2845f) (w 0xe8442d41138a96 0x2aac07c41e390d6 0x1cf630782e489ef 0x2c5a3c3c4e71901)))) (q (q (q (w 0xddc48d47ab89c6 0xb9617280f886ef 0xe042ff82391aa1 0xa5c2a4891503be) (w 0x56e0ad81728473 0xac40a741738656 0x17fe453879e829f 0x1eb23edc1c51079)) (q (w 0x30ea3fbc4b30972 0x1fe61bd892117fa 0x22fa3fec9011525 0x34ac3e247ff85f6) (w 0x2b43c747c5972a 0x127e24f85e29003 0x178e279852f0e09 0x562403c0d90fb1))) (q (q (w 0x47443c480b8906 0x20f602e8aea901f 0x23a425c43b0a19 0x4b454b864f094a) (w 0x206c0978814811f 0x227625f8aae9117 0x34644ed8d591935 0x1c5e1aa8716917f)) (q (w 0x241246ac9f10d3d 0x253434e8ac50966 0x4bc3d948e58d3e 0x23c6097888491d3) (w 0x3e247ac9071305 0x41c0c1404d809a 0x25042d7889891f7 0x23fe47487809133))))) (q (q (q (q (w 0x2132445c88b0f11 0x11844dc417b82f6 0x25241618ac50d3e 0x12fc0da831301be) (w 0x15140da889888c3 0x33d402648998736 0x43ec83a09207 0x3bc03083908fb3)) (q (w 0x18d441d40ef8272 0x23143598b528273 0xe46185864f0caa 0x1af2117c431045d) (w 0x3e241dcd090b1a 0xe6c3f142c98592 0x241e44c884c920b 0x24263ee8d2d0fe5))) (q (q (w 0x212a38ec71d10c1 0x10a447c484b832a 0x24462e789c29217 0x13ca489c6b506d9) (w 0x240445149159772 0x10a42bd88f89237 0x249617d89c68af7 0x102a386c70d1699)) (q (w 0x1362494c12b018e 0xf5c281850b0322 0x297c1d044d987c2 0x133c425492b8002) (w 0x184c2dd8abc9097 0x4e43d2492f86ae 0xaa418d872701f2 0xfbc2c48523053e)))) (q (q (q (w 0x1fac288892f0ae6 0x1fcc539835706ee 0x283c54b4139980e 0x10843f384b301b2) (w 0x298c3f1890501f2 0x1fcc09c87e50e7a 0xfbe3f4853d180e 0x1712193c32701f1)) (q (w 0xfbe5f9878507de 0x1fac3f4853f0271 0x2c8a09cc7e514e6 0x1fa45fb87e70966) (w 0x1e1460387f30fc6 0x29cc3f587e50272 0xf140e9413987de 0x254c382867509e2))) (q (q (w 0x1b7c48080550c4e 0x263c5668101020a 0x74e29f8c49096a 0x1dac5078a09171d) (w 0x74c3d289bb0326 0x29cc3f5853f0fbe 0x18043f941d381b2 0xbe425285610bd2)) (q (w 0x22e43cd84630a5a 0xfbe06c853f1202 0x193c3f687df0c81 0x18f2210c7e30e0a) (w 0x59415e823105ce 0x108432f893502ce 0x91c17c80f901a2 0x27430087a513fe))))))) (q (q (q (q (q (q (w 0x15843f687f318b2 0xddc17c8b5a8463 0x8c42e789a70682 0x8c653981390fea) (w 0x1fa44ff85630fe5 0x1fa40e987e285cf 0x8c417380f907ea 0x1e145f987e48463)) (q (w 0x12e4482898f0882 0xc0c53242e78fc6 0x266c46686390aca 0x1f941d683e71196) (w 0x4e43fa85cf0fbe 0x29cc3f5853f0972 0x1e14118852c87cf 0xf9c3728bf3158a))) (q (q (w 0x135c3f4853f05ce 0x1fac2f284b90fc6 0x8c63d287e714e6 0x74c07c832915a9) (w 0x14b43b48561035a 0x12d44c786e5158a 0x14fc28887e3120a 0xb9e3c28a730fd6)) (q (w 0x27fc5c784a51861 0x74c4ba80f90ed6 0x1e1417387a5065e 0x1f8c3a6890517e6) (w 0x1f9c53987eb0a7e 0xb82173c7e90fe6 0x232c3c2834f03a6 0xd840c789a716b6)))) (q (q (q (w 0x1fa4482815d0b9e 0xb9c11887e30966 0x26ec09c87f50fce 0x298c09cc2e70462) (w 0x1e346b487a483a7 0x1f8c09c81d30fca 0x8c653187e483a7 0x4e40e98bf70f09)) (q (w 0x74e4b580f88273 0x28ec052803d0839 0x1fc2170c41f0106 0x193a173c7eb14e6) (w 0x514174432988aa 0xd3e21c895c85d3 0xf9e2c48c770c25 0x33d420ecbf30f09))) (q (q (w 0x107e3f181390fba 0x1f2c5f68c2d0379 0x1902210c9011172 0x17b4210864f0e0a) (w 0x1f7c482853f0a22 0x12cc53987eb0fda 0x1f8c20f8bf30f0a 0x107e3f987e907d6)) (q (w 0x28da210c0ff0e65 0x1c145e144558816 0x4e42108c0289af 0x12cc222842181f2) (w 0x107c3f287e30fe6 0x266c2e883868a47 0x188c06780e10a9e 0x1f743f685230612))))) (q (q (q (q (w 0x29cc3f583eb0272 0x1f943f187f30966 0x11d43f24387883e 0x148e07880f887d7) (w 0x188a1f5c0c307d5 0xfac1c3454f8612 0xe1e3f9841f0fc6 0x3e40788bc30f49)) (q (w 0x1f6448087050a9e 0x4e43ee87f30966 0xeea1f5c7e30186 0x1fd43c38d2709d2) (w 0x2424364811517aa 0x3e407980f101d6 0x121c3f184b30a9e 0x1f743f983eb0fca))) (q (q (w 0x3c606183870272 0x8ca08ac8af01f1 0xc2c17e86b50cd6 0x1c3c0098449088e) (w 0x12cc5e88bcf137a 0x79c0138b0d02ba 0x22bc1a08cfd15da 0x30c53987ed0fbe)) (q (w 0x1f8c25989eb0fba 0x3c407f87850272 0x2e8c51a40138fe6 0x2414214864f0722) (w 0x1c3409385ab088e 0x1f7c00988ed188e 0x4e43ee80c30fda 0x3c43c287e30966)))) (q (q (q (w 0x10b44a540138fe6 0x1f8c2598013072e 0x2c5a009c7f30186 0x27ac23982a9140a) (w 0x1f7425983630fea 0x27ac2e387330272 0x1e143f181390966 0x3c600987f317e6)) (q (w 0x8ce1f084e70565 0x266a156c2ad01f1 0x343a159c5d10952 0x26f41ee85e3044a) (w 0x300c086831d0612 0x1f7c259854f088a 0x108409c87dd0fda 0x1fcc3f184450966))) (q (q (w 0x4e07887e50026 0x3e2078c9010afd 0xcc407c41399406 0x7160e280f8844b) (w 0x3e20dfc1bf01f1 0xb2c07c42c7858e 0xcc645680f88597 0x3e2192c32501f1)) (q (w 0xb3c07c42cd859a 0x3d607a80f8859f 0x3e207dc2b501f5 0x3ac07c40ed81da) (w 0x3ce07980f881d7 0x3e20e1c1c301f1 0xcd407c42a98552 0xcce19980f8866b)))))) (q (q (q (q (q (w 0x3e21c3c96501f1 0x26bc07c439193c6 0xc7e18f80f88777 0x3e21f5cb0501f1) (w 0x281407c441f9596 0x188e4c980f88843 0x3e231cca9d01f1 0x2bb407c463d95f2)) (q (w 0xcfe15a833e8cbf 0x3e233acafd01f1 0x2da407c46c98e92 0x1cf65b880f88e1b) (w 0x3e23a4cb4901f1 0x2f1407c476b9262 0x183e30780f88f0f 0x3e23ecc8f301f1))) (q (q (w 0xdc407c47dd961e 0x44608880f886e3 0x3e219dc2b50675 0x2d8c07c47f3937e) (w 0x22b615a8cde8feb 0x3e2457caf101f1 0x25ec07c48ed9946 0x211e42380f891e7)) (q (w 0x3e2484ccfd01f1 0xad4697492f9a3e 0x127624e80f89263 0x3e2499c2b51a69) (w 0x347407c46a78d4e 0x186630c80f89277 0x3e248fc91f01f1 0x175c07c47838f06)))) (q (q (q (w 0xce615a83388baf 0x3e210ec21d01f1 0x97407c42018402 0x1bbe37780f884bb) (w 0x5d22aac2b50aa9 0x11407c4175856a 0xad615a864a808b 0x3e2325c73301f1)) (q (w 0xedc07c428b8516 0x1cce3e180f8876f 0x3e218cc31901f1 0x55407c47c38fb6) (w 0x3e608980f882ab 0x732089c22b10b1 0x3540d941cd95ee 0x19b40a1861a8367))) (q (q (w 0x24f61fe874e8fb7 0x231c4b644998932 0x13244f344b98972 0x1c5455648c789be) (w 0xdac450471596da 0x177c273861086d7 0xe8600083a08c23 0xb2a49fc1170c95)) (q (w 0x1ff44e949418186 0x220c1d084b3088a 0x2526193876a928b 0x21da4acc72f1105) (w 0x211c3dd495d9ad2 0x13da4b2c4a5097e 0x8e458a4969833a 0xfa406f87f111de))))) (q (q (q (q (w 0x6746b487bb097e 0x25a422283a10736 0x8e64a288771106 0x25ae6b48a7b0f75) (w 0x17c29e80310096 0x4bc44087f1111a 0x21dc44984450736 0x1e7406c8107128a)) (q (w 0x1da018c8830472 0x224c02f853d0516 0x11141cd896a80bf 0x1744a28877020e) (w 0x1e74018805f0fe2 0x25246b840318472 0x220a02fc1290186 0x1cf444f40318062))) (q (q (w 0x263c55084bf035a 0x1de2a2805d0736 0x55444f84b312b9 0x1eec1938675094a) (w 0xe6c327890100ee 0x17a03bc8830a8a 0x17e03b805d023e 0xaa4306863904b9)) (q (w 0x17c03bc7f1093a 0x21a202fc03110d2 0x21da03bc03100ee 0x117c6b489011526) (w 0xe6c5d087690b5e 0x1bf2094c54500ba 0x48406b86c50d02 0x227c16781ad0252)))) (q (q (q (w 0x210c28f85d701da 0x4141cd884103ce 0x24240e4865f0202 0x151402e81e9064a) (w 0x33ec198888300ee 0xaa4018805f01fe 0xc94061876a8243 0x8e615480ff19f6)) (q (w 0xc9409481ad058d 0xaa448481c919f6 0x247461b412981fe 0xedc01281ad0922) (w 0x223411c8129113e 0xaa40908ae31536 0x3fc32f811f1106 0x1dc018886900be))) (q (q (w 0x945ac88768243 0x1eec6b888e3113e 0x228403b805d0242 0x3fc08a83eb0682) (w 0x220c1cd811f00be 0x9465d887680bf 0x228408a8341113e 0x1de15481170d1a)) (q (w 0x21da090c4bf1665 0xd0403b812112d2 0x45c34688a1022a 0x1d7430340778552) (w 0x17fc25285cf0cea 0x1dc3dd88ed108e 0xd0432f85eb0736 0x45c34688a1022a)))))))) (q (q (q (q (q (q (q (w 0x15140f482a90f3a 0x6743e040779106 0x19d438284f310ee 0x30c38685ff12ca) (w 0xe6c0f4854500ee 0x45c32f85eb1106 0x17c3ce803110d2 0x210c07586a680ef)) (q (w 0x1dc3f8860d037e 0x197c67d85eb0f86 0x21a402f879d022e 0xa3a02fc2a90062) (w 0x1d3c038843b010e 0x4fc62f809908fa 0x11440ce84850936 0xac467d8219042e))) (q (q (w 0x1eea03bc1171086 0x4ec0618cc51976 0x1dc43b82d90682 0x210c158868d1142) (w 0x37c65d4087822e 0x26449e8a3a8243 0x108c51d4129842e 0x4a41dc8481082e)) (q (w 0x1c40a7808302fa 0x210c2288117026a 0x1c4662813680e3 0x228409087bb0656) (w 0x21dc16c83410d1a 0x196c0f3808700ee 0x210c1588cfb042e 0xac467d8291022e)))) (q (q (q (w 0x2ac2038c1171086 0xb641a080710242 0x1a34450807710ee 0x1c608b88430562) (w 0x1c144808c411105 0x10c406f84b509e2 0x6640c7877d0f76 0x1dc43b8071010f)) (q (w 0xd3417f82e880e3 0x24c31080a304f2 0x16cc2d58449073a 0x24044da84631146) (w 0x1c3c38287030c8e 0x12d406f843109e2 0xeac451407780b6 0x150c48086bf079e))) (q (q (w 0x13c444687050e0e 0x1dc4508b5103ca 0x45c42087f100b6 0x6643be8431004e) (w 0x63c3dd84b501be 0x227a049c19d10ee 0x80c604823d0bf6 0x17d411b88a106e6)) (q (w 0xb145a889270b76 0x24c30687a303ba 0x6740c788770f76 0x2282049c009022e) (w 0x1845a8877d00ee 0x2a4409b87f10076 0x24420815d01f6 0x15142c64077804e))))) (q (q (q (q (w 0x220c38281b501f7 0x12840bb84a509e2 0xf43be84810862 0x1fc4004813500c2) (w 0x20ca01ec48510ee 0x1c0c48088df116e 0x5e2030c4db0e0a 0x10c24084a10932)) (q (w 0x20c05280af0b52 0x30c030877d164a 0x3544195803d026e 0xa1423882dd0682) (w 0x121443b8009022e 0x2d0201ec0710f9a 0x10e10c877d164a 0x12cc030c745113d))) (q (q (w 0x1c1448083ab1146 0x10c402d84db1312 0x17d42a180c30086 0xec0f0888d026e) (w 0x9c01e804103ca 0x121443b80770f76 0x45c03880930f9a 0xd5c0e640278fe2)) (q (w 0x1dc3dd80271142 0x24c3e6848510ee 0x1eec6b5811700e2 0x1f34242887700ee) (w 0x9e08b80710126 0x73201dc21902e5 0x4dc00e803b1aa2 0x160018005198a)))) (q (q (q (w 0xb744b88745067d 0x228200ecd510bea 0x8d444f8c091a42 0x8bc592403b865a) (w 0xf612f8379113e 0xf44508c0900c1 0x1eec00e82190076 0x2b1c2428877000a)) (q (w 0x21da002c027022e 0x16002819d010e 0x7649a89010d8d 0x224c018800510d1) (w 0x2ae45dd850c800b 0x22e45c4858c804f 0x2cbc33440318736 0x1ab4382836d17c6))) (q (q (w 0xf61cd84608077 0x34ca020cbf710d1 0xc843d74043958a 0x1dcc0cc818d102e) (w 0x159c38c86c31a12 0x14f4430839b125e 0x171466181330262 0x29cc431811f0b8e)) (q (w 0x1d43f2804110be 0x1dca030c8690c06 0x1ebc361818d1a12 0x241c2b380df0e32) (w 0x330c430839b0dde 0x10442f811f0b32 0x21ac030886d0a86 0x29cc43180750fca)))))) (q (q (q (q (q (w 0x2644570406190d2 0x21842a184310736 0x21343fb8a7310c6 0x217c0c781990ee6) (w 0x21a403a87e50082 0x4c421085e080e3 0x1de2e382a90266 0x1dc184855d18e5)) (q (w 0x205c42688610966 0x10442f886900e2 0x1c603080750fca 0x1ebc3b984310971) (w 0x7ec40b818f0332 0x217c038886d00c2 0x3e42e340778082 0x171c5e88cc2810f))) (q (q (w 0xd2c45987630e16 0x21b408f8087102e 0x184020885f00e2 0x1a22030c86900ee) (w 0x1f145f48b2d100a 0x1ad44a9894d0e16 0x159c38d87110e32 0x218466185110736)) (q (w 0x47c41688650b8e 0x1d43f2804110be 0x1c64348a7310c6 0x226406f82d50f5d) (w 0x171c66185c510c2 0x21a408f807110da 0x1bca038c0750fca 0x239438c82bb129a)))) (q (q (q (w 0x218c42684b30ace 0x1f94020885f14e6 0x2184663886900ea 0x1d4038886b0612) (w 0x21a453988630a86 0x2502038c0750fca 0x24042c68c41035a 0x12d41548c7300ef)) (q (w 0x218c3f28543109a 0x217c03a886114e6 0x24e43480710082 0x1eba052c07111d9) (w 0x24e43580a50126 0x10442f84b31099 0x1041b1885e814b 0xab403340f9814a))) (q (q (w 0x1d4c0db40678d92 0x162441b8ac50c26 0x2c6417c831f1a66 0xaa416582c9035a) (w 0x1ec1cd877300ce 0x150c052806110c2 0x29cc43180750fca 0x2134020885f10d2)) (q (w 0x19e03885230126 0x24c03380f910d9 0x1ee03882a880cf 0x2184426807709ad) (w 0x1f942a18071014a 0x21a4539886300ea 0x217c03387af0126 0xe0a033c07b0082))))) (q (q (q (q (w 0x205c030837d06e2 0xd5418c407180ce 0x205c03885eb00c2 0x21aa03ac06700e3) (w 0x1d44268c0d0e8a 0x205c030804110be 0xbbc40b404180ce 0x10602087af00ce)) (q (w 0x1f92030c92106ed 0x1e44033c54b0e3a 0x1de020886900eb 0x1f9c03dc0130fe1) (w 0x8940e282cc8127 0x3e634c812a814b 0x1fc2090c0d90985 0x1214602412997ee))) (q (q (w 0x29f424983c08263 0x10b41e541338906 0x2bd41d0413b872e 0x53e31883a0827f) (w 0x4ce53983e10265 0x195c0b9c70b0c81 0x329c28a852e82ef 0x23142598309105e)) (q (w 0x63e402887482f3 0x1e142528bed13a6 0x1fb419a8bf30c02 0x1ec3f189050fbe) (w 0x29cc3f5853f0a22 0x1c444a987e90fe2 0x6de38c870b129a 0x253415280d90839)))) (q (q (q (w 0x1fac288851b0e32 0x7163f187e914e6 0xcd40db856d0e91 0x1ec482851b038a) (w 0x1fac3f4853f0a22 0xe420dbc7f114e6 0x7160d6807b066a 0x2fa4597880516a9)) (q (w 0x1f7c1f787050e3e 0x1fa429f85110fc6 0x29cc3f585e5083a 0x3640c7845e839b) (w 0x25343858bf30f0a 0x14b4388871912a6 0x7140dd81b9039a 0x24143ef87ed036e))) (q (q (w 0x14fc288807b0fc6 0x1fc453987eb0fd2 0x7141f7841c80f7 0x1ec35e88b91a66) (w 0x1fc453987eb0a7e 0x1ee3f489050fc6 0x63e3f4853f05cd 0x1fc403d8a630fcd)) (q (w 0x6de19a860080f7 0x34320dcc5e908c5 0xf3418780c90816 0x1b04391889508b2) (w 0xe8437686f11202 0x119c1d68511088a 0x63c5fb83ad0f0a 0x11143ef87ed120a))))))) (w 0x1f8c3f88a730fd6 0x24c3f4807b0fca 0x269203dc07b0e9a 0x6ee03d87e317ee))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,1116998820728315957),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,6235476935654773530676),(9,1135044006570106920),(10,1207024627612819469),(13,7895661374394757095449),(14,15384998935372755279892),(15,15089819494550180372486),(17,66498963705999737574629509),(18,16980385985),(19,76473708689114533082038432),(20,210015244632129),(21,812187197062890234389511913540),(22,157234323734535),(24,126035128849273411139510308),(26,124824173590529663033212935),(29,566247472794989957671287703643375756738601),(30,4612140928722553610269),(31,122607224676495),(32,14362550358),(33,15680200893645992788004),(34,140200685658164),(36,126457663250599),(38,436896446344929305),(41,1261037035473543173),(47,136352394551348),(48,126456790761660),(51,136903559659545),(56,963854438668697652),(58,136903560200278),(59,1753174),(60,1207024624592855044),(61,11275575336),(62,1148554259388358860),(67,136902150922292),(69,1013422626637553797),(71,5131915126614441855368617917579272),(73,138553498861608),(78,139102986444974),(82,6567820099297731452980),(86,16711360596),(90,2535563672762438451610998977085456),(91,6936696433976968110220),(92,4686035992509906731073),(93,11363757328497979400217),(94,1044962122311000230),(95,1139530566855147724),(96,7748474768760792842387),(98,1531279404348096532),(102,4686022481711225905177),(113,15717068780757343856017412),(114,20771337599837721755763337266649415684),(115,2398355985746165415956),(117,84122639949876),(118,86321663205428),(119,4381522933448164993406141788733585),(120,1878054376632369229),(121,84122639835188),(122,86321663090740),(124,14647975838706609225732),(125,15385039471619369934884),(126,15385147564608570695757),(129,129661205300309603727384597),(132,5838675975),(136,968358592548855860),(137,835668),(138,12751913012),(142,138555177050236),(144,1261054628464893969),(148,123706333667368),(151,454910295165706265),(152,1013431976379170969),(153,136904298946775),(156,12617556020),(157,12101532540046731223110),(158,1117016417478754461),(159,572004987136647197),(164,1139547607807819828),(167,47834460495901),(168,1013428127551504537),(169,76472860098354192147685460),(170,139102986444852),(171,8302025743298578620569),(172,1139534415481471191),(173,56826376431345253139759244),(177,31434469571377318393446417),(180,1139534415682822360),(185,129667624807785148856156185),(186,5111711971772292256281481385705525),(187,130882047757133743477243929),(188,126035128835760413234176053),(189,16711860308),(193,436893147071717398),(199,11275149352),(205,1013430876934185105),(208,9408884439714182652111),(210,972895727750684820),(211,139101979811997),(212,32038858743756181790359570),(213,15238055567002373709911),(216,89464348029149190027550728),(217,11363433067675876794373),(219,1139540462862049332),(220,102763306844201000429395988),(221,1121520013547995157),(222,7221260807318735326679160785797124),(223,95119098552372),(225,92919806599220),(229,37782769078483210838769672),(233,103366039478324),(234,9187491979583754051737),(236,37782068178760806374227988),(241,16913186940),(247,106115489988780),(248,1013430876934512785),(250,31133566412668950641164313),(252,7969961797884849471620),(255,1040455223410811033),(256,139102986289204),(266,963853893275656326),(269,1139534415614607388),(270,139102986395700),(271,1265568125979082774),(272,12483674284),(274,103915459944500),(276,5679337158002905149120721946222617),(277,16710942804),(280,1121520013548372008),(281,1148544363515281623),(285,136904298913961),(289,1139541010806177961),(298,210015244754991),(299,71636566447463096424087620),(300,126941269622481847775969294),(301,77078282337941882249027756),(305,13825794191),(306,8560329672984687091847),(307,106113610784913),(308,140204712902876),(309,16040190086),(310,1148557008301646014),(313,11363757328498919055401),(314,175926222905361),(316,14610298719827592028177),(319,32038895664264827462058000),(320,118207835963539),(323,106115624304815),(324,12483698833),(339,12027736550504854511622),(340,1466420),(341,140204713115700),(345,68725987041340),(346,9297843628468399939605),(347,139103456428220),(348,1072087508490764745174706987016),(351,4685765762786892619796),(356,103366039601204),(357,97867541938228),(359,103365100077108),(360,15385052987366054330388),(361,228706941935676),(367,12101532543344124690439),(368,69520577224711166858862737),(369,63473212927219888730776961222961381420),(370,140202632290356),(373,12819341489),(374,12101532543344930578500),(375,12953297049),(376,138001394286764),(378,2398355975300804952081),(379,31434469665966105781633041),(391,108210962388052657274740804),(394,871547570499917299768749309996),(395,1531274456948449348),(397,106115557081245),(398,14647097636781151133702),(399,103915527053364),(400,572010483352510493),(401,139102986289309),(402,106115557072948),(403,106115556941876),(404,10367453012780516810777),(408,95118292983860),(409,139100905906228),(410,139100905775156),(411,140204712632477),(412,7084410015748688412725),(413,1135012671898640437),(414,3800484193329906098198),(415,1135011021691519029),(423,1139534415682797773),(425,140204712665279),(433,572025878663102529),(435,792370484953813609180878397446),(437,9372062917890194972692),(442,1062963875161890992),(443,1035934029919518888),(447,8486502191235264528531),(451,139098758217780),(452,32039670540121858879045636),(453,548888),(454,1613956),(455,107602884456835000595554345),(456,12617809972),(457,1884387),(464,8322211925),(465,136904298537113),(466,1639378441399271468),(473,886464203846024866999950450725),(474,391848905266143257),(475,869290396600991796),(477,139098758094900),(478,1044962122311327879),(479,9408915964910768808070),(480,126457663250566),(483,77077507502623843809411206),(490,15053020595190753755202),(492,112709740839044),(493,572025878327336989),(494,436899745752383536),(495,113809252466820),(497,487301631484059930168359169164893738811396),(498,120406322233476),(499,1148555359772344495),(500,37782658488111102899331101),(501,140200685781044),(502,15385052987366054699085),(504,14021110831815758454861),(507,572024229395660865),(509,129661279064764051601522700),(511,130857454641328),(512,2398355985746165399560),(517,1787965337627672585),(518,124826276807620179691487236),(519,227057674862654),(521,15237506044828867674126),(524,7637744768020833730696),(527,102768029566468241576460340),(528,97868145918004),(530,140204712845519),(535,15385147562957692182545),(539,70126220951342823417462991),(544,12544348973408069525572),(550,1788117074393088004),(553,986374640124461203),(554,119996218070699937080950789),(557,29319845718424222238801940),(560,37782658488103406317936669),(565,188022327492615),(567,436893145997934600),(570,563003285574426644),(571,187473645461586),(572,12101528030948404568089),(573,8458391268877382425687335111139353),(575,881489779465725582631093559364),(581,14942245541958624911366),(582,4612235513111626752041),(587,15385134047211947704346),(591,1144052860663357626),(593,89464348029142593092001817),(609,153933305774097),(617,572025878663045185),(620,76170628670472685797105817),(621,23623114769),(626,1148541614803247264),(629,89766579484054497595400233),(631,1148541614534811808),(635,12953321524),(636,4538385488073689104469),(638,14499438108649850052614),(639,391859900852379673),(640,1148538315932745878),(644,3726481021160122425364),(649,32947139744644019507281964),(651,572025876515250217),(652,13134568225872583925796),(654,13134545706772720951337),(657,86321931657268),(658,876630),(662,13134568226422474448981),(663,15385147558008749203492),(664,4686036011752366972993),(665,3726481016212118773782),(669,15238051027666000863254),(675,436899747228860438),(677,2039977),(679,4612100396326712680468),(681,3948067158065498464297),(682,7181082649),(683,108211478896886720404004943),(684,37783433323425292444385340),(685,11363649245956354228265),(686,126035128835757662777286697),(687,140200685862964),(691,13134545706773861802025),(692,1612345298226176038),(696,1148556459015676111),(701,572010484292108335),(702,188023401275417),(703,1531277205324841037),(709,9372080965826292457557),(711,1144045712428351662),(712,31433842382078812268707848),(713,2150175606465360032561456377667590),(714,563003285574426649),(715,140203370487985),(717,139102986444973),(718,14094960859604891517006),(720,1032518465439133596883513319444),(723,127555160875089),(730,1927607717301207090),(740,136904768675993),(745,1711436584052072507),(747,139098758209588),(749,53332153065494),(752,140199679328406),(753,4612122918172804685860),(757,106115557081140),(758,3837386691425694507076),(761,63144820480369490933441471402446692412),(762,106114550431894),(763,2398355975300804935697),(767,16912449560),(770,6896281736338326593711902633959430),(775,1148554809144172596),(776,140203706245335),(780,783716505653289012),(781,1751936540138848260),(782,3481897),(783,1769950938648330244),(784,1787965337157812228),(785,139100905914420),(786,1878056576125411410),(787,1823994134176776196),(788,119687567144357779625836585),(789,9924825742699498405954),(790,15385147558008749203476),(791,228700096462856),(793,1769972931565568044),(794,3547445),(795,14352044320389790793794),(796,1116996071815430196),(797,391851652166107156),(798,140199276494900),(802,3481873),(803,3547409),(804,1387154318989631524),(805,105563183808564),(808,3449113),(810,3514649),(811,3547417),(812,1121522761320939616),(813,14429765779),(814,3350811),(815,11745280052),(816,1842030525603495980),(817,3514653),(818,3547421),(819,3383583),(821,3547423),(823,3252517),(825,32040297616812779986280454),(826,1032498816114906718314271637556),(827,1071986468787331217),(829,3726656680785969577992),(830,2433305),(832,3547433),(833,896269658335404054),(834,262463238002884740209696759812),(835,1783483730447679532),(836,14942340130748496445506),(837,1819512527466643500),(839,139646433140805),(840,262472305868950137102397882384),(842,15089733919008555704326),(844,1787965337627713540),(845,4612149937023467560989),(848,31434469665959508711882760),(849,1878068121400131634),(850,572017630178164784),(852,106114818891945),(858,3547457),(859,3318109),(863,3449161),(864,3481929),(865,3514697),(869,14610298737421724516418),(870,80273342496868),(871,80273342496852),(872,864771401797632064),(873,1134987379439861884),(874,963850593599782998),(875,1035908187637710950),(876,1783493629475127345),(877,13208337187766832341039),(880,2941269),(881,414379000178720788),(883,16912449632),(885,139101174472756),(887,140204713123892),(891,684627416702812184),(892,1008886589873487968),(893,572010483352567861),(894,49183545467200383874201322732220628996),(895,1139534965237276850),(896,136904834859108),(900,127005539639431),(901,3514721),(902,139101174136884),(905,126034501659974905484714052),(906,20771378191899166632398626289141383188),(907,127006546477231),(912,3449191),(913,3481959),(914,1134975282328608797),(916,21104029996755581542543990939839856693),(919,3800484193329906098217),(920,127008022872199),(921,109411675840564),(922,4686035992509906690073),(924,4685765755087962161160),(925,107598382910851808959569961),(927,126034354072493372836585513),(928,1134992872366907445),(929,51177427936563469212387987540404125700),(930,16980123808),(931,51177427936563469212387987541813526534),(935,136354073264332),(936,1148541614467629209),(940,1860056470931357718),(941,136349710737540),(948,13134550210374361849892),(949,12617678900),(950,16980574422),(951,139102986657980),(956,1035907085978312785),(957,1387177408666705956),(961,8486349043005786357812),(963,139101979516980),(965,1071984270166507670),(966,47834460299289),(973,15385039467769401614361),(979,105015374389413),(980,1139534415682314385),(981,140202833797292),(987,2515281262251981731508037960089628),(988,34714633589413080599290772618992969846256446783492),(994,122113314269300151913193513),(995,7748194942240954521428800699899948),(996,12101519022650443505689),(997,1531292599561445461),(998,972895727750684807),(999,16980574295),(1000,140200283308198),(1001,140204712763580),(1002,569517707998579912017085382804),(1003,140203236532443),(1004,1148557007965921332),(1005,10810089280713934290948),(1006,12751790132),(1008,1013431976714764495),(1015,16979361879),(1017,139102986281012),(1018,139102919041076),(1019,85770296369245),(1020,9408708776786176303238),(1021,1148541614803321039),(1022,187475121938517),(1023,11363577191111498047513),(1024,16710795288),(1025,69827377504316),(1026,193520556744781),(1027,102763306790158905553362969),(1028,2150098845719447346883892655210500),(1029,1139547610023682263),(1030,8117504253867792375948),(1031,138555176222816),(1033,228705331503186),(1040,122113314174702019414540329),(1045,8117504253867792375965),(1047,14020088505352482988085),(1053,2109620691987555080313718274555921),(1054,2398315442904896872473),(1055,107598235323386772274356229),(1057,136349240836228),(1061,1013428677172764817),(1067,1013430876934693071),(1075,1338760365869130634451910846971913),(1082,32704756601788517444756623521200286777454201348100),(1088,3800421139085556629524),(1093,864774695634247721),(1098,1531279404482338836),(1100,454910295165706260),(1101,10920927384338698674184),(1102,4612068861781056102408),(1105,102762605791365006471888902),(1106,188023401275474),(1107,16912687228),(1108,16980435031),(1109,18858385500),(1110,864795044049289269),(1111,1139548705977974836),(1112,122113314174702019548758057),(1113,210015244755006),(1114,188022327517206),(1115,210015244410942),(1116,3416421),(1117,1139534415615606868),(1118,391851652166107144),(1119,29961965646353279914391517415375372036078223695893),(1120,3383639),(1121,2810185),(1122,3416445),(1123,1148541614735728785),(1124,4612235516962065317968),(1125,563017030879158364),(1126,563017030409396301),(1127,1071984270166614182),(1128,140203706269907),(1129,140202833731774),(1130,1391667816369397842),(1131,3210003713941840248852),(1132,188022327238678),(1133,140204713017564),(1134,267426484283608800526548246569),(1135,3383679),(1136,572025878327337020),(1138,93394131719678424227946532),(1139,188022327394329),(1140,5755766986105516425241),(1141,136904231288919),(1143,3394592769464081088532),(1144,9297717506236209242137),(1145,9335065901383682261044),(1146,572010484359241776),(1147,572025879535558741),(1148,572017632325795902),(1149,436896997979791385),(1150,31434469665955660219686920),(1151,5756068744873541705756),(1152,3416405),(1153,37782510918663762923036697),(1154,92365755293736),(1156,11141300276),(1157,572017632325787710),(1158,193520556802065),(1159,3394592769464886042644),(1160,4686035998006323953693),(1161,238048629997616),(1162,572017632325894206),(1163,139104060145843),(1164,262470492037476332793191841836),(1165,126034427818946618084982790),(1167,103364630306868),(1169,2515281262251981731506388558430236),(1170,2398355985198288879636),(1172,119996218070699937080983573),(1173,1531271707766267924),(1174,2150190453584585897409895756611588),(1175,139648044269620),(1176,8264825944947502260245),(1177,702645110458195989),(1178,3416373),(1179,139102986543292),(1180,139101979771037),(1181,8265010621120264962076),(1183,968379483269791796),(1185,10920940892388331913241),(1187,17114325164),(1189,3579082728199984545812),(1190,3514709),(1191,9297843613625530097688),(1192,139102986403949),(1193,3383655),(1194,2941285),(1195,210015244476478),(1196,9150048981904930807849),(1197,13171443699621292458022),(1198,136352395141216),(1199,15384967400829514850324),(1200,1387141674538803220),(1201,140200685936800),(1203,140204712763549),(1204,123708011388980),(1206,14020097521897922011165),(1209,4686035995257544884284),(1210,106115489833105),(1211,1337602078234935316),(1212,140204712665277),(1215,3449175),(1216,3137879),(1217,175930383802416),(1218,468427692929744904),(1219,3837359667078345834504),(1222,83572547723273),(1223,12544240884268098887705),(1226,56630687637529),(1227,210015244755009),(1229,563017030140919868),(1230,4612235510914415722556),(1233,1535784652907249672),(1234,6198808653876867432469),(1235,572024229395660862),(1237,89464348029142593159110694),(1240,563003285574426694),(1242,12544222866021097578525),(1244,13134536697924198768681),(1246,436899745752399932),(1248,8486204891529061244949),(1252,130857454665901),(1254,47833453633544),(1255,47833453764633),(1256,238045945298952),(1257,1531279404817883218),(1260,436899744141484052),(1262,1261030437330010129),(1264,4612100396326712680473),(1266,3837283092686849622024),(1267,1013431976714281105),(1274,15385147558010427047996),(1276,11807303351597028188180),(1277,153940822007828),(1278,2213847999418284015624),(1283,10920940901734180749329),(1286,1148554259522642124),(1288,3579082725447514095624),(1289,226505234128921),(1290,2793753),(1292,945889561695021247654955507774),(1293,126037490032514844821200937),(1294,153937466695705),(1297,4685828814831077425199),(1299,140202632290476),(1300,106114818867366),(1301,123314344747336099095494722),(1304,2398346971950914674710),(1305,153934379556886),(1308,10920927384338228887560),(1309,62870636653085369849487502),(1311,10920927384338228887577),(1312,257522661737848336671119294472),(1316,9372062935482716618805),(1318,1441187618913329169),(1319,115464960131174944595279934),(1321,188023401275414),(1322,37782916814591228576940092),(1323,15385701496914625077273),(1325,1265562078530797588),(1326,4612235505416387600413),(1328,12544348967910376710169),(1329,16711950551),(1330,314470321470415540720478142508),(1331,136349105725449),(1332,139101174472878),(1333,12544348966810663755796),(1334,262466865186185465618499870747),(1335,27808430103887521675116552),(1337,2040039),(1338,139650863194285),(1339,117657945956485),(1343,118761685827731),(1344,106115489857681),(1346,136353871487108),(1349,47834460495897),(1355,3394583752915957219336),(1356,1139541561568633005),(1369,10478165015064549236756),(1370,109413353537668),(1372,1013428677844263072),(1373,8302021240249377882269),(1377,11945697303),(1378,3481957),(1379,972865490711134341),(1383,140200686010534),(1388,136342998949925),(1389,9408911461310067622054),(1390,1391626030229389320),(1391,140204511650014),(1395,13208364209916567281702),(1396,1144019871287713966),(1399,1607818055877165076),(1405,8301827554674377588872),(1408,4686035992509906690070),(1412,2924825),(1417,140203706007731),(1419,17114579116),(1423,1130522268155822230),(1424,31433842382078812268691464),(1425,463926293131092053),(1427,572025878663102526),(1428,1013430876934627488),(1429,572010485097603134),(1431,193520556793941),(1432,153937332346899),(1435,1540287703248683030),(1436,1603336999258103813),(1437,108202698242201285109817351),(1443,14647975849154721423385),(1445,210560637681686),(1450,37480722203628425615786028),(1451,126035128849273411609174061),(1452,4685909890619486216217),(1453,572025878663102524),(1461,1148545463832150192),(1462,13134568226422474448964),(1463,999917878961815702),(1466,122407650382623477678571586),(1469,1603340298196131925),(1470,93091014645392451370721300),(1472,8264843990133075779605),(1473,14094897809208564785231),(1475,1441221708136063035),(1477,153934379556884),(1478,175930249584699),(1481,1148545463832068262),(1482,1441221704109383721),(1485,140204712927439),(1486,11363649258601207734313),(1487,103916332499085),(1489,269902968788186869195566759980),(1492,436899743067717640),(1493,463926292795531284),(1494,14905446628855839596585),(1495,210015244632111),(1498,136347831246941),(1501,1139547060267884750),(1502,37782326446710080351486012),(1504,196264503443464),(1508,176481749901320),(1511,436899747094741012),(1512,193522435891285),(1513,4686035992510108057665),(1515,12953534641),(1516,210015244755054),(1517,136904231796888),(1518,136904231796761),(1519,860257356205531228),(1521,23623114831),(1522,13134644787616005505101),(1524,108211847831768195333365839),(1528,2535563671855448907461402672087084),(1529,16711868569),(1531,16711950489),(1532,1441187619047645213),(1533,32039855016569794759639046),(1537,436899747228958742),(1540,572025878662783005),(1541,139102986404013),(1542,563003285439946781),(1544,137454390231218),(1545,4612172460519632535612),(1547,227054990303254),(1548,3800484193329906098258),(1553,129754184147025),(1556,37480722203628425615786021),(1557,6936846554941240811728777253167108),(1559,12654934865557425012774),(1561,140202632167596),(1562,9335047910074916995096),(1563,3800484189481279455252),(1568,1531279404817883156),(1569,563003285842878486),(1570,14020966716625669070893),(1571,3394583752915957235732),(1574,1261037034668236822),(1577,1013431976714305681),(1578,4686035991409254187037),(1579,11363577191111095369757),(1580,1139540462862344349),(1583,972895731106570390),(1584,1441187619047546897),(1585,136904768757913),(1587,136904768757975),(1589,9408852905719624155286),(1590,153933305790481),(1591,2039913),(1592,139102986592444),(1593,27918082140),(1594,9408852908468806017232),(1598,7563957791726800871560),(1599,136355080093737),(1601,11141300371),(1602,1441256895997812796),(1603,8302007697010741919892),(1605,4612122918174482530364),(1606,126035018141776923609833493),(1609,1441220604597878837),(1612,1013431975707672733),(1616,572025879401341013),(1619,15385147560759206117436),(1622,463924094107836498),(1624,1013431976379072665),(1626,15089914069593136472110),(1627,23623114829),(1630,563017030140698653),(1633,1121515609998917656),(1634,1116979029519540358),(1639,7121298999746992775313),(1640,122060287959187),(1641,9335115473968086614172),(1644,139104060407987),(1645,85765463941141),(1649,1648378493358686257),(1652,13134536681430517702697),(1653,17614238568164229386743457245607403566),(1654,2150190453584401461496005454520324),(1655,5756068766866458976280),(1658,4612122914324849532953),(1659,118209446723737),(1661,106114818867350),(1663,1139532208471277596),(1666,11363487112520941248532),(1668,12101532540045590077457),(1669,210015244230715),(1670,119688268305299409180672066),(1671,1783483730917580844),(1674,940944446718610369150523506732),(1675,140204511576257),(1676,12101532534548031938567),(1677,869283249036984348),(1680,140200685994144),(1689,13134550211474074664996),(1691,684602124646391829),(1696,2150158270771006118245676999983148),(1700,15385147558010829815834),(1704,12953575596),(1705,9371648620262064889941),(1708,15089819494548301324294),(1716,15101075613),(1720,1116978479696093205),(1724,9371648634557662142485)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756143 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f8c00081290125 0x4a448787848253 0x404987f10376 0x1f8c1d084bf088a) (w 0x8c4000c07b0f4a 0x1f8c5f989a48127 0x600087e500f6 0x1da41168b2f16a9)) (q (w 0x10b456287050a5a 0x31044a586e51202 0x12d42f285ed0002 0x63c04987e70026) (w 0x1e943f187df120a 0x29cc3f5851100f6 0x24da000c7f10fd2 0x294c4344013899a))) (q (q (w 0x24e26e874e80f7 0x4a666d89330f1d 0x107a0c7cb7b10fd 0x24041cd867508fe) (w 0x12f443a41bb9172 0x4b44c780c500aa 0x195c4a986c3129a 0x14fc38d87110e32)) (q (w 0x716069839b0a22 0xe6c29f80430dc9 0x189c3e240439882 0x14740dd41cd80a6) (w 0x182a0ddc39b1172 0x1c143ae84f11846 0x17ec00085cd0376 0x166c2b6854b094a)))) (q (q (q (w 0x1e5c2e2853d17ae 0x1e4c3c7879d14e6 0x29a43ca87a1004a 0xd441aa83570682) (w 0xeb447741bb9aa2 0x29cc3cb823b0f22 0x784230800083c3 0x1e0425f839b1266)) (q (w 0x17ac2a5878283c3 0x1e3c5398d6903c2 0x269a0f0c79d0f2a 0x1e3c0f087930966) (w 0x1e840dd879f0b9e 0x6ee1a0835706aa 0x14b20f0c05b11f9 0x1c943de41e58a7e))) (q (q (w 0xefc29b41fb8fee 0xc24394422d8a6a 0x10403a422f888a 0xf5c1f084d480eb) (w 0x8de2a580008463 0x14411cc0330799 0x8f65a586068477 0x2106c20d0001)) (q (w 0x17c42c425d852e 0x97e08b865e80bf 0xa162a2839b1075 0x17e0208bf300bd) (w 0xb22145c4410741 0xcf4437428f8b76 0x1c5c438811501fe 0x213c2f58d51097e))))) (q (q (q (q (w 0xc94193805f0f62 0xaa43b586eb114e 0x21c4ac888c8523 0x229c14887f700be) (w 0x17ac38b83270dd6 0xa4600082a90ed6 0xa4214bc80110b1 0x47c2f582970d52)) (q (w 0xa464b482a90ed6 0x1b8a152c0ad10b1 0x24aa156c3a10fee 0x30c15687b108ee) (w 0xa9422282910a46 0x17e02f83ad12d2 0x1c22032c0650001 0x210c02f888d0552))) (q (q (w 0x21c14880eb01e6 0x258c0cc877880bf 0xe6c1f4800108b6 0x111425f8a7310fa) (w 0x2043c05f01be 0x21c32c41998a9a 0x165c631408794e6 0x21c17787b48523)) (q (w 0xbbc3d9408794e6 0x11dc53542a59646 0x12cc15282ad81be 0xa96043844500be) (w 0x21c22282ad00bd 0xab61d18000810f 0x3482162c2ef0f61 0x21c68d82c50522)))) (q (q (q (w 0x2fdc1624087854a 0x1ed459187b28523 0xa4425982ef14e6 0xa965fb887a8523) (w 0x21c15285cf14b9 0x2242152c29100be 0x25343aa896d114a 0x1b7c460808714e6)) (q (w 0x111402f8291136a 0x6d41424087854a 0x55e26781568523 0x21c152cbf30081) (w 0x21c1d082a4810f 0x25dc44d4087815a 0x82400040ad836a 0x6842db8ade8413))) (q (q (w 0x9dc33042a589d2 0x32d41b4836f068a 0x1c5c1bb42c5972a 0x166c04e82431aa2) (w 0x20c05b815a813b 0x203205bc219044a 0x192a046c08d0872 0x15b40db415b8a46)) (q (w 0x121c0fc41b789a2 0x1b4c1f280bf0e9e 0x8da0fcc3df07b2 0xf641f2874f025e) (w 0x7e437b86cf07be 0x13437c41f98d9a 0x1b3c1d0824394c6 0x152c0008bf30dee)))))) (q (q (q (q (q (w 0xf7c1ec83e5017e 0xe8205fc6d303f2 0x26c41d041f994c2 0xb3640383a0858f) (w 0x192a16ac4750741 0xd6414342e780be 0xba65e883a0850f 0x99a17fc5450945)) (q (w 0x16541d041938326 0xc661548a2884cf 0x144a195c45106fd 0x17c49f432d8aa2) (w 0xd3634d83a0868b 0x2d21a8c5511745 0x63407740b58966 0x1084178828e81df))) (q (q (w 0x179c646428f8b76 0x3c288833d03ca 0x1c8c36083b30002 0x34cc440818f0de2) (w 0x111459b86ed1172 0x3e1cd83a10a7e 0x20c7c28d0001 0x6fc00041c18382)) (q (w 0xa3614a8000837f 0x214ac5490001 0xa0c00042998532 0x1b603680008507) (w 0x2035c06b0001 0x18c000406980d2 0x70e0e1800080c7 0x20fec1fd0001)))) (q (q (q (w 0x76c00041d783ae 0x77e0ef800083b7 0x20eec1dd0001 0x80c0004205840a) (w 0x82e10580008407 0x79a000c2070001 0x7a40e341e783d2 0x7a60f4829c838f)) (q (w 0x14da05fc0bf1085 0x974105420783be 0x15a44aa8768853b 0xd5c03042f18a22) (w 0xcf658982d680c3 0x172a1acc0511011 0x8dc42143718332 0xde65f9884286ef))) (q (q (w 0x1cbc5fb84b30df1 0x2fc36783790daa 0x1b341bb8a730dae 0x319c37c43799086) (w 0xde409786f686fb 0x6e43cd437f8d9a 0x240406c839b03ca 0x169c1e841b99172)) (q (w 0x834562804b03ca 0x310435e81ad0dca 0x14fc1cd81b90086 0x33d425986d104ba) (w 0xde437b80d9017e 0xdf453986d70332 0x210c1bf81990d9a 0xbc3dc40bf8d9e))))) (q (q (q (q (w 0x28fc17f889b0ef6 0x20f2017c05d036a 0x265411b437d836a 0x1bdc4218a730dae) (w 0x2fc36a837f86f2 0xe0e083800e817f 0x1b521cbcac303e9 0x2fc1bc86f70486)) (q (w 0x90e421837706fe 0x1fc14c819515f5 0x77c14a800080ff 0x8432d82428003) (w 0x16ec07a80a486ef 0x1eec6b88ab2814b 0x224c539888886f3 0x1e5c043881c86ff))) (q (q (w 0x63c10643a394e6 0x63c1418220841b 0xbe44a8889e8767 0x1cfc0bc873b094a) (w 0xe6c43b88b901f6 0x350207dc545036a 0x224c382803b17c6 0x28e41ac89aa8077)) (q (w 0x129c01d41798a8a 0xea1acc2fb060a 0x1cea01dc2fb060a 0xc5c3728ac5074a) (w 0x15141cd83590076 0xc7439583050612 0x10b4015403b9132 0x7c35c803b07a6)))) (q (q (q (w 0x24b435e85450736 0xbec182867902f2 0x22640708893019e 0x224c17d81790476) (w 0x38406785450736 0xee35e86791132 0x19e4028823903e5 0x235415d41f38d7a)) (q (w 0x101c15083891456 0xf441e68bad085a 0x15140da839b1136 0x33c0708627003e) (w 0xf4c1d242399132 0x2b142b3873b054e 0xa8415d869d11ca 0x15140da839b0422))) (q (q (w 0x1ab41d583668423 0x189c5d6861f0ce2 0x7c35c821102f2 0x15140f9831d0e56) (w 0x19e401d839b036a 0x224c44c80cf01c2 0x274a0bcc11f0716 0x2b14372869d0c92)) (q (w 0x5e4515802b0a3a 0x226400f86b9078a 0x6d42a281f30472 0x19e435e803b0736) (w 0xae08f838b1126 0x18d45628ce90575 0x28ac22c86e90dca 0xf2c09d84290712))))))) (q (q (q (q (q (q (w 0xec0f9801f0056 0x224c08f838b0d7a 0x3842a281b50736 0x2164015c0fb1132) (w 0xee020848510ee 0x90a07dc4b3105d 0x1ac03281fd1906 0x12fc1cd871482f3)) (q (w 0x8462be886883fb 0x2b3a049c4e10125 0x1c121423983be 0x215a003c00d0016) (w 0xdc055400b8906 0x16f450c400d815e 0x3fc16e82db0682 0x237c46081df0a76))) (q (q (w 0x1f340748242806f 0xb72057c1a5158e 0x181a074c1dd0236 0xaf40b285ad0302) (w 0x3060a680c08303 0x2a20a6ca6d02c9 0xabc1d941a5887a 0x12211dccf70416)) (q (w 0x2bbc2b342a78836 0x70c1674317836a 0x9840f3435981e6 0xac408c865b05b2) (w 0x724520884e84c3 0x1be408782b105b6 0xeb4025806500d6 0xd9e53988710a7e)))) (q (q (q (w 0x21c407f800f10dd 0x82a1d2c84f14e6 0xefe16e82db0f4e 0xabc16e81d70441) (w 0xf8a157c5e1128e 0x30dc38880e112a6 0x14440d681bf0ed2 0x66410643d18a7e)) (q (w 0x3c086810b07a2 0x21ec157886f06ce 0x21c40c88310172 0xe845398871075a) (w 0x42e1d2884f088a 0x1b0c086c30f01c9 0x22e40f9820d92a6 0x33c25d87110e32))) (q (q (w 0x1cbc2b3839b01c2 0x6d442788990742 0x42c2a1811f10e6 0xd9e53988710a22) (w 0x12fc07f815b0f61 0x21e4427872f001e 0x29cc43880870dde 0x11aa085c3670216)) (q (w 0xeb42a181cf185e 0x42e085886e82b7 0x20644278bd30741 0x29cc43883ad010e) (w 0x42e43b810b10f6 0xd9e0ef82950415 0x8221d2c30112c1 0xbac10243bf877e))))) (q (q (q (q (w 0x2b7416142eb85ae 0xf4e5328bd887a3 0xc621bac41506e9 0xc6619285eb03ae) (w 0x17e431183fd07cd 0xf5e2ec856b0fa6 0x794699830f1851 0xd5c07443d98a22)) (q (w 0xf860e4853287bf 0xcf21f1c1bf0409 0xa1a19ec58903ae 0xa9c6684287867e) (w 0x76c05e42a794fe 0x158462c40bd852a 0x13342638006867f 0xd16399834487cb))) (q (q (w 0x143c2cf82570b49 0x161405e82830a72 0x168a12bc29503b6 0x7a62c78a9903d2) (w 0x1e21f3cc0b162d 0x59c0a380170c56 0x10d426c401782ca 0x2dac4e4825a87d3)) (q (w 0x2ce4615425b8b02 0x216c478879e87df 0x161c63f85a487fb 0x23446354415886a) (w 0x106e21a8006882f 0x107621c856f0b45 0x354220fcab9000d 0xc641bd8391037e)))) (q (q (q (w 0x55c003442384ba 0x55e0ce8ab91576 0x2fe032806b017d 0x6fc1c8419d8562) (w 0x77408d89088877 0xcce199843a8883 0x1a085c10b10bd 0x2e6c1f2443b869e)) (q (w 0x15ac003444984d2 0x116e267800688b3 0xc6a224c4e30891 0xc6e1ab8061067a) (w 0x2c5a13ac2750d15 0x1c30084e70ada 0x259c19b8425186a 0x132c1f3433d8f3e))) (q (q (w 0x259c19b800709ce 0xd143a84337884a 0xf9e2738006868b 0x1e4a146c28d199d) (w 0x45c5b7410b8216 0x233c67b445f890a 0xecc1b3446183be 0xb5c087835b017e)) (q (w 0xa540ef88cf0f16 0x10e400344678b02 0x16dc12d81a108e3 0x6863eb84e315be) (w 0x81e11c85bd040d 0xb7410380470459 0x8e42de81df06ae 0x18441528006808f)))))) (q (q (q (q (q (w 0x76c10542078b02 0x81a0edc2950506 0x9742c0829507fe 0x82e271845e840f) (w 0xd6c4a383b307c5 0xa5415481df05ae 0x8e618e8742845b 0x1a2212dc3b9082d)) (q (w 0xa0e597880517c6 0x8e61a382391a1d 0xcb2152c1170229 0x3454653431d87ea) (w 0x182196c4b3118a 0x5a421d435b92f2 0x1a0b4c4e31736 0x138c46986150bbe))) (q (q (w 0xd0c141868a8767 0x329c2e9831c8773 0xc2446284b301f6 0x157422b82c281f7) (w 0x22e4184838f036a 0x132422d431d90de 0xc561a18314871f 0x231c64c8415000d)) (q (w 0x219a1f1c293032a 0x101400343f580b2 0x68614a81a087ff 0x2e4a20bc0690151) (w 0x2cc0a5443b83be 0x2172059c18b0312 0x196c05f414b9aa6 0x62e14a81df0476)))) (q (q (q (w 0x1dda11dc1d714d1 0x28aa22dc767025e 0x2ebc48c42c5858a 0xa84492447594ca) (w 0x1acc32881728543 0x27e41dc41738d5e 0x24d41a380d902e6 0xee632b870f0c9e)) (q (w 0x1c8409683c50db5 0x1d943af89190cae 0x23e435286090852 0xa8415f830514ca) (w 0x24e41ff8918878b 0x27e21ffc2f9060a 0xffa23bc6b50c6a 0x91c17c82fb0ede))) (q (q (w 0x1ab2123c6fb0646 0x244a1ffc36914ae 0x13d402c870f04fa 0x18cc214869308de) (w 0xa841ff83051232 0x36442088930696 0x1d940bb876284fb 0x5cc1b68ce30c12)) (q (w 0x9f41a480d9078a 0x1a2439b83371142 0x12c411b88931082 0x9f41a4857b094e) (w 0x12c411b83371142 0xa542304177894e 0x23e42b98a65111a 0x1bec18289190852))))) (q (q (q (q (w 0xf1615088411126 0x1d94126866b0165 0x83c2bb84750d4a 0x574059ca2b0cba) (w 0x62c44688411126 0x22841a583c50542 0x129c2588237066e 0xd2c1e285771216)) (q (w 0x62c44683371142 0x93625384b1046e 0x22844498cb50df5 0x15d447c42a1866e) (w 0x1d8423a43c58852 0x83c2bb852b0e46 0xa840e883b10426 0xf14515824d003e))) (q (q (w 0x22841a5818b111a 0x8dc4208893066e 0x5dc3ce84a70962 0x2e0c5f4401f846e) (w 0x5de38787270eca 0x240446f88b70189 0xf1467586fa818b 0x1e740c5834b111a)) (q (w 0x224c25884a704fa 0x74619b88a11082 0x62c44683c50165 0x12c4253815d0f3a) (w 0xd2410988411126 0x2ce19b88a103a2 0x23e43b283c913a1 0x5cc4c1824f0052)))) (q (q (q (w 0x210444980b301b2 0x74419b88a10692 0x216400f8c6f003e 0xc84450401f846e) (w 0x1eec25a88588053 0x139c22c401f803e 0x2ce21288db04d2 0x39a00fc237003d)) (q (w 0x115434c40e79252 0x2f8c36580e70202 0x1abc35986510e16 0x227a073c3091926) (w 0x8dc00f8173976a 0x102c1d586ca803f 0x1af4598812d0796 0x14c34241d18c9e))) (q (q (w 0x1c3c21486570306 0xd0c1a383151232 0x6bc0e5405381ce 0x6d4577851c81cf) (w 0x17407380528397 0x44c42a88290a86 0x7c25984b70952 0x23d2073c4b3052e)) (q (w 0x131421486b7175a 0xfcc4c2420f9246 0x732107c20f0f6e 0x4040e6c6b50cae) (w 0x255c11e8765020a 0xf1410785d5092a 0x17437d834b05f6 0x4bc441420f8a86)))))))) (q (q (q (q (q (q (q (w 0x8f600f88590427 0xae27684650055 0x8f43ce801f1106 0x2264441423d90b2) (w 0x9a624380ae849b 0x129c25a82470f69 0x224444484b11072 0x44c53984a50166)) (q (w 0x8f453980e7111e 0x9a608b8268848f 0x195c35981770589 0x2cc42e41778caa) (w 0x83c3c7427d90b6 0x2fcc414885502ba 0x2e2a107c4a504fa 0x15042d0827d8c9e))) (q (q (w 0x8f41078246852f 0x1eb2107c01f01ce 0x2fcc428878f06fa 0x83e11e801f041e) (w 0x1740968177110d 0x21fc41a87950a86 0x5de25280b31a6e 0x1acc14183b91161)) (q (w 0x1ffc32b870f0caa 0x174096864f126a 0x211444b82b50f3e 0xc3c2c9417782ee) (w 0x22e44a986c303e6 0xe2c28e87110e32 0x149444c80d908ae 0x11942888541036a)))) (q (q (q (w 0x91c1078bf302ee 0x7e00f80e7047a 0x39e0cc8c67109d 0x217430e86b11305) (w 0x9ec63a805703ee 0x1c21c884b0ee2 0x21440da85410266 0x213c3c784830016)) (q (w 0x4cc23841778226 0x83e00581d503ef 0x5dc073423d909e 0x39e00f84a5047a) (w 0x8dc0bbc12f10dd 0x8f45f98792847b 0x3641948122848f 0xbdc1a587a08543))) (q (q (w 0xa843ca8767036a 0xc1e08b1f01fe 0x5bc2018395071a 0xbe40ea850d131a) (w 0x24e421c884b0bf2 0xdc4003853d0ad6 0x120c005880b0b86 0xe53980b3048e)) (q (w 0x5be073801f094a 0x26539800904c1 0x149a123c1770f25 0x3fc20483bf0392) (w 0x130c05a84070096 0x1c7c0e8812d024e 0x6e429f839b0c9e 0x91c0cc886f0a22))))) (q (q (q (q (w 0x21cc40784bb0956 0x24c453988711062 0x7c073816f0f26 0x1ab449a831c83a3) (w 0x1dd45398309149a 0x1722123c269031a 0x203c0e882470332 0x666073801f02de)) (q (w 0x58a0e8c3091005 0x1e842a081b501b2 0x74444888870efe 0x1c21c884b18ea) (w 0x29cc252800b0266 0x7c0b7880f0906 0x1294107819901ce 0x120c1b840e78332))) (q (q (w 0x39e0cc80e702c7 0x22b420185dd173d 0x10e400983950bf2 0x214400381cb0ad6) (w 0x1e3c66d880b0016 0xdc43d6830706c2 0x203c089884f0906 0x237c4cb885c82df)) (q (w 0x2df421c869718ea 0x2c0998851000e 0x1e3c66d81630906 0x5be0b7884f0f5a) (w 0x10720ccc23d0f25 0x1774110858f0512 0x4c2fc88ad03d2 0x2c003856b0872)))) (q (q (q (w 0x2ce40580b314e6 0x6641b084a5101e 0x83e25f88e883d3 0x138c28187e103ed) (w 0x83c3c041f78906 0x6640b181e9097e 0x39c00f84a502de 0x5be1b080b282c7)) (q (w 0x5bc40787411005 0x213c0fb885d109e 0x21ba0b7c84f055a 0x1ec41b880df1132) (w 0x58c0b78bf7090e 0x39e00f84a501ce 0x84c3ce416390b2 0x24c4fd8c7c82df))) (q (q (w 0x1df43d481950532 0x6663ce80d90242 0xadc44680bd0645 0x295c23d82f90a7e) (w 0x220c1cd81990c9e 0x129405ec79d02de 0x39c0b1801f10ee 0x1e7406c836a82df)) (q (w 0x227c0b183090c06 0x220a0b7c0e702de 0x223419b889f0372 0x48432782130342) (w 0x138c3ce89e70efa 0x12940b1816f1142 0x486073801f10ee 0x9c28384390125)))))) (q (q (q (q (q (w 0x138c40188a0804f 0x644013889f0612 0x113c0984027890a 0x141421a84390e9e) (w 0x9e2428191004e 0x129400f88770242 0x45c057412181ce 0x4c653a8338815f)) (q (w 0xd3c0ac8857000d 0x58e25f885882b3 0x295c169416f913e 0xd041ff41b9860e) (w 0x227c0dc88a104da 0x1e741838859097e 0x7c43b81210f76 0x336416c41b981ce))) (q (q (w 0x4c09881170ad6 0x12141b081590126 0x48425280938c06 0x7c07388770372) (w 0x182420880e482b3 0x199c46f8189005a 0x32c06d815f0d56 0x224c1a582bf17f2)) (q (w 0x13040dc811f060e 0x4843dd8159113e 0x1f5c119402d81ce 0x31d43fd8439000e) (w 0x6e4242802d1142 0x129400f80e710ee 0x20642598824803f 0x32e4458236805b)))) (q (q (q (w 0x31642fe85bb0139 0x12d447f409d865e 0x1eb4068829681b7 0x36c661811310a2) (w 0x2762528465013a 0x1e4c06dc177109d 0x32c11b809d01cf 0x205204ec5c7003e)) (q (w 0x2314017402d805a 0x31c34086351172 0x60c387870501aa 0x1dc421884db08de) (w 0x1742a188510326 0x216c08988551052 0xbe0fd84651986 0x39c01784b307f9))) (q (q (w 0x7c2e3809d005a 0x253c3c7402f846e 0x147402e8bc0813b 0x4862c5885c8197) (w 0x166c197825d03dd 0x36425288831132 0x216425a87bb0f3a 0x7c017882310ee)) (q (w 0x5640b9887682b3 0x2a14157402f805e 0x227c0b187ba82b3 0x7c411802f004a) (w 0x7c411802f1ad2 0x5ce677878e82bf 0x214418981b513f9 0x7c41b8898d0f5a))))) (q (q (q (q (w 0x9408e817319b6 0x1c21c850d032e 0xbc241800b0266 0x5cc10784a502be) (w 0xdc40cb8025023a 0x4cc00384390a1a 0x57c24184a50016 0x222c1b84177805e)) (q (w 0xbc0af848302ee 0xbbc3dd402f803e 0x208c0178859096a 0x5ba0afc877003e) (w 0x57c00f8823004a 0x55e242815682df 0x208c0af816f0f76 0xbc5f9802f003e))) (q (q (w 0xb7411d837a803f 0x168c21e8cd2805f 0x166c2b682310b1e 0x57e6a8835506e6) (w 0x80c0d680431105 0x29a454281d700d2 0x22340af837b005e 0x1d1412e81a310b2)) (q (w 0x26420b402f86b6 0x1f42748243087a 0xabc1e382b1047e 0x204054415f85b2) (w 0xfe03e803f087a 0x161c13581a50e9d 0x289c30b85df047e 0x2a14034803f1a2e)))) (q (q (q (w 0xd5c14381a302be 0x2284690806107be 0xbc44f825d1812 0x1e743dd80d110ee) (w 0x18c1bb402f803e 0xd9c3a282050346 0xbc14a825d03be 0xb0414f8730807f)) (q (w 0xd9c10281ad06ee 0x25b43ab863503be 0x228401f889f0626 0x3440178207052a) (w 0x97443b879d0f76 0x90c0ee82da805f 0x91414081c1150a 0x5b40b8816b122e))) (q (q (w 0xdec6a8859b0ada 0xbc12e832f0e8a 0xc041888686807f 0x2240e0824480c7) (w 0x75c15885f50486 0x2f7c07482dd05b2 0x1c3c32b812501fe 0x232427a82f90ac2)) (q (w 0x1f612e85cf16b6 0x1f2040c2070635 0x22843be8a670862 0x2f7c146407d8102) (w 0x1f4044c0811142 0x2044508b5b05f2 0x244050407d803e 0x1a6431f8063002a))))))) (q (q (q (q (q (q (w 0x224c533843118da 0x1f406a877d1082 0x1c3c32b86470112 0x2d6c27988cb05f2) (w 0x20445085cf003e 0x1e74017803f113e 0x7c455401590ee 0x11dc3428368805f)) (q (w 0x154279870f0d6a 0x7c0178127025a 0x34418388411126 0x1e7400a87bb1046) (w 0x4041fa402f90ee 0xdb4093812d049e 0x245438786b50cae 0x1bec1a584f3060a))) (q (q (w 0x1a1a01fc841003e 0x260c12783f501f2 0x245438786b50cae 0xd2c279830505f6) (w 0xfc06a80c70df6 0x208c4208893003e 0x18b4639403f90ee 0x20600f807d8612)) (q (w 0xd1c1fa86850255 0x2314649836f188a 0x13cc38787050d6a 0x22ac04080d5018e) (w 0x228419b889f0612 0x2104449801f007e 0x5401788771046 0x95403140158f3a)))) (q (q (q (w 0x195c46f8a330d32 0x13cc5ad870f0e06 0x4140e6402f81aa 0xfe2798ba90e1e) (w 0x52031cb8d1041 0x563ce88590426 0x1a640bf82790145 0x51402b80730246)) (q (w 0x188401983ce80e7 0x2d5c13f86870862 0x1dec17f889b147e 0x194c49a861d0d82) (w 0x15140da805d0c9e 0x20638584f08067 0x226218889b0cfe 0x9e43bd80810d3d))) (q (q (w 0x6d402e84310112 0x3132040c0d50d32 0x195c3ce80d10302 0x237c3ab86650c6a) (w 0x7c2e785ef0e96 0x208c012889f0626 0x208c6b487bb002a 0x9ac33b4089802a)) (q (w 0x8fc120800d0156 0x67c54083811aa2 0x28544c740a1887e 0x216407f8883024a) (w 0x6841ef8357078e 0x299c04488a109c6 0x35a43dd80d10142 0x97400a879d003e))))) (q (q (q (q (w 0x27c03940899046 0x1954331816502ce 0x2ec34e869f0c8a 0x34402e81b5015a) (w 0x7413e40738626 0x227c00f8313013f 0x36400a8823004a 0x226044879d10b2)) (q (w 0x208c0448d690f75 0x278442c4089802a 0xc1c00f88e08147 0x14fc5b640a98f76) (w 0x431f888d00f2 0xa6415181ad0816 0x16462b82c302ce 0x2b140258a6700aa))) (q (q (w 0x1b9454b86350cca 0x21044c7839b0dd2 0x2164183879d01a2 0x22400f87bb1106) (w 0xe6c52d81988003 0x1e7400f885901b2 0x28c44f4055802a 0x4441805500f3)) (q (w 0x63ce8089003e 0x344183809f10b1 0x4044801f0f76 0x2f442c40018f3a) (w 0x1e4000801509a2 0x63ce8089003e 0x216200ac30911c1 0x208c0008055800a)))) (q (q (q (w 0x22621482ec80f3 0x2db40a383f916aa 0x1b04562816502ce 0x14fc37486e50cca) (w 0x17944418c410736 0xabc11188771082 0x303444f409f822e 0x37c4468307013e)) (q (w 0x1e443b802910b2 0xa600f80010f76 0xa444683171105 0x216406f8079060e) (w 0x256c0f240298f76 0x220c2b085110a7e 0x72416c81310bf6 0x117c2dc85bf074e))) (q (q (w 0x2eec2708c5f1962 0x5a445088590126 0x45c446807906c2 0x27e0008029090a) (w 0x1d4410583e90091 0x227c05488a109c6 0xa42428079013e 0x62c00040498002)) (q (w 0x932014c029013f 0xa43dd885901be 0x40c580488053 0x24c0ff8bba8147) (w 0x121403c81691142 0xa602480010052 0x1eec42c803d1105 0xa6014889f0146)))))) (q (q (q (q (q (w 0x1263ea845101dd 0x1c142bb80f11231 0xc1417d83c50b56 0xfdc59584f3122a) (w 0x246a049c6fb0696 0x1c141d883ab0572 0x9ec48689870e1e 0x28e2a1805b0862)) (q (w 0x210400f809310b1 0x1e444688a11126 0x2ae19b889e8153 0x2442bc83ab0825) (w 0x15fc4e980fb06a2 0x1c0c2d585d11202 0x24344ce8c130e0a 0x1d3a048c3090862))) (q (q (w 0x20c63e85010832 0x1df4036818d05c2 0xabc111818f0122 0x210400f80ab022e) (w 0x2a403c888d0052 0xcb2036c00110b2 0x18a048c52f035e 0xc2439680910d5a)) (q (w 0x261c1598b7480c7 0xec402886bf0276 0x18c14186270e0e 0xc242a780cf01c2) (w 0x1b42a1803b0156 0x210400f846510b2 0x223401480011126 0x12201dc0a900f2)))) (q (q (q (w 0x30c3be8117031a 0x2164055854f0146 0x1e4054803b00da 0xa40008893003e) (w 0x2ba01dc877111a 0xa400084850322 0x12604f803b8076 0x21dc024802b0001)) (q (w 0xae03c88591106 0x208c01381ff0279 0xa4000802b02ae 0x17450840018076) (w 0x228c2d78b3a804f 0x10a4480895308ba 0x9c1e1864f0c9a 0x9e02e8a97025a))) (q (q (w 0x1ce2014c9a308c5 0x74317402b81fe 0xee06c8307003b 0x214a024c2370001) (w 0xe8c031c87d025e 0x34dc013406d94e6 0x28fa013c79510a2 0x89c3298ced0c3a)) (q (w 0x2c840968509073e 0x1740da80cb13fa 0x1a641cc86d880f3 0x28cc4a189b90a32) (w 0x1c1432b86811172 0x1dc421884f10e1e 0x1e406a8cdb0326 0x4bc4148511036a))))) (q (q (q (q (w 0x24401789d88123 0x9c097885d1052 0x64c499402f8a4a 0x246148804308b6) (w 0x9c0da802f0f1e 0x1194292806d0a86 0x9e0008049003e 0x2b43b8826f0141)) (q (w 0x4a43d6831300e6 0x17441488511ad2 0x72017c4650a4a 0x34dc6b488e90626) (w 0x9408e802f025e 0x1e02017c05d01b6 0x9408e803d1ad2 0xbc3c987950f1e))) (q (q (w 0x124000801f004e 0xf9a013c0491116 0x25e41a986150fa6 0x2142017c4250bb2) (w 0xf62a1882900f2 0x28ca00ec05d003a 0xcc0c987710102 0x336c063882910a2)) (q (w 0xbe400e80d901aa 0x1b41fe852500c2 0x760178a7308ca 0x1e3c3ca81b50121) (w 0x29cc00f801d0f2e 0x7600080270092 0x400e8a6301cd 0x76024888b0092)))) (q (q (q (w 0x9e4ec80c7007d 0x9a00ac015101d 0x4bc41a402780ba 0x8dc2aa80271052) (w 0x9e000801d003e 0xbe42e812f110d 0x9e0008237004e 0xec3d98cff0005)) (q (w 0xbe417b400390a2 0x1dc4003834b0026 0x1eb410d815310ae 0x1014331814c8027) (w 0xe6413882770d3e 0x72c0568b7d1176 0x57418380d10166 0x6d409788290026))) (q (q (w 0x14f429280630006 0x36c241813318ce 0xd84539846500ba 0x9c0178015046e) (w 0x7400f8001046e 0x1e641c580928007 0x1e02009c78f0f2e 0x107a00ac12916fa)) (q (w 0x4cc00a884b032a 0x1d9c00987930906 0x1c6c3408635140e 0x150c0da878f0ace) (w 0xc3cb87a10f2a 0x4539801f046e 0x33d44474003803a 0x2e345d6401390a6))))))))) (q (q (q (q (q (q (q (q (w 0x1c3c31386b50572 0x31c51984f3020a 0x216c03e88ab01aa 0x214a00ac05d1052) (w 0x17401d4027807a 0x1494094802711d2 0x8dc5398465066e 0x7c000801d0006)) (q (w 0x240c42a8014804f 0x9c00983fd0a86 0x745398465046e 0x36a009c01f0002) (w 0x4009823714c6 0x274c1848b9c8027 0x1c6431a894d067a 0x22642b389330e36))) (q (q (w 0x29cc3cb82370f2a 0x7400180130f1e 0x45f98001003e 0xe53381248003) (w 0x424095867d0df9 0x1a5446b401380ba 0x5608485db07aa 0x1bb448082cd10b1)) (q (w 0x21a43ce888d0422 0x26042ce401d8002 0x1b2c06a8737089a 0x1c0c1f881250d12) (w 0x176c621874b0c9a 0x228402585cf0356 0xa540ef804706ce 0x208c449884104ba)))) (q (q (q (w 0x227c28f879d020e 0x4434801d1152 0x2b6c1f08882803f 0x1034450858106ae) (w 0x24d446088d90366 0x2734327864d074e 0x147c00f805d1466 0x41c4118841003a)) (q (w 0x7600088690f3a 0xc32688c100f5 0x35a405087bb01a2 0x44348107111a) (w 0x97400e88770f3a 0xe413240039046 0x284102802100de 0xc14a81df06ce))) (q (q (w 0x208c00e887704ba 0xc4c56c83d08007 0x4434810701a2 0x7443b8025113e) (w 0x1e74001805d1046 0x208c00e895c8007 0x19ca001c0030f76 0x28e417f83af04e6)) (q (w 0x18743bd846d11b2 0x193432989351182 0x760da805d0c9e 0x41c068831311ad) (w 0x61c1298096803f 0x32dc4918495030a 0x224c42085db0a8e 0x310c65b80148043))))) (q (q (q (q (w 0x1c0c32180210612 0x230402c84fd0cd6 0x424545863b0dea 0x41c1da88e7139a) (w 0x224c420888d075a 0xc43b800110d2 0x1a0c5c940218f3a 0x228400a81df096e)) (q (w 0xc2408388030566 0x844548295113e 0x443488931082 0x563ce800310ee) (w 0x227c45489951119 0x543ce800110d2 0x10b413b80528043 0x41c47d8a310566))) (q (q (w 0x21dc00a80210612 0xc43488931082 0x227a00ac79d0002 0x9e00080218eda) (w 0x10ea017c48f0a15 0xe9c1d6888d052a 0x41c40188bd1142 0xc243ce800110d2)) (q (w 0x9a019c003004e 0x220a001c00303a2 0x287445e83ad003a 0x21a44498033020e) (w 0x76013879d0002 0x4434801f0f75 0xba00fc79d004e 0x7c0ca8c7d141a)))) (q (q (q (w 0x10fc14c80031142 0x740258a6700ba 0xe3ce8001002a 0x24d446088d90ab5) (w 0xa00ac64f0c9a 0x7e411801d80aa 0x77c16d819d077d 0x292400f4027852a)) (q (w 0xbc1848020805f 0x2232010c001003e 0x840018467195a 0x21641d084b3088a) (w 0x3ea010c00110d2 0x1c141258277036a 0xba44de83dd0bc6 0x841d083090966))) (q (q (w 0x4434801f10b2 0x860a38d48803f 0x208a017cc371105 0xe84222801d0172) (w 0x9c44683ad10b2 0x443480030067 0x80c0d6802e8073 0x4dc0618cc503ba)) (q (w 0x63c1a687bb0322 0x223401c88a1055e 0xc00f8877004e 0x44348859088a) (w 0x22340078882805f 0x3fc58088a108ce 0x744118003005e 0x21a442c83a1088a)))))) (q (q (q (q (q (w 0x43c019401d8002 0x21a4001801d017e 0x2343a7402f8002 0x114c1c68571027a) (w 0x5e41a687bb198a 0x223401788a1055e 0x194035810f004e 0x21643b6801d017e)) (q (w 0x7c43b800110d2 0x2374441401d8006 0x168c2d285610a7a 0x21a4222801d0b06) (w 0x208a013c4150002 0x224c4208005045e 0x21a445083a10006 0x3404c40058002))) (q (q (w 0xcec11a80831476 0x2162017c17d02ea 0x1eec0008869029e 0x1600288588067) (w 0x151444d839b09d5 0x16c13d88591106 0x1db444f8309003a 0xcc6b488230002)) (q (w 0x1f4201cc01f10ee 0x29c149828904c6 0xbc6628135001a 0x231c0cd874f010a) (w 0x139401c877d087e 0xc0c8876d1ad2 0x21dc01980050002 0xa4c0134003803e)))) (q (q (q (w 0x10d458b80390efa 0x133c09e8859141a 0xcc0028003094a 0xe00e801f10ee) (w 0x163cc8087103d 0x363ca80871035 0x2f6a00ec0410f21 0x8dc001401f810e)) (q (w 0xc0008074804f 0x237c6858672805f 0x9243268015044e 0x1742998a330b22) (w 0xba00ac109036a 0x540174033820e 0x29cc43e8889004e 0x171429e80330006))) (q (q (w 0x273c01340158006 0x5600a802f075a 0xf4406a80c70025 0x21f417c853d036a) (w 0x207401980610b8a 0xc0178a731122 0x2654013805d002a 0x20d2009c02f004e)) (q (w 0x150c35e80611436 0x20e4408884908f2 0x9c0178a73070a 0x4e00980150006) (w 0xbc4ca822b0005 0xc2427f4015804e 0x4c00a802f0742 0x4c40080028027))))) (q (q (q (q (w 0x4c0068002802b 0x12cc00183a31646 0x4009801d0742 0xe6c645402f802a) (w 0xc2598a7310fa 0x541d0802f0612 0x32b40008013003a 0x5422283a10966)) (q (w 0xbe0008013003a 0x12240ea8b2908e1 0x1c640e7820c8067 0x33c07082f10e22) (w 0x6d42b385110976 0x3439788990736 0xc00283a30a86 0x9c00e80150742))) (q (q (w 0x8ba002c0010026 0x541d080050716 0x2eb404a8258801b 0x1d1c11c87210af2) (w 0x56c2948bfb0c4e 0xe742d882a319da 0x257c15e8d05074a 0xc24222838b126a)) (q (w 0x1e6400a83a1000a 0x150c000801d075a 0x4c0018a730f2e 0x11144094039804e) (w 0x11ac4618d188077 0x7b415d403d8a86 0xc3c20485b115ce 0x1b0439183cb079a)))) (q (q (q (w 0xf407288a50de2 0xe406780e108ae 0x12ec255803b126a 0xe840028309088a) (w 0x741d68799002a 0x29cc3cb85430002 0xe601380130006 0x1cba01dc0130f29)) (q (w 0x29cc3cb803b0072 0x4c00e80150006 0x1bf201cc0270002 0x64433c81410096) (w 0x3844e0873f03e6 0xe6c0da80c3019e 0x172c29e87011132 0xc24013838b14e6))) (q (q (w 0x7400a83a1000a 0x42c00180390912 0xee0008013005e 0x4009800d0039) (w 0xca006c87f110e 0x644244850709be 0x1ecc0c884ef071e 0x5400e800d069a)) (q (w 0x42c00180390912 0xec0008013005e 0x1af438f810c8007 0x38439f81f30976) (w 0x14443978553019e 0xc44c839b036a 0xc2401d83ad0a86 0x541d08027000a))))))) (q (q (q (q (q (q (w 0x60008013003a 0x1cc2001c1d705ad 0x8141bb83bd0b7a 0x77c14a825d053a) (w 0x3621c841a800b 0x4e08c82b119f5 0x5648c855709e9 0x30416c81d706bd)) (q (w 0x9e15884510cb6 0x82017c05105bd 0x1e42010c44b095e 0x16d2019c00100e2) (w 0xc2c29083490352 0x2c9c47b80c90206 0x173c16a8b5b058e 0x1d201cc001088a))) (q (q (w 0x1f640fd403b8742 0xf600084a50296 0xb2a01fc0010449 0x419840478002) (w 0x12e00081148093 0xc92028c0010591 0x416740538002 0x16600080ea80ab)) (q (w 0xaa202dc00101e5 0x437540618002 0x196000833480c7 0xe42036c001070d) (w 0x41dd406f8002 0x1ce000831e80e3 0xfaa03ac0010271 0x427b40798002)))) (q (q (q (w 0x1f6000842080f7 0x18e2040c0010c45 0x432f40838002 0x21e0008674810b) (w 0x1e1a046c0010e19 0x40d440918002 0x25e000860e8127 0x13204cc00105c9)) (q (w 0x43ee404d8002 0x28600081d2813f 0x1fca051c0010221 0x43fa40a78002) (w 0x2ae00081488153 0x22ba056c00101c5 0x447940af8002 0x2e600089088167))) (q (q (w 0x24ea05dc001125d 0x430c40bd8002 0x306000891e817f 0x175a063c0010555) (w 0x410e40cb8002 0x3460008200819f 0x192a022c0010089 0x40de40d58002)) (q (w 0x36e00083b681b3 0xb9a06fc0010e65 0x40aa40e18002 0x39600080ec81c7) (w 0x148a073c0010abd 0x419340e98002 0x3b600080f481d7 0xa3a02fc00100bd))))) (q (q (q (q (w 0x405b40ef8002 0x3c600081b6816f 0x18f2079c0010385 0x40df40f58002) (w 0x3ee000825e81f3 0xd62080c00107ad 0x419941038002 0x43600084228213)) (q (w 0xc62087c0010881 0x405241118002 0x4560008344814b 0xa9208ec0010459) (w 0x3b412140018002 0x1a6034807e81db 0x125a03fc21f1439 0x17542568447028e))) (q (q (w 0x4a6531879c8247 0x4be0f1803b0ed9 0x47c3dd8d7103b1 0x4c64348445025e) (w 0x2d1c5c6862906d9 0x31543dd41358452 0x1fe083807e826f 0xe209cc1ad00dd)) (q (w 0x17c3ce413b8966 0x51e02687888283 0x18920a4c2f9010d 0x269c27987050b56) (w 0xbcc07c82208297 0x90c02c80a300aa 0x29d40e340598206 0x354040805b00de)))) (q (q (q (w 0x38202dc00101f6 0x17fa051c11701d2 0x1c4121405b80b6 0x2ba402c40cb8196) (w 0x1e7407d8001021e 0x28e051879c81c3 0x244408b860300b5 0xd0407080a30f76)) (q (w 0x180c411879d0002 0x32c269889e80b7 0xd2c5ac40a3821e 0x16c02680a30f76) (w 0x21a442c882310ee 0x18c12e837a80b7 0x3cc00982428147 0x2ea009c10f01f2))) (q (q (w 0x3b2065c0c301fe 0x1444640e181ca 0x48c46f830307a6 0x1c0c5ad85650f76) (w 0x12cc65080e10e0a 0x216402a88cd17a2 0x210408780130222 0x21dc44f88830b9e)) (q (w 0x1e744348877009a 0x2232002c05b00be 0x14fc15b8c71086e 0x10c44c284a50a7a) (w 0x1df4533839b0296 0x25d41a08491000e 0x220c05181a70152 0x18c02f879d10ee)))))) (q (q (q (q (q (w 0x1402d886910b2 0x1b0429f83d88027 0x2d6442c40e592a6 0x1e7443b80a30682) (w 0x16c00287bb00be 0x5b407140058026 0x12009c08d0e8a 0x17c43b879d009a)) (q (w 0x2741b1400580b6 0x2c243b4405b8bfe 0x27c07080508147 0x269c4cd834105f2) (w 0x27d2028c0610b9e 0xd2c0a5409f8292 0x3b611b800481c7 0x3a405dc1170175))) (q (q (w 0x134c40041118c06 0x10c25280a68247 0x1bc06181ad038e 0x16c032806d00e2) (w 0x1343c787950f2e 0x444076800514e6 0x16e0768111028e 0x1e543c084b501c5)) (q (w 0x2fcc0a3804d0f1e 0x16e00280ed00b6 0x794252833f0139 0x342435e88b9010e) (w 0x25d42a0839b0ece 0x29cc3c787950f2e 0x1202038c0eb00be 0x86422185c1093e)))) (q (q (q (w 0xa12043c11b186e 0x13403840a7835a 0x18c5ad85fe80e3 0x68c14d837b05f2) (w 0x1e0425a81bb00f6 0x16c038805f0f1e 0x3da02dc00501da 0x16a038c08d00ea)) (q (w 0x21202dc0ed009a 0x195c06d812501fe 0x263c02186e9035a 0x1c2046c7bd01a6) (w 0x26031805f0012 0xac09581eb0145 0x21bc0e480b901fe 0x3564200402b80ba))) (q (q (w 0x12ac5f883d505fa 0x193c09a40638976 0x9c4031809f0d5a 0x173c246834b0d42) (w 0xac0fa83ab0762 0x150428888731062 0x1740028a7310e2 0xae437839b01da)) (q (w 0x19403680c3011d 0x1741cd802b10f2 0x150442781110f26 0x14539887110de) (w 0x1b602d881901da 0x392038cbf30009 0x193432984ad097a 0x174015812d152e))))) (q (q (q (q (w 0x213c5c0839b038a 0x1b43d880710f26 0x20c443780ed1032 0x29cc02d887110e6) (w 0x21c0e3402b800a 0x30c0708ab5035a 0x184009807500de 0x57407580c1017a)) (q (w 0x21c443783930c06 0xac42780ed14e6 0x10ca036c05b000a 0x20fc5f286990dba) (w 0x1b045628125061e 0x1b7c372865712a6 0x26c4c780290dd2 0x1ec40781a3097e))) (q (q (w 0x1b43d88b810012 0x1e4c02e884f0736 0x14442a0802b00be 0x16c437883110e2) (w 0x16076800514e6 0x3b4020804d0f21 0x2162002c00510be 0x1a8a015c0050742)) (q (w 0x1c142bb85650126 0x32845938c030162 0x12cc16a82e911ee 0x173c2888859088a) (w 0x822020c8831126 0xb6c3ad80f300d6 0x10444681df052a 0x14015879d00c2)))) (q (q (q (w 0x1c0c01b888c8083 0x21642598bd10072 0x10401588931046 0x214201bc237000a) (w 0xe643f887d0276 0x12cc16a80cb1805 0x2162020c603088a 0xac41185cf0a62)) (q (w 0x16e03e81c68057 0x1ae232803b02f5 0x1b6002802b0246 0x1c843858b870029) (w 0x1d7c3b186b512fe 0x14425487c70eca 0x20a408987ad0a82 0x123428b804110aa))) (q (q (w 0x1465e8039119a 0x1ac03685cf14e6 0x560158037000a 0x20540168b231039) (w 0x29cc00a881b0156 0x216200ac0050056 0x54002814104ce 0xac232801e8057)) (q (w 0x22ca00ac005002a 0x237c07f804b0682 0x1194083810a803f 0x21dc5398871001e) (w 0x54427886f000a 0x37c0a883e4800b 0x180c07d80bb01a2 0x8c0e34015800a)))))))) (q (q (q (q (q (q (w 0x298c44140238166 0x1fbc015c00510c2 0x2fdc3ca402d910a 0x3344284037800a) (w 0xac44180370b9e 0x35a43d9402d805a 0xb440d88510f1a 0x220c002802b006e)) (q (w 0x5600a85fe8057 0x216409b80e9190d 0x1424281170696 0x1a00ac01517e6) (w 0x4cc26880910016 0x7400a81288017 0x2fcc4114015800a 0x54019812900be))) (q (q (w 0x77c6084015800a 0x114408c865b015e 0x43c08480a10486 0x9ec348402d80c2) (w 0xf343e48365080e 0x1acc17c84ad097a 0x19540478a970d82 0x2e2c02e839b0ca6)) (q (w 0x47c44987bb1ae2 0xde05588228067 0x12b425e81c501c9 0x311c446864d0ca6) (w 0xe6c07f8257024e 0x216404287bb1ae2 0x2104016808100ca 0x1b9c08f802b14c6)))) (q (q (q (w 0x8a01cc00509da 0xe6c02e808f0186 0x2c0548859019e 0x2e268806501e2) (w 0x210442c834b0065 0x298c015800509da 0x13b4373802b0016 0xda005c0050072)) (q (w 0x54292800b004a 0x2e00284ed0dce 0x76c0ef837705d5 0xb4087888d0102) (w 0x319c03085450a7e 0x1b9c03b800b0a7a 0x2e015800509da 0x8e48080fd0c09))) (q (q (w 0x38454280270485 0x2f240424027821e 0x299c17c807306d2 0x9c079806900aa) (w 0x43c411834b01c2 0x9e00286031ad2 0xf54019c42b0f91 0x1abc0828d590d7e)) (q (w 0x1df463082f50bee 0x129425584bb13ce 0xcc01140379082 0x1ab435781050d7e) (w 0x8e1cd8c6105ea 0x237c35f803305c5 0x1a9435586af04a2 0xac13d81e118c2))))) (q (q (q (q (w 0x31432640338696 0x5201ccb8b0c9e 0xd2c01c40338066 0x182420487c88073) (w 0x1aac35788df0d7e 0x1a640318687170e 0x173c246805d020a 0x102420740418696)) (q (w 0x4ac4f2864d016a 0x288a025c02b0736 0x1a640208d0d04e2 0xd2c02e802b0096) (w 0x12ec019803901ae 0x123400a88410956 0x1a92019c02b0b9e 0x1a1c5d686a104a2))) (q (q (w 0xd2c08286990c4e 0x240446f8a4e8073 0xe4095864f0c9a 0x2a5c06480d70696) (w 0xd2c019897305fa 0x17442085cf091a 0x9c015839b002a 0x1442c8d691046)) (q (w 0xce292800b002a 0x19ea01cc16307b5 0x47c42c8d71097e 0x67c53380418f76) (w 0xe4411804b80f6 0xac00280330f76 0x14531800b002a 0x542a280268067)))) (q (q (q (w 0x12013c02b0066 0x1eec01c88230096 0xac0058015004e 0x14019853d18ce) (w 0x2c03388688017 0xe6c537400b802a 0x47c42c8d71097e 0x6401840158f76)) (q (w 0x22d4401846b015a 0x1d7c480897f112a 0xac09f89970eba 0xe843ce805f1046) (w 0x6642c800b088a 0x223407f81df05b5 0x25fc030853f116a 0x208c01589970ebe))) (q (q (w 0x2c1d0879d00be 0x1b9a00cc8590032 0x119400284ed0eda 0x173c0668858804f) (w 0x660058019004e 0x64013c10d1045 0x6b42a280308033 0x1d7417c80e900aa)) (q (w 0x4fc4cb88030f76 0x216402f88230056 0x1f3c2ff800b0f3a 0x1d62018c0190016) (w 0x208c0838a130696 0xe602d80468067 0x16bc1d4842f07dd 0x22e401088c108d2)))))) (q (q (q (q (w 0x27744e6864f0c9a 0x1eec0cf877d00ae 0x946b4807b113e 0xac00281070066) (w 0x210444980190016 0x8611b80198062 0x35436f80c31129 0x1e5c00780ff003e)) (q (w 0xe841b08a730056 0x7c35d40258016 0x2c1d0800f08f2 0x9200fc02b0736) (w 0xe842228bf70e6a 0x64232800502f6 0x35a40b940258016 0xe843cb87890e5e))) (q (q (w 0x35a43c687b48063 0x94018801f103a 0x29cc0108bf702f6 0x119401580050032) (w 0x18437f40058016 0x1e2128101000e 0xe030835d0005 0x2ef2005c0810059)) (q (w 0x21dc17c84b30736 0x408a80590682 0x43c42c88830f3a 0x2284001800b113e) (w 0x3cc0ac4019800a 0x7e00288a101f2 0x86070807300a9 0x31ac0c783750655)))) (q (w 0x7f4248856109c6 0x3d422882a70a7e 0x220c54282430172 0xc3400c811f1ae2) (w 0x43c00f80210f76 0xc434800b113e 0x1428f88a110b2 0x4b))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14429962393),(1,17114193960),(2,127),(3,140204712935639),(4,9335174015814701645865),(5,139102650744872),(6,15101280465),(7,463926292795531286),(9,16980123805),(10,74959156763263486648303624),(11,3166854198917463134243431450031809169419567120),(12,1117010909450272792),(13,7895661374394757095449),(14,14362001432),(15,136353871601704),(16,95668518756486),(17,170158797841034072343142740462541610360849),(18,9150179592341371232296),(19,16643522600),(20,31435465893739874455027720),(23,12101532543344124960775),(26,124824173590529663033212935),(27,22655784514660660388034846478486174478792829247513),(28,97866468065321),(29,136903559970901),(30,869280498445983837),(31,12684992669),(32,9150287690828062334984),(33,3800484193329771479060),(34,17114341511),(36,11611119749),(38,53332085645337),(41,12953559213),(47,1581209),(48,179),(55,1540260),(57,12685000861),(59,1753174),(60,17114341526),(61,1581216),(62,11946795156),(63,463918595878232089),(65,136352059547782),(68,12101532543346071429188),(69,1013422626637553797),(70,41874596758553127526792636821043093512),(75,140204444475607),(76,17114579137),(78,1134990675491397656),(79,126035128849273411609468996),(82,138000320405637),(83,49871916738306089880461329),(91,6383294111765681569937),(92,1360022),(95,95668518756505),(99,17114833144),(106,12886130836),(108,881501563393400308432514646020),(115,17114341536),(116,10537345173),(117,12953559197),(119,16845750420),(122,17114169494),(124,11611185192),(129,103364361756712),(133,123159664394264),(135,14429511720),(138,140202833797273),(142,17114652712),(144,1144052852273717341),(151,14362312789),(152,9150548916647806312470),(156,1540133),(158,1117016417478754461),(189,16711860308),(216,89464348029149190027550728),(242,1603340847884836949),(243,1035923583015108649),(252,1531271707766267929),(254,2535568626940816239302622966947860),(266,963853893275656326),(283,2039848),(301,631421359645220204664640364694),(314,122113314174702019280207889),(321,14943448025054197751874),(325,1531277205459083332),(360,15385052987366054330388),(376,31435871794170939534786596),(444,703224901470980851875917242428),(447,876646),(449,463926292795531289),(452,32039670540121858879045636),(453,548888),(454,1613956),(457,1884387),(459,440737787552008046814729281559),(464,8322211925),(473,1148541614467678398),(497,5172628536712198169291481456713769),(502,15385052987366054699085),(509,129661279064764051601522700),(548,140204712927447),(581,14942245541958624911366),(636,4538385488073689104469),(658,876630),(684,37783433323425292444385340),(692,1612345298226176038),(752,140199679328406),(758,3837386691425694507076),(761,63144820480369490933441471402446692412),(767,16912449560),(781,1751936540138848260),(782,3481897),(795,14352044320389790793794),(810,3514649),(818,3547421),(823,3252517),(835,1783483730447679532),(839,139646433140805),(864,3481929),(880,2941269),(883,16912449632),(905,126034501659974905484714052),(919,3800484193329906098217),(941,136349710737540),(981,140202833797292),(997,1531292599561445461),(1003,140203236532443),(1005,10810089280713934290948),(1020,9408708776786176303238),(1022,187475121938517),(1024,16710795288),(1045,8117504253867792375965),(1061,1013428677172764817),(1098,1531279404482338836),(1102,4612068861781056102408),(1112,122113314174702019548758057),(1119,29961965646353279914391517415375372036078223695893),(1141,136904231288919),(1152,3416405),(1189,3579082728199984545812),(1190,3514709),(1210,106115489833105),(1223,12544240884268098887705),(1257,1531279404817883218),(1266,3837283092686849622024),(1274,15385147558010427047996),(1286,1148554259522642124),(1294,153937466695705),(1322,37782916814591228576940092),(1329,16711950551),(1337,2040039),(1339,117657945956485),(1355,3394583752915957219336),(1378,3481957),(1383,140200686010534),(1391,140204511650014),(1419,17114579116),(1431,193520556793941),(1478,175930249584699),(1493,463926292795531284),(1511,436899747094741012),(1518,136904231796761),(1529,16711868569),(1531,16711950489),(1537,436899747228958742),(1547,227054990303254),(1548,3800484193329906098258),(1561,140202632167596),(1568,1531279404817883156),(1577,1013431976714305681),(1602,1441256895997812796),(1676,12101532534548031938567),(1716,15101075613),(1720,1116978479696093205),(1724,9371648634557662142485)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2756143 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xeac082804f0069 0x1a1c31b861b012a 0x50c0a2866d0cde 0x2b141bc816501b2) (w 0x1b7c37285630cca 0xe6c4c781fd0dd2 0x3d40e482230a7e 0x144442088930172)) (q (w 0x6408f8d711106 0x843dd84bf061a 0x2c44f810f003e 0x228442c800310d2) (w 0xae00280250022 0x2b140b287db01b1 0x1ba4372804f0cca 0x14fc1cd898f002a))) (q (q (w 0x94008802b01fe 0x1eec6b8830d097e 0x6408f801f0042 0x21a4087800b113e) (w 0x216400185111082 0x2e00288831142 0x12fc2b486e113a5 0x72407c80bf0f76)) (q (w 0x220c3ad80b901ea 0x216422283a10006 0x3062008c0051142 0x40c03987bb097e) (w 0xc441879d0022 0x216400584450742 0x220a001c0051142 0x2c42c80030706)))) (q (q (q (w 0x228408e888c8007 0xe11b80050006 0x9a005c0051141 0x132001c2370006) (w 0x213c400817b08ca 0x209a008c00310b2 0x5600287a100be 0x4442c8a6302f5)) (q (w 0x6602688768023 0x2e34458401f8006 0x1ab438282830006 0x31c44f84b3013e) (w 0x15141cd88411126 0x41a088771106 0x44434801f0f3a 0x600588230006))) (q (q (w 0x41d087fd0515 0x4443b88830736 0x212c506850a8003 0x41c098401f832a) (w 0x227a010c01110d2 0xdc01140258892 0x4444185451126 0x133c41540238006)) (q (w 0x185421c80a5071a 0x96a013c4e30766 0xf8c05b813d0b02 0x1df4061819518a6) (w 0xd0401b8023152e 0x1e7402e8041004e 0x208c01281150f56 0x138c441839b1126))))) (q (q (q (q (w 0x44001800b0002 0x22340e482f08047 0x1d6c56f81ad0172 0x85c02480ef017e) (w 0x3a44418545162e 0x1782012c0030022 0x133c1c6875b1056 0x9450684390116)) (q (w 0x122c13a402580c2 0x6c468c8b8d0efa 0x1b04359801f112a 0x195421389010c3a) (w 0x28744f2864f0ca6 0x1e74247805d020e 0xe6c4208893004a 0x21a409788830a8a))) (q (q (w 0x441180030022 0x184a00fc0230016 0x160400685a3190a 0x158444686ad0fae) (w 0x295439789f50b9a 0x1eec18684bf0ab2 0x21a40978445003e 0x220c411839b0046)) (q (w 0xc00880010016 0x22543e588be8003 0x194c1f689010d82 0x1e82006c9e50c9e) (w 0x14232804d17e6 0x298c43d401f8006 0x7e0008005003e 0x1bc59782f90be5)))) (q (q (q (w 0x6b435687050eaa 0x17b404f894b129a 0x2741cd8c410086 0x1e4c3ca87970bfe) (w 0x8e0088a730716 0x1ec4168803f0271 0x174096889d0c9e 0x13443786e70736)) (q (w 0x18403e80c30046 0x2c5c29e80030022 0x1c5f980970b8a 0x11940008a730726) (w 0x2fcc3c44007803e 0x20640008465009a 0x45318003000e 0x3fc06180d4800f))) (q (q (w 0x11142598c03179e 0x1c01d801d0216 0x1c5ee80110002 0x6c430401f8002) (w 0x440018007003a 0x2fdc03f87948037 0x6c222801f0002 0x2eaa00ec0110006)) (q (w 0x3c07f80d50186 0x76008801b003a 0x18400783ad072d 0x1400880030d1e) (w 0x2872007c0050f42 0xe6c02e8107001a 0x2fdc3cb85c50a7a 0x7441c837f10fa)))))) (q (q (q (q (w 0x1c01d8a730036 0xc008801f0002 0x2003c3610003 0x10b41fd400d80be) (w 0x17c406e81610712 0x22401789d31882 0x2b1435e894d0ea6 0x79427c87130e32)) (q (w 0xc00885450736 0x29dc10a80388037 0x79c10b8c3308e6 0x1e402285c7159e) (w 0x543ce8a7300c2 0x1c000800d0006 0xd5c02287f8800f 0x40058061159e))) (q (q (w 0x1a00ac00101d6 0x1b7a00cc0030032 0x3fc00c81f9182e 0x2c00a87bb00f2) (w 0x5600380010022 0x138c61980530105 0x54022807900c2 0x82005c0010016)) (q (w 0x1c00580151ad2 0x56539800b8002 0x48403780a70efd 0x221c00980eb12ea) (w 0x400280030022 0x1bc17c80168027 0x6b4214842d0cca 0xa400d809b0dd2)))) (q (q (w 0x2340d18c410086 0x246bc87bf007a 0x1a3c2a2807b0026 0x2124443889110f6) (w 0x2c02e80770a4a 0x4003800d0022 0xe00a8003000a 0x400580970131)) (q (w 0x2242001c0770006 0xa003c887001e 0xe005800d11d6 0x260018a630015) (w 0x54006800700ed 0x262002c009000a 0x142e380e709f6 0x580030002)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h28 h36 h44 h47 h58 h59 h64 h81 h91 h92 h106 h114 h120 h122 h123 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2756143 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4041,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1031,(R u101 Z1939 101),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z286,(R Z4143 u114 114),Z286,Z286⟩,Z1213,(R Z2222 u123 123),Z3515⟩,⟨(R u15 Z513 15),Z1507,Z2479,Z3756⟩,⟨(R u15 Z736 15),(R (R Z1657 u92 92) u128 128),(R u120 Z2837 120),Z3918⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4074,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1998 101),Z3321⟩,⟨⟨(R Z375 u16 16),(R Z4166 u60 60),(R Z375 u16 16),(R Z375 u16 16)⟩,(R u57 Z1242 57),(R u101 Z2317 101),Z3570⟩,⟨Z567,Z1533,Z2606,Z3787⟩,⟨(R Z824 u79 79),Z1729,(R u120 Z2908 120),Z3939⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4097 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1111 85),(R Z2059 u100 100),Z3380⟩,⟨Z455,(R Z1313 u58 58),Z2349,Z3656⟩,⟨(R Z617 u92 92),Z1553,Z2651,Z3840⟩,⟨Z921,(R Z1814 u100 100),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3981⟩⟩,⟨⟨⟨Z172,(R Z4125 u114 114),Z172,Z172⟩,(R u85 Z1166 85),(R Z2142 u58 58),Z3454⟩,⟨Z479,(R u21 Z1449 21),Z2413,Z3708⟩,⟨Z688,Z1606,Z2753,Z3884⟩,⟨(R u91 Z979 91),(R u101 Z1895 101),(R u121 Z3144 121),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4045,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1039 u92 92),(R u37 Z1961 37),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨Z290,Z4148,Z290,Z290⟩,(R u120 Z1218 120),Z2268,Z3522⟩,⟨Z521,Z1513,(R Z2485 u128 128),Z3761⟩,⟨(R (R (R u15 Z748 15) u16 16) u47 47),(R u37 (R u1 Z1677 1) 37),(R u120 Z2841 120),Z3925⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4081 u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1079 21),(R u36 Z2016 36),Z3327⟩,⟨Z402,(R u121 (R u91 Z1265 91) 121),Z2332,Z3613⟩,⟨(R (R Z589 u28 28) u44 44),Z1539,(R Z2618 u59 59),Z3810⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1770 36),(R u57 Z2923 57),Z3946⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4101,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1130 21),(R u57 Z2074 57),Z3412⟩,⟨Z463,(R (R Z1337 u92 92) u122 122),Z2359,Z3663⟩,⟨Z625,Z1562,(R u120 Z2680 120),Z3868⟩,⟨Z936,(R u36 Z1837 36),(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z3995 u106 106)⟩⟩,⟨⟨⟨Z179,(R Z4130 u60 60),Z179,Z179⟩,(R u85 Z1170 85),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3463⟩,⟨Z486,Z1470,Z2425,Z3715⟩,⟨Z700,(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z2777 u56 56),Z3898⟩,⟨Z989,(R u101 (R Z1904 u69 69) 101),Z3178,(R Z4026 u114 114)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4065,Z35,Z35⟩,(R u21 Z1046 21),(R u37 Z1974 37),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u15 Z308 15),Z4153,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u120 Z1223 120),(R (R Z2275 u100 100) u106 106),Z3545⟩,⟨Z542,Z1518,(R u57 Z2490 57),Z3775⟩,⟨Z816,(R u101 (R u65 Z1703 65) 101),(R u120 Z2886 120),Z3930⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4085,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1086 21),(R u36 Z2029 36),Z3337⟩,⟨(R u1 Z408 1),(R u121 (R u91 Z1277 91) 121),Z2340,Z3617⟩,⟨Z598,Z1543,Z2630,Z3820⟩,⟨Z896,(R u36 Z1775 36),(R u57 Z2927 57),Z3952⟩⟩,⟨⟨⟨(R u36 Z151 36),(R (R Z4116 u106 106) u114 114),(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1142 21),(R u121 Z2106 121),Z3434⟩,⟨Z471,(R u91 Z1378 91),Z2371,Z3670⟩,⟨Z654,(R u91 Z1580 91),(R u37 (R u21 Z2710 21) 37),Z3876⟩,⟨Z955,(R (R u36 Z1844 36) u44 44),(R u57 Z3111 57),Z4003⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4134,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1187,Z2200,Z3500⟩,⟨Z497,(R u85 Z1482 85),(R (R (R Z2457 u16 16) u44 44) u47 47),Z3721⟩,⟨Z712,Z1634,(R Z2804 u114 114),(R Z3907 u106 106)⟩,⟨Z1012,(R u37 Z1908 37),(R Z3183 u58 58),(R Z4031 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4070,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1062 85),(R u101 Z1988 101),(R Z3263 u123 123)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4159,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u120 Z1227 120),(R u101 Z2304 101),Z3564⟩,⟨(R u91 Z554 91),Z1527,(R Z2563 u58 58),Z3782⟩,⟨Z820,(R u36 Z1724 36),(R u120 Z2897 120),Z3934⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4089,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1107 85),(R u120 Z2051 120),Z3341⟩,⟨(R u65 Z441 65),Z1305,Z2345,Z3651⟩,⟨Z613,Z1547,(R Z2645 u123 123),Z3825⟩,⟨Z901,Z1808,(R u121 Z2940 121),Z3956⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4121 u60 60) u106 106),(R u36 Z159 36),(R u36 Z159 36)⟩,Z1154,(R (R Z2138 u44 44) u58 58),Z3445⟩,⟨Z475,(R (R (R u91 Z1390 91) u92 92) u123 123),(R Z2380 u106 106),Z3689⟩,⟨(R (R Z668 u69 69) u79 79),Z1588,(R u101 (R u85 Z2736 85) 101),Z3880⟩,⟨Z968,(R u101 Z1890 101),(R u121 Z3132 121),Z4015⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4139,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1194,(R Z2217 u123 123),Z3509⟩,⟨(R Z508 u106 106),Z1500,Z2465,Z3735⟩,⟨Z721,(R Z1653 u92 92),Z2825,Z3911⟩,⟨Z1019,(R u37 Z1915 37),(R (R Z3205 u122 122) u128 128),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4042 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1036 u92 92),Z1957,Z3211⟩,⟨⟨Z287,(R (R Z4145 u60 60) u114 114),Z287,Z287⟩,(R u120 Z1215 120),Z2255,Z3517⟩,⟨Z516,Z1510,(R Z2482 u128 128),Z3758⟩,⟨(R (R u15 Z745 15) u16 16),(R (R Z1658 u92 92) u128 128),(R u120 Z2838 120),Z3920⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4076 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1076,(R u101 Z1999 101),Z3322⟩,⟨⟨(R Z378 u16 16),Z4167,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u57 Z1245 57),Z2325,Z3589⟩,⟨(R (R Z586 u16 16) u28 28),Z1536,(R Z2615 u59 59),Z3789⟩,⟨(R Z825 u79 79),Z1732,(R (R u120 Z2909 120) u128 128),Z3941⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4098 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1112 85),Z2064,Z3384⟩,⟨Z459,(R (R Z1314 u28 28) u58 58),Z2353,Z3658⟩,⟨(R u15 Z619 15),(R u15 Z1556 15),(R u36 Z2657 36),Z3854⟩,⟨Z923,(R u36 Z1819 36),(R (R (R Z3099 u122 122) u123 123) u128 128),Z3983⟩⟩,⟨⟨⟨Z173,Z4126,Z173,Z173⟩,(R u85 Z1167 85),(R (R Z2143 u44 44) u58 58),Z3456⟩,⟨Z480,(R u21 Z1455 21),Z2414,Z3710⟩,⟨(R Z693 u16 16),Z1608,Z2770,Z3885⟩,⟨(R u91 Z980 91),(R u101 Z1896 101),Z3155,(R Z4023 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4047 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1040 u92 92),(R u37 Z1962 37),(R (R Z3237 u47 47) u59 59)⟩,⟨⟨Z291,Z4149,Z291,Z291⟩,Z1219,(R (R Z2270 u100 100) u106 106),Z3524⟩,⟨(R u15 Z525 15),Z1515,(R Z2486 u128 128),Z3762⟩,⟨(R (R (R u15 Z749 15) u16 16) u47 47),(R u37 (R u1 Z1678 1) 37),Z2849,Z3926⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4082 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1080 21),(R u36 Z2018 36),Z3328⟩,⟨Z403,(R u121 Z1268 121),Z2335,Z3614⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1540,(R Z2619 u59 59),Z3813⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1771 36),(R u57 Z2924 57),Z3948⟩⟩,⟨⟨⟨Z141,Z4102,Z141,Z141⟩,(R u21 Z1131 21),(R u57 Z2076 57),Z3417⟩,⟨Z465,(R (R Z1338 u92 92) u122 122),Z2365,Z3665⟩,⟨(R Z643 u5 5),(R u15 Z1563 15),Z2682,Z3873⟩,⟨Z942,(R (R u36 Z1839 36) u44 44),(R (R (R Z3104 u92 92) u122 122) u128 128),Z3997⟩⟩,⟨⟨⟨Z181,Z4131,Z181,Z181⟩,(R u85 Z1171 85),(R (R Z2194 u44 44) u59 59),Z3467⟩,⟨Z488,(R u85 Z1475 85),(R Z2430 u79 79),Z3716⟩,⟨Z701,(R (R Z1630 u16 16) u64 64),(R u120 Z2793 120),Z3900⟩,⟨Z990,Z1905,(R (R Z3179 u58 58) u64 64),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4066,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1050 21),(R Z1983 u47 47),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u15 Z309 15),(R Z4156 u60 60),(R u15 Z309 15),(R u15 Z309 15)⟩,(R u120 Z1224 120),Z2276,Z3546⟩,⟨(R u91 Z546 91),Z1519,(R (R Z2537 u81 81) u114 114),Z3776⟩,⟨Z817,(R u101 (R u65 Z1704 65) 101),(R u120 Z2889 120),Z3931⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4086,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1103 85),(R Z2035 u56 56),Z3338⟩,⟨(R u1 Z417 1),(R u121 Z1280 121),Z2341,Z3618⟩,⟨Z604,Z1544,(R Z2641 u123 123),Z3821⟩,⟨Z897,Z1782,(R u57 Z2928 57),(R Z3953 u114 114)⟩⟩,⟨⟨⟨Z155,(R Z4117 u106 106),Z155,Z155⟩,(R u21 Z1143 21),(R u121 Z2109 121),Z3436⟩,⟨Z472,(R u91 Z1379 91),Z2375,Z3672⟩,⟨Z663,Z1583,(R u37 (R u21 Z2716 21) 37),Z3877⟩,⟨(R Z957 u27 27),(R u37 Z1873 37),(R u57 Z3112 57),Z4006⟩⟩,⟨⟨⟨Z258,Z4135,Z258,Z258⟩,Z1188,Z2203,Z3501⟩,⟨Z499,(R u85 Z1487 85),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3722⟩,⟨Z718,Z1635,Z2806,Z3908⟩,⟨(R Z1013 u28 28),(R u37 Z1910 37),(R (R Z3184 u58 58) u64 64),Z4032⟩⟩⟩,⟨⟨⟨⟨Z61,(R Z4071 u114 114),Z61,Z61⟩,(R u85 Z1064 85),(R u101 Z1995 101),Z3317⟩,⟨⟨Z353,Z4160,Z353,Z353⟩,(R u120 Z1228 120),(R u101 Z2311 101),Z3566⟩,⟨(R u91 Z558 91),Z1529,(R Z2565 u58 58),Z3783⟩,⟨Z821,(R u36 Z1726 36),(R u120 Z2901 120),Z3935⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4090,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1108 85),Z2052,Z3351⟩,⟨(R u65 Z443 65),(R (R Z1310 u28 28) u58 58),Z2346,Z3652⟩,⟨(R Z614 u92 92),Z1548,(R Z2646 u123 123),Z3830⟩,⟨Z903,Z1809,(R u121 Z2941 121),(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4122 u106 106),(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1156 85),(R Z2139 u44 44),Z3446⟩,⟨Z476,(R (R (R u91 Z1391 91) u92 92) u123 123),(R Z2381 u106 106),Z3690⟩,⟨(R (R Z670 u69 69) u79 79),(R u91 Z1592 91),(R u101 (R u85 Z2742 85) 101),Z3881⟩,⟨Z969,(R u101 Z1891 101),(R u121 Z3137 121),Z4017⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4140,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1199,(R Z2219 u123 123),Z3510⟩,⟨(R Z510 u106 106),Z1501,Z2468,Z3742⟩,⟨Z722,(R (R Z1654 u92 92) u128 128),Z2826,Z3913⟩,⟨Z1022,Z1931,(R (R Z3206 u122 122) u128 128),Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4043,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1037 u92 92),Z1958,(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨Z288,(R Z4146 u114 114),Z288,Z288⟩,Z1216,Z2256,Z3519⟩,⟨(R u15 Z517 15),Z1511,Z2483,Z3759⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u37 (R u1 Z1666 1) 37),(R u120 Z2839 120),Z3922⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4077,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1077 21),(R u101 Z2000 101),Z3323⟩,⟨Z400,(R u57 Z1254 57),Z2329,Z3598⟩,⟨(R (R Z587 u16 16) u44 44),Z1537,(R Z2616 u59 59),Z3791⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R u120 Z2910 120) u128 128),Z3943⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4099,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1128,(R u57 Z2067 57),Z3395⟩,⟨Z460,Z1331,Z2354,Z3660⟩,⟨(R u15 Z621 15),Z1557,(R u36 Z2663 36),Z3861⟩,⟨Z926,(R u36 Z1825 36),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z3987⟩⟩,⟨⟨⟨Z175,Z4127,Z175,Z175⟩,(R u85 Z1168 85),Z2170,Z3458⟩,⟨Z481,(R u21 Z1458 21),Z2416,Z3712⟩,⟨(R Z694 u16 16),(R (R Z1627 u16 16) u28 28),Z2771,Z3886⟩,⟨(R u91 Z982 91),(R u101 Z1898 101),Z3158,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4048,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1041 u92 92),(R u37 Z1970 37),Z3251⟩,⟨⟨Z293,(R Z4151 u60 60),Z293,Z293⟩,(R u120 Z1221 120),(R (R Z2271 u100 100) u106 106),Z3525⟩,⟨(R u15 Z530 15),Z1516,(R Z2487 u128 128),Z3763⟩,⟨Z814,(R u101 (R u65 Z1692 65) 101),Z2850,Z3927⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4083,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1083 21),(R u36 Z2022 36),Z3331⟩,⟨Z404,(R u121 Z1271 121),Z2336,Z3615⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1541,Z2623,Z3816⟩,⟨Z883,(R u36 Z1773 36),(R u57 Z2925 57),(R Z3950 u106 106)⟩⟩,⟨⟨⟨Z149,(R Z4114 u106 106),Z149,Z149⟩,(R u21 Z1132 21),(R u57 Z2080 57),Z3432⟩,⟨Z466,(R Z1339 u122 122),Z2369,Z3666⟩,⟨Z650,(R u15 Z1569 15),(R u120 Z2691 120),Z3874⟩,⟨Z943,(R (R u36 Z1842 36) u44 44),Z3105,Z3999⟩⟩,⟨⟨⟨Z184,Z4132,Z184,Z184⟩,Z1180,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3488⟩,⟨Z491,(R u85 Z1478 85),Z2435,Z3718⟩,⟨Z710,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u120 Z2794 120),Z3901⟩,⟨Z992,(R u37 Z1906 37),(R (R Z3180 u58 58) u64 64),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4068 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u15 Z320 15),(R Z4157 u60 60),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1225,(R u37 Z2285 37),Z3557⟩,⟨Z547,Z1521,Z2560,Z3778⟩,⟨Z818,Z1712,(R u120 Z2891 120),(R Z3932 u114 114)⟩⟩,⟨⟨⟨Z113,(R Z4087 u114 114),Z113,Z113⟩,(R u85 Z1104 85),(R u120 Z2045 120),Z3339⟩,⟨(R u1 Z420 1),Z1288,Z2342,Z3619⟩,⟨Z606,Z1545,(R Z2642 u123 123),Z3823⟩,⟨Z898,Z1785,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3954⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4118 u106 106),(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1144 21),(R Z2112 u106 106),Z3437⟩,⟨Z473,(R u91 Z1384 91),(R Z2377 u106 106),Z3677⟩,⟨(R (R Z665 u69 69) u79 79),(R u91 Z1584 91),(R u37 (R u21 Z2719 21) 37),Z3878⟩,⟨(R Z962 u27 27),(R u37 (R Z1888 u5 5) 37),(R u57 Z3117 57),(R Z4011 u60 60)⟩⟩,⟨⟨⟨Z261,Z4136,Z261,Z261⟩,Z1190,Z2205,Z3505⟩,⟨Z502,(R u85 Z1488 85),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3724⟩,⟨Z719,Z1640,Z2823,Z3909⟩,⟨(R Z1014 u28 28),(R u37 Z1911 37),Z3192,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4072,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1066 85),(R u101 Z1996 101),Z3318⟩,⟨⟨Z359,Z4161,Z359,Z359⟩,Z1229,(R u101 Z2313 101),Z3568⟩,⟨(R Z560 u79 79),Z1530,(R Z2567 u58 58),Z3784⟩,⟨Z822,(R u36 Z1727 36),(R (R u120 Z2906 120) u128 128),(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4093,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1109 85),(R u120 Z2053 120),Z3372⟩,⟨(R u65 Z447 65),(R (R Z1311 u28 28) u58 58),Z2347,Z3653⟩,⟨(R Z615 u92 92),Z1550,Z2647,Z3833⟩,⟨Z904,Z1811,(R u121 Z2943 121),Z3959⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4123 u106 106),(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1157 85),(R (R Z2140 u44 44) u58 58),Z3449⟩,⟨Z477,(R (R (R u91 Z1392 91) u92 92) u123 123),Z2409,Z3691⟩,⟨Z671,(R u91 Z1597 91),(R u101 (R u85 Z2745 85) 101),Z3882⟩,⟨(R u91 Z970 91),(R u101 Z1892 101),(R u121 Z3138 121),Z4019⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z4141 u114 114),(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1205 u56 56),(R Z2220 u123 123),Z3512⟩,⟨(R Z511 u106 106),Z1504,Z2474,Z3746⟩,⟨Z723,(R (R Z1655 u92 92) u128 128),(R Z2829 u56 56),(R Z3915 u60 60)⟩,⟨Z1025,(R u101 Z1933 101),(R (R Z3207 u122 122) u128 128),(R Z4039 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4044,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1038,(R u37 Z1959 37),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨Z289,(R Z4147 u114 114),Z289,Z289⟩,(R u120 Z1217 120),Z2259,Z3521⟩,⟨(R u15 Z519 15),Z1512,(R Z2484 u128 128),Z3760⟩,⟨(R (R (R u15 Z747 15) u16 16) u47 47),(R u37 (R u1 Z1672 1) 37),(R u120 Z2840 120),Z3923⟩⟩,⟨⟨⟨Z88,Z4078,Z88,Z88⟩,(R u21 Z1078 21),Z2011,Z3325⟩,⟨Z401,(R Z1256 u27 27),Z2330,Z3602⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1538,Z2617,Z3792⟩,⟨(R u21 (R u1 Z842 1) 21),Z1765,(R (R u120 Z2911 120) u128 128),Z3944⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4100,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,(R u57 Z2070 57),Z3399⟩,⟨Z462,(R (R Z1336 u92 92) u122 122),Z2358,Z3661⟩,⟨(R u15 Z622 15),(R u15 Z1561 15),(R u120 Z2678 120),Z3866⟩,⟨(R (R Z932 u81 81) u114 114),(R u36 Z1831 36),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z3990⟩⟩,⟨⟨⟨Z178,Z4128,Z178,Z178⟩,(R u85 Z1169 85),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3460⟩,⟨Z484,(R u21 Z1464 21),Z2420,Z3713⟩,⟨(R Z697 u16 16),(R (R Z1628 u28 28) u64 64),(R Z2776 u56 56),Z3895⟩,⟨(R Z985 u81 81),(R u101 Z1901 101),Z3166,Z4025⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4049,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1044 21),(R u37 Z1971 37),Z3253⟩,⟨⟨Z300,Z4152,Z300,Z300⟩,Z1222,(R (R Z2273 u100 100) u106 106),Z3539⟩,⟨(R u91 Z541 91),Z1517,Z2488,Z3764⟩,⟨Z815,(R u101 (R u65 Z1698 65) 101),Z2858,(R Z3929 u106 106)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4084,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1085 21),(R u36 Z2024 36),Z3333⟩,⟨Z405,(R u121 (R u91 Z1274 91) 121),Z2339,Z3616⟩,⟨Z595,Z1542,Z2627,Z3817⟩,⟨Z894,(R u36 Z1774 36),(R u57 Z2926 57),Z3951⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4115 u106 106),(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1133 21),(R u121 Z2102 121),Z3433⟩,⟨Z469,(R (R Z1340 u92 92) u122 122),Z2370,Z3668⟩,⟨Z651,(R u15 Z1573 15),(R (R Z2697 u100 100) u114 114),Z3875⟩,⟨Z946,(R (R u36 Z1843 36) u44 44),(R u57 Z3106 57),(R Z4001 u114 114)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4133 u114 114),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1182,Z2197,Z3491⟩,⟨Z496,(R u85 Z1481 85),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3719⟩,⟨Z711,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u120 Z2795 120),Z3905⟩,⟨(R Z1011 u28 28),(R u37 Z1907 37),(R (R Z3181 u58 58) u64 64),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4069,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1060 85),(R u101 Z1986 101),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R Z323 u5 5),Z4158,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u120 Z1226 120),(R Z2299 u47 47),Z3563⟩,⟨(R u91 Z548 91),Z1525,(R Z2562 u58 58),Z3780⟩,⟨Z819,(R u36 Z1723 36),(R u120 Z2892 120),Z3933⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4088 u114 114),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1106 85),Z2046,Z3340⟩,⟨(R u65 Z434 65),Z1296,Z2343,Z3620⟩,⟨(R Z612 u92 92),Z1546,(R Z2644 u123 123),Z3824⟩,⟨Z899,Z1791,(R u121 Z2939 121),Z3955⟩⟩,⟨⟨⟨Z158,(R Z4119 u106 106),Z158,Z158⟩,(R u21 Z1145 21),Z2135,Z3439⟩,⟨Z474,(R (R (R u91 Z1389 91) u92 92) u123 123),(R Z2378 u106 106),Z3680⟩,⟨(R (R Z666 u69 69) u79 79),(R u91 Z1586 91),(R u37 (R u21 Z2720 21) 37),Z3879⟩,⟨(R u91 Z967 91),(R u101 Z1889 101),(R u57 Z3118 57),Z4013⟩⟩,⟨⟨⟨Z262,(R Z4138 u60 60),Z262,Z262⟩,Z1193,Z2214,Z3508⟩,⟨(R Z507 u106 106),Z1496,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3733⟩,⟨Z720,Z1646,Z2824,(R Z3910 u114 114)⟩,⟨(R Z1015 u28 28),(R u37 Z1913 37),Z3193,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4073,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1068 85),(R u101 Z1997 101),Z3319⟩,⟨⟨Z369,(R Z4165 u60 60),Z369,Z369⟩,Z1235,(R u101 Z2316 101),Z3569⟩,⟨Z565,Z1532,Z2594,Z3786⟩,⟨Z823,(R u36 Z1728 36),(R (R u120 Z2907 120) u128 128),Z3938⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4094,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1110 85),(R u120 Z2057 120),Z3375⟩,⟨(R u65 Z449 65),(R (R Z1312 u28 28) u58 58),Z2348,Z3654⟩,⟨(R Z616 u92 92),Z1551,(R u36 Z2650 36),Z3835⟩,⟨Z920,(R Z1813 u100 100),(R u121 Z2944 121),Z3960⟩⟩,⟨⟨⟨Z162,Z4124,Z162,Z162⟩,(R u85 Z1159 85),(R (R Z2141 u44 44) u58 58),Z3452⟩,⟨Z478,(R (R u91 Z1393 91) u123 123),Z2411,Z3707⟩,⟨Z678,(R Z1603 u79 79),(R u101 (R u85 Z2746 85) 101),Z3883⟩,⟨(R u91 Z971 91),(R u101 Z1894 101),(R u121 Z3143 121),Z4020⟩⟩,⟨⟨⟨Z284,(R Z4142 u114 114),Z284,Z284⟩,(R Z1206 u56 56),(R Z2221 u123 123),Z3514⟩,⟨Z512,Z1506,Z2476,Z3747⟩,⟨(R u15 Z735 15),(R Z1656 u128 128),(R Z2830 u56 56),Z3917⟩,⟨Z1028,(R u101 Z1934 101),(R Z3209 u122 122),Z4040⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
