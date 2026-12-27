import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2751668 : Store4 := (node (node (node (node (node (lf 57349) (lf 1433773) (lf 7449747535) (lf 16712130775)) (node (lf 13892722831) (lf 1466419) (lf 9076798002144061472918) (lf 3244321)) (node (lf 14563844233) (lf 106115557138605) (lf 53332622835744) (lf 126453501706256)) (node (lf 125905692598437) (lf 1613893) (lf 876643) (lf 123157516910646))) (node (node (lf 4630683653) (lf 11879686285) (lf 6510223439) (lf 8523833403)) (node (lf 10134659219) (lf 33538661720085) (lf 14967070875) (lf 3178801)) (node (lf 12684894365) (lf 69823350956079) (lf 128108474179749) (lf 1278059)) (node (lf 56628540153895) (lf 6912925767) (lf 15906676941) (lf 136352327729216))) (node (node (lf 2617434119) (lf 4058562945784431820814) (lf 5839167571) (lf 69827176546366)) (node (lf 12147990677) (lf 30239925518358) (lf 1008926177527169180) (lf 3211601)) (node (lf 158336117121040) (lf 12819292335) (lf 131407143297191) (lf 17046683683)) (node (lf 819750800968704134) (lf 5436383241) (lf 140203773452463) (lf 125358553464916))) (node (node (lf 2751537157) (lf 11215841098488869093392) (lf 5704810516) (lf 3293443)) (node (lf 14429642899) (lf 12685107355) (lf 15101321431) (lf 3187075)) (node (lf 319523) (lf 106115691421857) (lf 7047258153) (lf 105565196386356)) (node (lf 97318121824393) (lf 1925339) (lf 811059) (lf 15772418144)))) (node (node (node (lf 1106053) (lf 1925295) (lf 14027448519) (lf 17114783927)) (node (lf 2951695242168969052168) (lf 3959873587) (lf 15101272279) (lf 3227941)) (node (lf 118757323341960) (lf 12953559213) (lf 15101206689) (lf 1277987)) (node (lf 99517413499013) (lf 5704818693) (lf 1925347) (lf 15772074038))) (node (node (lf 11074084997) (lf 15906218149) (lf 53331750395921) (lf 2056411)) (node (lf 1220629) (lf 32988905898004) (lf 1794261) (lf 3309875)) (node (lf 14966841505) (lf 106115691405495) (lf 1062975421309026468) (lf 11274616867)) (node (lf 88858040197222780681601030) (lf 56630687883271) (lf 69826438291503) (lf 14362001475))) (node (node (lf 10134560903) (lf 12819226791) (lf 5839151123) (lf 1148555360443678942)) (node (lf 14295670933) (lf 1107989974220161174) (lf 53332690001999) (lf 3228003)) (node (lf 1319057) (lf 9371810785588751548590) (lf 9076843046387410583718) (lf 11274838056)) (node (lf 1384489) (lf 57179973910536) (lf 16040927409) (lf 136353669906516))) (node (node (lf 11342520455) (lf 11879702697) (lf 1761367) (lf 3211529)) (node (lf 12282159239) (lf 9224227824150620029082) (lf 140202699612375) (lf 3342715)) (node (lf 29140078370853) (lf 869299194305052832) (lf 128108608659625) (lf 117659824472116)) (node (lf 128104984289445) (lf 7315529805) (lf 2023651) (lf 15301697636)))) (node (node (node (lf 1597575) (lf 3288703013) (lf 14966972615) (lf 2039929)) (node (lf 7674638256168252850316) (lf 12550840499) (lf 16711885013) (lf 3309863)) (node (lf 155037179535378) (lf 12685058205) (lf 106993846205060452603936802) (lf 12886179904)) (node (lf 810742502202318980) (lf 125908377247941) (lf 1639370194860933164) (lf 13087801408))) (node (node (lf 11074183301) (lf 3288719399) (lf 123709085573265) (lf 16846119099)) (node (lf 1243039678052057092) (lf 99517749035156) (lf 1843413) (lf 3350935)) (node (lf 855771900466610318) (lf 12953575607) (lf 56631493189671) (lf 1597475)) (node (lf 96218610196615) (lf 127008023044231) (lf 13503584176538449985582) (lf 15436636262))) (node (node (lf 13355835527) (lf 16040583343) (lf 14698602707) (lf 1148553160883421374)) (node (lf 7822230220957683957892) (lf 4228358203) (lf 69825364418639) (lf 3309933)) (node (lf 15101075617) (lf 35738356162593) (lf 66527500755045) (lf 123156577386536)) (node (lf 26940786647049) (lf 12175328519692063703106) (lf 1071986469257216176) (lf 126458199326806))) (node (node (lf 756683911430455428) (lf 97318390276241) (lf 47834259308566) (lf 3211543)) (node (lf 14429642899) (lf 1423172670715281452) (lf 14967038159) (lf 98965710602256)) (node (lf 55528088969221) (lf 565315) (lf 16712016101) (lf 12080472116)) (node (lf 1044928033423917192) (lf 1679557) (lf 2056403) (lf 15435915366)))) (node (node (node (lf 1409359877) (lf 7315234853) (lf 14966972559) (lf 136905708339416)) (node (lf 1543675923) (lf 12550824083) (lf 6376087635) (lf 3244331)) (node (lf 981886983818403986) (lf 35738356244535) (lf 486445941139456036) (lf 14362574934)) (node (lf 30239724216359) (lf 1026932878448541828) (lf 15906676909) (lf 125357211287616))) (node (node (lf 1105927) (lf 3154436111) (lf 14027432081) (lf 69827243663455)) (node (lf 99516339626131) (lf 30239992635415) (lf 1745101) (lf 3244363)) (node (lf 999903581216882830) (lf 17114341567) (lf 468430992672604198) (lf 15301640227)) (node (lf 127004935774343) (lf 5436399685) (lf 17114718415) (lf 16644595832))) (node (node (lf 7305658333200028598407) (lf 35737416622121) (lf 46734814781461) (lf 3195139)) (node (lf 1252030384766599174) (lf 8254906427) (lf 140202833862875) (lf 3285391)) (node (lf 12953329809) (lf 292768064666468384) (lf 66527500754985) (lf 15771959336)) (node (lf 468400752277372936) (lf 1695939) (lf 1007715) (lf 139652339056726))) (node (node (lf 112711552966797) (lf 12953460905) (lf 9076798002144061571270) (lf 3244315)) (node (lf 14429905047) (lf 12953559227) (lf 1843297) (lf 116557896908816)) (node (lf 88253503491431971867082756) (lf 1614019) (lf 1117020816129425576) (lf 105565330604086)) (node (lf 483373) (lf 1679501) (lf 1728691) (lf 16644923512))))) (node (node (node (node (lf 155653) (lf 1532077) (lf 6375989319) (lf 16712130743)) (node (lf 13892706439) (lf 3691421747) (lf 9076798001593970114710) (lf 3277089)) (node (lf 87970997764232) (lf 106115557138589) (lf 6510215200) (lf 15771762704)) (node (lf 99517145063557) (lf 5704884293) (lf 1007723) (lf 125356540198966))) (node (node (lf 4630814725) (lf 15906250925) (lf 5436465169) (lf 8255135803)) (node (lf 14161191059) (lf 32988906012708) (lf 15101288661) (lf 3211569)) (node (lf 10537312397) (lf 69823216705591) (lf 1062977070778040516) (lf 1925276)) (node (lf 56627600613383) (lf 5839052807) (lf 15906676909) (lf 139650862661696))) (node (node (lf 4764917767) (lf 11879702695) (lf 6107603027) (lf 69827176415294)) (node (lf 14295474325) (lf 34088551759894) (lf 1826911) (lf 3211615)) (node (lf 1319069) (lf 140200551833775) (lf 9076870068535266394310) (lf 98967321215016)) (node (lf 1035927981531660455) (lf 57179973926980) (lf 9372022478413690945710) (lf 126458065109076))) (node (node (lf 2751602697) (lf 11215908654132681342992) (lf 14564368581) (lf 3318163)) (node (lf 1237127) (lf 16845873339) (lf 140202833862863) (lf 3219847)) (node (lf 417827) (lf 869299194305052832) (lf 8121032745) (lf 12080144436)) (node (lf 128104984289447) (lf 1053962173398220994) (lf 679987) (lf 136354475212896)))) (node (node (node (lf 1204357) (lf 1925307) (lf 14966989007) (lf 16577781975)) (node (lf 114910844559503) (lf 3691405331) (lf 16711885015) (lf 3309861)) (node (lf 118757994446984) (lf 12953559197) (lf 1013431976446263456) (lf 11275567144)) (node (lf 125906229502117) (lf 6778560517) (lf 2056427) (lf 136351656640566))) (node (node (lf 13221568645) (lf 12684992653) (lf 6510223377) (lf 2056379)) (node (lf 46732801122323) (lf 99517816152213) (lf 14698586269) (lf 3244349)) (node (lf 14966546575) (lf 12953575611) (lf 1062977070777794724) (lf 12080021539)) (node (lf 88859811084653856798556166) (lf 98531217821735768159698950) (lf 69826438094895) (lf 14362894422))) (node (node (lf 11208302727) (lf 11745419407) (lf 14430150867) (lf 1148555360443678910)) (node (lf 99516339626117) (lf 1107986125593821334) (lf 69825498701911) (lf 3309923)) (node (lf 1581217) (lf 1581121) (lf 9076870068535266164902) (lf 13087604776)) (node (lf 26940786663461) (lf 647245) (lf 15906709681) (lf 139652204838996))) (node (node (lf 9731907717) (lf 12953460911) (lf 52232641372183) (lf 3178773)) (node (lf 14429642887) (lf 1548349) (lf 14967070935) (lf 10470162448)) (node (lf 55528357437477) (lf 106115624206496) (lf 16712016103) (lf 123157382692916)) (node (lf 128104447385737) (lf 14027432133) (lf 2023635) (lf 15772450916)))) (node (node (node (lf 1597587) (lf 4094042157) (lf 16040714439) (lf 136905708339416)) (node (lf 7674638256168252850312) (lf 12148170899) (lf 16711950553) (lf 3326247)) (node (lf 10537361555) (lf 12684992669) (lf 15504023779) (lf 1278019)) (node (lf 1026915284316102788) (lf 125907840311429) (lf 1639370194860736556) (lf 116561118134336))) (node (node (lf 13221666949) (lf 4228259887) (lf 14027448465) (lf 1941693)) (node (lf 10537312403) (lf 846776247694688404) (lf 1843405) (lf 3342663)) (node (lf 999887088542466190) (lf 140200686117047) (lf 61029808136231) (lf 14227767331)) (node (lf 127005338443943) (lf 963883583311200390) (lf 17114718439) (lf 1925187))) (node (node (lf 11208417415) (lf 16040452239) (lf 14430134419) (lf 9408965512754617893054)) (node (lf 1237015) (lf 4094124083) (lf 12913288357932669026382) (lf 3342701)) (node (lf 10805813393) (lf 35738221944865) (lf 7047274597) (lf 125355600674856)) (node (lf 216195324652584968) (lf 1695949) (lf 130857723101360) (lf 14362173526))) (node (node (lf 86321394720901) (lf 11879686313) (lf 51682885550102) (lf 3227927)) (node (lf 118209782145171) (lf 1423171021246464044) (lf 17114587351) (lf 100065222246416)) (node (lf 29140078338053) (lf 581699) (lf 15638241449) (lf 15772057652)) (node (lf 1044931881915957384) (lf 15906480325) (lf 2056371) (lf 15772467302)))) (node (node (node (lf 2483101701) (lf 7315365933) (lf 16040714383) (lf 16712007896)) (node (lf 3422724115) (lf 837769598330101906) (lf 8255168603) (lf 3260715)) (node (lf 103914386186381) (lf 69823350956091) (lf 468429893160960036) (lf 15033663584)) (node (lf 25841275035655) (lf 1630279) (lf 1941709) (lf 126456722931776))) (node (node (lf 1543577607) (lf 7449468967) (lf 15101206673) (lf 69827243532351)) (node (lf 117108525670547) (lf 34638307581975) (lf 14295867549) (lf 3260747)) (node (lf 1318945) (lf 12819325111) (lf 495453140528185382) (lf 15435874339)) (node (lf 100617059360903) (lf 7047012421) (lf 17114718383) (lf 17047249022))) (node (node (lf 1122313) (lf 26941189333009) (lf 5704925252) (lf 3227907)) (node (lf 1252047976952643590) (lf 4501284810151336230938) (lf 15101321435) (lf 3309935)) (node (lf 15100813457) (lf 35738289045536) (lf 7047274537) (lf 136350717116456)) (node (lf 468400752277356552) (lf 1794255) (lf 1007699) (lf 125359358771296))) (node (node (lf 918828892453707908) (lf 11879653521) (lf 8191327264458147414166) (lf 3277083)) (node (lf 118209782145159) (lf 103916399665309) (lf 53332689952801) (lf 117657408552976)) (node (lf 88255274378863047984037892) (lf 1630403) (lf 1925227) (lf 13087719478)) (node (lf 483375) (lf 1695823) (lf 1126035161941164210) (lf 17046683755))))) (node (node (node (node (lf 155655) (lf 1925293) (lf 7449731143) (lf 17114783975)) (node (lf 13892968591) (lf 3959857203) (lf 136903762043093) (lf 3178789)) (node (lf 972865490509791368) (lf 12953559221) (lf 15101321425) (lf 136349106503696)) (node (lf 125906229469349) (lf 6778626117) (lf 1941739) (lf 126456051843126))) (node (node (lf 9463472261) (lf 12684992677) (lf 53331750412305) (lf 13946306040904549089338)) (node (lf 14161207443) (lf 32988906012692) (lf 1843419) (lf 3260721)) (node (lf 12684861589) (lf 69823216672815) (lf 1062977070778040484) (lf 16644276344)) (node (lf 56628540203047) (lf 6912794631) (lf 1957999) (lf 14227767363))) (node (node (lf 4765048839) (lf 12819243183) (lf 5704933395) (lf 69826371108926)) (node (lf 12147925125) (lf 855784546461073558) (lf 53332690034775) (lf 3318163)) (node (lf 10805813393) (lf 17114325175) (lf 9076870068535266394278) (lf 100066832859176)) (node (lf 1035923583082487942) (lf 57179302821896) (lf 16040960233) (lf 14227955796))) (node (node (lf 9740061023700435124228) (lf 106114751783081) (lf 14295802005) (lf 3326211)) (node (lf 1499287) (lf 12819325083) (lf 15101321423) (lf 3277179)) (node (lf 811043) (lf 106115624304816) (lf 15638257893) (lf 13087703092)) (node (lf 128104447402121) (lf 1679437) (lf 67076786634802) (lf 139653010145376)))) (node (node (node (lf 1597573) (lf 128655344124076) (lf 16040730831) (lf 16577781943)) (node (lf 6493974569610265067656) (lf 92484965266054652776169490) (lf 136904298930389) (lf 3211559)) (node (lf 118757994430600) (lf 103915996946589) (lf 1859683) (lf 12080873524)) (node (lf 125905692565637) (lf 55531042086981) (lf 1941613) (lf 139650191573046))) (node (node (lf 10000375941) (lf 15906349229) (lf 12396644407632502292496) (lf 17114816731)) (node (lf 46732801122309) (lf 103366241173668) (lf 1794205) (lf 3277117)) (node (lf 14966841499) (lf 140200686117051) (lf 1892455) (lf 12214255651)) (node (lf 88859811120685952352403462) (lf 127008023109831) (lf 13503584176538450182222) (lf 15033983072))) (node (node (lf 13355786375) (lf 16040452263) (lf 14698586323) (lf 1148555360443547838)) (node (lf 117110136348821) (lf 1107989974220062870) (lf 69825498701903) (lf 3342691)) (node (lf 1843361) (lf 35738356260913) (lf 9076870067985174806694) (lf 116559507521576)) (node (lf 22542605918217) (lf 745551) (lf 130857723298000) (lf 123159664394326))) (node (node (lf 11342520453) (lf 11879702673) (lf 51682885648454) (lf 3227925)) (node (lf 14429905047) (lf 35738222026805) (lf 17114587355) (lf 9663963152)) (node (lf 29139809902597) (lf 106115489988768) (lf 15638257833) (lf 125356405981236)) (node (lf 792726454291169416) (lf 1712333) (lf 2023603) (lf 136354743648356)))) (node (node (node (lf 106662426886276) (lf 7315267629) (lf 13893165199) (lf 16712122600)) (node (lf 7674638256168252833928) (lf 12550856883) (lf 1117015867454570708) (lf 3162411)) (node (lf 12550643867) (lf 7084401006900703232156) (lf 1876069) (lf 1597596)) (node (lf 1026919682631049348) (lf 125908377182341) (lf 1941733) (lf 117660629778496))) (node (node (lf 13221798021) (lf 7449485359) (lf 15101206733) (lf 16779149500)) (node (lf 12147925139) (lf 103366241058964) (lf 15101173917) (lf 3162443)) (node (lf 999903581619568790) (lf 12953575599) (lf 495453140528414790) (lf 14362001443)) (node (lf 100616656707719) (lf 1035941177349128326) (lf 16040911055) (lf 1597547))) (node (node (lf 13355901063) (lf 8781505959783715618958) (lf 8043744303020015894674) (lf 3162371)) (node (lf 47832446984211) (lf 8254890043) (lf 12913288357382577635406) (lf 3211631)) (node (lf 12953329821) (lf 35738289143856) (lf 57731273498665) (lf 126455112319016)) (node (lf 468400752277372964) (lf 1679555) (lf 130857454665904) (lf 15772336214))) (node (node (lf 95118293082253) (lf 12953460909) (lf 122610110881991) (lf 3277079)) (node (lf 12282159239) (lf 106115557187765) (lf 17114587343) (lf 105562780467216)) (node (lf 55528894341157) (lf 680003) (lf 136904835899561) (lf 136351522422836)) (node (lf 1044931881915941000) (lf 13758931085) (lf 1859795) (lf 136354877866086)))) (node (node (node (lf 4630585349) (lf 11879686309) (lf 8781650092566125265038) (lf 2056315)) (node (lf 3422740499) (lf 1482805) (lf 549490837693284378) (lf 3309867)) (node (lf 10537361549) (lf 35738356211759) (lf 486445941139210276) (lf 15302099044)) (node (lf 56628003282983) (lf 5839118407) (lf 1941677) (lf 12885778496))) (node (node (lf 2617319431) (lf 4228243471) (lf 1008921229322190992) (lf 69826438225983)) (node (lf 117110136283283) (lf 34088551858214) (lf 1745053) (lf 3293515)) (node (lf 53330676293649) (lf 140200551866551) (lf 131407277777063) (lf 1925155)) (node (lf 127005875364007) (lf 4765294601) (lf 16040714415) (lf 117661971955796))) (node (node (lf 1140924423) (lf 35737416605737) (lf 5704925204) (lf 3252619)) (node (lf 1237139) (lf 12819341499) (lf 123710025162959) (lf 3342703)) (node (lf 15101075617) (lf 35738154827808) (lf 8121032805) (lf 139649252048936)) (node (lf 97318121824421) (lf 1925327) (lf 1007667) (lf 126458870415456))) (node (node (lf 9731956871) (lf 12953460881) (lf 9076798002144061571222) (lf 3178785)) (node (lf 10134659209) (lf 12685107381) (lf 6510329936) (lf 123154966773776)) (node (lf 88255274414894044026257412) (lf 1728707) (lf 893035) (lf 116560447045686)) (node (lf 876603) (lf 5436465223) (lf 17114800375) (lf 17047576702))))) (node (node (node (node (lf 9518817198302440767492) (lf 1532079) (lf 7449862223) (lf 17114783959)) (node (lf 927837190414786694) (lf 3557187603) (lf 14564384981) (lf 3195173)) (node (lf 118757994446996) (lf 106115557073053) (lf 15101272273) (lf 139647641436176)) (node (lf 125905424130181) (lf 6778691653) (lf 1958123) (lf 12214689846))) (node (node (lf 10000343173) (lf 11611185293) (lf 6510223437) (lf 2089211)) (node (lf 7748434236364146507923) (lf 29140413874196) (lf 15101288605) (lf 3309873)) (node (lf 6936696433977169445004) (lf 11732417495893935570990) (lf 1044961022799544484) (lf 17046929534)) (node (lf 56628540137479) (lf 56630687948871) (lf 69826438291535) (lf 14228676692))) (node (node (lf 9597689991) (lf 16040468655) (lf 6107619411) (lf 572024230268092478)) (node (lf 14295408773) (lf 1107989974220161190) (lf 69825498701915) (lf 3342687)) (node (lf 12953329821) (lf 17114325167) (lf 8781695141208057757862) (lf 105564391079976)) (node (lf 1035927981531652230) (lf 57179973926920) (lf 16040960177) (lf 15772319828))) (node (node (lf 9731907719) (lf 97318524493969) (lf 972894631594852500) (lf 3350935)) (node (lf 1761431) (lf 16845889723) (lf 17114603743) (lf 3309947)) (node (lf 1351717) (lf 106115624304800) (lf 136904835916005) (lf 116560312827956)) (node (lf 97318121808009) (lf 5436448837) (lf 2056439) (lf 126459138850916)))) (node (node (node (lf 1204359) (lf 1417261) (lf 14027448463) (lf 16577650871)) (node (lf 7674566190327676371080) (lf 12282405043) (lf 15101272277) (lf 3227943)) (node (lf 155035032051730) (lf 12685058221) (lf 6913040483) (lf 12215091254)) (node (lf 125906229436549) (lf 55531042021381) (lf 1639370194860933196) (lf 12885450816))) (node (node (lf 13221601413) (lf 8707709976289488437388) (lf 15101206735) (lf 17114816699)) (node (lf 1243022085866012676) (lf 103366241173652) (lf 15101239501) (lf 3162431)) (node (lf 14966841487) (lf 106115691372719) (lf 57731273252903) (lf 12885426211)) (node (lf 100617059377319) (lf 118211393151111) (lf 13503516619794991923246) (lf 15302418532))) (node (node (lf 11208351879) (lf 12819226767) (lf 14295916691) (lf 1148555359906676926)) (node (lf 117110136283269) (lf 9076653868811560468630) (lf 69825364451415) (lf 3178861)) (node (lf 12953329809) (lf 35738356260897) (lf 1908841) (lf 117659019165736)) (node (lf 26940786663433) (lf 876635) (lf 130857723297968) (lf 125358687682646))) (node (node (lf 11342585993) (lf 106114751766697) (lf 51682885648406) (lf 3162391)) (node (lf 12282159251) (lf 35738221977645) (lf 140202699579599) (lf 92368640737296)) (node (lf 55528894308389) (lf 1597507) (lf 136904835915945) (lf 126455917625396)) (node (lf 1044931881915957412) (lf 15906513101) (lf 2056419) (lf 139653278580836)))) (node (node (node (lf 1089541) (lf 4094009381) (lf 16040845519) (lf 16712122584)) (node (lf 1204243) (lf 12282388627) (lf 1794139) (lf 3195179)) (node (lf 12550627475) (lf 1564735) (lf 486445941139456068) (lf 14228357204)) (node (lf 1368103) (lf 954875284410613892) (lf 15906676941) (lf 123158187999296))) (node (node (lf 7231862348606289805445) (lf 4228243495) (lf 123709085556881) (lf 2089087)) (node (lf 14295408787) (lf 1499191) (lf 1843357) (lf 3195211)) (node (lf 999903581619536014) (lf 140200686117039) (lf 495453140528414758) (lf 15033172003)) (node (lf 127005875314855) (lf 1035945575395639430) (lf 16040911023) (lf 1925315))) (node (node (lf 13356032135) (lf 1450033) (lf 1744981) (lf 3187075)) (node (lf 47832446984199) (lf 4228341787) (lf 123710025195735) (lf 3244399)) (node (lf 15100813469) (lf 35738289143840) (lf 8121032807) (lf 11275165736)) (node (lf 468396903785332744) (lf 1925325) (lf 129757943038128) (lf 136353804124246))) (node (node (lf 112710479126669) (lf 11879686289) (lf 135804250415303) (lf 3293463)) (node (lf 14429642887) (lf 106115557187741) (lf 9371954918371161194702) (lf 13087408144)) (node (lf 55528894275589) (lf 811075) (lf 16712016041) (lf 139650057355316)) (node (lf 385069) (lf 1941709) (lf 1859763) (lf 139653412798566)))) (node (node (node (lf 2483200005) (lf 12685025453) (lf 1712209) (lf 8523833435)) (node (lf 5570224147) (lf 29140480991253) (lf 1827035) (lf 3326251)) (node (lf 12684861595) (lf 69823350956087) (lf 130307766132901) (lf 15436316774)) (node (lf 30239321546759) (lf 6912860231) (lf 15906480301) (lf 15772155968))) (node (node (lf 4764803079) (lf 7449600047) (lf 1728595) (lf 69827176546398)) (node (lf 10537312389) (lf 34088551858198) (lf 1679517) (lf 3342667)) (node (lf 158333969637392) (lf 17114325179) (lf 128108608413863) (lf 16643981347)) (node (lf 127005875298439) (lf 7047094343) (lf 140203773452495) (lf 123159530176596))) (node (node (lf 2751537159) (lf 35737416572945) (lf 46734747664404) (lf 3260675)) (node (lf 12282159251) (lf 12685107379) (lf 140202833862871) (lf 3252619)) (node (lf 303139) (lf 106115691421873) (lf 66527500738601) (lf 100067638165556)) (node (lf 92919941079177) (lf 1794243) (lf 811091) (lf 15033262176))) (node (node (lf 11745239183) (lf 7084346957107568115856) (lf 9076770979996205891734) (lf 3211553)) (node (lf 14563942549) (lf 12685107357) (lf 6510329888) (lf 125353990062096)) (node (lf 99517413531813) (lf 1859779) (lf 909419) (lf 117659958689846)) (node (lf 10994736881380318609442) (lf 6376005711) (lf 16712130791) (lf 139654620758136))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11b2312c5830c49 0x12f439248018742 0xb142f682cc9007 0x62418682b4858b) (w 0xa3c16441898196 0x2016220846e859b 0x201e1128227024d 0xcb619683370419)) (q (w 0x11ca19bc5db0c85 0x66415e48098742 0x1a640bd81ff064a 0x196c32b865d0d0a) (w 0xd8a405c0070caa 0x94c043480d83c2 0x17b42fb8544901f 0x17ac2f886489023))) (q (q (w 0x20562ee82be9027 0x136e27284db07c5 0xafa40bc5e308dd 0x110422e48198506) (w 0x2076303847c9037 0x38c00a481f81ce 0x17ac240482181ba 0xa5408c447b88f6)) (q (w 0x16543b64481852e 0x20960a6810a9047 0x209e19583350419 0x14d2414c14b0215) (w 0x1104236482b8a1e 0x20be37186b6905b 0x146a418c3470419 0xd1416448338bbe)))) (q (q (q (w 0x165429148358c12 0x20e6270847c906f 0x18d241dc5db0c7d 0x1fac106483d8c4e) (w 0x190a41fc17f030a 0x15443ed4841863e 0x211633880d89087 0x211e38680c90e2d)) (q (w 0x40a424c67101b5 0x50c081484b8182 0x213e137820c909b 0x8e611e82390579) (w 0x4ca428c27906d9 0xa0c15348538286 0x17f430087d890ab 0x1dd406487c890af))) (q (q (w 0x198e331867690b3 0x1af233bc5f30c69 0x7fc1e8869d0d8a 0x21760da82ca90b7) (w 0xaba42fc6030c2d 0x218e05e88618526 0xdaa432c27906c9 0x1a7a433c14b0672)) (q (w 0xb2234fc1ff0cce 0xcdc23648698c12 0x21b60da82c490d7 0xa5c164486f8662) (w 0x21ce2f0851a90e3 0x207a43ac31706b5 0x50c082481f89e6 0x19ce36f867290ef))))) (q (q (q (q (w 0x211c06080c30ecd 0x21e614782ae908f 0x5243dc21d0419 0xc4415747b98f72) (w 0x832066c0cd10fb 0x5743b0487f867a 0x88c10648818ed6 0x11ea441c3350656)) (q (w 0x187c321488589c2 0x17ac2fc82ca910f 0x222e2f1845e9113 0x185a34ec69d03fd) (w 0x104c2e1488d8bfa 0x224613c836a911f 0x208607387ab1041 0x21f2449c60f0595))) (q (q (w 0xc2c1b6487d851e 0xa0c152489582aa 0x226609d835c912f 0xd6a44dc0e7026d) (w 0xc7c15e489d863e 0x228605f810c913f 0xa92318c6310bf5 0xc5c15e48a38bc6)) (q (w 0x229e265846c914b 0x16bc1e8882f0da9 0x22ae2ee88409153 0x22be26588ad913e) (w 0x1922458c13d0a01 0x1b7c32d48b38c4e 0x22de0038699116b 0x22e617e830f0419)))) (q (q (q (w 0xf4400388b50d71 0x22ee2f98652916b 0xac245ec2830545 0xe1c22d48bf851e) (w 0x230e22088a69183 0xaf22d0c5a10a49 0xc4c10648c58506 0x5bc28d48c785fe)) (q (w 0x4cc17283489193 0x199c33248cb826e 0x199e14980a68ccb 0x233622d85df0a2d) (w 0xabc19d82250419 0x233e14782cd0562 0x234622d83810a45 0x752430c0b910c1))) (q (q (w 0xc7c46248d382de 0x235e0a3836891ab 0xa9a46cc5dd0579 0x158428d48db82ce) (w 0xca41b348dd82de 0x237e27986488653 0x148a470c3870f31 0x167c1f148e38b2e)) (q (w 0xdec2ea85cf0812 0x175411185cc8b3f 0x239e1a2864a91cb 0x11f2474c62f0419) (w 0xc1c41348eb89d6 0x23b60a3836d06d6 0x1a477c41f0a05 0x117232dc65d0cb6)))))) (q (q (q (q (q (w 0xe1c230465d8bc6 0x23ce21e85cc91e3 0x4d232ec65d054d 0xe1c1e248f5822a) (w 0x23e606982c291ef 0x1db2318c4510c61 0x1a7c36e48fb870e 0x23fe1c3878291fb)) (q (w 0x832480c28f0559 0xc5c32049038366 0x22de45b81fe920b 0x7fa483c42b0a05) (w 0x178415e46998d32 0x1ae635c83d09213 0x83217ac2f50419 0x1492186c30d05f6))) (q (q (w 0x894157490b8b2a 0x243e2d18524921b 0x1a488c5dd0c85 0x11ca32ac6570caa) (w 0x162c474465781a6 0x244e26184fe91d3 0x11c248ac6270c95 0xc6c47e49178882)) (q (w 0x18fc321823f0b5e 0x246614182c091fb 0x13fa48dc3950a4d 0x1d4048491d8996) (w 0x248613b8090923f 0x248e37a842b0a01 0x1d72458c42b1161 0x17ea492c74f0996)))) (q (q (q (w 0x29a493c44f052e 0x2ee05d89298226 0x1862495c33f0ca5 0xe1c1e1492d8922) (w 0x18662458618925f 0x23a498c0e50205 0x17fc30a493380d6 0x24a49bc53f126b)) (q (w 0x44c098493980de 0x24f60a4810a9277 0x11f249fc0a908b9 0x97c1ae49418896) (w 0xf4441786c29287 0x1cc49944d589aa 0x24ae317892a905f 0x11c2499c24b010d))) (q (q (w 0x22ec41a494581a6 0xbd618082f49177 0x186a49cc27b1271 0xfbc2e749478926) (w 0x177c29a43ef8baa 0x15c430a494988e2 0xd9c2d1832c9297 0x253631383050c6a)) (q (w 0x18d42f9821d0559 0x9ac1b5494f8446 0x254e03f809292a3 0x8324aac48d0c2d) (w 0x87415a49578b82 0xc1c106495986da 0x139c32642f785ee 0x25761c0852892b7))))) (q (q (q (q (w 0xab24afc27506d9 0x258610182910326 0x258e02a80570595 0x25962d385a910b5) (w 0x15124b3c5df0a71 0x9240e249698a26 0x11fc16582c912c6 0xcbc17b496b81da)) (q (w 0xca24b6c36b06da 0x9d4135820d05ee 0xc044af432992da 0x25b61dc845a92bf) (w 0x1e0a4b7c58d0c69 0x1dcc26d49718ae2 0x9d441344db8eca 0x117a4b9c36706da))) (q (q (w 0x142a4bac44111f6 0x1374285497789c2 0x3a40e24979885e 0x25ee16382c90486) (w 0x25f62d2839b0a99 0xccc325853d058d 0x11fc29f82ca8a7b 0x9c083453f81da)) (q (w 0x30415a497f8216 0x260e121836a9303 0x147212ac07f04a9 0xabc0b385f312de) (w 0x259c2384985856a 0x26261cd8538930f 0xb1a174c11505d1 0xad24c5c6090666)))) (q (q (q (w 0x18d24c6c0270052 0xe84238498f8b2a 0x21ee122887a9323 0xdb415782b50522) (w 0x265606484669327 0xab24a8c32d12a1 0xe041e449978bee 0x266e2d986489333)) (q (w 0x26524cec5f70561 0x1994003499f8896 0x268626b847a8ccb 0x9ac1b582510ba5) (w 0x159430585489347 0x18c1e449a58a26 0x26a60df82ca934f 0x21fa4d5c07f026d))) (q (q (w 0x63c158487f8686 0x192c12682c6935b 0x93630486270686 0xa3c16682490595) (w 0x26c62878536935f 0xac24d9c60d0599 0xe843cd490d921a 0xb141258136936b)) (q (w 0x90c16249b78682 0x26ee28785389373 0x26bc46749bd8742 0xa3c12688b8919f) (w 0x2706474864a937f 0x270e025804f0119 0x5460a8882706d5 0x8324e2c3a1122d))))))) (q (q (q (q (q (q (w 0x192a4e3c30905f2 0x144c2a149c98be6 0xcbc4dc836a9397 0x27362d2854c9373) (w 0x194432685bb11d1 0xa3c0728834939f 0x24ac41889ce93a3 0x1932418c6050b66)) (q (w 0x24ae474820d067e 0x274e2f985850c69 0xc141b382af1326 0x193c2f386509327) (w 0x194620d880e8c9f 0x170a407c04f1265 0xdec1da45c38b0e 0xece1bd83b2876b))) (q (q (w 0xe5a22ac37d08a9 0xde41cc439786f2 0xede1bd83b68733 0xb32447c587111d) (w 0x180c30a49338c06 0x267e243899e93ab 0x164a2c7c57d0b1d 0x15f42c845938afa)) (q (w 0x275e2f682ae8b23 0x6b20d4c1610351 0x5840d541ad82c2 0xa360b1828c8357) (w 0x5e21d5c3730755 0x15fc2d8417982be 0x16b62bf85ac8b63 0x14422d7c57f0b5d)))) (q (q (q (w 0x57c0bd45118b02 0x5f60af817c82f7 0x20ba07ac0f510dd 0x154c4de482f82a6) (w 0x253e187894e90df 0x14fa2cfc2050b3d 0x182429e453f8c16 0x25962bf89648a7b)) (q (w 0x1a405c15f1015 0x196400346618cc2 0x1e32f80068cb3 0x7fa32fc69503fd) (w 0x1a6c0ff46958d2e 0xa36354828c83ff 0xf4234bc6b507a1 0x1aec1e8469b8d6e))) (q (q (w 0x1ad635e83d08d53 0x14421e8c6bf07a1 0x1b3428846b78d92 0x144636585108d77) (w 0x189235ec6e50c49 0x1b9c31246bf8dd2 0x1abe37086ae8c4b 0x197a337c6e10cdd)) (q (w 0x1b8434b465f8dc2 0x1a1e37186868d2f 0x1a5232cc6e30cb1 0x1b8c34d46958dc6) (w 0x19b636f866c8d37 0x1a3a344c6df0d11 0x1b7c35b468f8dbe 0x1a9636c86a48d6f))))) (q (q (q (q (w 0x7fa003c6d9000d 0x1b6435441ff8db2 0x198636286608d53 0x1a4a35ac6c50d69) (w 0x1edc00a46938d62 0xf661ec80148d63 0x521bec37d0029 0x1cc400a437986f2)) (q (w 0x1b263da80148d8b 0x521b7c36f0029 0xdfc00a437b86f6 0xf561ea801486ff) (w 0x521efc3df0029 0x1ebc00a46cb8e96 0x1b663d380148d9b 0x5236fc7910029))) (q (q (w 0x1eac00a46e18f76 0x1b963bd80148dc7 0x52373c7b10029 0x1d9400a46e98f5a) (w 0x1bde37b80148e63 0xf8a00ac7150029 0x341f140138026 0x4600883e2801b)) (q (w 0x14421f1c1650d75 0x59435b451182ca 0x1aee307896a8d6f 0x5bc38ac8730545) (w 0xa1c14288b68e97 0xaa4152816d0ecb 0x243401481928ef7 0x4c3dc47918562)))) (q (q (q (w 0x1e9e3fc800d0022 0x6dc3d5c60d0a91 0x1ebe43f88688f5b 0x173a3d8c3a10edd) (w 0x196a3dac56d0b66 0x11bc23984490746 0x1eee1c387ee8f6f 0x1fba434c1830561)) (q (w 0x15743c148738aba 0x26f62ae87c092d7 0x276644481b506f9 0x15124edc55d0ed9) (w 0x270c16549dd836e 0x2324e1c60f01f6 0xab24efc245049e 0x258414889e18062))) (q (q (w 0x253c122820d12c3 0x278e4c9836d06ce 0x22d622284431169 0x177c15a81670a35) (w 0x2796230845b0152 0x22da4f3c88b0549 0x19324f4c19d0346 0xc144f149eb8c4e)) (q (w 0xc4114819293c7 0xaba4f6c2ad055e 0x221a4b0c29112c2 0x6844d84887898e) (w 0xba614882e893df 0x27c62d284c30c91 0x27ce0b0815f03a9 0x27d622980f1014d)))))) (q (q (q (q (q (w 0x27de05c81130526 0x13fa4fcc28b057d 0x13cc4f549fb898e 0x181c4f549fd8c0e) (w 0xcc419c878c93ff 0xbcc0ff86ac9403 0x13cc19c89fe85e7 0x143c0d085389407)) (q (w 0x4400986de940b 0x67c1604a07801a 0x3400886e09413 0xce41b44a0b8ffa) (w 0x59428c8738941b 0x8d43204a0f82be 0xdc422d4a118466 0x8d43224a1386ea))) (q (q (w 0x3e423f4a158466 0x1b3c2c94a178c1e 0x284250cc57d0d2e 0x2366119823111b2) (w 0x1a86131865f0d41 0x95250dc2150b25 0x16cc45942558682 0x287e1a289ea943b)) (q (w 0x14e2510c5810a31 0x10c29c4a238bc2 0x8d411889b0944b 0x28a62878518944f) (w 0x1174230838d1169 0x101c29a4a139426 0x1045124a2b8806 0x28b6279864c944b)))) (q (q (q (w 0x28be31383450c0e 0x16cc2ea4a318ef2 0x28d628785169467 0xb3a51bc3051201) (w 0x28ee3078a3981f2 0x15f450d869f0da5 0x160c2bf863e8da7 0x28f631086429437)) (q (w 0x16cc3274a3f8636 0x290e2878a249483 0xf1a510c57d1441 0xd41bc4a458842) (w 0x292621583c8948f 0x1b32525c01f03ad 0x293600680130022 0x190a527c60f0599))) (q (q (w 0x1e7c5034a51862e 0xf9c1f488cc940f 0xfa613e86f287cf 0x174a529c6d70b5d) (w 0x160428b4a5584ee 0x18843204a578afa 0x296e2dc88b294b3 0xc3c52ec59d1079)) (q (w 0x29562d28a5494bf 0x242530c11d0121 0x1072531c0810866 0x20421985b5075a) (w 0x44416d4a6589e2 0x29a625e86ea94cf 0xda2535c197059d 0xce40a389cf04ea))))) (q (q (q (q (w 0x29b636e85ae828f 0x29be12c825d0d39 0x1512538c32106b5 0x1b8a539c5b7037a) (w 0x1f54009800d0022 0xcbe197836494eb 0x140a53bc33106c9 0x21fc3264a79884e)) (q (w 0x116a53dc62714be 0x28fc42d4a7d887e 0x12fc25687a694ff 0x22ae45582be9503) (w 0x2702541c32d139d 0x270613a826b065a 0xda2542c50f0a35 0x14e20a7c27d029e))) (q (q (w 0x143c2aa89ef080a 0xe6c23d4a878342 0x119c1f883989513 0x2e00580bd0733) (w 0x24aa05ec62b0c69 0x297c4ff88b304a2 0x2a362ce86349517 0x120a547c20d1172)) (q (w 0x131c35a49899312 0x131c35c4a91899a 0x177444f4a93899a 0x2a5621085008bbb) (w 0x116a54bc5a50c89 0x4c5054a998886 0x13cc3e54a0b8ffa 0x13ac2788a069537)))) (q (q (q (w 0x28162aa8a04953b 0x140a54fc0f91069 0x9ac10644298852 0x19243fe4aa184ea) (w 0xcb2551c5870b16 0x17cc1584aa594be 0x2aa65508364954f 0x2aae24185f50a91)) (q (w 0x242556c27d0e05 0xc7c4554aaf84da 0x5840b1889e9157 0x27864f082ae9563) (w 0x11ea559c1a103a9 0xbac4b748f991f2 0x2ad6229837c92df 0x2ade136807f0121))) (q (q (w 0x2ae62dd83470c95 0xaca55dc5fd0c25 0x2584554446588ca 0x17b44f686349553) (w 0x100c28049ed8bce 0x194a55ec4210786 0xe7c1e14abf89e6 0x2b0e51585009583)) (q (w 0x2b1618e81a50579 0x14d2563c1a70581 0x2b0c1fec40107fa 0x1f403986de8803) (w 0x16c2561c093012a 0x13a423c4ac98daa 0x150c49b85449597 0x18042458616926f)))))))) (q (q (q (q (q (q (q (w 0x2b3e2b88752959b 0x244049802500f5 0x4cc1278086804b 0x48c03d4ad1826a) (w 0x24c110802d07f2 0xc044ac402d811e 0x182448a4123865a 0xc06249885e8443)) (q (w 0xcc44dc89c706cd 0xe843aa43f981ca 0x26a630689a892b3 0x1c2a4dcc4930c2d) (w 0x16cc4e04ad38182 0x1341da49c18c0a 0x11f423f84dd15ab 0x1224073883895af))) (q (q (w 0x2b662cb852a9073 0x2b6e1b685cb0c69 0x11f24e6c9cd0c89 0x171c41e4add81da) (w 0x24542dd89c706ca 0x2b86035810c95bf 0x11fa571c0670d95 0x18d2444c0ed1112)) (q (w 0x23b418583671106 0x23b626184fc9107 0x19c0a480e30215 0x2b9e2b8861a95cb) (w 0x2ba64af832d06cd 0x64a575c5570ea9 0x432290c0350a42 0x41a576c1070092)))) (q (q (q (w 0x26742934aef81ce 0x2bce328865295e3 0x4da57ac90d0325 0x17cc5794af7810e) (w 0x259e4b3880095e7 0xc5c06982c5032e 0x62c2924af99012 0x15ac30a4afb8b32)) (q (w 0x17143244afd8bfe 0x2c06289852495ff 0x2002581c3a11185 0x1ac0814b058882) (w 0x112c23f4b07817e 0x2e605c86ca9613 0x174a585c19710dd 0x2c3e2c68b0d883e))) (q (q (w 0x6f42e089c91315 0x272602981c49317 0x252a588c1970589 0x86450c4b138bfa) (w 0x14864868520962b 0x71258bc3870a35 0x3ec5844b198486 0x2e606580b89637)) (q (w 0x1172065c4c509fd 0x58c15e44998932 0x6841604b1d82c2 0x2c862dd864e963f) (w 0x94e3278253026d 0x1c4a591c55f0a35 0x61415a4713897a 0x266e302899a964b))))) (q (q (q (q (w 0xdce1ba8373114d 0x207e2258487103d 0x1512593c2830bc9 0x103c09b4b2983ba) (w 0x182c23f4b2b8a16 0xdc40b78b22965b 0x9e444a4b2386ee 0x2cc613c8866965f)) (q (w 0x193a599c4e70c9d 0x18d259ac5b909ea 0x168c3138b378612 0x2cee02d83c49673) (w 0xd5259ec6271571 0x52c1b34b3f863e 0x11f4208847e9683 0x124c0ae81068823))) (q (q (w 0x2d1603781029687 0x17fc3094b478292 0x2d261f884668c27 0x11f25a5c25f06b5) (w 0x11ea5a6c47900aa 0x18625a7c0f7075e 0x12fc1cb46198c02 0x16841cb852696a3)) (q (w 0x2d4e0d088ae8b43 0xd8a5aac54f0c29 0x4ec27f4b57904e 0x2d6e20f84fc96b3) (w 0x21425aec0e30205 0x6141584b5f860a 0xa4c22980a696c3 0x2a825b1c0e1016a)))) (q (q (q (w 0x165405e4b658c56 0x2d9e12285d2817b 0x149a5b4c4dd169d 0x10343274b6b8a26) (w 0x15dc30d4b6d8816 0x2dc618f82be96df 0x2525a6c4511699 0x263a5b9c43900ee)) (q (w 0x173a5bac6270622 0x2cf2206c5d7081a 0x16f42e74b778c0e 0x1c4c22d87a496f3) (w 0x1512389c37106ea 0x11444754b7b8382 0x2df6228847c91d7 0xd725bfc31706a9))) (q (q (w 0x16642954b81827a 0x159428988369707 0x2e1e30782ce970b 0x185a5c4c23b0b61) (w 0x6dc1654b8b8922 0x2e3e06482b0971b 0x4225c8c14d020d 0x20925c9c02b0066)) (q (w 0x134444482581da 0x24b2444c60f0096 0x95c1aa4b958c06 0x183c4a04b97862e) (w 0x287e3048a1e9283 0xac25ccc6031715 0x40a5cdc185016a 0x169448a4b9d82ae)))))) (q (q (q (q (q (w 0x137c3244b9f8c12 0x138e2718a5a9743 0x22fa52dc68f0359 0x205c1604ba3830a) (w 0x3400986d8902f 0xba25d2c7c70022 0x31436c42e9867e 0xec455a4ba7816a)) (q (w 0x2ad6305847b08fa 0x2ea605980bf0db1 0xb0418c8099116d 0xab25d5c2bd158a) (w 0x213a5d6c1850522 0x1834163484f84ca 0x2ec63028542975f 0x15142a3860b0765))) (q (q (w 0x2ed601a81909767 0x7c25dbc3110e21 0x1eb25dcc1f50486 0x2b43324bbb8a26) (w 0xb9408c4bbd8156 0x88643f8220977f 0x203c5e0c0e50589 0xc401381ec9787)) (q (w 0x1d963b282a48063 0x2b2e30384511595 0x4ca43bc0e310ed 0x12540834bc5977e) (w 0x11b41dc84fc978f 0x3b4244847a9793 0x2eee2b48bba9797 0x2f362f7830b0c69)))) (q (q (q (w 0x1a2406b8a0902f5 0x2f3e34e86990cc2 0x35c160804508e1 0x17f444f874097a3) (w 0x17f4457874097a7 0x5240814bd582c2 0x15c458b873897af 0x18540b2815f0a9e)) (q (w 0x1cdc39a873317aa 0x1cde249848b0922 0x2f4e0b1816117a5 0x1ce25eac4cb1009) (w 0x15642a887291746 0x26b606289ac9747 0xa3c07480df0d8a 0x2f6e198872e97b3))) (q (q (w 0xabc5eec0c10e11 0xa3c39e83411172 0x2f7c072893297bf 0x5841d085389267) (w 0x14fc35d4bdf82ca 0x33e06788688a7f 0x2c5a35dc0fb10b9 0xb2a42ec16502be)) (q (w 0x2f744674be181f2 0x1cec5ef87350c1e 0x153c39e8bd90aca 0x2f6442e873897b3) (w 0x3343844bd98a9e 0x3361478bd90e66 0x2f6607480df0d89 0x21ea507c58d141d))))) (q (q (q (q (w 0xb140f981f10676 0x31436281b500d2 0x336066873d016a 0x2e8c3078bdf0e69) (w 0x1cfc066860d0e76 0x31443440cd9266 0x33614780cd17b2 0x334072873d119d)) (q (w 0x2d406286c490d3 0x39416581b510d2 0xb12066c28f019a 0x116a434c1af0682) (w 0x158c3944ba38882 0x24ce499873f019a 0x2f6621d815b0125 0x1cbc1ab82eb055d))) (q (q (w 0x2f6a5f1c13b02b2 0x40c5f186ed04be 0xa3c166831717ba 0x5840eb805b13e6) (w 0x334394893302be 0x1bb65ef873a819b 0x334307860d0e6a 0x11ba066c0e51266)) (q (w 0x166c41e483b9076 0x6142ca8b009267 0x15742ab87390e76 0x4c36249f38a9e) (w 0x256a5edc00d0022 0x2f4c30a4bdd8c0a 0x2f8e2ad8bde97a7 0x1d042fe87370c2d)))) (q (q (q (w 0x1cde0b18161113e 0x1cdc39783051681 0x3343968b1d062e 0x2d0618b89fc8e6f) (w 0x2f962d986051229 0x2f7a5f3c55917bd 0x1cd45f3872913e6 0x1cfc18b874113fa)) (q (w 0x9e455447378e6e 0x1cf41828365131e 0x1cb439b8b1c93e7 0xc5c58e4737819a) (w 0x1cdc39d8be51553 0x1cde066872d0e82 0x1cf44f98b6506c9 0x2ac43978aa9060a))) (q (q (w 0x33639b80cd0e5a 0x16941b2c4c30c9d 0x27ce2bb86148e6f 0x120a554c3f3072d) (w 0x2f9e3298b658be2 0x1cf427584f117b5 0x2fa62fe861497b7 0x2fae2a7856b0dd9)) (q (w 0x534073897f1569 0x2fbe069848297db 0xbd25abc14b16ad 0xbd6574895f12a2) (w 0x254607480690205 0xb2c03682970d89 0x18340db89510206 0x254423483b701ca))))))) (q (q (q (q (q (q (w 0x1b162ab8bde876f 0x25124afc56303ad 0x15ac49649458736 0x157442e4ae98bfe) (w 0x2f7e25b870890bb 0xedc39d8bbb0e71 0x2f1a1dbc6c510ba 0xedc39682c101a6)) (q (w 0x115c234816302c2 0xd8c39743b78e7e 0x16c0e98257069a 0xb0418b80d30206) (w 0x57c0b18161163a 0x16c4af41d385d6 0x1cb4498815f02c2 0xedc39482a303a6))) (q (q (w 0x334395815f02c6 0xa9a0e9cbdf0e7e 0x334395815f02c6 0x50c0e980a9076f) (w 0x1b165f581d38e12 0x179c384814b1105 0x74c39e86c50c2a 0xc5c5f287408d8b)) (q (w 0x1cac0b08b1d11aa 0x1cbc5f1873b019a 0x15bc37648838d8a 0x220c3948bd30a9e) (w 0x1b16362872f03a6 0x74c36289d50e59 0x1c220e9c1d317d6 0x124430d46c5897a)))) (q (q (q (w 0x1ca62dd89c68ddb 0x74e0e986c50e65 0x1402362c61f0bc9 0x2b3439a4883883e) (w 0x1b4086495f83a6 0x257c42e873e97a7 0x3b4160872c97bf 0x1cd40b1816101a6)) (q (w 0x2a40834be383a6 0x2f8c3848143076e 0x2fae01a8396876f 0x17bc2928523097e) (w 0x1c2415182eb131e 0x1ccc42e87390b2a 0x57c0b183b7090e 0x257c39f81d30e6a))) (q (q (w 0x27fa1dbc0cd0e56 0x2ac44628741062e 0x1cac0e9873502c2 0x283c31a4741819a) (w 0x11f417585f1131e 0x57c0b18be30546 0x33439581d30e6a 0x14e2507c3b70a9e)) (q (w 0x182c39d8be31512 0x1cd40b28161141e 0x283e1db854f03a6 0x1ce4384830b131d) (w 0x1cb43a0872f10ba 0x74c39a85e70c1e 0xda239fc95f0e7e 0x1c2405e81551542))))) (q (q (q (q (w 0x2f7c18b82eb0e72 0x1d043978b1d0546 0x1cac0af873d02c6 0x283c2438733019a) (w 0x1cea397c1d30e6a 0x263c2b285f11312 0xa8c5ef82eb0e72 0x584397872d01da)) (q (w 0x1cac0b2815f02c6 0x1cfc1db854f019a 0x74c39a84870e66 0x10ec28540cd941e) (w 0x12fc5ed415f82b6 0x3340e987350e12 0x58602d83c8819b 0x1ada0b1c3770a21))) (q (q (w 0xddc1f1416586ee 0xdde0648ba683a7 0x290a1dbc5511375 0x17fc49b43e38aa2) (w 0x1ade3078b1a8a23 0x28a235dc60f0d75 0x182453d47098aa2 0x1cb6306898a8e57)) (q (w 0x2b0a397c55513dd 0x17a42a54733828a 0xa4c5cd45478a8e 0x2e227800a8a97) (w 0x2a2a1a1c3430e59 0x1544380472d8c0e 0x5bc42a47358dfe 0x1cee28788c88e73)))) (q (q (q (w 0x1cea39ec56315d5 0x289445b473f8aa2 0xa8c11982d10132 0x231416081d5054e) (w 0x1d0606681a10506 0x1d040ea82130545 0xa9a3a0c1a10506 0x1c4c14187410032)) (q (w 0x1b5c2d8474183ae 0x22de0bb82a690bb 0x432464c4411181 0x24de2f68791029a) (w 0x27924afc4b70e21 0x153c2b8879911c2 0x3044eb49898622 0xc444c486151317))) (q (q (w 0x262638884bd0f26 0x2e3a4ddc1a110dd 0x17ac2f689950a42 0x148624880c90c2e) (w 0x148c29283f117d5 0x27524f7c595132b 0xb4c15e4a0f8aee 0x242429b42d385a2)) (q (w 0x29ee11a82331213 0x143c544c3a10a69 0x29363f58a4c9517 0x2ac627184a50966) (w 0x342561c03d0351 0x134a575c00f0012 0x120a58dc69b0d86 0x46258ec60708a2)))))) (q (q (q (q (q (w 0x2e6e09b81390286 0x3545d3c28b0581 0x195433580ae97b7 0xffc1e34bdf819a) (w 0x5f25f1c39d105a 0x1a140be4bf18422 0x2b860628ae097e7 0x2bd60648af5171d)) (q (w 0xc1406489d3055d 0xad40bf827916ae 0x255a4e9c0c9060a 0x255e302854d0b0e) (w 0x146c28b82190b25 0x4c37b4bf58bbe 0x2fde3818011001a 0x2fe606a80d717bd))) (q (q (w 0x36a5fdc33912b5 0x2ff615f82bd0082 0x2ffe029805708f5 0x3006024804d08f5) (w 0xf0a40ac8150c81 0x10c40064c038aba 0x33447e4c05886e 0x2596066896491fb)) (q (w 0x27a23bdc0cd0ef5 0x33432a49e9819a 0x1e06680068cab 0x22d232cc0cd0cb1) (w 0x33433248b5819a 0x196e066865a8ccb 0x1a72330c0cd0cc1 0x33434f469d819a)))) (q (q (q (w 0x1a6606686988d3f 0x1a5232fc0cd0cbd 0x3340ff4695819a 0x1ede06687b683ff) (w 0x29fa509c0cd1425 0x33442d4a7f819a 0x29be0668a6e90b7 0xbca350c0cd0d41)) (q (w 0x33436942f3819a 0x2eae0668baa8da7 0x2ef23b2c0cd0ec9 0x3345e74bbd819a) (w 0x124424387d6819b 0x15bc2ba87e6979f 0x302624587bc980f 0x302e33086910355))) (q (q (w 0x30363c185510f09 0x14e2607c6610d39 0x196c36b4c11874a 0x229c20283a30b5e) (w 0x2f3c6044c139002 0x20441654c098c22 0x6dc2b48544982b 0x170c2e84c178a26)) (q (w 0x5ec330868a8b87 0x1a6434781a89833 0x30762fe88b29837 0x2c5a60fc4cb0c89) (w 0x17fc3fb4c218a1e 0x443744c238bfa 0x30963f08013001a 0x14da613c66507a1))))) (q (q (q (q (w 0x11f2614c2c10bc2 0x30ae229860f01e6 0x30b631a86290981 0x7ba394c7291229) (w 0x151a617c1f30052 0x30040824c319206 0x3b44a04c0181d6 0x2ad41da847a9283)) (q (w 0xa9400f8c189867 0xe742364c198546 0x74a61bc4d1186b 0x30e61d083a3177a) (w 0xa8a422c6591089 0xec42a44c3b82ea 0x2f7a0dcc60b0372 0x131435c4c3d8132))) (q (q (w 0x8d42d74c3f8992 0x282c3038aa29883 0xe0c6134c43801a 0x2e363068b8c988b) (w 0x311e15385e111b9 0x1532556c0631559 0x9e43ac4c49836e 0x31360e0854c9897)) (q (w 0x313e2c2858b0c69 0x201405480d3020d 0x2fac2924c519036 0x16242c283d70a46) (w 0x314e2b18c4a97d7 0xeca60bc60d182d 0xd7c6274c55809a 0x315e29587ea86bf)))) (q (q (q (w 0x21524eec60d13b9 0x15942a24c598152 0x76a62ec7eb18b7 0x7a45944c5f82de) (w 0x150a0f4c5890b0e 0x16242c3854500ae 0x31861c3845e9653 0x2782631c9bb0f11)) (q (w 0x68415e4c658bda 0x31a60d081d898cf 0x1ac2633c28318cd 0x1e22635c0df01d2) (w 0x9f44794c6d9032 0x16141ee83d70b0e 0x312e2ac8c4a91e7 0x186c479848d17d5))) (q (q (w 0x59c4ae448d8ae2 0x16242c281db0792 0xe8407c8a7491e7 0x1e241c082c5078a) (w 0x59c0cb81a10a52 0xf741eb81db03b2 0x18c2c4858507c2 0x2fdc3ac835f04ae)) (q (w 0xf5c1f083dd04fa 0x123624687f91896 0x1faa625cab30f11 0x2dc358448d891a) (w 0xb1444481c498df 0x82402d8c690f12 0x95c41487590a5a 0x12342aa80e706be))))))))) (q (q (q (q (q (q (q (q (w 0x2ab46344c718eb2 0x23743b98a4f0f12 0x31c424387c7070e 0x143c1af825701ce) (w 0x29d424687590aaa 0x23761eb83dd07c2 0x28dc0c9830518c9 0x26ec3c4828f12f6)) (q (w 0x1454296835f040a 0x237646e8759091a 0xa3c16689c9058d 0x7540cb8bc09393) (w 0x5bc2aa835f04ae 0x23743b98759091a 0x23743b9816f1896 0x1d64246855504ae))) (q (q (w 0x12361828c4e86bf 0xd7a46ec3a10785 0x1814325435f84f2 0x312e34f8a6c955b) (w 0x195e167839b0cad 0x1dca632c4bd0e45 0x18c62f4c7182de 0xf5c2a78565149a)) (q (w 0x1faa62fc3e107ba 0x76c0b3816f0a4a 0x161412b8c5300c6 0x9e43ac827d17ee) (w 0xd7c3f985110ff2 0xf5c1ee83e10b12 0x2ed42914c538b0e 0x16141028bb58a4a)))) (q (q (q (w 0x2ac3e34c738b12 0x9f462f8bf698eb 0xf841ee83d704ae 0x40a1afc35f0fe6) (w 0x31ac4384bf7817e 0xd7c3ac48718d62 0x354237435f98a6 0xd7e13c835e98a7)) (q (w 0x317e05a80c50d61 0x3c02a80511735 0x14c0278b9a98d7 0xe1c3f54c77801e) (w 0xd7c246877298f3 0x38405b810886bf 0x31f621d85cc98f7 0x161c2884c7f8fc2))) (q (q (w 0x10fc2fd45118b12 0x42a640c5890b16 0x161463e4c8381da 0xd7c13f8c7d8b0e) (w 0x232a642c209040a 0xeca643c05500a2 0x315a644c3dd08d2 0x315e2c28381070e)) (q (w 0x2ac05488bf0ee5 0xf4445a866508be 0xf0c2138a990842 0x59c24387c718ae) (w 0x7640ea805f00c2 0xe6c3d9857b0ac6 0x32361ee83b29917 0x1f843ac82571916))))) (q (q (q (q (w 0x65c28887f9190a 0x15141048b290382 0x3232645c5870b12 0x182c1a484f718d6) (w 0x82c64586050c1a 0xd7c10483e107ba 0x51408c4c8b990a 0x13c09b81398272)) (q (w 0x70427b800f00a6 0x2ec4306860b0692 0x82c2c385430a8e 0x32142c483e107ba) (w 0xd7c104820504fe 0x14409c8c86991b 0xd241f0800f00aa 0x4e65d982090416))) (q (q (w 0x11a445784f7032e 0x16241f083dd0b0e 0x81413f8c850fc2 0x1e243fe8c8d0f3e) (w 0x2dea27bc35f0412 0x13dc3ea860b0762 0x32342c482090b0e 0x16c076893c89ef)) (q (w 0x1d6412b856303b2 0x81413f85110ff2 0x3234645835f0412 0x13dc3068545032e) (w 0x2ca41d985870b12 0x32341ee84f70c1a 0x18145948c8889ef 0x2fc059837a915f)))) (q (q (q (w 0x2f9249ec153020a 0x24f43914b7b862e 0x158c0ec805b01da 0x65c0e088af0faa) (w 0x13dc30285451652 0x14443fc8c8d1916 0x1d6412b85890b0e 0x8241af820504fe)) (q (w 0x14461758c4e89ef 0xdec22982970a7d 0x3b4391893d00d6 0xd7c104820504fe) (w 0x1c8a29fc3b109ee 0x24f63b988af8622 0x109c21088b508b5 0xf141e1805f00c2))) (q (q (w 0x1f8424387c7070e 0x15ec1cd853f0912 0x1fac2a787590f66 0x279229fc4f70aca) (w 0x1f1c1aa838705d6 0xa3c1648b8f062e 0x7540b3816f0ee6 0xd7c3cf825701da)) (q (w 0x14fc2a681970fd6 0x159430685890b0e 0x14fe3ac84f70a9e 0x1f1c57ac28f15e9) (w 0xf140b783870ee6 0x32163f5875903b6 0x178c143884508e1 0x2bd43b985110546)))))) (q (q (q (q (q (w 0x2bd463882b70f66 0x321403088c90f8e 0xe6c1d980090072 0x1fac3ac825707ba) (w 0x2a41584af58faa 0x2e3c3e3838708be 0x5bc3b9828f1902 0x15340cb81d502ce)) (q (w 0x161c306853f15ea 0x153c3ac82570b12 0x13de27b85650fd6 0x2cfc3fe8b7f1559) (w 0x1e7c12b85870b16 0x14441af84f70f12 0x1e2229fc56d09ef 0x182c2a281b7113a))) (q (q (w 0x13dc12b84cb0faa 0xd7c3cf85890b0e 0x181443a865295eb 0x95c2c58af50ffa) (w 0x21d61af879f0b0e 0x2bd609e827b0e05 0x13dc1af879f10ea 0x21d63f084f70ada)) (q (w 0x8243f5883f0a49 0x20fe2c485850416 0x27762c4858713b9 0x1c0c1ee81390a8d) (w 0x1e2418f835b027a 0x161c29f87fd13ba 0x1e7c3f082570b12 0xaf209cc4f706be)))) (q (q (q (w 0x4e40cb8c719222 0x1e2443a87fd063e 0x1e7c29f84f713ba 0x304391413986be) (w 0x1dcc642c2b510eb 0x65c1aa88c505d6 0x194c0f48545062e 0x27743c481390c0a)) (q (w 0x16242c3858b0a7e 0x13dc1af879f04ae 0x7a625b87228273 0xc7c3fe86050ca5) (w 0x321e2c3858b062e 0x277209cc1e90271 0x21aa644c7890ada 0x1e2430287fd063e))) (q (q (w 0x1f5429f89dd0a8a 0x16242c380570762 0x130c27b835f0f3e 0x4e2645c39b0272) (w 0x22b43fe4c8d89e6 0xd7c3cf8c8d115b 0x15140cb81390986 0x14fc30585870b12)) (q (w 0xf7464583b31912 0x18346244c8989ee 0x151a624c5890b0e 0x22b229fc5870a7e) (w 0x14fc0cb81e31762 0x16242c38c490f12 0x130c27b835f0f3e 0x31c63741398272))))) (q (q (q (q (w 0x4e6644813889ef 0xd7c3cf8af50fc1 0xc7c1ad81e90a7f 0x22b61af879f04ae) (w 0x7a43f0853f1239 0x22b43c4860f0faa 0x312618b8bc08a7f 0x2a4064881b0f8d)) (q (w 0x1ac2637c2eb055e 0x79c08180e301ba 0x33e5c780c9019e 0x1f1c2c383651009) (w 0xd7409d8317019e 0xd7c3cf825718de 0x1ff430387d50bda 0xaec43740cf8a7e))) (q (q (w 0x1e2430387d5019e 0x20fc29f87fd0c12 0xd52067c1390fe6 0x17b412b80cf18de) (w 0x14fc3fe86070faa 0x1af2067c35f0f3e 0x112423785e50936 0x1ecc16081a70cb6)) (q (w 0x15ec0ff86990a1e 0x35c15d8baa86cb 0xc640ba817706ca 0x15ec1aa82a3054a) (w 0xa0c56282570f66 0xd7c3cf81390fe6 0x84055865a86cb 0x11045e8881b08b6)))) (q (q (q (w 0xbb463286990f8e 0x1ecc2bd836505de 0x4e43f98283158a 0x1f1a35ec35f0f3e) (w 0x148c1c08c651746 0x33c3b986bd0fd6 0x181c30487d50f12 0x16242c2853f0ffa)) (q (w 0x14fe6328bea819f 0x154428d82a108c1 0x1f1c09c87f30a1e 0x1f1c1c386bd98ca) (w 0x2eae29f87eb18ca 0x322618f8abf0ff9 0x161c2c58bc10f12 0x2f043c44c8b862e))) (q (q (w 0x2eac6458354991b 0xd7c3cf80cf04ae 0x1e7c18f8c8c9917 0xd6a647c31706be) (w 0x1e7c12b8af595ea 0x32460f487e106be 0x323c5d583651919 0x322c3ea8c91062e)) (q (w 0x1ac21b2c53f0fd6 0x38c06e853f8306 0x3040378b4703e2 0xd7409e87230e06) (w 0x1f841af879f04ae 0x161c2c5865309ce 0x2dfc1b28773019e 0x2dfe1af879f04ae))))))) (q (q (q (q (q (q (w 0x2e5e1af8b970f3d 0x2cfc3c4828f058d 0x95c5bf87fd172e 0x1dcc067835f0f3e) (w 0x11ac16142c786ca 0x3204069899096ff 0x4e43f9828f0596 0x59c0f84b978faa)) (q (w 0x139c28087e09757 0xd3c3fe86530986 0x161c2c58317063e 0x40c15581f09903) (w 0xd6c15f813b01a6 0xa041af879f04ae 0xb1c5cb878918de 0x33c1b287730faa))) (q (q (w 0x263403486b08557 0x1a541fe8ac8931b 0xc6418f8c810436 0x26345d582ab0a32) (w 0xa041498ac51512 0xbac5cb878918de 0x1e7c2bd87d5058e 0x154428780cf06be)) (q (w 0x1fcc1b28773107e 0xc5c64442ab8272 0x1462163c5870b16 0x40a4c6c2170436) (w 0x2eae0608b9781ce 0xb1c1ad813b0e46 0x1dcc1af879f04ae 0x1aec29f81f098df)))) (q (q (q (w 0xa3c16580f3051e 0x1dcc0678c6f0f12 0x2f8229fc2ab06ca 0xbac6424c6f851e) (w 0x31bc3c482c706aa 0x1dcc155853f03ce 0x1e7c12b80cf06ca 0x181c3fe40cf86be)) (q (w 0x2e820f3c2c7063e 0xaae2c3858b0c0e 0xb1e0678be90ff1 0x1fe21b2c3451781) (w 0x1f5229fc0cf0926 0x1fcc2458ba19606 0x1fe43e387e10272 0x14fc16387fd019e))) (q (q (w 0x14fe19b8800858f 0x33c3fc8491058d 0x33c30d87f8858f 0x2e843e340cf858e) (w 0x4e43f984910916 0x16142c38c7f0c36 0xd7c10280cf04fe 0xb143c442c78412)) (q (w 0x31f43f04ba1862e 0x824102835f04fe 0x288c44f4c6f819e 0x183c41c4c7f8342) (w 0xe1c39d4c818896 0x31943f587c7190b 0x1fcc147877318e6 0x183c16587590272))))) (q (q (q (q (w 0x33c3ac855901ce 0x4e43f982c70ff2 0x322e32c88489913 0x227c02f80610516) (w 0x68418f8c690586 0x1ecc2348c890f12 0x4e43f987590ab2 0x1e7c16387f9019e)) (q (w 0x2e82644c25706be 0x11cc63f833701a6 0x1f5426583a11002 0x1fe42ac8c6f1912) (w 0x1fcc1af879f058e 0xb1e06787590272 0xd9616383650ff9 0x14943ea886f0fd5))) (q (q (w 0x2e862c485850c0e 0x14e432c83a11091 0xb0c15e85e10516 0x4e43f987b3062e) (w 0xe844b348498f12 0x259c27987d492cf 0x2e8442486530986 0x7640b3805f00c2)) (q (w 0xd943c481a103aa 0x156412b85870b16 0x1ff409c87f30eb2 0x261a1b2c0cf058e) (w 0x19224c3c3a901ae 0x161c2c585fd11da 0x161c2c285cd083e 0x31f43f083650ff2)))) (q (q (q (w 0x33c13f82c70ffa 0x33e1af8209040a 0x31a402f80611091 0x95c1a287890342) (w 0x259a163c1390fe6 0x1f543c483658342 0x193c30386090986 0x21262c3858b0c96)) (q (w 0x153c09c87f3058e 0x31943e342c7819e 0x130c3ea83a1105a 0x162c325864f0c0e) (w 0x23b609c87f30b0e 0x95c476831715e9 0xb1c3ac835f0f3e 0x23b605986b0858f))) (q (q (w 0x2bd605980dd168d 0xd525d0c573019d 0xd7c3cf82570a22 0x161c18b8b3298df) (w 0x68451182bc9667 0x4e43f987891447 0x19c3584c7d9666 0x123c493897f0216)) (q (w 0x11b406984410f8e 0x56c2c4858b08e6 0x31f430486490986 0x1f541d085870b16) (w 0x9fc09c87f30556 0x8241028ba10eb2 0x1f84067854f06be 0x23243e340cf858e)))))) (q (q (q (q (q (w 0x1f8415587d50962 0x33e06787eb058e 0xd6a155c0e708f5 0x17b415642c78276) (w 0x2e862618c70924f 0x41263ec2eb0c69 0x211256ac47f15aa 0x2dfc6384c898156)) (q (w 0x32360d0831f18fe 0x2cfc1aa8c490f11 0x1ff41af879f04ae 0x16142c58c7d019e) (w 0x12c0f081c4819f 0x70c02b86b683c3 0x77429246b7838a 0x33c2c4858503c6))) (q (q (w 0x1e2445681c29893 0x22b61048139019e 0x14aa647c0570769 0x412648c1e303ba) (w 0x9fc21d815b005a 0x14c02783971922 0x16141eb82050012 0x4e406781e106be)) (q (w 0x7120adcc650412 0x8243f5815b1892 0x20920adc139019e 0x82409c80cf03c2) (w 0x56c43787d5115a 0x33c0cb81390fe6 0x4e42ab87f282b7 0x12241d087d484ff)))) (q (q (q (w 0x11b431e8c6e904b 0x20943ea853b0882 0x65c0ad827f0912 0x1f1c09c87f3019e) (w 0x2ccc637415b98ca 0x56e3f0815b0ffa 0x240b383970a51 0x78c3ac81c503aa)) (q (w 0x16242c283d70412 0x155c067819704ae 0x9fe63281390fe6 0x2faa412c1670545) (w 0x1faa13fcc6504fe 0x19235ec27f0d7a 0xd741e48669027a 0x111435e84270cb2))) (q (q (w 0x146c4608177116a 0x15ec0e48387074a 0x31943e382570f66 0xedc4d884050a1e) (w 0xd7c3cf815b0aa2 0x4e43f9827f0fd6 0x234c3ac80cf032e 0x1544067819704ae)) (q (w 0x4e43f9827f0fd6 0x1af605488f082ef 0x1fac63287c7056a 0x7740bb877304fe) (w 0x5dc3b988af019e 0x4ec4258722915b 0x82409c80cf03c2 0x16c431e84fe83c3))))) (q (q (q (q (w 0x8fc168869f0dba 0x5ac0f0835d06b6 0x1d640e281d500a6 0x8240bb8773115a) (w 0x26c420282570af6 0x1e7c0ad8551076e 0x1fcc13f87eb06be 0x14e06781970272)) (q (w 0x1f542208c5708b5 0x186c248848b0f8e 0x7740f180530ff2 0x32143f5415b819e) (w 0x4e43f9854f0ae2 0x56c3ac80530ff2 0x56c0e186030c2a 0x1fe409c80cf0412))) (q (q (w 0x2b3422a417780a6 0x16242c5828f0bf6 0x5dc3b981c30c06 0x71400780530ff2) (w 0x4e4067820902b6 0x70a0bbc45707c2 0x33c104815b13aa 0x70e02987f90272)) (q (w 0x1f520f0c4850d6d 0x15c43f581e110de 0x1fcc0bb87c70386 0x33c104815b032e) (w 0x14e02987f90272 0x14c2c285870b9d 0x4e60b782a2819f 0x2a220adc3030e45)))) (q (q (q (w 0x1d620bbc8010bbe 0x318a0e1c0cf0aee 0x162c2fe864b068a 0x15c43f581c30b0e) (w 0x33c2b587f30faa 0x1ff426584fc83c3 0x161c2e9841f03c2 0x7863ea80530b0a)) (q (w 0x180c4aa892f0f8d 0x7843f08a050f12 0x70c2a787d50742 0x15c43f5856b0fe6) (w 0x161c2e9841f019e 0x33e56680530b0a 0x70e0b8838b0a35 0x1d620f0c0510769))) (q (q (w 0x169c31f41e3907e 0x181c55f427f899a 0xd7e32f86ce8607 0x76a22ac66114dd) (w 0x2ea242c16b04ba 0x2ee227829701de 0x1ade0b8838f0a35 0x20fe0d183a9076d)) (q (w 0x196a425c6590d45 0x216a456c699033e 0x162c473492f8c42 0xeca473c6090b0e) (w 0xa14533495580aa 0x1aa442d867b0c42 0xf0a33dc7b30af6 0x47409946a9870a)))))))) (q (q (q (q (q (q (q (w 0x161429449b1811a 0x1a543464a058b12 0xc6c34e4a678356 0xf8c48b4b338642) (w 0x159463c83c4922f 0x7a60f487e09893 0xd540ed81691665 0x21da3f0c25f00c6)) (q (w 0x15740f14b3380ce 0x153c06787f90ac6 0x33c2b187f883c7 0x1404215870298af) (w 0x31be0608bc698c7 0x174a648c3870e95 0x14c2c2858716b6 0x2d6e0f487fd0996))) (q (q (w 0x14da649c1430e45 0x5cc1514c958bb2 0x1a3434a865905de 0x229c11d85330356) (w 0x35406b83370c8a 0xa0c45588d5063e 0x132c51f87b30af6 0x2c1c240417383d2)) (q (w 0x71430682c910e2 0x4d41628bc3009e 0x82419880e5026e 0x12060a583e107ba) (w 0x1fcc06681a117b5 0x325e03183c69787 0x2ca62a18b290765 0x2fda473c8e716b5)))) (q (q (q (w 0x22bc6274bf780da 0x14c43348af8ee6 0x326e18c86989933 0x31943e3849518a1) (w 0x7a423484f91926 0x21243f94c51819e 0x161c2c58339155a 0x2f0a424cb5b0eb2)) (q (w 0x15ec18c831d190e 0x72c4624bc38f66 0x5bc0b48bc306aa 0x31f414182a302da) (w 0x21243cf8c510986 0x1e242c2858b0eb2 0x2ca2424c8af11ce 0xf742c3856d0c0a))) (q (q (w 0x4f41304b298b12 0xd541ab86a30422 0x202406a82bb0cb2 0x1fcc5628967034e) (w 0xa94151801f1652 0xa0c5ad84690f66 0x72445788e70f12 0x1172351c1e91092)) (q (w 0x2b1434e8661015a 0x110414187b30af6 0x314624a810a9787 0x1fcc4ab8bb103ca) (w 0xe6c06980d51786 0x20b4402814317a2 0xbb43e387230882 0x8143518c6505de))))) (q (q (q (q (w 0x13e42c4820b0b0e 0x1e241418b5b08d2 0x33c0f488af11ce 0x32643cf41e59092) (w 0x261a0f2cb5b03ca 0xc5c32746a3834e 0x9824abc4c30b0e 0x4f406b80d51096)) (q (w 0x231415f82310422 0x7c4ab835506ae 0x2d6c3d982a50546 0x22bc47387890506) (w 0x1e7c0f288490392 0x16142c58c7d03d2 0x8dc11f853684c3 0x98419c864e9093))) (q (q (w 0x161c5ad81e50986 0x1ac4fb86b083cb 0x40c39187030096 0x7a409d813d10ea) (w 0xb2c18b835704c3 0x183c076828f059a 0x29aa425c1e50faa 0x22be15181d50502)) (q (w 0x17e43e3848715a9 0x65c4f48b870156 0x3b43d9857b07ba 0x239e05487f30c1e) (w 0x41432d848718e9 0x2a43d9805b00be 0x27a61a884fe92af 0x3b4473895703b2)))) (q (q (q (w 0x324c18b81e50faa 0x1dcc0f48a3f0d32 0x239e2bd83211096 0x1dec2f081a31821) (w 0x15943f988e7054a 0x5bc0b487eb18e6 0x1dcc3d9857b02da 0x1ff419087591096)) (q (w 0x27a4457477b8f3e 0x1f5430780ed0ef6 0x1dcc0f4831703ca 0x2afc3ac879f1096) (w 0x1f5430785870b16 0x40a3bdc31703ca 0x1ac4054806d16b2 0xa0414b81b5054a))) (q (q (w 0x7a43bd82c9058a 0x7943ea860f01da 0x1e7c18b884b0ee6 0x239e2b28c728ef7) (w 0x29fc50284271331 0x15ec32288870b4e 0x2afa4ccc1e90f66 0x1fca4f4c5870b16)) (q (w 0x7443f588e71332 0x2444151816702de 0x183c4f481d18ffa 0x96412e81e50faa) (w 0x212c3b9877b06aa 0x742473c79f0eb2 0x97412c88e7068a 0x1e7c425877306aa)))))) (q (q (q (q (q (w 0x1aea0e8c7590ef6 0x2fc15286b10502 0x1c0c5a38af50152 0x7a41ab813d0e46) (w 0x7440f287d501da 0x1e7c42587730ef6 0xe6c5228c4083a3 0x73c34f854d0dba)) (q (w 0x31c451f8645032e 0x14b430589e90ffa 0x79c2c4857b0b0e 0x9740f481e50faa) (w 0xc0c3fe469f84b2 0x1a7c3f981a118e2 0x1f540f385870b16 0x13cc551430383ca))) (q (q (w 0xc0c1a486370c0e 0x79c105820906aa 0x7443c481e50faa 0x72c15143038f3e) (w 0x72e1418355118a 0x1a7e5fe80070ce9 0xa8c0208099003e 0xa0c44b8819118a)) (q (w 0x1bc5d587730ef7 0x4ec09e87230e06 0x79c0f487b306ae 0x1d64425c1e50faa) (w 0x1e7c0e887890606 0x121c015839683a3 0xc0e1eb81070206 0xc0c09d815918c5)))) (q (q (q (w 0x59c0b787eb0a52 0x161415282a30152 0x7943ea81e90b12 0xb243b9828103a2) (w 0x1f54076860f149e 0xd8a473c75903ca 0x56e029813b02b6 0x56c4cccb0d0a01)) (q (w 0x7a402985850b0e 0x24ee49d872282b7 0x19fc19183250d29 0x15ec4f4813f0ffa) (w 0x27a60f287d5062e 0x1a64350895718d1 0x1ff43f98323064a 0x15ec4f486070c16))) (q (q (w 0x1f5409d87730eb2 0x25741e449e983ca 0x16144f4842b00c6 0x25763ac81e90b12) (w 0x14c2c285870ba5 0x7a44ae8501083e 0x1fac18b815b0696 0x59c0b6816f02d2)) (q (w 0xa0c44b80e70546 0x239c3c4815b0ee6 0x7943ea81d1062e 0xc5c0ad495d8eb2) (w 0x554391415b83a2 0xa9405489e98206 0x6d4140887100da 0x3b430782c50592))))) (q (q (q (q (w 0x25740f287d5062e 0x29160ad877303a2 0x1a4043893b0d61 0x4ec081806d00de) (w 0x24ee05483dd0412 0x10ac38181591689 0x2a40f4893b0a02 0x65c03681ec9277)) (q (w 0x3ac07082c10d62 0x59c49d805301a6 0x1e2414188970546 0x7943ea8317148a) (w 0x56c3b981d112ba 0x24ee24681d082b7 0x15342a2839b1891 0x65c0d087f30c16))) (q (q (w 0x7943ea85890b0e 0x152c63c83c892bb 0x1a438186b10856 0x7a402d806d00de) (w 0x5bc3058c5c948b 0x319c15181970fe6 0x16242c38283118a 0x313a527c1e50faa)) (q (w 0x1fac502830306c2 0xa8c054816702de 0xccc3fe8911054a 0x1f54527878911ce) (w 0x1d640ad81d103ca 0x1e221b0c93b0ee6 0x1d641b080ed149e 0x1dcc0ad81e50faa)))) (q (q (q (w 0x2fc39143619276 0x183c16281b510e2 0x1b44f448e78662 0x183c16281b510e2) (w 0x1e22438c8e70662 0x1f543d988710ef6 0x24ec3b9815b03ca 0x31b20e8c1d106c2)) (q (w 0x1f540e880d301da 0x24ec3b9815b03ca 0x5bc1c38c4682b7 0x56e288815a83a3) (w 0x7b41b0c28111b5 0x1a402981b50d76 0x281447887ea8a23 0x14443c4885502ce))) (q (q (w 0x2fc05986b1072e 0x7943ea83d70152 0x1aee63287c70e46 0x114c3bdc2971251) (w 0x236e2b9819490e3 0x1964056838908c1 0x25c3d980db0ce2 0x11d432488ca91cf)) (q (w 0x1c0c03e805908ee 0x8242c3858b027a 0x1d0223ac79f03d2 0x270a23bc16f0a1e) (w 0x317c03d8bff01fe 0xf5c10280c50182 0x130c0f287d500a6 0x1c0c157828f02b6))))))) (q (q (q (q (q (q (w 0xd5c1ad82eb04be 0xb34165831704c2 0x7943ea860f051e 0xe1c419407b8eb2) (w 0xb1c08142619182 0x79c4ae805b039e 0x11520e7c1e50faa 0xa24145805f00c2)) (q (w 0x73c15e81d703aa 0x1ecc2bd82b502ce 0x21d40f287d503ce 0x1dcc03d8789127a) (w 0x279a03dc79f0eb2 0x1a641c088f312ae 0x5bc0b480370fd6 0xd3c1a888af02ce))) (q (q (w 0x1cc04a841f0a06 0x21c00b806b017e 0x15ec1ee82090d62 0x44c190831b00a6) (w 0x1ff46498137026a 0x183c26183170ca6 0x161c2c581e50faa 0x120a043c1e902b6)) (q (w 0x31dc6358b870bf2 0x183c26183e10416 0x21c0ad81e50faa 0x23b2043c79f062e) (w 0x4f45a542c7817e 0xe0c055867a88ab 0x133421f845b08ba 0xed46218483098e)))) (q (q (q (w 0xf5c16388710d62 0x56c26183e107ba 0x7943ea860f03d2 0x6441cb8a048b17) (w 0x31cc2b2858b0012 0x97412c8c910fd6 0x21c62782eb06aa 0x115c3ac83d7040a)) (q (w 0x21e03d829d0f3e 0xb1c30583b10a99 0x319c0cb81cf0fe6 0x21c3c481e7118a) (w 0x161c3cf807b0e46 0x1d640f287d50b12 0x1202043c48d00f7 0x14c1b141cf8986))) (q (q (w 0x1a7a102c07b02aa 0x1840e682a70156 0xc5c462819f12ba 0x120614181e50f66) (w 0x1d64240830b0409 0x73c3c480870ee6 0x1ee391815b00f6 0x25043c48c7f0f3d)) (q (w 0x7943ea84870986 0x56c3fe87f30736 0xf7460083b4810f 0x11f430580870296) (w 0x121c40e875908f6 0x130c03d87c70896 0x73e0ad81e50faa 0x13dc08c80510265))))) (q (q (q (q (w 0x52c0e780c3016e 0x11f440e860b010e 0x1f1c225848708f6 0xf84105875900f6) (w 0x56c26181e50faa 0x304522884c80f7 0x1444163408780f6 0x4f448341cf8152)) (q (w 0x40c0378703040b 0x1f540e7814303d2 0x14920e7c07b03ca 0x16242c28573030e) (w 0x177c150851a8903 0xe1c246c8c111e2 0x239c35884810fd6 0x79c40c88c50082))) (q (q (w 0x73c3c4884b0faa 0x21c3b9807b0f3e 0xe1c0bd448183ca 0x27c055845f10aa) (w 0x19c43428bfd0006 0xd6c11886950cbe 0x1204034887708ea 0x206446281970286)) (q (w 0xa0c17782ed0d76 0x73c3c4884b03ce 0x1f542bd80870ee6 0x1e7c03d81c903ca) (w 0x65c462409f8e46 0x59c1b181ed062e 0xa0c152885505d6 0xb1c03480f50f12)))) (q (q (q (w 0x3d60aa80530152 0x1fac5f581eb0a51 0x1c0c21583c9070e 0xc0c081805b00de) (w 0x554043877301ea 0x7943ea85890b0a 0x1ec04f81e908ae 0xf741da40878e46)) (q (w 0x31ac4148348813f 0x2074305809f00d2 0x121c4a0847b08fa 0x1ec04387c70896) (w 0x1f541f0820b0412 0x39c0ad84c303ca 0x196a03dc1e50faa 0x315c03d4087815a))) (q (q (w 0x15745f587ea813f 0x1fe422b807b0a9e 0x5cc3fe40f5819e 0x1e240f187731652) (w 0x1fcc04f875913ba 0x1f5403d854f0aae 0x205a0adc0cf0ff2 0x2a40cb810301a6)) (q (w 0x1bc42a84cb03e6 0x10f43fe816702b2 0x1fac2e88b290a4a 0x1e7c4e987730aba) (w 0xf5c2c387d502b6 0x14c2c4858507ba 0x27743c481e909f2 0x155c3f9809f0eb2)))))) (q (q (q (q (q (w 0x33c3fc80f50f8e 0x31ea029c07b0a9e 0x148c2928a4703be 0x121c5d9855d0fd6) (w 0x27c3ac80530372 0x3d43e385570fe6 0x33c3fc807b0a9e 0x161c1ee85850b12)) (q (w 0x11b40218c3c80a7 0x1ee3898441100a 0x199204fc4e7143d 0x116a067c0d501ae) (w 0xea448b40f5871a 0x1a646208a5882b7 0xf9c28141738dae 0x78e1828bb6839f))) (q (q (w 0x1e5c3bc809f0f45 0x76c11881ac83cb 0x1140eb41e783ae 0x7ae19c8a4083d3) (w 0x1e32104c4b70fc9 0x82e3c1870f16ea 0x5f40ec81f70359 0x19020bec1e717e2)) (q (w 0x18942f241ad863e 0x1a34345817c83ef 0xf42163c6590cc2 0x82439343038706) (w 0xd8e029872a8693 0xea60eb8bf103b1 0xb2c30686090fed 0xf7618b864687af)))) (q (q (q (w 0x1d7c3b5809f0eed 0xbc40ff86ac87c3 0x1cc223ac213087b 0x198414644818026) (w 0x51c18389ce851b 0x340088480828f 0x17041a38914860f 0x110463044818c0a)) (q (w 0x1446060887c89ef 0x309a2bdca970a8d 0x1de22c2c389073a 0x1a622c3c7110a22) (w 0x161c3b0458994b6 0x162e0df85488b0f 0x76a312c0191495 0x16233dc019003e))) (q (q (w 0x179202cc07d00ce 0x30f2356c5830b02 0x10c389845b0042 0x206c402844108da) (w 0x5a417782a88d63 0x1c0e0568c888d77 0x1c4c42247238e26 0x161461c86c48e57)) (q (w 0x2ac22083870706 0x841c382c68e83 0x1d6620285ae858f 0x188415e86470342) (w 0x191e0fd83230512 0x1dce29485130f61 0x1e0a3c4c7131879 0x79a3cfc05307f2))))) (q (q (q (q (w 0x202a0f3c3bd0742 0x14a23d9c28302d2 0x52c1fc45a38b46 0x1eca3e3c0530f02) (w 0x8422d47b382de 0x188416886428fab 0x1c4c381881a85a3 0x2014220846d0086)) (q (w 0xbc410981d48e07 0x1d623f5c31f0576 0x319c46286450332 0x191c3d982a30fd6) (w 0x2ef432d86dd0d56 0xa0c06a881b015a 0x286c38986b10e06 0x2014220846d0086))) (q (q (w 0x16cc2898bb08c8f 0x27c3f746b18aca 0x58a04fc7830fb6 0xe741d087038d6a) (w 0x1d6435a81f68eb3 0xc2c3bc47eb873a 0x14c11047f38e1e 0x1f6c25b871c8443)) (q (w 0x144c463871e8ff3 0x14c2ca898f0a52 0x202e4af87968ffb 0xb1e1d083bd058d) (w 0x11b402180990e55 0x1f5440284410e57 0x1a6240bc4411036 0x90240ec1d50332)))) (q (w 0x29bc18e81990472 0xe0c2c28623019a 0x206c61c845b0bca 0x1ab41ce83a10b5a) (w 0x199436e86610882 0x16b60b4816f0506 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(5,1026939476591943827),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,85771705958532),(18,515044718053547161499015979150),(22,7674566192526900969608),(24,792726454291046533),(41,235),(44,891803995751981191),(61,3468379745757710950404),(67,119989023840511190087385094),(79,1026889990984695862),(92,6678478045741919027240),(93,117110270566547),(94,15369470139),(101,53332421566496),(102,1182075622925584638699248678375628351238979588),(103,15089828501749569347588),(122,55531042127949),(145,77077654945958849548648596),(156,454896551270432809),(163,9408947485158948716701),(167,106115624304785),(168,1053966020816273580),(173,4464575992130507022343),(175,123709958062225),(176,75323526479940),(177,222108194734179),(178,218259904036963),(185,8032148671856337681366504849129516),(187,495453140528382039),(188,10773132750418941878276),(189,10773348923201055662084),(190,400220582430492951235215441899464352120836),(196,99517413433477),(212,10846928735012546469894),(213,10847144907794660253702),(214,572024230267854903),(220,8560329705974398263431),(225,468429893160738821),(229,2398355985748178935849),(231,3837377684225969987616),(232,454910295165706260),(233,224307217989731),(240,126457663250575),(241,12685058112),(242,864760404130660406),(243,5963285941298518788792386056388614),(244,3837242545447534395399),(245,140203236507841),(251,122106156801986368461291570),(255,1806001728584532012),(258,6510092305),(260,139648513851488),(261,819754646440280118),(272,140203705950380),(284,30239925592079),(294,140200014921903),(297,9408839381174497575062),(298,8781474434586324025489),(304,57181383335972),(319,572024229798355023),(326,163425616602537183589726994436),(341,122060287959238),(354,104465886920854),(355,1159757182711768567097407712632840324082974726),(358,1107989974220185750),(360,69825297096763),(361,33539064520742),(372,9408965480865357799581),(377,3910984495093021786156),(378,1148546560793419936),(379,1053948428361777309),(384,16711950519),(385,123314344715806503187554370),(387,8634058124478226268212),(390,1053946228801650845),(404,1053948427959009437),(406,1148546560793501868),(407,869298094457880751),(411,69825297276990),(417,1148544911525994671),(420,17046683744),(431,1643872141999194156),(432,98417364082708),(433,140202632208565),(434,3837386689776091324457),(439,80273342496835),(441,69825498636355),(443,99515802632276),(444,108311694327940),(445,109411205955716),(446,116008275722372),(447,124804368744580),(459,116561924366468),(460,8412688192243149996164),(468,722988418703555085364703068164),(469,12027736550504854511622),(473,117661570228358),(474,126457663250566),(475,544992186539229222),(488,15053020595190753755202),(490,112709740839044),(491,6752310062980900307046),(492,113809252466820),(494,860257356004311134),(495,120406322233476),(496,810717208602132532),(497,544992186538844167),(499,468429892288651341),(500,869294795519344656),(503,130857454641328),(508,128655813959840),(510,468430992672694351),(512,3837386691975785865248),(518,129757943029936),(520,9076770979996205965462),(532,53331481591825),(542,3910998007541573992492),(554,436884902143926289),(562,7859200287893102149796),(570,3910998007541574017070),(571,262474724200294771623815618598),(573,999917878962077846),(576,17114652847),(578,3837377666631099293704),(582,3837377677627759239221),(588,52232909922324),(618,311992929939422362203222278210),(621,1013432525396541492),(625,140204243165391),(635,55531176370196),(648,12282405021),(656,1121524414615560360),(670,77078245421935184387170482),(671,572013783833829438),(675,1071984270166769830),(677,125906229469331),(701,70126220825214540153864254),(706,17614096576441723279861470218716069894),(707,105557411676212),(708,262474118076966323544475885574),(709,74357498236005667501957255),(711,200118431940684),(712,200118431940652),(713,200118431744044),(719,8781695134059420057773),(720,8560320698774942154884),(721,1031448572636536996),(726,11510295592104799553342326238107883455123889897476),(727,1648378493358686254),(728,1648386740299874350),(737,628944875140655635248625090734),(750,572024777003687974),(777,136904768807128),(780,16712007895),(786,468396903785209861),(792,9076816018191838306482),(803,4685941420766358315049),(807,140203706269886),(808,131401304367238),(810,1751936540138848260),(811,609126650398519927660924878935),(812,1769950938648330244),(813,1787965337157812228),(814,46732801245204),(815,1751958533056086060),(816,1823994134176776196),(817,3318039),(818,1842008532686258180),(819,7748447747163028619411),(822,3252501),(823,3186967),(825,3252503),(827,15839232179),(829,468400752277233669),(835,3219749),(836,3252517),(839,3252519),(841,3350823),(842,1769972931565568044),(843,14352044320389790793794),(844,1783483730447679532),(845,14499618272979467206722),(846,1819512527466643500),(847,212945636320753039272520499204),(848,32038895664264827462058000),(849,468430991934283783),(850,3285297),(852,468429891953074246),(854,7181320242),(855,3187007),(856,140203236565190),(858,14942340130748496445506),(859,3837377684775725506565),(860,14610298737421724516418),(861,292763115857453076),(862,10000048213),(863,1837537925454839866),(866,572011034853392434),(868,80273342496875),(869,756685010740740136),(870,1026900988382969956),(873,4021732513529488326700),(876,954843394345042004),(879,864771401797632064),(880,1143994578694602878),(881,963850593599782998),(882,819735405523927094),(883,1035908187637710950),(884,1008886589873487968),(886,16712007893),(891,657604719426961424),(897,262474119626695511910847709250),(900,544994935452770340),(905,67),(906,3837377668281373466660),(913,3136189716049103593478),(916,9408947491756018483389),(917,28412966863737468869582852),(918,1148546562739855541),(919,495452590638030889),(920,810728206269186100),(921,515041091276020755919761637440),(922,8486529173794392449040),(923,140200484135007),(924,454893802491289620),(925,3837386693623106936873),(926,126455112474729),(927,4464575992129231691817),(928,172881056431560996360063363657586268348422),(933,3837377668281373466665),(940,262473515126851682402793218114),(946,2150098844208105591415719610859524),(953,584376916777806842265502015540),(957,7748456756011550802067),(964,234199826416320516),(968,8412530547011919970441),(975,1026926828650790966),(979,1117012568181407864),(981,8560329705973257527462),(982,8560329705973257527465),(983,9408893420521936748694),(984,1035926876180766772),(985,172881056005563541084963187352185109266436),(986,1148547662855143593),(987,14647138180723541983236),(988,1116972980930379896),(989,1144039658134085701),(995,123158255108150),(1002,46734747279365),(1008,8194407948685624773186483298574353),(1013,171519927227560951590257373392248553029682),(1017,103916063162422),(1020,15301640288),(1022,9224403468933261459558),(1024,56631157776466),(1025,16644743288),(1026,51682885672982),(1027,6383316631413488566420),(1028,56631157776406),(1029,12885688384),(1030,58337681405923517195878537),(1031,113260906021007),(1032,1071984270166614182),(1033,140203706269907),(1034,572017629976780822),(1035,51682885673014),(1036,34088551882774),(1037,5839167508),(1038,8032096677768601368518669711515684),(1039,17114521813),(1040,10134519894),(1041,130304208306228),(1042,90713736257586),(1043,128655814025388),(1045,495453140528439366),(1046,51682885673030),(1047,936835043887792261),(1048,1148546563343892652),(1050,140200014921878),(1051,127558718603460),(1052,135255031472338),(1053,572017632124526614),(1054,17114693820),(1055,4464575992130506661895),(1056,572024229194113079),(1057,8412724170455587283040),(1058,2435213424755130548228),(1059,9999908916),(1060,468430992672546863),(1063,1053948428160475305),(1064,106115489931424),(1065,999885439275024526),(1066,30240126828564),(1067,136905774579798),(1068,1116974629257904180),(1069,262470492037476332793191841836),(1070,1783494729120989230),(1071,16711876791),(1072,103366241001619),(1073,117110606307475),(1074,106115624304809),(1075,17114341552),(1076,100617059377302),(1077,572008835561603134),(1078,855784545856962695),(1079,56631627538470),(1081,1144039658134380649),(1084,103366375415956),(1085,1053947328648847525),(1086,100617461932180),(1087,1148546560659218604),(1088,810736450055700532),(1089,114905475432480),(1090,1013428677844189334),(1091,69825498669118),(1092,972895729294057607),(1093,46733808001044),(1094,17114800344),(1095,1144045712428294318),(1096,106115624149152),(1097,968374537145335958),(1098,12953452701),(1099,32989040254996),(1100,88515048603696),(1101,999917327528231054),(1102,571992890495336480),(1103,571992890495352870),(1104,972865490979455109),(1105,45633759518740),(1106,105007051849766),(1107,572010484829143110),(1108,274854729019115366590001463342),(1109,572008834085085206),(1110,17613609726801645310645872814238875652),(1112,53332622712849),(1113,140204243271902),(1114,262468981064678267941168398340),(1115,454892702778163205),(1116,128655545508014),(1117,77078097870495644843958422),(1118,32989040255012),(1119,100617461989524),(1120,6778691666),(1121,572010484829167686),(1122,34088551882790),(1123,128655545450653),(1124,6778708053),(1125,628940642424331266672850813070),(1126,486445941139349572),(1127,9076852027195365965972),(1128,8707908163813706997842),(1129,3837377660034230853670),(1130,571992890495377446),(1131,869299194305052829),(1132,69822679752751),(1133,8596993480850920480900),(1134,468430991934488644),(1135,1148555360443678935),(1136,1026926273861558336),(1137,1044961022799618244),(1138,130857454665901),(1140,140204578291884),(1141,1108005919353659542),(1143,14026547232),(1144,6778691604),(1146,8191210155471317213334),(1147,468429892288561160),(1148,67103352950434537419497510),(1149,1026919676791791668),(1150,314473646127153998484904353836),(1151,1026920776303419446),(1152,103366375415972),(1153,8634116660276118233255),(1154,105011884277870),(1155,6509821969),(1156,4058752127206357917734),(1157,127558718603428),(1158,99517749108884),(1159,1044961022799356068),(1161,14966071328),(1162,140204243271870),(1164,30240126844950),(1165,8560320698775009263749),(1166,69825498636320),(1167,62870636653085369849487502),(1168,7674624745369370738828),(1169,7084198295983431876640),(1170,9371909852130196578344),(1171,135802303979684),(1172,7748434238013413949587),(1173,9408947491757964509356),(1174,136905708339413),(1175,2576170584953281332432423753203756),(1176,100616052572296),(1177,17114439868),(1178,16712007911),(1179,74659582089929638655885460),(1180,936841641964216462),(1183,9999917138),(1184,999917878962200759),(1185,292766963879641105),(1186,109411541114962),(1187,16712007905),(1188,4058752127208035762198),(1189,16712122597),(1190,9408893445811710894240),(1191,12148154541),(1192,824251651279978631),(1193,7674638264415596716168),(1194,117661570228375),(1196,1035920279111000104),(1197,1148555360443572414),(1200,1026924081684324520),(1201,1107994922022486151),(1202,314470321470415540720478142508),(1203,468430992404308006),(1204,9076870068535266418854),(1205,1026920778719633462),(1206,46734747770951),(1207,16778108989),(1208,1121524412534521910),(1209,128655814000800),(1210,8412525993378942713876),(1211,1013428677844271264),(1212,1013428677844263072),(1213,74357424264358147099336872),(1214,9076838540034976899143),(1215,118757994446981),(1216,103366241058973),(1217,869299193432563872),(1218,6936791004618186072132),(1219,3837386685925653004295),(1220,136902084042816),(1221,135802303979677),(1222,468429893160902701),(1223,16779092156),(1224,56630687973398),(1225,106115020095636),(1226,1062977070778040532),(1227,124807187701924),(1228,8781713125361339580448),(1229,140204511650014),(1230,124806717800596),(1231,118211795779765),(1232,8302021240249378193558),(1233,1062963874222170272),(1234,1040457422433992870),(1235,468418346275381265),(1236,1040432131183132807),(1237,8191210148874247389329),(1238,125906229543045),(1239,1107986125795221654),(1240,549698576082437136940555944072),(1241,1040435979809628310),(1242,1035933473250533440),(1243,999899734335553686),(1244,16712122593),(1245,463926292795285545),(1246,1026937271394050132),(1247,1148546560525000885),(1248,1148546563343655089),(1249,532369531816794499237045960839),(1250,56630687997974),(1251,128655814009006),(1252,74357424264358147300638888),(1253,9076870068535266418886),(1254,609136323133309965396133789758),(1256,17114259637),(1257,117110941851817),(1258,16712007863),(1259,135802303979668),(1260,7785350250756039655556),(1261,1026919679208005684),(1263,7047444454062500708488),(1264,103366241173637),(1265,8634103153326130790560),(1266,6936790980428728803396),(1267,382843355748802580),(1269,140204243140798),(1270,1112514464904028328),(1271,127558718603476),(1272,1148555360442638431),(1273,16712122537),(1274,968371786755506323),(1275,118209647976595),(1276,34088551628819),(1277,69825498669088),(1278,17114521790),(1279,140202632470718),(1280,106115690905654),(1281,17114521793),(1283,981897982156210240),(1284,247725470047715335),(1285,1144034165945630846),(1286,1148524020469465248),(1287,16711606441),(1288,69827176046639),(1289,32040260844939413081341956),(1290,69825296998447),(1291,972895731106496695),(1292,4021795574921199894572),(1293,8523702366),(1294,140204243214558),(1295,17114579127),(1296,58830852235300),(1297,3837386676580274069545),(1298,468430992672219143),(1299,468430992873758767),(1300,486445941273698340),(1301,468430992672809039),(1302,1148555360443490494),(1303,17114521783),(1304,1148536115364888630),(1305,1148545463832150192),(1306,486445941273698372),(1307,106115154485412),(1308,9076766462650871070886),(1309,968378385771675814),(1310,69825297104955),(1311,69825297129531),(1313,468430992873545735),(1315,108312969494662),(1316,468427692124020744),(1318,1026940575633997924),(1320,105011884277854),(1321,1783486482179801134),(1322,1062963872879747183),(1323,58830852235332),(1324,69826370846779),(1326,17114300589),(1327,17114243245),(1328,62870636594536925292011662),(1329,932341890627543180),(1330,127008023109777),(1331,262474118076930293647676858374),(1332,14295367696),(1334,1837529677708247086),(1335,14905446628855839596585),(1336,571992890025566240),(1337,9076843046387410460847),(1338,981902380337037398),(1339,106115490046128),(1340,6510190624),(1341,3837386668333064380454),(1342,14160666692),(1343,21103644601263457654040081686669410348),(1344,136353267556472),(1345,9408947491757964665004),(1346,468430992873914404),(1347,463926292258414633),(1348,495453140528414807),(1349,495453140528439383),(1350,16778756269),(1351,1126028562186805422),(1352,122408425186410819356295234),(1353,119688342092277903713206338),(1354,53332622827552),(1356,6107603012),(1357,1004420928631717972),(1358,1004420928095387712),(1359,140202162446514),(1360,128655813984433),(1362,1148546560793501877),(1363,138000857333908),(1364,130306356584580),(1365,609136625549340423124380074134),(1366,1148555359906750654),(1367,7674633752568625479820),(1368,1148553160212357220),(1369,3837386668332997222436),(1370,8523395679932774531204),(1371,936844940499099788),(1372,140204511772847),(1373,140204444549336),(1374,468427692862636064),(1376,468430991464718404),(1377,10846928735012546469897),(1378,463906499438460975),(1379,463901001544548359),(1380,1765480330611507246),(1381,1148538315999994054),(1382,2040023),(1383,1121524411594997800),(1384,67102983767830900373586054),(1385,99517077823528),(1386,4990042280206309504228330138943636),(1387,609136020865042665328319053961),(1388,1044961021390258340),(1389,1126028012900810912),(1390,9076798002144061571255),(1391,1148553160614748350),(1392,972877036052947077),(1393,6198763614035793444904),(1394,14496702599),(1395,16711983320),(1396,16711999701),(1397,954862087519248519),(1398,118757994430599),(1399,118761685516436),(1400,8560320682280187363476),(1401,631423777164660390964994629766),(1403,549707644132965457773498335366),(1404,55312193634059060834254911),(1405,1044961022799421613),(1406,2040039),(1407,9408965512754550874334),(1408,1062977070912282788),(1409,572013784035156053),(1410,56631157776469),(1411,720662262109577349),(1412,9076770979996407218326),(1413,91816133959767),(1415,130853695758417),(1416,104465886789671),(1417,17114800357),(1418,4021795574921199894565),(1419,468429893161099300),(1420,1035925232349929606),(1421,311992929976338370547801489474),(1422,9408839397120100843670),(1423,463901001544704022),(1424,140202632265903),(1425,544991084745760809),(1426,1031427680908943508),(1427,549493036112338997),(1429,68010268680582949835636886),(1430,8523368657784919343254),(1431,12953395357),(1432,17114341545),(1433,972863841108107399),(1434,17114456254),(1435,137454792745133),(1436,140203102052525),(1437,75323526398020),(1438,17114775727),(1439,571992890830938160),(1440,17114521663),(1441,1121520015226618004),(1443,92918800089233),(1444,972894631594926228),(1446,9076798003793396162695),(1447,999917878962151559),(1448,116561454276740),(1449,38387195238940657437827113),(1450,16712122473),(1451,1053948428294684844),(1452,10805321822),(1454,87970863448199),(1455,106115020169376),(1456,1031423832416919700),(1457,118209647952019),(1458,9261373532570748764310),(1459,1071986467646464175),(1460,1013428677844263047),(1461,1044962122512498852),(1462,140201759989950),(1463,16711876777),(1464,571992890495352854),(1465,7563957791726800871560),(1466,140203101954205),(1467,17114521775),(1468,1062977069301235887),(1469,17114652735),(1470,9076798003793396162710),(1471,3505273226209220026406),(1472,436884902009765905),(1473,1044961020786090148),(1474,15504023748),(1475,7932955736241568268438),(1476,1648386740299874343),(1477,16712122581),(1478,1040432131183288470),(1479,117110136520868),(1480,123709554868372),(1481,118760477474949),(1482,136904768659639),(1483,118208238616712),(1484,16711852215),(1485,67103426624814250410000526),(1486,1013396237888684168),(1487,140200484724847),(1488,1004372540053184550),(1489,5839167556),(1490,981901280825409620),(1491,30239120080915),(1492,954849442665644116),(1494,1031427681311695017),(1495,1040435979809603750),(1496,9408911461862038323398),(1498,71335183677961894102401192),(1500,1044931332160127112),(1501,1040457421293019305),(1502,15089819494550180372486),(1503,981889732597473426),(1504,12752183462),(1506,549711270947254737214635131022),(1507,74961665921338909939384468),(1508,436900846740586565),(1509,1013431976379072695),(1510,129757607370909),(1511,119311306784854),(1512,391858251249369095),(1513,972870438983204997),(1514,572010484829167638),(1515,82473305383048),(1516,1013406682913554568),(1517,47832447107091),(1518,1148555359436939454),(1519,2435204416456364179460),(1520,1108003718115508390),(1521,468422195707240456),(1522,17114652862),(1523,631423777755100336306609701014),(1524,17114800360),(1526,1040455223880646871),(1527,9076798001593970114583),(1529,14315123789751604518916),(1530,13429698115552707969092),(1531,761196308493156485),(1532,26296571794562482562048004),(1533,1148555360443572417),(1534,10256777048639016419346),(1536,8191327264454791561351),(1537,544991085618315332),(1538,8634089656273022886021),(1539,1121524411662123108),(1540,136903760986196),(1541,252559716987521837668862312452),(1542,8486529194685113376822),(1543,262463237744553761983627837444),(1545,21103746020740325405992512624756146180),(1546,74357719601440899416244374),(1547,1071983720276615337),(1548,2028404386586195586886435954900998),(1549,262460819745340580137078677510),(1550,140204444598494),(1551,572017632325853246),(1552,468430992874053668),(1553,136905774579814),(1554,1008926177124515936),(1555,262470492037476332790507159556),(1556,4058752127205888016406),(1557,999917878961954963),(1558,8707872125669363646620),(1559,1044931881915957381),(1560,589330189420618157237992784041),(1561,67103352950438941372235908),(1562,51682885648463),(1563,69824827506767),(1564,247617931981227830882779701269),(1565,454896551270432813),(1566,2435204417556077133828),(1567,119687567288493311217205314),(1570,2150158272886700103058918511525892),(1573,33551602663459632861003820),(1574,4990062091780815668180820811907206),(1576,74961665921338909939384456),(1577,423386199232012307),(1578,117661570228361),(1580,81917307691044),(1581,9076870067985376362662),(1584,55531042127892),(1587,463904850171043881),(1588,3837386668332997222408),(1591,614085967227608361768980816022),(1592,572008833883758630),(1598,16779149373),(1599,38387232159441056772317225),(1600,123709488275639),(1601,972895729294246024),(1602,3837386693624247787561),(1605,3173137230899041058820),(1606,38387232159450402621153321),(1607,126457663250599),(1608,3837377677627222302761),(1610,554003234286264358),(1611,468418346409598993),(1613,119687567144360528807575596)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751668,get4 s2751668 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751668 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14a2414c2d50d7d 0x5b442a48338c66 0x35c2d6884b815a 0x29bc40e45ad81aa) (w 0xa0c15182ef05da 0x110414186ad0b5a 0x35c42586610cb6 0x8cc0ec45ad81aa)) (q (w 0x188c0668199118a 0x116c1de838307a2 0xe74141844102d2 0x84c1de81da8467) (w 0xa8c16a82f108b6 0x8ce14184410466 0x179216ac30308b5 0xa0c3568c390466))) (q (q (w 0x16b446086ab0882 0x212c32d86650882 0x1c4c06a80d71036 0x1f9c27388308467) (w 0x22e2178c0530fde 0x1dcc41985e9167a 0x16b6029898f0b2a 0xaf4311c2d90bc9)) (q (w 0x8cc03d881a8d57 0x205c402844108da 0x110440d87d50c8e 0x8ce3cf879880f7) (w 0x191e2208bc908b5 0x1c9c3c681550651 0xce45f2432980a6 0x1e0a3cfc76f0ee7)))) (q (q (q (w 0xec1e347d5943e 0x1f7c25b8720902f 0xe0c1d18584903b 0x16ec29a87fc8b0b) (w 0x14a42e9850d0b4a 0xf1c12b8167083e 0x10401d81d903ae 0x189c389846b108a)) (q (w 0xa7c0f347fd8b2a 0x126c32c85e50d1a 0x11c42c28c390746 0x2b438984410ffa) (w 0x1fe440e83810156 0x161435887f083cf 0x1ff423889910736 0x1a361c087130882))) (q (q (w 0x1ff609b841b0ca5 0x79c262868d0fa9 0x2b4261844108b6 0x79e03d881b0156) (w 0x14ac29d85650fed 0x75c12c81670b62 0x1b6c020803b03b2 0x30fc35a84710cb6)) (q (w 0x1fec22083830b0a 0x1c4c1c084c50992 0x12dc3f2845b0fde 0x79c3f787270b2a) (w 0x110440d80ad0156 0xfc0f441e780f6 0x10401d81d683d3 0x79a0f4c1e908e2))))) (q (q (q (q (w 0x1f8421641e79192 0x17c0f483c70542 0x1a6c5de86c10b0a 0x2ac22083d10d6a) (w 0x207422d87130706 0x132c26784d108ba 0x79e22081e700f6 0x27ac41e86090fe5)) (q (w 0x27c50083290b2a 0x1e8a04fc4c303ca 0x1a3422d41e58652 0x131426184410faa) (w 0x2b405581e5013e 0x289438f409f9036 0x14a42868513179a 0x2ef423881e902ce))) (q (q (w 0x20742ca83d10b0a 0x1c4c22087f91016 0x116c1c183810156 0x133c268845d0882) (w 0x2324220809f0996 0x1de204fc07b03ce 0x16c0ec41e7943e 0x10b606a84708653)) (q (w 0x319c29d823f0b61 0x179461c81630342 0x110414183cd0936 0xb6435f43cd8dba) (w 0x231429d81d30bca 0x20a42f242d98506 0x6840e681d30546 0xffc20383c705b2)))) (q (q (q (w 0x1b1c14184d30806 0x2ac3308bbd079a 0x18f429d41cd8882 0xc0a16cc1a118ce) (w 0x1ab40e684cf09a2 0x1c4c5de84410506 0x212c03d881b08b6 0x27c220828317a2)) (q (w 0xf361c1845a839b 0x2ac32d81cd187e 0x212c03d87131036 0x11041418bd10d5a) (w 0x12dc3ee409f813e 0x193430281cd8e3e 0x232404f468d8c4e 0xffc40b8470813f))) (q (q (w 0x16cc62d43ff8806 0x11c235fc6050a26 0xf4433a840301b2 0x1c4c2208bbd000e) (w 0x14ea003c0ab015a 0xef40be40d98342 0x1ba20bec4711322 0x104238467581d2)) (q (w 0x1a2c1d1805f0752 0xffe00083ff0d6a 0x129425984e3060d 0xc1e029876b0eee) (w 0x264345869102f9 0xd241b1820a82fb 0x211416384708417 0xb1e01087130882)))))) (q (q (q (q (q (w 0x82e261820b07c1 0xffc35a817d058d 0x1c4c22080210706 0x1dc4220845b02fb) (w 0xb1e10584d1099e 0xa3445f816703d1 0x1c4c0fe86ad0136 0x7f6220817d0152)) (q (w 0xa3601084d1099e 0xa340bec78702f9 0x1c3a146c4d1099e 0x2e8a1f0c781096e) (w 0x1ec163820b051a 0x1d7a105c81b013e 0x132c2618777143e 0x131426481fc851b))) (q (q (w 0x1314264817d0042 0x82c146844108b6 0x5f604f807b1036 0x1ec40fec5a501b1) (w 0xce4302864f0ede 0x1792105c62717f6 0x1594291428d8c76 0x1fbc5c287f6858f)) (q (w 0x1b0606a89f887ff 0x75a146c28b051a 0x2f6c3328023003a 0x1ddc35f876e8d8f) (w 0x5744c946db8eda 0x1f863f287a30dbb 0x14c0ae812306cd 0xabc2f689ea8247)))) (q (q (q (w 0x1e5c59c8305065a 0x48a3f9c0530fb6 0xfc1d44123860a 0x196406b819f08e2) (w 0x12dc38648178d0e 0x16b240ec09f0ed6 0x76c10782f102ce 0xa240cc8a6f0d3a)) (q (w 0x74c34285e50752 0x1c4c33286550cc2 0x16b631380210702 0x1b0438f831717b9) (w 0xe8c31384b70b5a 0x16b61de84411322 0x1f74414ca5f1061 0x11ac4c883ff0b5a))) (q (q (w 0xf3c1c084c30882 0x193a1ffc0530936 0x14e42d285e1114a 0x11c22d6c1a101b2) (w 0x1c4c22083ff17f2 0xffe010809f00f6 0x26c35683831635 0xffc26986c3102e)) (q (w 0x27c03d87130882 0x20a437343ff8042 0x1294008800d0026 0x412414c0530966) (w 0x20c624a86fd0292 0x12cc25288291415 0x2f8c02d80631062 0x101c23880d901a6))))) (q (q (q (q (w 0x18441ff83fb0806 0x130c220846908ae 0x1ec0be881b0152 0xffe220845b103a) (w 0x1b5433d825d0d29 0x6642bf85af17be 0xb0c40a8289033e 0x101e18f8713057e)) (q (w 0xbcc341814106ad 0x5942f2862103fe 0x97c15c86ad02e6 0x19ec0eb825904ba) (w 0x101c5fc8019003e 0x134418f86c1191a 0x59640d87130882 0xffa0b9c5650a4d))) (q (q (w 0x1ec04f817d02ca 0x7fe091879a82cb 0x1f843f982f10d7e 0x66434c820f0db6) (w 0x17941d48289032e 0x196c32a81d30d0a 0x126c1d183bd0cca 0x205c36184d3079e)) (q (w 0xbc626187130882 0x1a321e7c7e10eed 0x130c17886c1062e 0x264405483cf0042) (w 0x1d82178c44108d6 0x181450e43ff8f3e 0x20c41ff81ff080f 0xae41d4805b00c6)))) (q (q (q (w 0x1a14269849b0bca 0x199432a86c303a6 0x34c04c80d7102e 0x115c17884710b5a) (w 0x130c389844108d2 0x7fe05483cf0042 0x281a105c20b0ec1 0x82c25284b30246)) (q (w 0x2f8c02d80631062 0xfec201847101a6 0x11a422b83cf03fe 0x48e05484c30882) (w 0x208c0ffc513058d 0xcb2105c76d0ede 0x14c10642b980a6 0xb1e0298826841b))) (q (q (w 0x231a178c053119d 0x14c186432d80a6 0xbde02982f6861b 0x25ca1e7c0531299) (w 0x14c43d43ff80a6 0x134e029887e8937 0x271a0a8c05302a1 0x14c45c45af80a6)) (q (w 0x1b0e029892a8d1b 0x1eba36dc053137d 0x14c006479f80a6 0x1ebe02989e2801b) (w 0x4a008c0530021 0x14c396401380a6 0x1f860298a8e8e5b 0x2b7a3f9c0531505))))))) (q (q (q (q (q (q (w 0x14c550481780a6 0xbd602982f4903b 0x2702413c0531549 0x14c1fc482980a6) (w 0x20c6029884e87f3 0x2d5a422c0531809 0x14c618484d80a6 0x21c60298902909f)) (q (w 0x1e72029c0530e51 0x1ad236ec7df0dba 0x161414681630706 0x1c4c220820b0dba) (w 0x134426783810152 0x58e308881b0246 0x1844220812308b5 0x27c0be881b02ca))) (q (q (w 0x1b74181412380f6 0x8404c86650152 0x11c406b820b0e26 0x11045d1838102c6) (w 0x59404f817d1036 0x1ec09184d1099e 0x58e3128bde8247 0x48c0d08bdb130e)) (q (w 0x5f4389809f1036 0x59614486aa8247 0x48c26284c91889 0xa36389802100f6) (w 0xa3406b858508e1 0x13140be87130882 0xf3a146c07b0246 0x1fa43fd879d0296)))) (q (q (q (w 0x1ec09184cb051a 0x1ddc0f5876e879f 0x188c3f541eb8ec2 0x11c435683830eb2) (w 0xf3c06a809b0d82 0x1c4c04f844103d6 0x1314265817d0986 0xc0a0f5c07b0246)) (q (w 0x1ec09184c50992 0x68438989870d8e 0xe8406c43cf82fa 0x5f40f583cf0afe) (w 0x110422e844108b6 0xc641c187ea83d7 0xf3e04d86c108e2 0x1c4c220828d01aa))) (q (q (w 0x48c26284cb02fa 0x1fc20f5c1eb00f6 0x116a146c7fb080e 0x132c146844103d6) (w 0x117403d84c30246 0x1c4c0b1407b8882 0x6845ed898708ba 0x27c220817d00f6)) (q (w 0x27e498878c80f7 0x11c2091c0df0ce9 0x75a0b1c0d70746 0x34398417d9622) (w 0xa3618e869c83d7 0x1ee22088c100f5 0x1b921d1c38714ad 0x40a203c00d0026))))) (q (q (q (q (w 0x1e44498462382c2 0x16fc4594675851e 0x4c00886e68d57 0xa0c5e846c7801a) (w 0x206a394cbbd0dbb 0x15cc57847598152 0x440f547eb830a 0x9bc15c41eb8026)) (q (w 0x243a137c36706da 0x148a43ac5730302 0xbdc50685c70b92 0x51c32785e90b76) (w 0x5541c084c30672 0x6045c141478e16 0x2ef418145c78ae6 0x1b40fa43038dba))) (q (q (w 0x2bcc09b45c9872e 0x3941a28835168e 0x20c241ac60912a2 0x9be433826f05f2) (w 0x209e182882710c9 0x21de00680130d95 0x116a43dc83106d5 0x1ec2208753028e)) (q (w 0x1b820a3c8c91662 0xad414980e30306 0xc143ac82af178e 0x1d74308846908ae) (w 0x21fe0a584f900f6 0x280404f880d1781 0x116c181814b0f1a 0x110405487270616)))) (q (q (q (w 0x132403d875d0e26 0x117443f8777098a 0x27e0a383490882 0x2c820a3cab90d85) (w 0xd263468303868e 0x297c0a385ed055e 0x21fe3d1880d8c4e 0x1de436e8bbd05a9)) (q (w 0x1d843888143106a 0x1e3c22080a910fe 0x206c3d1807b0e8e 0x20d61a3820c85ab) (w 0x130c26484c505a9 0x2cf436142d5813e 0xad42f6817f0d87 0x2f1409b487f855e))) (q (q (w 0x202a041c0e30106 0x1ca204fc09f05aa 0x1cc01b42d58882 0x1ce2b48b6a806f) (w 0xa8c60c821106a9 0xc7429881aa8e53 0x14c623582bf0582 0x1a7617682ef0d39)) (q (w 0xeda405c9d10eb9 0x14aa452c82b1712 0x7da457c5730b2a 0x1b0423885310632) (w 0x2bc5fc80050136 0x2dd438541f78e26 0x232403d87530eba 0xe043f587828a63)))))) (q (q (q (q (q (w 0xa745fc83ce9173 0x206c22d80210e26 0x2fe423885850882 0x116c0108713053a) (w 0x14c445c881b0882 0x206c054845b1192 0xf3e04f8441098a 0x130c3dd80a91019)) (q (w 0x116c220845d0a2a 0xd1c4f545318882 0x22e6158868d0bda 0x94a463c185164a) (w 0xd1c3274253868e 0x189c1a4898e919f 0x130c03d875d0ea6 0x18144c887e68693))) (q (q (w 0xd1c129895b01a6 0x1f6c43f868d029a 0x1fba129c627118e 0x11041a482530fd6) (w 0x116c1c080a90986 0x11041e7853108ba 0x6bc1a08bc084a7 0x2a4157868d1016)) (q (w 0x94c147807b1036 0x12b4355840684a7 0x56c3c28605097e 0x130c1c680070072) (w 0x51a003c70f098a 0x15cc2e385230bd2 0x1d7c00387830b2a 0x1174261807b0e8a)))) (q (q (q (w 0x189c220845b0702 0x1a3c16a81f6800f 0x30fc35a83d10cda 0xe0c26284c90882) (w 0x116c010871300f6 0x1c220845d028f 0xf84003c09f04a6 0x1c46487f882b7)) (q (w 0xb562b9852283ef 0x145418388230bd2 0x116c1c0807b0e86 0x7dc003844104a6) (w 0x50c0a6871a84a7 0xd2625b870a860f 0x14c603d83cf8ea2 0x263c45782eb1049))) (q (q (w 0x7dc12982830a62 0xe04313800702b6 0x1e32003c44108b6 0x110404f845d028e) (w 0x1c3938209000e 0x50c0a486ea800f 0x12fc2568c24813f 0x1a0a3c71b0b72)) (q (w 0x2f1a0adc4c3143e 0x82427c80e50286 0x56c22e80a90e4e 0x11042348457000e) (w 0x50c38540078c22 0x1ce0c2807282b7 0x1ec20fbc38111c2 0x21b2129c39b1776))))) (q (q (q (q (w 0x2fc374453181d2 0x9cc106466d8166 0x266c38f46ab84d2 0xd0419d820c8ff3) (w 0x20960348c509017 0x2012436c185115d 0x12b450348c781a6 0x23b60a18c6e91cf)) (q (w 0x13d450348f38e22 0x4400a490389da 0x191a488c00d0026 0x7dc4da4647800e) (w 0x289c1ac41f788da 0xe043f588fe86b3 0x2f1c412866c922f 0x2096308846908ae))) (q (q (w 0x2092495c2ef1875 0x2014069871b060e 0x191c003807b0ea2 0x16cc13985ce904b) (w 0x12dc41249318ada 0x139c1d087f89277 0x1104236893b0c4e 0x21da003c825000e)) (q (w 0x4420347f98022 0x17dc2b687ac880f 0x191c1044825971a 0x1c2a003c0070e4e) (w 0x2014069810702aa 0x115c27c84cb092a 0x2b4c03d861108d2 0x3044c9420980f6)))) (q (q (q (w 0x8243a8815d0e16 0x1c03d87470e86 0x191e0db8bae8413 0x21de182814b07fd) (w 0x1b7a49dc06916b9 0xad415781830526 0x53449d81e3127b 0x253600384cb0f2e)) (q (w 0x21dc4a680c10e21 0x20c40a8494d8412 0x1d84428830905f2 0x132c4a6876b1102) (w 0x7b20a8c209000e 0x2d7a418c1b100d2 0x255e104894d8296 0x115c40280d311e5))) (q (q (w 0x5440a6861108d2 0x231c08148f392ae 0x23cc0f1893d00d2 0x231e104815112ae) (w 0x2a422081f708bd 0x5441048957118e 0x1d840aa870c82a3 0x7b446d81f283ef)) (q (w 0x208c2b985ce918f 0xc2c42848db8eda 0x8240fb87610e1a 0x8ec0d5415182a2) (w 0x2f4406a865a8413 0xabc17882810e8a 0xa3c5b8874491e7 0xc44385493d8502)))))))) (q (q (q (q (q (q (q (w 0x1ec003893d055e 0x1d244eb88f2927b 0x33c3a248f381a6 0x1ae4479868d136e) (w 0xf141c1838907a2 0x34c235810300b6 0x130c3a48441127a 0x1d440a684d1099e)) (q (w 0x2b4c03d80070996 0x1a4c53640cf80f6 0x8ec02281ab8356 0x11c440a82c30a66) (w 0x1c18f84d10882 0x641e2469380f6 0x311240ac38908be 0x33c0a848f38712))) (q (q (w 0xbc43068958819f 0x8ec0d5493d8e8a 0x191463884050a66 0x11b4021807b063e) (w 0x6ae00388050882 0x34c0d587591279 0x1104067880508da 0x1c72067c15100f6)) (q (w 0x8441ae475990fa 0x245c3f5875890fb 0x116c1c080cf070e 0x202c5e047598882) (w 0x24040bf880a922f 0x2d4366868d0a62 0x394434886d018a 0x14c443688fe8a63)))) (q (q (q (w 0x2a422f8381070e 0x33e06787590882 0x23cc40a8bf908bd 0x1c18f86c10882) (w 0x1a4c23580d702a2 0x134438980cf08d7 0x14c60038151099e 0x33a0e9c1d30d89)) (q (w 0x33e0a885310356 0x2894411850d05a9 0x16145c684710ede 0x1cc404b829711e6) (w 0x2a4081895100da 0x134426787630882 0x5341c388fb0702 0x1d7c07284cb0ed6))) (q (q (w 0x33c03d8743000e 0x190a16ac81b1746 0xb1428d83170bb2 0x30f40db876d003e) (w 0x1d0c3b187b104a6 0x10c06980cf0ebe 0x2014220845f08da 0x14c603d800705aa)) (q (w 0x1104236825311f5 0x14c403d87430ebe 0x11aa129c0cf05aa 0x94c0d584cf09a2) (w 0x1c0a880cf0ec6 0x5460a583f8819f 0x6ae05483070205 0x94e40588f50419))))) (q (q (q (q (w 0x171c45781df122d 0x6ac1c084b70e3a 0x132c1c380e51036 0x2f1a0efc0071746) (w 0x39440d80a9060e 0x1844234845703be 0x132c1f080070996 0x1ec26583cf000e)) (q (w 0x5541fc41df800e 0x8321e7c71f05ab 0x5741fc43e18452 0x33c391845c88d7) (w 0x2014220846d0086 0x82432241df83be 0x19940e94209918a 0x74e1c4838711e6))) (q (q (w 0x1c26784d111e5 0x2ac38986dd08b6 0x33c0ef844108ba 0x14c43a0882c8a63) (w 0x1b74141845b08ba 0x33c00387130882 0x20741b4400783be 0x1fc418b8646819f)) (q (w 0x15fc2c18a890c82 0x14dc3f841df8b02 0x16042bf8197036e 0x1fa41c385168a63) (w 0x15f454487f11776 0x1c3ab85810afe 0x1cc3f4457d80f6 0x15fc54487f1070e)))) (q (q (q (w 0x1ec00387570b02 0x2a45b040738702 0x1cc52b845f0fd2 0x16042c185e50502) (w 0x1dc4220807b0eae 0x25141eb4073800e 0x15fc0ef8a890afa 0xa0c3c385310502)) (q (w 0x160422085830bca 0x1c03d875700e6 0x1ce0728b90800f 0x41a03dc0e505e1) (w 0x2dba0efc1570926 0x14c63ba83d78926 0x7ca2bec68d055d 0x230c3b5458598aa))) (q (q (w 0x1a4e2b789348c8f 0xba2360c5b70a89 0x174a174c20d11d2 0x1a3431982690b7a) (w 0x1d0627687a68d8b 0x14923acc57303e9 0x26023d8c5950ae6 0x61439288158622)) (q (w 0x4da416c0070fda 0x243c106486d848a 0x20b6464882c9187 0x1a345d689971185) (w 0x230e0f881f50486 0x2ee245cc8b90569 0x17f44f948f58aee 0x30418682b4921f)))))) (q (q (q (q (q (w 0xac42f689f2922f 0x40447a868c927b 0x27cc49385770c36 0x27cc41648f5927a) (w 0x59c610871e924f 0x275c188882d0bfe 0x23d641688f5124e 0x23d647a80a909ed)) (q (w 0xf5c493c8a70fb5 0xe842fe87ef0882 0x23d44f985ff0fce 0x61446148f5905a) (w 0x1a41bf85a09187 0x6142a588c300da 0x20b422b88f50aea 0x20b618889848b43))) (q (q (w 0x149c29280331551 0x17a42f682b111eb 0xa440bf820c927b 0xc344a2c2af056a) (w 0x1c2d0853092af 0x2c14349876e8a63 0x1dac00387750996 0x1dda298c5a10a62)) (q (w 0x1c3ba8531121e 0xc2c3b045318b42 0x58c47945a18e1a 0x25662f487b082c7) (w 0xcb24adc187072d 0x1344236495d967a 0xf5c3c043a7874e 0x1b124b9ca0f12bf)))) (q (q (q (w 0x1a41bf46c5885e 0x15cc46187b100da 0x1ec2461c1850a96 0x30441649818a26) (w 0x1d0627a8740905b 0x16ec0f982490c9d 0x21fc17e868d0d56 0x1aac2dd88da90ff)) (q (w 0x7aa4c3c2ff065a 0x2dc24dac4a50966 0x1aac2c249b78506 0x209414a88110826) (w 0x151a412c1b7171a 0x8c4f349bf8b4a 0x271e4b1837a9383 0x71a4e7c14317ed))) (q (q (w 0x65c16041c78486 0x2776265880093a3 0x117a4f1c341059d 0x15d430a49e991e6) (w 0x57459d810a8aeb 0x34c1d083870926 0x69c60749c5938a 0x26fe1cd89be93f3)) (q (w 0x281603788b10e09 0xa9415382ef02f5 0x9c4133820c941b 0xf441d3820884cf) (w 0x221c29881c90882 0x19a2104cba3071a 0x12cc3d3438d8d0e 0x12dc39243a7894a))))) (q (q (q (q (w 0x2ef418f82088d0f 0x2ac05686610d22 0xc6414642098a62 0xbe4163887a851b) (w 0x21ee0a588510612 0xbfc19686ab16f1 0x2f4355840c85ff 0xbfe2b9859505fe)) (q (w 0x103625f84ad0f4e 0x1c39288c90fda 0x290640782ce944f 0x10f2522c6c10419) (w 0x124c3ee443d842e 0x2e8a525c6930c36 0x1c4c055844102c6 0x283c4af84cf09a2))) (q (q (w 0x58e51385310996 0x29a4afc4930a15 0x44c4f985eb0bda 0x1a424986e90e36) (w 0xc1c0d5810700da 0x289c40280d30152 0x27543c24a4f82c6 0x296e3498b050aee)) (q (w 0x29ae25f83970a45 0x15d42ca89cf0bd2 0x2c0c3f38c070e3e 0x2f5406980d70412) (w 0x289c22b869314b6 0x58e52781630e26 0x35c06a871313d1 0x110426884cf136e)))) (q (q (q (w 0x292a104c1630a62 0x25cc1048b050aee 0x132c52d4209944e 0x15d2268c209144e) (w 0x59c34987e712b2 0x134427b8b0310aa 0x82451381630a62 0x13b427a840682c7)) (q (w 0x134661189f28413 0xbfc25684bf1415 0x58c39388c90fde 0x1c720b1ca27121e) (w 0x239a17fc799165e 0x21ec3d144f7897e 0xbfa298c5750bfa 0x14c658185311192))) (q (q (w 0x14c4473c87b0f35 0xb1c1b345318d26 0x21ec1eb8796921f 0x5b43d945318a62) (w 0x40c12b83288f67 0x251c4e28ace92b3 0xb6423649738ea2 0xe84581897305b3)) (q (w 0x1c7a4b9c5310882 0x26e42ff89c5896e 0x292e57e87dc93d3 0x74c22d49e993d2) (w 0xa0c2208c3503a7 0x1c4c06b80ab0996 0x27a4265881b100a 0xe8416c497392e6))))))) (q (q (q (q (q (q (w 0x159c464879885b3 0x1d1c16c879b126a 0xb66298844112e6 0x185449a86030f09) (w 0x24d42b58784926b 0x25cc2b583ce92e7 0x269a1e7c2d9126a 0x15c43f349358856)) (q (w 0x2c0c1e749738ad6 0x32144b88946934f 0x1f6a4a3c7450f02 0x1d4430a8c850ae2) (w 0x269c4a383010c06 0xf3e16c8531079e 0x1854581856b0f35 0x1de418086030f2e))) (q (q (w 0x146216cc2d9079e 0x1fba1e7c50f02de 0x22524a3c8c91296 0x25c638e85cb8b96) (w 0x269e0aa82b906cd 0xae44f4c49f13d5 0x25c459c89a70982 0x26e430a883d1266)) (q (w 0xc2c4a5871c92e3 0x115c4a388c912e2 0x18d4111890e928f 0x1c9c185889502aa) (w 0x243e4a385e70bfa 0x24cc260849f15fd 0x205a4a3c627107a 0x172c4a349718572)))) (q (q (q (w 0x172e4dc8615107a 0x172c4a3c30912e1 0xb6448745cb88ae 0x16e427a88b2921f) (w 0x1c4427b89718bfa 0x192c20b89ea934f 0x269c3d144178c4e 0x261216cc2d9121e)) (q (w 0x25cc3b7890f870e 0xe8432349858ad6 0x269e0a587ae8c8f 0x26e430a89850c8e) (w 0xabc28f8676949f 0x252c527451f856a 0x243c28f87ee8cef 0x147e30a86770eee))) (q (q (w 0x1ddc323856b0edd 0x26e428f83050cef 0x23243b6451f8c2a 0x296e0698b42949f) (w 0x18d452785151045 0x275e28f85e713ae 0x11043238a5b1321 0x14544118bb48c8f)) (q (w 0x191c3b74a5b8ae2 0x17fc4eb83050eee 0x1ebc33b451f8a3e 0x26e407f86151296) (w 0x27b452746478c2e 0x19de32385e7131e 0xc241828a5b12e9 0x2a432385e90cee))))) (q (q (q (q (w 0x147e16c85310a3e 0x147e28f85fd0b95 0xe8431381fd0c95 0x147c4c487608a63) (w 0xdc447942d985b2 0x147e199881686e3 0x20f41b382230571 0x88e1858155112a)) (q (w 0xc2c0aa83dd06cd 0x132c2bf85830e42 0x1c821eec2d90f3a 0x1fec16c879d0446) (w 0x1f7a111c2d907ba 0x88e16c82231372 0xc142f6893f055d 0x180c3c38b270ee2))) (q (q (w 0x88c22085830b02 0xae2111c2d90f3a 0x2d5411142b98b3a 0x158443d875485b3) (w 0xc240ca43dd8bfe 0x88c2a983dc8b03 0x27bc3f343dd85b2 0x17fc2f4854f08ae)) (q (w 0x153c4f787528b97 0x191c4f782fe8c8f 0x153c22b85cb0ab6 0xf7416c85e90446) (w 0xf76112819085ff 0x154c3cc854f13dd 0x1e6c2f4822308ae 0x88e16c82ff0bfe)))) (q (q (q (w 0x265216cc3f1072d 0xbfe28985950aca 0xffa2e5c0d708dd 0x88c392830b02aa) (w 0x173a33bc0070c8f 0x20a42d98be50572 0x205e17f87ec8573 0x115c43d875b0ac2)) (q (w 0x88c3fa86770446 0x24fe18482c691e7 0x26022e0c5c10a89 0xbfc3a94975830a) (w 0x158c2ae887b0e7a 0x10242c2498188ae 0x16bc2db85d5109e 0xbe4184887104f2))) (q (q (w 0x23cc4c086768b0b 0x30b41f685d68cef 0x156c642484f8b2a 0x191c2ab800691e7) (w 0x9344e446478cee 0x19de14786090666 0x20724c0c4e51655 0x16d45034989817a)) (q (w 0xfc44c785cf0c52 0x2ed42918225043a 0x1e6c2ca85130a4a 0x7242af85590f32) (w 0x61c16c43f18a9e 0x165428987b10a46 0x15742ab87990f36 0x1c1f887470a9e)))))) (q (q (q (q (q (w 0x191c22b82230f42 0xb662ce8930830f 0x181410688710b81 0x17062ae800687e3) (w 0x18a611186470f42 0x144c498c5570f35 0x158c3a381850a4a 0x153c31487990b2a)) (q (w 0x88c32387a1000e 0x158c0034187830e 0x16cc2da8a0a8447 0x191e19f820c8c53) (w 0x20f45f284810b3a 0x167410f85ce932b 0x254e13689529373 0xf3a4e4c60d1829))) (q (q (w 0x155451443cf8aaa 0x27b618f8c6693af 0xcb418985bb0441 0x17162e282208627) (w 0x263c5da82250a49 0x15c42ca85e70bd2 0x2ae41964a299296 0x296e2ca8627107a)) (q (w 0x8765da821d0a49 0x1712536c197137d 0x32143fb45c58b3a 0x171441e4a838fde) (w 0x1c72544c9d50b8b 0x2a241898a8f9192 0x27542b5854f1506 0x23044ee89729513)))) (q (q (q (w 0x293c4ea8a890882 0x23044ca87ee93bb 0xcfc41a49958882 0x17f42ad8531106b) (w 0x23243f787830fce 0x158454145318b3a 0x2654298883d0fde 0x1fbc4ae871c8a63)) (q (w 0x26562b08c9092bb 0x26543f785fd12b9 0x74a298c53105d6 0x14b42568a4d07f6) (w 0x132c14185cb0fd2 0x35438e84bf0882 0x1e0c5a987e717aa 0x61c29887131192))) (q (q (w 0x83206ac9dd149e 0xc043ed41d394e6 0x319c52545319192 0x12dc54745cb863e) (w 0x26562fe8ab092bb 0x1fbc18f8c6712e5 0x25ce0c387db132a 0x25cc3098c670fcd)) (q (w 0x26543f7831f0926 0x14c446487830fb6 0x1daa298c0d5030e 0x124c30949738602) (w 0x26ec3b7456b8ad6 0x1dac4b9875f0ad6 0x35606a85310eda 0x14c63c68a5b0e1d))))) (q (q (q (q (w 0x3522b5c80b026d 0x28a43a940d59452 0x213a06ac0d51192 0x874112803516a2) (w 0x144c5da85230a4a 0x1ffa10ec5950aca 0x1654220883d114e 0xe843f188c90fda)) (q (w 0x49408346138fea 0x11c439280d30286 0x8743fa83a10c26 0x125446487ed0882) (w 0x1a1c23480d508ae 0x159458040d581aa 0x8762128500824b 0x1a72212c0e50215))) (q (q (w 0x1ecc15144718cc2 0x213e27686c68c27 0x278a4b9c2dd0629 0x54c0814995837a) (w 0x2656306899493bb 0x2ea24f1c05f03b1 0x13a458e4a4b8186 0x25062438940949f)) (q (w 0x1cea4d6c28f1359 0x1834539473b8aaa 0xdd61ba88b494b7 0x1b4a396c4f30e59) (w 0x1c4c5ef46d3842a 0x29ce2ac8c68916b 0xba2541c60b1555 0x13845f642e9861a)))) (q (q (q (w 0x3e00780829513 0x29ea041c57113dd 0xc8c52c49ef834a 0x20962b6882494b3) (w 0x218247eca1b11f9 0x154c54548618622 0x2a262448a8894f7 0x261a007c3db001d)) (q (w 0xc444c549878622 0x252c2f480829317 0x2a2e19f87e08107 0x2ae434689610fc1) (w 0x2a3e2fe8b130c4e 0xd1e31383471515 0x26144878b530fb5 0x3044c586150a9e))) (q (q (w 0x20c14e81870622 0x6143d8461588ae 0x58c2a984d0921f 0x13463f781870ff6) (w 0x29724c2c31718cd 0x104c4aa4a5d865a 0x104e60b8bbb104a 0x94a412c5110e49)) (q (w 0x2f92129c80b1356 0x120631384811516 0xab441e896107c1 0x936147824d0db6) (w 0x206c054807b01a9 0x20b439343e18c06 0x1fdc3dd87ef0ab6 0x1d7422b8afd0106))))))))) (q (q (q (q (q (q (q (q (w 0x156c416870e92ab 0x20b63c2878311fe 0x20b430a8b530e3d 0x115c0418afd030e) (w 0x20b45828754905b 0x20b64aa8afd0996 0x1f943c086150e35 0x3541f0882d0ea2)) (q (w 0xf8446487ec87c3 0x15942898a6a8c2b 0x115c2ca8b530fea 0xa743c480170e4a) (w 0x1e2c402881b01ae 0x18540c388250996 0x1d6c3f187ff01aa 0x2a3c06a43e187c2))) (q (q (w 0x1d04467461587c2 0x12fc54085b905d2 0x18541f080d514be 0x412174c6150e4a) (w 0x24dc30b43e180d6 0xba440d80a90926 0x35622b808301aa 0xba230ac86d1195)) (q (w 0x134206ac0d50d0e 0x1fa2174c4570106 0x15d42a781631192 0x61c17485fd17d2) (w 0x24a437342e981aa 0x50c0698bf71276 0x2a43ee871f17aa 0x249a268c5ed0bd6)))) (q (q (q (w 0x115c1d088c90106 0x2d540b145758882 0x1a4c2ba87f109a2 0xba40c380d51036) (w 0x25120b1c0d507ae 0x281408242e98d1a 0x13462658bd501a6 0x1fd44cd84bf0e81)) (q (w 0x189c20687ed0aa6 0x2a40a184d10ffe 0x1f8c06a8a27030e 0x1c9422b8469092a) (w 0x58c34381631036 0x297c2698be481ab 0x158c2ae875282c7 0x31c45368644881b))) (q (q (w 0xe5a268c4cb114e 0xc7c268457587d6 0x35420680068d0f 0x20161c0845a8d27) (w 0x20962ca851311a1 0x20b62f485f70591 0x144c09282251769 0x1a4c412873c844b)) (q (w 0x354003854f0882 0x2f9416c84d28d27 0x2096439800685b3 0x13b4355859f07e1) (w 0x16cc4cd833f1762 0x153c412862717ca 0xfc634980d5000e 0x1aac106859d0f69))))) (q (q (q (q (w 0x20945f28b3d067e 0xfc42f4869301aa 0x1fbc2a887f687e3 0x21b62ab87e6904b) (w 0x1c1f888cf9192 0x210c3ee48d181aa 0xb3c18b86449087 0x15242a385f70b4a)) (q (w 0x229c237839b01a6 0x1f6c493c4cb0c1a 0x153c22081b70b82 0x1a1c3c14937800e) (w 0x153c22085c10fb6 0x23443498937000e 0x25742e0c0d5030e 0x1a1e06a8007119e))) (q (q (w 0x233e29183811745 0x1c2a785130b2a 0x1ed2468c68701aa 0x165409286bf03ba) (w 0x1c2a788ce83bb 0x20b23dac0d50b2a 0x20142e3482d81ca 0x11043da882d1016)) (q (w 0x11c23dac6870d26 0x2b1415180ab015a 0x1e3414188550dba 0x1c4c22087fb0fee) (w 0xbac45e8530900b 0x59c2f48805107a 0x2e8c1c088af0a46 0x165434980070a9e)))) (q (q (q (w 0x3540c388d10d0e 0x23bc2eb45318f6a 0x1c322ebc35d04ae 0x14c43bb883d130e) (w 0x1a4c34385950a2a 0x1c8c1dd845e8a63 0x132c453846f0086 0xeee06a80070882)) (q (w 0xadc1dd85570fb9 0x302a391c0d5000e 0x2354322852f0476 0xeec4558043063e) (w 0x1c22084cb114e 0x61c38986930392 0x11c439443bb81aa 0x235414186dd034a))) (q (q (w 0x1f743ef8781063e 0x2ac05687230776 0x72422087131036 0x234434385150d26) (w 0x1dba1ddc1870a62 0x1c46885318aae 0x27121ddc3bb01aa 0x155c3c246dd8aae)) (q (w 0x35436e80068e47 0x255a1ddc3bb11a2 0x1bc43f46dd8182 0x13f409e84c30e6a) (w 0x16ec2ea841f0a06 0x117405482e904d2 0x11041f888251086 0x3540c380070a9e)))))) (q (q (q (q (q (w 0x1f6a174c3bb0d26 0x154438e43f18aba 0x35400385110e3e 0x1c7a394c5c10776) (w 0x34c453852f11da 0x303418f8bd518e2 0x170442184cb0e52 0x110422b846905d2)) (q (w 0x3540c380070c22 0xeec34988c30776 0x61e2ae886c81ab 0x44009800d06fd) (w 0x17bc4c786c505d3 0x6143d884a50966 0x1a4c1dd80d50d0e 0xeee227892881ab))) (q (q (w 0x110625484b90ff1 0x4da227c25914e1 0x8a40ca452f8102 0x8320cac1ef185e) (w 0x12e44884229848a 0x170625e82458952 0x16942a388110cad 0x176c19b863f062e)) (q (w 0x151e30684cb124e 0x195e25884b70e2d 0x1a1e1bf837b0f59 0x2eba142c2850549) (w 0x169418b854d0bee 0x11cc41d83370736 0xaa22a6c60d08de 0x2072349c2ef10fa)))) (q (q (q (w 0xcdc26846c585f2 0x97c0ed44d18996 0x4400983788e53 0x151a1c8c3950722) (w 0x10145294547836e 0x1cd6239883b0f6e 0x20ec237823f066d 0x5a4066446f8e6a)) (q (w 0xc6c53740cd82de 0x33239ac35d06ae 0x7aa066c7130506 0x13b427a87ad8972) (w 0x1eb23d8c6271336 0x1cac23747ad8952 0x11be38984cf088e 0x1c4c32a866b0161))) (q (q (w 0x133e2248c528163 0x19140cb89bf114d 0xc7c265889f066e 0xc940cc88c48e57) (w 0x19144be846c8f6b 0x1f404747b7866e 0x35e06b8a08900b 0x11bc61b81e9184d)) (q (w 0x178c1438021070a 0x5bc09c874b0552 0x1c6a237c5630e26 0x1654092481b897a) (w 0x20b6258881a904b 0x1efc41dc0d50cad 0x1efa421c0d5105a 0xa0c09c486d8cae))))) (q (q (q (q (w 0x147e304851e90fb 0x186a43fc1c50589 0x1cdc4b345218a42 0xa0c58f48af81b2) (w 0xce459a8440919f 0x23b62548a4c91a3 0x23be25c8627131e 0x15640d083a1115d)) (q (w 0x12a436348af8672 0x12e443d88d1115e 0x281a457c339166a 0x244625c8b350952) (w 0x174c1c0841f11b9 0x225c0548467043e 0x204c4dc82eb0a9e 0x281c2ce85b9107a))) (q (q (w 0x244419f84a9041a 0x22bc3cd89030606 0x182410448af8972 0xce42d780530606) (w 0x12a428f840680a7 0x22bc19c8b350972 0x1de41a289108a3f 0x240a28fc8af0a3e)) (q (w 0x189c4cd87730972 0x159411248af8a3e 0x3c62642258b2a 0x179c2f7840b0812) (w 0xcd42ce86350ba6 0x5440a58369058e 0x16540ca48dd8b6a 0x21c62b688710b9e)))) (q (q (q (w 0x130c27683650d8d 0x2cd42d780530606 0x275c36340538672 0x23bc254858d02de) (w 0x12e439e8053107a 0x14e4688339166a 0x156c1b2492790f6 0x5bc2b081da9253)) (q (w 0x8342768302926f 0xc1418482f903d6 0x1b9249dc339166a 0x209c46889bb0cee) (w 0x1b1c0f58013001a 0x24ec47784a90022 0xce425c8773166a 0x21944dd875c8cef))) (q (q (w 0xab2413c777060a 0x155c4b342ad82fe 0x6841db8b7f0342 0x1f842f982ad0eba) (w 0xc5c163832b066a 0xab63bb8305104e 0x1c1c195c42b192d 0x11942944335829e)) (q (w 0xcd4163818b08cb 0x17bc2f9890f0eba 0x1fbc2ca898f0742 0x1ddc1828557055a) (w 0xcd628a89a6855b 0x173c25484b90c51 0x1fbc2ca85651312 0xc1415687f7066a))))))) (q (q (q (q (q (q (w 0xab633b8777129a 0xcd64a789890325 0x281c413c33f1669 0x3244c948658fc2) (w 0x278419a48d18296 0x253451b828f14ee 0x87c2e94335860a 0x912477c40b0b3a)) (q (w 0xa6a487c4bd166a 0x17ec487833f068a 0x441bf85fd06fa 0x25c40098627001a) (w 0xdaa14dc4b90952 0xc2417c881d058e 0x186c2f3814b15b6 0x4e217cc4911716))) (q (q (w 0xcfe14183cf12de 0x7bc61785810c69 0x118c2914195832a 0x12445b743cf8b2a) (w 0xb042f189908b03 0x124429045fd8342 0x88447788b28a43 0x266a477c5b90c12)) (q (w 0x13d418144d989b2 0x12a425c8c24921f 0x1a3e34786d69277 0x1c241c2898d1431) (w 0x15740b7873b0272 0x179c0ca46d78a1e 0x6562bb827913e6 0x14a23bc1a108ed)))) (q (q (q (w 0x28ac42e40538ee6 0x29ec43788010476 0x178c04d80210cb6 0x20f417581390552) (w 0x20fc39d85190b1a 0x18dc591850f02de 0x14e02986768137 0x12f4220897316d9)) (q (w 0xa744dc86330b9a 0x2cd448786468e77 0x20f42ce84410c8f 0xcfc53d85a50e76) (w 0xc5c39b44418c4e 0x68463380d912ce 0x14c22087530742 0x14b439e86110af2))) (q (q (w 0xd145cf8a7a80a7 0x1cf404d874501b3 0x13b4526409b8a5a 0x26c3c18a1f09ea) (w 0x1c7a029c4b900a6 0x13d4122409b897a 0x189c04d899b097a 0x1c72029c0530883)) (q (w 0x12f43854737897a 0x193c1818a8a8e77 0x20fe4dd873a8ee7 0x1b1a427c4f5109d) (w 0xc0c25487e1104e 0x12e4313876f109e 0x1b1c24087b08d8f 0x23b23f0c83f0f63))))) (q (q (q (q (w 0x1f843b68347166a 0x3643af43478972 0x884104877281b3 0x29ea104ca5f0c4e) (w 0x12e406c82090b4a 0x14c3d88053068e 0x1e0c126876c81b3 0x14e029834701b2)) (q (w 0x202440082bb066d 0x1d7449280d992ce 0x288423b420988d2 0x8243a8422182de) (w 0x1c9a104c5510442 0x11d433d4221897a 0xb44267824d8162 0xa0c06b84cb0f6a))) (q (q (w 0x1ce409c8a210442 0x35439d855f02de 0xfe215dc8430506 0x169c36b415982b2) (w 0x200453d85e3088e 0x1d140a88746868f 0x7942658346888f 0x1e1223ac4471646)) (q (w 0xfa446e447782a2 0x12e427e84070856 0x54423782eb0952 0x5bc51084bd08ee) (w 0x79426584470abe 0x111e25e871087d3 0xaec421847507d2 0x312a15dc73700a6)))) (q (q (q (w 0x191445384050476 0xc7c46a8a3f066e 0x24ac11084cb1436 0x4da104c2830412) (w 0x282c40581310942 0x10cc13b808b0872 0x18c38380e50292 0x173c2e6825703b6)) (q (w 0x29ec38485a50b1a 0x15443ae878d02de 0x178c4958c1a8117 0x202440085a91486) (w 0x286c2a8886f14f6 0x132c1b98347147e 0x184429685790116 0x75411d885a8117))) (q (q (w 0xd3c1a988870c8a 0x13f427f83fb084e 0x12f41778a1b048a 0x132c51f8a1b08de) (w 0x1cec2af837302de 0x14c104808b0442 0x22e39b881b0576 0x1ddc15683350f19)) (q (w 0x23443a342098f46 0x2d643d742bb8e86 0x23741848024866b 0x10ac378827d0102) (w 0x12e427e81eb083e 0x1dbc25e814b0952 0x92184c4cb0ec2 0x111a1a3c20104da)))))) (q (q (q (q (q (w 0xaec4dd8309066a 0x22c02982090996 0x1d7c0a887608577 0x4ec0a489228613) (w 0x32419a87790cea 0x82426582bb0612 0x1e5a15dc0530116 0xaec045876b134e)) (q (w 0x8ec0e18c128577 0xcdc3228c710bb2 0x132c18f8841099e 0x157425e870b0e4e) (w 0x12f438641c38e26 0x3240a486748613 0x1404215870f0dd6 0x19d219ac4cb097a))) (q (q (w 0xcd409d870f0192 0x70c18484bd0442 0x14e029808b0576 0x206a045c0630e51) (w 0x1e6a029c73700a6 0x70e313899b124e 0x82610486770ec1 0x12a4481830310c9)) (q (w 0xa7433b84b90c4e 0x1c9c50f870e8577 0x12f4122872709ea 0x2cd44878a8a8607) (w 0x2a1c2d843358c4e 0x9121f4c6d50e5e 0x17a43264335866a 0x319c0b383171066)))) (q (q (q (w 0xbac14181c30546 0x147c2318595107a 0x70e26186271336 0x266c0e1892703cd) (w 0x1e6a0e1c4c30c4e 0x20cc2f4894706ca 0xbac14182a302ce 0x249c50388ef0ef2)) (q (w 0x70c112851f08c6 0x12e42548595107a 0x70e10484bd0e4e 0x28dc197818b0419) (w 0xc143c680bd1312 0xa7415d87a3055a 0x79c2b181c283cf 0x133c19186128387))) (q (q (w 0x1eca0f3c28301ae 0x79c15180d7147a 0x79e50d8283099e 0x82609d89a30b5d) (w 0x18fc2d289890ba5 0x1654104898f0c3a 0x8ac01242098996 0xb8409840258122)) (q (w 0x83452a863e8457 0xab64c780bd0c3a 0x107c25e82090e21 0x70c26584ff09fa) (w 0x2cd20e1c0530e76 0x91438f8303130a 0x89439d84bd0e4e 0x20f43934209853a))))) (q (q (q (q (w 0x82625e85950412 0xc544b980e50455 0x940f382770e1e 0xd1c156829d05d6) (w 0x1c2c1228a690102 0x13fc20f813b027a 0x824265837309fa 0x12e425e834b0b2a)) (q (w 0x1c9c19a870c83cf 0x92104c1e7097a 0x1a34042843304da 0x4f4386824514d2) (w 0x12e425e891d0276 0x62c1a3820c804b 0x29a423284330102 0x4ec09e870d048a))) (q (q (w 0x2f42f785f3123a 0x79c1048025131e 0x16540e184bd0972 0x9b4106402580a6) (w 0x96012881a80a7 0xc7c3c08123059d 0x78c2d04085862e 0x1ee064807a8247)) (q (w 0x40a0e1c06b15c5 0x286c3fd41e380ce 0x1fe03f834683cf 0x21ec012c4f90049) (w 0x89604089388413 0x107c21582450dd6 0x4ec01284bd09fa 0x3945a3422b89fe)))) (q (q (q (w 0x1dda156c70f0dd6 0x1fc215dc9d31662 0x892170c57f14f6 0x12f45348245013e) (w 0x94281841f0856 0x1a6c11d8ac8844b 0x9161708a7b10de 0x22bc4b984630b8d)) (q (w 0x1e8c25e8911107a 0x165414e84cb004a 0x263c17585d685c3 0x22e218ac5950c4e) (w 0x1d843d181850192 0xcd625e870e865f 0x1cdc1d086a90489 0x130c389899b0136))) (q (q (w 0x13ec26284c90996 0xd1e313822b044a 0x10b21b2cb310f35 0x1a8c05883738892) (w 0x249c170442d8742 0x19a41b9865885c3 0x14b4170437380ca 0xd92170c3470456)) (q (w 0xd1c01282e103ba 0x1941c68a0c85c3 0xf0c1e3801d085a 0x19614183a10d46) (w 0xd96313899b0135 0x354170813d00ca 0x13ec26180250392 0xd1c28a822b044a)))))))) (q (q (q (q (q (q (q (w 0xf1c00e837280cb 0x1c4c1d086a30786 0xcbc09e8365003b 0x7241a380650576) (w 0x13ec26584c3004a 0x132c110822b044a 0x132c18140658456 0x1e1a032c0650456)) (q (w 0x12a40084225943e 0xaee2ab80648457 0x774170c55d0f31 0x1e8a181c065004a) (w 0x8243cd8303123a 0xc540c342098576 0xc0e10480650a9e 0xd6c12b88830ba9))) (q (q (w 0x2f944cd83170986 0x1942a783030b66 0x21aa181c6270412 0x132c18f8501077e) (w 0x882197c7850fee 0x1942a782830e56 0xd1c48e878c868f 0xc0c1048065065e)) (q (w 0xc7c26843658576 0x1d7c3bb876f06e7 0x824032854f06ca 0x105a181c2bb0606) (w 0x120436343658bd2 0xdcc439438d853a 0xcbc4ba80650a9e 0xc0c0328025071a)))) (q (q (q (w 0x25aa104c2090576 0x19401282091186 0x239c01242098606 0x16141b642bb8576) (w 0x153c234844704f2 0x9403282090276 0x155c04d42098576 0x110443942bb80ca)) (q (w 0x153c4ed82830e56 0x1dda181c52d00ca 0xc0c0ee834706e6 0xcd4032854f004a) (w 0x1c720eec2bb0412 0x25d425e82098aba 0x19401282bb03ba 0xc0e2ab87f683bb))) (q (q (w 0x1942a7854710e5 0x940ee82bb05b2 0x9423482bb0826 0x96258881b03ba) (w 0x2c2032c32106a9 0xe5429441dd8132 0xbe43a342bb831e 0x1fd216cc0250eb6)) (q (w 0x943f6875b1376 0x1e6c4dd8798865f 0xcbe376832e868f 0x26ec3ed8b530fdd) (w 0xe36012880286e7 0xcbc1c68b950669 0xb6417c8346865f 0x1de216cc32f0af2))))) (q (q (q (q (w 0xb64248885f05f2 0x15e216cc32f0af2 0x14fa14dc32f0536 0x24943ae82f9863e) (w 0xd1e23487510eaa 0xb641a383730135 0x124442f83350536 0xa6e258832f0af2)) (q (w 0xa6e14d85210719 0xa6e14d8ae90719 0x190a16cc13d0dd5 0xbe2197c6210646) (w 0x167c10643478996 0x18b43178a5b0a86 0x16cc4148aad0bde 0x323c16243738666))) (q (q (w 0x275436d85c4877f 0x3400986c88827 0x156429a442d8022 0x1fec27982248883) (w 0x1126245888c844b 0x32112c2250fa5 0xeb439084ad097e 0xa5c16280570d92)) (q (w 0x118e076860f0592 0x323c1ed84151735 0xb14261848308c6 0xb2414a82970bf2) (w 0x18dc0f380ed0c1e 0x79e2bf8583120a 0x17e44c08a41026d 0x122441c815f029a)))) (q (q (q (w 0x250a0afc0ed0c1e 0x79c3c34463827a 0x11962298ad683cf 0x1172237c5b51395) (w 0x79c11244759146 0x6c0ea42258fa6 0x12860cc88ac88ef 0x15142a180570381)) (q (w 0x14061248982898b 0x147e1c385531469 0x151e3c980250f29 0x16163b380d50ed1) (w 0x167e01280d50db1 0x19022d0c3871469 0x157c3e745c5992a 0x2e922e6c74f0fae))) (q (q (w 0x22ca2ebca7501aa 0x441da46138c0e 0x39c085462f8812 0x574008800d00e2) (w 0x25e425284b30912 0x30ca334c48902ba 0x1414422801101ce 0x129425984890862)) (q (w 0x12240ae89768a0b 0x19d428286688ceb 0xed44d080128a0b 0x21c457580d101fa) (w 0x2d7c24484b1118e 0x225428082070402 0x1414132836b04a2 0x1cc207ec4b302ba)))))) (q (q (q (q (q (w 0x34c07086e51032 0x11ac07e810715da 0xdac18b8b5f0912 0x3860ae850504ca) (w 0x1404070803117a5 0x1414244815d04ca 0xc42d788508063 0x5744bc850502ba)) (q (w 0xeb45d840318912 0x15c35f40e18b7e 0xdf423c40578d62 0x3543be40fd86f6) (w 0x1c3ca415d8efe 0x81e58582c48403 0x81a128c0e5062e 0x132c29f420781ca))) (q (q (w 0x94410383450f96 0xb7c29e42078f82 0xd9c10f820d11d2 0x946199834306d6) (w 0x81a132c2951039 0x302457e87c31296 0xc043df885f0c06 0x25244f88472840f)) (q (w 0xf4c1f585c285bf 0x35401287be8603 0x13bc27481ea8687 0x1da4012858487a7) (w 0x5960b2869487d7 0x5ac4eb821503a9 0x11ce244850a82d7 0x263a1fec3fd1581)))) (q (q (q (w 0x2b434f45018c4e 0x2f9a282c2830156 0x4dc30384150836 0x14f62228bfc8837) (w 0x14ea043c0ab010d 0x11722dfc1a7074a 0x19a605585c3888a 0x11ec56884150265)) (q (w 0x46608c81328ceb 0x2212239c4df08e5 0x120a33bc48901ce 0x2084241467b89e6) (w 0x1a7e234837d06f6 0x15be2ff856f1259 0x3e272814d001d 0x139605a80c50dc5))) (q (q (w 0x1a8e06f80e90dc5 0x2e72354c0c9055d 0x19c37146c78182 0x1b437146d780d6) (w 0x21241ac46db80d2 0xeb423743598a1e 0x1f2c061872688df 0x1ca611087ca8e13)) (q (w 0x12ae25d84ab0019 0x1f6225dc3171031 0x256c0ff472b804a 0x135c5be4737904a) (w 0x1dce275839089af 0x7aa3c3c4e11865 0x102e24f840b07da 0x257c21784a303d5))))) (q (q (q (q (w 0x10be0a684af09b6 0x2b343b688c90ed1 0x124c217876715ce 0x128e49a86f0885f) (w 0x1daa257c9710f59 0x11242c2442f885e 0x16042c24449895e 0x159c49644af88d2)) (q (w 0xa6c5a9876f0bfe 0x11243bb84af0e86 0xa6a224c4690b0a 0x1614301894b141e) (w 0x2c2c0ca44af88d2 0x15dc2f483cf0eda 0x15bc3b78b6f13e6 0x11243b084690b0a))) (q (q (w 0xa6a0cac4af0ebe 0x11a42c281951452 0xf3e04088ca832b 0x2ad407b80f101f9) (w 0x654245876881e3 0x1126145889e81fb 0x1da430080fd0c2d 0x25e44da40fd832a)) (q (w 0x3f607e842e832b 0x10be3ba846907d5 0x1682245c06314e5 0x16942e784af8b1a) (w 0x128c13e886689b7 0x159e1cd88f88947 0x88c2b7c0fd0ee9 0x1dac44084728b0b)))) (q (q (q (w 0x122c37844738696 0x95c414827d0ede 0x10d4239427d8ade 0x26424c44738ed6) (w 0x1a5c32a82d7093a 0x1a144f782110cbe 0xef41d48a7303ae 0x158c3b887630712)) (q (w 0x196a16bc39f0342 0x117c35c86250132 0xe7c15e82d71532 0x16fc2f085d90bbe) (w 0x68429b8c290a76 0x174c2d285b30ede 0x1dc43b1876d0b2e 0x128a16bc3e50ac6))) (q (q (w 0x11cc1f682d7070e 0x158c13e85850ed2 0xb5e3bb875f0ade 0x1dbc2bc84db0e5d) (w 0x184450e85150392 0x15942e743a98ac6 0x2fbc16144738b66 0x174c18b862d0c5e)) (q (w 0x181c32786491026 0x34c1cd8a4e8917 0x16e4614853b03d6 0x1dbc0d0848b0b4a) (w 0xf4c2b1859908e6 0x11cc1d4876c88e7 0x9f416b83d30fe6 0x1ddc303856f0ebe))))))) (q (q (q (q (w 0x28b213ec5850ed2 0xccc07682c90be6 0x1da43bb860704fa 0x16bc4c4427d8b0a) (w 0x182c23742d784d6 0x2b2c5a683b48667 0x3e430784828753 0xb1c09e876087a7)) (q (w 0x18d4219859d0de2 0x4dc241811f0be2 0x4ec20580e70266 0x1bc2237c40f0812) (w 0x11bc26044738866 0x11be1ed876b07da 0x11bc225848708f1 0x652237c4090816))) (q (q (w 0xaaa23cc5070a12 0xaae1f5840b0812 0xb1a239c13d08e5 0x4dc260811f151a) (w 0xaac07384870266 0x13e420783db07da 0xfac2f3813b0816 0x140c239846f0ec2)) (q (w 0x47e1f584f9083e 0xfac08f84790ed5 0x7ac256870c823f 0x2b7208fc11f07da) (w 0x1cdc3a142ab8c1e 0x14c44ed85630b2a 0x1ac402b83b2858f 0x47e08f856e8817)))) (q (q (q (w 0x28642c985ab06bd 0xd7e28b851b0432 0x7aa207ca25158d 0x28e2237c4eb09e2) (w 0x9dc106833b052a 0x7aa239c60f04da 0x184a0f5c4bf095a 0xcca23cc5b909de)) (q (w 0x108427e43338aca 0x1d8c50c848b899a 0x5e406d8b1e8947 0x1a2c338875f0756) (w 0x198432c83d30d66 0x130c01f839b0cca 0x13f41e483c3003e 0x178c21f844508c2))) (w 0x128c1e580f507ce 0x1d8c58b85170432 0x157454c83eb08d2 0x7ac0fd0eea))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,66527433515093),(5,1026939476591943827),(6,119860593524869),(7,123708950937735),(8,119860593524871),(9,119860593524883),(10,85771705958532),(14,31435871731116694447652880),(18,14295179351),(22,7674566192526900969608),(24,15101255873),(27,59243416400319521383055493),(41,102266461061265),(43,140203236565127),(44,891803995751981191),(50,571992890830880815),(57,123709555138708),(61,135254225903797),(63,7674764365205163180177),(65,16711983316),(66,4990027413439234661082624713826367),(67,14647097636781151133702),(69,468410098126192657),(77,15436783718),(79,1318928),(88,378313914779222020),(92,6678478045741919027240),(93,117110270566547),(94,15369470139),(101,53332421566496),(102,17614035657403322253988199937570127876),(103,869299194305134752),(106,712789),(107,391843407506776071),(108,4685941425714630418487),(112,9408884439714182652111),(120,9076838537839309938820),(122,445696801264193372424812134452),(126,16711581748),(140,549711270762787296477539614862),(143,14027227188),(145,12684099636),(146,129757876101284),(156,454896551270432809),(163,140203773395040),(167,106115624304785),(168,1581239),(172,12953510033),(173,11275608104),(174,117661972742198),(175,1013431976379007159),(176,75323526479940),(177,140203236188341),(178,973052911028459847600014983206),(181,3837386693621563334694),(185,1040457423172173988),(187,495453140528382039),(188,10773132750418941878276),(189,10773348923201055662084),(190,57430728615622984956411912),(195,126459139006569),(196,99517413433477),(202,8302007728898391146548),(212,10846928735012546469894),(213,82472499675157),(214,572024230267854903),(220,8560329705974398263431),(225,756685011478978600),(227,1035927981732978822),(229,2398355985748178935849),(230,15435874400),(231,3837377684225969987616),(232,454910295165706260),(233,74357498236005666696650924),(238,378315014492176388),(239,1121520012810698900),(240,126457663250575),(241,720658413684662407),(242,139646432968758),(243,118206023688246),(244,3837314625581896466439),(245,113261778542644),(251,98966851551284),(254,8818012098223959105577),(255,129757876101316),(256,7896071221203576725568),(258,6510092305),(259,136903426236500),(260,125354795540585),(261,882804489857040436),(262,12483674284),(270,436900846203306001),(272,17047396478),(273,66526292647977),(274,7181353014),(276,105015844151468),(277,117111814455431),(281,1026908682682105910),(284,30239925592079),(290,4665266200863350616088533407465538),(294,144297005242303993884846205953379041165318),(296,9408888943311595167904),(297,67102135271650004267352209),(298,8781474434586324025489),(304,57181383335972),(306,106115154469041),(307,102266461036689),(311,140200685936800),(318,7121253929659750842409),(319,572024229798355023),(322,32989308690452),(326,14905446628856175190060),(333,125358621130839),(341,999917878962176183),(342,761194108865134608),(348,140203303690433),(349,8707894651364685815941),(354,104465886920854),(355,7822338320541000998964),(358,1107989974220185750),(360,69825297096763),(361,33539064520742),(362,12953510045),(363,15369511089),(364,702640713217089569),(367,631424986975536369779006291990),(368,1026926276277772352),(372,124809201172684),(376,1107986125795016852),(377,3910984495093021786156),(378,140200686035104),(379,106115557081245),(380,4685936917166730780727),(383,15504023764),(384,628944875140655633598753669294),(385,1144040757646008425),(387,1319008),(388,14295662644),(390,103915996954781),(393,140200417616029),(394,9408884438606012751904),(404,617050326775963686),(405,468427692258435089),(406,12685000861),(407,69825297080375),(409,127008962699471),(410,14295679030),(411,69825297276990),(415,9223835963145423593513),(417,123153423269975),(419,4685936918815998222391),(420,15100870696),(428,31435871794158843229233184),(431,172881887584471195191372177407473497948218),(432,98417364082708),(433,140202632208565),(434,140202967949502),(439,80273342496835),(440,32039855016569794759639046),(441,9408947490659057017015),(442,32039670540121858879045636),(443,99515802632276),(444,108311694327940),(445,109411205955716),(446,116008275722372),(447,124804368744580),(454,16644743255),(456,1031444175731146949),(459,116561924366468),(460,8412688192243149996164),(465,58830852235349),(467,136354543026296),(468,631423777459952433327488295118),(469,12027736550504854511622),(473,117661570228358),(474,126457663250566),(475,544992186539229222),(477,7859114702455671259283),(479,8486430124843791212694),(486,5704925261),(487,5152281747273962531056821728362641),(488,15053020595190753755202),(489,999917328870719671),(490,112709740839044),(491,16711950505),(492,113809252466820),(494,851279296895164548),(495,120406322233476),(496,7969714098256210960517),(497,544992186538844167),(499,468429892288651341),(500,118479379365666524575940649),(501,117659824758836),(503,130857454641328),(504,1026943868463816800),(508,12953510048),(510,468430992672677956),(511,12953551008),(512,3837386691975785865248),(515,981897982156128310),(517,1148544913942167758),(518,125355600846953),(519,3837386691972967055367),(520,9076770979996205965462),(521,140204444147893),(523,140204243017918),(525,77077212323189069018562710),(530,118759538032776),(532,53331481591825),(534,119860593524843),(535,136351522152500),(542,3910998007541573992485),(544,4464607518428148318249),(547,14295760960),(548,571992890495254547),(551,571992889958408224),(554,436884902143926289),(561,436884902009708561),(562,609136020865042665324292497545),(565,15101075639),(567,1004420928095289396),(568,2150098845719558045365482201071620),(569,968374537078227089),(570,46733271146516),(571,3837138962656239099909),(572,17114521807),(573,999917878962077846),(576,17114652853),(578,3837377666631099293704),(581,8523620431),(582,3837377677627759239221),(588,52232909922324),(589,105015844151461),(592,2150098843603716459575852614696964),(597,117111814070405),(599,1067410293204492373),(605,105007051874326),(610,609138438975003871658447847592),(615,51682885427219),(616,70126220505421030774784055),(617,140200551833772),(618,311992929939422362203222278210),(619,9076811514592278274198),(620,1148555359436939483),(625,140204243165391),(626,963869836059918422),(635,113262583849024),(640,17114636476),(642,212951378866001689299296362502),(648,12282405021),(655,59380540940373),(656,136903493329064),(663,8191286718314249896081),(664,1035926878462746676),(670,84023517686049007905202226),(671,572013783833829438),(675,963875881494413376),(677,125906229469331),(678,69822218338743175975985174),(691,67103352950364718431133734),(693,8191178622027588354190),(695,12080578612),(698,116562259910788),(701,70126220825214540153864254),(702,99517749117076),(704,16711852201),(707,105557411676212),(708,262474118076966323544475885574),(709,74357498236005667501957255),(711,200118431940684),(712,200118431940652),(719,657599221734514775),(720,486445941273698389),(721,1031448572636536996),(726,77077211823232327721869353),(728,1648386740299874350),(735,495453140528062471),(736,1745102),(737,5704417299),(738,4685968447862754230310),(739,125907236135081),(740,70125519875978382674305188),(741,616561844095923172157820411945),(742,9150611998933997396054),(747,981902380739707084),(750,572024777003687974),(766,463918594066292758),(777,140203706269911),(778,628940642424331268322118254734),(780,16712007895),(785,5903633724902002524228),(786,468396903785209861),(788,1076487319165960318),(791,1035947775090065607),(792,9076816018191838306482),(803,17114456236),(807,140203706269886),(808,131401304367238),(810,1751936540138848260),(811,1843284),(812,1769950938648330244),(814,46732801245204),(815,1751958533056086060),(817,3318039),(818,1842008532686258180),(819,7748447747163028619411),(820,5704687635),(822,1008892638194090080),(823,3186967),(825,3252503),(826,549710667369788644338594611334),(827,15101255878),(829,9408947481311798935702),(835,70126220757662196286144644),(836,3252517),(838,12685058222),(839,3006759),(841,292763115857379348),(842,1769972931565568044),(843,14352044320389790793794),(844,1783483730447679532),(845,14499618272979467206722),(846,14905446628856040955950),(847,9076798001589674623108),(848,32038895664264827462058000),(849,963870935705747542),(850,3285297),(852,117110606307506),(853,12483698857),(854,7181320242),(855,3187007),(858,14942340130748496445506),(859,3837377684775725506565),(860,14610298737421724516418),(861,292763115857453076),(862,10000048213),(863,140203236565158),(864,9076843046387410395302),(865,140204243140780),(866,12953559217),(867,1013409432497995912),(868,80273342496875),(869,756685010740740136),(870,1026900988382969956),(873,490934144717955118),(875,963850594338021462),(876,954843394345042004),(877,963863238788849750),(878,99517480640669),(879,864771401797632064),(880,1143994578694602878),(881,963850593599782998),(882,819735405523927094),(883,1035908187637710950),(884,1008886589873487968),(886,16712007893),(891,657604719426961424),(897,262474119626695511910847709250),(900,139647976980564),(905,67),(906,3837377668281373466660),(913,1035927977974374454),(916,17046683732),(917,1144031967391498361),(918,17114521781),(919,495452590638030889),(920,810728206269186100),(921,515041091276020755919761637440),(922,122106193731489567527477280),(924,454893802491289620),(925,14295564328),(926,126455112474729),(927,4464575992129231691817),(928,1148554259388268664),(933,3837377668281373466665),(940,1031421083033829512),(946,2150098844208105591415719610859524),(953,8449613206687674122437),(957,7748456756011550802067),(963,68010047315149913253265540),(964,234199826416320516),(968,8412530547011919970441),(975,1148518522240204950),(979,1117012568181407864),(981,8560329705973257527462),(985,21103644531929143198848045331077283846),(986,571987392802971689),(987,609136323133165828765366542398),(988,1116972980930379896),(989,1144039658134085701),(995,123158255108150),(1002,1148543264204030006),(1013,1031432078955454612),(1020,981897982156013608),(1022,631424986976067851716553605270),(1025,16644743288),(1026,7674566190327542120583),(1027,6383316631413488566420),(1029,12819292332),(1030,140202632192148),(1031,113260906021007),(1032,1071984270166614182),(1034,12148048029),(1035,1117019715408953444),(1036,34088551882774),(1037,15034130528),(1039,17114521813),(1040,10134519894),(1041,130304208306228),(1042,15504023716),(1044,140203236270257),(1045,495453140528439366),(1046,1744992),(1047,936835043887792261),(1048,792729753027379335),(1050,17114325164),(1051,127558718603460),(1053,1843287),(1054,17114693820),(1056,572024229194113079),(1057,786519),(1059,9999908916),(1061,382836208453361669),(1062,106115489988780),(1063,1148544363783618662),(1065,999885439275024526),(1066,30240126828564),(1067,136905774579798),(1068,1116974629257904180),(1069,262470492037476332793191841836),(1072,12147990675),(1073,117110606307475),(1076,100617059377302),(1078,14227865684),(1079,56631627538470),(1081,1144039658134380649),(1082,125909249401001),(1083,1581237),(1084,103366375415956),(1085,1581225),(1086,454896551404675113),(1087,69520245214843587771154566),(1091,69825498669118),(1092,972895729294057607),(1093,46733808001044),(1094,17114800344),(1095,1144045712428294318),(1096,106115624149152),(1097,968374537145335958),(1098,12953452701),(1099,32989040254996),(1100,88515048603696),(1101,999917327528231054),(1102,571992890495336480),(1103,571992890495352870),(1104,972865490979455109),(1106,906210194384796718875747663942),(1107,572010484829143110),(1108,274854729019115366590001463342),(1109,572008834085085206),(1112,53332622712849),(1113,140204243271902),(1114,234198726703366148),(1115,454892702778163205),(1117,77078097870495644843958422),(1118,32989040255012),(1119,100617461989524),(1120,6778691666),(1122,34088551882790),(1125,628940642424331266672850813070),(1126,486445941139349572),(1127,463901001746030614),(1129,3837377660034230853670),(1130,571992890495377446),(1131,869299194305052829),(1132,69822679752751),(1133,8781460923787038720052),(1135,1148555360443678935),(1136,1026926273861558336),(1137,1044961022799618244),(1138,130857454665901),(1140,140204578291884),(1141,1108005919353659542),(1144,6778691604),(1145,463926292661051433),(1146,8560320698774942154901),(1147,468429892288561160),(1149,1026919676791791668),(1150,38387896237737305700835372),(1151,1026920776303419446),(1152,103366375415972),(1155,6509821969),(1156,4058752127206357917734),(1157,127558718603428),(1158,99517749108884),(1161,14966071328),(1162,140204243271870),(1163,99517480599709),(1164,30240126844950),(1165,8560320698775009263749),(1167,62870636653085369849487502),(1168,7674624745369370738828),(1172,463922444504588329),(1173,454899300049502253),(1175,2576170584953281332432423753203756),(1176,1035933475532513344),(1177,17114439868),(1178,468427692124217361),(1179,454892702644117512),(1181,123159598186592),(1182,9113736533434378395812),(1183,12953575613),(1184,122060220833975),(1187,140204242903229),(1189,16712122597),(1192,824251651279978631),(1193,936844940499099784),(1196,53500871151672242982952998),(1201,1107994922022486151),(1202,314470321470415540720478142508),(1203,468430992404308006),(1204,9076870068535266418854),(1205,1026920778719633462),(1206,46734747770951),(1208,17114800335),(1211,1013428677844271264),(1212,1013428677844263072),(1213,74357424264358147099336872),(1215,118757994446981),(1221,16577372317),(1223,16779092156),(1225,106115020095636),(1226,1040432131183337622),(1227,124807187701924),(1228,8781713125361339580448),(1229,140204511650014),(1230,124806717800596),(1231,118211795779765),(1234,1040457422433992870),(1236,1040432131183132807),(1238,125906363785349),(1239,1107986125795221654),(1240,549698576082437136940555944072),(1241,1040435979809628310),(1242,123708884025396),(1243,571992890495377430),(1245,463926292795285545),(1246,1026937271394050132),(1248,3136216737647807332357),(1249,532369531816794499237045960839),(1251,9076694401208206639236),(1252,8781695141205171814550),(1254,609136323133309965396133789758),(1255,92919269867653),(1256,91812912316438),(1258,16712007863),(1260,7785350250756039655556),(1262,707147614802550920),(1263,7047444454062500708488),(1264,103366241173637),(1265,468400752277372935),(1266,6936790980428728803396),(1267,382843355748802580),(1268,140204243116222),(1269,140204243140798),(1270,4685936901221664596009),(1271,468430989786751023),(1273,16712122537),(1274,968371786755506323),(1275,118209647976595),(1276,17614360195764928077432756408097587204),(1277,69825498669088),(1278,17114521790),(1279,140202632470718),(1280,106115690905654),(1281,17114521793),(1283,981897982156210240),(1287,16711606441),(1288,69827176046639),(1289,32040260844939413081341956),(1290,69825296998447),(1291,972895731106496695),(1292,4021795574921199894572),(1294,140204243214558),(1295,17114579127),(1297,3837386676580274069545),(1298,468430992672219143),(1303,17114521783),(1304,1148536115364888630),(1305,1148545463832150192),(1306,486445941273698372),(1309,968378385771675814),(1311,69825297129531),(1314,74357498236005666696560806),(1315,108312969494662),(1316,468427692124020744),(1317,86321663098964),(1319,1148538315932745878),(1320,105011884277854),(1323,58830852235332),(1324,69826370822199),(1325,1044962122311065775),(1326,140199410901149),(1327,17114243245),(1328,62870636594536925292011662),(1329,932341890627543180),(1330,127008023109777),(1331,262474118076930293647676858374),(1335,14905446628855839596585),(1337,4464575966839121977352),(1338,981902380337037398),(1340,6510190624),(1342,14160666692),(1343,21103644601263457654040081686669410348),(1344,136353267556472),(1345,70126220933327874010955926),(1346,468430992873914404),(1347,463926292258414633),(1348,15503990999),(1352,122408425186410819356295234),(1353,119688342092277903713206338),(1354,53332622827552),(1356,6107603012),(1357,1004420928631717972),(1358,1004420928095387712),(1359,140202162446514),(1363,138000857333908),(1367,7674633752568625479820),(1369,3837386668332997222436),(1371,936844940499099788),(1373,140204444549336),(1374,468427692862636064),(1377,10846928735012546469897),(1378,463906499438460975),(1382,2040023),(1386,4990042280206309504228330138943636),(1388,1044961021390258340),(1392,972877036052947077),(1394,14496702599),(1395,16711983320),(1397,954862087519248519),(1399,118761685516436),(1403,549707644132965457773498335366),(1404,55312193634059060834254911),(1405,1044961022799421613),(1406,2040039),(1410,56631157776469),(1411,720662262109577349),(1412,9076770979996407218326),(1415,130853695758417),(1417,17114800357),(1418,4021795574921199894565),(1419,468429893161099300),(1420,1035925232349929606),(1423,463901001544704022),(1426,1031427680908943508),(1427,549493036112338997),(1430,8523368657784919343254),(1432,17114341545),(1433,972863841108107399),(1434,17114456254),(1435,137454792745133),(1439,571992890830938160),(1440,17114521663),(1443,92918800089233),(1444,972894631594926228),(1447,999917878962151559),(1449,38387195238940657437827113),(1452,10805321822),(1457,118209647952019),(1458,9261373532570748764310),(1459,1071986467646464175),(1460,1013428677844263047),(1464,571992890495352854),(1465,7563957791726800871560),(1466,140203101954205),(1467,17114521775),(1469,17114652735),(1472,436884902009765905),(1475,7932955736241568268438),(1479,117110136520868),(1481,118760477474949),(1483,118208238616712),(1484,16711852215),(1488,1004372540053184550),(1490,981901280825409620),(1491,30239120080915),(1495,1040435979809603750),(1502,15089819494550180372486),(1503,981889732597473426),(1504,12752183462),(1506,549711270947254737214635131022),(1507,74961665921338909939384468),(1509,1013431976379072695),(1511,119311306784854),(1515,82473305383048),(1516,1013406682913554568),(1520,1108003718115508390),(1522,17114652862),(1524,17114800360),(1529,14315123789751604518916),(1530,13429698115552707969092),(1531,761196308493156485),(1534,10256777048639016419346),(1536,8191327264454791561351),(1537,544991085618315332),(1540,136903760986196),(1550,140204444598494),(1551,572017632325853246),(1554,1008926177124515936),(1556,4058752127205888016406),(1557,999917878961954963),(1573,33551602663459632861003820),(1580,81917307691044),(1584,55531042127892),(1587,463904850171043881),(1592,572008833883758630),(1598,16779149373),(1599,38387232159441056772317225),(1600,123709488275639),(1601,972895729294246024),(1605,3173137230899041058820),(1606,38387232159450402621153321),(1610,554003234286264358),(1613,119687567144360528807575596)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751668 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ec07a85df1181 0x19c40240f58eda 0x7ae0f5870c8797 0xf0c1e4803f0755) (w 0x128e1f5856e8757 0x2cb2260c11f0a15 0x3cc16544db8762 0x1bc2275c60f052e)) (q (w 0x53426044ef920e 0x141e305847c8983 0x27d207bc0f709b5 0x84c1ad4117822e) (w 0x142618f845489b7 0xbe01783f5072d 0xfd607480df0db1 0x87e16e821f0451))) (q (q (w 0xaba114c52d0489 0x26ca122c28f05ba 0x28e0518245014a 0xb9c43c80a11365) (w 0x183405185fb05c6 0x832051c28f0a26 0x28c28981bd15f6 0xa3c05082ca814b)) (q (w 0xaca050c60d014a 0x8b60c58525045a 0x28c05280a1148a 0x28614785130c1a) (w 0x144c0c588f50459 0x258c3d540a3851e 0xa3c289860d037e 0x275411187b8814b)))) (q (q (q (w 0x1a1c36c86e30d96 0x2964d680a1014a 0x11341c888e30021 0x15416782e70bf6) (w 0x83414785410766 0x2942898a5b15f6 0xde202ac5b50c1a 0x20da116c5271236)) (q (w 0x15240df822d148e 0x294050851300aa 0x63c11640558c1a 0x15142a181bf06f6) (w 0x183405280a10a26 0x291c4cf405580aa 0x144c02a80a1045a 0x18341d8858a814b))) (q (q (w 0xe4c2da800c837f 0x130c34f422d86f2 0x18a430e863f048b 0x63c1ea837d0bf6) (w 0x834318822d0a4e 0x150c0de85a50146 0x284147860d0a92 0x144c02a81bf014a)) (q (w 0x3431881d2837b 0xdec0c785270726 0x284147860d0146 0xeb428981bf014a) (w 0x1562b28055037a 0x1d3a050c0e91351 0x168a051c74d01aa 0x1c3b440a58316))))) (q (q (q (q (w 0x1f5a0dec7670eea 0x23320e9c7c901aa 0xa5424d422d870e 0x78e07181e2859f) (w 0x1a8a16ec4b11275 0xa6408b42e381da 0xa662ae88f6822f 0x106a173c60906e5)) (q (w 0x182c078437389ea 0xece2bf8c4a81e3 0x57a129c14504a5 0xfcc180415f89c2) (w 0x5ae2aa816a8603 0x14121f9c41115a9 0x2cfc3ca441b8e26 0x171a226c7d90efe))) (q (q (w 0x131224dc1810b92 0x14162e885450486 0x151226cc62d09b1 0x18142f788e90486) (w 0x142e2ab871e8487 0x145e35687030bc9 0xdec1be8a170dc9 0x149606a87c08a37)) (q (w 0x3543ca45278f9e 0x15d428245378f26 0x144c305818f030a 0x14162b281ff024a) (w 0x1e1a2a0c3ed12ed 0x5344bf810b009a 0x150e07386770912 0x1f0a21dc43b155d)))) (q (q (q (w 0x8322a4c0d5004a 0x15562fb829510ea 0x15be11b823f0a75 0xe842658af90a7d) (w 0x31405a89c68aeb 0x95c3ac4579851e 0x162e0a481e28b0b 0x1174221844506e1)) (q (w 0xa3c449458d88c2 0x165e0b382608b27 0xe1c03185610791 0x1db22d1c7cf0856) (w 0x9dc02943b7876e 0x16ae073841080a7 0x2aea093c2eb024d 0x132454a45af8ae2))) (q (q (w 0x16d603a89208993 0x13761d684dd1795 0x3f43ba83eb136a 0xbfc07a45c98ed6) (w 0xc242e487770ece 0x18342d988ba8b93 0x174625180f90b92 0x174213ec63704f9)) (q (w 0xd1425185c909e6 0x52427744a38b92 0x17e454f44ef8276 0x13cc2dc83b507a6) (w 0x194c2f883d28b93 0x1f42e48373076a 0x13bc09b82050de2 0x13cc1a2860f01ca)))))) (q (q (q (q (q (w 0x13021b9c4a30eee 0x13be27984c18912 0x1ddc27783730ed5 0x168458783c286e7) (w 0x126a277c76d11f6 0x13bc2b985c70602 0x1dbc19d880b0d56 0x18dc447839b08ae)) (q (w 0xc0625180e510d2 0x2f040cb8555076d 0x1dd41cd83010592 0x6f430784a30ede) (w 0x39443480fd08ae 0x27644e7870c8603 0x39418083d308a6 0xc0607e8457037a))) (q (q (w 0x247c0c6807d0e61 0x9dc2cc811f0a52 0x116c378838104a6 0x17d422980f5040a) (w 0x50c1b980e5087e 0x19c028808c8677 0x1d413b8a63076a 0x1460a180e504a6)) (q (w 0xe6c028832b0de1 0x1d0c386833b0906 0x394251876b0602 0x115c0de83730c1e) (w 0x115c0de84c101fa 0x2fc1f0405181fa 0x9ec58c8472811b 0x1bc43f43018946)))) (q (q (q (w 0xc040488095025e 0x10e403b8ab70796 0x1c340a188b10de2 0x130c270846f0ed6) (w 0x115c25181bd00a2 0x1dd429880e501fa 0x1d9a028c4a301fa 0x14ea028c0510612)) (q (w 0x15bc1ad8231046a 0x24607e842e80ef 0x1d82097c05103ed 0x146097805107f2) (w 0x30a4097c6250f11 0x1dbc2df81a10b1a 0x122c2e982ff0b4a 0x3d408f859505ae))) (q (q (w 0x1ddc3af87710ac6 0x1443a1876704fa 0x47e3b580fd0eea 0x1d0c3ba85630379) (w 0xc7432f41bd81fa 0x182c2b2896883ef 0x65c0d085a50ede 0x178c2ed889f035a)) (q (w 0x112213ec0510ebe 0x19ac10580af0342 0x116c34b83810712 0x145413e83cd08ba) (w 0x1dc43b1876701ea 0x1d7c245831f110e 0x9f63a181bd00a2 0x7ae3bb847903d5))))) (q (q (q (q (w 0x47c3b081bd04fa 0x178c29e411f8ed6 0x47e184811e837b 0x1644367866f0379) (w 0x1d8413c88da84fb 0x9f410a821b167e 0x47c2ed86410b4a 0x1d7c07a851508d2)) (q (w 0x1dac184876700a2 0x1a5c367858e842b 0x3d428a8215079a 0x122c3b387630ee2) (w 0x3d63b58309110e 0x26604c8a2506e1 0xafc0d3828b06e1 0x155c28680990586))) (q (q (w 0xe042b9820b0a46 0x117422d876d1046 0x1443af87711182 0x3f43ba8767023e) (w 0x109c00c83748133 0x1dba105c3c3078a 0x65c1cd8533134a 0x155c1f288a8842b)) (q (w 0x1dd43b18771058e 0x8543b6427d81fa 0x163413e822d0416 0x190411d804106e2) (w 0x176c22282bd057e 0x1d9c3b880990bc6 0x1dac18488870916 0x26607a80510ebe)))) (q (q (q (w 0xc7c3b0887b023d 0xfac04c80510ebe 0x1da40f580fd0eea 0x2460a680518122) (w 0x1dd41f584890329 0x146048805101fa 0x6842ac856718fd 0x10540f04091863e)) (q (w 0x3d617a80508133 0x16cc28985650989 0x9944bd40fd8c0a 0xc2c38c411f86d6) (w 0x78625b8718832b 0x1420f5cbe50fa1 0x1774320420b860a 0x2bea10ac31f0342))) (q (q (w 0xb6a132c5130aca 0x9f631082890646 0x1492163c5eb05e1 0x121c08342db804a) (w 0xc061478b8e85eb 0x16a40d288d90481 0x27e20d2c3250472 0xa0c40c82c1046e)) (q (w 0x4d420c8130846f 0x1f6406a87ca8263 0x1c6406a87168473 0x12c02482c48483) (w 0x1f4406a87c2860b 0x1ee03d80508613 0x53a128c25105cd 0x15243e842e78616))))))) (q (q (q (q (q (q (w 0xcee1a187cc8657 0x1cd21b9c2db0f9d 0x321c4c44f0d3a 0x3543e643938726) (w 0x12b425f8ba4876b 0xe2635a8388876f 0x414046806706f9 0xf2e020841a811b)) (q (w 0xc7c4db88d5054e 0xf2c15e43eb8506 0x2a0a1e5c283057e 0x26dc46a80d3032e) (w 0xed61da87be8833 0x982217c9e500a1 0x11be2b0844982de 0x1d32239c5090df1))) (q (q (w 0x12f438c449b870e 0x7de18c81f68947 0x13060a280e5160d 0x142262c72d00a1) (w 0x11e43fc44ef8a42 0xbd228ac4bf095a 0x278402842f58186 0x149627a87fc8a43)) (q (w 0xd9a298c4f50a5d 0x14229ec36b0d8a 0xccc20645559326 0x12cc3fc45678e7a) (w 0xe440ff458f92f2 0x2d9c32543918b2a 0x13cc36145918b76 0x30606080508b43)))) (q (q (q (w 0xea21f0c14907c1 0x1fe21d4c3db09d2 0x1421edc49f09e2 0xd144f442938526) (w 0x172601287c48b8f 0x229a2e8c14b0a79 0x177660f83370a66 0x1420bfc17f00a1)) (q (w 0x62402842b18562 0xb3616680508313 0x142157c2af00a1 0xacc02840c98192) (w 0xad615a80508567 0x142068c29d01a1 0x31402840b5816a 0x60e0c18050818b))) (q (q (w 0x142147c28f00a1 0xbec02842918522 0xbf617e805085f7 0x1420c2c18500a1) (w 0x63c028418b8316 0x64614e8190831f 0x142188c31100a1 0x2404028430f861e)) (q (w 0xbc617880508bbf 0x142186c30d00a1 0x243402845e1933e 0x17a634680508bcb) (w 0x1422f5c9af00a1 0x267402845f1932e 0x17fe4fb80508be7 0x142300c79100a1))))) (q (q (q (q (w 0x297c028436386c6 0x2e00580508c43 0x14205cc0b900a1 0x2d8c0284625964a) (w 0xdde1bb80508c53 0x142318cb7500a1 0x22fc028464b8cce 0x152e2a580508cb7)) (q (w 0x2baa330cae100a1 0x26b40284667853a 0x144628880508cdf 0x142343c80d00a1) (w 0x15f4028468d8fd6 0x1a7e48b80508afb 0x142351c93d00a1 0x262c02846ab902a))) (q (q (w 0x1ac643080508d5b 0x142240c48100a1 0x58c02846a98d52 0xaee15d805082c7) (w 0x142209c41300a1 0xa741ee46c38d8e 0xf764318050853b 0x14202ac05500a1)) (q (w 0x141402840a5814a 0x164e2c980508a0b 0x142362caa700a1 0xc0402845798af2) (w 0x1b1e43b80508603 0x142272c4e500a1 0xb1c02846cf8dba 0x1461328050858f)))) (q (q (q (w 0x9961c7888b116d 0x1f0a1c7c2e30205 0xea236ec7c915fa 0x3f43e843a98912) (w 0x1bc64ac836a81fb 0x1c0e05689c10551 0x1eca01bc0bf006d 0x12bc31a470d8646)) (q (w 0x15141f782e8895f 0xa4417d82b287df 0x151612f889c85f7 0x181c31684e90c91) (w 0x574235854689d3 0x18b62348343004a 0x11ac3c98c810a8d 0x11ac258877c88d7))) (q (q (w 0x183c20882dc88d7 0x1e0424380f90896 0x18b423587cd0f7e 0x1f1c01881e085bb) (w 0x14da018c2dd01aa 0x115c3cb877902be 0xc8419282dd0062 0x17b41584031862e)) (q (w 0xb042078c8a82bf 0x1b5a16ec5e3088a 0xc86083810b0166 0x2132235c56104c1) (w 0xa44106879504d6 0x32415a82af0316 0xffa105c7950416 0x2b9a1ffc53d127e)))))) (q (q (q (q (q (w 0xc7c1e545478926 0x12ba316c283054a 0x215c2f3862d05d6 0x2bf43e8855313e6) (w 0x1f5c22b80830f9e 0x12bc3568718895f 0x12be3ca87d713e6 0x1f5c25785810f79)) (q (w 0x1dfc50787d6895f 0x1b1a257c87b095e 0x1d3c57e87d118ce 0x186a316c7d7095e) (w 0x18d62b88083179e 0x2262324c66f05c5 0x1ab60a486fb04be 0x168e3eb85a31811))) (q (q (w 0x185c44e86030efd 0x1f342d1888d0fb2 0x1e5412f813b03c2 0x52437d87d70296) (w 0x1f5c31a84af0e9e 0x1f3c4798c088b47 0x12bc3a7894b0c2e 0x1f5c57e87d10c06)) (q (w 0x245410f85ce8c2f 0x16ec1968718843f 0x263c2b88595043e 0xcfc3e7421f8c4e) (w 0x1f6442b8627043e 0x1d3c3eb8afd0fa2 0x235430b877f095e 0x1f4430b877f0342)))) (q (q (q (w 0x12bc3a787d715fa 0x87c2cb86aa843f 0x1f44257874f0ab6 0x1c643e787d715fa) (w 0x12bc27787bd0c6a 0x1dfa10fc7d7043e 0x1d3c140828f163e 0xcfe0b382b0865b)) (q (w 0x12be18880c1055d 0x14f43bf83170c59 0x87c3ca85a307f2 0x156407e85cc843f) (w 0x231207ec74f0c22 0x1f6211fc23b047e 0x34c378426f84de 0x225c0d080a91232))) (q (q (w 0x20a417580fd0fa2 0xadc1b5836704d6 0x1f6410f874f0672 0x3d63ec80f504de) (w 0x1b8c41082930775 0x158c04540fd8192 0x63c371858b0df6 0x32415a83dd02ce)) (q (w 0x41a135c21f0416 0xbac10580c90d5a 0x3f438c426f84d6 0x118c37d814903c6) (w 0x2084137848f0f9a 0xbac10580c9031e 0x2e043e640fd84d6 0x241c3e641e3891e))))) (q (q (q (q (w 0x78c083813b029a 0x1b8c2c586fb04be 0x18cc15d426f9042 0x17cc158829304de) (w 0x32413582eb01fa 0xe5434640fd8416 0x95c41885e884d7 0x2d1c08486fb03c6)) (q (w 0x1b6c13588210dc6 0x614312854b05d6 0x82c06480fd0e9e 0x78e0c7882081fb) (w 0x1b8c2c5808b0df5 0xabc0b3818f0526 0x87c2b182eb056a 0x9ae06087188417))) (q (q (w 0x2f6424a420b8416 0x17c42b988f484df 0x82c3a781850c4a 0x1612105c0fd05d6) (w 0xaee0c2854b0db6 0x99e13389d103d9 0x1b3c27382470ca5 0x65c38c87cd03da)) (q (w 0x1134160813d062e 0x1dfc1a5835d06aa 0x82c06982670df6 0x57c362854b0db6) (w 0xa44140865b0efe 0xaec0c2826b0562 0x91c44c8102848f 0x1b6c105826b0576)))) (q (q (q (w 0x2441042478a96 0x65c35f87d884cf 0xafc16087d1063e 0xac414080d3065a) (w 0x91c3bf826709ca 0xcfa0f1c64903c6 0x16c36b81d70526 0x19c13742678206)) (q (w 0x99c272807d15ca 0x102c2b187d10342 0x1bec3ec81490a62 0x95c12f8317063e) (w 0x3f4308835d06ae 0x91c3a7820b043e 0x9ac2c5407d83c6 0x9be17f87d084d7))) (q (q (w 0x1d3c2b182670342 0x3f40f1813b048e 0x9ac27242bb843e 0x193a135c07d0576) (w 0x1b0c09b80470ca2 0x1f3438c831709ce 0x97c2318355089a 0x1f409d826b0df6)) (q (w 0x91c3a7820b0696 0x1b0a023c2b703c6 0xb1438c81970652 0x118c1aa87cd062e) (w 0x93c21d407d84be 0xc3408d8197058a 0xabc13386d70c96 0x54c0818bc7058e)))))))) (q (q (q (q (q (q (q (w 0x1f437d828f0182 0x1dfc02a87d10ab2 0x91c3a781e3008e 0x87c30880fd0416) (w 0x1b1c3ca40478e32 0x36a023c04700fb 0x227c16180430516 0x19cc0d085591446)) (q (w 0x10e18f86990766 0x3d60a5863701e9 0x1dfc3048251023d 0x52c19c889101ea) (w 0x94c37740f58f2a 0x46e01f866481fb 0xa6a08fc23f0c81 0xbb414241e38ae2))) (q (q (w 0x8fe10888bc8417 0xaaa123c0550a09 0x3ac081424f8912 0x109c1e1425180ce) (w 0x136c1ab42538706 0x28441188c9484cf 0x2e401c858c8463 0x1cec3a687570152)) (q (w 0x114c07984828173 0x10440c40f38c1e 0x1454385426b918a 0x1cec3a680d50e9e) (w 0x63402e80fc850b 0xe943a2837d078e 0x21c1e585290072 0x114c22d845d0702)))) (q (q (q (w 0x16543a48483087e 0x1d3c2b383330eaa 0x12b425f87f901aa 0x1d343ad84fd0986) (w 0x3f61a487510e76 0x1bbc32e805d010d 0x474294808f02ce 0xf1c429838100b6)) (q (w 0xe6c20484150786 0x159c2ca874901fa 0x12fc3fc85030276 0x130c06a874f095a) (w 0x1cec3a6875b09fa 0x2c9a02ec3490ea2 0xf1c29c8ac3037a 0x17d428684830736))) (q (q (w 0x159c199875500ba 0x12fc3fc80d50e9e 0x2a4434884c3095a 0x13f43ab8a930ce6) (w 0x1d2439d874d0eb6 0xd243a882850eba 0x23e043858c80bb 0x1d1430780f900b9)) (q (w 0x1d5c549808f04d6 0x12fc3fc83fb0e92 0x13f406a874f095a 0xd243a8873b0e9a) (w 0x1d1202ec2850eba 0xe6c29983d3118a 0x1741e68253087e 0x13f4261863d0c72))))) (q (q (q (q (w 0xd243a8875b0ace 0x1d54142875d0b52 0x12b425f87f90666 0x1cec3a680d50e9e) (w 0x1b2c089885280bb 0xe407ec82f01ce 0x130c549808f0102 0x1cec3a687490eae)) (q (w 0x1bbc213841f07f6 0xebc07e418d8856 0x1bbc2788081083a 0x169402e841f0856) (w 0x12fc3fc80d50e9e 0x1d341a48751095a 0x25b429a405d8e76 0x63431f85d90bb6))) (q (q (w 0x188a07ec73b0e9a 0x2a4055837101ce 0xfec3ab83a50b1a 0x4ec25684bf0ff2) (w 0x1d3427e84c70a06 0xf4047418d8e76 0x94c1e3853b1526 0x17407e84fd031a)) (q (w 0x1d243ab875b0ace 0x1d541fd83490ea2 0x12b425f87f90666 0x1cec3a680d50e9e) (w 0x186202ec2850eba 0x3543a7805d0ae2 0x176385873b0e9a 0x277a07ec14b07fd)))) (q (q (q (w 0x214c465811d0386 0xf6c0738081026e 0x8140ad86ef0bfe 0x5542aa411d8696) (w 0x3543a7811d0e8e 0x1d44245805d0172 0x1d7439d874d0692 0x12b425f87f9050a)) (q (w 0x17438585110e16 0x2b6056826480bb 0x181c5bb8a5d0b41 0xf2401f86548173) (w 0x5e41f382530d0a 0x47600f84451432 0x122c13088c10436 0x12342308a99119a))) (q (q (w 0x1d1413e823682b7 0xf4c08883ab01b6 0x196433c86b30ce2 0xfc2618087177a) (w 0x94c1e484fd0736 0x230450c843f07ce 0x1c540ba88cd0916 0x1d5c05689e70156)) (q (w 0x1d4c54c84690e92 0x44639d874d00ba 0x122c230811d1181 0x86408eca99119a) (w 0x56c088822d04c2 0x1d4c24d8749081a 0x1d7439d874d00ba 0x2b343ad405d8a2a)))))) (q (q (q (q (q (w 0x12942c7405d80ba 0x2862088c1570912 0x5d610c845b0886 0x28c02e81110ea1) (w 0x278a02ec70b0e76 0xe8c3f440a38ac6 0x5e641d81e08223 0x1ef20c6c42306e9)) (q (w 0x70e38c81bd897a 0xf601e80450531 0x153c2b081b900b9 0x47e192811e8373) (w 0x3ec0dd8341170d 0xf0c00c811a8377 0xfc45a411b8792 0x661e483c30032))) (q (q (w 0x2b6210dcafd0e49 0x1bea11bc00d0726 0x87a130c6f901aa 0x1bc1c742658c22) (w 0xa160a4852e84fb 0xaba0fac1f500b9 0x9e402e429b8bee 0x6160c2805c84f3)) (q (w 0xaae05a82930561 0x17aa157c14b172d 0x135427f42bb81da 0xc0c00342c194f2) (w 0x1a402e430d8ffe 0x28614780a080d3 0x172192cb3100b9 0xf5c02e43298aee)))) (q (q (q (w 0x354566821e865b 0x16040f143398c22 0x1bb43088acd043e 0x21ec4dd805c83c7) (w 0x81c3be80830f82 0x2b3410f81e30dba 0x17219fc3390c22 0x157c22441f183e2)) (q (w 0x181c46f434980ba 0x9d411743678c4e 0x9d62ce8b36845f 0xdae24f83f714e9) (w 0x9f200fc01f03b9 0x1b8a0eec1530982 0x324120427d8cc2 0xc141a0857d06eb))) (q (q (w 0xd060078543051e 0x150c1a083750205 0x3e072813b001e 0x12241a0c0d509c9) (w 0x394081810b06ee 0xddc28d834086eb 0xadc06280b50202 0x59c405817c8683)) (q (w 0x5f6147865b0bca 0x1224120438f8ac6 0xdd41a08073091e 0x1802007c13b001e) (w 0x5f21a0c0c1051e 0x1741a080550e7a 0x394361805b0182 0x3544a886d880ab))))) (q (q (q (q (w 0x4ec02a86db17ee 0x1cc244848f0d86 0x39406082c70ef6 0x17944054055801e) (w 0xb32039c28f060a 0x624014880b02be 0x1dec02a80730f72 0x3940ef86c3058e)) (q (w 0x1c6a007c00f0182 0x57c2f5869f05b2 0x314081806b0052 0x156072800f0276) (w 0xb1c039877b0dd1 0xbc2039c0c10206 0x89c4e1417d8c06 0x17a42ef82770313))) (q (q (w 0x183c0dd82cd1016 0x4ec039871a8377 0x3e02a80e5001e 0x5414781bb0481) (w 0x30406480b505b2 0x15602a80e50276 0xab402e838f0e49 0x40c02d813d056e)) (q (w 0x3c02a817d0276 0xdaa007c51101ca 0x134c1b1883d082e 0x57202ac6210c12) (w 0x2c1a039c77f004a 0x12b4203417d82a6 0x9ac2c641bb897e 0xa2432f41df8796)))) (q (q (q (w 0x227c335825904ba 0x67c02f80af03b2 0xb0a002c0050002 0x9144e640af825e) (w 0x65c0d086e70c16 0xdec0ef8005015e 0x4400682e90026 0x158c18f85d7085a)) (q (w 0xeda002c0d50916 0x4ac24140af897a 0x20da095c2e30c1e 0xd24366412f8ae6) (w 0x146c62c8466844f 0x5bc11386d9090e 0xde41be859f0dc6 0x52113c05d0d9a))) (q (q (w 0x4bc3664277897a 0xdfc2b1855d00ba 0x91452842ad86f2 0x52c2f3861d019e) (w 0xf7c13b85d704ea 0x9d610183d907aa 0x107c403812b0b69 0x91432e84fd0152)) (q (w 0x27c37286f70c1e 0x1b7c1f5808b002a 0x64428086e104ea 0x14a402e8167053a) (w 0xde41bf812f0b2a 0x3542eb837d06f6 0xf7c15682770db2 0x89c095c3d907aa))))))) (q (q (q (q (q (q (w 0x1b9418f841a825f 0x94c0ee83c9007e 0x8140ba86f707ce 0x279c00a80a90916) (w 0x56c06a822d0e2a 0x72409586cd070e 0x9dc36c836f025e 0x21ec36f403f855a)) (q (w 0x117a01fc12f007e 0x14745fa83570542 0x1ad450c86d1051a 0xe1c54c8a79157a) (w 0x19ea095c2831256 0xfc370860701ce 0x9dc2eb837d06f6 0xfe1ec83d507be))) (q (q (w 0x1ba4097c4b70029 0x2b343d3403f807e 0xf7c13b85d7007e 0x175a01fc3d907aa) (w 0xf641ea83df159a 0x3542e4415b84ee 0x89e2788b4e83bb 0x1dea13ac6090b8d)) (q (w 0x1ac01b40ef81de 0xa3630383a8806f 0x8c214ec57f1151 0x54c1904231846a) (w 0xb1e2a888a4846b 0x332046c1530119 0x1c4c64540cd82da 0x9c6138805c82db)))) (q (q (q (w 0x172139c27300b9 0x15cc02e417f82fe 0xc162b4805c85d3 0x172190c56d00b9) (w 0x9a402e427b84f6 0x1be037805c84d3 0x172036c06d00b9 0x6bc02e41838306)) (q (w 0x6c60d8805c835f 0x1720d9c1b300b9 0x60402e41b7836e 0x6d60da805c8303) (w 0x1720f7c1ef00b9 0x7cc02e41ed83da 0x7060e481c080bb 0x64a0e2c1c90389))) (q (q (w 0x7240c841938392 0x1c60e480708323 0x4720e4ca5706bd 0x144400a411d870e) (w 0xf340e44015807e 0xcdc51f86450bb2 0x72618f83871082 0x309447880050239)) (q (w 0x182c3738a850432 0x1b9411681c9048a 0x13143708a99002a 0x1b7c1c382ad025e) (w 0x175c01f836f0d8e 0x1b341ea83d907be 0x56c3dc82770db2 0x5601f86c6800b))))) (q (q (q (q (w 0x31c420182890085 0x31fc10a831f113e 0x9744f784c50dc2 0x35436481a103aa) (w 0xf541ec83df0bae 0x5436f852902ce 0x1b640ff86e705d2 0x153c2b887b904ee)) (q (w 0xdfc1bc85950a46 0x17aa00ac005007e 0x18ac106860f05c6 0x1b94307828f0bf6) (w 0xdfc00280a5002a 0x3541be803f06f2 0xf641ef85d70db2 0x702002c3d504ee))) (q (q (w 0xa3c35440158492 0x11a40bc833a807f 0x1b42758004814b 0x4be3078be0823b) (w 0x56e57e833f0f35 0x70613982690419 0x72602f823b0b11 0x36c342800302f5)) (q (w 0xbb417786630cbe 0x69c15282a70d3a 0xa0c15e83cb057e 0x4400680048007) (w 0x17dc3db400d8026 0x34c16282cb062e 0x4e30681b70a9a 0x120d3c0690009)))) (q (q (q (w 0x3ec16241f38166 0x10441df4219836a 0x8b6307844b1612 0x42c083888903e5) (w 0x374002424581da 0x114c07740e381c6 0x8b6076822c8493 0xa1213bc1830601)) (q (w 0x26409b428589e2 0xa540e042a788f6 0x612156c12f00ba 0x178215fc16707d6) (w 0x2e840484341872a 0xd26194861a8123 0xd7e06281830569 0x126024804d1611))) (q (q (w 0xac21b1c1b70239 0x2e0058293030a 0x1efa149cb990769 0x71c0f8436f81aa) (w 0xb3c02e41c783ea 0x832167c2c50596 0x134c14a82c5035e 0x12441b743758f3e)) (q (w 0x23cc3df43498692 0xd244dd87811732 0xdbe2098afd0fba 0x1f741b789bb0f01) (w 0x1f6a1b7c34915fa 0x121b7c36f1626 0x1ea074c0e901be 0x1ee23483b50c06)))))) (q (q (q (q (q (w 0x4ec0a485450df9 0x34c2fe4379820e 0x1efc24880c906f2 0x1e5c03d878101aa) (w 0x2bf43ee8349067e 0x1e0203dc36f0fca 0x1f9403d85cb0526 0xcfc3cb834906de)) (q (w 0xd0c3f1407b88d2 0xc8402e407b80f6 0x8442a405d836e 0xb3c0f840218046) (w 0x7c61948be88047 0x251a149c2791129 0xfb42c842cf8c0e 0x189c2cd89330bd2))) (q (q (w 0xcec0a384e88687 0x309425f871a828f 0x51e19d8479028e 0xb3c23c84f70e21) (w 0x12ec4ff42cf8a02 0x2c521a4c4f301a6 0x143c28f8a8507fa 0xd9e2d9836686df)) (q (w 0x12c106817f03e9 0x130c49441b18362 0x1c9a0fac3a10b5a 0x235c39343798616) (w 0xbfc3fb8c67062e 0x1b1c1bc845705ae 0xc840d986c086f3 0xdee0d089088367)))) (q (q (q (w 0xdfe25984a50019 0xe3e031825f14e5 0x91a1c9c3ad0ced 0x61429542478b2a) (w 0x2394121439585d2 0x7ba121c5b31466 0x25e400641b18362 0x1a4036800483df)) (q (w 0x177a1d1c29700d3 0x2d417843a982fe 0x3ec2c943ab81be 0xc3c1d440fb836a) (w 0x8061008792861f 0x1dfa1d4c07b0f99 0xa1d6c77d000e 0xf2c1418ac511e2))) (q (q (w 0xed618b83ca875f 0x1c3a1dbca9906dd 0x244c4ff43bb8376 0xc5c63e8356877f) (w 0x3b41ba859d077e 0xdd623c83bb0c4e 0xe1c58b840102e9 0x14043e7850f0a3e)) (q (w 0x1f441208a790626 0x1c389837500e6 0x11e451783ba82eb 0x1bec037842486eb) (w 0x18441ba849500e6 0x1c0ba813d0276 0x1404189850a82eb 0x5d60ba8723030e))))) (q (q (q (q (w 0x54c1eacb730019 0x1bfc256827b00de 0x1c4c088812b0e3a 0xba418a43d788f2) (w 0xc5410283d6862b 0xf5c09587ce87af 0xc5408880070e26 0x29e41c383b68257)) (q (w 0x4ac26287d10f9e 0x4ae0038713062a 0xede13d806f07a9 0x5d20d3c1a70205) (w 0x2d04001412b8256 0xf5614187e7158a 0x225c1ebcb410795 0x23c21edc50105d6))) (q (q (w 0x1c1ed83d507ae 0xf5600383db0222 0xc5c2568b350019 0x326a001c7d30006) (w 0x103c47883af010e 0x2dcc001892b0a1e 0x1bec562827b00de 0xf543e887d30482)) (q (w 0x4f409d80070e26 0xe0ba82830256 0x9f21d7c4ad076d 0x90437d8ae50d62) (w 0x184400184c5092a 0x4ac09e813b000e 0xc5c1b2800c8007 0xf2c25f84ad1216)))) (q (q (q (w 0x22f444b850b02ce 0x140417580d50a9e 0x1314023412b830e 0xc0c380d50256) (w 0x1b4c51a400382ea 0xd5c1ad83b905da 0x27ac2d283171056 0x140c27f84c30c26)) (q (w 0x181c18a87c114f2 0x4ae2ab8283158a 0x4f437c83af0e2d 0x11e41ba812b0276) (w 0x4ae00187c3098a 0xb1c1f1868f0351 0x132403b82db10de 0x155c1d08637062a))) (q (q (w 0x42c03786f880ef 0x34c03b813b027a 0xe84039860905be 0x1de2ab86270f7a) (w 0xb6c53c80cb0451 0x32e31b83150992 0x107c0498081015d 0x7438b827b00de)) (q (w 0x32c09d813d0df2 0x1ef42ab87a500ee 0x1f0c308812b092a 0xd243bc40038006) (w 0xe6c52780ed098a 0xdbc1f28253140e 0xb3c47087991532 0x155c100878f08f2))))))))) (q (q (q (q (q (q (q (q (w 0xe00187930f36 0x7603481010491 0x32001c003028d 0x181c271828d0966) (w 0x181c271837e80ef 0x5e403b80028197 0x20400640038006 0xe192800280ef)) (q (w 0x6dc07683630045 0x4061828513037e 0xdaa095c3670005 0x9ec2ea85cf0866) (w 0x22cc26188b10df6 0x16cc30280d50f9a 0x1720bac0030642 0x37c19e80690382))) (q (q (w 0x6dc40889c9175e 0x5d202ec5b30642 0x37e09585370256 0x90c07084350019) (w 0x136426f899b0bde 0xc19080df02f2 0x43406e806881bf 0xc19082b881bb)) (q (w 0x13a400640df81be 0xac2070c4790686 0x6cc47a820d0522 0xc842898051030a) (w 0x4ae2d980e0821b 0x51403a82710129 0x25602e800280eb 0x2314139819707dd)))) (q (q (q (w 0xc5c41a84f509da 0x16cc3028be51166 0x2543be80030642 0x256001848101be) (w 0x193206fc1a30145 0xc5c069839b16ca 0x181c63388cf0b5a 0x6a612581c482eb)) (q (w 0x2e9a0dfc0870ec9 0xf820e0c8b50f12 0x13c0d441c581ce 0x8a623b81d88353) (w 0x32121c5630129 0x3940a1852504ea 0x1c643048627097e 0xc5c125c9fd0efe))) (q (q (w 0x28c407a427181aa 0x158c1d6427581aa 0xa36363877884fb 0x5b2148c0ed0599) (w 0x29cc467803b0cd2 0x2ac250403b9096 0x1c4c39c88d31256 0x2fca055c2831096)) (q (w 0xc6434a83e903ee 0x18c438c416d863a 0x5b40b587cf03ef 0x6840ea801b0076) (w 0x7ac3e9855914e6 0x25418b863701aa 0x3d200dcb4104e2 0x6c01dc0d51682))))) (q (q (q (q (w 0x140422487d48037 0x6c04a835505d6 0x27f427988350c42 0x18dc500827482d7) (w 0x5ae4fe816b02db 0x1312138c05f06e1 0x16941bd87e70892 0x189c04a86131336)) (q (w 0x5213ac50109e6 0x9d200ac6bf00ae 0x5ac00d835505d6 0x319c501879a80af) (w 0x9d63038a1d012a 0x1e6c30985a506f5 0x9d409580950d8e 0x6c095c4f30c0e))) (q (q (w 0x92a02bc05702d6 0x2aa0b5c77f068a 0x191c00640ab85da 0x1f3c0558621095a) (w 0xbac3e98501097e 0x3d400d809506aa 0x15c38c816b000e 0x5b44fe401b800e)) (q (w 0x3d202bc00701ea 0x6a055c0070256 0x1dfa00dc0950ac6 0x6ea07ac0d502c6) (w 0x92a095c70f08f2 0x4ae0958345000e 0x140429388f300a9 0x25400387190626)))) (q (q (q (w 0x1c09583ad0fa2 0xefa02ac0950ac6 0x6c633831706a2 0x2e438f412b812a) (w 0x16ec2f440b98256 0x4ae303850101c2 0x13cc0ba40b98172 0x27f41da873882c7)) (q (w 0x25400381630fce 0x2f1a05cc0b9098a 0x1c6406980a90242 0x1c30888cf112e) (w 0x25428081f705d6 0xb740b24121800e 0x143c2d886b70daa 0x4843e78a870e5e))) (q (q (w 0x2e43e887d30342 0x18dc12c825d028e 0x25402a87130036 0xec05540b9800e) (w 0xee12180b900aa 0x112437f405585fe 0x166c2e984390173 0x25423c84e9001a)) (q (w 0xec2d9801b04ae 0x15404a801b04be 0xec2d9860501c2 0x3d422487ce8243) (w 0xec04a80550242 0x266202ac057000e 0x340e5859b06a6 0x184c27483170986)))))) (q (q (q (q (q (w 0x95c23c8be501c2 0xf2a02bc5b30c0a 0x38643e8739069a 0x15401d80570035) (w 0x3842404057812a 0x15c0f580150a4e 0x1c01d852d0036 0x5604a8055056e)) (q (w 0xec00a8b7b0155 0x2542b1814700aa 0x3540f080cb002b 0x287c3be4015802a) (w 0x18dc54d801b802a 0xc5c1bd403b802a 0x25430989ff0b4a 0xec00a86371536))) (q (q (w 0x5da01dc0150f86 0x130c30489150b4a 0x6c00a87c3068a 0xec00a87bd0efa) (w 0x6c0fa87c28037 0x5401d87bd012a 0x3425f87168037 0x181445984ed09ea)) (q (w 0x158c00d80150b66 0xfec42d4015812a 0xee243822c8037 0x5202ac4a90019) (w 0x31c0024057903e 0x2ae0a98b72812b 0x112c24380c91691 0xf1c1cd80f2818f)))) (q (q (q (w 0x1e8a065c05b00d2 0x13ac03440e18526 0x3d619081b7055a 0xb0404084970019) (w 0x54c13d80ab0126 0x10ac210870700de 0x1fec2348503083e 0x12090c71300ae)) (q (w 0xa4c3ce4147817e 0x15fc0f381ad02c7 0x5ec32e41658b06 0x40a0b5c8f10d26) (w 0xf3c1dd416d81da 0x27c37980e712a6 0x5de18f81de82eb 0x5d604f816d02e9))) (q (q (w 0x1bc03482490de5 0x5ac054817702ea 0x130c02b84690696 0x4344842b083e) (w 0x133453c8a93011e 0x45a0bac7130a06 0x1ccc4a9820d0166 0x1bd4037827b00ea)) (q (w 0x5d403ac293013e 0x594281842b083e 0x10f444b41178242 0x45c27f412190aa) (w 0x2ac03b8092822f 0x1be4037827b00ef 0x12b42818205083e 0xa4c3c940938286))))) (q (q (q (q (w 0x24e08b80930157 0x9ec03bc14500ed 0x15c393411780de 0x2a4037816c82cb) (w 0x5ac38786eb013e 0x1ad4345846902ee 0x2a4c0478001098e 0x638984cd14f2)) (q (w 0x404f83ff0e21 0x24c0b285030856 0x1e7418b85d08003 0x15fc11281ad0c82) (w 0x59423480010b06 0x24c38b84ff0126 0x1dc219800c8003 0x12b403bc27b16e6))) (q (q (w 0x4f4383809380de 0x15c07080570276 0x5f40f9816c81c3 0x2fc0b6416b80de) (w 0xb2414b8069000a 0x1c020bac60f0432 0x5ae0db81b502d6 0x1bc04086151361)) (q (w 0x120bdc6f30776 0x2cc05f858d0072 0x13c40bd41bb8152 0x41a0bdc0e70776) (w 0x6ec0bd816d003a 0x15c234817701ce 0x79e09e834b0276 0x160c2bf81ad0449)))) (q (q (q (w 0x6b424581e6835b 0x79e00080e108d2 0x5b20a3c0b3028d 0x17b424140cb8196) (w 0x114c089839b014e 0x39c02d8069078e 0x13ec0658779055e 0x1d2053c13b0986)) (q (w 0x1d627e841f0856 0x11a411281bb014e 0x145a053c0e10916 0x16fc1c1838708b2) (w 0x32e1418bbd0236 0x4d408980690205 0x130c0ef831701ce 0x122c0dd813b08d2))) (q (q (w 0x58c05380e100ea 0x5d203ac1e70002 0x8432c40a78662 0x2ff41e5867108c2) (w 0x19a4141871304d6 0x4f404986f88043 0x1d400080ab0276 0x19044b2871e80eb)) (q (w 0xbb42ed83830202 0x197438e834f042e 0x23c423a845d08c2 0x2a43078713098e) (w 0x4ec16c806f02da 0x11741a783368157 0x5b405480ab08ea 0x4ec16c870f00de))))))) (q (q (q (q (q (q (w 0x3f43bc40ab82ca 0x4ec1fc871081c3 0x403a80ab01c2 0x2ae18f80208003) (w 0x1d402b84690e4e 0x3f438840018002 0x1d438b80750002 0x1d630581008003)) (q (w 0x15c181878d10e6 0x5b40da814681c3 0x472089c60f0046 0x5ac047816d0072) (w 0x8140dd8a9302f6 0xd2c02b855714f2 0x39c0a18469044a 0x38438984ff099a))) (q (q (w 0x40449840e18002 0x14aa080c60f05c2 0x16640c0822f005e 0x144c0d982f7109a) (w 0x1c8c3bc82790c16 0x29a08ec54f12d6 0x474076810102aa 0x5ea070c0e10002)) (q (w 0x7412241358696 0x39c09a811300da 0x4ec2a78057027a 0x3b405381008227) (w 0x4ec0008113023a 0x1d438740a781c2 0x405382090a16 0xc0c17f887280eb)))) (q (q (q (w 0x11a4055800100ae 0xccc27b40a780ea 0x405382e11262 0x2ae0b280a78526) (w 0x82428582bf1049 0xbfc07e82e081c3 0x11a405580e10a16 0x1d60008075014e)) (q (w 0x26f42ab82ff0f85 0x1cfa000c00100ea 0x1d63c2878311fe 0x1264201823d10b5) (w 0xa8417682ef078e 0x10ac4588a790112 0x118c22a808b00c6 0x15aa031c13d04be))) (q (q (w 0x10cc04085b509e2 0x32044c14501f2 0x22425680a7897e 0x89403187070113) (w 0x79402b878d08d2 0x2ae02b80010e26 0x204099861514c1 0x39c1dd84f10866)) (q (w 0xd2c031809f0de6 0x386234822500ae 0x55418582d706d9 0x1c4c07080750ef2) (w 0xbfc224823280eb 0x3843bc815500ea 0x37a03ac0010e26 0x38623a858d06a6))))) (q (q (q (q (w 0xf241e383a506e1 0x384054810300b6 0xe22054c6690a06 0x386263842709f6) (w 0x4061e18271078d 0x2a2089c37114f9 0x2a624584c701c2 0x1ae453780df011d)) (q (w 0x23c33c411d8d6a 0x12741a8810f01be 0x474221861f110e 0x13fc51f84fd084e) (w 0x27c334848b0152 0x22438040a980c6 0x43c17f80b8821f 0x2ac03180ed0152))) (q (q (w 0x423482250e26 0x59c01b406380ea 0xe4022837d03ae 0x116c1c08371077a) (w 0xe6c24180f3087e 0x130c26380e10202 0x29fa01bc0ed0c1e 0x17c0cd81db02d2)) (q (w 0x1ae4537808f0146 0x76a01cca3f0d6a 0x23f41a883c102d2 0xe430f88871532) (w 0xdc27f84fd084e 0x2a403186690916 0x11a411280010e26 0xde03a80ed0156)))) (q (q (q (w 0x110201cc3f90de9 0x9fc2d3839f0bb2 0x1bd40aa803880c7 0x17c0d181d68073) (w 0x1c0c06f81be8173 0x7e40fd82d104c6 0xe94089848281e7 0x8c4131410f8736)) (q (w 0x23c06f80b90422 0x2a44549842b0d4e 0x131c08782530202 0x43e33480630986) (w 0x3cc1d2856f064d 0x1abc352808f110e 0x19f434186810d36 0x10ac213813f0cfe))) (q (q (w 0x18c08784fd09fe 0x11a411280010e26 0x1d4076860f0156 0x5643cd4063806e) (w 0x24bc28b408f85fe 0x7640b4829f04b6 0x19f4022813f03ae 0x117434b8371077a)) (q (w 0x120c21f83cd08b6 0x122c28181010736 0x11626384c30892 0xe6119808f0071) (w 0x1c4c0a180450856 0x183c0558469044a 0x18c01b807501da 0x11600084490cd2)))))) (q (q (q (q (q (w 0x13fc215813b0071 0x18c224804509fa 0xde03a8001006e 0x23f41e880e10235) (w 0xe5c2ed820f07ca 0x2a64230845b0322 0x7fc4128381006a 0x165407c80a90e3e)) (q (w 0x894389870f0e3a 0x122c224866908d2 0x402b80370e4e 0x1c3c0a88710806b) (w 0x3201ac037006a 0x39c25684bf050a 0x11a43838021062e 0x5da01bc20500ae))) (q (q (w 0x11a401b81ad0916 0x1fbc1bc87a2806f 0xb4a01cc44900ae 0x225c090858d033e) (w 0x18ec06583d0808b 0x122c27e84c70c7a 0x2a74040889a80c7 0x2f437f40758dea)) (q (w 0x1d418582e7019e 0x50c25f84ad001a 0x10ac1c18062811f 0xc5c0478063926a) (w 0x19a423480450796 0xe43da848b0892 0xc2c18b88d6808b 0x4443ce864105ae)))) (q (q (q (w 0xe402285830afe 0xd40008713006e 0x72c1358470806f 0x48201cc7b5063e) (w 0x212c33480390f6a 0x23e08a8130808b 0x28a01cc1ad0071 0x6840b4870d0d42)) (q (w 0xbfc175871f117a 0xc5c38887b5029e 0x11403186eb0646 0xe4224871d0646) (w 0x122c0ef884b0cd2 0x15c23487270e42 0xdc00080350e26 0xde04486f8806b))) (q (q (w 0x1c12022c14500ed 0x18e09d813d0126 0x1c1203bc4791501 0x24e20f842b022e) (w 0x202c10682950591 0x2a6061871e8147 0x12055c4f10ee5 0x32061c58b02fa)) (q (w 0x2e1a065c431086e 0x2641e985f90352 0x2dc03440cf826e 0x5345e280ce81c3) (w 0x30ac30780ed09ae 0x2665e580990912 0xe9a067c0fd0f41 0x2cc03440f38726))))) (q (q (q (q (w 0x232080c10b020e 0x140a046c3f308a6 0x33c03184ad0126 0x27b43ff40638e4a) (w 0x24c044878a8127 0x18c10287050e4a 0x1c92049c7f5019e 0x1de3f1809300ee)) (q (w 0x1da049c48916d1 0x1f8a03bc725096e 0x205c03b406380c6 0x18a067c725097a) (w 0x12f43e480cf08de 0x3cc03b40638e4a 0x81c3be406380c6 0xf64075841080ef))) (q (q (w 0x25dc2a0862e819f 0x18a079c14d0cee 0x156c4b34063959a 0x19c035837c821f) (w 0x1c9425e81d280cf 0xe8c011406b80c6 0x183419081b70596 0x25605b80948047)) (q (w 0x1e8a05bc0d50f91 0xcfc3c94111867e 0x50c06e81008227 0x2bf4054849101bb) (w 0x30742dc80548153 0x15625c884f0972 0x2bf43e180a90e3d 0x1bb408940a980d6)))) (q (q (q (w 0x1bb208ac06b0652 0x46e03581178652 0x46c3e5834700ed 0x18c10f80a9022a) (w 0x24a40ad40a980d6 0x18c10f84cb00d6 0x4545cc8778822b 0x1ac088806b067e)) (q (w 0x446054806b0226 0x26a08ac19704a9 0xcd204dc06b15fa 0x2e64031821f16a6) (w 0x444054809b00d6 0x1f0c5a980768137 0x1ac04d811b95fa 0x18c10f81110152))) (q (q (w 0x1ac0f8809b8e52 0x2bf402a87c28153 0x3202ac06b0136 0x1ac25c84a912e2) (w 0x7f460e41118136 0x156c04d84c300d6 0x1dc02a80a90742 0x18c10f806b0222)) (q (w 0x15408880771252 0x18c10f806b0152 0x15425883a880ab 0x16bc3e5409b80c6) (w 0x44c4dd89ed0f82 0x87c57e87c300ee 0x1ac196849300c6 0x18c02a83a90136)))))))) (q (q (q (q (q (q (q (w 0x156031821f01aa 0x1c5a031c26b14cd 0x1f2a035c055006a 0x1c6204dc055006a) (w 0x176c63040a9804a 0x1efc00087bc8223 0x15c3e8411380aa 0xd43ec411d8fee)) (q (w 0x15400a87cb0fca 0x15401a87c28243 0x1e8c02b87948263 0x1f3402b87e48267) (w 0xbbc11f8b3e826b 0x5161998390827f 0x18e18f806311a9 0x1a7442d8a910439))) (q (q (w 0x65c261857a828f 0x53e18f88d50832 0x20920aac80b1475 0x7743e9415982ce) (w 0x58e00a823882b7 0x16a40ce80310b89 0x15c38c40318ab2 0x543e541658e4e)) (q (w 0x5de2ae87ce82d7 0x5da0bdc1790751 0x1541f880551512 0xbfa0bbc055030e) (w 0x5ec54481819036 0x1294079417782ee 0x1f743e881878912 0x394011417782ee)))) (q (q (q (w 0x734544817a8047 0x117c0c686fc8323 0x1f7c1e584ad008a 0x2b402d83e704d6) (w 0x44c1c383c51806 0x53c38d839b097a 0x5dc09a8321063e 0x1543ee80f50f02)) (q (w 0x11407e8796808b 0x1160bd81910fb6 0x404171806d1141 0x3d60c087dc815b) (w 0x1164218191008a 0x1ca02ec05d0e51 0x9402a414f88d2 0x41c070810a82ef))) (q (q (w 0x42e011877e81c3 0x42607683630211 0x22c43798149020d 0x424073847d0986) (w 0x121c22580f7012a 0x14b4022810b0c16 0x17402a814f0213 0x4c039405d88ae)) (q (w 0x114234805d0996 0x4e02a81090a5a 0x5dc02ec4bd02c9 0x7c152410980aa) (w 0x12f4054401f8546 0x112c28340a980aa 0x130c054810b890e 0xbb4031823b0c8a))))) (q (q (q (q (w 0x227c13581ad003e 0x14b440c80d3027e 0x4c18f828308ae 0xc84268414f8212) (w 0x42418f814f0303 0x4e009852d008a 0x1702084c0fd0265 0x121c225860b0b56)) (q (w 0x3f40bb80130f2a 0x47c08887ce8027 0x82c0b38063104a 0x9ac089841b07d6) (w 0x8e418f813f09a2 0x54190815b0a6e 0x4c296804509f2 0x114009800100aa))) (q (q (w 0x2082031c0550a5a 0x37608080dd017e 0x1ca031c0fd00c5 0x402a80630046) (w 0x15429680450026 0x8e26580d88027 0x8a022c30d0f95 0xcac03980a50aae)) (q (w 0xc308804500aa 0x8e02a80130152 0x112031c5dd18e1 0x4c05480030c22) (w 0x155c2ba400380aa 0xcac0018023008b 0xcea001c0550026 0x15406a80030cae)))) (q (q (q (w 0x50c24a80dc8007 0xc30884f90482 0xe0bd80550152 0x154001846900b9) (w 0x414102809e8047 0x254113822a80bb 0x25c034848700ba 0x69434e866317fa)) (q (w 0x7c25e84b90e3e 0xc7c4db826b01a6 0x111c0d684570506 0xc23480230026) (w 0xa00fc82d066a 0x8e00f80550002 0x7c18f802110d9 0x17600184690046))) (q (q (w 0x17404fc1870f01 0x17600180230026 0x138415383170041 0x1e5c24480e7029a) (w 0x4c02e87930ef2 0xc2348023003e 0x4d425b8164803f 0x11a40118055003e)) (q (w 0x250200fc0fd0006 0x121c070803b0252 0x3b402a80130002 0x1a2000c003003e) (w 0x3b4307801308ca 0x7b2009c003003e 0x19b40da812f06c2 0x1224076816d0356)))))) (q (q (q (q (q (w 0x11a400f8143015a 0x7400140218006 0x9cc010401d803e 0x5d4056880b003a) (w 0x400f80ed0286 0x1c6a00ec00308d2 0x320a010c01d0002 0x7c0108013060e)) (q (w 0x1c6a009c0010006 0x400e80130912 0x27b438f40018006 0xe000870f0e22) (w 0x4e3be84730f25 0xd43be89ed0f25 0x7602a80010262 0x39c001814305e9))) (q (q (w 0x130c5ac401f803a 0x3dc04a810b020e 0x7e00f80e70896 0x54c0838ae51495) (w 0xd4009871701ce 0x7e02a8001003e 0x11a400f82210241 0xe200fc05500ae)) (q (w 0x1efc42580870b86 0x72c176881b0d32 0x23543da831f033e 0x4d43cb87df027e) (w 0x423487130f02 0xec402c402180aa 0x198c5fe8097000a 0x5f40cb81cb0d3a)))) (q (q (q (w 0x23543da831f01ce 0x1f1400987170506 0x26c00e877d0f26 0x8400f8487006a) (w 0x15402b84690002 0x112c20885c0803b 0x146a00fc60f01da 0x8615b80bb0956)) (q (w 0x51a00fc01f0039 0x81401b402385de 0xd43c9803780d6 0x7e02a801d003e) (w 0x112c02484110041 0x49c1aa40218c1e 0x2e1c0428079025a 0x11fc12f85f902aa))) (q (q (w 0x134025800d0dfa 0x241138b331802 0x41430788eb0002 0x552004c0ed0286) (w 0x76429481970b32 0x1f6c12f802b0052 0x17e42fa86fd00e2 0x1f741f9808d11e6)) (q (w 0x41402d80010c1e 0x8da01cc0ed0286 0xa6401487db0aca 0x11fc077839b0a36) (w 0x23ac15b80550822 0x50c082805b0c1e 0x5cc3ed403b81da 0x146c015802908de))))) (q (q (q (q (w 0xe401d85f508a6 0x41401087bf0012 0x7407682b70286 0x2600f87970002) (w 0xae000825900c9 0x2600f80090e35 0x23ac3368227014d 0x2438d860f01da)) (q (w 0x482004c01d003e 0x3b40a181050042 0x59400e800908d2 0x7e004805508d2) (w 0x5940a180bf0489 0x1542348009003e 0xdc00e4009803a 0x2424380350f26))) (q (q (w 0x110c00d401f80aa 0x118422e800d0706 0x89438984ad097e 0x6e3df8469056e) (w 0x97c010c0890df9 0x1f7201bc35d006b 0x6c018803985fe 0x43df81d10fb6)) (q (w 0x48410586bb00aa 0x8200dc00108d2 0x400e82a10116 0x2010c01f0f2e) (w 0xe43ed4031806e 0x50412f893701be 0x1a54043867f00be 0x15400087130d32)))) (q (q (q (w 0x1efc23482b7044a 0xc6c01a8354806f 0xc4000802b006e 0x552015c4690242) (w 0xa8c0ea8281032e 0xac107816904ba 0x121c00e801b0042 0x2400f87970002)) (q (w 0x2bba004c01f0e36 0x6e00481570912 0x24c25384b50021 0x6c05980bf000a) (w 0x2a2400140118012 0x2bda001c0090022 0x2645df84dd132a 0x41460080670cea))) (q (q (w 0x135c615814d0002 0x17e424480e70c1e 0x203a00dc4e1049e 0x2efc09b8a3b082a) (w 0xdfa00ecc2b0cea 0x74065802d0102 0x6c33380d1004e 0x30ac12784d70bf2)) (q (w 0x1224001860f1902 0x53407386770022 0x440b2800909c2 0x1542b1805508d2) (w 0x2a4001c0fd0002 0x22f412688548013 0x132c19784cf019a 0x154001815b01ae))))))) (q (q (w 0x4600087b50506 0xa1c1c581e90161 0x4e43a582a90bc6 0xc2200dc00102de) (w 0x44f683eb02b2 0x1ef402a80150472 0x6541b4401d8006 0xbfc1958c67062e)) (q (w 0x7429b814b05ae 0x7600180550002 0x1ef400e844906e5 0xc02a83ad0002) (w 0x1d8012 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,434216),(1,1761333),(2,9798992004),(3,66527433515093),(4,1744949),(5,7969952787936882098216),(6,14631420108),(7,100609676443681),(8,314468205628856779833937944629),(9,524944611811606169759731318825),(10,17114497145),(12,3837283092688661553170),(13,3837377678728344600629),(14,100062538154037),(17,11601851317854077758171511490121417513545970745361),(18,14295179351),(23,14228693133),(30,544991085953605639),(31,117110606323764),(33,1416262035217472893586792406134290453312667689),(34,6752080354657738432599),(35,125908443381812),(40,127008962355252),(41,12483698833),(42,983093),(43,17114521721),(49,38387195238944507204976695),(54,9195003944),(55,9731907624),(57,117659958976566),(58,532376786331014952932709236752),(59,136903425425462),(61,15033172055),(62,117653516058676),(63,7674764365205163180177),(65,16711983316),(69,468410098126192657),(71,7637807833260030664854),(72,35893516918730857462395918892006711334),(79,1035946124009799734),(80,127005875036212),(81,1107986125325435030),(83,14631420061),(85,1031446924644491461),(87,13825712212),(90,10000425012),(91,136353669906519),(92,468430988847120391),(94,15369470139),(96,10537312308),(97,707147614802559121),(98,10000310324),(99,118211795853364),(100,14295408692),(103,74356907868128919269032068),(106,712789),(113,1237124),(116,12282159236),(120,1040453574210543748),(121,1035951623984840919),(122,125909114601568),(125,968374534258720808),(126,193),(132,69277353427008),(134,9076838541687330865192),(135,463922444504473638),(138,8781474434586323853351),(139,16711852072),(140,549711270762787296477539614862),(141,616558217318468843966497824809),(142,1035897191648772182),(145,12684099636),(146,129757876101284),(149,140203102232628),(159,571992890495377453),(162,1040457422635458773),(168,1581239),(174,117661972742198),(175,135800693096500),(176,75323526479940),(177,117661972283513),(178,85770363674710),(181,116556689252436),(188,1843414),(189,1753184),(191,95118829191208),(192,69820151992636553837338664),(193,90718635196456),(194,125905154768936),(195,15436882135),(196,4361171204643180596307672125546631),(197,125905692565556),(199,125905155432500),(201,1026915284114505769),(211,5903633724904821522472),(214,69826169716801),(215,100617059360808),(216,70124560519167615516966952),(218,100616522227752),(219,127005875298344),(220,8523413693776159121509),(222,117658280968276),(224,2029376056180804206596),(225,14362001492),(226,972895726945312901),(227,70126183859667699789512744),(228,2251609940123412383380589655678985),(231,3837377684225969987616),(233,136353804877944),(240,15101247574),(241,2040021),(247,8302016736649750872224),(248,17114800168),(256,7896161332229927927872),(258,6510092305),(260,125354795540585),(262,12483674284),(266,4685968447310448222249),(269,15503425656),(272,17047396478),(273,66526292647977),(274,7181353014),(276,468400752277372933),(282,7969957296484513882198),(283,8560320694376492990597),(284,139652339761278),(288,14363033756),(291,8781690636508180676660),(296,968361890748178567),(304,117661972430864),(306,16711860310),(307,35738289020960),(308,11879702568),(311,1031441976639930454),(315,959367334869762088),(318,7896161326732369379369),(326,100059853537332),(327,12282388532),(328,1108003718585311284),(333,124807187431476),(334,33551455035463848864268334),(341,11007057972),(344,97867541938228),(345,846774597487591476),(346,103365100077108),(349,1108003718115483700),(354,104465886920854),(362,12953510045),(364,702640713217089569),(368,1026926276277772352),(369,100615448461398),(372,15638241320),(376,1107986123714625588),(377,3910984495093021786156),(380,4685936917166730780727),(381,842263300809064500),(382,12685107252),(383,15504023764),(384,117110270623796),(391,100616924201000),(392,12684861492),(404,16712015912),(405,126458199482470),(407,69825297080375),(409,127008962699471),(411,69825297276990),(412,2039893),(416,1031442526463107124),(428,31435871794158843229233184),(431,103363018915880),(439,257522661737861847470404304962),(443,81922609545268),(454,16644743255),(455,4464575972337149878289),(458,1062975419294580776),(460,8412688192243149996164),(468,15034138720),(469,135252212342836),(470,7896161326732369788982),(473,4095636594410358423596),(494,117110606028852),(506,954863736451006548),(532,53331481591825),(535,6936444201607079952436),(551,571992889958408224),(554,436884902143926289),(561,436884902009708561),(565,55531041792036),(573,999917878962077846),(578,3837377666631099293704),(581,8523620431),(593,14363041878),(599,11946663988),(610,17114521652),(616,70126220505421030774784055),(635,113262583849024),(644,4685909879623900274705),(648,12282208308),(656,103366039478324),(659,125358688600164),(667,117661972824128),(671,572013783833829438),(675,16711983329),(676,126451958202455),(700,1107994922022248500),(707,105557411676212),(710,477428294980108294),(713,968374536339898420),(730,7674624745370176069774),(736,1745102),(751,103366375276596),(752,118211795779636),(754,97868145918004),(756,12685000756),(760,124807187562548),(761,124805576818740),(767,118208037281844),(780,16712007895),(784,17114177588),(788,118207835955252),(803,17114456236),(811,1843284),(812,1769950938648330244),(823,125906363392052),(835,140202631921716),(849,9113736533434378256436),(853,11007139892),(856,10537295924),(859,3837377684775725506565),(862,10000048213),(867,1581108),(873,490934144717955118),(878,116556286443604),(900,139647976980564),(905,67),(917,1144031967391498361),(928,1148554259388268664),(964,234199826416320516),(986,571987392802971689),(989,1144039658134085701),(1025,16644743288),(1029,12819292332),(1040,10134519894),(1059,9999908916),(1068,1116974629257904180),(1091,69825498669118),(1094,17114800344),(1103,571992890495352870),(1107,572010484829143110),(1109,572008834085085206),(1112,53332622712849),(1114,234198726703366148),(1120,6778691666),(1125,628940642424331266672850813070),(1129,3837377660034230853670),(1132,69822679752751),(1136,1026926273861558336),(1141,1108005919353659542),(1144,6778691604),(1151,1026920776303419446),(1157,127558718603428),(1178,468427692124217361),(1179,454892702644117512),(1245,463926292795285545),(1262,707147614802550920),(1270,4685936901221664596009),(1277,69825498669088),(1289,32040260844939413081341956),(1290,69825296998447),(1311,69825297129531),(1316,468427692124020744),(1324,69826370822199),(1329,932341890627543180),(1330,127008023109777),(1340,6510190624),(1346,468430992873914404),(1369,3837386668332997222436),(1374,468427692862636064),(1382,2040023),(1406,2040039),(1410,56631157776469),(1449,38387195238940657437827113),(1464,571992890495352854),(1481,118760477474949),(1515,82473305383048),(1540,136903760986196),(1551,572017632325853246),(1584,55531042127892),(1592,572008833883758630),(1599,38387232159441056772317225),(1606,38387232159450402621153321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751668 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xcdc1d98405114d 0x27b418f832f0c8a 0x1c00884cb027e 0x411c87b5003a) (w 0x241d483ad002a 0x5ea004c0550006 0x24008c4f90006 0x1c6400181bc8013)) (q (w 0x10a4011401d8006 0x118c4fd844f05da 0xea40008713027a 0x125411a401f8006) (w 0x1844072801f04c2 0xc22b81630fa6 0x2416a820100aa 0x7422b824100aa))) (q (q (w 0x832008c0110006 0x10cc2da880b011e 0x94008401d8102 0x9b408a401f80aa) (w 0x1f0c00e85bd021e 0x22c413082ff015e 0x50c00480e50996 0x1f2c1d480010482)) (q (w 0x1c00f8003002a 0x72200ec0550022 0x24dc4698c1f0a7e 0xbbc27f8353069e) (w 0x28fc00e87c10036 0xadc00183a90996 0x543e580010012 0x44003801f0f8a)))) (q (q (q (w 0x1c32b401b80aa 0x4600d80550022 0xc00481510401 0x158c02a801f0022) (w 0x242a000c00100aa 0x40c282e90be6 0xc7c0d080908007 0x121c387871f0013)) (q (w 0x12f42348165097a 0x20403f88ca8023 0x39c21980ab0292 0x158c00889350dea) (w 0x1b1c06481450006 0x170425484bd018e 0x402b85e10702 0x2c0af80ce8007))) (q (q (w 0x112c24380c9030a 0x1f72005c0010682 0x1e5c3c087e50012 0x12c424381450006) (w 0x170400580570952 0xbc2001c0010d8e 0xc307800b81da 0x1c92001c0010192)) (q (w 0xe00184bd159a 0x19c412e82290cb1 0xa2404e80db0086 0x16a444f82c3074a) (w 0x8542d381a118fe 0x4618f85630e26 0x40018025008d 0xc0f188028007))))) (q (q (q (q (w 0x417e80bc8007 0x7600080468037 0x430780c90015 0x7e13481b08017) (w 0x9a40d880b50009 0x17cc2f482fd0066 0x165448583950be2 0x8600082e9030a)) (q (w 0x8e002806d038d 0x42013c5591565 0x298c006402b835a 0x17dc29484bf005e) (w 0x54c17d82b300a6 0xc0608311095a 0x1c1c39380010b2a 0xc00a802b071e))) (q (q (w 0x165409286ab0e3e 0x2774383400d8002 0xa04002889f01d6 0x406084af0d62) (w 0xb40158726805b 0x9c0eb825f00b6 0x9e2b180150342 0x1c7c2ff80c10185)) (q (w 0x47428488210e02 0x63c17f8001004e 0x4001800d02ce 0x4355870e801b) (w 0x30435880c2804f 0x22c379870f0002 0x158c073802702ce 0x54c128400d801a)))) (q (q (q (w 0x63c00282050e0a 0x406086ab0d62 0x36010800d0e4a 0x543ec801104dd) (w 0x343eb877f0fa6 0x8a006c0210006 0xaac2f482fd003e 0x1a8c086890b0be2)) (q (w 0x417481850006 0x50c49a8074803f 0x13dc25f83170702 0x17dc0d082bd0a52) (w 0x494159879b0502 0x1c4406081230b2a 0x702010c0010d8e 0x2e40eb858d00c2))) (q (q (w 0x1e6a011c0010342 0x840b3802305fe 0x1b1c3ce80030f26 0x158c2458001051a) (w 0x1f2010c109003e 0x8600680210002 0x3401086c70f41 0x13442a4400d8002)) (q (w 0x15242b2831f191a 0xc13e8b530ac6 0x88c3e5402188d2 0xc00a801f0042) (w 0xc05b4021801a 0x1e4a010c021001a 0x400186c701aa 0x20a006c021001a)))))) (q (q (q (q (q (w 0x992006c00d0006 0x1224004402181aa 0x1efc0b5801f02f2 0xc3638793001a) (w 0x91c0bc40098002 0xc00d820d0b6e 0x1f0c00dc00100a2 0x1efc2a387c90012)) (q (w 0xac2004c00d0006 0x415a40238002 0xb600080b4804f 0xa3a017c0010189) (w 0x40c540318002 0xd6000818e8067 0x211a01bc0010621 0x442c40398002))) (q (q (w 0x10e00085de8077 0x1782023c00105e1 0x42f240498002 0x13600085e88097) (w 0x10ba028c0010bfd 0x431040538002 0x15e00084c480ab 0x148202cc00105e5)) (q (w 0x4314405d8002 0x18600088b480bf 0x1e22032c0010cdd 0x428840678002) (w 0x1ae000858680d3 0x1aaa036c0010d0d 0x435840718002 0x1e600083dc80eb)))) (q (q (q (w 0x15e203ec0010b25 0x4180407f8002 0x20e00083768103 0x322042c0010181) (w 0x400c40878002 0x226000829a8033 0x60a045c0010141 0x4007408d8002)) (q (w 0x23e000817e801f 0xfa048c0010575 0x41af403f8002 0x25600083aa8127) (w 0x3ea04bc001061d 0x413b40998002 0x276000812a8137 0x1f8a000c0010521))) (q (q (w 0x14b40c387df0022 0x2406a817b159a 0x1e5a008c01f001a 0x3f40bd8011030e) (w 0x1f92008c52d001a 0x14b40bd809d030e 0x3d2008c011001a 0x3ca008c011001a)) (q (w 0x78424484a50036 0xd411b401b81aa 0x39c27088eb01e2 0x182c19985650912) (w 0x2400d8010803f 0x14b4006809e8013 0x7c3c240118012 0x2400687810022))))) (q (q (q (q (w 0x26004800302ba 0x1f22006c02103a5 0xcc051401182d6 0xb8c048804d0086) (w 0x24307846900ca 0x360b1800c8037 0x1c5a00dc01b0039 0x354004800300d2)) (q (w 0x2e4c1cc40038036 0x21c024848701ce 0x1c5a004c0030896 0x1f0c0098a65015e) (w 0x69a009c77d0056 0x1440428143011a 0x1c5c00dc0e700e2 0x1f22009c0090026))) (q (q (w 0x4e0e180130012 0x4c3c980090f29 0x1efc00487cc8027 0x17400240138026) (w 0x624041401d80f2 0x183c01880470086 0x115412b86f90292 0x25c1ab82eb06b6)) (q (w 0x3c00083171016 0x4c00580f90c1e 0x14641c286d2803f 0xd641ae831b150a) (w 0x1f442a8850f06ae 0x26c17180470c1a 0x59c04387cf001e 0xc01f82eb0102)))) (q (q (q (w 0x3945eb86fa8067 0x64c1ae802904be 0xfc02582eb0066 0x3c01880870102) (w 0x13400e40298006 0x202c16281af036a 0x1f5a00ec031012e 0x4c00f87bd0052)) (q (w 0x1efc00587cc803f 0x1e5200fc013003e 0x4c00f87930016 0x4e14e8a588017) (w 0x13ec00c401f80b2 0x23044788445066e 0xa6001871c8033 0x2af446c836f003d))) (q (q (w 0xd6c1ab826714f2 0x7e1c3831f110e 0xb6403786bd0205 0x6c014801f0276) (w 0x2c38981ad01ce 0xa400d870e8053 0x12b453280a68053 0xc38e86ff0fce)) (q (w 0xe1c00c801e8067 0x1c4c284831f0066 0xa400581ad0056 0x24d406186f28033) (w 0x1c3c028808511fe 0xa400c800301ce 0x6c10440198016 0x642b180190006))))))) (q (q (q (q (q (w 0x7e01b80528033 0x19a014c01b0e35 0x5c45b882bd007a 0x116c230846b0bc6) (w 0xc3ed831f070e 0x2c00c87810052 0xa610980588033 0x40c382805b1491)) (q (w 0x14404281430186 0xc07387ed070e 0x6e400240338e4a 0xdc03a80930112) (w 0x154c3fa80850ac2 0x1fd410d80030fda 0xc3f680330aa6 0x6600c87e30016))) (q (q (w 0x1e6417088e1003d 0x6400587a10006 0xa200cc0190e22 0xd6c1ab8a3f142a) (w 0xc407c82c9062e 0x832007c00f0c1e 0x17c01382e5011e 0x1340498005005a)) (q (w 0x183c04c80010122 0x3fc22881188003 0x11ec241804f0406 0x1fc02180050326) (w 0x254023804d005e 0xc307809100fa 0x3e4034800f0986 0x6415b82250002)))) (q (q (q (w 0x415b806a8003 0x20840d340018032 0x21401b80750126 0x3182002c7190286) (w 0x176402086b700ce 0x190c19b88ab18e2 0x143e7855f063e 0x43eb800b0f2a)) (q (w 0xac009400f8006 0x113c13381cf00b2 0x221c3e987a906ae 0xc3e7855f063e) (w 0x67c0308a128027 0x2dc416180170516 0x5e18f80d301c6 0x1254082838702c1))) (q (q (w 0x133400984fb002e 0x5243e7855f001e 0x115c00285090df6 0x1f5c00587cd0f2a) (w 0xc00080850fa6 0x1c62002c0010e32 0x4002877f00d2 0x994566800181fa)) (q (w 0xbe43d040018002 0x1600084cb004a 0x11a429b831f00c5 0x14005c0010996) (w 0x3e1c68000800b 0x14dc3e1831f0301 0x14007800108d2 0x1ca002c00101aa))))) (q (q (q (q (w 0xfd2009c469008a 0x20c1658023011a 0xcac04581b70c1a 0x1cc01280310026) (w 0x72009c0d508d2 0x1f243c5809b01d2 0x1400080d50026 0x1e4a009c117000b)) (q (w 0x132c00986dd05f2 0x11a400280210c22 0x45c03b40138002 0x1423480210026) (w 0x16c24240058002 0x12541ce81050766 0xcdc0cc80d308da 0xc7c63888ab183e))) (q (q (w 0x1a40a180730016 0x11a42938a3f0abe 0x3c3c987c9000a 0xc00084cb01aa) (w 0x3c06a82410072 0x78c005c00108d2 0x11a4010811a801f 0x4002800b001e)) (q (w 0x1e4c582879a800b 0x2c57e800f000a 0x1607e80010996 0x6002807b0001) (w 0x53425984a503dd 0x13e40bd80010912 0x2425140018002 0x1b425c8740800b)))) (q (q (q (w 0x9401d80010ffe 0x592002c457000a 0x4406a800d0036 0x1ffa004c001000a) (w 0x44006800900ae 0x1702002c001000a 0x882004c0550c8e 0x186411c400b8002)) (q (w 0x400283290016 0x1e8a002c00503e2 0x714383400b81fa 0x112c2438399040a) (w 0x1f9439580030002 0x78c3ff400d8002 0x2c0008709001a 0x3022004c0090002))) (q (q (w 0x1f2c008888d1376 0x140b586dd0f82 0x4403b80030002 0x2632b80010012) (w 0x1eec00f400b88ae 0x2400087ef0abe 0x1c0b28003000a 0x2400087ef0abe)) (q (w 0x43ff8003000a 0x543eb80570003 0x2406a800b0002 0x90672) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h15 h28 h36 h44 h58 h59 h62 h64 h76 h79 h81 h92 h100 h110 h120 h122 h126 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751668 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1060 85),(R u37 Z1961 37),(R u121 Z3028 121)⟩,⟨(R u79 Z335 79),Z1235,Z2221,Z3471⟩,⟨(R u76 Z606 76),Z1537,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3911⟩,⟨Z922,Z1712,(R u37 (R u21 Z2719 21) 37),Z4056⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1105 85),(R u36 Z2016 36),(R u57 Z3118 57)⟩,⟨(R u65 Z434 65),Z1305,(R u101 Z2317 101),Z3545⟩,⟨(R u110 Z713 110),Z1562,Z2583,(R Z3955 u14 14)⟩,⟨Z945,(R u36 Z1773 36),(R u126 Z2796 126),Z4076⟩⟩,⟨⟨(R u1 Z102 1),(R Z1154 u151 151),(R u57 Z2067 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z497 76),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u110 Z2377 110),Z3690⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R u79 Z1596 79),Z2639,Z4015⟩,⟨(R Z983 u81 81),(R u36 Z1831 36),Z2850,Z4116⟩⟩,⟨⟨(R u36 Z157 36),(R Z1205 u56 56),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3325⟩,⟨(R u76 Z542 76),(R u85 Z1481 85),(R u79 Z2415 79),Z3866⟩,⟨(R u21 (R u1 Z842 1) 21),Z1635,(R u36 Z2663 36),Z4035⟩,⟨Z1021,(R u101 Z1901 101),(R u57 Z2927 57),Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1068 85),(R u101 Z1985 101),(R u121 Z3038 121)⟩,⟨(R Z378 u136 136),(R u57 Z1248 57),(R u76 Z2256 76),Z3491⟩,⟨(R (R u76 Z615 76) u92 92),(R u126 Z1541 126),(R u110 Z2476 110),(R Z3941 u14 14)⟩,⟨Z926,(R u36 Z1727 36),(R u101 (R u85 Z2745 85) 101),Z4060⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1109 85),Z2026,(R u126 (R u121 Z3137 121) 126)⟩,⟨Z459,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u126 (R u110 Z2361 110) 126),Z3560⟩,⟨(R u79 Z760 79),Z1580,(R Z2592 u122 122),Z3981⟩,⟨Z957,Z1785,Z2824,Z4083⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1166 85),(R u57 Z2080 57),(R Z3258 u128 128)⟩,⟨(R u76 Z501 76),(R Z1390 u92 92),Z2387,Z3769⟩,⟨(R u79 (R u76 Z808 76) 79),Z1601,Z2644,Z4020⟩,⟨Z989,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u120 Z2892 120),Z4121⟩⟩,⟨⟨(R u76 Z175 76),(R u120 Z1215 120),Z2170,Z3352⟩,⟨(R u76 Z546 76),Z1496,Z2420,Z3872⟩,⟨Z894,(R Z1656 u128 128),Z2677,Z4040⟩,⟨Z1028,(R u37 Z1908 37),(R u121 Z2936 121),Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1077 21),(R u101 Z1995 101),Z3052⟩,⟨Z403,(R u121 Z1268 121),(R u76 Z2265 76),Z3505⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u126 Z1545 126),Z2511,(R Z3946 u14 14)⟩,⟨(R Z930 u81 81),Z1755,(R (R Z2775 u56 56) u62 62),Z4066⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1130 21),Z2046,(R u121 Z3150 121)⟩,⟨(R (R Z481 u12 12) u14 14),(R (R Z1338 u92 92) u122 122),(R u126 (R u110 Z2367 110) 126),Z3613⟩,⟨(R u79 Z771 79),(R u79 Z1585 79),Z2610,Z3990⟩,⟨Z968,Z1811,(R Z2830 u56 56),Z4090⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1170 85),(R u121 Z2102 121),(R Z3262 u128 128)⟩,⟨Z510,(R u21 Z1449 21),Z2399,Z3816⟩,⟨(R u79 Z813 79),Z1614,Z2649,Z4025⟩,⟨Z1001,(R u37 (R Z1888 u5 5) 37),(R u120 Z2908 120),Z4126⟩⟩,⟨⟨(R Z190 u100 100),Z1220,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3424⟩,⟨(R u79 Z551 79),(R (R Z1524 u14 14) u62 62),(R u79 Z2426 79),Z3901⟩,⟨Z899,(R u37 (R u1 Z1666 1) 37),(R u120 Z2684 120),Z4044⟩,⟨(R Z1039 u92 92),(R u110 (R u101 Z1936 101) 110),(R u121 Z2940 121),Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1083 21),(R u101 Z1999 101),(R (R Z3102 u92 92) u122 122)⟩,⟨(R u1 Z408 1),(R u121 Z1280 121),(R u37 Z2287 37),Z3521⟩,⟨(R Z669 u69 69),Z1554,(R (R Z2563 u58 58) u178 178),(R Z3951 u14 14)⟩,⟨Z941,(R Z1761 u100 100),(R u120 Z2792 120),Z4071⟩⟩,⟨⟨Z88,(R u21 Z1141 21),(R u120 Z2053 120),Z3225⟩,⟨Z491,Z1355,(R u126 (R u110 Z2372 110) 126),Z3665⟩,⟨(R u79 Z776 79),(R u79 Z1589 79),(R (R Z2618 u59 59) u179 179),Z4001⟩,⟨Z972,(R u36 Z1819 36),(R u120 Z2840 120),Z4098⟩⟩,⟨⟨Z139,Z1187,Z2126,Z3319⟩,⟨(R (R Z533 u12 12) u15 15),(R u21 Z1462 21),Z2411,Z3823⟩,⟨(R u76 Z820 76),(R (R Z1630 u64 64) u160 160),Z2656,Z4029⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1894 101),(R u57 Z2923 57),Z4132⟩⟩,⟨⟨Z293,(R u120 Z1226 120),Z2217,Z3445⟩,⟨(R u79 Z557 79),(R u126 Z1530 126),Z2435,Z3907⟩,⟨Z904,(R u101 (R u65 Z1692 65) 101),(R Z2697 u100 100),Z4050⟩,⟨(R u21 Z1046 21),(R u110 (R u101 Z1940 101) 110),(R u121 Z2944 121),Z4157⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1062 85),(R u37 Z1969 37),(R u121 Z3029 121)⟩,⟨(R u79 Z344 79),(R u57 Z1239 57),Z2222,Z3472⟩,⟨(R (R u76 Z612 76) u92 92),Z1538,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3913⟩,⟨Z923,(R u36 Z1723 36),(R u37 (R u21 Z2720 21) 37),Z4057⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1106 85),(R u36 Z2018 36),(R u57 Z3124 57)⟩,⟨(R u65 Z441 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u110 Z2356 110),Z3546⟩,⟨(R u110 Z715 110),Z1566,(R Z2588 u122 122),(R Z3956 u14 14)⟩,⟨Z946,(R u36 Z1774 36),(R u126 Z2797 126),Z4078⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1156 85),(R u57 Z2070 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z498 76),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2382,Z3752⟩,⟨(R u79 (R u76 Z804 76) 79),Z1597,Z2641,Z4017⟩,⟨(R Z984 u81 81),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2858,Z4117⟩⟩,⟨⟨(R u36 Z160 36),(R Z1206 u56 56),(R u110 Z2154 110),Z3326⟩,⟨(R u79 (R u76 Z543 76) 79),(R u85 Z1482 85),Z2416,Z3868⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1653 u92 92),(R u36 Z2667 36),Z4036⟩,⟨Z1022,(R u101 (R Z1904 u69 69) 101),(R u57 Z2928 57),Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1073 85),(R u101 Z1986 101),(R u121 Z3039 121)⟩,⟨Z389,(R u57 Z1251 57),(R u76 Z2259 76),Z3495⟩,⟨(R (R u76 Z616 76) u92 92),(R u126 Z1542 126),(R Z2486 u128 128),(R Z3943 u14 14)⟩,⟨Z927,(R u36 Z1728 36),(R u101 (R u85 Z2746 85) 101),Z4062⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1110 85),(R u36 Z2029 36),(R u126 (R u121 Z3138 121) 126)⟩,⟨Z469,Z1322,(R u110 Z2362 110),Z3601⟩,⟨(R u79 Z765 79),(R u79 Z1582 79),(R Z2593 u122 122),Z3983⟩,⟨Z959,Z1791,Z2826,Z4084⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1167 85),(R u121 Z2093 121),(R Z3259 u128 128)⟩,⟨Z502,(R Z1391 u92 92),Z2388,Z3773⟩,⟨(R u79 (R u76 Z809 76) 79),Z1606,Z2645,Z4021⟩,⟨Z990,(R u37 Z1873 37),(R u120 Z2898 120),Z4123⟩⟩,⟨⟨(R u76 Z178 76),(R u120 Z1217 120),Z2188,Z3412⟩,⟨(R u76 Z547 76),Z1500,(R u79 Z2421 79),(R Z3896 u14 14)⟩,⟨Z896,(R (R Z1657 u92 92) u128 128),(R u120 Z2678 120),Z4041⟩,⟨Z1031,(R u101 Z1932 101),(R u121 Z2937 121),Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1078 21),(R u101 Z1996 101),(R (R Z3099 u122 122) u128 128)⟩,⟨Z404,(R u121 Z1271 121),(R u76 Z2268 76),Z3506⟩,⟨(R u79 Z645 79),(R u126 Z1546 126),(R u121 Z2516 121),(R Z3947 u14 14)⟩,⟨(R Z932 u81 81),Z1757,(R (R Z2777 u56 56) u62 62),Z4068⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1131 21),(R u120 Z2047 120),(R u126 (R u110 Z3204 110) 126)⟩,⟨(R u76 Z486 76),(R Z1339 u122 122),(R u126 (R u110 Z2369 110) 126),Z3651⟩,⟨(R u79 Z772 79),Z1586,Z2613,Z3995⟩,⟨Z969,(R Z1813 u100 100),(R u120 Z2837 120),Z4092⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1171 85),(R u121 Z2106 121),Z3263⟩,⟨Z512,(R u21 Z1452 21),(R Z2406 u15 15),Z3817⟩,⟨(R u76 Z814 76),Z1620,(R u36 Z2650 36),Z4026⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1889 101),(R (R u120 Z2909 120) u128 128),Z4127⟩⟩,⟨⟨Z284,(R u120 Z1221 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3425⟩,⟨Z554,(R (R Z1525 u14 14) u62 62),(R u79 Z2427 79),Z3902⟩,⟨Z900,(R u37 (R u1 Z1672 1) 37),(R u120 Z2686 120),Z4045⟩,⟨(R Z1040 u92 92),(R u101 Z1937 101),(R u121 Z2941 121),Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1085 21),(R u101 Z2000 101),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨(R u1 Z414 1),(R Z1282 u81 81),(R u37 Z2290 37),Z3522⟩,⟨Z705,Z1557,(R (R Z2565 u58 58) u178 178),(R Z3952 u14 14)⟩,⟨Z942,Z1765,(R u126 (R u120 Z2793 120) 126),Z4072⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1142 21),(R u120 Z2057 120),Z3227⟩,⟨Z492,Z1358,(R u110 Z2373 110),Z3666⟩,⟨Z777,(R u79 Z1591 79),(R (R Z2619 u59 59) u179 179),Z4003⟩,⟨Z979,(R u36 Z1821 36),(R u120 Z2841 120),Z4102⟩⟩,⟨⟨Z141,Z1188,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3321⟩,⟨(R (R Z534 u12 12) u15 15),(R Z1470 u157 157),(R u79 Z2412 79),Z3824⟩,⟨(R u76 Z821 76),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u36 Z2657 36),Z4031⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1895 101),(R u57 Z2924 57),Z4133⟩⟩,⟨⟨(R Z298 u69 69),(R u120 Z1227 120),Z2218,Z3446⟩,⟨Z558,Z1532,Z2444,Z3908⟩,⟨Z906,(R u101 (R u65 Z1698 65) 101),Z2700,Z4052⟩,⟨(R u21 Z1050 21),Z1958,(R (R u121 Z2945 121) u122 122),Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1064 85),(R u37 Z1970 37),(R u121 Z3036 121)⟩,⟨(R u79 Z346 79),(R u57 Z1242 57),Z2252,Z3488⟩,⟨(R u76 Z613 76),(R u126 Z1539 126),(R u110 Z2463 110),Z3915⟩,⟨Z924,(R u36 Z1724 36),(R u101 (R u85 Z2736 85) 101),Z4058⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1107 85),Z2020,(R Z3129 u62 62)⟩,⟨(R u65 Z447 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u126 (R u110 Z2358 110) 126),Z3548⟩,⟨(R u110 Z716 110),Z1571,(R Z2589 u122 122),(R Z3958 u14 14)⟩,⟨Z954,(R u36 Z1775 36),Z2806,Z4081⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1157 85),(R u57 Z2074 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z499 76),(R Z1388 u92 92),Z2383,Z3756⟩,⟨(R u79 Z805 79),(R u79 Z1598 79),Z2642,Z4018⟩,⟨(R Z985 u81 81),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u120 Z2886 120),Z4118⟩⟩,⟨⟨(R Z162 u12 12),Z1213,(R u110 Z2161 110),Z3327⟩,⟨(R u79 (R u76 Z544 76) 79),(R u85 Z1487 85),(R u79 Z2417 79),Z3870⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1654 u92 92) u128 128),(R u120 Z2674 120),Z4037⟩,⟨Z1025,Z1905,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1987 101),(R u121 Z3040 121)⟩,⟨Z400,Z1256,Z2261,Z3500⟩,⟨(R (R u76 Z617 76) u92 92),Z1543,Z2488,(R Z3944 u14 14)⟩,⟨Z928,Z1729,Z2753,Z4064⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1111 85),(R Z2035 u56 56),(R u121 Z3143 121)⟩,⟨Z479,(R (R Z1336 u92 92) u122 122),(R u126 (R u110 Z2365 110) 126),Z3602⟩,⟨(R u79 Z766 79),Z1583,Z2594,Z3985⟩,⟨Z962,Z1808,(R Z2827 u56 56),Z4086⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1168 85),(R u121 Z2096 121),(R Z3260 u128 128)⟩,⟨Z504,(R Z1392 u92 92),Z2390,Z3774⟩,⟨(R u79 (R u76 Z810 76) 79),Z1608,Z2646,Z4023⟩,⟨Z992,(R u37 Z1879 37),(R (R u120 Z2906 120) u128 128),Z4124⟩⟩,⟨⟨(R u76 Z181 76),(R u120 Z1218 120),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3415⟩,⟨(R u76 Z548 76),Z1501,(R u79 Z2424 79),Z3898⟩,⟨Z897,(R (R Z1658 u92 92) u128 128),(R u120 Z2680 120),Z4042⟩,⟨(R Z1036 u92 92),(R u110 (R u101 Z1933 101) 110),(R u121 Z2938 121),Z4145⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u21 Z1080 21),(R u101 Z1997 101),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨Z405,(R u121 Z1274 121),(R Z2270 u100 100),Z3517⟩,⟨(R u79 Z647 79),Z1547,Z2541,(R Z3948 u14 14)⟩,⟨(R Z934 u81 81),Z1758,(R u126 (R u120 Z2790 120) 126),Z4069⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1133 21),(R u120 Z2051 120),(R (R u126 (R Z3206 u122 122) 126) u128 128)⟩,⟨(R u76 Z488 76),(R (R Z1340 u92 92) u122 122),(R u110 Z2370 110),Z3661⟩,⟨(R u79 Z773 79),(R u79 Z1587 79),(R (R Z2615 u59 59) u179 179),Z3997⟩,⟨Z970,(R Z1814 u100 100),(R u120 Z2838 120),Z4093⟩⟩,⟨⟨(R u65 Z129 65),Z1180,Z2112,Z3317⟩,⟨Z528,(R u21 Z1456 21),(R Z2408 u15 15),Z3820⟩,⟨(R u76 Z815 76),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2651,Z4027⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1890 101),(R (R u120 Z2910 120) u128 128),Z4128⟩⟩,⟨⟨Z287,(R u120 Z1223 120),Z2201,Z3427⟩,⟨(R u79 Z555 79),Z1527,(R u79 Z2428 79),Z3903⟩,⟨Z901,(R u37 (R u1 Z1677 1) 37),Z2688,Z4047⟩,⟨(R Z1041 u92 92),(R u101 Z1938 101),(R u121 Z2942 121),Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1103 85),Z2009,Z3105⟩,⟨(R u1 Z420 1),Z1288,(R (R Z2299 u46 46) u173 173),Z3524⟩,⟨(R u110 Z706 110),Z1558,(R (R Z2567 u58 58) u178 178),(R Z3953 u14 14)⟩,⟨Z943,(R u36 Z1770 36),(R u126 (R u120 Z2794 120) 126),Z4073⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1143 21),(R Z2059 u100 100),Z3231⟩,⟨Z495,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u126 (R u110 Z2374 110) 126),Z3668⟩,⟨Z797,Z1592,Z2627,Z4006⟩,⟨Z980,(R u36 Z1822 36),(R u120 Z2842 120),Z4114⟩⟩,⟨⟨(R u36 Z148 36),Z1193,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3322⟩,⟨(R u79 (R u76 Z539 76) 79),(R u85 Z1475 85),Z2413,Z3825⟩,⟨(R u76 Z822 76),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u36 Z2661 36),Z4033⟩,⟨Z1016,(R u101 Z1896 101),(R u57 Z2925 57),Z4134⟩⟩,⟨⟨(R u79 Z331 79),(R u120 Z1228 120),Z2219,Z3469⟩,⟨(R u76 Z593 76),(R u126 Z1533 126),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3909⟩,⟨Z908,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2710 21) 37),Z4054⟩,⟨(R u21 Z1057 21),(R u37 Z1959 37),(R u121 Z3026 121),Z4161⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1066 85),(R u37 Z1972 37),(R u121 Z3037 121)⟩,⟨(R Z349 u69 69),(R u57 Z1245 57),(R u76 Z2253 76),Z3489⟩,⟨(R (R u76 Z614 76) u92 92),Z1540,(R u110 Z2472 110),Z3917⟩,⟨Z925,(R u36 Z1726 36),(R u101 (R u85 Z2742 85) 101),Z4059⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1108 85),(R u36 Z2022 36),(R u126 (R u121 Z3132 121) 126)⟩,⟨Z455,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u110 Z2359 110),Z3550⟩,⟨Z718,(R Z1574 u15 15),(R Z2591 u122 122),(R Z3960 u14 14)⟩,⟨Z956,Z1782,Z2823,Z4082⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1159 85),(R u57 Z2076 57),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u76 Z500 76),(R Z1389 u92 92),Z2385,Z3757⟩,⟨(R u79 Z806 79),(R u79 Z1599 79),Z2643,Z4019⟩,⟨(R Z988 u81 81),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u120 Z2889 120),Z4119⟩⟩,⟨⟨(R u76 Z172 76),Z1214,(R Z2167 u122 122),Z3328⟩,⟨(R u79 (R u76 Z545 76) 79),(R u85 Z1488 85),(R u79 Z2418 79),Z3871⟩,⟨Z883,(R (R Z1655 u92 92) u128 128),Z2675,Z4039⟩,⟨Z1027,(R u37 Z1906 37),(R u121 Z2935 121),Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1076,(R u101 Z1988 101),(R u121 Z3041 121)⟩,⟨Z401,(R u121 Z1265 121),(R u76 Z2262 76),Z3501⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u126 Z1544 126),(R u57 Z2490 57),(R Z3945 u14 14)⟩,⟨Z929,Z1732,(R (R Z2774 u56 56) u62 62),Z4065⟩⟩,⟨⟨(R u65 Z68 65),Z1128,(R u120 Z2045 120),(R u121 Z3144 121)⟩,⟨(R (R Z480 u12 12) u14 14),(R (R Z1337 u92 92) u122 122),(R u110 Z2366 110),Z3606⟩,⟨(R u79 Z770 79),Z1584,Z2604,Z3987⟩,⟨Z967,Z1809,(R Z2829 u56 56),Z4088⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1169 85),(R u121 Z2100 121),(R Z3261 u128 128)⟩,⟨Z505,Z1393,Z2394,Z3810⟩,⟨(R u79 Z811 79),Z1609,Z2647,Z4024⟩,⟨Z995,(R u37 Z1885 37),(R (R u120 Z2907 120) u128 128),Z4125⟩⟩,⟨⟨(R u76 Z184 76),Z1219,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3422⟩,⟨(R u79 Z550 79),Z1511,Z2425,Z3900⟩,⟨Z898,Z1659,Z2682,Z4043⟩,⟨(R Z1037 u92 92),(R u101 Z1934 101),(R u121 Z2939 121),Z4147⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1081 21),(R u101 Z1998 101),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨Z406,(R u121 Z1277 121),Z2276,Z3519⟩,⟨(R u79 Z656 79),Z1553,(R (R Z2562 u58 58) u178 178),(R Z3950 u14 14)⟩,⟨Z936,(R Z1760 u100 100),(R u120 Z2791 120),Z4070⟩⟩,⟨⟨Z87,(R u21 Z1140 21),Z2052,Z3211⟩,⟨(R u76 Z489 76),Z1341,(R u126 (R u110 Z2371 110) 126),Z3663⟩,⟨(R u79 Z775 79),Z1588,(R (R Z2616 u59 59) u179 179),Z3999⟩,⟨Z971,(R Z1815 u100 100),(R u120 Z2839 120),Z4094⟩⟩,⟨⟨(R u65 Z130 65),Z1182,Z2117,Z3318⟩,⟨Z532,(R u21 Z1461 21),Z2409,Z3821⟩,⟨(R u76 Z816 76),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u36 Z2655 36),Z4028⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1892 101),(R (R u120 Z2911 120) u128 128),Z4130⟩⟩,⟨⟨Z288,(R u120 Z1224 120),Z2204,Z3428⟩,⟨(R u79 Z556 79),Z1529,Z2429,Z3905⟩,⟨Z903,(R u37 (R u1 Z1678 1) 37),(R u120 Z2691 120),Z4049⟩,⟨(R u21 Z1044 21),(R u110 (R u101 Z1939 101) 110),(R u121 Z2943 121),Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1104 85),Z2011,(R u57 Z3117 57)⟩,⟨(R u1 Z421 1),Z1296,(R u110 (R u101 Z2304 101) 110),Z3525⟩,⟨(R u110 Z707 110),Z1560,Z2580,(R Z3954 u14 14)⟩,⟨Z944,(R u36 Z1771 36),(R u120 Z2795 120),Z4074⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1144 21),Z2064,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z496 76),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u126 (R u110 Z2375 110) 126),Z3670⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),(R u79 Z1595 79),Z2630,Z4011⟩,⟨Z982,(R u36 Z1824 36),Z2849,Z4115⟩⟩,⟨⟨(R u36 Z151 36),Z1199,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3323⟩,⟨(R u76 Z541 76),(R u85 Z1478 85),Z2414,Z3854⟩,⟨(R u21 (R u1 Z836 1) 21),Z1634,Z2662,Z4034⟩,⟨Z1018,(R u101 Z1898 101),(R u57 Z2926 57),Z4135⟩⟩,⟨⟨(R u79 Z334 79),Z1229,Z2220,Z3470⟩,⟨(R u76 Z604 76),(R u126 Z1536 126),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3910⟩,⟨Z920,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2716 21) 37),Z4055⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1960 37),(R u121 Z3027 121),Z4166⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
