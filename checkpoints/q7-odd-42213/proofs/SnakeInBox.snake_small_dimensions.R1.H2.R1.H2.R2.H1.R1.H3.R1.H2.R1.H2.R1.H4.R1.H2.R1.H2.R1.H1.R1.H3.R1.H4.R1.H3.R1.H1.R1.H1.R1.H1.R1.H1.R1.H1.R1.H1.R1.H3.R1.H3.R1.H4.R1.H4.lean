import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2753176 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98967321215016) (lf 57349) (lf 57349)) (lf 483373) (lf 6107603027) (lf 2039929)) (node (node (lf 9731907717) (lf 15033262176) (lf 9731907717) (lf 9731907717)) (lf 97318457409680) (lf 6376087579) (lf 3211529)) (node (lf 99516339626131) (lf 3557138461) (lf 140202699579599) (lf 3293515)) (node (lf 417827) (lf 1044949476048404616) (lf 2056427) (lf 15771828248))) (node (node (node (lf 1089541) (lf 117659824472116) (lf 1089541) (lf 1089541)) (lf 1053944579064430754) (lf 414377900465750036) (lf 8389615725)) (node (node (lf 113809185431687) (lf 16643981419) (lf 113809185431687) (lf 113809185431687)) (lf 3557072917) (lf 53332555702301) (lf 3326231)) (node (lf 17044108140551) (lf 1597507) (lf 59930162520101) (lf 3342687)) (node (lf 88255274414894044026257412) (lf 1053962173398220994) (lf 1957999) (lf 10469859356))) (node (node (node (lf 13221666949) (lf 15302418532) (lf 13221666949) (lf 13221666949)) (lf 1433647) (lf 14967038151) (lf 69827176546366)) (node (lf 1812127763) (lf 1107989974287270038) (lf 139103322218701) (lf 3195179)) (node (lf 1677901844) (lf 15369609413) (lf 61029808365639) (lf 3219847)) (node (lf 56628003282983) (lf 1695823) (lf 7382859856) (lf 876574))) (node (node (node (lf 11208417415) (lf 126458065109076) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 15101239449) (lf 141304358969569)) (node (lf 46731190509587) (lf 483355) (lf 53332689936415) (lf 3178821)) (node (lf 51129237069845) (lf 15503909063) (lf 15638257893) (lf 136349106503696)) (node (lf 26391030841380) (lf 8781650092566125265038) (lf 2056419) (lf 14362632278)))) (node (node (node (node (lf 548883) (lf 117659019165736) (lf 548883) (lf 548883)) (lf 483363) (lf 14430150867) (lf 8389615707)) (node (node (lf 11342585993) (lf 139653010145376) (lf 11342585993) (lf 11342585993)) (lf 3959840787) (lf 14698569883) (lf 3293453)) (node (lf 99516339658901) (lf 8523341883) (lf 53332622934096) (lf 3293521)) (node (lf 1466531) (lf 745551) (lf 7315693613) (lf 10469228572))) (node (node (node (lf 4630585349) (lf 12080472116) (lf 4630585349) (lf 4630585349)) (lf 7315267629) (lf 14832803989) (lf 141304224768237)) (node (node (lf 44533509398543) (lf 17046683755) (lf 44533509398543) (lf 44533509398543)) (lf 101167217918116) (lf 68725718556701) (lf 3178789)) (node (lf 47830836371463) (lf 811075) (lf 59380406698020) (lf 3342691)) (node (lf 99517145063557) (lf 7315529805) (lf 8523735119) (lf 139648446742556))) (node (node (node (lf 1006706695) (lf 1925187) (lf 1006706695) (lf 1006706695)) (lf 4228243495) (lf 122609976533143) (lf 141304358887647)) (node (lf 10134659219) (lf 12416622761) (lf 139103053717661) (lf 3326251)) (node (lf 10268893333) (lf 15369543813) (lf 60480052543526) (lf 83572547584016)) (node (lf 11745435815) (lf 6375989319) (lf 7248412720) (lf 17046683678))) (node (node (node (lf 1122313) (lf 138552693194836) (lf 1122313) (lf 1122313)) (lf 3288719377) (lf 2040033) (lf 141304157634784)) (node (lf 46731190542357) (lf 12550824091) (lf 69825364451359) (lf 3293509)) (node (lf 990879889489035404) (lf 127007486173319) (lf 15638257833) (lf 10200834072)) (node (lf 101716168335525) (lf 6510223437) (lf 1859763) (lf 15302156388)))) (node (node (node (node (lf 1335429) (lf 11275165736) (lf 1335429) (lf 1335429)) (lf 1417379) (lf 14430134419) (lf 17114833147)) (node (node (lf 95117487743109) (lf 136354743648356) (lf 95117487743109) (lf 95117487743109)) (lf 12148170899) (lf 68725987057755) (lf 3227925)) (node (lf 99516339626117) (lf 69823216705567) (lf 9445746397716005126304) (lf 3277149)) (node (lf 55528357437477) (lf 1695949) (lf 68726792429613) (lf 98966515908636))) (node (node (node (lf 4630814725) (lf 139650057355316) (lf 4630814725) (lf 4630814725)) (lf 892973) (lf 47834326425623) (lf 140754468946140)) (node (node (lf 7674566190327676371080) (lf 139654889193596) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 101167217803412) (lf 105181121517887267174711324) (lf 3309861)) (node (lf 10268893319) (lf 1859779) (lf 130307766132901) (lf 3342701)) (node (lf 125906229502117) (lf 3984911095072614285324) (lf 110621361574202983892762670) (lf 12080021534))) (node (node (node (lf 2617434119) (lf 16644595832) (lf 2617434119) (lf 2617434119)) (lf 11879702695) (lf 14430150809) (lf 9445881521099734106334)) (node (lf 14161207443) (lf 16711622825) (lf 1826911) (lf 3178813)) (node (lf 10404369013426366930962) (lf 1630279) (lf 127008828350631) (lf 92368640737296)) (node (lf 127004935774343) (lf 6375989263) (lf 811091) (lf 12080930868))) (node (node (node (lf 22541666164741) (lf 126458199326806) (lf 22541666164741) (lf 22541666164741)) (lf 3288703017) (lf 1117015867253227672) (lf 3227907)) (node (lf 46731190509573) (lf 483357) (lf 69825364353055) (lf 3227975)) (node (lf 423372451913842702) (lf 1712327) (lf 1925227) (lf 10201096216)) (node (lf 101716168319113) (lf 12396644407632502292496) (lf 16712130791) (lf 1925155)))) (node (node (node (node (lf 1597575) (lf 139649252048936) (lf 1597575) (lf 1597575)) (lf 1532079) (lf 51132995510293) (lf 17114816699)) (node (node (lf 1171471) (lf 15772467302) (lf 1171471) (lf 1171471)) (lf 1482805) (lf 53332555767885) (lf 3211543)) (node (lf 7822122132367603810436) (lf 17114325167) (lf 15504023779) (lf 3244383)) (node (lf 55528894341157) (lf 1794255) (lf 130307497500845) (lf 117658213859356))) (node (node (node (lf 13221568645) (lf 14362894422) (lf 13221568645) (lf 13221568645)) (lf 11611185293) (lf 47834259308566) (lf 69827243663423)) (node (lf 1204243) (lf 12013854871) (lf 139103053766869) (lf 3260711)) (node (lf 963853893275631750) (lf 11953940565911115702338) (lf 1044961022799544484) (lf 3309935)) (node (lf 8412490009117514285188) (lf 15906480325) (lf 1144045712696787118) (lf 14362001438))) (node (node (node (lf 11208302727) (lf 17047249022) (lf 11208302727) (lf 11208302727)) (lf 11745419407) (lf 2040023) (lf 9445881518900173848766)) (node (lf 1220629) (lf 1116994424494424216) (lf 53332690001999) (lf 3211583)) (node (lf 119857237680274) (lf 12027736546106338197510) (lf 9076843046387410583718) (lf 117657408552976)) (node (lf 1384489) (lf 16040714439) (lf 2056439) (lf 1597603))) (node (node (node (lf 9731907719) (lf 138552827412566) (lf 9731907719) (lf 9731907719)) (lf 3288670225) (lf 8255152219) (lf 3318163)) (node (lf 83418980732527781374738436) (lf 1024053) (lf 140202833862875) (lf 3162443)) (node (lf 123156108116120) (lf 1712325) (lf 1007723) (lf 123155503644696)) (node (lf 8560118005452542083208) (lf 14027432081) (lf 2089207) (lf 16912449571))))) (node (node (node (node (node (lf 155653) (lf 11274838056) (lf 155653) (lf 155653)) (lf 876589) (lf 5704933395) (lf 1153058410315186360)) (node (node (lf 92919001325701) (lf 15772418144) (lf 92919001325701) (lf 92919001325701)) (lf 1466419) (lf 4501428942933745877018) (lf 3227913)) (node (lf 117108525670547) (lf 11658900732827557789724) (lf 1008928926708973774) (lf 3342667)) (node (lf 811043) (lf 647245) (lf 1941613) (lf 136349643374616))) (node (node (node (lf 872488965) (lf 123157382692916) (lf 872488965) (lf 872488965)) (lf 1417261) (lf 50583239688212) (lf 8389615709)) (node (node (lf 113811198713999) (lf 16644923512) (lf 113811198713999) (lf 113811198713999)) (lf 29140413874196) (lf 68725987057693) (lf 3277083)) (node (lf 47830836387863) (lf 565315) (lf 55531981545509) (lf 3162467)) (node (lf 99517413531813) (lf 1679437) (lf 8523735143) (lf 15771861020))) (node (node (node (lf 13221798021) (lf 15435874371) (lf 13221798021) (lf 13221798021)) (lf 3288719399) (lf 14967038103) (lf 69827176415294)) (node (lf 3422740499) (lf 1107986675349635222) (lf 139103322218653) (lf 3244331)) (node (lf 13745371906056) (lf 13758931077) (lf 56631493189671) (lf 3277179)) (node (lf 56627600613383) (lf 5436465223) (lf 7382859824) (lf 1925150))) (node (node (node (lf 13355901063) (lf 14227955796) (lf 13355901063) (lf 13355901063)) (lf 3288719401) (lf 2040021) (lf 141304224751841)) (node (lf 46732801122323) (lf 1007675) (lf 69825498701855) (lf 3195205)) (node (lf 51129237020685) (lf 14430036103) (lf 128108608659625) (lf 139647641436176)) (node (lf 22542538801160) (lf 1712209) (lf 2056403) (lf 15033172003)))) (node (node (node (node (lf 9518817198302440767492) (lf 123156577386536) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 876603) (lf 14698586323) (lf 8523833435)) (node (node (lf 11342651529) (lf 126459138850916) (lf 11342651529) (lf 11342651529)) (lf 11289668610479358230546) (lf 9224371956933029675162) (lf 3244303)) (node (lf 117108525703317) (lf 4228243487) (lf 6510329948) (lf 3342673)) (node (lf 1859747) (lf 876623) (lf 8389501005) (lf 10469269532))) (node (node (node (lf 4630618117) (lf 15772057652) (lf 4630618117) (lf 4630618117)) (lf 368677) (lf 990909030104334484) (lf 141304224653533)) (node (node (lf 216182128902242312) (lf 17047576702) (lf 216182128902242312) (lf 216182128902242312)) (lf 101167217918100) (lf 105180088500219139439820828) (lf 3195173)) (node (lf 10256524826167014998022) (lf 1614019) (lf 55531914428452) (lf 3178861)) (node (lf 125906229469349) (lf 6241755205) (lf 8523735087) (lf 286750))) (node (node (node (lf 1543577607) (lf 1597547) (lf 1543577607) (lf 1543577607)) (lf 3154436111) (lf 9076798001593970114710) (lf 141304358887615)) (node (lf 14161191059) (lf 12416622745) (lf 139103053652125) (lf 3227955)) (node (lf 6789122479188201341064) (lf 125907840311429) (lf 56631426072614) (lf 9663922192)) (node (lf 127005338443943) (lf 7449731143) (lf 1007715) (lf 11274616867))) (node (node (node (lf 13745036271623) (lf 139652204838996) (lf 13745036271623) (lf 13745036271623)) (lf 401455) (lf 1843353) (lf 3162371)) (node (lf 29138736029701) (lf 16845856923) (lf 69825364418639) (lf 3342661)) (node (lf 279240221072211982) (lf 127008023044231) (lf 16712016101) (lf 10939990040)) (node (lf 101716705222823) (lf 53331750395921) (lf 1728691) (lf 15435874339)))) (node (node (node (node (lf 1597573) (lf 15771959336) (lf 1597573) (lf 1597573)) (lf 1532077) (lf 14698569875) (lf 16980599003)) (node (node (lf 95118293082253) (lf 138553766936676) (lf 95118293082253) (lf 95118293082253)) (lf 1532083) (lf 53332555816989) (lf 3277077)) (node (lf 117108525670533) (lf 69823216607263) (lf 1859683) (lf 3293533)) (node (lf 29139809902597) (lf 1679555) (lf 110016824868412175078228012) (lf 10469531676))) (node (node (node (lf 2508919334607006007301) (lf 14227767363) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 11879686309) (lf 52232641372183) (lf 139105000063196)) (node (lf 7674638247921714299016) (lf 12819308711) (lf 105181121531399715324264476) (lf 3326245)) (node (lf 14429659287) (lf 1613893) (lf 130307497435301) (lf 3211631)) (node (lf 125905692565637) (lf 14832771277) (lf 140203773452495) (lf 548894))) (node (node (node (lf 4764917767) (lf 16912449603) (lf 4764917767) (lf 4764917767)) (lf 12819243183) (lf 1843415) (lf 9445881521099734106302)) (node (lf 12013756563) (lf 16711622809) (lf 53332690034775) (lf 3195197)) (node (lf 102814874558611) (lf 56630687948871) (lf 131407143297191) (lf 98965710602256)) (node (lf 15503581351) (lf 14966989007) (lf 811059) (lf 548899))) (node (node (node (lf 22541666230281) (lf 14362173526) (lf 22541666230281) (lf 22541666230281)) (lf 401453) (lf 1794139) (lf 3252619)) (node (lf 46732801187861) (lf 1024059) (lf 105784551419033653416149022) (lf 3260743)) (node (lf 88521223381137) (lf 1908935) (lf 893035) (lf 13087473688)) (node (lf 6789194545579406164104) (lf 15101206735) (lf 2040055) (lf 1335403)))) (node (node (node (node (lf 1335443) (lf 12080144436) (lf 1335443) (lf 1335443)) (lf 1925295) (lf 50583239802948) (lf 9372081034554964132026)) (node (node (lf 25840603766799) (lf 136354877866086) (lf 25840603766799) (lf 25840603766799)) (lf 3557187621) (lf 68725987057749) (lf 3227927)) (node (lf 1237015) (lf 139650796044462) (lf 8634112179769926238370) (lf 3277151)) (node (lf 55528894275589) (lf 1925327) (lf 139104127393965) (lf 123155772080156))) (node (node (node (lf 11074117765) (lf 15033172035) (lf 11074117765) (lf 11074117765)) (lf 15906218149) (lf 51682885550102) (lf 69827243532351)) (node (lf 1543675923) (lf 12819161239) (lf 139103053766813) (lf 3309863)) (node (lf 1253401) (lf 11953868503918561476612) (lf 1062975421309026468) (lf 3342703)) (node (lf 8412526040113556504708) (lf 15906611405) (lf 7449976913) (lf 15033171998))) (node (node (node (lf 13355786375) (lf 117661971955796) (lf 13355786375) (lf 13355786375)) (lf 16040452263) (lf 1761433) (lf 9408965512754617893054)) (node (lf 15944596496403) (lf 1531963) (lf 69825498701911) (lf 3277119)) (node (lf 119859250946194) (lf 14430101703) (lf 9076870068535266164902) (lf 123154966773776)) (node (lf 26940786663461) (lf 16040845519) (lf 2023651) (lf 14227767331))) (node (node (node (lf 92919001325703) (lf 139652339056726) (lf 92919001325703) (lf 92919001325703)) (lf 401425) (lf 6241869851) (lf 3326211)) (node (lf 83418980840616371454885892) (lf 368669) (lf 140202833862871) (lf 3195211)) (node (lf 1335331) (lf 1908933) (lf 1941739) (lf 125354526933016)) (node (lf 8560118009301034123400) (lf 15101206673) (lf 16577781975) (lf 16912769148))))) (node (node (node (node (node (lf 155655) (lf 13087604776) (lf 155655) (lf 155655)) (lf 483375) (lf 6107619411) (lf 2056315)) (node (node (lf 11342520453) (lf 136354475212896) (lf 11342520453) (lf 11342520453)) (lf 3959857203) (lf 14967087323) (lf 3293449)) (node (lf 117110136283283) (lf 1564735) (lf 1843297) (lf 3211601)) (node (lf 1351843) (lf 745549) (lf 8389501029) (lf 138548666662936))) (node (node (node (lf 1409359877) (lf 125356405981236) (lf 1409359877) (lf 1409359877)) (lf 3288703013) (lf 14295916693) (lf 8389501021)) (node (node (lf 113261375774854) (lf 16912449643) (lf 113261375774854) (lf 113261375774854)) (lf 99517816152213) (lf 68725718556749) (lf 3293467)) (node (lf 47830433718279) (lf 581699) (lf 59930162274341) (lf 3228003)) (node (lf 95119098552453) (lf 5436448837) (lf 7449927759) (lf 136349911810076))) (node (node (node (lf 7231862348606289805445) (lf 15436636262) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228259887) (lf 16577650887) (lf 69826371108926)) (node (lf 5570224147) (lf 1107989974287171734) (lf 139103053717709) (lf 3260715)) (node (lf 1677901832) (lf 15369674949) (lf 61029808136231) (lf 3309947)) (node (lf 10846892702916925472774) (lf 6376005711) (lf 60480387940400) (lf 16643981342))) (node (node (node (lf 13356032135) (lf 15772319828) (lf 13356032135) (lf 13356032135)) (lf 26941189333009) (lf 1745049) (lf 141304291885280)) (node (lf 15944596496389) (lf 4228341811) (lf 69825364451415) (lf 3227973)) (node (lf 6241361941) (lf 15503777927) (lf 16712016103) (lf 85772107743256)) (node (lf 26391030841352) (lf 6510223439) (lf 2056371) (lf 15033720928)))) (node (node (node (node (lf 1106053) (lf 125355600674856) (lf 1106053) (lf 1106053)) (lf 10994736881380318609442) (lf 14295916691) (lf 8523833403)) (node (node (lf 9887797121271134789636) (lf 15301697636) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1482931) (lf 1810525) (lf 3293455)) (node (lf 99516071190661) (lf 8523341871) (lf 6510329936) (lf 3178845)) (node (lf 1351717) (lf 876635) (lf 8389500973) (lf 10940022812))) (node (node (node (lf 2483200005) (lf 136351522422836) (lf 2483200005) (lf 2483200005)) (lf 7315234853) (lf 1761367) (lf 1153060609606910172)) (node (node (lf 360314359609671692) (lf 138555109113976) (lf 360314359609671692) (lf 360314359609671692)) (lf 828761849185206420) (lf 105181121531399715726983196) (lf 3227941)) (node (lf 10256777031044682629126) (lf 1630403) (lf 59380406452260) (lf 3260781)) (node (lf 125905424130181) (lf 7315497029) (lf 69826438291535) (lf 1335326))) (node (node (node (lf 2617319431) (lf 1925315) (lf 2617319431) (lf 2617319431)) (lf 7449468967) (lf 15101255893) (lf 140204578824383)) (node (lf 10403111059) (lf 16711622837) (lf 9298167940976811344076) (lf 3277107)) (node (lf 1269787) (lf 125908377182341) (lf 60480052314150) (lf 9663963152)) (node (lf 11342766215) (lf 5302181903) (lf 1007699) (lf 11275624488))) (node (node (node (lf 22541666164743) (lf 123159664394326) (lf 22541666164743) (lf 22541666164743)) (lf 3288703017) (lf 16711950489) (lf 3187075)) (node (lf 46730922074117) (lf 1126004372998078618) (lf 52232641437727) (lf 3162439)) (node (lf 423355409148067854) (lf 1630405) (lf 15638241449) (lf 92369177608216)) (node (lf 101716168335497) (lf 5436448785) (lf 1126035161941164210) (lf 15436374118)))) (node (node (node (node (lf 1204359) (lf 136350717116456) (lf 1204359) (lf 1204359)) (lf 1925293) (lf 8043744303020015894674) (lf 16980598971)) (node (node (lf 112710479126669) (lf 139653278580836) (lf 112710479126669) (lf 112710479126669)) (lf 1466515) (lf 68725718605909) (lf 3293461)) (node (lf 117110136348821) (lf 11732696719070832476190) (lf 6913040483) (lf 3342685)) (node (lf 55528894308389) (lf 1794253) (lf 139104127590605) (lf 13087506460))) (node (node (node (lf 10000343173) (lf 14228676692) (lf 10000343173) (lf 10000343173)) (lf 11879686285) (lf 51682885648454) (lf 140754468831452)) (node (lf 7674638256168252850312) (lf 12416508055) (lf 139103322218715) (lf 3211559)) (node (lf 14429642899) (lf 55531042086981) (lf 1062977070778040516) (lf 3244399)) (node (lf 125906229436549) (lf 15906513101) (lf 140203773452463) (lf 1597470))) (node (node (node (lf 4765048839) (lf 16913031292) (lf 4765048839) (lf 4765048839)) (lf 16040468655) (lf 16711950551) (lf 9445881521099733975230)) (node (lf 14161240211) (lf 101716973658265) (lf 69825498701915) (lf 3277117)) (node (lf 120407060603027) (lf 56630687883271) (lf 9076870068535266394310) (lf 13087408144)) (node (lf 15503515783) (lf 16040730831) (lf 679987) (lf 1597475))) (node (node (node (lf 9739988966106397196292) (lf 15772336214) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3288670225) (lf 6376104027) (lf 3260675)) (node (lf 46732801122309) (lf 434221) (lf 105785658228184424664121374) (lf 3293511)) (node (lf 123705863938201) (lf 1630345) (lf 909419) (lf 116558433779736)) (node (lf 8560118009301034123428) (lf 14027448465) (lf 17114783975) (lf 1925283)))) (node (node (node (node (lf 1597587) (lf 13087703092) (lf 1597587) (lf 1597587)) (lf 1532067) (lf 50583239802900) (lf 2072701)) (node (node (lf 9961593105863934074886) (lf 138553901154406) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3557187605) (lf 53332555767837) (lf 3277079)) (node (lf 17044108140563) (lf 516145) (lf 1876069) (lf 3293535)) (node (lf 88253503491431971867082756) (lf 1794243) (lf 1067481769849749676) (lf 125354795368476))) (node (node (node (lf 13221601413) (lf 15033983072) (lf 13221601413) (lf 13221601413)) (lf 15906218125) (lf 14430134471) (lf 69826438225983)) (node (lf 1812111379) (lf 855785096216887446) (lf 139103322218709) (lf 3326247)) (node (lf 13745439023113) (lf 11953940561512599404548) (lf 1062977070777794724) (lf 3252619)) (node (lf 1368103) (lf 15906480269) (lf 7449976881) (lf 15301640222))) (node (node (node (lf 10134610055) (lf 123159530176596) (lf 10134610055) (lf 10134610055)) (lf 16040583343) (lf 1843413) (lf 141304359002361)) (node (lf 29138736029715) (lf 516155) (lf 53332690001951) (lf 3326271)) (node (lf 1286173) (lf 15503843527) (lf 9076870067985174806694) (lf 125353990062096)) (node (lf 22542605918217) (lf 14966972559) (lf 2023635) (lf 14228414548))) (node (node (node (lf 11342520455) (lf 125359358771296) (lf 11342520455) (lf 11342520455)) (lf 97318390276241) (lf 6376087635) (lf 3350935)) (node (lf 86321931657363) (lf 1024045) (lf 140202833862863) (lf 3244363)) (node (lf 303139) (lf 1613961) (lf 1958123) (lf 126454038577176)) (node (lf 8560118009301034107016) (lf 1728595) (lf 2023655) (lf 17046683683))))) (node (node (node (node (node (lf 286739) (lf 116559507521576) (lf 286739) (lf 286739)) (lf 876591) (lf 5839151123) (lf 8523849851)) (node (node (lf 92919001391241) (lf 138553498501216) (lf 92919001391241) (lf 92919001391241)) (lf 3557187603) (lf 14967070931) (lf 3326217)) (node (lf 86321931657349) (lf 4228341791) (lf 53332690051153) (lf 3244369)) (node (lf 1368227) (lf 876621) (lf 7315693645) (lf 139648178307096))) (node (node (node (lf 2483101701) (lf 126455917625396) (lf 2483101701) (lf 2483101701)) (lf 401453) (lf 117112149942421) (lf 68727664902236)) (node (node (lf 26939175854089) (lf 16913358972) (lf 26939175854089) (lf 26939175854089)) (lf 101716973625493) (lf 51132995575837) (lf 3326235)) (node (lf 47830836371475) (lf 680003) (lf 59380406698052) (lf 3309923)) (node (lf 125905692598437) (lf 6241787981) (lf 7449927727) (lf 138548935098396))) (node (node (node (lf 1105927) (lf 876611) (lf 1105927) (lf 1105927)) (lf 7449485359) (lf 122609976631447) (lf 141304358985919)) (node (lf 3025491222364862709779) (lf 1107989973884518550) (lf 121510330736797) (lf 3309867)) (node (lf 1677885448) (lf 14295801989) (lf 60480052543558) (lf 3342715)) (node (lf 10847144907794593103878) (lf 7449747535) (lf 7382630448) (lf 16912449566))) (node (node (node (lf 7305658333200028598407) (lf 136353669906516) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719401) (lf 16711852185) (lf 141304291852512)) (node (lf 29139004497941) (lf 16845889723) (lf 52232909938719) (lf 3260741)) (node (lf 990878240020267148) (lf 127008023109831) (lf 136904835915945) (lf 10200793112)) (node (lf 26391030824968) (lf 5436465169) (lf 1859795) (lf 15301640227)))) (node (node (node (node (lf 1204357) (lf 126455112319016) (lf 1204357) (lf 1204357)) (lf 1433773) (lf 14698602707) (lf 114248139091603012690067514)) (node (node (lf 86321394720901) (lf 15772450916) (lf 86321394720901) (lf 86321394720901)) (lf 12550840499) (lf 53332555817045) (lf 3178773)) (node (lf 117110136316053) (lf 8523341855) (lf 6510313552) (lf 3244381)) (node (lf 29140078370853) (lf 12175328519692063703106) (lf 68726792429645) (lf 92369446043676))) (node (node (node (lf 4630683653) (lf 138550545711156) (lf 4630683653) (lf 4630683653)) (lf 368653) (lf 52232641470535) (lf 140754468946156)) (node (node (lf 6493974569610265067656) (lf 139654620758136) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 99517749035156) (lf 105181121531399715726917660) (lf 3260709)) (node (lf 10268893331) (lf 1728707) (lf 130307497681061) (lf 3309933)) (node (lf 99517413499013) (lf 7315628109) (lf 69826438291503) (lf 11274616862))) (node (node (node (lf 4764803079) (lf 16643981379) (lf 4764803079) (lf 4764803079)) (lf 7449600047) (lf 1761493) (lf 140203773386943)) (node (lf 12013723795) (lf 12416524441) (lf 8265136760400524181660) (lf 3309875)) (node (lf 17044376608787) (lf 8412670172895966150788) (lf 128108608413863) (lf 10939924496)) (node (lf 15503532199) (lf 7449862223) (lf 1007667) (lf 12080021539))) (node (node (node (lf 13745036271621) (lf 125358687682646) (lf 13745036271621) (lf 13745036271621)) (lf 26941055115281) (lf 2039961) (lf 3195139)) (node (lf 46732801155093) (lf 483381) (lf 69825364418591) (lf 3211591)) (node (lf 423372451913875470) (lf 13356277897) (lf 16712016041) (lf 98966247473176)) (node (lf 128105521160359) (lf 6510223377) (lf 17114800375) (lf 876579)))) (node (node (node (node (lf 1335431) (lf 138549740404776) (lf 1335431) (lf 1335431)) (lf 1433763) (lf 1744981) (lf 17114816731)) (node (node (lf 918828892453707908) (lf 15435915366) (lf 918828892453707908) (lf 918828892453707908)) (lf 12550824083) (lf 51133398294557) (lf 3326229)) (node (lf 117110136283269) (lf 17114325179) (lf 106993846205060452603936802) (lf 3211615)) (node (lf 55528088969221) (lf 1695939) (lf 139104127590573) (lf 116558702215196))) (node (node (node (lf 11074084997) (lf 14362001475) (lf 11074084997) (lf 11074084997)) (lf 15906250925) (lf 51682885648406) (lf 2089087)) (node (lf 7674638256168252833928) (lf 12819259543) (lf 123709890977949) (lf 3227943)) (node (lf 14429642887) (lf 55531042021381) (lf 1062977070778040484) (lf 3285391)) (node (lf 6641602578041397330052) (lf 14832738501) (lf 1076488969238724782) (lf 14227767326))) (node (node (node (lf 10134560903) (lf 17046683715) (lf 10134560903) (lf 10134560903)) (lf 12819226791) (lf 15101255833) (lf 9445881521099197104318)) (node (lf 7748434236364146507923) (lf 136901614280857) (lf 53332690034719) (lf 3326269)) (node (lf 120409073885339) (lf 12027664488512300269574) (lf 9076870068535266394278) (lf 116557896908816)) (node (lf 8486285992611741450374) (lf 14966972615) (lf 67076786634802) (lf 1335363))) (node (node (node (lf 9740061023700435124228) (lf 136353804124246) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 401449) (lf 6241869907) (lf 3293443)) (node (lf 83417800140907063963435012) (lf 434205) (lf 105785658223678075989245982) (lf 3342663)) (node (lf 123705863938193) (lf 15637995657) (lf 876643) (lf 117657945423896)) (node (lf 8560081976655523119240) (lf 123709085573265) (lf 17114783959) (lf 16644333688)))) (node (node (node (node (lf 873787397950718084) (lf 116560312827956) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925307) (lf 46734747664404) (lf 68727732019293)) (node (node (lf 9961593105864873598982) (lf 139653412798566) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 29140480991253) (lf 68725987057741) (lf 3293463)) (node (lf 47830433718291) (lf 507952) (lf 59930162520133) (lf 3318163)) (node (lf 88255274378863047984037892) (lf 1925339) (lf 1135037413930401964) (lf 126454307012636))) (node (node (node (lf 11074183301) (lf 15301640259) (lf 11074183301) (lf 11074183301)) (lf 1062946280693858444) (lf 14430134423) (lf 69827176546398)) (node (lf 3422724115) (lf 1107989974287270054) (lf 123709890928797) (lf 3162411)) (node (lf 13745371906056) (lf 14295867589) (lf 1892455) (lf 3187075)) (node (lf 25841275035655) (lf 8707854109071898083468) (lf 7449747505) (lf 15435874334))) (node (node (node (lf 11208351879) (lf 125358553464916) (lf 11208351879) (lf 11208351879)) (lf 16040452239) (lf 16711950549) (lf 141304359002337)) (node (lf 46730922074131) (lf 483379) (lf 69825498701903) (lf 3350935)) (node (lf 1946378261) (lf 13893165191) (lf 136904835916005) (lf 9664552976)) (node (lf 26940786647049) (lf 16040714383) (lf 2023603) (lf 14362001443))) (node (node (node (lf 92918464454789) (lf 126458870415456) (lf 92918464454789) (lf 92918464454789)) (lf 97318457409704) (lf 8255168603) (lf 3178761)) (node (lf 99516071190675) (lf 1024029) (lf 140202699612375) (lf 3260747)) (node (lf 319523) (lf 1908873) (lf 1925347) (lf 10201423896)) (node (lf 385069) (lf 5839167571) (lf 2023639) (lf 17046986878))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10d2307c5790c1d 0x1e92459c35309b2 0x22d617b86330992 0xaf615e85df0589) (w 0xb1608881af0561 0xac245bc28d0581 0x190a45cc1110352 0xffc21b48bb8c0e)) (q (w 0x189c2e6841a917b 0x23062e68642917f 0x10ea461c5690701 0x127c28548c589ba) (w 0x177c2f48556918f 0x232e2d186409193 0x18b2466c5f90ca1 0xffc20e48cf8c22))) (q (q (w 0xabc0f882aa91a3 0x231609188c483e3 0x151a35cc7370d71 0x118c40f48d38a2a) (w 0x118c3ba48d5905a 0x11ac44248d78f06 0x1de246dc46f11b3 0x237646d878308d2)) (q (w 0x1bea46fc465103d 0x1cdc39648e18e82 0x238e30886308e5b 0x238a472c3ff0869) (w 0x119442e48e78cbe 0x73c2ac48e988d6 0x1562475c3610bf6 0x173431f48ed86c2)))) (q (q (q (w 0x23c6235888891df 0x18ba479c46b0f75 0x223c11048f58c22 0x23de0c281a30356) (w 0x1e5a47cc6990255 0x18ca47dc791021e 0x23fe24688fd8b06 0x1c0233cc6790d3d)) (q (w 0x8341c786c70e3e 0x24060e682c28d3f 0x414481c2910555 0x241e0d182b0920b) (w 0x1b26106867d0d91 0xaf2484c5f90581 0x734033490b839a 0x2436182831e80cf))) (q (q (w 0x207a34dc73d0d35 0x23ee47d81090216 0x243e16582cf1001 0x7a350c67d0d41) (w 0x2042428c7f710a2 0x11bc43b4911859e 0xa5400f491388b6 0x245e2fe855a922b)) (q (w 0xc5c1104919839e 0xabc2f5842a9237 0x17bc32e8602923b 0x24860ba87ba923f) (w 0x248e0c2818703f1 0x107a492c5830c69 0x182c321492787fe 0x17742f582c29253))))) (q (q (q (q (w 0x24b6309848a9257 0xe82497c5f90585 0x175420f49318976 0x1b1e363820c9267) (w 0x7ea49ac4bd11cd 0x18c249bc56903a2 0x245416149398986 0x24560e785fd06ca)) (q (w 0x55620981550915 0x7a49dc5cf0545 0xb0a3dac7ad0f6a 0x61c0c4893d8bfe) (w 0x250614682aa927f 0x1d9a4a1c3450a71 0x136c285494589ba 0xe3c4708732928f))) (q (q (w 0x252e187831e9293 0x19424a6c2b30cb1 0x1cf4338494f8c22 0x254e00586c312a3) (w 0x14d429c823b0b3d 0x8dc11d81fc92ab 0x254437e49578b3e 0xb024a8c38f0016)) (q (w 0x191e14a85ed0c8e 0xab24acc73d0df9 0x136c21a495b851a 0x257e2ca853492bb) (w 0x292498c4cb1261 0x654295425984b2 0x258e271850c92c3 0x35a33dc67d0cf5)))) (q (q (q (w 0x185c2f6467d8522 0x106c2e8852692cb 0x25a6080801e92cf 0x14d24b5c2930bd9) (w 0x23924b6c41b0666 0xd843bb894506a2 0x240a4b7c4630eea 0x6540f049038202)) (q (w 0x25ce149822092e3 0x23924bac1111281 0x181c31348e589b6 0x25e630985ec92ef) (w 0x25ee24e80f30839 0x18541d0859b0441 0x24c431a86310c26 0x180c220894c9263))) (q (q (w 0x14d417c8824929b 0x126c31385830b0a 0xb34329860506da 0x153c2f886030566) (w 0x216a4bec5510aa6 0x25364a6897f88c6 0x140a4c0c277063d 0x196432983d70c2e)) (q (w 0x253421686030566 0x154c2a785050be2 0x186411043d792fa 0x180417c88d4929b) (w 0x260e091814492fb 0x14324bec2cd12f9 0x25f4301498587de 0x1e424bec54f0be2)))))) (q (q (q (q (q (w 0x19c4005498781d2 0x175420e46718ce6 0x161431346738546 0x262e2c285269313) (w 0x1ec24c6c41b0ba2 0x2646285898f89c6 0xd441b088e51041 0x25f417c8603059a)) (q (w 0x20c24bec54f0be2 0xbe4301897d059a 0xf5e2a785f107ae 0x5024bec0730289) (w 0xeb431349938236 0x74c4b982c0932b 0x3642114997830e 0x266e14682a89333))) (q (q (w 0x8824cec2e70bd9 0x254c10641cb8396 0x267e0d8899a92a7 0x20024d0c2cd12b5) (w 0x1b0c10649a385f2 0x26962e585268d87 0x25c237ec6fd071d 0xfc15549a784ee)) (q (w 0x26ae07782a29353 0x2ca4c3c0ef130d 0xb344cd49ad814a 0x26c616688b6935f) (w 0x107a4d9c5970a6d 0x173c32149b58666 0x26e624c841a936f 0x19ae336866b0015)))) (q (q (q (w 0x25a2336c0d90555 0xb344d782ab007e 0x12744684969851a 0x50409187c69377) (w 0xd4446287c6937b 0x26fe1b0887912de 0x10ea4e0c49d0a15 0x13743d849c38236)) (q (w 0x32c0648646938b 0x26bc155803f003e 0x2532323c28d059a 0x61c323494d8b02) (w 0x1942f8832d0f62 0x271e1a888c50aa2 0x25a44e4c2ff0f51 0x61c19689c71062))) (q (q (w 0x271e1a888e500ca 0x272e0be81811355 0x1e624e3c2f9138d 0xcb44b489cd85fe) (w 0xbe44108065030e 0xd844df83d7138e 0x23143e443d792de 0xffc4ae83510cba)) (q (w 0x252c3dc496986a2 0x271e1f2850c937f 0x20244e7c277137d 0x19744b4887b039e) (w 0x274618787b092d3 0x20c24e9c277063e 0x27561a8882111ca 0x26024ebc0d90281))))) (q (q (q (q (w 0x25a41eb49d9861e 0x26024b4c96f06c2 0x184432949db860a 0x24c417b879893bb) (w 0xbdc3d449df90ea 0x277c47288ab1262 0x61c1a8832d13aa 0x74c16682b313ba)) (q (w 0x25a41ae86030aa6 0xd842a785f107ae 0x24c64bd87a887af 0x1eda4b4c2f70f2d) (w 0xd8442d8351118a 0xf5e231896f07ae 0x21a24b7c34d0a71 0x3ac0a349d585f2))) (q (q (w 0x24c13e80b693bf 0x278e06e814093c3 0x279640484db1031 0x279e20682950bd9) (w 0xf5a4f4c2ff0f21 0xc3c32143d788de 0xbac17485ec93d7 0xe3c470871685d3)) (q (w 0x105227bc4f705d7 0x16ac31f48e181a2 0x27be169860293db 0x208c4f8c2f9110d) (w 0xacc16689dd08d2 0x180c1eb85530be2 0x180a2a7c54f0be2 0x11a444449f3859a)))) (q (q (q (w 0x153e1eb854f13eb 0x27de29c83b90a6d 0x27d24fcc5830b85 0x48c3dd49fb87ae) (w 0x198432e89f093fb 0x27fe1eb854f13f6 0x61c4ff86471045 0x1544032832d0be2)) (q (w 0xf5c2a789fb0cc2 0x154627789ea8a9f 0xa8c323c5d30a51 0x213447085ec93d7) (w 0x23862c0839f0afe 0x27ee00d80170271 0x10e44ffc5d10a8d 0x280e25488d09403))) (q (q (w 0x1072502c5a30c7d 0x84c18d4a078952 0x14642ac4a09841e 0x4e2505c5f10abe) (w 0x882506c00f001a 0x26a44d74a0f8b6a 0x4d442849a9851a 0x284e09187b69423)) (q (w 0xaa2371c7410dc5 0x2856109828f0372 0x285e03180650585 0x16e250cc18d0561) (w 0x16bc34f4a1b87b2 0x14642ab4a1d8b5a 0x28862d18548943f 0x181c31f4a238a2a))))))) (q (q (q (q (q (q (w 0x24fe099893e944b 0x289e2d083510ab9 0x1562514c1090561 0xccc2954a2b86a2) (w 0xd401b82b0945b 0x28be2d18860806b 0x1e2202dc05b0ab1 0xffc45d84ef140e)) (q (w 0x28c627788bc940f 0x1562519c5e90551 0x19ec0054a358bea 0x1f0c51888748cf7) (w 0xb0a51bc11b0266 0xc6448d4a3983aa 0x28ee0da82ac9237 0x194c51ec25b057d))) (q (q (w 0x28fe2fc86110632 0xa3445b82570585 0x176430a822104af 0x290e28a85489483) (w 0xaf2522c5fd116d 0x1914523c1bd060a 0x292e2d185c29493 0x22da526c305057d)) (q (w 0xec0b44a4f9236 0x294628a854a8077 0x293a529c6070aa1 0x32c2f64a4f8bf2) (w 0x295e03082be94ab 0xcf41c789590dc9 0x195c2ec865892b3 0x196627788ba8caf)))) (q (q (q (w 0x186a02fc05f04b1 0x15f42db42598b02 0x146e198851a8b6f 0xd3a20ac32f0829) (w 0x61c0eb434f8656 0x16e62be85b883af 0x167a2cec57b0b39 0x6140dc459f8af6)) (q (w 0x6de0c281b68373 0x26c20ddc1850375 0x17cc4f9461b8be6 0x27ce2be8a1a9363) (w 0x7122c9c5730b25 0x5fc0e341c582fe 0xa2e0c0828a838f 0xcf219cc3230671))) (q (q (w 0xc941ab433d8646 0xd66192835886af 0xcea0cec17d0339 0x15d42d8433b8646) (w 0x145e2bb85168b63 0x6820cfc17d033d 0x1f449b41a182fa 0x26a616689a8926f)) (q (w 0x255a4cbc5fd132d 0x87450a49578af6 0x24561968914843b 0x2a50ac5751439) (w 0x19bc00546778cee 0x2e33a800a8cdf 0x83233ac6bf0419 0x1b1410646bf8d82))))) (q (q (q (q (w 0x1b06365828a841b 0xa2a362c6cd0515 0x1be41c7428b8d9e 0x1b3637d838e8d97) (w 0xe3a367c6ff071d 0x1c0c1c746f98e02 0x1bee3928516871f 0x145a37fc7290a2d)) (q (w 0x1c8c28b47018e4e 0x1c0e3a1860e8a2f 0x183a391c7470c1d 0x1cfc376460f8e8a) (w 0x19d639f86748ddb 0x145a365c73f0d95 0x1d0435545178e7e 0x1b4e3a086d28d57))) (q (q (w 0x1afa337c7410cdd 0x1d0436646bf8e82 0x1a0e39e86828d9b 0x1ab2348c73d0d21) (w 0x1cf435b46ad8e7a 0x1b9639e86e48d6f 0x1b02378c73d0de1 0x1cf437d46c18e7a)) (q (w 0x1abe39b86ae8df7 0x1bca373c7370dcd 0x1cdc00546f38e6e 0x83639b820c8017) (w 0x1a12367c7370d9d 0x1c7c34446858e3e 0x1a3638f868c8d13 0x1a9234ac71f0d29)))) (q (q (q (w 0x1c7c37446a58e3e 0x1bd638f86f48dd3 0x1c4a384c71f0e11 0x1c7c38e47138e3e) (w 0x19de38f86768e3b 0x1b7237cc71f0df1 0x1b7c35946dd8dbe 0x1a9e36f86a68d67)) (q (w 0x1a1a35ec6df0d79 0x1b7c34b46878dbe 0x1b5e36f86d68d2f 0x7a36fc84d003d) (w 0xcbc00f4397872e 0xcae195801e865f 0x7a38fc7d5003d 0xc8400f47259096))) (q (q (w 0xcb6196801e8643 0x7a198c331003d 0xe7400f43938726 0x1c9e402801e873b) (w 0x7a394c841003d 0x215400f4737906a 0x1cfe42c801e8e7b 0x7a3a0c839003d)) (q (w 0x1dcc00f4743908a 0x1d1e41e801e8e8b 0x7a3b9c81d003d 0x1e5400f47558eaa) (w 0x7600e83a0803f 0xe823cac7d90741 0x641d040138026 0xe863fa87948033)))))) (q (q (q (q (q (w 0x146a36fc7f50dbd 0x5ec38f451b8316 0x1c963f987248e3f 0xcc2190c7d70641) (w 0x60c37f43318316 0x1c060c187008dff 0x1bea28bc1830a2d 0x1f3439346fb8306)) (q (w 0x1ca63f487288e4f 0x1cf239bc7dd0e6d 0x1ffc39f473d8ff6 0x1d063f087408e7f) (w 0x1d123a1c7ed0e85 0x1f943a347458ed6 0x1dce3e887728e8f 0x7a3a7c74f0ea9))) (q (q (w 0x265c15e401f8f1a 0x1e562e982a28eab 0x14ea3eac19513d5 0x65429647d98b06) (w 0x6400e88508feb 0x2142402c8a30026 0x156240ec131025e 0x20e60e788358bfa)) (q (w 0x20f62d18a491485 0x6ea420c2530501 0x15a449b81f90466 0x1794155484583a2) (w 0x213648d89089097 0xc7a42ac5a3104d 0x6a4156485984f6 0x265e17c89e89147)))) (q (q (q (w 0x27a649581cd065d 0x27ae098812f0ee5 0x79a50dc1cf0aad 0x10aa13cc27900e6) (w 0xfc1544a1d8666 0x87610e828f1493 0x65c52cc6e10675 0x296e29485270d96)) (q (w 0x297629485cb0c4d 0x297e201840112a1 0x1672530c3e90a1d 0x297c20e4a638476) (w 0x29960a3807100da 0x299e0e081c312a5 0x1eda534c6110ca9 0x16842e14a6b9296))) (q (q (w 0x23d44ee8a6d8b06 0x8ec0dc4a6f90d6 0x179415482ab007e 0x782538c6350c62) (w 0xaaa539c18d037a 0x112a10ec28f043a 0x13544944a7586c2 0xf941f4838e94ef)) (q (w 0x29ee080873694f3 0x29f653c860b0c7d 0x51a53fc5870b81 0x23fc2e44a8181ca) (w 0x135c28548ff8a1e 0xc0c18a84931507 0x1afc53c86d10db2 0x2a1616e86c90cea))))) (q (q (q (q (w 0x17b2543c30b0f6d 0x144c32d82c7088e 0x78429485a1037a 0x17fc2c481910b86) (w 0x111c5438a84888f 0x9dc18f88ff060a 0x199c14686370c22 0x217c30e82990a0a)) (q (w 0x216c43188330fb6 0x16842688650950f 0x29ae13b8a6a9513 0x9dc18f830514de) (w 0x29be42d8a870bfe 0x2a1e2b985750b85 0x2a2e0bf817d03c1 0x2a36096800b0d39))) (q (q (w 0x79407680df00a2 0x2a3e5458147028a 0x2a4624e80e914c9 0x164a549c7390b61) (w 0xe3a54ac6f90e5e 0x143c286849909be 0x48433d4a9794f2 0x51454780ed01be)) (q (w 0x123c20d4a99828e 0x2a7626a850a9537 0x71c0f04a9f891e 0x168c551c5231543) (w 0x18142e189ed0bae 0xcf431a86310b06 0x107c061848d0a0e 0x19c406f8141083a)))) (q (q (q (w 0x1b94038806d14be 0x2a5c37e86bd1532 0x27b654f83e907ca 0x249254bc5f714d1) (w 0x143c2e48aa5891a 0x149c2c188f4954f 0xc8c194883f10ae 0x2aae2478a829553)) (q (w 0x2ab606f811d0281 0x171a557c3bb0b39 0x147c2eb4ab18b42 0x71c1ab85469567) (w 0x78435d86ef0492 0x149428f86770cde 0x123420e841b01be 0x2ad62e185830c66))) (q (q (w 0x93c14684471509 0x1c40368a5f156a 0x18dc30e8299151e 0x184447f83e907ca) (w 0x2ab43384447860a 0x29e454c807100da 0xfa41f28aab0dfa 0x2a3c22387bc951f)) (q (w 0xaba223c61111fe 0x14ac14680d9031a 0xc8c194883f083e 0x111c18f4ab5864e) (w 0x2ad454787b9156a 0x2a1c545861111fe 0x27b4553444794de 0x2a9c55a8a8f0f92)))))))) (q (q (q (q (q (q (q (w 0x2a2c54384470cce 0x79a223ca6f0a0a 0x16242e149ed80d2 0xc3c3e24a6f8b42) (w 0x2ad64578aa7863e 0x2ade181820d0da9 0x298255cc4e10a19 0x2c3494abb8932)) (q (w 0x2a762498a9c957b 0x149c29481970675 0x2b062278446957f 0x2b044dfc9bf10f5) (w 0xabc21486329587 0x7842e1818d0b06 0x1572562c249049e 0x21c4163813906ca))) (q (q (w 0x144c28a81bd13ce 0x170c29481e10b42 0x2b1454282310456 0x18dc30885f911fe) (w 0xa3418f83051586 0x2a1c560883710de 0x187414c813b1516 0xeec3184447888e)) (q (w 0x2b0606d8676950b 0x1454561c5a30a8d 0x2b1e1f2850e958b 0x2a4655d849d1522) (w 0x22ac00980190e7d 0x18cc246841c9593 0x2de1fa80b69597 0x512566c3110c85)))) (q (q (q (w 0x1702567c06d0242 0x1f9a568c5730aea 0x1f9e0be81830a52 0x111a569c1370e7d) (w 0x262c429444784ee 0x2b561918329107e 0x29e256bc49b0a1d 0x143c30482e30d92)) (q (w 0x126c52e4ad98c4e 0xf3c2864adb8b0a 0x2a1c53c838f0b8e 0x172c3048a5a95bb) (w 0x143c54787c694b7 0x14540e34adf9516 0x16240c881e10a52 0x2a64181806d03fe))) (q (q (w 0x123c56e86bd0dae 0x2a4455d829915be 0xc7c16e8a8b150e 0x2b6236bcad51126) (w 0x6442e1831f049e 0x126c5438adb0b0a 0x2a2c54787bc9523 0x1b5c24d8a910a1e)) (q (w 0x1b5e5438a8b15aa 0x1b2456c849115b9 0xbcc17e83e9049e 0x161418f85c90b86) (w 0x2a1c36b886910be 0x111c56a82771516 0x2a3e2bc86268daf 0x79c29680710675))))) (q (q (q (q (w 0x1b2416e88ba9533 0x93c18f4ad98b62 0x2a640c88ad915bf 0x1b843998abf0a2a) (w 0x141c56e86cb0d9a 0xfa452d86270922 0x16142e485c307ca 0x196a399ca871516)) (q (w 0x113c36b4a5b8bee 0x9dc54887328daf 0x1b5c3ef886f10f2 0x1e92223c44715aa) (w 0x4dc50846d785fe 0x91412386408e67 0xc9c191841a9423 0x91412386449523))) (q (q (w 0x2a6614682ae848b 0xbc19d867b0dd5 0x15dc2944abf8646 0x2a3e2b98a8e95b3) (w 0x2b762c7833512cd 0x163c1d289a50c4d 0x3ee55e80fa8b1f 0x290a4d2c0530a95)) (q (w 0x51a55ec2470486 0x14a2570c07101da 0xcd452f4ae38a2a 0x2b96548841d0846) (w 0xf24573c3cf0a8d 0x269602889a495d3 0x149a575c3a50675 0xebc2964aed8a2a)))) (q (q (q (w 0x36c2584aef8756 0x1b3c338871101be 0x17943184af18dfa 0x15d431f4af3855e) (w 0x18343214af58af2 0xebc2934af78612 0x2bee1b0855495f3 0x18fa57ec5151349)) (q (w 0x2bfe26f850d078e 0x175a56cc57315b1 0x2c0630f85218a42 0x175a581c0430655) (w 0xb40f14b058a2a 0x65c03881e6960f 0x2c2e08b873c9613 0x2c3620481150855))) (q (q (w 0x2c0a587c3050c85 0x6342964b03830a 0xe941d489669623 0x27e04f80aa92cf) (w 0x149a055c30b063d 0x1902589c5730aee 0x13243c44b158c1a 0x2c6600e832c962f)) (q (w 0x22fe1d283a9117d 0xaee32d82bb0895 0x1b1a4a9c2fd12a5 0x2a6258dc26304da) (w 0xc3418f4b1d822a 0x4c00c8740963f 0xc52590c875003a 0x100420d46db8db6)))))) (q (q (q (q (q (w 0x266c4d481b89647 0x2b843384b25859a 0x14b2567cacf155a 0x135437c4b278322) (w 0x100454d4b2989be 0x22ac00e8ac89537 0x2cae32e88f49593 0x170a596c0d91281)) (q (w 0x16142e44b2f8b62 0x2cce24d850a9663 0x22aa59ac4a30a15 0xaa259bc5810ca2) (w 0x2cda59cc189030a 0x179c2ac4b378afa 0x126c4c64b3b8896 0x45408b801e931b))) (q (q (w 0xd6c1b18b18967b 0x2cfe53c850e9633 0x189a5a0c1050659 0x41459e4b438c12) (w 0x6244bc83a0967b 0x146a4bcc331065a 0x1164223451b8afe 0x292652482aa968b)) (q (w 0x16da5a3c23b0c65 0x2a5c4a78b4984ba 0x2a165428b2a952f 0x29925a5c1150555) (w 0x126c55d850f07ca 0xaac06c811510b6 0x20dc3ef82ff0f32 0x21e4166828d10e6)))) (q (q (q (w 0x26ba532c447168a 0x1844592862f0476 0x273c43d4b4d8cba 0x7642238b4d169f) (w 0x2032223ca65168a 0x9a40554a658592 0x2d161f1850e84d3 0x20ca5a8cabd063d)) (q (w 0x2ba42864b539522 0x2d5602a835695d3 0x1cbe19e86e90e5d 0x2ba41e383c30a8d) (w 0xc8c194852695d3 0x2d6614185d696af 0xab25adc26103f5 0x8b40ce4b5d831a))) (q (q (w 0xcdc076842296bf 0x15542a7855696c3 0xaaa2a7c5ef0c6e 0x168c5124b638212) (w 0x2d9e2c285c296cb 0x28e25b4c5f913b9 0x16402d4a398bfa 0x96c2a981d680b7)) (q (w 0xfbc2e44b6b80ca 0x2dbe26e850a96db 0x19125b8c3ef0a1d 0xc3c2718b738b46) (w 0x2aac3598a7896eb 0x2dde19b819d0a1e 0xcf25bcc3e30701 0x18ca5bdc66b0dc2))))) (q (q (q (q (w 0x183434f4b7d8b2e 0x191432183cb0b56 0x102c2154b7f886a 0x2e0e2f886029703) (w 0xf5e2aa83d70aad 0x14d25c2c4dd0a19 0x28f25c3c55f0a32 0x4043934a3d84ba)) (q (w 0x2e2e0ea8a0a9713 0xa342f98a570c35 0x18603081d694af 0x17c42af851907ad) (w 0x2e3e2d4863e971b 0x29a25c8c5151315 0x4445c44b938bde 0x1244269850a9713))) (q (q (w 0x2e5e3038640972b 0x11f623a847d0839 0xc94493813d0871 0x107a493c323064e) (w 0x2e66191832701de 0x2a425cdc5190bd9 0x39c0a04b9d8936 0x3a424e8422973f)) (q (w 0x2e8e26d89c09743 0x17d42d9835d0aa9 0xc9c192895c974b 0x2ea62fd8afa974f) (w 0x2eae19383250871 0x18ca299c5330855 0x184449c4bad8992 0x2e4e32e8b929273)))) (q (q (q (w 0x16725d7c275063d 0x2740b74bb18772 0x2ed631085269767 0x2d263288b490ca9) (w 0x74451a4bb78bde 0x2eb251ac3650a32 0x8f42cf4bb98b06 0x2ef628c85389777)) (q (w 0x156e2fd83610ab5 0x1eca5dfc2770b8d 0x126c20d4bc189ba 0x2f160e781f89787) (w 0x79a5e3c5830b91 0x2f2e13b8bc98542 0x10d45e0846b1075 0xc9c192845b106e))) (q (q (w 0x2f362ff82c69783 0x233a5e7c48d0a15 0x2f4e25e8bd18cbe 0xab25eac1cf0585) (w 0x43c1554bd7821e 0x2f6e165828d17b3 0xc7a5eec48d0c65 0x13ec3284bdf84c2)) (q (w 0xca41928ac297c3 0x2f8e35b81c69587 0x20dc3d981230871 0x2f043b88327064a) (w 0x256a5f3c44f17cb 0x196a5f4c2c90356 0xc1430882c70886 0x9dc561831f10ae))))))) (q (q (q (q (q (q (w 0x168441d8b9d10a6 0x152c2a38453037a 0xca41928be91006 0x206c1468be50bfe) (w 0x1dc420f80d91732 0x2f9c41983231782 0x63454c4beb864e 0x2fac41f8bed8a56)) (q (w 0x3645cc881b0652 0x1dc41938323083e 0x2fae5f388331782 0x2e6440d832917d9) (w 0xc9c191841f01b2 0x2f9c4198bc10ee2 0x18540a982ec97db 0x6c40da82210642))) (q (q (w 0x214c4a08a990566 0x15645ce81d303aa 0x114c2b083611076 0x210c5f6883f0a32) (w 0x364074879317d6 0x2e6440d828d083e 0x2f942ff8be71066 0xc8c19388490fae)) (q (w 0x7e2421cbc10ee2 0x1cda5f2c569010a 0x219400c8013003a 0x3f4083873697cf) (w 0x95612a85b897d7 0x2fb60d5828f0551 0xafa472c35311c9 0xffc21c4bef8bfa)))) (q (q (q (w 0x2fce2fa855497e3 0x2fd61d78475071d 0x6da4b5c5fd12d5 0x9340e240438086) (w 0x20e25fbc5470a96 0x3d433d4bf98a32 0x743a24bfb81c6 0x2ff63c080130032)) (q (w 0x2ffe0ca82f90b25 0x7da5b4c91b16d1 0x1fe03f81a504fa 0x2fe2600c5990a75) (w 0xf7c2db4bf98ac6 0xf0c1ac4c0384be 0x22f426e87aa980b 0x302637c860e980f))) (q (q (w 0x175a605c2f90f9d 0x2a40b74c0d87fa 0x1d344a5830f02a2 0x1b3c0b9860f0d46) (w 0xf0c1d3878b0df2 0x2e1428589c11556 0x6041ff85d7086a 0x1f4c1048183000e)) (q (w 0x1f6a003c4dd0fde 0x230421b40a988ca 0x2a2a104c4ef061e 0xb9c52a46a384ee) (w 0x1fbe271850a8fa7 0x1faa52ac6a30f95 0x45c4514a219442 0x240609b89009517))))) (q (q (q (q (w 0x2882607c2c91281 0x28860c1817f0ad2 0x24344844c118ffa 0x152408d85bd1827) (w 0x15a406c87eb0282 0x28843f387fd181e 0xa340c1817f0ada 0x4c41614a218592)) (q (w 0x3fc086871f039a 0xa342fc8c15981e 0x28843b48c110592 0x4bc38f4a2194aa) (w 0x160c3f34c118262 0x23443fc848d0c66 0x7e418281ab140e 0x1c7c0e6807b057a))) (q (q (w 0x3fc084810d0fb6 0xb2451080d9021e 0x1f7c2fc87fd0bb2 0x228a503cc0f0bfe) (w 0xa345038c11021a 0xb241468c150592 0x88428d899c9147 0x1fc40bd81a30356)) (q (w 0x2886164899a940f 0x95c0658a070551 0xa3416181cf116e 0x292438f4a078592) (w 0xa3416181cd140e 0x228c3b489930592 0x48c104471f81b2 0x1f7c608c7ab140f)))) (q (q (q (w 0x1c7c2fc85ff0ffa 0x295460788a30ed2 0x196c26884368e3f 0x287e0e98a1e9147) (w 0x51a477c8ef086d 0x6c44d94c1580e6 0x30661f1850c982f 0x306e13d83ef11fd)) (q (w 0x195a57dc51915f5 0x281260ec5a109a2 0x234260fc60709b6 0x1ec0a54c218936) (w 0x1c7c605407b8262 0x308e1a2842a9817 0x30960e883650ab1 0x309e38f89cb0f9d))) (q (q (w 0x30a61de823d0b39 0x30ae613846b0ed1 0x301e0a5811b180d 0x22c0a54c2d8116) (w 0x30b661687e2985f 0x5f40bf806903c5 0x1f8c61687cb180e 0x301c1678a54980f)) (q (w 0x29566158c270ed2 0xa8a003c0070f55 0x1c7c3e7817d0302 0x1f8c0038a5501b2) (w 0x302c61387691856 0xb442b78602800f 0x1c0544a558be6 0xe9c25840a98ed2)))))) (q (q (q (q (q (w 0x304660880a8980f 0x2bfc1e185cd12b9 0x287e2fe8a1e984f 0x1fe400389350fb5) (w 0x30ae60887fd1816 0x2fe41a888c50f55 0xe042688c188f57 0xd142b680890cb6)) (q (w 0x15242a585a106a2 0x306c3a687ab0fd6 0x17e43f385971236 0x2eb42c186a30f96) (w 0x1f8c15180e70f16 0x30443fe86111856 0x5ec0c0817f0152 0x1f6c0c1817d0fe2))) (q (q (w 0x1f3c60587f9000e 0xb4430140078e3e 0x5ee28c88ea8153 0x1f6a0bec61512d5) (w 0x116c22787691396 0x1c7c3e780070fbe 0x5fe5e08770800f 0x1bea0c0c3290e01)) (q (w 0xca437f41838652 0x145e19485168c07 0x295a1dec3bd1775 0x2e640bf46a3859a) (w 0xf5e2f883d68df7 0x2e6a37fc92702fd 0x17fc48047018be2 0x1d362b98bf48e3f)))) (q (q (q (w 0x5ea03dc2cf00f5 0x129456e417b8ac6 0x1dc63088a848ed3 0x2a523c5c00d1089) (w 0x17dc54b47ab8ae6 0x1f3e1158bfe8f97 0x1dc215dc5ff0575 0x1f43c547718cba)) (q (w 0x1f6e1d389668f17 0x22fa2c7c3a70b1d 0x1f442847df894a 0x12641c747e3902a) (w 0x14544b047e7891e 0x1c0728ac08fd7 0x2bcc2f185328fe3 0x45426486310c6a))) (q (q (w 0x8ec5d8842a8a67 0x18c457986350bc6 0xa8a3fcc4c9022a 0x1b40f147fd8336) (w 0x1c5bd48458386 0x23ae32f894e917f 0x17b2054c5f30151 0xee431a49018a36)) (q (w 0x101c08f8438924f 0x259e2fc85ec92c3 0xb545b149cb8c22 0x2a1608f843694af) (w 0x10d408f835312a1 0x13d24a8c007117a 0x2d0254ac6cd0e2e 0xdb42154a97822e))))) (q (q (q (q (w 0x103c2254ac1952e 0x125420d4af38bee 0x1c33d88bf071e 0x12944ca841a9683) (w 0x106c0178952932b 0x16c24a9c007083a 0x1a3c07b4b7b849a 0x30ba5ccc0070cd6)) (q (w 0x8940d04bb185aa 0x138c26e887a9777 0x1ee426d87c89783 0x16d448b4bc19782) (w 0x283e2be8a0e97eb 0x18ca4a7c65d129d 0x9342e34bff8986 0x17345c74c0b8486))) (q (q (w 0x304607787d4971f 0x17042e382290f55 0xeb42c4869e9833 0x30ae003852b0a52) (w 0x30b630584e50c7d 0x30c609184e7086d 0x1a7a619c6f706b1 0x30d600384e509d6)) (q (w 0x142a61bc5e70855 0x285261cc50d074e 0x1c5334a15800e 0x19ae003866a94cf) (w 0x19ba005c0070015 0x1c52f466f800e 0x19ee003867a94bf 0x19da338c0070ce1)))) (q (q (q (w 0x1c3634677800e 0x1b2600386c88d8f 0x19d2361c0070d85 0x1c35f4675800e) (w 0x836003820c8d7f 0x2a32572c00715c9 0x1c34f4a8d800e 0x2c6e0038b1a8d3f)) (q (w 0x2b3a55bc007156d 0x1c5784acf800e 0x3ee00380fa95e3 0x2dfa55fc007157d) (w 0x1c5fd4b7f800e 0x2fee08d8436800f 0x301c61dc6cf0e21 0x2bee2b08afa987b))) (q (q (w 0x30fe33b86bb0389 0x155a620c129086d 0x310e28c81cf0ac6 0x311643781951011) (w 0x1dc623c66b0cfd 0x1b0c35b81c49893 0x253e2f7894e9897 0x3022626c4eb0c89)) (q (w 0x30262eb8ae508f2 0x313e269848f0a15 0x7400980190e8d 0x19ec1c74c519106) (w 0x132c25d8bfc98a7 0x249e1db892698ab 0x7d262bc1950545 0x155a62cc1fb006e))))))))) (q (q (q (q (q (q (q (q (w 0x177e2f485df0ad2 0x72a11ec23d02d1 0x1c3425541cb830e 0xf142e044ab8d96) (w 0x23e262dc5a90c7e 0x48c0a048f98cde 0x317e05d8b9898bb 0x318626c84d30df9)) (q (w 0xb044b9c1c912e5 0x318e16885f3057a 0x25ce15e89731099 0x319608682cb1475) (w 0x2f52633c91b0cb5 0xb245454bd58bfa 0x31a608b842a9517 0x1572635c123086d))) (q (q (w 0x16043174c6d839e 0x17f46214c6f8af6 0x126c31a88a698e3 0x286a639c57b091a) (w 0x32c36f4c758bfa 0x160452482ab0bda 0x1bc41ac4c778afe 0x31bc4534c798dfa)) (q (w 0x4bc09886de98f7 0x31f630388ca8dbf 0x194a63fc0ef0285 0x12f44674c818bf2) (w 0x16362c6869e9907 0x18615f80610581 0x160420485ff0bd9 0x30ca204c28d0afe)))) (q (q (q (w 0xd444e14c338cf6 0x270e2fe855d058e 0x32164538bad0f45 0x286e2be857f1435) (w 0x321e2bd85810c59 0x85429b80430a69 0x52a021c57f0af6 0xc3c3e14c89820e)) (q (w 0x323626e87c29917 0x2f62647c94b0f85 0xbe463d4bd98596 0x223c47b853698f7) (w 0x15fc2bd821f0436 0x15fc2be8c749923 0x324e5ff87a298eb 0x15fc2be85fd18d9))) (q (q (w 0x229c1ff8aca992b 0x36408782ff10ca 0xb5452b82ab0f46 0x10aa565c57b0b02) (w 0xbe46424a2d945a 0x32162bd858105ee 0x15f42c084fb0cb5 0x322e64588aa992f)) (q (w 0x140c32d4c99992e 0x8ac11885289937 0x16042fb8be0993b 0x93c34f4be18afa) (w 0xa3447082c2993f 0xbd436448e18be6 0x328e3f38ca185de 0x3296142828714cd))))) (q (q (q (q (w 0xbcc653c2fd0d3d 0xc1408d82c69953 0x311e62380749957 0x1b0a656c1d904fd) (w 0x189a657c19d0d5a 0x2bac658c609092a 0x16041828c809967 0x13bc3e14cb58afa)) (q (w 0x32e653381e0996f 0x1cea65dc625156d 0x169c34f4cbd8d92 0x3306077841c997f) (w 0x31ee4d88c7b1055 0x540eb8a231921 0x23842f681bd082a 0xe7c10d8581051a))) (q (q (w 0xf5c44c865d1156 0x15f463d86631106 0x20f2470c5f30afe 0x136c07781410236) (w 0x223c4da8534907b 0x238441580ef107a 0x10b4231886507fe 0x15f41eb88990af6)) (q (w 0x1e0432e88ab0afe 0x31ec331888308de 0x20f422c8874907b 0x2386642882a907b) (w 0x123428584d5167d 0xbd40e086330d92 0x9dc447897105de 0xb4441588130086)))) (q (q (q (w 0xf5c44c883d059a 0x198c32e88831156 0x15ec2b8857d0b02 0x10e63d88490afe) (w 0x135663d85050cca 0x118c080871f0829 0x2c942f682ab18ee 0x160410a851d051a)) (q (w 0x1e8c2f7857f073e 0x20f602188a705fe 0x116443a83ff0835 0xccc23188650936) (w 0x15ec41e888f0a6a 0x220c2bf8043114e 0x20aa330cc7b0cc2 0x229c330883d85f2))) (q (q (w 0x220a26ac4d50086 0xb3426a866188d2 0x10e02188a7107a 0x204a26ac30518f9) (w 0x2eda511c0430ade 0x14141cf839b0a06 0x2ede2c080430aca 0x229c5db8c1f1155)) (q (w 0x10c2b2889918de 0x2c944154bb790ea 0x288c0ec821505f2 0x15ac5db865d114e) (w 0x2f744a340438086 0x2edc02188ab0cca 0x14142bd858110ea 0x2f74285404388b2)))))) (q (q (q (q (q (w 0x16242c3869e842b 0x10e02186609447 0x149a330c18d0a75 0x78a5afc52b16be) (w 0x9b40f34bb78a8a 0x10cc5fb4bdd8322 0x50a63dc51515fa 0x14aa648c11f01be)) (q (w 0x2942661c197066e 0x14aa662c1c306aa 0xc2458a4cc7805a 0x332e36085d69993) (w 0x2e3e1e18b8f0869 0x2ffe2bd858117fd 0x204c647c277191d 0x51c0388676999b))) (q (q (w 0x2ffe5ff87a2999f 0x1722668c6c914f1 0x197c6374cd384ee 0x1f0a637cccd1156) (w 0x335e45e8cd58246 0x1b0c45184070ce1 0xbcc091807100da 0x16043e1830b1306)) (q (w 0xc1442485710afa 0x17dc64b4cd98bf2 0xbf41828cd910ea 0x204c3c08ccd1156) (w 0xc7c4418c6f114e 0x196a637c81304ee 0x15f42c083050bf2 0x325e2688ccd1156)))) (q (q (q (w 0x336630484750c4d 0x8562bd85810429 0x19a46404cdb98de 0x22ac2be85811903) (w 0x10c6378505199a 0x29e2637ccdb060a 0x3336285850d0922 0x336e08f81250cf5)) (q (w 0xc7c64b8c6f063d 0x3252637c81304ee 0x325621a889906a2 0x31bc3058405140a) (w 0x31d62b48c74992f 0xea45258cdd9132 0x17f4621888e99bf 0x16a434f88990b0e))) (q (q (w 0x17242e382310b46 0x31bc42485710afa 0x2ffe17d8bfe99c3 0x2e3c5ff8cdf0d3d) (w 0x21242b88c9719c2 0xc24186888318de 0x32d632f8cb497ff 0x2ffe4418bff1156)) (q (w 0x191446085a31929 0x335c4324cdf98de 0x337c455865f1906 0x1e04441857b17fe) (w 0x320e25e8c8697ff 0x32625ffcbff114d 0x21d418f83050bfe 0x15225ffc88317fe))))) (q (q (q (q (w 0x23bc2e581251896 0x3374643c5a3140a 0x31bc0ec85710612 0x326665a88ab0f02) (w 0x2bdc4608c871929 0x1e0463781d90ae2 0x335c6418864990f 0x326464388ab0cbe)) (q (w 0x229c3c0827304d6 0x321e16488b69907 0x3372645ccb51915 0x325663786450b46) (w 0x32525f0c65f17c1 0x21d45f088ab1916 0x229c4418bff1906 0x101c01280fa97c3))) (q (q (w 0x50417c82ff009e 0x260c091843b086e 0x2f8466b88490f86 0x1c7c63b4bff8f02) (w 0x20ac38fc2c9051a 0x17fc5f08c6f05f2 0x286a5f0cbff10ea 0x23dc29d4a1b8ad2)) (q (w 0x31d463748f7911e 0x31d653c850c97ff 0x49412481c50d7a 0x168c2e588ef0a92) (w 0x325c5ff8899140a 0x31bc0ec88490ae2 0x31ba5ffcbe10f02 0x8a42e04a1b9436)))) (q (q (q (w 0x71435e8a790b8e 0x151c12480551896 0x172c305860d0a92 0x286c44c8a050b46) (w 0x15c45ff88750bfe 0x2f8463781d91092 0x229c10a8be09437 0x2ffe34186c2842b)) (q (w 0xc1450d8c811155 0x1874282857d0b02 0x286e0218be1042a 0xe7c1cd8503166d) (w 0x141433488ab0bf2 0x2f8450d88bb0c3a 0x20f250dc043042a 0x286c59988650812))) (q (q (w 0x233210acbe1042a 0x20f62be85810cbe 0x134441e8cb71155 0x20f644188a7042a) (w 0x324a466c5ff0e3d 0x1604466882b05ee 0x21d44538c6f0af6 0x31ba41ec883107a)) (q (w 0x8546468875119a 0x18dc3338c72914f 0x297a021c5050086 0x108c33983e90062) (w 0x137c021850f083a 0x12c10a88490ae2 0x20ac0778141028e 0x1a7a021c781114e))))))) (q (q (q (q (q (q (w 0x19ce17784df84d6 0x1f0c18f84e105ea 0x3bc32d847d060a 0x21d441588ab0bfe) (w 0x160464688a70086 0x134442485710afa 0x20f43c08abb042a 0x20f464682148087)) (q (w 0x20f42048874907b 0x2194470804310ca 0xfec28840438086 0x161419988f68813) (w 0x86c23a8cd91646 0x31bc2bf857b043e 0x14b2288c043042a 0xe3c20c86b3033a))) (q (q (w 0x181c27582fd0c4e 0x31bc0ec88490ae2 0x16143c080ed042a 0xbf426f457b8086) (w 0xc1427682f3063e 0x22ac2fc865b0f86 0x15c42be85810af6 0x144410a84d11092)) (q (w 0x3645f4888f0ed2 0x856021882b18de 0x21d410a8cd50281 0x303c63742158f02) (w 0x14461d385c889bf 0x137c08a82ff0f45 0x85441588650086 0x189c1d385c0842b)))) (q (q (q (w 0xbe402144df8b16 0x226210ac2150af7 0xc3c15f8c7d039e 0xa342ff87c30636) (w 0x31bc10f821b0592 0x10e10a86370086 0x8542fb871f18dd 0x20aa021c0431156)) (q (w 0x1b1a021c0430af6 0x2ca410ac30d0612 0x87e57e8bf08437 0x10a2bdc3ff1329) (w 0x9ec4a5457f88d6 0x1e061e5838e8e3f 0xdbe1bb836f0a79 0x28dc36f8a8b10c9))) (q (q (w 0x220a1bbc28d0086 0x323c455457f8afe 0x2dd43e146df9026 0xddc5ea88990afe) (w 0x1b7c16a88ab051a 0x172c2a443778086 0x1e8e2d18a050dbf 0x30e441ec3c70d3d)) (q (w 0x191453b82f5048a 0x1f0c187894b170a 0x136c424857115ee 0xddc415857f1156) (w 0x16041828c9a86ef 0x17e41cf839b0afa 0x15fc2828377085a 0xddc4c0881286ef))))) (q (q (q (q (w 0xa3456580428737 0x2aac432439b8736 0x9ac64282ef0d3e 0xc7c61c83e5044e) (w 0x21242b887c3170a 0xe6c4158377191a 0x20c64443778afe 0x92412785488107)) (q (w 0xe7e11885c88737 0xddc43a845b0085 0xdde1e585c68087 0x19bc3778c0506b2) (w 0x22f421a811f024a 0x4940a1457187fe 0x1540f2457d80da 0x16061ac804f0aff))) (q (q (w 0x1d9437784970d99 0xffc21a85710b02 0x18f418f47c3950e 0x16045f88cdb0f0e) (w 0x11f4366838f0dde 0x170c2e483c70f86 0xeac1918277150e 0x1f0e1ff841d083e)) (q (w 0x1bbc66d85810871 0x171a409c6cd071e 0x204c415c3cf078a 0xbec10a481388fa) (w 0x10d419285709093 0x14c62f457187fe 0x5fc1ff88bd086a 0x1f6c2c48c3490cb)))) (q (q (q (w 0xc3431e85c70b86 0x2fc243aca870612 0x1bc407b85810176 0x5fc1c786fd0d2e) (w 0xc8c40985708d2f 0xffc20e841f0756 0x16ac5514571950e 0x30c3058c2d0bae)) (q (w 0x1bdc33786cd0d7a 0x14c19185810dde 0x204c5c783769027 0x1d9a1bbc435150e) (w 0x31e421c4813824e 0x223e1e484389107 0x1b1a44cc65f14d1 0x19dc12482dd0456))) (q (q (w 0x49418f81e503ce 0x8ac0d048a7827a 0x22fc20d48ab83c2 0x171c2e183a90e9a) (w 0x19ec35888ab0a8a 0x10e441583550cee 0x3b41ff88a7117a 0x233613b8a8701be)) (q (w 0x19ec470c3550871 0x11d459148f799b6 0x2656375838f067a 0xd540f2804b17e1) (w 0xb7c14541c38386 0x106c3a685269437 0xf2423f86fd066a 0xffc45388bd0872)))))) (q (q (q (q (q (w 0x175c2bc80df01da 0x23dc33b86711436 0x70c06f80ed07fe 0xb7465d4a378a2a) (w 0x29445ee81c1063e 0x211c54886ff16ae 0x28de0748a37064a 0x2a8e19a8af90835)) (q (w 0x15e410586c50bad 0x2be623c85d69597 0x19dc38a8a1b095e 0x7745214b2391ee) (w 0x1b2c59bc57515b2 0x11f41e484af0e1a 0x47c64888bd0872 0xeac19182991646))) (q (q (w 0xffc20f8337083a 0x2b9a591ccc50a2a 0x15e41c7895106a6 0x254633b8a1b0bae) (w 0x2b8a573c3ff11ee 0x7040ee869f0b22 0x7840c88a14971f 0x2b645c74be19486)) (q (w 0x175c1448be103ba 0x1b325c7c5150c0e 0x2e3c27a8717166e 0x324445e84390792) (w 0xffc24a8ae7023e 0x2542573ccc50a2a 0x125c0a0811f19b6 0x14546628ae71646)))) (q (q (q (w 0xeac1918c5d0532 0xffc20f8337083a 0x87e1aa821e92a3 0x1b3e3678711095d) (w 0x9dc62e89510f7d 0x11f438a84ae92a3 0xc8c21c843519b6 0xffc20e841f0756)) (q (w 0x2c8e1c484ae95cf 0x15c259bc24903c1 0x14fc1ff841f066e 0x1f9a4a8c95104ee) (w 0x9dc54385711166 0xc8c20e814119b6 0x15c61ff841f066e 0x1a1c03b495192a2))) (q (q (w 0x31be62e87ae971f 0x9dc51b495192a2 0x15fa51bc9510532 0x336c33d843900da) (w 0x10e41e485808aff 0x229a639c3ff117a 0x19bc35a81c7040e 0x31cc09e812503ca)) (q (w 0x3b41ff857f0dee 0x15dc56548a781be 0x31de036814498e7 0x9dc4534c81824a) (w 0x2ada453c951146e 0x79418f824905ba 0x1bfc13b898b17ba 0x229c42383230652))))) (q (q (q (q (w 0x1bfe4a880e90532 0x142c1e1848f0df9 0xffc28684351872 0x1f9c3ed850e914f) (w 0x31cc45384d918c2 0x49466d86710016 0x48c3d747db87fe 0xe3c61887ae946f)) (q (w 0x2a8c51b843906a6 0x200c1ff851511ee 0x1bfc51b4c839022 0x206450387ae990b) (w 0x260c3d74c8991ce 0x10e41e48c33009e 0xffc6418c85117a 0x254440180df01da))) (q (q (w 0xf2461946ff8dfe 0xa2a4a8c0df01da 0x90c0e34c8385ca 0x1b2a642c1e303ce) (w 0x12bc573870d0792 0x107420f83ab08fa 0x336c3f34ae787fe 0x107426c81411917)) (q (w 0x1b40a14c8d87fe 0x78a647ccdb0cf6 0x1b421c8c9180aa 0x1c342574c93824a) (w 0x684100828a992b 0x325e08f88be8403 0xeac21a8325024a 0x326e302863e9933)))) (q (q (q (w 0x2b8464c4cb58c66 0x22f41ff841d083e 0x7940ff81c6996f 0x23346428bbb0342) (w 0x19bc33b86b50d62 0x32dc076813d1977 0x49408f86ff0532 0xffc21a8325117a)) (q (w 0x47c19188be996f 0x10741d58ae119ab 0xffc20f86ff0afa 0x37c65d4cd78282) (w 0x4f414c812501da 0x79a65dc6ff19ae 0x1ecc65d4cdd84ee 0x2eec6494cbb8246))) (q (q (w 0x15fe359857f0cf6 0x1abc00581a11925 0x175a649c20318e6 0x183458a854105be) (w 0x337e1368b1b042a 0x286c31d85430bad 0x1ac466f831f1156 0x51403686771866)) (q (w 0x324c39084f519bf 0x3b406f8bab0afe 0x10e41e482990dfe 0x32dc23a83ff1976) (w 0xf2464987e719ae 0x2eac2bf8cb70872 0x335c07680df1976 0x33861ff82990dfe)))))))) (q (q (q (q (q (q (q (w 0x27418382e102d5 0x175a04ec2631636 0x286c16e85430c1e 0x1ac404e831f1156) (w 0x1cc34586771866 0x12944c18acf00da 0x15fc21c8c93071e 0xa6407680df1756)) (q (w 0x11d467084ef07fe 0x32ec65b84390792 0x33861ff86ff19ae 0x338e27a83851329) (w 0x324c21c83c919bd 0xffc07680df1756 0x10e41e48c9319c6 0x37c5d5857f0e42))) (q (q (w 0x32ec65b83ff01da 0x324e14c86ff19ae 0x324c28783a50679 0x32ec5d5857f0dd6) (w 0x1bfc66b80ed01be 0xffc670841b0532 0x175c17e87229927 0x286c16e854314ce)) (q (w 0x30c404e831f1156 0xe1c567868b00e6 0x15fc375841b067a 0x1b461986770d62) (w 0x37c07683ff0872 0x13bc4c182991756 0x335c37f8ce11926 0xffc65d84390792)))) (q (q (q (w 0x2eec0f2409d996e 0xa445f468b83c6 0xf2401489589157 0x51a649c4390286) (w 0x107c6468cb78052 0x2746374c8d87fe 0x22f423e8c929977 0xffc20e841f0756)) (q (w 0x337e04e8a3699af 0xeb403b827b0b91 0x19bc4558681074a 0x200c3d78983009e) (w 0x32ec06f80ed0dfe 0x2741ff8cdf0872 0x19ec02781448dff 0x2044401838f19c3))) (q (q (w 0x338e23a84390792 0x338c2528c89102d 0x202c37f841b091a 0x22f465d80df01da) (w 0x1bfe04e83ff19be 0x106c644c3a50a1d 0x19ec671c38f0fce 0x1bfc2698145009e)) (q (w 0x37c07688111006 0xffc21c83c91976 0x27604e8cdf117a 0xa1417a8a67134d) (w 0x30cc28a85d70f62 0x12bc1c4838d08f2 0x189460846ff864a 0x49437f87b11977))))) (q (q (q (q (w 0x107420f83ab0246 0x10d41928c8f0e2a 0x57445e811f07fe 0x17f42fc889e99bf) (w 0x337c64c4ce58586 0xffc20e841f117a 0x2126424831e99bf 0x1ec2673caf71636)) (q (w 0xeac09186ff05ee 0x323c38a8125083a 0x22f408f8435064a 0x1e4237fc3ff083e) (w 0x107437f8a031976 0xe3a37fccdf07fe 0x22ac0a34c8f892a 0x49408f86ff19bf))) (q (q (w 0xeac21a8325117a 0x2b841ff841d083e 0x33a607787b08dff 0x27445e81230dfe) (w 0xe361c684ae8dff 0x289457a83cb0d3d 0xd4c34f4ceb864a 0x15cc17b8ae699db)) (q (w 0xffc20f83231822 0x33c662e87b099df 0x33546494cef99de 0x324e191857d1052) (w 0xeac191857d192d 0x325e1ff841d083e 0x15e42bb82870bad 0x325c0a18cd71156)))) (q (q (q (w 0x15f467788ab9926 0x107c1d5832308fa 0x33c2649c3ff083a 0x324c1ff841d1976) (w 0x22aa649c09d0dfe 0xeac191847d0afa 0x22ae1ff841d083e 0x22aa64bc1230f61)) (q (w 0x22ae37f809d1926 0x1ec2649c0ef192d 0x260c3d84cbb9862 0x206c1c7867b00da) (w 0x254265dccbb1052 0x32ec551851518ee 0xffc64984390792 0x2546077881b01be))) (q (q (w 0xd62145c6770515 0x33a44c1806d119a 0x1bdc64b84390792 0xffc06f881b0afe) (w 0x27437f80ef12a2 0x326237fcae11156 0x107420f88bd0ae2 0x26e22b8cae107fe)) (q (w 0x20a445348ab866a 0x4942b880ed0ce2 0x10d419288bd023e 0xf0c286457187fe) (w 0x15cc4a8c7e7119b 0x22f419b8c1119b6 0x107420f8435064a 0x126466f83ff01de)))))) (q (q (q (q (q (w 0x15c4077841d083e 0x10d408f8125064a 0x31da2b8c3ff117a 0x31841c7867119b6) (w 0x37c07684d309b2 0x206c2b88829191a 0x338a455c3ff1156 0x3b406f88ab0afe)) (q (w 0xffc40d8829191a 0x2742b884d309b2 0x1f04646457f8dfe 0x13742bf86fb01de) (w 0x15c604e86ff0ae2 0x190c32284790f01 0x336c2bfc677042a 0x47c1d5833705ea))) (q (q (w 0x93c67546ff824a 0x5023c0ca251176 0x3bc63748ab99b6 0x27604e85711002) (w 0xd6437a8b1b06ed 0x23e406185d70a2a 0x14c0bf8af70aa2 0xffc23c8389086a)) (q (w 0xcdc1d588bd013a 0x2c6c1a983769373 0x12bc38687130d96 0xdde21a83ab02fe) (w 0x30460bf86f919cd 0x123465a85830f85 0xffc20f8337083a 0x30441e583530c6e)))) (q (q (q (w 0xeac3c2837702ba 0xcdc45e8435083a 0xdde57b83ff083e 0x2bdc1bb82fd0f01) (w 0x107420f83ab086a 0x304464a437787fe 0x1efa3c0c17f0d96 0xb2c14682c10bfa)) (q (w 0xd4c6268305061e 0x46c04e87810796 0x22f41ff84350756 0x30c58283588f87) (w 0xe3c37e867b0de2 0x14c51286070796 0xf2c4e88c4c960b 0xddc58287c30f02))) (q (q (w 0xeac04e817f1372 0xcdc45e8435083a 0x24e21bbc3ff083e 0x19dc50d47818cbe) (w 0x1f0e28a85d70186 0x71c10281ff0605 0x321403a827503c2 0x1b4c35e86870a46)) (q (w 0x30c37786f70bae 0x5fc3e18c3306b2 0x125421a820580a6 0xffc1c48479092e) (w 0x1b4e19b88bd013a 0x30220edc1db1485 0xd64257851505e2 0x19ec378870d0186))))) (q (q (q (q (w 0x5fc1c786fd0d96 0xcdc029841d0756 0x2efa3e1c3ff083e 0x1f0c49cc3cb0786) (w 0xddc20e841f0da6 0xffc21a809d117a 0x1f0e31185d686ef 0xd4c1c7867b0186)) (q (w 0x31e24dcc0530a2a 0x5fc1ff89b91272 0xcdc02983ab013a 0x1b4c45e83ff086a) (w 0xffc20f841d06ee 0x30c0058aca86ef 0xddc2bc85770bae 0x107c04e817f066e))) (q (q (w 0x22f41ff843500a6 0xd642a085d686ef 0x1b4e1c48479185a 0x1c3c3698ce7095d) (w 0x1b8437486e50dda 0x5fc45f833d0186 0x1c3e21a80530756 0x26e6014803119b9)) (q (w 0xa40188bb718f1 0x125451283cb12b2 0x2b2e165894093a3 0x1c3c45e4b058212) (w 0x1b4c676470f87fe 0x1ad436186c1038e 0x9b458d86f50d7e 0x79c0f1824315ee)))) (q (q (q (w 0x1c3c00180290062 0x10d402983ab02fe 0x5fc4e888bd07fe 0xffc21a80530756) (w 0x239c3e4470f917a 0x49c3e3848d13a3 0xeac0bf8053117e 0x5fc45f81270f76)) (q (w 0x24ba5dbc0530756 0x1bd40c04c118596 0xe2423c83590bae 0x22f44dc8bb6989b) (w 0x1c3e38783ff086a 0x1f0a5dbc1a103c1 0xd4c06186e10a2e 0xeac4ac88bf067a))) (q (q (w 0x12541ff89b900a6 0x107420f817f0e1e 0xddc45e83ff086a 0x9dc5434377813a) (w 0x15fa1bbc3770e1f 0x199c318457f8cf6 0x141463bc48d150f 0x1a7a649c49b0f0a)) (q (w 0x325657b8263119a 0x32661a981c10d3d 0x325265dcbe30d85 0x327464c4c9584da) (w 0x123c0bf851517c2 0x33564668c7897c3 0x14c57b8c9517c2 0x123c45e83ff086a))))))) (q (q (q (q (q (q (w 0x1ea25f0c3ab02fe 0xb8c3074c95960a 0x5fc37c820519bb 0x19c445342059272) (w 0x10d41d5820499c7 0x126c24788bd07fe 0x2745f08337093a 0x1a84001812a840b)) (q (w 0xf2c5f0c7e712b2 0x5fc64986050c7e 0x18dc24780530756 0xeac0bf8be099cf) (w 0x26e44ac4be1891e 0x33ae24783ab02fe 0x33aa676cb050f11 0x10d404e82051272))) (q (q (w 0x2c143d0420587fe 0x1274102877f1052 0xffc20e841f06ee 0x291c5b94205813a) (w 0x10c52043778f46 0x29060ea85589273 0x17643028b0f0581 0x125c2538c52961f)) (q (w 0x9458344a781e2 0x9401681e6960f 0x2194679c27719df 0x33de165878499eb) (w 0x1d267cc28d1821 0x2c6c0f280ad815a 0x5bc1858307038e 0x129c1e183cd06a6)))) (q (q (q (w 0x2c34086b518e6 0x58447c866f0cee 0x5fc67a80f102c6 0xffc21a80530176) (w 0x15dc2eb4161917a 0x2740b041638af2 0x32543c343cd840a 0xf0c1e585c0894f)) (q (w 0x33ee58d831e99eb 0x2b32132c2650d85 0x182c1c74acd8c1a 0x33f632286430796) (w 0x191430583cb0d9d 0x1ba419e4cff8c86 0x320c1e586f89a03 0x2bd42e789b70c7e))) (q (q (w 0x340e35b8c849907 0x34160f186c31932 0x22fa4a8caf512a1 0xeac0bf8193032a) (w 0x311c0f34d0780a6 0x19dc3618b1b04d2 0x14c0bf88f90ce2 0x11ec5d9812a9a13)) (q (w 0x341434686790712 0x90c58d8275063a 0x342401481e303ce 0xbd468382a3050a) (w 0x107c02983ab02fe 0x22f41ff8435083a 0x31342a085c29767 0xccc3de853b0b06))))) (q (q (q (q (w 0xffc23c85d70a26 0x31361318195031a 0x12bc38886e70679 0x1b9419e46e78756) (w 0x1b9c62687118d86 0xeac17b82ef05f2 0x49c151818f032a 0x107c5d98003050e)) (q (w 0xffc21a8053083a 0x274102870f117a 0xe361c3838c840b 0x1b0a373c5f9058d) (w 0x9c61388bb384ce 0x1bf2626c3af0b25 0x992682c4a5092a 0xbbc65c426584de))) (q (q (w 0x311c0f1426f85ea 0x19c436182650486 0xc2c361426582fe 0x311c0f24d07860e) (w 0x1b0c0b7809b0496 0x19c468382f102be 0xe0c591409b82fe 0x150c14e85d682bf)) (q (w 0xbbc58d429d83c2 0xbbc58d8cb89647 0x30cc1c6867705ea 0x3cc150817f02be) (w 0x14c07a80070e2a 0xe3617c817f0176 0x32e617a82ef1a11 0x3d445f83870542)))) (q (q (q (w 0xe1e029817f0176 0xe1c0ca8ad91971 0x3d41ff838d0836 0x92c0b743878176) (w 0x9940f0416f8492 0xe1a125c17f14ce 0xffc21a8205013a 0x58420d4387917a)) (q (w 0xe361788b1a82c3 0xbec0bf86770136 0x219447c800b18e6 0x10d402980bb02fe) (w 0x58204dc8bd07fe 0x81404e809b005e 0x22fa04dc38707fe 0x58620e841f0756))) (q (q (w 0x81623c82e30e45 0xe1e3e384c30f11 0xffc21a88cd19d5 0x3d467147238e1e) (w 0x10d4029817f0176 0x233645e886587fe 0x58c619829f0539 0x5fc46685790716)) (q (w 0x2ec1ff843500a6 0x107c13b80f5117a 0x142214ec3ff0e46 0x2ec07a88bf074a) (w 0x5fc14e841d0836 0x22f41ff843500a6 0x142c1e6809d0136 0x3014605429d8136)))))) (q (q (q (q (q (w 0x1b1c13286f712e2 0xa1433d86770496 0xa8c19b8231050e 0x2b640bf841f0faa) (w 0x22f402988cd032a 0x26c0ca8ad9086a 0xf3414e83ff013a 0x994285809a84cb)) (q (w 0x9960278c908137 0xe3c00381290872 0xa761ff84ed09ce 0x10e4028804b03c5) (w 0xbdc367426584ca 0xeac3d585c90a0e 0x107420f847d05ea 0xf3613b882b0e1e))) (q (q (w 0xe94391c3ad0b91 0x20ac648c959119b 0x144265cc4e701ea 0x106c288c6cf075e) (w 0x20ac1ff84e71972 0xe1c4e84cb981e6 0x14421c3c0f30f76 0x1f1a288c82b08ea)) (q (w 0x9dc0bf8cb9070e 0x29e4391838e870f 0x1c15082648e47 0x20ac387872313a3) (w 0x134c1ff83cd04ee 0x106c4e887e68e47 0x9dc415870f0e46 0x1eaa391c3ff079a)))) (q (q (q (w 0x20ac2e483ad05ea 0x27441c74ce384ee 0x106c2728ce3074a 0x3cc3918511070e) (w 0x9dc387882b079a 0x26c04e817f07fe 0x1d34143867a870f 0x107c3ea82a3066e)) (q (w 0x10e21e6c195083a 0xa1c1e484ed11f2 0x107c15183cd066e 0xf360ca817f07fe) (w 0x175c2c482850495 0xe3c28a8ae308fe 0x23e421c83c91866 0x3d456c8335053a))) (q (q (w 0x5fc1e6800701c6 0x92e1ff819504ca 0x2bbc23a8c61095d 0x19c438a824b0836) (w 0x3cc07a80e3000e 0x65456c8265079a 0x2740bf83ff070e 0xf3c5df424b8136)) (q (w 0xbe4125429d878a 0xe1e09584388497 0xe3c34e83c909da 0x5fc1ff80070016) (w 0x286a005c0e301ea 0x1b2c370833d0006 0xeac23e817f0df2 0xf361ff841d083e))))) (q (q (q (q (w 0xa4391c6b91909 0x4ac47c869d0062 0x13b421c85470186 0x5fc1e683c9079e) (w 0xf361ff841f0ba6 0x99468086b10401 0xeac1e680050002 0x8061ff841d083e)) (q (w 0x8021e6c1310e8d 0x806125809b013a 0x8023a6c4ef0f81 0x49c06342018e1e) (w 0xe340f3414f829e 0x53c33d80310052 0xe3c367871709ea 0x53e1d586f90d9a))) (q (q (w 0x27460bf82770a21 0x53e0bf829d029d 0x2c6c2a282151629 0x79c0f1843904da) (w 0xc4014812b190a 0x1a644ac86bb0006 0x13bc27586f90d9a 0x58c04e817f029e)) (q (w 0xeac04d847d0402 0x53e1ff841d083e 0x78e19e86e90d61 0x10e402580510d16) (w 0x2564136c0010792 0xeac0a7829d8002 0x58c20e841f08fa 0x26c04e817f07fe)))) (q (q (w 0x23fa0a7c2010496 0x806253861104ee 0x107424e85070f62 0x136c26e87c707fe) (w 0x92c04d809d029e 0x9dc4868a68829f 0x2742253c65f0bf2 0x250234cc70f02ca)) (q (w 0x25624e8c82f19ee 0x233427384ed005e 0x5fc38788cd84ee 0x1a661ff86990836) (w 0x18442fc890d0ca9 0x9dc3e487bb0cbe 0x3644e884d10d32 0xd33)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089819494550180372486),(5,17614197995917986568899581444951810054),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(26,101167217582213),(29,8117310574342186369157),(33,235),(45,9076843046387410083975),(47,13825794191),(48,74357424264358696855126184),(51,7305671843998910709895),(61,761196308224704647),(63,8560068465856640852101),(65,55616823422432118175875205),(77,756656420283916329),(78,92364815900697),(79,5476443726140886604736308961148934),(84,140754200363177),(85,3221610527),(86,5354754220278321994914138811318276),(91,7637744768020833730696),(125,207993875794555023565875363844),(167,50779459666752502503907348),(170,9224371956933029240979),(175,12839492374438441771036),(176,247613700556306142509884555268),(177,7181320242),(183,423364206113579034),(189,127008962699433),(190,1139537714486067387),(191,548888),(192,222108194734179),(193,218259904036963),(206,10773132750418941878276),(207,10773348923201055662084),(208,10773348927599370608644),(219,810742502202318980),(220,1026915284316102788),(221,1026919682631049348),(225,3800421139084214607879),(226,1324083581899038726),(227,1324114368627269638),(229,8634116660276118233255),(235,1035923583082487942),(237,4058747622506346389541),(241,1319609671501783044),(248,815249400431542409),(256,626452368420756380790991061016),(258,1837537925522219101),(260,69824827088918),(262,1806001728584532012),(266,1819524075560099884),(269,314468810091802611547632033836),(270,1026923531727184040),(271,463926292795531271),(286,8744747577974843482260),(290,69825296998447),(293,756652571858739241),(298,139654017433777),(299,1107986675551035542),(300,1144052860663316666),(306,391858250309730311),(308,3154370577),(310,16617276991650148049874006127336038407),(311,2150190453584401447983556969250820),(312,1783483730447704105),(316,22542404493329),(325,19949416080169151068422148),(334,1182075624255299484123335678538351556589592583),(349,631424986680919950936589779111),(350,104465954029718),(354,828761848849604741),(372,1108009767241474203),(373,12950091770787864870978),(400,80273342496835),(405,887298196832829572),(406,896305396087570564),(407,950348591616016516),(408,124804368744580),(412,1459221260487196741),(413,1459212463857246212),(414,1459221259950268420),(423,1026937276964839556),(427,1468220762757849094),(428,1468229558850871302),(439,1062975419496824969),(443,828744803331924062),(451,688320959004829347585030504454),(454,1819512526862622749),(455,15053020595190753755202),(457,923326993851793540),(459,932334193106534532),(461,56631426015279),(462,986377388634980484),(463,5369102381),(464,119860593524899),(478,16913375373),(486,8264830478787793682528),(491,9187550532977523703905),(516,9445746397716004733073),(522,981902380739747986),(547,8412530502476195242009),(574,52232909922324),(595,1148557008301703209),(597,2150173130585465956269840052797468),(618,105011884302439),(623,68727664918605),(635,2555846082063747991168796903096350),(648,307041169819196851096666898460),(651,213861857525859),(653,15436906723),(656,4501496501875354517541),(665,9445872502353392214173),(679,9408961004756541432034),(680,69827176357919),(685,1071984270166909094),(696,756652571858640921),(701,563017029469773901),(702,391835709247488007),(703,172881056573557672137484684199246769995780),(704,12027736546106338050089),(710,2535571103424878000936832075251758),(711,68726255394893),(713,13429788191944442740780),(718,130307430383788),(719,138554371571884),(728,13503584176538181550126),(731,131407076245678),(732,139654017433774),(751,1071983716921057446),(769,224307217989731),(775,14905536733288342437946),(781,136901949825174),(803,59380406312996),(811,1153061708313116862),(812,572025877991768095),(816,1062975421309026341),(821,1751936540138848260),(822,101167217917973),(823,1769950938648330244),(824,1787965337157812228),(825,262470492037476332792856322092),(826,1751958533056086060),(827,1823994134176776196),(828,3318039),(829,1842008532686258180),(830,7748447747163028619411),(833,3252489),(834,3318025),(835,3350793),(836,3318029),(837,88255274414892394825711620),(838,3318031),(840,3252501),(842,3318037),(843,79327934937812714005050131032799012980483521278812164),(844,171522917990566325349478978713378026094613),(845,3252503),(847,262470492037476332793191841836),(848,3350807),(849,136901949825159),(850,3318043),(851,3350811),(853,3219749),(854,3252517),(855,3285285),(857,3350821),(859,3252519),(860,3285287),(862,3350823),(863,1769972931565568044),(864,1787960941393371154),(865,1783483730447679532),(866,1801471740275482642),(867,1819512527466643500),(868,1842030525603495980),(869,14352044320389790793794),(870,14499618272979467206722),(871,2515281263158786803703400460992540),(873,6612379995671306050116424070217734),(875,136349911851128),(877,14757962747159198941214),(878,3350847),(879,67627347927078),(881,3219781),(882,3252549),(883,1148522370530853014),(884,3318085),(886,3187015),(888,3252551),(889,3285319),(890,3318087),(892,14942340130748496445506),(893,5704802357),(894,14610298737421724516418),(895,11601851323299260587757382152198328815996698304535),(896,9224493560170953719986),(897,14757962780698666025018),(900,3318097),(903,876585),(904,262473514278206863475046973444),(905,3318109),(910,3318111),(911,8523079697),(913,14794748136819456540678),(914,80273342496875),(915,756685010740740136),(916,1026900988382969956),(918,3285357),(919,1643868844672458756),(921,1117010915222388856),(923,954843394345042004),(926,1134987379439861884),(927,1143994578694602878),(928,963850593599782998),(929,1035908187637710950),(930,684627416702812184),(931,1008886589873487968),(934,69826169790551),(935,657604719426961424),(938,8634116662475946819734),(948,68726255427661),(952,140204713124045),(953,810728206269186100),(960,140204712927389),(965,8523422683936004055175),(970,54429382639636),(977,69825901346854),(981,307042076661112988414421516332),(986,80273342496798),(993,563003835732869170),(997,77380661434351023514378446),(999,13429720619804935921701),(1001,74357276694911356073320595),(1002,486444288650321940),(1004,1031448572636463213),(1005,16783471055943376051969084377547292676),(1007,68725181653069),(1009,9150242661430939549736),(1011,123314344747336099095494722),(1013,463926291520200745),(1015,69825498677279),(1016,14942159953224739758086),(1018,486444289657053225),(1020,9445872501803636400285),(1022,454892702778163205),(1026,1117012568181407864),(1033,684594973726924819),(1038,1116976830361927800),(1045,6375989296),(1050,1044962122311188646),(1052,1044962122311188649),(1054,2251609936497483573855380341899308),(1056,105015240130704),(1057,67),(1058,463893304023654407),(1060,1819524075559976989),(1061,138001058799764),(1062,77077654905419305472770198),(1064,1116972980930379896),(1066,1035926878865449012),(1068,507921),(1074,2150175606767665305959457129422869),(1082,314467298860705093117108805680),(1089,17614339972785212019921104479910543366),(1095,427889798859579414),(1100,9408979023552627589310),(1105,631424986976139899957829845014),(1107,119687567288492761461465154),(1109,15089828501747556057092),(1113,463924093772251215),(1114,76473782579684614331105333),(1115,1107989974287294614),(1116,828761848581169285),(1117,69827377741886),(1118,51682885672982),(1119,30225949706249592599789572),(1120,69825297276990),(1121,8523332619641111781512),(1122,436896997308620825),(1123,68725987065933),(1124,1071984270166614182),(1125,69827176489022),(1126,2150183034710132401094317746413589),(1127,1153061709319864540),(1128,50583374045204),(1129,60480052568134),(1130,98964100251700),(1131,83570937462808),(1132,136349710483552),(1133,10268639328),(1134,8053850136),(1135,98966314844212),(1136,463918595878076423),(1137,140754603188444),(1138,4685936918815998386255),(1139,140204712927452),(1140,10268442708),(1141,9408979023553500029150),(1142,9076843046387410722982),(1143,572017632124526614),(1144,139648245416032),(1145,10268442654),(1146,140754603188460),(1147,1012666085185398941849200246788),(1148,19948382936384840604368900),(1149,689132662241525788),(1150,139104999932013),(1151,1139548151188422704),(1152,9224480048822248685746),(1153,101167217746067),(1154,117110337872019),(1155,828761848849703060),(1156,1148522370933604502),(1157,855785095612776583),(1158,1564720),(1159,101715093651496),(1160,101715094102056),(1161,10268639318),(1162,69822808715641422282408068),(1163,1071984270166769830),(1164,1071984270166769833),(1165,1148546560659128482),(1166,8117526766917120196756),(1167,1148557009912398008),(1168,725165861937872926),(1169,1044936279962443912),(1170,140754468700269),(1171,140754468577477),(1172,69825297342526),(1173,116010826121366),(1174,9335052421375286984858),(1175,1148519071995969686),(1176,76772545497186835041501237),(1177,46733808001044),(1178,140204712927445),(1179,1040432680804884615),(1180,76473819184912146277613718),(1181,67623522172948),(1182,968375086901149846),(1183,118209849352345),(1184,12349513876),(1185,1044961022799683748),(1186,684600476050317336),(1187,69825498677335),(1188,13540387581146570522690),(1189,8523218975),(1190,1148555905367113890),(1191,1148557009912447198),(1192,1010197459030734808591603654722),(1193,20771337597363957518927002729615343622),(1194,76170960756909156876255428),(1195,76171071437359852419358856),(1196,262473514794756239832709087236),(1197,101167217803412),(1198,572010484829143110),(1199,9335097462319832735940),(1200,47833453633555),(1201,69825498578975),(1202,9408947487359716966578),(1203,1148555359101272242),(1204,116558702215221),(1205,1126026915603955899),(1206,71335183677961888196108370),(1207,8560320698775009263749),(1208,454892702644117542),(1209,631420149206582900915682164886),(1210,101167217746053),(1211,69827377856604),(1212,5132058759699407531524040141357188),(1213,436895898602479645),(1214,22541666271249),(1215,136903559659604),(1216,507945),(1217,47830836387848),(1218,6510329873),(1219,810733700538114069),(1220,68727664844892),(1221,68726255534148),(1222,563005485268770884),(1223,810717758425391156),(1224,810717758425366580),(1225,10133643284),(1226,8275485591804860788177345702281220),(1227,12080873597),(1228,81919790981188),(1229,12349513892),(1230,9076816013242425368754),(1231,125906430894253),(1232,136901345706132),(1233,98967321813032),(1234,56631425687559),(1235,55528894308390),(1236,16711590021),(1237,382835108740366361),(1238,515045322516465967765447049350),(1239,16711590052),(1240,140754200363189),(1241,9335097462319832473764),(1242,108307600261140),(1243,69825297104947),(1244,4630847493),(1245,436896998315237396),(1246,1134975281656963092),(1247,139652338729008),(1248,53332622876701),(1249,589329282504707858800415850583),(1250,810701265616691252),(1251,6510329935),(1252,139648446742653),(1253,1148557008368713906),(1254,117658214178902),(1255,117656267702313),(1256,1134988478279745560),(1257,98964569751593),(1258,138552692867125),(1259,9999425558),(1260,8523161631),(1261,1564713),(1262,9445881522749001547966),(1263,29138735923205),(1264,62870525954606529082695816),(1265,29138736037907),(1266,9371909852130196578344),(1267,1126035161941188755),(1268,63777626147688221615734916),(1269,810732055700734004),(1270,75319768064036),(1271,1153058410315186329),(1272,138553498271797),(1273,139654017376430),(1274,139654687866976),(1275,1044961022799618212),(1276,15905701936),(1277,117658684162199),(1278,1008859098927800343),(1279,60480052420678),(1280,495452589698629654),(1281,562997787881611284),(1282,69827176489054),(1283,69824827088921),(1284,17047216301),(1285,1121523316177813670),(1286,117657945956485),(1287,9408915964908889538722),(1288,69827176046639),(1289,954810955395702807),(1290,314470321470415540720478142508),(1291,1107994922089595015),(1292,101167217672229),(1294,990909030103941189),(1295,1071984270167023791),(1296,12148088996),(1297,269902968825080357342314709038),(1298,69827377872990),(1299,9076838540034976899143),(1300,828761848245624985),(1301,9076843046387410321479),(1302,66498779337617297264885796),(1303,1035944471051493460),(1304,572004987136368662),(1305,124806919266468),(1306,9408884439714383601799),(1307,756652568838610967),(1308,1040432680938946695),(1309,8449437547608159715461),(1310,1108016912322150575),(1311,9445881522744840306863),(1312,9076843046387410583687),(1313,60480052568102),(1314,1040435979876737174),(1315,101165136601127),(1316,101167217918085),(1317,69826236964912),(1318,1107986675349635135),(1319,77077654905420954740211862),(1320,56631627399206),(1321,69827377684511),(1322,17181909161),(1323,815249400431616153),(1324,1747442840008957956),(1325,9408965508355497582782),(1326,563009333827960868),(1327,262468981064678267941168398340),(1328,6510313549),(1329,130307430383781),(1330,1026922432013565992),(1331,2150190453584585897409895756611588),(1332,9445881522749001416894),(1333,116556756058153),(1334,16040960048),(1335,131398417907757),(1336,77380587534779237883355304),(1337,91820294275113),(1338,9076838537839242789014),(1339,69825498669118),(1340,15053020599039849799746),(1341,64079746868077093224218708),(1342,1010197459510404199903207759938),(1343,60479918178381),(1344,15944596389893),(1345,53332488708127),(1346,423386199231766547),(1347,9372085537605775261916),(1348,9445881521099733065823),(1349,959366238378991749),(1350,25994340227052891329839108),(1351,8389484636),(1352,6174711875),(1353,14905536726140107472942),(1354,2555846082366163931527589801771038),(1355,7859209291242790887558),(1356,12148048020),(1357,53332421550148),(1358,69825498669085),(1359,69825498669141),(1360,88859811093664354722414598),(1361,454917444139106381),(1362,140754467790941),(1363,136347965653040),(1364,1153060608129613891),(1365,53332421550111),(1366,46731324760083),(1367,130307430523052),(1368,16039673904),(1369,4501496501875354673202),(1370,139654620708912),(1371,37480611379034499618013212),(1372,53331683303455),(1373,6510256205),(1374,56631627227183),(1375,3099395315889445421062),(1376,66498779337645340180627590),(1377,8523669571),(1378,69825901404230),(1379,6510313551),(1380,1144034165945630846),(1381,12147957908),(1382,69825297080351),(1383,14647097636780345909273),(1384,876624),(1385,9371914346387263750270),(1386,16913301571),(1387,68725986992208),(1388,7181475876),(1389,563005485268770852),(1390,563005484933226573),(1391,7449477167),(1392,46731995848709),(1393,59380540940324),(1394,262473817100029646078455365636),(1395,168797668211076184868447184044558125268996),(1396,56631426293839),(1397,1459212464192790532),(1398,59380540940356),(1399,55531578957860),(1400,168797668150216573936684183442075429158916),(1401,9408839397120100843670),(1402,8523702366),(1403,8523595835),(1404,441403896880578610),(1405,1108016365720871127),(1406,56631627014151),(1407,69827176439887),(1408,37782953708079925550268453),(1409,108312969494662),(1410,12147990681),(1411,22542538678277),(1412,454889953395154949),(1413,76170185763930494244798588),(1414,8117535783463230546077),(1415,9261094285200233324638),(1416,90716957876292),(1417,7181475908),(1418,69826370846779),(1419,1139532216054038556),(1420,70730204196258027511496836),(1421,1819512527466668073),(1422,117110136406173),(1423,8523218991),(1424,981902380337037398),(1425,1819512527131123753),(1426,1121521663688933544),(1427,486444289656987689),(1428,122408425186410819356295234),(1429,140204713124076),(1430,12349513749),(1431,110621361560689984376537134),(1432,68726255386672),(1433,68725987065941),(1434,68725987065885),(1435,283753167957860388),(1436,12349513891),(1437,609136625549340423124380074134),(1438,959366236432547868),(1439,15053020599039984091202),(1440,170158797759864816824706172686144343425028),(1441,68726725247067),(1442,14026547292),(1443,1139548159443574949),(1444,77380661420849021262217422),(1445,959367887847833757),(1446,9408979025202096021672),(1447,139652338729001),(1448,56631627333679),(1449,14227832899),(1450,1468220762757849127),(1451,7248584771),(1452,98414478770258),(1453,8560118005452541853745),(1454,828761849185075237),(1455,88255311515560969450618884),(1456,454914145603756037),(1457,828761849185149081),(1458,69827377815646),(1459,68726859538480),(1460,77380661434355422365843618),(1461,131404995559591),(1462,59380137852945),(1463,53332488675359),(1464,6510313489),(1465,69825901346878),(1466,69825901371423),(1467,1182076985717114726686936268536857535531229215),(1468,1044943978355556433),(1469,13503584176538181550119),(1470,1139548160047939757),(1471,21103644601263457986108502108830941228),(1472,990912328840544404),(1473,1153058409375654072),(1474,53332153073695),(1475,1121526065091354820),(1476,6678478045741919027240),(1477,1121523316177813639),(1478,1121527164602982497),(1479,15089616805076205092868),(1480,68726389776452),(1481,1148557009912316094),(1482,68725987041367),(1483,69827377872958),(1484,163423802254450952530827460612),(1485,9224480049372071608498),(1486,68725986992195),(1487,29139004497942),(1488,436895897662758937),(1489,572010484829167645),(1490,1148545463832297679),(1491,69825498636355),(1492,1071984270166999255),(1493,5839020054),(1494,1139548160517644445),(1495,4161085457),(1496,6678482550991082406036),(1497,14610298719827592052777),(1498,563017580165218372),(1499,722987208006830026910370938884),(1500,1139548158973681773),(1501,10773348927599706152964),(1502,1044962122512498852),(1503,7382630441),(1504,139652338819167),(1505,563003285440184388),(1506,8560329682881567031432),(1507,15905456176),(1508,238717171281338376),(1509,29139809771528),(1510,968378385436033174),(1511,14831853662),(1512,1148557009039925468),(1513,1148557009039925461),(1514,1040432680939102358),(1515,7859141737249454194841),(1516,117110136520857),(1517,14295670937),(1518,55528357437448),(1519,1450046),(1520,144296340892049234050952912644575064154118),(1521,1787985130246430726),(1522,8523224517305122979973),(1523,981901280825409620),(1524,125906229469332),(1525,7822126636516986896468),(1526,1031427131354554537),(1527,1040435979876712614),(1528,47834460635158),(1529,9408911461862038323398),(1530,9408884439712303276198),(1531,10847149439983603220486),(1532,127008962560169),(1533,83019436843090),(1534,981897982155882520),(1535,1193512179262144556),(1536,8449626711987856973988),(1537,16040902799),(1538,1468229559052197894),(1539,105181121517887267174752284),(1540,772470550095933517331647990608296416822087462681416089604),(1541,5369094183),(1542,116006664814642),(1543,12148088980),(1544,9408654726992101580950),(1545,1148519071995838512),(1546,22541666254865),(1547,9335097462319832539309),(1548,307042378892567893171361120322),(1549,139104998924305),(1550,1153061705090981983),(1551,572025879065796695),(1552,563003285574426644),(1553,1031445275242807444),(1554,9076843046387410346119),(1555,572010484829134927),(1556,15906668685),(1557,2150185511497016057562679470309412),(1558,69826371084375),(1559,6789163015433339715732),(1560,409875400349704217),(1561,30830486412040401280090116),(1562,2576128491667288936085707345477676),(1563,1022438075987951764),(1564,6510329933),(1565,12876304794493026664514),(1566,20605184100368234344513846969725632540),(1567,19948973304261589440970756),(1568,423386199231815687),(1569,1108016365720871081),(1570,8412679160296561352741),(1571,19948161548430509430849540),(1572,19948751844240868136501252),(1573,32038674249289998237229062),(1574,13429788191944442880044),(1575,53332421566549),(1576,1008926177124515936),(1577,262470492037476332790507159556),(1578,9335047910074916995096),(1579,454892702778335252),(1580,8560118009301034123397),(1581,69827176529999),(1582,47830836387860),(1583,163423802254450953630540414980),(1584,119687567288493311217205314),(1585,75264266203015660738723990),(1586,1031423832416788613),(1587,631424986976139924156146090146),(1588,8117526774614708363397),(1589,423386199231815705),(1590,9076870067985174806697),(1591,756652568838610964),(1592,130857387729065),(1593,1801498680323637266),(1594,15053020599040118308930),(1595,9372085537605775261789),(1596,262474119257666047147430658054),(1597,88859848225870223514075159),(1598,69827377815614),(1599,382835107062530056),(1600,47831507476487),(1601,2576098779594782961553203148513298),(1602,10847144905045612494854),(1603,1107989974085869718),(1604,53332488593477),(1605,17614238568164834107961725334996574212),(1606,262472608284899506942170570772),(1607,1010196854899861886605644628034),(1608,262473514794756235984216915972),(1609,628949106970968755008027926552),(1610,1144013821423108124),(1611,810695765172363287),(1612,144296839210555928168030771995941166981159),(1613,137997233012830),(1614,6778798125),(1615,2251609936497372893390938420232236),(1616,224857241853998),(1617,262472608211103519599787155502),(1618,2150190453584401461496005454520324),(1619,309517049676330112222436474926),(1620,37782842978067640652152878),(1621,1107983376008601623),(1622,97318457409577),(1623,262460819671553603842240454660),(1624,68726725238869),(1625,97927603561242183510564868),(1626,9335115471763895337054),(1627,37934829043717),(1628,1382790498649770406552026712438666334413512725),(1629,32040297616812779986280454),(1630,1652879341253935148),(1631,2251609940426824538008949281472556),(1632,414377900465627161),(1633,454917444138770437),(1634,463926292795170823),(1635,454917442997755909),(1636,8523726907),(1637,119990389043703778071969810),(1638,15053106172381042032706),(1639,122406174390860263559675910),(1640,262472608100405034161413668908),(1641,7248412713),(1642,2150187987075010801420855610458118),(1643,262473514684107295087332081684),(1644,68726725271643),(1645,15089828501747556081668),(1646,1819523527012737114),(1647,247610979993596666426706509830),(1648,123615284790505620648378372),(1650,6789203551128319410278),(1651,185589517583524988967140641524760809091769432845516823),(1652,810694664184340501),(1654,99516070215708),(1655,26391030702085),(1656,810695765172363284),(1657,2751635461),(1658,7248404551),(1660,1148517421923115158),(1661,1819512527735177257),(1662,1010197459362776192571587182654),(1663,172884047579944536523232365190066219761692),(1665,14647174184229780127750),(1666,119688268305299409180672066),(1667,1783483730783207455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753176,get4 s2753176 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753176 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x286e677817f1921 0x286c20d81650a21 0x13bc3d84a1b84ee 0xbc0bf89589923) (w 0x256c0c6826499c7 0x58c16580bf0516 0x3640bf820b0efe 0x33ae2f0853492b7)) (q (w 0x5fc1ff870f1435 0x27434c84eb09ca 0x1a660a7824b0136 0x256c50dcc8919c5) (w 0x106426984d907fe 0x141c1004cf7805e 0xffc67b841b093a 0x13743e389c509b6))) (q (q (w 0x26c04e814f0d32 0xf8c5e3414f8496 0x1a662cb81b68403 0x198267bc0e10f11) (w 0x10c11046618b06 0x1d5602187548443 0x246a4aac04312a9 0x10c527491b8086)) (q (w 0x2136021884c949f 0x62009c0430025 0x10c00e40198086 0x2c660218b18803b) (w 0x318a5b4c04316d1 0x10c6334c638086 0x72e02181ca98cf 0xe3a021c04312e5)))) (q (q (q (w 0xbc0bf867b1912 0x76430e814e92e7 0x342654788a49a03 0x682550c22b1541) (w 0x4bc1e6422d845a 0x175c16f86c4879b 0x8b435486af0a2e 0x2a3c671847f19b2)) (q (w 0xbc20c814f0ae2 0x92c1368265000a 0x1b161ff81d90136 0x2fc37085170bad) (w 0x338c23f8b41067a 0x15c40bf809b07fe 0x1b1401781d9029e 0x5fc05d88f88a2f))) (q (q (w 0x256e4ad88289683 0x1b1428b8b41111d 0x92c017895b0136 0x145e1ff81d90ae2) (w 0x10e4028804b0d15 0x9945dd85810d17 0x2d041ac84388d8b 0x1c6c35586f30d8a)) (q (w 0xeb44bb84f50e2e 0xffc28b8383070a 0x53c125809b0ae2 0x145e017841903b2) (w 0x1b2c35783c90d15 0x3dc4ad868f0d26 0x1a2e0bf80050002 0x10e4362c3c918f1))))) (q (q (q (q (w 0xe1a38dc17f1682 0x1aec36686790792 0x940168c850d6a 0x1a2c0bf871b0006) (w 0x70c3578bba870f 0x3dc5cc869304ca 0x15c40bf824b07fe 0x2d0421c41c383b2)) (q (w 0x9b61c183c904da 0x286a349c0130ee5 0x26c26984d90ae2 0x76424d8d011a12) (w 0x78238dc3ff1786 0x1afc0d0888f8382 0x1c743558b1b05fa 0x26c28b84f50e2e))) (q (q (w 0xbc179871b0496 0x1c5e1ff81d90836 0x26a38ec2cb0555 0x106c2b8817f119a) (w 0x782466c3ff03b2 0x1acc364822d04c6 0x10e42eb89950a86 0x336405d80bf05fa)) (q (w 0x1c5c0e1838508fe 0x92c04d88cd0a2e 0xbfc38d857102fe 0x76420d802f05e6) (w 0x13b4136422d87fe 0xffc20d802f045a 0x764125809b0ae2 0x7842a18180845b)))) (q (q (q (w 0x188c58d81a10bae 0x1be435682f305fa 0x2fc21c83c91a0a 0x92c1ff8b9918be) (w 0x26c23a857102fe 0x1a2c67984a503b2 0xffc1168475094a 0x7642b8824b0136)) (q (w 0xa0c38e418185fe 0x6043bf882902c6 0x764125857107fe 0x60c2eb418181b2) (w 0x60e17986230d86 0x15045cb82fd0429 0x317c05f84390bae 0x13ac37c868b0386))) (q (q (w 0x181c2bd84ef070e 0xffc12584e505fe 0x26c2b8817f0302 0x33ba0e1ccf303b2) (w 0x15d44ad8b97063a 0x92c2b883ff0386 0xc7a0c0c18103b2 0x6840e1c1e10492)) (q (w 0x60c30182630d66 0x60e31185d705fa 0x60c2a681c10e21 0xf3c21c88f90186) (w 0x5fc14e8a950792 0x25620c1c2fd05e6 0x92c0bf818309da 0x26c23e841f0ae2)))))) (q (q (q (q (q (w 0x60420e84a51842 0x107a0c1c1d907fe 0x8b61ff81811372 0x8b40c184eb12b1) (w 0x11f420f857102fe 0x60420e84a50136 0x2d8a0c1c1d907fe 0x58c3d082830596)) (q (w 0xffc0c1877f1052 0x604501824b0ae2 0x53e0ec814f03b2 0x6060f2804b0871) (w 0x7820c1ca1914b9 0x2e62116cc99157a 0x147c13285d7017e 0x5fc23f8cd90a4a))) (q (q (w 0x9341248b9684db 0x9363038a1103c2 0xb466185151909 0xa7607b8001004a) (w 0x175c144822d0d8d 0x1454294861f0b22 0x93c5d78074845b 0x140e08a4303ca)) (q (w 0xbf407b86970d92 0xcdc34186911636 0x31841c786f905e6 0x13642698bc31842) (w 0x5fc125809b07fe 0x7640a787690ae2 0x9a403a81e4870f 0x2a543418b1b0a2f)))) (q (q (q (w 0x326437e86f90d3e 0x2ec21c83c918f2 0x60228fc17f000a 0x19d458d83c9037e) (w 0x2e6434786950d96 0x25da0c0c17f01ee 0x2fc28f86071566 0xcdc17e826d0302)) (q (w 0xffc468841b05e6 0x1da4125809b0ae2 0x6fe1c381d9029e 0x2c6c34f8c990a2d) (w 0x31e437e86830df2 0x8b40c882f302fe 0x2a54093843918f2 0x1423a817f0df2))) (q (q (w 0x2c6c0e186c684db 0x2b605681e68387 0x9d436180751a05 0x1a2404680ad04c6) (w 0xbcc17e81c30d0a 0x148c3e1408d866e 0x10e406188d3011a 0xf241e283d1079e)) (q (w 0x15c41ff800504da 0xe1c0ec87690136 0x2360a78337037e 0x10e42c082f31635) (w 0x1bc43388129198a 0x2b637e86f9152a 0xbcc3118ccb0d85 0x2f740f2852304c6))))) (q (q (q (q (w 0x23e4028804b04ca 0x2b41e484ed0872 0x92c1ff8337011a 0x53c3b4857102fe) (w 0x26c0df8475070e 0x2c04293405183b2 0x1b12046c515045a 0xf2437c808d08ea)) (q (w 0x1405d80bf0872 0x1adc14e408d88ea 0x1c8c34e40ad8d22 0x9945cc812b004a) (w 0xbcc0c041c382fe 0x234c0e1802d0322 0xf241e784ed0872 0x107c04680ad1a0a))) (q (q (w 0x5fc12583ff00a2 0x11d40a787690ae2 0x1460ec809b037e 0x220a046c24d1951) (w 0x190414480c3142a 0x64429182150bae 0x1be430383ff011a 0x11d40a7876909d6)) (q (w 0x7642b8817f0136 0x1614296408d800a 0x8541798cfa8303 0x1be404681810322) (w 0x11d40a7876909d6 0x15c40bf8051037e 0x1b02046c1d90136 0x99429185d705e6)))) (q (q (q (w 0x2b420f83370ce2 0x13ac30386fd011a 0xffc0df847500a2 0x15c40bf824b0136) (w 0xbfc0ec814f0ed2 0x12a451487a080a3 0x2b6454782cb031a 0x15c4028877f1052)) (q (w 0x1460a781d90496 0x31e428a8cdd0bad 0x2d044b98439017e 0x183a046c17f0df2) (w 0xbc436040ad85e2 0x3dc29180ad0bae 0x1a44046800504ca 0xcdc19a8c610df2))) (q (q (w 0x92c1ff841d0836 0x1440a7857102fe 0x134c26d84d909ba 0x1d9a046c1d90136) (w 0x23424e87b119da 0x26c26e824b0ae2 0x11ac443408d83b2 0x1442b88785015b)) (q (w 0x1e1a07bc1d9011a 0x2b2a0dfc779094e 0x2b2c0df41c381b2 0x23404d84d10ae2) (w 0xffc0ec841d01b2 0x11ac3b740f781ee 0x15c412580f71046 0x1d9a07bc1d9011a))))))) (q (q (q (q (q (q (w 0x26c07b81bf89de 0x19c2116c1d90ae2 0xab40c6826519ee 0xcdc1468b050596) (w 0xcd427586fd09de 0x3dc0bf84e50836 0x53c1ff841d01b2 0x8b40ec85710136)) (q (w 0x26c07b84ef0f62 0x1e1207bc1d90496 0x1de43c3822d91ce 0x3dc24680ad049b) (w 0x7642b88051011a 0x9dc0988c1284db 0xb2c07f810d0e8e 0xa264448acb051a))) (q (q (w 0x9b414488e711e1 0x23407b848d049a 0x9b60ec857100a2 0x9b4144c46b1045) (w 0x1442b8824b049a 0x76407b848d011a 0x9dc43a831e80a3 0x53c2b8817f0136)) (q (w 0x146387805103b2 0x236028809d0ed9 0x26e4188cc10f0d 0x256204ec5850305) (w 0x1a4a07bc3231576 0x13d20a7c01d0032 0x1c9a0c1c383070a 0x1d9a125c013003a)))) (q (q (q (w 0x37c47b426d99d2 0xa761ff876f104e 0xe1e46884dd04d9 0x1121e8c9a517ed) (w 0x268c40b44a7811e 0x137402887ae89eb 0x19ec02784388a2f 0x37c66d81450a3f)) (q (w 0x2743de457187fe 0x137428b8be90f8e 0x1f1a04ec8d101b2 0x2743d8851785f2) (w 0xb24046409d89ba 0xbe43b745918596 0xe941c7460f8f0a 0xbc548850f0ae2))) (q (q (w 0x187e46883ff0836 0xe1c341c5910139 0x1a24167809c8d13 0x276028868309ea) (w 0x37c091851f1305 0x158c5de44f587fe 0x1a0e27687b08a3f 0x1a2617782f50d8d)) (q (w 0x1a2e54a84f5071d 0x2342348c2ff0f1d 0x1644336c28d0cda 0x1de407788228d27) (w 0x1a2c276826c8d2b 0x2a4404e83350c1e 0x1a4c468841b005e 0x1a4c307469787fe))))) (q (q (q (q (w 0x10e409288be8c1f 0x183c06f868b0792 0x106c0178a91013a 0x183e34b88d107fe) (w 0x1b0c33f826900ed 0x60c338866b1306 0xa74413872106aa 0x1dbc06f835117f2)) (q (w 0x336c3908182853b 0xbf414e84390246 0x183c17c876f104a 0x2a4404e80510d2e) (w 0xffc20d802f05e6 0x60e046869311a2 0x23440c184e704d9 0x1a4c14441838d26))) (q (q (w 0x60e17c8183013a 0x1f1c27684e70d15 0x107420d8b61066a 0x60c429809d07fe) (w 0x183e06c88d0853b 0xa74345c46b0f09 0xa7604e8183110e 0xa74449860f17d1)) (q (w 0xa760288183102e 0x20bc20e80ef0d15 0x2740c18887053a 0x134c30f409d87fe) (w 0x364607418389b2 0x183e28a852a853b 0xaaa30fc5970c5d 0x1dba345c28d0b22)))) (q (q (q (w 0x1a5e4c3876501e6 0x1a7641280ef0ef5 0x18cc04980950b39 0xd7446146c582d2) (w 0x24843c4471187ea 0x1e240b9874a8e2f 0x156238dc50f07de 0x246c1a88bef0bd2)) (q (w 0x248c08d82330872 0x15a45e2814b03f6 0x87c3df808b039e 0x3dc16785f907fe) (w 0x60c26984d90016 0xffc20d802f01b2 0x1ebc46880f30e36 0x1ec455d805109ba))) (q (q (w 0x1d2207bc4dd070e 0x1a520c1c17710b2 0x87e46886970f02 0x27434980f70512) (w 0xcd417a869e870f 0x9ec13483071972 0x5fc0b9875b10b2 0x13b4079879b0276)) (q (w 0x984558471b89ce 0x230c62c891707c6 0x7f238ec1cf0ad2 0x32e42b681ad04c2) (w 0xd54005833510fa 0x1d1c1a8871d10fe 0x52c08d812f0872 0x139c045871b00f6)))))) (q (q (q (q (q (w 0xffc40582cf0f76 0x36409d817f00a2 0x443da400b8666 0x11ac00544e78036) (w 0x87c468841b070e 0x27430e83ff01ee 0x2f04478400b8d26 0x10b4349800b0136)) (q (w 0x3b42b8400b87fe 0xe4c0e682be8137 0x68c0d5859d1236 0x25d451086331672) (w 0x18442fc828d1206 0x2746468764813b 0x303c06c841f0646 0x12341ff808d0f8e))) (q (q (w 0x2c24e849b09ba 0x137424e8ced0b22 0xcdc20f40f78016 0x15c642c875a870f) (w 0x13d662e80ed09e9 0x31743dd471b871e 0x1c8660780d90e3b 0x3dc028880b0ef2)) (q (w 0x6a41e68a4e8e47 0xf3651087e50346 0x3dc028880b0e46 0x11ac04647238b22) (w 0x6f42a687be8f87 0x2fc408d82c317aa 0x1ecc54a83c9079e 0x17e400584a508ea)))) (q (q (q (w 0x21d614685910f86 0x220e0c389fb0585 0x246c0d18bdf03e5 0x73402b82bf060a) (w 0xa342fc88830272 0x31743a281cd0586 0x303c06c81010222 0x3dc39188750f86)) (q (w 0x10b414685910bf2 0x1e4c38d8764917f 0x2336483891a8e37 0x21d427688bf0e35) (w 0x12a425280f708ea 0x304238dc00b0e46 0x11ac38d4875839a 0x239c40b471b8e46))) (q (q (w 0xa7462e48bf80a2 0x1e9a14ec09d0f8e 0x239c4de490791ce 0x93414e890701d2) (w 0x2742126c8bf0b22 0x239c056429d8276 0x3dc391871b049a 0x3232056c00b091a)) (q (w 0x2b44e2409b8136 0xe3c27a8a9481ef 0x1a0c126c00b08ea 0x129407b881b0ede) (w 0x208c23580ad0016 0x20ba27ac0ad01ee 0x3dc41184f511ce 0x2b6005848d015a))))) (q (q (q (q (w 0x126c23a8c5d1529 0x4c448540f7894a 0x3f4083874689eb 0x1c6e17c80ac8d07) (w 0x1d9a391c29904d9 0x1bec26e8723191a 0x32dc57348bf815a 0xffc485c41f120f)) (q (w 0x48c5cf495b9076 0x1a544ad87bb12e7 0x2b414c88bf0ef2 0x93c18a48bf8e36) (w 0x9ec42c85c705ba 0x17024adc1730e96 0x17e432d85a111fa 0x88c33949878c22))) (q (q (w 0x19ce182891b063e 0x3022273c4e7130e 0x1454338828705de 0x256a4c3c41f066e) (w 0x13643f386dd0a0e 0x1374005813b02fe 0x1ec273495b917e 0x1c6c3e387af12b6)) (q (w 0x136423a80ad0932 0x1234283813b02fe 0x134445f80510016 0x19cc27a407b89ba) (w 0x1ebc16787b5002e 0x14403d80fd020e 0x4ec0bf84d90932 0x22fc26e800b08ea)))) (q (q (q (w 0x137424e8789015a 0x9ec288407b8016 0x1c6c3cd81730eb6 0x22fc09d817f00f6) (w 0x24c0b444e78016 0x9ec2d0875b18ce 0x36427385110b82 0x1f9424683ff083e)) (q (w 0xe9c1d785f90c22 0x1eec27686cf0756 0x4ec0bf847509a2 0x1c6c443879b0016) (w 0x2b417b88bf00f6 0x3bc37d890a80f7 0x2b41ff871b0ece 0x2b9a0b4c07b0a0a))) (q (q (w 0x2eac66b80f7070e 0x2c1ff80ef0246 0x13b403d8505015a 0x3dc38d822c81ef) (w 0x1ec005848d02d2 0x3dc17b80ac81ef 0x288203dc07b08d6 0x13b43e440ad8356)) (q (w 0x934235878681ef 0x2224252885701ee 0x5a603d800b0936 0x26e26c809b0fcd) (w 0x36436783ab083d 0xffc0ae894101ee 0x5a442b800b08ea 0x225207bc59100f6)))))))) (q (q (q (q (q (q (q (w 0x227c35a8c7b015a 0x47c0148bd50cde 0x5040a3811b024a 0x3dc3d480e9083e) (w 0x20641ff828d0b22 0x215c3c3809b00a2 0x241a07bc00b00f6 0x2c42b809b02d2)) (q (w 0xffc077841f00f6 0x1e1c07b883105ee 0x10b45e0400b80f6 0x2c478807b0137) (w 0x3d45a0400b80f6 0x3de216847080f7 0x5a628284170c02 0x29a44ee83db0a05))) (q (q (w 0x10e48d8042845b 0x19ec29182050bad 0x81620f82a30ffa 0x424126c8cd190d) (w 0x1fec3d3882f0bf2 0x20021c3c90f102e 0x1d4a238c78f160a 0x11d60b9850d07de)) (q (w 0x19c42cb83371049 0x1ec40938633114e 0x11d461780d9083e 0x5fc04e87d10086) (w 0x10d4029811b0276 0x288223ac61107fe 0x1e34273ca4f0346 0xe1c23884750f22)))) (q (q (q (w 0x7a1c3c11b121e 0x11d6009801d0032 0x123445e8051070d 0x5a4285849d0936) (w 0x169c2a443878016 0xbd434f815102de 0xc41518795050a 0x31e43538007083e)) (q (w 0x229c1e18a790ce2 0x5fc3d78b85024e 0x22f41ff843500a6 0x142c24e8499091e) (w 0x2c1c380510276 0x2784021467382d2 0x15b43ae87e902e6 0xd4404582cf0702))) (q (q (w 0x261c1f1841f0666 0x14341e188a718f2 0xffc09d817f086a 0x126c247811b10ca) (w 0x10d445e80530932 0x4ec285838707fe 0x2c4c2867302d2 0x15b44c3879c8d4f)) (q (w 0xf8c1e1838118f2 0x107c199850d114e 0x126c247835110ca 0x1274353808b0932) (w 0xffc21a88bd00a6 0x5fc005850b070e 0x5a633981690276 0x1de21c3c18d0a51))))) (q (q (q (q (w 0x17e4126467393fa 0x234406c88bd0236 0x61c497424d811a 0x46c12686a78312) (w 0x22f2126c00b117a 0x48c3c246738ce6 0x4443a2471b8f8e 0x23343c6c7650202)) (q (w 0x233408087b4917f 0x22fc0918789058a 0x10c45b82c3039a 0x23425485f9051a) (w 0xb1645e811b0d4e 0x22f416288e70e35 0x2c126848d0ce6 0x325c45e424d82d2))) (q (q (w 0x936005824d0ede 0x22f42c88c970edd 0xf32126c00b049a 0xb16028880b05aa) (w 0xb121e6c90f1281 0xa24126816908d6 0x582126c169049a 0x2c33942898062)) (q (w 0x1a0c61742c582d2 0x341c0b985708ce7 0x1ec617879b0ce2 0x36405d80f301ea) (w 0x10c111813b1076 0x202c167811b0fca 0x814144457180a2 0x81620f841d0546)))) (q (q (q (w 0x1b0c4c38b7d10f9 0x6f41a985490b4e 0xa145ea82c310fe 0x20ec10282830ba6) (w 0x10c11185f90c22 0x1234167811b0fca 0x107c3dd81270756 0xbe44438571083a)) (q (w 0x202c1ff843500a6 0x5a416288bd00a2 0x1b1a144c00b049a 0x341c0c142c585de) (w 0x197c4678223047a 0xa8429641838986 0x13e45fe85950d3a 0x60c48d8a6909fa))) (q (q (w 0x233c2c1821f0832 0x19c42fc84c30cbe 0x1a5c03d876b0f0a 0x36407780bb01ea) (w 0x14c37d82890532 0x22f41ff843505f2 0x5a60b4824d0016 0x1e1420e848d11cd)) (q (w 0xffc0b482f90512 0x15243df4183849a 0xb1c2d081bd039e 0xa0c2fc891b16d2) (w 0x169c2e1421f8ba6 0x30cc33b86c704d6 0x88c3de8cf5066e 0x814142821f0b2e)))))) (q (q (q (q (q (w 0x160c3d6841f0df6 0x2343e3865f119e 0x10d417c80530236 0x48c1ff841d091a) (w 0x5a40c188bd023e 0x5a6005824d0512 0x5a20c1c2690d11 0x92a0b4c28908d6)) (q (w 0x169c2e342058032 0x8f609187c8843f 0x5a40058787117a 0x9361468bd48497) (w 0x3252144c0d90d15 0x5a412588f1093a 0x9ac18f45718d26 0x4ec43288f08d07))) (q (q (w 0x15c441888bd0496 0x2e12349c00b02d2 0x1c6e5f0856d16f2 0xd4c37e8987112a) (w 0xccc029835110ae 0x1074247841f0756 0x17a441c486587fe 0x219245fc56917aa)) (q (w 0x22c349813b1666 0x92c16788bf113e 0x46c1ff843506a2 0x2c2b88831117a) (w 0x23c40b480511032 0xe3a005c1690496 0x2a7c61c8cdb0786 0xc9426d80ed0a1a)))) (q (q (q (w 0x1d0c2b4883882d3 0x15c60e78bee8497 0x1eba349c2ed0441 0x2196028800b09de) (w 0xf2c63c82fb1429 0xeac3d7830f0c8a 0x234420f878f092e 0x14c1e680d90212)) (q (w 0x219457b88bd086a 0x1441ff8803011a 0x3b433d408d8016 0xcc412543cd81be) (w 0x125e65b88aa8497 0xe3c24b81bf0015 0x13ac27288d10756 0xffc06c841f0646))) (q (q (w 0x23ca0dfc68b0016 0x125e00584ef09b6 0x11ac43e41bf837e 0x3c438b8bb08d17) (w 0x14c192811b11f2 0x2ec09d83ff086a 0x2fa434540f1917a 0x19ec0178cc68d17)) (q (w 0xf2c3458aa3071e 0xc3c2e5860b0c8a 0xc9404680f10aa2 0x2ec1ff843500a6) (w 0x3c600581bf117a 0x31e438bcb750255 0x143445383c30d36 0x3c42858499091e))))) (q (q (q (q (w 0x10d402983250176 0x2c0df88bd07fe 0x19ec67e40f18276 0xcdc479830f024e) (w 0x10d402983250d16 0x290a345c3ab07fe 0x2dcc1868639038a 0x2f8406185150bae)) (q (w 0x31e45ba812b8256 0x229c1e1869b0d6e 0xeac345848f0a1a 0x14407888d1083e) (w 0xffc21a8053064a 0x4ec00581bf117a 0x2dcc63c40f1811a 0xc3c30586450796))) (q (q (w 0x14c19288f30aa2 0x2c45e83ff086a 0xc145b9468b8756 0x7c45f84f50f3e) (w 0x234420f868b1746 0x36408480ff021a 0x46c04682d501e2 0x6fc21a8351117a)) (q (w 0x932078c00b07fe 0x107a16ac77d0b22 0x2a8a345c3ff165a 0x1644345469b8a2a) (w 0x2ec20c89528d17 0x175c0618c8290cb 0x234424a8c790a82 0x15ec18683cb10ca)))) (q (q (q (w 0x2bdc30388bb144a 0xffc21a8053064a 0x1d9a061c00b117a 0x12ba2a0c029028e) (w 0x1bdc38a86d305f6 0x2bdc33d828b0afe 0xffc21a8053064a 0x15ec07885408af7)) (q (w 0x30c14488d10756 0x1a2c00581bf117a 0xc3c5b982d48187 0x46c04680c3140e) (w 0x2c0df80f1117a 0x23408f8812811b 0x2360df80f1117a 0xffc0b087db11f1))) (q (q (w 0xcdc0a38ce68187 0x2c3a16ac6010052 0x18dc1468c930b22 0x150630088bd0236) (w 0x281c08f82d50185 0xa24468808d0a82 0x14c19280f10d16 0x6fc45e83ff086a)) (q (w 0x3244005408d8016 0x27cc62140c3811a 0x1c5a078c5fd17f2 0x208c47287e70d42) (w 0x243c45f846b104e 0x144400881b0276 0x10d402983510236 0x106c45e841f0176))))))) (q (q (q (q (q (q (w 0x23406183ff0016 0xa2650387b0837f 0x2340df82d58ede 0x142c41141bf8016) (w 0x4aa2a0c41908d6 0x14c19b867b024e 0x1f9c35086bd0276 0x209c1a9846b1046)) (q (w 0x22f408d8351117e 0x243c2a088d11036 0x14440083ff086a 0x2c04680c3037e) (w 0x4ac38d88248257 0x1504468846b1046 0x22c45f882706a6 0xd4408d813b121e))) (q (q (w 0x10d419988bd00a6 0x234028880107fe 0x2c16a80c3037e 0x9b420f408d811a) (w 0x13bc046829907fe 0x107a061c4970016 0x232095c2990d2a 0x16ac2e141bf85f2)) (q (w 0x1b3c17b808c84db 0x13ac27284db0756 0x6fc06183230016 0x30c39188d08187) (w 0x23400584ef092e 0x5cc0c1875a8187 0x19dc33d89510f36 0x3d40298c2f11f2)))) (q (q (q (w 0x10d406c80e301e6 0xffc45e811b083e 0x5fc061808d0016 0xb5623582cf0276) (w 0xd6417a85af0589 0x1c340af830f0c8a 0x19bc33586770dde 0x3cc07a805311f2)) (q (w 0x107c21a80ef01c6 0x2c1ff86fb117a 0x14140df80c3011a 0x14c33d8950858b) (w 0x107c21a80e301ea 0x2c1ff86fb117a 0x4aa24bc0c3011a 0xffc16a8497058a))) (q (q (w 0x47c66f412b811a 0xeac20c83230dfe 0xc3c3b382c580a6 0x14141d5832319fe) (w 0x10d4046800b05ee 0x6fc06188bd07fe 0x1df216ac46b0256 0x15060de81cf1486)) (q (w 0x19122bdc915117d 0x1be417a8215142a 0x19ca2bfc3ab0646 0x1544182892109ea) (w 0x123c305879b19fe 0xd4c2bf44f5859e 0x73c286887e8aff 0xf2c3228305057a))))) (q (q (q (q (w 0x13d42bf8c790786 0xeac1918af705ee 0x10d4029811b059e 0x23400583ff117a) (w 0xb5409581bf0186 0x13d611d8220837f 0x3352162c2c50ef1 0xb14247857f8afe)) (q (w 0x14c1d5832315ee 0x23445e83ff086a 0x30c09582d5037e 0x2bdc2bf412b8016) (w 0x14c24783ab0646 0xb1633b8182837f 0x5cc49080530eb6 0x3d4617879b086a))) (q (q (w 0x46c06c80e301e6 0x5fc45e88d10a16 0x11ac1ff808d1982 0x3ce09580c3059e) (w 0x22434e856d0701 0x33f43a4833507f6 0x5fc14c830f0306 0x1de216ac3510666)) (q (w 0x1ec33b82d50a16 0x106c21a8053000e 0x22f446880e301ea 0x33040bf80c30016) (w 0x3cc1ff808d0256 0x67a079c7c3000f 0x125a095c2a30456 0x22f421a800b037e)))) (q (q (q (w 0xffc079880b0186 0x142c0288007011a 0x14400380f31016 0xcdc14540078186) (w 0x1c9444680b90a4e 0x12a43d088b9015a 0x211c2bb820b0ae6 0x2fe444b400b9052)) (q (w 0x2b641a88355111a 0x1d3431f408d8872 0x30e00385750af2 0x6f40e78549112d) (w 0xd62079c5770aea 0x1ae437981c50a92 0x4c400588a4833f 0x3174246877f11ce))) (q (q (w 0x67c63980bf11a2 0x1f0421c84dd1102 0x175c07982c30236 0x81c1c5857907fe) (w 0x14440885770aea 0xa3406188a90bf2 0x2e00388290b22 0xb0c0ce811b0119)) (q (w 0x463980f30d5e 0x80c1ff800b000a 0x22a42fc80511022 0x20a42c8828d0186) (w 0x3cc161400b800e 0x1c40888bd0236 0x1644005808d80a2 0x22a441485f9051a)))))) (q (q (q (q (q (w 0x1f02005c0070186 0x11ac44040c398ba 0x6fe26e87c0833f 0x2c077877f033e) (w 0x30c3bf419f800e 0x67c0df888108d6 0x17e4454419f800e 0x15d40cf863f011a)) (q (w 0xffc2bc85d70506 0x30a046c0070aee 0x234488877f01de 0x1e0058051000e) (w 0x6143e889a10fed 0x15644f985568017 0x1e94074878280a3 0x30e1de8044811b))) (q (q (w 0x1de20cfc4dd0f89 0x19da0dfc79b01d2 0x294c3d84203824a 0xa2e12e89f28417) (w 0x22fc5ea85df057a 0x5a421a42d5839e 0x1f120b4c3ff117a 0xeac36743bd89de)) (q (w 0x1f1409188bc892f 0x12a63c18007077a 0x15fe00389410212 0x12a40038ba311b1) (w 0x12a6003857f0f4a 0x246c2bfc1a30551 0x21440e68591857e 0xa3460781010222)))) (q (q (q (w 0x12a445785f90fee 0x21d442845df800e 0x250408680ff103a 0x462339c28d000e) (w 0x105c064868b941a 0x15fc02146a1885a 0x177c3398c0f0d42 0x1c3fb84a9115e)) (q (w 0xa3452b44a9851a 0x177e24d89468aff 0x11a43dd84db0c89 0x1c42339c7bf0b46) (w 0x210412a8391069e 0x19cc2b381fb122e 0x285c02b83051462 0x68c09c86a3039a))) (q (q (w 0x40408889af015a 0x10b420b811b1282 0x12a42bf85f3051a 0xcc44ce46738c6e) (w 0x404088831b13d2 0xb0c0c381cd1282 0x18dc339861b04ae 0x19ce25485f3051a)) (q (w 0x11a44448bc11179 0x4e4351891b085a 0x40421689af0346 0x1a8621689fb0236) (w 0x1cfc4d781a3149d 0x1a841618187039a 0x19cc60781010222 0x12a42f9828d0afe))))) (q (q (q (q (w 0x3240a4868a8aff 0x15fc21684171282 0x2e8c2368c508ce7 0x7c1ce8393072e) (w 0x1e6a345c10d01fe 0x177e17f85df08d2 0x2e8c350c469110d 0x17b22efc5df0f4e)) (q (w 0x68c28d80cb1272 0x26a44d780ad0232 0x7344a0868b0bbe 0x19cc12682c3030e) (w 0x12a42f9828d082e 0x68c48d457f8afe 0x8843e9873e8bbf 0x2b40d1851b0086))) (q (q (w 0x73415589a9135e 0x186c12b82c3030e 0x17cc2bf8673049a 0x1dba12bc28d0952) (w 0x11a441144a988de 0x19ce32e88e28aff 0x159c464828b1071 0x17cc16185e9057a)) (q (w 0x22f426e857e8517 0x1a2e3d88007105a 0x20b434581230951 0x95e12b87b1000e) (w 0x26ca254c49b0839 0xb24416468b834e 0x95e003825705a2 0x882357c3350d9d)))) (q (q (q (w 0x26cc11046b98b2e 0x7f41288bed1466 0xee42cf425183f2 0x1ef2367c5390a6e) (w 0x248c12846d389ba 0x284413642518356 0x1bfe11285c28de7 0xac414781a30441)) (q (w 0xd4c21d47178556 0x162c2c6471b89b2 0x16362e58c2a8b17 0x1d362e483c70b85) (w 0x1f123e1c0070f89 0x17d447547d38246 0x13040a747db8b66 0x1f4c3c14813896a))) (q (q (w 0x211e17c82569083 0x1d9a432c26b04d9 0xd2429e487594a6 0x22b2453c56d035a) (w 0x95c00388ab85f2 0xd2406188a69173 0x11a445c40c3835a 0x232245fc46f0cd2)) (q (w 0x73c5ea82bd0c96 0x236650b832c919f 0x26f2467c567119d 0x22fc3c2825701de) (w 0x158c5e24847908e 0x129424a869e917f 0x148e291841e91cb 0x2952478c6711a0d))))))))) (q (q (q (q (q (q (q (q (w 0x7ea423c8b9108e 0x22e60e7883906ea 0x23ce1aa835318a5 0xaf247cc6370ccd) (w 0x73c63880f104ba 0x242e17b87a4920f 0x22f247cc46b11f1 0x283c464491189ba)) (q (w 0x1f1248acbef0526 0x2486003811b1222 0x107c19b88f30869 0x1c42783ff0d36) (w 0x24440938c4f09ba 0x3f4428878b1136 0x147414c8c2f01b2 0xffc3e2897b0f4a))) (q (q (w 0x1c442892104ae 0x1a6e1f78b8481fb 0x3f4488c1730ec2 0xffc3e2897b0f4a) (w 0x3f60038257110a 0x1e9407e89110105 0x95c1ff87c512f6 0x22bc32f88851242)) (q (w 0x244647c8847000e 0x9f43b0869b0f89 0x1fdc02181a703fa 0x24be2b68a349247) (w 0x2444448856d1245 0x197c442808b1242 0x1c42388f9115e 0x1e0c16780070f06)))) (q (q (q (w 0x1abc20e48f9800e 0x31d2357c2f7083e 0x244617a86c9189e 0x1072355c6ab0d01) (w 0x85224bc41f092e 0xcdc64549218cee 0x248e1ff841f083a 0x190a4a8c0ef0281)) (q (w 0xcdc33b82f5042a 0x47c07783ff083e 0x1f124a9c60b024a 0x261e077895b98ba) (w 0x23e600388f904ae 0x248e4e380ef1245 0x242a1dec0070779 0xef445789958f02))) (q (q (w 0x1c442884704ae 0x1e0a1dec007033e 0x2676003888508d6 0x2db24d0c48d0c61) (w 0x25ec3d249b384f6 0x26f61de88bc9373 0x27160b989850ec1 0x25ec3d2808301f9)) (q (w 0x1c12b83ff059e 0x1e92041c11b0a0a 0xffc041897b138a 0x26744de8257000e) (w 0x20e0038783077a 0x1b2207ec30f16e5 0x258c1108a790482 0x18c431a86150b2e))))) (q (q (q (q (w 0xbbc5e787f7109e 0x1f141878a7705ea 0x224447c884704ae 0x1c1de899d0106) (w 0x12ec48d822c877b 0x184447a86310b2e 0x22bc4dc87f70bf2 0x95c1ff842d077a)) (q (w 0x20c44888f9108e 0x261c4ce8505000e 0x502041c00704ae 0x8b607784db1246) (w 0x16541a08ceb0c59 0x18b638e8778877b 0x95c14c846f0d2a 0x23e604188470cc6))) (q (q (w 0x20c47c865d0135 0x11bc0414923908e 0x12645bf49638ece 0xc3c627850b05ea) (w 0x248c47c825707fe 0x1e1a491c17f12c6 0x1974491896388de 0x582491c083108e)) (q (w 0xffc116841f196e 0x3bc0a0811f024a 0x1bec12b88f91246 0x8f40a0416184ae) (w 0x211c32e8161047b 0x95c49180ef0106 0x58452a808282c3 0x211e1398c4a82c3)))) (q (q (q (w 0x1fd247cc4990839 0x27ba491c6350b06 0xdda4c3c5f10aca 0x16da1bbc4370236) (w 0xf6c534499d8482 0x18c21edc6110ca6 0x1adc13846539936 0x53a138cc8503ce)) (q (w 0x24943ea49b9890a 0x27161fa8380937b 0x1db24e8c3e515e1 0x16a42c649e188de) (w 0x2b3432286430b56 0x14d434c85388b1b 0xd240da85388d33 0x27ee2da855693df))) (q (q (w 0x147e1a481ad0a3d 0x280e20e8aa50fa9 0x17d411081cb13f5 0x257e1a0895e8397) (w 0x2d024fdcc5d0f79 0x121c20a4a0f934a 0x18fc1848a14890f 0x261c3c34a158c86)) (q (w 0x286e4c38bfc9433 0x17c450c89db07b5 0x28a64c3869c9433 0x2574619805512e1) (w 0x1a524b8c17f04ee 0x28645148971130e 0x3d40718a1b0782 0x234429f83ff01de)))))) (q (q (q (q (q (w 0x286e237877c9433 0x2b8a514c0ef12c5 0x286c5148b2b0b06 0x22f2518c19501de) (w 0x145413b894b141e 0x3bc07a84db1436 0x283e0778a3111ba 0x1a76507846f0d39)) (q (w 0x2342507c91b07b5 0x12ec2658a190d3a 0xffc501469d891a 0x261c4fd877a9407) (w 0x2b8c44f49879406 0x18d431885830c22 0x238c44a49fb832a 0x252c3de49fb93f6))) (q (q (w 0x27ec5018a1984ee 0x25c24c3c69d130e 0xffc26d86530b52 0x27ee07780e301ea) (w 0x25c41f285a90b8d 0x238c514497184ee 0x194a514c69d130e 0x237426d89fb0b46)) (q (w 0x261c5148a1901de 0xacc48b46538d3a 0x21f44bd879c8d3b 0x1e6a4bdc3ff1406) (w 0x194c4bd498785ee 0x25ec237869692f7 0x11b43bd46538ca6 0x194c50187bd18ba)))) (q (q (q (w 0x27ee2db89dc92f7 0x14144bd80ef11b9 0x31bc4f046538ca6 0x280e26e87ae92f7) (w 0x25ee4bd80ef13c1 0x8f44b146538ca6 0x14aa518c65d1453 0x2bd411683230652)) (q (w 0x1ef4116c4db032a 0x11bc3b3432998ba 0xca451ac2771296 0x57c4a986ae8653) (w 0x22f466d88d10e2a 0x2c24440883b0c3a 0x23420afc3ff04ee 0x20ec0af861d0a22))) (q (q (w 0x1a220afc2771102 0x11bc3bc45118cee 0x28c4194887d02be 0x22220afc66302ba) (w 0x11bc3b243299262 0x261c5d1879d045a 0x198c1ff815f0652 0x258a0afc6530cba)) (q (w 0xca6077822d8cba 0x1ee1ff807b086d 0x1ea357c4db01de 0x25c44ae83551296) (w 0x38c07a83ff09b6 0x1a5203dc27701de 0x198c03d893188de 0x194c0af83291432))))) (q (q (q (q (w 0x90434f407b92f6 0x2b240afc2210782 0x18d430986150b2e 0x22a417a82ef0c62) (w 0xef447187ff10ae 0x142c24684990ad6 0x185435c4329989e 0x18c431a82410ca7)) (q (w 0x123424c86f90d12 0x1ffc42b88a911a2 0x234235cc4d9189e 0x1ae43088631091a) (w 0x268420e43298652 0xca41ff89f50c22 0x283a194ca3100f6 0x18c43178c550b2e))) (q (q (w 0x11bc34b876b0c22 0x3bc4b180ef0bde 0x3bc116832900f6 0x280c285422d8652) (w 0x16a437c82148653 0x181457a863f0c86 0x123424c82f50c62 0x1bec26d850b189e)) (q (w 0x165c0af8bfc8d73 0x18c431a86130c2a 0x123424c848f077a 0x57e285876b0efe) (w 0x9dc18f8ae11241 0x22f609288bc877b 0x237435c84690e39 0x257235cc22d0d72)))) (q (q (q (w 0x11bc0af471d80a6 0x15ac26d80ef02fe 0x3bc46e82ef05ea 0x1ee116807b0d72) (w 0x47c17a8af50779 0x1bec26d88bd0282 0x136c186891082bf 0x28d21dec2ef0df6)) (q (w 0xbd45bf415f82be 0x142c6278499077a 0x204437d84db07fe 0x11bc316415f82be) (w 0x1ae61d487aa8c5b 0x57e331815f0c59 0x252c357871d086d 0x18b613b84db07fe))) (q (q (w 0x24c40af80ef13c2 0x8b403d866302be 0x1dc44dc863080f7 0xc7c1828b9307b6) (w 0x200413b85ef0c22 0x20044e9807b1062 0x274c418415f80f6 0x20040af822d8cba)) (q (w 0x2e143de407b80f6 0x18c4329863482bf 0x2cac2cb891a8ca7 0x22f61ed89fa8d5f) (w 0x13ae27584e5092d 0x1eea468c63d0b8d 0x9ac34449118aa2 0x24c62da8a1e9243))))))) (q (q (q (q (q (q (w 0x2014149815705d9 0x165c2ca82211236 0x18443fb89310c66 0xc2c5f18d0692a7) (w 0x79c026831f12c7 0x9dc0ca82f5134e 0x15845d2895292e3 0x12344b888910a32)) (q (w 0x14fc3e284dd0a16 0x205417b87a51142 0x32fa4a9c07b105a 0x2541df497b8b4a) (w 0x16541a084cb07f2 0x18cc4bd89f8812b 0x123424c82f505de 0x1f1426e850b189e))) (q (q (w 0x213c45089531136 0x1ec40a8277105a 0x1e0444243bf8c22 0x22bc41683bf1216) (w 0x25c43e243bf80f6 0x9ba4a9c53f1142 0x9dc553426f8542 0x22841de8980930f)) (q (w 0x20b44a98814877b 0x26d434c495380f6 0x14e234cc5610a32 0x1a641a481070076) (w 0x158428c84c302ea 0x1f1462e87831216 0x22141ff89531122 0x20b440a83bf077a)))) (q (q (q (w 0xffc275410780f6 0x30b425741758c3a 0xeac5b982150e26 0xbd40ba841f083a) (w 0x168c30e83ff05ee 0x22841de81071136 0xefc4168815109e 0x2054316810780f6)) (q (w 0x237403d882d077e 0x1ec416810701de 0x3542448414820f 0xa4c4b582ed01ab) (w 0xef60858bea82eb 0x2a2a1dfc4ff15e5 0x17ec57d4489851a 0x13ae1468c64895f))) (q (q (w 0x1c42126c2c90499 0xc9c52f462d8112 0x1c462028c308d33 0x2cea4a9c5f918cd) (w 0x5fc62349a18bf6 0x26e61928c32936b 0x272441c1891105 0xb44467409d8592)) (q (w 0x30e04280c2919f 0x256238bcb390e2d 0xb2446649598646 0x22e62b488b8919b) (w 0x288a2c5c5730b15 0xc9447949e18ae6 0x25ee2ba897a91e7 0x30aa4fdc5e5161d))))) (q (q (q (q (w 0x33bc1374a0f95b2 0x14ce29987f884df 0x1cfc107831b0d45 0x25d410e8b4d164a) (w 0x2e2a3fcc2cd1206 0x157c48f873f142e 0x17c44ba89030ff2 0x22223fcc28d059a)) (q (w 0x2d343d484691376 0x32c0be49bb8ff2 0x11bc51e81190442 0x6c448f89f5171a) (w 0x2ce44dd855f0a32 0x105c1558a491336 0x1fe414682cd0be2 0x8f43c3417d80f6))) (q (q (w 0x1a9c0a488828ff3 0x1abc5a6400b8016 0x197451f80610016 0xa342f982cd0532) (w 0x1ec2168a290017 0x15944d8406182fa 0x12345a38b2482fb 0x27ec2d0850b171a)) (q (w 0x2914182899b0c8a 0x136c16681410236 0x1e3450486a28d5f 0x18dc5d18941164a) (w 0xe5a3c6c46f059a 0x26a430a896b0196 0x282c0c389410442 0x28f44f985b91716)))) (q (q (q (w 0x157c28c8b8d182e 0x17cc31b86af0f1a 0x1eea357c2cd051a 0x1abc62e817d0cc6) (w 0x1ec03086af11ba 0x46c4ed861a8d5f 0xffc1bb461b8282 0x186c50d84db059a)) (q (w 0x1e3623487ba8c37 0x186c46e8c5d0c36 0x186e030807b0d5e 0x11c42368ba31015) (w 0xa6430d8c6f0eda 0x107a030c06100f6 0x19743fc447192b2 0x186e030846f14aa))) (q (q (w 0x1eec0b084db15e9 0x198c05446af98ba 0x582357c56f0d5e 0x1abc23781618efe) (w 0xe02030c61b00c2 0x13bc07e435f86be 0x17642f282c68c37 0x228404181068d5f)) (q (w 0x8c42e147f980c2 0xc3c4c088149107 0x1f144508083115e 0x31743c148dd80c2) (w 0x12743d28b051377 0x1f1426e87f90a16 0x1844dd49f580c2 0x23d410e84f49377)))))) (q (q (q (q (q (w 0x26ec1658a3f0552 0xa3403087f70a3a 0x87646e865f0ff2 0x207415481b1149d) (w 0x22444dd82cb09d6 0xa3403087f7043a 0x27d444288dd0ff2 0x228404180610f8a)) (q (w 0x32f42d8406180c2 0x13d61668940843b 0x1ee030807b01b2 0x228403081690f05) (w 0x70c030416989b6 0x5a43fcc1070387 0x5a603d8885115e 0x10b432e817d0015))) (q (q (w 0x3da005c169020e 0x1f12005c00b082e 0x1fe400540f796de 0x157c2d9854e8017) (w 0x28340dc41698a32 0x1db4074878e8a9f 0x22bc2a887c48ff3 0x130c31887810c0a)) (q (w 0x1ec0058061011a 0x2ad2046c1070386 0x23440a82770cbe 0x232a005c07b0016) (w 0x584005407b8dbe 0x2340778256811b 0x186237800b00c2 0x18445080830015)))) (q (q (q (w 0x1234315896c8017 0x2e003800a80c3 0x18c2041ca070f79 0xa4c0e5408d8bc2) (w 0x246c5f781078bd2 0x9740784161839e 0x70e25e89bc81e3 0x16cc1ae869d07b5)) (q (w 0x1dc431884bb17ce 0x1a765c185fd0c22 0x21ac26d8bcf1379 0x201c17b87970d3a) (w 0x2c42f8867103e 0x1e9426489bc91bb 0x2054448882d05ee 0x21aa46ec8dd08c6))) (q (q (w 0x219c403865d14d6 0xa8a4ddc8dd0016 0x85418f49f5850e 0xbbc17a8b1b1417) (w 0xc941938434942f 0x1b40388677064b 0x27d457a8147142e 0x1a22193c4db032a)) (q (w 0x27d418f8677061a 0x50250cc07100da 0x19dc5054a1b823e 0x1c450c818f1447) (w 0x63e50d827700da 0x51a505c2f51415 0x20fc446818f831e 0x10d250cc23d064e))))) (q (q (q (q (w 0x1bd437c8c0508ee 0x282e4908a0a9453 0x28a423b8125086d 0x28646374a318df2) (w 0x160c3ea4a198cba 0x199c45ac611116a 0x141450c88151122 0x28c61f28a309433)) (q (w 0x2864416822d1001 0x282a116c8dd1376 0x20ec44488dd8cee 0x237445749bb9102) (w 0x26ec23488a1109e 0x27d40a3806d00e2 0x11a443e48dd832a 0x11a442e49bb9122))) (q (q (w 0x70a51ac8671433 0x28d423188850cbe 0x70e00589bb11ba 0x2054403845f1015) (w 0x207c22f88229377 0x8b44dd81c3105a 0x22d445741c38016 0x15944338891064e)) (q (w 0x159440a422d8016 0x20b2116c22d064f 0x8b611688b58aca 0x2244442899511b9) (w 0x22d4193822d0aca 0x1340e341c38386 0x8b64d381e7038f 0xc7c18686bf0d6a)))) (q (q (q (w 0x9dc0ca82ef05ea 0x1afc35a81c6864f 0xc9c3398786916b 0x1dfc17b87650992) (w 0xc9e29f800b0eea 0xbbc17a82491169 0x1dea45ac277063e 0x1e0c3b7876d064e)) (q (w 0x1a743cb41c38386 0x157c005865d05ee 0xc9c0c7886a864f 0x2c231883310c6) (w 0x102c40243278386 0x24c45d2822112d6 0x8ec0c788af0c22 0x257c1a289430a6a))) (q (q (w 0x213c45085190ac2 0xc9c00588670fee 0x118c403418f8386 0x2c0c788150387) (w 0x2c46b800b11aa 0xc9e00587b6831f 0xc9a34ec4db13f5 0x27e431948d798ba)) (q (w 0xc1412782c10bca 0x1e2413184c9063e 0x1f0433b82f70d12 0x47c46b87b30f62) (w 0x51c0a080710236 0xb642fe8c5d0afa 0x31743d7818f0c02 0x23761e589b88afb)))))))) (q (q (q (q (q (q (w 0x136c34e8c770a15 0x1a7628286010f0e 0x160c2cb87d50ef5 0x1d941828bad0eaa) (w 0x184413b82f7063e 0x2c3ba876d0d3a 0x23041e58c9e8d3b 0x10dc21d88ef080a)) (q (w 0xf2e26d8af71872 0x93c45184050d3d 0xf942c185c30b42 0xc1447f8bad07d2) (w 0xbdc18f82ef0eca 0xf2c3c3861104ee 0x17f43bf876d02fe 0x1a7408d800b0eea))) (q (q (w 0x18043b782d905ea 0x160c2dd8cb48d3b 0x63c2be869c9147 0x1a76490831e831f) (w 0x15844a14921842a 0xf4c05a49958a32 0x1e1c4ec87669377 0x1dd425e876d11ce)) (q (w 0x15f40c787790016 0x247c4c982d4831f 0x2c433856705a2 0xb44467828a8afb) (w 0x83436d428b839e 0x15f4231895a8db7 0x9540fb457d831e 0x12e42628474919f)))) (q (q (q (w 0x1e6c4a387a892b7 0x1aba4fdc48d0992 0x20e44f9825d1326 0x27ec318808d0aae) (w 0x18c24fdc1cf0bfa 0xbdc4fd8611162e 0x235e6788c5d11ae 0x8dc3198bad12b5)) (q (w 0x72c2d9818d03ee 0x17a414988c90546 0x18440e782830312 0x8ec11b81f692b7) (w 0x1eb448d8bad13f7 0x17f44ad82c70f12 0x1a43db8611039e 0xbdc0a081470236))) (q (q (w 0x25ba4adc00b18ba 0x33c251ac519035a 0x235c300866712b6 0x1e5a2bec18f0afa) (w 0x233a46bc4bd0986 0xa8c41c818d07b2 0x73c14185e91192 0x16f425683b0919f)) (q (w 0x139401480230b7e 0x1c4c33b8641186a 0x248413585cf136e 0x1ecc3e087c90546) (w 0xc7c13081f7031a 0xbbc46782c7060a 0x47c092806905ea 0x18740a081470236))))) (q (q (q (q (w 0xbdc62e85050016 0x20e2011c5fd039e 0x31c21d8c331065a 0x239c01140f181e2) (w 0x33c400582f711ae 0x80a011c57d031e 0x80e3fe8141023e 0x15f617882fb0d8d)) (q (w 0x8e0118569031d 0x28a20c7c0290a55 0x173e26d8a0b07ca 0x1dd2467c8e70f0d) (w 0x2486005802308ba 0x1b2c17b870d180d 0x30e41f2870d880a 0x13745c284370a16))) (q (q (w 0x1dfc0bf861d0ece 0x1a0a4adc7790016 0xf9451486890616 0x13745c2850b1872) (w 0x1de44ad87670252 0x1dfc0bf853f1242 0x2fba011c0230ede 0x1684182855d0bd2)) (q (w 0x10ec47788c106a2 0x18c2341c5fd086e 0x281c3dd49218992 0x281c3db495b88ba) (w 0x256e005895b147f 0x30e457a8a311415 0x251c28687b309b6 0x256c26d853f140e)))) (q (q (q (w 0x28c608d8a4692b7 0x10ec477806d11b9 0x256c14448dd828a 0x291e4c0880092b7) (w 0xa2e2b3828b0151 0xff42f38a2b0871 0x212613b88489457 0x27e252bc45d0f35)) (q (w 0x11743dd49f9849e 0x2486308892094bf 0x60e33b81831891 0x92c2d981550039) (w 0xdb41a3833f122e 0x10ec1fe84d10856 0x60c023804f0872 0x14fc0ec81cf0ad2))) (q (q (w 0x341a0aac6110992 0xc7c3388a8b85ea 0x554405827700da 0x374075814514be) (w 0x117444488811076 0x364073895b14ae 0x55622e89fd0046 0x1d5c26881770811)) (q (w 0x1026027806b0876 0x60c13b8a8b063d 0x48c4c184090ce2 0x235c3db88631066) (w 0x21ac3cb885d0cbe 0x39c4ad800b02aa 0x55601180dd01d6 0x7842f281bd17dd)))))) (q (q (q (q (w 0xc7c15083050c62 0x199c16c881904ee 0x13c0c144098a0a 0x27f64c188c511af) (w 0x3ac20481d90f92 0x1ea426488a901ba 0x256c011885701ce 0xf944dc440982aa)) (q (w 0x1b4124851094af 0xc7c15081e703c2 0x374075878f04ee 0x144607387930f42) (w 0x14440ec89fd0f11 0x1e4c3d080dd01d6 0x2cdc344451181ce 0x1b418f86770542))) (q (q (w 0x27ec2ce47a184ee 0x10ac611833f175a 0x27ee2b484c90c22 0x51403485691456) (w 0x13c52b49fd8bea 0x10ac1be89fa9457 0x192c2ab437d8992 0xdf42f585e70dce)) (q (w 0x73c2fa811b0ad2 0x27ee0e789fd1242 0x27f65c28a2b1189 0x1ecc3e087a10f5d) (w 0x374075814513fa 0x4f45e587ae8f43 0x14fc4fd87a10246 0x8c0aa851101b2)))) (q (q (w 0xcfc215413d8812 0x192c50686e6867f 0x20e42ab8365065a 0xdf42f585e7081a) (w 0x24842fa81cf0ad2 0x10264fe898286fb 0x143461c804f13a1 0x23143888b6f028a)) (w 0x1edc288c12309ba 0x187409e883310c6 0x55401180eb0016 0xaac463027b))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,8120885333),(5,16979255381),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,9335092931777203462164),(26,101167217582213),(29,8117310574342186369157),(33,9408668234492650209430),(40,76775866388575340004229286),(45,9076843046387410083975),(47,13825794191),(48,636377653311096785368995504210),(51,7305671843998910709895),(61,572017632728301606),(63,8560068465856640852101),(65,1026890540740435993),(70,140754468757724),(74,1139536613564719249),(77,139644487065687),(78,9408979009256023203997),(79,5476443726140886604736308961148934),(84,140754200363177),(85,3221610527),(86,15369412777),(91,7637744768020833730696),(97,1135033011521355909),(106,117661972979867),(120,1144041314314608809),(121,11342766187),(123,1116958684795863127),(125,207993875794555023565875363844),(126,69825901346847),(131,77077581330112742876848290),(149,88255274419400942389723140),(158,626472621802425019663250792473),(167,981897982156111924),(170,626467483203608870835714433049),(175,1026875697132134480),(176,77077581330115491655917730),(177,7181320242),(180,1148554809681158351),(183,423364206113579034),(186,75566387139607554990522555),(189,127008962699433),(190,140754200354997),(191,548888),(192,68726255288356),(193,2150098842092005724175913306865668),(199,454917440850173957),(206,10773132750418941878276),(207,1116958684795887703),(208,10773348927599370608644),(219,810742502202318980),(220,1026915284316102788),(221,1026919682631049348),(223,8264843990133075779605),(225,136900472635432),(226,1324083581899038726),(227,1324114368627269641),(229,631419546256495266526410383522),(235,1035923583082487942),(237,4058747622506346389541),(241,1319609671501783044),(248,815249400431542409),(256,15906512944),(257,1002761960408134027596234170388),(258,981897982156013608),(260,69824827088918),(261,810717760304373812),(262,1806001728584532012),(266,1819524075560099884),(269,314468810091802611547632033836),(270,311994441502579288907440308268),(271,56630217932847),(272,102266259734690),(278,727939574434684794745586524196),(286,1143983580423331860),(290,69825296998447),(293,7305671841799350550630),(294,127005741097110),(296,76473118411300978417803400),(298,139654017433777),(299,92914571714612),(300,1144052860663316666),(306,391858250309730311),(308,3154370577),(310,69826236514351),(311,262474420603564629880805171218),(312,32040297616810030670086150),(316,22542404493329),(324,810717757753950233),(325,136904701190294),(334,1134991228670017588),(349,631424986680919950936589779111),(350,104465954029718),(354,262463237560018752958403493892),(362,1144041311294529686),(372,1108009767241474203),(373,12950091770787864870978),(400,80273342496835),(402,6308945987),(403,139102448705566),(404,756658069886918696),(405,887298196832829572),(406,896305396087570564),(407,950348591616016516),(408,124804368744580),(412,1459221260487196741),(413,1459212463857246212),(414,1459221259950268420),(415,990909030104408212),(423,1026937276964839556),(427,1468220762757849094),(428,1468229558850871302),(431,8560226112736332939399),(439,1062975419496824969),(443,6788973832908948824146),(446,42374274387266900861695351173527306388),(451,90716957876322),(454,1819512526862622749),(455,15053020595190753755202),(457,923326993851793540),(459,932334193106534532),(461,56631426015279),(462,986377388634980484),(463,5369102381),(464,119860593524899),(472,70126220694607953212260484),(478,707149264137011284),(479,1148538315932745878),(485,38387305919405099762155542),(486,15089819494548301324294),(488,10847149439983603220503),(491,9187550532977523703905),(493,9445881522749001294014),(516,30831187460353555297353732),(522,981902380739747986),(547,8412530502476195242009),(568,2150183033198901398153131014127620),(570,981897982155915292),(574,52232909922324),(579,1004420378876600466),(580,117110136447109),(587,20605184107795874617124120365495451668),(595,59243416400319521383055493),(596,563003285440184340),(597,2150173130585465956269840052797468),(599,130857387729111),(618,105011884302439),(623,68727664918605),(627,9408668239440452534422),(629,125906229338245),(634,16711590036),(635,2555846082063747991168796903096350),(648,2515281263460796789565940236984324),(651,16911867934),(653,15436906723),(655,127008962322565),(656,4501496501875354517541),(657,3726688205987186515988),(665,1153060607123431581),(672,6235751681621865832472),(679,68916667699208916605010071),(680,69827176357919),(685,1071984270166909094),(696,1040435979876712617),(701,8523224517304854429828),(702,222108462727197),(703,136901278040116),(704,12027736546106338050089),(709,37782953658532082238308398),(710,2576128493480935982975078092800031),(711,68726255394893),(712,631423775762667308418344468642),(713,13429788191944442740780),(718,130307430383788),(719,138554371571884),(728,13503584176538181550126),(731,131407076245678),(732,139654017433774),(743,172881056735826857625537427377146489643014),(751,9408699764637844152482),(769,224307217989731),(775,56631627382820),(781,69825901289503),(783,1153060609606852781),(790,1040445326530781329),(803,59380406312996),(809,9445872502353861918882),(811,1153061708313116862),(812,572025877991768095),(816,1031448572636012581),(821,1751936540138848260),(822,828761843413213269),(823,1769950938648330244),(824,1787965337157812228),(825,140204713124060),(826,1751958533056086060),(827,1823994134176776196),(828,3318039),(829,1842008532686258180),(830,7748447747163028619411),(833,69822255232231323395088406),(834,3318025),(835,3350793),(836,222108462784558),(837,9335097462319832473769),(838,3318031),(840,92369446740008),(841,75564874290398735776366746),(842,8264952076524132671509),(843,810733705034899477),(844,32039670540121858879045636),(845,53332152672273),(846,222108462858293),(847,262470492037476332793191841836),(848,138555176222816),(849,136901949825159),(850,3318043),(851,140200081907862),(853,2400521),(854,3252517),(855,138001461330070),(857,3350821),(859,3252519),(860,307042076661112990063823175724),(862,3350823),(863,1769972931565568044),(864,1787960941393371154),(865,1783483730447679532),(866,626473226154834510923420565649),(867,1819512527466643500),(868,1842030525603495980),(869,14352044320389790793794),(870,14499618272979467206722),(871,9298203974172413362340),(873,1026875697132200023),(875,136349911851128),(877,38085074311363110877102110),(878,3350847),(879,67627347927078),(881,3219781),(882,3252549),(883,1148522370530853014),(884,3318085),(886,3187015),(888,3252551),(889,69827176529967),(890,3318087),(892,14942340130748496445506),(893,5704802357),(894,14610298737421724516418),(895,60480387653669),(896,9224493560170953719986),(897,14757962780698666025018),(900,3318097),(902,168797668150209148110095522582536890368053),(903,876585),(904,50033617788953),(905,3318109),(907,828761848916811924),(909,463924093772226582),(910,4685909891720339972103),(911,8523079697),(912,8264956589469608894489),(913,684593876161511445),(914,80273342496875),(915,756685010740740136),(916,1026900988382969956),(918,3285357),(919,1643868844672458756),(921,1117010915222388856),(923,954843394345042004),(926,1134987379439861884),(927,1143994578694602878),(928,963850593599782998),(929,1035908187637710950),(930,684627416702812184),(931,1008886589873487968),(934,7248404528),(935,657604719426961424),(938,1040435979876663446),(948,68726255427661),(952,140204713124045),(953,810728206269186100),(960,140204712927389),(965,8523422683936004055175),(966,16710893598),(970,54429382639636),(977,69825901346854),(981,307042076661112988414421516332),(986,80273342496798),(993,136345281011742),(997,77380661434351023514378446),(999,13429720619804935921701),(1001,1116958684124225559),(1002,486444288650321940),(1004,1031448572636463213),(1005,9408979015306290381007),(1007,68725181653069),(1009,9150242661430939549736),(1011,123314344747336099095494722),(1013,463926291520200745),(1015,69825498677279),(1016,14942159953224739758086),(1018,486444289657053225),(1020,6198808653876867432469),(1022,454892702778163205),(1026,1117012568181407864),(1033,9335065932723052249140),(1038,1116976830361927800),(1045,6375989296),(1050,1044962122311188646),(1052,1044962122311188649),(1054,2251609936497483573855380341899308),(1056,1116976278525370391),(1057,67),(1058,463893304023654407),(1059,32038674262801896630968326),(1060,1819524075559919645),(1061,138001058799764),(1062,9408668237791386419350),(1064,1116972980930379896),(1066,1035926878865449012),(1068,507921),(1074,8523710511),(1082,684616970737999896),(1089,7382368301),(1095,463897153052680228),(1100,9408979023552627589310),(1105,9335043363041358626897),(1107,129757741392005),(1109,138555109081141),(1113,463924093772251215),(1114,3911169139928226652169),(1115,1107989974287294614),(1116,1040455771085996201),(1117,69827377741886),(1118,77380661434359820144066734),(1119,8523427187534893187208),(1120,69825297276990),(1121,8523332619641111781512),(1122,436896997308620825),(1123,68725987065933),(1124,1071984270166614182),(1125,69827176489022),(1126,9408699764637844127892),(1127,9335065932169672114200),(1128,572009384847597616),(1129,60480052568134),(1130,98964100251700),(1131,2150111225421887147611667640164356),(1132,74356280539201229489848452),(1133,10268639328),(1134,2576118587844743040491321496322052),(1135,98966314844212),(1136,463918595878076423),(1137,140754603188444),(1138,2535563671855448907461402672087084),(1139,140204712927452),(1140,10268442708),(1141,9408979023553500029150),(1142,9076843046387410722982),(1143,572017632124526614),(1144,262463237929012188374643032068),(1145,262474421489161483201370275844),(1146,140754603188460),(1147,1012666085185398941849200246788),(1148,436895898602676244),(1149,689132662241525788),(1150,139104999932013),(1151,1139548151188422704),(1152,9224480048822248685746),(1153,101167217746067),(1154,117110337872019),(1155,9371986446864805601430),(1156,1148522370933604502),(1157,136349911810101),(1158,1564720),(1159,101715093651496),(1160,1008876143707422807),(1161,10268639318),(1162,631419546256333135840313393314),(1163,1071984270166769830),(1164,1071984270166769833),(1165,140200551743650),(1166,8117526766917120196756),(1167,1148557009912398008),(1169,77380587498685012136861737),(1170,140754468700269),(1171,140754468577477),(1172,69825297342526),(1173,116010826121366),(1174,9335052421375286984858),(1175,1148544913941799047),(1176,1148545463832322223),(1177,46733808001044),(1178,140204712927445),(1179,1040432680804884615),(1180,76473819184912146277613718),(1181,67623522172948),(1182,968375086901149846),(1183,118209849352345),(1184,12349513876),(1185,1044961022799683748),(1186,684600476050317336),(1187,69825498677335),(1188,13540387581146570522690),(1189,8523218975),(1190,1148555905367113890),(1191,1148557009912447198),(1192,46732801155094),(1193,9408965508355497230498),(1194,9298203974172413624516),(1195,76171071437359852419358856),(1196,32040223973969267557703684),(1197,9335092931775525740569),(1198,572010484829143110),(1199,1139538264443338957),(1200,47833453633555),(1201,32040297639329678275895302),(1202,9408947487359716966578),(1203,1148555359101272242),(1204,116558702215221),(1205,1126026915603955899),(1206,71335183677961888196108370),(1207,8560320698775009263749),(1208,3911169166317311041567),(1209,391842306719981593),(1210,101167217746053),(1211,69827377856604),(1212,5132058759699407531524040141357188),(1213,33551491928950896100589612),(1214,22541666271249),(1215,136903559659604),(1216,507945),(1217,47830836387848),(1218,6510329873),(1219,136347965653033),(1220,68727664844892),(1221,68726255534148),(1222,563005485268770884),(1223,810717758425391156),(1224,810717758425366580),(1225,10133643284),(1226,127008962683044),(1227,12080873597),(1228,81919790981188),(1229,12349513892),(1230,131407076245551),(1231,125906430894253),(1232,70126220933327874010955926),(1233,98967321813032),(1234,56631425687559),(1235,55528894308390),(1236,16711590021),(1237,382835108740366361),(1238,515045322516465967765447049350),(1239,16711590052),(1240,140754200363189),(1241,7248551953),(1242,885524789128048197636),(1243,69825297104947),(1244,3763487110841554223108),(1245,67405252188283597323616392),(1246,77380587498685011130130452),(1247,139652338729008),(1248,53332622876701),(1249,589329282504707858800415850583),(1250,8560221604188903317640),(1251,6510329935),(1252,139648446742653),(1253,1148557008368713906),(1254,117658214178902),(1255,117656267702313),(1257,98964569751593),(1258,138552692867125),(1259,9999425558),(1260,8523161631),(1261,1564713),(1262,9445881522749001547966),(1263,29138735923205),(1264,32946955232168386186657838),(1265,29138736037907),(1266,9371909852130196578344),(1267,1126035161941188755),(1268,63777626147688221615734916),(1269,810732055700734004),(1270,75319768064036),(1271,1044961022799421573),(1272,138553498271797),(1273,139654017376430),(1274,29139474219027),(1275,1044961022799618212),(1276,130296356143151),(1279,60480052420678),(1280,495452589698629654),(1281,756658070088245288),(1282,69827176489054),(1283,69824827088921),(1284,17047216301),(1285,222109872504885),(1286,117657945956485),(1287,250093509938992624270833991716),(1288,69827176046639),(1289,954810955395702807),(1290,314473646016437503046470615084),(1291,1819524075560017961),(1292,136903425523796),(1293,47830433693715),(1294,990909030103941189),(1295,1071984270167023791),(1296,12148088996),(1297,314468808947892792199745683460),(1298,69827377872990),(1299,9076838540034976899143),(1300,551275048751903001356574278560723528859654),(1302,66498779337617297264885796),(1303,1035944471051493460),(1304,101159297933335),(1305,124806919266468),(1306,8560329707623531487365),(1307,756652568838610967),(1308,1040432680938946695),(1309,8449437547608159715461),(1310,1108016912322150575),(1311,954832945830068249),(1312,9076843046387410583687),(1313,60480052568102),(1314,1040435979876737174),(1315,98967321296948),(1316,101167217918085),(1317,69826236964912),(1318,1107986675349635135),(1319,9408668239440653861014),(1320,56631627399206),(1321,69827377684511),(1322,17181909161),(1324,1747442840008957956),(1325,9408965508355497582782),(1326,563009333827960868),(1328,6510313549),(1329,130307430383781),(1330,1026922432013565992),(1331,2150190453584585897409895756611588),(1332,9445881522749001416894),(1333,116556756058153),(1334,16040960048),(1335,131398417907757),(1336,77380587534779237883355304),(1337,91820294275113),(1338,9076838537839242789014),(1339,69825498669118),(1340,15053020599039849799746),(1341,64079746868077093224218708),(1342,1010197459510404199903207759938),(1343,60479918178381),(1344,15944596389893),(1345,53332488708127),(1346,423386199231766547),(1347,9372085537605775261916),(1348,9445881521099733065823),(1350,25994340227052891329839108),(1351,8389484636),(1353,14905536726140107472942),(1355,7859209291242790887558),(1356,12148048020),(1357,53332421550148),(1358,69825498669085),(1359,69825498669141),(1360,88859811093664354990891014),(1364,1153060608129613891),(1365,53332421550111),(1366,46731324760083),(1367,130307430523052),(1371,37480611379034499618013212),(1372,53331683303455),(1373,6510256205),(1374,56631627227183),(1375,3099395315889445421062),(1376,66498779337645340180627590),(1377,8523669571),(1378,69825901404230),(1379,6510313551),(1381,12147957908),(1382,69825297080351),(1383,14647097636780345909273),(1384,876624),(1385,9371914346387263750270),(1386,16913301571),(1387,68725986992208),(1388,7181475876),(1389,563005485268770852),(1390,563005484933226573),(1391,7449477167),(1392,46731995848709),(1393,59380540940324),(1394,262473817100029646078455365636),(1396,56631426293839),(1397,1459212464192790532),(1398,59380540940356),(1399,55531578957860),(1400,168797668150216573936684183442075429158916),(1402,8523702366),(1403,8523595835),(1404,441403896880578610),(1406,56631627014151),(1407,69827176439887),(1409,108312969494662),(1410,12147990681),(1411,22542538678277),(1412,454889953395154949),(1413,76170185763930494244798588),(1414,8117535783463230546077),(1416,90716957876292),(1417,7181475908),(1418,69826370846779),(1420,8043748802220791185540),(1422,117110136406173),(1423,8523218991),(1424,981902380337037398),(1425,1819512527131123753),(1426,1121521663688933544),(1427,486444289656987689),(1428,122408425186410819356295234),(1429,140204713124076),(1431,110621361560689984376537134),(1432,68726255386672),(1433,68725987065941),(1434,68725987065885),(1436,12349513891),(1438,959366236432547868),(1439,15053020599039984091202),(1441,68726725247067),(1442,14026547292),(1444,77380661420849021262217422),(1445,959367887847833757),(1446,9408979025202096021672),(1447,139652338729001),(1448,56631627333679),(1449,14227832899),(1450,1468220762757849127),(1451,7248584771),(1452,98414478770258),(1453,8560118005452541853745),(1454,828761849185075237),(1455,88255311515560969450618884),(1456,454914145603756037),(1458,69827377815646),(1459,68726859538480),(1461,131404995559591),(1463,53332488675359),(1464,6510313489),(1465,69825901346878),(1466,69825901371423),(1467,1182076985717114726686936268536857535531229215),(1469,13503584176538181550119),(1470,1139548160047939757),(1472,990912328840544404),(1474,53332153073695),(1475,1121526065091354820),(1476,6678478045741919027240),(1479,15089616805076205092868),(1480,68726389776452),(1482,68725987041367),(1483,69827377872958),(1485,9224480049372071608498),(1486,68725986992195),(1488,436895897662758937),(1490,1148545463832297679),(1491,69825498636355),(1492,1071984270166999255),(1493,5839020054),(1494,1139548160517644445),(1497,14610298719827592052777),(1498,563017580165218372),(1499,722987208006830026910370938884),(1500,1139548158973681773),(1503,7382630441),(1504,139652338819167),(1506,8560329682881567031432),(1507,15905456176),(1508,238717171281338376),(1510,968378385436033174),(1511,14831853662),(1512,1148557009039925468),(1513,1148557009039925461),(1515,7859141737249454194841),(1516,117110136520857),(1517,14295670937),(1522,8523224517305122979973),(1523,981901280825409620),(1524,125906229469332),(1527,1040435979876712614),(1528,47834460635158),(1529,9408911461862038323398),(1530,9408884439712303276198),(1531,10847149439983603220486),(1532,127008962560169),(1533,83019436843090),(1535,1193512179262144556),(1536,8449626711987856973988),(1537,16040902799),(1539,105181121517887267174752284),(1541,5369094183),(1542,116006664814642),(1543,12148088980),(1545,1148519071995838512),(1546,22541666254865),(1547,9335097462319832539309),(1548,307042378892567893171361120322),(1549,139104998924305),(1550,1153061705090981983),(1551,572025879065796695),(1552,563003285574426644),(1553,1031445275242807444),(1554,9076843046387410346119),(1555,572010484829134927),(1556,15906668685),(1558,69826371084375),(1562,2576128491667288936085707345477676),(1563,1022438075987951764),(1564,6510329933),(1565,12876304794493026664514),(1566,20605184100368234344513846969725632540),(1567,19948973304261589440970756),(1568,423386199231815687),(1570,8412679160296561352741),(1572,19948751844240868136501252),(1573,32038674249289998237229062),(1574,13429788191944442880044),(1576,1008926177124515936),(1579,454892702778335252),(1580,8560118009301034123397),(1581,69827176529999),(1582,47830836387860),(1584,119687567288493311217205314),(1585,9187334327205899813014),(1588,8117526774614708363397),(1589,423386199231815705),(1590,9076870067985174806697),(1598,69827377815614),(1599,382835107062530056),(1600,47831507476487),(1604,53332488593477),(1607,1010196854899861886605644628034),(1611,810695765172363287),(1614,6778798125),(1616,224857241853998),(1617,262472608211103519599787155502),(1618,2150190453584401461496005454520324),(1619,309517049676330112222436474926),(1621,1107983376008601623),(1622,97318457409577),(1623,262460819671553603842240454660),(1624,68726725238869),(1625,97927603561242183510564868),(1627,37934829043717),(1629,32040297616812779986280454),(1633,454917444138770437),(1634,463926292795170823),(1636,8523726907),(1638,15053106172381042032706),(1639,122406174390860263559675910),(1640,262472608100405034161413668908),(1641,7248412713),(1644,68726725271643),(1645,15089828501747556081668),(1648,123615284790505620648378372),(1650,6789203551128319410278),(1655,26391030702085),(1658,7248404551),(1660,1148517421923115158),(1667,1783483730783207455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753176 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140e1c883950a05 0x2864318848d16dd 0x21ac3db865d0c22 0x554005813d12b6) (w 0x556262814e827b 0x20c40058935103d 0x14423d0c13d12b6 0x1874400827719de)) (q (w 0x1022490c81b1052 0xdf43c880db01ca 0x36429f842d1242 0x2c3e8881f0046) (w 0x1e84411895b1062 0x552204c13d0f62 0x101421b41558972 0x3e2490c4e50f43))) (q (q (w 0x3e60bf866b0d1e 0x9c43bd8bf90ed9 0x3e401680250b1a 0x2ec094843506a2) (w 0xc3c10485cd0c16 0x5fc29f855105ee 0x1dbc2778acd0efe 0x1d9c204800b0046)) (q (w 0x1dea016c4090f0e 0x3e60c68195132a 0x1dd2094c2f70ec9 0xb40058409126a) (w 0x4a4216837c8413 0x2c3ba876b01b2 0x10e426c83588253 0x101c05d86ed086e)))) (q (q (q (w 0x13403a89b50cfe 0x9dc67781e103ce 0x1db407c82719836 0x1844011853f0252) (w 0xb410487790ede 0x8e204800b0eea 0xb52016ca270869 0x9ec3a840f9859e)) (q (w 0x252c3dd412984ee 0x2c474420984ee 0xb432242d58046 0x274c400402d9182) (w 0x118441140f981f2 0x154606c8a1c86fb 0x2b8a335c20d0e05 0x15443fa467f832a))) (q (q (w 0xff42e88a2c8aa3 0x21f433f887e8d1f 0x8f233fc8231016 0x1314628423d81b2) (w 0xe8419747f58972 0x1f6e27e87da9183 0x143a474c3ad0675 0x98c18f44a18942)) (q (w 0x281c5ec877892b7 0x248a4e8c7bb051a 0x30e42858abf091a 0x10dc13280bb0016) (w 0x12344de80d90d1e 0x2b8a05dc1950a16 0x286c66741db83b6 0x49446e468f8fe2))))) (q (q (q (q (w 0x140008cc511bb 0x31a2491c57d0d1e 0xc344ad49d3868e 0x2446302891093f7) (w 0x76a0e3c1c703c1 0x26f24feca4b0b46 0x30b437c45518aa2 0x18c424683289433)) (q (w 0x101438e4a1d8c22 0xf2c10a869f1452 0x270c0e982210446 0x281418285a1101e) (w 0x181430a86430c7e 0x18c404688650bca 0x30e424688a3184e 0x1f34401850b0a1a))) (q (q (w 0x20644f28af71022 0x15f21e5c42d143a 0x14cc3d484930df2 0x215c12780bb1062) (w 0x160c30885c3112a 0x12341f286350c62 0x1c3c285850d1872 0x1ea205dc277063e)) (q (w 0x1be4418857d0a66 0x215c1f4824f0aa2 0x184466985c3112a 0x18d431885830bc6) (w 0x2f0238ec2770e1e 0x93c2e1858311ea 0x9dc2168aa90d3e 0x1c3c26c84d307d2)))) (q (q (q (w 0x270e12785c29147 0x228a513c7ab0d3e 0x195a451c2dd05f6 0x228c3d488f514da) (w 0x1c7424684c90a1e 0x2ec26884d909a6 0xf2c13b831f060a 0x212454e86f88177)) (q (w 0x1aec550471d9872 0x14c2e78a29156e 0x30f4202895d086e 0x190c18e8a050e3a) (w 0x123461386310c0a 0x27ec285850d1872 0x2e9c1e5800b0c3a 0xf2e26d8af715ea))) (q (q (w 0x31743c340bb8176 0x178c21580d908ca 0x142c24683450c62 0x1344da45cf89ba) (w 0x28142e683768e3b 0x317407285109093 0x287440c40e58f5e 0x170c60e850a8a23)) (q (w 0x23d43188583091a 0x93c36d48a38c22 0x228c2e787c891eb 0x144413b831f060a) (w 0x1eaa05dc3cb0176 0x30b42e383a90602 0x21fa180c5a31496 0x17e41ed43cb85aa)))))) (q (q (q (q (q (w 0x9dc18f83050a23 0x184431887f51016 0x9c0d045cf8176 0x2ec2e788889147) (w 0x257605d82d48b9f 0x18c42c185e30aa1 0xbdc3cd84c90c6a 0x248a2a8c0bb1016)) (q (w 0xb2c3bc831f0c7a 0x29c42c188650b86 0x173c440883b0c6a 0x14cc3cd880b04ee) (w 0x2ec43e85511046 0xb2c4918778943b 0x8ec18f899b0c7a 0x160c2ce88650b86))) (q (q (w 0x21f413b88811076 0x2446488862e9247 0x1e6c50e84c51246 0x21f42a888230a66) (w 0x154605d880b0b9e 0x173c2c18a4b0795 0xa641e5c80b04ee 0xc0443f49238176)) (q (w 0x18d43fa83c112ba 0x20ec30e82991246 0x2ec40582770b9e 0x2372180c5510a3a) (w 0x18f434780050002 0x27ec2e18a4b0afa 0x160c5ed8779063e 0x244413b88811076)))) (q (q (q (w 0x202c2e783011046 0xf2c31a43018176 0xc043cd84c90a66 0x10c447740bb8176) (w 0xc062d18ac506ee 0xdde5ed82f71001 0xf2e2be89f90c65 0xfa447f4551863e)) (q (w 0x12822e7c5510df2 0x3943b648dd87d2 0x2044401861d06ee 0x42c0b986c481cb) (w 0x3943c7810b8992 0x199c3088c1b0ea2 0xdde28280bb0c02 0xf9461e87110f5d))) (q (q (w 0x187461c850b0a1a 0x1b1640888030016 0x3941bb876d1406 0xdde61d84b081cb) (w 0x336a258c1d317e9 0x1c4540491180e2 0x257603889de9247 0x27e62d2835311a5)) (q (w 0x22a250ecc270a19 0x15141384a2b95ea 0x170c4d381950faa 0x28a4549427184ee) (w 0x9c455b819115c6 0x14c2c185c3049e 0xb7421a84370c66 0x123461e831f080a))))) (q (q (q (q (w 0x9dc0bf800b0c3a 0x28a62c38cd284e3 0x295e4d382490d11 0xf9418f86f90795) (w 0x1434246849304ee 0x1c3c1928c390a16 0x19ec20384388797 0x16043b3806d19b6)) (q (w 0x7840f28a43032e 0x1a7c3788249049e 0x134c26c8c61071e 0xbc417d831f09ba) (w 0x137438787b304ee 0x199c46e86110796 0x39428280bb0c02 0x2bac57643cb88ca))) (q (q (w 0x14c08f86eb1372 0x10d421b8cdb0b06 0x9c42028b090c66 0x142c286848d06ee) (w 0x9dc192800b0c3a 0x18dc072870f0796 0x2ec30086670c22 0xfa451442718a0a)) (q (w 0x271c61c82709453 0x271e2c48b2684e3 0x1b4452b8aeb0606 0x318436586f90dca) (w 0x2c2416e84d309b2 0x9dc18f850f0ece 0x137423287b306ee 0xf2c072870f09b2)))) (q (q (q (w 0x1874005827109a6 0x173a138c0e51452 0x289a1e5c48d0926 0xf941e5850b09a6) (w 0xc7c17d82f111fe 0x184441f888d0c3a 0x141405d86010cce 0xf2e072827104ee)) (q (w 0x142c1bb87110f79 0x20fc446800b0c3a 0xf94085877b0da6 0x306c3ae827711fe) (w 0x3941e5879d0c22 0x141405d86010cce 0xfa40af40e584e2 0x26e2072c27101ca))) (q (q (w 0x51406d806d11ee 0x248c66d84390282 0x6344f683808217 0x57e1a289950ac2) (w 0x9c61fc83f50409 0xf2e26984930a15 0xbc436487ab1385 0x29e41f2831f05f6)) (q (w 0x173e61c850d04ee 0x1b462a2819303c1 0x1be42a8826b0af9 0xc9446e83cb1022) (w 0x14341f2850b091a 0x154438785ce8aa3 0x15461e5861d064a 0xbec17887b3144d))))))) (q (q (q (q (q (q (w 0x1ebc3878277063e 0x18442a884d909ba 0x18741e588dd0cce 0x147428280bb0c02) (w 0x1b143b6455181ca 0x1d22e7c55108ca 0x784013822b17fe 0x57c3be854503ca)) (q (w 0x33bc019407586a2 0xce4117822b00e2 0x1b6437186bf0cde 0x1d4388811f062a) (w 0x160c02985c3049e 0x10143198437086a 0x1c3c18f8c3d05ba 0x18dc30885cf04ee))) (q (q (w 0xf8c1f783e50cce 0x143461c8325091a 0x1804005861d0a16 0x39428e85050176) (w 0x280c019c55108ca 0x7fc36e831480eb 0xfa416e8a2714f2 0xc7c30888ff0f66)) (q (w 0x1d413b870f0cce 0x136c26c84d309ba 0x2ec300861d0066 0xce072851d0a0a) (w 0x1d62f682a51845 0x1434285849314f1 0x57e2d18c2c81cb 0x8be2e083af06ed)))) (q (q (q (w 0x10ec1e1849315e1 0xa96286850b1872 0xa9463083eb0941 0x19c4337868100ee) (w 0x143a152c02501b6 0x2d64373422f845e 0xe0219cc1bd0a86 0x2b8a1f5c56d068a)) (q (w 0x312a14dc5bb0536 0x1d9c48d816f0446 0xa6c2a085490dce 0x14542eb8283050a) (w 0x14c1a883eb0ef6 0x11e421b84350236 0xbdc61e840508f6 0x306c1f287490112))) (q (q (w 0x764005861d0c22 0x1dfc3b5817f0066 0x119414c80230efa 0x142c28683e31872) (w 0x282c2d18a1882df 0x30e40b78787143a 0x5fc14c80230efa 0x9420b7c4650efe)) (q (w 0x2fec4f442518ada 0x146c4f389cb07fa 0x17e4308876b0066 0x246c5f7449388ca) (w 0x288424981a3039e 0x1224164876b015a 0x124e232828d0066 0x22412883010ef5))))) (q (q (q (q (w 0xc0616489850e92 0x9340e7811b0d05 0x124c3c383010efa 0xcc0b7876f0592) (w 0x10bc2a3416f88ca 0x25140b743018ba2 0x3ac624416f88ca 0x5040a28407085f)) (q (w 0x10ec1aa8325086e 0x23141a98c3c8927 0x30f2250c9730e22 0x30f22a0c9730e22) (w 0x174420282f715d2 0x173e38684348aa3 0x88c362c26b1895 0xce4182891b063e))) (q (q (w 0x175c142829b0a92 0x145417b8c3d08f2 0x1d2c04483eb0f7a 0xf941f181d90f5a) (w 0x2c30e843106a2 0x46c3088c1b0066 0x173c0b78123024a 0x124c1f28c39064a)) (q (w 0x5bc286850b1836 0x1874005803303b2 0x124c09187c10c22 0x5bc01981d91836) (w 0x101c07d42858c22 0x10ec012804f054a 0xc940a28141086e 0x7644148c970537)))) (q (q (q (w 0xcc142861d0016 0x66c0c7428582de 0x28143e4418f93be 0x22cc17b8c3d08f2) (w 0x2c30e84a10aa2 0x142c2868c39064a 0x20c2152c16f1456 0xa1415282898512)) (q (w 0x15043df428582de 0xc94005861d07ca 0x5bc285850d1872 0x8c1428827112e) (w 0x1e541e8428588ca 0x51c2198cdb004e 0x1adc07382a58282 0x1364630838f06ee))) (q (q (w 0x8bc46e80e789a6 0x8be26984d90a1e 0x23da152c6bd0549 0xa9615280eb01ba) (w 0xa942698a79045d 0x165c29e422f8602 0x254c2b68345034e 0x2bb430887ad0f7a)) (q (w 0x143c07383ab075e 0x8bc2d084dd09a2 0xcc0ec816f050a 0x1a22073c61d0016) (w 0x169c07383e90df2 0x764005861d045e 0xa1426984d90066 0x10bc0a040e782de)))))) (q (q (q (q (q (w 0x10cc1aa8287028a 0x15dc180854702c6 0x184460d80e70aea 0x5bc142803303b2) (w 0x1ecc3d882850136 0x13743df828509ba 0x26e2328023050a 0x46c16486a709cd)) (q (w 0x764005861d0536 0x5bc019809b0532 0xb24146859081cf 0x39c3f980f30bf2) (w 0x2a1a073c09b0066 0x266c59c81a31272 0x46c28286010592 0x28ac285829b091a))) (q (q (w 0x764005861d01ce 0x26c14c816f0066 0x634199891c81cf 0x18cc2c18ae30a4e) (w 0x264c42640f38a2a 0x266c59c80d90346 0x8be164828d181e 0x2f040b780330136)) (q (w 0x14b2019c42d01ce 0x8a04dc0270052 0x39e4ca84650356 0x5be3f88a1b0ced) (w 0x3cc0c685e31459 0x1eea079c5151532 0x37413742859306 0xa6e66d86ea84df)))) (q (q (q (w 0xa9625e88e7113d 0x1eba180ca070f7d 0x202c49a88190c36 0x21641f843258066) (w 0x1b3410a87050673 0x171c2c485870df2 0x2f6c41143ab8b86 0xcc232877887d7)) (q (w 0x10c647e867e885f 0x334c0a0829b15d5 0x18cc06c858315da 0x2c24005843101e6) (w 0x21f4333861104ee 0xcc192883b085e 0x1b1a079c0bb0c02 0xbc417d839b02de))) (q (q (w 0x3cc264879b063e 0x145466282771612 0xcc440883b10fa 0x3172079c325085e) (w 0x220441d87bb04de 0x1a3a0b7c2770066 0x1b0c35681a1108a 0x170c137c5a70afa)) (q (w 0xbc417d86330b06 0x1474440883b1246 0xd7a14dc61104ee 0x334c628806907c6) (w 0x1034205832f03ce 0x6d429885830b2a 0x2c743198c23031a 0x208c14d879b022a))))) (q (q (q (q (w 0x9dc333861102de 0xcc05d87e50c02 0x42c398416f868a 0xea43d58593080a) (w 0x9dc17d8bbf0b86 0x248c17882fb04de 0x1fd43cd83c105ee 0x3cc28e816f0992)) (q (w 0x187441d8881085e 0x3ce22e83250066 0x21fa0b7c4650f0d 0x3ce01980f308ba) (w 0x10ba137c1170e89 0x10bc25e88cf08c2 0xc9630d87668537 0x312c4f082731495))) (q (q (w 0x27e45218c2d06aa 0xc3418485a3158a 0xa6c23083248613 0x37446b429b885e) (w 0x31744c1818f0876 0xd5461f43258246 0x2a121afca4311a6 0xc943dd4431880e)) (q (w 0x20ec4408515064b 0xa1c06e82028867 0x80c0c7835e8407 0x234c1aa81c50d76) (w 0x80e28a839b1486 0x168432d84d10865 0x184441d85f90406 0x1d1a101c3051112)))) (q (q (q (w 0x12244f382bf039a 0x208c2fc82c9051a 0x18440ec83050406 0xc92101c0331112) (w 0x220441d851503b2 0x20ec6248284864b 0xb84240866a86bf 0x37406382f50bae)) (q (w 0xd7c203811f050e 0x14540ec861d064a 0x14540c788591102 0x29440268284818f) (w 0x170a063c0c706aa 0x31c13585a71772 0x222430882f70f36 0x1c8441140c78066))) (q (q (w 0x31e0198203018e 0xccc3818c0d0855 0x66414f8aed041a 0xc1c06c8a0f13c2) (w 0x1f2428a8c5d0e22 0x18744fc89351152 0x31c28a839b097a 0x66614d80f30a36)) (q (w 0x215c5ab858317a5 0x3645ae8a0e8407 0x1f2462e8711060e 0x20c44fc82c9051a) (w 0x14541cd8199126a 0x3cc28d80c70406 0xa8450741998536 0x1c4418f8abd05de)))))))) (q (q (q (q (q (q (q (w 0x1f244fc851518ba 0x146c0638203126a 0x6660cc829b01e6 0x20c4101c23d181d) (w 0x3cc0638199126a 0x2252063c29b0a36 0xcc063887d126a 0x7643e08308818f)) (q (w 0x211a0cccac3140e 0xd542bc83ab157a 0x232c6168a43162a 0x6642d189f9158a) (w 0x1ef456181d90066 0x3cc14d80c7140e 0x66622e842e818f 0x10ac0c183fd11c1))) (q (q (w 0x260c06c80dd01d6 0xd143dd812318ba 0x1e6c26488811076 0x83601981d905ee) (w 0xcc10680ad1045 0x66407980c708ba 0xcc152887e818f 0x11843be40f3818e)) (q (w 0x666063803310fe 0x664063830101e5 0x3ce64e8ab6818f 0x1eec43e888112e1) (w 0x31c29f877907d6 0x153a0ccc0331016 0x6f44b182c70446 0xc1454c818d03c2)))) (q (q (q (w 0x317418f806d01b2 0xa3409d842d1306 0x66409d84090f76 0x14fc44485f504ee) (w 0xcc4058881018e 0x31c01982d48333 0x66401989d1041b 0xaa42ef8bee8333)) (q (w 0x222416481cf051a 0x66401987e5018e 0x83401989d1041a 0x17742b48c248333) (w 0xee4319423d8bce 0x66622e8198850b 0x16c62883651389 0x1774206840b065e))) (q (q (w 0x16c2fe807480b7 0x18ac31482790eb6 0xcc05d880b0ef2 0x257c073818d030a) (w 0x14642b083450a6a 0x31c4ca820d036a 0xce22e84650332 0x16da02dc9290b19)) (q (w 0x112c12d855307b2 0x195432b85e30d5e 0x15a42ac40758bf2 0x193c48b40bb86c2) (w 0x5ec40840c79342 0x21cc44b888d0e1e 0xd8404488c281cf 0x2b441f183ef0ebe))))) (q (q (q (q (w 0x2c4c19984531102 0x39c439870f1022 0x45c51d40e7912e 0x1dc42988a628333) (w 0x8364d889af1656 0x1bdc35e870f0389 0x151c2a4805506ae 0x15dc2ba82070716)) (q (w 0xc3c32240e781ce 0x81e09982c6838b 0x1f2a14dc4dd0f6d 0x62c2f6429f8cbe) (w 0x19416342a58312 0x207c005882085ab 0xcc005873685c3 0x1f8400587dc8603))) (q (q (w 0x2c840058be68613 0xc2649f8308864b 0x2fca1afc5f711d5 0x5021c5c5b306ce) (w 0x30d2012c145004a 0x1b0a1d5c2fd05e6 0x22621f5c2fd05e6 0x2b92204c5f709f6)) (q (w 0x2d840a081470096 0x18cc3088666885f 0xe40fb44338c6a 0xe3a01cc1ad0a72) (w 0x136c4a38c390922 0x1b6418a860715fe 0x1a6223cc6c90d7e 0x108c20e804b0052)))) (q (q (q (w 0x152a240c141028e 0x514249c04d009e 0x2c3400f44a195fa 0x123424d84a30e6e) (w 0x1b24398859289cf 0x153e1f48a7e8a83 0xa6417f88fb0555 0x154e2af85388aa3)) (q (w 0x10ea1dec3bd0f2d 0x4e22bbca011512 0x159c5e241398192 0xcc42e457985a2) (w 0x62c2ac457d8016 0x17ec1b0858d830e 0x13fc0a745918fc2 0xcc17045cf8a02))) (q (q (w 0x1bc436145dd9042 0x292c67a822506ae 0x8a40f045df95c6 0x2ce2114c19115c6) (w 0x197445e42d785ae 0x119c18445ef8bde 0xbe43fd430985a6 0xb5c3b9830908cf)) (q (w 0x6c00880170fee 0xb3c49f42d78ed6 0x1f4447d82ae8613 0x6140c482f905fe) (w 0xbae17584f28c37 0x1ed2314c4fb06bd 0x138c3d6462b861e 0x19ae18787ac8c9f)))))) (q (q (q (q (q (w 0x186a33fc2cb17ad 0x6c18087fb000e 0xb5c3b580170022 0xd042ca853a85af) (w 0x1c9a30dc18b030a 0x17fc103830913b6 0x443a08189030e 0x1dac16b80170036)) (q (w 0xb5e201841c840f 0x167c0c5818513ed 0x62c0c282110a6e 0xc0422787408613) (w 0x214400b801b0022 0x1a3e00b801b0022 0x103c30985ff0549 0x6c00883010e82))) (q (q (w 0x2ba44f046af802e 0x182c3f987d70bbe 0x1545b9839b0c1a 0x168c31f85cb0a8e) (w 0xf3447c45df8f46 0xd5c37886f70dfa 0x1fa430d83a10782 0x182c2a380550bbe)) (q (w 0x18fc3d185cb0b9a 0x5c18087f30fae 0x168c10380110036 0x177e3ff864f0d5e) (w 0x1bdc36683cd08f9 0x1541e483570dde 0x1f5c469854f1486 0x1f42306c2070fe6)))) (q (q (q (w 0x364077864f855e 0x3062357c1850312 0x107423e85070932 0x103c1d083c10d5e) (w 0x1fa430d82a507fa 0x1d0430e87d70c1a 0x81c00b801b0022 0xf0465b89588c1b)) (q (w 0x107420f83a10932 0x186c15283fd081e 0x17dc10387f30a3a 0x6c00883010e82) (w 0xe862ef8611002e 0x186e2a48b550a8d 0x14543f486af0741 0x1f5c37e86f10c36))) (q (q (w 0x14341f28abb0fe6 0x17dc308860d040e 0x5c18087410bbe 0x142c24780110036) (w 0x177c30885f70c1a 0x6c00883010e82 0x147422343a1802e 0x107c014895900ee)) (q (w 0x17dc15283fd1836 0x504025848f0c22 0x12043f38687028e 0x81c2ef8abb0d5e) (w 0x6c00883010e82 0x16943eb87f3002e 0x169c34442a58742 0x1fcc3eb85a50df2))))) (q (q (q (q (w 0x120424782a50ee6 0x2aec1d085a50d5e 0x6c00887f3040e 0x22d40a342a5802e) (w 0x1abc2238773134e 0x1ca42b487270fe6 0x1fb418085910ac2 0x5c008801b054a)) (q (w 0x214434787dd040e 0xa9600b801b0022 0x193a1d0c6eb0675 0x177e06c81850312) (w 0x1f8466d8c61086d 0xcec22786eb0dca 0x14b4294849f0ba2 0x1cdc3f987d714ba))) (q (q (w 0xa8400b801b0022 0x16142ef80ef01d6 0x177e10382a50ff6 0xe3c306c4911685) (w 0x308c1fe88b311ee 0x160c2cf83a30776 0xd143f087430a76 0x37439b844f132a)) (q (w 0x6c10880ef01d6 0x62c0c280170022 0x3643fd87f30fae 0x6140c482ae8423) (w 0x1fa4108864e8d1f 0x62406c82070bbe 0x189a108c2a5030a 0x108c2e683330fb2)))) (q (q (q (w 0x62c0c2849b083a 0x29e408587e08bbf 0x1734304844f07ca 0x160c25186270a1e) (w 0xd14347853b167a 0x15b439385df0e6e 0x1f5c0c581850612 0x4415287fb0fe6)) (q (w 0x42e10880170036 0x42c3b982a508cd 0x42e00b801b0022 0x1fa20c5c2f90ee5) (w 0x11e2085c2070216 0x2d9c17982fd049e 0x111c62e8277063e 0x1f5c39387d50fa2))) (q (q (w 0x1614103851d0fe6 0xa943fd82110216 0x42e00b801b0022 0x1a9c15e84d50ffd) (w 0x6c12682c90e86 0x62c0c380170022 0x84410381410236 0x6c00882a50ff6)) (q (w 0x1ff2085c10b002e 0x1cda0c5c19b0c8e 0x6c008800b08c6 0x51a108c10b002e) (w 0x26bc3e842a580e2 0xc263fd818505f2 0x2243a744d58216 0x6c130827b03ee))))))) (q (q (q (q (q (q (w 0x61c0c280170022 0x42c13b87cd0ade 0x159410885908bbf 0x177c18f42118216) (w 0x17bc33587fe8b23 0x13541088591060a 0x1f92085c10b042e 0x1d02108c10b08be)) (q (w 0x8443ee800b08aa 0x5c008801b0612 0x462108c10b0fca 0x6140c482af089a) (w 0xc043a0810b0fca 0x84442882070276 0x46600b801b0022 0x7c08c82ff0ff5))) (q (q (w 0x7e00b801b0022 0x9dc0a08cab063d 0x36451085ff0e4e 0x61c0c28189055e) (w 0x46600b801b0022 0x81a05dc5fb0175 0x45415741198232 0x6140c480070e6e)) (q (w 0x84442881190fc2 0x7c00b80110036 0x1dcc1808466803f 0x441088851003e) (w 0x50a00fc0170036 0x114c3f24119809a 0x4400f87410216 0x1dca008c0170036)))) (q (q (q (w 0x1dca00bc951045e 0x11d434f82ef013a 0x27041f2848d091e 0x112c268850d0a16) (w 0x116c3a280170236 0xcb419087251576 0x9ac13985f7065e 0x314418f82770e4e)) (q (w 0xe741c9839708a6 0x113c39b40178022 0x139c2854017802e 0x1cf200fc0110656) (w 0x42e00b809d85f2 0xbcc1358abb0d3d 0x13842278737063e 0x1dcc00f82fd09ae))) (q (q (w 0xc8439287b50216 0xe4c1cb845318a2 0x5c39e8011073a 0x1b245558b3e802f) (w 0xbf43da83070616 0xcac190872509ce 0xe4c1cb8c51002e 0x1cdc0088453073a)) (q (w 0xa344e5401f889e 0x42c00f873c8217 0x7e0088331065e 0x1dcc22789510e6d) (w 0x33420c2c11b003e 0x1cdc17a850d1556 0x31441908725089e 0xe741c9839708a6))))) (q (q (q (q (w 0xc1c268801f0ee6 0x61422587b50616 0x17dc008832f065a 0x5e22d8745002e) (w 0x19143a185a118d9 0x44196833116e6 0x7e18f82770e4e 0x1ed4271845318a1)) (q (w 0x441c98397073a 0x7a0c2c0170e7e 0x5c39f81850c56 0x3b433b40178bfe) (w 0x96c2dc401f81be 0x186a0c2c5590aaa 0x25520c4c6fd0de2 0x117c40242078ad6))) (q (q (w 0xbe439e8301064a 0xe4c1cb80171642 0x1cf2108c011073a 0x1d141ff80ef0952) (w 0x118c2378737064a 0x84462880171642 0x441ce8393072e 0x2c84180809c8423)) (q (w 0xe741c98397002e 0x27610888510022 0x2c8423182570e6d 0xe4c1cb839d002e) (w 0x10aa108c09d0022 0x85e24684a3167a 0x161452e818d1441 0x85c4aa822f8e52)))) (q (q (q (w 0x1cdc22e8c51065e 0xcac04e877304ae 0x2c84180873d0662 0xe741088851002e) (w 0xc260088393072e 0x85c184856d045d 0x1cf4197845d18a2 0x214418082570e6e)) (q (w 0x5c590832b0422 0x441ce8393072e 0x195a108c09d0ee6 0x13441828479133a) (w 0x142c17e831f0e7e 0x19a413b894705e6 0x1c9422e8c5116de 0xe7400b8b210642))) (q (q (w 0x1c9c0088393072e 0x1cdc300861d0422 0xe5c00b8b21000e 0x1584008839d0726) (w 0xcc430e832b12aa 0x259a108c0110726 0x25dc302873f051a 0x84439485851312)) (q (w 0x1dcc008832f0662 0x18144c44211813a 0x1ca42f9828d0bda 0xcc41088805040e) (w 0xe5c1ce832f0656 0x2743b980110726 0x11a462842078c3a 0xe7423187370936)))))) (q (q (q (q (q (w 0x81c0088393072e 0x85c22e8c508423 0x84442880070e6e 0x2c84197832b040e) (w 0xe4c1cb839d002e 0x27604e87730022 0xc0419284631009 0x5c590809d0e7a)) (q (w 0x441c98397073a 0x101466c8434813b 0x20ac2d48a24840f 0x17841db82848423) (w 0x3fc0868740842f 0x4bc0988740845f 0xa1606e866e84af 0x1aa42c78cd30339))) (q (q (w 0x2adc33a869f0c42 0x2617180030012 0xc0628a839b16a1 0x2adc00486210a51) (w 0x11fc1718c9d0602 0x37405f85d702c6 0x1da004c5150282 0x14001819d0d56)) (q (w 0x58e009809c800b 0xc26005849b1161 0x22bc190c46310d5 0xe6e24f850e8727) (w 0x2b4a1cecb6f0f91 0x13445e74467826a 0x11fe227886a88eb 0x1b6405f8c5d0629)))) (q (q (q (w 0x92436386bf0cee 0x784038831f05ca 0x215c454826503ce 0x502132c5d5031a) (w 0x1b0c360811f017e 0x303c40c826504c6 0xbfc41887a9022a 0x22a417c82fd05e6)) (q (w 0x21ec43580331162 0x231205fc39308fe 0x11e42eb89630a86 0x308c124888907fa) (w 0x784036831f08ba 0xbf442b88a903ce 0x454607881905e6 0xbe441882ff0f52))) (q (q (w 0x98e01988b1031a 0xc7c37082490ce9 0x2bbc0f0852d0676 0x123413188951612) (w 0xbcc17e88a90c4e 0x1ea408a8c0f1032 0x2fc17c883105fe 0x21ec01988b1031a)) (q (w 0x2fe435839308fe 0xc545b7845d1111 0xc7c12486bf0db2 0x20640c688a903c2) (w 0x45460780bf0c46 0xbf417982ff0f52 0xcc45882f91062 0x21ac1c9847f10f6))))) (q (q (q (q (w 0x18945b78478817f 0x1174118888905e6 0x78412488571152 0x80c0c68819063e) (w 0x2fc43d80331162 0xcc45882f91062 0xe4c23f887b10d6 0x303c13b8818817f)) (q (w 0x22c417c8831022a 0xe4c23f887b0066 0x22c205fc0bf10d6 0xcc05f87a905fe) (w 0xe4c435847f10f6 0x154a05fc86b02de 0x172c5da416f8a32 0x98e1a684a68407))) (q (q (w 0x2b3c3618d0712b5 0x2cca132c2f305fa 0x341c18f42e589a2 0x126c3ef850e862b) (w 0x27ec59486c6869b 0x11e604487528727 0x12a658c835b0025 0x12141e983b3029d)) (q (w 0x97e12f80a487a7 0x20bc20b845905c1 0x2aec574818889ab 0x180426a88d48313) (w 0x4dc09a877289ab 0x112c2f3896c89cf 0x292c1128ae28a87 0xf9427b42258b12)))) (q (q (q (w 0x35e14b80d68aa7 0xa5e3d8830f1175 0x67452e84190a59 0x1b0c41286ad0b0a) (w 0x20a430e82f30186 0x9dc400826b04e6 0x97a061c0d90042 0xc1c0b5419d87be)) (q (w 0x24b434f814d04bf 0x2aec28684d109c2 0x208c239840f0976 0xfd41fc83fb029e) (w 0x30c41780b307c6 0x1240a08697011e 0x20a440d8c490242 0x224135827304c2))) (q (q (w 0x9dc400827b0ea6 0x8440f876f155a 0x1434270838e8187 0x53c41184731576) (w 0xf8c1fa83f907f6 0x484047867b0166 0x30c0a381450d2e 0x206c0068021033a)) (q (w 0x1d4c04482611052 0x2ab413b880104f6 0x30e40f876f0f62 0x208c0cec48d1689) (w 0x1d4c38f87b087bf 0xf4c1af83f71062 0xd7e1ef83d50bba 0xd7e1af881307bd))))))))) (q (q (q (q (q (q (q (q (w 0x53c1e9c4b7132d 0xecc0ce882307e6 0x53a1afc35f105e 0xf4c26a43d587e6) (w 0xf54411835f105a 0x5821afc8230766 0x6741af43b38466 0x1dbc34b8480833b)) (q (w 0x138c0e2435f9052 0x1821e9c7b1038b 0x208a030c5d10a26 0x12bc42a43d5931e) (w 0xf4c41143df8b42 0x135441685dd08a6 0xae42f643d38c3a 0xfce0a7840f077e))) (q (q (w 0x15842ac85b312be 0x17dc1b084af0a32 0x187426a882d0bba 0x17dc1f943f78c22) (w 0x135441685dd0c22 0xae422543f38c3a 0xf419743fb8bd6 0x7b40e680b30a72)) (q (w 0x242416c81eb03d2 0x75a01ecc030c96 0xf84107868b0142 0x150a0ebc61112a6) (w 0x18c448d848d0b2e 0x75c12d803d117a 0xfec2f68411087e 0xd7a01ec6110bee)))) (q (q (q (w 0xf20ebc791093a 0x17441a883f307ea 0x1f440de85490a9a 0x306c3a9844f103e) (w 0x116c22988230c22 0x257c2e783f7104e 0x187426a882d0bba 0x80201ec3d31062)) (q (w 0x196c1c085350186 0x27403482b70692 0x4d409b81450bda 0x1dbc227811b087e) (w 0x173c30885f708b6 0x135441685dd12be 0x1a2c48d41e98c3a 0x17ac4958bcd05b2))) (q (q (w 0x116c3e881e90896 0x17744af85cf0bee 0x20c430e84d5105a 0x20020f4c03d07a6) (w 0x98413b89790072 0x160c24585c301a6 0x2d2429a85ed00c2 0xdb421e84a90a8e)) (q (w 0x7a41a8835b06c6 0x1f444af85cf007a 0x17742fb844f103e 0x20c41fb88270c22) (w 0x187426a882d07a6 0x62455587b08073 0x10b4414881b0a26 0x114c411844f103e))))) (q (q (q (q (w 0x20c41fb88270bba 0x187426a882d07a6 0x15040c6888e807b 0xb742c182310a76) (w 0x200413b85c3063e 0xf401c856d06f6 0xf4c41883f7104e 0x207c55d851d1052)) (q (w 0x17742298823089e 0xe630e84d5105a 0x1234319859712a5 0xc1418f85bf0a1e) (w 0x1d4c04a85cf0cb6 0x18442d28c1b03ae 0x12bc41888270bee 0x2aec01c85a107be))) (q (q (w 0x113c22d8823103e 0x20b42ee87d108a6 0xf5201cc61d09aa 0x135441685dd08a6) (w 0x7bc16c403d8c3a 0x34e229882280c3 0x1d545d480610ab9 0x88c18f8305011a)) (q (w 0x2a7c34f848d0b7e 0x199c55d850b0a1a 0x1684414881b1046 0x2bdc2fd85a90b56) (w 0x207c31b8361007a 0x17741e98855089e 0x114c30e84d5105a 0x187426a882d0bba)))) (q (q (q (w 0x18dc1e9885501f2 0x9cc13b8cae80c3 0xc3c4a5805b0042 0x4d409b87b1013a) (w 0x16ac01e8af700c2 0x1774414881b07a6 0x13544168039104a 0x55461b403d8c3a)) (q (w 0x30c2d98b03007e 0x20e4125891703ee 0x20c409a8137039e 0x17741b0853f007a) (w 0x98430e84d5105a 0x9dc40080890ad2 0x2ada01fc27b0ea6 0xc1c185865b14de))) (q (q (w 0x504074831f060a 0x2094414844f103e 0x20b42ee85f70072 0x20c4308861d09aa) (w 0xfc3d88443007a 0x20b42ee811b0ede 0x1774099861d09aa 0xfe30e84d5105a)) (q (w 0x135441681330bb9 0x161c19d40618c3a 0x1a04571852b0dc6 0x312403b8005155a) (w 0x14540a280250942 0x209408d881b0f62 0x1843b7803f104e 0x9dc13d82730072)))))) (q (q (q (q (q (w 0x1b1c3f88ab6800b 0x50425082dd193a 0x1dbc002831f0602 0xfc413851500c2) (w 0x2094414881b0236 0x1ec2002c61d0072 0x1cd440f8801159e 0x2ea42d8844f0ad2)) (q (w 0x14542d083c7104e 0x32742e185c90a26 0xfe40d81ff0b12 0x574072882b03ad) (w 0x20a440d86c9156e 0xc2c3d840619576 0x4ec227881f00c2 0x1024411803f05ba))) (q (q (w 0xf4418831f060a 0x20b42ee8039104a 0x207a01fc61d09aa 0x113c2ee4061889e) (w 0x23630e84d5105a 0x6f42de838703ed 0x209c28a854b11a6 0x112c1b9835106c2)) (q (w 0x17dc01c88250b9e 0x20b42ee803d1062 0x984002861d09aa 0x1d4c13b88010112) (w 0x16f457640c384f6 0x100434c8189066e 0x2adc17182df0bae 0x2ba425081d702ba)))) (q (q (q (w 0x10b4414881b0a2a 0x23440f88250bba 0x135441680390276 0xfc13582730c3a) (w 0x249c3248ba88073 0x15a4461844b042e 0xa7a07cc5f706c2 0x55601c882309f6)) (q (w 0xe8c1fc80f9104e 0x142ee80c30722 0x1354416803d1062 0x9dc40080890c3a) (w 0x1601f827b0ea6 0x20b42ee853f02a9 0xf4418861d09aa 0xcba061c3a30722))) (q (q (w 0xd8411e88c30686 0x1f441fc80c3104e 0x1d4c13b88010112 0x14208803f04f6) (w 0x187426a882d0bba 0x209c2b4838a8187 0x114c4118abb0072 0x179c20780c3029e)) (q (w 0x23440f85dd000a 0x1354416803d1062 0xfc13b88010c3a 0x1422d876e800b) (w 0x187426a882d0bba 0x3b434c841a800b 0xa5409a82c28073 0x40c215403d8bfe))))) (q (q (q (q (w 0x2dba01fc345081a 0x14417408d8936 0x93c57b8ca68187 0x3e63038643144a) (w 0x329a081c6171691 0x53e179831f0616 0x55622084450cb5 0xa120c4c25d0b71)) (q (w 0x136c50e41d781d6 0x4c4097873683d3 0x7b6014833a83d7 0x7be08782990539) (w 0x7fe08e812111e1 0x80608e81210ce1 0x83e18583070ce9 0x85e25983850959))) (q (q (w 0x92e42980331065 0xa162fe83651481 0xacc48d81890aad 0xa342fe81750556) (w 0xaac15a867c853b 0x974163429f851a 0xad62fe81d3143e 0x146441a83d90539)) (q (w 0x10342f182130036 0xaaa14ec0cb0822 0x5d2159c28d0566 0x104420685e30a32) (w 0xacc14e8556856f 0x14642fe80cb056e 0x17b44a68050853b 0x17f428c828d053a)))) (q (q (q (w 0xace10982190036 0x32452282a70d9d 0x185417382b3053e 0x84c14e85ed05d2) (w 0xa7614685190bfa 0xa7e1cc8ba504b1 0x612153c2ff0f2d 0xa7c00e861706da)) (q (w 0xee415780cb0bda 0x6c460b85390a6e 0x14642fe81d30442 0xa7e14e801b051a) (w 0xb1c2f6864d0311 0xf6414680c90196 0x146414f8557106a 0x6c415740cb8bfa))) (q (q (w 0x257c309801c8313 0xade52987ba8567 0x9641ca836d12a9 0xad406885ed0566) (w 0x32c0c482211262 0xa7c41a855707b2 0x14642fe801b053a 0xad42dc401b851a)) (q (w 0x20d42ab806306d2 0x146414685fd03aa 0x1cdc00587408197 0x14644f7801b0196) (w 0x9664f7832c8197 0x155c2aa818703aa 0x61e00d85190bfa 0x16d448d80d50d25))))))) (q (q (q (q (q (q (w 0x305c06589cb0c22 0x32e0c3828d0a32 0x255429b82851605 0x17b420a83950b3e) (w 0xa3428c85fd129a 0xcaa06ac0cb0036 0x62429c8041050a 0x6c14685190362)) (q (w 0x7544f98834853b 0x6120c3c1870a32 0x17f40c3832d072e 0xa7406a801b0a32) (w 0x14dc1a5859e81ab 0x146406a81b50a72 0x962065c29d0196 0x74c15a883500c6))) (q (q (w 0x6c14685190196 0x25bc19540cb8022 0xcb40da80d58a72 0x14642ab855503aa) (w 0x17f406580110036 0x3540da809c830b 0x624213853881ab 0x193448d85ed0362)) (q (w 0x18c15a82c713e6 0x146406a81d5106a 0x32c008801b051a 0x2902065c1850bfa) (w 0xaba0c2c5fd06d6 0x10619580411606 0x10429c81b5002d 0x6c14685fd0b1a)))) (q (q (q (w 0xd8428c80cb030a 0x444022401b8196 0x6d41a5853a8083 0x6160d88c008197) (w 0x2720c3c1311471 0x1dda080c1010222 0x20220c4c7750016 0x6a12cc8070016)) (q (w 0x1c410401b8ac2 0x21da14ec81f105a 0xb6214fc8670016 0xace16382bd051a) (w 0x20ba137c10504dd 0x28fa15ac8251316 0x320433842df8066 0x18640e542e39246))) (q (q (w 0xe421141cb8bc2 0xb9e2b18a348073 0x9ba12bc13304ad 0x1974106426f821e) (w 0xba62b98540841b 0x27d2131c11304c5 0xe9c61e432b81ba 0xd0e54783ea865f)) (q (w 0x16a07ccaf501f1 0x3bc417405b95b2 0x33c5f7434b8f0a 0x73c0788285065a) (w 0x4428c8bf9120e 0x3c6008891a819f 0x2622196c00b10bd 0xd2429c435f8c0e))))) (q (q (q (q (w 0x158447643698ac2 0x1bf21b5c5fb0a32 0x11744304387959e 0xe5e22a88710016) (w 0xee6005803310c1 0xf4e005845310e1 0xf561e9844d10c1 0x21c401983971135)) (q (w 0xe5e1e9886107aa 0x84e109821904fd 0x9fe40b8033100d 0xf4e124824f0a99) (w 0xf5606c84f50695 0x22b21efc227063d 0xf5462e43eb800e 0x1f1c1f5846f0f0a))) (q (q (w 0xfae03681e487ab 0x21e21f9cc6101c9 0x7bc43483d508b6 0xfde146893c83df) (w 0xfec4188b6b02a9 0xbcc17e84d10726 0x20a40ec8b33069a 0x30c2f285ff1036)) (q (w 0x4ec16c85ff0582 0x1844c0830503b2 0x106c1d28ad680c3 0x208417083d507fe) (w 0x31842854155903e 0x206c4148c810ce2 0x107407680df02aa 0x556410881f07fe)))) (q (q (q (w 0xb860a08911028d 0x134c1c78a790735 0x155a1c9cccd09b2 0x158428c899514e6) (w 0x1ce456f85b08737 0x206c414860d0df2 0x163c1e382770b0a 0x1b2c52c43fb8186)) (q (w 0x65c30482030803 0x65e2c28a5d1312 0x1afc383824f0671 0x81c2c086ef0de2) (w 0xbfc25582fd05e6 0xf1c31b83fb032e 0x334c2c7827716ce 0x161440f844f1042))) (q (q (w 0x65e40d88290186 0x105c14e849b01a5 0x114c14e42038c02 0x1942103c601082e) (w 0x2d9c30285a105ca 0x81c41186691312 0x18742fa81970406 0x180413b80c3104e)) (q (w 0x1a7c66c8296832f 0x316c669826d0b1e 0x20c430382fd05e6 0x161440d8829032e) (w 0x20b20cbc2770186 0x80e40f819708c6 0x15fc20b849b02a9 0x80c061876f08b2)))))) (q (q (q (q (q (w 0x20b42378197105a 0x2b3c18a4155832e 0x80e5678d06832f 0x76e2c281db16cd) (w 0x32c4306837d103d 0x334c0ed858f12f6 0x161440d82f305fa 0x32ca0edc0c302aa)) (q (w 0xe94363869f0dd2 0x169c0e08548840f 0xbf41038cd284db 0x16942c28aed05e6) (w 0x2c2440d88290b4e 0x5540ed876f04ee 0x9dc0618b670186 0x76e13b8b6682ab))) (q (q (w 0x1ec201cc8e50071 0x82c4184297811a 0xc56270869e85cb 0x133219ccb331045) (w 0x26421bec3910732 0x4d400b43fb8936 0x208c14b84d4882b 0x208430088d508d2)) (q (w 0x6945f2429788b2 0x109e46482c68847 0xbac1898311040d 0x289432085c10936) (w 0xcdc64e835f1962 0x161415a84df18b6 0x209428986070b42 0x15a405d882f1232)))) (q (q (q (w 0x20a4002836102f6 0x2084227881f1036 0xbae4188289039e 0x28943d884e9070d) (w 0x206c414860709be 0xf04227881f1002 0x16840e985b90186 0x20c4144882105d6)) (q (w 0x2094144882106d6 0xa244108825095e 0xa26175880102aa 0x208c14484570edd) (w 0x14172882e85d7 0x207a172c2eb1042 0x20bc172883107f6 0x82c41742e5800a))) (q (q (w 0xb9422888210bba 0x1dbc4188297105a 0x108c2bd420b8512 0x82c3e88043039e) (w 0x22fc11b836e8087 0x158c0b081a703ea 0x2d6a144c1cf17f2 0xc140a2831f00d2)) (q (w 0x1dcc3b782950ae2 0x1e2c0b0842313d6 0x10c08d82890ad2 0x10e0e7820b0fa2) (w 0x2dbc41184bf0539 0x208414b8167091a 0x7dc11c899702c3 0x20bc0a280690ad2))))) (q (q (q (q (w 0x1ac3384289800a 0x9f418f87531a0e 0x514012828904c2 0x4d406480cd0f62) (w 0x73c40d88290236 0x10c0ec890f0ede 0x3122144c0b90446 0x5340b580a70092)) (q (w 0x50411c80d902c2 0x9840fb8997004a 0x325c0a2831f00d2 0x15a40ec881b1042) (w 0x29e1828005105e 0x29c063c361018d 0xa5414486e70f62 0x1dbc0e7820b0172))) (q (q (w 0x15a40ec8043121e 0x29c05e816a8173 0x2644108c970282 0x19c3d88305018e) (w 0x764487876f0dce 0xa142f4807d0086 0x82c0e783650ad2 0x10ac0ce88c280cf)) (q (w 0x317415a80d90666 0x4dc410829d0f62 0x1f411e851300ce 0x82c4978365050a) (w 0x10c0ec890f0ede 0x19e14b80050ad2 0xfb41e38039103d 0xccc1a3806b049e)))) (q (q (q (w 0x51417985c30b92 0x50406c8045063e 0x14417881b1052 0xc142d084268073) (w 0xe408d831f0b86 0x8dc45388250b0a 0x7dc3a98261046a 0x1dcc0d2808500fe)) (q (w 0x17f411180b900ce 0x144178569039e 0x764021890f0ede 0x11621d88208073) (w 0x254c1a8836109a2 0x82c3e885b50962 0x11241a8804480cf 0x72c4a9891909a2))) (q (q (w 0x15a408386e70236 0x1f4401c891b039e 0x9ac10340458416 0x170429383e504e6) (w 0x114c2c288230b86 0x2ec0bd8513104a 0xb6c02285a1141a 0x206c41480670442)) (q (w 0x10c4878005105e 0x1b9c08d81cb03b2 0x246c0e78569020e 0x8410587d10072) (w 0x20845f8881e8087 0x2fe40bd82e706a2 0x15a408386e70236 0x1f4401c891b039e)))))))) (q (q (q (q (q (w 0x3445cd40678416 0x17f449780670ee6 0x15a408386e70396 0x1f4401c891b039e) (w 0x11e40fb40678416 0x170c0dd826104f6 0x19c41285850086 0x15a40e780450b42)) (q (w 0xe601c8005105e 0x2002021c02501f5 0x25aa022c03902aa 0x14d2033c221129a) (w 0x15841a2839b14da 0x20042fe829d04ee 0x209428c82970072 0x2d141c04045808a))) (q (q (w 0xd245b887530102 0x20942b084531046 0xd8401c880102aa 0x20bc22988230936) (w 0x114227881f000a 0x1fe308866880d7 0x21626884fb0671 0xa5c28280050cd1)) (q (w 0x139c105807501a6 0x20ba04cc04500d6 0x82c04c8005010a 0x1841594085808a) (w 0x1144226876f1046 0x1ac2738085103e 0x20042fe8297008a 0xc5459940458072)))) (q (q (q (w 0x18655582f3069a 0xe40228305148d 0xbf413580608073 0x2ccc55d84e1029e) (w 0x34c40d88291556 0x30c14b8417053a 0x18628a80f2808b 0x1dba022c0450f61)) (q (w 0x10a035c04511be 0x31741aa8431166a 0x10e46284dd0246 0x206c021844f1041) (w 0x209c002882f103e 0x1ac02280390f62 0x91c2a640059046 0xe61e9831f0486))) (q (q (w 0x11440f845d0009 0x10e01288f2800b 0x127c28483a90c4d 0x48c2188042808b) (w 0x40a021c4dd118a 0x95c45b406b8732 0x89c41e408589d6 0x29dc5668c390a1a)) (q (w 0xc3c18f81c5048a 0x13e427e8b208133 0x2e60828b0a814f 0x21a205dcb0701f5) (w 0xcc19640bd893a 0x34e04780b28187 0x19fa079c84b0009 0xf544344103851a))))) (q (q (q (q (w 0xf14287410790f2 0x586563842e82ab 0x26e20bdc081094d 0x30e41e1804f0086) (w 0x13745ca88c50a1a 0x10520cec025028a 0x1c3bb41a5826e 0x7bc3c241c58eea)) (q (w 0x126c25187968397 0x81e003885c83df 0xdda105c4a90895 0xee443842379872) (w 0xa262be886c847b 0x21ba14bc12d0285 0xeb40f640c38186 0x1214ecae30c1e))) (q (q (w 0x11bc3ba42b385f2 0x185c2098700856b 0x6dc0688c6285cb 0x5bc2cc891b00ce) (w 0xb9400e8341170e 0x157c28c81691262 0x41a033c2950036 0x1423180d185f2)) (q (w 0x17120b4c4590036 0x2b3c3dc416f84ee 0xfa41f286fd106e 0xd74009847302de) (w 0x5be2d0885b106e 0x16e430a831702e9 0xe040e983f50442 0x30543ac816f0ab2)))) (q (w 0x9640c4885b01de 0x6cc01b858308b2 0x17c41a48369170e 0x257c011801107ae) (w 0x1428c81690abe 0x16f8036 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1474612),(3,8120885333),(4,2089338281779071533653793546878995),(5,16979255381),(8,163),(9,119860593524869),(11,118207298977924),(12,119860593524871),(13,15504023733),(14,119860593524883),(15,14942245541958624911366),(17,1139537711398584407),(18,1677901829),(22,609136323133165828765366542398),(25,139102516093015),(26,101167217582213),(28,6912786479),(29,8117310574342186369157),(30,118209849376915),(31,1031445275242373267),(32,59244043621148172366184581),(33,262474421747429417079835713561),(34,563017030140936269),(40,76775866388575340004229286),(45,38387121438442018643935263),(47,13825794191),(48,307041170077478270483971817500),(51,77078208519438736121028740),(53,9445881518899636977883),(58,9445881505704490549398),(61,572017632728301606),(63,1157565308813115616),(65,1026890540740435993),(66,74357387370870549637177430),(70,563003285574426655),(74,1139536613564719249),(76,4685950429615350104095),(77,59380405968901),(78,9798992004),(79,5476443726140886604736308961148934),(83,9408852910117939150934),(84,140754200363177),(85,3221610527),(86,15369412777),(91,7637744768020833730696),(92,9298118379386046562428),(93,1703885830509474444964259659137030),(94,9298113844446847803421),(95,139649050722388),(97,1139536064412590180),(99,77077581330132535361192086),(101,8707894651364148945029),(103,76775349875236574179172484),(104,138552828133429),(105,62870636581019528467644549),(106,574473397570477072627467960454),(107,7748474768760792842387),(114,15053020599040118112285),(115,876630),(120,17114325164),(121,138001058529332),(123,1116958684795863127),(124,38388006882170751916015682),(125,207993875794555023565875363844),(126,69825901346847),(128,99516339626118),(129,117110136406169),(131,138552828133500),(133,1148557008368713909),(140,175654130839355399),(148,11275468849),(149,88255274419400942389723140),(156,963853893275656326),(158,76473081297118850762317849),(167,309517049676330112222436392991),(170,53332690042959),(175,69825901322327),(176,32040260898990309553414164),(177,981897982155833478),(180,138555177099493),(183,5050891988826241130362951275724897),(189,7231862353554629075077),(190,140754200354997),(191,548888),(192,68726255288356),(193,2150098842092005724175913306865668),(194,8449626711987857039533),(195,1040432680938971271),(196,1139528367697231896),(197,486444288650149893),(199,454917441991155717),(203,262468980437353843852358967321),(204,8449568153646822473861),(206,309517049934625036909253148690),(207,1116958684795887703),(208,10773348927599370608644),(210,14429642884),(219,810742502202318980),(220,1026915284316102788),(221,1026919682631049348),(223,8264843990133075779605),(225,136900472635432),(226,963886878691368984),(227,88859811093664354722414601),(229,138550612819992),(235,14499438108649850052614),(237,68726859538473),(241,1319609671501783044),(244,69825498636367),(245,954847243776589908),(246,1459212463857246217),(247,954848891298914397),(248,815249400431542409),(255,262463237929012188375112933380),(256,14647012049144898576388),(257,262468980437421397846769524761),(258,981897982156013608),(259,1008922872884494423),(260,123153825923113),(261,609133602755144512689226924182),(262,140204713124021),(263,1751958533391613983),(264,69827377618992),(265,12550807720),(266,1819524075560099884),(267,12839492374438441811996),(269,314468810091802611547632033836),(270,311994441502579288907440308268),(271,56630217932847),(272,102266259734690),(274,69825901404205),(276,463926289976598566),(278,727939574434684794745586524196),(279,7896021699202881994838),(283,20605184110272963916698432820180697116),(286,1139537163924217958),(290,69825296998447),(293,558512880086581315),(294,127005741097110),(296,9335083926778918805640),(298,139654017433777),(299,84122774044758),(300,1139528367697362984),(303,265729422190100494),(305,69218862224589580804358277),(306,37782842955543043096436761),(308,3154370577),(310,56631425884201),(311,959366236432547864),(312,981899629007347752),(316,22542404493329),(319,6198664521646495924264),(322,127558852821127),(324,1139533865389334624),(325,136904701190294),(331,688320654854710392780750913542),(333,954816453692547156),(334,11953954086056383250441),(335,1139547059529613432),(338,22541666254853),(339,116558702551124),(345,1474685),(346,136903425425432),(347,1008876143908749399),(349,631424986680919950936589779111),(350,104465954029718),(354,262463237560018752958403493892),(362,9076694405056497369223),(363,50583239294995),(367,9334624524976001810457),(368,15089828501748629839892),(369,119989097627480888392753170),(372,37480722248663321169739820),(384,6913040431),(388,9371513496330056687701),(400,139654687866964),(402,9335034403677772824780),(403,139102448705566),(404,756658069886918696),(405,29139474259987),(407,2515281262251981731508037960089628),(408,124804368744580),(413,1459212463857246212),(414,1459221259950268420),(415,990909030104408212),(417,217711691661358),(421,9297969744653746610197),(422,68725986992205),(423,1026937276964839556),(427,1468220762757849094),(428,1468229558850871302),(431,69827377799260),(437,127008962699430),(443,2515281262251981731506388558430236),(446,1135030266232471759),(451,2150158272886700134584117446828057),(453,9408884439714182652111),(454,1819512526862622749),(455,15053020595190753755202),(457,15053106172381041975362),(459,139103657795686),(462,1143983581094969431),(463,5369102381),(464,1837514832556367876),(469,314474552821487180410968883246),(472,70126220694607953212260484),(473,631419546256306110394057138338),(478,7822108619918447116316),(479,1148538315932745878),(485,53332421566493),(486,15089819494548301324294),(488,10847149439983603220503),(489,56629546967087),(490,138546787311701),(493,9445881522749001294014),(495,507949),(501,216195324652494855),(505,1010278759624158793230117781533),(507,968375087102476438),(512,262470492258846274375257702404),(516,1148557008301646014),(535,32040260876468462656102420),(536,51682885181459),(537,1139547061006106844),(547,8412530502476195242009),(563,1144032512986611838),(568,2150183033198901398153131014127620),(570,14967087201),(574,52232909922324),(575,139652406165588),(576,32039928803546090067664916),(579,1004420378876600466),(580,117110136447109),(585,56631425572871),(587,20605184107795874617124120365495451668),(592,463926293533237255),(599,130857387729111),(600,1148545463832068271),(623,68727664918605),(634,16711590036),(635,2555846082063747991168796903096350),(641,123160269340877),(648,1153061709319626942),(651,16911867934),(653,15436906723),(655,127008962322565),(656,4501496501875354517541),(657,3726688205987186515988),(665,1153060607123431581),(679,60479918317645),(680,6789217068524472606804),(681,20937491109219495005680807752376008734),(685,1071984270166909094),(696,1040435979876712617),(699,633902378359595112352035946518),(700,1121523312151003272),(702,1139533859148005463),(709,37782953658532082238308398),(711,68726255394893),(713,13429788191944442740780),(718,130307430383788),(728,13503584176538181550126),(731,131407076245678),(732,139654017433774),(769,224307217989731),(774,68726725288027),(775,56631627382820),(781,12027772588649064611918),(783,1153060609606852781),(788,1148557009174143191),(790,1040445326530781329),(809,9445872502353861918882),(811,1153061708313116862),(812,572025877991768095),(816,1031448572636012581),(822,828761843413213269),(823,1769950938648330244),(824,1787965337157812228),(825,140204713124060),(826,1751958533056086060),(827,1823994134176776196),(828,3318039),(829,1842008532686258180),(833,69822255232231323395088406),(834,3318025),(835,3350793),(836,222108462784558),(838,3318031),(840,92369446740008),(842,8264952076524132671509),(845,53332152672273),(846,222108462858293),(847,262470492037476332793191841836),(848,138555176222816),(849,136901949825159),(850,3318043),(851,140200081907862),(854,3252517),(857,3350821),(859,3252519),(860,307042076661112990063823175724),(862,3350823),(863,1769972931565568044),(865,1783483730447679532),(866,32038674262800797119340550),(867,1819512527466643500),(868,1842030525603495980),(870,14499618272979467206722),(872,33551491843369857588731909),(875,136349911851128),(877,38085074311363110877102110),(879,67627347927078),(882,3252549),(883,1148522370530853014),(884,3318085),(886,3187015),(888,3252551),(889,69827176529967),(890,3318087),(892,14942340130748496445506),(893,5704802357),(894,14610298737421724516418),(895,60480387653669),(900,3318097),(903,876585),(904,50033617788953),(905,3318109),(907,828761848916811924),(909,463924093772226582),(910,1438954134037080383492),(913,684593876161511445),(915,756685010740740136),(918,3285357),(919,1643868844672458756),(921,1117010915222388856),(930,684627416702812184),(931,1008886589873487968),(934,7248404528),(948,68726255427661),(960,140204712927389),(966,16710893598),(970,54429382639636),(976,51683154124822),(981,307042076661112988414421516332),(993,136345281011742),(999,13429720619804935921701),(1001,1116958684124225559),(1005,1148557008704381135),(1007,68725181653069),(1009,9150242661430939549736),(1011,123314344747336099095494722),(1013,463926291520200745),(1015,69825498677279),(1016,14942159953224739758086),(1020,6198808653876867432469),(1022,454892702778163205),(1038,1116976830361927800),(1045,6375989296),(1052,1044962122311188649),(1056,1116976278525370391),(1057,67),(1058,463893304023654407),(1060,828732157337518167),(1062,9408668237791386419350),(1064,1116972980930379896),(1068,507921),(1074,8523710511),(1082,684616970737999896),(1089,7382368301),(1105,10773348927599370608649),(1109,138555109081141),(1115,1107989974287294614),(1116,1040455771085996201),(1117,69827377741886),(1120,65894242622850078675615876),(1122,436896997308620825),(1123,68725987065933),(1126,9408699764637844127892),(1128,572009384847597616),(1132,74356280539201229489848452),(1133,10268639328),(1134,6510190621),(1137,140754603188444),(1138,2535563671855448907461402672087084),(1139,140204712927452),(1140,1459226208289464324),(1141,9408979023553500029150),(1143,572017632124526614),(1145,262474421489161483201370275844),(1146,38085258972461381533925406),(1151,1139548151188422704),(1152,9224480048822248685746),(1153,101167217746067),(1154,117110337872019),(1156,1148522370933604502),(1157,136349911810101),(1158,1564720),(1159,101715093651496),(1161,10268639318),(1162,631419546256333135840313393314),(1163,1071984270166769830),(1164,1071984270166769833),(1165,140200551743650),(1167,1148557009912398008),(1168,69825095983126),(1169,22541934731269),(1170,140754468700269),(1173,116010826121366),(1174,9335052421375286984858),(1177,46733808001044),(1178,140204712927445),(1179,1040432680804884615),(1180,76473819184912146277613718),(1181,67623522172948),(1184,12349513876),(1185,1044961022799683748),(1188,13540387581146570522690),(1189,8523218975),(1191,1148557009912447198),(1192,46732801155094),(1193,9408965508355497230498),(1194,9298203974172413624516),(1195,76171071437359852419358856),(1196,32040223973969267557703684),(1198,29139809804293),(1199,1139538264443338957),(1200,47833453633555),(1202,9408947487359716966578),(1204,116558702215221),(1207,8560320698775009263749),(1210,101167217746053),(1211,69827377856604),(1213,33551491928950896100589612),(1214,22541666271249),(1215,136903559659604),(1216,507945),(1217,47830836387848),(1218,6510329873),(1219,136347965653033),(1222,563005485268770884),(1225,10133643284),(1228,81919790981188),(1229,12349513892),(1231,125906430894253),(1233,98967321813032),(1234,56631425687559),(1235,55528894308390),(1236,16711590021),(1237,382835108740366361),(1238,515045322516465967765447049350),(1239,16711590052),(1240,140754200363189),(1241,7248551953),(1242,885524789128048197636),(1243,69825297104947),(1245,67405252188283597323616392),(1246,77380587498685011130130452),(1247,139652338729008),(1248,53332622876701),(1251,55529900974121),(1252,139648446742653),(1253,1148557008368713906),(1254,117658214178902),(1255,117656267702313),(1257,990909030104211589),(1258,138552692867125),(1259,9999425558),(1260,8523161631),(1262,9445881522749001547966),(1264,32946955232168386186657838),(1265,29138736037907),(1266,9371909852130196578344),(1267,1126035161941188755),(1271,1044961022799421573),(1272,138553498271797),(1274,29139474219027),(1276,56631627538511),(1277,8523210793),(1278,572016533216993321),(1279,60480052420678),(1281,756658070088245288),(1282,69827176489054),(1283,69824827088921),(1284,17047216301),(1285,222109872504885),(1286,117657945956485),(1288,69827176046639),(1289,954810955395702807),(1290,314473646016437503046470615084),(1291,1819524075560017961),(1293,47830433693715),(1297,314468808947892792199745683460),(1303,1035944471051493460),(1304,101159297933335),(1305,124806919266468),(1307,756652568838610967),(1308,1040432680938946695),(1310,1108016912322150575),(1313,60480052568102),(1316,101167217918085),(1317,69826236964912),(1318,1107986675349635135),(1319,9408668239440653861014),(1320,56631627399206),(1321,69827377684511),(1322,17181909161),(1325,9408965508355497582782),(1328,6510313549),(1330,1026922432013565992),(1331,2150190453584585897409895756611588),(1332,9445881522749001416894),(1333,116556756058153),(1338,9076838537839242789014),(1340,15053020599039849799746),(1341,64079746868077093224218708),(1342,1010197459510404199903207759938),(1345,53332488708127),(1350,25994340227052891329839108),(1351,8389484636),(1355,7859209291242790887558),(1356,12148048020),(1357,53332421550148),(1359,69825498669141),(1365,53332421550111),(1366,46731324760083),(1367,130307430523052),(1371,37480611379034499618013212),(1372,53331683303455),(1373,6510256205),(1376,66498779337645340180627590),(1377,8523669571),(1378,69825901404230),(1381,12147957908),(1382,69825297080351),(1383,14647097636780345909273),(1386,16913301571),(1387,68725986992208),(1388,7181475876),(1389,563005485268770852),(1390,563005484933226573),(1392,46731995848709),(1393,59380540940324),(1394,262473817100029646078455365636),(1396,56631426293839),(1397,1459212464192790532),(1399,55531578957860),(1400,168797668150216573936684183442075429158916),(1402,8523702366),(1404,441403896880578610),(1406,56631627014151),(1410,12147990681),(1412,454889953395154949),(1416,90716957876292),(1418,69826370846779),(1423,8523218991),(1424,981902380337037398),(1425,1819512527131123753),(1426,1121521663688933544),(1428,122408425186410819356295234),(1429,140204713124076),(1431,110621361560689984376537134),(1432,68726255386672),(1433,68725987065941),(1438,959366236432547868),(1444,77380661420849021262217422),(1445,959367887847833757),(1446,9408979025202096021672),(1447,139652338729001),(1449,14227832899),(1451,7248584771),(1455,88255311515560969450618884),(1458,69827377815646),(1459,68726859538480),(1463,53332488675359),(1464,6510313489),(1466,69825901371423),(1467,1182076985717114726686936268536857535531229215),(1469,13503584176538181550119),(1470,1139548160047939757),(1472,990912328840544404),(1474,53332153073695),(1476,6678478045741919027240),(1479,15089616805076205092868),(1480,68726389776452),(1482,68725987041367),(1483,69827377872958),(1486,68725986992195),(1488,436895897662758937),(1490,1148545463832297679),(1493,5839020054),(1494,1139548160517644445),(1497,14610298719827592052777),(1499,722987208006830026910370938884),(1503,7382630441),(1504,139652338819167),(1507,15905456176),(1508,238717171281338376),(1510,968378385436033174),(1512,1148557009039925468),(1523,981901280825409620),(1524,125906229469332),(1527,1040435979876712614),(1531,10847149439983603220486),(1539,105181121517887267174752284),(1541,5369094183),(1543,12148088980),(1545,1148519071995838512),(1546,22541666254865),(1549,139104998924305),(1551,572025879065796695),(1552,563003285574426644),(1553,1031445275242807444),(1556,15906668685),(1562,2576128491667288936085707345477676),(1563,1022438075987951764),(1564,6510329933),(1568,423386199231815687),(1570,8412679160296561352741),(1572,19948751844240868136501252),(1573,32038674249289998237229062),(1574,13429788191944442880044),(1579,454892702778335252),(1580,8560118009301034123397),(1581,69827176529999),(1582,47830836387860),(1589,423386199231815705),(1598,69827377815614),(1599,382835107062530056),(1600,47831507476487),(1604,53332488593477),(1607,1010196854899861886605644628034),(1616,224857241853998),(1617,262472608211103519599787155502),(1618,2150190453584401461496005454520324),(1622,97318457409577),(1624,68726725238869),(1629,32040297616812779986280454),(1633,454917444138770437),(1636,8523726907),(1641,7248412713),(1644,68726725271643),(1648,123615284790505620648378372),(1650,6789203551128319410278),(1655,26391030702085),(1660,1148517421923115158),(1667,1783483730783207455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753176 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c0118b4f04b1 0x5bc04e806708b2 0x157c14281690022 0x247c06740678a32) (w 0x157c03382d10a3e 0x6c01180e702d2 0x19e231846f02d2 0x8c067c46910d9)) (q (w 0x6c22c816908de 0xecc2bc406780ce 0x22e41ec837504aa 0x442f888390aae) (w 0x5a60e782d10ace 0x5be2f48a090ae1 0xa04506834f0c59 0x192c2dc839102de))) (q (q (w 0x5be2f48a3d0ae2 0x28240bac7170375 0x7d449b83310192 0x28f4325816f18b2) (w 0x11bc2f88463039e 0x15c422c828b0152 0xb442b381690bd2 0x8cc12981748153)) (q (w 0xec42bc81fb0192 0x24641b28375141a 0x5a42f485710152 0x4423784590516) (w 0x19c0e782d10ace 0x5a65948a0a8153 0x2720b7c4c30c69 0x43407f82571472)))) (q (q (q (w 0xbf43644175851a 0xbe401187848367 0xbe440b41bb8eee 0x1db4404813d03eb) (w 0xb3400282d30152 0x95603681e684a7 0x4f4140c463020d 0x25fc00282f9050b)) (q (w 0xb3400280ef05a6 0xb9633d83928517 0x214a173c2f91125 0x1441b82f9027a) (w 0xb4c142800485d7 0xb841c94285859a 0x1417c82848623 0x27d45464285859a))) (q (q (w 0x9dc0a0831f03fe 0x1b403882f501ce 0xa146228313828e 0x2a403382eb0516) (w 0x94c166800505a6 0xb3400282d30376 0x111c00241bb88b2 0x217c00582e684a7)) (q (w 0x8a142c86f08c6 0xbe4083828b88de 0xb9e22c84630532 0x11bc3bb80ef0625) (w 0x20dc0338285032a 0xb9c22c846310b6 0xa2e1458808850b 0x7d2173c2991345))))) (q (q (q (q (w 0x2a414c82850516 0x2ccc40b41f588b2 0x27942318259100e 0x23604687ae850b) (w 0xa145a688170386 0x11bc3bb41c39012 0x19940be4285888e 0x1b4511417d8312)) (q (w 0x2c94111814700e2 0x9dc4a080d91436 0x2c431883310d6 0x5f42b289b10cca) (w 0x70c231828508de 0x192c48b417d800a 0x4040ea86a306ca 0x15944d882a70556))) (q (q (w 0x36420e41d5851a 0xf5424d866c8517 0xbac23181d485d7 0xa145a68281169a) (w 0x7d400281c302fa 0x2a403381bb08b2 0xc14351406788d2 0x240c4d48747063e)) (q (w 0x202c13b82ff0f36 0x6ee231885c82fb 0x5f40e1c8870016 0x5f6159845910da) (w 0x2c0eac45910d9 0x2a40dd817d110e 0x752054c06708d2 0x1417c88870046)))) (q (q (q (w 0x19c05482d3059a 0x132c5f3406788d2 0x44453d40a98976 0xbe41ea417d8f2e) (w 0x1f7c34f41bb8016 0x2c61083d483ab 0xa4408282ae83eb 0xa1626987a08503)) (q (w 0x1d92159c00b0f71 0x5c19242eb85fe 0x12f40098019003a 0x4c46040178982) (w 0xc4e34888168027 0x2d40588235012d 0x7400c8162812f 0x4e00c8012803b))) (q (q (w 0x7200cc4591011 0x7205ac4bb0996 0x1b120b1c4b9098a 0xe9c4bd423580aa) (w 0x278a18ac5c30b92 0xe3c37e867b0402 0x48c0ce431789c2 0xc965248004833b)) (q (w 0x1202196c007100d 0x1fe45d0849d1912 0xcc63b688110f1e 0x69410584110e4d) (w 0x148c4d543338f9a 0xce607785d30ba2 0xd062c486ff0a51 0x2621a3c0071011)))))) (q (q (q (q (q (w 0x3bc240409989c6 0x9fe003827e869f 0x2e3a1a8c68500ed 0x20521aeca7907de) (w 0xcb6234845d065a 0xbe408ac1150009 0x1eba1b2c61d0626 0x10b400c43698fde)) (q (w 0xaae155800486df 0x205c002836509e9 0x268a1b2c81705f2 0x20221bac81709ea) (w 0x424002439b83ea 0xdd406c839a8213 0xd961b78365100e 0x121b4c48d06d1))) (q (q (w 0xa44002428d851a 0x16ac50885c68523 0xe6e468831e86eb 0xec6452803310c5) (w 0x120d7c1af0009 0xaa400241a38346 0xab615680048553 0x121d9c8b70009)) (q (w 0x43c00242cd859a 0xabe1578004821f 0x12158c2b10009 0x3fc00241118222) (w 0x416082800481ff 0x12086c10d0009 0x6a40024117822e 0x7c60f880048353)))) (q (q (q (w 0x12164c2c90009 0xa3c00242cb8596 0x6ae0d58004851f 0x120d8c1b10009) (w 0xa6416c41b5836a 0x6de14c81b685b3 0x121dcc9410009 0x26bc00243d79336)) (q (w 0xfee4ba800487b3 0x12209c9b10009 0x293c0024035806a 0x108e5198004882b) (w 0x12213ca990009 0x2cf4002442b9696 0x10fe3518004887b 0x12220ca650009))) (q (q (w 0x267c00244439712 0x111e5f48004888b 0x12224cac10009 0x14cc0024451981e) (w 0x11e654b800488ab 0x12244c4890009 0x2c14002448b9272 0x129e67c80048947)) (q (w 0x12254c2990d29 0x2b4002424d849a 0x12ae4668004815b 0x12256c9030009) (w 0x27bc00244b39596 0x4f614c813c896f 0x12128c2510009 0x83400244b98aa2))))) (q (q (q (q (w 0x8e14c8022841b 0x1225dc9050009 0xa641a5410b8216 0x10602080048533) (w 0x12065c0cb0009 0x61400240d581aa 0x9be1378004830b 0x12080c1010009)) (q (w 0x6c00241998332 0xd2e1fb80048037 0x12042c0850009 0x5d400241038206) (w 0x72e0e5800482eb 0x12117c22f0009 0x274c00242818502 0x2e605c800487ef))) (q (q (w 0x1ff2002c17d0009 0x26aa0bec3371266 0xa4013841f0baa 0x219c0338860897f) (w 0x14542d1861a8983 0x196c03f8656898b 0xaec48b407f8bea 0xe2c2d985e10bce)) (q (w 0xc9a15dc3670a02 0xacc3db43278066 0x130400588708567 0x134e0c682ae86cf) (w 0x1a7a26ac18d0561 0x334c12783c70b1e 0x1a7a1e3c58503b6 0x161465888e515ba)))) (q (q (q (w 0x6ce17981b289cf 0xeca275c5b300fd 0x36c50d44f58596 0x13e442782e289f3) (w 0xf5600583d489f3 0x14f2284c01b04a5 0x21e228fc56d0356 0xbdc17c879902de)) (q (w 0x148e4ec887a82df 0x148a293c10f0771 0x95c1eb81b1082a 0xee408680ad1012) (w 0xa4415545238fc2 0x148e29187b88a5b 0xaba299c2f904fd 0x99c10f4539836a))) (q (q (w 0x99e25e8288843f 0x4e206840b0025 0xe0402c8057058d 0xb5603182d4897b) (w 0x1ee2022c04501f1 0x14ee43980f98132 0x214216ac2d50979 0x111e2238489020a)) (q (w 0xb0a244c19f10ed 0x15c03e805905b2 0x16626488aa80af 0x30dc089805710a1) (w 0x11941a28059007e 0x255202bc5e90bb6 0x1f8c01f84c70992 0xdc11d81b703b2))))))) (q (q (q (q (q (q (w 0x15c1bf89430a6a 0x14bc2134057868a 0x44e0c681e680b3 0x205413b80590a7a) (w 0x13244aa805983e2 0xd1401f8291098e 0xdfc02b811500d2 0x25542f48058836f)) (q (w 0x1a41a284c70992 0x1661bf8057022a 0x6343f182790ec1 0x3544a184b700f2) (w 0xdfc0db8059186e 0x11943c183450022 0x242c02bc057022a 0x205403e844680b3))) (q (q (w 0x51c0b28b70836f 0x9dc089828083e3 0x1d84040807910a2 0x1e9403481b703e2) (w 0x164232878300ae 0x16617f88ac80af 0x15c03cc45d1109 0x18c402c87a480af)) (q (w 0x17e46118667022a 0xa3446c892b0bb2 0x54006806300ca 0x35200ac45d0022) (w 0x112461b840d06e6 0xd14008801508f2 0x17ac21282aa802b 0x14c4219805880cb)))) (q (q (q (w 0x23741f9405987ae 0x1e9422e805881ab 0x10ca02ccc23022a 0x9dc17f88ad178e) (w 0x255a089c1150f4a 0xd1428f8251076a 0x6dc0898814836f 0x308c02c838107c6)) (q (w 0x117402b834500ca 0x10a41dc4015802a 0x3dc4424015802a 0x113c43b845d091a) (w 0x16608a842680af 0xb8408f82e301a9 0x1e9416488150282 0x228442780d9022a))) (q (q (w 0x21dc2328783002a 0x67c21b4015889e 0x308c227887707fa 0x21dc3e98057002a) (w 0x1e42328783089e 0x10e3888042802b 0x10d202bc8ab0029 0x13642d2835313fe)) (q (w 0x35601282e480cb 0x2102089c4dd1871 0x11943c1802508ca 0x39636480e4833f) (w 0x67e0cf844f10ed 0x6de26d85a311dd 0x2314218811311e5 0x228414287c509ba))))) (q (q (q (q (w 0x4f444d8079033e 0x54227887700ae 0x21dc3e984650f06 0x15e2328783089e) (w 0x44e0ee8ca50545 0x1364218819d0f5d 0x1174405827f1022 0x10ec0128ce0827b)) (q (w 0x30e4248838f146e 0x200c40884310a16 0x4f422e880b04fe 0x4f622e880b1406) (w 0x4f43b6890f0a4d 0x138c566413d8a66 0x206404c87ae833b 0x4f42278808833f))) (q (q (w 0x776229880a827b 0x4f609e84631029 0x312a0f8c0fd0f5d 0x9cc441405580aa) (w 0x1c22d880884a3 0x69213fc13d100e 0x254406c8427036a 0x4f4403811b0282)) (q (w 0x110c21342818eda 0x272c484852f05b2 0x180440c80f1052a 0x102148c4110b2e) (w 0x1061008951036a 0xd2404780810f5e 0x4f440388030042 0xa46148872685c3)))) (q (q (q (w 0xa410583fd083d 0x51c10280770a02 0x11c1b183cd077e 0x4f440388030f9a) (w 0xa42105c6870bee 0xa04105843305c2 0x205c53c86fd012a 0x2ccc3a8848f07ca)) (q (w 0x261455d850b0a1a 0x1c404827f0eda 0x204430089c10f1e 0x206409e88071006) (w 0xd9213fc50503e2 0x206413f88150ce6 0x9fe0ee81f183e2 0x202400384691029))) (q (q (w 0x201c0f8880b04fe 0x2ccc40341f1827a 0xd1c40a427f827a 0xb8609e880700ce) (w 0x88420781571259 0x2e943248597040a 0x257c03386670866 0x96c3e686530a32)) (q (w 0x1584170836b095e 0x27043c781f1101e 0x205c09e88071016 0xb84229880b04fe) (w 0x20620abc1f1101e 0x1ebc15c84e312ca 0x1464268840f0896 0x202c1b0836b0bf6)))))) (q (q (q (q (q (w 0x199c32941f188a6 0x257c102838b0f9a 0x96c2b080670a32 0x7c4229836b095e) (w 0xb9c00d41f182ae 0x1fa0f8c1f1102e 0x19c2828859060a 0x96e06c82aa840b)) (q (w 0x168c1ba8c0b0dbd 0x201c24d81dc84ff 0x13c41c742b9827a 0xc3436487af09d2) (w 0x168c26f8c7d05ba 0x181c11888031022 0x203c0ab82b912ee 0x1bbc30d42b983e2))) (q (q (w 0x2c5432086bf0b96 0x284412186de85c3 0x9fc35c88648487 0x168c187825105c2) (w 0xae43d784e909e2 0x55c28e88031022 0x9fe0f8880f085a 0x1e3c198849d02a9)) (q (w 0x1eba0aac13d100e 0x10437e42b989c2 0x20404782b909ee 0x205c3088c1b0ea2) (w 0x143c56b848f0932 0x206421688031022 0x9fc09e880702aa 0x116c229880b0eda)))) (q (q (q (w 0x1061a4802102ae 0x1d440da844302f5 0x141c55d83ef069e 0x341a48041078a) (w 0x4f440381551022 0x116c229880b0eda 0x82c148404182ae 0x18cc60d85950502)) (q (w 0x2b5c3f388170c22 0x206440188110a1e 0x9fc09e880702aa 0x116c22c88150eda) (w 0x114c40581570082 0x5142e884928083 0xf344ac82010836 0xe3c37e848101da))) (q (q (w 0x10428383e9011f 0x200c40887af09ae 0x114c40581570a3a 0x4f4403845b0eda) (w 0x202a020c1f1101e 0x1040ab84530572 0x4f440383470083 0xd94234880a82ab)) (q (w 0x10412c8155102a 0x69403a4041827a 0xda4020407581e2 0x4f422d825882ab) (w 0x5ee23a804082af 0x2aec1a7845b0ed9 0x143c28583c51022 0x4f44038041091a))))) (q (q (q (q (w 0x1ebc26b808e83e3 0x20440ab876d1576 0x143c1e2851d1006 0x201c020848d0a16) (w 0x23e00d880f027a 0xedc065818500e9 0x2d2426685e10776 0x17e4300866900d6)) (q (w 0xaba035c37d0036 0x23c03540759332 0x1414020817b03e2 0x1ae09e81551032) (w 0x123403583291011 0x2c00c40418082 0x201c020881506ca 0xcb44054019827a))) (q (q (w 0x114c40440418032 0x6600c880b0082 0x2b6c17e82f916ed 0x2782020c49b131a) (w 0x26144d9830709c2 0x143c247885904d2 0x64406880307de 0x1ae3a8813d100e)) (q (w 0x20ac12782dd13c1 0x143418f85c90b8e 0x2bc4024825e811f 0x940a081450d3e) (w 0x5343d7811b09c2 0x9c4207892d077e 0x9ac09482730a1a 0x123c24c8817011e)))) (q (q (q (w 0x143c1b8848d0936 0x6440688031022 0x4f440384531016 0x23e1f1845b0eda) (w 0x13fc3d7827100d5 0x1ae229880b011e 0x2b8a047c0d9055d 0x1bdc0c6861b0b76)) (q (w 0xd3c06c83cd084e 0x200c408850f0902 0x201c28a84a11576 0x1db400c880d027a) (w 0x5041ab83d08197 0x1b3435e83cd0dde 0x1284065848f0fce 0x203440188110a2a))) (q (q (w 0x201c55d842d0032 0x32e1e0876d027a 0x88421381af0665 0x1a7c65082db0202) (w 0x9ac3d78aab071e 0xc7c3a880a30142 0xc1410283e107be 0x32c40784eb0b66)) (q (w 0x17dc40187cd1022 0x201c1b78abb00d6 0x116c229880b027a 0xd6c1e083990722) (w 0x143418b87ae8143 0x584025848f06ba 0xce44a8818f028e 0x2034401881101de)))))))) (q (q (q (q (q (q (q (w 0x4f44038abb0032 0x17041e786cc8147 0x1dc1ae86810a1a 0x584025809b091e) (w 0x26e55d8141028e 0x56c10c82131359 0x3c0068081072a 0x59c11d81b90b3a)) (q (w 0x30a404d80d9084e 0x306c31987510b06 0x204430880a1016a 0x4f4403880d1006) (w 0x202c03580190146 0x1ae22d876d08a6 0x2ccc020860d0aa5 0x10655d858515ae))) (q (q (w 0x36420c8b11084d 0x2d431985830136 0x13442808c1b0a16 0x10440b861100d6) (w 0x18dc229880b0146 0x6440688031022 0x1db4216813d100e 0x2044401819f08b6)) (q (w 0x316c273401983ba 0x181c17e82f310ca 0x3d40be40418b0a 0x64196880880d7) (w 0x204046880a8103 0x201c00c880907aa 0x2c1894019827a 0x20600c813d100e)))) (q (q (q (w 0x143c1f2845b0661 0x1e3c09e8807093a 0x77404088090032 0x5a00cc0811012) (w 0x43c2594017896a 0x23633d83a08103 0x14ac29480290b0e 0x18bc55786308137)) (q (w 0x257433b8a168143 0x32e17c87848147 0xc940d181a51099 0x30d207ac28d07ae) (w 0x2d9426f8cc9061a 0x181c17e85a318fa 0x1e1c43a87848253 0x4f40198188827b))) (q (q (w 0x168c03d413d885a 0x1a7c24f8778829b 0xbcc66c8775089a 0x1dec2c2804106be) (w 0x4f400d82fd0eee 0x168c2d582f90efa 0x18dc45d8b97079e 0x106182877f02fe)) (q (w 0x114409ec9810031 0x1dd40aac2f9022a 0xc140abc2ff0eca 0x93409b810082c3) (w 0x1dac17c813d0956 0x1043c382ff0eca 0x5840038777060a 0xc140038156827b))))) (q (q (q (q (w 0x152411a854682af 0xcd44bd81db0b86 0xbcc0aa87751962 0x1dec28a85851722) (w 0x1de20aac77f02fe 0x1b2453c816188a6 0x25ec2e185c104d6 0x620bdc77f02fe)) (q (w 0xbe466980ad815a 0xbcc658817b074a 0x69c049823e82fb 0x9dc13d80190e92) (w 0x5f42c1890d04c2 0x1df40aa81570eee 0x1dac48d8223027a 0x5f618280410f0e))) (q (q (w 0xa340d8862500e9 0x4f43be815505f2 0x1e1c3b5891b0446 0x1dd40be83050082) (w 0x6c4047842080eb 0x189c17c85cd051a 0xbcc658817b094a 0x1ddc3ba817d00ea)) (q (w 0x4f43be815502ae 0x1e1c3b5891b0446 0x16203ac3050082 0x55403a82f90362) (w 0x1e1c48d8223060a 0x4f43be876b0082 0x2f43d3404185d6 0x2c43d405983de)))) (q (q (q (w 0xe64267407590d6 0xf0457240bd8722 0x19cc3cc848d016a 0x3bc0a382f700da) (w 0x21ec231885b15c2 0x21cc4378253139e 0x180448987770032 0x4f42b5891e827b)) (q (w 0x55637c8a0a827b 0x12642478bbf07ca 0x5a428541578b46 0x26fa0bdc5c707d2) (w 0x4f600c8277027a 0x9dc41b887302f5 0x19c43885a30032 0x640ab897e82f7))) (q (q (w 0x21cc41b806710e2 0x11d4318415782f6 0x160c2e185a1129e 0x21ec308865d1656) (w 0x9dc09e82cd02ae 0x5ba09ec0cf0032 0x295409e41578b06 0x1ee20bdc65d027b)) (q (w 0x21ec033887116ea 0x4f4331886d02f6 0x4b40018076827b 0x5ee6508a7880ef) (w 0x620bec2cb0a45 0x6ac00c418583fa 0x67e07f852c831f 0x21720d5c28f05d9)))))) (q (q (q (q (q (w 0xa340c341af8536 0x6c60fc8018830f 0x77609982cb0829 0xba20f7c9fb1941) (w 0x292c2e381f18752 0x534521830d063a 0x65411641f98b46 0x1b0c17486b703fb)) (q (w 0x71e0e381e6840b 0x18c424283bb1641 0x184453483db0c5e 0xc92105c9cd10f2) (w 0x76a109c2c9051a 0xc140a6422d91ea 0x8d61a583b3037a 0x93212cc90d0811))) (q (q (w 0x142400c8213034a 0x69411a424d885a 0x1eb407a82130f92 0x6941d940f58bfe) (w 0x9dc18f8325060a 0x9343df80f50032 0xd5a07ac5ff051a 0x87c1e986ed07ca)) (q (w 0x7e40d086db0d52 0x794013822b00da 0xb74129851d03c2 0x23a0fcc277063e) (w 0x46c0d28141036a 0xc140fc81bd179a 0x94c28487bf063e 0x3d4164801904ee)))) (q (q (q (w 0xa3421684530f76 0x2f0442440f58f82 0x117c3df87c90f76 0x1f1403382cd041a) (w 0x3d43dc82b3064e 0x2b3c36140f58f8e 0x1a7c2d0888283f3 0x142c26884d70cb6)) (q (w 0x84e28783e507d2 0x87e27f85010039 0x328434f8a791571 0x2643db423585ea) (w 0x1324054424d90ba 0x97e1d7850e8153 0xec2125c3d50495 0x10f4002427187aa))) (q (q (w 0x29e27d80a6800b 0x61a139c23d06cd 0x2ccc1ea41878596 0x216165808484ff) (w 0x8720bac2cb02e9 0xbfc1ea421d8aea 0xa3e17c84b88503 0x90a148c3230801)) (q (w 0x19c03f4243848e 0x91e07684be80ff 0x213214dc5150941 0x6215cc28d0d4e) (w 0x68c00c427d84fa 0xb6e2b780188347 0x62172c5630031 0x15a400c42e78ada))))) (q (q (q (q (w 0xb4616880188627 0x62043c0870031 0x22c00c40898112 0x1f603e80188117) (w 0x620d4c1a90031 0xb2400c42cf859e 0x7260e480188593 0x620e8c1d10031)) (q (w 0x69c00c41cf839e 0x6b60d68018834f 0x620e6c1cd0031 0x7ec00c41f383e6) (w 0x660fb801883f7 0xb620dcc1d90371 0x63404741d983b2 0x7de2488a82811f))) (q (q (w 0xef216cc1cf0ab1 0xb6218bc2f7039a 0x320405142d98bfa 0xc0433883428647) (w 0xa445af43298536 0xcc604c87c6865b 0xcce3e38a0710f1 0xcd6167808b0361)) (q (w 0xd0e57e804d18fd 0x19da1a3c1cd0139 0x10ca1a4c01f05ae 0xc1c11a434f8b06) (w 0xcc3ba435b8616 0xcc139435d8f0a 0xb21b1c42d0046 0xaf416183050bd2)))) (q (q (q (w 0x17f40e786830236 0x236584808c805b 0x13e02780530285 0x14e098812f0139) (w 0x217206bc15301ad 0x54e077812f889e 0x25ba1b2c1a90205 0xd9e1728519035a)) (q (w 0xda608681a90561 0xa4c15e81c90441 0x1e6a149c84d1236 0x63c15842bd85fe) (w 0xa2415b8886831f 0x20410342b7885a 0x221c17c846f110a 0x11bc442842d0512))) (q (q (w 0x10e41e48436840f 0xb2c146828e86d7 0x27448d843e851f 0x238a1b7c1a90346) (w 0x9f411f4371802e 0x14da049c1a70126 0x2ba0d3c597034e 0x7ec11c80b700be)) (q (w 0x21e043827d030a 0xd1a057c1a307ad 0x67c1dc84a7021a 0x19dc34e40b7921e) (w 0x4dc1a5410d83fe 0x2ba0c2c2c9039a 0x81c43640af8592 0x2bc05680a08473))))))) (q (q (q (q (q (q (w 0xbbc11a40a18c22 0x8fe113839e846b 0xb3c0c78149016d 0x63e23b8af88293) (w 0x148a050c65f0141 0x284c2bb427d921e 0x8d21a3c5f90c22 0x2ae211ac31f04d6)) (q (w 0xd6c34e437387ca 0x1bec55d83730df2 0xf0c4ac435b9556 0xc7418080390b8e) (w 0xd4434e40398db6 0x123c4bd803910b2 0x2a3420182d7083e 0xbd455d82470096))) (q (q (w 0x1c8c1778951028e 0x39c1ad87bf0ece 0x116c21686370df6 0x7fc42c8c488073) (w 0xbd455682470096 0x1bec3dd81470282 0x39c01c84a90ef2 0x1b0a01cc45b085a)) (q (w 0x4841008c4904d2 0xd461238269955a 0x126401881e30255 0xd420f1c41d083e) (w 0xd4617a82ef0df6 0xdd607781470282 0xe21bec35b0ecd 0x1e545fb403988a6)))) (q (q (q (w 0x1bc4013835706ff 0x48468381ff0d6e 0xd5c35b837e8703 0x312437a86c3004e) (w 0xc7c42c869d04d6 0x50408e81210702 0xdcc17782f5028e 0x5ac26b815086ff)) (q (w 0x4840a2804902e2 0x5c634e86a50cee 0x141c0b6c47b02d9 0x12462685c9062a) (w 0x19c439581450536 0x341c10781ff0426 0x5c4182831d0616 0x1edc1bf80dd01d6))) (q (q (w 0x187430882f505de 0x218417b85f7085a 0x1dd44ea88631066 0x114c01c885d08b6) (w 0x5c61ad87b88073 0xdfe436800710e6 0xe2e01c8381800e 0x11ac3bb83750f71)) (q (w 0xe41c5800710e6 0xa4c08d828486eb 0x2e145b78087065e 0x1edc0b9815d059e) (w 0x25a4173883310c6 0x1d5c43080650022 0x21e43486111836 0x217a049c5970125))))) (q (q (q (q (w 0xc5c1614087810e 0x63c08d82830296 0x1d5c1978173050a 0x1edc5c2869b16de) (w 0x22c419886302ba 0xb3c2fc80650a2a 0x6bc18380e48297 0x217441988630f6e)) (q (w 0x21740a5896881cb 0xbe442e8861010e 0x21e1ba803910b6 0x2e145b783a70085) (w 0x21840b9c7b70297 0x21c3ba885b10c6 0x21e01c837510ba 0x3740c1418f88d6))) (q (q (w 0x48c62e8983004a 0x218c1a387b706aa 0x216c4ea865f1066 0xdd40c7877510c2) (w 0x2fda01cc0870072 0x21e28a829b06ae 0x2bc42683250349 0xe40c1c28d0592)) (q (w 0x88c15c418f8022 0x504217811b11ca 0xf346478328860f 0xc043b4830701da) (w 0x121c4a943078536 0x184405789cb033e 0x41a18bc2c9051a 0x186c2d083170366)))) (q (q (q (w 0xdcc1c786fd0de2 0x1ee428a83011556 0x1f8413e851b10de 0x2aec41b887310e2) (w 0x46c12d814084fb 0xb2414680af109a 0x1f8401c827d0eee 0x96e0c7800710da)) (q (w 0xc520c1c0110305 0x172213ec4950c4a 0x756658874d03aa 0x19dc2d283410d8d) (w 0xc0414d8515060e 0xc1e5c8833705e6 0x21bc1838aad0f71 0x20dc43982c9015a))) (q (q (w 0x1ddc0508107000e 0x63c438846b000e 0x96e01c800704b6 0xee2183c2a710d1) (w 0xc5e01c890f0212 0x217418b81730ee9 0x21840c7885b10c6 0x24218431784b6)) (q (w 0x317401280fb080e 0x27e43db829b0246 0x11ac3ba80ad10be 0x20cc01c815d062e) (w 0x96c430818f10b6 0x52601c81488013 0xcb401081eb016d 0x23741e586f90d62)))))) (q (q (q (q (q (w 0x52442f851500ca 0x20cc431803910ba 0x1e5c430818f10b6 0x2de235825b0012) (w 0xc1a0a4c86302e5 0x1dd40a4885d0142 0x218401c8009016e 0x2612d818f10b6)) (q (w 0x6bc01ccc390085 0x10e42e88630f6e 0x502050c2390ef1 0x1de205bc14704d2) (w 0x31c163414986fa 0x3bc4c980c78bea 0xb6407385e90292 0xd842168313039e))) (q (q (w 0x5261c0800908b6 0x7ec11980f11229 0xc4c04582cf066a 0x44004808b839e) (w 0x34432f837082e7 0xc4c2298519174a 0x2dc3dc418f8012 0x1ac0038873106e)) (q (w 0x63c43782ef05ea 0x114c0b9877701de 0x60c05bc149000e 0xac403e81388293) (w 0x2fbc48d81a30362 0xb240e7808b0586 0x4418985f5051a 0x52405b808b8012)))) (q (q (q (w 0xf8c13080d2816f 0x2242c185c10b86 0x69409b80a50866 0x306c06380a90eae) (w 0xbdc2f485a10f2e 0xaec16c84b1122e 0x184442e8601039e 0x241b0831310d2)) (q (w 0xd8a054c2f9016e 0x2a442d853f02e6 0x2a40688009016e 0xd8c229885a8153) (w 0x5cc05480090a7e 0x2605b89d5016e 0x2404540a98306 0x2c8c18f40098152))) (q (q (w 0x2a6073835a8117 0xc043d540b78016 0x123c1f286db062a 0x142c28682f505de) (w 0x2c073861d063e 0x11c2063c6fb04ee 0x269c201882b08fa 0x1b40898a8d018e)) (q (w 0x51c4a88abb05ea 0x1efc3b3872315c2 0x1bec13b800b01ce 0x2dc004863708b6) (w 0x31e0cb87ba816f 0x9dc22d877905ea 0x39c00480b71076 0x5c443640b78016))))) (q (q (q (q (w 0x2e00580e7016e 0x10b4073835b0a2d 0x2c4f8800b01a2 0x65a05bc4570017) (w 0x9643c280d385ea 0x39c00486fb04ee 0x2de05b800b000e 0x2413b82590f8d)) (q (w 0x2de17c800b016e 0x23ac2d081570b85 0x2f42089c65f04ee 0x27742d085c30b06) (w 0x13f400b865f04ee 0x52600485f90226 0x52448d859b02dd 0x4432f8113014e))) (q (q (w 0x1c06885f90012 0x170a005c0b70016 0x1fc2d080b7869e 0x16cc05a41498c02) (w 0x170a0a4c07f0292 0x16843248157924a 0x1cec3a68b2e82df 0xbd413b8ca1040a)) (q (w 0x10b4054417185de 0xc7c18281488153 0x1ef20a4c2f70f12 0x1b6c2578249134e) (w 0xc7c17782f502de 0x13fc00e87890996 0x2c31b81490a02 0xbdc13b842d01ce)))) (q (q (q (w 0xbe405487c70012 0x1eec13b80d28153 0x10b407380090df6 0x2a622d80a90ef2) (w 0x19dc17a8d070115 0x47409080710ce2 0x2a2038c141028e 0x9dc0ab408b88ae)) (q (w 0x1f6c31480170b42 0x24054800b0cbe 0x2b840ff831e8153 0x34e13b82f50282) (w 0x1e144298299114a 0xbe404580090152 0x22c05487c68117 0x15844af408b85f2))) (q (q (w 0x22c1bf40a98a32 0x16545e84121800e 0x38c16289b48293 0x269c4de81e7009a) (w 0x524437819500d6 0x21cc41b8113014e 0x1ee432f8277000e 0x2400380170276)) (q (w 0x2c06885f50fb6 0x1ee2005c08b0242 0x2c3bb80ef01a6 0x24003883710e6) (w 0x4cc609400b8116 0x9dc045c28d0596 0x38e0058009014f 0x2adc18580f50ecd))))))))) (q (q (q (q (q (q (q (q (w 0x296c2d085c30462 0x9dc18f830505ba 0x2c004870f01c6 0x84c36d41138c22) (w 0x18cc05e85b70482 0x296c2d085c30b06 0xbec18f82f1060a 0x44c0ae849d16a6)) (q (w 0x1c3c13b85f70c6e 0x164a05ec6110012 0xc0c18086d50e5a 0x170c1d48231156e) (w 0xb7452d85a10b8e 0x48613b831f060a 0x18cc24682d71519 0x296c2d085c30b06))) (q (q (w 0x51c0cb830500da 0x50449182fb063e 0x20ec3bc811301d2 0x9dc071842d017a) (w 0x2f630880090e1e 0x1dec12780610ef9 0x160c2ca85c304a6 0x1804285848d0866)) (q (w 0x9dc18f82dd0e1e 0x3a63a683f080c3 0x8ac118870704f2 0x1eec0cb8acf047e) (w 0x44e13b883b0ef2 0xe8c08989c100c1 0x2c05e84d1043e 0x2438780e3085a)))) (q (q (q (w 0x164c3978a9a80c3 0x170c1f282310f56 0x2aac1c340bd8b8e 0x2f42d287c70293) (w 0x94c570851d1576 0x221c3c2889d10a6 0x2c13b870f00c2 0x1860718009085a)) (q (w 0x2f655d83730291 0xc1416e830b0425 0x1c740f34149863e 0x1d9429280e103c2) (w 0xbc05482530ef6 0x11cc54d847d003a 0x142c5a9814909ee 0x160c319848d016a))) (q (q (w 0xf942d085b30b86 0xc7c18288ff00fe 0x17dc21686371576 0x1c3c13b806101c6) (w 0x184400580091836 0x16c40bf8948805f 0x16542e18253049e 0x123424784330b06)) (q (w 0xc7c285870f07ca 0xe8c300827711fe 0x18dc01784d1043e 0x14fc216800b0012) (w 0x29d2017c61100c2 0x50420e811b07fa 0x18cc24680b5037e 0x16842d985c30b06))))) (q (q (q (q (w 0xc1430885f700fe 0x2a63bc8277063e 0x220410f83a30225 0x18407180090152) (w 0x1424030402f805e 0x1e14443800b085a 0xbe00480e3005e 0x186555830b0b15)) (q (w 0x9240f0808f08f9 0x189c03084f70db6 0xf1432a85e50c0a 0x142c287830509a2) (w 0x18dc17e834d063e 0x2e7413b85f7085a 0x19a424d82f3151e 0x1874004800b0c02))) (q (q (w 0xbf40634061805e 0x1de4440883b04ee 0xec157408f814e 0x2c047403b8222) (w 0xbe030802f0012 0x1e12030c2fd1a0d 0x114c017408f85d6 0x186030831e805f)) (q (w 0x2aac18582290d3d 0x1ee443781bd06e6 0x20dc1658085057e 0x2aec14685f910e6) (w 0x1ee2042c30505ba 0xc7c0428777017a 0x21b441b887104ee 0x216004800710e6)))) (q (q (q (w 0x1ddc16581750555 0x2c14680850a12 0x24003802f10da 0x8bc26a81e0810b) (w 0xecc15f8131037a 0x1ac2053c28d0596 0x189403681a10692 0x76c2e181e503c2)) (q (w 0xbf436d824f0492 0x2a616e827704ca 0x41c32f87810415 0x29c3bb8ae10152) (w 0x20dc31b831f060a 0x1c2fc827710e6 0xbc042800b0012 0xbe45181e08017))) (q (q (w 0xba43e7829d03cd 0xc2c1d786e10e56 0xbbc17a8149041e 0x1b4338408584ee) (w 0x1c468380dd1792 0x1b617a895d063e 0x218c22d87750f6e 0x2400582771066)) (q (w 0x25410f812080e3 0x50204ac61102ba 0xc7c0ff814902ca 0x248c17d87b7014f) (w 0x1d5c43080950f2e 0x1dd460d82530a12 0x20cc43180710116 0x9dc42e85f7085a)))))) (q (q (q (q (q (w 0x2c43486110012 0x694002853880e3 0x79204ac28d026e 0x25437381bd005e) (w 0x83c12986a90a3a 0x22c18f8775060a 0x57417c82fd051a 0x9dc2168863054e)) (q (w 0x1c43db80090016 0x2982017c00b10ba 0x114c0174071893e 0x19dc36885c2805f) (w 0x310421a8127010a 0x101414286c702e2 0xddc17a82ef0616 0xf941f4831f05ee))) (q (q (w 0x184413b8b6f170a 0x20cc431863710d2 0x216c00484dd0bf2 0xbe4005885d005e) (w 0x392042c00b0f6e 0x1edc3cb82fb0616 0x9dc42d84a3063e 0x24005802f010a)) (q (w 0xbc021885a8117 0x10e005808b0eea 0x31745b7871115e1 0x6c42f8b090f6e) (w 0xf941f4804310c2 0x218c13b8c8111fe 0x1dd442e885b1066 0x214004802f0116)))) (q (q (q (w 0x10e00588690c22 0x93c12481db176d 0xbf435981b319de 0x9dc18f83930622) (w 0x22c3ba8043012b 0x20cc431885d010a 0x2c017885b0012 0x239c28880168087)) (q (w 0x9dc32f831f060a 0x24005804310d2 0x5a021c2f9002f 0x2160058043051e) (w 0x1dd2045c58b0b85 0x22a042c00b010a 0x7840e384ed0a8a 0x19c40d0843112c2))) (q (q (w 0x941e386ad0d6e 0x48c38880610616 0xbf413b831f1902 0x218c3db806185e6) (w 0xbc42d80171066 0x10c00580850012 0x2e19e841e8013 0x43200bc13309e9)) (q (w 0xbe17a8141023a 0x98a021c44f0011 0xdcc0a74085835a 0x22e0fb827700e2) (w 0x1a72054c4590f89 0x8d405440b58df2 0x1164427842d01ce 0x14342708ca2818f))))) (q (q (q (q (w 0x31c054830b02f6 0x10b40738499091e 0x219a054c459109e 0x2a622c80a9089e) (w 0xf9405a830b02f5 0x31e1cb887e816b 0x116405484531109 0x3861ee89ba8153)) (q (w 0x2aec2878aab0169 0x2a422788670f8a 0x2a6442884f1142 0x122a05ac0110441) (w 0x440ee40e38022 0x436008836e81cb 0x2a2008c0110525 0x1eda054c45908a6))) (q (q (w 0xd4c562411181de 0x228442781548227 0xa7c02b88910226 0x44e0548877115e) (w 0x2244089854f00f1 0x22bc2d1829f00ae 0x2a443b80231136 0x8c44d815f115a)) (q (w 0x2a443b88af115a 0x8c455407985f2 0x44e05488771136 0xdda08ec0a90911) (w 0x142c17b871b050a 0x213c08e8c390243 0x105c05488771142 0xbe405488770fa6)))) (q (q (q (w 0x49e0dd8866823b 0x2a443b8113023a 0x24d444241138f06 0x155a03cc0790226) (w 0x44e28c81cf05ca 0x21dc09380791155 0x21dc09384650152 0x4f443c40798152)) (q (w 0x49e30586f8823b 0x1e2098c3f50039 0x8dc285413388c6 0xfa40d78120827b) (w 0x1d4339848d0a1e 0x21744198863036e 0x4cc434806704e6 0x2a403c811d07aa))) (q (q (w 0x4741ea81331426 0x622090c0a900f2 0x4cc434812108de 0x2a403c811d07aa) (w 0x1e617c807908d2 0x1d9a054c5fd0225 0x4860bf81138132 0x8f444e41338efe)) (q (w 0x1e9c01987988293 0x55637d8832829f 0x1562a380550a91 0x22c20abc1c9057d) (w 0x1c1ae41658066 0x5c6429833082df 0x5ce44f804310e1 0x5d6458804310f1))))))) (q (q (q (q (q (q (w 0x5ee3dc80430f91 0x60e43680431111 0x22a20c4c243163d 0x215a0c7c8730086) (w 0x221a0cbc8370086 0x4cc3c341ad8afa 0x3a42e441338086 0x31c44e40e985d2)) (q (w 0x26c2748296818f 0x1ac2e989b713c2 0x43fe818b0336 0x12c0a3406b8006) (w 0x62e29082a28137 0x156a04dc09b0281 0x1240a2419b8626 0x21ea0b5c20102d6))) (q (q (w 0xfbc1cd41b788fe 0x1da0ddc27b130a 0x1de0a081470136 0x76e0a4844f145d) (w 0x16840ed80a90f79 0x7763058a7883b7 0xba40b48a7d0b81 0x17020f3ccc90d92)) (q (w 0x76c0f383e904be 0x66c3dc41db80f2 0x16843df819b839e 0x18fc0ee850c83d7) (w 0x33242a786c902d2 0x1dc07781db03d6 0x282c34286790376 0x114c43e41698132)))) (q (q (q (w 0x1be2054c0a910de 0x172410b83ed0906 0x18e42eb818b0672 0xa1c06280c10c7a) (w 0x1dc096827b10b2 0x16a433c868505ee 0x802060c09b0282 0x2a4060830f00d6)) (q (w 0x19e417780c70282 0x49a035c5a90b42 0x4ac2c3818b07ce 0xa1c06285c30b8e) (w 0x1dc096827b00de 0x51c0a086790d0a 0x9c49d40c18136 0x30418782010c82))) (q (q (w 0x3063568141028e 0x49e3db844f0f71 0x1b0c38a806b0181 0x5a417786c90d8e) (w 0x5ac274815080d7 0xa84361805b0183 0x66c054830f05de 0x31c50586a50cee)) (q (w 0x3ac06e82f702d2 0x304322405b80d6 0x16846648127061e 0x1b1c36186a50cee) (w 0x37402d85a11992 0xbdc03580ef01d6 0x1b6c42c807680b7 0x1ae36386790d0a))))) (q (q (q (q (w 0x30644a804310dd 0x640d380f1017d 0x98406082e50a32 0xa0c1638305063e) (w 0xa415187950a56 0x1ac1ad802f004e 0x51c04d811b00d2 0xbbc2fe81cf0282)) (q (w 0x69c078401980f2 0x974172851900a2 0xa0c05480c1058e 0xa415187950a56) (w 0x46c035802f004e 0x73c0a081470136 0x5cc00c82ef0bfa 0x1e402d817500f2))) (q (q (w 0xd9c01f809c8033 0x135c0b6850a80a3 0x144437854f0df2 0x80402381450092) (w 0x1b1c361821d0cee 0x21b40bd82ef06e6 0x10c3cc84c9126a 0x3ac06e81b70012)) (q (w 0x5d417b801901de 0x6603c805b02e6 0x5ea023c26b163d 0x6413580470156) (w 0x6642180e700f2 0x1c4426e83730279 0x92c17b83d50f8e 0x6b2024c07904e2)))) (q (q (q (w 0xd8c083804908ba 0xbd403c8019085a 0x1261fc81308033 0x30e4285800b180d) (w 0x175c305863b0a1a 0x315c0ef8603063e 0x28c143832b018a 0xbdc0a081470096)) (q (w 0x1c4c37481ef12ba 0x39c04c8111142e 0x642278155085a 0x100c04d867080a3) (w 0x64c1c18385092e 0x1adc0fe81c701d2 0x11c36386c30e12 0x305407382f704ee))) (q (q (w 0x27ec0fc404785de 0x10b40238a6a80b7 0x29aa023c44f02aa 0x113c028804701de) (w 0x34c0bd40478032 0x39c0cb805181de 0x113c4358079085a 0x6402380790086)) (q (w 0x20dc29d404785ea 0xbd402d87b880d7 0x21b422e885b05de 0x21cc41b801900d6) (w 0x1e402381490046 0x20dc036817a80b7 0x8c03c827710e6 0x11c0a4801900b6)))))) (q (q (q (q (q (w 0x10c4191402380f2 0x1b43e3404789b6 0x8c42988a504ee 0x1bbc04340198032) (w 0x16e13880e68047 0x4ac28a8ae9010d 0x1dc096806f050e 0x19e437a86ad0d6e)) (q (w 0x26c36386c30d0a 0xbbc17a8141028e 0x10b40c4811100d7 0x16c22781550132) (w 0x78a037c01900f2 0xa1c062832b0602 0xd440258a8d00d6 0x3bc4a88147048e))) (q (q (w 0x1bc0cb844f10d6 0x64216804300b6 0x20dc07c406b80f2 0xaca037c0790066) (w 0x1bc0aa80778132 0x1be03c805b00d6 0x1b9a043c27110e5 0x2df404e80f1039a)) (q (w 0xa8c0608283007e 0x8401380290c1e 0x26c08d87b9005e 0x18442648141028e) (w 0x8603c803310f6 0x17ac205804905a9 0x21461180f1013a 0xb9c1a2803f0126)))) (q (q (q (w 0x9e04485f90992 0xa6c0eb86b50045 0x5ec1b9802710de 0x306c3ac802101b2) (w 0x1e4019887b0c22 0x1e404382f7029e 0x8e00480748043 0x8c01988370041)) (q (w 0x6403c806b00de 0xf9426281e68043 0x168c2e382f507d2 0x9e50b86f504ee) (w 0x8400c805b13f6 0x552014c42d00f2 0x9a014c029089e 0x1e402d89fb008e))) (q (q (w 0x9c1258836804f 0x8400c80790052 0x113c028886a804f 0x1e42168043031e) (w 0x1b6c12780b68053 0x1b418f82f505de 0xbdc0a784c904ee 0x180401480870046)) (q (w 0x65a014c0790a0a 0x8401380290496 0xd0c528402180f2 0x1ea013c0ef009e) (w 0xa62d781c1061a 0x504096830f0299 0xd5a001c0010006 0xbe02a8bf70b5a))))) (q (q (q (q (w 0x19e40008c4b0005 0xe07382ef0d8e 0x13c4d281190a95 0x4ac2e982870cee) (w 0x1b1c33a86a90006 0xe17a82ef01ce 0x1ad436386f5005d 0x10b4001402f8d7e)) (q (w 0x13c417a82e0808f 0x1edc1878a2f01fa 0x14fc0238153089a 0x2942023c42d01ce) (w 0x2bf40278143009a 0x39c17782f5005e 0x14a2024c515085a 0xa84374860f11d2))) (q (q (w 0x12407585150d12 0x8421680e7008e 0x1bc438c40478032 0x151c1e4861b09e6) (w 0x19144a585cb0c16 0x16bc121830d0c82 0x9c17a802e8093 0xe17780030a2a)) (q (w 0x39c024804701de 0x11e00c8021085a 0x1e4144845d10b5 0xa026c07905be) (w 0x13400380ef0092 0x8403c8047010e 0x114c41b40038032 0x11e03c824b1076)))) (q (q (q (w 0x3a2024c453025d 0x168c52585c70752 0x1b1c384804d84ee 0x3bc60a82ef05ea) (w 0x1e4014805b0092 0x9c1958676809f 0x9e0ca85151986 0xbbc17a86c7009e)) (q (w 0x16c01480470092 0x28c418f404980f2 0x1cc13a813f03ca 0xbbc3638709009a) (w 0x1e4014805b05ea 0x1174191885a809f 0x11c02d804f01ba 0x12603c80490512))) (q (q (w 0x2b8c1d682770119 0x6543f588450656 0x132024c0470092 0x30543638709004e) (w 0x12407782ef05ea 0xc0ec802900b6 0x6401080470c02 0x114c444400380f2)) (q (w 0x239c43d40278086 0x8c144803304ce 0x840018079004e 0xc45281708007) (w 0x229401c87c68043 0x221c2298332804f 0x9a010c0030042 0x840ba87c709ba)))))))) (q (q (q (q (q (q (w 0x6603c80190006 0x64013c45d110d 0xc01088b10012 0x1e62001c2f900f2) (w 0x21aa00cc7a90086 0x4941ac40218012 0x13942028921086a 0x2b0c09440298712)) (q (w 0x1c17c835c8073 0x1260018160808f 0x1ddc0e280330195 0x4cc03c80030092) (w 0xc3bb800300f2 0xe0018079008e 0x11e001846b0471 0x11e023845b0005))) (q (q (w 0x1260e880630ab1 0x1da026c4650005 0xc241ce404f80b6 0x11c004886b10f6) (w 0x342028c079009a 0x18740274063809a 0x4ec0bf805100c6 0x1e402680470006)) (q (w 0xc6a001c00308b6 0xf406b82c10392 0x11e2ff82950822 0x2294429809901e9) (w 0xc0ba84650f0a 0x5240a587c6809b 0x1e14026842d0036 0x9c0018465114a)))) (q (q (q (w 0x13600180ac804f 0x292c1f4825105d1 0x9dc6648bbf13f6 0x147400d81490b46) (w 0x13e001844f009a 0x6d429882d50139 0x45401f8bad055e 0xc1a2828d0992)) (q (w 0x78433085c2807f 0x9b412485a70a26 0x248c05380518db6 0xd1401f879905f6) (w 0xb7418288ff07c6 0x184441b8277063e 0x524019887b0bf2 0x1ddc026804f0036))) (q (q (w 0x21c23280270066 0x21b201fc003089e 0xcc227803f08ba 0x9e2318057004e) (w 0x1dda01fc0030175 0x1de2027c00302fa 0x5fc16587870226 0xc027804301ce)) (q (w 0x18e001808080af 0xecc09a81370e89 0x15c0cc80630082 0x13c013828d0bfe) (w 0x15e027844d0006 0x9dc08a84d303c1 0x1874373808f037a 0x9c020828d009a))))) (q (q (q (q (w 0xc2c3b3406b8006 0xc7c03882f30d3e 0x1340bf827705fa 0x46c142877f004e) (w 0x307c032878700d6 0x9c00d84650efa 0x15c21680a10006 0x1c410d405788ba)) (q (w 0x21c463e8b6505fa 0x1174227886d106e 0xc073801b004e 0x21b404587b880cb) (w 0x1940cb845d089e 0x196073804d004e 0xe650380390f7d 0x1b6c08d8bab00c1))) (q (q (w 0x7840de82490dce 0xc14157818d017e 0xe413b831f05e6 0x6c20b82fd0e1e) (w 0x19402b804d051a 0xe60018115004e 0x4a4030834500a1 0xc7c3c9879f05e6)) (q (w 0xbf4387827705fe 0xc013804d0036 0x5403280570072 0x6f452640158006) (w 0x562318014804f 0xaa201cc3d50239 0xc15640518006 0x19600182aa80af)))) (q (q (q (w 0xac2035c003055d 0xc08a406d8006 0x1c600180fe80df 0x45a039c0030209) (w 0xc14640778006 0x1ee00181a080f3 0xf62040c00307ad 0xc1fd40858006)) (q (w 0x2260018412810f 0x108a01ac0030069 0xc079408b8006 0x23e0018ab6811b) (w 0x94a049c00301f5 0xc215409b8006 0x29e001843e8147 0xc92054c0030881))) (q (q (w 0xc22240ad8006 0x2ee0018454816f 0x129a060c00301c5 0xc1dc40c58006) (w 0x32e00184ac818f 0x832068c0030965 0xc25d40d38006 0x376001810a81af)) (q (w 0x6a071c00304dd 0xc1a5401b8006 0x3ae001810281d3 0xfda077c0030395) (w 0xc05c40f38006 0x1600180048173 0xb3207dc0030595 0xc08440fd8006)))))) (q (q (q (q (q (w 0x40e001810e81ff 0x3d2080c0030201 0xc0cf40f58006 0x42600181aa820b) (w 0x6a2085c003030d 0xc15c410f8006 0x39600180e48223 0x68a089c0030591)) (q (w 0xc1b441158006 0x466001828e822f 0x432057c003015d 0xc0c2410d8006) (w 0x4960018364823b 0x18201dc0030075 0xc04a40618006 0xe0018016812b))) (q (q (w 0xa7a00bc6a11159 0x219a093c1070072 0x60c44240218042 0x21dc004887a8257) (w 0x1de4103812a825b 0x1e0c0048786825f 0x222400488848263 0x292c12881f08267)) (q (w 0x14744fd8cc90b8e 0x4de2d1804d04ee 0x540268a6b0041 0x2704047413f88b2) (w 0x1efa047c4e3033a 0x9dc00d894b026e 0x2f43e44137809a 0x134216819701ce)))) (q (q (q (w 0x6920a1c0150012 0x1d8c5e681770076 0x78413c84c3037a 0x1e417d822b0032) (w 0x2418f8305085a 0xee0268277002a 0x4ac01d82030f91 0xc1400181310286)) (q (w 0x240ba8197063e 0x10b407385ff002a 0x4dc0268277027e 0x3ec05b80e48077) (w 0x10b407380bc816f 0x1e0c026884f027e 0xec09b88af016e 0x4dc00a81330f8a))) (q (q (w 0x187c07840e58076 0x1844072865f0812 0x4dc01d88ad115e 0xc54f87788077) (w 0x8440ea83050b16 0x17fc0bf8277063e 0xbcc17e842d01ce 0xe026813f13f6)) (q (w 0xd2420184a50015 0x2114005c01f0cee 0x6c28e883b10fe 0x2ca4599401f809a) (w 0x1ec00f8b9d069a 0x1ab4372800315c2 0xbcc4fd86c30d8e 0x10b4073851d05fa))))) (q (q (q (w 0x1d9a001c04d027e 0x13413b894b08ae 0x147400540038006 0x9dc12a81c71586) (w 0x1ab435b86e500f6 0x27ec57086c30d8e 0x147400182fd05e6 0x13409f842d01ce)) (q (w 0x3fc17f80188007 0x10b400180fb018e 0xbcc5d9831e8017 0xbf43e48203159e) (w 0x4fc0cb800b0262 0x24026842d01ce 0xe01d8003002a 0x2e00189870099))) (q (q (w 0x1f1405e80b70f05 0x10b407380150266 0x2c457884f027e 0x1164229804d0006) (w 0x218c04c80208007 0x13c0bf801507aa 0x13a005c0030142 0x8200fc00314a6)) (q (w 0x54005801f04fe 0xc02780a109ba 0x7e06c80648017 0x1374005827f0569) (w 0xc02780150142 0x17 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1876183),(2,81922609545244),(3,8120885333),(4,17114497145),(5,125909114019864),(8,1148519071593185320),(9,117112150016204),(10,1876181),(11,138546787582048),(12,702630819223224348),(13,1892581),(14,14631420108),(15,12349489173),(16,136353669955668),(17,1139528367697019001),(18,1677901829),(19,1107986675348791335),(20,12027849149292504342553),(22,8523224494210546327592),(23,21103644623548796507882985282737602566),(25,139102516093015),(26,12349153413),(28,136903559970901),(30,118209849376915),(31,207993875388771693789031055366),(32,860271100101074968),(33,17114521721),(34,314474553411792001818159595586),(35,628938526508886432706813124648),(36,74357498236005664347447336),(38,1876008),(39,125908443381784),(40,12349489316),(41,10268893316),(42,272378848977474111987511558184),(43,101167016476820),(44,1135023664799686749),(45,8322490475),(47,13825794191),(48,37782842964550242351177753),(49,1745049),(50,12349489300),(51,2040039),(53,11946721428),(54,12349374612),(55,14295474325),(56,10268876947),(57,14295408787),(58,1144053407936053374),(59,14295408773),(60,179),(62,9195020328),(63,9408911461311812714686),(64,1507492),(65,1026890540740435993),(66,2039972),(67,12349317253),(68,17181909224),(69,15235219620),(70,16845832340),(71,314474250590041282851404873759),(73,25389877308237277976117252),(74,37782843009597785174777881),(75,515044717463179285298995593348),(77,1026874047126118425),(78,9798992004),(79,5476443726140886604736308961148934),(80,123159664394264),(81,117110337847453),(83,16711663751),(84,125356741525544),(85,3221610527),(86,12349489285),(87,1417256),(90,12483674284),(92,1135024214086041724),(93,140754468642973),(94,32040113270980227744653337),(95,139649050722388),(96,1139548706783461526),(97,1139536064412590180),(98,140198873866390),(99,1507476),(101,12349317267),(103,136903559741526),(104,1253524),(105,17114833145),(106,2535563673064448459986588752035846),(107,14295695507),(110,140204712935634),(112,8228180198765087563912),(113,117107988676632),(115,876630),(116,118209849376918),(117,14295531673),(119,16912449560),(120,17114325164),(121,120960574963845),(122,8321744921),(123,1116958684795863127),(124,7895778478980990681154),(125,1515673),(126,2039993),(127,10537345173),(128,10537312390),(129,14295441557),(130,12349284499),(131,138552828133500),(132,137451705688218),(133,15503401095),(134,1148554805251293224),(135,11074052136),(136,140200081981590),(137,1515560),(138,11611185192),(139,101165338501160),(140,10268680276),(142,14429511720),(144,684616969463013400),(146,117108257103912),(147,963886876812312661),(148,4686036002956676620354),(149,1117015861346697302),(150,1117010369560166486),(151,1117015861346697240),(152,1117009266022006808),(156,963853893275656326),(158,2515281263461055152098503842873372),(164,1035945570361876582),(171,9076653869361316356136),(175,69825901322327),(177,139103053717710),(178,9371905325442637176919),(183,684615321202122776),(189,69277353426974),(191,548888),(192,68726255288356),(193,1008875593884500054),(210,14429642884),(214,1008874494372872279),(215,1008922871139590228),(216,8560118003803140194344),(217,224858517356590),(220,1026915284114505769),(223,8264843990133075779605),(225,1121519460839850071),(227,10847144908894574551076),(230,11208286248),(231,15503515688),(244,69825498636367),(246,1459212463857246217),(249,6789194543930004275240),(250,53332153114644),(257,262468980437421397846769524761),(259,123155570753623),(260,123153825923113),(266,1819524075560099884),(270,38085258954455229361668140),(274,69825901404205),(278,2555893127110192564335306216906782),(290,69825296998447),(293,68177841807427),(294,8265096177968984260674),(296,901165),(299,84122774044758),(306,37782842955543043096436761),(312,68177841971287),(318,309516143092677385392109256748),(320,5839167517),(325,81919790981202),(328,32039855012066195602448388),(338,22541666254853),(339,116558702551124),(346,136903425425432),(347,1008876143640313943),(350,123155772317792),(359,12416393256),(360,16711622696),(365,16712015912),(369,119989097627480888392753170),(373,85772108537880),(384,6913040431),(393,15638257704),(400,139654687866964),(403,139096341798942),(413,1459212463857246212),(415,990909030104408212),(428,1468229558850871302),(431,69827377799260),(437,47834259382294),(454,1819512526862622749),(469,314474552821487180410968883246),(490,8322211925),(495,507949),(501,216195324652494855),(536,51682885181459),(537,1139547061006106844),(563,1144032512986611838),(600,1148545463832068271),(608,116556286443604),(636,119995037722292292319158297),(641,123160269340877),(653,15436906723),(718,130307430383788),(774,68726725288027),(812,572025877991768095),(823,1769950938648330244),(824,1787965337157812228),(827,1823994134176776196),(829,1842008532686258180),(838,3318031),(859,3252519),(865,1783483730447679532),(867,1819512527466643500),(868,1842030525603495980),(875,136349911851128),(877,38085074311363110877102110),(889,69827176529967),(894,14610298737421724516418),(903,876585),(921,1117010915222388856),(934,7248404528),(966,16710893598),(993,136345281011742),(1016,14942159953224739758086),(1038,1116976830361927800),(1060,828732157337518167),(1117,69827377741886),(1123,68725987065933),(1133,10268639328),(1152,9224480048822248685746),(1158,1564720),(1161,10268639318),(1189,8523218975),(1200,47833453633555),(1211,69827377856604),(1214,22541666271249),(1216,507945),(1217,47830836387848),(1251,55529900974121),(1252,139648446742653),(1254,117658214178902),(1255,117656267702313),(1259,9999425558),(1260,8523161631),(1264,32946955232168386186657838),(1267,1126035161941188755),(1276,56631627538511),(1277,8523210793),(1278,572016533216993321),(1282,69827176489054),(1283,69824827088921),(1286,117657945956485),(1290,314473646016437503046470615084),(1313,60480052568102),(1321,69827377684511),(1331,2150190453584585897409895756611588),(1333,116556756058153),(1340,15053020599039849799746),(1383,14647097636780345909273),(1386,16913301571),(1388,7181475876),(1393,59380540940324),(1397,1459212464192790532),(1399,55531578957860),(1402,8523702366),(1412,454889953395154949),(1432,68726255386672),(1433,68725987065941),(1451,7248584771),(1459,68726859538480),(1469,13503584176538181550119),(1472,990912328840544404),(1480,68726389776452),(1482,68725987041367),(1494,1139548160517644445),(1527,1040435979876712614),(1556,15906668685),(1562,2576128491667288936085707345477676),(1564,6510329933),(1581,69827176529999),(1582,47830836387860),(1589,423386199231815705),(1598,69827377815614),(1600,47831507476487),(1622,97318457409577),(1629,32040297616812779986280454),(1636,8523726907),(1641,7248412713),(1650,6789203551128319410278),(1667,1783483730783207455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753176 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1b5a01dc9d90099 0x4c41ea80d101fe 0x13c00a8021000e 0x2c234803b0006) (w 0x41c01181268017 0x299c1f58670809f 0x2ac17982fd0d86 0x228462e80ed01be)) (q (w 0x13c003884f1136 0x9dc01d8021025a 0x2c001801b002a 0x101c06a401b809a) (w 0x21740d78c8118d6 0x48c4198863009a 0xc083800b10b6 0x6c01d886b01a6))) (q (q (w 0xee00d8469002a 0x39c41b80bd019d 0xc01d804d0016 0x7c62e403b8036) (w 0xec00d80fd00f2 0xc3dc400b8016 0x2c3db40038016 0x7c0fa4015802a)) (q (w 0x2c3e1401b80f2 0x1e3200fc003002a 0x7c07e801b0016 0x272001c003002a) (w 0x272005c0d7015a 0x15a00ac07300ee 0x27200fc077021e 0x44c08e801f01ae)))) (q (q (q (w 0x20cc126403b80f2 0x21b2026c0e7089e 0x13441b807381f2 0x116c090404d81ce) (w 0x914113808e80f7 0x23e59980f51296 0x3d43de849b06bd 0x1ec001808f09c6)) (q (w 0x1de203dc04d01ce 0x21c04e408f88b6 0x21e08e81130196 0xf7c28a82f1005d) (w 0x73c182887f0602 0x46c02580e90582 0x1e6c0df8141028e 0x17fc03c8113010e))) (q (q (w 0xc09d887d01ce 0x13403d808f0412 0x20dc4398072805f 0x43c036402f805e) (w 0x35c04e80770097 0x1ce04d8776809b 0x42c09281050139 0x1de00182cf1116)) (q (w 0x13203dca0701e9 0x1bf2026c113039a 0x30e41ea813d05c6 0xbc44fd86c2810f) (w 0x23e45084f905f6 0x130428584911429 0xbf407e801b1066 0x180401784db118e))))) (q (q (q (q (w 0x5bc3c1401b8c0e 0x224406188928133 0xb40a440ab8006 0x10b445680b79092) (w 0x136c42440bd8226 0xb444d40c38226 0x44c05e80330186 0x262016c02f09b6)) (q (w 0x57c01440bd80c6 0x7a433780870dde 0x214c6408b090862 0x9dc57a842d0156) (w 0x23c3d2402989b6 0x2f401480330176 0xbc31b8667005a 0x10b408980b68053))) (q (q (w 0xf54014886714d6 0x2122014c02f09b6 0x136c3bd80770152 0x1834022402d8006) (w 0x181c26d804598b6 0xb403bc58502fe 0x20a016c029005e 0x2b5402240878006)) (q (w 0x1614303861d09b6 0xb404380458006 0x1dea016c029005e 0x1dc043c0030232) (w 0x223404a4077882e 0x1dc0228003107e 0xb6014802f005a 0xc448800710bd)))) (q (q (q (w 0xbc014802d008a 0x2122016c4630053 0x10b401c84c101fa 0xa4300802f09b6) (w 0xa4016801b005a 0x6b40e188848037 0xada014c01b005e 0xd62016c02f0036)) (q (w 0x47c203896106d6 0x9c63e402f9902 0x21fc2d180291486 0x3f403c887d00ce) (w 0x6c01688850be6 0x1dec230801b8006 0x73c48040278006 0x104409a803d0182))) (q (q (w 0x47405780ad013a 0xc03c85ff0226 0xb6229801a8053 0xa9201ec0470139) (w 0x1bdc0178671007e 0x320436486c31976 0x1e4053800a805f 0x11ac3bb400b81fa)) (q (w 0x15201fc01b08a6 0x145418082251992 0x275c03240458b46 0x15616180478236) (w 0x11443885fd039e 0xb4439886f007e 0x273c001811300f2 0x27844fe402d805a)))))) (q (q (q (q (q (w 0x1144fc815f1992 0x2ac138824b0602 0xb421685a30c02 0x11619380ee807f) (w 0x274085807b0131 0xb0c03280ad0192 0x1e43008113039e 0x10b401f81490bfa)) (q (w 0x2bac4e3403f805a 0x19c433d86c30dd6 0x334c2e1863d0862 0x27ec138824b000e) (w 0x1146408b0905ba 0x2ac13b894b063e 0xfc300802d085a 0x30d4218867680ef))) (q (q (w 0x1dc2c48587042a 0xb740228b091902 0x27ec13b831f1296 0x10b405582710496) (w 0xfe01f8601005a 0xb4003802710bd 0xc01680830006 0x4015809e804f)) (q (w 0x17241f8833b03da 0x1c2c34688bb063a 0x6cc36383ab0dd6 0x14140c08ad915de) (w 0xbf4179801b000e 0x161430386f314a6 0x202000c02d007e 0x2d5c62d8001031a)))) (q (q (q (w 0x44c013858512ee 0x1aa000c03f0c0e 0x3ec3ba876500de 0x1adc0e3818d0102) (w 0x1c3c09486c3005e 0xbfc17989fb15aa 0x1e4000827705fa 0xfc30e802d000e)) (q (w 0x117400d40018006 0xb400083d510ce 0x181c2778a04804f 0x43e28027005a) (w 0x9c32c802c8057 0x44c0e782bf060a 0xac44d85fd00f2 0x276400087c50002))) (q (q (w 0x6a000c0010f8a 0x1e1a000c00108d2 0x6e00087770086 0x312013c3a50521) (w 0x13400f887b04ae 0x408980790076 0x84014804e8057 0x4077801b0056)) (q (w 0x10b401980228057 0x8e00080ef0056 0xae03c810300c9 0x116c096402d8226) (w 0x400d802d005f 0x27404689e6805b 0xafc0e680e3007f 0x7c02087870bf2))))) (q (q (q (q (w 0xac00080790226 0x1c010402b8226 0x146c011802d0056 0xb600080030a7e) (w 0x1342fc80f1057d 0x44c03c887b015e 0x73405c40438002 0x44c03c82c3018e)) (q (w 0x11c00088b10bf2 0xec01680430066 0x55a01dc0790226 0x17e408980790632) (w 0x5600a803e8087 0x2fc02b806f1391 0x420b811300f2 0x562fc8014807f))) (q (q (w 0x17e400a81cd00a9 0x146c00f803b007e 0xb408980790a7e 0x119c01e402d8006) (w 0x408e81010226 0xbfc00c81010096 0x21ec08e80291162 0xb40108009000e)) (q (w 0x20200cc0010226 0x73415f80f1022a 0x44c03c801f002a 0x1ccc00840158bf2) (w 0x22bc0898115021e 0x40403640118002 0x47400886d7003f 0x4b401488ad0226)))) (q (q (q (w 0x146c00c88af002a 0x4600180010a7e 0x45404e807100d9 0x20740628111039a) (w 0x45c00088af0226 0xa600c87830226 0xb0c08a81cd003d 0x17e408980790222)) (q (w 0xf54179827c805b 0x7cc06c8261083a 0x3c4111811500da 0x1e40e6807d057e) (w 0xffc2fc884f0226 0x22bc00a80210022 0x400c853f0a36 0x42405a403b8006))) (q (q (w 0x234066811501e2 0xec09c809d003e 0x4ec2168043005a 0xa400c8113115e) (w 0xf5436b80010022 0x6445780150042 0x4008853f0a36 0xa043d240298006)) (q (w 0xa4006810f003e 0x22bc00a80210226 0x4429f851b0032 0x22006c0030002) (w 0x428d889f0056 0x45c02940118006 0x33945f780410033 0x1e40118011039e))))))) (q (q (q (q (q (q (w 0x22008c0010226 0x428d889f002a 0xd40d8401f8006 0x8e0e78113021e) (w 0x50408780d900d9 0x46c089887b08ce 0x36403540298002 0xa40038141017e)) (q (w 0x1e40e78ce50236 0x34008801f0226 0x45402840118002 0x73c5f7801101e2) (w 0x44c03c800d003e 0x6608980188023 0x33940d283130045 0x44c03c889b039e))) (q (q (w 0xc4c024401f8002 0x17e4036808b0272 0x3c408a8019003e 0x73c6728bef115e) (w 0x4408980791136 0xc84006c001001a 0x32c08640118002 0x6600682d1010a)) (q (w 0x34c00a8869054e 0x34033851b0022 0x199404440118006 0x3422c82db00ea) (w 0x273401c40158002 0x105c00a801908b2 0x7e00680110a0a 0xffc03c828b00c9)))) (q (q (q (w 0x164168801f0047 0x141400a80d30032 0x460088417001a 0x4444484690019) (w 0x11a415e40158002 0x5406980170032 0x36008800d0c02 0x317401284310125)) (q (w 0x34640812309ba 0x28a008c15d01ea 0xe3418f401580f2 0x36c3f882e31a0e) (w 0x1e9c07a82fb18ba 0x34640824b00b6 0x842368774802f 0x3ac3c340198002))) (q (q (w 0x7e000886b017e 0x9608180fb00c9 0xa603c80330036 0x2cc43068031004d) (w 0x27e42c28b9115c6 0x18c387877b0036 0xc13b802901de 0xa4077401b801a)) (q (w 0x1d34127821c804f 0xc7c2c282f30b86 0x6c013808705fa 0x413b8601025e) (w 0x943c1401b801a 0xbaa012c07901a6 0x18c3c180fd002a 0x7c00d802501de))))) (q (q (q (q (w 0x6c15a80208037 0x6422e801b8002 0x2540b240198036 0x404d88571152) (w 0x22ba00dc003001a 0x2fc444801b010a 0x60a00dc0010032 0x400680030136)) (q (w 0x440198016803f 0x7c0198ad5035a 0x21f2008c0030032 0x25403082fd045a) (w 0x9dc18f82dd0e1e 0xc000800d003e 0x7c0198ad50022 0x21b2008c0030032))) (q (q (w 0x34001809b089e 0x2e486800a802f 0x340088277115a 0x964c0800c803f) (w 0x146c06e83fd086d 0x2ca013c0030a7e 0xb1c10c805f195a 0xe441ca83f902b6)) (q (w 0x16740078a0d006e 0x30a411d81670372 0x1bc2648bad00d6 0x3e001800d00f2) (w 0x17c052805d058d 0xdb41bc80970962 0x4c5c080f306f6 0x4e2fc8079003a)))) (q (q (q (w 0x1ac219823b0169 0x10342da815905da 0xe54281833f00fe 0x34c03c81630026) (w 0x18442fc800f02f2 0xb1c0e98cac8027 0x25c0588a0d0122 0xfd403f83dd01c2)) (q (w 0x17e403c83910b66 0x4a00ec00d02f2 0x260c034801d13ae 0x226c0128305001e) (w 0x48c4be8761004e 0x1844216813b09ba 0x7c06988850bf2 0x6400d8011002e))) (q (q (w 0x7c06987c5001a 0x29e2007c01b0022 0x941858b310366 0x3404d8b9504ee) (w 0x93c5b340138006 0xc7c16e82fd0db6 0x2284448884f0026 0x64007801104ee)) (q (w 0x2c0018001001a 0xaf2005c00d04ee 0x2c44280fd002a 0x2e22e800f0022) (w 0x2c43580d30041 0x14032400f8002 0xc1403c80fd014e 0x3c43482ff063e)))))) (q (q (q (q (w 0x34005802104ee 0x26c09540058002 0x2e00680030002 0xba007c4170009) (w 0x3c00088af000e 0x1d345bd4011800a 0x162412881e115c6 0x2b3c10187350322)) (q (w 0x14006800104ee 0x22a413b831f02f6 0x444a800710ae 0x4c40028003001a) (w 0x400788af0022 0x2c48987828003 0x1e00780010012 0xf5424d800901ed))) (q (q (w 0x2214003800f000a 0x1e00780010012 0x141446d400b88a6 0x3413280048023) (w 0x443c187c50027 0x24093884f1142 0x40058005001e 0x1e22c8001800e)) (q (w 0x180448982d30045 0x400380390936 0x18044898207000a 0xc03940098002) (w 0x3f40114003801a 0x400380390936 0xe0038003000a 0x20ec05080130f75)))) (q (w 0xe400480031102 0xe0028001000e 0x184690001 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  intro h16 h27 h28 h30 h32 h36 h44 h52 h56 h58 h59 h64 h79 h91 h100 h108 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2753176 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4017,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1046 21),(R u57 Z2070 57),Z3052⟩,⟨⟨(R u100 Z180 100),Z4135,(R u100 Z180 100),(R u100 Z180 100)⟩,(R (R Z1232 u96 96) u120 120),(R u37 Z2291 37),Z3352⟩,⟨Z491,(R u30 Z1517 30),Z2425,Z3668⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1867 100),(R u101 (R u85 Z2746 85) 101),Z3935⟩⟩,⟨⟨⟨Z35,Z4040,Z35,Z35⟩,(R u85 (R Z1075 u69 69) 85),(R (R Z2142 u58 58) u170 170),(R u30 Z3167 30)⟩,⟨⟨Z333,Z4156,Z333,Z333⟩,(R u30 Z1305 30),Z2344,Z3430⟩,⟨Z517,Z1659,Z2548,Z3757⟩,⟨Z908,(R u101 (R Z1904 u69 69) 101),Z2806,Z3955⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4088,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1129,(R u108 Z2201 108),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z417 1),(R u91 Z1390 91),Z2369,Z3519⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R u100 Z1750 100),Z2606,Z3868⟩,⟨Z943,Z1958,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4117,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,(R u108 Z2262 108),Z3296⟩,⟨Z466,(R u30 (R u21 Z1455 21) 30),Z2391,Z3632⟩,⟨Z678,(R u100 Z1799 100),(R u100 Z2676 100),Z3915⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2009,(R u121 Z2939 121),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4024,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1053 21),(R u121 Z2093 121),(R u57 Z3111 57)⟩,⟨⟨(R u100 Z186 100),Z4140,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u57 Z1254 57),(R u101 Z2320 101),Z3378⟩,⟨Z497,(R u32 Z1557 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3694⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1879 37),(R u56 Z2766 56),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4044,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1080 21),(R u108 Z2156 108),Z3186⟩,⟨⟨Z363,Z4160,Z363,Z363⟩,(R (R Z1336 u94 94) u122 122),Z2348,Z3488⟩,⟨Z530,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3774⟩,⟨Z923,(R u37 Z1908 37),(R u56 Z2814 56),Z3960⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4092,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1140 21),Z2214,Z3245⟩,⟨(R u65 Z434 65),(R u91 Z1422 91),Z2374,Z3525⟩,⟨(R u108 Z595 108),(R u100 Z1754 100),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3895⟩,⟨(R u91 Z967 91),(R u37 Z1969 37),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),(R Z3980 u79 79)⟩⟩,⟨⟨⟨Z141,Z4122,Z141,Z141⟩,(R u32 Z1190 32),(R u108 (R u100 Z2266 100) 108),(R (R Z3316 u96 96) u120 120)⟩,⟨Z472,(R u85 Z1490 85),Z2398,Z3639⟩,⟨(R Z723 u94 94),Z1810,(R u100 Z2683 100),Z3920⟩,⟨Z1017,(R u56 Z2025 56),(R u121 Z2943 121),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4028,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1061 85),(R u121 Z2106 121),(R u121 Z3132 121)⟩,⟨⟨Z285,Z4145,Z285,Z285⟩,(R u121 Z1271 121),Z2332,Z3415⟩,⟨Z502,Z1569,Z2485,Z3746⟩,⟨Z896,(R u101 Z1889 101),Z2771,Z3944⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4049,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u30 (R u21 Z1085 21) 30),Z2185,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z401,Z4167,Z401,Z401⟩,(R (R Z1340 u94 94) u122 122),Z2354,Z3495⟩,⟨(R u91 Z546 91),(R u101 (R u65 Z1704 65) 101),Z2580,Z3817⟩,⟨Z927,(R Z1931 u166 166),Z2832,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4098,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1156 85),(R u108 Z2253 108),Z3258⟩,⟨(R u65 Z447 65),(R u91 Z1429 91),Z2382,Z3598⟩,⟨(R Z643 u5 5),Z1765,Z2636,Z3900⟩,⟨Z972,(R u37 Z1973 37),(R u57 Z2926 57),Z3984⟩⟩,⟨⟨⟨Z155,Z4126,Z155,Z155⟩,(R u56 Z1195 56),(R u108 Z2272 108),Z3321⟩,⟨Z477,(R u32 (R u30 Z1503 30) 32),Z2402,Z3645⟩,⟨(R (R Z749 u16 16) u143 143),(R u108 (R u100 Z1849 100) 108),Z2700,Z3926⟩,⟨Z1029,(R Z2033 u36 36),(R u121 Z3027 121),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4033,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1066 85),Z2135,(R u121 Z3144 121)⟩,⟨⟨Z300,Z4149,Z300,Z300⟩,Z1288,Z2340,Z3424⟩,⟨Z507,(R u91 Z1597 91),(R u121 Z2516 121),Z3753⟩,⟨Z901,(R u101 Z1895 101),Z2798,Z3951⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4084,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1108 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3226⟩,⟨Z406,(R u91 Z1381 91),Z2361,Z3503⟩,⟨(R Z560 u79 79),(R Z1733 u36 36),(R Z2591 u122 122),Z3824⟩,⟨Z932,(R u101 Z1937 101),(R Z2856 u120 120),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4102,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1167 85),(R u108 (R u100 Z2257 100) 108),Z3262⟩,⟨Z459,(R Z1446 u96 96),Z2387,Z3608⟩,⟨(R (R Z666 u69 69) u79 79),(R Z1788 u36 36),Z2644,Z3908⟩,⟨Z989,(R u101 Z1996 101),(R u121 Z2935 121),Z3992⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4131,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u56 Z1201 56),(R u37 Z2284 37),Z3326⟩,⟨Z481,(R u32 (R u30 Z1513 30) 32),Z2411,Z3661⟩,⟨(R (R Z826 u79 79) u96 96),(R u108 (R u100 Z1855 100) 108),(R u37 (R u21 Z2720 21) 37),Z3931⟩,⟨Z1039,(R u100 Z2050 100),(R u121 (R u91 Z3038 91) 121),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4020,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1048 21),(R u57 Z2074 57),(R Z3100 u122 122)⟩,⟨⟨Z181,Z4136,Z181,Z181⟩,Z1235,(R Z2299 u173 173),Z3353⟩,⟨Z492,(R u30 Z1525 30),(R Z2430 u79 79),Z3670⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1873 37),Z2753,Z3937⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4041,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1076,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u30 Z3168 30)⟩,⟨⟨Z336,Z4157,Z336,Z336⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2345,Z3446⟩,⟨Z519,(R u37 (R u1 Z1666 1) 37),Z2551,Z3765⟩,⟨Z920,Z1905,(R u56 Z2811 56),Z3956⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4089,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1130 21),(R u108 Z2203 108),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z420 1),(R u91 Z1391 91),Z2371,Z3521⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u100 Z1751 100),Z2610,Z3870⟩,⟨Z946,(R u37 Z1959 37),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4118,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1187 32),(R u108 (R u100 Z2263 100) 108),Z3302⟩,⟨Z469,(R u30 (R u21 Z1456 21) 30),Z2392,Z3633⟩,⟨Z689,(R u100 Z1800 100),Z2677,Z3917⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2011,(R u121 Z2940 121),Z3999⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4025,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1057 21),(R u121 Z2096 121),(R u57 Z3117 57)⟩,⟨⟨(R u100 Z187 100),Z4141,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1256 u27 27),Z2325,Z3385⟩,⟨Z498,(R u32 Z1561 32),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3696⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1880 37),(R u56 Z2767 56),Z3941⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4045,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u30 (R u21 Z1081 21) 30),(R Z2168 u122 122),Z3198⟩,⟨⟨(R (R Z374 u16 16) u136 136),Z4161,(R (R Z374 u16 16) u136 136),(R (R Z374 u16 16) u136 136)⟩,(R (R Z1337 u94 94) u122 122),Z2351,Z3489⟩,⟨(R Z533 u27 27),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3810⟩,⟨Z924,(R u37 Z1910 37),(R u56 Z2815 56),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4093,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1141 21),Z2222,Z3246⟩,⟨(R u65 Z441 65),(R u91 Z1423 91),Z2375,Z3557⟩,⟨Z612,Z1757,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3897 u79 79)⟩,⟨Z969,(R u37 Z1970 37),(R u57 Z2923 57),Z3981⟩⟩,⟨⟨⟨Z146,Z4123,Z146,Z146⟩,(R u56 (R u32 Z1191 32) 56),(R u108 (R u100 Z2267 100) 108),Z3317⟩,⟨Z473,(R u85 Z1493 85),Z2399,Z3641⟩,⟨(R (R Z745 u16 16) u143 143),Z1811,(R u100 Z2687 100),Z3921⟩,⟨Z1020,Z2026,(R u121 Z2944 121),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4029,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1062 85),(R u121 Z2109 121),(R u121 Z3137 121)⟩,⟨⟨Z287,Z4146,Z287,Z287⟩,(R u121 (R u91 Z1274 91) 121),Z2333,Z3417⟩,⟨Z503,Z1573,Z2488,Z3747⟩,⟨Z897,(R u101 Z1890 101),Z2778,Z3947⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4081,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1103 85),Z2188,(R (R Z3209 u94 94) u122 122)⟩,⟨Z402,(R u91 Z1372 91),Z2355,Z3496⟩,⟨(R u91 Z548 91),Z1712,Z2586,Z3820⟩,⟨Z928,(R u101 Z1933 101),Z2849,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4099,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1157 85),(R u108 (R u100 Z2254 100) 108),Z3259⟩,⟨(R u65 Z449 65),(R u91 Z1430 91),Z2383,Z3599⟩,⟨Z650,Z1782,Z2639,Z3901⟩,⟨(R u91 Z980 91),(R u101 Z1986 101),(R u57 Z2927 57),Z3989⟩⟩,⟨⟨⟨Z158,Z4127,Z158,Z158⟩,(R u56 (R u32 Z1197 32) 56),Z2276,Z3322⟩,⟨Z478,(R u32 (R u30 Z1504 30) 32),Z2404,Z3647⟩,⟨Z814,(R u108 (R u100 Z1852 100) 108),(R u37 (R u21 Z2710 21) 37),Z3927⟩,⟨Z1036,(R u100 Z2042 100),(R u121 (R u91 Z3029 91) 121),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4036,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1068 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3155⟩,⟨⟨Z308,Z4151,Z308,Z308⟩,(R u30 Z1293 30),Z2341,Z3425⟩,⟨Z512,(R (R Z1603 u79 79) u96 96),Z2537,Z3754⟩,⟨Z903,(R u101 Z1896 101),Z2799,Z3952⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4085,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1109 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3227⟩,⟨(R u1 Z408 1),(R u91 Z1384 91),Z2365,Z3505⟩,⟨Z565,(R Z1734 u36 36),(R Z2592 u122 122),Z3825⟩,⟨Z934,(R u101 Z1939 101),(R u56 Z2862 56),(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4114,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1168 85),(R u108 (R u100 Z2258 100) 108),Z3263⟩,⟨Z460,Z1447,Z2388,Z3610⟩,⟨(R (R Z670 u69 69) u79 79),(R u100 Z1796 100),Z2645,Z3909⟩,⟨Z990,(R u101 Z1998 101),(R u121 Z2936 121),Z3995⟩⟩,⟨⟨⟨Z175,Z4132,Z175,Z175⟩,(R u56 (R u32 Z1202 32) 56),(R u37 Z2285 37),Z3327⟩,⟨Z484,(R u32 (R u30 Z1514 30) 32),Z2414,Z3663⟩,⟨Z830,(R u108 (R u100 Z1858 100) 108),(R u101 (R u85 Z2736 85) 101),Z3932⟩,⟨Z1040,(R u100 Z2055 100),(R u121 Z3039 121),Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4021,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1050 21),(R u57 Z2076 57),Z3105⟩,⟨⟨(R u100 Z183 100),Z4138,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u57 Z1242 57),(R u101 Z2304 101),Z3357⟩,⟨Z495,Z1553,Z2435,Z3690⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1875 37),(R u56 Z2764 56),Z3938⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4042,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1077 21),(R u108 Z2147 108),(R u30 Z3178 30)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4158,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1322,Z2346,Z3447⟩,⟨Z521,(R u37 (R u1 Z1672 1) 37),Z2560,Z3769⟩,⟨Z921,(R u37 Z1906 37),(R u56 Z2812 56),Z3958⟩⟩,⟨⟨⟨Z87,Z4090,Z87,Z87⟩,(R u21 Z1131 21),(R u108 Z2204 108),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z421 1),(R u91 Z1392 91),Z2372,Z3522⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R u100 Z1752 100),Z2613,Z3871⟩,⟨(R Z957 u27 27),(R u37 Z1960 37),(R (R (R u56 Z2883 56) u64 64) u184 184),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4119,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1188,(R u108 (R u100 Z2264 100) 108),(R (R Z3314 u96 96) u120 120)⟩,⟨Z470,(R u21 Z1458 21),Z2394,Z3635⟩,⟨(R u30 Z690 30),(R u100 Z1801 100),(R u100 Z2681 100),Z3918⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u56 Z2019 56),(R u121 Z2941 121),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4026,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u121 Z2100 121),(R u57 Z3118 57)⟩,⟨⟨(R Z272 u5 5),Z4142,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u121 (R u91 Z1265 91) 121),Z2329,Z3388⟩,⟨Z499,(R u32 Z1562 32),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3742⟩,⟨Z883,(R u37 Z1885 37),(R u56 Z2768 56),Z3942⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4047,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1083 21),Z2170,(R Z3205 u122 122)⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z4165,(R (R Z377 u16 16) u136 136),(R (R Z377 u16 16) u136 136)⟩,(R Z1338 u122 122),Z2352,Z3491⟩,⟨(R Z538 u27 27),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3814⟩,⟨Z925,(R u37 Z1911 37),Z2823,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4094,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1142 21),(R u108 Z2250 108),Z3252⟩,⟨(R u65 Z443 65),(R u91 Z1424 91),Z2376,Z3559⟩,⟨Z618,Z1758,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3898⟩,⟨(R u91 Z970 91),(R u37 Z1971 37),(R u57 Z2924 57),Z3982⟩⟩,⟨⟨⟨Z149,Z4124,Z149,Z149⟩,(R u32 Z1193 32),(R u108 Z2268 108),Z3318⟩,⟨Z474,(R Z1496 u94 94),Z2400,Z3642⟩,⟨(R (R Z746 u16 16) u143 143),(R u108 (R u100 Z1846 100) 108),(R u100 Z2689 100),Z3922⟩,⟨Z1023,(R u56 Z2027 56),(R (R u121 Z2945 121) u122 122),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4031,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1064 85),Z2112,(R u121 Z3138 121)⟩,⟨⟨Z288,Z4147,Z288,Z288⟩,(R u121 (R u91 Z1277 91) 121),Z2335,Z3418⟩,⟨Z504,(R Z1579 u27 27),(R u57 Z2490 57),Z3749⟩,⟨Z898,(R u101 Z1891 101),Z2796,Z3948⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4082,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1105 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3210 u94 94) u122 122)⟩,⟨Z404,(R u91 Z1375 91),Z2358,Z3500⟩,⟨(R u91 Z554 91),Z1729,(R Z2588 u122 122),Z3821⟩,⟨Z929,(R u101 Z1934 101),Z2850,(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4100,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1159 85),(R u108 Z2255 108),Z3260⟩,⟨(R u65 Z450 65),Z1434,Z2385,Z3602⟩,⟨Z651,Z1785,Z2641,Z3905⟩,⟨(R u91 Z982 91),(R u101 Z1987 101),(R u57 Z2928 57),Z3990⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4128,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u32 Z1199 32),(R u37 Z2278 37),Z3323⟩,⟨Z479,(R u32 (R u30 Z1511 30) 32),Z2406,Z3649⟩,⟨Z816,(R u108 (R u100 Z1853 100) 108),(R u37 (R u21 Z2716 21) 37),Z3929⟩,⟨Z1037,(R u100 Z2044 100),(R u121 Z3036 121),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4037,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1069 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3158⟩,⟨⟨(R Z323 u5 5),Z4152,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u30 Z1294 30),Z2342,Z3427⟩,⟨Z513,(R u32 (R u30 Z1608 30) 32),Z2541,Z3755⟩,⟨Z904,(R u101 Z1898 101),(R Z2802 u120 120),Z3953⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4086,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1112 85),(R u108 Z2198 108),Z3231⟩,⟨(R u1 Z411 1),(R u91 Z1388 91),Z2367,Z3506⟩,⟨Z567,(R Z1735 u36 36),(R Z2593 u122 122),Z3854⟩,⟨Z936,(R u101 Z1941 101),(R u56 Z2863 56),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4115,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1170 85),(R u108 (R u100 Z2260 100) 108),Z3291⟩,⟨Z462,(R u30 (R u21 Z1449 21) 30),Z2389,Z3612⟩,⟨Z671,(R u100 Z1797 100),Z2646,Z3910⟩,⟨Z992,(R u101 Z1999 101),(R u121 Z2937 121),Z3996⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4133,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1220,(R u37 Z2287 37),Z3328⟩,⟨Z486,(R u32 (R u30 Z1515 30) 32),Z2416,Z3665⟩,⟨(R u21 (R u1 Z836 1) 21),(R u108 (R u100 Z1859 100) 108),(R u101 (R u85 Z2742 85) 101),Z3933⟩,⟨Z1041,Z2064,(R u121 (R u91 Z3040 91) 121),Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4023,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1052 21),(R u57 Z2080 57),(R u57 Z3106 57)⟩,⟨⟨Z184,Z4139,Z184,Z184⟩,(R u57 Z1245 57),(R u101 Z2313 101),Z3359⟩,⟨Z496,(R u32 Z1556 32),Z2437,Z3691⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1876 37),(R u56 Z2765 56),Z3939⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4043,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u30 (R u21 Z1078 21) 30),Z2152,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z359,Z4159,Z359,Z359⟩,Z1328,Z2347,Z3449⟩,⟨Z525,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3773⟩,⟨Z922,(R u37 Z1907 37),(R u56 Z2813 56),Z3959⟩⟩,⟨⟨⟨Z88,Z4091,Z88,Z88⟩,(R u21 Z1133 21),Z2209,Z3241⟩,⟨(R Z429 u137 137),(R u91 Z1393 91),Z2373,Z3524⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R u100 Z1753 100),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3872⟩,⟨(R Z962 u27 27),(R u37 Z1961 37),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z139,Z4121,Z139,Z139⟩,(R u56 Z1189 56),(R u108 Z2265 108),(R (R Z3315 u96 96) u120 120)⟩,⟨Z471,(R u85 Z1488 85),Z2395,Z3637⟩,⟨(R Z722 u94 94),Z1808,Z2682,(R Z3919 u79 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u56 Z2021 56),(R u121 Z2942 121),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4027,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1060 85),(R u121 Z2102 121),Z3129⟩,⟨⟨Z284,Z4143,Z284,Z284⟩,(R u121 Z1268 121),Z2330,Z3412⟩,⟨Z501,(R u32 Z1563 32),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3745⟩,⟨Z894,(R u37 (R Z1888 u5 5) 37),Z2770,Z3943⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4048,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u30 (R u21 Z1084 21) 30),Z2181,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z400,Z4166,Z400,Z400⟩,(R (R Z1339 u94 94) u122 122),Z2353,Z3493⟩,⟨(R u91 Z541 91),(R u101 (R u65 Z1703 65) 101),Z2574,Z3816⟩,⟨Z926,(R u37 Z1913 37),Z2824,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4097,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1144 21),(R u108 (R u100 Z2251 100) 108),Z3257⟩,⟨(R u65 Z446 65),(R u91 Z1428 91),Z2377,Z3560⟩,⟨Z619,Z1763,Z2630,Z3899⟩,⟨(R u91 Z971 91),(R u37 Z1972 37),(R u57 Z2925 57),Z3983⟩⟩,⟨⟨⟨Z152,Z4125,Z152,Z152⟩,Z1194,(R u108 (R u100 Z2269 100) 108),Z3319⟩,⟨Z475,(R u32 (R u30 Z1501 30) 32),Z2401,Z3644⟩,⟨(R (R Z748 u16 16) u143 143),(R u100 Z1848 100),(R u100 Z2693 100),Z3923⟩,⟨Z1024,(R u56 Z2031 56),(R u121 Z3026 121),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4032,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1065 85),Z2117,(R u121 Z3143 121)⟩,⟨⟨(R Z298 u69 69),Z4148,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1280 121),Z2336,Z3420⟩,⟨Z505,(R u91 Z1592 91),Z2511,Z3752⟩,⟨Z899,(R u101 Z1894 101),Z2797,Z3950⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4083,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1106 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3211⟩,⟨Z405,(R u91 Z1379 91),Z2359,Z3501⟩,⟨(R u91 Z558 91),Z1732,(R Z2589 u122 122),Z3823⟩,⟨Z930,(R u101 Z1936 101),(R Z2855 u120 120),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4101,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1166 85),(R u108 Z2256 108),Z3261⟩,⟨Z455,Z1436,Z2386,Z3604⟩,⟨Z654,(R Z1787 u36 36),Z2642,Z3907⟩,⟨Z985,(R u101 Z1995 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z3991⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4130,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u56 (R u32 Z1200 32) 56),(R u37 Z2281 37),Z3325⟩,⟨Z480,(R u32 (R u30 Z1512 30) 32),Z2408,Z3651⟩,⟨Z818,(R u100 Z1854 100),(R u37 (R u21 Z2719 21) 37),Z3930⟩,⟨Z1038,Z2046,(R u121 Z3037 121),Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4039,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1073 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3166⟩,⟨⟨(R Z326 u5 5),Z4153,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1296,Z2343,Z3428⟩,⟨Z516,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2547,Z3756⟩,⟨Z906,(R u101 Z1901 101),(R Z2803 u120 120),Z3954⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4087,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1128 u94 94),(R u108 Z2200 108),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z414 1),(R u91 Z1389 91),Z2368,Z3517⟩,⟨(R (R (R Z586 u16 16) u28 28) u140 140),(R u100 Z1749 100),Z2594,Z3866⟩,⟨Z942,Z1957,(R u56 Z2869 56),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4116,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1171 85),(R u108 Z2261 108),Z3293⟩,⟨Z463,(R u30 (R u21 Z1452 21) 30),Z2390,Z3613⟩,⟨(R u30 Z677 30),(R u100 Z1798 100),Z2675,Z3912⟩,⟨Z1001,(R u101 Z2000 101),(R u121 Z2938 121),Z3997⟩⟩,⟨⟨⟨Z179,Z4134,Z179,Z179⟩,(R (R Z1230 u96 96) u120 120),(R u37 Z2290 37),Z3351⟩,⟨Z488,(R u32 (R u30 Z1516 30) 32),Z2420,Z3666⟩,⟨(R u21 (R u1 Z842 1) 21),(R u108 (R u100 Z1864 100) 108),(R u101 (R u85 Z2745 85) 101),Z3934⟩,⟨(R u21 Z1044 21),(R u57 Z2067 57),(R u121 (R u91 Z3041 91) 121),Z4016⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
