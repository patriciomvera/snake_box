import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s2752600 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14227767324) (lf 57349) (lf 57349)) (lf 127005875298439) (lf 5436383241) (lf 16980484301)) (node (node (lf 11342585993) (lf 123157516910646) (lf 11342585993) (lf 11342585993)) (lf 4228259887) (lf 123709085573265) (lf 16577781943)) (node (lf 47832446984199) (lf 34638307680295) (lf 4501428942933745877018) (lf 3293443)) (node (lf 104464343318670) (lf 138551150198964) (lf 9445746396616225063072) (lf 3342661))) (node (node (node (lf 1335443) (lf 1597475) (lf 1335443) (lf 1335443)) (lf 101716705222823) (lf 1925325) (lf 16040714415)) (node (node (lf 13892706439) (lf 15436636262) (lf 13892706439) (lf 13892706439)) (lf 16040583343) (lf 14698602707) (lf 16980599003)) (node (lf 14429905047) (lf 9076653869361651826838) (lf 68725987057741) (lf 3293461)) (node (lf 811043) (lf 4094042145) (lf 1062977070778040516) (lf 3244383))) (node (node (node (lf 11074117765) (lf 16644333688) (lf 11074117765) (lf 11074117765)) (lf 876591) (lf 14832771277) (lf 1153052362330144976)) (node (node (lf 5570207763) (lf 138552693194836) (lf 5570207763) (lf 5570207763)) (lf 1466419) (lf 990910679573102740) (lf 141304224653533)) (node (lf 828750302433935496) (lf 4228341811) (lf 139103053717709) (lf 3178789)) (node (lf 88255274414894044026257412) (lf 5704884293) (lf 9076870068535266394278) (lf 3260783))) (node (node (node (lf 11208351879) (lf 100067638165556) (lf 11208351879) (lf 11208351879)) (lf 4094009381) (lf 4058707078566841466894) (lf 2023603)) (node (node (lf 46732801187861) (lf 15772450916) (lf 46732801187861) (lf 46732801187861)) (lf 29140480991253) (lf 136903762043093) (lf 2105597)) (node (lf 51129505521691) (lf 33539064504349) (lf 53332555735073) (lf 3309867)) (node (lf 25841275035655) (lf 5839118407) (lf 893035) (lf 9664225296)))) (node (node (node (node (lf 286727) (lf 15435874332) (lf 286727) (lf 286727)) (lf 8486322024707295297670) (lf 5369266184) (lf 139104127590573)) (node (node (lf 9887797121270329483268) (lf 15772074038) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449468967) (lf 14027432081) (lf 136904835801273)) (node (lf 12282159251) (lf 34088551858214) (lf 16846119067) (lf 3178761)) (node (lf 2214830097) (lf 4228341815) (lf 15504023779) (lf 3260747))) (node (node (node (lf 1409359877) (lf 14228414548) (lf 1409359877) (lf 1409359877)) (lf 101716705222793) (lf 1794243) (lf 16040960233)) (node (node (lf 44533509398537) (lf 1925315) (lf 44533509398537) (lf 44533509398537)) (lf 3288719377) (lf 51132995624981) (lf 16846119099)) (node (lf 14563860629) (lf 136901614297269) (lf 51132995575837) (lf 3277079)) (node (lf 1859747) (lf 4161142816) (lf 1062977070777794724) (lf 3342687))) (node (node (node (lf 13221798021) (lf 100066832859176) (lf 13221798021) (lf 13221798021)) (lf 1417379) (lf 15906480325) (lf 1153052362061512880)) (node (node (lf 10134659219) (lf 14362173526) (lf 10134659219) (lf 10134659219)) (lf 3959873587) (lf 51682885648454) (lf 1153060609606910140)) (node (lf 972878685320429704) (lf 12819341499) (lf 1135030266232520908) (lf 3309861)) (node (lf 99517145063557) (lf 6778560517) (lf 15638257893) (lf 3252619))) (node (node (node (lf 13356032135) (lf 117659824472116) (lf 13356032135) (lf 13356032135)) (lf 11879686309) (lf 16040714439) (lf 1859795)) (node (node (lf 10182981059645553156114) (lf 15772467302) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 29140413874196) (lf 16711885015) (lf 2105569)) (node (lf 51129505521685) (lf 4094074909) (lf 53332488618016) (lf 3227955)) (node (lf 56627600613383) (lf 6912794631) (lf 1941739) (lf 125353990062096)))) (node (node (node (node (lf 9518817198302440767492) (lf 16912449564) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663433) (lf 647235) (lf 1648378493627318350)) (node (node (lf 112161729912964) (lf 14228676692) (lf 112161729912964) (lf 112161729912964)) (lf 11879702695) (lf 5839167571) (lf 1121531562716496056)) (node (lf 1761431) (lf 105015777091751) (lf 68725987057755) (lf 3178765)) (node (lf 1297089471455658000) (lf 12819325111) (lf 59930162520101) (lf 3293521))) (node (node (node (lf 2483200005) (lf 15033720928) (lf 2483200005) (lf 2483200005)) (lf 8560118005452542083208) (lf 5436448837) (lf 16040927409)) (node (node (lf 7674566190327676371080) (lf 16913031292) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11215841098488869093392) (lf 46734747664404) (lf 68727731888189)) (node (lf 14563860617) (lf 12416622761) (lf 105181121531399715726917660) (lf 3195163)) (node (lf 29139809902597) (lf 581699) (lf 60480052543526) (lf 3342691))) (node (node (node (lf 4764803079) (lf 117659019165736) (lf 4764803079) (lf 4764803079)) (lf 1925295) (lf 15906480269) (lf 1007667)) (node (node (lf 14161240211) (lf 125359358771296) (lf 14161240211) (lf 14161240211)) (lf 12550840499) (lf 118211661586583) (lf 16846282943)) (node (lf 1270064574820999186) (lf 16845889723) (lf 53332690001999) (lf 3227943)) (node (lf 125906229502117) (lf 125908377247941) (lf 15638257833) (lf 3277179))) (node (node (node (lf 2751537157) (lf 12080472116) (lf 2751537157) (lf 2751537157)) (lf 12684992677) (lf 1712209) (lf 2040055)) (node (node (lf 117110136283283) (lf 16644923512) (lf 117110136283283) (lf 117110136283283)) (lf 101716973625493) (lf 16711950553) (lf 17249018081)) (node (lf 2213753419977885646860) (lf 8389107741) (lf 123709890896033) (lf 3211583)) (node (lf 88859811084653856798556166) (lf 118211393151111) (lf 1941613) (lf 138548129792016)))) (node (node (node (node (lf 1597573) (lf 12080930868) (lf 1597573) (lf 1597573)) (lf 26391030841352) (lf 12175328519692063703106) (lf 16040911055)) (node (node (lf 11745239183) (lf 15033983072) (lf 11745239183) (lf 11745239183)) (lf 12819226791) (lf 5839151123) (lf 8389615675)) (node (lf 12282159251) (lf 7010591510958326464662) (lf 68725718605853) (lf 3178773)) (node (lf 1335331) (lf 1564847) (lf 59380406698020) (lf 3277149))) (node (node (node (lf 9463472261) (lf 876579) (lf 9463472261) (lf 9463472261)) (lf 368675) (lf 7315497029) (lf 15906709713)) (node (node (lf 1204243) (lf 126458065109076) (lf 1204243) (lf 1204243)) (lf 97318390276241) (lf 990910679573217476) (lf 68727664771132)) (node (lf 14563844233) (lf 1531963) (lf 139103053766869) (lf 3211553)) (node (lf 55528894341157) (lf 1630403) (lf 131407277777095) (lf 3309933))) (node (node (node (lf 9597689991) (lf 11275165736) (lf 9597689991) (lf 9597689991)) (lf 1417261) (lf 7449747535) (lf 67076786634802)) (node (node (lf 46731190509587) (lf 136354475212896) (lf 46731190509587) (lf 46731190509587)) (lf 6863008549520194945170) (lf 9076770979996205891734) (lf 140754267521214)) (node (lf 14698111123) (lf 1548349) (lf 1843297) (lf 3162411)) (node (lf 8412490009117514285188) (lf 954875284410613892) (lf 136904835899561) (lf 9663963152))) (node (node (node (lf 92918464454791) (lf 12214362166) (lf 92918464454791) (lf 92918464454791)) (lf 15906218125) (lf 53331750395921) (lf 2023655)) (node (lf 117110136283269) (lf 828761849185206420) (lf 6241869907) (lf 3219847)) (node (lf 3394471143134332092428) (lf 95509714816837451367415836) (lf 1013430876934635680) (lf 3350935)) (node (lf 127005338443943) (lf 1035941177349128326) (lf 13429788191944845393964) (lf 12080021532))))) (node (node (node (node (node (lf 155653) (lf 14362001436) (lf 155653) (lf 155653)) (lf 6715398561535624495238) (lf 5369282628) (lf 16980484269)) (node (node (lf 756683911430455428) (lf 125356540198966) (lf 756683911430455428) (lf 756683911430455428)) (lf 7449485359) (lf 14027448465) (lf 16577650871)) (node (lf 1252030384766599174) (lf 34638307680279) (lf 16846135515) (lf 3318163)) (node (lf 104464343285902) (lf 138551150198956) (lf 1859683) (lf 3162443))) (node (node (node (lf 1597587) (lf 1335363) (lf 1597587) (lf 1597587)) (lf 128104984289447) (lf 1695939) (lf 16040911055)) (node (node (lf 13892968591) (lf 876611) (lf 13892968591) (lf 13892968591)) (lf 16040452239) (lf 14430134419) (lf 16980598971)) (node (lf 118209782145159) (lf 9076653868811560468630) (lf 53332555702301) (lf 3326229)) (node (lf 1351843) (lf 34088887386144) (lf 1062977070778040484) (lf 3277151))) (node (node (node (lf 13221601413) (lf 16912449571) (lf 13221601413) (lf 13221601413)) (lf 876603) (lf 15906513101) (lf 1153052362330144944)) (node (node (lf 1812127763) (lf 123159664394326) (lf 1812127763) (lf 1812127763)) (lf 3691421747) (lf 1761367) (lf 141304224653501)) (node (lf 972865490509791368) (lf 4228341787) (lf 9298167940976811344076) (lf 3195173)) (node (lf 99517413531813) (lf 6778626117) (lf 9076843046387410583718) (lf 3285391))) (node (node (node (lf 13355835527) (lf 12080144436) (lf 13355835527) (lf 13355835527)) (lf 7315234853) (lf 14027448519) (lf 2056419)) (node (node (lf 46732801122309) (lf 136354743648356) (lf 46732801122309) (lf 46732801122309)) (lf 33538661720085) (lf 14564384981) (lf 17249050849)) (node (lf 33537051025429) (lf 68723570860085) (lf 53332622934096) (lf 3326251)) (node (lf 56628003282983) (lf 6912860231) (lf 909419) (lf 116557896908816)))) (node (node (node (node (lf 548871) (lf 876572) (lf 548871) (lf 548871)) (lf 1384489) (lf 647245) (lf 139104127393965)) (node (node (lf 95117487743109) (lf 136351656640566) (lf 95117487743109) (lf 95117487743109)) (lf 4228243471) (lf 15101206673) (lf 1153058410315186392)) (node (lf 14429642899) (lf 34088551858198) (lf 1126020867820241050) (lf 3211529)) (node (lf 53328528777233) (lf 4228309039) (lf 8634112179769926238370) (lf 3293515))) (node (node (node (lf 2483101701) (lf 14362001443) (lf 2483101701) (lf 2483101701)) (lf 6789194545579406164104) (lf 1925339) (lf 17248936173)) (node (node (lf 2951695242168969035784) (lf 16643981379) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 3288703017) (lf 51132995510293) (lf 2072701)) (node (lf 12416458903) (lf 12416639145) (lf 68725718556701) (lf 3293463)) (node (lf 1351717) (lf 4026925088) (lf 1892455) (lf 3162467))) (node (node (node (lf 7231862348606289805445) (lf 11274838056) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532077) (lf 13758931085) (lf 1153051262549885104)) (node (node (lf 10403094675) (lf 15772336214) (lf 10403094675) (lf 10403094675)) (lf 3691405331) (lf 51682885648406) (lf 1153060609606779068)) (node (lf 972878685320413320) (lf 12685107355) (lf 1135028616763703500) (lf 3326245)) (node (lf 125906229469349) (lf 55531042086981) (lf 136904835916005) (lf 3162491))) (node (node (node (lf 7305658333200028598407) (lf 123157382692916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12685025453) (lf 13893165199) (lf 1859763)) (node (node (lf 10182981059645083369476) (lf 136354877866086) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 32988905898004) (lf 136904298930389) (lf 17249050873)) (node (lf 51131384602653) (lf 8389107765) (lf 123709890961617) (lf 3277107)) (node (lf 56628540203047) (lf 56630687948871) (lf 1958123) (lf 126453501706256)))) (node (node (node (node (lf 1106053) (lf 11274616867) (lf 1106053) (lf 1106053)) (lf 26940786647049) (lf 745551) (lf 1648378493627318318)) (node (node (lf 1171471) (lf 14362001475) (lf 1171471) (lf 1171471)) (lf 12819243183) (lf 6107603027) (lf 1153058409375531192)) (node (lf 12282159239) (lf 101717107859607) (lf 53332555816989) (lf 3293453)) (node (lf 1319057) (lf 1564859) (lf 55531981545509) (lf 3178845))) (node (node (node (lf 4630683653) (lf 15302156388) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034123400) (lf 6241787981) (lf 17248936145)) (node (node (lf 7674638256168252850316) (lf 117661971955796) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318524493969) (lf 50583239688212) (lf 68726792364093)) (node (lf 14564139159) (lf 16711622837) (lf 105181121517887267174711324) (lf 3293467)) (node (lf 55528894308389) (lf 680003) (lf 56631426072614) (lf 3178861))) (node (node (node (lf 2617434119) (lf 123156577386536) (lf 2617434119) (lf 2617434119)) (lf 1532067) (lf 1695823) (lf 811091)) (node (node (lf 7748434236364146507923) (lf 126458870415456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170899) (lf 1108004270019068102) (lf 140754267586798)) (node (lf 1270064576834273307) (lf 12550824091) (lf 1576312652513886286) (lf 3260711)) (node (lf 125905692565637) (lf 117111747289221) (lf 136904835915945) (lf 3309947))) (node (node (node (lf 2751602697) (lf 15772057652) (lf 2751602697) (lf 2751602697)) (lf 15906218149) (lf 6510223439) (lf 16712130791)) (node (node (lf 12147925125) (lf 16912449643) (lf 12147925125) (lf 12147925125)) (lf 103915996881045) (lf 1117015867454570708) (lf 3162371)) (node (lf 3394345040695296950284) (lf 33538661785629) (lf 141302345441489) (lf 3277119)) (node (lf 88859811120685952352403462) (lf 127008023044231) (lf 68726792429645) (lf 286748)))) (node (node (node (node (lf 1204359) (lf 12214255651) (lf 1204359) (lf 1204359)) (lf 26391030824968) (lf 1695949) (lf 16040911023)) (node (node (lf 13892722831) (lf 15301640259) (lf 13892722831) (lf 13892722831)) (lf 11745419407) (lf 14430150867) (lf 8255135803)) (node (lf 14429642899) (lf 9076653869361651925158) (lf 53332555767885) (lf 3195157)) (node (lf 303139) (lf 4228358193) (lf 55531914428452) (lf 3293533))) (node (node (node (lf 10000343173) (lf 1925155) (lf 10000343173) (lf 10000343173)) (lf 483373) (lf 7315628109) (lf 15906513073)) (node (node (lf 1543675923) (lf 14227955796) (lf 1543675923) (lf 1543675923)) (lf 11879686313) (lf 990910679573217428) (lf 563017030879117372)) (node (lf 14564139157) (lf 4228358203) (lf 123709890928845) (lf 3244321)) (node (lf 55528894275589) (lf 1728707) (lf 131407277777063) (lf 3342701))) (node (node (node (lf 10134560903) (lf 15771959336) (lf 10134560903) (lf 10134560903)) (lf 3288703013) (lf 6375989319) (lf 2056439)) (node (node (lf 46732801122323) (lf 138553498501216) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 1108004270018969750) (lf 140753999085758)) (node (lf 14698373275) (lf 4094124085) (lf 53332690051153) (lf 3195179)) (node (lf 8412526037914533249156) (lf 1026932878448541828) (lf 16712016041) (lf 92368640737296))) (node (node (node (lf 11342520455) (lf 13087719478) (lf 11342520455) (lf 11342520455)) (lf 8707709976289488437388) (lf 6510223377) (lf 2023639)) (node (lf 954862087049461892) (lf 846776247694688404) (lf 8255152219) (lf 3227907)) (node (lf 10403111055) (lf 139100906021045) (lf 1153045214430691488) (lf 3178821)) (node (lf 100616656707719) (lf 5436399685) (lf 16980484325) (lf 12214255644))))) (node (node (node (node (node (lf 548869) (lf 15033171996) (lf 548869) (lf 548869)) (lf 8486322024707362447522) (lf 4698177544) (lf 15906480301)) (node (node (lf 1155085) (lf 126456051843126) (lf 1155085) (lf 1155085)) (lf 4228243495) (lf 15101206733) (lf 2039929)) (node (lf 1252047976952643590) (lf 30239992635415) (lf 14832853147) (lf 3326211)) (node (lf 104463940632718) (lf 138551150149804) (lf 6913040483) (lf 3195211))) (node (node (node (lf 873787397950718084) (lf 1597603) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121808009) (lf 1794255) (lf 16040911023)) (node (node (lf 927837190414786694) (lf 1925187) (lf 927837190414786694) (lf 927837190414786694)) (lf 1450033) (lf 8043744303020015894674) (lf 2056411)) (node (lf 10805764245) (lf 101717107974313) (lf 68725987057693) (lf 3211543)) (node (lf 1368227) (lf 4161241136) (lf 1044961022799544484) (lf 3293535))) (node (node (node (lf 11074183301) (lf 16912769148) (lf 11074183301) (lf 11074183301)) (lf 10994736881380318609442) (lf 14027432077) (lf 1071986469257216176)) (node (node (lf 3422740499) (lf 125358687682646) (lf 3422740499) (lf 3422740499)) (lf 3959857203) (lf 52232641470487) (lf 139104127525053)) (node (lf 972878685320429716) (lf 8254906427) (lf 1008927827197329612) (lf 3227941)) (node (lf 95119098552453) (lf 6778691653) (lf 9076870068535266164902) (lf 3309935))) (node (node (node (lf 11208417415) (lf 13087703092) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 16040730831) (lf 2056403)) (node (node (lf 10182836931262867980292) (lf 138553766936676) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 32988906012708) (lf 136904298930391) (lf 2105593)) (node (lf 51131384569883) (lf 68723570860061) (lf 53332622934048) (lf 3211569)) (node (lf 30239321546759) (lf 6912925767) (lf 876643) (lf 117657408552976)))) (node (node (node (node (lf 286739) (lf 1925148) (lf 286739) (lf 286739)) (lf 26940786663461) (lf 630851) (lf 9298226494919463764140)) (node (node (lf 112709673787525) (lf 138550679928886) (lf 112709673787525) (lf 112709673787525)) (lf 7449600047) (lf 1008921229322190992) (lf 1153058410315186360)) (node (lf 1237127) (lf 30239925518358) (lf 1810525) (lf 3293449)) (node (lf 6509830173) (lf 1432179320012849198) (lf 1876069) (lf 3342667))) (node (node (node (lf 4630585349) (lf 14362632278) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034123428) (lf 1053962173398220994) (lf 16040960209)) (node (node (lf 114908697059465) (lf 16644595832) (lf 114908697059465) (lf 114908697059465)) (lf 3288702993) (lf 50583239802948) (lf 68727732019293)) (node (lf 14563942551) (lf 136901614297257) (lf 68725718491165) (lf 3326231)) (node (lf 29140078370853) (lf 1597507) (lf 56631493189671) (lf 3228003))) (node (node (node (lf 1543577607) (lf 13087604776) (lf 1543577607) (lf 1543577607)) (lf 1925293) (lf 15906611405) (lf 1007715)) (node (node (lf 14161191059) (lf 136353804124246) (lf 14161191059) (lf 14161191059)) (lf 92484965266054652776169490) (lf 47834259308566) (lf 1139548160517701820)) (node (lf 1269787) (lf 16845873339) (lf 1135030266232471756) (lf 3162407)) (node (lf 125905424130181) (lf 55531042021381) (lf 128108608659625) (lf 3187075))) (node (node (node (lf 1122313) (lf 125356405981236) (lf 1122313) (lf 1122313)) (lf 11879686285) (lf 16040714383) (lf 1728691)) (node (node (lf 12147925139) (lf 138553901154406) (lf 12147925139) (lf 12147925139)) (lf 99517816152213) (lf 15101272277) (lf 141304224751841)) (node (lf 51131384569877) (lf 4094009373) (lf 141302345474265) (lf 3309875)) (node (lf 56628540137479) (lf 56630687883271) (lf 1925347) (lf 15771762704)))) (node (node (node (node (lf 1204357) (lf 11275624488) (lf 1204357) (lf 1204357)) (lf 26391030841380) (lf 745539) (lf 1648378493627121710)) (node (node (lf 1215997189231337478) (lf 14362894422) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 11879702671) (lf 5704933395) (lf 2056315)) (node (lf 14429642887) (lf 100617327796375) (lf 68725718605909) (lf 3326221)) (node (lf 1843361) (lf 12819292335) (lf 59930162274341) (lf 3195229))) (node (node (node (lf 4630814725) (lf 15435874339) (lf 4630814725) (lf 4630814725)) (lf 8560118009301034107016) (lf 7315529805) (lf 17248936113)) (node (node (lf 7674638256168252850312) (lf 123159530176596) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702697) (lf 121510599237843) (lf 68727664902236)) (node (lf 12416458901) (lf 16711622825) (lf 123709890978005) (lf 3326235)) (node (lf 55528088969221) (lf 811075) (lf 60480052314150) (lf 3195245))) (node (node (node (lf 4764917767) (lf 125355600674856) (lf 4764917767) (lf 4764917767)) (lf 1925307) (lf 5436465223) (lf 811059)) (node (node (lf 1220629) (lf 15033262176) (lf 1220629) (lf 1220629)) (lf 12550856883) (lf 972895731106496662) (lf 1153058960071049406)) (node (lf 1270064576834265106) (lf 16845856923) (lf 1576312652513853518) (lf 3309863)) (node (lf 125906229436549) (lf 125907840311429) (lf 16712016101) (lf 3342715))) (node (node (node (lf 9740061023700435124228) (lf 136351522422836) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12684992653) (lf 53331750412305) (lf 16712130775)) (node (node (lf 14295408773) (lf 16913358972) (lf 14295408773) (lf 14295408773)) (lf 846777897163571364) (lf 1794139) (lf 3187075)) (node (lf 3394471143134332141580) (lf 68723570810925) (lf 141302345441441) (lf 3309887)) (node (lf 100617059377319) (lf 1035945575865442498) (lf 68726792429613) (lf 1335324)))) (node (node (node (node (lf 1335431) (lf 12215148598) (lf 1335431) (lf 1335431)) (lf 97318121824421) (lf 1679555) (lf 1958095)) (node (node (lf 113811198713999) (lf 15302418532) (lf 113811198713999) (lf 113811198713999)) (lf 16040452263) (lf 14698586323) (lf 13946297033705294348346)) (node (lf 118209782145171) (lf 9076653869361651925142) (lf 68725987057749) (lf 3227925)) (node (lf 319523) (lf 4228358177) (lf 59380406452260) (lf 3342685))) (node (node (node (lf 11074084997) (lf 1335403) (lf 11074084997) (lf 11074084997)) (lf 876589) (lf 7315496973) (lf 17248886993)) (node (node (lf 1812111379) (lf 15772319828) (lf 1812111379) (lf 1812111379)) (lf 11879686289) (lf 972894631594852500) (lf 68726725247036)) (node (lf 14564139169) (lf 4094124083) (lf 139103322218709) (lf 3293473)) (node (lf 88253503491431971867082756) (lf 1859779) (lf 128108608413863) (lf 3211631))) (node (node (node (lf 11208302727) (lf 136350717116456) (lf 11208302727) (lf 11208302727)) (lf 4094042157) (lf 7449731143) (lf 2023651)) (node (node (lf 29139004465157) (lf 126459138850916) (lf 29139004465157) (lf 29139004465157)) (lf 33538661834789) (lf 1108003719927611542) (lf 137455464202430)) (node (lf 119859250946194) (lf 4094124061) (lf 53332690051105) (lf 3244331)) (node (lf 1368103) (lf 1026937276495052932) (lf 1117020816129425576) (lf 98965710602256))) (node (node (node (lf 9731907717) (lf 116560447045686) (lf 9731907717) (lf 9731907717)) (lf 1433647) (lf 12396644407632502292496) (lf 2023607)) (node (lf 1237015) (lf 846777897163456660) (lf 6376087635) (lf 3252619)) (node (lf 87971266216078) (lf 139100905971885) (lf 1153045214430625952) (lf 3227973)) (node (lf 127005875314855) (lf 4765294601) (lf 15906676941) (lf 548892))))) (node (node (node (node (node (lf 155655) (lf 15301640220) (lf 155655) (lf 155655)) (lf 8486285992611741450374) (lf 5369282568) (lf 139104127590605)) (node (node (lf 24740957921293) (lf 12214689846) (lf 24740957921293) (lf 24740957921293)) (lf 3154436111) (lf 123709085556881) (lf 141303956185273)) (node (lf 1237139) (lf 34638307581975) (lf 14698569883) (lf 3350935)) (node (lf 1318945) (lf 1564735) (lf 106993846205060452603936802) (lf 3244363))) (node (node (node (lf 1089541) (lf 14227767331) (lf 1089541) (lf 1089541)) (lf 128104447385737) (lf 1925327) (lf 16040714415)) (node (node (lf 44533509398541) (lf 1597547) (lf 44533509398541) (lf 44533509398541)) (lf 3288719401) (lf 1744981) (lf 2056379)) (node (lf 12416376981) (lf 12416639157) (lf 68725718556749) (lf 3227927)) (node (lf 1466531) (lf 4161241120) (lf 1062975421309026468) (lf 3318163))) (node (node (node (lf 13221666949) (lf 98967321215016) (lf 13221666949) (lf 13221666949)) (lf 1433773) (lf 14832738501) (lf 1153052362329948336)) (node (node (lf 3025491222364862709779) (lf 126458199326806) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3557187603) (lf 52232641372183) (lf 1153060609606910172)) (node (lf 972878684649324680) (lf 4501284810151336230938) (lf 1135030266232520916) (lf 3260709)) (node (lf 125905692598437) (lf 5704818693) (lf 9076870067985174806694) (lf 3342703))) (node (node (node (lf 13355901063) (lf 116560312827956) (lf 13355901063) (lf 13355901063)) (lf 7315234829) (lf 14027448463) (lf 2056371)) (node (node (lf 10182981046450943836164) (lf 15435915366) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 32988906012692) (lf 15101272279) (lf 17249018081)) (node (lf 33537319477269) (lf 4094074925) (lf 53332622835744) (lf 3244337)) (node (lf 56628540153895) (lf 5839052807) (lf 1007723) (lf 123154966773776)))) (node (node (node (node (lf 548883) (lf 16643981340) (lf 548883) (lf 548883)) (lf 22542605918217) (lf 745549) (lf 1957999)) (node (node (lf 112711552868493) (lf 14227767363) (lf 112711552868493) (lf 112711552868493)) (lf 4058562945784431820814) (lf 1728595) (lf 1153058410315055288)) (node (lf 1499287) (lf 34088551759894) (lf 53332555817045) (lf 3326217)) (node (lf 6509830161) (lf 12819325111) (lf 59930162520133) (lf 3178833))) (node (node (node (lf 2483134469) (lf 15033172003) (lf 2483134469) (lf 2483134469)) (lf 8560081976655523119240) (lf 1679437) (lf 17248936169)) (node (node (lf 6493974569610265067656) (lf 16912449603) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288670225) (lf 50583239802900) (lf 68727732019261)) (node (lf 12416376969) (lf 16711622839) (lf 105180088500219139439820828) (lf 3162395)) (node (lf 55528357437477) (lf 565315) (lf 60480052543558) (lf 3309923))) (node (node (node (lf 2617319431) (lf 116559507521576) (lf 2617319431) (lf 2617319431)) (lf 1532079) (lf 14832738445) (lf 1007699)) (node (node (lf 14161207443) (lf 138552827412566) (lf 14161207443) (lf 14161207443)) (lf 12282405043) (lf 51682885550102) (lf 1153060608667254972)) (node (lf 1270046982634954770) (lf 12819325083) (lf 53332690034775) (lf 3211559)) (node (lf 99517413499013) (lf 97926681115943859833552900) (lf 16712016103) (lf 3219847))) (node (node (node (lf 2751537159) (lf 126455917625396) (lf 2751537159) (lf 2751537159)) (lf 15906250925) (lf 1071971074416623758) (lf 1126035161941164210)) (node (node (lf 14295408787) (lf 16643981419) (lf 14295408787) (lf 14295408787)) (lf 103916265447589) (lf 16711885013) (lf 17249050849)) (node (lf 51131384569869) (lf 8389107757) (lf 141302345474257) (lf 3326269)) (node (lf 88858040197222780681601030) (lf 127008023109831) (lf 2056427) (lf 136349106503696)))) (node (node (node (node (lf 1335429) (lf 12080021539) (lf 1335429) (lf 1335429)) (lf 22542538801160) (lf 876635) (lf 1958119)) (node (node (lf 9731956871) (lf 15033172035) (lf 9731956871) (lf 9731956871)) (lf 16040468655) (lf 6107619411) (lf 8389615707)) (node (lf 14429905047) (lf 105015642742935) (lf 51133398294557) (lf 3211535)) (node (lf 15100813457) (lf 1564855) (lf 59380406698052) (lf 3244381))) (node (node (node (lf 2508919334607006007301) (lf 15436374118) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 385069) (lf 6241755205) (lf 17248919785)) (node (node (lf 7674638256168252833928) (lf 125358553464916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702673) (lf 121510599237829) (lf 68727664902204)) (node (lf 14563942549) (lf 1116994424628740264) (lf 139103322218715) (lf 3178785)) (node (lf 29140078338053) (lf 1614019) (lf 495452590436827174) (lf 3244397))) (node (node (node (lf 4765048839) (lf 126455112319016) (lf 4765048839) (lf 4765048839)) (lf 1053944579064430754) (lf 6376005711) (lf 679987)) (node (node (lf 29139004465171) (lf 15772418144) (lf 29139004465171) (lf 29139004465171)) (lf 12282388627) (lf 1108004270019068054) (lf 140754267586750)) (node (lf 12550627475) (lf 9224227824150620029082) (lf 1576312102422495310) (lf 3326247)) (node (lf 6641602578041397330052) (lf 125908377182341) (lf 15638241449) (lf 9663905808))) (node (node (node (lf 9731907719) (lf 138550545711156) (lf 9731907719) (lf 9731907719)) (lf 15906349229) (lf 6510223437) (lf 16712130743)) (node (node (lf 14295670933) (lf 138555109113976) (lf 14295670933) (lf 14295670933)) (lf 846777897163571348) (lf 6376104027) (lf 3195139)) (node (lf 3394471141484863324172) (lf 68723570810909) (lf 1153045214430691536) (lf 3326271)) (node (lf 96218610196615) (lf 963883583311200390) (lf 13429720636300764741676) (lf 11274616860)))) (node (node (node (node (lf 1597575) (lf 548899) (lf 1597575) (lf 1597575)) (lf 92919941079177) (lf 1794253) (lf 1958063)) (node (node (lf 11745222791) (lf 15435874371) (lf 11745222791) (lf 11745222791)) (lf 12819226767) (lf 14295916691) (lf 2072827)) (node (lf 14429642887) (lf 9076626847213796245654) (lf 53332555767837) (lf 3277077)) (node (lf 417827) (lf 4228259873) (lf 128108474179749) (lf 3211615))) (node (node (node (lf 13221568645) (lf 1925283) (lf 13221568645) (lf 13221568645)) (lf 483375) (lf 14027432133) (lf 17248886961)) (node (node (lf 3422724115) (lf 136353669906516) (lf 3422724115) (lf 3422724115)) (lf 11879653521) (lf 990909030104334484) (lf 139105067049149)) (node (lf 14564139145) (lf 8254890043) (lf 139103322218701) (lf 3326241)) (node (lf 88255274378863047984037892) (lf 1613893) (lf 9076870068535266394310) (lf 3244399))) (node (node (node (lf 13355786375) (lf 138549740404776) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 7449862223) (lf 2023635)) (node (node (lf 46731190509573) (lf 15301697636) (lf 46731190509573) (lf 46731190509573)) (lf 33538661834773) (lf 123709622509781) (lf 17249050873)) (node (lf 33537319477275) (lf 8389107771) (lf 53332689952801) (lf 3260715)) (node (lf 30239724216359) (lf 1630279) (lf 1925227) (lf 100065222246416))) (node (node (node (lf 11342520453) (lf 117659958689846) (lf 11342520453) (lf 11342520453)) (lf 3288719399) (lf 15101206735) (lf 16577781975)) (node (lf 47832446984211) (lf 1499191) (lf 8255168603) (lf 3260675)) (node (lf 104464343318678) (lf 103916332548268) (lf 1153045214162190496) (lf 3293509)) (node (lf 127005875364007) (lf 5436399625) (lf 15906676909) (lf 1597468))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x132234ec5e70d39 0x198419048f987ca 0xb3c18e43198632 0x23ee24884ca8643) (w 0x23f635a864f0959 0xc3247fc67b09a5 0x133a480c5b30caa 0xa8c052490387ca)) (q (w 0x198433585c0920b 0x197c33286d2920f 0x17ec02383da9213 0x1a8436384b90976) (w 0x1944185490b893a 0x243e32b84ca921b 0x1b1a488c2c30615 0x124425749138d3e))) (q (q (w 0x245e33d84d6922b 0x43401249198222 0x197c26d491b820e 0x1f0c3a944d589aa) (w 0x21dc36f891289b7 0x17ec436475390ea 0x17ec45b491d90ee 0x196c363491f9182)) (q (w 0x248e0ca81489243 0x12ea492c5850b5d 0x1244264492781ee 0x24ae2fd89129253) (w 0x214a496c7cf0f09 0x1b2a497c84f09da 0xccc42e49318d3e 0xdf436549338662)))) (q (q (q (w 0x24de37189358d3e 0x1a2a49cc39904ad 0xe5c18c493b8dbe 0x24fe329859a927b) (w 0x250633e83970639 0x24cc423833510e9 0x250e34f86c89267 0x70c0e588e104ad)) (q (w 0x1b8c49849458346 0x1cc63e78730928f 0x20024a4c7250205 0xbda4a5c7f901ee) (w 0x1c94082494d8cc2 0xa2c1438308929f 0xa2e16182e8850f 0x254643a80f7117d))) (q (q (w 0x1caa4a9c5fb0d9d 0x77418447038e06 0x1d843d3878a8e57 0x1a3a4aac2450832) (w 0xb4c17b49578cee 0xd64365495981e2 0x1c1c3b1495b8a1a 0x126c25d4763848a)) (q (w 0x257e33e831c92bb 0x21a24b0c6550b35 0xbda4b1c8510662 0xcac4304965859e) (w 0xc9c4244967908e 0x1fea4b3c9670662 0x1e824b4c7f70656 0x1cb2393c7270f92))))) (q (q (q (q (w 0x22b4012472d8e0e 0xcac44348ad9082 0xcd4445496b90b2 0x1804367496d8656) (w 0x25c624884b092df 0x1a324b9c39104ad 0x69411849758dbe 0x17c436749778346)) (q (w 0x197c336831e92f3 0x25f6350850a92f7 0x1b2a4bfc53f0aed 0x19f418f49818a1a) (w 0x261632b84b09307 0x1a3a3b0c7610489 0x14f44a349878ce2 0x262e0ca857e9313))) (q (q (w 0x246a4c6c5050af5 0x246e088882d112a 0x69c40e8683063d 0xb0c173498f834a) (w 0x264e0c383aa9323 0x1b724cac3d70979 0xccc43349978cca 0xcbc19988609333)) (q (w 0x26760d982e49337 0x1d624cfc2af0fc5 0x91438c89a18f9a 0x268438849a381ce) (w 0x19ba388c089048a 0x195c17346a98d52 0x106449687bc9343 0x269e0d58214934b)))) (q (q (q (w 0x12e24d4c3bf0805 0x1a7c36949ab8a1a 0x26be3e486fa935b 0x95a4d8c0110eba) (w 0x143425f49b386fa 0x26ce1bd89b2936b 0x106400889af0f0d 0x26de01a8216935f)) (q (w 0x4437b86f91291 0x26e633386dc8df3 0x16624ddc2c305c9 0xb3c17c49bd8c9a) (w 0x27061ac82f6937f 0xc224e1c6550611 0x6cc2cd49c58586 0x1c163838704938f))) (q (q (w 0x165a383c2d301a5 0x95a4e4c4ad0ca6 0xbdc1c789cb84e2 0xe3e167832105f2) (w 0x16824e6c2d50cdd 0x8524e7c4ad077e 0xb5412b49d18366 0x12bc05e814e93a7)) (q (w 0x275632984b0829f 0x275e28f80e1095d 0xb9a4ecc1ab05d1 0x181421649db86d6) (w 0xee4324864308c6 0x1924137864093bb 0x1836320860d04df 0x277e14882210405)))))) (q (q (q (q (q (w 0xeaa4f0c6a704ad 0xa941d549e386d6 0x279e1e284b293cb 0x15a24f4c3c50959) (w 0x1bec00849eb88e2 0x128435446fb8dfa 0x1bf61e2886c8d53 0x220a4f6c7630f8d)) (q (w 0x10e435a49ef878a 0x27ce02483dc93e3 0x95a4fac2cf05e9 0x26c412249f783f2) (w 0x27e62f886b49363 0x9124fdc47b0ad1 0x193c35a475d8eba 0x19342cb49fd895e))) (q (q (w 0x1e1e3c3841893ff 0x12b4500c64f0d71 0x28161e284029407 0x168a503c27105ed) (w 0x146c2564a098c12 0x1bd437980109417 0x1bd628f84ae8de7 0x147c2b24a0d9022)) (q (w 0x28461cb86dc941f 0x1b724f0c5ef13c1 0xefc2564a138d4a 0x285e34f86d4942b) (w 0x1fea4efc1a513bd 0xee41fb4a198a3e 0x192423183f69437 0xb0c18643f78772)))) (q (q (q (w 0x35428684ba943b 0x288632b830c943f 0x1332511c3d70b49 0xdac35b4a258cae) (w 0x28a60348a1a944f 0xb9c515c6510d71 0x1cbe3e6872e945b 0x1a32517c3930db9)) (q (w 0x16f43398a318dca 0x13bc3484a33865e 0x28de04080b4946b 0x60a51cc6df1359) (w 0x80c14d8a3b8532 0x1a2c19a813d0266 0x19cc0d286e50d1a 0x16f651985bd00d2))) (q (q (w 0xddc519c0e105cd 0x14940c68564947b 0x290619a8a34947f 0x19ba521c49b09ad) (w 0xeaa1a9c35506a6 0x3f42664355855e 0x1064496879e948b 0x1a9c517492d8aae)) (q (w 0x291e32784c8945f 0x2502524c18d1001 0x26e608783971372 0xe0a525c18d0ff1) (w 0x1af2526c247049e 0xafc51b4a4f8be2 0xe041258384946f 0xe1619a868c8703))))) (q (q (q (q (w 0x1a32528c10f0639 0x13bc3454a53865e 0x295e274868a94ab 0x296628681870af9) (w 0x1a3252dc6730d15 0x11242d14a5d8652 0xefc2604a5f8b4a 0x298e24d84bc94c3)) (q (w 0x2942532c52b13d1 0x19542cc4a51865e 0x14ac48a4a6785d2 0x190a535c0e114d3) (w 0x16ba536c6490886 0x2d2537c4cd0ca6 0x14ac2574a718132 0x29d6275868e94e7))) (q (q (w 0x134a53bc62504ad 0x4744564a798942 0x191c2dd864a94f7 0x29f61df85a68b77) (w 0xbd253fc5850b61 0x2a0612582d103b2 0x2a0e0338069063d 0x1702542c6530b65)) (q (w 0x79c2da4a878b12 0x52c01e82f89513 0x183c2da4a8b81e6 0x2a3e2f886c8951b) (w 0x2a4624886fd0961 0x263a549c47f0afd 0xf7c2e3498f822e 0x52401d8144952b)))) (q (q (q (w 0x2a6607a84ba952f 0x354365866705ed 0x2a6e25684b10a1a 0xbf254eca850999) (w 0x80a01dc03b007a 0x2a7e14c831700ca 0x522550c5fb0d91 0x12444634aa389ce)) (q (w 0xf942664aa59172 0x354539880e954f 0x2aae07b84bc9553 0xbe2556c66b05e9) (w 0x19fc2e34aaf8cd6 0x2ace24d8aaa9563 0x4255ac4510121 0x19e42e047058e0a))) (q (q (w 0x2ae60398408956f 0x16d255dc041016d 0xe544b94abd87ca 0x2afe29586bc92e7) (w 0xc6a560c1d505f1 0xe5436a8ac3853a 0xc7a1cac67d0d3e 0x2b1616783210532)) (q (w 0xbe2563c6810641 0xd343374a07940e 0x2b2e4b983209593 0xf94566c5850b65) (w 0x1b1c2b58646959f 0xe3e562838e95a3 0x26ca565c67d1595 0x263a569c2cf072a))))))) (q (q (q (q (q (q (w 0x14f425d498f85fe 0x2b5e0708a7295ab 0x12f256cc5890b7d 0xdc43fd4adb807e) (w 0x187c4f04add911a 0x202256fc6db0dae 0x2b8e4768ae186e2 0x2502572c3870dad)) (q (w 0x2b7a573c2cf021e 0x19e430b8a2f1272 0x1b1c33185a695d3 0x95c1c986d695d7) (w 0x196c36d4aed93c2 0xf1447246d98db2 0x241623689048db7 0x81254fc1a5153d))) (q (q (w 0x69c16c4205834a 0xfd61dc83f485b3 0x162a1fcc3b907f1 0xeec252458b877a) (w 0xf661db83d8894b 0xf721edc3b707b5 0x69410143dd876e 0x8260d282088407)) (q (w 0x762103c1a5040d 0x68c0eb41d98346 0x76e0d181da83af 0x29724f9c3b713e5) (w 0xc9c5734a5d8cee 0x2ace2718ab295cf 0x17da2fcc5e10bf1 0x6740f745f78bc2)))) (q (q (q (w 0x7ce0ce81f283df 0xb320f8c19d03e1 0xebc1e742cd833e 0x6f60cd81bc879f) (w 0x184230ac5e30c29 0x178c30946118bc6 0x161e2f285868c27 0x7020dfc19b037d)) (q (w 0x19dc52841c18336 0x277612689dc94a3 0x242a540c2531501 0x1c04008490b8852) (w 0x1bde37b80108e03 0x912008c6ff0021 0x1d6c12246ff8eb2 0x9163af82448eb3))) (q (q (w 0xb323adc7690599 0x1db4166475f8ed6 0x1da63c18418859b 0x10623b5c7850831) (w 0x1e2c20c476d8f12 0x10663c684188f07 0x161a3c2c7ad0b0d 0x1ebc2c347898f62)) (q (w 0x161e3d585868f17 0x1a723c6c7d10d39 0x1f4c34e47ab8faa 0x1a763e5869c8f5b) (w 0x1bfa3a6c7cd0e99 0x1f343b446ff8f9a 0x161e3e685868ed3 0x1c6a34ec7cd0d39))))) (q (q (q (q (w 0x1f3c3a1471b8f9e 0x1e563e787948e87 0x1bda3d7c7cf0f69 0x1f3c3ac46f78f9e) (w 0x1dae3e7876a8eb3 0x1d1238ec7c90e39 0x1f243a847458f92 0x1df63e4877c8ea3)) (q (w 0x1e123adc7c90eb5 0x1f0c3a347858f92 0x1ec63e187c08e8f 0x912008c7c30021) (w 0x1f0c3b642458f86 0x1c363d3870c8edb 0x1c82389c7a70e25 0x1e9c39947218f4e))) (q (q (w 0x1cf63d3873c8e67 0x1e423bfc7a70efd 0x1e9c3cd47918f4e 0x1e963d387a48f37) (w 0x1e0a380c7a70e01 0x1de43bb47838f4e 0x1d2e3bc874a8eef 0x1d5a39ac7790e69)) (q (w 0x1de438747578ef2 0x1c8e3bc87228e1f 0x1c523b7c7790edd 0x1de439f47158ef2) (w 0x1de645480248e7f 0x92211c4230049 0xedc01243bb8776 0x1e9e4108024876f)))) (q (q (q (w 0x923dac8a70049 0xee401243ad875a 0xef61de80248773 0x9220ec41d0049) (w 0x213401244298852 0x1f0e44e80248f83 0x923e4c8910049 0x225401247cb9162)) (q (w 0x1f3e43d80248f9b 0x923e8c8a10049 0x219401247d39132 0x963ff80248fab) (w 0x10b2011c0230859 0x6421647ff904a 0x7e00f842c8033 0x1de2216c83f0ffd))) (q (q (w 0x6a42c54779907e 0x1e9e0cc87a68b17 0xeb23dac83d0f69 0x6a41de43ad9046) (w 0x1e260d08788877b 0x161a3c5c1a10f15 0x6843c245878342 0x1f0640a87c08f0b)) (q (w 0x1f223e1c8330f85 0x21143e547c99052 0x1f3641687cc8f97 0x1f423e7c81d0f9d) (w 0x20c43e947d1906e 0x1f5640c87d48fa7 0x242a012c7f50049 0x6cc53347ff883e)))))) (q (q (q (q (q (w 0x1af42f885a69043 0x12f42868669104b 0x6cc2ce484d8982 0x6cc4b082e490cb) (w 0xda41b5881090f7 0xb1c16289b09123 0xbac17381b1112b 0x7c01188ac9133)) (q (w 0xeda44ec8f10032 0xeaa450c1130212 0x42445648a786d2 0x1a042e148a98226) (w 0xe0a478c1fd1163 0xbe42d182d10bfe 0x175c0e58aaf05fa 0x17f424286409217))) (q (q (w 0x2bbe13b86ca94cf 0x2bc6503838305ed 0xbe2353c6670d4e 0x2bd60e58af385a6) (w 0x12c257bc97312bd 0xf944374af981c2 0x12641f386fa95f7 0xbe257ec4cb099e)) (q (w 0x2c061678aff8392 0x2c0e1b583710ff1 0xeda582c47f0aed 0x2c1e2608927093e) (w 0x1592584c3bf0b2d 0xefc25f4b0b8a1a 0x2c3e02282f4961b 0x26ba540ca8105a2)))) (q (q (q (w 0x166a4d7c4950926 0x35432982fd0356 0xb9a588c4b3095a 0x7a44d84b13930a) (w 0x1a7c36b4b1583c6 0x11413981d8962f 0x1b2c33382f505ee 0x77410a4b198d9e)) (q (w 0xb4454082f69637 0x2c760f385b09503 0x29fa58fc0c302a1 0x66c10a4b2183ce) (w 0xb2c1854b23833a 0x2c9e06a84b0964b 0x2c5a594c50f0959 0x14344bc4b2b8cf6))) (q (q (w 0x2cbe0d582fa965b 0x60a598c6a30d95 0x79c2d94b33812e 0x2cde22686ca966b) (w 0xc3259cc0f90975 0x14342574b3b83ca 0x26d259fc6cd167b 0x1adc47949b581aa)) (q (w 0x1ad25a0c5e10bce 0xb2432c4b438bce 0x2d1e34c86b8968b 0x19ec36e436586ca) (w 0x46c08f88ac9693 0x29ee0918a7a9697 0x2d361d983af0959 0x17843b487b30bf1))))) (q (q (q (q (w 0x85a5a8c25f169f 0xcc2ce4b538356 0x1e3e3b4878e96ab 0x17e25abc20d0611) (w 0x1b844d64b5984be 0x2c5a5aec61716b7 0x17942cc4b5f872e 0x2d8e3708b2a96c3)) (q (w 0xd061a0875b0eb9 0xc3a3adc6550b65 0x13725b2c28104fe 0xa041844b678cf6) (w 0x2d0e2f08b4296d3 0x2dae0ce819b042d 0x27225b6c25d0d79 0x2d1a5b7c5f30796))) (q (q (w 0x1542d94b7186be 0xa0c13f8a7e96e7 0x2dde2c2859896eb 0x2de622d845f0b5d) (w 0x1b5a5b9c05316e5 0x2dee34f83970cf6 0x19225bec3870611 0x16142cb4b7f8c2e)) (q (w 0x2d560da8b549703 0x2e0e21b843b0b39 0x1eea5c2c43b16a1 0x2e1e2f08b590ec6) (w 0x1b625c4c43b0b2d 0x16145b94b8b8c2e 0x2e3e1ac83a6971b 0x2d825c8c5f10d8d)))) (q (q (q (w 0x164432c4b618bc2 0x27fc35b45918d5a 0x2e4e02483b693ff 0x7625cac6b30b39) (w 0xc410b4b978c06 0x8c00f87c29733 0x97c5b64b9b8032 0x2e7630b86dc96db)) (q (w 0x2e4a5cfc2010645 0x10d44e44b938346 0x1a5436e4ba18862 0x17842f285969747) (w 0x12f42238548974b 0x2ea630e89ac974f 0x250a5d5c6170b8d 0x2ebe1be8bad8c06))) (q (q (w 0x2ec604d84830165 0x120c30c83ef08dd 0x1b84498446f8136 0x10c421a88fc9767) (w 0x1e0c3dc85f6976b 0x1b7418b84dc976f 0x2eee2f8864a9773 0x1ae25dec36f1361)) (q (w 0x2c2425f4bbf8d2e 0x2f0630b85c09613 0x2f0e15382ab0ec1 0x1f325e2c6e1175d) (w 0x232c0118019003e 0x2f261c683a6978f 0xea25e5c7730719 0x198c36e4bcd8716)))))))) (q (q (q (q (q (q (q (w 0x1a0c53d84d6979f 0x2ebc4b986d694f7 0x14025e8c69f0dc2 0x124c256416382c6) (w 0x2f561e4840497a7 0x16ca5ebc5850b35 0x79c2c28b2108ba 0x12f422383da97b3)) (q (w 0x540788bdb8976 0x26b41508aec97bb 0x1b225d7cbaf1656 0x2f7e12b89b30c06) (w 0x8625f0c93f0959 0x641ed4be383c2 0x1b4c33185c097cb 0x173c372861717cf))) (q (q (w 0x1b4c33185be97d3 0x2fa430b85bd17d7 0x2b7a5f4c6e50b9e 0x124c5944bed8732) (w 0x126c27084ba9653 0x2fc6090894097df 0x27225f9c6df1285 0x2fcc36585f10a1a)) (q (w 0x11a436e4bf58d3e 0x2fe623c856897ef 0x1b4a5fdc47b0acd 0x68c17a4bfd8bde) (w 0x17ac5fe4bff834e 0x300633382f897fb 0x300e07e83df09b9 0x280a602c51d1119)))) (q (q (q (w 0xeaa603cb1106b2 0xa741014c0986de 0x162a605c5c30b7e 0x3c425e458b8bda) (w 0x2c3e58782f6981b 0xeea547c359151d 0x18743064c0f8946 0x18042a089128c1b)) (q (w 0xadc04c80b29823 0x187c1cc86d49827 0x305e04b80ae982b 0x19c460cc6e50d15) (w 0x100c22d85669837 0x115c4964c1d88e6 0x7ac4f68614983f 0x2dd65ba83a89843))) (q (q (w 0x308e1e185f30b2d 0x100a612cb4d111d 0x2de2613c3b1075e 0x2de42b34c298b0a) (w 0x30b660e892c9857 0xc22617c77f0f71 0xc32618c38b03d6 0x11542d74c3383da)) (q (w 0x30ae615845988b2 0x185261ac3df0805 0x6ac17c4c378f7a 0x2d401c80b29873) (w 0x30f615683aa9877 0x193436e860f0b61 0x170261fc6b90d2a 0x16f633885bf0b7a))))) (q (q (q (q (w 0x16e4620c46907f1 0x19d4274868e9887 0x153420f8546988b 0x2d401c8090883f) (w 0x63450740398166 0x5f414f80a48a8f 0xa7e21280a582fe 0x261a2a6c6ed0d1d)) (q (w 0x19f450b46ed8dce 0x13c433b854c930f 0x311e29e84c08a9b 0x301a624c5fb0d8d) (w 0xf142024c07878a 0x139c08884d69897 0x313e27886ec989b 0x314618f805d028d))) (q (q (w 0x135a629c5f10b2d 0x1f40a54c55822e 0x3166372869298af 0x1dc0c9810d0291) (w 0x1242cf81d898b7 0x51402d814a98bb 0x318655785a498bf 0x762482c9050db9)) (q (w 0x12fa631c2f9140e 0x199c4824c65893a 0x319e54288f8920b 0x31a62ff81d10b45) (w 0x1a32635c6730d19 0x16242d14c6d8b9e 0x11cc391841898df 0x31ce2ea868c98e3)))) (q (q (q (w 0x124447c4c758dca 0x172c2c485a098ef 0x26414880ae98f3 0xa845614c7b8406) (w 0x31f63758c729587 0xc6263fc065040d 0x98c5a74c8183ba 0x17ec4908c7c9907)) (q (w 0x32163388b169243 0x1b6436b8ac313c1 0x281c62e4ac392e6 0x321e1e2859a98bb) (w 0xa5c36c4c898b0a 0x32362a785649917 0x2db41d54c8f8a22 0x13f42574c9186de))) (q (q (w 0x67c18444fd89ee 0x16243374c93833a 0x325e13b8382992b 0x101264cc51d1699) (w 0x223a64dc3af0762 0x32c1d64c9d8962 0x327e25d8a990197 0x1962650c1950af5)) (q (w 0x328e1da83b30586 0x1b62652c52b1699 0xa8c0c14ca78c3e 0x3d40654ca98db2) (w 0x32ae27689268197 0xe2412d82450f19 0xe9c17283ab0716 0x228c40f8369031a)))))) (q (q (q (q (q (w 0x1b1a656c2c3082a 0x165c44d4caf8dc2 0xed41d785f10bf6 0x32ce0c687fc9963) (w 0x142465accb1195d 0x165a284c8af0a0a 0x309a65bc3b5075e 0x327a65cc57908e2)) (q (w 0x15f264fc5050a0e 0x32f63778cbb8916 0x223a64fc4ed193d 0x14243fe8c9f194a) (w 0x29e0538710993f 0x32441d383ab0716 0xdc42b4817516e2 0x225c65987fd0a4a))) (q (q (w 0x228c40f8509193e 0x53443c840d000a 0x324405383aa8a13 0x6341b8856902ea) (w 0x14451881f0a4a 0x19e45ce40a7881a 0x18542db889f0e23 0x327e1da84110762)) (q (w 0xe2c0a680a70ff9 0xec452240a78712 0xdb40b84cbf8766 0x1c6412280eb010e) (w 0x1964656869d0f1a 0xecc1d884cd0606 0x3c00288a3103e 0xe2c0a68415076a)))) (q (q (q (w 0x27b464f40878712 0x5c6451881f055a 0x21e05380870ff9 0x229401185411969) (w 0x150437086ca8d3b 0xeb40ae80190696 0x64c0c1809b0d3a 0xe1c45280870fc2)) (q (w 0x29c4578cbf0d3e 0x21e3fe818d111e 0x19643c687b1193d 0x1a7c2668303060e) (w 0xe240438c99115e 0xecc1d883870716 0x1ff2043c415076a 0x223c61280a78a3e))) (q (q (w 0x27b634f8cb48d3b 0x1c8404480eb02e5 0x207c5e182af0e26 0x103400780051146) (w 0xb44169815c82e7 0x5cc425833105ee 0x1ff41b4835d10c6 0xd6412e89ed0a1a)) (q (w 0x129c0a683a70752 0x72c17e40cb8196 0x185c36941738662 0x32c34e47138cf2) (w 0x21e42848cb3010e 0x2db413f89a293db 0xb9c34c818d0aba 0x271432c83a7074a))))) (q (q (q (q (w 0x207c1d982c306d6 0xed400780051146 0x327e2af8c269347 0x327c1d383710ff9) (w 0x21c4f688af0992 0x21e428483b30762 0x30942868bb2810f 0x22bc1d383590196)) (q (w 0x27b619f8b448197 0x327e24d84e31231 0x224c0658c99111e 0x32645b188ae8197) (w 0x32c1c38c9f111e 0x21c44988971966 0x1332043c509112e 0x1012065c3b30762))) (q (q (w 0xebc1d88cb380da 0x15f42388402996b 0x6541d783b10dd2 0x1e943d64cc1810e) (w 0xe2418185530cb2 0x32940b68169074e 0xecc2088971184a 0x223c20a83b5075e)) (q (w 0x3092662c4c91987 0x1b62663c50d09da 0x641d64cc98c3a 0x333623f8ccb8046) (w 0x262a667c8a50882 0x331c6678cd18dd2 0x21e28480871982 0x384284c36905cd)))) (q (q (q (w 0x60a663c2c31983 0x271a667c57f08ce 0x75a669c3b5075e 0x188c2e34cd584e6) (w 0xed41d88b3499af 0x33362428ccc99b3 0xe9a66dcacd113d 0x1a5432c4cdd86d2)) (q (w 0x338634f8c1499bf 0x338e33a84e109ad 0x33960c980810281 0x12f2642c6df1909) (w 0x12ea673c4bb088e 0x27ec3f04ba7974e 0x1f82675c07d19d3 0x33ae03e8ceb031e))) (q (q (w 0xe9a676cc99112d 0x183c2d74cef86d6 0x33ce15783a899e3 0x296a666c8a51999) (w 0x19c43454cf58b96 0x19c26b4cf78dce 0xfc426a4cf989a6 0x14fc00f811f823e)) (q (w 0x33f666c884a99f7 0x19d424d84e119f1 0x1394378868a99ff 0xf642d24d018cea) (w 0x341603284d89a07 0x223c1d783b3164d 0x6ac06a884c9a0f 0xb9a684c2e505ce))))))) (q (q (q (q (q (q (w 0xd3c49c4d0b81aa 0x2c40c180b504da 0x1b43f08193012e 0x309c202847108f6) (w 0xebc45288230762 0x142249cc0cb01fa 0x2c9c0a14d0d8586 0x1a72687c3af0766)) (q (w 0x24e44494d11993e 0x32e249cc0871a22 0x14f42768cb9832a 0x32a688c939112e) (w 0x1ff41d983b1198a 0x331649c88791a22 0x344632d866519f1 0x65467d86e30af5))) (q (q (w 0x343267dc4e7114a 0x19ec67c4d1381aa 0x139c67d85071a2b 0x225c0438cc51126) (w 0x32c4494cc59272 0x345e07e811519f7 0x3dc4318b031321 0x50c68780d5111e)) (q (w 0x654687cd17196a 0x223c65287fc9a33 0x24e444b8d1909da 0x21e40438cc5115e) (w 0x24e61bb87fc810f 0x24a40658cc30ff9 0x139c44985590762 0x329643c84ed111e)))) (q (q (q (w 0x326a661c1cb05f1 0x7c6664cc580e6 0x32e66528cb8999b 0x34a67eccfd113d) (w 0x42c07682d30946 0x332e00f8cca9a33 0x33f62e485d719f9 0x333268dc1890755)) (q (w 0x3092666c47f114a 0x333268ec50d0a6a 0x1ba42bf4ccd8882 0x32e46528d1d199a) (w 0x22946654ca5832a 0x332e14986469973 0x33ea666c5890b49 0x327267dc0fd0222))) (q (q (w 0x142a64ec0d501ee 0x119436c4d1d8d4a 0x119c05680a49a3f 0x2b60be814300b2) (w 0x1a3a690c1950af1 0x128467c4d238666 0x349607783ac99f3 0x1322693c36b0d79)) (q (w 0xb92694c3b30762 0xe1c0bf4d2b86d6 0x349607a8d249a5b 0x2eba697c6e119c1) (w 0x6ac2d44baf8dc2 0x3541458cfd1a63 0x21e455984bd10c6 0x190a699c49b09c6))))) (q (q (q (q (w 0x32b465146218c42 0x21e43558ca5112e 0x108c68b84d4995b 0x208c65688631a32) (w 0x33f443c4cad810e 0x34d60c688a69a2f 0x191468c82a510c6 0xfc42348463075a)) (q (w 0x34cc1eb8d17195a 0x329444b80870bf6 0x14e465c84e30ffa 0x11bc44f4cad8a82) (w 0x1eec387807519b2 0x98c23d85f90fc2 0x165c64d859b184e 0xed41d7800b000a))) (q (q (w 0x21e46528897081a 0x82c2ee440d8d56 0x32b4206889a88df 0x10362a085391972) (w 0x191c387c35913c9 0x1874238855f0d92 0x17c461386e10d3e 0x345c44d85970992)) (q (w 0xed41d783b30762 0x1902656cca5112e 0x100c23886e10c3a 0x32b41d783b11962) (w 0x32c60c683a6995b 0x32b44494d17870e 0x150429c8cb9081a 0x45408583ac881b)))) (q (q (q (w 0x16bc0dc8c20995b 0x19642cd8699159a 0x207c1d984110762 0xb0c1da83af1146) (w 0xe1c4d14c2190f2 0x329444b86dd1347 0x227c30b86790d2a 0x308643c8ca31842)) (q (w 0x1324651cc9f1125 0xecc1d88c211a67 0x308620688af094e 0x34ca69bc61d0c91) (w 0x2652699c3b30762 0x19ec26b8cad01ea 0x225a4cac4e30936 0x268e43c8ca51346))) (q (q (w 0x32b60c3819319d1 0x32c07e89a302fe 0x21c69989951126 0x129c2868ca5112e) (w 0x308444d840d115e 0xf5c68783ac932b 0x21c68c84e310f2 0x4440a14c219566)) (q (w 0x33a401f83da99d3 0x126c5598ce71842 0x224c0c384e319d3 0xecc1d884c90aca) (w 0x343e07b8ca5112e 0x225c65680f719d1 0xc1c0b84cad994a 0xe9c1d586950716)))))) (q (q (q (q (q (w 0xd941b886b91a2e 0x61c0c987e10ffa 0x21e465288970196 0xeb424f870682e3) (w 0x5f40a1805919d6 0x224c06580fd02e2 0x329444b8087195a 0x33144254cad81ee)) (q (w 0x25c0a087e10662 0x33143f0405980b2 0x12c198808b1096 0xeb467581cf0282) (w 0xe4c12b870700b2 0x3f40bf817d0732 0x12dc44980cb02e2 0x3dc65684e3096a))) (q (q (w 0x2294411899510c6 0x14346528897010e 0xeb2206c40d115e 0x134a25ac07b00fe) (w 0x347c32344b787f2 0x1034256888e932b 0x10361d783b30a1a 0x72c11a8af50969)) (q (w 0x80c2e04cc58662 0x19e430b809900b2 0x224c06580fd02fa 0x64c44f8c210b12) (w 0x3dc043884b19b2 0x100c23d87e119fa 0x225c1d883af10f2 0xafc6624059994a)))) (q (q (q (w 0x100c23d87e100b2 0xebc1d880f719fa 0x166652889710f2 0x33b2610c51d0959) (w 0x157c1d34cc5994a 0x1a6437f8c270716 0xbf43a083590d72 0x207c1058331037a)) (q (w 0x3dc16d80051146 0x165c2fa859b0356 0x16444d83af076a 0x329444b88791a1e) (w 0xea20deccc5111e 0x32c10980fd1a5a 0x224c64d855f02e2 0x212c65684e3184e))) (q (q (w 0x166c0438d0f037a 0xebc1da8ca5112e 0x331444780591136 0x158410983aa82e3) (w 0x329444b8c271936 0xb0417c83311096 0x6ac0b885910d66 0xebc1d9859b0b2e)) (q (w 0x16444d80f7076a 0x1664578cc5111e 0x218c06a89391321 0x5c6457887900b2) (w 0x50c07e80cb1945 0x1b423d87e10326 0xebc1d88c9b0806 0x329444b8c99111e))))) (q (q (q (q (w 0x5fa0b8c171115e 0x1f8407e81931346 0x224c23d80cb0992 0xec40b884e3184e) (w 0x326444780870766 0x225c457805910c6 0x17c465b4059994a 0x10343708912810f)) (q (w 0x21e043817180b2 0x6f607b84e312b9 0x5c2043c0871135 0x16602c80870bf6) (w 0x1ff2043c4a109ad 0x1036431817195f2 0x169444783ad03aa 0x19a424d84a307e2))) (q (q (w 0xebc1d984d709aa 0xfc602c8683022e 0x21e60c38a0f0ff9 0x45c1f880871971) (w 0x290a1f8c0590d06 0x24e602c81170d06 0x135c2fe86690b41 0x164341811707e2)) (q (w 0x169401e83ac87e3 0xc6433582d700ba 0x16824aec059063a 0x268e33485a519aa) (w 0x283e1d783b302e1 0x14f41068d35112d 0x1aec44f88af0b66 0x16a42d285f10b12)))) (q (q (q (w 0xb9c17586510356 0xda428683b50762 0x12f425c80d50ffa 0xcac4258a0f111e) (w 0x1aee02c832710c6 0x14f445788910d79 0x1b042a44ca58a1a 0x113465289730dae)) (q (w 0x3d40e985f10982 0x12744d185a50b42 0x1aec32f86650cd2 0xcac4318a0f111e) (w 0x1644528823064e 0x169406a89d883a7 0x2574160866b028e 0x3f433e83971282))) (q (q (w 0x1641d983b1099a 0x74e1f8889303a6 0x218c1f8cae700b1 0xecc64e41d383a6) (w 0x7f411846bb875e 0x268e0898c5092bb 0x51a4ecc1dd0b65 0xecc64d806d164e)) (q (w 0x45c49c888f075e 0x64c3f0493980b2 0x326c03680730292 0x29140e985d71096) (w 0xecc1d889391126 0x45c266889283a7 0x24e61d983b101fa 0xe92628c3970645))))))))) (q (q (q (q (q (q (q (q (w 0x8041918c9d870e 0x84c2d9889f0d02 0xb9c17582c1041e 0x3d41d687fd06d2) (w 0x64c0a180d501de 0x326c03680730fc2 0xcac42583b50762 0x1640e9832710c6)) (q (w 0x32b60c783aa994b 0xecc6528171111d 0x74c1938863075e 0x5c602c893900b2) (w 0x10442a987270205 0xbfc20a800f0016 0xec426684c900b2 0x225c27388930766))) (q (q (w 0x1056238857c83a7 0x28bc2ff81ff04ad 0x208c30b85a10b82 0x162402c8681114a) (w 0x3540a047278b92 0x1cc3f084b1032e 0x32de3778952994b 0x7bc03a870d0ea9)) (q (w 0x2c00282110152 0x32ba002c05905fe 0x22bc386c69f0bf6 0x309428681d31932) (w 0xa2430a41d3894e 0x1ec42d985af184b 0xec426681030e52 0x3c00583b30822)))) (q (q (q (w 0x224c02c82ff076a 0x74e0e9888f09c6 0x5c2208c67d1421 0x5c6393889f03a6) (w 0x336a393c6df0d1d 0x212c657c1dd03fa 0x3f44318cd3127a 0xecc1d884cd07e2)) (q (w 0x5c444d83f180b2 0x1a0430b89b8998b 0x1a3a4dcc89f00b2 0x14345c84cd589de) (w 0x334c4254b918b2e 0x3314193832b10c6 0x33160b8889b00b2 0x45c34184e31485))) (q (q (w 0x1a746628ca29487 0x3316157821a9947 0x309a66cccfb0291 0x1ff44538c9b0152) (w 0x225c0c381970fc2 0x1b466c4cdb9946 0x50266cccdb1936 0x336c67d806d164e)) (q (w 0xecc276888f1936 0x33646518897075e 0x33661b5887a964f 0x2c9c1958cdb9096) (w 0x5c444d8059075e 0x14fc30586c6964f 0x26b44b984691972 0x229441186e31656))))) (q (q (q (q (w 0x128433280590d06 0x328c44b8b27115e 0x313402c811709aa 0x1643418ca3112e) (w 0x2c9e29e84b88c17 0x32e629e86e31225 0x334c425832b1245 0x328c44b8059196a)) (q (w 0x224c65f81711136 0x283c447460b8c16 0x225c30584ed141f 0x7f418f460b9946) (w 0x32fe07b82f89947 0xebc35d8c390b35 0xb3c0b8889b076a 0x1643058863064e))) (q (q (w 0x182e0ca814482e3 0x1aee01f8047028d 0x52261ccc9d0631 0x336c4314cb5996a) (w 0x1641d783270656 0xa240028c3899b7 0x16bc2d98c2703ba 0xec42e8889f1936)) (q (w 0x32ba002c059076a 0xe9261cc0590762 0xc641168387054a 0xebc2cd81ab1872) (w 0x212c0028059076a 0x224a002ccdb19a6 0x3dc1c7868307e2 0x2294411800510c6)))) (q (q (q (w 0x2592002ccdb00b2 0xdac1b888631296 0xfc61ac84a700b2 0xb9a002ccdb000a) (w 0x218c18e89658582 0xe9c06a80f7070e 0x16464d806d028e 0x226c0e989b89873)) (q (w 0x61c61c4005800a 0x19f41f88005196a 0x19f402c400580b2 0x227c1c38b9e87e3) (w 0x84c16085b3074a 0x349417582e7041e 0xdac1da83b101aa 0x212c64d832710c6))) (q (q (w 0x50c02c80050656 0x1f840c9806d07e2 0xcac4258c9b00e6 0xeaa1f8c00500b2) (w 0x157c3818b711786 0x32c26481030ab6 0x13b427188971126 0x212c1b58c2707e2)) (q (w 0x14193832b10c6 0x228c40f83b30762 0x16417f800f0016 0x16433e8b16800b) (w 0xe5c00288af0dc2 0x1602c893900b2 0x95a005c5cf12e9 0xc7c18c82d50542)))))) (q (q (q (q (q (w 0x229441181fd038e 0x21e40a0400f80b2 0x12b461380d50ab6 0xecc64d806d0962) (w 0x32e002888f075e 0x5c441180591142 0x326c0368ca487e3 0x1444783af0766)) (q (w 0x208c02c88a110f3 0xfc61f8889702e2 0x3c16b84b50461 0x212c0fe85c1063e) (w 0x5c441188a107e2 0x3e2c480590d02 0x1244ae88791095 0x1640b8800f007e))) (q (q (w 0x3c0658896801f 0x512007c0591272 0xabc1d140cb83a6 0x65c3fe87e102da) (w 0x29c44b41d3830e 0x32c18c838703a6 0x12b42d980d503ba 0xecc1d88cfb0962)) (q (w 0x223c02c83b5075e 0x1434e40a7800a 0x72c07682f883a7 0x12d60028d0687e3) (w 0x228425a81950195 0x227c0b880591046 0x32e0e98897001e 0xfc02489d90461)))) (q (q (q (w 0x212c0b883b50762 0x32c007889f014e 0x227a065c5d7001f 0x32c42580a70b92) (w 0x26fc02c400f801e 0x3c1ee804713e6 0xecc2068171000a 0x3e002888f075e)) (q (w 0x29e33e860f142d 0xc9c4318005141d 0x7ca002c00f00b2 0x1e443aa400f8ea2) (w 0x19f462840cb88fa 0xc940e589be82e3 0x106c23f860c83a7 0x243c18643b18dd2))) (q (q (w 0x6401187c887bb 0x1f22206c8bd003e 0x303a25ac0ed01e6 0x19fc26a84d707e6) (w 0xe2405d89b08c1b 0x1a761848c31061a 0x1f860e582d105e9 0x21e60fc82b50465)) (q (w 0x133244dc6810635 0x19e42df489f8922 0x10ec27b84189143 0x24e634089cc9147) (w 0x185c2e2c6790b89 0x25d602481d692bb 0x168c4dcc5a104e2 0x254c3638663139b))))) (q (q (q (q (w 0x7ba4ecc6eb0bf6 0x27ce2d785b30512 0x1c12478c58911e1 0x280a507c0db01c6) (w 0x3c43834b9f8a3a 0x12844be4c0f893e 0xd3c0ae4c278a6e 0x314637186d69873)) (q (w 0x95a4c3c973130d 0x1b2c36382770692 0x225644a82e69937 0x5f2652c67b14f1) (w 0xdd435c4caf9872 0x336e2798144996b 0x1324674c3fb0ac5 0x33ae248851d1406))) (q (q (w 0xb0c16380350df1 0x1be625582e705d6 0x33b608b84e709a9 0x6fa478c5cd11e1) (w 0x1c043a281011676 0x1af267dc7610eba 0xdd41728cfd84c6 0xc3402b84cc9a0f)) (q (w 0xf942d94d0f8202 0x20ec0cc838e9a33 0x34962488aa69077 0x3462696c3df099d) (w 0x2aaa68cc1a1033a 0x45c26c4d3389de 0x2bfe07c8afe9a6b 0x2c0269cc121063d)))) (q (q (q (w 0x20aa69dc32501e6 0x20d43418d3d9a32 0x14ac6034d3f8d02 0x34fc087883a9a83) (w 0x3cc3d3483b864a 0x7ec41d87a781da 0xb3c69f810f063e 0xdc41d3483b864a)) (q (w 0x2a1e0ff8a869a87 0x351624581970169 0x20bc28f83fd0965 0x16cc15787d91a8a) (w 0x18441387f3106a 0x3543d380f70402 0x1b459182a50342 0x204c0cd819d042e))) (q (q (w 0xc9c167831f1076 0x61c4e083a68f4f 0xc841c387a70282 0x67410b806d059e) (w 0xc9c41d88130336 0x20ee68c88348f4f 0x1e9e0878d3f0f4d 0x15fa69fc66d05f1)) (q (w 0x1b5a6a3c1970916 0xe1c5954d498cf2 0x185c33c8a169a97 0xe1c5958d3c9a9b) (w 0x34f63d3881b1926 0x20d46a683871925 0x1b843d3881b1a7a 0x353e1998c449a7b))))))) (q (q (q (q (q (q (w 0x28c26a8c60f0db1 0x11241ec4d538bb6 0x355e33284dc9aab 0x198465f4d598dba) (w 0x19c45184a35946a 0x11ec29285689ab7 0x33943ec87f31abb 0x358628e89149abf)) (q (w 0x210c06a80f7104e 0x63c6af4d639a7a 0x3f41988ce50fb2 0x206c69e8843061a) (w 0x1f660cf819d0f4e 0x67c2628cdf0db9 0x17dc35b44c58342 0x166c3dc864f19bf))) (q (q (w 0x100428887830992 0x1594239847707fe 0xe6c30b84c50ace 0x2dac5918835073e) (w 0x358c3ec88131a32 0x207c11c81a10336 0xe1c0cf830d1072 0x67469e88431926)) (q (w 0x339211cc7a71036 0x19e441d43ff8662 0x2e2c41a42398472 0x324c1c38d190dd2) (w 0x8e441787a71036 0xf7c33d8d588473 0x16cc07e83870c1e 0x20d41868c930b62)))) (q (q (q (w 0x206c0d0819f033a 0x131611c882b0f4e 0x15942b484570aad 0x196435c8493073a) (w 0x1ea428e8b9d0d2a 0x41464f872d104e 0x20bc1868c93070e 0x34004819f033a)) (q (w 0x206c69e88430342 0x20ac262867f0f4e 0x1b410b40098472 0x3cc19881431026) (w 0x654088860d152e 0x13140cd8199033a 0x2411c882b09ce 0x364d286148013))) (q (q (w 0x17040ccc4691435 0x44c03d8140833b 0x8e61ef8a448343 0x16f2262c7770831) (w 0x19c434645578c2e 0x1dde33b8a528e5b 0x1fca2a6c32f0a99 0x199425f47a786d2)) (q (w 0x1fce06a8a608fb3 0xb9400487a7102d 0x67c00488170336 0x66e21985328013) (w 0x31b20cfc681150d 0x173c2ab47a78dca 0x204e1ac8b2c8aaf 0x192a40bc04907b1))))) (q (q (q (q (w 0x1e2a40dc601090a 0xed43c2478b876a 0x1e261da87888f0b 0x338a1dac3b50b0d) (w 0x1b846a645878936 0x12d607b84b4903f 0x1e9a393c6710e4d 0xc9458047a78cf2)) (q (w 0x20ae3748b04904f 0x2482417c67917d1 0x174443c48358dd6 0x20ee2f088a29073) (w 0x28d21f8c33107e1 0xcac0d048438666 0x1ffe29c87fe8343 0x2dba353c69f0d4d))) (q (q (w 0x109c1d848798a4e 0x228e07b8b068763 0x2ee2490c67d17a1 0x19f456149a58d06) (w 0x291636f8bf4946b 0xfc2529c67118e9 0x127c5ee43f185a6 0x2a1e2198ba094c3)) (q (w 0x2ed24ecc5d513b1 0x19ec5d74a978a4e 0x2c060d9828a9587 0x2c16287851b0831) (w 0x21924e3c585138d 0x204e43d89e91026 0xcec05d8b731361 0x85417482e50502)))) (q (q (q (w 0x79c16189c5061a 0x97417249b18012 0x79c16189b1042a 0x97401482e884bb) (w 0x97617f80590586 0x79c10b8b210bc6 0x6ec17449b18b0a 0x2c8e24889e8960f)) (q (w 0x32ea596c6e31359 0x2cf43634b6b8dd2 0x2dbe6978aec967b 0x1b3a5c5c1e70619) (w 0xca44ab4ba18892 0x2aac62e8cbe92af 0x3dc347865f0cc2 0x205a555c4ef0666))) (q (q (w 0x2ed62d18baf888e 0x20d62fd88350b42 0x27a42588a0f1609 0x19f45af4bb98012) (w 0x2f464e185b096bf 0xf6a5eec2830502 0x16ba5f4c0490b3e 0x31762c28bf587ca)) (q (w 0x1324201848f1619 0x2e6e4708b9a961b 0x31b634f867d0cdd 0x31d629b853f1735) (w 0x187c13b8c9b15bd 0x31d44a386c7135a 0x1a7c41988e11752 0x324e2738d4698eb)))))) (q (q (q (q (q (w 0x7ba65dc653095d 0x2b9c4464ce3809e 0x3ea69ec8771a33 0x154a07dc01b0026) (w 0x13726a3c76b0f3e 0x612250c67b0942 0xb2c186418582ba 0x27c42564d4d81fe)) (q (w 0xcc5de49f18a4e 0x2425784ad0d72 0x1bcc38c80e4977b 0x115c2034d5f8012) (w 0x702494c3e11252 0x1d040e04d6384b6 0x315e0798c569acb 0x359e08580ed0289))) (q (q (w 0x8aa6b4c6250db9 0x4243e94d6b83ee 0x43408387d29adb 0x171c2f58a769adf) (w 0x98c2fc4a778cf2 0x35c6329859b0b2e 0x35ce07f81011abd 0x4126bac36f0d71)) (q (w 0x35de185830900a6 0x2bd60788af514c1 0x16e02d805f09a9 0x8400a811b0c19) (w 0x121c24080188237 0x35e63718b5e890f 0x15926bdc669097d 0x22626bec5670866)))) (q (q (q (w 0x2458a48998012 0x1bce00486f2962b 0x1bda008c0090021 0x244d746f78012) (w 0x1c160048704935f 0x1c0237dc0090df5 0x243b047018012 0x1d8e00487628ec3)) (q (w 0x1bfa3aec0090eb9 0x243ac46ff8012 0x91600482448eb3 0x255257ec00915f9) (w 0x241a049558012 0x2f0e0048bc28683 0x1a725c3c009170d 0x2437c469d8012))) (q (q (w 0x225600488948df3 0x33ea507c009141d 0x11c432540098012 0x11cc4aa4cfb854a) (w 0x13bc27188cc9aff 0x360e27488b29b03 0x3616380875503e1 0x1e626c3c32b1119)) (q (w 0x1c043b04d898eda 0x1c043aa81ee9b17 0x16ca6c6c0bb16e6 0x1bec3df4d8f87d2) (w 0x1a146c08d829b23 0x364e483831e9b07 0x365646281b310a1 0x19126cbc47b0fe1))))) (q (q (q (q (w 0x1d226ccc27304d2 0x7ba6cdc1bf0e02 0x28e20f7c75d0ea2 0x7c3e94d9d8ce2) (w 0x367e46b80230032 0x11546d0c7050831 0xeac1c48bc29b47 0xf842014da5874e)) (q (w 0x19542d84da788e6 0x111c5d04da9861a 0x36ae0d982e89743 0x1a6434b85f312a9) (w 0x27da6d6c6b90d7a 0x5724fbc5c5034a 0x50a6d7c0d10a0e 0x14ba6d8c11500b6))) (q (q (w 0x1352297c7690f26 0x366a306c60d07f2 0x36ce17282e70062 0xf941f38a0f0f11) (w 0x252637b89489b6b 0x93e123824f06fd 0xb925e5c2451795 0xc944fa4db78372)) (q (w 0x36ee05d8d5e9b73 0x36f62a8854f0f0d 0xc6457b81f513a5 0x14ac0708a2c93a7) (w 0x3cc1938ac09b7f 0x113422185789b83 0x371633d8bfc9b87 0x3646e3c3c11b41)))) (q (q (q (w 0x124453484ad01be 0x328a6e4c3e707c2 0x3e425f4ca38d02 0x37360fe85c69b97) (w 0x373e2f485ef0d91 0x10842d088170b45 0x171a6e8c5ed0bd2 0x17c50d4dd383ba)) (q (w 0x375e2e485c09bab 0x16fa6ecc1b30435 0x17b42f585c100d2 0x354534880c9bb7) (w 0x524064814a9bbb 0x37860f389c49bbf 0x15a253ec1ab14f9 0x126c25b4de38316))) (q (q (w 0x8626f2c67519fe 0x31fc18e4de783ce 0x3d40a54c7f8636 0x17a42f786c69bd3) (w 0x168c4ba85a09bd7 0x17b42f4824d12eb 0x3f444f88bc9bdb 0x37c624c86589bdf)) (q (w 0x15a26f9c0ff0995 0x3cc3bc4df58a1a 0x1941014df781da 0x37ee36688f49bf3) (w 0x17b42f7848f0cdd 0x37fe08b81489bfb 0x28462f585ef1421 0x21cc0d98ded11c1)))))))) (q (q (q (q (q (q (q (w 0x25242664ded864e 0x380e6ed8a1a9c03 0xea2702c18d1019 0x1b74703c387054a) (w 0x38142f585ef0cf2 0x25142d14e0991ae 0x17a412a825111c2 0xdc440649458bda)) (q (w 0xe1c706c3a51c17 0x19e459686dd11ea 0x382415285eb0bde 0x383e1b4880c9c13) (w 0x17bc1c386790db9 0x383c4394e118bd6 0x25ee4bd84d69c27 0x17b42f586811b99))) (q (q (w 0x38563268bf49b9b 0x22f447a8491167d 0x203406a80f706e2 0x17a42f7833105ee) (w 0x41c3bc4b3f86b2 0x2bfc1128141021a 0x8961988cbf01ee 0x23a41128d251179)) (q (w 0x2cfc1d581871c12 0x19ec4658661054a 0x8941838ace844b 0x19f4444867b1196) (w 0x89670488e9128a 0xa941128b3f0749 0x89633d88cb0cc2 0x1e342a9855d1b59)))) (q (q (q (w 0x132c32c83eb09fe 0x7b437d8499099a 0x1d742c288a5061a 0x177c3ac879f048a) (w 0x404183869c928b 0xe240dc81bb128a 0xe941d582e505ce 0x30c415288a50bbe)) (q (w 0x383c70488e90586 0x6ac70782e4928b 0xb0c4a288e10b46 0x232c444822510e6) (w 0x17b42f4867b0cfa 0xf8c22c8402844b 0x385e1c58954928b 0x38662f585ef0db9))) (q (q (w 0x383c1d28e1b870e 0x1b7270ec225054a 0x89470c4e1f870e 0x2a9a64ec2a5193a) (w 0xb3c18f8dfd01fa 0x232c70488e9064a 0x50417682309bfb 0xc2c0c380fd0662)) (q (w 0x2cfc16082a50752 0x232c64e8dfd1112 0xbb61128e1d10e6 0x8a401d807b0ef1) (w 0x8a470d82ec8453 0x32741ac8b3f05a6 0x387443982251196 0x235c1988aa28453))))) (q (q (q (q (w 0x502176c187031a 0x4441764aa38222 0x386c1d48873101a 0x8a470e8225054a) (w 0x62404087ec8453 0x8a470d83a9101a 0x386a112c2a5044a 0x1b7c1c242298cf6)) (q (w 0xd9c3b142ed8ce2 0xe0c17a438586b6 0xb141638b14967f 0x37f63418c4c993b) (w 0x271a70cc36f12a9 0xb3c7094e1b878a 0x387637b894e9c27 0x37b642d8ded0631))) (q (q (w 0xb0470982e510e5 0x37b418c8323064e 0x19f41128397021e 0x232c56788e09bdb) (w 0x17b42f4867b0b46 0x1bdc1f2894e9c27 0xc2432a82cb0b66 0x23a44528387061e)) (q (w 0x319a4a7c8891c12 0x253c36e4c6787ca 0x6ac03780711c26 0x22240f382150432) (w 0xa942f585ef1bda 0x89470488e910b6 0xfb40808a9c844b 0x37b60f38c66929f)))) (q (q (q (w 0x1ad2709c7450eb9 0x37ba710c6970a2a 0x37be0a5814109da 0x1b5a112c63f0449) (w 0x23d2711c67d072e 0xe941ac8dcf1c16 0xe1c36c4dcf854a 0xc22713c5eb1c4b)) (q (w 0x1b4a3adc1e70eb6 0xa947064e298cfa 0x1b22706c2251c4e 0x17bc1d28e2b86b2) (w 0x89471382a50bd2 0x3112112ce0d11ea 0x44426a4c45865e 0x38b606d89489c1b))) (q (q (w 0x2692682c0691a09 0x17bc682820907f2 0x89421382510bd6 0x138c24d867b1c12) (w 0x1b745be8888934b 0x7742f585ef1422 0x8742d14d05844a 0x341433e82050446)) (q (w 0x2b3c2d988e10caa 0x7742f685e904a2 0x382447483e5044a 0x232a4d2c9a51196) (w 0x373a682c4e707ca 0x373e46b86e91c4e 0x4c0d583d90b4d 0x88c42d8207042a)))))) (q (q (q (q (q (w 0x17b42f4842104a2 0x382411281dd054a 0x6ac1724223934a 0x26941118dd09c5f) (w 0x1c2c0c780748447 0x11dc37b83ab0812 0x6ec4d784951c1e 0xf141f4859b1772)) (q (w 0xa9445285df0416 0x11742c289a5117a 0x23846e78acd14fe 0x77470488e90446) (w 0xa944e8885b044a 0x88c470822503ba 0x143428e8dfa9ba3 0x17bc17e80d513ce))) (q (q (w 0x23844d288bd0bd2 0x37444398dcf0446 0x876112821d0442 0x8741ac8e050755) (w 0x185210ecdcf054a 0xa3419d87630f8e 0x6bc70283ab0752 0x177c10e885b042a)) (q (w 0x2b3453f845d054a 0x23a411188e11b9e 0x87611281dd1c12 0xbda111c1b316ed) (w 0x6ac175422581ee 0x23e43298bf48677 0x373e24884ac934b 0x23e26e8c3c50b2d)))) (q (q (q (w 0x79c5674dfb8cae 0x38c62868b229c13 0xfe2719c1e71579 0xf142584e3580c6) (w 0x38e628e8c069c6f 0xc2271dc2c505c9 0x2e343804e3d8592 0xf1428a8bd2971b)) (q (w 0x38fe37f87b297a7 0x86a720c7011785 0x11f2721c1af0556 0xf342cd478f8f1e) (w 0xfb45664e45836a 0x10dc2b44e4783d2 0x15a2724c4770812 0x392e23b83c31712))) (q (q (w 0x1bea726c6f70ec9 0x23a2727c75d03ca 0x13dc35a4e5183ce 0xd8c35b4e538d2e) (w 0x14f46f54e558d32 0x14341ac86ce9bd7 0x284272bc4af05ce 0x19c50d4a118cfa)) (q (w 0x17bc3718e289cb3 0x5441a34e298bd6 0x396e1e1840282a3 0x23a272ec51b0ad1) (w 0x177c6a34dcd9b9a 0xd0c0a94e5f914a 0xd0e3ac874e82a7 0x29ba730c387074d))))) (q (q (q (q (w 0x397c474845b08be 0xd0c0f84e5f9c22 0x398e0c483a68687 0x74c4704e658fda) (w 0x7740fd8acd1bee 0x40401586fa83a7 0x399e6a682150432 0x22f2734c49113e1)) (q (w 0x395a6eec0f71bba 0x395e16185e90922 0x17ac2f786ef15a1 0x37da568c21d0bd2) (w 0x37de0a2814900f6 0x37361ef8d051b99 0x16ea735c5eb1659 0xabc3f686e90916))) (q (q (w 0x1b402e8219040e 0x77410e85e904a2 0x15d45fe45bb90b6 0x328c0e988e88aeb) (w 0xc7c0a085bb1b9a 0x74e33e82cf064e 0x286c474831714ed 0x3f40898aa70dba)) (q (w 0x23d46ee857503a6 0x17bc126867d1cd6 0x109c12a883f0bd6 0x22f424884c30bda) (w 0xf943ad41d389da 0x1b4c33c88e9062f 0x22242f585ef1c4e 0x2ff642d86e90aeb)))) (q (q (q (w 0x102423886e90c8d 0x1de41f888e1078a 0x17ac036807b00fe 0xc3a6e6c21d0bd2) (w 0x23a47088a7703ba 0x37bc07e83df1a0a 0x2ff41988dcd0282 0x2b4447a8ddd032a)) (q (w 0x13b445e81d31112 0x17b412a883f049a 0x3f41988df683a7 0x23a42ba8aa710b6) (w 0x38a40ca8b2d0cf2 0x1b8c6f588bd0922 0x29f447045758bd6 0xf945678217080a))) (q (q (w 0x37542e388e903ce 0x17b42f484270bd6 0x85a53ec06d0986 0x23a40f38383165e) (w 0x16ec53e86610cf2 0x377412a824d00da 0x2b9c444857511ea 0x6546ee814310b6)) (q (w 0x39422ddc57511ea 0xe1c54f830f0b8e 0x17b42f585ef0dba 0x397a54fc0fd10b6) (w 0x19445de8e690a2a 0xc3c18683890716 0x23a40f383ed1a9a 0x227c1ef8a9f0cf2))))))) (q (q (q (q (q (q (w 0x22942ef849111f6 0x171a54fc0fd10b6 0x17b421385eb1cb2 0x79c70f830e95a3) (w 0x17ac2f78ad111d2 0x28aa568c0fd0986 0x79c406830d06e2 0x19e425d88e90a1a)) (q (w 0x22f46fc8ad10cbe 0x216c2dd80fd153e 0x15d447a8ddd04a2 0x235c0e98ae71112) (w 0x373457a88bc8b77 0x317c0a5807f0ef2 0x37740ca85bb0662 0x235c0e9857511ea))) (q (q (w 0x15d637486d283a7 0x22f472b80e11019 0x39922ddc6e31bd6 0x1ba4323848b1c4e) (w 0x16ec47a836b101a 0x17a42f58a111112 0x74c43988d7043a 0x232c3748dc483a7)) (q (w 0x21ea0e9c8d703a6 0xabc45345bb878a 0x2a7e0f38d4c91af 0x101a568c8e90012) (w 0x380c2df4b2f80e6 0x2ff670281d2977b 0x2034682c18d0ad1 0x191c36384710a1a)))) (q (q (q (w 0x17a42f585ef0dc2 0x29da6e2c1d3043a 0x9340ee83071a5a 0x34b62f68255107e) (w 0x6bc47085c90b45 0x6ac01587010ec2 0xf7410a82190202 0x17a42ef8d2d1a9a)) (q (w 0xe2c1c488a50bda 0x23a21eeca111112 0xe7c1ee88e19bda 0x1e0a1eeca111112) (w 0x159c6be851108e6 0x177c1ee8da50aca 0x74c5088889114a 0xac1318d8a87bb))) (q (q (w 0x15746f382150d7a 0x74c45285df073e 0x23a40f3838b0712 0x10d435e4d2d9c22) (w 0x36943c185210ad2 0x79c4a78d4d1a5a 0x15442a78e1111d2 0x222445285df07ba)) (q (w 0x2d21eec1d31422 0x286c0318d2d8c7a 0x93453b85c114fa 0x109c12a883f0bd6) (w 0x2224261821d0bda 0x34b2031c6791422 0x80c02e8ddb00c2 0x874128867900c6))))) (q (q (q (q (w 0x61c470885b1422 0xe9415787ed074e 0x216c508888907ba 0x84401b870080c7) (w 0x3fc5cf80e9041a 0x10f439083091a1e 0x2554328890d0872 0x280435c86bd1786)) (q (w 0x15442a7855d16e2 0x371447a88a50bbe 0x6341d282a70556 0x74c5088889074e) (w 0x171c164872a806f 0xf8447489550cf2 0x144458683df07ca 0x11c42b1850d0a42))) (q (q (w 0x33ac03188bd0c8e 0xe9415582a7006e 0x17a42ef85eb07ba 0x222410e88a50bda) (w 0x371447a8ddd1422 0xde43981d310b6 0x27a2031c5111afd 0x11dc2b440e98a3a)) (q (w 0x382c01b424d8a42 0x255201bcdc511ea 0x174410442558a9e 0x7241eec2350456) (w 0xffc083810d0ef2 0xcc410e82510102 0x9465fd81d2843b 0x2552395c52117f1)))) (q (q (q (w 0xe9c14082ad0712 0x222445285df0756 0xaa45e647799422 0x1de41af836f0ec6) (w 0x15442a7872b0832 0x2ff410e87ed04a2 0xdc6e288f51bba 0x22240e988a50bbe)) (q (w 0x1bea01bc8731422 0xe243ae421d8202 0xe2c7088ad084a3 0x1de645285df0712) (w 0x1fb61d2820d1389 0x6c40d981ad0ef2 0x1b223bcc2c305ca 0xd641b588f50dc2))) (q (q (w 0x17a42f7885b0ef2 0x1de601b8a111112 0x17ac2e886791779 0xac2213c5ed084e) (w 0xe9c3b2825b031e 0x3fc18386f7074a 0x30c463381ed1206 0xb94018842711d2)) (q (w 0xb0c26188a505ce 0x82c01b8a111112 0xdc70781d30ef2 0x17b60f6894e884f) (w 0x14843a28dad037d 0x22942ef89550eba 0x15741d545df83a6 0x23d42ef825b1a0e)))))) (q (q (q (q (q (w 0xe241c586d90dc2 0x74c16185eb070e 0x3fc72682b08bbf 0x9fc12d818f0202) (w 0xe941d389c50616 0xb9c17280310bbe 0x284444482c3114a 0x15443bc820b006e)) (q (w 0x383c0e984270a9e 0xa342d84037806e 0x7a46c74427850a 0x271410682e48bbf) (w 0x1ca22f5c2c3074a 0xe9a3b2cd770022 0xf1c25947799c0a 0x161412e8216907f))) (q (q (w 0xf1449f425d8366 0x1514366485b93d2 0x17a421584210bde 0x10860e984a70ab2) (w 0x2034215c3711961 0x8a40e9842111ea 0x1de2210c0371196 0x232c11481d306b2)) (q (w 0x33ca0e9c421006e 0x195c4eb4229831e 0x138c48b44219982 0x232c0e988bd0936) (w 0x11ec6fa41d3806e 0xb8c2cd45e9831e 0x17be4f489e70ca6 0xdc465811103a5)))) (q (q (q (w 0x74e07186fa806f 0x13243bcc0551b75 0x2036002849111f6 0x21ce01481b50435) (w 0x22261d481670749 0x1c12452c45b0999 0x1b8c58b48bd8202 0x864026889e9197)) (q (w 0x12b20f4c1e907da 0x16c21f6c3cb1712 0x13ec32c48e18c2a 0x1db43cc853091d3) (w 0x185c33c89ac8edb 0x23d620985308f33 0x1b6249fc4911c6d 0x185c1cb8a118dd2))) (q (q (w 0x2efa568c88d14fb 0x17d435b4b898a2a 0x35342f18da0977b 0x7ca5e6c1e71642) (w 0x2fe610b821b04fe 0x14c25fec057042d 0x1a6466f4ceb8f26 0x1da44aa87b319bf)) (q (w 0xb3c0b84d2d8a2a 0x1ada6bfc88d1aef 0x8dc0f94d8f8d32 0x2fe46b181c10432) (w 0x1da46968cea9b5b 0x337e1af8cde99d7 0x1962696c4390959 0x1d246d64dc58f5a))))) (q (q (q (q (w 0x373637b87010e9e 0x375601b87f51241 0x376e10b8d630431 0x37762f085e7144d) (w 0x218443b8d7910d5 0x37be1b482ea9bd7 0x8c3ea4df78366 0xb3638082cc9bf3)) (q (w 0x37e600c801f1bf1 0x380e1b381b905d5 0x285a5dec36f1779 0x189633c86250732) (w 0x2b2a702c20d14fd 0xc9c1678983034a 0x383e3fd8e0b806e 0x1e1c3a087511b59))) (q (q (w 0xc146ed4e118ed2 0x1d5c6d64e1f8cb2 0x1d5e1da87890e82 0x3842713cae71101) (w 0x3143ab865909f6 0x13ec70f4e119b9a 0x106470fc7890e92 0x384407f87050e02)) (q (w 0x12441f083fd07ca 0x38a602a8437000a 0x24aa726c3271305 0x21dc4368e518dc6) (w 0x1c0c0814e5790d6 0x23ec1e38e289cb3 0x33aa714c4910992 0x33ae28a895506be)))) (q (q (q (w 0x1d6272fc35f1b1d 0x1d3c3d7c7af19be 0xaac67583eb17f2 0xd410d821704fe) (w 0x368266fc437005a 0x12c2732c3c707c2 0x24fc24884af1c52 0x1c143808e1e9c53)) (q (w 0xff424883c71cca 0x10dc02a80ff07ca 0x23cc534880a9c3f 0x12bc28686e91256) (w 0x38a446a88df0922 0x3c3ae4e29927e 0x383e5e28e0e801f 0x3842735c33f0cb1))) (q (q (w 0xf1c1f083fd1c3e 0x15421b849111f2 0x12442648005078a 0x38a428f880b11f6) (w 0x384624884af0962 0x368270fc2010b85 0x368606f85170a52 0x86a5ccc0291731)) (q (w 0x2232714c0290062 0x39645e14e6d864e 0x7746bb87fa9cb3 0x20340148031042e) (w 0x25226bbc8fb01fa 0x2ec0028d7701be 0x23ec24884c900aa 0x39be0ca8b6a9aef)))))))))) (q (q (q (q (q (w 0x1fc2738c8050fae 0x1962739c8db1cde 0x39c273ac5e70bca 0x2034738ce29055e) (w 0x2e9446f4e778a1a 0x143449583e11b42 0x15405d86e30956 0x6bc1f587889cf3)) (q (w 0x85432c8da10eba 0xc0c18387ad1cea 0x12441d183890716 0x14ac28b816d02d2) (w 0x37c38086fb0e0a 0x369273dc0550176 0x5b40b48e7911aa 0x15405d80df0e02))) (q (q (w 0x1447d84910992 0x14ac73d82af1ce6 0x38440028d771cee 0x124426488fb0a1a) (w 0x35fc07e8e0e9cf3 0xd9c1754e0f81fa 0x38c7164e7b835a 0x373273ec0051c5b)) (q (w 0x2bea6e6c033078a 0x252273fc5a70b12 0x3a0e02a8e81800a 0x3a161fe83e517f1) (w 0x38b600280551c59 0x2282743c92b13dd 0x1724744c6170b12 0x220c6bc88d09d17)))) (q (q (q (w 0x140d889489d1b 0x396410d4e8f80aa 0xba41628e83005a 0x132425880551d1e) (w 0x169a72cc8fb0922 0x160c1df8e8d0bf6 0x3a0e24884fb0cb2 0x236c1f28ad111d9)) (q (w 0xdac0d981ab1d06 0x1e4c1f0876895a3 0x2b44741c4370a62 0x2b460028cc106d6) (w 0xf841f287830f15 0x3a0c35886591d1f 0x1e0c6e24e91886e 0x1962749c3e11d1e))) (q (q (w 0x2b441734e958f16 0x12c472c82c705d2 0x2b4624884c9095e 0x39665a0836b11e5) (w 0x208446f86e91256 0x143456885e111aa 0x24ae2488e11095e 0x2b4629385150f0d)) (q (w 0x17ec2d385891011 0x38ee1b18e3a9d2f 0x39e62868e791cad 0x37361f283fd1b99) (w 0x24aa47ac40b11e9 0x23ec24884c91c5a 0xabc21980ca9c5b 0xc4714840917f2))))) (q (q (w 0x21c46d0880d0052 0xf946e684ad1aee 0x32e002849107c2 0x32a6bbc0bb1d01) (w 0x132402a892b0176 0x32e71688fb0922 0x10dc732878b11d1 0xa2c25784b10366)) (w 0xf9424882c31cea 0x1257 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,1182075622925584638699248678375628351238979588),(5,1139547611433066680),(6,33551602609416438540681262),(7,262474118076966323544475885574),(8,1805979735667294212),(12,1053962173398220933),(15,1053962173398220935),(17,1053962173398220947),(18,80273342496796),(27,235),(28,62871669684270893737582734),(29,846777897163235461),(44,1491011),(45,118761685328007),(49,20771337609745775726571586984662646828),(67,1108005919353659542),(82,7600779218981177393286),(83,1153060605579944047),(86,7969934780135912947860),(101,3542198248351667241001),(116,563005485268770898),(125,116560313360519),(141,127008090284179),(143,118761685901447),(167,85232664866591971570057243),(168,5719941592802475300182913255178258),(169,1270064577169817627),(177,302085782737004513073710735381),(184,100617260679318),(185,1031427680908943508),(194,8043636202331213807758),(204,131406002446470),(205,105181121517887267174752284),(206,609136625549358436973200851078),(207,8781695141208258961583),(208,824251651279978631),(222,120960709206197),(223,10773348923201055662084),(224,10773348927599370608644),(233,119989023840511190087385094),(235,810742502202318980),(236,1026915284316102788),(237,1026919682362613892),(244,3800421139084214607879),(247,262460819745340580137078677510),(248,10847144907794660253702),(249,10847144912193109417990),(257,819750800968704134),(258,1035927981531660455),(259,1035923583082487942),(260,1035927981531652230),(270,119989097627488584571437060),(273,486445391383273513),(274,959370087072440498),(276,53330475032593),(284,109411541114962),(290,1806001728584532012),(294,68725986926624),(295,12685050031),(296,14610298722576773791788),(298,17614238573116594006839822205619388460),(302,32040334703960659788636198),(311,1153052362061512877),(323,30239925592079),(325,30240126828564),(335,8080394564897625735302),(358,163425616602537183589726994436),(364,837769598330101906),(374,139104932921513),(395,463918594536169513),(396,855785096552431766),(400,9076653869361651949718),(413,90713736257556),(416,262462330902642123870004674578),(417,262474118076930293647676858374),(425,1108009767241474203),(426,32988100558865),(434,68725651234845),(448,16912982196),(450,1842030525804879918),(455,609137228278080628430688403604),(458,9445872477612367298735),(470,80273342496835),(472,1135034664748851407),(474,213861857525859),(475,887298196832829572),(476,896305396087570564),(477,950348591616016516),(478,124804368744580),(487,11953940565911115702276),(492,116561924366468),(493,125358017388676),(494,455616947075850039990990995590),(502,454917444139106381),(504,125906229469331),(506,126458200178887),(507,77380034150468127577997446),(508,126457663250566),(511,815244451354149009),(518,981901280825409620),(520,16779165879),(522,1153045214430232657),(524,15053020595190753755202),(526,923326993851793540),(527,138553499295956),(528,53332018634781),(529,932334193106534532),(531,56631426015279),(532,986377388634980484),(533,68725986803741),(534,119860593524899),(556,56631426162767),(567,1117020816129425449),(579,8634089656273022886021),(592,120410953269398),(594,981902380739747986),(602,99515802632276),(603,74357424381469331744735366),(610,11769500150070453567554),(618,118761685827734),(621,3285287),(638,52232909922324),(644,29140413816852),(663,2150173130585465956269840052797468),(675,53332622876701),(678,139104932864183),(683,16711999714),(698,137455464202465),(707,136903627808918),(709,15436906723),(712,37782953708079925550268453),(733,454910295635566633),(734,1121527164670107874),(738,1071984270166769830),(751,56631425835015),(756,14831853585),(757,279256165937225769),(758,56630687752199),(759,3726656680788855595061),(763,1639370194458083372),(764,1639378441399271468),(773,1013428675763421332),(774,65289927286972264288927876),(776,201218077802574),(777,201218077802542),(778,201218077605934),(784,9445795942808591663279),(786,140754468790447),(846,17614360195764021198591594200123359236),(851,138001058799764),(852,9076816018191838306482),(861,972885833756622981),(876,17181819070),(877,1135032458745126981),(886,136904298922168),(889,1751936540138848260),(890,436895898602283028),(891,1769950938648330244),(892,230282539526695494737429979142),(893,1787965337157812228),(894,1026919676791791668),(895,1751958533056086060),(896,1823994134176776196),(897,3318039),(898,1842008532686258180),(899,7748447747163028619411),(902,16980418780),(903,12685025312),(904,16779108542),(905,17181917415),(906,3350797),(909,3219733),(910,3252501),(912,3318037),(913,3350805),(915,139104932790456),(917,563003284902903825),(918,140754200363192),(919,3186971),(920,3219739),(921,3318043),(922,3350811),(926,3318049),(927,3350817),(929,3219749),(930,3252517),(931,3285285),(933,3350821),(934,3186983),(936,3252519),(937,8707854093673298853940),(939,2069053397503233977329353310126084),(940,1769972931565568044),(941,463909248687333417),(942,1783483730447679532),(943,14757656497436332810258),(944,1819512527466643500),(945,1842030525603495980),(946,212945636320753039272520499204),(948,14352044320389790793794),(949,14499618272979467206722),(950,2515281263158786803703400460992540),(951,3350845),(955,140754200363191),(956,21460868502579972841578500),(958,3252549),(959,3318085),(961,14942340130748496445506),(962,218259904036963),(963,14610298737421724516418),(964,224307217989731),(965,222108194734179),(966,1801508028924248122),(967,262472305868950137102397882384),(968,3318097),(970,3219805),(972,17181941991),(973,3318109),(978,3318111),(979,16711999672),(981,1837536825943212090),(982,1819522427433730106),(983,118781573940592284986097708),(984,3285359),(986,80273342496875),(992,756685010740740136),(993,1026900988382969956),(996,954843394345042004),(997,1134987379439861884),(998,963850593599782998),(999,819735405523927094),(1000,1035908187637710950),(1001,1008886589873487968),(1002,810728206269186100),(1004,1130524467044843668),(1008,8449455565305607004329),(1014,2287666511357753499685),(1017,990910679572062229),(1023,1153060607526371541),(1030,28412966877247168575610884),(1033,633901768398830479985848262697),(1035,116561924366501),(1037,9445872504003465158832),(1039,16980435134),(1040,486444288650321940),(1042,69219341984054532276715580),(1043,824258248953725061),(1045,123709823844559),(1047,2040039),(1050,76473745614135025456545976),(1052,1040432680737775752),(1053,15053034108739421585474),(1055,50583239294981),(1057,1121523864859746468),(1062,567041827846159126976353247292),(1069,55531511914532),(1074,486444289657053225),(1081,454889953395122181),(1084,68726255427661),(1085,454900949786730537),(1092,34088081924117),(1096,16911933493),(1098,2150098844208105591415719610859524),(1100,2150098844208105591415721020260358),(1101,8523251547150365376678),(1102,1117012568181407864),(1103,47834460635158),(1104,1071984270166999238),(1105,66498890031610684440100996),(1106,427889798859579414),(1107,29140279623709),(1108,1116993323036344440),(1110,1116972980930379896),(1112,8560329705973257527462),(1118,123615875086332472095555588),(1125,139104731537598),(1131,238713322386726929),(1136,13503480586598315573286),(1140,441403896880578610),(1144,1040457421293019305),(1146,12839492374438441771036),(1148,56631157776466),(1149,51682885672982),(1150,563009333223923780),(1151,118761685926086),(1152,463909248217432086),(1153,56631157776406),(1154,9076653866610255323270),(1155,1071984270166614182),(1156,17181819091),(1157,9298190438631499702420),(1158,67624126308374),(1159,51682885394454),(1160,34088551882774),(1161,140754468831452),(1162,50583374045204),(1163,118761685926038),(1164,14497276114),(1165,10134519894),(1166,1067452076055625780),(1167,1067469668241670228),(1168,1139539360867590306),(1169,1013428675763421320),(1170,60480052568134),(1171,990910679573217461),(1172,47834460708872),(1173,549910762022871341662207108748881028071430),(1174,32040039506532928642973762),(1175,977373484559269928),(1176,140754468700348),(1177,101712879058984),(1178,1153060607593193645),(1179,1139534415548293293),(1180,9224412492627606724791),(1181,1139547611433074904),(1182,101167352037526),(1183,55531176370196),(1184,101167352135830),(1185,140754468831420),(1186,56631426146372),(1187,139103322210492),(1188,2435213424755130548228),(1189,81919253839900),(1190,1112492474403037332),(1191,463918594066268167),(1192,1116974629257904180),(1193,1153060608197492924),(1194,262470492037476332793191841836),(1195,1153058408301519029),(1196,959370087072440467),(1197,1153060609605738557),(1198,127558852591782),(1199,855785096552530070),(1200,55529901023268),(1201,963872030854643752),(1202,98410317651988),(1203,101708449873960),(1204,101708449775644),(1205,101712006660136),(1206,101716167950390),(1207,1153060607593390268),(1208,47834460618772),(1209,1053947328447479970),(1210,71335183677961894102401192),(1211,1044936279962443912),(1212,1153060607593250925),(1213,74356907868114624007422102),(1214,1139531666702352538),(1215,9445872500154570506445),(1216,1153060609606516829),(1217,828762948696850582),(1218,46733808001044),(1219,77380587579822930671272098),(1220,139103322153148),(1221,140752589619408),(1222,9445746396066468855963),(1223,118209849516195),(1224,32989040254996),(1225,10805018672),(1226,9445804952206869774512),(1227,135255903854782),(1228,1121512867863625780),(1229,136901613240372),(1230,454896551270432809),(1231,954842291477291049),(1232,45633759518740),(1233,74356907728502485467431047),(1234,60480052510807),(1235,90712930852902),(1236,13221101638),(1237,972894631594852445),(1238,140754468913390),(1239,262468981064678267941168398340),(1240,3800484172986658922532),(1241,9335106447525834768546),(1242,959382182504931349),(1243,310770916827136005),(1244,584377824689863841435209760933),(1245,32989040255012),(1246,67627213692964),(1247,828762948898160788),(1248,828761849185075261),(1249,54429986775078),(1250,34088551882790),(1251,463926291520200745),(1252,486444291267928132),(1253,8633927509091902857378),(1254,71335183677961894706446504),(1255,71335183677961888196108370),(1256,454892702644117542),(1257,579413369151215735964855189654),(1258,54431530385428),(1259,436895898602479645),(1260,9335174023513095176360),(1261,68723033915412),(1262,77380034150470326601253037),(1263,833265998501306502),(1264,138000387637410),(1265,68723033899040),(1266,11878760480),(1267,55531511914516),(1268,55531511914578),(1269,114905475416096),(1270,441397847553171511),(1271,1026920776303419446),(1272,563017029335531597),(1273,88859848212345678522023942),(1274,846777897297813668),(1275,589330189420618157237992784041),(1276,130300517498972),(1277,53332488224785),(1278,563009333223923732),(1279,563009333827764284),(1280,68725651431484),(1281,563000536661000252),(1282,55531042111558),(1283,828761849185280148),(1284,9335097462319832473764),(1285,436895898602676292),(1286,9297717512835426828308),(1287,15089819494550180372486),(1288,15973753022),(1289,135255903920318),(1290,108308070047826),(1291,1153060609338491070),(1292,819708464737198134),(1293,117661570228358),(1294,30240126844950),(1295,972894631594008597),(1296,45633423851542),(1297,8560320698775009263749),(1298,47833453846550),(1299,68727664902197),(1300,117661570228391),(1301,68725651243059),(1302,563000534983155732),(1303,16510730427),(1304,136905708339384),(1305,382838957232504861),(1306,77379886360325711948251298),(1307,936841641964216462),(1308,139104933036270),(1309,788221754749403278),(1310,562996686222671901),(1311,68725987065885),(1312,1121531562716471465),(1313,14430150839),(1314,9335174000965120073796),(1315,67626274054214),(1316,116554742792225),(1317,98962556485665),(1318,16912982191),(1319,130300517253180),(1320,136901949841586),(1321,16711983288),(1322,1153058410315186389),(1323,1153058410315186391),(1324,1153045213624377377),(1325,1153058409375654104),(1326,1153058409375260853),(1327,1044961022799618212),(1328,1026939476591943827),(1329,972895731307806868),(1330,563005484463439901),(1331,9445804950009323200717),(1332,562997787881611284),(1333,562997787881807901),(1334,1153052362061488304),(1335,495452589698629654),(1336,7674638264415596716168),(1337,562996688168656916),(1338,9445854497301537136824),(1339,69823804902881143901438114),(1340,1108005919353659590),(1341,74961370777936232245657720),(1342,15503990967),(1343,60480052568102),(1344,8412562077158187901096),(1345,9076694401758298259591),(1346,56630419439654),(1347,55531042119757),(1348,495452588557656105),(1349,7969822201691711471749),(1350,131398552305702),(1351,1153060609605869629),(1352,8412525993378942713876),(1353,1153045214162182304),(1354,9076870067985174544455),(1355,68725181653069),(1356,990910679573217413),(1357,633901771609009859601386586180),(1358,463918595072901142),(1359,463918594066292755),(1360,1153060609606852796),(1361,968375085693042824),(1362,1035945576267300947),(1363,56630687973398),(1364,9150256165631946301522),(1365,9445854490153905987752),(1366,1022420481855627428),(1367,1022418282630906004),(1368,8781690634858913120422),(1369,118211795779765),(1370,130303671771268),(1371,1071984270166999206),(1372,43985028849681),(1373,62870636617056572025143429),(1374,60480052453414),(1375,563009332753956893),(1376,8449437547608159715461),(1377,1139539363015073954),(1378,9076626847213997645974),(1379,8523251547150365401238),(1380,9076816013242291151026),(1381,70728949673533180990472342),(1382,56631627399206),(1383,56631627538470),(1384,119688268305299409180672066),(1385,633901773306132834036647108770),(1386,9335065929974743187604),(1387,562996688168853533),(1388,9076870068535266418886),(1389,7969952822021810364549),(1390,138550679412790),(1391,1153056757289156770),(1392,126452226637885),(1393,138553900974141),(1394,140754267586623),(1395,1499317),(1396,1153050162970853538),(1397,77380587570812985120686244),(1398,9445840979902162370722),(1399,9445872513899875238061),(1400,9297996783847522844820),(1401,828761848245551251),(1402,7969952807730374058131),(1403,70728949673531531723030678),(1404,382851052867067933),(1405,1035926876180766772),(1406,14647138180723541983236),(1407,7859141737249454235781),(1408,454893802491289620),(1409,12080619581),(1410,123314344747336099095494722),(1411,454892702778163205),(1412,66498779337617297734672482),(1413,121502545199136),(1414,66498779058364432614293574),(1415,846777897163571333),(1416,56826302738913760392159300),(1417,382843355748802580),(1418,2150190453584585897409895756611588),(1419,140754468913342),(1420,633901773084911518939671339176),(1421,91812442480676),(1422,495452590436704297),(1423,1270064574820999191),(1424,495452590638030889),(1425,55531511930965),(1426,34088551628819),(1427,9335065929974743187652),(1428,53332421550148),(1429,140754468659390),(1430,139104731644129),(1431,43985163067409),(1432,1153060607593251003),(1433,855771900198133895),(1434,463924642386993193),(1435,9445872513899875115196),(1436,8117540287063797440645),(1437,247725470047715335),(1438,77380587633867219133939732),(1439,76169189653278907144962212),(1440,16912310332),(1441,8389484636),(1442,549493036112371767),(1443,68725651243067),(1444,137454927143102),(1445,1117010915222388856),(1446,6174711875),(1447,37480722203628425615786028),(1448,37480722203628425615786033),(1449,90712461066248),(1450,486444287844851717),(1451,2287643990610569142309),(1452,1639378441399271473),(1453,16980558062),(1454,16980558055),(1455,17181941943),(1456,7181475876),(1457,16980304062),(1458,30239858483222),(1459,118211594469526),(1460,247725470584791078),(1461,123709823385745),(1462,68725651152941),(1463,9445872511700650262690),(1464,8389361723),(1465,56631425687559),(1466,463926291117498400),(1467,59380540940324),(1468,56631426277455),(1469,140754468659383),(1470,105007051849766),(1471,1153049063459520688),(1472,59380540940356),(1473,55531578957860),(1474,37480722217145821701881905),(1475,37480722140567033904218156),(1476,68725584339004),(1477,463901001544704022),(1478,122407539720160235898421252),(1479,12684083232),(1480,77380587633793002971570244),(1481,108312969494662),(1482,4612140933121606918180),(1483,9335119979764321132676),(1484,22542538678277),(1485,1026940575633997924),(1486,137455464145086),(1487,563003285440069692),(1488,1153060606586691772),(1489,135255903682683),(1490,7181475908),(1491,76170591758970140204089492),(1492,140754468913359),(1493,1108012517094375590),(1494,140754468438189),(1495,121510263562405),(1496,932341890627543180),(1497,16980345020),(1498,71335183677961896854192325),(1499,269902968788186869195566759980),(1500,17614319707706164455336192668613386246),(1501,1153049061915754605),(1502,68727664844845),(1503,68725651497020),(1504,1108013067185963174),(1505,1819512527466668073),(1506,16980025517),(1507,981902380337037398),(1508,11732399478746378518560),(1509,3910993502292410744876),(1510,140213118500505720982149428001397092171780),(1511,135255903985854),(1512,495452588020785190),(1513,68726255476821),(1514,55530034888709),(1515,56631627382820),(1516,463926292258414633),(1517,8412688192243149996164),(1518,463901001477644326),(1519,633901773896631307477961785506),(1520,454914145604108324),(1521,216198623388565511),(1522,8634103167071704154309),(1523,9445840982105078423718),(1524,128106796458149),(1525,9445840982105078423750),(1526,1153056756282523810),(1527,1121517267924459668),(1528,118209849516210),(1529,139104932954300),(1530,60480052543575),(1531,1126035160666005694),(1532,88859811120683203371794438),(1533,53332622442513),(1534,319778115947659271),(1535,103366442524835),(1536,1130504673687797908),(1537,1108003719926571031),(1538,9297978721614351212598),(1539,6789217039383924539477),(1540,68722698330144),(1541,609136625549358428175966994566),(1542,7969952822025031950483),(1543,959366236768223379),(1544,140754468643021),(1545,936844940499099788),(1546,140754267586735),(1547,6493974569610130817159),(1548,136905708339416),(1549,16712007896),(1550,53331616104480),(1551,32040039506532928844300354),(1552,563003285440184388),(1553,68726255534157),(1554,201218077605927),(1555,1139534415481462938),(1556,56631627604047),(1557,463924644199129120),(1558,2150175607070007445843803644641312),(1559,2990405),(1560,56628540227631),(1561,463901001544548359),(1562,13355319364),(1563,215511728767022),(1564,119859586490514),(1565,7674638256168252850309),(1566,32988368994321),(1567,74355948232054288318693414),(1568,131407076188294),(1569,131407277514886),(1570,140754200223927),(1571,9335065929974743072916),(1572,1153060609606852828),(1573,55531042029576),(1574,135255031472338),(1575,16711950520),(1576,1139548161188831422),(1577,130298906689604),(1578,1108004270019068087),(1579,7969822201690503389317),(1580,136904768684216),(1581,118759605018759),(1582,60480052568151),(1583,972878685320413319),(1584,70126147029240945290018964),(1585,68915560935102388437680260),(1586,990912328840544404),(1587,56631157776422),(1588,1044961022799421613),(1589,1153058409375654072),(1590,1139534964633034930),(1591,1062977070912282788),(1592,83722024154955344087973954),(1593,1153058410315161784),(1594,9445872511700248043620),(1595,56631157776469),(1596,1121526065091354820),(1597,450660955346235410771977764998),(1598,1139547611433050296),(1599,609136019573626447386241253544),(1600,855785096552300583),(1601,37480722203628425615786021),(1602,16980582590),(1603,55531914567716),(1604,56631627522084),(1605,140750240489647),(1606,436899747497435168),(1607,563003285842878496),(1608,68725651120160),(1609,140752589611153),(1610,9224480049372071608498),(1611,138554371449018),(1612,68725986992195),(1613,633901773896631326170330546338),(1614,2150190453584401461496005454520324),(1615,1761493),(1616,140752589652184),(1617,8523224525002509721750),(1618,120411020517574),(1619,17181425839),(1620,1153025969956847766),(1621,1013430876733325493),(1622,53330340872209),(1623,8043640691637190017166),(1624,53330475188253),(1625,9194487876),(1626,563017029805056045),(1627,1139536614907412668),(1628,139104060448981),(1629,54432000286740),(1630,1139534415548121233),(1631,959367887847833764),(1632,46732801359901),(1633,8449437547608159887508),(1634,22542404427784),(1635,46732935602205),(1636,17181565118),(1637,9445804952206936891567),(1638,1044962122512498852),(1639,77379554463060768196919446),(1640,15101264080),(1641,55529833930793),(1642,1153058410315030712),(1643,9076838540037729075366),(1644,563005483322351657),(1645,614085967227608363418248200340),(1646,34088417493021),(1647,766327098185261447629520545866113709744563010019667263493),(1648,140754468913327),(1649,10846928735012546469897),(1650,828755250236260497),(1651,972894631594926228),(1652,436900847076040773),(1653,1393940871249035713170429693314288212014104604),(1654,123709488152759),(1655,68723637919776),(1656,131398552535110),(1657,34087612186641),(1658,1153058409308528856),(1659,136904768757976),(1660,1108005919353659527),(1661,1153051262548844593),(1662,563000534983090213),(1663,136903627808903),(1664,136904768757975),(1665,70126147164364328817426564),(1666,53332488618013),(1667,563000534513369133),(1668,567041827846159105529970335794),(1669,81917643235378),(1670,30240126771220),(1671,391858251249369095),(1672,138003206561927),(1673,81917307691037),(1674,118761685926023),(1675,105009870503965),(1676,138550612820022),(1677,32988570296337),(1678,120960977617050),(1679,140751515803838),(1680,123709823844560),(1681,1153058410315055285),(1682,56630687997974),(1683,68726725247029),(1684,6308945987),(1685,68723033915428),(1686,490942942623187021),(1687,16980557999),(1688,1062977070777794597),(1689,1121513419298078901),(1690,9076770979996205891767),(1691,1153049061916008624),(1692,9076766459352336187558),(1693,100617462030469),(1694,138546787041332),(1695,950360688592978068),(1696,6789217039383924482077),(1697,68723637747741),(1698,1013406682913554568),(1699,32040076422541273222185026),(1700,140754267463870),(1701,140754468659263),(1702,47832447107091),(1703,140754200223925),(1704,17181425775),(1705,136905707946153),(1706,130306356584580),(1707,1130538760830238870),(1708,9076870059187202670742),(1709,16712007864),(1710,563003281882980369),(1711,19949194611137382822494212),(1712,563003285574426644),(1713,10773348927599706152964),(1714,14315123789751604518916),(1715,7969961814929628725395),(1716,1126035162276544687),(1717,55617081744409742328004743),(1718,8264965586775809491040),(1719,123155436830816),(1720,13429788187545255379012),(1721,215421516141055859897210675204),(1722,68727664771117),(1723,243207025671061508),(1724,16980385975),(1725,1022438075987951764),(1726,53332622811168),(1727,9297974255951700525110),(1728,119311306784854),(1729,136903760986196),(1730,252559716987521837668862312452),(1731,1135008822265348150),(1732,12876304794493026664514),(1733,262463237744553761983627837444),(1734,17115798285296357108853676720672382980),(1735,68726724984891),(1736,1652857348336697348),(1737,609138438975003848568770707606),(1738,8412679160296561352741),(1739,1134986279256858705),(1740,1071984268623061157),(1741,247607956756593339174915981316),(1742,16980582638),(1743,1008926177124515936),(1744,2150165700526935801809428260470790),(1745,2150158271677700505475193753354244),(1746,14905446626106859135008),(1747,53332153065540),(1748,495452587550883862),(1749,454892702778335252),(1750,48855051561269917769169213553247305732),(1751,14161494171),(1752,972895727750643847),(1753,2028404386586195586886435954900998),(1754,247617931981227830882779701269),(1755,454896551270432813),(1756,846777347407683748),(1757,19949194611138482535448580),(1758,119687567288493311217205314),(1759,562996686692458525),(1760,1031424932129947781),(1761,1067476821242126496),(1762,122106083015010073623085106),(1763,2150158272886700103058918511525892),(1764,2535563671553401960541325353304093),(1765,8117526774614708363397),(1766,118432388176163737550362455125525771993094),(1767,50583374045252),(1768,59380406698069),(1769,9076870067985174806567),(1770,139100503318556),(1771,9076870067985376362662),(1772,454892702644117512),(1773,88255274414892394825711620),(1774,8389484597),(1775,972878685320405128),(1776,463904850171043881),(1777,436899746758762513),(1778,9187514495383337869518),(1779,463901001410486280),(1780,7969952807728964501637),(1781,810716109090504756),(1782,463922444504588329),(1783,29139474292756),(1784,549493036447842323),(1785,423386199232012307),(1786,121502545084448),(1787,454892702174257172),(1788,8634058124478226268212),(1789,56631157776435),(1790,123709488251063),(1791,7969961814929762943112),(1792,215426352397799705313294729220),(1793,55528894341140),(1794,4058747622506346389541),(1795,12819243040),(1796,463926292795285545),(1797,100617462055062),(1798,14497276102),(1799,6678469020394346217495),(1800,3468379745757711114260),(1801,1319612968828518444),(1802,67627347927127),(1803,2150158270771006118244577152786476),(1804,2535563670948496279326199804018734),(1805,463926292661051433),(1806,3173137230899041058820),(1807,74357498236005667501957255),(1808,68726725238869),(1809,17181917367),(1810,17181818943),(1811,123157449801782),(1812,26391030702085),(1813,1153060609606910013),(1815,90713736257586),(1816,121502813577301),(1817,495452589698506793),(1818,126457663250575),(1819,55531042127892),(1820,6789217039383924580437),(1821,68723436593188),(1822,34088820334630),(1823,1643872141999194156),(1824,262463237744567271133242507268),(1825,55528357437448),(1826,454917444138770437),(1827,463926292795170823),(1828,53331481591816),(1829,454917444944371744),(1830,824258249557852310),(1831,17613609726801645310645872814238875652),(1832,139103590686940),(1833,68726725271643),(1834,68726724976693),(1835,8117378108541561995316),(1836,16912310325),(1837,55530706542662),(1838,436895898468458528),(1839,8389492795),(1840,12818284576),(1841,34088887230481),(1842,17614096576441723279861470218716069894),(1843,982950687764386498554651525143),(1844,563017029469773901),(1845,441397847553171506),(1846,1135008823070654518),(1847,15101296785),(1848,8116999760538297868293),(1849,1135028060698705936),(1850,7181320242),(1851,1947344082788681434534129313218581),(1852,2515266407878352286143996378906665),(1853,29140078370836),(1854,3136189716049103593478),(1855,584376916777806842265502015540),(1856,243207025469734916),(1857,20605184107796781495978786224519790620),(1858,727935039856128656355845505030),(1859,77380587498729543498768438),(1860,127558852845766),(1861,15504023750),(1862,1139536056761974838),(1863,262473515126851682402793218114),(1864,9683563515261041362980149100702408300282771816476),(1865,168797668292193443882550376532794407338034),(1866,14905518706793661481010),(1867,9335083933374847172636)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752600,get4 s2752600 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752600 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10cc4e2820f0811 0x13ec3d585310712 0x12440d98db50cb2 0x38b6255879d0586) (w 0x3a6610a81df0eb9 0xe2c0ef8287051d 0x399434d80091786 0x36d425686590782)) (q (w 0xf94308892b1c5a 0x1c042488e7507c2 0xb0c66087050f8e 0x1a72143c1ad0366) (w 0xcfc3d5461183ce 0x1b142d344fb89f6 0x38c0d8828a9c5b 0x3a6c380892a9d37))) (q (q (w 0x40474d82869d3b 0x2f0c74c428781fe 0xb0c172836706b6 0x1af469684189d33) (w 0xb8c1438b8915a2 0x12441618e751d32 0x3a6c38086fb0e0a 0xf8407f81011d3a)) (q (w 0x34b610789c4850f 0xe941a2838b0eb9 0x6443c582af0cb2 0xdac0d68da50c22) (w 0xb0c73a80051d32 0x10e435e4e9d8e76 0xa1e00282869d3f 0xdc4198ae911b9)))) (q (q (q (w 0x6a469789b29d43 0x17ec73f8e2d0cba 0x368273fc0371542 0xff418284ad1cea) (w 0x3682751c21b042a 0x3a961e289e9174a 0xc0c182828f0eb9 0xd1432c428f8592)) (q (w 0xc1c1d243038612 0x368425683fd1bb6 0x3a8c0e08261047a 0x3a8e00287010e92) (w 0x19645e1869b1cc9 0xf046ed83051cea 0x1d2473c84ad07fa 0x1c041f2878b1d46))) (q (q (w 0x384440683e1000a 0x3fc08084c9050e 0x1a6e24880cb11f6 0x12445c4869702c5) (w 0x2d0c6e481638a56 0x3844406869b0a56 0x1424884c9050e 0x3a9234dc0cb11f6)) (q (w 0x404406849107c2 0xa1c708800501fe 0x32c47d84910992 0x194435a469b8d36) (w 0x37c73b84ac9b93 0xa1c708869b0066 0x124406588fb0992 0xd6c73a8e928197))))) (q (q (q (q (w 0x158c28786f905ba 0xff41fd83c10436 0x12442648055000a 0x237c38688f2850f) (w 0x143416eca0f160a 0x1414384ad0962 0x13241f088fb00aa 0xe8437c42878922)) (q (w 0x15400283fb0ace 0x1a6c16e84b08d37 0x15400284910a1a 0x33a425642dd87c2) (w 0xb7624882dd0d37 0xb1c7498e6b05cd 0x33a62488e8f1cca 0x146c5828a0f0962))) (q (q (w 0x39ae1f084910a1e 0x23ec26482dd050d 0x147434d42878922 0x32c24884c9050e) (w 0xb763868876850f 0xcfc6d24e7790da 0x3a3c3c185610cb2 0x39d41f084091d26)) (q (w 0x77473b8e0f060a 0xa401882170992 0x1424888fb101a 0x147428d850f0a1a) (w 0x384425580cb0a3e 0x634406433f850e 0x124425685650066 0x132401987789c1f)))) (q (q (q (w 0x1424888fb095a 0x384419f8e0e8ef3 0x2522143c0cb050e 0x15438086fb1d32) (w 0x1447d84910992 0x2d8471b80e301b6 0xcfe14384910366 0x2c7c1a383a10acd)) (q (w 0x1cbc3a681f3060e 0x2d645c384550f66 0x97c13f805516a2 0x85c32a864d0b0a) (w 0xc44398e4516aa 0x146c28f880d0052 0xa1c06580050a1e 0x132447d833f1c22))) (q (q (w 0x383c06541f38922 0x7ce19f8e1103e6 0x158c1e681631b45 0x21e45a184ad0ef2) (w 0x132402a81f30a3a 0x1424888fb0176 0xcfc70882870196 0x58e3868e8c8197)) (q (w 0x11c459741f38a1a 0x1ba45b5857d0fe2 0x7cc46d8195050f 0x33a219fc50d098e) (w 0x7cc479872f87ce 0x13f4002833f099a 0x124425884af086e 0x1d363708b5e867f)))))) (q (q (q (q (q (w 0x81a406c70d1106 0x2034408406180c2 0x12bc19f89d70a1a 0xcec575433f8922) (w 0xcee2fd895306b2 0x20324a9c04d080d 0xf9c732480d8a1a 0x16bc74b4b1f8782)) (q (w 0x169c32385830c1e 0x101c15281ab08e2 0x14c0268219042e 0x17ec00284c71292) (w 0x1d3c1708e8496a3 0xf9c27f86f70cb2 0x2d442668b1f1b6a 0x36c07180050922))) (q (q (w 0x201c070880b077e 0x203425680e10dc2 0x3844084b518922 0x3845a8881096d7) (w 0x23d219fc0cb067e 0xda43dc85510f36 0xbac5c185f9169e 0x12bc41084fd1cf6)) (q (w 0x22022fcc1b30922 0x1445fe479b96be 0x204e1e2881296a3 0x85a5fec4910dc2) (w 0x2ff45b54ce9809a 0x17e600280cb0bf2 0x2d44266805319d1 0xcfe2fc833e96a3)))) (q (q (q (w 0x17e60d6837305d5 0xf3441d82c70e09 0x12bc258882105d2 0x116c70048218366) (w 0x20841e682c71077 0x1424884b105d2 0x3fc37948218366 0x14c47418793099a)) (q (w 0x3fc0634531886e 0x117c2da878a818f 0x24ac20c81df0cb2 0x1c0438280090f1a) (w 0xd840b280c70022 0x13f46878e751d36 0x12c421b82c305ce 0xa2c0d68491095e))) (q (q (w 0x1e4e07f84cc8f1b 0x14c46de86fb0e5e 0x12c427e84370f1a 0x343c73a8e9b095e) (w 0x101a298c4910586 0x116c22b83891a5a 0x13fc3d485530f56 0x6b430887890cb2)) (q (w 0x1c045078e751d32 0x343c29880db0df6 0x3a6c00284910586 0x19641a287aa8c23) (w 0xb0c4e285b50f12 0xcfc30880ca868b 0x1cbe1e084ac8c23 0x36f45078551160a))))) (q (q (q (q (w 0x14c406d86fb1cea 0x12441618d0f1d36 0xcfc06580050c22 0x1c0437d8e988a63) (w 0x14c40d9828b01b6 0xb0c74d8e751a1e 0xcfe0028491067e 0x39ec37987b30bed)) (q (w 0xb9c16382eb0362 0x1bc5e18be28a63 0x1bfa308c78312aa 0x17dc10c87b3054e) (w 0x116c266804d00a6 0x1adc29886118c22 0xb9c5a08651058a 0x14c6355836b1cf6))) (q (q (w 0x1e242da820f080d 0x13f429385308f1b 0x14c62488005095e 0x1d3c4a48e850999) (w 0x12441708b510dee 0x24ae00280db01c6 0x2d4437d883b15a1 0x1406d80e30922)) (q (w 0x24ac2568b411077 0x124435582e105be 0x10e42fb42df8a62 0x341c5f1c6bd1257) (w 0x19625fec7bb06d6 0x185c6eb4ce989fe 0x2ff2696c6790b12 0x12ac16f8005141e)))) (q (q (q (w 0x10e43084da38a62 0x12445b88b890d7a 0x2d440d682e30c23 0xb7c73a84ab1b46) (w 0x32c19f85310922 0x40c2664da3800a 0x4420c872908b6 0x38c0028491141e)) (q (w 0x1bc2024db581b6 0x14746a34dd787ce 0x2f22700c52709ee 0x91439e87730322) (w 0x1e143db4bc98ec2 0x363c32c8e0f8bee 0xabc1538bc90d32 0x13402982190b6a))) (q (q (w 0x380422d845f099a 0x14742488e75000a 0x383c35b4e018a4e 0x38046da4e0f8cb2) (w 0x149c41d81ad05c6 0x39d46d184ad09ee 0x2b5c065853105be 0x27a216fc491067e)) (q (w 0x2d845a888211076 0x32c24882df0366 0x1c143c642df867e 0x351c07f845708be) (w 0x1ac47488659099a 0x13f4173851d0a4e 0x2b5c25784b10516 0xb0c6878e751d36))))))) (q (q (q (q (q (q (w 0x147474e45318922 0x36c37d870115ae 0x12441618d0f0a62 0x12b23c6ce9b000a) (w 0x14c4507878d17fa 0x343c19f80cb000a 0x14c616f84910586 0x77c4e882811389)) (q (w 0xd8c1ba87010ec2 0x6cc14582e501b6 0x3a6c73a8d0f0a62 0x124419f82df0586) (w 0xff46d642df800a 0x2fe219fc4cd154e 0x44c3e9453189b6 0x1a8c0d189ca8f1b))) (q (q (w 0x1b3c3638aeb049e 0x93e01b886d123a 0x116c22b89530999 0x376c02984cc9043) (w 0x1d241f3883b80de 0x272e00088210f06 0x34f4248880d095d 0x44c3e54bfd85be)) (q (w 0x68c56581091b47 0xb3c4df8ac1140e 0x21dc472888d1cda 0x2ea46fc4dad806e) (w 0x1b8c72b85370a7e 0xcfa700c03710d6 0xcfe05d87490eaa 0x13326eacdd50ff5)))) (q (q (q (w 0x1424889491b9a 0x6a45b74dcd8066 0x2d440d58e2d0cba 0x1b845e28aa11b9a) (w 0x3a341df84910d3e 0x37ac0b18dd501b2 0x12b401b80d51b5a 0x3546d6849103e6)) (q (w 0x1e0c19f8dcc82c7 0x124401983c11396 0x6ac5a841f3800a 0xc9c05f82cd137e) (w 0x35400282431cea 0xb3633185a08487 0xcfe248824303e5 0x36825b7c88703e5))) (q (q (w 0xb7c0b14da181b2 0x1d34430416397fa 0x153c2a8833e9bab 0x153c2a88b6f0066) (w 0xcfc40684ac867f 0x58c69e8dd50922 0x58e16f80cb17fa 0x395a19fc16b0751)) (q (w 0x3124750480d8a1a 0x1a7c36586c704ee 0x17242d04b6f8dc2 0x117c5448b6e97fb) (w 0x394446a4e1188b6 0x38b67088d4711be 0x85a592c0ff1649 0x35343828035005a))))) (q (q (q (q (w 0x143427e8e2c9ca3 0x124425784b1086e 0x116c1434e2d800a 0x236c0ca88f31a8e) (w 0x143421b8e2d050f 0x124425784b109fa 0x34b44374e2d800a 0xa42044e7790da)) (q (w 0x2bec33c8e009cf3 0x3a160288dda9d07 0x376c0f383051d29 0x1bcc380806d0e82) (w 0x133407e81010282 0x1424884ff1d06 0x1fe406c803301aa 0x3a0e716886b032a))) (q (q (w 0x4040f28e850999 0x154a742c7430dee 0x364742879f1d06 0x1471680330ff2) (w 0x114c6fc4e838922 0x395c29f85371d06 0x75a6fcc03710d6 0xcdc6fc4e578c12)) (q (w 0x32c0b1868505fe 0x20342564df985be 0x203616f84911bf2 0x39fa6fccaa716dd) (w 0x86c12c8ea10356 0xb240ef8bc30ec2 0x1e243a086591bb6 0x1438286f30e02)))) (q (q (q (w 0x1b8c34f8033077e 0x20241c38d489cff 0x37e473f80d9164a 0x2a9c1f3869f0dc6) (w 0x2ba26a4c3fd0922 0x234c3708df9978a 0x131c5538d491062 0xdc27f84170922)) (q (w 0x19545be86d89a93 0x79c54485b30c1e 0x6a460a8aec9cff 0x1b1475085a70cba) (w 0x6ac0e082fb04b2 0xb241828bc3042a 0x1e245b786590582 0xefc06a86e31cfe))) (q (q (w 0x1bcc3a087010e0a 0x1a7c01980050176 0x1b8473f4e83806e 0x2f0c4d385a69d1b) (w 0x162416483050c0e 0x2dbc46986590a8a 0x3a0c4688e8d0f12 0x1c0438283bf094e)) (q (w 0x133408080bb05be 0x352401980050922 0x32c20b84f509fe 0xf046a3441785be) (w 0x1e7c74280bf1cea 0x1424884170aa6 0x105e01982df0196 0x8c2168df90fa1)))))) (q (q (q (q (q (w 0x14fc29b801f0032 0x50a2a2c0370dc6 0x151427987e70326 0x3f4494806d00e6) (w 0x117c70884cd1512 0x1a1420b845308b6 0x35424884c3094e 0x203406581631c5a)) (q (w 0x19541c588e0882f 0x2dbc0f3830d061e 0x131c2a987a30f62 0x151627b850d08b6) (w 0x1e7c74280df1ce1 0x2ec27b850d0aa6 0x142568545099a 0x100a3d8ce2d0922))) (q (q (w 0x15143d8880d88ae 0x58c2488417095a 0xe9a20bc0cb05be 0x34b22a2c16d02d2) (w 0x1d046ed87b183ba 0x23941f383fd0de6 0x23843d88d4c91c3 0x2a9c47647b191ca)) (q (w 0x1ec624884c70f62 0x8540d585c90b49 0x196416483051786 0x23cc47687890b12) (w 0x1ba473f48e191ca 0x1e7c2a984ff11c2 0x40474287050e02 0x12443d884cd0176)))) (q (q (q (w 0xefc20b88db000a 0xb7c0b18e2d0066 0x1a5436947b18196 0x19e4374861711c2) (w 0x2ec47687050e02 0x117c41084cd1512 0xefc01987b108b6 0x236c71680050922)) (q (w 0x1ec60658163082e 0xa1c2198ab91ce5 0x1ec4256850d09ee 0x32c0028491082e) (w 0x1ec62c48bfc882f 0x2386436886f123a 0xe3a12bc03704ad 0xdc574438f806e))) (q (q (w 0x25ce01b897295d3 0x2bb24d9c0371365 0xdc5694aed806e 0x2b2e01b8aca95a7) (w 0x6257bc03715ed 0xdc00f4019806e 0x8e01b8022803f 0x2b0a490c0371241)) (q (w 0xdc5ef4ac3806e 0x2f7e01b8be496df 0x326a51ac0371469 0xdc4c34be5806e) (w 0x121e01b8486930f 0x274a4fbc03713ed 0x1aac20b4037806e 0xb2418149d38416))))) (q (q (q (q (w 0x2ff62f18e328607 0x326e6a68b9901c9 0x63420c84310ad1 0xcc0028d5f0e0a) (w 0x35241e089ca9a93 0x154400282df0922 0x12ac4e980cb0a9e 0xe241e08e929bf3)) (q (w 0x2fc59284cd1c23 0x142488df901fe 0x274c2a786ab02c6 0x19e45ae4df98196) (w 0x1962716c8e716bb 0x2f0c3d683a90602 0x369464d89ed93da 0x2c143c187230f16))) (q (q (w 0x12b428f855d0a36 0x1416f84911bf2 0x274c716854f0aa2 0x37e606586ab02c6) (w 0x1e2c6d289ed1ca1 0x146c58287831396 0x37e425784b10aba 0x1416f84911c5a)) (q (w 0x153c2a886ab02c6 0x376a4f6c9d30196 0x1d0425685690802 0x357c379851f031a) (w 0x10626fcc0051732 0x12c428d8e5117fa 0x35344a78df9095e 0x15442a789ed03ce)))) (q (q (q (w 0x1244355816313a6 0x253e00282df0196 0x7024e9cb4311e5 0x7024f6c71f0e8e) (w 0x4243c64bfd84c6 0x196419e875e9bf3 0x2ff43a08747076a 0x7cc27f8e531712)) (q (w 0xcc25581631686 0xb7c4108b51000e 0x1d5a19ec4910196 0x2fc266865907fa) (w 0xb7c2488dcd0176 0x32c0f984ff0066 0x221a1dac33d05be 0x2292121c8710486))) (q (q (w 0x32c19e83b51aee 0x124416f80330486 0x20cc6968836867b 0x116c41d43b5834a) (w 0x1c6438f87690e8e 0x1c00080e50486 0x41c3e5475f800a 0x229634c8b449077)) (q (w 0x1c8c55380bb01c9 0x2d1601980050832 0x2d440f487471ac5 0x12440728d5f0e3e) (w 0x21aa0f4c00505be 0x1458f47479c4e 0x389e00c87d49ac7 0x7ca716cae70ff5)))))))) (q (q (q (q (q (q (q (w 0x32c2a7855105be 0x308428e894f13a6 0x324430841f38922 0x3640c683711a92) (w 0x153c2a8800505be 0x253c28e89d30196 0x7a2308c4911842 0x7946a44a9f953e)) (q (w 0x1af2738cb25061e 0xff41b7821b17fa 0x1e0c4aa87451786 0x2dc42a785511b7a) (w 0x15a41ce86bc9ce7 0xe2c73984310872 0x18446b984cd1ce2 0x30844e9803303e6))) (q (q (w 0x12442a8854f0a3a 0x253c00282df0196 0x10e44e58dcc83e7 0x90c2568b890d7a) (w 0x36406f852b06e2 0x1416f80cb0922 0x2d444f680e48487 0x2ec5534611800e)) (q (w 0xcc121833d03d2 0x351a0f4c491095a 0x36ec19ec4cd08b6 0x7cc00282df0922) (w 0x27b629380cb09ee 0x1c9608187af0e49 0xaac675845b099a 0x27b40018e29054e)))) (q (q (q (w 0x7a427b85270ebe 0x1416f80cb0922 0x27020f4c24303e6 0x221c5a082c1064e) (w 0x12440f488711cea 0x7a606a894f05be 0x2ff444483070429 0x1c0426687411786)) (q (w 0x154c687845b0de6 0x1ae435e879f0ca2 0xd941b88e851712 0x124406c80df0a56) (w 0x7cc00282df0196 0x33a42a9424383d2 0x9143ae87a30f0a 0x357c05f8d4d03be))) (q (q (w 0x35cc266845b0c22 0x10e46a34611800a 0x18441b78b890d7a 0x116c54f8b7103e6) (w 0x12b40198d73099a 0x7a4002824305be 0xcf2308c0cb0922 0x1416f84911ae6)) (q (w 0x13dc12181e903e6 0x1d7e30885270196 0x1ac43ae87850cb1 0x1cf45e1478586be) (w 0x383c1d386990322 0x1ebe18283070f0a 0x79c675845b099a 0x2e6415382ab055e))))) (q (q (q (q (w 0x1844293875f1c52 0x1406584910486 0x202a0f4c1e903e6 0x7a40f9cb430a56) (w 0x90e0c883a883d3 0x70410a8073050a 0x1e24153874b0e7e 0x19641b787570f0a)) (q (w 0x84412146118d62 0x1dcc1c6840700e6 0x78c3b082450e7a 0x252406286110b6a) (w 0x116c22b845f099a 0xd7c00289cb1a8e 0xabc5e4424386de 0x1cc0c84611854e))) (q (q (w 0x7043a4873d0d63 0x3a3abc2150432 0xe941d58757050a 0x3e70786990c22) (w 0x1cc10881910755 0x17dc3dd873f080e 0x16bc2da864d0d6e 0x2cbc0c8400f801e)) (q (w 0xeac1c687750e7a 0x8ec11b82ab074a 0x13344a480c5001e 0x351c22d845708be) (w 0xb7c12180051396 0x29a46b080cb09fa 0x12440f484af0a4e 0xa9c1558724801f)))) (q (q (q (w 0xb466f821b099a 0x29a46b08003006a 0x12bc29384b11396 0x32c16f81e909fa) (w 0x202c0078491000a 0x1d82007c1e914d2 0xea41b780c58716 0x22940c88bc31b4a)) (q (w 0x24a439c878b00e6 0x272c5348e850e02 0x3fc22f8a8905be 0x13f46a3845b099a) (w 0x7a425785271ac2 0x3c24880cb000a 0xaac15787ae8487 0xb410d8217054e))) (q (q (w 0x13345448243006a 0x12c46a3845b08be 0x149c5348d6109fa 0x7a40078491095e) (w 0x29a440580050196 0x272c6a4400f83d2 0x12bc256843101b2 0x12440c6851f0ad2)) (q (w 0x1544479800505be 0x3c20b80cb0a9e 0x3a4a0f4c94f0416 0xe242668d63017e) (w 0x7a40198d731ce2 0x12bc25688f3000a 0x32c2a785510922 0x58c16f894f082e)))))) (q (q (q (q (q (w 0x2282121c20b001e 0xf0412146118c2e 0x23b2121c491095a 0x23940ee81e71a5a) (w 0x12c44e58e508e4b 0x2c1439187251936 0x153c0f482430a36 0x58c47984170aa2)) (q (w 0x32c248894f001e 0x3e105800505be 0x58e10c804d0999 0x2fe20f4cb23001d) (w 0xa40188e450b0a 0x3a2121c0e50002 0xcf220bc00f0922 0x7840b1473d8176))) (q (q (w 0x1da437f8bc308b6 0x3946af87190e42 0xf140074163800a 0x1cf627b873c83c3) (w 0x90e38e87510485 0x40c01485310e51 0x40e0028b511abe 0x16440c88341074d)) (q (w 0xd7c10c89ff055e 0x58c029804d047e 0x40c01881af1abe 0x116c22f84cd124a) (w 0x1cf4121873b15a2 0xb7c24881e10962 0x105c0078879000a 0x299406581e909ee)))) (q (q (q (w 0x40e0f9800f0922 0x1424880ff0679 0x1474007810310f2 0x32a0f9c0cb09ee) (w 0x3c43c80051a8e 0x1cc40a88758847f 0xc1c1d381910e72 0xabc11f845b099a)) (q (w 0x357c4398b99054e 0xb7c2cd8b510caa 0x32c27b851d000a 0x78425881f30a56) (w 0x17d435681030922 0x5460f486b3001e 0xc42c882c902c5 0x21e416f85f502a2))) (q (q (w 0x7cc29580cb09ee 0x12440f084b103d2 0x58a081c00f0206 0x27fc5aa835f06de) (w 0x7cc0f084b10206 0x12440f484f70a56 0x3c43c82df0196 0x5461e28ba48207)) (q (w 0x12c2081c00f0206 0x39145e641639b42 0x16145ec8e4707da 0x7ce00780050922) (w 0x7a428f8e2d1ba9 0x8fe08182df1a7a 0x90e4398b5916a9 0xe242ce826506f1))))) (q (q (q (q (w 0x3942048b25041e 0x7842588c9b0486 0x1c8c3b787b91b4a 0x157428d8b050f06) (w 0x8fc0f4851f0ab6 0x32c24885510a9e 0x40c007800505be 0x40c16f8d3c83c3)) (q (w 0x6401187ce847f 0x116c22b8a048487 0x1fec29480051a8e 0x24dc705433d89ee) (w 0xd0622d84cd01fa 0x1471685291a8d 0x4a42bd437989ee 0x69417c8e4d024a))) (q (q (w 0x1b8c49b8a350346 0xde2092c327059e 0x8fc3a3833d0682 0x7a4286800f0922) (w 0x37ac16f80cb03c2 0x4a60f0810305be 0x1f2a11fc33f0749 0x9143d1433d8046)) (q (w 0xc2c2a9838b0712 0x6bc25886551ae6 0x2e0c1e583ed036a 0x1416f84910eda) (w 0x4a40f08103001e 0xa1a122c0cb09ee 0x14a4143433f8816 0x143427b833f048a)))) (q (q (q (w 0x40c00280cb03d2 0x2f14574410383c2 0x7c3e842458dc2 0x912143c0190046) (w 0xcfe43588d31062 0x19e41cc88371365 0x15f43168b2d0db2 0x1b8c3638947032a)) (q (w 0x78419f83418d3e 0x7a428684f703e6 0xb7c06581290206 0x19e430b8b2c86f3) (w 0x7cc19f837910de 0xb7c08181e909ee 0x54409481e10196 0xb0c687400f801e))) (q (q (w 0x40e22d880c8197 0x3182094c0cb141d 0x389a0a8c1cb0bae 0x168a0f0c023003e) (w 0x7a62eb81c70bfe 0x7ce0d381a305f1 0x16a216fcd071b65 0xcfe2eb81c70bfe)) (q (w 0xbf455783591049 0xe5c01b43798396 0x1b5a1f6c10f006f 0x43c1cb89410cce) (w 0x24140c144178cfa 0x43c1cb894119ca 0x154a0d0c67d0342 0x1f02298c40b081e))))))) (q (q (q (q (q (q (w 0x2bb2316c0190046 0xe6465346ad982a 0xbdc394c9b30d67 0x1a7c5e286ad0cc2) (w 0x1cc61cc82568d5b 0x19840e18d2f15d9 0x60a39cc2f705fa 0x28608680a1195e)) (q (w 0x2d92094c4910251 0x2c941d486fb0202 0x32443b0473b8716 0x1cfe39d873d96e2) (w 0x1b6a3abc85f1092 0x5444f7873b0e7a 0xcc1df80d50eae 0x1da65b989f28ebf))) (q (q (w 0x36f43c18ae70ebd 0x154400784310abe 0x12b45a689150a9e 0x13cc62b475f8922) (w 0x336c083810d0f82 0x17d435e476d8fb6 0xe2c5a281f08edf 0x3940038b251a9a)) (q (w 0x15446de871d0ea2 0x1dce0c680330a9e 0xf043b98ae713dd 0x61c0c7876d02a2) (w 0x129c16d875f0ad2 0x2d3406a800f0986 0x245424884ad077e 0x6fa3afc5590d0a)))) (q (q (q (w 0xb9468387450b2a 0x1ae421c86511b7a 0x217c423836b0d7a 0xeac14083a68edb) (w 0x1e161b587758e7a 0x21da3d7c861111a 0x1ebc094873b0e7a 0x12442568033169a)) (q (w 0x30fc437473b922a 0x24f458181dd03fa 0x19f443b810f072e 0x10843c288108e7b) (w 0x10643c1873b0e7a 0x1544218855f1b7a 0x2454019876d0a9e 0x3c24884ad169a))) (q (q (w 0x204279814a8f0b 0x1ebe06a84a70fbe 0x1ebc406c1290ee5 0x156434284c30832) (w 0x12b45a6854f0aa2 0x1ebe0c781870922 0x20964308d271119 0x39a435e839d1219)) (q (w 0x1db41e087ae90e7 0x12442568b4d0066 0x1e142b481870342 0x354007875f0eda) (w 0x12442568033169a 0x1dcc3ab475f922a 0x153c2a88dbd0f06 0x35cc48647578066))))) (q (q (q (q (w 0x15a435e818d073a 0x1d5c21884391cd2 0xcc4193896710be 0x12b40198b4d05b6) (w 0x16542fb47578922 0x1ae43288d0705ca 0x259c6c3882506d6 0x1ee439d880d0656)) (q (w 0x15446de84190f06 0x1d5c3b6832b0a9e 0x12b45a689150066 0x1d7c1e0800f0922) (w 0x220a39dc491095a 0x21ca1bcc88d06f2 0x1d5e24884ad0872 0xde23afc65105c9))) (q (q (w 0x1d44944379878a 0x1c0438487750312 0x35cc08083710de6 0x3c1bc88488e13) (w 0x12b41df891501aa 0x1b449443798922 0x1dce0ca876d8282 0x116c26680bb0e11)) (q (w 0xcc16d8709801e 0x1dd648a8491095a 0x15c37f838b061d 0x1e160728d5f0e32) (w 0x163c2d687630f11 0x2c946a686590716 0x35cc2668785017e 0x394c5c48d7506e2)))) (q (q (q (w 0x1dd42c7cd4709fe 0x16439d8b7106f2 0x1244256803305b6 0x3f43b94379922a) (w 0x1dce248845b099a 0xbe42d382d1192d 0x1b6c0e58173155e 0x354007837910be)) (q (w 0x245424884ad077e 0x1e843d2873e86f3 0xdc46b985530eae 0x103c20580330d7a) (w 0x1cfe24884ad0872 0xde61bc84910e5d 0x124425680330e11 0x259c2c7c58f122a))) (q (q (w 0xb6c02c873b001e 0x245424884ad0066 0x12b41e08b7106f2 0x173466647098922) (w 0x3c198885e8e5f 0xcf21bcc70906f2 0x221219ec019003e 0x117c2d485af0b9a)) (q (w 0x16546a3888308b6 0x194432682e50356 0xdac2f886b91712 0x3c4248861104a) (w 0x12b41df80590e76 0x36ca384c49106f2 0xdac68382e50b2a 0x36c06582c31a4e)))))) (q (q (q (q (q (w 0x1d5e24884ad095e 0x1cec00787090b1e 0x12bc256803300b2 0x1cfa2c7cb710922) (w 0x163c21c88251a4e 0x12b425780590e76 0xe922c7c49106f2 0x1c261728db304b6)) (q (w 0x1d7432c81eb0f15 0x1c241ad83670f5a 0x1b6c2c68345060e 0x351c22d845f099a) (w 0x1c0437d800f0922 0xd163d482c30a62 0xc341c585ad03e1 0x16d2263c4c70616))) (q (q (w 0xb0c38483070c2a 0xd6c1b387608b5b 0x1e2c61885ad0e7f 0x131c26686db0b1a) (w 0xd1420984ff0cb2 0xb0c3e387010eaa 0x21dc06d81290196 0x1cec007858f111a)) (q (w 0x12bc256803300b2 0x1fda1a2c49106f2 0x2b9c1a2437986e2 0x13fe3af86b88827) (w 0x2e246da88211a8d 0x163e693836b0872 0x104c5a682ff108e 0xd1448a8491095a)))) (q (q (q (w 0x1cf22d6c00f0e76 0xd142d6832b0826 0x24542568b4d0b1e 0xd1417f873b0922) (w 0x21dc5b584ae868b 0xd1624883450826 0x104e2eb85fb0b51 0x133426383891b89)) (q (w 0x35cc00380bf164a 0x1ab2263c00501ca 0x3c3fb458f8dc2 0x4041f384cc8b5b) (w 0x1cf606c8d490e77 0xb6c00788490b5a 0x1244256854f0aa2 0x5444414775922a))) (q (q (w 0x2c923c2c331077e 0x133435580bf1c22 0xcc00282db1ae6 0x2c7c2488915095a) (w 0x1416d8d73099a 0x245424884ad0066 0x2c8c3ba87850e7a 0x153c48a80d5095a)) (q (w 0xb6c1a284910aa2 0x1ab60f986ac8e7b 0xbe44d9866119c1 0x1dd60e581f302e6) (w 0x2a823c2c3991951 0x1a7c37187898e52 0x3c40a885310aa 0x2abc36185a68f17))))) (q (q (q (q (w 0xcc40e581730eea 0x19e455388dc8d87 0xe643c286d701fa 0x1b8c39c89b3032a) (w 0x7cc34f86c311a2 0x354248878b0662 0x2c8c25784ad077e 0x2b9c1a284910e7a)) (q (w 0x19e41cc8d688e73 0x1e2e21087fa8e7b 0x4a426347a190c2 0x1e0c20c871d0ea2) (w 0x153c2a884911b7a 0x4a437e471d8782 0x12b402c83cb0832 0x15442488739095e))) (q (q (w 0x108440347518a9e 0x1ce43d0875110da 0x1eb60808aa68ea3 0x1fe406c8d4911c2) (w 0x1ebe1df86ab0922 0x16343d784210e39 0x15442a787a10ea2 0x1641a286ab001e)) (q (w 0x1ce425784ad0066 0x3843fd471d8922 0x1ce425788610ea3 0x27a440347a18922) (w 0x12bc25686fd01c2 0x21aa3d7c4910e72 0x175c2d0480d832a 0x1aac700891d0cba)))) (q (q (q (w 0xd1400788470b1a 0x124439c84ad077e 0x201238ec7af0e3a 0xd647174739832a) (w 0x16b43708aa10826 0x1ebc38e82c301c2 0xefc1a2869f0f42 0x104e24884af095a)) (q (w 0x104a2d6c1930fad 0x163a1a2c3450e9a 0x1c76198841383e6 0x147c28e88110fee) (w 0x2eca3d0c00f068a 0x74394c6e10e52 0x1e8407680f3004a 0x147c28e850d1022))) (q (q (w 0x1ca444647a1868a 0x143440e87fb0a56 0x39e426347af868a 0x1e9438d84db0962) (w 0x10cc21b879f0f46 0x12446a385530a4e 0x1641a284f7001e 0x16a2263c7a10f5e)) (q (w 0x175c2be82350c76 0x201c26dc1cb0dd2 0x941df807b078a 0x35407680f312e2) (w 0x1fdc40283310eda 0x1434007889f01fa 0xd14263845b0e72 0x1ca446d44c78f42))))))))) (q (q (q (q (q (q (q (q (w 0x1e144d9463b9062 0x2054394885e8e37 0x1db419887728edb 0x136c36d4773801e) (w 0x1db419887cb00f6 0xefc07980ed001e 0x12443b980d50962 0x1c6c31c897689b7)) (q (w 0x1b2c2be857b0272 0x136c34f86e30d8e 0x3f43b683310ee6 0x116c31d8195099a) (w 0x131c29585291a8e 0x13dc286800f0922 0x131e02c87a1068a 0x1cba26dc35f074d))) (q (q (w 0x16d446946398396 0x117c18d81dd03fa 0x19f46a3839708b6 0x13dc4028529112e) (w 0x131c19382cf068a 0x18ee3d0800f10a6 0x70c0e48df91595 0x3f444f472f9062)) (q (w 0x1ff46a3894108b6 0x149c19382cf09ee 0x131c3d083450a56 0x1dcc0928d3c8ee7) (w 0xbfc1a2850d0c76 0x14ac3fc4125898e 0x1fe2263c125068a 0xd14435863b8a3e)))) (q (q (q (w 0x13dc6a34773824a 0xf14127479f8a52 0x1fe43cf8103077e 0x21dc371855910c6) (w 0x1dcc1a2850d098e 0xaec12b4125824a 0x14ac402424f856a 0x1dce1a2851d098f)) (q (w 0x1bec5928153018d 0x4a417484b1006a 0x1cd424880cb0586 0x146c3c387fb0253) (w 0x147c0028551160a 0x54e1a284f7024a 0x147c0a9874d1021 0x1e6a0a9c773068a))) (q (q (w 0x54c3cdc8db0dc2 0x283c258479f8ee6 0x351c2a984370f52 0x4a43cb455389ee) (w 0x13dc2a988f50f3a 0x14094c4910196 0x54c3cf82c31982 0x54e09283450ee6)) (q (w 0x1ce22a9c741037d 0x12ac08147738ab2 0x12c44a986f88f2f 0x116c22b84cd0f2e) (w 0x156427b84911a8e 0xd142938153000a 0x25923cbc12506d6 0x6843cec94101aa))))) (q (q (q (q (w 0x1dcc1b581a1821e 0x3c4b487f70ff6 0x1dcc6bc88108ee7 0x1dce0a981250ff6) (w 0x21223cfc19502a5 0x1e86007885f1af2 0x1e8e44686e31d0d 0x1e843d1832b0341)) (q (w 0x14ac3cf836915f2 0xd1428684910ee6 0x4a20d0c153024a 0x54c2ac83450f2e) (w 0x4940d082ff00b2 0x19642c981be8253 0x1c1437987ab0e82 0xd840b28373018e))) (q (q (w 0xa2c17384b1006a 0x16409480e10a56 0x68417f80cb0586 0x13dc0078491024a) (w 0x72c6dc40c7868a 0x4961e28e6a8197 0x1c142c984fb0cb1 0xf840928bb88253)) (q (w 0x49628e84911cd6 0xba41738b070251 0x1a6c26441298962 0x7c01241538922) (w 0x1ca20b2c0190046 0x20443fc81a18fea 0x54c28f851d0a1a 0x1540a98125018e)))) (q (q (q (w 0x124400288fb0992 0x260c40e4125818e 0x12c20a9c1a7034a 0x1a5c73243459cca) (w 0xdc435e86b90872 0x12bc25680bb0ef2 0x12442648055000a 0xf9440444fb91f6)) (q (w 0x1fdc3fd82cf1946 0x3f400789670a56 0x1ba420a84088b27 0x105607e814100da) (w 0x12441a2850d0956 0x14542938055000a 0xd1234dc59301fe 0x124434d834581aa))) (q (q (w 0x14542938055000a 0x14ac2c9873901fe 0x164c19887f68b27 0x1244264800f100a) (w 0x1fe427d852b11f6 0xbd227dc4fb0a56 0xb3c565872f06fa 0x104a2c9c3311062)) (q (w 0x236c19884af01aa 0x104e007849110a6 0x215234dc5cd0b49 0x26cc4a189e90bf6) (w 0x217c37181950f0a 0x1a6c4764773902a 0x1b6c0e583e5155e 0x1b8c356469b877e)))))) (q (q (q (q (q (w 0x1dcc198869b0d5b 0x12bc25684c901aa 0x124420988fb01fa 0x31c09284fb001e) (w 0x162457d84c88827 0x1bf40e386090b4e 0x211c24884ad077e 0x19e45768877001e)) (q (w 0x13240ca878515f6 0x21dc37188fb01fa 0x1244209881910d6 0x104e063812509f6) (w 0x34ec17c80c90f19 0xcc4167872f0b26 0x3c38e88528b27 0x20142948517068a))) (q (q (w 0x23ec07f81010992 0x214c46d85931102 0xd16002800f0922 0x3f45628be50641) (w 0x23ec33e869f0dc6 0x3c40a884910be 0x164e6d1888c8a53 0x23b2397c1fb0f95)) (q (w 0x35fc0ee81fd159e 0x14a4356888d1b5a 0xd1447d80fd0a1a 0x31c09284fb0826) (w 0x35fa3b9c00f12ce 0x1322397c88d0e5e 0x8ac14a806b07be 0x26cc3e7807b03ee)))) (q (q (q (w 0x1b8c4a38ad305e6 0x1dcc07680f30e5e 0x14a447d80fd02a6 0x1434007849112ce) (w 0x49427d8413068a 0x1a6c20a4295818e 0x3c286876d0662 0x145c7324415832a)) (q (w 0x3542588811086e 0x10560028491082a 0x1e1a294c3310d59 0x6841a0851707d6) (w 0xf1c37d850d000a 0x3542588437000a 0x13243b684150a52 0xa5447d80ff0202))) (q (q (w 0x13ec0078491068a 0x104c28680c7024a 0xf8458f81628343 0x37aa0b1c5170922) (w 0x31c09284fb0342 0x13240b187f8852b 0x23ec14a80ff0202 0x124400284130342)) (q (w 0xb1c58f4163818e 0x2e2424882e70962 0x1d5c1f08ad08343 0x2ec07186fb1cfa) (w 0x3c44b836b0342 0x1244264879b00aa 0x31c0b1812511f6 0xd061b38db6852b))))) (q (q (q (q (w 0xa541618cc11009 0x251a092c163024a 0x23c4476429586b2 0x2b4425643458db6) (w 0x104e24883e1163e 0x104a20ac1970fad 0x68406d80e30df6 0x154002836b1712)) (q (w 0xf9438988088343 0x384408869f0dc6 0x23ec24884c90342 0x104e0b18125018e) (w 0x1e8227dc01f0c59 0x23ec24884c90342 0x145e0b18125018e 0x2232121c01f0485))) (q (q (w 0xa5437c4345868a 0xf941a2850d000a 0x12c4257805507be 0x13240d085170922) (w 0x104c09280c711f6 0x366a092c1630922 0xb9c094803506ce 0x49416180ff0516)) (q (w 0x68420984af0962 0x1447d84c900aa 0x31c007849102c6 0x4961c38182818f) (w 0x4a603d810d0281 0x58e0fb807b0455 0xebc0d0c3c71b8d 0xd162198402852b)))) (q (q (q (w 0xebe4d982930455 0x35407087390281 0x10ce13182e48827 0x145e377847f0af9) (w 0x31242eb85fb0599 0x14a61398256859b 0xba41738261037d 0x7f42d888e68c5b)) (q (w 0x1a6e2f285e303ba 0x23c437ccdd111bd 0x178c2f08bf511ce 0x3c06388590bca) (w 0xf1431c88de8e5f 0x17942f18bf511ce 0xefc00780c710b2 0x237c06a8cc28c73))) (q (q (w 0xb0431c8ba50962 0x21642f285e70cb2 0x31c4388491001e 0x3c42c88710662) (w 0x8e44c14639818e 0x221c34d82c10e5e 0x12442f386590586 0x3c42c86390bca)) (q (w 0xb0c007896b018e 0x179424885e70cb2 0x182a007c0c70c72 0x6742e140c7821e) (w 0x8e63728416833b 0x18e60078ae710ea 0xeba34dc8a91595 0x147425743af85e6))))))) (q (q (q (q (q (q (w 0x174e2e98c6a8e5f 0x21d23abc1c71411 0x3c31c832d064a 0x41c08688ac864b) (w 0x18e630d85c0865b 0x2c8a3b6c18f13f5 0x3c40787738a56 0x1bbc24585808ef3)) (q (w 0x20e469288ea8f1b 0x186c1fb89f68f2f 0xbe41138d2511d6 0x1ec45682d301da) (w 0xdec15a879700fe 0xfde42084c31366 0x1a8430085171139 0x24d41fb86cb0d9e))) (q (q (w 0x236428681950dde 0xfde00788f7001e 0x22b23cbc1951979 0x3b407982f31ad6) (w 0x56414f42f38282 0x2274113881a853f 0xb4c076829f05f2 0xbcc03f807b115a)) (q (w 0x65442089b3056a 0x2272179c8f70dde 0x1b2c36786a10c02 0x23dc377851705e6) (w 0xfdc07e8797032a 0x3c46c88f70a1a 0x35448a42f39646 0x203c28f8b2287ef)))) (q (q (q (w 0x1de4179800f0a2f 0xa7414b822a85e7 0xe6445686dd00fe 0x14ac407429d8252) (w 0xf944754779801e 0x8d42e682088f2f 0xe0c03f826b0456 0x198416888ad053a)) (q (w 0x72c17c86a70252 0x4a60ca83f707e2 0x9dc2d383bf1405 0xbe455782d10706) (w 0xa761ac86ab0396 0x4a647186ab0251 0x238c09483f702e5 0x4a600788d90ef2))) (q (q (w 0x2aa40e5829d05f9 0xc9409484910a3a 0x4a600782f311c6 0x168a14ec6ef1891) (w 0x1dd2192c5fb0bae 0xebc64547758dc6 0x251c4d981f70456 0x24521d7c6e30396)) (q (w 0x1ec1d787798a1a 0x1dd406a80f3115a 0x238c1f888f71082 0x285436143af801e) (w 0x147c1fb880f0a3e 0xebc46c8491101e 0xebe00788f711c6 0xeba1fbca0904ad))))) (q (q (q (q (w 0xfda094c2f30252 0xa444d987e1155a 0x1f3a179c231046a 0x43449143af820e) (w 0x1bc434943f780f6 0x1ec3e546c38bb6 0xc46b9477580fe 0x16946aa85a28f37)) (q (w 0x1e863388d528f3f 0x6540a541298252 0x72c4bb82f28f47 0x176c375869285e7) (w 0x168c0238d548f57 0x198417c80478b4a 0x70c12b47af8cba 0x1f8617b82fd05a2))) (q (q (w 0x1b0a3fec1eb0b61 0x14746e746c389e2 0x3c3d088749043 0x2e4425641298252) (w 0x4a41058932904b 0x189c36e4129801e 0x21ce5f68aec8c4f 0xef2444c4711869)) (q (w 0xbcc192807f00f6 0x227e0e583f10bae 0x22a631186791659 0x238629b853f03c1) (w 0x196425882e10b35 0x20ee086883a85c3 0x203a47ac1dd0619 0x2c4a47dc2c3147a)))) (q (q (q (w 0x4341d74905806a 0x24761e28b9e875f 0x4a447b836b11c6 0x248e00786e911b2) (w 0x13341ef8e890f2d 0x1e5e2eb849101fa 0xdc19f83bf173d 0xde00788410656)) (q (w 0x95a19fc76d0fdd 0x23ec4454929945e 0xdac4918797006e 0x4a400788f711b2) (w 0xdac48e40378dd2 0xb7a47dc1290f2f 0x28b406d84cd07ce 0x82c47d88830586))) (q (q (w 0xdac07e851d000a 0xda1f3c4910252 0x2a0c1dc40378dca 0x283c6d38b04923b) (w 0x24de1c48e169247 0xf1439d89230961 0x4a444688af0922 0x8224a4c49113d2)) (q (w 0x1db43f5494f8522 0x349408082de92a7 0x28b406d82c30416 0x254c28e812906d6) (w 0xdac51680d519ca 0x255216fc51d0252 0x17da28ac5270a2a 0xcac20b49539c7e)))))) (q (q (q (q (q (w 0x203a4b4c03712cb 0x124409488f715ae 0x11fc44e496b801e 0x25de4eb880e92e3) (w 0x12142c049838922 0x1b0e19a86c29383 0xe5c52849cb92d6 0x12c4659841293db)) (q (w 0xf1469283e501fa 0x4a424888d3066a 0x1e9a209c96b11f6 0x104e4b58413066a) (w 0x1cb62ec83350e59 0x176434648fb91a2 0x220a4fbc67113e7 0x27cc1f3472d8e5a))) (q (q (w 0xdc19a867105be 0x23ec396805912d6 0xb7e01b896b0826 0xb7c1f3c3350ba5) (w 0x25a44e5803712d6 0x272c4a488da85bf 0x2392209c2df12d2 0xdc19a841313ee)) (q (w 0x362a01bc2df12d6 0x63c5fd42df83da 0x1cb6660880e8827 0x1244371897711b1) (w 0x23ee00780370252 0x12440d089230959 0x1cec06d854f0aa2 0x18b20d0c1290922)))) (q (q (q (w 0x248e1e386f30e82 0xace15c82b304ad 0x23aa15cce13037d 0x133455383df11e2) (w 0x25263a1870a91e3 0x4a44b4c0e1101d 0x25de49f896b801e 0x272e29b853f1139)) (q (w 0x27de1c4838b1b15 0x312502ca1b0b8d 0xb0c39640c58712 0x3c24888f08e5b) (w 0x25dc471800f1116 0x3c094872d001e 0x222c4b6841691e3 0x248c258496d801e))) (q (q (w 0xb0c08080ff12d6 0x82c24888f112da 0x25dc47d88ab0252 0x18244a148f1801e) (w 0xdc36f88f091f7 0x25ae278857e9247 0x161417086951049 0x209624882e1878a)) (q (w 0x25b629b853f0485 0xf9e4b283e71109 0xcd44f988251105 0x4a41f389650ce2) (w 0xf9e491803711e2 0xcd462785d311a5 0x313c4f988d092cb 0x25944128671066a))))) (q (q (q (q (w 0xcd42e9880892cb 0x248c4b2849113ae 0x25de094803711e2 0xbfc02c81a111f1) (w 0xf9c4bb89650922 0x4a401b88f11246 0x12bc4ad82e68343 0xf9c16184910342)) (q (w 0xdc34f81291246 0x6860d18324806f 0x2372192c47b1571 0x21b21f3c5cf0baa) (w 0x183c54449239646 0xf9434f86d512b7 0x17e62fc889892cb 0xe644d988fb15d9))) (q (q (w 0x395c2d24899962e 0x1942e148fb8b42 0xcee286833a92ef 0x186c30c842d04ad) (w 0x198c35086a30b7a 0x95a504c6010c06 0x18943018a0f8726 0x190a312cbf3103e)) (q (w 0x29c251ac60304d6 0x1a046c94a51856e 0x29c6314898694cb 0x31e254fc9731901) (w 0x2ae62ea8589176a 0x196c32e89cd1541 0x27362ea86eb0bf6 0x9a64ba82690b45)))) (q (q (q (w 0x2cf44bac60314e1 0x124471b88330d3e 0x18a451c4a718dd6 0x2c8c40346298cee) (w 0x1a7c31486c70a1a 0x1bac3bb8a7101c2 0x143431487529473 0x1aac3bb8a391246)) (q (w 0x275c40346298dd6 0x18923a9c4911c6e 0x27a2312c6eb1066 0x250c3758a091302) (w 0x189637584910c4a 0x24c64f4850d1261 0xe4c39849818922 0x237433889650e63))) (q (q (w 0x180c4c088331106 0x18944c0c9430dd6 0x16ec40346258dd6 0x1d4e3a980e106b2) (w 0x1d4c31285cf1301 0x291443646258dd6 0x314c32147538dfa 0x28d41a482570526)) (q (w 0x155c30b881f0b06 0x2a9a2abc6eb0b9e 0x322428f8a910f36 0x164248886f1246) (w 0x1d4c2ab886d10c2 0x189440c886d0dfa 0x1bac49845578c52 0xd6443d46258922)))))))) (q (q (q (q (q (q (w 0x31d2312c3c50c4a 0x189446886eb0ce2 0x153443546258aae 0x173c2788a5a8a9b) (w 0x18a4704886e8c53 0x21b4435854d10c2 0x153637585570c4a 0x16842d18ba1102d)) (q (w 0x17ec3758aa10cc6 0x275c40445578baa 0x160c2d946258922 0x1d4e0f38a150b42) (w 0x14342fd84910ff6 0xf9448a80e10baa 0x175428687770c4a 0x17543bb46258dd6))) (q (q (w 0xf943a947778dd6 0x1ddc27888d31102 0x2ae428684910c4a 0x175434585fb13b2) (w 0x189625386eb139a 0x1a343a9c2ff1335 0x256c51a47778dd6 0x21844b2834906fe)) (q (w 0x18944378afb0eee 0x27644e68ab90aae 0x129c2a685fb0baa 0xb8442b454d8dd6) (w 0x155e4eb87f685c3 0x18a417046258922 0x1bac248862510a6 0x155c42942e1908e)))) (q (q (q (w 0x17544e6868b09e2 0x153442382e110aa 0x38da170c4910dd6 0x250a2a6c49112d2) (w 0x155e2a688e30bf6 0xb8446c898310e9 0x155e37785568c4b 0x2c4a314c5c918dd)) (q (w 0xdfc1388aeb077e 0x17ec3bc8c490d46 0xd64377854d11c6 0x21d440780e10aae) (w 0x1a3a170c2e10c4a 0xeaa2a6c677065e 0x11d42b34557831a 0x1a3e08781488c4b))) (q (q (w 0x25523bbc3871bc1 0xd241bf4779858a 0x205e0d682e48f37 0x222a48ac9911115) (w 0x260c46c8d790e5a 0x141c252472d90ea 0xb5449c835701a2 0x141e037821881a3)) (q (w 0x28c04f82a31409 0x28e1678dc0813f 0x2ea2151c10f075d 0x1ba464943af8dc6) (w 0x206e377881a9263 0x26ba0d0c1a90341 0x97c5c349398766 0x26060028d5e92d3))))) (q (q (q (q (w 0x25ea4c1c4e11bc9 0x146dd497b8d06 0xfb619583ec935f 0x227a14fc01b053d) (w 0x2ffc3f0489f8662 0x18de31b89748fc3 0x2821c7c1f3071d 0x175441a40a18036)) (q (w 0x27e14d809e906b 0x26c214dc1eb17b9 0xddc6df49758366 0x28621280a09363) (w 0x15a2005c6730015 0xccc00549cd8a3e 0xe5c63f400b85c2 0x19dc19486df072a))) (q (q (w 0x275e00582e1059e 0x20d663e865d1069 0x220a4ecc39316dd 0x220450c8b231132) (w 0xb6c40e899b189e 0x2dba504c6df0ce2 0x285660a89b31502 0xccc52988370d3e)) (q (w 0x276250cc6df0ce2 0x1a7c41989d98732 0x25941998a531473 0x286449f86df0ce2) (w 0x226442a49659412 0x1b7c4b28815127e 0xb8400589d70ce2 0xebc4b6870c8017)))) (q (q (q (w 0x25b646f803692cb 0x25b2176c2ed0015 0x2c49f82ed0bb2 0x196c33383228017) (w 0x1766005872c85db 0x210449f878911c5 0x2c2ec86e10d3e 0x176659b89428017)) (q (w 0xbd44a18a810a51 0x14a6193839515a6 0x14a232dc18d101d 0x10b45764529859e) (w 0x19c44d6861d0c3e 0xdec540472d8dbe 0x1a7c6978b6e86f7 0x1b7c06a81f30ce2))) (q (q (w 0x226249fc33306f6 0x24fc44cc6df0ce2 0x2c06a833303e6 0xe64313493f85c2) (w 0x24fc28b88e28c4f 0x1a7c37087888a2f 0x281c34d47899082 0x210419382cf0146)) (q (w 0x24fc3c485168d37 0xccc50a451785c2 0x20c436f86710d3e 0x1e26170851711b2) (w 0x16242e586230b79 0xb8444c87888b7b 0x145e28b88d91062 0x1ca22e5c0e11011)))))) (q (q (q (q (w 0x24fc47188411c62 0x2a4c4e5478985c2 0x1c6a44cc1950af6 0x65435689430266) (w 0x35417085fb1132 0x145c3c488410016 0x2e28b86e3127e 0x237a170c6711275)) (q (w 0x27cc01b88e7104a 0x1b7c19a85d30ce2 0x145e00581290016 0x174e2f085e50df1) (w 0x2a356c9b30fc1 0x2e28b88ef11e2 0x145e5e28973103d 0x2a37cc43f07b1))) (q (q (w 0x19ac18e400b801e 0x26e4314471b8cba 0x2cc412b47898b12 0x185c55b48259366) (w 0x225244cc1a50352 0x23c670182eb0376 0x24ee29c854109f5 0x244a022c0450981)) (q (w 0x60a49fc69f15de 0x14fc206496d8136 0x150444e49b98a6e 0xa4c12b49cb8a72) (w 0x14e42a081648527 0x275e4b4859882cb 0x23c24f9c53d1001 0xdb43b04a098e7e)))) (q (q (w 0xdcc3b04a1586ba 0xf244b0436186c2 0xb9a1b9c1bb160e 0x96c1d54961858a) (w 0x264250cc36705d6 0x15c2674a4586ce 0xeda52dc101061a 0xf44216801f0046)) (w 0xeec25f43d187ae 0x7c00c8bdf0046 0xa71885a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(4,1182075622925584638699248678375628351238979588),(5,16979255381),(6,33551602609416438540681262),(7,8120885333),(8,1805979735667294212),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,80273342496796),(27,92915846799445),(28,62871669684270893737582734),(29,846777897163235461),(34,8117540287062857785477),(35,8560320698774942154901),(44,1491011),(45,118761685328007),(48,1035923583082487951),(49,20771337609745775726571586984662646828),(67,1108005919353659542),(79,9076838540038198648975),(80,13892845703),(81,125906363785349),(82,7600779218981177393286),(83,1153060605579944047),(86,7969934780135912947860),(98,1819512527802261548),(99,1013428675763691668),(101,1031427681043259561),(104,5071174397523272421231499501068471),(116,563005485268770898),(125,116560313360519),(129,6375989316),(141,127008090284179),(143,118761685901447),(146,87970997715007),(148,92914571714612),(167,85232664866591971570057243),(168,8449491592453157101716),(169,101166009729078),(177,6789194548878142374023),(178,1139532216055480348),(184,100617260679318),(185,1031427680908943508),(194,8043636202331213807758),(204,131406002446470),(205,105181121517887267174752284),(206,74357498236005668575559814),(207,8781695141208258961583),(208,139103590228131),(222,120960709206197),(223,10773348923201055662084),(224,10773348927599370608644),(233,119989023840511190087385094),(235,810742502202318980),(236,1026915284316102788),(237,1026919682362613892),(240,981897982156111924),(244,125909249401001),(247,262460819745340580137078677510),(248,10847144907794660253702),(249,101167217795220),(257,819750800968704134),(258,1035927981531660455),(259,1035923583082487942),(260,1035927981531652230),(270,119989097627488584571437060),(273,486445391383273513),(274,959370087072440498),(276,53330475032593),(284,16711614647),(287,51131451834397),(289,981897982156128310),(290,139103724544162),(294,68725986926624),(295,102266461036706),(296,14610298722576773791788),(298,17614238573116594006839822205619388460),(299,102266259734690),(302,32040334703960659788636198),(308,71335183677961894102442152),(311,1153052362061512877),(323,1035947774888738918),(325,30240126828564),(327,8032106581893267862889342724923406),(329,860289795288826018),(330,32039855016569794759639046),(333,56628540219439),(334,1139548160047980764),(335,986376289391894672),(337,10134519862),(345,837766848812695697),(348,262473513614020486333089488900),(358,9445872502353862099113),(364,837769598330101906),(366,1031445273027510324),(367,17614360195764928077432756408097587204),(368,139104932921560),(374,1130507972356915350),(377,76473118411300978417803400),(385,441397847418920998),(395,463918594536169513),(396,855785096552431766),(400,9076653869361651949718),(402,53330877685777),(406,136349576364152),(413,77380587539269637263237140),(414,1135026966690889852),(415,1116971880478941276),(416,55528894382125),(417,262474118076930293647676858374),(418,51132458647620),(425,1108009767241474203),(426,32988100558865),(432,14905446626656480772125),(434,68725651234845),(441,55528894136325),(444,92367365840936),(445,9335079424828760301736),(448,16912982196),(450,1842030525804879918),(455,9076626847213997441172),(458,9445872477612367298735),(470,80273342496835),(471,139104731537615),(472,1135034664748851407),(474,10939580516),(475,887298196832829572),(476,896305396087570564),(477,950348591616016516),(478,124804368744580),(487,11953940565911115702276),(488,1031444175731146949),(492,116561924366468),(493,125358017388676),(494,455616947075850039990990995590),(499,136904834859108),(502,100616858050722),(504,125906229469331),(506,126458200178887),(507,1013428675763576967),(508,126457663250566),(511,815244451354149009),(518,981901280825409620),(520,16779165879),(521,6510329873),(522,123705862881296),(523,17181376695),(524,15053020595190753755202),(526,923326993851793540),(527,138553499295956),(528,53332018634781),(529,932334193106534532),(531,56631426015279),(532,986377388634980484),(533,68725986803741),(534,119860593524899),(537,490925348289396781),(556,56631426162767),(567,1117020816129425449),(579,1013429776952729733),(592,120410953269398),(594,981902380739747986),(602,99515802632276),(603,74357424381469331744735366),(610,11769500150070453567554),(611,1008875042450939989),(618,118761685827734),(621,68723637968928),(637,981897982156013608),(638,52232909922324),(639,563000534983155748),(643,26391030841351),(644,29140413816852),(650,2535563671855448907461402672087084),(651,1139537711600148642),(660,77380587534758896716808354),(663,2150173130585465956269840052797468),(664,192420978090061),(674,51131451678741),(675,53332622876701),(678,140754200232119),(681,14315123785353289572356),(683,53330340872221),(698,137455464202465),(707,136903627808918),(709,15436906723),(711,1139511872942522516),(712,37782953708079925550268453),(713,9297839136966555172918),(726,10804756496),(733,454910295635566633),(734,136904701681871),(738,1071984270166769830),(741,1035883995092918293),(745,15301697621),(748,1153060609606656188),(751,56631425835015),(756,14831853585),(757,279256165937225769),(758,56630687752199),(759,3726656680788855595061),(763,1639370194458083372),(764,2150098844208105591414070947512326),(773,1013428675763421332),(774,65289927286972264288927876),(776,127558852821190),(777,201218077802542),(778,201218077605934),(784,9445795942808591663279),(786,436900846203306001),(787,137455463948463),(788,129757876101284),(790,88255274419400942389723140),(795,1139541013490491554),(796,9076843046387410395302),(797,810701265482457140),(813,136347495702561),(839,972878686864015496),(845,9150616485492067303544),(846,17614360195764021198591594200123359236),(851,138001058799764),(852,9076816018191838306482),(854,76471347307691621823561876),(856,10625756954563132489737),(857,2097327),(861,972885833756622981),(865,16711950505),(876,17181819070),(877,1135032458745126981),(886,136904298922168),(889,1751936540138848260),(890,436895898602283028),(891,1769950938648330244),(892,116562259910788),(893,1787965337157812228),(894,1026919676791791668),(895,1751958533056086060),(896,1823994134176776196),(897,3318039),(898,1842008532686258180),(899,7748447747163028619411),(900,2028404387190916764624879892971526),(902,16980418780),(903,12685025312),(904,16779108542),(905,17181917415),(906,3350797),(909,1022421581367271574),(910,139100369002644),(912,3318037),(913,3350805),(914,9297717514482680668199),(915,139104932790456),(916,139102986346658),(917,563003284902903825),(918,1139547609553797292),(919,563003285440184340),(920,12819202210),(921,3318043),(922,3350811),(924,10805313564),(925,47834259185671),(926,16779108527),(927,1819512527668027438),(929,3219749),(930,3252517),(931,123151745204276),(933,3350821),(934,2072759),(936,819701865049923605),(937,136901614297140),(939,9335097462319832473769),(940,1769972931565568044),(941,463909248687333417),(942,1783483730447679532),(943,67623992074276),(944,1819512527466643500),(945,1842030525603495980),(946,212945636320753039272520499204),(948,88859848212345678522023959),(949,14499618272979467206722),(950,6510313489),(951,563005484933021741),(953,563005484597682205),(954,1135000024628928636),(955,860244157368016937),(956,2150158270771006118239079124811820),(958,3252549),(959,3318085),(961,14942340130748496445506),(962,140749233717398),(963,14610298737421724516418),(964,71335183686970743228629160),(965,819708464200073269),(966,9335065932173967360145),(967,262472305868950137102397882384),(968,3318097),(969,391858252256043027),(970,3219805),(971,563005485268770869),(972,17181941991),(973,105016045502636),(974,6789226060330295590965),(975,8560320698774942154884),(976,16711614633),(977,1013428675763404936),(978,3318111),(979,16711999672),(981,1139547609419415721),(982,463918595878346759),(983,74659729681894428019957924),(984,129757876101316),(986,80273342496875),(992,756685010740740136),(993,1026900988382969956),(996,954843394345042004),(997,1134987379439861884),(998,963850593599782998),(999,819735405523927094),(1000,1035908187637710950),(1001,1008886589873487968),(1002,810728206269186100),(1004,1130524467044843668),(1008,6936804533563708219540),(1014,2287666511357753499685),(1017,990910679572062229),(1022,495452590436704303),(1023,1153060607526371541),(1030,98966851813428),(1033,77380586962747861326274601),(1035,270245118056177705),(1037,1139538264174731440),(1039,16980435134),(1040,563003285574426692),(1042,77380587498728999716487330),(1043,824258248953725061),(1045,123709823844559),(1047,2040039),(1050,1139547610292060344),(1052,1040432680737775752),(1053,138548599619708),(1055,50583239294981),(1057,1121523864859746468),(1062,567041827846159126976353247292),(1069,55531511914532),(1074,486444289657053225),(1081,140753998545058),(1084,68726255427661),(1085,454900949786730537),(1092,14027382852),(1096,16911933493),(1098,2150098844208105591415719610859524),(1100,15571148963),(1101,8523251547150365376678),(1102,1117012568181407864),(1103,139103590326441),(1104,1071984270166999238),(1105,66498890031610684440100996),(1106,563003834994483255),(1107,29140279623709),(1108,139103724904655),(1110,1116972980930379896),(1112,8560329705973257527462),(1118,123615875086332472095555588),(1125,139104731537598),(1131,238713322386726929),(1136,9335065932723052249140),(1140,441403896880578610),(1144,262473816140686350512724017158),(1146,91812912316438),(1148,56631157776466),(1149,626467786025566774630070681732),(1150,563009333223923780),(1151,118761685926086),(1152,463909248217432086),(1153,56631157776406),(1154,3136216737647807332357),(1155,1071984270166614182),(1156,17181819091),(1157,9298190438631499702420),(1158,67624126308374),(1159,51682885394454),(1160,34088551882774),(1161,140754468831452),(1162,9150404781666843664404),(1163,118761685926038),(1164,14497276114),(1165,10134519894),(1166,609126650177158998776142250116),(1167,1067469668241670228),(1168,139100503318690),(1169,8412525996127856271412),(1170,60480052568134),(1171,990910679573217461),(1172,1108016361895198882),(1173,1639370194458026028),(1174,32040039506532928642973762),(1175,977373484559269928),(1176,15101255825),(1177,101712879058984),(1178,1153060607593193645),(1179,262470492037476332793527459884),(1180,32039670540121858879045636),(1181,9335047913926496157736),(1182,101167352037526),(1183,140754468700333),(1184,101167352135830),(1185,140754468831420),(1186,56631426146372),(1187,139103322210492),(1188,2400521),(1189,81919253839900),(1190,1112492474403037332),(1191,1035927981732978822),(1192,1116974629257904180),(1193,32947139744644019507281964),(1194,262470492037476332793191841836),(1195,1153058408301519029),(1196,959370087072440467),(1197,1076416940488450089),(1198,127558852591782),(1199,855785096552530070),(1200,32989308690452),(1201,963872030854643752),(1202,9335160512714548625462),(1203,101708449873960),(1204,4575283464424686755886),(1205,1153058408905703584),(1206,932349587208978577),(1207,1153060607593390268),(1208,9150598490336890814584),(1209,105015642783906),(1210,463926290647785513),(1211,74357498236005667501695111),(1212,1153060607593250925),(1213,7969961814929762992278),(1214,1139531666702352538),(1215,9445872500154570506445),(1216,1918587496001439842308),(1217,1121522765482598606),(1218,46733808001044),(1219,9445872507299181199522),(1220,139103322153148),(1221,140752589619408),(1222,9445746396066468855963),(1223,118209849516195),(1224,32989040254996),(1225,10805018672),(1226,9445804952206869774512),(1227,135255903854782),(1228,1121512867863625780),(1229,136901613240372),(1230,454896551270432809),(1231,954842291477291049),(1232,45633759518740),(1233,74356907728502485467431047),(1234,60480052510807),(1235,90712930852902),(1236,13221101638),(1237,972894631594852445),(1238,140754468913390),(1239,1918587497101152796676),(1240,68725181423645),(1241,1139514621721690274),(1242,959382182504931349),(1243,310770916827136005),(1244,9335065932723455115348),(1245,32989040255012),(1246,67627213692964),(1247,828762948898160788),(1248,9445746396616225038496),(1249,54429986775078),(1250,34088551882790),(1251,463926291520200745),(1252,486444291267928132),(1253,9335169515514951745656),(1254,436895898468089885),(1255,71335183677961888196108370),(1256,454892702644117542),(1257,16912310364),(1258,54431530385428),(1259,307039658735623721469522329636),(1260,9445872513896787910818),(1261,68723033915412),(1262,77380034150470326601253037),(1263,833265998501306502),(1264,138000387637410),(1265,68723033899040),(1266,11878760480),(1267,55531511914516),(1268,55531511914578),(1269,114905475416096),(1270,16711606450),(1271,1026920776303419446),(1272,563017029335531597),(1273,1139534415614607388),(1274,846777897297813668),(1275,262463237929061735117369688068),(1276,130300517498972),(1277,53332488224785),(1278,563009333223923732),(1279,563009333827764284),(1280,68725651431484),(1281,563000536661000252),(1282,609138438938087858917432672390),(1283,828761849185280148),(1284,1000287592003346619396503273478),(1285,436895898602676292),(1286,9297717512835426828308),(1287,105015038804130),(1288,15973753022),(1289,135255903920318),(1290,1819512527667970077),(1291,1153060609338491070),(1292,29140078297108),(1293,117661570228358),(1294,30240126844950),(1295,972894631594008597),(1296,45633423851542),(1297,8560320698775009263749),(1298,47833453846550),(1299,68727664902197),(1300,117661570228391),(1301,68725651243059),(1302,563000534983155732),(1303,16510730427),(1304,136905708339384),(1305,382838957232504861),(1306,9445872507302469673133),(1307,936841641964216462),(1308,9445872501802160005220),(1309,788221754749403278),(1310,562996686222671901),(1311,68725987065885),(1312,1121531562716471465),(1313,14430150839),(1314,30240126902292),(1315,67626274054214),(1316,116554742792225),(1317,98962556485665),(1318,16912982191),(1319,130300517253180),(1320,936844940499099784),(1321,16711983288),(1322,1153058410315186389),(1323,1153058410315186391),(1324,1153045213624377377),(1325,423386197420032007),(1326,1153058409375260853),(1327,1044961022799618212),(1328,1026939476591943827),(1329,972895731307806868),(1330,71939646596753318401589398),(1331,9445804950009323200717),(1332,562997787881611284),(1333,562997787881807901),(1334,1153052362061488304),(1335,495452589698629654),(1336,68916889267328125742186644),(1337,562996688168656916),(1338,9445854497301537136824),(1339,69823804902881143901438114),(1340,1108005919353659590),(1341,74961370777936232245657720),(1342,15503990967),(1343,60480052568102),(1344,8412562077158187901096),(1345,9076694401758298259591),(1346,56630419439654),(1347,55531042119757),(1348,495452588557656105),(1349,7969822201691711471749),(1350,131398552305702),(1351,1153060609605869629),(1353,1153045214162182304),(1354,9076870067985174544455),(1355,68725181653069),(1356,990910679573217413),(1357,633901771609009859601386586180),(1358,463918595072901142),(1359,6789226072425796648999),(1360,1153060609606852796),(1361,968375085693042824),(1362,1035945576267300947),(1363,56630687973398),(1364,9150256165631946301522),(1365,9445854490153905987752),(1366,1022420481855627428),(1367,1022418282630906004),(1368,8781690634858913120422),(1369,118211795779765),(1370,130303671771268),(1373,62870636617056572025143429),(1374,60480052453414),(1375,563009332753956893),(1376,8449437547608159715461),(1377,139102650802338),(1379,8523251547150365401238),(1380,9076816013242291151026),(1382,56631627399206),(1383,56631627538470),(1384,119688268305299409180672066),(1385,77380587359119061139497122),(1386,9335065929974743187604),(1387,562996688168853533),(1388,9076870068535266418886),(1389,7969952822021810364549),(1390,138550679412790),(1391,1153056757289156770),(1392,126452226637885),(1393,138553900974141),(1394,140754267586623),(1395,1499317),(1396,140752991912098),(1398,1153056756215414946),(1400,9297996783847522844820),(1401,828761848245551251),(1402,7969952807730374058131),(1403,6789226075725002719382),(1405,1035926876180766772),(1406,14647138180723541983236),(1407,7859141737249454235781),(1408,454893802491289620),(1409,12080619581),(1410,123314344747336099095494722),(1411,454892702778163205),(1412,66498779337617297734672482),(1413,121502545199136),(1414,66498779058364432614293574),(1415,846777897163571333),(1416,56826302738913760392159300),(1418,2150190453584585897409895756611588),(1419,140754468913342),(1420,633901773084911518939671339176),(1421,91812442480676),(1422,495452590436704297),(1424,495452590638030889),(1425,55531511930965),(1426,47832917008403),(1427,9335065929974743187652),(1428,53332421550148),(1429,140754468659390),(1430,139104731644129),(1433,855771900198133895),(1434,463924642386993193),(1436,8117540287063797440645),(1437,247725470047715335),(1439,76169189653278907144962212),(1440,16912310332),(1441,8389484636),(1443,68725651243067),(1444,137454927143102),(1445,1117010915222388856),(1447,37480722203628425615786028),(1448,391858250309730311),(1449,90712461066248),(1451,2287643990610569142309),(1453,16980558062),(1454,2072807),(1455,17181941943),(1456,7181475876),(1457,16980304062),(1458,30239858483222),(1459,118211594469526),(1460,247725470584791078),(1461,1134975281522974741),(1462,68725651152941),(1463,77380587633839737786450082),(1464,8389361723),(1465,56631425687559),(1466,463926291117498400),(1467,59380540940324),(1468,56631426277455),(1469,140754468659383),(1470,105007051849766),(1471,1153049063459520688),(1472,59380540940356),(1473,55531578957860),(1474,37480722217145821701881905),(1476,68725584339004),(1477,463901001544704022),(1478,122407539720160235898421252),(1479,12684083232),(1481,108312969494662),(1482,4612140933121606918180),(1483,9335119979764321132676),(1484,22542538678277),(1485,1026940575633997924),(1486,137455464145086),(1487,563003285440069692),(1488,1153060606586691772),(1489,135255903682683),(1491,76170591758970140204089492),(1493,1108012517094375590),(1494,140754468438189),(1495,121510263562405),(1496,932341890627543180),(1497,16980345020),(1499,269902968788186869195566759980),(1501,1153049061915754605),(1502,68727664844845),(1503,68725651497020),(1504,1108013067185963174),(1505,1819512527466668073),(1506,16980025517),(1507,981902380337037398),(1509,3910993502292410744876),(1511,135255903985854),(1512,495452588020785190),(1513,68726255476821),(1514,55530034888709),(1515,56631627382820),(1516,463926292258414633),(1517,8412688192243149996164),(1520,454914145604108324),(1521,110016861721360227189096492),(1522,77380587633858430155210914),(1523,9445840982105078423718),(1524,128106796458149),(1525,9445840982105078423750),(1527,1121517267924459668),(1528,118209849516210),(1529,139104932954300),(1530,60480052543575),(1531,1126035160666005694),(1534,10773389486384832880644),(1535,103366442524835),(1536,1130504673687797908),(1537,1108003719926571031),(1538,9297978721614351212598),(1539,6789217039383924539477),(1540,68722698330144),(1541,609136625549358428175966994566),(1542,7969952822025031950483),(1543,959366236768223379),(1544,140754468643021),(1545,936844940499099788),(1546,140754267586735),(1547,6493974569610130817159),(1548,136905708339416),(1549,16712007896),(1550,53331616104480),(1551,32040039506532928844300354),(1553,68726255534157),(1554,201218077605927),(1555,1139534415481462938),(1556,56631627604047),(1557,463924644199129120),(1558,2150175607070007445843803644641312),(1559,2990405),(1560,56628540227631),(1561,463901001544548359),(1563,215511728767022),(1564,119859586490514),(1565,7674638256168252850309),(1566,32988368994321),(1568,131407076188294),(1569,131407277514886),(1570,140754200223927),(1571,9335065929974743072916),(1572,1153060609606852828),(1573,55531042029576),(1574,135255031472338),(1575,16711950520),(1576,1139548161188831422),(1578,1108004270019068087),(1580,136904768684216),(1581,118759605018759),(1582,60480052568151),(1583,972878685320413319),(1585,68915560935102388437680260),(1586,990912328840544404),(1587,56631157776422),(1588,1044961022799421613),(1590,1139534964633034930),(1592,83722024154955344087973954),(1593,1153058410315161784),(1595,56631157776469),(1597,450660955346235410771977764998),(1601,37480722203628425615786021),(1602,16980582590),(1603,55531914567716),(1606,436899747497435168),(1607,563003285842878496),(1608,68725651120160),(1610,9224480049372071608498),(1612,68725986992195),(1614,2150190453584401461496005454520324),(1615,1761493),(1616,140752589652184),(1618,120411020517574),(1619,17181425839),(1621,1013430876733325493),(1622,53330340872209),(1624,53330475188253),(1626,563017029805056045),(1627,1139536614907412668),(1628,139104060448981),(1629,54432000286740),(1631,959367887847833764),(1632,46732801359901),(1634,22542404427784),(1635,46732935602205),(1636,17181565118),(1637,9445804952206936891567),(1639,77379554463060768196919446),(1640,15101264080),(1641,55529833930793),(1642,1153058410315030712),(1643,9076838540037729075366),(1644,563005483322351657),(1646,34088417493021),(1649,10846928735012546469897),(1650,828755250236260497),(1651,972894631594926228),(1654,123709488152759),(1655,68723637919776),(1656,131398552535110),(1657,34087612186641),(1658,1153058409308528856),(1659,136904768757976),(1660,1108005919353659527),(1661,1153051262548844593),(1662,563000534983090213),(1663,136903627808903),(1664,136904768757975),(1665,70126147164364328817426564),(1666,53332488618013),(1667,563000534513369133),(1668,567041827846159105529970335794),(1669,81917643235378),(1670,30240126771220),(1671,391858251249369095),(1672,138003206561927),(1673,81917307691037),(1674,118761685926023),(1675,105009870503965),(1676,138550612820022),(1677,32988570296337),(1678,120960977617050),(1679,140751515803838),(1680,123709823844560),(1681,1153058410315055285),(1683,68726725247029),(1684,6308945987),(1685,68723033915428),(1686,15504023718),(1687,16980557999),(1688,1062977070777794597),(1689,1121513419298078901),(1690,9076770979996205891767),(1691,1153049061916008624),(1692,9076766459352336187558),(1695,950360688592978068),(1696,6789217039383924482077),(1697,68723637747741),(1698,1013406682913554568),(1699,32040076422541273222185026),(1701,140754468659263),(1702,47832447107091),(1703,140754200223925),(1704,17181425775),(1707,1130538760830238870),(1708,9076870059187202670742),(1709,16712007864),(1710,563003281882980369),(1712,563003285574426644),(1714,14315123789751604518916),(1715,7969961814929628725395),(1718,8264965586775809491040),(1719,123155436830816),(1720,13429788187545255379012),(1722,68727664771117),(1723,243207025671061508),(1724,16980385975),(1725,1022438075987951764),(1726,53332622811168),(1728,119311306784854),(1729,136903760986196),(1730,252559716987521837668862312452),(1732,12876304794493026664514),(1733,262463237744553761983627837444),(1734,17115798285296357108853676720672382980),(1735,68726724984891),(1736,1652857348336697348),(1738,8412679160296561352741),(1739,1134986279256858705),(1740,1071984268623061157),(1742,16980582638),(1743,1008926177124515936),(1746,14905446626106859135008),(1747,53332153065540),(1748,495452587550883862),(1749,454892702778335252),(1751,14161494171),(1752,972895727750643847),(1753,2028404386586195586886435954900998),(1758,119687567288493311217205314),(1759,562996686692458525),(1761,1067476821242126496),(1764,68726725247027),(1765,8117526774614708363397),(1769,9076870067985174806567),(1771,47833319546887),(1772,454892702644117512),(1773,88255274414892394825711620),(1774,8389484597),(1775,972878685320405128),(1776,463904850171043881),(1777,436899746758762513),(1779,463901001410486280),(1780,7969952807728964501637),(1782,463922444504588329),(1783,29139474292756),(1784,549493036447842323),(1785,423386199232012307),(1786,121502545084448),(1787,454892702174257172),(1788,1008906931979452512),(1789,56631157776435),(1790,123709488251063),(1791,7969961814929762943112),(1794,4058747622506346389541),(1795,12819243040),(1796,463926292795285545),(1798,14497276102),(1802,67627347927127),(1804,2535563670948496279326199804018734),(1805,463926292661051433),(1806,3173137230899041058820),(1807,74357498236005667501957255),(1808,68726725238869),(1809,17181917367),(1810,17181818943),(1812,26391030702085),(1813,1153060609606910013),(1814,12147146780),(1817,495452589698506793),(1818,126457663250575),(1819,55531042127892),(1820,6789217039383924580437),(1821,68723436593188),(1822,34088820334630),(1824,262463237744567271133242507268),(1825,55528357437448),(1826,454917444138770437),(1827,463926292795170823),(1828,53331481591816),(1829,454917444944371744),(1831,17613609726801645310645872814238875652),(1833,68726725271643),(1834,68726724976693),(1836,16912310325),(1837,55530706542662),(1838,436895898468458528),(1839,8389492795),(1840,12818284576),(1841,34088887230481),(1843,982950687764386498554651525143),(1846,1135008823070654518),(1847,15101296785),(1851,810739199237718068),(1853,29140078370836),(1855,1152978134153748521),(1856,243207025469734916),(1861,15504023750),(1869,382836208453361669),(1871,563000536124137532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752600 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a460d981ad0011 0x2a4255bc387171d 0x2a4617f80590586 0x2ae629c854103c1) (w 0x132a562c34b06fd 0x1c640734acb892e 0xb92575c0050de6 0x37ca577caeb0062)) (q (w 0x12642654af98932 0x1f4a589caeb1aee 0x86258fc0ef01ea 0x25c0584b2f80e6) (w 0x26441b488049663 0x40459d4b3781aa 0x13b429e857a9677 0x2d160ca8b3d8dde))) (q (q (w 0x6cc43d87f305d5 0x2d3606e87008fe7 0xf6c5934b5581ae 0xd865aa836096b3) (w 0x1a4a5aac2c31339 0x43c49e4aab9556 0x17ec2e48788970f 0x2e461c98cc88f13)) (q (w 0x6a4216849d0cdd 0x10943964ba5834e 0x24fc6428be5174a 0x19c46978c110d3e) (w 0x2e6c2ea88fa8e5b 0xda433782c1133a 0x13ec1dd83b7077a 0x8c00c801f02ca)))) (q (q (q (w 0x19c434f8cc9085a 0x23ee39685391822 0xb625d2c61d1b39 0x295216cc393072e) (w 0x19bc16c88fb0bb6 0xef4338842d0776 0x8c34f8019003e 0x30443968539174a)) (q (w 0x1a7c1cc8be485b3 0x88c547899c8e5b 0xcd43d542238586 0x1a841e847ab89de) (w 0x2aaa166cc49059a 0x12e247dc4ef0666 0x19f44d64a8f8cca 0x65c59e4aab8c3a))) (q (q (w 0x382412288d29753 0x261e4c388811062 0x2f1441889b30c3e 0x2f1430e8986976b) (w 0x367c42988d11062 0x2ed46088bb30a72 0x166a4c3c8d110a6 0x23e25dac1b50792)) (q (w 0x12745844bb9892e 0x33244698d9f0b0a 0x20c459b872d103e 0x220448985f11822) (w 0x2c26468886b16be 0x2c2438ec0f70e39 0x1ef430a8c5c9613 0x234c0f681eb0dee))))) (q (q (q (q (w 0x33241c38713138a 0x225c4c880dd01ae 0x22041b484530d3e 0x367c38e886b16be) (w 0x23445848539100a 0x15046cf471d9822 0x2cde1668b098a72 0x1d5c127862104ad)) (q (w 0x175c2fd86630d46 0x14f454c8b588c43 0xb3631082cc8d47 0x2b123abc3bb164d) (w 0x251c24e8d1d1956 0x32ac3cd4b278a7a 0x15dc2328d1f1212 0x197c25f4b5989da))) (q (q (w 0x2f36277854c9793 0x191a351c6650d45 0x95c23f8bdd8c06 0x1cb41c989b9049e) (w 0xe4e41486b30db2 0x1032412c9351049 0x97249ac6c70c0e 0x261c435425d83ce)) (q (w 0xefc5e48a16930f 0x17c436285970e5a 0x24ec3cd8d1e8e5b 0x35439689130c82) (w 0xb6c1ac8a351322 0x1acc5074a17902a 0x180c49d8a0f9992 0x183c50b89430d96)))) (q (q (q (w 0x1614111881518ba 0xe1c6a84a178d3e 0x21541f28de11512 0x16ac34285dd142e) (w 0x78c5bc8614942f 0x2b3c62e88f90f7a 0x195c05f80330dee 0x250c1ac899d05d6)) (q (w 0x271c6698b770be2 0x2fe2c281b31c8e 0x29e1cb80a718b9 0x220a05fc0bf1092) (w 0x285c05f81e396be 0x26741b48808817f 0x1a7c3898a1790ae 0x2f2438988dc9793))) (q (q (w 0xa1a5e4c69f0586 0xb04636849d1556 0x30442c58a17110a 0x2f0c5a887008b17) (w 0x195c16282c70066 0x2d844ce887b05d6 0x1c4c2c54a178366 0x162e05f8bc90d3e)) (q (w 0x23725b0c18d100d 0x2fe05f858b0f32 0x1ef43b5854f1771 0x6346158e4b0c2a) (w 0x2b3c62e81eb0fee 0x161417f805910b2 0x2f264ec86d88b17 0xa1a2c5ce090b15)))))) (q (q (q (q (q (w 0x1acc29c8b6f1722 0x1a7c41b886f0e52 0x2f7e3898b919822 0x1ca22c5c69f0b16) (w 0x28e46648b9b0a72 0x30442c5883310da 0x29e05388608b17 0x317251cc69f1791)) (q (w 0x28e651c8bc98c1e 0x29c51c8b5f1039 0x2f7c05f89870b16 0x21b2053c0bf0d3e) (w 0x29c41988830a52 0x29e05f89870b16 0xe205fc4770ed5 0x36922c5c247056e))) (q (q (w 0x148c2b44987942a 0xa9c1d44a1588ee 0x33124c3c9870716 0x26c01c4a3980e6) (w 0x2fb65af87fa97bf 0x2094489861f0e59 0x2764664472d9766 0x2f6430a49138d3e)) (q (w 0x5924ecc7bd1642 0x2d7c4304bf99226 0x30867028b7697f7 0x1ca261acb990d39) (w 0x9d401c4c3f9066 0x398466440b38166 0x9d649d87f7031a 0xf9433e8a890485)))) (q (q (q (w 0x183c30e82870dae 0xa941c384710c8e 0xd641d583a70ad2 0x2fb43bb8cc88487) (w 0x90a143c1651012 0x1e2413a8287031a 0x14e42fd83590d7e 0x1c3428682db0a82)) (q (w 0x2652121c5fb1286 0xeac1d382a5070e 0xd642fd81e10c3a 0x187c71283a684eb) (w 0xa1e1ac842d1366 0xeac15289eb0c8d 0x17ec13a82870c3a 0xd642a085390a1a))) (q (q (w 0x2fe213ac70d0486 0xa1e0c687f90fea 0x250a35fc47712a9 0x1c342fd828704ea) (w 0x244a121c0a70486 0x1ddc46942759062 0x9d443587891992 0x250c5848aab1102)) (q (w 0x214c05385fb0e1a 0xadc12b40a78486 0x9d657c8aea8487 0x206215bca8f0d95) (w 0x79c6d4478997fe 0x24ee07b84be9227 0x1564053c6e1014d 0x14ce6c48532932b))))) (q (q (q (q (w 0x2a3e0b5816905d5 0x22f2555c0770281 0x296a45ecd2915f2 0x34a438288bd121e) (w 0x2642c548bd95f2 0x243e23985668b17 0x2fe61b682ab0755 0xf943298769099d)) (q (w 0x144c2b24bff91f2 0x6343fb4c498a9e 0x315e193838e98a7 0x125c5fa85e30019) (w 0x319c47c81eb0ca6 0x5ac0b4899083d7 0xdce06e837282d7 0x8f412082b1114d))) (q (q (w 0x22f437d84190ece 0x11ec2398d7d15f2 0x144c1618a5b0ace 0x374686423d8aca) (w 0x2bbc4c8423d847a 0x1a7c36583590483 0x2c1618a5b047a 0x2be400289950416)) (q (w 0x2e4211ec5650a1a 0x7ac11e88bd96ba 0x159c6be800508e6 0x2bbe19886ac847b) (w 0x2baa11ec6e10479 0x26441728031031a 0xb0c00586cb06b2 0x26c51b4c618d3e)))) (q (q (q (w 0x6340b287d7146f 0x14342b1847108f6 0x61c57c899518c2 0x1b841618a5b047a) (w 0x11dc23981ea98c3 0x252c45e83e5161a 0x14005818d050e 0x7ae3708c61047a)) (q (w 0x125c3a787950335 0x13120cdc8f917fe 0xce41f6838d110e 0x24fc365837f04a6) (w 0xe9c14080050d3e 0x26546248369114e 0x159c2398d7d05b6 0x202211ec5650a1a))) (q (q (w 0xd641d38387103e 0x8f40cd869f0d96 0x2654105800b0d56 0x1594286856703d6) (w 0xfb43fd419b8dc2 0x20741518170847b 0x8f40d38017034a 0x1b845f6423d927e)) (q (w 0x7ac0cd8339831a 0x7cc3968c3e8337 0x23e45fd865301ee 0x14341058967117a) (w 0x8f20f9c5650dc2 0x7cc0c686e1050e 0x66e0f589950336 0x1c320f5c81f11cd))))))) (q (q (q (q (q (q (w 0x66c0f9c5650a1a 0x1b84324423d831a 0x1f5c241861d057e 0x63c2eb870d02ca) (w 0xcc42e682f2850f 0x1f5c3fc88090102 0x265414381f285e7 0x8720cdc23d0336)) (q (w 0x2b1428541f381fe 0x332458b8a710cbe 0xe9c4c8838701aa 0x30445d9893f06b2) (w 0x87616d869f0dc2 0x8f62f18c5d11cd 0x1f5c0b285ad146d 0x332411e8b9a82cb))) (q (q (w 0x255434f86e10e26 0xe1c1c5838904b6 0x229c1b483a705ca 0x11c423b847b02ca) (w 0x143429c85410ad2 0x15440028995043a 0x596161819b0a9e 0xc341c583890685)) (q (w 0x3dc577421d9222 0x317461f886c850f 0xe1c36c860f1722 0x1c4c5d98359074e) (w 0x30da1a1c6e10d3e 0x2b3c1bfc76b0512 0x21b211ec23d18ba 0x2e4411e8833050e)))) (q (q (q (w 0x14342b484770d66 0x1a7c37087130686 0x153c2a88995000a 0xeaa0b2c1650336) (w 0x14341ac856919f6 0x1c3437082879542 0xd0e2eb85fb0d3e 0xf3a0b2c165132a)) (q (w 0xfb62038403005a 0x221411e8a150ff5 0x1b843898b5f1106 0x153c2a880050d3e) (w 0x36f20b2c1650336 0x592262c3ed0efa 0x8f20b2c9950686 0x2022285c3e51cb6))) (q (q (w 0x142c5b04649831a 0x1437087130c92 0x5942af854f0aa2 0x2882285c69f0336) (w 0x1e4a396c73b009e 0x17b457587938932 0x1e4c37b479587ca 0x18b2385c0750e16)) (q (w 0xb43ca80751292 0xf942f68403080e 0x1c4c32440758586 0x63c03a869f0dc2) (w 0x2654105800b031a 0x16340cd81650abe 0xb438540758a16 0xf942f68403080e))))) (q (q (q (q (w 0x63c179862d800a 0x82c2858075031a 0x66c0b2855f132a 0x1d419c816480eb) (w 0x596161824080eb 0x1c320cdc74d110d 0x90634f85fb050e 0xa1e221843f0b41)) (q (w 0x264a053cb45014d 0x1d438e42f386b2 0x30ca19cc0a70dc2 0x3143ae870103e6) (w 0x2d1419c44438712 0x1b846648b368673 0x14f4166829c8a17 0x28d43cd41a18342))) (q (q (w 0x142c4a182cd8c3a 0x17ec37081a1166e 0xce403a82db0bae 0xf4462341a1814e) (w 0x1b8c2768b59164e 0x32e4304853d128e 0xf4421687568a17 0x2c9c07780f5003e)) (q (w 0x1b8c276850b16b2 0x1824303853d128e 0xc1c2da450b9972 0xa5c0b1460994de) (w 0x12fc1eb86dd0fa6 0x19b41cc86271612 0xbe435686610cce 0xfc40e580f70662)))) (q (q (q (w 0xce40d0883110d6 0xce42858075014e 0x16fc51485c080eb 0x6861c38b16814f) (w 0xa5e34f867918a1 0x101219cc0bb15d5 0xf5c2d3450b952a 0x13bc170462783aa)) (q (w 0x36ac1b0899c8c93 0x217470488ea8d5b 0x1c2e324807511c6 0x1b8403a8b5f1115) (w 0xb62324c70b0c92 0x2e940f042d98dd6 0x1ffc3758c1105b2 0x19242ee86eb09de))) (q (q (w 0x14a4704888a85b3 0x1d442e88e31082 0x192647d82d88a53 0x14a637082d90a52) (w 0x14a403a864911d5 0x1d429488eb0dd6 0x1f5a294c6e10f32 0xb92324c18d031e)) (q (w 0x1d3c0dd875906b6 0x4041a081f11b0a 0xb0c4e28b250616 0x21c40de88ba83e3) (w 0x274c513850d0a3a 0x179c2f081eb11e6 0xdc440541eb9192 0x185c59688f31682)))))) (q (q (q (q (q (w 0x7aa385c8e70d06 0x232438588d5072e 0x6cc64341eb910e 0x16de0ee85b68e17) (w 0x178c1ef84d112f6 0x147435c44d18bca 0x2b4c31b8bf28e3b 0x137c269463794ba)) (q (w 0x66c47947578936 0x17841938871144e 0x1c9a3c9c8870bce 0x134448b479989d2) (w 0x134608b84e719da 0x13544bd83df0b6d 0x16de08b85e50bc6 0x138c45d851d13a5))) (q (q (w 0x23cc26888d50b6e 0x221c0f587930336 0x63c1aa419b9192 0x16c21aac35903d7) (w 0x2b62268c5e50bc6 0xfe426e45b78c32 0x17942f185ae8f27 0x20764d084ae8bcb)) (q (w 0x2baa443c1df1c9d 0x1bec3c38ad10a32 0xc415c4519800a 0x10f621e80888573) (w 0x116422b86530991 0x25262ed8c58917b 0x17042df80690405 0x26561e384b092f7)))) (q (q (q (w 0x22e24d0c5371941 0xa7438988b712ea 0x22dc5e488b89443 0x24bc14e87130726) (w 0x139c45985591442 0x14dc35089a109da 0xe4c39488668727 0x14dc4d084ed1052)) (q (w 0xe4c6bc887c8727 0x235a1c9c9a109da 0x6a433746a18312 0x2c43448d7834e) (w 0x2c3e44a2190ce 0x744168a2980ea 0x2e0251ac021002e 0x5bc0554a37878a))) (q (q (w 0x29c63418d3494bb 0x10365e3800b0819 0x2cb2562c6690b8d 0x7c1fc4ad18cf6) (w 0xfbc4504ad388c6 0x2dc43ae46238c46 0x19ec46548a19922 0x3a2c0348d2c9197)) (q (w 0x205e1ba881695b3 0x339a577c98d1871 0x9d45894b278cda 0x2c4e0ab838284eb) (w 0xe0a596c107181e 0x144420c4b378696 0x280c5b88e189683 0x2d7e64f87c896b3))))) (q (q (q (q (w 0x2d8643f800b10f9 0x255e27886f112ad 0x153211cc32f0471 0x22d25c8c4f10de2) (w 0x38da5cdc00b00ea 0x170a385c70b0ca6 0x28825e4c1a50352 0x1d625f6c86900ea)) (q (w 0x69455843038606 0x92459f4ab18352 0x2cfe12981a3034e 0x294c3e0899d0f85) (w 0x7400b80211292 0x21143ea82c306d6 0x263c3938b3f0f9e 0x8400e801709d2))) (q (q (w 0x1b4c62184d49293 0x1a1c48d89190cca 0x5c27486750986 0x13a460d4687803a) (w 0x12d2343c9490d0e 0xccc17c8b3f0016 0x20b40d1801d034e 0x1eac16c49498d0e)) (q (w 0x5c010800b0f92 0x2de447c42d9803a 0xdc43d87c0967f 0xdac66a8829078a) (w 0x1f5441e82d9108a 0x16340108017003a 0xb6637286710b56 0x1f3a5f9c36b1375)))) (q (q (q (w 0xcd419787c11c12 0x2524343882d05b2 0xb660108017003a 0x20dc33985cf0339) (w 0x1a1c0d481a505b2 0x306a16cc01d1082 0x112400b83d909de 0x68c2ea85a50b46)) (q (w 0x210416c88330352 0x19ce29086b485b3 0x263a343c5fb0c51 0x33043fa4949864e) (w 0x226441b47f58586 0x69400e819c9133 0x252c17d419d8352 0xd641b583711032))) (q (q (w 0xed24c7c1a3034e 0xc2413f89551846 0xe9412f84110f9e 0x193434b86dd070e) (w 0x1ae435e86510d2a 0x211441e882316e2 0x7401086791452 0x13225fdc837002e)) (q (w 0xd125ffc49709ee 0x174440a4345886e 0x20f441187831786 0x15844a58b0c9873) (w 0x20c450b818d0aba 0x174432386e90f82 0x30e46c785f1076a 0x1f241d283a7054a)))))))) (q (q (q (q (q (q (q (w 0xd14286800f131e 0x171c1ef8bff1046 0x6940d488370cf2 0x8400e8a29108a) (w 0x43c0b84561802e 0x841c48a178f9e 0x69400e8017034e 0x133c2ae8d46961b)) (q (w 0x94c010818501fa 0x114c212883d1046 0xe1c5868c390756 0x2fec5ff83450ac2) (w 0x171c1ef846308d6 0x20dc0d481a50cf2 0x745148845131e 0x114c00780170042))) (q (q (w 0x19e42e344cf9132 0x69441684cf1436 0x133e00e88370352 0x74010801716bd) (w 0x1bc23989388ac3 0x312c4f4840300e2 0xed43e083c510f2 0xf7c41e851d0ba2)) (q (w 0x133c41b8ab10ac2 0x2264010801d002e 0x31343748908876b 0x20dc33f83b51062) (w 0x2d6c42243b5899e 0x133c41b867f076a 0x133e48d84d4876b 0x15fc2bd84410859)))) (q (q (q (w 0x1b8c27381971342 0x20dc30b83b4885b 0x5c26787cc876b 0x1af2267c01d0042) (w 0x168a41bc4c10a1a 0x205244cc1a90346 0x101c0368211045e 0x68c152864508e2)) (q (w 0xc1c4814211834a 0x1dc430a838d16f2 0x2c343b187590f8e 0x17c42fa8211074a) (w 0x3c4c783e5107a 0x2b3c144860f0b0a 0x74514884518ba 0x1da2108c0170042))) (q (q (w 0x1e1c3aa81af03e6 0x132422f878312aa 0xf243278697154e 0x2e0435b8d8f0b32) (w 0x2b3c61182890422 0x20f4411858518ba 0x2114007898f07ca 0x5c010801d1452)) (q (w 0x2fd41bf85b28423 0x193434b834508b2 0xefc35b86bd0806 0x20cc44c85a50be2) (w 0x208c0d481a30422 0x3c4c783e5107a 0x8400e8a29108a 0x117c0064211802e))))) (q (q (q (q (w 0x2fd42d984c90512 0x19343278697068a 0x20f441186b70d7a 0x74514884507ca) (w 0x285a1bfc0170042 0x69c2eb87c103ce 0xed44198211034a 0x8400e801705b2)) (q (w 0x2ffc2ad878e871b 0x1f0435c84c900e6 0x16cc2eb864d0ca6 0x101421a88bd071a) (w 0x17c42d383bf0806 0x6a40d1883306fe 0x263c1f2883d1046 0x8445148845001e))) (q (q (w 0x5c01082d9076a 0x2ffc11e437f803a 0x1a5c11e438d8d72 0x208c45e838d0b56) (w 0x3c4c783e50b56 0x28a442285851846 0xe3600b8021003a 0x68c0d38331197d)) (q (w 0x1c046c787608eab 0x26ec06b85950372 0x23c4201802d0f2a 0x13c2ee87550faa) (w 0x1a142c6838d080e 0x1f241f282110b56 0x208c007898f107a 0xdfc62e8acf0512)))) (q (q (q (w 0x845148845076a 0x1da616c801d002e 0x1d3c26684990ded 0x23c43b48ce31b1a) (w 0xb402787550faa 0x82c1c684070806 0x317456785dd0512 0x8441bf858d0b0a)) (q (w 0xf9400787c9131e 0x20f44118a29108a 0x1a1400e80170042 0x84616c83b50b56) (w 0xdfe1df8595106d 0x32721c6cce707b5 0x15843e6474f8066 0x158600e80170042))) (q (q (w 0x11a46d7842d0149 0x65426a8ad11232 0x7412984e70222 0xe9c1c38b62814b) (w 0xe0c0528831031a 0x5c1298249004a 0x2961ac8021003a 0x19342d983df099d)) (q (w 0x69c05282fa885b 0x206410887cd0346 0x1d56010801d002e 0x14ac1b8842d0d71) (w 0x16cc1c389c2885b 0x1f3c26783df02fe 0x7400b8021076a 0x19ec34f88d71b5e)))))) (q (q (q (q (q (w 0x10b442287cd04a6 0x841da8561004a 0x49c09a801d002e 0x79c05287890276) (w 0x5c3e787cd076a 0x2792052c021003a 0x4e4418822b031a 0x49e0d281a309ce)) (q (w 0x1bd44188c4115a1 0x1a7c46b848f099e 0x49c06a85ab0cf6 0x841da87cd0ac2) (w 0xd641c1801d002e 0x29440a83310f12 0x206401282530492 0x1d5400b8021003a))) (q (q (w 0x20644a482d90422 0x8400b82110f9a 0x1b8455040a5803a 0x45c0b841278d3e) (w 0x1f340d381a5026b 0x69e010801d002e 0x69c3e787f50ac1 0x76010801d002e)) (q (w 0xb0c06d80e30ec9 0x84400e80a4834f 0x11ac2368d58803b 0x74a052c1830cf6) (w 0x125425741d381b6 0x199430e87928423 0x92633d86d70db2 0x12ba129c46307f1)))) (q (q (q (w 0x68c52f42d99402 0x11042bd41a98352 0x112c21f80b6876b 0x14d42bd442d87b2) (w 0x14344bc859688db 0x139c70644cf8ca6 0x137237ac3b90ac3 0x19ec00e83bb0772)) (q (w 0x13723aac4c31236 0x183c6ce47659236 0x1dc619a87988ed3 0x130c1dd83b90ec9) (w 0x13c42a647658cf6 0x125c72984c88a9b 0x1e3e27685488f13 0x1332050c1950141))) (q (q (w 0x1b8c4d047938c9e 0x3b407987cc8f2b 0x42408987cc8f33 0x13b41e288b28fab) (w 0x1f403b87cc8feb 0x1ec03f87cc9047 0x330407089849067 0x16142138b74906f)) (q (w 0x339c5f484bc907b 0x235e515899c9133 0x34ca305c4e70c15 0x1e0a1c6c4ef071a) (w 0xfbc2db48f18aa2 0x24e60f38a1c8b6f 0x2c2022c0490089 0x13524a4c09b0906))))) (q (q (q (q (w 0x25dc605497988d2 0x19fc1f784d292ef 0x270629d89c0931f 0x97e132825f0755) (w 0x1852132c49f1819 0x62c6ae49c39b22 0x10c621883ce8317 0x1a4a4f2c3711a35)) (q (w 0xcea50bc6f10baa 0xcee25884af077e 0x28ae23f86f10aed 0x297e39386ed11b5) (w 0x2dfa558c55909de 0x2a5c2b44b0d8dd2 0x57c35c4a978a3a 0x159424b86970a02))) (q (q (w 0x57e2928dbd0f0e 0x130c5f68a3f10ed 0x1af4133808896bf 0x1c540aa837102ea) (w 0x153c2af84190e6a 0x14941b2818b16be 0x130c5f6887708e6 0x5da044c86310e2)) (q (w 0xc4017873502aa 0xf246d3859b0832 0x5562928d04805f 0x21c4431802f0111) (w 0x5e405e8174805f 0x30c6bb81768113 0x2242af8afd15f2 0xbc0018007087a)))) (q (q (q (w 0x11cc0af84190e2a 0x1a5c2f985f502aa 0xd9435c86bd0c9a 0x21b443888630316) (w 0x14d40f0402f8a4a 0x19c457283a28113 0x1fe40c482af1606 0x7843ee88770a06)) (q (w 0x121423f848b11c2 0x6542bd86c3108e 0x2f6278898b09e2 0x33da061c9e910d9) (w 0x2f20afc5d509e2 0x1da459040bd8dce 0x1c9c19a852882ef 0x13bc43b8c9f10d2))) (q (q (w 0x2a8216ec2dd04cf 0x2ae458b85d5059a 0x1b7c34f867105ba 0x295a133c26710ee) (w 0x288436f86710baa 0x2882166c87704ce 0xb7613388770ee2 0x5dc43785b91c19)) (q (w 0x288452b884710c2 0xb3443686710dbe 0x13a443b8d9d04ce 0xb741338a21072e) (w 0x99c5108b2b10ee 0x7820bbc8770dbe 0x21aa133c47f090a 0x19a44e742cd817a))))))) (q (q (q (q (q (q (w 0x270404442dd89ba 0x22626f857b1526 0x248a1d1c2c9110d 0x1a44ef443d94a6) (w 0x128226fc5bf0b82 0x19fc2db45b987be 0x1c5667c83f88b6f 0x6345c74735994a)) (q (w 0x48434184dc8ed3 0x21a400788668243 0x15a23b8c4e709da 0x248e28684711496) (w 0x118c491856110d5 0x248c43549cf97da 0x273e4e788e113bf 0x23d2510c68318a9))) (q (q (w 0x2b6450d4a578cae 0x221c1864ae59d16 0x31325afc657092a 0x140c3894b758cfe) (w 0x21a5bfc56f04ce 0x2dfc4ef4b8f8222 0x19c04b817c96ff 0x141408884a104a6)) (q (w 0x61c220848303c2 0x14342388b7f0ad2 0x44427184d483c3 0x123421284630a86) (w 0x273c220855903c2 0x94c07d80ac83c3 0x99c28285610222 0x15bc2b8856b0112)))) (q (q (q (w 0x2265bf81e110d6 0x99a07dc90911fd 0x3c43389df0a6a 0x21d2044c08910d2) (w 0x3ea044c089059a 0x211a07dc46508c6 0x13a45c741298252 0x126c26941e18cea)) (q (w 0x222129c67509c2 0x2dcc61940899246 0x19b418a84dc859b 0x123633d8b5a862b) (w 0xc425845438c3a 0x282a2b5c1c1078e 0x17242db456f8782 0x16de03b8b308ae3))) (q (q (w 0x23843ca82670aed 0x1aac0bb88750ee2 0x2f945b142678dc2 0x2fb4246861f1032) (w 0x5dc43a86e10d3e 0x2ca464147958d56 0x115c23b89c917c2 0x1fe40c685650ad2)) (q (w 0x143455c88670dfa 0x218c133886b0f2a 0x2da133c6ab10da 0x2242bd463d8c7a) (w 0x3d456d40898afe 0x1e564fd87dc8dfb 0x12e2470c1950111 0x3241dc44b99352))))) (q (q (q (q (w 0x94e1298cff0b0e 0x26b22c3c6e11821 0x1a7c36b8be50542 0x2a641298bee9247) (w 0x248a129c49b09c2 0x112c1ec44e18dc2 0xcd442f43d98086 0x1b74333831a9353)) (q (w 0x115445e49cf8cfa 0xd241358292917b 0x79c1cf830e84d7 0x30bc21842939bce) (w 0xd413185951256 0x8f62d5823c8b2b 0x12a4efcbf71435 0x2e742ee4a0b827e))) (q (q (w 0x3c46745dd8d0a 0xc4c3834ab99182 0xc8a56dc2cf05ee 0x1a040ff819f0542) (w 0x16240cc88b08543 0xbda0ccc4a30036 0xc4616783490622 0x34456382ef0f3d)) (q (w 0x127c33280150b12 0x1702067c0cf0946 0x33406783110332 0x286a067c5890d02) (w 0x17041918469023a 0x19bc1a8801b1162 0x1a042c482cf019e 0x2b1c17880468037)))) (q (q (q (w 0x6c56d80f10192 0x19bc1a9834d06a2 0xb3c2c48681019e 0x33e1b888008037) (w 0x9dc17d80f1008d 0x7fc12b81d10b46 0x6c01082cf0b12 0xc8c368866e81a3)) (q (w 0x170416780c9019a 0x326340858901a2 0x7442d1827705f5 0x95c08c82a0819b) (w 0x8400d80c9019a 0x2b2200dc2cf0b12 0x109417d8257094a 0x168c50d80470bfe))) (q (q (w 0x22d2010c01303aa 0x841dc40c9801e 0x16fc0cf81a50402 0xb3c2c486810b82) (w 0x332010c6170036 0xb3c2c481d1008e 0x169451183b6819b 0x8041dc81d501a3)) (q (w 0x6c2c485c10b7e 0x185c3408021033a 0x3445c98ab28043 0x742c480210036) (w 0x1a041f98e1e81a3 0xf5430c80188233 0x7543aa411d876e 0x95c354811d0b4a)))))) (q (q (q (q (q (w 0x16fc5e481ff019a 0x6c16786810b86 0x1624010811901a2 0x95c0ff8638823b) (w 0x16941ea80190d52 0x1a0406683b903aa 0x464068801b059e 0x8408e83ef0b12)) (q (w 0x68c0d48d028037 0x464068801b002e 0x169a00dc5890042 0x6a010c1d507aa) (w 0x2c428401b8b92 0x15b436640cd909e 0x1eec49540d18d92 0x233c51e88028233))) (q (q (w 0x21d208ec8b310d2 0xbb436e41998ee2 0x21d40078868833b 0x2c466419f90ce) (w 0xf144e441a3917e 0x3bc07a8422834b 0x14d429d84fa8353 0xa8615789e48403)) (q (w 0x1af4140843512a9 0x32445b883ab074e 0x1ec45d786868623 0x43455543238bf6) (w 0xd4e32b873a86a3 0xfce5668c251249 0x35f42b280630acd 0x1296371892280c7)))) (q (q (q (w 0x1a543268cf10db9 0x15b61f785608a6b 0x2c222e1c53d1371 0x45c3ea466f8a7a) (w 0x1b363708bac8d53 0x662368c4e70fe9 0x743104199817a 0x18de36f86368c43)) (q (w 0x2bf21c6c0f70719 0x38c4ca47719a52 0x1f565a188a08f3f 0x2d7a0d3c005034d) (w 0x2d0c18843b38766 0x13fc2f88d308623 0xdac1df84ab1a4e 0x1704148897a8feb))) (q (q (w 0x1a9438948a18c8a 0x25cc56f48b18dd2 0x744b949958cfa 0x278414885c09373) (w 0x1f3a4e4c6790cc6 0x28f61dc83bb14e2 0x29c646889c711a5 0x2aae34b84f70d71)) (q (w 0x2b1e462800b116d 0x852564c4771cb9 0xf7c2b04acd96d2 0x72c37c88a095b7) (w 0x18a42c4867f03aa 0x340237cc5c90f62 0x6246794afd8baa 0xed61da857e9613))))) (q (q (q (q (w 0x2cc600580751171 0x2d7e142828d0b69 0x2da620384310809 0x22325bfc00f11ed) (w 0x2e3e07e810f1272 0x2ae627684e71571 0x15ec35284410679 0x333c338898b0dae)) (q (w 0x2e4e0ca84f1070e 0x118c6f085c711d9 0x313c19e89a908ca 0x2e7633886630d4a) (w 0x263405688911a15 0x2e743698465067a 0x19c44c5857b0882 0x7740ca84f10586))) (q (q (w 0x5da056cb93138a 0x5404144659a46 0x6a40be814315de 0x119c2408ccf0142) (w 0x11b42bd8441067a 0xcd42788845032a 0x78419e41a99562 0x15ec4b5844101f6)) (q (w 0x119e0ca84e50dce 0xda07dc0fb0afd 0xdc460496b91e6 0x233c42f88f31562) (w 0x239201bc9a908ce 0x1b6c204498d9bb2 0x11945b584b09353 0x1244373867109e2)))) (q (q (q (w 0x2e3c0564ab1878a 0x19c43738465006e 0x33d447680ad89e2 0x1b9c55888e509e2) (w 0x13c40d4898a9563 0x6a455888c08353 0xc6e58d831a8353 0x313c1978ab11119)) (q (w 0x2632558c467119e 0x1fc467a82af00e6 0x1f2c056848711da 0x262c086810708da) (w 0x2f3453a888d0256 0x119401b8ab11182 0x223201bc4f10ce2 0xdc627832f0352))) (q (q (w 0xcf201bc467119e 0x44446740ad890a 0xde37380368353 0x3192232c1e71201) (w 0x122446d833d1bea 0x2dc5d88ab908e2 0xabc3f881930296 0x277c53b4467854a)) (q (w 0x2a04333866b090f 0xd641c38225129a 0x79c1d588ed0752 0x21140c98c7b042a) (w 0x73c0d582ff0026 0x233c00788c108ce 0x217c024804103aa 0x2ae43d1446781e6))))))))) (q (q (q (q (q (q (q (q (w 0x50408884668f47 0x1fc2233c0f30326 0x6ac42f84671472 0x634408446790ee) (w 0x52c55c88db1203 0x21dc0798467030e 0xe1c38888ec88cf 0xb04333830b1716)) (q (w 0x233c00788c1197e 0x64c0a080fd0222 0xbf41ac81eb0fe2 0x3cc16d885f08ce) (w 0xec1aa87f088cf 0xee42f846700fa 0x2dfa1aac90916cd 0x3b43e54467806e))) (q (q (w 0x15bc6de494d81e6 0x23cc5c581f318ee 0x236c161885f115e 0x217c0d8849108ce) (w 0x110e61884429317 0x3124c5c98b10ed 0x1c044dd88f306ce 0x378417488af01c6)) (q (w 0x21dc16187ad10be 0x2e2a4c5c98b0922 0xb0c42f898b01fe 0x20bc5bf498b90ee) (w 0x1e9a4c5c98b11da 0x23b45bf898b0666 0x263628f88108f4f 0x3545064a7591b6)))) (q (q (q (w 0x294c56788e4941b 0xccc42f87a703ce 0x2c8a3d3c98b16fe 0x236c63988e5131a) (w 0x5dc194867708ce 0x1b945bf87a7111a 0x1a9436b446796fe 0x19dc1978a309317)) (q (w 0x1e9e5bf87a7111a 0x17544768e1b11c9 0x2dfc23387a70b9e 0xca4348446790be) (w 0x119e4b584668653 0x164e41381090b25 0x210c32f81c90719 0xcc42ed890b1482))) (q (q (w 0x22321c6c4671182 0x93c1ee45938b26 0x2bfc17e82d1149a 0x20ec086807f0392) (w 0x2304422859305fe 0x1f82127c33108ce 0x23b441c8711156e 0x159c2a8823d0d4e)) (q (w 0x365c2b485130a46 0x239445787a311b6 0xe3447b83311216 0x93c1ff87f10312) (w 0x281c596424f9022 0x93c3ba82d312b2 0x93e19884671182 0x281c1a58a4d04ad))))) (q (q (q (q (w 0x127c169870712b2 0x1bf43368a8a871b 0x5140a583dd9076 0x7ac52e856887ff) (w 0x1dc3f88d97055e 0xe340c6885f0f96 0x1b44228811049e 0x144e026872c871b)) (q (w 0xa2e4dd83610515 0xd8603e80770f95 0x164e08a810b0f95 0x2842396c48b19a1) (w 0x204458483870c2e 0x1cc1578de711da 0x1e9e198885f1cda 0x2ae43d3872d0fe1))) (q (q (w 0x1e9e46d833311ee 0x6543d183dd0289 0xdc47b84ed01ee 0x1dd21eec7a711b6) (w 0x3dc198814b15ea 0xffe07b83fe8f47 0xc2c1c389df1755 0x199c3358c7b11da)) (q (w 0x1fc470486610582 0x10c19288e505f6 0x3dc1df83d70092 0x20ec097810d064e) (w 0x3f47368111119e 0x25da024c3dd10be 0xf7c47687310bba 0x133455381cf03aa)))) (q (q (q (w 0x19b4247866905f6 0x12425e865f0cca 0x20ec19380f7108a 0x1e8c07e8111119e) (w 0x1261ff833311ee 0x12c24e808d0a91 0x335a2eec4bd0982 0x1274266833d07be)) (q (w 0x1e9e33c848f0cd2 0x140c3888d171021 0x23b43d38927174e 0x10c4728c7b1c12) (w 0x1fc42ee83d307ae 0x1241ac82ef03d6 0x4bc41d8111119e 0x156407b80fd021a))) (q (q (w 0x1e8c42f8e6d064e 0x2e9a021c3ff07ba 0x12624f870702b2 0x116c27b816f0a65) (w 0x101c2b480ab1c92 0x63c15781eb0ace 0x1241b087f11b2e 0x23cc021814300da)) (q (w 0x156407b84a7115e 0x10e3d183dd10be 0x93c024c6e511f5 0x2ae07b8111119e) (w 0x93c055803b11ed 0x44408788cf111a 0xf7407b812b1076 0xf469f40ab8086)))))) (q (q (q (q (q (w 0x23c2097c0f70dfa 0x15a42b384f70a46 0xffe624895482df 0xe2c0b7847908ea) (w 0xdb41ae8229130e 0xf7445788f30756 0x217c1578811030e 0x64c3f880f7049e)) (q (w 0x4bc1c640438086 0x3dc0218e6d028e 0x233a021c0ab07ba 0xffa021c043193e) (w 0xd740b782a708e6 0x2fe44c38a150752 0x2ae408818d1962 0x233c73688af11e6))) (q (q (w 0xcc442f83dd09c6 0xaac6f3412f8086 0x1ef437b875900e2 0x319c6a6845f0c2a) (w 0xf940f385ed0c12 0xe2433c88ed07ff 0x22bc479812f0716 0x217c73684e3119e)) (q (w 0xffa097c0430662 0x1fc21ffc3890716 0xf0c19e83250136 0x6d410a4325885e) (w 0x132c57c8701060e 0xf0e24b854f0e76 0x154423983e108c1 0x239419283c312aa)))) (q (q (q (w 0x184c30b897b0b92 0x23b4049885f115e 0xe2c47987630f8e 0x31435286630712) (w 0x23b438889e104b2 0x24e4798845070e 0x26c30b82031409 0x24c15787f1012e)) (q (w 0x23b43888663013e 0x23cc1c3818307fe 0x2ac42f88cf115e 0xc9c45788f3025e) (w 0x233c736813d0266 0xcc442f83dd09c6 0x64c6cb40938086 0x261c0a0816f013f))) (q (q (w 0x217c01d883b071a 0x23cc408824f031a 0x138c46780f7115e 0x13bc47b83dd0126) (w 0x1d72021cd190086 0x3b448e40938ee2 0x8d2055c2cf01e6 0x72c097c2a50bae)) (q (w 0x15a20b7c3f10eea 0x6342a38a15183e 0x283440884930a3e 0x230423388af11e6) (w 0xbcc0a0424f8086 0x72c3ba816f05fa 0x119c467811107e2 0x30b20b7c0431182))))) (q (q (q (q (w 0x1b6c56485671652 0x1fc46cb816f031e 0x23cc088824f19ca 0x230423388cf115e) (w 0x261c408416f8086 0x1b6c5948c1d0f06 0x2b2442f88af11e6 0x2bc2192c0431182)) (q (w 0xb4c251870702ae 0xf0e0c98350871b 0xabc03987250431 0xe343e583c30fe2) (w 0xec42f83250b1a 0x444573888d02de 0x10c4608467119e 0x6a201dc24f1202))) (q (q (w 0x5be02188c108ce 0xcc40a38af30ee9 0x230423388cf0222 0xfc44d441a98086) (w 0x1b404087751b2e 0x233c55180431182 0xcc402188c108ce 0x365c4e68810849f)) (q (w 0x2304192c18719ca 0x4b4198824f0086 0x6a427388db049e 0x10c4608467119e) (w 0x164c1988324825b 0x119c467812d0392 0x6a612780431182 0x164c0d4860b11b5)))) (q (q (q (w 0x119c467812d0392 0x4b602188c10662 0x147c0c3809f0ad1 0x27e40880431182) (w 0x4dc04f83f711b5 0x3cc07687cb0662 0xec46d409f825a 0x52427488f709ce)) (q (w 0xcc40798593013e 0x233c09680ed0eea 0xee02188c108ce 0x12bc24984950529) (w 0x139c53a409f8966 0x230423388cf0292 0x365c6f1412d8086 0x221c10b41378fe2))) (q (q (w 0x15ac06c80df0802 0x1d1424984fd1652 0x25a43ae8783034a 0x261c1ae8473054e) (w 0x15a456483a917f2 0x151c28f818d1962 0xb6c40888af11e6 0x230401d8d1910be)) (q (w 0x16e420141a58086 0x10bc23b83c1067a 0x34b20d4c467119e 0x1fc404b80990406) (w 0x101c544807311da 0x116c22f84570db6 0x346417f885f0206 0x233c08881830076))))))) (q (q (q (q (q (q (w 0xe1c02188c108ce 0x15a2127c8db034a 0x18bc4cb42959202 0xfe412482dd09ba) (w 0x2641018d2d0bfa 0x1b6c14a8d97012e 0x124c2878b29067a 0x6a4127892d09ea)) (q (w 0x23cc08880a50306 0x119c467867b115e 0x230401d8d1905fe 0x236c0d283870086) (w 0x26344808564834b 0x236c0d280431182 0x42c2518916834b 0x25e42ba410b89ce))) (q (q (w 0x139c0b789170cca 0x119c46781a50cf6 0x23920d4c0431182 0xd840418c4b0042) (w 0xec0a18db100da 0xf7c48b86690216 0x6a419e8dc309aa 0x139c33d816f010e)) (q (w 0x10c4608467119e 0xbc42d34021834a 0x17c47283bf025a 0x253471b84b1095e) (w 0x123c26a802101aa 0xcf46e189170cd2 0x19ec0b780870352 0x230423388cf09ce)))) (q (q (q (w 0x4da010c1a50086 0x64c46d88110a3e 0x10c4608021032a 0x1f141f98bb68043) (w 0x11dc006403b8f06 0x1a54208400d917a 0x10e40f986b510c2 0x11dc2038403005a)) (q (w 0x1ef43df876b0a42 0x153c2a8886310e2 0x6140f480608087 0x1a944f082ed0172) (w 0x19f42088e81145e 0x18607e82ff072e 0x1edc6de892b0ce5 0xb4030886103e6))) (q (q (w 0x20642038403009a 0x21bc1f2886310e2 0xec35a406190da 0x160c03084770ab6) (w 0x8dc14485b30c9a 0x10c1f9861504fa 0xf9443188710c1e 0xee437854f0aa2)) (q (w 0x222021c2690c85 0x20e0cc80618dd2 0x2fb2043cc9f10cd 0x14740434089993e) (w 0x160c6e98216810f 0xc2a096cbb5036a 0xf4c2604137944a 0x61615e824282df))))) (q (q (q (q (w 0x5da0d2c5db1835 0x21e05e886b010e 0x44426b848f13d1 0x17544368c9f10ce) (w 0x3062043c0870cea 0x306a043c0870cea 0x2c8c43681a98baa 0x2f443581770a3a)) (q (w 0x21a20f4c08710d2 0x2f32043c0871c12 0x21c43082378dca 0x17542e7886d10de) (w 0x21e0f488671836 0x21e04381a5108d 0x13a443486890879 0x21c27788670a3a))) (q (q (w 0x69605e886b02ee 0x10a0f4c5bd15c9 0x2bb436985ff0cc6 0x21bc57d895b0f0a) (w 0x1a3409e813303d2 0x13a4434820b1032 0x124406181a5010e 0x21a427788670a3a)) (q (w 0x2f4435808709d2 0x10f2021c6e502ee 0x5dc28e80431336 0x13bc43380bd10d6) (w 0x4a404384e910d2 0x13a4277886910ce 0x1d8c08c4043810e 0x10642fb8e20810f)))) (q (q (q (w 0x19c402140bd8f76 0x30e0388bd48087 0x21ac0cc880d00c1 0x1c41ef812c80c3) (w 0xdc401740c38186 0x21d45f6887710d2 0xabc597402f8086 0x163401787f88233)) (q (w 0x168a030c061005f 0x118c4f085ff1b32 0x3a2c57281ff13be 0x1a046968ad90b92) (w 0x18443688190b12 0x2c0c35c40618c2e 0x1b64374886b0a3a 0x1a540308c9f10ce))) (q (q (w 0x21dc34086170dba 0x81a030c397103e 0x64c3ca41298656 0x4a409a412d830e) (w 0xfe4090866d17e2 0x482094c61d0c3e 0x2941fc86dd0cca 0x1db43ee80970252)) (q (w 0x43c31d812d0306 0x29603083970d06 0x48637484e711c1 0x67c09080a510d5) (w 0xc42052c043094e 0xdc42b48c8d08e6 0x21a44318525031a 0x219c64f8bed10ee)))))) (q (q (q (q (q (w 0x1fe40218875014a 0x4a645e84188243 0xdc4096c3110ad1 0x48443541338a4a) (w 0x4d627689aa8243 0x65c1d580a90fb9 0x11c4297857906e2 0xefc2018103080a)) (q (w 0x218c43884ed026a 0x13dc28681210ab2 0xf941a28bed10ee 0x2944338c9f10d2) (w 0x184437804310ea 0x15e423884b88153 0xf9405481870332 0x219c2868c9f10d2))) (q (q (w 0x1844378121014a 0x61c04181208153 0x5de29e84a4826b 0xf7c57d875710d1) (w 0x9fc14185b48333 0x16145bc83f2834b 0x394c22b8d4683d3 0x7a43dd85f707da)) (q (w 0x2dc464887630f8e 0x1ea429887d50efa 0x156443188710ec6 0xea20f4cc9116e2) (w 0x4d40f48b5f034a 0x21bc40c817710ee 0x19f409081990152 0x2a603080a510ce)))) (q (q (q (w 0x16cc30781dd0339 0xe5c090c67d0b5e 0x23e4481865301fa 0x21bc43480a907ca) (w 0x2944338c9f00c2 0x10440ee8a8c8153 0xf9455380fd02e2 0x19b4332806110de)) (q (w 0x2a424d8869091e 0x67a030c0a510ce 0x300c2d940a58086 0x195c2478653061a) (w 0x6344d782928153 0xfa41fd83fd0ad2 0x4d628e806110c2 0x30c435a8d75010d))) (q (q (w 0x4d42d986550c9a 0x12bc4f484ad1732 0x2dc443881e70152 0x18443088670a3a) (w 0x1a544fc87b0810f 0x16244bd82990dba 0x21b473b83bf0b92 0x18443389e9095a)) (q (w 0x1bfa09ac86f0c2e 0x1ecc18481778716 0xf1c1e2892b110e 0x3a2c44488a08333) (w 0x67630b85c90b12 0xe2c1ce8c1d12a9 0x21e406188870612 0x17c40cc819d10da))))) (q (q (q (q (w 0x125450086b51aea 0x4d432b864f0926 0x19ec043886f0c2e 0x2dc4052886310e2) (w 0x211c43088670a3a 0x32c43fc408780c2 0x30e3708b2b070e 0x30c1ac8aa104cd)) (q (w 0x21dc34f85430dc2 0x21e43580a5010e 0xb601680350435 0xd61ef8e8b15f5) (w 0x21ac0438c9f005d 0x29651f87f8805f 0x17c434a8b030d6d 0x118c4bd88a10e7a))) (q (q (w 0x19e42e485891d16 0xec54440c395ca 0xee030886110de 0x211c01d86170185) (w 0xee434803500c2 0x11942668a571ced 0x21b401a80a50076 0x21c64f8869005e)) (q (w 0x184423886110d6 0x10c0448874805f 0xd40178876806b 0x17f4322402f810e) (w 0x2fb40528876806b 0x154402188750986 0x153c099403b90d6 0x218c3fc818d147e)))) (q (q (q (w 0x21d42618bed10ee 0xee01d886b0086 0x1fe2021c18d0265 0x21a464f88670a8e) (w 0x99a030c86b0076 0x21a401785430686 0x2ad2017c86b0076 0x115c099408784f2)) (q (w 0x21dc1b88aab0ad2 0x147c0308863005e 0x21a464f88670ff2 0x21aa017c86b0076) (w 0x20c017c02f1496 0x38d2017c02f032a 0x77c566403b88d6 0x1b64135864680c3))) (q (q (w 0x14fc5e3861d08fe 0xa742fd8aa10a6e 0x2642041c69f105a 0x207c463408986ee) (w 0x14dc29f8bc6814b 0x16242e48c688187 0x6661a98b3a826b 0x22da0cec51f1181)) (q (w 0x25fa0cfc075001e 0x197c62b41a58dde 0x514040833683bf 0xe2c12841e98286) (w 0x1d1439080e7164a 0x7fe01881bf0e92 0x5ba121ca5b04e9 0x1a9c017416f8a76)))))))) (q (q (q (q (q (q (q (w 0x93e16583a28493 0x9461678327197d 0x99e46784671181 0x2444186828505bd) (w 0xb1c6f842698586 0x200c007880084d7 0x231c00788b884eb 0xa4e5b7802e84f3)) (q (w 0x200214ac26305d5 0x231a14ec51d0a4a 0x2e6c46142dd9662 0xbb60cf88c485bf) (w 0x60a188c9b10ff5 0xf5400c406780ce 0xd0e3288a26864b 0x1d8a01bc03711b5))) (q (q (w 0xd0c173435386de 0x200400588028687 0x1fcc28688d686c3 0xe8e1b48802871b) (w 0xbaa1eac3c519b1 0xf760d9837701c2 0x13bc1f9c36b0719 0xffe71d8e4087ef)) (q (w 0x119a21ec2c313b5 0x4ca230c00b1ac2 0x34fc25d41339556 0x2b2a232c4ef0666) (w 0xccc01744758a9e 0x11e647d802e8667 0x7c2252c38909b5 0xc438044af84fe)))) (q (q (q (w 0xb9c1a080c50202 0x27141868d4d05ca 0x12e616182ff00b2 0xc2c1848053034d) (w 0x93c18741a78586 0x93e17f80590616 0x1032265c3711009 0x6400f80230eaa)) (q (w 0x17aa26dc53f0a7a 0x2cec35644f586d6 0xb0c17f805900c2 0x17456244f78366) (w 0x140e588802e89fb 0x2da287c1930b6d 0x2cec4fb45238c6a 0xb0c17f80590bd6))) (q (q (w 0x14c64de8a268a5f 0x2e7a29dc27f0749 0x14a445b456b86b2 0x19a45ed45758016) (w 0x164e1e2884e8af3 0x6022d9c6df1245 0x217a0c0c0990732 0x11469f439986f2)) (q (w 0x200a022cb3901f2 0x9b404845b786e2 0x2092136c0b50162 0x16e630c861b0b86) (w 0x10ce1ba84330d6d 0x109420d854b0aed 0x5de1c481768b7b 0x173e0058a6908cd))))) (q (q (q (q (w 0xba2eec67514f1 0x13c469187f715ae 0x156400580370922 0x18660c28c3a8c17) (w 0x26b230dcac3005d 0x11a633d88ff08d2 0x1bec6d985f30f0d 0x1a5c06b80dd1a1e)) (q (w 0x1ae44c886bd0c9e 0x18d616183771a0e 0x18d435c8455148d 0x1a544fc463b86ee) (w 0xba321c6d30c8e 0x199425e4673961e 0x11fc100857a8d03 0x3c42846898afe))) (q (q (w 0x1d7c513468d909e 0x1ba42bd46ad86d6 0x65410084a7125e 0x1b9c691420190a6) (w 0x69624281a48af7 0x1b6e30f8ccb0da9 0x175442a8593173d 0x19d41b584e90d16)) (q (w 0x353c01746fd909e 0x260c37286fd0e93 0x1bf642f841b105e 0x1b5a3abc9b10fed) (w 0x1a9c1d383870dca 0xba353c6710732 0x154448740498092 0xdac2928a2c8ee3)))) (q (q (q (w 0x1eb442447758fee 0x15946de86fb13da 0x20bc42b88591096 0x1fdc29280d701ba) (w 0x3545938ce7091e 0x21443ba84ef085e 0x1bf442f804918a6 0x123e28e876c8093)) (q (w 0xbc34289330d4d 0x213c629885f0eae 0x118442846a78092 0xdac516446181aa) (w 0x213c23086a68eaf 0x13ea024c6fd0092 0x1cd2230ccc91316 0xb4c01746a7884a))) (q (q (w 0x1a442cf8c6285a7 0x249c260865f0cda 0x268a022c465008a 0x1de41734465865e) (w 0xe9c1d582811432 0x167e28885648983 0x19c43728d1708c1 0x12602483990fee)) (q (w 0x5be27680f502dd 0x22ea230c3971315 0x1d7a348c8f300ea 0x97c1d58a2704b6) (w 0x1434737425f86ce 0x73e0e7802e8dfb 0xba0e1c1c3005d 0xbe401742f585ea)))))) (q (q (q (q (q (w 0xc86190802e85f3 0xba17bc2f7005d 0xbec01740f781ee 0xbf617e802e85f7) (w 0xba076c0ed005d 0x3cc01740f181e2 0x3e607c802e81e7 0xba178c2f1005d)) (q (w 0x72401743318662 0xc9e193802e8393 0xba167c2cf005d 0x72c01742d185a2) (w 0x7460e8802e8397 0xcda0eac1d5005d 0xb6c0eb433785b6 0x76e16d81da83af))) (q (q (w 0xba1c0c2db0701 0xdf401742ef85de 0x1cd64fa802e86fb 0xba1c7c38f005d) (w 0x2acc017475f95ce 0x1de654d802e8eeb 0xba3c2ca07005d 0x2b0401747959366)) (q (w 0x1e9e556802e8f47 0xba3d4caaf005d 0x248401747ad9146 0x1efe5e2802e8f63) (w 0xba3e2ca61005d 0x5cc01747d59632 0x1f76655802e82e7 0xba25ac4b5005d)))) (q (q (q (w 0x1c1c01747e1997e 0x1fce607802e8e0f 0xba3fcc9bf005d 0xfc401741bd837a) (w 0x20366b3802e87e3 0xba40ccc07005d 0x28c01748279b96 0x20e671c802e8147)) (q (w 0xba394c729005d 0x544017458f8b1e 0x32e065802e82a3 0xba41dce2d005d) (w 0x227c01747af8f5e 0x1a6e34d802e9087 0xba1bdc37b005d 0x145c0174245848a))) (q (q (w 0x1e6e16d879a8a2f 0xba313c627005d 0x18dc0174825904a 0x21164ab802e8c6f) (w 0xba112c225005d 0x34cc01748479276 0x996132802e9093 0xba430c959005d)) (q (w 0xb6c08e486398d2 0x6e00d802e823b 0xba37cc6f9005d 0x300401740218042) (w 0x21a669f802e90cf 0xba055c0ab005d 0x944017486b9a82 0xca6194802e84a3))))) (q (q (q (q (w 0xba3ccc799005d 0xb6c0f441df83be 0x4d609a802e83d3 0xba16dcd23005d) (w 0x15ec01745b98b72 0xbe022802e8af7 0x1161e68985160d 0x22e21e6c489016d)) (q (w 0x1a9a436c8bf105e 0x4f42be486f89ce 0x241417548718aee 0x10fc2d4487581c6) (w 0x18d221fc5fd0c96 0x18ec2b148778a4a 0x1ae42f388770aa2 0xddc17f80590a4a))) (q (q (w 0x12e4062853a8ac7 0x179e3d485a48a77 0x1c021a9c35f06a5 0xc8231dc8870a0e) (w 0x22444c84321864e 0xa5e1c3829690ef 0x1b4e33d86a50da5 0x77a233c00b08cd)) (q (w 0xbe20efca21022e 0xb3470e48898cc2 0x227e32b8495061a 0x216a450c275101d) (w 0x1372451c3c5172a 0x10ec2fb48af8222 0xdac35c8a2711c3 0x23fe1d18b5491f7)))) (q (q (q (w 0x214447f8b9110fd 0x331c40148ff918a 0x233436188fe9203 0x23fc1998c4e91ff) (w 0x23fe466815f119a 0x1e8646683350f41 0x349a482c49f17b5 0x5dc2a9490b8a3a)) (q (w 0x38c0d389bb0aa7 0x248648d8144921f 0x175441a8d810d25 0x28c35446938dd6) (w 0x23341cb8c848d53 0x360c5198802906b 0x2a842ea835905c2 0x2312170c6df0d3e))) (q (q (w 0x1a7c36f82e10446 0x2144466882f118e 0x20d443f82c30f42 0x2f3470d88b28447) (w 0x1e84428882f118e 0x21fa170c8cd0dca 0x214446282e116aa 0x1e8411188cf06d6)) (q (w 0xdac3fa8b9e85c3 0x360c36fc51d0eae 0x88c46785d51836 0x233417088ff1186) (w 0x1a7c60a82928447 0x1bac349837b0ce2 0xccc3d0882d119e 0xba149c8cd0446))))))) (q (q (q (q (w 0x14744a588b31b06 0x23fc461850d0a4a 0xbe46683330f42 0x21fa16dc6e505b5) (w 0x214416082cf1716 0x1a4e1e28a0285c3 0x294c23c88c51166 0x88c01783330dca)) (q (w 0xa4c2db88cd0f42 0x88e0d582f8805f 0xa9415780af0fc9 0xa2414689c48527) (w 0x354044880288f3 0x49c35987948f43 0x1f9241ac82d0dc2 0x249e3e683c31472))) (q (q (w 0xbf443081ab03aa 0x7ac3f2492f81ee 0x5140ca81931186 0x24ee497835901ee) (w 0x1c1c1a588350705 0x64c1a887cd093e 0x13b446181eb0fca 0x9c40ea891b1276)) (q (w 0x9c6497835901ee 0xd462768cad1185 0x65428689fb1185 0xd440a284bb030e) (w 0x1f341e187e5055e 0x1b141c147079236 0xf5c313882704ee 0xbe416882d30e0e)))) (w 0xd6413887a910d2 0x542138c0f7125e 0x15187ae 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,67),(4,1182075622925584638699248678375628351238979588),(5,16979255381),(6,2251609940427082846475225064292398),(7,8120885333),(8,1805979735667294212),(12,119860593524869),(13,127008962437172),(14,163),(15,119860593524871),(16,16912449588),(17,119860593524883),(18,80273342496796),(22,37936372719621),(23,14362280022),(26,8781695140107338227888),(27,138555176222816),(28,62871669684270893737582734),(29,15436669071),(33,4612122917074501124125),(34,454910295165534213),(35,8560320698774942154901),(36,1135044006570106920),(44,1491011),(45,118761685328007),(48,247725470450524196),(49,2535563673064706714421764238442528),(51,896320790189949063),(58,139102516093015),(65,9445872502354197790806),(67,15905955972),(68,562980193548083220),(73,262471701295256264959789809668),(79,3911124121526621863942),(80,15101190279),(81,125906363392052),(82,1139528366220427350),(83,74357719601440902302318798),(84,9076766414815403368486),(85,74356280539203978268942388),(86,9298172442926567243900),(89,62871669742819887916654734),(94,8275532635339926829490472726577196),(95,118780872923779590154469442),(97,9335065932723589333078),(98,1819512527802261548),(99,1013428675763691668),(100,1008922872884494423),(101,1031427681043161140),(102,1139528367697362984),(103,116556621840445),(104,9335178530961349091516),(116,563005485268770898),(118,10000425012),(120,117107988783156),(121,10000310324),(123,14295408692),(124,117107988668468),(125,9445746394417134690464),(129,6375989316),(133,15101255827),(140,2751774737),(141,127008090284179),(142,9298122900023875641394),(143,118761685901447),(144,7010586989211723513926),(146,87970997715007),(147,16980418748),(148,1010191112391524742975638306882),(150,309514329667076999896671682592),(151,8449437541010150326321),(153,309514329777703414545927897117),(154,127008962355252),(155,391851654649405462),(167,85232664866591971570057243),(168,69218862314668170622836788),(169,101166009729078),(170,68725986951197),(175,16711983329),(177,6789194548878142374023),(178,25389656068923176257732614),(181,418865005472260125),(183,123709353992325),(184,100617260679318),(185,1031427680103465012),(187,1751958533391704108),(192,96218006110353),(194,102266460979345),(197,68725986533393),(204,47832447131655),(205,7181353014),(206,9298113844446847803421),(207,1139536058171293783),(208,140754468913215),(209,1139547059529613432),(210,139103322177741),(211,3173222820734921252885),(212,16711983320),(222,120960709206068),(223,10773348923201055662084),(224,10773348927599370608644),(225,95119098552372),(228,92919806599220),(229,125905424130100),(231,95118829854772),(232,125905692565556),(233,14647097636781151133702),(234,125905155432500),(235,774711505958502453),(236,1026915284316102788),(237,1026913085091250229),(239,972895729294147636),(240,16711901399),(241,1153060608129400886),(244,614083548195143307569361199157),(245,53330340814865),(247,262460819745340580137078677510),(248,17614340000019892293831591029203386408),(249,14647106643980540108804),(255,17614299400537456790225941803330404373),(256,959379981602652200),(257,819750800968704134),(258,1035927981531660455),(259,1035923583082487942),(260,1035927981531652230),(264,50583239294995),(270,2150187974379776882291625731211270),(273,828760197903581221),(274,959370087072415796),(276,53330475032593),(283,16711852215),(284,2039991),(286,31133566502751391032377410),(287,51131451834397),(288,9445872504003732709408),(289,232759024621528839717965176836),(290,139103724388404),(292,138001058529332),(294,68725986926624),(295,32038821863774984626946052),(296,117110270623796),(297,1121517267924459682),(298,17614238573116594006839822205619388460),(299,102266259734690),(302,3911173669917072728105),(303,68723033874464),(306,972894630654926900),(307,138552828133500),(308,17614360195764928077464281604348329988),(309,549493036447866899),(310,62871669612198455084646532),(311,1153052362061512877),(312,69218899338768949411479593),(314,117661972242460),(316,1035945576267456614),(323,1044961022799651021),(325,262463237633904823839481896966),(327,8032106581893267862889342724923406),(329,529886699086433238477720395817),(330,490925348289355796),(331,139103724904511),(333,56628540219439),(334,116556621946973),(335,986376289391894672),(336,68722228437009),(337,10134519862),(345,837766848812695697),(347,77380587498748243787415740),(348,262473513614020486333089488917),(358,463924641380319239),(359,12282388532),(360,12550823988),(361,12013690932),(364,563000536660934676),(365,136905708208180),(366,1139537163924217958),(367,1139533865389334624),(368,64684136040422416885121046),(374,1139536064412590180),(375,103916265316404),(376,101715899752500),(377,12684894256),(378,846777896962129972),(379,846777896961998900),(380,828760198978109492),(381,846774597487591476),(382,846777896022474804),(385,973052911028459847600014983206),(392,819723857362862133),(394,9076766467048917590183),(395,463918594536169513),(396,855785096552431766),(397,609123930094064865852847890468),(400,1107989974219931700),(401,1139537714687484116),(402,1031444175261311109),(403,12416639028),(404,9187586561773535682612),(406,136349576364152),(408,12416524340),(409,16711622708),(411,1116994424628641845),(412,3099179117818564100100),(413,77380587539208613629698068),(414,1135026966690889852),(415,1116971880478941276),(416,55528894382125),(417,563009331076177940),(418,6241755206),(424,65592121879871184072736785),(425,1842040974185308206),(426,1153052360920580246),(432,139102583947292),(434,68725651234845),(441,55528894210053),(444,92367365840936),(445,9335079424828760195124),(446,139100905906228),(447,534854477731978009061391564837),(448,16912982069),(450,1842030525804879918),(454,65289853135170858488602665),(455,9076626847211917049908),(457,1153060607929049172),(458,9445872477612367298735),(460,138549739888680),(465,117653516034101),(470,80273342496835),(471,139104731537615),(472,1135034664748851407),(473,2150145892881106406623418683408388),(474,1153045214162165920),(475,887298196832829572),(476,896305396087570564),(477,950348591616016516),(478,124804368744580),(481,101165003055239),(486,7563957791725995524232),(487,11953940565911115702276),(488,1031444175731146949),(490,563005484463202345),(492,14228693133),(493,125358017388676),(494,4612140928722553610269),(499,136904834859108),(502,11953940565911384195142),(504,125905423982644),(505,7969952775289411379241),(506,126458200178887),(507,9187437884154241785897),(508,126457663250566),(511,20771337532981402851932600449441513476),(518,9335034403677772824780),(520,16779165879),(521,6510329873),(522,123705862881296),(523,17181376695),(524,15053020595190753755202),(526,923326993851793540),(527,138553499295956),(528,53332018634781),(529,932334193106534532),(531,56631426015279),(532,986377388634980484),(533,68725986803741),(534,64080337249461892902092932),(536,11953940565911451246596),(537,563017027187785773),(542,68723168157716),(543,9445777926760680521892),(545,17614360247760827874246398087079804932),(556,56631426162767),(560,140753998930103),(562,75264709041973067997413511),(563,8322211925),(564,9445872495206701088975),(566,9445746396066469290144),(567,1117020816129425449),(570,53332421566486),(572,61026586763311),(579,340323245367605081652301209209711591964806),(582,16980492503),(583,68725986992145),(592,120410953269398),(594,68723436609568),(599,144296673280162957671068393711234342780967),(602,81922609545268),(603,74357424381469331744735366),(604,32040260853936719080628262),(608,2150158270771006118242927549612052),(610,17614299425299583302709274226899599426),(611,1008875042450939989),(613,123153691705405),(615,77380587354569825738973252),(616,7181492262),(618,118761685827734),(621,1139534415615705294),(623,609138438975003871658649239729),(624,139104731496610),(634,562984041973194793),(635,32040260853933970167242781),(637,981897982156013608),(638,74357719596926305678991495),(639,563000534983155748),(641,56826302378620841930293300),(643,26391030841351),(644,29140413816852),(645,74357719596934549868150792),(647,114358941220999),(649,47832446869511),(650,2535563671855448907461402672087084),(651,1139537711599992884),(652,2535563671855190644012429787316228),(657,77682302390743850795761800),(660,1139536064345866327),(663,2150150837689829395888759013261316),(664,563009333827641380),(665,2515281262251981731506388558430236),(666,1107989970193014854),(669,8194355953692190300877398026346540),(673,16980304079),(674,51131451678741),(675,53332622876701),(678,140754200305847),(681,262473513798528459466831339524),(683,53330340872221),(688,15101255878),(689,37782510923150869070675997),(693,851249055560015940),(694,127008694264015),(695,53332018872397),(696,127008962699471),(698,1139536061325410391),(700,8412737733488519839876),(701,1121531562246733876),(707,16980287693),(709,936860884424458385),(711,1139511871667339316),(712,37782953708079925550268453),(713,954855486757838888),(714,490938544308133925),(719,563003286044237856),(726,10804756496),(729,1139547611432976546),(731,117656133484605),(732,633901773490789448496670474292),(733,454910295635566633),(734,77380550627778094438154447),(737,1139534415615606868),(738,1071984270166769830),(741,1035883995092918293),(743,47834460299284),(745,15301697621),(748,1153060609606656188),(750,1121516718235771078),(751,56631425835015),(754,7181492294),(755,70126147029240944149037108),(756,14831853585),(757,279256165937225769),(758,56630687752199),(759,3726656680788855595061),(763,1639370194458083372),(764,2150098844208105591414070947512326),(772,4058747614811174461495),(773,633900564823197197960550719528),(774,65289927286972264288927876),(776,127558852821190),(777,201218077802542),(778,201218077605934),(780,62871005538427247334113413),(781,139102650646580),(784,9445872514449094074537),(785,1044962122311327951),(786,436900846203306001),(788,129757876101284),(790,3800421136335905292304),(794,20771337597364561834262855805728784413),(795,9335173998771600375860),(796,9076843046387410395302),(797,67294317385454969782232824327218282500),(798,77682080885699778205286536),(801,77380329325391604616241244),(804,9664471073),(813,136347495702561),(823,1139532216055480416),(825,846777896961876020),(832,1130522268021588116),(835,139103724937380),(836,77379554463064065255407656),(838,963886879765110824),(839,972878686864015496),(840,558512881428783188),(841,563005484933226556),(845,9150616485489852481588),(846,17614360195764021198591594200123359236),(848,29139809837073),(849,76473819383094722090934476),(851,1108011966868947159),(852,1031424930115928116),(854,68726724927524),(856,10625756954563132489737),(857,2097327),(861,972885833756622981),(863,2150175605558518093897895155974188),(865,16711950505),(870,16980082861),(872,1013429219948675141),(873,140753462059223),(876,17181819070),(877,9445859000901902663855),(879,8560320643241886785589),(886,136904298922168),(889,1751936540138848260),(890,8302003196159423725700),(891,1769950938648330244),(892,589330793846625478553500041268),(893,1787965337157812228),(894,15100682333),(895,1751958533056086060),(896,1823994134176776196),(897,3318039),(898,1842008532686258180),(900,2028404387190916764624879892971526),(901,454910295165706260),(902,16980418780),(903,12685025312),(904,16779108542),(905,17181917415),(906,74357424394980680718205127),(909,1022421581367271574),(910,563017030140862524),(912,3318037),(913,3350805),(914,9297717514482680668199),(915,139104932790456),(916,139102986190900),(917,563003284902903825),(918,15101264017),(919,563003285440184340),(920,12819202210),(921,3318043),(922,846777897297674292),(924,10805313564),(925,47834259185671),(926,16779108527),(927,1819512527668027438),(929,3219749),(930,3252517),(931,123151745204276),(932,140754200223796),(933,3350821),(934,2072759),(935,17614360203194986091019809019274780693),(936,819701865049923605),(937,136901614297140),(938,118207298977924),(939,68725651185684),(940,1769972931565568044),(941,463909248687333417),(942,1783483730447679532),(943,1499188),(944,1819512527466643500),(945,1842030525603495980),(946,968362990125498500),(948,103910358892573),(949,14499618272979467206722),(950,6510313489),(951,563005484933021741),(952,53332153065504),(953,563005484597682205),(954,118211795779636),(955,860244157368016937),(956,633901771609009806824627011636),(958,3252549),(959,3318085),(961,14942340130748496445506),(962,828760199582089268),(963,14610298737421724516418),(964,563009333156831302),(965,819708464200073269),(966,9335065932173967360145),(967,9298154428528594690252),(968,3318097),(969,67625804152854),(970,1139514621251829812),(971,563005485268770869),(972,963852242866847796),(973,105016045436981),(974,6789226060330295590965),(975,46734747541509),(976,7895877568617414844469),(977,8449437545956878884916),(978,3318111),(979,1022420481855488052),(980,1022418281489924148),(981,139104932765865),(982,66498890031600237200572468),(983,74659729681894428019818548),(984,139100503162932),(986,80273342496875),(991,16979959860),(992,756685010740740136),(993,1026900988382969956),(994,1026939476591665204),(996,954843394345042004),(997,1134987379439861884),(998,963850593599782998),(999,819735405523927094),(1000,1035908187637710950),(1001,1008886589873487968),(1002,633901773084911518939671232564),(1004,1130524467044843668),(1006,1013430876733325364),(1008,959367887646392372),(1014,2287666511357753499685),(1017,959351393092788276),(1018,70126146709430938404036629),(1020,828762947757178932),(1022,495452590436704303),(1023,1153060607526371541),(1030,7969961814928219332660),(1033,77380586962747861326274601),(1035,562979093835259945),(1036,6788964824610048221236),(1037,1139538264174731440),(1038,414377898989232148),(1039,16980435134),(1040,563003285574426692),(1041,963850594338021462),(1042,9445872497402972487732),(1045,123709823844559),(1047,2040039),(1049,963863238788849750),(1051,46733808017437),(1052,6788964824610383765556),(1053,3624304668),(1054,56631627210784),(1055,50583239294981),(1057,139103590228020),(1058,136904298651700),(1059,990909030104334388),(1060,1121513419298078772),(1062,567041827846159126976353247292),(1069,55531511914532),(1072,959370087072161844),(1073,1044961022799355956),(1074,486444289657053225),(1075,1130504672546816052),(1077,6788964824609578188829),(1078,116556286443604),(1079,1108011967271624919),(1080,1153045214430625977),(1081,140753998545058),(1082,46733271146501),(1083,138542156521492),(1084,68726255427661),(1085,454900949786730537),(1091,2150098843603716459575852614696964),(1092,1112490274037334068),(1096,16911933493),(1098,2150098844208105591415719610859524),(1100,8597155632980245651604),(1101,8523251547150365376678),(1102,1117012568181407864),(1103,2089330851418863430242561637531652),(1104,136353804877852),(1105,563005484463267876),(1106,563003834994483255),(1107,29140279623709),(1108,139103724904655),(1110,1116972980930379896),(1111,135254360342726),(1112,15503991003),(1118,56630687965263),(1125,139103322169534),(1131,4612140932571314167849),(1136,1639370194458222636),(1140,441403896880578610),(1144,1002763471934474052089535889474),(1146,91812912316438),(1148,56631157776466),(1149,13429792702690895503404),(1150,563009333223923780),(1151,123709420404822),(1152,963817604961984565),(1153,56631157776406),(1154,8412688192238989238404),(1155,1071984270166614182),(1156,17181819091),(1157,563009333559468085),(1158,67624126308374),(1159,17614299398061879127627072391117864981),(1160,34088551882774),(1161,495452587550908438),(1162,9150404781666843664404),(1163,118761685926038),(1164,14497276114),(1165,10134519894),(1166,609126650177158998776142250116),(1167,1067469668241670228),(1168,7969822190144825884758),(1169,1153060609338343586),(1170,60480052568134),(1171,529893952862738874536024154148),(1172,1108016361895198882),(1173,1639370194458026028),(1174,32040039506532928642973762),(1176,15101255825),(1177,101712879058984),(1178,5192923331761019356561456697557076),(1179,262470492037476332793527459884),(1180,463901001746030614),(1182,101167352037526),(1183,140754468700333),(1184,101167352135830),(1185,140754468831420),(1186,56631426146372),(1187,139103322210492),(1188,932333093527847048),(1189,81919253839900),(1191,1035927981732978822),(1192,1116974629257904180),(1193,32947139744644019507281964),(1194,262470492037476332793191841836),(1197,1076416940488450089),(1198,127558852591782),(1199,855785096552530070),(1200,32989308690452),(1201,963872030854643752),(1202,9335160512714548625462),(1203,101708449873960),(1204,4575283464424686755886),(1206,932349587208978577),(1207,1153060607593390268),(1208,9150598490336890814584),(1209,105015642783906),(1210,463926290647785513),(1212,1076479072627450006),(1213,609138438975003871658447847592),(1214,1139531666702352538),(1216,1918587496001439842308),(1219,14905446623357140467741),(1220,139103322153148),(1221,140753998930110),(1223,1040450275608510671),(1224,32989040254996),(1225,10805018672),(1226,140749770686626),(1228,1121512867863625780),(1230,454896551270432809),(1231,954842291477291049),(1232,1153060607929049304),(1234,60480052510807),(1235,90712930852902),(1239,1918587497101152796676),(1240,68725181423645),(1242,959382182504931349),(1243,310770916827136005),(1244,12819292332),(1245,32989040255012),(1248,9445746394417000456352),(1249,33550569483644323670048772),(1250,34088551882790),(1251,463926291520200745),(1252,75868876875959185482023074),(1253,9335169515514951745656),(1255,1071961177268347046),(1256,454892702644117542),(1257,16912310364),(1258,54431530385428),(1259,307039658735623721469522329636),(1260,14462711280078936195113),(1262,77380034150470326601253037),(1263,9224480040024209342598),(1264,138000387637410),(1265,68723033899040),(1266,68722698199057),(1267,55531511914516),(1268,55531511914578),(1269,114905475416096),(1271,1026920776303419446),(1272,563017029335531597),(1273,1139534415614607388),(1275,262463237929061735117369688068),(1278,563009333223923732),(1279,563009333827764284),(1280,68725651431484),(1281,563000536661000252),(1284,1000287592003346619396503273478),(1285,65591457671026627822321797),(1287,140751381299362),(1289,135255903920318),(1290,53331481591837),(1291,1121522216397897912),(1293,117661570228358),(1294,30240126844950),(1295,972894631594008597),(1297,8560320698775009263749),(1299,68727664902197),(1300,9334710100518767632471),(1301,1121520017039098063),(1302,563000534983155732),(1303,16510730427),(1306,139102583545977),(1307,59380540940373),(1308,2751758353),(1309,788221754749403278),(1310,65289927088805083517845558),(1311,68725987065885),(1313,14430150839),(1314,30240126902292),(1316,116554742792225),(1319,130300517253180),(1320,936844940499099784),(1321,16711983288),(1322,1153058410315186389),(1324,1153045213624377377),(1327,1121515066820100192),(1329,972895731307806868),(1330,71939646596753318401589398),(1331,9445804950009323200717),(1333,562997787881807901),(1334,1153052362061488304),(1335,495452589698629654),(1336,69521647351997886754103337),(1337,562996688168656916),(1341,74961370777936232245657720),(1342,15503990967),(1343,60480052568102),(1345,9076694401758298259591),(1346,56630419439654),(1347,55531042119757),(1348,495452588557656105),(1351,418863904819781661),(1352,17614035657403322253988199937570127876),(1353,1153045214162182304),(1354,9076870067985174544455),(1355,563003285440143392),(1356,990910679573217413),(1358,463918595072901142),(1359,6789226072425796648999),(1360,1153060609606852796),(1361,968375085693042824),(1362,1035945576267300947),(1363,56630687973398),(1364,9150256165631946301522),(1365,68725852823612),(1373,62870636617056572025143429),(1374,60480052453414),(1375,563009332753956893),(1379,1139536064413335652),(1380,53332018831392),(1383,56631627538470),(1384,139104194666711),(1385,1035947775090065607),(1386,9335065929974743187604),(1387,562996688168853533),(1388,15504023687),(1389,15101255751),(1390,138550679412790),(1391,1153056757289156770),(1392,126452226637885),(1393,138553900974141),(1394,127008962691278),(1396,140752991912098),(1397,3099179116718851145732),(1403,6789226075725002719382),(1406,136904567431383),(1408,454893802491289620),(1410,123314344747336099095494722),(1412,34087612162065),(1413,121502545199136),(1414,1044962122244161712),(1417,1135011021490184339),(1418,2150190453584585897409895756611588),(1419,140754468913342),(1422,495452590436704297),(1423,1008923424519667808),(1424,495452590638030889),(1425,55531511930965),(1426,47832917008403),(1428,53332421550148),(1429,140754468659390),(1433,855771900198133895),(1434,463924642386993193),(1435,138551150084251),(1437,391843407506776071),(1438,139103322153120),(1439,463924643528065103),(1440,1010196854899879905402200621122),(1441,8389484636),(1442,16980386005),(1443,68725651243067),(1444,137454927143102),(1445,1117010915222388856),(1446,122406174444905658178486278),(1447,37480722203628425615786028),(1448,391858250309730311),(1449,90712461066248),(1450,454896551404675113),(1451,2287643990610569142309),(1452,20771337597365468786936038550950920238),(1453,16980558062),(1454,2072807),(1455,56629546967087),(1456,1139528367697477686),(1457,16980304062),(1458,30239858483222),(1459,118211594469526),(1460,11953940565910712549380),(1461,1134975281522974741),(1462,68725651152941),(1464,8389361723),(1465,56631425687559),(1466,127008694264018),(1467,59380540940324),(1469,140754468659383),(1470,105007051849766),(1472,59380540940356),(1473,55531578957860),(1474,37480722217145821701881905),(1475,12349530278),(1476,68725584339004),(1477,463901001544704022),(1478,122407539720160235898421252),(1483,9335119979764321132676),(1484,22542538678277),(1487,563003285440069692),(1488,1153060606586691772),(1489,135255903682683),(1490,16980582607),(1491,76170591758970140204089492),(1492,139103322153105),(1497,16980345020),(1498,55531914207237),(1499,269902968788186869195566759980),(1500,56631157809239),(1501,1153049061915754605),(1502,68727664844845),(1503,68725651497020),(1504,1108013067185963174),(1505,1819512527466668073),(1507,981902380337037398),(1509,3910993502292410744876),(1510,140754200207543),(1511,135255903985854),(1512,495452588020785190),(1513,68726255476821),(1515,56631627382820),(1516,463926292258414633),(1517,8412688192243149996164),(1518,9445872507300858953901),(1519,62871780490838325389951121),(1521,110016861721360227189096492),(1522,77380587633858430155210914),(1523,9445840982105078423718),(1525,9445840982105078423750),(1528,118209849516210),(1529,68723168157732),(1532,24741763350557),(1534,10773389486384832880644),(1535,51133398310982),(1538,9297978721614351212598),(1540,68722698330144),(1545,936844940499099788),(1547,6493974569610130817159),(1550,53331616104480),(1552,4058770141607484596265),(1553,68726255534157),(1555,1139534415481462938),(1556,56631627604047),(1557,463924644199129120),(1560,56628540227631),(1562,17614360195764021198591595850531774470),(1563,215511728767022),(1565,7674638256168252850309),(1566,32988368994321),(1568,131407076188294),(1569,131407277514886),(1570,140754200223927),(1571,9335065929974743072916),(1572,436899197472735261),(1573,55531042029576),(1577,92365486620705),(1580,136904768684216),(1581,118759605018759),(1582,60480052568151),(1583,972878685320413319),(1586,990912328840544404),(1592,83722024154955344087973954),(1595,56631157776469),(1601,37480722203628425615786021),(1602,16980582590),(1603,55531914567716),(1606,436899747497435168),(1607,563003285842878496),(1608,68725651120160),(1610,9224480049372071608498),(1612,68725986992195),(1614,2150190453584401461496005454520324),(1615,1761493),(1619,17181425839),(1624,53330475188253),(1626,563017029805056045),(1627,1139536614907412668),(1628,139104060448981),(1629,54432000286740),(1632,46732801359901),(1635,46732935602205),(1636,17181565118),(1640,15101264080),(1646,34088417493021),(1650,828755250236260497),(1651,972894631594926228),(1654,123709488152759),(1655,68723637919776),(1662,563000534983090213),(1667,563000534513369133),(1668,567041827846159105529970335794),(1672,138003206561927),(1673,81917307691037),(1674,118761685926023),(1680,123709823844560),(1683,68726725247029),(1685,68723033915428),(1686,15504023718),(1691,1153049061916008624),(1692,9076766459352336187558),(1697,68723637747741),(1698,1013406682913554568),(1699,32040076422541273222185026),(1701,140754468659263),(1702,47832447107091),(1704,17181425775),(1707,1130538760830238870),(1709,16712007864),(1714,14315123789751604518916),(1718,8264965586775809491040),(1719,123155436830816),(1720,13429788187545255379012),(1722,68727664771117),(1723,243207025671061508),(1724,16980385975),(1725,1022438075987951764),(1728,119311306784854),(1729,136903760986196),(1730,252559716987521837668862312452),(1733,262463237744553761983627837444),(1738,8412679160296561352741),(1742,16980582638),(1743,1008926177124515936),(1749,454892702778335252),(1751,14161494171),(1752,972895727750643847),(1753,2028404386586195586886435954900998),(1758,119687567288493311217205314),(1759,562996686692458525),(1764,68726725247027),(1771,47833319546887),(1773,88255274414892394825711620),(1774,8389484597),(1775,972878685320405128),(1776,463904850171043881),(1779,463901001410486280),(1780,7969952807728964501637),(1782,463922444504588329),(1783,29139474292756),(1787,454892702174257172),(1788,1008906931979452512),(1789,56631157776435),(1790,123709488251063),(1791,7969961814929762943112),(1795,12819243040),(1796,463926292795285545),(1798,14497276102),(1802,67627347927127),(1805,463926292661051433),(1806,3173137230899041058820),(1809,17181917367),(1812,26391030702085),(1813,1153060609606910013),(1817,495452589698506793),(1819,55531042127892),(1821,68723436593188),(1822,34088820334630),(1825,55528357437448),(1826,454917444138770437),(1827,463926292795170823),(1829,454917444944371744),(1834,68726724976693),(1836,16912310325),(1839,8389492795),(1840,12818284576),(1841,34088887230481),(1843,982950687764386498554651525143),(1847,15101296785),(1853,29140078370836),(1855,1152978134153748521),(1861,15504023750),(1869,382836208453361669),(1871,563000536124137532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752600 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x233c15281630f29 0x230c401818b06a2 0x5040a387e5032a 0x54448d87cd19ca) (w 0x5cc1f883591066 0x20b413888510396 0x75448d415181ee 0x754169892682c7)) (q (w 0xd6417e82f70356 0x28406189468317 0x1cc3f28c5b09e6 0xd6434281ab0436) (w 0x16dc4678799005e 0x181c2b9826c8437 0x28406180d10d96 0x208c04b8c5b09e6))) (q (q (w 0x34601786850326 0x1cc6f38687118d 0x21fc33380d10fca 0xd6410d873505ea) (w 0x3cc076879902a2 0x3460c585b7119e 0x316c10dcd4509e5 0xabc3f28823012e)) (q (w 0x1e6407680d1054a 0x54401786850316 0x1e9c2eb804681a3 0x34442881cb02e6) (w 0x1f92068c15106b2 0x61c0c483871666 0x246c09783ab074a 0x34407987991006)))) (q (q (q (w 0x5ce1f888330396 0x72c1f88833025d 0xacc47a822a825f 0x9c60c488028317) (w 0x62c3f282778756 0x20cc068882d01fa 0xb043fc887f07e2 0x72c0b982f905a2)) (q (w 0x264c0a0418b825e 0x3440b9812f0316 0x246a097c3f11066 0x36453941738026) (w 0xecc44388cf1006 0xe24243825906fa 0x224c41688c9070e 0xb8446382d110a2))) (q (q (w 0xc2c160830d03ba 0x3f445987cd004e 0x1ea4444886705fa 0x5cc3cc82f90582) (w 0xb4c0a8812f10fe 0x58c0b9879905f2 0xb4c11140278d52 0x5040368823042e)) (q (w 0x316c03b821a82c7 0x79c0b18799012e 0x64c4b68ae5118e 0xa9415783870fca) (w 0x54434283ab074e 0x4bc42880d1005e 0x28ec1024173804e 0x62e04b83f500d6))))) (q (q (q (q (w 0x21c04881d10b4d 0x2bc05a842d088a 0xa9409283a48123 0x2840c585890122) (w 0x1dc401818d1186 0x3440a88013012e 0x2460c38027025e 0x7740f38d2d118d)) (q (w 0x61c097885102c6 0x2443cc40af804e 0x2460b982ff015e 0x5cc04882710fc9) (w 0x2be15782768123 0x1e643c28a9f02c5 0x1f94167882d00ee 0x9c048887f015e))) (q (q (w 0x496068812f10a2 0x58e20d848104d9 0xe1c0d5871b0b4d 0xf6404383a5042a) (w 0x122c05a80b1054a 0x58c1fa806b03ba 0x5e4042829280d7 0x230c0c6851f0756)) (q (w 0x3543cc809700d6 0x22cc05181250282 0x21fc00d80af0fca 0x4bc42880270122) (w 0x64c401815101a2 0x4bc42880af0fca 0x6cc470402781a2 0x1ae11d8e3b1caa)))) (q (q (q (w 0x1fdc2b285510265 0x21e42888530732 0x3252048c53d05bd 0x18ac36e40af8cf2) (w 0x7442d440b19316 0x19745e740d18bfe 0x4be52785a8824b 0x634425808710bd)) (q (w 0x18da043c8530fee 0x149404341338ea6 0x33420a8c55910be 0x1ba466441638902) (w 0x6241d3838702e7 0x214403a87f70732 0x58e0b187db193e 0x13b40b185590401))) (q (q (w 0x5e61a98c3c82c7 0x130c03a81510fed 0x40a0a8c16310a6 0x327c4284163877e) (w 0x654344415182a2 0x54442e84eb0dce 0x1c9c66e89328317 0x1246428387031a)) (q (w 0x54442e818b10a6 0x5460a8885d09de 0x1bac34585d50a51 0x80633885b28317) (w 0xca20a8c1510fed 0x151c3fb42058cee 0x248a10dc151109e 0x15da111c6e30cf6)))))) (q (q (q (q (q (w 0x9c6242823b89ce 0x139c437882b09f5 0x9c613885ab0cf6 0x9de4aa8515177d) (w 0x86c42986e904e1 0x3c305885c8527 0x19c43738151109e 0x2144007885d0567)) (q (w 0x213c10d88530526 0x299c27d421b82a2 0x172430b88b10dd2 0x213c00788510ae2) (w 0xa4e417885d02a2 0x213c28e8c530ac9 0xa4c42f885302a2 0x86e10d88570e1a))) (q (q (w 0x6a170c4570179 0x544427885f0dbe 0xd465d186b48653 0xd441bec5f10df1) (w 0xca44bd82990dbe 0x19fc2c486170b82 0x544427885f0a3a 0xa4c42943298e1a)) (q (w 0x1772149c5c90652 0xca633a84e50e2a 0xd461e084770805 0xcea1ecc0e11039) (w 0xcee0708cc10cae 0x2aac131856f176d 0xdac6938a0109fe 0x14742c6884b10b2)))) (q (q (q (w 0xfc60a8884f10be 0x216449683991555 0x26021fac85f1096 0x12cc24a83e90052) (w 0x11dc1a880430812 0x147420783c10ade 0x212c42f83f107ea 0xa4c42b84c30436)) (q (w 0x10e3868151109e 0xe744b389af0615 0x1ae406a814106d6 0x32ec1e3806d009e) (w 0x101c08886550c9a 0x6342da85af0206 0x217c28e8569030e 0x117c22d84730e1a))) (q (q (w 0x86c0a8884f0086 0x214a021c29310ae 0xa4c42b804304e2 0x10e02188530dd2) (w 0x214210dc1510d1a 0x217402488530566 0x54402180cd0436 0x12653584668087)) (q (w 0x2bf450b88510666 0x1fdc2788151109e 0x20bc2128328819b 0x1fdc1b882d88437) (w 0x10c2868151109e 0x169c0ea83ba84e3 0xefc3348db10be2 0x280c48c81950d7a))))) (q (q (q (q (w 0x35427383790216 0x143440a89b104e2 0x3c42887f70086 0x54442780cd10ba) (w 0x61c27380fa84e3 0x232c3718387074e 0x544427800f10a2 0xace01d81828527)) (q (w 0x14fc29b829309f5 0x2174138885f0086 0x4ac3394293819a 0x25e407d87c10cda) (w 0x2b44371810b08d2 0xd641b484e7023e 0x14fc29b84fb0526 0x3c428827110be))) (q (q (w 0x213c3fb80cd10ba 0x2442066c04302a2 0x243a029c9c500a6 0xdac3ab82c31a0e) (w 0x1d2c3dd85f681f7 0x13fc2b78d27037e 0xdac2c6871d0c9e 0x341a08fc75701c6)) (q (w 0x1c7408f812b8ca2 0x107c021411f86d6 0x9c606686ab02a2 0x2a842fd86db0f29) (w 0x6342b484710dc2 0x10c28688150fee 0x217c34f80cd10a6 0x9c423388510cf6)))) (q (q (q (w 0x2072066c151109e 0x213c138c0e106d2 0x143406687f702a2 0x38c02240438086) (w 0x102422a8c4a808b 0x26c419986ec819b 0x21c007885d09e2 0x119c295800b0986)) (q (w 0x21e3fb8151109e 0xe64149c52b1405 0x205441b861b10be 0x164c04388510fee) (w 0x544427804310aa 0x21e29b84da8087 0x1b220a8c53f12dd 0x95a16ccaa1172e))) (q (q (w 0xe620d8039013a 0xbfc02c863b0ec1 0xb4c0e48a28813b 0xcc425a82f705fa) (w 0x133c3bc43298016 0x21a1a8c3c50a06 0x22cc19489470142 0x2b1c0d1833106a2)) (q (w 0x19943ee40a18d86 0x1b8c050853d0d96 0x1e5437186b28143 0x68a050c0a1003a) (w 0x200a194cb450d86 0x311c06a83518a12 0xefc1e286d11166 0x1d741c481a686f3))))))) (q (q (q (q (q (q (w 0xd4465c88b303a6 0xb341bc8b810be2 0xbfc02c85851862 0xbb405082c30682) (w 0x2f1a1bcc3291192 0xb7465c84491152 0x1c05d821c8733 0x12741cc40078586)) (q (w 0x22cc2768c4715aa 0xb0c1a880d51202 0x8761bc83290142 0x110c1838499154d) (w 0xac21a8c2ff00b2 0x2bac158c7670312 0xe9c1d28b2503e6 0x17b41f28351026e))) (q (q (w 0x7ce17f80591862 0x14c0f887010a75 0x7cc16e8007052e 0x26444dd84b90376) (w 0xb0c1a082ff00b2 0xde600586ab0d22 0xd641b489f3128d 0xbb410e800b06f2)) (q (w 0x28610580a10652 0xadc3658ba10d45 0x3824436421d8a7a 0x23fc00585290aea) (w 0x251a15bc0a10086 0xd64194c8a90b86 0x191c228858a86f3 0xabc3f1848b1826)))) (q (q (q (w 0xe9c1d28187054a 0x10c3ea882506b2 0xe21ccc6ef0016 0x1f8c0cb818517ba) (w 0x27cc2e18b0908fe 0xdec37785b90732 0x382416e8297003a 0xadc050804305da)) (q (w 0x22a42e140398016 0x4fc528437b8016 0x1f8c0cb878d0916 0x1bbc41283611612) (w 0xa5c00e803906f6 0x10c1768e0905ba 0xe600582b70142 0x1a4401c84f706c1))) (q (q (w 0xbb402186ab0016 0x27201cc2b70142 0x36c1ad8b8312d2 0x17bc022886500c2) (w 0x3654385834116aa 0xf1446480430586 0xecc02a8c4a808b 0x27a431d87010426)) (q (w 0xd740b6898710b6 0xbfc02c836d02ce 0x11f20b3c0df01b2 0x1bc20480cd150e) (w 0x5b61e287910e02 0x5a41648b5710b5 0x5b44c38bc3018a 0xbfc02c82ab055e))))) (q (q (q (q (w 0x30a06cc0df01b2 0xe9439483871992 0x1142ac86ef01b2 0xbb446481670d56) (w 0x11615b80a10086 0x2761c583890139 0x84c06640d9847e 0x6bc06c8b8501bf)) (q (w 0x124c7228c870b2e 0x38dc2598653092a 0x22cc1e28803008a 0xbfc02c80391192) (w 0x28402182ed0d56 0x1f9201cc01d056e 0x872022c2af1752 0x13b43778b3d05e6))) (q (q (w 0x10c01c8075008a 0xe9201cc2b70142 0x38cc16e404586f2 0x191c325860f0b92) (w 0x247c3f186ef0916 0x163435582a5055e 0x28600580750072 0x1b8c06cc3e51cfd)) (q (w 0xb720b3c29705ba 0xe9418b83590652 0x28600580a102ce 0x11600582970089) (w 0x32dc55086210b85 0xe940b3c3590dde 0x2c01c80a10086 0x183c37186d882db)))) (q (q (q (w 0x5b410ec3870c12 0x11602282dd07ca 0xe4c45485c31269 0x5b600580750d3e) (w 0xbfc02c82c30e11 0xa5e04b84b4847f 0xb742f6823f1085 0x2c941d0858d02da)) (q (w 0x2840218045073e 0x5b2022c6e30072 0x59c1d3416d8dc6 0x5b416e83e5043a) (w 0xe40508043008a 0x210450740458016 0x21ca050c6030d82 0x272c0d181678cf6))) (q (q (w 0x180c36088410142 0x5b650f86b88143 0x2582065c0cb0085 0x8761af8b710956) (w 0x2dc451682b909fd 0x1444c0423f86d6 0xade20484030052 0x21f215cc51d13f9)) (q (w 0xe2c11f42f3980a 0x8fe1618d07138a 0x67614e819d1021 0xca643e800f10fd) (w 0x282a1aec00f1185 0xba1bcc7a303aa 0x1bbc041437b8d0a 0x9c193887e8107)))))) (q (q (q (q (q (w 0xf1441b88028727 0x20c4628b451166 0xc9c1ca88248733 0xebc0618399059e) (w 0x20b401c887f0cfa 0x25b2061c0830dde 0x8d402143958326 0x72e0e58042846b)) (q (w 0xbe217bc66d05ed 0x13621ccc0ed05a6 0x4540a3805f05ee 0xb6637082d885ef) (w 0x1fbc407837103d5 0xbec16c80210326 0x24cc19880130cca 0x16c0a1867b05ee))) (q (q (w 0x2844a1405b822a 0x28601086e11766 0xbc48c866d00b5 0xb660ca8db080b7) (w 0xbc16c805b11b1 0x2d415e873080b7 0x11c43f780970306 0x45400e85690eda)) (q (w 0x4fc32d851d005e 0x22fc27388d9027a 0xcfa16cc02f09c6 0x28428e82d90786) (w 0x139c46c84e3117e 0x119a02dc02f00b6 0x1ec02140a19042 0x5b60b6899080f7)))) (q (q (q (w 0xb663fd8b55100d 0x1f3c17bcb550f85 0x8c61188042867f 0xf7c1f28e8b11a5) (w 0xece0d988d1073f 0x83c109809d1389 0x1bcc1e0c77b16d2 0x6cc1d984cd01fe)) (q (w 0x235417f80590362 0xf0e16188171676 0x126437983b30781 0x2fcc0d881b30786) (w 0x1640078b3b102e 0xece16188d505fe 0x27121e0c4a90b21 0x381c53643c3895e))) (q (q (w 0x6cc29843c78daa 0x12a42f7887a87e3 0xfd640983c50e16 0x14c19cc0310671) (w 0xf5c426440f9222 0x1fbc00787e2883f 0x3c3e6442d8fca 0x111651a87b08887)) (q (w 0x17620a8c6ef02a1 0x1d45b044498d3e 0x741db445190fe 0x1156555859e876f) (w 0x28f45318d130049 0x116e00e83b709c6 0x1eac27786710315 0x116c3e68075113a))))) (q (q (q (q (w 0x7420e84290846 0x1d4456418b8f96 0x62c3ba88490f9a 0x741dd87cb076e) (w 0xe9c17184b08317 0x1ee4062859d1ae2 0x2b2460e8783169e 0xb0c1a083c51652)) (q (w 0x116e33d88ae85c7 0x1f2c0c587650819 0x74211841d0852 0x103623386908317) (w 0xc52211c67d08c1 0x19ec35343158cc2 0x11a6278857a88c3 0x2652055c3270155))) (q (q (w 0x19ec43744718dd2 0x119633b846488fb 0x254a00bc0170c31 0x1a9405844818bc2) (w 0x121e2f08bb68163 0x254224ec36b0685 0x6c454844a99552 0x12be0028e1c8363)) (q (w 0x54e17f815315ed 0x10a19ac3350085 0xaec02144b58bb6 0x7160e280428577) (w 0x10a0e1c1c30085 0x173402144cf8bae 0x136e2e8804289b3 0x10a15fc2bf0085)))) (q (q (q (w 0x88402142b5856a 0x20604080428443 0x10a03fc07f0085 0x724021407980f2) (w 0xcae19580428393 0x10a0fac1f50085 0x7e402141f783ee 0x7f60fe804283f3)) (q (w 0x10a0e3c1c70085 0x89c02141cd839a 0x87e10f8042844f 0x10a0fdc1fb0085) (w 0x8b402143318662 0x8ae1158042845b 0x10a119c2330085 0x82c1014043845e))) (q (q (w 0x81e10582068407 0x75a0ecc20b03b1 0x82c0ed41d78416 0x82e105833683b7) (w 0x1ab2117c1cb0b49 0x75a19bc5f10356 0x75e2d085a504e6 0x1f32139c4cf0b49)) (q (w 0x1abc13544eb959e 0x2b3c64e8b1505ca 0x1f3c2fa8a430f9a 0x2ed44ba8b771c76) (w 0x62c3da83ad0366 0xdac0c5426b8b0a 0x2b3c0ee8b8689f7 0x9ac521832b0f9a)))))))) (q (q (q (q (q (q (q (w 0x1bec1b2875c84d7 0x6e419c80bb0a4a 0xd964dd89910376 0x138c4aa837f1289) (w 0x196445287cd0d2e 0x308c3da83ad154e 0x2baa281c18b0b0a 0x30450085298a4a)) (q (w 0xeb41b285028a63 0x14c406a81b90f6a 0xb344c889bb0376 0x62c25385850586) (w 0xd9423c87fc86cb 0x1f4c13587cf09f6 0x1524423426b8b0a 0xeec35583b704d6))) (q (q (w 0x9ae0c58429083a 0xd9627f89b505d5 0x133c13983370b41 0x9ce0c583bd076e) (w 0xef413586110fa1 0x9ac3e843378772 0x9ae13987c30ab2 0x1f0c13584db066d)) (q (w 0x1f42135c55904e6 0x1ba40f986810e26 0x22425c834101aa 0x129c1db87b50586) (w 0x1e72044c18b06ee 0xcac1bb80c7021e 0x1bd43e680890f9e 0x13b4012818b06e6)))) (q (q (q (w 0x1f0c00e826b0fa6 0x1d543e6408984e6 0x2d4429487d284d7 0x195c16384ed0066) (w 0xe3443d88d705d6 0x129c0c581b3133a 0x349c4da849c84e7 0xd940d585a70be2)) (q (w 0xdac1dd82730f86 0x62c1de83b7003a 0x80a044c26b0112 0xc9c112426b8532) (w 0x1e3c4234225859e 0xeec20e8429097a 0xedc04480f7003a 0x8ba044c18b0d56))) (q (q (w 0x31c415b4273899e 0x6d4060837101ca 0x2f4c4f389e9173e 0x21e428e83c510b6) (w 0x743b284428183 0x3162044c0890f92 0x356a072c335096a 0x22b415bc4b5066a)) (q (w 0x75c19943358112 0x2c8c3e18a530baa 0x1f343e987c90a3a 0x62c27484f109de) (w 0x22445683bd076e 0xdac17b4337866a 0xcbc19987cf03ae 0x22b41de83b70316))))) (q (q (q (q (w 0x22b462c83350112 0x13aa0ebc3370112 0x75c2ea87c30eaa 0x20bc3e8833503ce) (w 0xb6a17bc089115a 0x14743e942db8ce2 0x1f343e78b23108a 0x21243e4875505ee)) (q (w 0x741dd83b70316 0x22b40eb85d50f86 0xf7401242f78112 0xdac19f8bcd0f92) (w 0x1f0c19a82f70316 0x22b437281d70baa 0x136c5e040258112 0x2aac096408983fa))) (q (q (w 0x1594096c56908ae 0x1a0c1958d388317 0xbde0fd802483af 0x136a19ac2bf0799) (w 0x198c2df85c70406 0x95a19bc7130c2e 0x6fa19fc2bb056a 0x1bfc08287410006)) (q (w 0x1cfc1ad83670e06 0xc2c0f682e705d2 0xe1618309034e 0xc344e2805513ed) (w 0x7c00c802480ab 0x25c10340198046 0x8e0898024803f 0x2a72082cddf0292)))) (q (q (q (w 0xc40df41ed87ca 0xb1471d82e705d3 0xd963a1875906c6 0x48e0fd81230631) (w 0x44e08981090049 0xdce08681070049 0x22021c6c1fd03ad 0x119401243ad846e)) (q (w 0x23621dbc66d093e 0x35c29743ad875a 0x230c4c8881701ba 0x20141b488d5193e) (w 0x32121d6c3ad0586 0xee641788d30eee 0x183c32a8b7d1691 0xef60f38a89166a))) (q (q (w 0x13521e6c1091239 0x142440242b38566 0x10761eb877487bb 0x1e8a1eec0d507b9) (w 0x37a4082442981e6 0x9441db8898820b 0xbe2102c20501ee 0xcc43e282d30396)) (q (w 0x8160518204876f 0x110e11a894f0461 0xb5418c81f504ad 0x8d20facaf712e6) (w 0xb5c17b42d58576 0x22d217bc941127a 0x382444082371c36 0x119641788d3056e)))))) (q (q (q (q (q (w 0x236c45a84c71645 0x11944188133046e 0x4cc70488808267 0x4ce15b882f11a6) (w 0x297a11bc4ef05b5 0x13bc15b8685075a 0xeb41dc88da88cb 0x8de15b8685046e)) (q (w 0x79c21e88170d39 0x1e7c39d84670586 0x20bc46988d5112e 0xccc52943ad8922) (w 0x8dc45a83ad0667 0x8de09988d1056e 0x26c440243ad8e8e 0x22d423383ad0773))) (q (q (w 0x13bc2328204875b 0x8dc440832f075a 0x1fe2099c13311a2 0x89406442058396) (w 0x502064c13311b2 0x1f9c07e83310102 0x61c0c48b65054e 0xdc4112c3a7074a)) (q (w 0x324440838b100a 0x4cc46c82df11b6 0x173c40240c98986 0x8de06a80f7116a) (w 0x892197c2ff0e8d 0x201419788810716 0x32611b80c906b2 0x2c9461883c30e11)))) (q (q (q (w 0xb0c2f58053074a 0x136c11940538716 0x35b40fa422583fa 0x8cc0e381cd03f6) (w 0x29fc46884cf046a 0x1f9c040822511a6 0xa94141827f0552 0x5020e6c32b1062)) (q (w 0xb5c1ee802500fe 0xc644a081fb0582 0xe940c38387021e 0xdac19581cd13c6) (w 0x168c05883d0839b 0x16c446940b18b4a 0x25b405885830b12 0x3c45a80730fce))) (q (q (w 0x23444d3813311b2 0xe1c10c89e3030e 0xb7c46d836b074a 0x9fe09988d90986) (w 0x9fc55e85c911a5 0xa3408789d111a2 0x73415383a5050a 0xdac02988810cfa)) (q (w 0x236c46a88970192 0x4cc46c84c305be 0x7361b189608193 0x23e41b2845f186d) (w 0x32446a8abd159e 0x236426182df11b6 0x224469427f8266 0x19f433582cf04fe))))) (q (q (q (q (w 0x9fc10288d08113 0x7ec4698b1f159e 0x19f4044831f03fa 0x4cc46c800f116a) (w 0x20c419581f504b2 0x185c0fe8a648113 0x3f449e41fb89b6 0x7745428088840b)) (q (w 0x7ec46983e5040a 0x234a044c32b01fa 0x7b60ee81fd03da 0x1dac3ac834516e1) (w 0x18544dc87bd04b2 0x183c24b845f139e 0xf945378aa71206 0x241c03f83cc840b))) (q (q (w 0x185c11281fb12ba 0x7b410288d309b6 0x235441888970112 0x4cc46c82df11b6) (w 0xcac33e80c90986 0x127c6968bda8113 0xdfc21841ed804a 0x1c1420384050f02)) (q (w 0x7b446985ed07ca 0x1fc09f80250172 0x225c021806d00f6 0x22d416183dd06d6) (w 0x10f401881ab001e 0x224440833117e6 0x236426182df11b6 0xd040f941ed8266)))) (q (q (q (w 0x136c46888d30972 0x10f401881ed099e 0xcc41b582c317e6 0x236c044888111aa) (w 0x236400784c305be 0x1e2411e41ed8266 0x101c20288bd0b2a 0xf940d5822b00da)) (q (w 0x7ee1cc802483e7 0x81603d807f044e 0x350c113c30106a1 0x35bc0a081870e72) (w 0x17d4102822b0392 0x2f5c5bb82370792 0x2b3c61181f317e6 0x136c46888d30b0a))) (q (q (w 0x220446a8897099e 0x130c16f88db0112 0x7b409988d9001e 0x4c459b80d283e7) (w 0xedc16988610386 0x2c7c0128bf3093e 0x8b403d807f0356 0x22d40f681f30466)) (q (w 0x236416f88db001e 0x22444084c30266 0x1fc10f81fa81a7 0x2b3c469413180f6) (w 0x7b626784db11a2 0x2344567871111a5 0x20c40e187310396 0x2fcc11b81dd0492))))))) (q (q (q (q (q (q (w 0x130c16f88db0356 0x7ce11a813311b2 0xab40fdc9e51009 0x287425c81011b66) (w 0x4c43f3836b0586 0x235444b81f30102 0xb7c46d81dd1a9a 0x4c609988d90986)) (q (w 0x8fc12f81691009 0x287425c81011b66 0xcc41b582c3087a 0x7746a681ed0262) (w 0x225c044888101a6 0x236416f88db11aa 0x236a044c4c30266 0x4cc46c82df03f6))) (q (q (w 0x34e15287e70986 0x4c6318863f0da9 0x22604482bf01a5 0x5c2069c2a11009) (w 0x26404b866b040e 0x25b40c180b115ca 0x1f9c33e810f0326 0x130c16f88db01a6)) (q (w 0x2c609988d90112 0x10ec2d381631a8d 0x289c35c85830be2 0x3f455585350242) (w 0x234c1f28aa711f2 0x235444b80b10b92 0x130c16f88db06d6 0x2c609988d90cfa)))) (q (q (q (w 0x97c7148a8f15d5 0xb1c21d84810556 0x34ac35684ff1c76 0xe5c05881ab16a2) (w 0x236c1b580c90b1a 0x22d426188d905be 0x34e09980890416 0xb1c1e485f51b15)) (q (w 0x21ec1f88b511c76 0x235444b81b3133a 0xb7c46d836b0192 0x486261813311b2) (w 0x96415589730635 0x38ec160843b0902 0x19f41b58d2b09fe 0x6ac1cb80b082c7))) (q (q (w 0x32441881630163 0x22446883b31102 0x4cc46c82df11b6 0x2c435641638986) (w 0x34c1d9888102c6 0x236c044812111a2 0x130c09988d905be 0xfac1f640b1916a)) (q (w 0x1e0c3bf88d308b2 0x17c421d87b90c52 0x1ae447d81ab11a2 0x34ac40b899d144e) (w 0x195c3278653092e 0x22446a88970162 0x236416f88db06d6 0x236400784c30266))))) (q (q (q (q (w 0x4438f40b18266 0x2e640cc801181d6 0x77444080d39a9a 0x22444b8d2d0036) (w 0x4cc46c80b1001e 0x34e0f380d28243 0xc9c0518df9071d 0x234c06988810cfa)) (q (w 0x35404488970242 0x2c409988d9001e 0x35345cc89c281a7 0x1d1c0f38b2117b2) (w 0x22406488971c8e 0x48606988d10162 0x144c1878e430189 0x1c6439086f30202))) (q (q (w 0x2a52075cd4d01d6 0x2c942668387024a 0x794008849901fe 0x4633c80eb03ba) (w 0x166c075c5830a15 0x2e64019802903ba 0x443a34029836a 0x234c33c86170052)) (q (w 0x3c06988d10242 0x22446a88970162 0x221a008c13311b2 0x2ef41c48029976a) (w 0x194c24c830d0616 0x235444b86570c9e 0x236426182df11b6 0x2ed438040338266)))) (q (q (q (w 0xc341878655018a 0x2ef40ee81991a9a 0x225c33186950b8e 0xb7c46d808911aa) (w 0x19e409988d90986 0x2ef401440b18c2e 0xc3c48686550592 0x1c441c38b250616)) (q (w 0xcc26683df0162 0x236c04488d5112e 0x4cc46c84c305be 0x1c407540298e8e) (w 0x185c33c8bb50792 0x77403882168067 0xc22019c1b50066 0x8540d7809d051e))) (q (q (w 0x2f0c0628e3c8163 0x1cc04a40d38556 0x235406982190162 0x1bdc38b86fb0e02) (w 0xdbc4434095912e 0x5841a340b186be 0x2f0c0c8869916e2 0x2c41d383a5055e)) (q (w 0x184c04a8307060a 0x1bcc38087c70e6e 0x3fc08080330e0a 0x235444b88d30052) (w 0xb7c46d80890192 0x1d1c09988d90986 0xa63a380891c12 0xf3c1f081030991)))))) (q (q (q (q (q (w 0x1a5c0c8852d0f0e 0x1adc35e83ab0c9e 0x1cc0e08bfd06de 0x1d040698ddb042a) (w 0x1c0437d87810e6e 0x235444b87050de6 0x236c6a6800f0332 0x4cc46c84c305be)) (q (w 0x7745a985a48067 0x25669685890b92 0x234c0f389b70065 0x22420283bf012a) (w 0xa4468839f0e8e 0x79c69688d2812b 0x1c401980eb83ba 0x1d1c01488d1012a))) (q (q (w 0x10ec24040298112 0x127451681cd0366 0xa41b582eb1cf6 0x236c06480890022) (w 0x130c09988d905be 0xa603c8c168023 0xce2fa81b90b31 0x1b1c3ca84410db5)) (q (w 0x1c634f86010892 0x236c16f88310c35 0x29fc3a78df680f3 0x225c4688a71133a) (w 0x2261b488d311aa 0x1c3419d85391169 0x265440282590112 0xe1c4698de11102)))) (q (q (q (w 0x1b4c59587130c1e 0x22634f82df1062 0x37bc0d9833b11a1 0x367c2c388b501c2) (w 0x201416f85430112 0x248a03cc8db00f2 0x19ec2a188310cde 0x20141e288368113)) (q (w 0xb7c04488b511a2 0xcec402409591b6 0xb7c04488b5012a 0x2514641408991b6) (w 0x2562c28a3717ae 0x17412b81c30469 0x7e431c405d83ee 0x79c5e840c989b6))) (q (q (w 0x2ae05581de81c3 0x11f4690882b0159 0x22441ec40ad89ce 0x11fc2de41039022) (w 0x133c0e585a88243 0x19ec68a84b68267 0x15c4533833c82c3 0x2dac46041638b92)) (q (w 0x646460870b02d3 0x27220ccc5c914cd 0x6be30b8b0d04de 0xf7c30780fd06a9) (w 0x79c73f80e1061e 0x17602e822c83bf 0xcdc2e3806516cd 0x198c30b89090cf2))))) (q (q (q (q (w 0x181432340658e26 0xfbc00c81e5890a 0x26400f406580ca 0x71c2ff8628803f) (w 0x1ec03f802483db 0x48c621831483e7 0xe5c49e8bf10822 0x424076838e83ef)) (q (w 0x7ee195841681db 0x14743cb811f1189 0x444614205801e 0x85e3af8328840f) (w 0x204210fc387034d 0x147407d422b8842 0x310426940fb8f2e 0x1b5c36c86651a22))) (q (q (w 0x7430d422d8cf6 0xafc0408234846f 0x220c3ef84cf0396 0x9be5948094847f) (w 0x2d8c1c38e2b074d 0xcac08b81f50c06 0x9fe370869f003a 0xa0e21083610ff6)) (q (w 0x223408f87971105 0x14740c5411f85e6 0xa0c115828d86d6 0x1114228422b800a) (w 0x32c4034283846e 0x1db441c8331047e 0xd641b8851d0662 0x8428e8565025a)))) (q (q (q (w 0x32e002822b0506 0x1fea115c839047d 0x8fe370818d16f6 0x1f9419580810d1d) (w 0x1a1411f84f308a2 0x1eda141c18f030e 0x2e7c49581bf0e8a 0x1e5c28e887509fe)) (q (w 0x964408836b1216 0xcac00e811703ea 0x6fc1028266837f 0x1d7c115411f823e) (w 0xa0c08f80210662 0x3c065818f031a 0x2e00582828197 0x142e982e3100d))) (q (q (w 0x133c120411f8d56 0x331c08f81bf8dc2 0x2b241e2826e823f 0x47c11b88c7118a) (w 0x3c00286ab037e 0x331c1468810823f 0xa6c4044205800a 0x2f43b1838b0752)) (q (w 0x4b41b88839000a 0x15945b88b4308ae 0x147454b8c910ad2 0x47c10283310042) (w 0xa05ec0cb000a 0xb0c46e8c311a96 0x47e6a581a68007 0x1b8409383591322))))))))) (q (q (q (q (q (q (q (q (w 0x146c04a8808840b 0x279a04ac3c50d56 0xf145948095023e 0x1b840c680050006) (w 0x8142e9800f040a 0x2f40c68361001e 0x8dc1b040038196 0xe05e818d0006)) (q (w 0x396400780fb1021 0xc05e818d0196 0xbf41df856a812b 0x32e26781cb0bce) (w 0x1fa408fc0811545 0x4ca065c3310196 0x12cc40385f1077e 0x147406580d50572))) (q (q (w 0x2312065c3311072 0x32c01382059032 0x25419880210a3a 0x61c0c7818d0006) (w 0x62001c00f017a 0x18ac5a4409580e2 0x34433181670e62 0x2f6267822f0266)) (q (w 0x32e11f827f10f9 0x2822068c4f911d1 0x1e0c29983890a8a 0xb0c1a080d112aa) (w 0xd6c4b48b8081a3 0x24941d383a907f6 0x123458b860f070e 0x392c16680d10ad2)))) (q (q (q (w 0x6fc45b85851856 0x1aac33d888f1176 0x29241618c310dc2 0xc45c82370196) (w 0x7140fb82348197 0x199c16b802503e6 0xe9c1c3895f0246 0xcac08b81f506d6)) (q (w 0x7d415d8a491052 0x48e414832b022e 0x154c0318c2912a9 0x97c12684550712) (w 0xb0c618836b19de 0x292421e8bf30062 0x223c45d812310fa 0x33c0c540639172))) (q (q (w 0x47a091c88f053a 0x63c0c687e31296 0x18c1988123030e 0x18e00180cb1182) (w 0x392c11e8bff1919 0x6fc3b8819f0b0a 0x22cc4478a4907ca 0x230452481228197)) (q (w 0x22e403180cb023f 0x1b8404440038006 0x2e34134406391b6 0x2261c480c50aa6) (w 0x2fcc1b5825f074e 0x48e1dc80628197 0x2344099c86b1009 0x280c1df80bc8317))))) (q (q (q (q (w 0x20c440283710a56 0xcc411b80210316 0x22d400788c30246 0x35e413340038006) (w 0x37fa091c329017b 0x26c413a418b8656 0x6fe1988026833f 0x19b40c38e610639)) (q (w 0xcac08b8dfd0316 0x69400c418b89ce 0x22341d784e708fa 0x7cc0c541a58cf6) (w 0x21a085c67b0216 0x5a40c5c923075e 0x264433d801d0dd2 0x42e001810b034a))) (q (q (w 0x42c0b4c0c304cd 0x1b3a085c003001e 0x1ba42a18603010e 0x95c1a78c26834b) (w 0x5440d2861f0032 0x6964658ad10a86 0x7408583591122 0x3c08583a30006)) (q (w 0xfe20fbc3110217 0x33b4090866d1506 0x1ba4273832b1bfa 0x19ec001810b0d56) (w 0x139c10f822c8457 0x7dc4c8800f0dd2 0x42c001836b0456 0x2232085c10b033e)))) (q (q (q (w 0x620cfc01d0c36 0x7de37481731316 0x74115c61b0041 0x2064403422f8216) (w 0x111c13983a706e2 0xed469081870a1a 0x58400c8669090a 0xcc41168121070e)) (q (w 0x42c37484e708fa 0x48611786ab0006 0x10fc00c847f1a6d 0x58637484cf0396) (w 0x2314133886b04e9 0x3c19881bf0186 0xe60418038845f 0xc0858121045d))) (q (q (w 0x19ec374818a8217 0x33c73188008243 0x1f8c1c381211182 0x1ba42738931045a) (w 0x62e08580031052 0x7ee37481fb10f9 0x62431a88bd0c59 0x228406b80cb02d6)) (q (w 0xdac5f989910062 0x230444788bb0d0a 0x1822065c8b3008a 0x502117c3871aa2) (w 0x1f8c0408d45052e 0xe9c1d28189054a 0x3f40678331032a 0x32c450822f026e)))))) (q (q (q (q (q (w 0x1a140fd80451182 0x62c45983e50dd2 0xe001810b1172 0x134a022c60f1691) (w 0x150c04340cb8cca 0x734240849c8217 0x97c2ae8d06826f 0x7362f98d268317)) (q (w 0xb0c0ff818b0485 0x62e21e8bf30062 0x1c3a0fdc1c305a9 0x2ac67641ff830e) (w 0x2afa055c01d0cf6 0x8fe34288a10b6e 0x4be50183bf025d 0x110a120c18d1891))) (q (q (w 0x116a034c23100d2 0x1e2c44042318cd2 0x188c1f78230849b 0x97e1958b868463) (w 0xf04501426f83fa 0x7cc0a4427393fe 0x9d6191870c8293 0x9fe4468cc71021)) (q (w 0x9fc4d886df1009 0x9d469681fd09b6 0xf1c00c42838006 0x1a7c2a186e10da6) (w 0x19e4440888d0016 0x2e00184db0c2e 0x75e0fe890703ad 0x2c663848d1021)))) (q (q (q (w 0xc26d861703ae 0x27bc1798a028017 0x9ca146c6ab1102 0x377407d88d1078a) (w 0xdac1618bf3087a 0x3ec0eb828c81f7 0x185c141800b06d6 0x2e261800309b6)) (q (w 0x185c33c8b5b04cd 0x136c36f42738006 0x7cc19f82248507 0x299444d81090722) (w 0x136c0fe89070656 0x74141828d0c2e 0x426139836b0006 0xa0c084800f01f5))) (q (q (w 0x2c001827306ba 0x3ee24280188017 0x1c4c33181af0c46 0x2f9a084c8b10dd2) (w 0x136c30b867903fa 0xe408e42258dd2 0xb0c00e8109001e 0x424007822510fe)) (q (w 0x7400184db0016 0x52c08381f28017 0x47641c8882820f 0x23f2112c2cf0719) (w 0x168c2d285f1077e 0x62139c5890396 0x150c37080710da6 0x95c16882f880e3))))) (q (q (q (q (w 0x4d40e580c9008e 0xa0e26d801d0b12 0xcc41128881023a 0x19e430b80710042) (w 0x476001800b003a 0x2faa112c4d904e5 0x1c401042738cf2 0xa3e33c8617051b)) (q (w 0x19e406486630e79 0xbf41ac812c852f 0x183432481390aca 0x7ec02e808100fe) (w 0xa5c19f82570386 0xcc40888231145e 0x147426d82ff00b2 0x7414786790c2e))) (q (q (w 0x176001811d0016 0x162409a80c91251 0xc33c800b0c2e 0x7e4119411d803a) (w 0x4ca09cc4db056a 0x185c03888db0662 0x2c08e88d10cf2 0x17602e801d0006)) (q (w 0x4760fe83971135 0x2c00e824504cd 0x812099c00300ba 0x1474112800f12c6) (w 0x4cc001805d0016 0x25202ec05d040e 0xa0a04ac6e9075e 0x19e469681610442)))) (q (q (q (w 0x3c11f41339162 0x1ba424286410be2 0x99c09983b10032 0x136c4588109012a) (w 0xc33c801d0c2e 0x1c62005c05d0016 0xc4073840f02ee 0x6e404ac00700bb)) (q (w 0x185c0eb41338316 0x123408f416189b6 0xc00588b50c2e 0x75e13780028387) (w 0x158c5f981330879 0x16ac5ae88c10267 0x22cc45a88bb0006 0x2c0eb887d0386))) (q (q (w 0x9cc19f89dc8387 0x185c33c8a2f15d2 0x75e37488b109b6 0x91400e80030386) (w 0x22d408f801d0006 0x7400181d70016 0xf7c6ab86d68017 0x24e473f838701fa)) (q (w 0xef20e1c67b1bc2 0x135c26a866507be 0x36c10841f98cf6 0x7e607e81f883fb) (w 0x1c720e9c1d31129 0x112102c3630d32 0x79c1878913070e 0x8464d7872e808b))))))) (q (q (q (q (q (q (w 0x1994352898f0031 0x1160fc80448443 0x39fc02283df0195 0x139c05540458cf6) (w 0x32e714883e8157 0x18616180610515 0x399a0fcc0970049 0x2941334225860e)) (q (w 0x1ec45b18450814b 0x2d8c4084231803a 0x18a139c8030467 0xe1c13983690aae) (w 0x8c4010428b88ce 0x1bca118c3870516 0x2f2c3d982850a0e 0x87448581ad1256))) (q (q (w 0x280425684ff0f2e 0x28b407180db000a 0xd2071c36b0a3a 0x66c0714035850e) (w 0x38e118800b001e 0x38e07183b90461 0x3cc046832506f1 0x19b425183bb0032)) (q (w 0x25c22d8e0d0942 0xe540c981830076 0x3ce088876d0fbe 0x109c5e5836f0edd) (w 0x221407988830b0a 0x130c0cd8387003a 0x1ad41be888281e7 0x185c38886950182)))) (q (q (q (w 0x130c0cd838701e6 0x14740058b711932 0x85c11880e30ebe 0x38e071874701c6) (w 0x2a22079c1170641 0x10041fe856708be 0x7f41ce84b1160a 0x1a7425781d3092a)) (q (w 0x8540d6875d0ec6 0x24e40f3804d09a2 0xe2417f80591bce 0x45e1618e9b0716) (w 0x9fa10bcb6311d9 0x2c08b8217103e 0x130c07182ff070e 0xd0406d88868463))) (q (q (w 0xbfc02c8b0113a2 0x8213fc2c31d36 0xe1c118828796c6 0xa2e21c84808463) (w 0x1e5c4858b9f102e 0x3592147c36b0586 0xdbc67e429782ee 0x79c10a802b052e)) (q (w 0x2f8c5cf429d9bce 0xb842b442a98a3a 0xe74156ca970aca 0x5dc3b187b30552) (w 0xe2c1c482ff00b2 0xad6355851d13a6 0x63434a87111011 0xa7415a8c911aea))))) (q (q (q (q (w 0x1aac28e89d3070e 0xe241c58231051e 0x30214ec00b01c6 0x164355851d13a6) (w 0xa3c14e82b985fe 0x38c1c4838b0462 0x276414b42318016 0xa761c583890eb2)) (q (w 0xeac160c18d1005 0xac08b829d04c2 0x23246f381e7042a 0x2c1c38467014a) (w 0xad208bc23101c6 0xe241c5828f0572 0x9841608c9084c3 0x45c28e8231001e))) (q (q (w 0xc3208bc00b01c6 0x230a118c2cb0176 0x98623388db16c6 0x1c443078b1d11a5) (w 0xa7634a864d0dba 0x1ae435b85270901 0x8540158296856b 0x234447d80eb0432)) (q (w 0x23540bb87b30016 0xf1435880cc8573 0xeac35c82770a56 0xe2c1c482ff00b2) (w 0x21e446a81770e6e 0x98433d829d0572 0x38c0058387022e 0x334107823084ef)))) (q (q (q (w 0xf1445184950962 0xa7415c88d5013a 0x45c1c382610cf6 0x27613b80e30016) (w 0x2554249814f0a01 0xdc404e85550a2a 0xe2417f805904ee 0x3143d287330716)) (q (w 0xa7415c887911aa 0x45c13088c30cf6 0x276071800b070e 0xb47228e2913a9) (w 0x2c14e82b9013a 0x230c33d838704c2 0xb6007811701c6 0x234413180eb0429))) (q (q (w 0x19ec14e8bbd0d6e 0xdbc005800f1186 0x38c08b802d04c2 0x19946fe402d870e) (w 0x19ec46586d7111a 0xb41c3809d8dd2 0x33405e887e819b 0x1ae205ec02d001e)) (q (w 0x21c2066c3ab14b2 0x1eec2fb86b50a1a 0xac17a81c10e96 0xa1410a82190356) (w 0xd641b5835f1796 0x3c0cd800b019a 0x10bc34a8667017a 0x1b5c3528019090a)))))) (q (q (q (q (q (w 0xe1c0b986e90cf6 0x29fc57140e3805a 0x3341af8bcb050a 0x1214355800f0336) (w 0x183c30b801901c6 0x1b5c36c86950d4a 0xb40b986e90cf6 0x332071c0bd070e)) (q (w 0x388c24286950b6e 0x1ba4007838703ee 0x38c43f867d005a 0x8205ec00f017a) (w 0x8ea071c8ed0386 0x10bc24086b50a1a 0x2c8457140eb890a 0x38c24280cd01d6))) (q (q (w 0x185c34a86a50032 0x232c36c86d70c1e 0x2c0b986e90cf6 0xa5c21e826681d7) (w 0x2314015869d0106 0x2c8410a80510caa 0x379c0f38e7f0b62 0x1b64307861704f2)) (q (w 0xe241c580eb1192 0xbfc02c86e9070e 0xb400780bd0016 0x1ba433d8ade8057) (w 0xac12c847080a3 0x99a05ec01d005a 0x8540418263047e 0x9e459081e7118a)))) (q (q (q (w 0xca436c8ae90c1e 0xac12c8051017a 0xe1c016800f0dd2 0x9ca015c00b003a) (w 0x1d7a016c3a9031a 0xb6016888100c6 0x1461b583711075 0x3c01583a5005a)) (q (w 0x69c6d58724805b 0x3c01082c3138a 0xac5b180638016 0x1340548210817b) (w 0x14740658de703ce 0x3ae06088068153 0x1a5435a85f10df2 0x2a457186170e22))) (q (q (w 0x14744e980cb049e 0x1aac17f80590cf6 0xe9405e837106d6 0x2014016802b0016) (w 0xac1d280bd06e2 0x7f4443402d805a 0xbfc02c89c5040a 0x2f6355851d13a6)) (q (w 0x1b8409383f503c5 0xac00583a506b2 0x53e1cb888c822f 0x1cc40a781170f7d) (w 0xe9208bc02d003a 0xac08b805180a2 0x23741fa861a822f 0x1234389860f01c2))))) (q (q (q (q (w 0x1b8434f800b003a 0x2b6413541c1824e 0x202407581fd9a5a 0xbfc02c867b0152) (w 0x14744e9836b031a 0xe941ac81c100c6 0x93c015800b0752 0x18c28e89d30196)) (q (w 0xe941ac802d0382 0xb608b802b0016 0x18e03c86e111b5 0x2c01583a50996) (w 0xd6c13f402d805a 0x230c16083a880f3 0xb6007802b005a 0x200c370801d02cd))) (q (q (w 0xdbc1b3836d0042 0x964007802b074a 0xb0c40b402d805a 0xd640d2814e8153) (w 0xac00e809d074a 0xb40078169005a 0x82028c02b00a2 0x22c40b188e500f2)) (q (w 0x77c47688f30c2e 0xe941ac81a50dd2 0x74015800b00a2 0xed41104079805a) (w 0x2b84374871309ce 0x61c37481df00f2 0xb402883a50752 0x99a028c02b0016)))) (q (q (q (w 0x3c1d280c30b6e 0xae015802d00a2 0x119c133851710fd 0x27c4240402d803a) (w 0xa2c5cf40519b92 0x1e61b582051216 0x276210800f04e5 0x3c031842104e5)) (q (w 0xf8c20240cb8016 0x38ec21d84870426 0xaac72f8b71043a 0x3ae1b58b89000a) (w 0xad40e9864d0bbd 0xaac15380eb0eba 0x3ae1b58875000a 0x234a08bc527026d))) (q (q (w 0xa9c2c6807901d6 0xe5c06540798556 0x3c0cd824d00f2 0xa1c03cc00b0056) (w 0x49c3b487fa8197 0x32c1c38397111a 0xab2065c00b00c6 0x1d8c3d982a90742)) (q (w 0x326428e8b710dfe 0x1e4065874702c7 0xac00582a70556 0x1e62c6800f0336) (w 0x220a065c363168d 0x275a0b3c8851c36 0x21ec32a82c50796 0x2720b4c1b3133a)))))))) (q (q (q (q (q (q (w 0x8ac0058167072e 0x1e4005801d00c6 0x58c3cb80c0830f 0x3c0cd8c990383) (w 0xbaa0e9c2ab054e 0x29c40d988d70956 0x3ca0efc8d106d6 0x22040ef83970cf6)) (q (w 0xac005818703a6 0x10843d8407980f2 0x3c1338803003a 0x224c15382ab0382) (w 0x66c03c83291186 0x1e6015800b001e 0x331c6f083870465 0x3ce66388090016))) (q (q (w 0x49c038861f0f29 0x3cc01080718cf6 0x87c58040f3803a 0x3c0e188dd042e) (w 0x308447341878016 0x7062f085e311be 0x1b84476825d11c9 0x2c01581c1030e)) (q (w 0x3ce00e80f30456 0x329a0c3c00f1201 0x1e544018cb1070e 0x740938359030e) (w 0xc0a0c3c6e1001e 0x185472287bd113e 0x23145ec8b210b0a 0x232413381e7030e)))) (q (q (q (w 0xaac03180f3118e 0xbfc02c802b054e 0x3ce007800b00f2 0x81405e8281051d) (w 0x2f628e8b6d1d36 0x16415380c102c5 0x2db435589d305fe 0xac05ec0bd0a3a)) (q (w 0xb2402840c18016 0xad2028c6510cae 0xe1c1c4839b053a 0x1420b1c2ab0cf6) (w 0xc2422e82c90a2a 0x1640b180e10eb6 0xa6c0f388d505fe 0x2f4c3c141878556))) (q (q (w 0x34c0c3887917b2 0x235446988c303ce 0xac00780f30182 0x2c03c82ff00b2) (w 0x10840a7827280f3 0x1e413a888d0036 0xfd43f440c1801e 0x6430086470912)) (q (w 0x2c37085430da6 0x34e30b802b054a 0x1e4069814f0139 0x304005802b055e) (w 0x185c33c801d051a 0x1b841fa409d80f2 0x274133802d118a 0x3c03c800b0182))))) (q (q (q (q (w 0x62016c00b00c6 0x7f42b88a13006a 0xa9400585c90b12 0x1e430b86790056) (w 0x123201ac02d05fe 0xe6c0d340638c2e 0x8404ecb551602 0xac01a806311ca)) (q (w 0x2c016800f00f2 0x2b1c04e8244806b 0xd4052826703fa 0x1e42d5802b003a) (w 0x2c01682ff001e 0xac0e9800a805b 0xac00580bd005a 0x1bc1ff4035805a))) (q (q (w 0x36c3fa84050426 0x18c08b8a2c80c7 0x6c1ef836b10ea 0x225c2c685c91d16) (w 0x6e15582a711aa 0x18e01a84c70059 0x216c5e980df16b1 0x18c43c82a7078a)) (q (w 0xac00d806391a2 0x1e446a8897005a 0x1fb200dc00b006a 0x2fcc1b5809d02c6) (w 0x230c01582a7005a 0x6c440800b001e 0x1a94388406f806a 0x7f437c85fd0032)))) (q (q (q (w 0x18c04ec6170ae2 0x2354461801b00de 0x3c0168035112e 0x6e03c802b0016) (w 0xb644689651105 0x40a01ac70d0159 0x6c01a850d0216 0xd40f188e4806b)) (q (w 0x8201ac01b0dd2 0xb401a801d0f62 0x2392016c01b0cf6 0x185c0848ad10b92) (w 0xb600d801d005a 0xb4462808304cd 0x67a016c01b001e 0x23b201ac58d02ce))) (q (q (w 0x5a41ac81a51c36 0x11bc5dd4063854e 0x122c037c58d146e 0x18c3d888ed0fe2) (w 0xa9400e8685006a 0xac00582af0dd2 0x2232016c01b005a 0x185c56889091bfa)) (q (w 0x48c00d86e9005a 0x74090402d8036 0x1ba4071801b006b 0x18e005801b005a) (w 0x172447281910041 0x18c30b810915a2 0x18e00d800b003a 0x3c031803904cd)))))) (q (q (w 0x192016c02d0036 0x91c37486171162 0xac07588088073 0x66c01689b10016) (w 0x24c43ef4063801e 0x18c03cc0ab00cb 0x6c005802b055e 0xb41ea807880c7)) (w 0x6c015800b055e 0x29f4032406380c6 0x6c015800b055e 0x6380c6)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,126458065264680),(2,67),(3,262474117966281354402810994707),(4,1182075622925584638699248678375628351238979588),(5,14228070440),(6,2251609940427082846475225064292398),(7,8120885333),(8,15033172055),(11,7674683292164526555269),(12,14631420108),(13,123159530381397),(14,163),(15,1035919733248090153),(16,16912449588),(17,100615448576132),(18,9798992004),(19,1031441974760751156),(20,6493974569610130808872),(21,116556353413168),(22,116556555034709),(23,14362280022),(25,563005485335617581),(26,16980386007),(27,138555176222816),(28,8523409190179686449325),(29,15436669071),(33,8560081975006121230376),(34,9445705861463215104041),(35,8560320698774942154901),(36,47834460495901),(40,309515236361419180225025392684),(41,32039744250527063038402607),(42,17613711158656704455845517227779571716),(44,1491011),(45,74960337458485693562667060),(46,2150143408538362581576282502504466),(48,262463237633904821090702827526),(49,968390476238069814),(51,896320790189949063),(52,574473698805677192465142054952),(53,13429792686745225437225),(55,5192910946315222443212853058641961),(56,1139536614235848756),(58,139102516093015),(61,9195020328),(63,9195003944),(64,9731907624),(67,139103322218702),(68,144296838723718670210980248715467390337028),(72,9335047914476721348704),(73,262471701295256264959789809668),(74,17614339957920259071875325692083404821),(78,69823915659921074145361961),(79,3911124121526621863942),(80,53332153114692),(81,125906363392052),(83,74357719601440902302318798),(84,562980193548214313),(87,1126026915805282482),(88,2535563663694314077750581084176388),(89,62871669742819887916654734),(95,118780872923779590154469442),(97,139103322161238),(98,1819512527802261548),(99,1013428675763691668),(100,1108012517094187048),(101,68725651234869),(102,77379554426986886636994608),(103,116556621840445),(104,11327819766300380904584653948329034969981800267782),(108,1152978135294599209),(112,495452588020785193),(114,16711876648),(116,563005485268770898),(117,309517050156044542277616803881),(118,1107986675685023796),(120,117107988783156),(123,14295408692),(124,117107988668468),(125,123709689569486),(130,7969952807730508202120),(131,7969822190145027342376),(132,1044962122244219042),(137,12282159236),(140,2751774737),(141,127008090284179),(142,1040432681274720296),(143,138552692973652),(146,15973769406),(147,16980418748),(148,1010191112391524742975638306882),(149,563017579560869933),(150,37782510959200007927332896),(151,70126146885093315647807548),(152,1126035162410762417),(153,2535563674575974763994379394129960),(154,127008962355252),(155,37782621554074615445553172),(156,1040432680737505320),(164,7969822190144960217128),(168,139103322087612),(169,828762948696899734),(170,68725986951197),(175,16711983329),(176,127008022913064),(178,25389656068923176257732614),(181,418865005472260125),(182,534854480019374285745644036149),(183,123709353992325),(184,100617260679318),(185,15101190334),(187,1751958533391704108),(188,123617277219021112790482961),(192,96218006110353),(194,102266460979345),(197,20771337617174625109500434897116135452),(204,9445804949459567386829),(206,138552692973661),(208,140754468913215),(209,1139547059529613432),(212,16711983320),(215,77380513765823391620268194),(216,2150150837085366486082543937691666),(222,120960709206068),(223,1031441968183803944),(226,95118829854760),(227,125905692565544),(228,90718635196456),(229,125905154768936),(230,563005484933161013),(231,95118829854772),(232,125905692565556),(234,125905155432500),(235,127008693829672),(236,1026915284114505769),(237,1026911433608568873),(240,16711901399),(242,9445804946159421489325),(244,614083548195143307569361199157),(245,53330340814865),(246,127008962355240),(247,262460819745340580137078677510),(248,17614340000019892293831591029203386408),(249,9799016488),(250,6789226072425796649000),(251,135255031382206),(252,80274080784516),(253,8560118007649551155240),(254,1040457420823248937),(255,12685025441),(256,139104932823202),(257,819750800901324841),(259,15034138720),(260,1035927981531652230),(261,1116994424627699753),(269,136904298946775),(273,1139534415548571810),(274,982950687764422531200430972951),(275,262474421378372920821372215300),(276,53330475032593),(278,1153047962941317310),(279,9445196884334363533367),(282,8560118009300698333224),(283,16980303924),(284,2039991),(286,31133566502751391032377410),(287,64685353331886394819919957),(288,53332421566493),(289,232759024621528839717965176836),(290,139103724388404),(292,138001058529332),(296,117110270623796),(297,1121517267924459682),(298,17614238573116594006839822205619388460),(299,102266259734690),(302,3911173669917072728105),(303,12282282024),(306,972894630654926900),(307,138552828133500),(308,17614360195764928077464281604348329988),(310,62871669612198455084646532),(311,15503646760),(312,50583239565341),(316,1035945576267456614),(321,74357461333502623306121256),(329,562996687229386781),(330,490925348289355796),(335,986376289391894672),(336,68722228437009),(337,10134519862),(344,119685464129957286631448605),(345,8486475169636157751446),(347,2039848),(349,11879686184),(351,11879456808),(359,12282388532),(360,12550823988),(361,12013690932),(364,8412534985732642906140),(365,16711876660),(366,1139537163924217958),(372,10773348923201055662101),(374,1139536064412590180),(375,103916265316404),(376,101715899752500),(378,846777896962129972),(379,828762946817523752),(380,828760198978109492),(381,846774597487591476),(382,846777896022474804),(395,463918594536169513),(403,12416639028),(404,963886880704634934),(405,12416639016),(406,136349576364152),(408,12415565864),(409,16711983156),(410,7563885725885284810792),(412,3099219652964123844614),(415,102266460979240),(416,55528894382125),(417,563009331076177940),(418,6241755206),(425,1842040974185308206),(441,1237124),(445,16711860310),(447,534854477731978009061391564837),(448,16912982069),(450,1842030525804879918),(455,9076626847211917049908),(457,1031441968183820340),(458,113812205387921),(460,101166076813364),(465,117653516034101),(472,1135034664748851407),(474,1153045214162165920),(487,11953940565911115702276),(493,125358017388676),(499,136904834859108),(502,11953940565911384195142),(505,7969952775289411379241),(507,9187437884154241785897),(508,126457663250566),(518,68177841971287),(519,25389729855899471700000789),(520,16779165879),(521,6510329873),(522,123705862881296),(523,17181376695),(524,15053020595190753755202),(526,1031442526463107124),(527,567041827846015002991177736252),(529,17181663415),(532,1031425481684066356),(533,68725986803741),(534,1117010369560313872),(537,563017027187785773),(542,68723168157716),(545,574473698252265853157117050920),(552,1139528365683712054),(557,14430126278),(560,126458535805143),(563,8322211925),(564,136905708281908),(566,9445746396066469290144),(570,53332421566486),(576,4021840609816753848364),(579,32946918338680239438708780),(582,16980492503),(583,68725986992145),(594,68723436609568),(596,9150256165631946276916),(604,32040260853936719080628262),(608,2150158270771006118242927549612052),(610,17614299425299583302709274226899599426),(615,15638241320),(616,7181492262),(620,128108608659496),(621,15638257704),(623,609138438975003871658649239729),(624,139104731496610),(634,562984041973194793),(635,32040260853933970167242781),(638,74357719596926305678991495),(639,563000534983155748),(644,29140413816852),(647,114358941220999),(652,2535563671855190644012429787316228),(657,77682302390743850795761800),(678,140754200305847),(688,15101255878),(689,37782510923150869070675997),(694,127008694264015),(695,53332018872397),(700,8412737733488519839876),(707,16980287693),(711,1139511871667339316),(726,10804756496),(733,454910295635566633),(737,1139534415615606868),(738,1071984270166769830),(741,1035883995092918293),(754,7181492294),(756,14831853585),(758,56630687752199),(764,2150098844208105591414070947512326),(772,4058747614811174461495),(778,201218077605934),(786,436900846203306001),(790,3800421136335905292304),(798,77682080885699778205286536),(801,77380329325391604616241244),(841,563005484933226556),(845,9150616485489852481588),(846,17614360195764021198591594200123359236),(848,29139809837073),(857,2097327),(861,972885833756622981),(863,2150175605558518093897895155974188),(870,16980082861),(876,17181819070),(879,8560320643241886785589),(893,1787965337157812228),(894,15100682333),(898,1842008532686258180),(901,454910295165706260),(902,16980418780),(904,16779108542),(905,17181917415),(913,3350805),(916,139102986190900),(917,563003284902903825),(918,15101264017),(920,12819202210),(924,10805313564),(926,16779108527),(930,3252517),(932,140754200223796),(934,2072759),(936,819701865049923605),(941,463909248687333417),(942,1783483730447679532),(943,1499188),(945,1842030525603495980),(949,14499618272979467206722),(950,6510313489),(952,53332153065504),(953,563005484597682205),(954,118211795779636),(955,860244157368016937),(958,3252549),(959,3318085),(961,14942340130748496445506),(962,828760199582089268),(963,14610298737421724516418),(964,563009333156831302),(969,67625804152854),(970,1139514621251829812),(973,105016045436981),(976,7895877568617414844469),(980,1022418281489924148),(982,66498890031600237200572468),(983,74659729681894428019818548),(984,139100503162932),(991,16979959860),(1004,1130524467044843668),(1008,959367887646392372),(1014,2287666511357753499685),(1017,959351393092788276),(1023,1153060607526371541),(1030,7969961814928219332660),(1035,562979093835259945),(1037,1139538264174731440),(1039,16980435134),(1047,2040039),(1052,6788964824610383765556),(1054,56631627210784),(1062,567041827846159126976353247292),(1072,959370087072161844),(1073,1044961022799355956),(1078,116556286443604),(1083,138542156521492),(1085,454900949786730537),(1096,16911933493),(1102,1117012568181407864),(1104,136353804877852),(1107,29140279623709),(1112,15503991003),(1118,56630687965263),(1144,1002763471934474052089535889474),(1148,56631157776466),(1149,13429792702690895503404),(1153,56631157776406),(1154,8412688192238989238404),(1156,17181819091),(1157,563009333559468085),(1160,34088551882774),(1162,9150404781666843664404),(1163,118761685926038),(1168,7969822190144825884758),(1169,1153060609338343586),(1176,15101255825),(1179,262470492037476332793527459884),(1183,140754468700333),(1184,101167352135830),(1188,932333093527847048),(1194,262470492037476332793191841836),(1197,1076416940488450089),(1203,101708449873960),(1206,932349587208978577),(1208,9150598490336890814584),(1214,1139531666702352538),(1219,14905446623357140467741),(1220,139103322153148),(1224,32989040254996),(1226,140749770686626),(1228,1121512867863625780),(1230,454896551270432809),(1231,954842291477291049),(1232,1153060607929049304),(1234,60480052510807),(1245,32989040255012),(1248,9445746394417000456352),(1250,34088551882790),(1251,463926291520200745),(1252,75868876875959185482023074),(1253,9335169515514951745656),(1263,9224480040024209342598),(1264,138000387637410),(1268,55531511914578),(1269,114905475416096),(1280,68725651431484),(1281,563000536661000252),(1287,140751381299362),(1289,135255903920318),(1290,53331481591837),(1291,1121522216397897912),(1293,117661570228358),(1294,30240126844950),(1297,8560320698775009263749),(1301,1121520017039098063),(1302,563000534983155732),(1303,16510730427),(1308,2751758353),(1311,68725987065885),(1313,14430150839),(1314,30240126902292),(1319,130300517253180),(1320,936844940499099784),(1322,1153058410315186389),(1333,562997787881807901),(1341,74961370777936232245657720),(1353,1153045214162182304),(1356,990910679573217413),(1362,1035945576267300947),(1363,56630687973398),(1373,62870636617056572025143429),(1374,60480052453414),(1383,56631627538470),(1385,1035947775090065607),(1387,562996688168853533),(1388,15504023687),(1389,15101255751),(1390,138550679412790),(1391,1153056757289156770),(1394,127008962691278),(1396,140752991912098),(1397,3099179116718851145732),(1413,121502545199136),(1417,1135011021490184339),(1419,140754468913342),(1425,55531511930965),(1426,47832917008403),(1437,391843407506776071),(1439,463924643528065103),(1440,1010196854899879905402200621122),(1445,1117010915222388856),(1446,122406174444905658178486278),(1448,391858250309730311),(1450,454896551404675113),(1453,16980558062),(1454,2072807),(1455,56629546967087),(1457,16980304062),(1460,11953940565910712549380),(1465,56631425687559),(1466,127008694264018),(1476,68725584339004),(1477,463901001544704022),(1490,16980582607),(1491,76170591758970140204089492),(1497,16980345020),(1500,56631157809239),(1507,981902380337037398),(1517,8412688192243149996164),(1519,62871780490838325389951121),(1522,77380587633858430155210914),(1529,68723168157732),(1532,24741763350557),(1535,51133398310982),(1540,68722698330144),(1553,68726255534157),(1557,463924644199129120),(1560,56628540227631),(1562,17614360195764021198591595850531774470),(1565,7674638256168252850309),(1570,140754200223927),(1581,118759605018759),(1582,60480052568151),(1583,972878685320413319),(1586,990912328840544404),(1595,56631157776469),(1607,563003285842878496),(1608,68725651120160),(1614,2150190453584401461496005454520324),(1615,1761493),(1624,53330475188253),(1626,563017029805056045),(1636,17181565118),(1640,15101264080),(1646,34088417493021),(1651,972894631594926228),(1655,68723637919776),(1667,563000534513369133),(1668,567041827846159105529970335794),(1683,68726725247029),(1685,68723033915428),(1686,15504023718),(1723,243207025671061508),(1724,16980385975),(1725,1022438075987951764),(1728,119311306784854),(1729,136903760986196),(1730,252559716987521837668862312452),(1742,16980582638),(1751,14161494171),(1753,2028404386586195586886435954900998),(1758,119687567288493311217205314),(1759,562996686692458525),(1771,47833319546887),(1774,8389484597),(1776,463904850171043881),(1782,463922444504588329),(1789,56631157776435),(1796,463926292795285545),(1802,67627347927127),(1809,17181917367),(1812,26391030702085),(1834,68726724976693),(1836,16912310325),(1840,12818284576),(1847,15101296785),(1855,1152978134153748521),(1861,15504023750),(1871,563000536124137532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752600 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x24c427380450fd5 0xabc031800b0dd2 0x11600d802b0016 0x113429584150af9) (w 0x6424286470c86 0x278414c85c707de 0x1c4c01c86d90cc6 0x7402286171162)) (q (w 0xabc01686e9054a 0x6c33d802b0016 0x9a01cc06305fe 0x1bc46280eb064e) (w 0x3c46482a50d0a 0x10b4245802d0dd2 0xac00582af0d0a 0x9e00d803904f2))) (q (q (w 0xf8c0288c35013d 0x15f473f850d07d2 0x1ba4152806f03ce 0x232415582a7005a) (w 0x10b4245800f1126 0x2c01582af0d0a 0x6c013832904f2 0x1a1421681970072)) (q (w 0x6c015800b055e 0x17c411f40278072 0xa9401386170c8e 0x122c007802d0dd2) (w 0xabc3428039085a 0x6e00d802b0016 0x1d3400d88b5023e 0x3022013c01b10fa)))) (q (q (q (w 0xe1c070402b8556 0x47c2468b630c1e 0x22d4013801b0016 0x362016c01b1172) (w 0x2c01388b90dc2 0x47c00d802d1166 0x23ea016c01b116a 0x5dc38887b30d2a)) (q (w 0x2a40d987ed070e 0x2d744608bf306d6 0x9c016801b1176 0x154431240278016) (w 0x1d7411284750f06 0x1cac1af838b018a 0xac15781eb0452 0x91408f402b831e))) (q (q (w 0x6c45a801d004e 0x35e44604027805a 0x267a016c0270036 0x121428680cd1cde) (w 0xe5c34a81f70d72 0x1ba4016836b1c46 0x6c33e800b004e 0x1ae437e87e2805b)) (q (w 0x1a5440080cf0542 0x230400586e91c46 0x74013802d0f62 0xb600d887d0036) (w 0x22dc0b985c30e19 0x2c6f0825d070e 0x170a01cc01b1176 0xe43df8729141e))))) (q (q (q (q (w 0x6c46086e9003a 0xe438988b88073 0x1ba400d88c10d3e 0x39fa01cc02d004e) (w 0xb401386e915b6 0xf9445940458016 0x1ba400d8e7f008a 0x116016800b004e)) (q (w 0x1ba430b890916e9 0x6d4058821880a3 0xabc51c8073074a 0x6140f2854a80c7) (w 0x7403187e31cde 0xe1c355888f1176 0x22cc59286e90db2 0xe1c0fe88b700a2))) (q (q (w 0x22c436c8a2f15d2 0x11445c86790c2e 0x7401682ff0072 0x9c374800b0036) (w 0x22c40cc80188017 0x2fca00dc6170dd2 0x327c0054027881e 0x9e013843c805b)) (q (w 0x6201cc77f07d9 0x149409640458a72 0xfe2028c371147e 0x14201dc03b00ce) (w 0x25421e4051831a 0x2782031cbf300a2 0x185c38881250192 0x136c0844065803a)))) (q (q (q (w 0x1c8c3c04067803a 0x1ce07a802480df 0x126c27180f719cd 0x13e027840480f3) (w 0x1434041c01d0401 0x27e2618d80812b 0x126c1b48a7b1229 0x27c54c84bb01aa)) (q (w 0x147c45f880f0936 0x25404fc50d101e 0x29664f88be812b 0x674286801d04a5) (w 0x21f204ac095013e 0x13a40d4409f8472 0x28ac10d80fa8157 0x2b627286e70aee))) (q (q (w 0x2c60568c9f1169 0x20142958083006d 0x143405880ad0a1a 0x741114037812a) (w 0x23dc29580a48107 0xdc46c880f0106 0x22e201bc50d012a 0x95a041c8ed0a3a)) (q (w 0x744f04095803a 0x2b600e8794814b 0x2f92058c01d15bd 0x7439440bd803a) (w 0x32600e858e8183 0x1382066c01d0e61 0x7449140cf803a 0x36600e899481a7)))))) (q (q (q (q (q (w 0x61206dc01d1391 0x743d640df803a 0x38e00e8a0e81c3 0x6ba075c01d067d) (w 0x740fa40f3803a 0x3ee00e81d681eb 0x7ca00ec01d00e1 0x9c445f407181de)) (q (w 0xde4078c9f006e 0xea074c0e911c5 0xed45694103872a 0x1bc40ca85610afe) (w 0x4260f084e9105e 0x22e446e85cb0e15 0x3940d48c9f105e 0x1ddc116410b89d2))) (q (q (w 0x13a407286e5105e 0x1d44385410b8216 0x13a407281a91106 0x311464f810b013e) (w 0x60a01bc0370dca 0x24a00fc313003e 0x9b2049c1b90376 0x3bc03940e58136)) (q (w 0x22741a5897c80e7 0x24fc32f8cc9012a 0x1a7c5d980cf017a 0x2f637086b30b0e) (w 0x55447b40cf8bd2 0x2da077c47b019e 0x2cc366410b811e 0x38c241809b0167)))) (q (q (q (w 0x1b842c380bd1396 0x3bc3f78193057e 0xdc4668049117e 0x47e0468334822f) (w 0x22c0e28a4f04f5 0x2640ad80948243 0xe540c1817f113a 0x120c5ef41238326)) (q (w 0x5ec4f58c3a824b 0x18cc55d8042825b 0x198405886dd0c5e 0x60404a820906ae) (w 0x22743528711025a 0x4840668123024a 0x2040c98013023e 0x10e15f88f70a4a))) (q (q (w 0x5f4042814d02e9 0xcd2014c0970052 0x56404a889d011e 0x60c0bf809902ae) (w 0x39840408193072a 0x10c1968029004a 0x23dc1c08525057e 0x3bc3f78193022e)) (q (w 0x12445f8369031a 0x2f2014c037119a 0x28fc47b40439616 0xaf405940438086) (w 0x64c07184830136 0x33c05e87ef1396 0x20645f86e10b0e 0xe2c2b488170d7d))))) (q (q (q (q (w 0x23bc4558cdd094a 0x23dc29282c3031a 0x1242a785510102 0xa401b88cd1116) (w 0x233402488bf0086 0x8d2014c18d006e 0x105c20882bb0c5e 0xe5c18e866701ea)) (q (w 0x10e087832b0cfa 0xbdc07a807f038a 0x1042042c10f0656 0x29404684890a46) (w 0x60c04c80d90246 0x1f41cb810f0326 0x108c3198a128163 0xaf4045815d016e))) (q (q (w 0x5403e80b10496 0x43c0c9817f0cfa 0x76c13d4015872e 0x7c047860515ca) (w 0x5c404a80df113a 0xb5c0ab81591282 0x26404b8015004a 0x64c4b6818302fe)) (q (w 0x2041c081eb0fde 0x214024810f072e 0xdc46683690052 0x11b44b84015901e) (w 0x13b43748cd11382 0x5446c801f832a 0x119c535880e802b 0xdc4668015117e)))) (q (q (q (w 0x31c0388104802b 0xa6276832b032a 0x6b4243855118ed 0x13fc2b7890b1712) (w 0x126591836b0922 0x3674069861d0089 0x62038c5870ce2 0x2064e0846d1526)) (q (w 0x2a42fc8b4d0189 0x79c1b589c50716 0x23e2ad84c4810b 0x52042c08502c9) (w 0x1c44764099856e 0x54372882f1172 0xc2c23a893680e3 0x2ce48280248163))) (q (q (w 0xb0c0d98d2b00e1 0x8e452a888507ce 0x19c4372882f1172 0x62038c099002a) (w 0x1b942c387ff174a 0x2161b58084817b 0x3fc08080bd11ca 0x220c46f82c31716)) (q (w 0x8e401b802f000a 0x26403884ef0352 0x154411e40c7802a 0xfdc00a40cf8a9e) (w 0x34c05e888c81a7 0x13bc11c80c71c12 0x26400a8037005e 0x256c6ce40bd80e2))))))) (q (q (q (q (q (q (w 0x21413340c7802a 0x22ec1f28005018e 0x2645c5810101fe 0x2f404f80710586) (w 0x1c601b802f002a 0x20bc1f386df11b9 0x147424889e9002a 0x1c401b802f08ce)) (q (w 0x2640028048810b 0x1c4233851d010a 0x52024c037005e 0xdc024820702be) (w 0x2b5c17f836b05b2 0x264017849108ce 0x220a042c03700e2 0x21437881a90a9a))) (q (q (w 0x124103801509e2 0x2641b585bb006e 0xdc017807108ce 0xde16e88ec802b) (w 0x12640880751005 0x21fa038c02d118d 0xb44674085805a 0x2f601688c28133)) (q (w 0x2232063c02d1191 0xa541a140d388a2 0x2cfc28c40d986ea 0x6dc1a2864d0c9e) (w 0x26ec07f8d070866 0xf9416185ed148a 0x1bec15840ef86ea 0x2c9467783a502ca)))) (q (q (q (w 0x2fcc018869d044e 0xb0c2f68c31087a 0xdac00a800f000a 0x28041a2808e81ff) (w 0x3c1f28903154e 0x23c6fd4101802a 0xf9451682e7020b 0x13fa08bc015001e)) (q (w 0xf9419c8db3020a 0x45c05d8015001e 0x100a08fc0050202 0x48623b85211d3e) (w 0xb0c07787930865 0x150402240ef87ca 0xfb43c48128808b 0xf9400a800f0902))) (q (q (w 0xe2091c7630f02 0x1ac24387b9117a 0x32c72a834517fe 0xe61f28015001e) (w 0x1ae1538b5f0749 0x1f1c35c86151c29 0x48c3b1840b068a 0x327201cc3e50072)) (q (w 0x271c567899d0792 0xba44c840398072 0xb446240cb9376 0x4a620688c88247) (w 0x200a096c79b162d 0x14845a0414d805a 0x4ae0958cb4829f 0x233a06cc0d9026d))))) (q (q (q (q (w 0x1c4a061c2070186 0x7cc0a140f381e6 0x139c08881950236 0x4de01680148237) (w 0x15e20aac26f118d 0x13b400c80a702de 0x22c433c86170762 0x21fc4c880d50016)) (q (w 0x136c00a836b02aa 0x81c06186ab118e 0x10f406a811a814f 0x206c0ff85808237) (w 0x64043848502a2 0x26437089a10ada 0x136c27380850236 0x21e053801502c2))) (q (q (w 0x21e04380710029 0x21e04380bd0029 0x1ba4053c47f01e5 0x21c46384d915ca) (w 0x21e00a80bd026e 0x3ce04380fb0021 0xdfc6c28057009d 0x21da027c0070062)) (q (w 0x29c00d405781aa 0xa413c401b8dd2 0x21c26180f30022 0xa444240a7802a) (w 0x21c261801104f2 0x13a08dc01501e6 0x264425c80530682 0x46c16180571376)))) (q (q (q (w 0xb74473800511ba 0xdac008827909da 0x21c26180f3006e 0x3244004404f802a) (w 0x202428686990312 0x2e424f84bb02da 0x50c0f481f30fd6 0x3541eb819506e6)) (q (w 0x14c21e8d090062 0x29c44282c317e6 0x1a141b5804f0b1a 0x13b401b88e7000a) (w 0x130c00a80f304f2 0x212027c0870022 0x1fea043c01504de 0x130c06980a780a2))) (q (q (w 0x16ac0278087000a 0x192043c26f002a 0x19633c81ed019a 0x23c206ac133009d) (w 0x11d4049818d142a 0xc1c062838900ba 0xb9c25c81f1000e 0xd04002805305ca)) (q (w 0x2394448804f0586 0x1d472c806501aa 0x21c00a84a70b56 0x3ce1b4814c8127) (w 0x18e027800500c5 0x1746588387103d 0x26417282e7000e 0x13c161834100c6)))))) (q (q (q (q (q (w 0x16ac2538087018e 0x19409180f3002a 0xb9a003c0150126 0x90a02ec2e50672) (w 0xb0c17382e50062 0x54003800a80c7 0x1e0c0a781cc800f 0x3142a8854f0ec6)) (q (w 0xdac01380630712 0x14618818b0682 0x396406a85630586 0x9e253801500ea) (w 0x26ec1d5825b0195 0x36f420c8745070a 0x142af8477019e 0x153c2a882c31862))) (q (q (w 0x23c2c280d080cb 0x18b4201876d086e 0x17b4002855100ca 0x1961f282c31862) (w 0x104c24b800d0c59 0x30c403288f9134a 0x1472c8027006e 0x1d416184a7000e)) (q (w 0x3bc07f400d802a 0x5403a8e59009e 0x6240f487f0804f 0xc2c1d380fd0672) (w 0xb0c17382ff0d0a 0x8ba032c0151376 0x65444880650dd2 0x9c02b85ed07ca)))) (q (q (q (w 0x13c00a8075094e 0x36006820709da 0x14013c0510299 0x21e00a800d00cb) (w 0x222047c0150092 0xc40478cb101ae 0x141d182e71376 0x1c03888c90586)) (q (w 0x122044c00d002a 0x26ec12d83ab031a 0x54043808906ce 0x2a4c1da8bc6810f) (w 0x50c0f9829f0dd2 0x5417f868503d2 0x5ac1d54089832a 0xe241348d0704b6))) (q (q (w 0x35c04480fd1222 0x10f44dd80311006 0x13b406187a106d6 0xb0c00280871186) (w 0x1c00680711192 0x144404400d802a 0xc60038005009e 0x13e00280cf1205)) (q (w 0x2dcc02e82c503dd 0x2b3c6118289009e 0x129c2c2803318ba 0xce002805106d6) (w 0x1345b4806f01cd 0x4aa000c0bb0002 0x408f805d020a 0xf940808121022e))))) (q (q (q (q (w 0xdac2538033000a 0x1d472c800500a2 0xc60068031002a 0x1ba427681950101) (w 0xc4026c2070067 0x2b3c0ee825e8063 0x71c0f98042809f 0x43c4a080f505ae)) (q (w 0x1d402788e50656 0xc401b80d3002a 0xc600a800d000e 0x230a01bc01500ca) (w 0x3443f80370052 0x68465840298062 0x19f4370880306d2 0x233c006887f006f))) (q (q (w 0x4b2021c0310052 0x2443718989127e 0xa446780431186 0x3443f867d002a) (w 0x5400380030062 0x1a84001c015005a 0x35c06e8008800f 0x2fe403080530712)) (q (w 0x13dc0c68cb10a12 0x233c59d80491122 0x34c1618129000a 0x2600a8003026e) (w 0x84c106805516d1 0x26ec06b80dd0efe 0x261c4538bf916aa 0x200c0c683690a12)))) (q (q (q (w 0x4a4002800900ea 0x4dc06984a70586 0x4dc02680150006 0x3603280148013) (w 0x349c21a84390811 0x28740a780b1041e 0x18c19c87630aa2 0x34ac028838b0712)) (q (w 0x1427a836b087a 0xc1618b3b0152 0x246ee84a7001a 0x140538008801b) (w 0xf245a88aea8053 0x21ec1758657058e 0xc600181b3133a 0x2482006c00d0051))) (q (q (w 0x2314684819507ae 0x4dc3d0836b07e6 0xa616184ed0006 0x9401f884d100d) (w 0x35c39c8c5f0296 0x26ec0d581b10172 0x15c1f9838b0712 0xc27a836b087a)) (q (w 0x4dc10384ed0d56 0x1a146ee820b0052 0x81c00a80090006 0xdca004c137001a) (w 0x1cc0f4814b00fa 0x1c3ef819718b6 0x81c27680090ff6 0x4dc342820b001a)))))))) (q (q (q (q (q (q (q (w 0x5400580150006 0x81c46780370013 0x233c0048d79026e 0x4dc401400d826e) (w 0x3400280508053 0x1cb43f240378052 0x81c2768029000e 0x22ca003c137006e)) (q (w 0xa41bb80071b7e 0x122003c137001a 0x1f5a006c015026e 0x81c006836b03d6) (w 0x35da014c003026e 0x3641558e290002 0x40403581210072 0x3c00482ff07ca))) (q (q (w 0xc003800506d6 0x25b45724001802a 0x16b4404810f072e 0xdac0f5858d0002) (w 0x4dc103800d0052 0x1c03a8e590012 0xc2000c0150006 0xdac00a8007001e)) (q (w 0x2400088068013 0x375a000c033001a 0xb14382899d079e 0x25543be80dd01ae) (w 0xa9c20c87870982 0x229c50a8bf90ee2 0x9041b4818d1cb2 0x1d4001800f000a)))) (q (q (q (w 0x1c09b82070002 0x540058033002a 0x10745a589168003 0x1acc05640038936) (w 0x401086e1024e 0x2600081be800f 0x426788630705 0x1aac3f0800d85a2)) (q (w 0x72c3d482fd000e 0x56000833101ee 0xbfc013c059004d 0xcc05e4029800e) (w 0xd4c09040298052 0x18543de87c70ed6 0x15442a7875b0716 0x37b41f284d1157a))) (q (q (w 0xc617f805903ce 0x1adc35a8353029d 0x36c13e86450be2 0x118c4ef82030d2a) (w 0x7f433c861708a6 0x2b947458d2d15b2 0x42e4813500b2 0x14401888091016)) (q (w 0xa426182ff00b2 0x4201bc015000e 0xa601480370066 0x40178d810005) (w 0x1ef405f85688007 0xbfc02c86090c2a 0xe2c01bc3e5191e 0x149451f85511962))))) (q (q (q (q (w 0x23bc4078371031a 0x40ea8a228073 0x92409e8ba6807f 0x199401f832d0306) (w 0x172423589df084a 0x2b640fe867915ca 0xe447585891d16 0x3dc17f80070d56)) (q (w 0x7c00084c3040e 0xe00a80290006 0x416980f105f1 0xbf43d4800c802b) (w 0x1aac07b89670fc2 0x3600081cb000e 0x21200fc0010725 0x7e001801f1486))) (q (q (w 0x130c00280a7040d 0xa6003801f0006 0x10141f280af1109 0x99435c83bf0d2a) (w 0x94286849f05a6 0x1b403b807d01c2 0x107a01fc001000e 0xfc0a182a303aa)) (q (w 0x2b7415087df032e 0x3dc01484ed0ff6 0xc00680070d56 0x8a003c001003e) (w 0x74433e815301da 0xb3c12880a3064e 0x1a6a003c0070002 0x1c001888b01ee)))) (q (q (q (w 0x13bc0d480038002 0x419840038006 0x11c33484dc800f 0x1a407582d105f2) (w 0xa0c03d8115046a 0xc26781cb0f5e 0x1fc221400d8002 0xa0c006801f804a)) (q (w 0x72c00183990f5e 0x240038001099e 0x36bc1a582fa8013 0xacc22d813b0cda) (w 0xe1c4b6817f0076 0x203c08881930856 0x3600080030016 0xe1c0c9810308b5))) (q (q (w 0x94251880f0856 0xbc41778b4b00b6 0x1db43f7800d03aa 0x22fc010809d0a3a) (w 0x24001800b003a 0xc005400d8002 0x128c21480248047 0x60c22d80970cda)) (q (w 0x4440c9896d0076 0x1fbc407842b070e 0x8428e809d0eda 0x240068023117e) (w 0x72004c0010006 0x26004800d8002 0xc004800b1199 0x43425481468013)))))) (q (q (q (q (q (w 0x1ebc141801f00f6 0x133c003839909e6 0x119c24885590396 0x242618003117e) (w 0x119a00ec0010046 0xa600188bf091e 0x147463b8551006d 0x106c092403788ce)) (q (w 0x2b9456c82030522 0xee00081351a5a 0xe2c01d803711d5 0x64c407818d0856) (w 0x119c00e80290fde 0xc45f88ef1116 0x2601180090986 0x634215838b006d))) (q (q (w 0x41998008803b 0xa6233837a8013 0xc4cc84f1142d 0x2c45f40378002) (w 0xc45a80370077 0x40e740378012 0x10e00082f4807f 0xbf2023c00105f1)) (q (w 0x407c40498002 0x13e00082d2809b 0xb42029c001059d 0x41c740558002) (w 0x16e000875e80af 0x1e1202ec0010ee9 0x43df40618002 0x196000823680c7)))) (q (q (q (w 0x1fca034c0010e91 0x40de406b8002 0x1be000880c80db 0x302038c0011071) (w 0x406440738002 0x21600087ae8103 0x3da043c00110c1 0x401040898002)) (q (w 0x23e00084688043 0x722048c0010395 0x416d40938002 0x27600083988133) (w 0x1e2051c00103f5 0x3406140018002 0xdc010800908ce 0x1e6338808e801b))) (q (q (w 0x244402852b025d 0x1ba404286d6811f 0xd641a4834d011e 0x8d407580550086) (w 0x1c04e801f00f6 0x2442d580090006 0x360068037099e 0x4405e80ab11b1)) (q (w 0x1fba00fc009040e 0x42400589310232 0xc5a01bc1e70006 0xbc1f286e9045e) (w 0x7c01b80030016 0x2f446c400d801a 0x234c008882f003f 0x6a01bc00d0012))))) (q (q (q (q (w 0x57c00688eb0b92 0x222a006c023006e 0x34440800b02be 0x92001c0090006) (w 0xa40d14009809e 0x4400f400d84ce 0xe02d80028023 0x2f6a00dc00b0019)) (q (w 0x17427181110d76 0x8e001849b0112 0xde0268093008d 0x122011c0070045) (w 0x21c04480250126 0x12603081d88087 0xc47182ed11c9 0x1560838144809b))) (q (q (w 0x654088806f0291 0x15202ec4e7000e 0x1560ca84ed0112 0x940308b1300d5) (w 0x10e01b80430112 0x11e0018049008d 0x201a024c00700a9 0x2c01988d100a2)) (q (w 0xc471802d009a 0x224040404d80b2 0x6a030c021000e 0x84030803b00ca) (w 0x38c022807280c3 0x182022c6e100c6 0x1540054027804e 0x9e0038027017a)))) (q (q (q (w 0x403684610a91 0x1c401d40019b02 0x1aac2d585590002 0x2334003804d00c2) (w 0x17400f4001804e 0x601388cd0002 0x14440a7817912a9 0x15946488254803f)) (q (w 0x20f4615872b003e 0x7e0c78585094a 0x11cc11e80cf1771 0x1614611801f0c5a) (w 0x4200fc3e50bca 0x16400f805d8092 0x4007803b00c2 0x154008401f809a))) (q (q (w 0x7c00387fb00a2 0x3c01d806100b2 0x154451f400f8002 0x153c611823c803f) (w 0x1742c28a3f003e 0x184000800f101e 0xea00fc059009a 0x184407801f0ee6)) (q (w 0x60078001009a 0x224089867d00ad 0x3e1958053006e 0x252000c05b0001) (w 0x7e09c80a3145e 0x185c26d8679000e 0x940278042806f 0x1c03f807b06e6))))))) (q (q (q (q (q (w 0x440480370087 0xde005802700ea 0x14400880490015 0x1d4010803700b2) (w 0x2332013c00b004e 0x1a4c43640238046 0x203c1b885250046 0x185c0088b5b11ee)) (q (w 0x23ac33c88e300ce 0x9c00188cd0002 0x114021801e8047 0x185c26d80070cf2) (w 0x1e013800111d6 0x124426180e90035 0x8c000800710da 0x23aa003c003004e))) (q (q (w 0x1c46c800101f6 0x3c0054007804e 0x474475400f800e 0x1c029832b001e) (w 0x200a000c2b70002 0x14022802100a2 0x540124007805a 0x3e09f807d00ee)) (q (w 0x1f403b8009008d 0x13f2004c001027e 0xc0598bdb00be 0x35ec09884de802b) (w 0x25c22580b50fb2 0x185c33c80890a1e 0x112c05b401b8912 0x1ac0ab84bf01be)))) (q (q (q (w 0x50400d8025093e 0x6e244808906e6 0x9406f815700d5 0x6c227850f016e) (w 0x19e450980190912 0x42a00dc3730c2e 0x5f200fc2bd0912 0x3194282806b03f2)) (q (w 0x33400f83db0032 0xc1b980890036 0x106c24180e48037 0x3c00a401b8036) (w 0x185c33c80890036 0xf4c046804a801f 0x22c31e85c4803f 0x1c4c06680df0406))) (q (q (w 0x1a945098a2f0e7a 0x185c33c8a1b0032 0x5a00cc0010026 0x64241809b145e) (w 0x224007807d003e 0x52007c6170cf2 0x19e4044801b0012 0x4c42e240098c2e)) (q (w 0x294405b8203014a 0x19e450d80190912 0x406680130c2e 0xf4020803f1292) (w 0x16b4004c00f0012 0x202c404802b0fae 0x84028802d0062 0x1a14008800700ea))))) (q (q (q (q (w 0x1443fd8001000a 0x4400380750042 0x262002c0050d0a 0x64c004400789de) (w 0xe40f588eb0fde 0x222c407802f06e2 0x840038c9f0022 0x16c0028001008a)) (q (w 0x2647048d82800b 0x2c43688b70076 0xec04f80030002 0x1e401d4005800a) (w 0x129c002c0050066 0x261b88292800f 0x19447b83711405 0x238c1e2880f0a3e))) (q (q (w 0x1c00180050016 0x2364003800b119a 0xf1405080070016 0x1400588d911c6) (w 0x23da007c003000e 0x46003800b006a 0x203c15089310fdd 0x1c00780110016)) (q (w 0x2445040018002 0x238c1e28001001a 0xc00380050016 0x437280688003) (w 0x237c00e88068013 0x240148685005e 0x2c8c00180050002 0x1a1401782070a3a)))) (q (q (w 0x1400080090052 0x2a9404189e88017 0x20bc00588d311ba 0x400480290d56) (w 0x1e0018007000a 0x2c8c00182391105 0x1a1401782070a3a 0x1c00080090052)) (w 0x1e40004003800a 0x6 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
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
  intro h12 h28 h32 h36 h44 h52 h58 h59 h64 h76 h78 h79 h100 h111 h120 h122 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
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
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752600 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3950 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,Z982,(R u36 Z1831 36),(R u120 Z2793 120)⟩,⟨⟨(R u76 Z184 76),Z4056,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1131 21),Z2046,(R u121 Z3040 121)⟩,⟨Z532,Z1352,(R Z2299 u173 173),Z3325⟩,⟨(R (R u79 Z774 79) u111 111),(R (R Z1549 u78 78) u96 96),Z2487,Z3641⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3990,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1020,(R u101 Z1892 101),(R u120 Z2842 120)⟩,⟨⟨(R u79 Z344 79),Z4090,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1170 85),(R u121 Z2102 121),(R u121 Z3137 121)⟩,⟨(R u79 Z557 79),Z1392,Z2343,Z3418⟩,⟨(R u21 (R u1 Z849 1) 21),(R u32 Z1620 32),(R Z2588 u122 122),Z3753⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4012,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1052 21),(R u101 Z1933 101),(R u120 Z2906 120)⟩,⟨⟨(R u1 Z415 1),Z4122,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1235,(R Z2169 u122 122),Z3198⟩,⟨(R u76 Z612 76),(R u21 Z1458 21),Z2372,Z3488⟩,⟨Z908,(R u36 Z1723 36),Z2642,Z3822⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4034,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1081 21),(R Z1983 u167 167),(R u121 Z2938 121)⟩,⟨⟨Z478,Z4143,Z478,Z478⟩,Z1296,Z2252,(R u127 (R u120 Z3292 120) 127)⟩,⟨Z675,Z1506,Z2450,Z3524⟩,⟨Z942,(R u36 Z1770 36),(R u37 (R u21 Z2710 21) 37),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3954 u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,Z988,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2797⟩,⟨⟨(R Z270 u5 5),Z4060,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1142 21),(R u120 Z2053 120),Z3098⟩,⟨(R u76 Z541 76),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2322 101),Z3351⟩,⟨(R u32 Z791 32),(R u32 Z1554 32),(R u121 Z2516 121),Z3666⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3996,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1032,(R u101 Z1898 101),(R u120 Z2886 120)⟩,⟨⟨Z372,Z4094,Z372,Z372⟩,(R u32 Z1190 32),Z2124,(R u121 Z3150 121)⟩,⟨(R u76 Z595 76),Z1424,Z2347,Z3427⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R Z2593 u122 122),Z3757⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4018,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1061 85),(R u101 Z1937 101),(R u120 Z2910 120)⟩,⟨⟨(R u65 Z434 65),Z4127,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1248 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3206 u122 122)⟩,⟨(R u76 Z616 76),(R u85 Z1475 85),(R Z2379 u78 78),Z3495⟩,⟨Z923,(R u36 Z1728 36),(R u120 Z2674 120),Z3854⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4040,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1103 85),(R u101 Z1996 101),(R u121 Z2942 121)⟩,⟨⟨(R Z482 u12 12),Z4149,(R Z482 u12 12),(R Z482 u12 12)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u76 Z2259 76),(R u127 (R u120 Z3298 120) 127)⟩,⟨Z684,(R u32 Z1512 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3557⟩,⟨Z946,(R u36 Z1775 36),(R u101 (R u85 Z2736 85) 101),Z3910⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3959 u78 78),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z995,(R u37 Z1878 37),(R (R Z2827 u56 56) u63 63)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4082,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u85 Z1156 85),(R u57 Z2067 57),(R Z3102 u122 122)⟩,⟨(R u79 (R u76 Z545 76) 79),Z1372,Z2332,Z3372⟩,⟨(R (R Z799 u12 12) u15 15),(R u127 Z1592 127),Z2548,Z3694⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4000,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1039,(R u37 Z1906 37),(R u120 Z2892 120)⟩,⟨⟨Z401,Z4100,Z401,Z401⟩,(R Z1205 u56 56),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3168⟩,⟨(R u76 Z600 76),(R u76 Z1434 76),Z2353,Z3443⟩,⟨Z897,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3774⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4024,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1068 85),(R u101 Z1941 101),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z450 65),Z4133,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1268 121),Z2211,(R u127 Z3252 127)⟩,⟨(R (R Z640 u5 5) u15 15),(R u85 Z1488 85),Z2387,Z3501⟩,⟨Z927,Z1755,(R u120 Z2680 120),Z3870⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4044,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1107 85),Z2011,(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z495,Z4157,Z495,Z495⟩,Z1328,(R u76 Z2268 76),(R u120 Z3307 120)⟩,⟨(R Z692 u142 142),(R u32 Z1516 32),Z2476,Z3608⟩,⟨Z959,Z1809,Z2753,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3984,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 (R Z1888 u5 5) 37),(R u120 Z2838 120)⟩,⟨⟨(R u79 Z334 79),Z4086,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1166 85),(R u57 Z2080 57),(R u57 Z3112 57)⟩,⟨(R u79 Z550 79),Z1388,Z2339,Z3412⟩,⟨Z830,(R u127 (R u79 Z1599 79) 127),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3746⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4005,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1045 21),(R u37 Z1911 37),(R u120 Z2897 120)⟩,⟨⟨Z406,Z4117,Z406,Z406⟩,Z1220,(R Z2164 u122 122),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z606 76),Z1447,Z2361,Z3470⟩,⟨Z901,(R u101 (R u65 Z1698 65) 101),Z2626,Z3816⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4028,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1076,(R u37 Z1961 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z466,Z4138,Z466,Z466⟩,Z1282,Z2220,(R u127 (R Z3261 u111 111) 127)⟩,⟨(R u79 Z657 79),Z1500,Z2435,Z3517⟩,⟨Z932,(R Z1760 u100 100),Z2688,Z3898⟩⟩,⟨⟨⟨Z173,Z4051,Z173,Z173⟩,(R u85 Z1112 85),Z2026,(R u127 (R u121 Z3036 121) 127)⟩,⟨Z505,(R Z1338 u122 122),(R u37 Z2281 37),Z3320⟩,⟨(R Z697 u142 142),Z1525,(R Z2483 u111 111),Z3613⟩,⟨Z969,(R Z1814 u100 100),(R Z2777 u56 56),(R Z3944 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3951 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,Z983,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u120 Z2794 120)⟩,⟨⟨(R Z190 u100 100),Z4057,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1133 21),(R u120 Z2047 120),(R u121 Z3041 121)⟩,⟨(R (R Z533 u12 12) u15 15),Z1353,(R u101 Z2310 101),Z3326⟩,⟨(R (R u79 Z775 79) u111 111),(R (R Z1550 u78 78) u96 96),Z2488,Z3661⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3991,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1022,(R u101 Z1894 101),(R u127 Z2849 127)⟩,⟨⟨(R u79 Z346 79),Z4091,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1171 85),(R u121 Z2106 121),(R u121 Z3138 121)⟩,⟨Z558,Z1393,Z2344,Z3420⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R u32 (R Z1627 u28 28) 32) u160 160),(R Z2589 u122 122),Z3754⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4013,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1057 21),(R u101 Z1934 101),(R u120 Z2907 120)⟩,⟨⟨(R u1 Z417 1),Z4124,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 Z1239 57),Z2170,Z3199⟩,⟨(R u76 Z613 76),(R u21 Z1461 21),Z2376,Z3489⟩,⟨Z920,(R u36 Z1724 36),Z2644,Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4036,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1083 21),(R u101 Z1985 101),(R u121 Z2939 121)⟩,⟨⟨Z479,Z4145,Z479,Z479⟩,Z1305,(R u76 Z2253 76),(R u127 Z3293 127)⟩,⟨Z677,Z1507,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3525⟩,⟨Z943,(R u36 Z1771 36),(R u37 (R u21 Z2716 21) 37),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3955 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,Z989,(R u37 Z1873 37),Z2799⟩,⟨⟨Z285,Z4062,Z285,Z285⟩,(R u21 Z1143 21),(R u120 Z2057 120),(R Z3099 u122 122)⟩,⟨(R u76 Z542 76),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2325 u111 111),Z3352⟩,⟨Z792,(R u32 Z1558 32),Z2537,Z3668⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3997,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1036,(R u101 Z1901 101),(R u120 Z2887 120)⟩,⟨⟨(R Z379 u136 136),Z4097,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u32 Z1193 32),Z2135,Z3158⟩,⟨(R u76 Z597 76),(R u76 Z1428 76),Z2348,Z3428⟩,⟨Z883,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2594,Z3765⟩⟩,⟨⟨⟨Z87,Z4020,Z87,Z87⟩,(R u85 Z1062 85),(R u101 Z1938 101),(R u120 Z2911 120)⟩,⟨⟨(R u65 Z437 65),Z4128,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1251 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3207 u122 122)⟩,⟨(R u76 Z617 76),(R u85 Z1481 85),(R Z2380 u78 78),Z3496⟩,⟨Z924,Z1729,Z2675,Z3865⟩⟩,⟨⟨⟨Z139,Z4041,Z139,Z139⟩,(R u85 Z1104 85),(R u101 Z1997 101),(R u121 Z2943 121)⟩,⟨⟨(R Z483 u12 12),Z4151,(R Z483 u12 12),(R Z483 u12 12)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2261,(R u120 Z3301 120)⟩,⟨Z687,(R u32 Z1513 32),Z2472,Z3559⟩,⟨Z954,Z1782,(R u101 (R u85 Z2742 85) 101),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3981,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1001,(R u37 Z1879 37),(R (R Z2828 u56 56) u63 63)⟩,⟨⟨Z300,Z4083,Z300,Z300⟩,(R u85 Z1157 85),(R u57 Z2070 57),(R Z3104 u122 122)⟩,⟨(R u76 Z546 76),Z1375,Z2333,Z3378⟩,⟨(R u79 (R u76 Z808 76) 79),(R u127 (R u79 Z1595 79) 127),Z2551,Z3742⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4002,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1040,(R u37 Z1907 37),(R u120 Z2893 120)⟩,⟨⟨Z403,Z4114,Z403,Z403⟩,Z1214,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3178⟩,⟨(R u76 Z601 76),(R u76 Z1436 76),Z2354,Z3447⟩,⟨Z898,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3810⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4025,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1069 85),Z1958,(R u57 Z2926 57)⟩,⟨⟨Z455,Z4134,Z455,Z455⟩,(R u121 Z1271 121),(R Z2217 u111 111),(R u127 (R Z3258 u111 111) 127)⟩,⟨(R (R Z642 u5 5) u15 15),(R u85 Z1490 85),(R (R Z2406 u15 15) u63 63),Z3503⟩,⟨Z928,Z1756,Z2682,Z3871⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4045,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1109 85),(R u36 Z2016 36),(R u121 Z3027 121)⟩,⟨⟨(R u76 Z499 76),Z4158,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1331,(R Z2270 u100 100),Z3317⟩,⟨(R Z693 u142 142),Z1517,Z2478,Z3610⟩,⟨Z962,Z1811,Z2770,(R Z3941 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3985,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1889 101),(R u120 Z2839 120)⟩,⟨⟨(R u79 Z335 79),Z4087,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1167 85),(R u121 Z2093 121),(R u57 Z3124 57)⟩,⟨(R u79 Z551 79),Z1389,Z2340,Z3413⟩,⟨(R u21 (R u1 Z836 1) 21),(R u32 Z1608 32),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3747⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4006,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1046 21),(R u37 Z1913 37),(R u120 Z2901 120)⟩,⟨⟨(R u1 Z408 1),Z4118,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1221 120),(R Z2166 u122 122),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u76 Z607 76),(R u21 Z1449 21),Z2366,Z3471⟩,⟨Z903,(R u101 (R u65 Z1703 65) 101),Z2627,Z3817⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4029,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1077 21),(R u37 Z1969 37),(R u121 Z2935 121)⟩,⟨⟨Z469,Z4139,Z469,Z469⟩,Z1288,(R Z2221 u111 111),(R u127 (R Z3262 u111 111) 127)⟩,⟨(R u79 Z660 79),(R u32 Z1501 32),Z2437,Z3519⟩,⟨Z933,(R Z1761 u100 100),(R u120 Z2691 120),Z3900⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4052,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1128,(R u36 Z2029 36),(R u127 (R u121 Z3037 121) 127)⟩,⟨(R Z510 u78 78),(R Z1339 u122 122),(R u37 Z2284 37),Z3321⟩,⟨(R u79 Z761 79),Z1533,(R Z2484 u111 111),Z3632⟩,⟨Z970,(R u36 Z1819 36),(R u120 Z2790 120),(R Z3945 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3952 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,Z984,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u120 Z2795 120)⟩,⟨⟨Z247,Z4058,Z247,Z247⟩,(R u21 Z1140 21),(R u120 Z2051 120),Z3052⟩,⟨(R (R Z534 u12 12) u15 15),Z1355,(R u101 Z2311 101),Z3327⟩,⟨(R (R u79 Z776 79) u111 111),(R (R Z1552 u78 78) u96 96),(R u57 Z2490 57),Z3663⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3992,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1027,(R u101 Z1895 101),(R u127 Z2850 127)⟩,⟨⟨(R Z349 u69 69),Z4092,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1182,Z2112,(R u127 (R u121 Z3143 121) 127)⟩,⟨(R u76 Z592 76),Z1422,Z2345,Z3424⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R Z2591 u122 122),Z3755⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4014,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1935 101),(R u120 Z2908 120)⟩,⟨⟨(R u1 Z420 1),Z4125,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1242 57),Z2183,Z3204⟩,⟨(R u76 Z614 76),(R u21 Z1462 21),(R Z2377 u78 78),Z3491⟩,⟨Z921,(R u36 Z1726 36),Z2645,Z3824⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4037,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1085 21),(R u101 Z1987 101),(R u121 Z2940 121)⟩,⟨⟨(R Z480 u12 12),Z4146,(R Z480 u12 12),(R Z480 u12 12)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2255,(R u127 (R u120 Z3295 120) 127)⟩,⟨Z681,Z1510,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3546⟩,⟨Z944,(R u36 Z1773 36),(R u37 (R u21 Z2719 21) 37),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3956 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,Z990,(R u37 Z1874 37),Z2804⟩,⟨⟨Z286,Z4063,Z286,Z286⟩,(R u21 Z1144 21),(R Z2059 u100 100),(R Z3100 u122 122)⟩,⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2329,Z3357⟩,⟨(R u32 Z793 32),(R (R Z1579 u15 15) u63 63),Z2541,Z3670⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3998,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1037,(R u101 (R Z1904 u69 69) 101),(R u120 Z2888 120)⟩,⟨⟨Z386,Z4098,Z386,Z386⟩,(R u32 Z1196 32),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3166⟩,⟨(R u76 Z598 76),Z1429,Z2349,Z3430⟩,⟨Z894,Z1659,Z2610,Z3769⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4021,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1064 85),(R u101 Z1939 101),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z441 65),Z4130,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1256,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3209 u122 122)⟩,⟨Z618,(R u85 Z1482 85),(R Z2381 u78 78),Z3498⟩,⟨Z925,Z1732,Z2677,Z3866⟩⟩,⟨⟨⟨Z141,Z4042,Z141,Z141⟩,(R u85 Z1105 85),(R u101 Z2000 101),(R u121 Z2944 121)⟩,⟨⟨(R u76 Z488 76),Z4152,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1322,(R u76 Z2262 76),Z3302⟩,⟨Z690,(R u32 Z1514 32),Z2473,Z3560⟩,⟨Z956,Z1785,(R u101 (R u85 Z2745 85) 101),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3982,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1882 37),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z4084,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R u85 Z1158 85),(R u57 Z2074 57),Z3105⟩,⟨(R u76 Z547 76),Z1381,Z2335,Z3380⟩,⟨(R u79 (R u76 Z810 76) 79),(R u127 Z1597 127),Z2560,Z3743⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4003,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1041,(R u37 Z1908 37),(R u120 Z2894 120)⟩,⟨⟨Z404,Z4115,Z404,Z404⟩,(R u120 Z1215 120),Z2144,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z603 76),(R u76 Z1440 76),Z2356,Z3449⟩,⟨Z899,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3811⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4026,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1073 85),(R u37 Z1959 37),(R u57 Z2927 57)⟩,⟨⟨Z459,Z4135,Z459,Z459⟩,(R u121 Z1274 121),(R Z2218 u111 111),(R u127 Z3259 127)⟩,⟨(R (R Z644 u5 5) u15 15),(R u85 Z1493 85),(R (R Z2407 u15 15) u63 63),Z3505⟩,⟨Z929,Z1757,(R u120 Z2684 120),Z3872⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4047,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1110 85),Z2020,(R u121 Z3028 121)⟩,⟨⟨(R u76 Z500 76),Z4159,(R u76 Z500 76),(R u76 Z500 76)⟩,(R Z1336 u122 122),Z2276,Z3318⟩,⟨(R Z695 u142 142),Z1518,Z2480,Z3611⟩,⟨Z967,(R Z1812 u100 100),Z2771,(R Z3942 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3986,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1016,(R u101 Z1890 101),(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z336,Z4088,Z336,Z336⟩,(R u85 Z1168 85),(R u121 Z2096 121),(R Z3129 u63 63)⟩,⟨Z554,Z1390,Z2341,Z3415⟩,⟨(R u21 (R u1 Z842 1) 21),(R u32 Z1609 32),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3749⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4007,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1048 21),(R u37 Z1915 37),(R u120 Z2902 120)⟩,⟨⟨(R u1 Z411 1),Z4119,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u120 Z1224 120),(R Z2167 u122 122),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z610 76),(R u21 Z1452 21),Z2367,Z3473⟩,⟨Z904,(R u101 (R u65 Z1704 65) 101),Z2630,Z3820⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4031,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1078 21),(R u37 Z1970 37),(R u121 Z2936 121)⟩,⟨⟨Z476,Z4141,Z476,Z476⟩,Z1293,(R Z2222 u111 111),(R u127 (R Z3263 u111 111) 127)⟩,⟨(R (R Z669 u69 69) u78 78),(R u32 Z1503 32),Z2439,Z3521⟩,⟨Z936,(R Z1762 u100 100),(R Z2697 u100 100),Z3901⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4054,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1129,(R Z2035 u56 56),(R u127 (R u121 Z3038 121) 127)⟩,⟨Z512,(R Z1340 u122 122),(R u37 Z2287 37),Z3322⟩,⟨(R (R u79 Z772 79) u111 111),Z1544,(R Z2485 u111 111),Z3635⟩,⟨Z971,(R u36 Z1822 36),(R u120 Z2791 120),(R Z3947 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3953 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,Z985,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2796⟩,⟨⟨Z261,Z4059,Z261,Z261⟩,(R u21 Z1141 21),Z2052,Z3096⟩,⟨(R u79 (R u76 Z539 76) 79),Z1358,(R u101 Z2320 101),Z3328⟩,⟨Z777,Z1553,Z2511,Z3665⟩⟩,⟨⟨⟨Z35,Z3995,Z35,Z35⟩,Z1031,(R u101 Z1896 101),(R u127 Z2852 127)⟩,⟨⟨Z369,Z4093,Z369,Z369⟩,(R u32 Z1187 32),Z2117,(R u127 (R u121 Z3144 121) 127)⟩,⟨(R u76 Z594 76),(R u76 Z1423 76),Z2346,Z3425⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R Z2592 u122 122),Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4017,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1060 85),(R u101 Z1936 101),(R u120 Z2909 120)⟩,⟨⟨(R Z429 u137 137),Z4126,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u57 Z1245 57),Z2188,(R Z3205 u122 122)⟩,⟨(R u76 Z615 76),(R Z1470 u157 157),(R Z2378 u78 78),Z3493⟩,⟨Z922,(R u36 Z1727 36),Z2646,Z3825⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4039,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1086 21),(R u101 Z1988 101),(R u121 Z2941 121)⟩,⟨⟨(R Z481 u12 12),Z4148,(R Z481 u12 12),(R Z481 u12 12)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u76 Z2256 76),(R u127 Z3296 127)⟩,⟨Z683,(R u32 Z1511 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3547⟩,⟨Z945,(R u36 Z1774 36),(R u37 (R u21 Z2720 21) 37),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3958 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,Z992,(R u37 Z1875 37),Z2806⟩,⟨⟨Z289,Z4081,Z289,Z289⟩,(R Z1154 u151 151),Z2064,(R Z3101 u122 122)⟩,⟨(R u79 (R u76 Z544 76) 79),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2330,Z3359⟩,⟨(R u32 Z797 32),(R u79 Z1591 79),Z2547,Z3689⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3999,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1038,Z1905,(R u120 Z2890 120)⟩,⟨⟨Z400,Z4099,Z400,Z400⟩,(R u32 Z1199 32),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3167⟩,⟨(R u76 Z599 76),(R u76 Z1430 76),Z2351,Z3441⟩,⟨Z896,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3773⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4023,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1066 85),(R u101 Z1940 101),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z447 65),Z4131,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1265 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3210 u122 122)⟩,⟨(R (R Z639 u5 5) u15 15),(R u85 Z1487 85),Z2383,Z3500⟩,⟨Z926,Z1737,(R u120 Z2678 120),Z3868⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4043,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1106 85),(R Z2009 u111 111),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u76 Z489 76),Z4156,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1325,(R u76 Z2265 76),(R u120 Z3304 120)⟩,⟨Z691,(R u32 Z1515 32),Z2475,Z3604⟩,⟨Z957,Z1808,(R u101 (R u85 Z2746 85) 101),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3983,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1885 37),(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨(R u79 Z331 79),Z4085,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1159 85),(R u57 Z2076 57),(R u57 Z3111 57)⟩,⟨(R u76 Z548 76),Z1384,Z2336,Z3384⟩,⟨(R u76 Z821 76),(R u127 (R u79 Z1598 79) 127),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3745⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4004,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u21 Z1044 21),(R u37 Z1910 37),(R u120 Z2896 120)⟩,⟨⟨Z405,Z4116,Z405,Z405⟩,(R u120 Z1218 120),Z2154,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z604 76),(R Z1442 u96 96),Z2358,Z3469⟩,⟨Z900,(R u101 (R u65 Z1692 65) 101),(R (R Z2620 u59 59) u179 179),Z3813⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4027,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1960 37),(R u57 Z2928 57)⟩,⟨⟨Z465,Z4136,Z465,Z465⟩,(R u121 Z1277 121),(R Z2219 u111 111),(R u127 (R Z3260 u111 111) 127)⟩,⟨(R u79 Z656 79),Z1496,(R (R Z2408 u15 15) u63 63),Z3506⟩,⟨Z930,Z1758,(R u120 Z2686 120),(R Z3896 u78 78)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4048,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1111 85),(R u36 Z2022 36),(R u121 Z3029 121)⟩,⟨⟨(R u76 Z501 76),Z4165,(R u76 Z501 76),(R u76 Z501 76)⟩,(R Z1337 u122 122),(R u37 Z2278 37),Z3319⟩,⟨(R Z696 u142 142),Z1519,(R Z2482 u111 111),Z3612⟩,⟨Z968,(R Z1813 u100 100),(R Z2776 u56 56),(R Z3943 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3989,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1018,(R u101 Z1891 101),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨(R u79 Z343 79),Z4089,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1169 85),(R u121 Z2100 121),(R u127 (R u121 Z3132 121) 127)⟩,⟨(R u79 Z556 79),Z1391,Z2342,Z3417⟩,⟨(R u21 (R u1 Z847 1) 21),(R u32 Z1614 32),Z2583,Z3752⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4008,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1050 21),(R u101 Z1932 101),(R u120 Z2903 120)⟩,⟨⟨(R u1 Z414 1),Z4121,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u120 Z1227 120),(R Z2168 u122 122),Z3194⟩,⟨(R u76 Z611 76),(R u21 Z1456 21),Z2369,Z3475⟩,⟨Z906,Z1712,Z2641,Z3821⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4032,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1080 21),(R u37 Z1972 37),(R u121 Z2937 121)⟩,⟨⟨Z477,Z4142,Z477,Z477⟩,Z1294,Z2250,(R u127 Z3291 127)⟩,⟨Z674,(R u32 Z1504 32),Z2444,Z3522⟩,⟨Z941,Z1765,Z2700,Z3902⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4055,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1130 21),(R u120 Z2045 120),(R u121 Z3039 121)⟩,⟨Z528,Z1341,(R u37 Z2290 37),Z3323⟩,⟨(R (R u79 Z773 79) u111 111),(R (R Z1547 u78 78) u96 96),(R Z2486 u111 111),Z3639⟩,⟨Z980,(R u36 Z1825 36),(R u120 Z2792 120),(R Z3948 u78 78)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
