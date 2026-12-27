import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s2753263 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139653412798566) (lf 57349) (lf 57349)) (lf 1925293) (lf 14966972559) (lf 68726792364093)) (node (lf 112710479093893) (lf 12550840499) (lf 8255152219) (lf 3260715)) (node (lf 14429905047) (lf 8389107757) (lf 1062977070777794724) (lf 14228258900)) (node (lf 125905424130181) (lf 6912860231) (lf 16040714415) (lf 12080144436))) (node (node (lf 1089541) (lf 12684992677) (lf 6107619411) (lf 69827176415294)) (node (lf 936845489248256140) (lf 846777897163571364) (lf 69825364418639) (lf 3227975)) (node (lf 86322065875085) (lf 8523341883) (lf 1071983720075411622) (lf 14228357204)) (node (lf 88858040197222780681601030) (lf 4765294601) (lf 17248886993) (lf 126456051843126))) (node (node (lf 1105927) (lf 4058562945784431820814) (lf 50583239688212) (lf 2105597)) (node (lf 3556941843) (lf 105015642742935) (lf 17114587351) (lf 3293533)) (node (lf 104463940632718) (lf 516145) (lf 1007723) (lf 1335363)) (node (lf 1384489) (lf 1925327) (lf 67076786634802) (lf 1925315))) (node (node (lf 1122313) (lf 97318524493969) (lf 122609976631495) (lf 3162395)) (node (lf 954848892909928580) (lf 4501284810151336230938) (lf 59930162520133) (lf 3211631)) (node (lf 24741763391493) (lf 6778691653) (lf 15906480301) (lf 17046683683)) (node (lf 128105521225897) (lf 1695823) (lf 2056315) (lf 126458199326806)))) (node (node (node (node (lf 548871) (lf 16913358972) (lf 548871) (lf 548871)) (lf 1053944579064430754) (lf 184723389923404) (lf 68726725247036)) (node (lf 9731956871) (lf 1482805) (lf 14967070931) (lf 3326257)) (node (lf 1543675913) (lf 139100906021021) (lf 56631493189671) (lf 1179755)) (node (lf 125906229436549) (lf 56630687948871) (lf 9372022478413690945710) (lf 125356405981236))) (node (node (lf 2483200005) (lf 15906349229) (lf 14698586323) (lf 1153061709118554302)) (node (lf 1543675923) (lf 846777897163456660) (lf 17114587355) (lf 3244363)) (node (lf 86321998758028) (lf 69823216705591) (lf 16712016103) (lf 1278059)) (node (lf 96218610196615) (lf 5369266184) (lf 1153052362330144976) (lf 138550679928886))) (node (node (lf 2617434119) (lf 16040468655) (lf 117112082825364) (lf 3195139)) (node (lf 5704425477) (lf 855785096552431766) (lf 140752388292816) (lf 3277151)) (node (lf 122058542596238) (lf 565315) (lf 2056427) (lf 14362001443)) (node (lf 26391030841380) (lf 5436448837) (lf 1859795) (lf 16913031292))) (node (node (lf 2751537157) (lf 11879686313) (lf 999917878962176150) (lf 3227941)) (node (lf 5838659603) (lf 16845873339) (lf 59380406698052) (lf 3342703)) (node (lf 55528088969221) (lf 46734412128261) (lf 9298226494919463764140) (lf 11274838056)) (node (lf 8560118005452542083208) (lf 6375989319) (lf 8523833435) (lf 138552827412566)))) (node (node (node (node (lf 1335429) (lf 139654620758136) (lf 1335429) (lf 1335429)) (lf 7315267629) (lf 1712333) (lf 1153060609606910140)) (node (lf 11745222791) (lf 32988906012708) (lf 1126021967331868826) (lf 3309875)) (node (lf 155037179535378) (lf 139100905906333) (lf 56631426072614) (lf 17046831230)) (node (lf 1368103) (lf 118211393151111) (lf 17248936145) (lf 136351522422836))) (node (node (lf 10000343173) (lf 3288719399) (lf 14698569875) (lf 141304359002361)) (node (lf 10403094675) (lf 34088551858214) (lf 1827031) (lf 3178833)) (node (lf 10403111055) (lf 17114325179) (lf 15638241449) (lf 17046929534)) (node (lf 127004935774343) (lf 745551) (lf 1153052362061512880) (lf 14362001475))) (node (node (lf 11208302727) (lf 12819226767) (lf 52232641470487) (lf 3293443)) (node (lf 99516339626131) (lf 136901614297257) (lf 140752388292816) (lf 3195235)) (node (lf 417827) (lf 1614019) (lf 59930162339885) (lf 15435874339)) (node (lf 97318121824421) (lf 7315497029) (lf 2039929) (lf 125358553464916))) (node (node (lf 92918464454789) (lf 1466419) (lf 14564384981) (lf 3211559)) (node (lf 47832446984211) (lf 16845856923) (lf 59380406452260) (lf 1278096)) (node (lf 88253503491431971867082756) (lf 117111747289221) (lf 61029808201775) (lf 125355600674856)) (node (lf 483373) (lf 7449731087) (lf 16980598971) (lf 15772450916)))) (node (node (node (lf 1597575) (lf 11879686309) (lf 1728595) (lf 2089087)) (node (lf 114908697043081) (lf 103916265447589) (lf 1567320846287716428) (lf 3227973)) (node (lf 120407060603027) (lf 1135011022429847708) (lf 1071984270166999238) (lf 12080873524)) (node (lf 56628540153895) (lf 963883583311200390) (lf 15906709713) (lf 13087719478))) (node (node (lf 13221601413) (lf 3154436111) (lf 51132995510293) (lf 17249067257)) (node (lf 14161207443) (lf 101717107957911) (lf 14967070935) (lf 3342673)) (node (lf 12819030159) (lf 17114325167) (lf 1925227) (lf 12080930868)) (node (lf 127005875298439) (lf 1679555) (lf 1007667) (lf 15435874371))) (node (node (lf 11208417415) (lf 1450033) (lf 47834259308566) (lf 3277077)) (node (lf 117108525670533) (lf 136351858475176) (lf 106993846205060452603936802) (lf 3195245)) (node (lf 1466531) (lf 1613893) (lf 15906676941) (lf 1925283)) (node (lf 128104984289447) (lf 15906480325) (lf 140754200363192) (lf 136353669906516))) (node (node (lf 112709673787525) (lf 3959873587) (lf 136354006221012) (lf 3326247)) (node (lf 14429642899) (lf 8389107771) (lf 1062977070778040516) (lf 12080775220)) (node (lf 95119098552453) (lf 1026932878448541828) (lf 16040911055) (lf 136350717116456)) (node (lf 10994736881380318609442) (lf 14966972615) (lf 9372081034554964132026) (lf 15435915366))))) (node (node (node (node (node (lf 155653) (lf 16643981419) (lf 155653) (lf 155653)) (lf 1532079) (lf 16040714383) (lf 68727664902236)) (node (lf 112711552966797) (lf 12148170899) (lf 6376087635) (lf 3309867)) (node (lf 118209782145159) (lf 68723570810925) (lf 1892455) (lf 14362476630)) (node (lf 99517413499013) (lf 6912925767) (lf 140203773452495) (lf 13087703092))) (node (node (lf 1409359877) (lf 11611185293) (lf 5839151123) (lf 69826371108926)) (node (lf 936845489248256136) (lf 846777897163571348) (lf 1576312102422495310) (lf 3342663)) (node (lf 103914386186381) (lf 4228309039) (lf 15638257893) (lf 14362574934)) (node (lf 88859811084653856798556166) (lf 5369282628) (lf 17248886961) (lf 12214689846))) (node (node (lf 1543577607) (lf 11879702695) (lf 119311307415701) (lf 2105593)) (node (lf 5704425491) (lf 855785096552530086) (lf 17114587343) (lf 3342685)) (node (lf 122056126677134) (lf 499761) (lf 1941739) (lf 1597603)) (node (lf 26940786663461) (lf 1794243) (lf 2056419) (lf 16643981379))) (node (node (lf 2751537159) (lf 11879702697) (lf 118211661586583) (lf 3195163)) (node (lf 954862087049461892) (lf 12819341499) (lf 59930162520101) (lf 3244399)) (node (lf 55528357437477) (lf 5704818693) (lf 139104127590605) (lf 17046986878)) (node (lf 6789194545579406164104) (lf 5436465223) (lf 8523849851) (lf 14362173526)))) (node (node (node (node (lf 9518817198302440767492) (lf 17046683755) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417261) (lf 1712335) (lf 141304224768189)) (node (lf 96216999387271) (lf 33538661834789) (lf 16846151899) (lf 3195187)) (node (lf 188425) (lf 103915996946589) (lf 61029808136231) (lf 1925264)) (node (lf 6641602578041397330052) (lf 56630687883271) (lf 17248936173) (lf 126455917625396))) (node (node (lf 4630683653) (lf 15906218125) (lf 14295916691) (lf 1153061709118423230)) (node (lf 3422724115) (lf 1499191) (lf 1827035) (lf 3260747)) (node (lf 103364630364308) (lf 69823216672815) (lf 15638257833) (lf 1925276)) (node (lf 127005338443943) (lf 647245) (lf 1153052362330144944) (lf 139650191573046))) (node (node (lf 4764917767) (lf 12819226791) (lf 118761551593620) (lf 3227907)) (node (lf 5704687637) (lf 855784546461073558) (lf 14899937488) (lf 3293535)) (node (lf 1335331) (lf 581699) (lf 1941613) (lf 14362632278)) (node (lf 22542538801160) (lf 6241787981) (lf 1859763) (lf 17046683715))) (node (node (lf 73733) (lf 11879686289) (lf 972895731106496662) (lf 3260709)) (node (lf 3691175943) (lf 12819325083) (lf 59380406698020) (lf 3252619)) (node (lf 55528894341157) (lf 55531042021381) (lf 1957999) (lf 13087604776)) (node (lf 8560118009301034123400) (lf 7449731143) (lf 8523833403) (lf 139652339056726)))) (node (node (node (node (lf 1597573) (lf 139654889193596) (lf 1597573) (lf 1597573)) (lf 4094009381) (lf 14027432081) (lf 140754468946108)) (node (lf 13892706439) (lf 32988906012692) (lf 68725718605909) (lf 3326259)) (node (lf 10537361555) (lf 851282596235411612) (lf 60480052314150) (lf 1277987)) (node (lf 30239724216359) (lf 127007486173319) (lf 17248936113) (lf 138550545711156))) (node (node (lf 11074084997) (lf 4228259887) (lf 8043744303020015894674) (lf 17249067261)) (node (lf 14161191059) (lf 34088551858198) (lf 17114587343) (lf 3211601)) (node (lf 14966546583) (lf 12819292335) (lf 136904835899561) (lf 11274616867)) (node (lf 100617059360903) (lf 876635) (lf 1153051262549885104) (lf 14362894422))) (node (node (lf 13355786375) (lf 16040583343) (lf 52232641372183) (lf 3318163)) (node (lf 117108525670547) (lf 136901614280873) (lf 17181638864) (lf 3309923)) (node (lf 811043) (lf 1630403) (lf 13429720636300764741676) (lf 15436374118)) (node (lf 101716168335525) (lf 7315628109) (lf 141303956054201) (lf 126458065109076))) (node (node (lf 92368171745412) (lf 3691421747) (lf 136903762043093) (lf 3227943)) (node (lf 47832446984199) (lf 9224227824150620029082) (lf 125909316706469) (lf 1179683)) (node (lf 88255274378863047984037892) (lf 125907840311429) (lf 13503516619794991923246) (lf 126455112319016)) (node (lf 876589) (lf 4058707078566841466894) (lf 17114816731) (lf 136354743648356)))) (node (node (node (lf 1335443) (lf 12685025453) (lf 5839167571) (lf 69826438225983)) (node (lf 792713258540826760) (lf 103916265447573) (lf 12839492372788973043788) (lf 3293509)) (node (lf 120409073885339) (lf 1135011022027194524) (lf 1071984270166999206) (lf 12215091254)) (node (lf 56627600613383) (lf 1035941177349128326) (lf 15906709681) (lf 116560447045686))) (node (node (lf 11074183301) (lf 7449468967) (lf 50583239802948) (lf 2105599)) (node (lf 14161240211) (lf 105015777091751) (lf 17114587355) (lf 3227987)) (node (lf 14966513807) (lf 1144019321196298414) (lf 893035) (lf 12214255651)) (node (lf 6715398561535624495238) (lf 1794253) (lf 811091) (lf 15436636262))) (node (node (lf 13355901063) (lf 3288719401) (lf 51682885550102) (lf 3326229)) (node (lf 117110136348821) (lf 136351858458792) (lf 15504023779) (lf 3244397)) (node (lf 1859747) (lf 5704884293) (lf 15906676909) (lf 16644333688)) (node (lf 101716168335497) (lf 13758931085) (lf 140754200232120) (lf 138552693194836))) (node (node (lf 95118293082253) (lf 3691405331) (lf 1794139) (lf 3162411)) (node (lf 118209782145171) (lf 68723570860085) (lf 1062977070778040484) (lf 12214992950)) (node (lf 125905692598437) (lf 1026937276495052932) (lf 16040911023) (lf 138549740404776)) (node (lf 1433773) (lf 16040714439) (lf 2072701) (lf 15772467302))))) (node (node (node (node (node (lf 548869) (lf 16644923512) (lf 548869) (lf 548869)) (lf 1925295) (lf 8781650092566125265038) (lf 68727664902204)) (node (lf 918828891648401540) (lf 12550856883) (lf 8255168603) (lf 3326251)) (node (lf 963870385950048390) (lf 103916399665309) (lf 61029808365639) (lf 15302000740)) (node (lf 125906229502117) (lf 5839052807) (lf 140203773452463) (lf 116560312827956))) (node (node (lf 2483101701) (lf 15906218149) (lf 102157552558725185994768402) (lf 141304358756543)) (node (lf 936845489248239752) (lf 828761849185206420) (lf 1576329145188302926) (lf 3162443)) (node (lf 103914386137229) (lf 8523341879) (lf 136904835916005) (lf 15302099044)) (node (lf 88859811120685952352403462) (lf 4698177544) (lf 15638077617) (lf 15772074038))) (node (node (lf 2617319431) (lf 12819243183) (lf 118761551708356) (lf 3162371)) (node (lf 46732801122323) (lf 855785096552530070) (lf 14967054545) (lf 3211615)) (node (lf 122058542629014) (lf 4161241136) (lf 1958123) (lf 14227767331)) (node (lf 22542605918217) (lf 1053962173398220994) (lf 2056403) (lf 16644595832))) (node (node (lf 73735) (lf 11879702673) (lf 122609976533143) (lf 3326235)) (node (lf 1237015) (lf 12685107379) (lf 55531981545509) (lf 3285391)) (node (lf 29139809902597) (lf 6778560517) (lf 139104127590573) (lf 98967321215016)) (node (lf 8560118009301034123428) (lf 6376005711) (lf 8389615707) (lf 15772336214)))) (node (node (node (node (lf 1106053) (lf 17047576702) (lf 1106053) (lf 1106053)) (lf 3288703013) (lf 14027448465) (lf 141304224653501)) (node (lf 11745239183) (lf 29140480991253) (lf 14698569883) (lf 3227955)) (node (lf 172041) (lf 139100905971885) (lf 60480052543558) (lf 16644178040)) (node (lf 8412490009117514285188) (lf 98531217821735768159698950) (lf 16040960209) (lf 12080472116))) (node (node (lf 4630814725) (lf 8707709976289488437388) (lf 14698602707) (lf 1153061708313116862)) (node (lf 1812127763) (lf 34638307680295) (lf 14967038159) (lf 3293515)) (node (lf 103364630364300) (lf 12819325111) (lf 136904835915945) (lf 16644276344)) (node (lf 100616656707719) (lf 745549) (lf 1071986469257216176) (lf 14227767363))) (node (node (lf 4765048839) (lf 11745419407) (lf 1761367) (lf 3252619)) (node (lf 46732801122309) (lf 101717107974313) (lf 17181688024) (lf 3318163)) (node (lf 303139) (lf 680003) (lf 68726792429645) (lf 15301640227)) (node (lf 26391030841352) (lf 7315529805) (lf 1728691) (lf 17047249022))) (node (node (lf 335881) (lf 11879653521) (lf 999917878962077846) (lf 3309861)) (node (lf 5838659591) (lf 16845889723) (lf 55531914428452) (lf 3187075)) (node (lf 55528357404677) (lf 97926681115943859833552900) (lf 69826438291535) (lf 116559507521576)) (node (lf 8560118009301034107016) (lf 5302181903) (lf 17114833147) (lf 126459138850916)))) (node (node (node (lf 1204359) (lf 7315234853) (lf 14027432081) (lf 139105000063164)) (node (lf 13892968591) (lf 29140413874196) (lf 68725718556749) (lf 3350935)) (node (lf 12550643867) (lf 1135011022429913260) (lf 128108608413863) (lf 1335452)) (node (lf 56628003282983) (lf 127008023044231) (lf 16040730801) (lf 139650057355316))) (node (node (lf 13221568645) (lf 7449485359) (lf 1744981) (lf 17249067261)) (node (lf 10403111059) (lf 30239925518358) (lf 1827023) (lf 3244369)) (node (lf 12819062927) (lf 140200551833775) (lf 16712016041) (lf 11275624488)) (node (lf 127005875364007) (lf 12175328519692063703106) (lf 1007715) (lf 15301640259))) (node (node (lf 11208351879) (lf 16040452239) (lf 51682885648454) (lf 3326211)) (node (lf 117110136283283) (lf 101717040857256) (lf 1859683) (lf 3342691)) (node (lf 1351843) (lf 1728707) (lf 13429788191944845393964) (lf 1925155)) (node (lf 128104447402149) (lf 14027432133) (lf 136904835801273) (lf 14227955796))) (node (node (lf 86321394720901) (lf 3959857203) (lf 16711885015) (lf 3260711)) (node (lf 10256777044238822162438) (lf 1548349) (lf 130307766132901) (lf 1335440)) (node (lf 88255274414894044026257412) (lf 125908377182341) (lf 13503584176538449985582) (lf 11275165736)) (node (lf 483375) (lf 14027448519) (lf 17114816699) (lf 138553766936676)))) (node (node (node (lf 1597587) (lf 11879686285) (lf 6107603027) (lf 69827176546398)) (node (lf 936828446616682632) (lf 101716973625493) (lf 1826911) (lf 3342661)) (node (lf 14698373275) (lf 1564735) (lf 1044962122311188646) (lf 1278019)) (node (lf 56628540203047) (lf 1035945575395639430) (lf 17248919761) (lf 117659958689846))) (node (node (lf 13221666949) (lf 4228243471) (lf 50583239802900) (lf 17249050873)) (node (lf 7748434236364146507923) (lf 105015777091735) (lf 140202699579599) (lf 3178845)) (node (lf 14966841495) (lf 4228358193) (lf 909419) (lf 12215148598)) (node (lf 8486285992611741450374) (lf 1695939) (lf 811059) (lf 1925187))) (node (node (lf 13356032135) (lf 3288703017) (lf 122610110881991) (lf 3277079)) (node (lf 117110136283269) (lf 1531963) (lf 8634112179769926238370) (lf 3309933)) (node (lf 1351717) (lf 6778626117) (lf 16980484301) (lf 16912449571)) (node (lf 128104984289445) (lf 15906480269) (lf 136904768684216) (lf 139652204838996))) (node (node (lf 112710479126669) (lf 92484965266054652776169490) (lf 6376104027) (lf 3195179)) (node (lf 12282159239) (lf 4094074925) (lf 1044961022799544484) (lf 1179715)) (node (lf 99517145063557) (lf 1630279) (lf 17114718415) (lf 139649252048936)) (node (lf 1417379) (lf 13893165199) (lf 68727732019293) (lf 136354877866086))))) (node (node (node (node (node (lf 155655) (lf 16912449643) (lf 155655) (lf 155655)) (lf 1532067) (lf 1712209) (lf 68727664771132)) (node (lf 918828892453707908) (lf 12282388627) (lf 6376087579) (lf 3211569)) (node (lf 188437) (lf 139100906021045) (lf 61029808365607) (lf 15436218470)) (node (lf 125905692565637) (lf 6912794631) (lf 131407143362735) (lf 117659824472116))) (node (node (lf 4630585349) (lf 12684992653) (lf 14430150867) (lf 1153061709118554334)) (node (lf 1204243) (lf 846776247694688404) (lf 14967070935) (lf 3195211)) (node (lf 846763051944411276) (lf 8523341871) (lf 128108608659625) (lf 15436316774)) (node (lf 100617059377319) (lf 5369282568) (lf 17248690353) (lf 136351656640566))) (node (node (lf 4764803079) (lf 11879702671) (lf 118761551708308) (lf 3187075)) (node (lf 3556941829) (lf 828762948696850582) (lf 17248805081) (lf 3244383)) (node (lf 122058542629006) (lf 1597507) (lf 1925347) (lf 14228414548)) (node (lf 26940786647049) (lf 1679437) (lf 2056371) (lf 16912449603))) (node (node (lf 2751537159) (lf 97318390276241) (lf 999917878962176198) (lf 3178789)) (node (lf 3691175955) (lf 12685107355) (lf 59930162274341) (lf 3309935)) (node (lf 55528894308389) (lf 55531042086981) (lf 139104127393965) (lf 100066832859176)) (node (lf 8560081976655523119240) (lf 7449747535) (lf 8389615675) (lf 136353804124246)))) (node (node (node (node (lf 1204357) (lf 138555109113976) (lf 1204357) (lf 1204357)) (lf 4094042157) (lf 14027448465) (lf 140754468946156)) (node (lf 13892722831) (lf 33538661720085) (lf 16846119067) (lf 3277107)) (node (lf 1476558856) (lf 139100905971869) (lf 60480052543526) (lf 16912613500)) (node (lf 8412526040113556504708) (lf 127008023109831) (lf 16040960177) (lf 15772057652))) (node (node (lf 9463472261) (lf 1433647) (lf 14430134419) (lf 1148555359906676926)) (node (lf 10134659219) (lf 30239992635415) (lf 17114587351) (lf 3342667)) (node (lf 103364630315148) (lf 140200551866551) (lf 16712016101) (lf 16912711804)) (node (lf 127005875314855) (lf 647235) (lf 1153052362329948336) (lf 14228676692))) (node (node (lf 10134560903) (lf 16040452263) (lf 52232641470535) (lf 3260675)) (node (lf 10182981059645083369476) (lf 136901614297269) (lf 17181688016) (lf 3342687)) (node (lf 319523) (lf 811075) (lf 68726792429613) (lf 15302156388)) (node (lf 26391030824968) (lf 6241755205) (lf 137454121795762) (lf 117661971955796))) (node (node (lf 92918464454791) (lf 797232803100295312) (lf 999917328870719638) (lf 3326245)) (node (lf 5838921751) (lf 12550824091) (lf 486444291670442020) (lf 3219847)) (node (lf 55528894275589) (lf 125908377247941) (lf 69826438291503) (lf 117659019165736)) (node (lf 385069) (lf 7449862223) (lf 16980599003) (lf 15301697636)))) (node (node (node (lf 1335431) (lf 7315365933) (lf 1712273) (lf 140754468831420)) (node (lf 927837190414786694) (lf 32988905898004) (lf 1567303803656110156) (lf 3178821)) (node (lf 14698127515) (lf 1135011022429913244) (lf 131407143297191) (lf 11275567144)) (node (lf 30239321546759) (lf 1035945575865442498) (lf 17248919785) (lf 12214362166))) (node (node (lf 11074117765) (lf 4228243495) (lf 51132995624981) (lf 17249067257)) (node (lf 12013723795) (lf 34088551759894) (lf 2089183) (lf 3293521)) (node (lf 14966546575) (lf 17114325175) (lf 1117020816129425576) (lf 12080021539)) (node (lf 127005338427527) (lf 1695949) (lf 1007699) (lf 15302418532))) (node (node (lf 13355835527) (lf 8781505959783715618958) (lf 51682885648406) (lf 3350935)) (node (lf 99516339626117) (lf 136351858475188) (lf 6913040483) (lf 3178861)) (node (lf 1368227) (lf 1859779) (lf 16980484325) (lf 1335403)) (node (lf 101716705222823) (lf 15906513101) (lf 140754200363224) (lf 15772319828))) (node (node (lf 95117487743109) (lf 3557187603) (lf 16711885013) (lf 3309863)) (node (lf 12282159251) (lf 4094124085) (lf 130307497435301) (lf 11275468840)) (node (lf 99517413531813) (lf 954875284410613892) (lf 17114718439) (lf 15771959336)) (node (lf 876603) (lf 14966989007) (lf 16846119099) (lf 139653278580836)))) (node (node (node (lf 873787397950718084) (lf 15906250925) (lf 5704933395) (lf 69827176546366)) (node (lf 7674638247921714299016) (lf 103915996881045) (lf 69825364451415) (lf 3211591)) (node (lf 981886983818403986) (lf 4228341815) (lf 1071984270166769830) (lf 1597596)) (node (lf 56628540137479) (lf 5436399685) (lf 15906513073) (lf 125356540198966))) (node (node (lf 13221798021) (lf 7449600047) (lf 46734747664404) (lf 17249050873)) (node (lf 1220629) (lf 101717107859607) (lf 14967038159) (lf 3277149)) (node (lf 14966841487) (lf 516157) (lf 876643) (lf 1597475)) (node (lf 8486322024707295297670) (lf 1794255) (lf 679987) (lf 1597547))) (node (node (lf 7305658333200028598407) (lf 1369121227842879528) (lf 119311441649815) (lf 3293463)) (node (lf 810733704834072708) (lf 4228358203) (lf 1876069) (lf 3342701)) (node (lf 29140078370853) (lf 5167947781) (lf 16980484269) (lf 16912769148)) (node (lf 101716168319113) (lf 1062963875027648652) (lf 1153058409375531192) (lf 125358687682646))) (node (node (lf 112711552868493) (lf 12282405043) (lf 6241869907) (lf 3244331)) (node (lf 14429642887) (lf 8389107765) (lf 1062975421309026468) (lf 1597584)) (node (lf 125906229469349) (lf 5839118407) (lf 17114718383) (lf 100067638165556)) (node (lf 1532077) (lf 16040845519) (lf 68727731888189) (lf 138553901154406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xaa240ac38308a9 0x205e06b81830616 0xaa240cc27f0589 0x188240dc0d702fa) (w 0x106c22b481d8bc6 0x20862db843a903f 0x16dc31048238c06 0x52402d8404904b)) (q (w 0x209e1228249096a 0xa4a042c3db0109 0x20ae13988298196 0x7e419581930561) (w 0x1934333867f02e6 0x2c322864b0c8e 0x20be2e5851a905b 0xde2418c5c50c4d))) (q (q (w 0x11142238557007a 0x20ce21485ef0c1e 0x188441ac5b90565 0x12d425583c4906f) (w 0x20ee2df84569073 0x20f630785c5088d 0x183a41fc2730565 0x34409348418bda)) (q (w 0x1b9433a48438226 0x1e4c2ab87888ceb 0x211e26b850c908b 0x184a424c6ef0d4d) (w 0xce4104484b8bda 0x213e19b82c8909b 0xb12428c5bb09d9 0x12c42344853866e)))) (q (q (q (w 0x215e2db861c90ab 0x17b4308485988aa 0x2176192862090b7 0x212a42fc1b100bd) (w 0x1bbc33148618c6a 0x822431c6c50cc7 0x8e4158486582ee 0x9cc14a4239847a)) (q (w 0x219e2ab8616847b 0x1ab2329c6530cbd 0x7e41da86830d9a 0x21a60d682c68cbf) (w 0x354435c2830545 0xfb41f8885890db 0xfc617a861287db 0x1a160fc86570d09))) (q (q (w 0x13b242cc427088d 0xc3c309486f8b7a 0x21ce10c820890e3 0x1f163ad87c5003d) (w 0x147a43ac55d0c2d 0xc3c1514877835e 0xb2243dc0db10f3 0xcbc104487d834e)) (q (w 0x21fe16985d8865f 0x16a2440c54b0c2d 0x173416348838aae 0x221e2f78490910b) (w 0x7e2444c5bf087d 0x45c0a146838d06 0x22361fd85889117 0x46621881190921))))) (q (q (q (q (w 0x1cf2447c82508ad 0x22460ab8159058e 0xac243cc27f10f1 0x17dc2e74893864a) (w 0xed442486e0912b 0x189a44cc573112f 0x1bac325489b8bda 0x227e005867f113b)) (q (w 0x2286183830d0411 0xed4005889d0d51 0x219643282a4913b 0xa92451c2730521) (w 0x45c24848a584fe 0x22a62de82b0914f 0x822455c2730561 0x13b2184c3090622))) (q (q (w 0xbac19d48ad82ce 0x1952457c1490286 0xa0c05e46558cae 0x10ec2dd84e88caf) (w 0xcb411082089163 0x9fc40c82a50546 0x22d614285ce9167 0x21aa45bc42d0bee)) (q (w 0x59c0e4486b81a2 0x22ee14282089173 0x22aa45ec5e30c05 0x17bc2e748bf864a) (w 0x230e17f882a9183 0xf12462c2ff0525 0x16c42d583f50ac2 0x3bc15b48c786a6)))) (q (q (q (w 0x232e2b085a89193 0x87e2d8821f0b51 0xe62466c5a90ad2 0x75c0dd48cf87f2) (w 0x17d410448d18486 0x235603683a691a7 0x2a46bc3610875 0x181a325c64d0c96)) (q (w 0x101c2d8464d85fe 0x236e08a814491b3 0x225246ec2f50c0d 0x1b41d24895885a) (w 0x23861b0878891bf 0x16b2471c6850dd1 0xd843cf48e58a96 0x23a61e8860291cf))) (q (q (w 0xb12475c06d0e2d 0x22ee0ab81b51176 0x1102476c0cb0efd 0x9fc15048ef817e) (w 0x23ce17685ce91e3 0x55c10488bb050a 0x6ac10448f5836a 0x23e6065823c91ef)) (q (w 0xe9244fc89f03f1 0x152c30148fb8216 0x23fe0c288f091fb 0xa4a480c2cf1149) (w 0xbfc06589038b72 0x19fc0fc464d8c9a 0x24162dc86028cff 0xed2483c5b509d1)))))) (q (q (q (q (q (w 0xc1410446a98d52 0xba443249098616 0x181a432c5490b8e 0x243621d890b8b6e) (w 0xc3c43885c7054d 0x17cc25d88a6921f 0x244e44482949223 0x1ca48ac03b0545)) (q (w 0x88415149178066 0x246e06582949233 0x247613882f50541 0x23c248fc07b0459) (w 0x4541794921859e 0x249603686f69247 0x13ea493c2cf1031 0x16e431049298aca))) (q (q (w 0x2a496c8931257 0x72a322c6470c8a 0x39422d464780da 0x234e2a488d2925f) (w 0x246a46ec8dd0545 0xf12498c14d02a2 0x17b43144933822e 0x23460ab88d0926b)) (q (w 0x238a49bc3530731 0x188411f85730642 0x9cc15a48e38c3a 0x24ee05f84469273) (w 0x24f622c85bf0569 0x181249fc37509f9 0x59c0e5494185fe 0x2516089812a9287)))) (q (q (q (w 0x2824a3c05d126d 0x16e4303494980f6 0x19824a6c2931297 0x9ac05046618dda) (w 0x25460368942929f 0x254e21582870b9d 0x255606981130179 0x4aa4abc3310c5d)) (q (w 0x2c40a14959822e 0x256e05f843c8163 0x173a4aec42708d1 0x233a177c2f105de) (w 0x1b12178c35308ca 0xc52232c3b51092 0x17d44ab484985ce 0x255e1268096919f))) (q (q (w 0xc6a4afc2210631 0x217218bc31703fe 0xfd4267431b8bc6 0xe661a9839907f2) (w 0x12dc313496180ba 0x258423a85d692c7 0xb3c2ec49658a2a 0xd401c809c92cf)) (q (w 0x5141fe893292d3 0x24ce1a988390292 0x13ea4b5c5b7087d 0x25924b6c4fd07b2) (w 0x1b408749658c86 0x25c62de84ea92df 0xf5c2d54973852a 0x1b40e649758b62))))) (q (q (q (q (w 0x11642dd850c92ef 0x25ee23b85da92f3 0x13fa4bec4750bb5 0x234051497f8b96) (w 0x260e32185d89303 0x136c28e49858a52 0x4ba4c4c525130f 0x2454490498b80f6)) (q (w 0x129c233491584fe 0x214421f498d885a 0x12dc315498f86c2 0x264e1ac84fe9323) (w 0x7fc140818d0541 0x16c02e82c683ff 0x15b42b7865e932b 0x26662dd8510932f))) (q (q (w 0xe724cdc4db0a35 0x6f21cec35308ea 0x173444282c50496 0x267e2a58610933b) (w 0x20e63c1878f1071 0x268620d88e1087d 0x13424d1c40b09a1 0x12b426849a58962)) (q (w 0x129c26649a78816 0x26ae1be85209353 0x14562358515058d 0x26b60c880e5058d) (w 0x26be32185290bbd 0xa9415182e312bd 0x26c6046825692bf 0x2fc30985c70545)))) (q (q (q (w 0x267c27849b3887e 0xaa4151815d0b8e 0x26d60da82c2933f 0x11624dbc5e30c0d) (w 0xe0c22d49999332 0x26ee1be85109373 0x13b24aec47112b9 0xcc15449bd86b2)) (q (w 0x45409549bf8062 0xb0402c81ba9383 0x155c30849c38496 0x271e1c18458938b) (w 0x1472439c24510e5 0x172c15049c980a6 0x27362e582a49397 0x147232ac6550015))) (q (q (w 0xb1a4e7c4db0a46 0x2340a449d180a2 0xcbe19a832e93a7 0xa9219ac2030631) (w 0x93c16149d58312 0x206412582c693af 0x135c28749d984fe 0x246648c82a493b7)) (q (w 0x5224eec2e90b9d 0x277e19982c9049a 0x4ba4f0c4170149 0x135c28849e3806e) (w 0x18524f3c38313cb 0x276445949e98bc2 0x5400680e09167 0x27b602c82c293d7))))))) (q (q (q (q (q (q (w 0x14624f7c49d0999 0x178c30f49f189b6 0x18ac2bf88d293e7 0x233c42689f58c5a) (w 0x170c27f484d8aee 0xcc431549f78c1e 0x1fd24fcc8d30412 0x88c0c649fb86c2)) (q (w 0xe404249fd806e 0x255e02a8956810b 0x27f24e1c1571385 0x15242fc49fd82aa) (w 0x16262a285888bf3 0xe6a1cbc353072d 0xd5c26e439b86a6 0x10ce1aa843289bb))) (q (q (w 0xde21bbc35106ed 0xd441bd437986a2 0x6ee0ab81ba86f7 0x6f20dfc157037d) (w 0x150c2b441bd82ae 0x6360aa818c8ad3 0x63a0c5c1550315 0x1514446418f82aa)) (q (w 0x21ce0aa8872911b 0x154a2aac53b0aa9 0x53c0d045538a76 0x6960a781a48343) (w 0x9f20d1c14f0345 0xd34212427d82a2 0xdb61a4836c884b 0x5c21c6c34b0719)))) (q (q (q (w 0x14f42ba4171829a 0x15ce29e85728aeb 0x5ca26cc53f09b1 0x5340ba4173829a) (w 0x2456167891482eb 0x231a4ffc63f12f5 0x81c0ff48c78402 0x20ce1e1883283ff)) (q (w 0x265a1f6c4a107d9 0x91c41349978a7a 0x209e0a6882c848f 0x2a328c6510015) (w 0x193c00546498c92 0x193e33d81f88017 0x7e233dc67d03f1 0x1a3413e41f98d02))) (q (q (w 0x1a06347827c8cfb 0x9f2345c68b04f9 0x1a4c13e468d8d22 0x1a3e35283b484fb) (w 0xed2348c6a70769 0x1ab41da46938d56 0xed635783b48d4b 0x1362212c6bb0849)) (q (w 0x1b4426c46a78daa 0x136636984d88d57 0x1a3a327c6ed0c9d 0x1bbc36c468f8dda) (w 0x192637786488d5b 0x1a2a33dc6ef0cf5 0x1bbc348468b8dde 0x1aae37786aa8d23))))) (q (q (q (q (w 0x19ca334c6eb0cd1 0x1bac34c46738dd6 0x1a8637586a08d33 0x109233ec6eb0cf9) (w 0x1b9433544258dd6 0x2e372800a8cd7 0x1a4a0fcc6e503f1 0x1b3434d46938dca)) (q (w 0x1abe36686b68d37 0x1b2a35bc6cd0d81 0x1b3432846bb8d9a 0x1a9636686a48ca3) (w 0x1992337c6950cdd 0x1a5433c46658d2a 0x196e34a865a8cf3 0x9f2344c6950d11))) (q (q (w 0x1f0400f427d8d2a 0xef61de801e8d2b 0x7a1aac355003d 0x1cfc00f435186a2) (w 0x1b2e3df801e8d83 0x7a1a3c347003d 0xd5c00f435386a6 0xee61dc801e86af)) (q (w 0x7a1e1c3c3003d 0x1edc00f46cd8ed6 0x1b4e3d7801e8da3 0x7a36ac7c9003d) (w 0x1ecc00f46d98f9a 0x1bae3cc801e8dcb 0x7a376c7bb003d 0x1bfc00f46ef8f06)))) (q (q (q (w 0x7e38f801e8dff 0xf1200ec01d0789 0x4c1e2471f8e86 0x6600c83c48027) (w 0x1a521e2c7590e3d 0x56c26e46958eb2 0x1b060a586c089bb 0xd1a365c7570d95)) (q (w 0x56c1ab43478e82 0x1a9e0a986a686af 0x1aaa26cc15309b1 0x1cd436646ab82a6) (w 0x1b463a786d08d9b 0x1b52369c7470da5 0x1d8c36c46d58ebe 0x1b963a586e48db3))) (q (q (w 0x1bb2375c73d0dd5 0x1ce437746ed8ea6 0x1bd637a86fe8ddf 0xb2200fc715003d) (w 0xeec41946ff9176 0x1cfe0b389728e3f 0x1d0e304854b09fd 0xa423b5c16709e1)) (q (w 0x1e660b3878390de 0x227a3d7c2ff0e5d 0x5943d9c27704ea 0x1f123dbc2970526) (w 0x20140098019003a 0x1efe4b882908f77 0xc4a3e0c1af0a39 0x183c2d985f104d2)))))) (q (q (q (q (q (w 0x1f2629885570c2e 0x1f362ac84110b51 0xa4a402c2290c25 0xf4432f482d84e6) (w 0x13ac276853b0422 0x22ee1c1878a9067 0x116c21183850c95 0xd843fb497188ae)) (q (w 0x28060be82a492e7 0xd52501c2ff0e31 0x146a502c885035a 0xd642244a07835e) (w 0x282e01d82a09413 0x4ba0ffc1ff0502 0x16d43014a0d93fa 0x107444e4a0f89d6))) (q (q (w 0x574276489d883e 0x284e44482929423 0x28560ca819b113d 0x63250bc5ed0c55) (w 0xa84151803b044a 0x286630b86130b8e 0x7fe14081ff0545 0x1b4a50dc0e70c95)) (q (w 0x2b40884a1d81a2 0x287e0cc89da815b 0x1976005865d01e9 0x229a510c2811245) (w 0x17bc511c4b9085a 0x10bc07c80bc944b 0x289e06881130506 0x39c514c27b0565)))) (q (q (q (w 0x28b62df82b29457 0x1962517c5f10c25 0x8640c646598016 0xf6401f83789463) (w 0x28d60cc85109467 0xac251bc0750149 0xd841d44a398b72 0x65c15a4a3b80da)) (q (w 0x4c00c86d8947b 0x1ec04d4a3f901a 0x1e40524a418112 0x291627587f69487) (w 0x43a50dc0eb1435 0x2fc2244a47819e 0x150430288069493 0xe41bc4a4b8a76))) (q (q (w 0x36c097844907b6 0x293e2f38606949b 0x29460ba86510cd9 0x1f12529c1930399) (w 0x187a52ac0f901fe 0x10ea52bc233046a 0x187a52cc34d0692 0xb6252dc5410a7a)) (q (w 0x297615482a704fe 0x14ec34786d70aa9 0x29861be83a694bf 0x8cc1188a3914ad) (w 0x298e34786b09473 0x26c22aac2110aa9 0x18cc44d49b18666 0x299e19b8a1694cb))))) (q (q (q (q (w 0x1442534c53f09d5 0x8c415b4a6b8b7a 0x5340e54a6d8466 0xd9c4584a6f829e) (w 0xbe45274a718a9a 0x29be0368a6e94e7 0x15341e489070c05 0x33e32c80ce94eb)) (q (w 0x143232cc04b0a21 0x196253bc3e907de 0x15dc2d846598092 0x29ee26b84e894f3) (w 0x29f61e783d309e1 0x192c35f80c30935 0x184a24dc6a90d26 0x1b7a53fc2a70b8e))) (q (q (w 0x155629d85550d0a 0x2a062a0853d0c39 0x1882541c3cf0751 0x13a2542c3210bd6) (w 0x135c32c4a8787a6 0x29a629d8a689513 0x2a2e2a7820f0c09 0xd42483c9070c09)) (q (w 0x10dc2e04a8d807e 0x2a3e01481ca886f 0x4c00e80190da1 0x5a403481ce9523) (w 0x2a560e282b49527 0x2a5e21380db0891 0x188254cca0d14b9 0x5545464a9b863a)))) (q (q (q (w 0x2a7608082ca951b 0x2a7e1e483cd1161 0x13a2550c6e30ae5 0x187a551c53b0a7e) (w 0x15f444d4aa58bd6 0xc342af885a954f 0x23c20780a090b7 0xf241e688229553)) (q (w 0x1a9436e85529557 0x2abe3748572955b 0x227a558c54b0b65 0x9743414ab38602) (w 0xc3c52e4ab584b6 0x6d428d4ab781b6 0x643724ab98af6 0x2aee3f2801d0026))) (q (q (w 0x11b255ec5c30c5d 0xcbc3154abf81fe 0x2b062f6863310b6 0xe92561c41d0875) (w 0x135c2764ac586ca 0x2b260cc81ca958f 0x1872565c4190875 0x93c1044acd8ad6)) (q (w 0x170c2f8851d0a32 0x2b3e30b86130abe 0x1842568c8750f75 0x94c4fc4ad38be2) (w 0x216e42d8a171136 0xb3c47889150319 0x2b5e2bd851e95ab 0x2a32428c8510875)))))))) (q (q (q (q (q (q (q (w 0x4c1bc4ad98032 0x189c2e1851895b7 0x2b7e19c89f495bb 0x28fa570c30b1212) (w 0x21d251fc80d003a 0x28d2571c63d061e 0x4044294ae589ae 0x272574c27f15cf)) (q (w 0x55415041398272 0x171c1524aeb82b2 0x3941be846e95db 0x11bc2e4851c95df) (w 0x36c06e801e95e3 0xa9c4fe812695e7 0x2bde13280a095eb 0xf12579c0d515e5))) (q (q (w 0xd5c1a981591182 0x20de192883695f3 0x147428c824f0375 0x13762a384dc95f7) (w 0xaac23188911339 0x282e50582a288c7 0x187257ec42f06a9 0xcc43144aff8bc6)) (q (w 0x9ac13288d30412 0x2c0e2be88cc9603 0x2102582c07d025d 0x2340504b078aba) (w 0xccc4da4b0984ca 0x36c48482a2936b 0x2c36044809a9617 0xa9a580cb010b61)))) (q (q (q (w 0x175a587c9fd0b9a 0x15342744b118c6e 0xf641bc4b1386ba 0xe8c032838c962b) (w 0x6741584b178752 0x67c15a4b198646 0x19fc3288a1b1637 0xf8c2864b1d8d06)) (q (w 0x1b842ba4b1f87ce 0x2c8e0ae82a49643 0xbe051802f0141 0x1822592c1a70585) (w 0x8540b84b278a96 0x2cae2b5850e9653 0x14644b2c9650a35 0xbc602d82f0965b))) (q (q (w 0x25a597c2ed0bf1 0x9460a2814304a2 0x176a598c3bf0956 0x106c21e4b338c72) (w 0x2cde320860e966b 0x183a59cc49d08a9 0xd841d24b3b8aae 0x272602889c8967b)) (q (w 0x13a259fc0130d99 0x6459f4b418a96 0x10a42244b43803a 0x156c0c284fa968b) (w 0x2d2629485d8968f 0x17625a5c4db09f5 0x2d3e31b8b4d8a5e 0x2d4629284db09f1))))) (q (q (q (q (w 0x1b324ebc25313ad 0x11aa5a9c0f701fa 0x3443664b55884e 0x9fc4f6892696af) (w 0x2d6631e8b4c93db 0x17625adc0590379 0x3b432a4b5d8a4a 0x1aa41da897101d2)) (q (w 0xfb61f683f296bf 0x18b431589d711a5 0xd8427643f3865e 0x21625b0c4d713af) (w 0x90c0de4b6388e2 0x23fe18588fe96cb 0x2d525b3c0d713a9 0x3f41634b698206))) (q (q (w 0x2db626b84ea96d7 0x4a25abc0d716ad 0xda422041338266 0xda63488649092a) (w 0x2dbe23e84830879 0x2dc60a781510561 0x1bf25b9c0ef08b1 0xd2c5b94b75882e)) (q (w 0x32c21f4b77869a 0x2dee1a4834d16f3 0x2df6222803d088d 0xaa415182831519) (w 0xd2c1d24b7f8892 0x45c1894b818692 0x2e162bf862c9707 0x2e1e31682550291)))) (q (q (q (w 0x1ec24bfc97f054d 0xa9a5c4c47116ee 0x105c2674b8b82fe 0xa9a5c7c641171b) (w 0x2540a44b918312 0x189e2bb86269727 0x2e561a6834b08b1 0x146a5cbc0610749)) (q (w 0x12cc3164b9983a2 0x62a5cec57d1737 0x1b45c04b9f844a 0x2e8627b84489703) (w 0x18b25c9c4b51725 0x4341d24ba3896e 0xd245d3c34b174b 0x12c45ba84ca9753))) (q (q (w 0x2eae3cb8b770f62 0x2e243d68ba5087d 0x2eac1a4834d0696 0x17b443847978f2e) (w 0x2e962ae860e9713 0x18fc2f683391321 0x2eb631f88709757 0x175a5d7c40d09a1)) (q (w 0x190c2684bb18a52 0x2ece20384ca89a3 0x175a5dac3250c3d 0x16c2344bb78a4a) (w 0x109c2398bb988ce 0x11d432185d69777 0x2efe2ab84fa977b 0x13325e0c37709f9)))))) (q (q (q (q (q (w 0x2ec25e1c4b70c72 0xc941594bc58c86 0x17625e4c273178f 0x13ea5e5c2d30a6a) (w 0x12742644bcd8532 0x2f4607782b4979f 0x2f4e2ab855d06f1 0x133a123c2470145)) (q (w 0x9242d44bd5896e 0x2b4e2ab8ad297af 0x221a5ecc4db09f9 0xc941a24bdb894e) (w 0x12a42f9849097bb 0x11142e2860e97bf 0x2f225f0c3d507ae 0x190c2664be381de))) (q (q (w 0x2f9e17f860897cb 0x2925f4c2ff0521 0x219a5f5c41500fa 0xc3c4e24bed861e) (w 0x18cc42d4bef8bda 0x2fc62c085aa90b7 0x16c25f9c1c10a6d 0xe6c2334bf58afa)) (q (w 0x13f45cf84f897ef 0x2fe619b82ca973f 0xc741a24bfb8b9a 0x2ffe320886697fb) (w 0x17b42ab86330c1d 0x300e11d85749803 0x1762602c63d0bb1 0x1741cd4c078c6e)))) (q (q (q (w 0x302e31a88409813 0x132a606c1af058d 0x14a46024c0f893a 0x2a9e2598aa69823) (w 0x62a609c49d099d 0xd2c47d4c158446 0xd3447dc4590692 0x30663d88c178696)) (q (w 0xa8a60dc1070525 0x11c460c4c1d859a 0xb340bf88a49833 0x307e18782a6914b) (w 0xd341a48ba7087d 0x2c0a5d3cc190f5a 0x2c0e31d83b70816 0x1b4a60cc83b0569))) (q (q (w 0x1f5c00c8013003a 0x28861988a209843 0x11b4234839515f9 0xe54044885e95fb) (w 0x308e03e812890bf 0x30960bf82810541 0xc242bd82630b55 0x98c0f54c278c2e)) (q (w 0x106c22c41eb8356 0xf4c23e83b49853 0x30b62bb851e9857 0x62a2ebc4770bad) (w 0x13e41108c2f807e 0x183c2e184fb1863 0x30ce31e855710ce 0x1434288823b0341))))) (q (q (q (q (w 0x30de26d87c0986b 0x30e606280cd0ca9 0x2f6a058c0af0161 0xbac08f4bdb885a) (w 0x30ee1978934823f 0x3bc61ec83b0565 0x8a41718208987f 0xa4a620c6130c1e)) (q (w 0xc0c30347b38f66 0xe3c200846e9887 0x149c61b4097812e 0x3cc51e81728803) (w 0x1a0c33f86510cd2 0xa4410a8608986f 0x13422c4c458606 0x1d32623c0f3056a))) (q (q (w 0x5445f44c4993ae 0x106c4e34c4b829a 0x313e07e86c0989b 0x1cca628c0d10e25) (w 0xe0c2884c5394de 0x52c484871298ab 0x53c62a4c578eaa 0x14c43994c5582a6)) (q (w 0x5346248c5994de 0x3745004c4982a6 0x276443282a29403 0xb3413f80fb01aa) (w 0x1b04081886890cb 0x1d242e78a0110ca 0x14ac3a884dd18aa 0x29bc20c8733059a)))) (q (q (q (w 0x31243a28c590b82 0x54c0a581510bc6 0xcbc16144dd84fe 0x52c152891903aa) (w 0x756166827f0eaa 0x35436081ad16d5 0x1d8413f82cd03aa 0x21963a28c5309ba)) (q (w 0x219406e81d518a5 0x75626e87610e8a 0x275a432c2cd18a5 0x1d22434c153029a) (w 0x149c3a88c5515ce 0x1d8413f88690e9a 0x314c0ea886509ba 0x137608082c683ab))) (q (q (w 0x21a43a2887b0e25 0xb340ea875d04fe 0x29bc3998c590e9a 0x82410d8a0a83ab) (w 0x5f401881ed065a 0x20640d68c510d82 0x1d540a582c713b2 0x1cce16681d504fe)) (q (w 0x313c0be803103d1 0x2bc16681d50582 0x1b0406b871283ab 0x2bc0ea82c300b2) (w 0x756166827f0e66 0x7a60d383330591 0x313a160c9bd0891 0x69c19982c901ee))))))) (q (q (q (q (q (q (w 0xa8c152817d18ae 0x7560ea82cd04fe 0x266a399c49d08ad 0x152c275474d836a) (w 0x215e42b845690cb 0xa920eac1d518a5 0x70416c48698b9a 0x266e2bb893490f7)) (q (w 0x26f60a8814f1125 0xe8a42fc06f10bd 0x14a45de4a6f87a2 0x15ac24e862c95cf) (w 0x313e1ec83769893 0x314631785c508dd 0x2f424bec64312f9 0x1cec5e8c151029e))) (q (q (w 0x154c3024c5383aa 0x15dc287875098af 0x53c31d862d0ad6 0x314c3a484c102a6) (w 0x26f43b08b71063a 0x2b5a0a7c1d50e76 0x225c2ba41d58356 0x2b5e1fd8936937b)) (q (w 0x312c39b4b718a36 0x2dc43e04c4b829e 0x316e2bb8b2c98a7 0x1cda2eec2d10bb9) (w 0x220262ec14f1262 0x54414a4c5f85ea 0x31860a78737029a 0x1122631c63f0bad)))) (q (q (q (w 0x9844c04c658b8a 0xfde1fb84d298cf 0x27c2634c5e90b81 0x316407e87511266) (w 0xf6c1bc86c118aa 0x112418e856b0072 0x16dc20c88250c3a 0x1cec62e87450eaa)) (q (w 0x19041f8475197a2 0x54c3a885c10bc2 0x1d740958113025e 0xa4417a80bf1896) (w 0x31843898151029a 0x5220a9c14f0e6e 0x82407e808b0666 0x1bcc03a807b0d82))) (q (q (w 0x44c08a8153093a 0x1cec17a812f0256 0x2fc3898bd10522 0x1d540a5815118c2) (w 0x22e0a78737029a 0xa4417a86330c25 0x54404587610bda 0x1cdc625875d029a)) (q (w 0x14a462d408b829e 0x54e29a8bbc8297 0x5340a8893b0529 0x54620b89a4829b) (w 0x16ca1f8c03f06ed 0x1d12360c55d0822 0x53c39b893108e2 0x1cdc0a6808b0e92))))) (q (q (q (q (w 0x31743a28427029e 0x1362045c08b0e92 0xd3c353414d869e 0x13661a786aa829f) (w 0x266a353c2cf13d9 0x18cc5f746ab8c66 0x1c4e07f885e8de7 0x30aa0f5c52b03d5)) (q (w 0x14ac0ea47378a76 0x1cee24a8a7083ab 0x309a3a2c3c11605 0xf2c54f47498a56) (w 0x1d562978c328ea3 0x2aaa3aec3cb14e9 0x59c11e4761892a 0x22b626b88ac90bf))) (q (q (w 0x185c53f85c51741 0x24c606d830f0c26 0x112249dc01d15b1 0x29fc30b85c51466) (w 0x266e06d830f10e2 0xb7c0548659113d 0x72414a82910466 0x66413988ab056a)) (q (w 0x83c148489f8116 0x664139889f0392 0x83c0118294841f 0x83e155879704e6) (w 0x2e3244fc16f0529 0xb442ec49ed8c76 0x29c62f788709467 0x235a53ac5351809)))) (q (q (q (w 0xf6430b4a9f8836 0x23662b588d89557 0x116256cc0ef12dd 0xe0c581c42301d2) (w 0x2fbe29a8a3297a3 0x143a613c4790999 0x8d411988a99152 0x30ae1c1850c8467)) (q (w 0x10645044c3389ae 0x315622a83a31897 0x2a4262cc0ef021d 0xc3430b4a918fe2) (w 0x31044fa4c5b8abe 0x12a444d857f0452 0x2184307855d1522 0x17b43a787f1154e))) (q (q (w 0x318602281a098bb 0x1292635c0e908ad 0x202c636c6910d8a 0x10b42374c6f8f96) (w 0x3c413d82b498e3 0x1254474843a98e7 0x181c0158ab298eb 0x2ace045843d0876)) (q (w 0x5d263bc3e5074d 0x30c5284c79841a 0x43c10680c90196 0x22c03681cd0396) (w 0x31ee0778c1894a3 0x9542c0839700bd 0x4c00e86f4872f 0x133263ec70b0032)))))) (q (q (q (q (q (w 0x12bc23743f787ee 0x320620884ce98ff 0x3072641c4710889 0xc043034c1d84fe) (w 0x17a424f861c990b 0x322641a861e990f 0x22c24f84a10cbd 0x20a613a88289917)) (q (w 0x3236209840d0025 0x1122647c63514cd 0x22c4714c918b92 0x265e045899691c7) (w 0x28523dbc08b0f6d 0x22c4194a158116 0x191604586449067 0x1922005c08b0015))) (q (q (w 0x22c44e46498116 0x19560458654913b 0x1942325c08b0c95 0x22c34146518116) (w 0x1a1604586848d07 0x193a33fc08b0cfd 0x22c33d464f8116 0x7e604581f88cf7)) (q (w 0x19724b8c08b12e1 0x22c32f465d8116 0x2ad60458ab48cbf 0x33a24dc08b0935) (w 0x22c2aa40cf8116 0x286e0458a1a8aab 0xda258ec08b1639 0x22c5af43698116)))) (q (q (q (w 0x1ece04587b296bf 0x30da61cc08b1871 0x34c366408b8116 0x177629985dc986f) (w 0x68a649c63d17dd 0x1a0a64ac6510cee 0xe1c2884c978ca2 0x326e32586e29933)) (q (w 0x136c0d785270a35 0x5cc328866c993b 0x19fc33981a0993f 0x328632a83b48343) (w 0x328e15a85bd0a1d 0x183a652c1670529 0x32c3904ca78b8e 0x8ac114812e9953))) (q (q (w 0x23de0ab88f69957 0x1af424b4cad8a3e 0xa464f4caf8d1e 0x140264fc2910526) (w 0xdfc22a4cb1830e 0xb344784cb38942 0x6c41ca851c996b 0x32e611a8572996f)) (q (w 0x280265dc35b1941 0x3742244a01859a 0x1cec44e843e997b 0x26aa65fc7bd0a72) (w 0x3bc15949ab8322 0x15243084cc184e6 0x6442904cc38a86 0x331e0298936998b))))) (q (q (q (q (w 0x146a664c5010fe1 0x59c0e74ccb8a46 0x15140ee8b98999b 0x17428c41dd8a8e) (w 0x151c2a28b998a36 0x6e44ca8520999f 0x2022668c5470a8a 0x6644554cd39986)) (q (w 0xea40ae899299ab 0x264e2a38543039e 0x2fda66bc0cb021d 0x31ea5ddcbbb084e) (w 0x6640e64cd98332 0xb0c5ad82c499b7 0x33761be851e96b7 0x6bc66fc9770eed))) (q (q (w 0x151c2a2851b0322 0xb2c1be892e99c3 0x1854404492f8a42 0x339601e837699c7) (w 0x30be27d8c2f09f1 0xa9a673c0f108ad 0x10642e74ce985ea 0x3382675c5470a92)) (q (w 0x81466781bb04b2 0x333e2a285470a36 0x22ba670c0ef1851 0x3322676c05b00ae) (w 0x33262a1835906c2 0x2692677c19112ed 0x33c666785a50b46 0x11c43eb836111bd)))) (q (q (q (w 0x1fc43bb837d19e2 0x1482678cccf0a46 0x151c2a28cf119de 0x3282678c77704b2) (w 0xd74406849f01d2 0x2fe422a845907ca 0x235446f804100b6 0xdf449b827f19d6)) (q (w 0x6440b385210f1e 0x1b454981cd039e 0x151c29c83c10a8a 0x1f943bb82590f7a) (w 0x333c29187f119e2 0xbd417f8cd299e3 0x20345fe862899a7 0x9642a2854917ba))) (q (q (w 0x333c67887a50b46 0x15142a4896297fb 0x2072679cccf0b46 0x20341928cf59826) (w 0xbd4661880919e6 0x169467887a517fa 0x281a5fecccf0b46 0x1a52503c5470a8a)) (q (w 0xaa439580d701a2 0x18bc18e834505ea 0x6c412c85450a92 0x1a565fe81d103ae) (w 0x224a667c2710541 0x1a544068bdd123a 0x9640c881d703a2 0x28b45b941d197fa))))))))) (q (q (q (q (q (q (q (q (w 0x146a48ec0ef0d2b 0x7462a3854503a2 0xbd4671c2ff19c5 0x1524679c34519e3) (w 0x203267bc2590a86 0x152418e83250c5e 0x33dc3c74cf98a8a 0x338a0e8ccf903a2)) (q (w 0x33de17a85430a92 0xd4c1ca891d0fc9 0xdf43ac881b01a2 0x33dc3c782a90e56) (w 0x151c2a281dd0a42 0xd1417a81e103b2 0x33e412c8bfd03a2 0x776671878e83a3))) (q (q (w 0x320a3acc475126d 0x109c5be4ce3884e 0x11a6442846899ef 0x33e60e881010f49) (w 0x32c1b08cf11425 0x9fc238878f0fae 0x152467c8c0d08d2 0x1fc40f081af0a86)) (q (w 0x1e945038545193a 0x1e3a234cbfd03a2 0xb2413f831d19e6 0x24dc02d8cd119e3) (w 0x281c29081e108d2 0x15240e887a5035e 0x151c2a183c10a8a 0x334a0e8cbfd04b2)))) (q (q (q (w 0x188440683450c4a 0xb2413f831d0f1e 0x12745fe8259181a 0x3bc3d2446983a2) (w 0x115422d85b708d2 0xdf424e8bfd03c2 0x1f9402e81d105e2 0x151402e851b072a)) (q (w 0x14ac5fe44698a8e 0x334626081d08c4b 0x334440683251259 0x146c0c881d1093a) (w 0x334631285450a8e 0x281c0f08cf10a29 0x118466887a5035e 0xbc4234893708ba))) (q (q (w 0x9642a183c10a92 0x147a0e8c1d117fa 0x146222ec5450c4a 0x151c2a2845d03b2) (w 0x1c2a0e8c1d117fa 0xa3c22041d984da 0x1176191865e851f 0x271a230c453056d)) (q (w 0x85c275446981ca 0x40416442178426 0x189641288148a2b 0x281e13a82771429) (w 0x1fc420484d7163d 0xf2432585010d6a 0x66c0ae802d06b2 0x23540e681cf074a))))) (q (q (q (q (w 0x1ef42a1806d17a2 0x7443fd838304b2 0x1a442498c848d6b 0x27cc35983210cf6) (w 0xe0428587610812 0x57466483a50752 0x1b40e681cf032a 0x1ad43f284710fae)) (q (w 0x178c12c87bd0a72 0x11b25fec1d10ff6 0x2fda668c37d0202 0x33243eb84271772) (w 0x1e940ae8cd1074a 0x12c40368cdb039e 0x7443fd82590782 0xf0435a87e48783))) (q (q (w 0x16a4320880917fa 0x9bc2a28543082e 0x7643bb82050402 0x66453588928783) (w 0x22b61b088ac8d6b 0xc74535c0e50595 0x105c31d85a897ef 0x26625fec5430a8a)) (q (w 0x20324ccc38b01e6 0x76413783c117fa 0x19fa102c2050402 0x124c301426f8cd2) (w 0x168c10243c18bca 0x332619b899097fb 0x1152668c31d1745 0x25ec3eb8cf18836)))) (q (q (q (w 0x258a679c7e50706 0x2ff62a2854917fa 0xb3c3c7806d1999 0x14bc3f8877704b2) (w 0x2b943fd4cf9840a 0x33e43d24ae583a2 0x14bc3f8877715ca 0x7443fd82050706)) (q (w 0x11346098cf295cb 0x8142d285a315ca 0x3332572c1d10ff6 0x1b429787f104b2) (w 0x1e92609c2050eee 0x1e3c2ed82cf19b6 0x1f9423a806d1826 0x9643bb85a315ca))) (q (q (w 0x14d410281d10ff6 0x14543d245db840a 0x11ba28ac31d064a 0x333a442c101110a) (w 0x72417a878f02ba 0x9645ee889319aa 0x6645fe880d064a 0x7443fd81d90eee)) (q (w 0x2b940f082d895cb 0x2b962ed82050556 0x265c15380bf16dd 0xbe44f98c750f1e) (w 0x1f5c40485e305fe 0x173420c84270c22 0x1fec3de85430a92 0xbd45fe880d03a2)))))) (q (q (q (q (q (w 0x73a308c21302ba 0x173c3088c1380da 0x207417f878f04fe 0x152429b89c51012) (w 0x2b943d281d10a8e 0xbd410285a30eee 0x20342ed8259068a 0x9fc16d461197fa)) (q (w 0x145408082cb199f 0x20342ed8611063a 0x176e57287a517fa 0x150c2a4827f03b9) (w 0x14541a284dd05ea 0x81412c85db03c2 0x2b943d28bfd101a 0x7860ae8c1283bb))) (q (q (w 0xbd46618cf51011 0x11a4165831d068a 0x7443fd825919d6 0x7743f285a50b46) (w 0x13765fe880d040a 0x1fec28ac3831239 0xc940e881dd0fca 0x2ff440684dd0f4a)) (q (w 0x1ad4230892c89bb 0x26e2230c199064a 0x144c325861b0152 0xe0c1d281c500ce) (w 0x1fc433f84ff06b2 0x59c0af8321064e 0xa4c1a2815d02ca 0x9fc3c78cd30522)))) (q (q (q (w 0x1ddc2d184610f4a 0x1ef42a385430a72 0x7443fd820504b2 0x7743f28bfd101a) (w 0x7460ec84dd04e2 0x9640e8819119bd 0x178c30241d183b2 0x776328867683b3)) (q (w 0x2c6458e4205986a 0x15260ae829689bb 0x1c2a2d1c0cb1425 0x176e2d785a5882e) (w 0x190c0e885430a8a 0x1c2e0b382908c23 0x5243d2c0570735 0x2ff61b0843e95cb))) (q (q (w 0x2c72661c31d1981 0x62a669c0c70182 0x2ca42744cd58076 0xc0c50a4b2989da) (w 0xa4401080c105f6 0x5740c581cb052a 0x1ddc3de85390402 0x9d41484cdf8f1e)) (q (w 0x15142d285ac99d7 0x284a679c1d10a86 0x132a67ac0cb06c2 0x1eca67cc4b108e2) (w 0x15bc0358065021a 0x1f941c18c33074e 0x153c3de853919f2 0x33d43eb85e30c0a))))) (q (q (q (q (w 0x11fc40a4cfb85fe 0x33e465787e508fa 0x33d43eb8cfb163e 0x1ef429c82ff136e) (w 0x32fa67dc4d71626 0x1ac032810d0702 0x32fe1b083a90746 0x1ac032849f1941)) (q (w 0x30cc1d38c550ada 0x33e43f2838317a2 0x1cac65f87d701b6 0x135c58987bd0a72) (w 0x19b40b84cbf8f1e 0x33fe2498ac299fb 0x127c22a4d0186c2 0x1f94681c3830842))) (q (q (w 0x1a4468087d719f2 0x32fc58f84090d66 0x1fc426b8b1319f6 0x168429585310ff6) (w 0x20343de853919e6 0x193c36b4cbf8c76 0xa4c13b865c99e7 0x32c1b1882b021e)) (q (w 0xe0c3f28cf90fae 0x1ef446a83a9070e 0x2854288465d80da 0xd8c0af85bd04ee) (w 0x20a414b8293073e 0x1ef429c80cb0b46 0x9d412e8a1499f7 0x337c0e581cf0042)))) (q (q (q (w 0xd6427f815d0316 0x1f941c18bd1074a 0x197467d87d719f2 0x14e4100828905fe) (w 0x1b43de85470a86 0x142c0e542018eee 0xd0427f89f302ba 0x23541d4899306b2)) (q (w 0x197603685470a86 0x10243598cff0d21 0x1ef429c839f0702 0x15b42498aac873f) (w 0xd0c4f989b70c0a 0x5740e7834104ba 0xe7c1d2835909fe 0x151c2a185390ec2))) (q (q (w 0xe7e26f85e30f7a 0x127c4c9ccaf136d 0x73c65984550686 0x13fc224815d0832) (w 0xe0c1d283590792 0x1f5c06d8cf90fca 0x8043c7865d073e 0x14e428185370e56)) (q (w 0x1b430887bd0a8e 0x20343bb85a50b5a 0x8062a1854503a2 0x58e0b1825d039d) (w 0x25dc6578343136d 0x14844718191093e 0x1f5c67c87e506fe 0xea451d837d06ba))))))) (q (q (q (q (q (q (w 0x1ef42a3853911aa 0x1fc403681630bc6 0x7442d687fb0a46 0xe7e2d285430a8a) (w 0xf8c2a3ca630811 0x340432ec8df0c23 0x1cae3de853906c2 0x1e3e204849f14c5)) (q (w 0x14e63de853911c6 0x14e41f383e50c39 0x1cac3eb8cf90fca 0x1fc40b1839f0eba) (w 0x16b410087fb0a46 0x32fc3bb806d0b4a 0x151431d880d0bc6 0x2552100c1d10a86))) (q (q (w 0xe7e215828701ee 0x14e60b4836b09d9 0x16960cd838b13c9 0x150c2a282010bb5) (w 0x1904404420183a2 0x150c2a285db0402 0xc8455241d183a2 0x150e11d86848403)) (q (w 0x192a2a2c06d0751 0x180a2edc67f032e 0x1952395c5e508fa 0x18123bbc0e901da) (w 0x20623dec5e705f6 0x8c32547d7859a 0x1fc602d89368fcb 0x1fee34986bf0931)))) (q (q (q (w 0x24f2404c3850c95 0x20360778047008a 0x68c4aac67b0ce1 0x32fe080895c94c7) (w 0x337e19383210d05 0xed267dc41b18e9 0x64415b4d0587d6 0x34262da850e9a0f)) (q (w 0x70e1a281c31155 0x143a4ccc19f1331 0x3262685c237047e 0xd41bb4c998336) (w 0x135c10781ca9a1b 0x15c0a1420f82ce 0x3446066864a9a1f 0x344e03180ed021d))) (q (q (w 0x323a68ac04d0399 0xfa422c4c8f896e 0x346631a8a169a2f 0x1ddc32a838b08b1) (w 0x347623e8ac29a37 0x52402a824d0379 0x2e5268fcbf9066e 0x19044384d21820e)) (q (w 0x1ffc5c488009a47 0x2fe43984b898e4e 0x1a042e04d258e36 0x2a120fbc54103ee) (w 0x243a340c3b5093e 0x12042e0490f8c82 0x347e25b8d1e9a4f 0x1154694c3eb15fd))))) (q (q (q (q (w 0x12d45a14d2b8942 0xc3c5388c2710ea 0x12625a1c1d10c82 0x11543bb8b6f0d86) (w 0x10fc1e7834908b2 0x1262696c41b087a 0x106c5fe4d2f8762 0x34ce25b89ec9a63)) (q (w 0x195422c80631a29 0xd2c47d4d158eee 0xcdc31d862c91f7 0x2a9269ac577096e) (w 0x2a9666f84a11972 0x29ca0fbc53f03ed 0x34de354867f0926 0x34e624985e50c0d))) (q (q (w 0xdfc32a86b90811 0xd843a888df070a 0x23ec06180c91476 0x11f424d48fb8836) (w 0x235c1c287511546 0x32420d8a3b06c2 0x41c22c849b87d2 0x23ec6984d3b8836)) (q (w 0x7d469b877a91f7 0xc3c54c4d3783e2 0x34f668083b49533 0x1da420d845506fe) (w 0x1da469e4d3f8eea 0x34fc2298c770eea 0x1ddc54c877b0e76 0x2fc26f85d10212)))) (q (q (q (w 0x34c406487170ed2 0x174454c4c7791f6 0x34f632a8d3c9533 0x34f269fc54f0c09) (w 0x2a643bd873b070a 0x31dc40f845907d2 0x32405f84df0836 0x1c5c3ba87690186)) (q (w 0x34f247dc8fb1a62 0xd8424d87511546 0x30c06483e91476 0xadc1a081cc8937) (w 0x34c424d819700c6 0x207c20d8b7316ee 0x8c40d2419781de 0x1a3a24dc1cb039e))) (q (q (w 0x126469686bd07d2 0x10f421f83cf16de 0x18c0874a998836 0x72a63bc7770caa) (w 0x3b40318459009a 0x34b635e849880c7 0x17040ba81f10d19 0x19c433684810936)) (q (w 0x53c036837f16be 0x3bc3bb86490ca2 0x11541a580ed01d2 0x19045f64d41879e) (w 0x34945fc87f717db 0x1bcc3d54d2584fe 0x1bce692879f0e36 0x8c4339825d0cfd)))))) (q (q (q (q (q (w 0xb40e5849b039e 0x2a045428d41004e 0x3502692c0ed01de 0x3a4077800b03ee) (w 0x350622a834b01da 0x315a6a1c38306c6 0x1a3c32f86d70bce 0x9fc5fc4c578926)) (q (w 0x18126a2c7a91026 0x350c21f4d478bce 0x106c22a8289087a 0x7bc0d24d43903e) (w 0x126c63c8175039a 0x19c43368383034b 0x32408486490ca2 0x3bc47d82891a86))) (q (q (w 0xd2c40f80ed01d2 0x35020f7c41b08aa 0xed26a0c4550706 0x2c0fb88d507ca) (w 0x3a407783490eee 0x296c3474d4388a6 0x1af41a086f30942 0x34b252dc5fb0932)) (q (w 0xb8262bc68f18ae 0x1b5c330864f015a 0x16f42da86050aa6 0xfbc250850d1a8a) (w 0x9741a08a4b18ae 0x114c0728a5b0686 0x3bc1a482310322 0x9c01681cf0396)))) (q (q (q (w 0x2dbc68983cf1a86 0x10f414488fb087e 0x351252dc1ef0836 0x154c33d8d470de6) (w 0x1a44250834304ba 0x19c433a86ad03ee 0x3941a48a5b0936 0x8c40c880e901de)) (q (w 0x9c01681cf0396 0x344c21e83cf1a86 0xa2447d81ef16de 0x19d64b7841b087e) (w 0x31e403146ad820e 0x1bce3378d150caa 0x19ac005817500c5 0x15120f9c1f303ee))) (q (q (w 0x7cc1da81f78796 0x3240618b950de6 0x11641f4828911f6 0x7bc23e841b0d5a) (w 0x7da0f9c6750872 0x2ed2335c6750872 0x19ac1da85410a7a 0x1b3c22c83e9094a)) (q (w 0x30c3568b950de6 0xa2447d86750192 0x7cc0f7847d0836 0xc3c2f6873083e7) (w 0x692335c8671676 0x192432886710cda 0x6960368383070a 0x116252dc35b0769))))) (q (q (q (q (w 0x3240618b95034a 0x14f452d41a58836 0x2e5424f83251912 0x296e20d845907d2) (w 0x9e455a8b23039d 0x53c32885c104e2 0x12140368383070a 0xb6452d84a50766)) (q (w 0x2fc2e881a50556 0x1b3c0f7845907d2 0x30c3568b950de6 0xa2447d86750192) (w 0x7be20d81f30876 0x7ce0e58c790399 0xe0c24c814f1a4d 0x1ddc32886c30d1a))) (q (q (w 0x3b407480ef079e 0x1da4144841b06c6 0x170428285728ceb 0xda41da86e104fa) (w 0x2bfc40e83eb047e 0x2a1433a85e30926 0x1dd43b488fb0512 0x115421e843f079e)) (q (w 0x3b407480ef0836 0x1b3213ec1ef103e 0x44c5ab89091722 0x347c0a281b9036a) (w 0x1df419b8bf9096e 0x1dc439a871704fa 0x1d9c13f80e511f6 0x7440f7881f01de)))) (q (q (q (w 0x45c0898b3e84fb 0x1bdc0a281b90826 0x132c19b8bf91a3e 0xf8425084790efa) (w 0x10d42e88777076a 0xf3c3ba8769089a 0x127420d843d087e 0x9fc13e80e516de)) (q (w 0x7440f780ef0ece 0x9f620d843f06c6 0xda622c83a1021d 0x10fc1b4827d0e2d) (w 0x10fa13ec1ef0836 0x9f21b4c41b06d2 0x323c69b43e1820e 0x127c2e0877d0d1a))) (q (q (w 0x192c0a683b5090a 0xe0c1c286510caa 0x1dd43b4841b0ece 0x8bc559450587d2) (w 0xa8c18789090ef6 0x12142e0827104f2 0x194432a814d076a 0xaac16c8383070a)) (q (w 0xa2420d85d10a0a 0xfa439a87750ed2 0x142c15b450583a2 0x1412356cc890ceb) (w 0x106c22c881f06b6 0x32405f88fb0872 0xf8413e87170186 0xe1432a450583de)))))))) (q (q (q (q (q (q (q (w 0x1dd43b488fb876a 0x2c8e23e845907d2 0x2c8c24a8b430ef5 0x10d42e885050876) (w 0x1c5c06180c9089a 0x106c1f0881f04fa 0x12dc61341ef83de 0x25dc11b834484fb)) (q (w 0x9d41458683156a 0x12641d984810b82 0x19440a68c770d86 0x19c41c1849b02be) (w 0x3b407483a10c92 0x3bc1e784550696 0x207c21f843d1a82 0x15044a0414d8836))) (q (q (w 0x124c5af828b8a76 0x34c46a0837f029a 0xf3c22a834b103e 0x53620d843d087e) (w 0x1dfc3c98c8f0f29 0x349428586228767 0xd041a182970766 0x10f440f80ef08aa)) (q (w 0x1be21f0c41b087e 0xa5c282c7951a66 0xf841a08343103a 0x9c01681cb039e) (w 0x106c21f814d06d6 0x5360f7881f020e 0x114c46a84791765 0x10d41b4849d089a)))) (q (q (q (w 0x34ea1f0c14d0ba2 0x1a32591c0cb0f02 0x1704031868d8ca2 0x10ec53984e109ce) (w 0x106c23e84850e56 0x2ad455284a4967f 0x345436486e104ba 0x1a4c34886a51a36)) (q (w 0x11641f48b3f076a 0x65c591873b020e 0x1e343c080c30836 0x7dc21d41978196) (w 0x41c0cb81a483ef 0x7dc1da41a58196 0xfa4077849f14b6 0x309a0fbc41b16e6))) (q (q (w 0x1e5431a849d086a 0x17443c981a503ee 0x65c379878d089a 0x106c06180cb0f02) (w 0x178c67d83b483ef 0x532349c49f0942 0x6961f081ef034a 0xe14559819314a1)) (q (w 0x129423e848514e6 0x6940778b7307d2 0x1b3c3c681f70d26 0x1e040a681970de6) (w 0xf8406181ef0196 0x128462b41978836 0x213c12e83430f2a 0x143bf878d05b6))))) (q (q (q (q (w 0xf3c0a68c5916de 0x43c072836b087a 0x72c0e782310322 0x106c064843f005a) (w 0x65c03485d103de 0x141a18296800b 0x1a421f802d039e 0x1620d81970192)) (q (w 0xd2c3bb837f0769 0xbf40b5829680d3 0x188c2408d04829b 0x23120cbccdf0c42) (w 0x323c429877b04e2 0x1dcc18e86fe834b 0x65c1c186210416 0x1ddc03486510902))) (q (q (w 0x3941e787750ed2 0x3bc3b380ed01d2 0xcfc495406983a2 0x1a4016891b052e) (w 0x10fc16d81a50efa 0x11543b280cb087a 0x3bc3b380e50836 0x142e881ef103e)) (q (w 0xa5c17f849880d3 0x1a3c3bb86bd005a 0x6943be84a1076a 0xda407280ef0ece) (w 0xf3c3ba876905b6 0x2dbc20d843d087e 0x143b280cb00d2 0x2ff2034c5d103de)))) (q (q (q (w 0xc0469f41978196 0x161419c8934834b 0x7de31d8c2683df 0x32821f0c2f91a8d) (w 0x1472240c36306fe 0x2a6c16246f38372 0x8c547484f8bc2 0x8c01481ce926b)) (q (w 0x1c6c31a88708047 0x151c1d44a518bda 0x150429f85c094b7 0x2a96338849a951f) (w 0x2ace0af82fd052d 0x73a591c5e90769 0xfac3fd4b3f8422 0x2d0e31086230bd2))) (q (q (w 0x59c139815f104d 0x2e46044805e904f 0x2fe62f582df0c41 0x315e291857713e1) (w 0x31de3cf8c8f0fed 0x126435e837f0d1d 0x124c35446bd879e 0xbec6754c79892a)) (q (w 0x34161d58d2e99d7 0x152617a854913ed 0x34562ab8bff0c82 0x15262ab854910cd) (w 0x1202692c043074d 0x3052240c35b070a 0x55c1614c15806e 0x15dc6654d2d82b2)))))) (q (q (q (q (q (w 0x19c1d24ccb89b6 0x6642894d2f870a 0x34ee2e184f89a6f 0x13e269fc58514c9) (w 0x3c45144d418a46 0x202c66587f89453 0xf941d14d438fde 0x350626d8d409a8b)) (q (w 0x35263c4878b108a 0x1bfa104c1d10411 0x74447a46ff83a2 0x22ce0e888b291eb) (w 0x2422184c1d10611 0x744499490983a2 0x23360e888cc9267 0x21ca426c1d11099))) (q (q (w 0x744197487383a2 0x22860e888a0865f 0x4a4fcc1d113f1 0x74400c401383a2) (w 0x760e8801c8033 0x216a560c1d11581 0x744567485b83a2 0x2b860e88ae0959f)) (q (w 0x2c2a56dc1d115b5 0x7445804b0b83a2 0xfce0e883f29603 0x30ea620c1d11881) (w 0x7443a44c3b83a2 0x32360e88c8c8e93 0x32b249dc1d11275 0x74447b4cad83a2)))) (q (q (q (w 0x23de13c85c083a3 0x1d3c3b18ccb0ea5 0x179c47b4d4b82ae 0x353600986ee91ef) (w 0x1a0a6a7c0fd0591 0x7040024d518646 0x8ec11b89f2800b 0x35561b08aa29aa7)) (q (w 0x355e009801d0dd5 0x1b526accb8f0df5 0x643764d5b803a 0x10f26aec013003a) (w 0x35863ca8d5f8196 0x35126b1c273188d 0x646a64d4587d2 0x156c27d4d4d803a))) (q (q (w 0x359e298817b1acb 0x35a60ac81550549 0x1d0a6b5c55b0a01 0x74366474385ea) (w 0xce45c24d6d8026 0x35be19c8208970b 0x5ca6b8c6591869 0x2f9c3d44d7389ce)) (q (w 0xcfc41a4d758efe 0x10ec1e88cfb0c12 0x16e41484d778836 0x35ee16680689af3) (w 0x53a6bec79718d9 0xc8c27085090d0a 0x2ac5148c730b82 0x35de0778d7698e7))))) (q (q (q (q (w 0xf9422c8109074d 0x106c6be8d7f87d2 0x5fc4bf4d7d966a 0x152c17a8a9f0f3e) (w 0x2fc6be872b1a72 0x106c21d8359166a 0xfa45b9497f80d2 0x34f42a94d7d8836)) (q (w 0xadc026864b0db6 0x3bc22c8c73067e 0x12143958d39190a 0x25fc639cd7d18da) (w 0x106c21d802b0f2e 0x10ec1ad8a73166a 0x149c5ec497f8836 0x5fc1c187ff17b3))) (q (q (w 0x10ec1ac8a9f0fea 0x1ea4002877b16e6 0x356a4bfc41b12fe 0x1e8269ec0130032) (w 0xfbc280850d0a4e 0x139c636879f07d2 0x16e42da829102ba 0xbfc2a586071a72)) (q (w 0x143b3877f1aea 0x25fc21d83590f2e 0xac6394d5b8836 0x29cc20d843d0876) (w 0x35d2639c7971ab6 0x10ec63983d11aee 0xd12639c41b12fe 0x327e1488c9f041a)))) (q (q (q (w 0x356e17b82fd0d05 0x31cc6bac0cb0f25 0x25fe20d897f087a 0x106c52c8d7f18d9) (w 0x18ec1f94a59966a 0x182417a82a902ee 0xd9c1e88d690fee 0x127403488a514b2)) (q (w 0x106c21d8b35017e 0x18264bf8d7b04fe 0x237252cc0f70da1 0x9fc6bd8609090a) (w 0x121659a80bf12fe 0x106c21d84df11c1 0x18262428b350196 0x114c20089c70f15))) (q (q (w 0x114e3c4841b06fa 0x1824229810708b1 0x106c4bf80690196 0x181a229c485166a) (w 0x2fc59a44859af2 0x25fc54f87f5114a 0x182600284530ef6 0x114c3048d5f0f25)) (q (w 0x2f6439344538836 0x21c4392817f0706 0x106c5b985ed0c6a 0x10ec1ac845314a2) (w 0x271c0d146098836 0xad432883230cee 0xa9c1388c470566 0x1cc4077817f061e))))))) (q (q (q (q (q (q (w 0x18243cb87ab0fee 0x10ec05f802b0186 0x1420d8a9f087a 0xfca304c06908a6) (w 0x246439881550c6a 0x10f405f8879054a 0x106c304827f1af6 0x11621f9c453093a)) (q (w 0x2e1a304c0f3070a 0x18d461348a58672 0x12742e8844d086a 0x25fe065878891bb) (w 0x106c1f988dd1ac1 0x15ac31643f388a6 0x212e184884a88a7 0x1d403e80190dd5))) (q (q (w 0x17440fb48dd8df6 0x29462268435093a 0x31b259ac17f17b1 0xfa41f9847d092a) (w 0x23404d4b8799c2 0x212e31a884a97b3 0x311e1f9847d18d9 0x31ce1be84011175)) (q (w 0x358613182690411 0x5ca6bbc0ef06d1 0x191427382150cce 0xa5c2dc802d0c0a) (w 0x3b407485a30526 0x8226bcc0050196 0x23fc6bec333065a 0x211c0c887f70592)))) (q (q (q (w 0x39460688010a26 0x1d8c1f483ef08b2 0x135c61a4d7f84fe 0x35ec6bf8c6e986b) (w 0x1df423e841b0f2a 0xfcc3988495000a 0x20026c0ca510f56 0x35e468b4d838802)) (q (w 0x12543e5841b188e 0x360452882ff07e6 0x2e1e52887cb170e 0x1fec623c3cf087d) (w 0x106c43c8d7f017e 0x143be83f308fa 0x29445c388130f96 0x29443d587311af6))) (q (q (w 0xdac68a87f69a2f 0x1f2c5c388131532 0x32c21f835914a2 0x294468b87950836) (w 0x1b6402086489533 0x1f2c25281130d8a 0x1c44097812b00ea 0x32c3988795061e)) (q (w 0x35dc05f80c90186 0xfcc23e8ce107d2 0x2a645288b871026 0x2946077881e87e7) (w 0x32d254cc6711869 0x6400f4b8782ee 0x185a65ac013003a 0x113413e4d178442))))) (q (q (q (q (w 0x35de21a827d8c76 0x12dc0fb4d798ba2 0xbf40b582909aff 0x2296452884a9b03) (w 0x22926c2cc790875 0x35b2452c635096e 0x646ab4d6d8032 0x30341c188009aaf)) (q (w 0x3943ca8d7b04fe 0x29443d580050efa 0xfcc40f841b08aa 0x360c4b94d879af2) (w 0x32c21f837d0706 0x29443d584551b0e 0x143be83f30836 0x9fc60643f39af2))) (q (q (w 0x35e64e08208981b 0x68a6c1c15d09f9 0xd8c1d24d87846e 0x362e2e582c29b13) (w 0x16aa6a7c1ad1a9d 0x21163c488450a62 0x36360d18679155d 0xadc285823b009a)) (q (w 0x363e20d84591912 0x1fea65dc3631975 0x8ec6c64d918796 0x188c49683eb0a16) (w 0x11540258005064a 0x36361f9881f0836 0x364e06180c90ca9 0x26ce18786411365)))) (q (q (q (w 0x30343ff88790e4d 0xf2c08683a890f3 0x12046c9843b076a 0x127c20d80c3070a) (w 0xda41f9834b0942 0x32ea606c41b08b2 0x365e21f8d958692 0x3a40768d99820e)) (q (w 0x128424f841b181a 0x146c74c0d87e6 0x3bc1f983250942 0x366e1e583a29b1f) (w 0xe1422c80430749 0x36761e583a88087 0x124c1da80c90eed 0x11541a585e319f6))) (q (q (w 0x207c20d843f0876 0x26cc3d44d9f87e6 0x10fc05f88790e36 0x132c25a88dc90f3) (w 0x4bc20381170226 0x42418783a90256 0x21e46bd871b0f52 0x1744226847901ca)) (q (w 0x106c21f80bf086a 0x115440f83831b3e 0x21e61f9841b1966 0x1ddc346814f18d1) (w 0x3a41b183610902 0x2a14034838310f2 0x106c22a804b0696 0x1a61f98c0d103e)))))) (q (q (q (q (q (w 0x115457f83eb1b3d 0x1a20a7c3f30836 0x1e4a034cc0d1b1a 0x364c26686930c82) (w 0x113421a804308f2 0x1a424e87810ba2 0x10e20d83f3087e 0xed4639877708b1)) (q (w 0x106c1b1835b11c2 0x127c25080430f02 0xfcc00287650efe 0x1354290404380d2) (w 0x17a464385c10ad6 0x22ec1e581af16be 0x11541be87810752 0x364c34686c31a0a))) (q (q (w 0x53c05480c90212 0x1d943c0843f0876 0x2a14034877f000a 0x207c20d84550096) (w 0x2382054c3f30086 0x10c22a80a918e6 0x1a43b2841b0efe 0x363c6c64043800a)) (q (w 0x106c5bc40438086 0x163428f40698086 0x53e10a82908153 0x1a3630f8cb90689) (w 0x1904349c40b099d 0x35f446d820890f3 0x237652b834491b7 0xa5c10a802d1ae5)))) (q (q (q (w 0x31e24d9c2ff0c0a 0x10ec06280cd0c96 0x19a44d94b79887e 0x2de42f1843918f2) (w 0x11540258aff07d6 0x325a4d9c41b16f6 0x310c5fc80c5019a 0x8fc4d989b7087a)) (q (w 0x207c22a8aff0096 0x106c2f1881d16f6 0x303402183f3000a 0x14c42ab8d3a9367) (w 0x2abc6434b799676 0x2d0c35e83270eee 0xe0c1b183cf0692 0x106c22a83f31966))) (q (q (w 0x1a44d98c0d103e 0xfce17a829280d3 0x10c034841b1abd 0xa4c10981728087) (w 0x143c3fc4069852a 0x14fc29e8191035e 0x1fbc1b084e88d7b 0x14ec61587f90802)) (q (w 0x10c3ba853f0a7a 0x2cd43f749b3800a 0x14f461587f906c2 0x1402187750a7e) (w 0x2e2c3f74b3586b2 0x2d0e05f84391546 0x2d0c59acb35087d 0x14ec302860305ea))))) (q (q (q (q (w 0x9c400287750f1a 0x14fc20d85410b82 0x29a43f74b438086 0x1ca25c5c15d02fe) (w 0x2cd405f82a7061e 0x17041388b43100e 0x2e2c29f841b0a82 0x10c00287750f1a)) (q (w 0xdf45358458966b 0x1e8c35e82711366 0x106c2a085c104e6 0x143ba8b350a7e) (w 0x202c30f831d0086 0x2504403853d191e 0x106c2e082730f46 0x14ec2a08b350a7e))) (q (q (w 0x24043ad40058086 0x2c92021c1550e72 0xa8c48c89091afa 0x3dc3e2490184fe) (w 0x2dc428e49b381fa 0x7a592c52d14d7 0x10c4804b3581ee 0x24245c34901800a)) (q (w 0x26cc16483331afa 0x34406b87c5035a 0x2406002875b1202 0x240648080050e59) (w 0x24045a1c64317dd 0x2cae26a8b2a9203 0x2dc615188a112bd 0x24040028b430f21)))) (q (q (q (w 0x2e1e31f8a329203 0x17625c5c63f0c25 0x5ec4944bf98a5a 0xb441668790981b) (w 0x1c32480c0051202 0x16842654c4384c2 0x31a650882a08b43 0x792639c57b0a35)) (q (w 0xd8426685a11422 0x143ad89091886 0x9c42de819118d2 0xc6c24e82b3056e) (w 0x10d41b0847901de 0x143d38325089a 0x1686002872d1202 0x284620684130f75))) (q (q (w 0x310e0028d771021 0x288610488d31441 0x134a2d0c5a11885 0x32e631d8c69882e) (w 0x11e469dc64118d1 0x2b426afc44d086a 0x1c32568c5ef096a 0x144078d5f9abe)) (q (w 0x35de25a87ba9ae7 0x348c3208ad1184d 0x12d443c4ad1861e 0x16862d08d729af7) (w 0x7940e889c70ff9 0x2424182830b04c6 0x1443e24d738eb6 0x358406881ed03ca)))))))))) (q (q (q (q (w 0x35cc61282a91036 0x1cb40bf875b0a62 0x7b600287f30836 0x7b240dc3cd0745) (w 0x240400287a701de 0x1bc52041ed8b42 0x29063208b3a8b43 0x30962ab853109f5)) (q (w 0x177a6b9c5650411 0x28826c6c5350c86 0xe0c1d14a219212 0x13f462784fa9b1f) (w 0x7b43218bca9b3f 0x260e29a898283db 0xed25e5c31d1321 0xc3c3934da19b26))) (q (q (w 0x313a4cfc0bf133e 0x313e27e84fb007a 0x16826d1c3271039 0xc9415b45a184ce) (w 0x340c74da581de 0x31344c2878a831f 0x1e44480877f01de 0x31320f6c1ed000a)) (q (w 0x2ecc6c74da781de 0x113421a847906c2 0x1e9c077881f093a 0x7b416980051202) (w 0x24dc02d8d0e9767 0x10443dd851f022e 0x644265840b0b22 0x11e439684cd1b4a)))) (q (q (q (w 0x207c24e844d086a 0x1ff4295800501de 0x1448087a71766 0xb4c3f981ed05a6) (w 0x310a5d9c00503da 0x21c43964c4385a6 0x310a687c5ed0c6a 0x79a5d9c1ed1766)) (q (w 0x169c20885011a1a 0x14c461384cb0b3a 0x113421a859d88f2 0xc6c13e88108b4f) (w 0x20440c88da484fb 0x10d422681f70b3a 0xb4c002849d02fe 0x9f400282d30f4e))) (q (q (w 0x1416987a7086a 0xadc0c885a684fb 0x16760bf849d01de 0x207a2d3cd0f1021) (w 0x169a2cec0ef0b3a 0x14407859d064a 0xb4c3d38bb304fa 0x7b600281ed1202)) (q (w 0x364c1da837f0749 0x1254086841b0c12 0x1e5c13ec4390926 0x26840f689010efe) (w 0x7b43c48a9f03da 0xb3b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8120885333),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,85771705958532),(17,26391030702085),(23,936845489248256133),(33,824248351939559476),(49,391858250309730311),(52,88255274419400942389723140),(66,108313439240333),(69,1182075622925584638699248678375628351238979588),(75,571993285661066193087746924678),(84,8744801653059497803942),(86,155037179535383),(88,122055791108238),(103,25389877416323669033009156),(140,1126021967331434643),(143,981889732597473426),(153,1004389038701052044),(156,7674705805214861066376),(165,140204444541154),(166,55528894341140),(167,490925348289396781),(168,140751985631377),(169,16711868585),(177,55528357437448),(184,10773132750418941878276),(185,10773348923201055662084),(186,10773348927599370608644),(197,810742502202318980),(198,1026915284316102788),(199,1026919682631049351),(203,55531042127925),(208,262460819745340580137078677510),(209,10847144907794660253702),(210,68727664844845),(221,819750800968704134),(222,1035923583082487942),(223,1035927981531652230),(225,2287666511357753499685),(232,1040433780048076967),(234,127006881996969),(236,69827377856572),(238,1328598175166021636),(240,11073355817),(244,828762948495548566),(245,1040432680737775752),(246,815244447125774388),(247,1153061709319823535),(249,88255274414892394825711620),(251,1148554259321241812),(252,1806001728584532012),(255,8412562077158187901096),(256,8523726907),(258,2089330846582459044890558647549956),(260,102266259734690),(263,32040334703960659788636198),(267,55531914371117),(271,1153052362061512877),(281,463901001477644326),(284,30239925592079),(286,30240126828564),(291,62871780360216891752513671),(296,8191282194922742087814),(311,1319612968828518444),(318,309517049787051114009142419477),(325,8389484597),(327,3394583752918373408805),(352,7859258812692656046116),(375,124258908332187),(376,14966907031),(388,1139514621251829917),(395,138551150149788),(397,69827377741879),(407,1148522920622260386),(410,1135011021691650204),(419,80273342496835),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(427,124804368744580),(436,47834460241940),(438,11953940565911115702276),(443,116561924366468),(444,125358017388676),(445,125358554259588),(454,12027736550504854511622),(459,591804859909034297331337461895),(460,140751851282566),(461,126457663250566),(462,1121522765616701574),(463,117110270566547),(473,810717210481180724),(474,15053020595190753755202),(476,923326993851793540),(478,932334193106534532),(480,68726725238869),(481,986377388634980484),(482,119860593524899),(496,8389492795),(502,38387453479846891496267846),(504,116561924366501),(505,103907406004244),(507,17181638863),(512,1040457421293019305),(530,14647120165776485146642),(537,981902380739747986),(539,4501446957881608257557),(553,1153061707239112815),(558,2150158270771006118244577152786476),(560,572013783363805225),(561,569517405619501529370367164550),(562,12950091770787864870978),(564,83020040822866),(576,262470492369558261266127536146),(578,563000534983155748),(589,88859811120683203371794438),(616,136904097595600),(620,216060880781411),(622,2150190453584585946954439795556356),(642,12080627764),(650,56630687809591),(668,454917444138770437),(673,15089936610131060293671),(674,5369266217),(675,3911115112128344326210),(676,9445872502352250314772),(681,1639370194458083372),(682,37480722140567033904218156),(692,1135037413527748780),(697,1648378493358686254),(698,1648386740299874350),(708,1144045712428351662),(718,68915007280539010163449908),(720,779215654804922503),(721,46733808074805),(722,463926292795170823),(747,140754200363221),(749,17613609726801645310645872814238875652),(750,1121522215793647785),(764,1144052860663316666),(772,47834259185671),(776,3911115112128210067522),(786,572013783833829438),(787,1153061709118496990),(802,1751936540138848260),(803,2751774756),(804,1769950938648330244),(805,1787965337157812228),(806,68725651447861),(807,1751958533056086060),(808,1823994134176776196),(809,3318039),(810,1842008532686258180),(811,7748447747163028619411),(812,56631425687559),(813,3350805),(814,32039854998554296671813673),(815,262470492037476332793191841836),(816,3186971),(817,3219739),(818,3350811),(820,3252517),(821,1153060608197173374),(823,3350821),(825,3252519),(826,4095641094161963606038),(828,3350823),(829,1769972931565568044),(830,14646976032994075500562),(831,1783483730447679532),(832,1010197459362744668474042761275),(833,1819512527466643500),(834,1842030525603495980),(836,3350833),(837,14499402080404399087634),(838,110621398517228526578942012),(839,14352044320389790793794),(840,14499618272979467206722),(841,17181688015),(842,391851654649405462),(844,3252549),(845,3318085),(848,3252551),(850,14942340130748496445506),(851,1121500773102297223),(852,14610298737421724516418),(853,140204712976574),(854,4685936904520669257750),(855,3318097),(858,572013782222954537),(859,3318109),(861,3318111),(862,100616656707691),(864,1153060608398696624),(869,80273342496875),(870,756685010740740136),(872,1026900988382969956),(873,954843394345042004),(874,1134987379439861884),(876,1143994578694602878),(882,963850593599782998),(885,819735405523927094),(886,1035908187637710950),(887,810728206269186100),(889,8560329705973257527431),(890,80274013601924),(895,8523251547150365327510),(901,454896551270432809),(905,1040449722765156487),(911,1153060607526371541),(917,68726725271643),(921,122601385639958),(923,15053034108739421585474),(925,68726255427661),(927,486444288650321940),(929,69219341984068278789578844),(930,1148556459015700687),(932,77380587570814081209483421),(934,8781695141208258961583),(936,55531042119757),(938,1139547610291798184),(940,1121515618052923526),(942,68726255394893),(944,68725181653069),(949,486444289657053225),(955,1842020080779714564),(961,454900949786730532),(967,314468810017979609205359345730),(971,1491011),(972,454900949786730537),(978,126457663250575),(983,138548934582325),(985,2150098844208105591415719610859524),(987,2150098844208105591415721020260358),(989,1117012568181407864),(990,68726724976693),(991,486444289120182308),(992,8560329705973257527465),(994,1116972980930379896),(996,77380587539276240172425372),(998,1153052362061684941),(1003,855784546662424726),(1010,14647012043646870560774),(1016,117661570228375),(1021,37480611536681379444654146),(1026,1153060609606918317),(1028,14647106646730057334788),(1030,47832446869511),(1034,56631157776466),(1035,828761848849604741),(1036,855785096552554646),(1037,59928551669828),(1038,69827377741886),(1039,51682885672982),(1040,67626139820100),(1041,563009333223923780),(1042,69825297276990),(1043,172881056005563541084963187352185109266436),(1044,46733271195701),(1045,46733271162933),(1046,32989040254996),(1047,1071984270166614182),(1048,1153061708313116883),(1049,2048766033420227578026672261546020),(1050,67624126308374),(1051,69825297047574),(1052,122609238179892),(1053,51682885394454),(1054,9445872506201884500116),(1055,34088551882774),(1056,140754603188460),(1057,846776246285262988),(1058,633897237842002364171157274676),(1059,60480052568134),(1060,1135011022027194523),(1061,1148557004878659741),(1062,9445881510652762488994),(1063,75866884406893704238850142),(1064,454914145604108324),(1065,1148519072331612310),(1066,118761685926038),(1067,572017632124526614),(1068,118761685950612),(1069,1148557008100040866),(1070,69827176415287),(1071,454893802491289620),(1072,17114833084),(1073,2875675),(1074,130298906689572),(1075,140754468774076),(1076,950360688592978068),(1077,846777897163399315),(1078,959370087072440467),(1079,55529901023268),(1080,1153060609606459549),(1081,105015844151461),(1082,140754468577468),(1083,8781695141206178586793),(1084,16980361423),(1085,136351858475049),(1086,7010591510958125162646),(1087,1153058409375244457),(1088,140754468438125),(1089,9445872507302470000848),(1090,8191322751510926254246),(1091,1139532766213980314),(1092,46733808001044),(1093,999919524336812174),(1094,1144045712428294318),(1095,572008835561537558),(1096,101166009729078),(1097,69822679760934),(1098,1017933926738911410),(1099,13540387581146570522690),(1100,274854729019115366590001463342),(1101,1153061709319880926),(1102,262468981064678267941168398340),(1103,454892702778163205),(1104,1139514621721690274),(1105,32989040255012),(1106,1148557004073312406),(1107,1126021967331868829),(1108,495452588020785190),(1109,34088551882790),(1110,463926292661051433),(1111,9371945888628964769934),(1112,486444291267928132),(1113,6789226077373598974100),(1114,1126024165750956215),(1115,1017933926738911415),(1116,454892702644117542),(1117,1035926876180766772),(1118,69827377856604),(1119,69822679785510),(1120,1139534965237235890),(1121,68725181440053),(1122,68723033915412),(1123,77380034150470326601253037),(1124,47832917008422),(1125,9445804950007913750701),(1126,77380550686333686760734924),(1127,140203706269883),(1128,833265998501306502),(1129,1148555905367113890),(1130,5369282601),(1131,55531511914578),(1132,1153049059767738449),(1133,67102135280663800927461526),(1134,572024227046588463),(1135,4698177577),(1136,1026919676791791668),(1137,38387896255756103330676780),(1138,1071984268623085677),(1139,1026920776303419446),(1140,563017029805252677),(1141,11275567113),(1142,819754093932625941),(1143,81919790981188),(1144,846777897297813668),(1145,1017928977325973682),(1146,571996610207115187458072174742),(1147,563003834994483255),(1148,46732935602212),(1149,2150158273491163044394182490865668),(1150,130300517498972),(1151,8449437548707872874653),(1152,824251646380515380),(1153,67623992074260),(1154,68726725247027),(1155,563009333827764284),(1156,851279847053607069),(1157,68725651431484),(1158,563000536661000252),(1159,1139510222534189204),(1160,140202431103133),(1161,382843355278901268),(1162,1121499673590669445),(1163,92370050818182),(1164,828761849185280148),(1165,46732801359908),(1166,47833453936695),(1167,71333560125763489279221905),(1168,1121499673590669476),(1169,9224227824150620029085),(1170,11275468809),(1171,1121500773102297238),(1172,9335097462319832473764),(1173,69825297104947),(1174,572008833883758630),(1175,4827785482278566801817606686490711),(1176,9445872502353392214173),(1177,918843738142515350),(1178,22542538678277),(1179,117661570228358),(1180,30240126844950),(1181,981897982156251301),(1182,391851654179504150),(1183,8560320698775009263749),(1184,68727664902197),(1185,454892702174330888),(1186,103364630315155),(1187,117661570228391),(1188,7674638263315883761806),(1189,68725651243059),(1190,563000534983155732),(1191,936843839980814476),(1192,55528894308390),(1193,1126024165952250003),(1194,1328620168083259436),(1195,113260906021007),(1196,120409140994196),(1197,81919790981202),(1198,122060220833942),(1199,76169374120719644240347284),(1200,140751851282599),(1201,140754603163886),(1202,9187550532977523704007),(1203,1153058409375260853),(1204,936857034120347781),(1205,67625669918740),(1206,1044961022799618212),(1207,2751643668),(1208,14647138180723541983236),(1209,1144039658134085701),(1210,1153052362061488304),(1211,3221561382),(1212,495452589698629654),(1213,140754200207544),(1214,16711868600),(1215,1026919677798555669),(1216,936845491261546632),(1217,16711614633),(1218,16711999672),(1219,1044962122512515238),(1220,1121523316177813670),(1221,846771848238760081),(1222,120411020517574),(1223,55531041751060),(1224,140754603163838),(1225,2576175536713438500976221296803900),(1226,896317493198864519),(1227,314470321470415540720478142508),(1228,56630687752199),(1229,9445872501803636400285),(1230,569516195697485668369336287366),(1231,5192923325714729875817512372305941),(1233,140752388292815),(1234,140751985631440),(1235,140751985631439),(1236,140752186966231),(1237,1071983720074371111),(1238,828762948695810071),(1239,136904701575352),(1240,8781474434586324025489),(1241,1116993323036344440),(1242,1040432681274720431),(1243,69827377725500),(1244,56631157776406),(1245,109408319979558),(1246,311994441502525245713119985710),(1247,846777897163235461),(1248,103366643654804),(1249,105014636109975),(1250,1153060609606852796),(1251,56630687973398),(1252,1044962122310688903),(1253,1022420481855627428),(1254,1022418282630906004),(1255,127008962560166),(1256,6789226075723526119559),(1257,999903582626168977),(1258,8449437547608159715461),(1259,55531914567716),(1260,828762948898250902),(1261,60480052568102),(1262,1017928977191755954),(1263,999900284628361366),(1264,96766755176584),(1265,846767450192248965),(1266,56631627399206),(1267,56631627538470),(1268,139104060145787),(1269,116558702747783),(1270,17114579089),(1271,17181638751),(1272,1071984270167023814),(1273,69827377872958),(1274,9445881505702812680354),(1275,9445872506202756776100),(1276,9445881505701738938530),(1277,1135032458745126981),(1278,125355601207437),(1279,139104932765880),(1280,7859137233649826865285),(1281,98966516506685),(1282,522466313918402277334697787524),(1283,2150190453584401461496005454520324),(1284,117112082432069),(1285,846777897163571333),(1286,8412562066711552172180),(1287,563009333827960868),(1288,1117012568382251128),(1289,382843355748802580),(1290,2150190453584585897409895756611588),(1291,1153061709319749822),(1292,77380587534761645697310888),(1293,1787965339640979460),(1294,64079746868077093224218708),(1295,495452590638030889),(1296,9408654724793481052317),(1297,137453652074653),(1298,139102919516317),(1299,118209647976595),(1300,47832917008403),(1301,4161200147),(1302,45633893752854),(1303,140754468438203),(1304,1026918033095172228),(1305,1153058409375260841),(1306,463924642386993193),(1307,7674638254518985359493),(1308,69822679752751),(1309,55531042111529),(1310,247725470047715335),(1311,1144034165945630846),(1312,16980590821),(1313,7674768869353539567749),(1314,9371972879435973804068),(1315,83418980840613072718594052),(1316,117112082825237),(1317,16912310332),(1318,8412674679793524318365),(1319,68725651243067),(1320,51682885673015),(1321,247724370938896392),(1322,1117010915222388856),(1323,69827176046639),(1324,8412539539365485903972),(1325,32039854985043497789702152),(1326,9150431836806961201300),(1327,37480722203628425615786028),(1328,13355319304),(1329,262474118076930293647676858374),(1330,140204713033950),(1331,1153061709319749815),(1332,7181475876),(1333,8560329705974331129990),(1334,30239858483222),(1335,59928753053766),(1336,1153060607526084765),(1337,8389361723),(1338,139104932528297),(1339,56631426277455),(1340,9445881511203122577584),(1341,59380540940356),(1342,55531578957860),(1343,9445872479811256221844),(1344,8523702366),(1345,51132660031496),(1346,8523595835),(1347,454917444675936324),(1348,56631627014151),(1349,563017030409003053),(1350,108312969494662),(1351,7181320242),(1352,1026940575633997924),(1353,55528558764037),(1354,2029367050631890780169),(1355,968391031027835037),(1356,118478530806414892184436742),(1357,105011884277854),(1358,968378385771675814),(1360,1783486482179801134),(1361,7181475908),(1362,118478493701241618152095750),(1363,140754603188431),(1364,113811265822860),(1365,1153060606586691772),(1366,269902968788186869195566759980),(1367,1837529677708247086),(1368,1153049061915754605),(1369,29140078370836),(1370,1819512527466668073),(1371,76473708635052092945629341),(1372,1044962122311065775),(1373,981902380337037398),(1374,1148548762098712766),(1375,999917878962077831),(1376,9408979010355669147810),(1377,50583642480708),(1378,55530034888709),(1379,56631627382820),(1380,463901000940683272),(1381,116004651442244),(1382,131400163344478),(1383,77380587552799684646371490),(1384,76473708639572735875588216),(1385,1153060608197230779),(1386,75264044833085625088704680),(1387,131406002446470),(1388,47832447131668),(1389,1026940575633998021),(1390,77380661366798129219485894),(1391,9445881505701806047394),(1392,77380661294716892325626013),(1393,1139547608681193629),(1394,8486502186286723874966),(1395,16711999703),(1396,1148536114828992693),(1397,103366442524835),(1398,1130504673687797908),(1399,999917328869679127),(1400,70126220933327874010955926),(1401,117110136283270),(1402,564557484106178380711255556244),(1403,936844939492442252),(1404,626461136084909589234153734276),(1405,70126220951332925597876358),(1406,69823657410009289765077124),(1407,69827377872990),(1408,77380661366798127675490449),(1409,5839044627),(1410,923341288241266833),(1411,140754603188429),(1412,114360954527884),(1413,64382089111547529435299997),(1414,792713258406576263),(1415,68916557090809215412502669),(1416,140204444549336),(1417,68726255534157),(1418,130307430326404),(1419,12027736550504988786756),(1420,56628540227631),(1421,463901001544548359),(1422,17614360195764928077450771906454241284),(1423,56631426162767),(1424,1765480330611507246),(1425,123315119627687931564097602),(1426,75264155684703894810968198),(1427,130300517253180),(1428,88255311515560969450618884),(1429,131406874075174),(1430,1121527164670107874),(1431,1144052860663316671),(1432,986372990856986758),(1433,140204444418232),(1434,824244503850303620),(1435,16980590828),(1436,122601385640006),(1437,140754468946149),(1438,55531042029576),(1439,490917101146767368),(1440,130298906689604),(1441,16711606441),(1442,120410819035284),(1443,1044961022799421613),(1444,140754200355000),(1445,1062977070912282788),(1446,140754200338616),(1447,140204444524728),(1448,1121526065091354820),(1449,824251100920053800),(1450,972895731307823254),(1451,6678478045741919027240),(1452,139104932896952),(1453,69520245219352135872135336),(1454,1153058409308528824),(1455,262471701406067351385574752260),(1456,56631627522084),(1457,14430150804),(1458,1035925232349929606),(1459,8449437547608159789189),(1460,7969961830873688367239),(1461,828762948696850567),(1462,59380540940324),(1463,52232909922324),(1464,472948712273240629038416101524),(1465,47834259308599),(1466,1712195),(1467,5839020087),(1468,1153060608197296297),(1469,5704802357),(1470,118761551708293),(1471,64383048373767858728108166),(1472,548905),(1473,8080525186881019019419),(1474,140754602934447),(1475,1139547610493149353),(1476,9445768893167844687974),(1477,139105000169660),(1478,17181687953),(1479,16980361361),(1480,7305658333200229924999),(1481,113812205592726),(1482,5839020054),(1483,9194487876),(1484,1071984270166999175),(1485,1153061708312993982),(1486,140754602811582),(1487,70126147164355531113824388),(1488,8744788132365077880980),(1489,140754603065534),(1490,140754468946125),(1491,1777731),(1492,548885),(1493,140204713124015),(1494,1139548161389797533),(1495,1153043564894740625),(1496,140754200355032),(1498,69827176546359),(1499,1153058409308528856),(1500,999917878962176135),(1501,75264118773202451481403598),(1502,16712007895),(1503,1139538264443338916),(1504,70126147164364328817426564),(1505,17114800344),(1506,16711999704),(1507,69822679760918),(1508,69822679785494),(1509,140754603163711),(1510,71335183677961894706487477),(1511,140751985573983),(1512,6912925715),(1513,139104127328388),(1514,17181958352),(1515,9445795942808658780335),(1516,792729751416569992),(1517,139102919516314),(1518,69823015346224),(1519,140202431103130),(1520,9445872495206566863053),(1521,69824827285557),(1522,16711925976),(1523,68726725247029),(1524,68723033915428),(1525,923334691171475592),(1526,139103590326429),(1527,140754199961769),(1528,9445795942808591663279),(1529,1117020816129425449),(1530,9445881511201579065520),(1531,824256599484260375),(1532,1153058409308160169),(1533,1148533915738488982),(1534,55531042127892),(1535,16980418748),(1536,17114833125),(1537,1648386740299874343),(1538,139104932921528),(1539,140204444549304),(1540,126457663250599),(1541,17114833132),(1542,9335097462319832473769),(1543,14497218655),(1544,139104932913336),(1545,3221561380),(1546,98967322140813),(1547,712771),(1548,423386197419933718),(1549,32988906012695),(1550,846777347407683732),(1551,9334867750697129189524),(1552,981901280825409620),(1553,923324245609709713),(1554,1139536614974103716),(1555,1153057858948612308),(1556,47834460635158),(1557,60480052543575),(1558,1148545463832068262),(1559,71335183677961894102401192),(1560,584377824689863841435209760933),(1561,60480052568151),(1562,88859848225856477404135430),(1563,64381498707634834069553192),(1564,15089819494550180372486),(1565,77380661434355418943291554),(1566,423386197889835030),(1567,51682885484599),(1568,9445872513896787853474),(1570,563000534513369133),(1571,418881500093194260),(1572,1153061705090981983),(1573,117107921150021),(1574,56630687997974),(1575,8560320698774942154901),(1576,77077802650529023699435670),(1577,574474002033391384641664237702),(1578,7858979559828005453894),(1579,140203236565190),(1580,47832446959624),(1581,140754468380845),(1582,1153061709319798884),(1583,140754467790909),(1584,10846928735012546469897),(1585,139104932921557),(1586,138003005079700),(1587,936844941103079560),(1588,17181638801),(1589,51682885648403),(1590,38085074455495893286748226),(1591,9371513495230343659596),(1592,999919528229519510),(1593,1044962122311000230),(1594,563017029335531597),(1595,1139536058506838070),(1596,119688268305299409180672066),(1597,51682885427238),(1598,119860593524880),(1599,1148536116573946006),(1600,17181688013),(1601,118211795894468),(1602,68727664771117),(1603,69826371084375),(1604,572017629976780822),(1605,2576128491667288936085707345477676),(1606,119860794368133),(1607,17114833079),(1608,124808865546388),(1609,139104932520105),(1610,252559716987521837668862312452),(1611,262463237744553761983627837444),(1612,56631425835015),(1613,1652857348336697348),(1614,1071983720276615337),(1615,2028404387190916764624879892971526),(1616,262470492037476332790507159556),(1617,495452587550883862),(1618,454892702778335252),(1619,140754468831411),(1620,116558701961237),(1621,130303739011220),(1622,71939646596761015184359593),(1623,32039965719555534293139522),(1624,8707908163811694452869),(1625,69824827506767),(1626,119860593524892),(1627,8560329705974398263431),(1628,17114529937),(1629,262470492295739758674184388614),(1630,959382182505652357),(1631,122060220833975),(1632,47832917008437),(1633,105009199374389),(1634,1071983720075411495),(1635,117661570228361),(1636,140754603163831),(1637,140203236565158),(1638,454892702644117512),(1639,1116994424695840936),(1640,140754603065407),(1641,17614360195764928077464284904494039061),(1642,810742502202318997),(1643,46732801130504),(1644,463922444504588329),(1645,463901001410486280),(1646,1071984270166507591),(1647,1819524075560099884),(1648,47834460635191),(1649,14430150852),(1650,116561924366485),(1651,423386199232012307),(1652,815249400095998013),(1653,68723436593188),(1654,9371945897975350673543),(1655,11207573545),(1656,51682885673030),(1657,1643872141999194156),(1658,55531041947701),(1659,118761685950597),(1660,14430150864),(1661,563017029469773901),(1662,14905203422929881440260),(1663,68725584339012),(1664,68726255476821),(1665,69825901322327),(1666,191323345494095),(1667,91813382119446),(1668,67627347927078),(1669,56631426015279),(1672,119989023840511190087385094),(1673,47831507435527),(1674,1139536612959887380),(1675,1153060608666869925),(1676,140204712902846),(1677,123616465476733269268643844),(1678,52232909922372),(1679,9408875406123427233942),(1680,5839020053),(1681,139104999612573),(1682,43985162919943),(1683,441403896880578610),(1684,572025878461669447),(1685,572025877991931983),(1686,104465954168995),(1687,47833319546887),(1688,55531176370196),(1689,2089105),(1690,17114652855),(1691,495452588557656105),(1692,68725584339004),(1693,16980312209),(1694,1135026966690889852),(1695,1148557008704356527),(1696,129757876101316),(1697,747666814557536356),(1698,6375989316),(1699,68726724984891),(1700,7231934393003637768244),(1701,89618654216292),(1702,981897982156111924),(1703,855785096552456327),(1704,14905446627756328017964),(1705,69827377356839),(1706,7181475925),(1707,981897982156128310),(1708,139103120572470),(1709,1819512527668027438),(1710,1035947774888738918),(1711,1139547053220356181),(1712,102266461036706),(1713,391858251249393671),(1714,1044961022799356068),(1715,125909249401001),(1716,101167217795220),(1717,1044961020786090148),(1718,981897982156013608),(1719,1148522920823586978),(1720,88859848212345678522023959),(1721,9335119980315284979874),(1722,1135006070466060309),(1723,1117015317765783672),(1724,6936759492618826784916),(1725,2072783),(1726,105015642783906),(1727,140204377293012),(1728,55528894382125),(1729,1044961022799544357),(1730,980486293956976729561779175490),(1731,10847144917140509089798),(1732,46733941866501),(1733,1022421581367271590),(1734,136903694680233),(1736,37480611536681379645997122),(1737,1842018981268070406),(1738,32039855016569794759639046),(1739,262470492295757778017409187846),(1740,262470492295757778017610514438),(1741,51132458647620),(1742,51132458631176),(1743,8560320698774942154884),(1744,262470492295739762522475110406),(1745,69827377741871),(1747,56630687998007)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753263,get4 s2753263 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753263 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133c2d3c4170df1 0x12743c9863f1343 0x294400281ed0f22 0x167454fc9010efe) (w 0x2e3c37c459d83da 0x106c21f4bb3893a 0x310c2408b729887 0x27b437c4c438836)) (q (w 0x9f45158c429a1b 0xc94282427d8926 0x2ecc3c9427d84fa 0x2eac184427d84fa) (w 0xd6c3fd4bab90c2 0x3bc13e881e9887 0x7b448087970efe 0x343e20d843a84fb))) (q (q (w 0x369c3c588fd16a1 0x16742f18d0f06b2 0x24043bf827d0f22 0x7b454f800503da) (w 0x1e5431c89a084fb 0x212a2cec795096e 0x212e50b8a6504a6 0x9f4002859d0f21)) (q (w 0x2b7c4fc41ed83da 0x1676299887e84fb 0x240625484b30f75 0x33d24d0c4a10635) (w 0xc9c46e49f985fe 0x1fcc4fc81ec91bb 0x2a7e002880f000a 0x2b7e0768065021d)))) (q (q (q (w 0x147a687c0cb03d9 0x190c54f4d8f8ad6 0x128465d85a2953f 0x271c5e8845501da) (w 0x11526d2c41b0706 0x32741be8591181e 0x20446d287fd0802 0xbfc3e18a9f0836)) (q (w 0x203c0f6864d0926 0x10d42268479000a 0x44c3e245918c76 0x2a7e46181ec8f87) (w 0x2f2407980f1193d 0x3c613982ff064a 0x16440028a9f0f4d 0x10fa2c8c005101e))) (q (q (w 0x187a54fc4fd06b2 0xb45094c9f863a 0x36a65f187a89b4b 0xd4a2c8c6430b21) (w 0xc7c22e4dab932a 0x3dc07e86d488bb 0x1254249865e9b5b 0x1396272843e9b5f)) (q (w 0xdda679ccf30aa5 0xfec6634db18822 0x1eec209870c9b67 0x134c26683f70956) (w 0xccc1654db588f2 0x113421a8db49b6f 0x36e600285911b6b 0x36e26ddc41109a5))))) (q (q (q (q (w 0x36e26dec59117de 0x32ec21f49839306 0x2f4422a80ed0942 0x32c20d8383138e) (w 0x2ce265dc49303da 0x2c9428e8ced06fa 0x74c29a844d18e6 0x32ec3d084db153e)) (q (w 0x193467a80f10f3e 0x14d40e0841b05fe 0x260c0f680cb0f2e 0x1eaa078cdbd1b72) (w 0x7b46de80f11186 0x2fbc69986fa81e3 0x7b42c88db91056 0x3c607881ed05fe))) (q (q (w 0x16444098bef1b51 0x1c3a2c8c1ed1b72 0x2a7e25b898393da 0x28ca078c0f10b22) (w 0x45c09445918a66 0x32ee1688bf89673 0x33026dcc0cb1a61 0x7926dec82b067e)) (q (w 0x363a6dfc15502ae 0x310c21e4d8f86fa 0x194466f4c43887e 0x370e32080f09b83) (w 0x35426e2c9370a41 0x170c6124d51863e 0x11e42694dc79482 0x31cc1044dc98822)))) (q (q (q (w 0x35f416585cb050a 0x146e18db49b97 0x102c208893a9b6b 0x371c3e48b790bde) (w 0x345447347c99482 0x356249dc43f06b2 0x3c46da85351466 0x2f8c6acc49d1b86)) (q (w 0x28cc49d4dc783da 0x371c528841b0a6a 0x370c6da80f103da 0x323c400493b9a1e) (w 0x34fc6204a339976 0x1e842f68a17942e 0x1eac25b87ab0e7a 0x106c6ac88151466))) (q (q (w 0x24ec6e180f11b6a 0x24ee184861281e3 0x3c60f68dbd01e1 0xdda519c1551849) (w 0x5944134a51801a 0x14a429787ec904f 0x343e56b8afa984b 0x34fe0de80af058d)) (q (w 0xad447c81c5021d 0x71606580ef04e6 0x1dfc6acc0ef138d 0x317c39f4db58f16) (w 0x2ff43f74c5f852e 0x248e49182089b87 0x371e355855f065d 0x146a6e6c0590a39)))))) (q (q (q (q (q (w 0x14043f94dcf8b0a 0x374e13685b29ba3 0x373e10481d11b9d 0x37562bb8579147d) (w 0x185c6ebc55f0411 0x37662e185f11572 0x9944c04ddb8c26 0x372c07e89369303)) (q (w 0xc240da8d7b0a3e 0x31cc12185aa9bbb 0x90c2d84ddf8af6 0x8246be82cb049e) (w 0xc442bf8c3a9bc3 0x8642d94de38612 0x13ea6f2cc2f09f6 0x363a6f3cc2f0432))) (q (q (w 0xc844cb4de98322 0x35ba6f5c6210c3a 0x2ae410443318662 0x37b62e185f11adf) (w 0x37b43f684691bc1 0x11a62f885c70e9e 0x95c29481b30739 0x1014234859b0992)) (q (w 0x102c25a8581012a 0x157454882091afa 0x185c2f785f10abe 0x106c6dc874f0c26) (w 0x15ec6ee439d8c7a 0x2f5a234c3090622 0x2a442ae86c10822 0x1ddc361849908f6)))) (q (q (q (w 0x113423487ed138e 0x1d3c18487b50bf6 0xb125ebc7251af6 0x104465384d30baa) (w 0x126423d8a910aba 0x271c07287770d86 0xccc6bd8bd7184a 0xf3c1b187250612)) (q (w 0x1ed44bf843d087e 0x106c1ce8db90e9e 0x1e7a1cec63d0bf6 0x7161ce8db9038a) (w 0x18f42948dd91715 0x2204274439d8e72 0xe743c584d70933 0xe763c488e10c7a))) (q (q (w 0x11342eac4690e31 0xe92440c5290e72 0x1b41ce88811176 0xb544c2439d91c2) (w 0x106c0e2839d1b6a 0x13ec55583f0838b 0x18f44e285c309f2 0x5221cec52f0aae)) (q (w 0x1d540e248819afa 0x2e2e6dc8764838b 0x7145c587550ee1 0x10fc1ac8d14838b) (w 0x36e43f980cb0836 0x7160e28b8b8f22 0x1bfa5a5c5231695 0x19446ad46ff9afa))))) (q (q (q (q (w 0x35ce2f88d7297af 0x337a6dac5630c1d 0x35cc30b4db98d4a 0x7326b9c3090c26) (w 0x36da033c0670336 0xd646974dd9836a 0x159468b89289bbb 0x88611084fe9253)) (q (w 0x10ca68bc15f0521 0x22d417980bb091a 0x9546e242f3850a 0x280212ac0950122) (w 0x11c467b448d84fe 0x280631a8aa6916b 0x28ca360c6410d81 0xd3444e4a3382b6))) (q (q (w 0x2a9e260885a913b 0x2eea2aac2110aa9 0x17ec6a4447388e6 0x33de3198de29777) (w 0x31726a4cd691165 0xd2c2404c5d8c66 0x95612682548903 0x8ca1cbc57b072d)) (q (w 0x171c4274233833a 0x2dc66b48b70909f 0x2c52471ca8111c5 0x112427b8b7f001a) (w 0xa8c2e386150b9a 0xaa618780db0552 0xe5a27bc9311335 0x6e45b54397849e)))) (q (q (q (w 0x266e1878a189263 0x3840fd80151a7d 0xb3c48a82a315aa 0x2ff461240e184fe) (w 0x228248ac63d12ce 0x3944ec82c702ae 0x266c0708915138e 0xb3c13f8c1116b2)) (q (w 0x38631e841b086a 0xdf438d830f159d 0x1cf403688e7074a 0xe7414c8b4a922b) (w 0x304429489150aae 0xe9248ac63d086a 0x2fb438d499b91ce 0x24543d083831336))) (q (q (w 0x1462070c06d01c2 0x12d42c384cf07ea 0x38656c80e0922b 0x35b24cdcd7d0585) (w 0x1c5c5718a711af6 0x35b2070c0e10c7e 0x185c2678563081a 0x712567c30f14e2)) (q (w 0x36f43ca40e181c2 0x2b8e3c681ec95ab 0x184c30b85f11bad 0xddc2804b6b8612) (w 0x34fe3d180f096ff 0x3c26b4c80b01e1 0x18fc2c88dc39b86 0x1ca269fc41b1a7e))))))) (q (q (q (q (q (q (w 0x2b5407887571756 0x1fbc0784ad59a7e 0x2b5656a80e09757 0x1e8a69fc4171ba5) (w 0x370a5c3c0f1170e 0x2b8a6e1c41b0a66 0x2b546e18b8717c6 0x18fc2ce4ad581c2)) (q (w 0x2e1c6988baa970f 0x26ca070c0e115aa 0x171c1654ad580ea 0x2eae2558d76970f) (w 0x1cb25c5c0e11715 0x2e2c21a844d15a2 0x274c46d40e181c2 0x15ec45049d39afa))) (q (q (w 0xddc2088aab0b52 0x136c5a584f90312 0x2b462ab86410a46 0x51242dc4b710b5) (w 0x59414a4b8b822e 0x7fe18381fe9aef 0x136c29285831659 0x1fb41b0899e860f)) (q (w 0x39410489b5138e 0x10c45981ff1232 0x2fc20d82cf04fe 0x714144863f01c2) (w 0xc3c5068a7e83ff 0x1c6a506c63f133f 0x2fc0e28a0d03fe 0x2e3c37841ff81c2)))) (q (q (q (w 0x207c6e1c49d165b 0x7fc05f8a0d01de 0x2d620ffc1c501c2 0x28365f6871b059e) (w 0x6400e8af915f5 0x2456155863f122a 0x133a57ccd591711 0x1c1c24e8b89881a)) (q (w 0xadc0cc8d5d103e 0x3bc48a8af9064a 0x170c538841b0bf6 0x245631f8bad0b8a) (w 0x207c37b849d159d 0x13d46b980ef122a 0x185c0aa81890ac6 0x13d631f830f14fe))) (q (q (w 0x3bc4e38ad10e4d 0x13d438a841b086a 0x71407080bf141a 0x19044cf41ff83fe) (w 0x71407080bf09eb 0x133a0e2c1ff0e5a 0x26cc0a449159756 0xb646be8bab012a)) (q (w 0x6242b182a30f76 0x29c453f86170b8e 0x1e440fd830f10e2 0x2fc39680cb1ae6) (w 0x7140ff875b01c2 0x32c57181c58c82 0x30cc3f740e181c2 0x2fe4078853d0ff2))))) (q (q (q (q (w 0x384169863f0b3a 0x240a070cd5f038a 0x12ac26641c5867e 0x38600280e083ff) (w 0x167626d8c311695 0x240e6b088c71b9d 0x1d2208ec11d0921 0x267e3208a330aae)) (q (w 0x822506c0fd0db1 0x146a517c8a1145e 0x55c0ad87630aee 0x7ac6638cac94ff) (w 0xd5a0f5c2030af6 0x2b3e00c801d0026 0x376a568c5c30c25 0x2be63908ae388d2))) (q (q (w 0x2be42eb8ae30e59 0x2eb632080e1089a 0x19045fcc16718bd 0x14a43c887790fe6) (w 0x14a46314bad975a 0x5c3ad86d31863 0x3845d6801b0022 0x1e9c16a8c10975b)) (q (w 0x5bc3d94bad975a 0x115a62fc14d052e 0x7fc5484cad81da 0x356626983f717c2) (w 0x134c2668be11071 0x2ffa5f0c4770c7e 0x357e29185570b3a 0x15ec2d84bad975a)))) (q (q (q (w 0x17b440288409b9f 0x5640ab82c6900b 0x12745c486f69ba7 0x159c2f7884f1ada) (w 0x323c3be86170c26 0x2fe42b287f68acf 0x374c30b88610dfe 0x323c6b987308acb)) (q (w 0x59c1638c77036a 0xbd4149829704e2 0x23d22b2cdd30aca 0x17142e382c70abe) (w 0x23d630b8ad10c26 0x14f412d871d0f65 0x6d430f83450612 0x59416282c7063a))) (q (q (w 0xa4c14b82710b72 0x2acc2b288f505ea 0x15962e882db1ba6 0x159263bc1650935) (w 0x2eb40728d130c82 0xc4432088f48acb 0x374c2b286ff0e32 0x2eb42e882db01ca)) (q (w 0x23d64da83088acb 0x4ba6b9cdd30dfd 0x25ba6ebc07501b2 0x19042b345658aca) (w 0x159e39a86ff0622 0x45c0988c8d0139 0x36403081290dff 0x3945a9810f00ea)))))) (q (q (q (q (q (w 0x1db437b87170ace 0x174416d80e10aca 0x357c3cf4565975a 0x19043b3877f17f2) (w 0x23c0a445658aca 0x9141044567896a 0x2eb60d78c5292df 0x314e6ed8ad1002e)) (q (w 0x314a2aac55509d5 0x12ac6134c53889a 0x56c6204de39842 0x36cc3e04def8b86) (w 0x9640f38def0a36 0xb2c6ec831d068a 0x165428f47c1835e 0x12741be81e7099e))) (q (q (w 0x43c41d845900c2 0x3943e045958b7e 0xa5c138815d0b2a 0x113462982f50526) (w 0x376a2cac641035e 0x113439c86410baa 0x105c6e745958b2a 0x17563208b6b04da)) (q (w 0x378a2cac5950ac9 0x1d1c32087490aba 0x1bfe03a86fe8f83 0x317a629c3930031) (w 0xcfc62f4db39ab6 0x14ac2b24ddb864e 0x37c619f82929bdf 0x21ba2cacdef0b29)))) (q (q (q (w 0x21be0b7889f06ca 0x1bea6f7c3d506f1 0x14ac39e871b0baa 0x18d425b8a169be7) (w 0x267c3e44a178bda 0x15942ca8df28f93 0x165607e8dd88acb 0x14826f9c2750525)) (q (w 0xdf42b5831d1b16 0x115c22d8857104a 0x15ac66e891c9b17 0x1be266ec0ef1912) (w 0x14ac39c87190baa 0x3bc6838cdc9beb 0x341e5f18df499bb 0x9cc159833f1059))) (q (q (w 0x1ce450b4df581de 0x341c6fa8df78f2a 0x2a3c33d4d078aca 0x68c64a86710846) (w 0x94406821305be 0xad462c882d046e 0x1e5c139823d1982 0x215a0d1c0ef0556)) (q (w 0x34c37742df9bd2 0x8f454a81a2901b 0x1d920d1c0ef04e6 0x341c62c81a315b2) (w 0x25120d1c5650a06 0x1034610456581a6 0x2a3e6c78856928b 0x6bc0d58b6b0e35))))) (q (q (q (q (w 0x331c28f4a9582ae 0x21e42cf858d03ce 0x1b022cfc52b099e 0x24dc56d80171ac2) (w 0x146c28e84490af2 0x170c2e285f10bde 0x63c49b4d078a56 0x133c05488790b3e)) (q (w 0x183c11480a98a56 0x113454a8d070c26 0x63e26f849d017e 0x1c922cfc52b15c5) (w 0x2b8e3cf874f15c6 0x63c226852b0f92 0x2b34497418f8346 0x2a6c2e185c70bc2))) (q (q (w 0x2a3c22d47c98bc2 0x183c2af8dcb01ca 0x24be38d87150f92 0x12ac1e2859f1aad) (w 0x184c1888d7b0152 0x1134683860f0aba 0x14ac54a892f133e 0x2a60c781a3017e)) (q (w 0x17142f78adb0891 0x1cd42348766831f 0x11a40b387be88d3 0xbd42a5859915c6) (w 0x133c0c786130c1e 0x11a66af8c811af6 0x2fc226849d165a 0x3946c547bf8346)))) (q (q (q (w 0x1d9c1848d73036a 0xd42497c3110e6a 0xdbc1e28019003a 0x1f24307499f86ea) (w 0x250c65a81910aba 0x2cb403684b50956 0x357c38d87250e2e 0x35b449788748f93)) (q (w 0x11241ed8132925f 0x4ce2e2818f109e 0x740c7c3550891 0xf1400c801315b6) (w 0x1e7c1ac8798909f 0xbd42e281330892 0x213c2ae88750c1e 0x11a425a84ab125e))) (q (q (w 0x357c0d180bf089a 0x11a60da8b6a8267 0x35ec2e580fd1b89 0x6d40fd89b51ae6) (w 0x4cc3e4460f8af6 0x2a605482db0f7e 0x3842268d7b0f81 0x21d465388f48267)) (q (w 0xb6c6bd8de30aba 0x1e6c3a387210266 0x2a6070844d0152 0x23ea099c15708d1) (w 0x11a61d483a706ba 0x11523dfcc4b0749 0x2a821a6c34b069a 0x116c42b897107d6)))))))) (q (q (q (q (q (q (q (w 0x2a632080a88f83 0xdb23e4c6491549 0xf241d246978d2e 0x23ee054871891eb) (w 0x2dac2cf82db0c1d 0x1ce422688fb0b3f 0x2a632080a90efe 0x215c22b823f1049)) (q (w 0x10a4453460f8f82 0x3372412c5ef0f83 0x19ea42bc3250a56 0x15cc03686e102c6) (w 0x148c13c81930f12 0xacc15b8c890942 0x215c3b2883719ba 0x140c5f1878d064a))) (q (q (w 0x22a054c0a901de 0x2a2045c16702be 0x113457c48379862 0x18f429480e10e8e) (w 0x2a407088370f36 0xb542ea870091f7 0x14a439087470556 0x2a407088371822)) (q (w 0xd6446f40a991f6 0x20de64787628bab 0xaac3cb82730115 0x358c1c287be8117) (w 0xcfc148808b192a 0x30406380bf021a 0x3bc15a82ab0f2e 0x3304191831f04e6)))) (q (q (q (w 0xa4608c801c8117 0x28042ae84a91969 0x1cc42f68c0b0c4e 0x22c3d547bf8c82) (w 0x1d8c281844d0b3e 0x68c3df86411016 0x12a4427408b8152 0x189c5008c010aba)) (q (w 0x2fc04585ed1816 0x21d2045c1a30c82 0x30fc610879b19ee 0x280418e849d0952) (w 0x1c842f686ab0c4e 0x190404587470fba 0x30c4045c0a901c2 0x1d1c0f7893a8347))) (q (q (w 0x1f7439086310bda 0x22c05480e10346 0x22c0548df68117 0x68e4b483788153) (w 0x7be24f842108ad 0x22aa2cfc42319cd 0x272318c32b0326 0x3cc51e47bf8112)) (q (w 0x1e6405f8a0881e7 0x1a1455748fb97f2 0x24ee1bc8444925f 0x9cc4a1c1990569) (w 0x14841fc893692d3 0xfe600b815702b6 0x16762ab85230b39 0xb024b8c0ef12d1))))) (q (q (q (q (w 0x173a160c4190b76 0x5640ad83c50852 0x28f60c889e69413 0x17bc4cf4a8f8586) (w 0x1daa54acb3b16f2 0x17142a5844906b2 0x1eca3b5c6130c2e 0x10446b64a9b95be)) (q (w 0x2a8626983f70e3e 0x17142de8865166d 0x21960b388fb0e16 0x21943b5c2f50ed5) (w 0x2352432cbf9017e 0x1e2c45d8c3311b2 0x23663c487650a6e 0x1d3a47dc5c50889))) (q (q (w 0x2fc2a44aa590ca 0xffc2d74aaf8892 0x1122566c40b10f2 0x2b7e27f8adb99aa) (w 0x2f7c17388250625 0x2b8e214877d0952 0x25c63cf89710fd9 0x2b8c4328c5d0fed)) (q (w 0x2be6254862695c7 0x35b2571c55f15c5 0x1df25fcca9110ca 0x2804608c7f710ca) (w 0x2b8e2ae8ae317f2 0x210657188411821 0x2aba571cc110f29 0x20042eac3830baa)))) (q (q (q (w 0x357c60087950efa 0x279a5fccb3b0b8a 0x1c5442d4c118332 0x30c627b873109ee) (w 0x312e0b4836509d9 0x30346b08bf10411 0x14c42ab85c30be2 0x5ac4378a9a97e3)) (q (w 0x1574427416b852e 0x82254dc71f107a 0x12a45ef82e7170a 0x330c3164c0d8852) (w 0x2f7c17382090afe 0x21825efc4290952 0x37a606c805181a 0x4c427801d19ee))) (q (q (w 0x2c1c4308c0d1aae 0x12441738b8281bf 0x2cdc309855f0956 0x20025c1c5ef0852) (w 0x16bc295856b1866 0x2cdc2f88d610d82 0x2e0c51f855d0822 0x1cc206fc0df0fee)) (q (w 0x24ea5c1c4f710b6 0x157c189493b96fa 0x124459b861305ce 0x2a52173c5ef0852) (w 0x3bc49e431397e2 0x2fc60cc8383152b 0x24744bc831d08a5 0x170c5e64c0d81de)))))) (q (q (q (q (q (w 0x2cec5ac88670eaa 0x24ea3aac52f0aae 0x2c5447d4b598b8a 0xa6c06e86170c26) (w 0x27e04f86f6979b 0x2a8623b88651541 0x356254dc3f71535 0x14bc6314c5d88ee)) (q (w 0x330e1e28354992b 0x28ba66ac0c710dd 0x127422d4a2f98b6 0x83a606c0ef181a) (w 0xc74624420f8332 0x2ad403186509893 0x16fc13a82770056 0x29a43858799052e))) (q (q (w 0x2fc3b54a6982ce 0x9cc3be885f0e16 0x2ad66c081a08ed7 0x15bc673ca890b7e) (w 0x279c61989b9102a 0x237a683ca851502 0xa7c2244d598706 0x994104429f93ee)) (q (w 0x27de1ac8d5884cb 0x1ce247dc8fb0c25 0x2c3c0974aeb95d6 0x8fc2b94b0f949a) (w 0x6542ba4d638c3a 0x16ec6b8845a9b17 0x362a6c7c8150706 0x195428685110dd2)))) (q (q (q (w 0x26e2227c423089e 0x30cc3fc4d8b81ca 0x8ec5904dc58a7a 0x371461989e70d22) (w 0xe8c013836c9643 0x170c2904de3874e 0x37de1c18c0c9beb 0x37e606380c10ca9)) (q (w 0x2832425c6331095 0x35f46a74a0d81ee 0xf5c1ea84f89bf7 0x28bc1318dce87af) (w 0x21f46a78a589b9f 0xb3462d8a2f1afa 0x1dae3b587f690fb 0x1dfc3c58c110f11))) (q (q (w 0x2f243b54a598eca 0x1d9c1c180ef181a 0x21944b8476b8ee6 0x1dae3208a590ed6) (w 0x25c61c183251239 0x1c9a52cc7730ece 0x30c452c871b08c2 0x1dae3b5864109ee)) (q (w 0x267c2088aaf1a99 0x96424e8acd099e 0x185c17a8bdd10ba 0x17142f785e10c82) (w 0x1dfa52cc557166e 0x29643b387a10baa 0x2cdc2e2864117f2 0x2b322eac76b0aae))))) (q (q (q (q (w 0x29663208bdd04b2 0x29643b38d590f41 0x19ac14f8359133e 0xbd42e285ef0baa) (w 0x155c3208617166e 0xf242a345d58ed6 0x1dae1d283a70cd7 0x213a52cc4a1093e)) (q (w 0x1c5c4128c8110f2 0x5ac68380bf093a 0x1da432082f51082 0x279c11d87650eea) (w 0x266a557c7711866 0x185c309855f0b8e 0x1dc44f38191155e 0x190415587350ee6))) (q (q (w 0x2abe2ea85d105b6 0x16ec2108b1f0ed5 0x1b446a8a59102a 0x21043da87ef0706) (w 0x28523b5c64110ca 0xd941a283b30642 0x27940b188df04b2 0x1e2446c806d17a2)) (q (w 0x1dac3c0878d1176 0x190415585d10bf6 0x1dae17a85d5155e 0x19043c588650fd9) (w 0x378452c8d8a9083 0x2a441c1806d0816 0x19044328aa50fde 0x824121899a94b3)))) (q (q (q (w 0x2e9c52c873911b2 0x17c42f78ae31276 0x15742af85c50b8e 0x1dac30b88610c26) (w 0x190429b8aaf1082 0x14de2ea85d105b6 0x2b7a3b5cd7b133d 0x17bc3b582218442)) (q (w 0x2ffc52085c30b8a 0x1c5a29bc5370aae 0x1dae29b864109ee 0x2c7c50a86550d01) (w 0x279c6e2816306ca 0x1c941e484d70b4a 0x1b45e88d5911aa 0x30c43938b810706))) (q (q (w 0x14dc32084f70ed6 0x160412185ae8d03 0x2d4c5178d7d170e 0x1c9a2c0cc5b0e6a) (w 0x267c205858113ee 0x17142f7829f06ea 0x1a042ab8bff1482 0x19042ea853709ee)) (q (w 0x14de3bb869c853f 0xb2a2c0c4291221 0x22ec60645d581fa 0x30cc30d89b88d03) (w 0x1dae51689c68d3b 0x2822420c6411705 0x23663b185ed160e 0x135c1c18d710d39))))))) (q (q (q (q (q (q (w 0x190441282e69277 0x1ab6356891c85cf 0x18741c585b91569 0xc9c19089db108e) (w 0x116c67384549337 0x3a464b49db8a16 0x223c2b78d811512 0x223e3118a851256)) (q (w 0x24ac44780c7113d 0x2f4466a8b1c911f 0x2ddc1398d811b8a 0x1a06340879493ef) (w 0x1a044208df70ec5 0x342c320831f13ee 0x20dc39e468189ae 0x35ec14480de906f))) (q (q (w 0x210406f49f78c82 0x19046bd8681106e 0xeca06fc515053e 0x37c46c884113ee) (w 0xa7c3208d7b0bf6 0x2a445ef89f681bf 0x2c1c43088050f12 0x37c3a787f71082)) (q (w 0x37e14f86411af6 0x20ec2118d811b81 0x41c6d943b388ae 0xecc07486818ca2) (w 0x266c4ed85110716 0xc8426b89711502 0x186c61943b3864e 0x40638dda900b)))) (q (q (q (w 0xece4028a810766 0x2dd45d38bcf0699 0x223a1d9c3b3069b 0xb9c63e48059502) (w 0x2e3c43c84cf0822 0xa243208805093a 0xece320834d0766 0x1a7449d8a8903b9)) (q (w 0x1ac56241dd97a2 0x7041c181dd0d3b 0x18920eec641069a 0x370c31248059766) (w 0x774320880509ee 0x37c4b881c10766 0x31c14941dd853e 0x19c433d864905fa))) (q (q (w 0x20546c780ed0b7e 0x1c121d9cbd11372 0xecc24e8805971e 0x1fbc320834d12e2) (w 0x21f21a6c3270642 0x2a421d9c74f091a 0x127464082e71af6 0xecc3c4834d0c4a)) (q (w 0x37c4b881dd0f3e 0x37e14f81c10c82 0x776076838b08b5 0x8121a6c42318d5) (w 0x1b62102c38317a2 0xc4c520438b9bf6 0xe92189c6411466 0x1b14324835f00d6))))) (q (q (q (q (w 0x14f41f784a518da 0x1e5c4bc845b0842 0xaac077899916e6 0x37a1d9cbd10706) (w 0x212a06fc29f0626 0x37c3a98727096e 0x213a312c0df1002 0x183c24e82e71902)) (q (w 0x190414480bf018e 0x105c63346c59af6 0x1b14087870700c2 0x19043a98b6b0f72) (w 0x357425582e68d8b 0x3945c38b370aba 0x35ec0d383330d8a 0xa243a9864116d6))) (q (q (w 0x18945f187a10e4e 0x1c9a173c0df053e 0xb9c3c5864109ee 0xc4c14f42e781be) (w 0x251c28d429f85ce 0x2a414f42e78a32 0x1b161928cdc8c4b 0x30fa3a9c6411861)) (q (w 0x13dc3a983251b86 0xe623a9c6250c82 0x2cdc6488b15001a 0x11346f68ab90a3e) (w 0x1ee60da857b0c82 0x3764199813b04ad 0x16642cd84cf036a 0x16662bd8641166e)))) (q (q (q (w 0xdf41ac88df0e2d 0x170c2e285210892 0x15ec0da87b90b32 0x9fc14f8c5b145e) (w 0x190427b87530e36 0x190427b87150c4a 0x23ac62c45998c4a 0x189432084f70b37)) (q (w 0x26d23a9c599017e 0xd4a3dcc27f0536 0x17bc2ae852118a6 0x1ee4309861715a2) (w 0x1c54517857b036a 0x35406e87530e36 0xa7c32084f70b32 0x6e42ea45998c4a))) (q (q (w 0x81c1018a2e8bab 0x14ac53f88408ea7 0x20de312829f0b32 0x7ac663829903cd) (w 0x35842bd840b0a3e 0x7442958a2f1b9e 0x7ae3208c5b0ea6 0x5c0ad8bad0e79)) (q (w 0x15ec568851a9083 0x1b144208a2f03d6 0x316c41b875303a2 0xa7c226852b0c82) (w 0x18520e8c5990c4a 0xa8c2e385cd1742 0xdd427f41eb94ba 0x148c2ab8dde86eb)))))) (q (q (q (q (q (w 0x2284320859989b6 0x7ac31281d1053e 0x18942e882ab05b2 0xc3c38d41eb83a2) (w 0x16640e847538c4a 0x166631288a1053e 0x7a1bac18906e9 0x1d4c13f89530b2a)) (q (w 0x1664306860b06ea 0x189426d830f1142 0x2ffc0f5829f03a2 0x2fc2cd41eb83a2) (w 0xdd631281eb01b6 0xa7c45087b90e35 0xdd45ff862501b6 0x1c520f5c1d103d6))) (q (q (w 0x17440f58155156e 0x7460e883130c4a 0x7443bc8aa10ee1 0x219462e41eb8c82) (w 0x21943f9429f8c82 0x74432081eb053e 0x7ac5f0879083d7 0x74439641eb83a2)) (q (w 0xdd60f584f7053f 0x11dc4ff8bcd1535 0x7ae32081eb06ea 0x1d9a1bac2890151) (w 0x1f522cac77d064a 0x2a8c1ac8361152e 0x350c15d88fe8b33 0x1e3439485990fde)))) (q (q (q (w 0x18b4403832f1282 0x14ec2bb863b14ca 0x12bc3fc85410eae 0xb340f245999016) (w 0x1e8c2cc87e28b37 0x182e0b389d68b33 0x31fa306c1010f45 0x143c1be819117f6)) (q (w 0x1e8c29f853d0a1a 0x14fc29e850c8c4b 0x109c23884668ea7 0x1f8c30686248f73) (w 0x143a2ccc5991016 0x1f52306c53f0a7a 0x189605f80cb16c6 0x134241bc57913e1))) (q (q (w 0x327c16544d18816 0x1b419e81cc9083 0x1f5c16587750322 0x1e34080831d04fe) (w 0x14ec4f986050516 0x1e8c3f1853d0a82 0x11ba19ec8070b32 0x190451747d78736)) (q (w 0x187c18e82cb036a 0x9fc29e85410eae 0x18340c888409097 0x14f42a0884b0ff2) (w 0xb12420c10104fe 0xb6c3208557194e 0x14ec0e0873f0fde 0x37c239fc78d0ba2))))) (q (q (q (q (w 0x14f42a0861f04e2 0xcf4420878d0c4a 0x212e3d187e30b32 0x1dd442586bd0595) (w 0x40430f831d0e7e 0x1504420878d0c4a 0x1e8c3f185990a7a 0x18fc2664599867a)) (q (w 0xcf42cc880308ea 0xcf63f184b10fc6 0x25022ccc1930bb5 0xf442a945db8a96) (w 0xf942dd84548c4b 0x124400e46bd963e 0x117c4ca89368e7f 0x146c28e82c70af2))) (q (q (w 0x166450d82b488bf 0x210613980c1018e 0x146c28c805d0375 0x17445128c269097) (w 0x74423c484f904a 0x213c39185d1099a 0x2194238872090cb 0xcea427c4cd109e)) (q (w 0x56c2e7486584a6 0x3843c3487d82b2 0x384369488f8f0a 0x5c3a588d983a2) (w 0x29ea475c01b0022 0xfec2d7493b86c2 0x2aec0708c20928f 0xf141a88ce292a7)))) (q (q (q (w 0x32346108019003a 0x12b45d7499b8826 0x160c1c7851893b7 0x5b60b684ea93e3) (w 0x13ae18082f91915 0x14624fbc4af1a31 0x332a504c4db0a4a 0x1112516cc5700ba)) (q (w 0xc0c68b4a33933e 0x2a5e06d8b6294b3 0x119e1a9835508cd 0x2a6e3ce80e10f35) (w 0x13f2427c4ab109d 0x18e46644aa18a4a 0x113c0638294954b 0x116c4e383ef0b7e))) (q (q (w 0x59c4f3819b12f2 0x18643d68bef0eda 0x1f4431c838309ae 0x12dc5c28b5a889f) (w 0x9fc1678bef066e 0x140c31c844f0f0a 0x264451e8b86889f 0x1f4422780e5066e)) (q (w 0x15dc316444f8c72 0x1f4c31c8337096e 0x21ac369444f889e 0xb0c0da89091416) (w 0x1d1c13f82cf0d4e 0x105c2ed85b28d4f 0x59c0e782590e02 0x1f6c29486430bc6))))))))) (q (q (q (q (q (q (q (q (w 0x1b4a557c7850152 0x242440b886b1262 0xb3c35389b51afa 0x1d1c3908aaf04fe) (w 0x1f44036844f0fba 0x1a9e0b38b6c889f 0x152c2d7856b1865 0x96438084170d4e)) (q (w 0x1b40b38643039e 0x3dc40b86d28d4f 0xb0c1638d7d01fa 0xb3c51e827f0e8e) (w 0x1f4c35387850e42 0x1db2227c7d1089e 0x3632227c44f1686 0x176c28046a788ea))) (q (q (w 0xa5c149815d0b72 0x15143b2493185fe 0x2ff251ec78511c2 0x182e3058aaf8b76) (w 0x2ad60ab815b0a39 0x2ade3c381d1111d 0x2d2a562c52f173d 0x109c43e4acd8aae)) (q (w 0x2b7e20984ca90fb 0x56c0ab801714d5 0x108423e845494d7 0x2c561e78d9a95c7) (w 0x21f25a9c3d3195d 0x1194251487d8bda 0x29925b6cd0108cb 0xc946444b75895e)))) (q (q (q (w 0x56c0aa84fa9707 0x2c7c1c083a2973f 0x17b431989c49743 0x5542ab84fe938b) (w 0x100c6284baf82b6 0x3442201c14907fa 0x107c21e4bb3818a 0x2f7e1fa839a979b)) (q (w 0x25b60ad815512d9 0x5c0ac8af30549 0x2a743754be182aa 0x440ac801b064a) (w 0x2fe618e8157002e 0x2fee39c8af3054d 0x1ce2305c0cb0c15 0x2fc0658715183e))) (q (q (w 0xa4a60fc15502b2 0x1332613c5b90bfe 0x11d431c8c31895e 0xa9406d831898a3) (w 0x5540ac81fd15d6 0x2fea0fec739040e 0x5c0ac82f505fe 0x1b3c251420782aa)) (q (w 0x224608088908633 0x108c2248ddd019d 0x127c6564aeb8832 0x30424b86510842) (w 0x2fee35b80c70196 0x12623dcc37d0f71 0x4044e944998b76 0x404258846e98a7))))) (q (q (q (q (w 0x194262ec6eb18b7 0x335a633c0c30192 0x129c5dc4c6b80da 0x17d44818518991b) (w 0x15dc29585c30be6 0x1922481c63b0c4e 0x252c3854c978182 0x10342098a3e9297)) (q (w 0x32b606d8730993f 0x81603580650409 0x2002663c38f106d 0x14bc2eb4cd597e2) (w 0x156427c4ce78c86 0x12ac64f87109a0f 0x327e23b84cd09a6 0x342e07c80ff0db1))) (q (q (w 0x1f744088643193d 0x32b665687dc993f 0xe442e7848b147d 0x2ee45b484f306de) (w 0x1b642388427088a 0x9c401d823d0f56 0x57405f8795052a 0x122c06987308917)) (q (w 0x1f72245c7dd195a 0x2b22245c48b10b2 0x8dc58e44f380da 0x122a564c83f056a) (w 0x2bea245c7dd08e2 0x2b1c4004b699b9a 0x12c457e4cad8fee 0xd640ae8763195a)))) (q (q (q (w 0x122c5b18443007e 0x338c01f8d0b0fba 0x1a1439b448b8fba 0xdfc13c86070c0a) (w 0x30f448e82b3106a 0x96c1a1825d0682 0x5743e5880b1826 0x327c3ee81d11026)) (q (w 0x1cde24587eb01de 0x116423e837f18dd 0x36c16084571a17 0x5fc3fb82c18e62) (w 0xf4c30088a30f2a 0x3bc0e8881302ba 0x5fc5224d118efa 0x228c30287950b6a))) (q (q (w 0x29f41604a4582ba 0xbfc3ca817f0fee 0x204c0ae8d11148a 0x29163be80ef03a2) (w 0x2f9c3fb817f0f29 0x3162507c15d141e 0xadc02683a1019e 0xcfc077891d1452)) (q (w 0x25546c340cf86ca 0xacc15a86090646 0x13b428185bd0b76 0xe863fb880b195a) (w 0x179441a837f08b9 0x33c485860708b2 0x1fdc2a7854d0742 0x1f2c405828902fe)))))) (q (q (q (q (q (w 0x283c53980ef02ba 0x204c39b877d148a 0x1f7424587eb03a2 0x9cc5f440cf993e) (w 0xe8406787948743 0x1fac3ee81d11026 0x33e0ae8c9f0916 0xb343b180d50715)) (q (w 0x1d8c50688b28717 0x5f43ca838b059a 0x20ea1c5c79502ee 0x12141d0c1071a16) (w 0x1df41c582ff052e 0x1fac0e8881302ba 0x29a4609438b8b7e 0x11f440a445d85fe))) (q (q (w 0x19dc35f849b092e 0x16fc03186510016 0x3a4160400b80da 0x33c30383650016) (w 0x1e542de84ed0b72 0x1f740e8881308ba 0x57464f848b0fd6 0xd0c609400b8f96)) (q (w 0x5742a6838b0016 0x1fac3ee81d11026 0x33c3d58c9f0916 0x159c03e8a3e8017) (w 0xccc506847b1612 0x8243988497082e 0x29cc3ca81850312 0x193c35b82dd04ea)))) (q (q (q (w 0x1d8c2a986d70dba 0x1f740e888131016 0x1eac64f848b0fd6 0xb0600587f7019e) (w 0xb041e883cd0a89 0xb060f0825b0e22 0xb041c5c25d1825 0x16fc1d042c182ba)) (q (w 0xbfc14b848507a6 0xb043be817f0f2a 0x204c0ae800b0fee 0x122c3f587dd03a2) (w 0xd0c0f0400b993e 0x1cc406d8c1d0efa 0x18144a082f50f2a 0x74440985b90016))) (q (q (w 0x327c24587eb0fba 0x7a2005c0cf0f56 0xb340be8b0b141a 0x245a0f0c27f0ec6) (w 0x35f44c082c9009e 0x36c13f89191616 0x35f42b38a3e83d3 0x88c03e8a0d022e)) (q (w 0xa640978dd70256 0x72c20b819103d2 0x1c440f0877d00da 0x36c06787ab0ec6) (w 0x5740058be90f2a 0x122c3f581d11026 0x2e39887dd193e 0x33e0948849025d))))) (q (q (q (q (w 0x21520f0c3c906d9 0xbd424c41e9884e 0x2a82111c5a3087e 0x259450442c189b6) (w 0x18ec53c436d89b6 0x180c64285528743 0x104c2068d4c87a3 0x12160f6878488bb)) (q (w 0x122e1ac8b7911c1 0x119a24ccaa90b11 0x119e57e80ff01f2 0x26a44d38dbb1a99) (w 0x102c2088d4c8937 0x126e23a849a8cef 0x1e4c31f8435111e 0x40c07d86ee8d7f))) (q (q (w 0x1e1c0f488b505aa 0x1e140f5847713fe 0x137c3c981c10d7e 0x1e4c31f849a83d3) (w 0x1b7629a8c628d7f 0x7a43b286bf111e 0x325444741e98f26 0x126c0f487890f26)) (q (w 0xe920f4c7930c7e 0x238446f46bf870e 0x258428d473786fa 0x20d629284db1412) (w 0x146428d805d11a1 0x173c24785f89077 0x454093484985de 0x223e2ac8d4090ab)))) (q (q (q (w 0x156c56d48b3933e 0x148c26d8d4109fa 0x245e080846e9217 0x246603580650c95) (w 0x255662b8a2d126d 0x11ca34cc6991bc5 0x280a239c3bf094e 0x2c6a4b0c2f51bae)) (q (w 0x2041ef49658cb2 0x15f425e8a649413 0xd8c014843e897b 0x148c6634a0d82ea) (w 0x28fe6b18620941f 0x32da51bc071146d 0x10ea522c4db0a4e 0xb1a532c0c9113a))) (q (q (w 0x2032534c28701f6 0x14c42d6480d81b2 0x1be422e8cf894f3 0x12b46a6445d8776) (w 0xdf455f4a7d894e 0xd6467c84070746 0x29f438c880d088a 0x1176213885908ba)) (q (w 0x216629581af03cd 0x23c377839b006e 0x9b405280a30112 0x29f604480a0806f) (w 0x2c1a22ec47108b9 0x94c44d4aa18c66 0x226e2f6862b1882 0xf6c1bb4aa98c66))))))) (q (q (q (q (q (q (w 0x31c64b43db8072 0x1af61f186bc957f 0x25be171821b12dd 0x97432481611825) (w 0xdfc51f88e30dc2 0x58603683a51a5e 0x45416589570281 0x24940874adb850a)) (q (w 0x2bf62818b20924b 0x116c22a85bb1ae1 0x2c6e2558d3c960f 0x1e61b8807907bd) (w 0xdc63e381d10f59 0x9fc15182bf0cad 0x1d3412982ca8caf 0x2b5c28e4b21836a))) (q (q (w 0x2b5e217801509b6 0x9fc17182bb0545 0x206414c8d9e96f3 0x171400784db05e6) (w 0xa6605c842f0856 0xa645bc8ad70a35 0x24da14cc4db0166 0x146c16583fb01f6)) (q (w 0x173c17680150a3a 0x2b5e26d827f0532 0x20645bcc29d189d 0x2b5c32b80d5015e) (w 0x173c17782e905da 0xa6613f84db0532 0x8a415380d5189d 0x6d4104818509f6)))) (q (q (q (w 0xa6400d827f09b6 0x82414e8d6485df 0x9fc0578b21058e 0x136c17782990036) (w 0x13ec11482a6853b 0x3dc59042ef830a 0xa6414e82ef0412 0xa6613f84db0036)) (q (w 0xa760c48c4f13a9 0xa9c104843313b9 0x24dc627855b077e 0x195e006818909f6) (w 0x27763af81551599 0x55c0dc865706a5 0x136c28d85190e9a 0xbba32bc29904fe))) (q (q (w 0x9fc26d8185189e 0x162c2c684c885df 0x12241dd837709f2 0x11e417685cf0866) (w 0x265402d82cf0596 0x9fc26d81b90a3a 0x1f12219c6570532 0x13e42c58967000a)) (q (w 0x10cc36986e506a2 0x82432b829909b6 0x1224264443385de 0x162c2c685cf0026) (w 0xa9c23c82e90af2 0x13ec62782cf06e6 0x10cc0c4829d09fa 0x195c13f84db0412))))) (q (q (q (q (w 0x1fc428e429d85de 0xa740da85871642 0xa7632b827f09b6 0xdf44f98bf71851) (w 0x1d2c3a38ab513ba 0x15ac14e81571a96 0x9fc28184df0cae 0x267c6838018853b)) (q (w 0xb2c17685cf0852 0x9fc28b893700b6 0x136c55c8b470412 0x10ce2bc829d14d6) (w 0x5740c486470d99 0x195e0dc81910913 0x1fc627e893f06a1 0x6e43f884010cad))) (q (q (w 0x136c14c84330a3a 0x1fc2219c29d14d6 0x14640dc83530312 0x29ac14c84db0a36) (w 0x191a0dcc433053a 0xd4c4e7829d8322 0x5740bf81890d9a 0x10ce26d82990fe2)) (q (w 0xd6446f859b0d99 0x13f428d858f06fa 0x5540ab8b9f156a 0x136c14c84330022) (w 0x163e1ca86f28867 0xd441b985790025 0x166c24484fc8b37 0x6d41778209112a)))) (q (q (q (w 0x100428c8ab50322 0x10cc14c827f0a3a 0x100626d81b90b1e 0xdcc00988951add) (w 0xbbc1a9818909fa 0x163c219829904fe 0x6e4200838f09b6 0x5544b68bc08533)) (q (w 0x163c21982990022 0x23020dcc4db0372 0x3843914299885a 0x45c255814285df) (w 0x6e629181b886e7 0x10063b680e10edd 0x1e143c880050f0d 0x1f6407087e68867))) (q (q (w 0x166e1b088b08913 0x195e1658ccf0591 0x8d41f7847d1131 0x292c1a286210c3e) (w 0x178c4a083d30bf6 0x3082366c2ff136e 0x1c841878d7b10ea 0x190407081d1109e)) (q (w 0x16e444946f38152 0x22c63218bb68fe3 0x181434683d3112d 0x181c23e85e3136e) (w 0x27cc40e83ef0bc6 0xdb6292836c8d1b 0xf12304c5bf0c11 0x56c0ac8299174a)))))) (q (q (q (q (q (w 0x4400b80e10dca 0x21f425e87470036 0x17b446c86330dca 0xa6600b80110036) (w 0x18ce4f28c03108d 0x1bd243ec4090751 0x1d0c1534897971a 0x2fc06584390e72)) (q (w 0xd640ad815502b2 0x11c431d8c3082b3 0x18ec25b889682b7 0x6c00880170e87) (w 0x319c20f8bfc912f 0x1ac333866d0c8a 0x299422048c180ca 0x30c064864a93bb))) (q (q (w 0x8ec4644a6598f2 0x1a3417c8301125e 0xfbc19287810f1a 0x1e1c3bf85e310ba) (w 0x206a464cab70f26 0x2c5432888bd06be 0x206e2b789970d06 0xc041a282110c09)) (q (w 0x23dc28382b0956b 0x127c40d845104f2 0x14f440e8a290ed6 0x26641c182ab0f2e) (w 0x2054210881a88a3 0x1144194861b0b3e 0x1e5c29e83831332 0xd941d144518556)))) (q (q (q (w 0x14f435283e70aa6 0x22f41e68a6e8a0f 0x3494325459f962a 0x108c32f850707ce) (w 0x2bfc22d84550842 0x1a1433f8c8b0dbe 0x4540a345078d06 0x37e28180de8ed7)) (q (w 0x203240dc4b1197d 0x148c41b480d81b6 0x26662168c8c906f 0x266a201c4c30805) (w 0x14f449744c3881a 0x21461b08850925f 0x8124cdc0db161d 0x32c111420580da))) (q (q (w 0x28a621a8aea8447 0x29be3f58bdd0f39 0x204a042c085019d 0x90c4254ad78d8a) (w 0x2be2575c5ad0a36 0x133a57cc63b0be6 0x152c0ec4b0f8956 0x2e9619789f49643)) (q (w 0x146a481c4b71205 0x2ede2e188d30486 0x10125e0c4b70c4d 0x15c4454be78816) (w 0x28fa445c9370032 0x2c8c37483b5093e 0xcd60fd83349647 0x2fa62f2847d0c0d))))) (q (q (q (q (w 0x2fde208840b1521 0x300e3ef80e10fa1 0xf7a60ec64318d1 0x1f5a618c0830ac2) (w 0x2f0a3ebc01501f6 0x190430b4bc388ee 0x5fc6d88aea9883 0x35045a584db0312)) (q (w 0x14bc5de4aeb8a46 0x9ac569820898b3 0x105c2d7896f048a 0x2ad42cc4ad38c82) (w 0x9ec13c85b9055a 0xab620b8af684f7 0x276c26984131ab9 0x34ea4edc4751352))) (q (q (w 0x1f8407087d308ee 0x1f4a4edc63f13b6 0x130a57bc0e103a2 0x33e2634c4d31352) (w 0x2bdc3f087d30986 0x130e57b87e1144a 0x2e3a646cb6f08c9 0x3843f08c978962)) (q (w 0x18fc26187fc993f 0x327c3e9847118d2 0x7444ed87fc8987 0x327c3e984c30fc2) (w 0xfa469444c38e0e 0x10841af86a493b7 0x28fc22b860f0dce 0x9ec15b43498692)))) (q (q (q (w 0xaac3cb83250566 0xf9c1f28afe84f7 0xa146b3820886bf 0x37c39746e78b96) (w 0x7443b640df8e42 0x8fc2894c698ef6 0x7841d24237846e 0x1440741e1874e)) (q (w 0x32b61bd83de993f 0x1aa444e89190d7d 0x1afe20e841f1742 0x1dec65bc80701e1) (w 0x363265fc7e90fb6 0x32fe3bd8cbf08ee 0x32fa663c81b0f51 0x1dea65fc77b0d4e))) (q (q (w 0x2f8c3c94ccf82a6 0x1ea466787e905a6 0x32fe3bd8cbf05a2 0x1dec6678cb70fd1) (w 0x32dc5e187da996f 0x30fa5e1ccbf1026 0x127425b8813064a 0x2fc45e287fe987f)) (q (w 0x6dc4574cb79786 0x2bec5b489890112 0xaac5b9837d0e1e 0x6de30c852509b6) (w 0xadc13c81630b31 0x32406189898566 0x1ffc0db87f515b2 0x3bc5f8806d0836)))))))) (q (q (q (q (q (q (q (w 0xc9465b84770fb6 0x2f0c0e087c7100e 0x161446941b7987e 0x3544315862d0416) (w 0x26241c28651063a 0xe9406480c30ffe 0x3bc5f8806d15b2 0x1d7c3e3880706c2)) (q (w 0x204c31c8c3f1786 0xc1c4aa4afb836e 0x11345e18bf10ffe 0x2bec3fa81b71026) (w 0x1fa454b872e860f 0x70415582d5036e 0x11cc69e4afb9786 0x11dc5d88dbb134e))) (q (q (w 0x30fc26644738c86 0x31443f4863908ee 0x1fa231ccafb1026 0x2ccc40981b708e6) (w 0x26920dbc4770c72 0x31644fd8545080e 0xc1c3f484751786 0x6de32181b70fb6)) (q (w 0x39462689b50ffd 0xa8c39789091a92 0xb3c3f4875f017e 0x1fd469881e904fe) (w 0x11dc3ed84750fd2 0x27aa183c1b70f52 0x6f46a48d7d11fe 0x39440c89d9058e)))) (q (q (q (w 0x271c0dc827f0ebe 0xb3c18381b90ffe 0x6dc3d481c103d2 0x11d43f4841b1786) (w 0x3652183c4770fb6 0x190c5a644738942 0x26961c18cf08c73 0x11ce4d2849f08e5)) (q (w 0x356462680ed01d2 0x33242e38d1e934b 0x18e42e989a51026 0x201c3ff8c4d01ca) (w 0x2f0c0db87a90382 0x11dc3ed84750fd2 0x34f42ac8de48ba7 0x7043218417161e))) (q (q (w 0x136c29282891786 0x274a31cc3070ba6 0x15e410f851b057e 0x103425a8643130a) (w 0x1d7c387872f0c72 0x136c29281b70f52 0x2ff43fa41b78ba6 0x106c18380cb036e)) (q (w 0x11d423b87e90fb6 0xfdc2098b1a836f 0x6dc38784d3099a 0x206c3f441b78c86) (w 0x118e4ca8462860f 0x327a22fc1af08bd 0x12ec31544d3836e 0x245c5b445d38be6))))) (q (q (q (q (w 0x18e621684b908de 0x10f420e841f1b29 0x9fc16349958882 0x2ff41e9889c934b) (w 0x26d649d83610882 0x152c1b08aaf09d1 0x1e1c391830f0c2e 0x11e43f4863f0c16)) (q (w 0x12542a349eb886a 0xd8432e8a3a93f7 0xd842208d01092a 0x27ea32ec7b10fc6) (w 0x19744f549fb8926 0x34043088a3a8cbb 0x18461b088df0e76 0x1c0a4f5c7e30f62))) (q (q (w 0x27ac3f4865d1a76 0x2fc27a87228cbb 0x7044f587e90cba 0x197626f860b0f0e) (w 0x8ae11583dd0ad1 0x85e2a7821703b1 0xe9a1eec5430dd1 0x15b435489190a8e)) (q (w 0x1e4c3c0878d0b3e 0x108c210844d156e 0x150e2dd83830a1a 0x1a4448c88f5074d) (w 0x15a62ba86e10dc6 0x19243388c0d18c1 0xe9c46a802700ca 0x18ec2b483e71742)))) (q (q (q (w 0x1e043c685430f2a 0x143411d84230842 0x150e2dd83830a22 0x137c371c8e11ab1) (w 0x27ae6dd883891eb 0x180a24dc6430935 0x1842557c54d092a 0x2f5257dc7810f1a)) (q (w 0x2c6e31d8af90cee 0x1694319869d1935 0x2c6c3c588bb17a2 0x11743c387810f2a) (w 0x1a7410b8a149667 0x22ec26b8bd113ce 0x85e3c0878d0f16 0x2c8c32d8777148d))) (q (q (w 0x1e043c6859f1606 0xeb43ae84688cb7 0xea2234c6551646 0x22f23aec35d0eba) (w 0x2ac65785c109c2 0xd34211810f093e 0xe141b284690eee 0x2c8c2f188d50a8a)) (q (w 0x183a055c06d0eba 0x1d7459187770f1e 0x1a12211c7810f1a 0x108c5498a571516) (w 0x85c2818b230156 0x1e043c68b330bc6 0x1e1422e87870eba 0x141210bc06d15f6)))))) (q (q (q (q (q (w 0x85c1bf83a706be 0x2bec3c2845d0f0e 0x33140e5421780da 0x108e625816909aa) (w 0x2a92234c49d0635 0x27bc18d44e18b8e 0x2fbc588877f0f2a 0x14d432181e908ee)) (q (w 0x992242c78d090a 0x152c6a3426584d6 0x1be420b82650b66 0x190c39c82dd05f2) (w 0x20e426742dd83d2 0x379420b86430ab2 0x14a42428643082e 0x85c3c486f909b6))) (q (q (w 0x1d940f4852905ba 0x1f343c441e9890a 0x1f458488f50b12 0x190c25b8839096a) (w 0x1c643c586f90b4e 0x169c26784850eca 0x7a432185d70f0a 0x12143718764842f)) (q (w 0x85c29781e90f16 0x11dc32189ea83d3 0x11dc26681e90f0a 0x7a632181e90f0a) (w 0x7a60f4849b0f0d 0x180a10bcc670d05 0x19c458342dd9b5e 0xed42a983c0890b)))) (q (q (q (w 0x23543b2449b8dbe 0x6bc41782ca8dc7 0x116c07286e30a56 0x276c1af831d0ad6) (w 0x2a43c9881d15fe 0x1f0450146e38942 0xf1c2a68d4d03b2 0x1e2424e8cdf0d4a)) (q (w 0x2bfc643861f0416 0x15ac2bc82090dce 0x172c142882f18e6 0x1e043c687390b8e) (w 0x6bc29586e30bc6 0x2a43c980050f0a 0x2eb2142c1e90f22 0x15ac30f831d0baa))) (q (q (w 0x6bc295844d0a36 0x5c41e784ee8d4b 0x19a42a680210c06 0x19fc64580f70dde) (w 0xc8419382cb0baa 0x6943c0878d063a 0x18432d47778bc6 0x140c010817910b2)) (q (w 0x2a43c980050dc6 0x5e613481e90f22 0x1042cf869d1941 0x2a43c987810f1a) (w 0xda32dc37d0f12 0x11240bc8085006a 0xe7c40686770dde 0x2c0c32d8719114e))))) (q (q (q (q (w 0x187c2b5887706fa 0x170c2e484d50eee 0x6bc29581c10d4a 0x238c24f849d050a) (w 0x1e143718789034a 0x140c0f48791000a 0xde05487930bc6 0x178c01b84db0d49)) (q (w 0xde14280a90f26 0x10a43c483591215 0x101c33b80ab0a8a 0x1e1428187810f1a) (w 0x1e440548793000a 0x35ca042c76503d2 0x584105834901ca 0x2ae281834d11c6))) (q (q (w 0x35cc0b0c07b129d 0x7620bcc0fd0112 0x2584142c9b716a6 0xe7c37c81790dde) (w 0x214055849f0e32 0x1e142f187810f1a 0x2a43c98765000a 0x1e44371803705b6)) (q (w 0x13a201bc79503d2 0x9a41d1840711ca 0x135439c81011b96 0x23841be81af0a36) (w 0x1e1426f852b10ee 0x12c4578408588ba 0x2ae3c28b3d06fa 0x187c5fe8c6719bd)))) (q (q (q (w 0x2ca20bcc5b50b76 0x194460817911c2 0x372c10580ab00d6 0x137c042856b0202) (w 0x1e143c0878d0e72 0x14ac0d781c108ba 0xa1c47982ca810b 0x1bbc104842f01f6)) (q (w 0x2ae39c818102f6 0x27cc18e86e71539 0x15ac0558acd0f26 0x136c64e8a4518e6) (w 0x6bc29580850f12 0x1e5401b87870e72 0x7a40808656810b 0x2eec3c989f3063a))) (q (q (w 0xdf403683a506b2 0x148c3b28503130e 0x61c5a540ab8f12 0x10bc2ac86ef185e) (w 0x283c31c89171a9a 0x127426d85230b1e 0x357c3c4417995fe 0x61c0bc8792830f)) (q (w 0x15ac3c480ab0a2e 0x2143ca80370f0e 0x19bc1af849a8157 0xd8c56681750f26) (w 0xe940ae820d06b6 0xdf40e581cd11aa 0x148c28d85190322 0x1e2426d80ab00da))))))) (q (q (q (w 0x11743c287810f1a 0x1d943ca80370f0e 0x2bec3c240ab810a 0x238a0bac78708ba) (w 0x5e62a385e908fa 0x5e42cd8ac314bd 0x237c1f1875102c6 0x5d44708a3d00da)) (q (w 0x2143b280ab09be 0xdc3c3845d0f0a 0x1e5428187810f1a 0x21601a8cb0806f) (w 0xea435183e30719 0x2ae0848d93074a 0x8b201bcb1b006d 0x3024237417587b6))) (q (q (w 0x26445ce85c5170e 0x1e5419b84c10c76 0x10d42198101006e 0x290c6a6418783d2) (w 0x76c37786f90ace 0x19dc16d81ad03ae 0x10bc21682cb058a 0x10d421981010b9a)) (w 0x159c37c41d783d2 0xdc0eb846f15ca 0x10d421984b10202 0x1d783d2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8120885333),(5,139649050722388),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,85771705958532),(17,26391030702085),(23,936845489248256133),(27,127005875404852),(33,824248351939559476),(49,391858250309730311),(51,56628070391815),(52,88255274419400942389723140),(60,8707822583874506072197),(66,8707908163810150654085),(69,1139537711398051893),(75,571993285661066193087746924678),(79,62870636630557474967060520),(84,139103724535895),(85,252565763055592064197389885446),(86,155037179535383),(88,122055791108238),(103,9297969755651077996684),(111,5755942663878540451924),(112,16979255381),(120,92915846799445),(121,391843407506776071),(140,1126021967331434643),(142,1126021967331868859),(143,981889732597473426),(153,9445872503450890461341),(156,7674705805214861066376),(165,140204444541154),(166,55528894341140),(167,490925348289396781),(168,140751985631377),(169,16711868585),(172,8449342941223417585685),(173,17114521813),(176,936843840786145422),(177,55528357437448),(181,262473816915476627055050080276),(182,486444291670253573),(184,10773132750418941878276),(185,10773348923201055662084),(186,71334445664062866655125668),(188,2576128493783130503864789330575404),(195,824257696311713844),(197,810742502202318980),(198,1026915284316102788),(199,64382531747820410990805124),(203,55531042127925),(208,262460819745340580137078677510),(209,8412652158497456267406),(210,68727664844845),(219,16913473660),(220,127008962437301),(221,819750800968704134),(222,1035923583082487942),(223,1035927981531652230),(225,2287666511357753499685),(226,67624193400852),(232,139102516093015),(234,127006881996969),(235,855784546594627636),(236,69827377856572),(238,56631157776391),(240,11953940565910712549380),(244,16711581748),(245,1139536064345866327),(246,761166616981053492),(247,69825095983126),(249,88255274414892394825711620),(251,1148554259321241812),(252,1806001728584532012),(254,1135024216435089460),(255,17181663448),(256,8523726907),(258,3800470679780835377161),(259,117108928127037),(260,102266259734690),(263,3911173669917072728105),(267,262468980437398880948345544710),(271,1153052362061512877),(272,4787215711311954991283090314657960),(273,9445872431976057176117),(277,138554371768461),(281,56628540219439),(283,56629546967087),(284,30239925592079),(286,30240126828564),(291,62871780360216891752513671),(296,8191282194922742087814),(298,1040455773099253903),(306,102266460979345),(311,1319612968828518444),(317,38388006936194703507505156),(318,1153061707238965410),(322,314474552821464660763698806844),(325,8389484597),(327,3394583752918373408805),(328,9224371949235441213587),(332,140204712419449),(334,11207516196),(335,1139547059462045783),(340,1139527816062607517),(342,96216999379084),(352,1121523316177797284),(366,20771662155538044174073443522212905004),(367,574473998380395573308752715798),(371,8781695141208057888974),(375,139102583488597),(376,14966907031),(377,619038331847659695132846284983),(387,1135024216367661142),(388,1139514621251829917),(393,139103590588585),(395,138551150149788),(396,1837520880809984078),(397,69827377741879),(407,1148522920622260386),(408,140200551743650),(410,138551150108828),(414,7181353014),(419,80273342496835),(422,6308945939),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(427,124804368744580),(431,69827377635407),(436,47834460241940),(438,136905171460325),(440,558512880086581315),(441,120407060562062),(442,139103723774005),(443,116561924366468),(444,125358017388676),(445,125358554259588),(453,3020234788),(454,12027736550504854511622),(459,8818507533770757832839),(460,140751851282566),(461,126457663250566),(462,1139547610292060348),(463,117110270566547),(464,1148545463832150192),(473,69276145475639),(474,15053020595190753755202),(476,923326993851793540),(478,932334193106534532),(480,68726725238869),(481,986377388634980484),(482,119860593524899),(488,13429792702690895822924),(491,1044961022799651021),(493,14228693133),(494,13540410107939457957927),(496,8389492795),(502,38387453479846891496267846),(504,116561924366501),(505,103907406004244),(507,17181638863),(508,1071983719874216099),(512,1139528367697362984),(513,1148536116372553878),(529,71939609554600744015953925),(530,14647120165776485146642),(537,1117010369560608820),(539,4501446957881608257557),(551,9187505485982911357012),(552,38388006958739093010702380),(553,1153061707239112815),(558,118211795648564),(559,574474002033404895991241785513),(560,572013783363805225),(561,569517405619501529370367246504),(562,32040039506532928642973762),(563,8523395679932774629508),(564,122604070346807),(569,314468810313127516583130972166),(576,32039855025580842439712786),(578,118478530774899041715535912),(580,1139547059529613432),(581,77380587318578411578368052),(582,959367338091946117),(588,76775608125120868756103308),(589,8275532635339926829490472726577196),(606,140204712845519),(609,139103657238630),(616,136904097595599),(617,138546787311701),(620,216060880781411),(622,2150190453584585946954439795556356),(624,140204444147891),(626,3726688205987186515988),(629,2576175536713622981926657091674158),(633,56628540153892),(634,9335079421529151479956),(635,1153060607123431581),(642,12080627764),(643,172884213794315995133209796394834230362156),(650,56630687809591),(667,1463717712080592900),(668,454917444138770437),(673,6641372858721038393396),(674,5369266217),(675,3911115112128344326210),(676,9445872502352250314772),(681,1639370194458083372),(682,307039658735623721469522329636),(690,117110606110867),(691,113812205387921),(692,2555858464788686812878580388053010),(697,1648378493358686254),(698,1648386740299874350),(704,140202431127709),(708,1144045712428351662),(711,8560329705974398378119),(712,1153058409173934249),(714,1144014372185038888),(716,2150098843603716459575852614696964),(718,9335092958717722132648),(719,69827377602630),(720,779215654804922503),(721,46733808074805),(722,463926292795170823),(723,14027227188),(745,140754602909886),(746,1040435979809603719),(747,140754200363221),(749,130300517498933),(750,1121522215793647785),(764,1144052860663316666),(772,47832447213575),(773,55531041890345),(774,7181492262),(775,38387158331941711203450884),(776,4612163455518931173417),(786,1639370194458026028),(787,1153061709118496990),(792,571987392802971689),(793,13503584172140067930182),(802,1751936540138848260),(803,2751774756),(804,1769950938648330244),(805,1787965337157812228),(806,68725651447861),(807,1751958533056086060),(808,1823994134176776196),(809,3318039),(810,1842008532686258180),(812,56631425687559),(814,963825851366547497),(815,262470492037476332793191841836),(816,3186971),(817,3219739),(818,3350811),(820,3252517),(821,3911115112128344268866),(823,3350821),(825,3252519),(826,4095641094161963606038),(827,119860794654772),(828,3350823),(829,1769972931565568044),(830,14646976032994075500562),(831,1783483730447679532),(832,2150185501824244297445361305305092),(833,1819512527466643500),(834,1842030525603495980),(836,3350833),(837,14499402080404399087634),(838,38388006936220543708807228),(839,14352044320389790793794),(840,14499618272979467206722),(841,17181688015),(842,391851654649405462),(843,14315123807345938309124),(844,14647165200672978731078),(845,3318085),(846,6778568709),(848,3252551),(851,136903627571369),(852,14610298737421724516418),(853,140204712976574),(854,4685936913316762279958),(855,3318097),(858,572013782222954537),(859,3318109),(861,3318111),(862,56630687965263),(863,2150190463256988754166538337533956),(864,139103791849648),(866,1044962115666501687),(869,80273342496875),(870,4686036000755170132021),(872,1026900988382969956),(873,954843394345042004),(874,1134987379439861884),(876,1143994578694602878),(878,139104932765865),(882,963850593599782998),(883,8449433042908752453794),(885,819735405523927094),(886,1035908187637710950),(889,139103724052567),(890,80274013601924),(895,5792975780109901430917),(901,454896551270432809),(905,1040449722765156487),(911,1153060607526371541),(917,68726725271643),(921,122601385639958),(923,8412611612899153444905),(925,68726255427661),(927,75566055026152235596988563),(929,140197531533444),(930,1148556459015700687),(932,77380587570814081209483421),(934,8781695141208258961583),(936,55531042119757),(937,7181492294),(938,1153060609539743912),(940,1121515618052923526),(942,68726255362056),(944,68725181653069),(949,999903583431532686),(961,454900949786730532),(971,1491011),(972,454900949786730537),(978,126457663250575),(983,138548934582325),(985,2150098844208105591415719610859524),(987,2150098844208105591415721020260358),(988,122060220833863),(989,1117012568181407864),(990,68726724976693),(991,936828446482432135),(992,1126021967331893405),(993,9150292210922579591288),(994,1116972980930379896),(996,2068969203979667413389927084244996),(998,1153052362061684941),(1003,69521425950599287018021011),(1010,14647012043646870560774),(1016,69827243204646),(1021,37480611536681379444654146),(1026,139103523553380),(1028,14647106646730057334788),(1034,56631157776466),(1035,828761848849604741),(1036,855785096552554646),(1037,14430150839),(1038,69827377741886),(1039,51682885672982),(1040,67626139820100),(1041,563009333223923780),(1042,1139532766214004893),(1043,21103644531929143198848045331077283846),(1044,46733271195701),(1045,46733271162933),(1046,32989040254996),(1047,1071984270166614182),(1048,1153061708313116883),(1049,2048766033420227578026672261546020),(1050,9445854492903893410006),(1051,127008962633926),(1053,71939646596776408280121521),(1054,9445872506201884500116),(1055,34088551882774),(1056,8052379075887457752606388582162453),(1057,846776246285262988),(1058,633897237842002364171157274676),(1059,60480052568134),(1060,9372081020809457844379),(1061,71939646596776408078729384),(1062,9445881510652762488994),(1063,1153060607525593172),(1064,55531511914532),(1065,1148519072331612310),(1066,846779544820154508),(1067,1040424431178670135),(1069,140204712566946),(1070,69827176415287),(1071,454893802491289620),(1072,17114833084),(1073,2875675),(1074,1144045709810942134),(1075,140754468774076),(1076,950360688592978068),(1077,846777897163399315),(1078,959370087072440467),(1079,55528894136325),(1080,1153060609606459549),(1081,105015844151461),(1082,140754468577468),(1084,16980361423),(1085,136351858475049),(1086,1513252360850800648),(1087,1153058409375244457),(1088,8191178622027722571918),(1089,9445872507302470000848),(1090,8191322751510926254246),(1091,1139532766213980314),(1092,46733808001044),(1093,67103279122929153664589974),(1094,1144045712428294318),(1095,127008962617540),(1096,968375087236669494),(1097,69822679760934),(1098,1017933926738911410),(1099,2089123),(1100,274854729019115366590001463342),(1101,1153061709319749794),(1102,32039670540121858879045636),(1103,454892702778163205),(1104,1139514621721690274),(1105,32989040255012),(1106,1148557004073312406),(1107,1126021967331868829),(1108,495452588020785190),(1109,34088551882790),(1110,463926292661051433),(1111,9371945888628964769934),(1112,136904701681880),(1113,8523427206229543993549),(1114,14430150789),(1115,1017933926738911415),(1116,454892702644117542),(1117,1035926876180766772),(1118,69827377856604),(1119,69822679785510),(1120,1319610221861552137),(1121,68725181440053),(1122,68723033915412),(1123,77380034150470326601253037),(1124,529893349580335113500292333620),(1125,9445804950007913750701),(1126,77380550686333686760734924),(1127,140203706269883),(1128,833265998501306502),(1129,1148555905367113890),(1130,5369282601),(1131,55531511914578),(1132,9334710100518767632471),(1133,67102135280663800927461526),(1134,69827176136751),(1135,4698177577),(1136,1026919676791791668),(1137,4686022489958167199788),(1139,1026920776303419446),(1140,563017029805252677),(1141,139102583545977),(1142,819754093932625941),(1143,81919790981188),(1144,846777897297813668),(1147,563003834994483255),(1148,46732935602212),(1149,9445872495206566756540),(1150,130300517498972),(1151,8449437548707872874653),(1152,1148554259388268664),(1153,140203236073634),(1154,68726725247027),(1155,563009333827764284),(1156,851279847053607069),(1158,563000536661000252),(1159,1139510222534189204),(1160,140202431103133),(1161,382843355278901268),(1162,1153057858009006200),(1163,999917328870719671),(1164,218257487446025),(1165,46732801359908),(1166,47833453936695),(1167,71333560125763489279221905),(1168,1121499673590669476),(1169,619027450555899340452879679645),(1170,92368640589844),(1171,1121500773102297238),(1172,9445872504003733766317),(1173,69825297104947),(1174,572008833883758630),(1175,4095636594410358423596),(1176,8560320682276428357652),(1177,918843738142515350),(1178,22542538678277),(1179,117661570228358),(1180,30240126844950),(1181,59380540940373),(1182,391851654179504150),(1183,8560320698775009263749),(1184,68727664902197),(1185,463901001544704022),(1186,8043735294171023548500),(1187,9445795929614452318384),(1188,7674638263315883761806),(1189,4612140932571314167849),(1190,563000534983155732),(1192,55528894308390),(1193,9335034403677772824780),(1194,1148544913942167758),(1195,113260906021007),(1196,120409140994196),(1197,81919790981202),(1198,122060220833942),(1199,76169374120719644240347284),(1201,140754603163886),(1202,463924641380319239),(1203,1153058409375260853),(1204,463901001746030614),(1205,67625669918740),(1206,127558718431395),(1207,105016045478050),(1208,69825901289527),(1209,1144039658134085701),(1210,1153052362061488304),(1211,3221561382),(1212,495452589698629654),(1213,140754200207544),(1214,16711868600),(1215,1026919677798555669),(1216,114360954527880),(1217,140204645793916),(1218,16711999672),(1220,17614319630946929699888993048595595268),(1221,846771848238760081),(1222,120411020517574),(1223,55531041751060),(1225,2576175536713438500976221296803900),(1226,3911124121526621863942),(1227,314470321470415540720478142508),(1228,120411020517511),(1229,8412674667698426544285),(1230,569516195697485668369336287366),(1231,1031444175731146949),(1232,572025877991907383),(1233,140752388292815),(1234,828762948898177174),(1235,140751985631439),(1236,140752186966231),(1237,1071983720074371111),(1238,828762948695810071),(1239,136904701575352),(1240,8781474434586324025489),(1241,1116993323036344440),(1242,262474421894980846719814647812),(1243,69827377725500),(1244,56631157776406),(1245,109408319979558),(1246,311994441502525245713119985710),(1247,846777897163235461),(1248,103366643654804),(1249,105014636109975),(1250,140204712960188),(1251,56630687973398),(1252,1044962122310688903),(1253,1022420481855627428),(1254,1022418282630906004),(1255,127008962560166),(1256,6789226075723526119559),(1257,67102135271651103778979985),(1258,8449437547608159715461),(1259,55531914567716),(1260,828762948898250902),(1261,69827377619015),(1262,32039928803546090068017158),(1263,999900284628361366),(1264,96766755176584),(1265,846767450192248965),(1266,56631627399206),(1268,139104060145787),(1270,17114579089),(1271,17181638751),(1272,9408884439714182652111),(1273,69827377872958),(1274,9445881505702812680354),(1275,140204712845502),(1276,68726255427637),(1277,37782842991582288160604226),(1278,125355601207437),(1279,139104932765880),(1280,17114833103),(1282,522466313918402277334697787524),(1283,2150190453584401461496005454520324),(1284,8707800064226497896581),(1285,846777897163571333),(1286,88255274563533723457126437),(1287,127008962699471),(1288,1117012568382251128),(1289,382843355748802580),(1290,2150190453584585897409895756611588),(1291,140204712976546),(1292,77380587534761645697310888),(1293,1787965339640979460),(1294,64079746868077093224218708),(1295,495452590638030889),(1296,9408654724793481052317),(1297,137453652074653),(1298,139102919516317),(1299,118209647976595),(1300,4320519702126633306262720460529668),(1301,4161200147),(1302,140203236565127),(1303,1153060604975890594),(1304,1026918033095172228),(1305,8449590689239293116622),(1306,463924642386993193),(1307,7674638261116860506245),(1308,69822679752751),(1309,55531042111529),(1310,8412670159699879526452),(1311,13503588686185123004494),(1312,16980590821),(1316,117112082825237),(1317,16912310332),(1318,8412674679793524318365),(1319,68725651243067),(1320,116561924366471),(1321,247724370938896392),(1322,1117010915222388856),(1323,69827176046639),(1324,562979093835259945),(1325,32039854985043497789702152),(1326,9150431836806961201300),(1328,13355319304),(1329,262474118076930293647676858374),(1330,309517049787042102961596702726),(1331,1153061709319749815),(1332,968375087236694163),(1333,127558852722851),(1334,30239858483222),(1335,9371909859826039488560),(1336,1153060607526084765),(1337,8389361723),(1338,139104932528297),(1339,56631426277455),(1340,8781713154505847472297),(1341,59380540940356),(1342,936845489248239751),(1343,127558852305022),(1344,8523702366),(1345,51132660031496),(1346,8523595835),(1347,454917444675936324),(1348,56631627014151),(1350,108312969494662),(1351,57430765657770606170251351),(1352,1026940575633997924),(1353,55528558764037),(1354,47833453879334),(1355,118211795656861),(1356,118478530806414892184436742),(1357,1139528367697477686),(1358,968378385771675814),(1359,17114824828),(1360,17114833101),(1361,7181475908),(1363,1148557007630278818),(1364,140204712902818),(1365,1153060606586691772),(1366,269902968788186869195566759980),(1367,563017030409297997),(1368,1153049061915754605),(1369,29140078370836),(1370,68727664525357),(1371,1139528365549494324),(1372,1044962122311065775),(1373,981902380337037398),(1374,1148548762098712766),(1375,1769950940997263366),(1376,9408979010355669147810),(1377,50583642480708),(1378,75264081897717705106325636),(1379,56631627382820),(1380,144296838723706290810587421936514179940356),(1381,116004651442244),(1382,139103724937380),(1383,124809201172684),(1384,140754468757692),(1385,76473339803779800006672529),(1386,74960153031586150884679800),(1387,76776087749504217673031735),(1388,47832447131668),(1389,62266690315175158296526992),(1390,77380661366798129219485894),(1391,122060287877265),(1392,77380661294716892325626013),(1393,51133398310982),(1395,16711999703),(1396,1148536114828992693),(1397,71939794170730649035915445),(1398,1130504673687797908),(1399,999917328869679127),(1400,70126220933327874010955926),(1401,117110136283270),(1402,564557484106178380711255556244),(1403,1139537157682937943),(1404,17114652891),(1406,311992023466418580665611681858),(1407,69827377872990),(1408,77380661366798127675490449),(1410,923341288241266833),(1412,114360954527884),(1413,64382089111547529435299997),(1414,792713258406576263),(1415,17181663440),(1417,68726255534157),(1418,6241755206),(1419,12027736550504988786756),(1420,56628540227631),(1421,140203236163636),(1422,17614360195764928077450771906454241284),(1423,56631426162767),(1424,130300651741244),(1426,75264155684703894810968198),(1427,130300517253180),(1428,88255311515560969450618884),(1429,131406874075174),(1430,16980361372),(1431,1144052860663316671),(1432,986372990856986758),(1434,824244503850303620),(1435,16980590828),(1436,120407060545676),(1437,140754468946149),(1438,55531042029576),(1439,490917101146767368),(1440,130298906689604),(1441,16711606441),(1442,120410819035284),(1443,1044961022799421613),(1444,140754200355000),(1445,129757876101284),(1446,140754200338616),(1447,140204444524728),(1448,1121526065091354820),(1449,32947139713126520442175554),(1450,972895731307823254),(1451,6678478045741919027240),(1452,1130528865292820684),(1453,69520245219352135872135336),(1454,1153058409308528824),(1455,262471701406067351385574752260),(1456,56631627522084),(1457,14430150804),(1458,1035925232349929606),(1459,8449437547608159789189),(1460,70126220951332925597876375),(1461,1153060604506030237),(1462,2535563674273669517611378934382658),(1463,52232909922324),(1464,57732997103667068974366868),(1465,47834259308599),(1466,140204713033943),(1467,5839020087),(1468,70126147164364327542497429),(1469,5704802357),(1470,118761551708293),(1471,71335183677954199131553924),(1472,548905),(1473,69826370789398),(1474,140754602934447),(1476,140752388219025),(1477,999919526551462038),(1478,17181687953),(1479,16980361361),(1480,7305658333200229924999),(1481,113812205592726),(1482,5839020054),(1483,9194487876),(1484,1071984270166999175),(1485,1153061708312993982),(1486,140754602811582),(1487,129757943210147),(1488,56631426146372),(1489,140754603065534),(1490,9445881505702342918306),(1491,1777731),(1492,548885),(1493,136354408792184),(1495,139103590449315),(1496,140754200355032),(1497,14647097636781151133702),(1498,69827176546359),(1499,631425288912419899384035377314),(1500,999917878962176135),(1502,16712007895),(1503,1139538264443338916),(1504,140754603163879),(1506,16711999704),(1507,69822679760918),(1508,69822679785494),(1509,140754603163711),(1510,50583239294995),(1511,140751985573983),(1512,6912925715),(1513,139104127328388),(1515,262463237855265752722788368388),(1516,792729751416569992),(1517,139102919516314),(1518,69823015346224),(1519,126457864577158),(1520,117110337872035),(1521,69824827285557),(1522,16711925976),(1523,1071978770998018190),(1524,68725852823612),(1525,923334691171475592),(1526,139103590326429),(1527,140754199961769),(1528,56630687752233),(1529,1117020816129425449),(1530,9445881511201579065520),(1531,125358957011044),(1532,118208439771199),(1533,1002769818647417039808016850965),(1534,55531042127892),(1535,16980418748),(1536,17114833125),(1537,1139536064413335652),(1538,139104932921528),(1539,140204444549304),(1541,17114833132),(1543,14497218655),(1544,463926292795285545),(1545,3221561380),(1546,98967322140813),(1547,712771),(1548,423386197419933718),(1549,32988906012695),(1550,16711876753),(1551,139099160354837),(1552,981901280825409620),(1553,923324245609709713),(1554,136904834859108),(1555,563017579627978772),(1556,47834460635158),(1557,60480052543575),(1558,1148545463832068262),(1560,936861435589664925),(1561,60480052568151),(1562,88859848225856477404135430),(1563,64381498707634834069553192),(1564,15089819494550180372486),(1565,77380661434355418943291554),(1566,423386197889835030),(1568,16980476092),(1569,307041169597790880169370075156),(1570,563000534513369133),(1571,418881500093194260),(1572,1153061699789250623),(1573,55531914207237),(1574,56630687997974),(1575,8560320698774942154901),(1577,67103315912816914985099409),(1578,7858979559828005453894),(1579,140203236565190),(1580,16711983319),(1581,118211594469559),(1582,64987511328590275713990710),(1583,262473816140686350512724017158),(1584,10846928735012546469897),(1585,139104932921557),(1586,138003005079700),(1587,1824004582758588422),(1588,6198664521646495924264),(1589,46732801286166),(1590,38085074455495893286748226),(1591,9371513495230343659596),(1592,999919528229519510),(1593,1044962122311000230),(1594,563017029335531597),(1595,727939572700690847966047551493),(1596,119688268305299409180672066),(1597,51682885427238),(1598,119860593524880),(1599,1148536116573946006),(1600,17181688013),(1601,118211795894468),(1602,68727664771117),(1603,69826371084375),(1604,572017629976780822),(1605,2576128491667288936085707345477676),(1606,262472003489939295253937274900),(1607,17114833079),(1608,124808865546388),(1609,139104932520105),(1610,139104932896981),(1611,16980304017),(1612,56631425835015),(1614,1071983720276615337),(1617,495452587550883862),(1618,454892702778335252),(1619,140754468831411),(1620,116558701961237),(1621,130303739011220),(1622,71335036027438216833499268),(1623,32039965719555534293139522),(1625,69824827506767),(1626,119860593524892),(1628,17114529937),(1629,1153058409308151977),(1630,959382182505652357),(1632,47832917008437),(1633,65894242622850078675615876),(1634,1071983720075411495),(1635,1135025317892554806),(1636,140754603163831),(1637,140203236565158),(1638,454892702644117512),(1640,140754603065407),(1641,17614360195764928077464284904494039061),(1642,9371981886633818906665),(1643,46732801130504),(1644,463922444504588329),(1645,463901001410486280),(1646,8560329651539981877303),(1647,1819524075560099884),(1648,47834460635191),(1649,14430150852),(1650,116561924366485),(1651,16711983317),(1652,815249400095998013),(1653,68723436593188),(1654,9371945897975350673543),(1655,11207573545),(1657,32947139744644019507281964),(1658,55531041947701),(1659,9408978992213727133853),(1660,14430150864),(1661,563017029469773901),(1662,14905203422929881440260),(1663,68725584339012),(1664,68726255476821),(1665,69825901322327),(1666,191323345494095),(1668,67627347927078),(1670,140202632183860),(1671,591805464999363113123472277638),(1673,47831507435527),(1674,1139536612959887380),(1677,123616465476733269268643844),(1678,52232909922372),(1679,9408875406123427233942),(1680,5839020053),(1681,139104999612573),(1683,441403896880578610),(1685,572025877991931983),(1686,104465954168995),(1688,55531176370196),(1689,2089105),(1690,17114652855),(1691,495452588557656105),(1692,68725584339004),(1693,16980312209),(1694,1135026966690889852),(1695,1153051262549565585),(1696,129757876101316),(1698,6375989316),(1700,828762948898046100),(1705,69827377356839),(1706,7181475925),(1707,981897982156128310),(1708,56630687858729),(1709,1819512527668027438),(1710,1035947774888738918),(1712,102266461036706),(1715,125909249401001),(1716,1144007222541082709),(1717,1044961020786090148),(1718,981897982156013608),(1720,88859848212345678522023959),(1721,1040432681274671254),(1722,1135006070466060309),(1723,238718270792957957),(1724,6936759492618826784916),(1725,2072783),(1726,105015642783906),(1727,140204377293012),(1728,55528894382125),(1729,1044961022799544357),(1730,980486293956976729561779175490),(1732,46733941866501),(1734,136903694680233),(1736,37480611536681379645997122),(1737,1842018981268070406),(1738,32039855016569794759639046),(1739,262470492295757778017409187846),(1740,262470492295757778017610514438),(1742,51132458631176),(1744,262470492295739762522475110406),(1745,69827377741871),(1746,3136216737647807332357),(1747,56630687998007),(1748,9297978738109106020405),(1749,60150848751903525773131908),(1750,1135007721545826428),(1751,2535563671855448907461402672087084),(1752,116562259910788),(1754,1153060609606852813),(1755,824256600089084054),(1756,314468809833471633322033012780),(1757,17181638861),(1758,47834460512309),(1759,1044936280432255139),(1763,9408979018605227597986),(1764,1153057858411725005),(1765,70126220757663846895992982),(1768,74962108724252676436459620),(1769,101167352012950),(1770,1076487319165960318),(1778,633896635297792662644333117608),(1779,71335183677961894102442152),(1780,1044962114592628775),(1781,314473646016437503046470615084),(1783,125358352932996),(1785,32989308690452),(1786,1130534363857469606),(1787,1153061699252314167),(1788,1842008535035191302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753263 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ca20edc55b14f1 0x1a7459e82c59182 0x76c3c488e109ae 0x1a121a4c7810382) (w 0x15bc4fd849b14e6 0x2b4c3c989f306be 0x2cf41e488e10ab6 0x1d9403688d511be)) (q (w 0x1be420b826b0692 0x1ce4237837d111a 0x10cc3c587810f1a 0xc7430c81e9086a) (w 0xb6c23145178416 0x35841a444638b9a 0x1ce41be888d08c6 0x10b433b80370f16))) (q (q (w 0xd260f484350866 0x2cdc3348c790f25 0x2e842a580c902e2 0x24ec5fe88d7158e) (w 0x359c3c488e109ae 0x82c3c0878d0382 0x96405186f888c7 0x14402a819112ee)) (q (w 0x1d9416d899d110a 0x10b433b834908c6 0x145c2e284190b92 0x75c19683331afa) (w 0xdc3c587390962 0x7a421a84330202 0x32120c3c1870c32 0x22ec2cf8c8b195e)))) (q (q (q (w 0x321c30f84a1064e 0x1e043c6820115fe 0x2adc3c985e30f0e 0x7a43c8878508ba) (w 0x20520ebc037030e 0xd260f487910a86 0x127c219c4eb1325 0x22ec2cf834908c7)) (q (w 0x2adc3c987810f1a 0x11743c381e90f22 0x15b42b781870f0a 0x14140eb80370f16) (w 0x61e342849a806f 0x14420ebc35b0a89 0x10642dd82b515de 0xb40e743498b7e))) (q (q (w 0x114446441cf804e 0x1e4c2f18ab5176a 0xc9422e8787156e 0x7a43c880370efe) (w 0x24bc117884a88a3 0xfbc17c852309b6 0x207434687890ad6 0x178c30889f3156a)) (q (w 0x1dfc19287810f1a 0x11443c2878b006e 0x167443345058eca 0xf9c0bc89dc8a2f) (w 0x15ac211898901d6 0xf9e03683251456 0xf8c0bc88210c3d 0x2cf43a8816307ce))))) (q (q (q (q (w 0x1e244708737147a 0x14143c986410a2e 0xc943c0878d0f16 0xdc22887850efe) (w 0x28320bcc76500da 0x19fc3338a1b0a72 0x16f42df82790c9e 0x224c15b820d04b6)) (q (w 0x5e40cc84f319b6 0xc943c0878d00da 0x1d9422887850efe 0x2c6c3ca4179806e) (w 0xdf463f43e782f2 0x3940778a350f0e 0x20c415882b70b7a 0x1dfc0cc84b719a2))) (q (q (w 0x17145e54423806e 0x16f43c382b118fe 0x143c07280ef06fa 0x108c2b58ca30a26) (w 0x1e2c01b877f0332 0x5e43ca863b07ce 0x12bc68641798eca 0x1dfc1d9878a87cf)) (q (w 0x18641f380370f0e 0x152c2d385ae87cf 0x36ba211c7891276 0x15bc2b688bd07c2) (w 0x178c4f9854b156a 0x137c29888450b56 0x5e43c0878d0846 0x1dfc3c283250f16)))) (q (q (q (w 0x108e01b83e70f2a 0x11460bc826d0df1 0x128c1d68d010935 0xbe45ee45058d9e) (w 0x1414344868504be 0x207455a856f0ada 0x19043c985e313e6 0x7043c0878d0846)) (q (w 0x1134192878b02f2 0x11743bf878508a2 0x108e1f38795006e 0x27cc282c6751239) (w 0x1e1c55b80ef0f26 0xdc3bf81e90f22 0x16dc083843e8a73 0x19042458b830c3e))) (q (q (w 0x1e142b589f30f26 0xc9429c845d0846 0x1dfc3c583e70f2a 0x25aa1f3c179006e) (w 0x2e0c30f80eb0156 0x169c2d840ab864a 0x122c22880ab0ad6 0x2adc320845d0f0a)) (q (w 0xdc3bf87810de6 0x5e41f3852b0a06 0x365a055c1e90f22 0x41c2df80eb16de) (w 0x24bc11d8893056e 0x7a61f783251456 0x29cc24a84931131 0x20741f781e903ea)))))) (q (q (q (q (q (w 0x11743c289f3156a 0x1e4c2f18cdd0f0e 0x1e043c683250156 0x14ac28180370efe) (w 0x1e5201bc17907ce 0x5e41f380371206 0x23040b840378e72 0x310c6c986ce8157)) (q (w 0x1e920bcca770946 0x190444141e987fa 0xf9e259869283eb 0x2aea1e7c3cf11d1) (w 0x187a1fec4a90966 0x108e19281990fe2 0x2c72228c65d0f9d 0x148c5a3445d81ce))) (q (q (w 0x11c44d4448b89b6 0x9e419482e08a73 0x182407945438bd6 0x51c0918b0881e7) (w 0x143e8459b811a 0x190426445a783a2 0x10a417280bc8993 0x22454882090da2)) (q (w 0x1d3c0a0808f011a 0x1f041748208817b 0x23c09d808d1522 0x4ee03e807b0e9e) (w 0xb9625584b51521 0x2f409d8609828e 0x49403a807d00f6 0xde45a240bd8246)))) (q (q (q (w 0x112209dc40d1522 0x13c1bc86d10172 0x1d403e813b0146 0x2341728143024a) (w 0xcc44b782e30676 0x1d3c09180bd1afa 0x101205cc07d00f6 0x103412340998132)) (q (w 0x2f63688019009e 0x1d405c808d0aca 0x26209dc11700fa 0xfd4051409980a6) (w 0x94c122809900be 0x6409d81490496 0x159409586d1022e 0x23405c807500fa))) (q (q (w 0x1d3c6bc807d05ca 0x182202fc0b900f6 0x1b44044812100fa 0x2e603a805f01a6) (w 0xb940a180e5107d 0x36c01b812100fa 0x17c06986d10112 0x35f43cf831d00ea)) (q (w 0x17e03d874f0172 0x46205cc07d05c9 0x2a4410486d10bee 0x1d3c047808d0112) (w 0x2e403a807d00f6 0x44c05e82088233 0x51c3b58149022e 0x1f403d874f0232))))) (q (q (q (q (w 0x28a05ec0b900ea 0x21941228099081a 0x1d3c1988d7d0412 0x4662b5861e8133) (w 0x1fd42f1840d080a 0x22bc07f87df01c2 0xc7404c820319da 0x1d3c19887f71afa)) (q (w 0x1fcc3218b0e8133 0x17c3e88417000a 0x3fc3ef807d1522 0x26454881170286) (w 0x2e402f87d100fa 0x1dc204cc07b017a 0x4ee3f78bf103da 0x103449b8df50521))) (q (q (w 0xc144b788650146 0x1f44e1807315ea 0x1fb407880b700ea 0x1b443a787ef0276) (w 0x1e7c4bf80cb00ea 0x3e43ef83690fbe 0x2c4089814301ca 0x17c3e880990da2)) (q (w 0xcc46be80b900ea 0x17e3a7807b017a 0x1b4421882ed0921 0x22409a8a910412) (w 0x2f402f808f011a 0x1ec03e80750172 0xbb4453405f8e9e 0x4fc046874f0412)))) (q (q (q (w 0x187c1f78aac8133 0x1ed43f78941103a 0x1784058c64d092a 0x221c14887f70fea) (w 0x11ec04c820b1222 0x23c18e81131522 0x34c3e880b3027e 0x32b204cc0d1006e)) (q (w 0x4b417182090452 0x1d3c06980990826 0x266046811300be 0x4a2059c1c31145) (w 0x266089805f0132 0x25bc050841305c9 0x1d3c04c8143025a 0x4a204cc11300be))) (q (q (w 0x17c04c80af815e 0x17c05740998226 0x120421f40af8226 0x1934249841b08aa) (w 0x34c3e884b10fbe 0xdc3fa8129017e 0x127404689090612 0x1fbc05781450282)) (q (w 0x44c053805f0e9e 0x17c089812d0132 0x30c407180ce8133 0x17c172841706f6) (w 0x17ec14484350132 0x29e25887de8133 0x26604c87f501c2 0x2be20a855d07bd))))))) (q (q (q (q (q (q (w 0x1f6a05bcbf10fd9 0x1f4a05cc7e909a6 0x9cc04580ef1286 0xa2454d876d0f9e) (w 0x8f408481ca817b 0xca407380eb104e 0x34e0cc88ab12d2 0x90207cc4ab114d)) (q (w 0x8e42b7819d0466 0x9cc564413b8656 0x7b66d7843c8387 0x1f7211cc4af1749) (w 0x1c82120c7eb000a 0xb22122c723000a 0x1f4a027c051009e 0xa5a123c7e1000a))) (q (q (w 0xc0c0ec8253842a 0xb8e57b87e08523 0x2c92176c5a70fbd 0xec0e980e3002a) (w 0x11dc29284db189e 0x54687884a83a7 0xec0c580e303f6 0x74c627852509b6)) (q (w 0x2de423b852509b6 0x11dc29284db089a 0x38c23a879c81c7 0x82448489c081c7) (w 0x1cf441a871b0af6 0x2d1c4c280e30c86 0x22c423a84db0a4a 0x16c2071c98505aa)))) (q (q (q (w 0xfc6d841d39076 0x1e7407880e28653 0x1e8c23b84750f36 0xbdc41440e39162) (w 0x36fc373845e8657 0x2ae416885910b26 0xcee2ee84db0a4a 0x25021b4c4bb1715)) (q (w 0x16e44a044058bc6 0xfee1fd87588863 0xbca22fc63d0ea9 0x101439842f38bee) (w 0x305401d80cf006e 0xb04562854b0ab6 0x136c0a581b916a2 0x379201dc45f036e))) (q (q (w 0x20d2160c4fb0652 0xca632184750b1a 0x147400982bb05e5 0x20d41cc831707fe) (w 0x149426d80cf099e 0x261422f800d0372 0x15641bb8ce507b6 0xb042ad82090652)) (q (w 0x29ac55c81b90c86 0xec26d84750a4a 0xee0718bc508ee 0x38c01d833b1939) (w 0x38e14482d48077 0xa4a15dc3010d09 0xbbc39042c18862 0x1f7c30587ce85df))))) (q (q (q (q (w 0x12fc23742f38802 0x182c3924317871e 0xcee30587f48653 0x1d641db840b1199) (w 0x101622787ce87ff 0x2bfa218c60b0fbd 0x4c640844f893a 0x15e42e185c901f2)) (q (w 0x120628f851d0ad6 0xfee32183fb07fd 0xafc00683990901 0x4042948643130a) (w 0x404194840487ff 0x259c01b85d70076 0xffe1ff85290c86 0x3c082cbbd0209))) (q (q (w 0x14a40824491801a 0xffc082c00d001e 0x2a4218803687ff 0x2ef408282cf080a) (w 0xec1ff81b7180a 0xffe29486430bae 0x2ef408282d10801 0x14a432185d7180a)) (q (w 0xfec24087168977 0xafc006803b1762 0x6dc16885290c86 0x12444c283ff0976) (w 0x30b43be43ff8a52 0x2ec465d82bf07f6 0x14a401d84bb1692 0x4141ff800d0c86)))) (q (q (q (w 0x124630587f68903 0x10c405483fb185a 0x2ec45de82bf080a 0x342eb803b1692) (w 0x4144b3803707fe 0x41624085290c86 0x258a1ffc4910ef9 0x10c60a585770b86)) (q (w 0x16c428f805911a1 0x1cfa178c4c505e2 0x2d42d889750816 0x2d602c86eb11a2) (w 0x147a02dc05b07f5 0xb5205ac2f1016a 0x248a178c7a301e2 0x10446408c31027a))) (q (q (w 0x1c6c48480f91aae 0x2d42bc857b05e2 0x2d245d8837b00b6 0x4142e185cb0b92) (w 0x1e6c3ce803b0e7a 0x14a432185d71536 0xbc41698b68816b 0x1e6c01d8bb100b6)) (q (w 0x4f629486430bae 0x26bc02d80f116d1 0x1e6c01d87a3027a 0x2d429486430bae) (w 0x190c2eb879d1536 0x2d62948bbd0a52 0x16c28e85d506ad 0xaf415c81050bf6)))))) (q (q (q (q (q (w 0x14a43218bb1057e 0x2a4179405b8076 0x3dc02d40a9806e 0xb445de80a9036e) (w 0x190c4b385d70076 0x16e05a89850a52 0x32c3b78d310ee1 0x2fdc465832e816b)) (q (w 0x182c2e186291522 0x52c2bb8af90e8a 0x259c01b803b07fe 0x2c2078c5290c86) (w 0x178c18e8d7d0416 0x113a058c64d0926 0x41610f84cf0ad6 0x10445fb82e51715))) (q (q (w 0xf42ed83de827b 0x2b6c02f80991846 0x372c0da8209022a 0x133c08284b505ca) (w 0x178c19480b1027a 0x101401b80b501e2 0x261416880a9036e 0x190c2eb896700b6)) (q (w 0x2d4305803b0a52 0xdc2eb803b080a 0xb44294864312ce 0xf62948bbd130a) (w 0x1cd43a7860b0e8d 0xdc4c282d1007a 0x190c2eb803b12ce 0xbc43ce403d8a52)))) (q (q (q (w 0x190c2eb8bbd0f36 0x1e7202dc03d0a52 0x1d9c02d86a71a62 0x1e7c01b88ed0c16) (w 0x175c01e879b0076 0x4ba02dc5290c86 0x1f4584805f9212 0x2c3c26784b51aae)) (q (w 0x2fc39e86fb082e 0x1e743cf8d310e36 0x1e6c01d805b177a 0x14a432185d7007a) (w 0xf630587da8077 0x16e471837f0a0d 0x2662bc838f0a3d 0x2a639080d71439))) (q (q (w 0x3682058cd690fd5 0x37541b640b5870a 0x3c61ac8973111e 0x41601d8ce10fd5) (w 0x4f624a849318dd 0x1fac20d80f10875 0x4f436784a508f6 0xaac3cb8ad91b26)) (q (w 0x1df401d80e109a6 0x1fac1c2837f0162 0x1fac077881f020a 0x9cc46240b18076) (w 0x2c657380b081e3 0x41614180d5054d 0x1f7409ec4771789 0x160c5cd40b18162))))) (q (q (q (q (w 0xae617f80b2836b 0xae2172c5930149 0xd843b642f1864a 0xdb60098cc28653) (w 0x28c04e821d010d 0x87627a82ee810f 0x11921fdc4510fbd 0x2ed401d43ff87de)) (q (w 0x52c05885e30ad6 0x190c41a414b89b6 0xb4c3aa81b70296 0x11d401b89850c86) (w 0x1cec5b6414b978a 0x1206296887e88a3 0x106c6988a6511ad 0xaac3cb838506fe))) (q (q (w 0x106c07784590076 0x57467444a58076 0x13bc5258271017e 0xd8420d85c11a62) (w 0x129429f85410a76 0x2612252c5fb006e 0x129432e876f05a6 0x12043b744a5806e)) (q (w 0x6dc31f80e10cba 0x10c2240c037094a 0x12745c644318c86 0x2c418d8705094b) (w 0x134c01d86430862 0x52c24087df01c2 0x11a4058414b95ce 0x190c01d8d33099e)))) (q (q (q (w 0x28ba234c701082e 0x348c17744818af6 0x6dc24081d30b86 0x190c380841708d2) (w 0xdc1558529130a 0x2b9c0a5803b0e8e 0xdb20a5cbc508ee 0x12ac44541d38032)) (q (w 0x35ec2ae81d51576 0x394177874916d6 0x18fc23b82f31792 0x52c144808b0e96) (w 0xd8411141d58076 0x75450b80b088d3 0x52c144808b0e96 0x254c2f78a4083ab))) (q (q (w 0xbd4415448183aa 0x22c3e7803b0c26 0xb5225dc14b0512 0x8242c3851b0356) (w 0xaac24084bb0be2 0x24a45ae874b0076 0x75429284db0c7e 0xb560a582890116)) (q (w 0x185c1ac82f51425 0x32c16a856316a2 0x52c144808b0f9e 0x11d423b81d50c7e) (w 0x30b2045c63f1762 0x20ac3e741d58322 0x1fa40a582ff0076 0x22e09e808b15ce)))))))) (q (q (q (q (q (q (q (w 0x1e5c33f884115b1 0x3bc15a81930556 0x1a3c34b413d84e6 0xc0c0a7860485ab) (w 0x9cc52c813c829f 0x20b4420867e827b 0x9cc155879714b2 0xec5f1814a8903)) (q (w 0xee218808b0162 0x24c2045c2d3006d 0x347a058ca1306b2 0x116401d80e509c2) (w 0xec3b983830836 0xb4e132802e8297 0x47621684b90239 0x1bda218caa7006d))) (q (q (w 0x30a43b644bb882e 0x13863b7838301de 0xda277c2e90bf1 0x31c08745259416) (w 0x67c10b452980d6 0x139448d4217833a 0x139606585bd0b76 0xbe051802f00e5)) (q (w 0x252404d805317bd 0x1dba029c1e900f6 0x30da04dc76d000a 0x1463440d981b2) (w 0x14fe54b80368a5b 0xbfc2b1c0db006d 0x12b426845658e2e 0xec270877289a3)))) (q (q (q (w 0x132620884c889c3 0xda13ec4c104f9 0x174c6b64583924e 0xa0c01b4587973a) (w 0x17e06d805e8507 0x36e40381d10fa9 0x148c3078c4b0fa1 0x2c24184458d8a06)) (q (w 0x2c3c610887500fa 0x1d1c20b86411af6 0x164e20989448b23 0xda185c30b006d) (w 0x5dc01b41838306 0xa86150803682ef 0xda152c2a5006d 0x206401b45a7902e))) (q (q (w 0xa8e15180368bab 0xda167c2cf006d 0x210c01b42a7854e 0x35e06b80368bb7) (w 0xda068c0d1006d 0xa6c01b40d581aa 0x37606e80368537 0xda0bec17d006d)) (q (w 0x9fc01b42cd859a 0xa06140803684ff 0xda182c305006d 0x61401b417f82fe) (w 0x6260c48036830b 0xb5a16dc28905b5 0xa240c542d78512 0xc5614483148317))))) (q (q (q (q (w 0xda187c30f006d 0x21c401b430d861a 0x17c647880368bbb 0xda2fcc921006d) (w 0x242401b46099a92 0x18e64b380368c53 0xda32bc9bf006d 0x228401b465b92be)) (q (w 0x19de4ec80368ceb 0xda344c9d5006d 0x273401b468f9396 0x1a5e51380368d27) (w 0xda352cac1006d 0x293401b46a794ba 0x1b8e57080368d9f 0xda373cb0b006d))) (q (q (w 0x286401b46ef95e6 0x1c6657480368df3 0xda39bcb57006d 0x2d9c01b473991fe) (w 0x1d265f680368e7f 0xda3aaca71006d 0x123401b44f789ee 0x1d6665e8036891b)) (q (w 0xda3b2cd23006d 0x288401b476b921e 0x1dfe5b880368eef 0xda3c0c86b006d) (w 0x13d401b42a98552 0x1e161448de689eb 0x16723c3c85b006d 0xa24110459d8512)))) (q (q (q (w 0x1e264cd80368443 0xda3c5ca2f006d 0xa24067478d97c2 0x1e3e4368036819f) (w 0x35d20dcc1b9006d 0x2d1c01b47918512 0xa2614485168f27 0xda28bcaeb006d)) (q (w 0x2bb401b4795934a 0x1fc643480368f4b 0xda082c105006d 0x122c01b40a98152) (w 0x87610e80368917 0x227a01bc05f006d 0x244a02fc36b1112 0x1f4a013c027004a))) (q (q (w 0x20721b5c7d90076 0xffe2f1861f07fe 0x20361af89db074d 0x59606681650479) (w 0x205e0668da5052d 0x206607e80f70dc9 0x15642d983d50a01 0x207e0638d7687ab)) (q (w 0x20861b580e10fc1 0x209e314898b0eed 0x20a61408305054d 0x20d623884271465) (w 0x27b215dc2f90575 0x1a742a944a98952 0x1cac36b88398ca2 0x167c4cb864f0d06)))))) (q (q (q (q (q (w 0xacc285819f04f2 0x28ac4f9856f056e 0x1b7c41c483b903a 0x1cac17c82bb0d06) (w 0x20e62cf846517d2 0x1cac2a9836510f9 0x194448c84a3075a 0x19fc35886d70d92)) (q (w 0x9e432781f90d06 0x3ac41c850b1126 0x15bc2b689711076 0x28ac2f18ab513e6) (w 0x2fa45a941f9903a 0x7e2327c9b703b2 0x7e619287ad0faa 0xb7e60c82df08b5))) (q (q (w 0x1632358c407181d 0x1eb422b82df0b76 0x1514015827a85bf 0xb7c56c87d50d62) (w 0x2fc43e986f30fb6 0x17443e7847901de 0x25c442b87d284f7 0x9ee3e7827b0eda)) (q (w 0xb7e15885bd1469 0x24bc0368a3914a5 0x1a341f7830105f2 0x7e42c6c81d13e6) (w 0xc943d687d50eda 0x1c4c51b86d28d63 0x1f4c380841704da 0x1c84366827b0d2e)))) (q (q (q (w 0x7e435887ad064a 0x109436384a283f3 0x10962e086210906 0x310445a8bd319c5) (w 0x1b1e66387e88d63 0x38426946c98fb6 0xb7e0cc82de89a7 0xb7c18e84531a6d)) (q (w 0x11ac263846e88a7 0x131e20b802e88d7 0x154a379c15f167d 0x181c4a0871387a6) (w 0x11946f5483985fe 0x1fac07288a49083 0xbfc30b87e89087 0x8fc455484585ea))) (q (q (w 0x59c389423f8476 0x7c60f88ceb0f7a 0x74a0cbc89d032d 0x1402214c42b0852) (w 0x1402389c55b030a 0x32042c347bd964e 0x161e19b84b70c76 0x1bda0c1c1830d4d)) (q (w 0x212e39a820b13a6 0x1da43ba8005195d 0x178c30381d907a6 0x121242bcaff0ada) (w 0x82411784eb0cf6 0xe0c2cf812b022a 0x1da439a877512e2 0x61418082f90e2e))))) (q (q (q (q (w 0xbd42e885650d4e 0x12163b8852d05fe 0x6e429186c50ecd 0xc942828bb48acb) (w 0x1214327450581de 0x12843b487751866 0x14b4002876d15fe 0xc040d08510890b)) (q (w 0x11542dd842110ae 0x121430d838303ba 0x14143ba83270642 0x13aa0eec52d0bc6) (w 0x15bc002864f0b3e 0x20744f983830942 0x14b43b4877503ba 0xbfc2b2878883bb))) (q (q (w 0x7743b9852d05ea 0x1da43ba864f090b 0x1c5c25084350a5a 0x15962c387668a0b) (w 0x1c5a2c3cdbb1ad9 0x11c42138bb901b2 0x11c421384470962 0x111e31d8b9c81b3)) (q (w 0x16a2c3c1ff0b0d 0x1e142d6405b8bc6 0x1dc429181b909b6 0x2bfc2b5805b0a9e) (w 0x14143b983d30a96 0x7744db81d90642 0x1df42ca85e311ba 0x1dd437b8d33082e)))) (q (q (q (w 0x3643b7852d0ed2 0x1df4282881c8a9f 0x14b42a786f71a66 0x1592282c0d90ede) (w 0xf9c4aa87730766 0x1c5c3c486190c76 0x14b428282ff05ea 0x1df2296c0d90ede)) (q (w 0x1c5c282852d090a 0xa9a06cc0d90ede 0x1f45844485830a 0x14b61be8b968a0b) (w 0x1de432184770999 0x12d42c344cd81b2 0x3643bc8477099a 0x36606c87790c86))) (q (q (w 0x25042a584bb0b51 0x14bc2b586430c72 0x1de42f18aff0b2a 0x1dbc0ee84d3103a) (w 0x77630c80d90eda 0x12c425dcb8d0ded 0x24cc20c846a899b 0x126c38b83c718ea)) (q (w 0x1db43b487750d0a 0x11ae3bd85e301b2 0x1334235884b0e2d 0xc84193831d0962) (w 0x15b430c85950202 0x137c3bd881d15fe 0x2d942d7446b83ba 0xb2c237805d17be))))))) (q (q (q (q (q (q (w 0x16542b584b10202 0x1784310861d063a 0x190459b8ca70b8a 0x140c0ee846b0aae) (w 0x12bc44d405d8c32 0x1cd420081dd8c6a 0x27b437b440181b2 0x174235c77d095e)) (q (w 0xbfc06580b0899b 0x52c27087668163 0x13343b780050ef2 0x3643b6805d0efa) (w 0x13362f98a2280bb 0x138603a80d7025d 0x7d414482490f15 0x148c1eb86410d82))) (q (q (w 0x350401f837709b6 0x36439a8557159a 0x16520fac05d0ee6 0x1864058881d0372) (w 0x35b2124c0d90eda 0x15dc57c863b0f9a 0x143b78a0f0a46 0xec3bc80d90eda)) (q (w 0xa24124877c8513 0x1dcc29181f50ef6 0x16544f9405d80ba 0x22dc10441f58efa) (w 0x3e2124c4db0e9a 0x123c0a342898b8e 0x92c12682890b9e 0x10b438b82490376)))) (q (q (q (w 0x1cd42ad85591ada 0xe3c5cc805d093a 0x92626d851b0a32 0x9341d28061013d) (w 0x146c5cc81bb0486 0x244a04fc51906fa 0x36c404f81b90196 0xd641ed815d007e)) (q (w 0x1db412484f909f6 0x7d204fc4db01b2 0x15dc3be41f58c32 0x364058876c8493) (w 0x1dec2ce8bfe8513 0x178452042898512 0x10043be8bb507af 0x6e404f856b0ece))) (q (q (w 0x15ac0fa44018512 0x1dec14481b9013e 0x148c04f82490802 0x7d634f8b16813f) (w 0x9264c689990735 0xf5c3bd428988ea 0x15bc19389f30c3e 0x1bda1ebc09f0ee6)) (q (w 0x100602e849d171e 0x107c1d483870fc9 0x110421d87610b3e 0x107e45e86250aa6) (w 0x2ed42898c61074d 0x36bc4cb83e907ca 0x19c420f849508fa 0xaec33d867f0dbe))))) (q (q (q (q (w 0xf962f182f90602 0x144c13f81911539 0x2ad418e861b0b2a 0x107e2f186190522) (w 0x2ab467983ef0401 0x351421c841e8883 0x1254220846507d2 0xf940ec8be9136e)) (q (w 0x1dd41eb84010ef6 0x137c06c876d0ed2 0x27c3b9844d00ba 0x295c1188d08813f) (w 0x26c04f846a87af 0x190c25d409b81b2 0x17404d8779093a 0xec1df828880bb))) (q (q (w 0x1cdc02089948137 0x3643b68775017e 0x27e2b789f28083 0x11ba144ccdf0d06) (w 0x20fa07dc42f01f6 0xa9a1dfc8ab0092 0x32c27a43e591de 0x17406c876d017e)) (q (w 0x7d634881f48803 0x2b1a02fc0cd00bd 0x2d0430a40cd82ba 0x214220fc5e10b6a) (w 0xf4c2d1828f851e 0x1dc406c83290eda 0x30e45fe448f80ba 0x11c58b85bb0d46)))) (q (q (q (w 0xe8c1d4893b09d2 0x1db43b4848f0ea2 0x1dc406c8329089a 0xb62247c3ab00ba) (w 0x12b4290846f057e 0x1e2c2e28d6d0af6 0xdf456887550df2 0xe8c32085dd061e)) (q (w 0xec39d87510ef6 0x364194876d0e6a 0xafe1e3805d0ee2 0x104428815d0ed5) (w 0x29ec2a683d30ef6 0x1dc406c83290eda 0xafc3b983ab00ba 0x319c67e4041891e))) (q (q (w 0x107452d42bf8192 0x2a2415f843f0216 0xafe26b8ba1158e 0x10fc08780250d7d) (w 0x1dec3348d848757 0x32420081710d7e 0x1da43ba82bf0756 0x85426b8ba10082)) (q (w 0xca453d876d158e 0xafe02e877101b2 0x32c02f86bf087d 0x1db43b48775057e) (w 0x135c02080d90652 0x2cf215fc05d0ee2 0x2ca40008025071a 0xed4348866f0d3e)))))) (q (q (q (q (q (w 0xe362dd89d7083a 0xeae1d483e31679 0xe341d580250155 0x16ec4eb84e9042a) (w 0x11343b687690eea 0x1743b880d90652 0xb12012c2bf0082 0x2ff401483290ed2)) (q (w 0x3643b6805d0ee2 0x16d40d280aa858b 0x1dec0148769058a 0x2ff405f815d0ed6) (w 0x1db402e8771004a 0x16d40d240ab81b2 0xed43378b2902e2 0x1dec67f80ab0756))) (q (q (w 0x1dd40ae80290ed6 0x2fc02083290ed2 0x1743b8802517fa 0x185a014c0d90eda) (w 0x2c5a055c641061e 0x1a4435086b30812 0x31fa0b8ccff18f2 0x20c431685211386)) (q (w 0x1df4257863b0aee 0x11aa162c37d13b6 0x5c416283a306be 0x13542a580ab0ef6) (w 0x10ec01484ed09e2 0x1db43b48775004a 0x1dc406c8329089a 0xafc3b9804100ba)))) (q (q (q (w 0x17f41468436804b 0x1e0c509890d09c6 0xca43b682ff120e 0x9402e877101b2) (w 0x1dec32082228053 0xca43b680250052 0x9602e877101b2 0x2abc1da86791ae1)) (q (w 0x1df42f1849f0942 0x11544e387670296 0x1da43ba838316e6 0x1dcc26b841b09a6) (w 0x1db400287790076 0x1dc4012876f01b2 0x2e22012c71700ba 0x2a1c0cb4029896a))) (q (q (w 0x13940b7828f1546 0xec6ae404186c2 0x267c110405d8f76 0x52e6aa87ee81b3) (w 0x5c638085910e41 0x22c53a419781c2 0x1c8c27b829e8443 0x2172146c22109ee)) (q (w 0x218420f824113de 0x2f3a147c7cf06c2 0x17842f7885d0b26 0x1c0443086130fba) (w 0x122423c828f01c2 0x1904110828d1806 0xa360e882ee8443 0x22c4ff428f861e))))) (q (q (q (q (w 0xc3c147872d05de 0x88418787230442 0x2a844808b848443 0x2f8c408428f8c82) (w 0x1cb43208b6b051e 0x1f9a147c6dd0eb6 0xa3e110828f0dba 0x18fc0cb84690f9d)) (q (w 0x8841478c030912 0x23e45d08040832f 0x135c4b2836119ea 0x17ac58e404184e6) (w 0x1fac1928a2b084a 0x2e842a5816f1816 0xaac3cb8a7b158e 0x2c6426b87e31b02))) (q (q (w 0x1a02147c04104e6 0xaac3cb883f1456 0x3041f9429f8fc6 0xc7c3f58b1d10c2) (w 0xa3c1b2829f064a 0x1f8c6c082ab0f2e 0x9cc26b89651632 0xa3e0cb82ed0442)) (q (w 0x116022804d1679 0x1d2c45f88431271 0x17843208612857f 0xefc531823f176a) (w 0x21843f58325117e 0x9cc6c082f505ee 0xefc14f423f8fc6 0x1fac53783250462)))) (q (q (q (w 0x31c39182bf142e 0xa3c171823f0526 0x9cc0e082ab0e96 0x8fe110819705da) (w 0x304171831f0385 0x1e5c1ba80ef1982 0x3842fd80db0556 0x360441688a302de)) (q (w 0x213c610416f84e6 0xbd43208d7b10ea 0x8fc07081d102de 0x5be110819705da) (w 0x23ec3098aab16b1 0xf641fb8aba832f 0xa6c38f844b107a 0x27fc23b819701c6))) (q (q (w 0x65e0f587e70c7e 0xfec01d8bf11041 0x9415581970912 0xaa4391419782de) (w 0x16ba110c06d199a 0x188c55d856b0aba 0x1fac6bd849d064a 0x34cc20b8b8f109e)) (q (w 0x88412c87030c82 0x94176865d07f6 0x5bc0cb85d105b2 0x2fc10e42218556) (w 0x3bc03680bd021e 0x9411080e103d6 0xbba05ec2ab02de 0x3840e887010b22))))))))) (q (q (q (q (q (q (q (q (w 0x1c403787c4843b 0x322c02d4221804a 0x1aa42a38698847f 0x15b425083ec851f) (w 0x6cc6db429b86be 0xf8416e41038206 0x29cc21c8df28367 0xc94366429f85f2)) (q (w 0x39c0758644857f 0x1f7407087ea858b 0x1e6c002879c85b3 0x1744297819685bb) (w 0x117c2e881968653 0x34fc381438d8382 0xe34012816f0aae 0xbca0b7c63d0652))) (q (q (w 0x18f431c8c6308be 0xbce0b7879d1926 0xca623b8c1d0e05 0x94179852f07f6) (w 0x5be0b7879d1926 0x1e72179cc010179 0x12745c7438d817a 0x2cec2f0870310ba)) (q (w 0x1e7417987eb071a 0xa406c42f38c82 0x17bc391870309ee 0xc4c59d85c30b8a) (w 0x2aea06cc5570c82 0x2cec2f78d7b1b92 0x2ffc06c816f0c82 0x46608c85ae81b3)))) (q (q (q (w 0x61a189c5bf17f9 0x5fc012418798ea 0x12841af8c5482ff 0xdf40c8893c871b) (w 0xf6607785190a36 0xadc0eac37d03a9 0xf6455e831d123a 0x1f0a1ecc57701de)) (q (w 0x5160a481450112 0x2ed41f6c3ef125d 0x18a21f9c5b91256 0x9fc69682c3034e) (w 0xcd45ad43f7859a 0x347a200c27f0a4a 0xb34429441b84fe 0x4a20dc27f0836))) (q (q (w 0x18ec2238c810ba6 0x14380441f896e 0x1d0a212c7030e1a 0x106c07e80f7083e) (w 0x8ec4bb441b866e 0x10de69a841a883f 0x3f440c80050151 0x117e00286e488ab)) (q (w 0x19743ef446b8152 0x3f44e887be891f 0xc2c03d85db0da6 0x49a25dc27f0b4e) (w 0x49e03a86570dfe 0x138e0938b090c51 0x3dc05486d300ea 0x12ec6be85d501fa))))) (q (q (q (q (w 0x138c2ea44bb8e8e 0x35c2d380751afa 0x1443df44e38e96 0x1ec3c086e509cb) (w 0xb1c33b8d7d0c52 0x1d2c27188190baa 0x105c13f84bb000a 0x9225dc5d1084a)) (q (w 0x5741fb82c3053a 0x1b9c15282a30666 0x9fc25d85630f1a 0x940ae8646853b) (w 0x36ac48b8a050be2 0x6446be86290b4e 0x374c3ca85d50cee 0xa7408084b10d2e))) (q (q (w 0x1d4156429d84fe 0x90c26343f7811a 0xb0c04680fd034e 0x49a121c27f0666) (w 0x2cbc5ad412781ae 0xec5a185cf12a6 0xd541dc83bd06ae 0x18a409389b30786)) (q (w 0x3f4080827f0dce 0x1cc09c412781ee 0x17e40928bef16b6 0x10c20b86430076) (w 0x49c00881550eb6 0x10dc13f80fd0486 0x31342024043853a 0x35c344864312f6)))) (q (q (q (w 0xec38186f50e0e 0x1c3408080fd01ee 0xa7413f80e50086 0x1c140ae8b608087) (w 0x18a439c87010bf2 0x374c33b8d7d0ac6 0xec2c186090e0e 0x496021829d0e1a)) (q (w 0x2d340de89fd09c9 0x17e420b86431686 0x374c16386770c52 0x494021827f0076) (w 0x2eac03e87be824f 0x5846be89d3009e 0x13e20b875b0112 0x18a42d387810f89))) (q (q (w 0x17543ad83331afa 0x252451882a08273 0x35f431487390b42 0xdcc50885d50666) (w 0x1d6c09c800d0112 0xa740218125024e 0x21cc2f8404384fe 0x12d465a807f0142)) (q (w 0x3f400a811f0286 0x22419680171afa 0xeec4e88086802b 0x3f4006827f002a) (w 0x89c050400d8112 0x22420b800d0436 0x10c00b8d7d0de2 0x56321897a801b)))))) (q (q (q (q (q (w 0x3607e800d0ba9 0x3dc122848d003d 0x7a03fc5d50202 0x1fc2ea80f70802) (w 0xd0434640878bf6 0xa9417a815d0392 0x91400f86ef0a4a 0xb0c08080f70322)) (q (w 0x9404385030baa 0x1c74006827f00fe 0x10dc02187310e52 0x21e146872280ff) (w 0x1cbc04381010ba9 0x1c9203fc04300fe 0x2fc0ae8185131e 0x9fc33a877f0be2))) (q (q (w 0x1844392411f8e2a 0x940de81258372 0x1c92093c7290e3a 0x99c20b81db08a2) (w 0x20742b583ef024e 0x1c8408f872f13e6 0x1c74226881b0f2a 0x35f4199831d0e52)) (q (w 0x1bbc32d411f8e2a 0x47a093c245010e 0x1cc403f81270202 0x10c21b827f0de2) (w 0xc44f0407f801a 0x35f43bf896f00ee 0x9fc2928401066a 0x19dc0de411f8e2a)))) (q (q (q (w 0x47a093c27f058e 0x27fc177411f8076 0x49c08f8b348273 0x47e09c8b430076) (w 0x40423a8d8d024d 0x1cb401d86f1023e 0x36021800d00fe 0xc84609821519e5)) (q (w 0x237424a83ff0682 0x1c740ec89b71a72 0x10e22685e30e52 0x33cc03fc3ad0945) (w 0x1aec2b7856d0366 0xcfc144861f103a 0x1c7402182f90602 0x10e22685e30e52))) (q (q (w 0x19fc2e080c30cf9 0xffc2b7841d16de 0xbe419f861f103a 0x29dc420411f8bc6) (w 0x69408f8d391bd6 0x1c7402184d70e76 0x10e22685e30e52 0x1c8402181250e4d)) (q (w 0xb3401282ab1036 0x1ca421b87310e3a 0xcfc0ec4043801a 0x20746d18a8500b6) (w 0x13ac20f861e823f 0x1284327833f0686 0x1c74036875d023e 0xb3401280050e52))))) (q (q (q (q (w 0x1c9c0dc8725034a 0xb3c39680430e46 0x10dc39885e3001a 0x15341e78a7a823f) (w 0x15bc2b68462824b 0x49e2f1861f103a 0x19fc549834d0c95 0xc9c1a083211916)) (q (w 0x16940d28125024e 0x2b8c4db41398bc6 0xa6c093828f067e 0x47c09c83830b3e) (w 0x940218723000a 0x1cc4394871d059a 0x34167872d086e 0x21c2588b2c8087))) (q (q (w 0xb3c39680430e5e 0xd4c62d4043801a 0x4c4a9801d0032 0x17142f7855d09ee) (w 0x1d9405586411af6 0x325c3a540878086 0x5c3ad88d90dea 0xb3c043801b0022)) (q (w 0x12541ff4087801a 0x75a055c8bd0782 0x5643a7411f879a 0xffc5b78cff1a02) (w 0x18843a080ab023e 0x1d7c5fc87470bc6 0x245a055c44d0ec6 0x47e1b6801306a6)))) (q (q (q (w 0x4bc1ff82f517d1 0x132c06b8081174e 0x20741e384110772 0x314c03d81288273) (w 0x45c1e18b3101ae 0x56625886970202 0xc2c3148d7d1725 0x35f45c988da8367)) (q (w 0x35c0d9818303af 0x4e40ac811f077a 0xaac226833d0962 0x2f9a08fc1010d2e) (w 0x24e25880930722 0x1044618835919fd 0x2e9c63a81d307fe 0x245c2368419085a))) (q (q (w 0x113419e84b10202 0xffa09cc5e30556 0x30c45d3835919fe 0x641e384110996) (w 0x4e402b8143022e 0x47c08188db0126 0x40413f89f30ad6 0x113419e84b10d2e)) (q (w 0x138403940578556 0xc2c0b080a50112 0x314c03d841704d6 0x33bc54e40938962) (w 0x9fc02b831d0682 0xcf405580930e1e 0x21c29f82ab089a 0x940218437059e))))))) (q (q (q (q (q (q (w 0x1c44380800d059a 0x14fc19e80ab0126 0x9421b82ab089a 0x21c021800d059a) (w 0x274c18584e080af 0x13943e24093828a 0x1f4584862909c2 0x9fc16580931756)) (q (w 0x4d40964093882e 0x35f4314807b02c2 0x24a055c4170666 0x24e05584e11366) (w 0x234156807d1755 0x40e20b86290b36 0x34608980d10255 0x1c3405581030126))) (q (q (w 0x115404481408127 0x1384095856308d6 0x48453e40ab81a2 0x62081c56308d6) (w 0x1b4a08fc0fd0ace 0xd441aa80050892 0x4bc03e811f0dca 0x45c08a82650206)) (q (w 0x34427084170156 0x4bc081812c8157 0x2ac6be807b04d6 0x2ae20b84e101a2) (w 0x13bc00e83550b9d 0x12ac03e8019159e 0x23415683f7096a 0xc2c3148d7d0b36)))) (q (q (q (w 0x50a068c41704fe 0x2aa081c147057a 0x10c049808701a2 0x10dc02b800d059e) (w 0x1c1c2bc8be68157 0x28a422c89c706fa 0x3f449286f50042 0x9425a86fd01ca)) (q (w 0x6143c440d1859a 0x9fc0eb81b3054e 0x4aa08fc4b50ac6 0x34409880950c52) (w 0xe7c2b182cd023e 0xe45a28c7c812b 0x4c437a81290102 0xe61cf856301fa))) (q (q (w 0x94409580910c51 0x34609a82ca8123 0x255c2b1827f0122 0x4fc16540918072) (w 0x9fc4ab80390122 0x50419986288073 0x20c01b40918256 0x141a08fc3331afa)) (q (w 0x73410a805b0a16 0xcfc1a081d91826 0x188457f8da3150a 0x1b408f8149093a) (w 0x24408b8c7d078e 0x1bf438482cd004a 0x342f180430ac6 0x21c21b87110e1e))))) (q (q (q (q (w 0xbd40dc87888123 0x115c4e3864f0e0e 0x844928a291a56 0x24407280fd0dea) (w 0x158c1cf80950072 0x1c4437e870f000a 0x2ac38184250e12 0x9416784370126)) (q (w 0x21c021800d059a 0x1ccc081403980ae 0x43c09180231452 0xbc036809d04b2) (w 0xb3401280e500e6 0x158c3a080170022 0xb3c3ad80050e8e 0x1f4039809c8047))) (q (q (w 0xb340118373078a 0x4a2011c0170022 0xe32017c15701a2 0x11ec657809186fe) (w 0xbc03e8093878a 0xbe3a387570e82 0xbc0988c230125 0x1d5c3a0827f0046)) (q (w 0x143a385630d4e 0x55416682cf0eb6 0x1cc091809c8047 0x8c25a808f0206) (w 0x1a9c30381d907a6 0x105c3a38563040e 0x1d2c37a85e3000a 0x5543b1875b0ebe)))) (q (q (q (w 0xe400d8011002e 0xb3c166843700ae 0x360438043001a 0x2a6a011c64110e9) (w 0xf12017c79d03a2 0x76201cc4a7095a 0xddc5cf854b040e 0xd4436c896d06a2)) (q (w 0x15e44b83508087 0xd5c5df80430da9 0x237a021c057151a 0xd641b780390f72) (w 0xd440218531004a 0x15e4fd89dc8073 0x307c21f841d0a8d 0xf8c1c380570ebe))) (q (q (w 0xddc1e38545074a 0x1bb403680390da6 0x10c2988523004a 0xd441ac83470d96) (w 0x37bc67c837a8073 0x324c39e40398072 0x7440f581970eb6 0x141c1c1805a8087)) (q (w 0x12843274057950a 0x76446e805700b7 0x178c21a8207034a 0x1bb46ac8024810f) (w 0xd1c36580868127 0x10c36a86d1078e 0xd4401c86e506de 0x10c3a187628087)))))) (q (q (q (q (q (w 0x148c049404386a2 0xde2043c3590a62 0x24e67380438086 0x81c0438b21173d) (w 0x21e1a888d90daa 0x1b9404380930eb5 0x10e02183510072 0xd4402188970ec5)) (q (w 0x14bc4b683768087 0x10c36980050eb6 0xdec1a880390dca 0xbd41f240398086) (w 0xe46714043921a 0x2ebc0f586e4810f 0x1bd2043c0870072 0x1b4c26986e5192e))) (q (q (w 0x21e36a80870127 0x105c136854b0231 0x16dc2dd86f509d2 0x1b4c60f836117fa) (w 0x1b64671864117f2 0xe45d786d10532 0x1d6a04ac6d5010e 0x256043809502a6)) (q (w 0x1d6c64981970dd5 0x2ebc043809511d6 0x1eea043c6d50072 0xef41e181d108ee) (w 0x111436a80870772 0x25604383550072 0xe404a8ce30dc9 0x2762698370812b)))) (q (q (q (w 0x21a055c4d301b5 0x1bbc05440878036 0x34625783fc8153 0x206206dc5f70239) (w 0xb8c41041038202 0x37e26980de8233 0x22ca08ec63b07cd 0x33ec269411f876e)) (q (w 0x48e21787d68243 0xb4a098c63b0471 0x14ec67941398022 0x50629e8898827f) (w 0x134a0a2c53b1559 0x8d41eb41479342 0x56617f82c082a7 0xa6a0c1c5e311b9))) (q (q (w 0x32401341978712 0x6ce29a8024804f 0x920e9c2670049 0x5dc01241d784d2) (w 0x76e299802482ef 0x920f5c5310049 0x14ac01242078a4e 0x90e16880248473)) (q (w 0x92122c26d0049 0x984012425184c6 0x1c6038802484c3 0x92037c06f0049) (w 0xb34012417d82fa 0x69e0d3802484c7 0x920d4c1a90049 0x6c401241ab8356))))) (q (q (q (q (w 0x6be0d780248363 0x920bdc17b0049 0x77c01241818302 0x6b60d6802483bf) (w 0x92045c08b0049 0x78c01241e583ca 0x960f3802483c7 0x6f20ddc1c10375)) (q (w 0x7040c641bd8382 0x62e0e0818a831b 0xb6a039c1c100e5 0x70407141e78382) (w 0x70629e856881c7 0x24e04a80930da9 0x13fc20b8597099d 0x13cc258815d0dea))) (q (q (w 0x148c376803906ae 0xd4c62d86eb03d6 0x1bcc0ec426586aa 0x360c27942678606) (w 0xd4c62e803906ae 0x245a134c26506aa 0x15ac12781bb089e 0x315c28e85190db2)) (q (w 0xd541a9809306ae 0x9a4376424f84ca 0x5fc27e424f849e 0x9b646186d284d3) (w 0x12c448b8c830dd6 0xe41ab824f04d2 0x9941aa83530126 0x13f4112818a849f)))) (q (q (q (w 0x6bc28e426589f2 0xa3617f80928513 0x56214cca49052d 0x57427f854b1492) (w 0x92c0dd42998532 0xa760f582688537 0x2242132c52f04c9 0xa4c13986eb03ce)) (q (w 0x1b441278265051a 0x32c1ab80390c16 0x93c0aa84fc851b 0xa341ab803903d6) (w 0x29fc1a98518849f 0xa3636c83570aee 0x93c36889f90125 0xa3611c828c849f))) (q (q (w 0x2fc416881b0dd5 0x1b4c23880390896 0x93e04982ff049e 0x1bd215ec2ff1299) (w 0x5ac09f42c1882e 0x9d469986d90306 0xa5c10a83d30dea 0xbfc15e81590526)) (q (w 0x1b9404986cb068e 0x273c376416b849e 0x10641aa881502ae 0xbfc1ab80390532) (w 0x55e12786e50126 0x7640d283d300ad 0x1b642f189b70306 0x12740ab86d1096e)))))))) (q (q (q (q (q (q (w 0x1b2c1a38399099e 0x93c372809305fe 0x337c09386cc80af 0xbfc4db81d907a6) (w 0x304c0f584f8824f 0x69410a82110da2 0x152c1e98bfb024e 0x1b642f189b703b2)) (q (w 0xbfc16080570c76 0xe4365834702d6 0x1b9421a809306ae 0x24c1368057849e) (w 0x2d3469886d0824f 0x190c09386eb0486 0x1b9402b86d30196 0x93c22f4127849e))) (q (q (w 0x1b420abc0570da6 0x1f1409382650c16 0xe402b86d302ae 0x26b44f2405786ae) (w 0xb3c5a686d1189a 0x15c5f886eb04fe 0xec37683830c86 0x18e46d386ea824f)) (q (w 0x15c32181270366 0x177a093c03b0dda 0x190c5f881b30116 0xec376805708ee) (w 0x520abc1270da6 0x1bac09386d3059e 0x49e3e2805702ae 0x11d432181510de9)))) (q (q (q (w 0x49e3e281270dca 0x41c64684951329 0x8ec1f9415181d6 0x55e15982b704f2) (w 0x2ad41f781511076 0x178c192831b13e6 0x54469986d882a3 0xd1c00686eb0dea)) (q (w 0x113404980570d96 0x1b4c29f801e82a3 0x49a00fc05702a2 0x54600f86e5000a) (w 0x5ae00f86c50dc9 0x98c14481fd06a5 0x17ec1ab816b0dd6 0x54436980570126))) (q (q (w 0x2bf20b5c28d0472 0x116c30d842114ee 0xe0c077869516e6 0x1ba20fec4d71856) (w 0x2bf431984211a36 0x151a108cbd10706 0x2c7c108824f9a06 0x1a740fe8205074e)) (q (w 0x1b2c1a383831626 0x24c0b586ed09ae 0x1baa0b5c01f0dca 0xada0fec057001a) (w 0x66450f8cd91892 0x3194313426581de 0x2fc0a886d30072 0x31ec1a98cc484db))))) (q (q (q (q (w 0x2b64136849d07f2 0xd5c13286ed0aee 0x18ec00f86e502d6 0x2ed40d2815684cb) (w 0x11840abc5e3064a 0x7f407782650db2 0x7c372809302d6 0x15c00640938da2)) (q (w 0x13f40aa818e82d7 0x2b6437680bf0a46 0xa740b586eb17e2 0x1b940a886d30126) (w 0xe41ab8057003e 0x1f7465c87008073 0x9144f0409388f2 0x920b5c07502ab))) (q (q (w 0x63e12281af0472 0x7f60eb817b0049 0xcc0ef8a69003d 0x9961c089b483bf) (w 0x1fec09783c719c9 0x10fc17a87af083a 0x1f1c1ac83db0b46 0x9b63ed8791100e)) (q (w 0x104c03e855907bd 0x3ea144c72f0e1e 0x1bc03886d50962 0x13146388d3c81f7) (w 0x3ec0528413081a 0x74c03d805308da 0x1cbc08084b118a6 0x10d405c875f0f52)))) (q (q (q (w 0x362207dc70f0a06 0x9bc0344027804e 0x9cc02082fd1632 0x201c19580fb1056) (w 0x292013c0270f22 0x1de03b81d300e2 0x1c436a839f0e5d 0x29405080890172)) (q (w 0x9be007807281f7 0x1cba146c1290e5d 0x254018828d022a 0x82404480b904de) (w 0x1e204ac75f011a 0x1d6415384290452 0x18c3e4426f84fe 0x9dc13a8a1500c7))) (q (q (w 0x1c2c4a881670b7e 0x8b427f82f50fea 0x82c3f487c7100e 0xa34655872e851b) (w 0xd40188c9104de 0x2e415580210066 0x25403980a500c2 0x23c04480a501f6)) (q (w 0x6ec11c40218142 0x15dc2e185190a42 0x7ac2d640338c4e 0x200c01d87f8812b) (w 0x9be2b6884681f7 0xa360eb82510411 0x134214cc47517c9 0x12c43e742c188ea)))))) (q (q (q (q (q (w 0x15641b785008587 0xf7c03e872c858f 0x1564209847706de 0x1faa166c4770e1a) (w 0x1122168c7e903b2 0x142449c42d38fe2 0xb6e2dd80ef16e6 0x462018c03100e5)) (q (w 0x466226837503a2 0x9dc50380490f91 0x59c652886f021e 0xa52177c95100da) (w 0x43a195c0c104ee 0x24fa023c0470096 0x12e10384db0302 0x301a196c23b14c5))) (q (q (w 0xc9434643358366 0xb4015823c868f 0xd4617d8df28057 0x2c321a9c3d3027d) (w 0x49c0e9807b00de 0x27a093c39f13a6 0x3043d9409f864e 0xfd44a34355800e)) (q (w 0x4400b808686af 0x8e40d58c72810f 0xdbe0cc88a886db 0x88e3cf88e70445) (w 0x13e45df86c107e1 0x2cec17485c3051a 0x155c2fd808710ce 0x2d042d542e983d6)))) (q (q (q (w 0x15ec1b6825109aa 0x16ec32c43718472 0xbd41ac85a286e7 0x88c06588670a92) (w 0x10f41b9899486f7 0x62a1b9c06d021e 0x6e428b403f807e 0x105c387418b8aae)) (q (w 0x7ac0bf85008373 0xe36043827c8713 0x1a741d386bd0421 0x135c1c182051626) (w 0x211c1ee8632840b 0x1f3469e439193ca 0x1f321ccc523141e 0x87c5db43b98a46))) (q (q (w 0x1fd21d0c5770742 0x1ffc3ed87a90082 0xcee19d87da8083 0xeee3ff8bf10f51) (w 0x4c00e801900ad 0x12bc223862b0be6 0x3944188c7e877b 0xdbc15b837d0ad6)) (q (w 0xf06257819908a6 0x7400c80130071 0x31fa00cc40b0027 0x20c4019852100b2) (w 0x12bc31385c30aee 0x10442b085ae803b 0x741c780130067 0x4400b805680b3))))) (q (w 0x36ec00943c38036 0x11c44d38539078b 0x108440f8b5e878f 0x4a1ebc8150b7e) (w 0x1eec1ff096a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,8120885333),(5,139649050722388),(6,1499188),(9,14631420108),(10,16711852216),(12,14631444684),(14,77380661335263583764136110),(15,118207298977924),(16,623986465005850831371742838908),(17,16980222140),(18,8560081975006121230376),(19,76166901892169413536686120),(20,17181565073),(21,37936842579973),(23,1139528365683712054),(24,81922811281449),(25,1153052360249311405),(27,7859096690806410543156),(28,9798992004),(29,2040039),(30,9298113844447115911209),(31,887303695665373225),(32,76170813164932819888078901),(33,53803250067907711668355124),(34,55531041775623),(35,4764893191),(37,1040457422299242536),(39,614073876825466367884299133048),(41,8486398587000874836113),(43,80273342496821),(44,42540468468895521318552478289491247277),(45,314474552821487180411505754172),(46,981897982155620454),(47,55531041890309),(49,16949421718935310786109457232046391300),(51,56628070391815),(52,88255274419400942389723140),(55,79723788034088),(56,79723788017704),(57,75325540171817),(59,936843839980740648),(60,8707822583874506072197),(63,1576312102153994317),(66,8707908163810150654085),(67,1335420),(69,136901613223976),(72,7858979577972497506383),(73,1117010369560166484),(74,8781713154505847472168),(75,571993285661066193087746924678),(76,1044962121573064870),(77,16711901399),(78,68177841807427),(79,69827377815599),(83,125359291662422),(84,81922609545268),(85,68177841971287),(86,155037179535383),(87,1139523418821107852),(88,1044961016020639797),(89,279256165937225769),(90,2150158273491421307821162794336277),(91,8486529149602854527017),(92,138552828133500),(94,139103523487799),(102,90716622331972),(103,9297933718607117778997),(104,140202699489366),(105,38387305946415151916163113),(106,117107988783156),(107,86321663090740),(108,139103590596694),(109,14698602683),(110,117107988668468),(111,702629719711735895),(112,16979255381),(113,101717039816745),(120,68723168157716),(121,47832447131655),(124,137453652033693),(125,8053940326),(129,100615448461398),(130,959370085729984564),(140,1139477233024032821),(142,2089167),(143,1040457422635442381),(144,67076048461901),(145,8486502191234995904659),(146,563017030543646797),(147,36890397489412014945977778594315698216),(152,1148536114761793698),(153,9445872503450890461341),(156,936850986806395013),(157,572013781216280623),(158,37782842964545845244370985),(159,4021840609816753848364),(160,33551455035463848864268334),(162,32946918338680239438708780),(163,572004987136761911),(165,15301697621),(166,55528894341140),(167,563017027187785773),(168,80273342496853),(169,69825900978223),(170,79723989368872),(171,4686036000757518884886),(172,68726724927508),(173,17114521813),(176,936843840786145422),(177,55528357437448),(178,382836208453361669),(181,707144865218076712),(182,486444291670253573),(183,139104932773974),(184,16980279380),(185,10773348923201055662084),(186,71334445664062866655125668),(187,95118829191208),(188,168797668353060482152280786067166178328582),(189,125905692565544),(190,90718635196456),(191,125905154768936),(192,125905155432488),(193,69827377463343),(194,125905692565556),(195,170161456337587983386382511922958882422828),(196,125905155432500),(197,9335124485017309970484),(198,1026915284114505769),(199,8523220010955307024424),(203,572025879065714767),(208,262460819745340580137078677510),(209,8412652158497456267406),(210,68727664844845),(211,100617059360808),(212,96218475716648),(213,127005338427432),(214,100616522227752),(215,127005875298344),(216,127004801294376),(217,16712015912),(218,1153061707843231934),(219,16913473660),(220,16913145980),(221,819750800901324841),(222,1035923583015108649),(223,1035927981531652230),(224,311994440912175387760168124434),(225,17614360195764928077464281604348329988),(226,67624193400852),(231,37936372719621),(232,139102516093015),(233,97318390079528),(234,1148545463831027751),(235,11879686184),(236,69827377856572),(237,136904835899432),(238,140204712845474),(239,64986515060305552884154408),(240,11953940565910712549380),(241,6789194543930004275240),(242,8560118009300832780328),(243,136351857418281),(244,15436669071),(245,15638241320),(246,20771337580031890126993015319470374932),(247,69825095983126),(248,13429792686745225437225),(249,88255274414892394825711620),(250,2150187984959095424155178775380034),(251,1148554259321241812),(252,7821991513133123534903),(254,8560320669634796781608),(255,17181663448),(256,8523726907),(258,38085775467805539186524214),(259,128108608659496),(260,102266259734690),(263,3911173669917072728105),(264,311992023466405064918792945668),(267,2150190459327278751542655389589525),(270,139102583201879),(271,1153052362061512877),(272,9150242665829321605160),(273,77380587534758340517609525),(277,138554371768461),(281,56628540219439),(283,56629546967087),(284,15638257704),(286,30240126828564),(287,172884213794315999667087475340913009868844),(288,1144031967324389497),(289,136901614297128),(290,11879456808),(291,1035945576267456614),(292,1035948325315731662),(295,314468810313127514384712171586),(296,11879702568),(297,490925348289355796),(298,1040455773099253903),(304,97318524297256),(305,101717106917416),(306,262474421894980842871523950596),(307,4686035973815725793288),(308,8560320698773867495464),(310,76170148942486193411047477),(311,572013784303525958),(317,7896161296495799861303),(318,1153061706769203362),(319,12282388532),(320,12550823988),(321,12013690932),(322,314474552821464660763698806844),(324,1135033013937668220),(325,8389484597),(326,102266460979240),(327,262473514794783262530454732866),(328,572025875709927444),(332,16711925975),(333,860287595594170409),(334,1031448572635545640),(335,562996687296487477),(336,846777896962129972),(337,846777896961998900),(338,828760198978109492),(339,846774597487591476),(340,1139527816062410804),(342,96216999379084),(348,562984041973194793),(349,1842040974185308206),(350,68725651185684),(351,4686036000755170074677),(352,16711868623),(353,122609774280788),(354,1751936542622015492),(355,1044961021927202980),(358,1031443625975324792),(359,136901614297140),(360,9372081014205542219836),(361,7859195782093310427188),(362,2150183033198864486649485104529412),(363,136351858475061),(364,1144053407936053374),(365,463925193283657781),(366,963886880704634934),(367,463909248687333417),(369,1139537163924217958),(370,9482702928556592300168),(371,8781695141208057888974),(372,1153060608197427240),(374,1139536064412590180),(375,262473816140659328914825748500),(376,572025875844210729),(377,139102583701590),(386,103916399468596),(387,1135024216367661142),(388,1139514621251829917),(389,103915459944500),(390,139100905906228),(391,139100905775156),(393,55531041873940),(394,1135011022429847605),(395,1040449725517127830),(396,1837520880809984078),(397,69827377741879),(404,136903560699990),(405,3557064723),(406,274854729018971232707811794950),(407,1148522920622260386),(408,140200551743650),(410,140204444155944),(413,9298185950421208965161),(414,7181353014),(419,38388006936220543708790839),(420,8191322699277344890918),(422,6308945939),(424,68723436593172),(425,4021840619162602684460),(426,262463237818372264577114202116),(427,1153051260872089776),(431,69827377635407),(436,1148538314254688406),(437,116556286443604),(438,127008761045032),(439,495452588020785193),(440,9445773393467258994728),(441,32040334663444757494439956),(442,139103723774005),(443,116561924366468),(444,125358017388676),(445,9445872476506277986357),(452,1062975419294580776),(453,3020234788),(454,1153061706769203324),(456,311992930234619802579892650028),(459,8818507533770757832839),(460,633901471222441058894740119676),(461,126457663250566),(462,1139547610292060348),(463,117110270566547),(464,77380661425344924375187618),(469,454910296910757896),(473,69276145475639),(474,15053020595190753755202),(476,1153052361994576077),(477,9298194941127789568041),(478,9445881501855461654581),(479,34088551882759),(480,77380661263144407947206697),(481,1335349),(482,140752119857358),(483,17181630677),(487,68727664648261),(488,13429792702690895822924),(490,9445777926760680521892),(491,2150190462048136699010205729857577),(492,9408884439713913167927),(493,14228693133),(494,140752455401676),(496,8389492795),(498,56826081301418733940015156),(502,4095636603756207259692),(509,1026938377012428841),(511,314474552821464661863076216894),(513,1148536116372553878),(514,9187505487084369928276),(525,140203169079348),(529,572017632728244265),(536,1148557007630123060),(537,172884213733441532548490762894531248013358),(544,21103705478205852493701871097472204844),(547,17114456254),(553,77380661294669605875671081),(558,17614360195764928077450771906454282244),(560,572013783363805225),(562,32040039506532928642973762),(563,8523395679932774629508),(564,1153060599606452277),(569,314468810313127516583130972166),(576,309517048569435384261571362857),(578,8449455560357066211380),(580,1139547059529613432),(581,127008962355252),(583,1026938368556703785),(584,9371972879434429931561),(588,76775608125120868756103308),(589,8275532635339926829490472726577196),(594,17181057119),(596,17114554513),(606,140204712845519),(609,139103657238630),(612,139103120851149),(614,140202431144093),(617,8322211925),(620,216060880781411),(622,2150190453584585946954439795556356),(633,56628540153892),(642,936861434180247697),(650,56630687809591),(651,71939794170730649035915316),(658,846777896961876020),(660,3556950021),(662,13355786308),(667,1463717712080592900),(671,118211795460148),(673,571990141984759834),(674,5369266217),(675,3911115112128344326210),(681,1639370194458083372),(682,307039658735623721469522329636),(689,117108525670452),(691,113812205387921),(697,1648378493358686254),(698,1648386740299874350),(704,140202431127709),(708,1144045712428351662),(710,314474552821518694062548770857),(711,8560329705974398378119),(716,2150098843603716459575852614696964),(719,69827377602630),(721,46733808074805),(722,463926292795170823),(723,828757449729155124),(745,140754602909886),(747,140754200363221),(750,1153060609606262836),(760,846777897297674292),(773,55531041890345),(774,7181492262),(775,38387158331941711203450884),(787,1153061709118496990),(788,851275997957562420),(792,571987392802971689),(796,1153058409375260724),(802,1751936540138848260),(804,1769950938648330244),(805,1787965337157812228),(806,68725651447861),(808,1823994134176776196),(809,3318039),(810,1842008532686258180),(812,56631425687559),(814,963825851366547497),(815,262470492037476332793191841836),(816,3186971),(817,3219739),(818,3350811),(820,3252517),(821,3911115112128344268866),(823,3350821),(825,3252519),(826,1139514621251829812),(828,3350823),(829,1769972931565568044),(830,14646976032994075500562),(831,1783483730447679532),(833,1819512527466643500),(834,1842030525603495980),(837,14499402080404399087634),(838,38388006936220543708807228),(839,1022420481855488052),(841,1022418281489924148),(842,391851654649405462),(843,118208037281844),(845,3318085),(850,9408979010355668992052),(852,14610298737421724516418),(853,140204712976574),(854,4685936913316762279958),(855,3318097),(856,139102651064508),(858,572013782222954537),(859,3318109),(861,3318111),(862,56630687965263),(864,139103791849648),(866,1044962115666501687),(867,1135024212407926838),(868,1134975281590337590),(870,4686036000755170132021),(871,8412674679793524121652),(881,77380661294716891050516532),(883,64382089098034530724585524),(901,454896551270432809),(905,1044961020786090036),(908,1148536114828992564),(917,68726725271643),(925,68726255427661),(927,8449437545957482864692),(930,1148556459015700687),(932,139103590129716),(936,55531042119757),(937,7181492294),(938,1153060607525888052),(955,9408623198495906701364),(963,140204712411188),(967,959370087072161844),(968,1134975281522974741),(969,1044961022799355956),(971,1491011),(972,454900949786730537),(978,1130504672546816052),(983,138548934582325),(985,2150098844208105591415719610859524),(987,2150098844208105591415721020260358),(989,1117012568181407864),(990,70126147029229946415054908),(992,1126021967331893405),(1016,950360687451996212),(1021,37480611536681379444654146),(1026,139103523553380),(1028,14647106646730057334788),(1030,69827377618952),(1034,56631157776466),(1035,46733271146501),(1037,14430150839),(1038,69827377741886),(1039,29140413915141),(1041,563009333223923780),(1042,1139532766214004893),(1043,77075441197039722041581620),(1044,842263300809064500),(1045,46733271162933),(1046,32989040254996),(1047,1071984270166614182),(1048,1153061708313116883),(1049,2048766033420227578026672261546020),(1050,1031444175865422030),(1051,127008962633926),(1052,13429792702690895503404),(1053,2576175536713918035248546949988374),(1055,34088551882774),(1058,9445795932904865898549),(1060,9372081020809457844379),(1062,9445881510652762488994),(1063,1153060607525593172),(1066,846779544820154508),(1071,454893802491289620),(1072,17114833084),(1073,2875675),(1081,105015844151461),(1082,140754468577468),(1084,16980361423),(1085,136351858475049),(1088,8191178622027722571918),(1090,8191322751510926254246),(1094,1144045712428294318),(1097,69822679760934),(1098,1017933926738911410),(1110,463926292661051433),(1111,9371945888628964769934),(1114,14430150789),(1116,454892702644117542),(1118,69827377856604),(1119,69822679785510),(1121,68725181440053),(1123,77380034150470326601253037),(1127,140203706269883),(1129,1148555905367113890),(1130,5369282601),(1133,67102135280663800927461526),(1135,4698177577),(1137,4686022489958167199788),(1139,1026920776303419446),(1147,563003834994483255),(1150,130300517498972),(1152,1148554259388268664),(1154,68726725247027),(1158,563000536661000252),(1162,1153057858009006200),(1163,999917328870719671),(1164,218257487446025),(1166,47833453936695),(1167,71333560125763489279221905),(1174,572008833883758630),(1175,4095636594410358423596),(1177,918843738142515350),(1178,22542538678277),(1180,30240126844950),(1181,59380540940373),(1183,8560320698775009263749),(1184,68727664902197),(1188,7674638263315883761806),(1189,4612140932571314167849),(1190,563000534983155732),(1192,55528894308390),(1194,1148544913942167758),(1196,120409140994196),(1197,81919790981202),(1198,122060220833942),(1207,105016045478050),(1208,69825901289527),(1209,1144039658134085701),(1211,3221561382),(1212,495452589698629654),(1213,140754200207544),(1214,16711868600),(1216,114360954527880),(1217,140204645793916),(1226,3911124121526621863942),(1227,314470321470415540720478142508),(1233,140752388292815),(1235,140751985631439),(1236,140752186966231),(1237,1071983720074371111),(1240,8781474434586324025489),(1241,1116993323036344440),(1242,262474421894980846719814647812),(1243,69827377725500),(1244,56631157776406),(1245,109408319979558),(1246,311994441502525245713119985710),(1250,140204712960188),(1251,56630687973398),(1252,1044962122310688903),(1255,127008962560166),(1257,67102135271651103778979985),(1261,69827377619015),(1262,32039928803546090068017158),(1263,999900284628361366),(1264,96766755176584),(1265,846767450192248965),(1268,139104060145787),(1270,17114579089),(1272,9408884439714182652111),(1273,69827377872958),(1274,9445881505702812680354),(1275,140204712845502),(1277,37782842991582288160604226),(1279,139104932765880),(1280,17114833103),(1284,8707800064226497896581),(1287,127008962699471),(1289,382843355748802580),(1290,2150190453584585897409895756611588),(1298,139102919516317),(1301,4161200147),(1302,140203236565127),(1309,55531042111529),(1311,13503588686185123004494),(1316,117112082825237),(1317,16912310332),(1319,68725651243067),(1320,116561924366471),(1322,1117010915222388856),(1323,69827176046639),(1325,32039854985043497789702152),(1328,13355319304),(1329,262474118076930293647676858374),(1331,1153061709319749815),(1334,30239858483222),(1337,8389361723),(1339,56631426277455),(1342,936845489248239751),(1344,8523702366),(1345,51132660031496),(1346,8523595835),(1348,56631627014151),(1351,57430765657770606170251351),(1353,55528558764037),(1354,47833453879334),(1356,118478530806414892184436742),(1357,1139528367697477686),(1358,968378385771675814),(1359,17114824828),(1364,140204712902818),(1367,563017030409297997),(1368,1153049061915754605),(1369,29140078370836),(1370,68727664525357),(1375,1769950940997263366),(1377,50583642480708),(1381,116004651442244),(1382,139103724937380),(1384,140754468757692),(1386,74960153031586150884679800),(1387,76776087749504217673031735),(1388,47832447131668),(1390,77380661366798129219485894),(1391,122060287877265),(1393,51133398310982),(1400,70126220933327874010955926),(1404,17114652891),(1407,69827377872990),(1408,77380661366798127675490449),(1410,923341288241266833),(1412,114360954527884),(1415,17181663440),(1418,6241755206),(1420,56628540227631),(1422,17614360195764928077450771906454241284),(1429,131406874075174),(1436,120407060545676),(1437,140754468946149),(1438,55531042029576),(1445,129757876101284),(1446,140754200338616),(1447,140204444524728),(1450,972895731307823254),(1457,14430150804),(1461,1153060604506030237),(1465,47834259308599),(1466,140204713033943),(1467,5839020087),(1469,5704802357),(1470,118761551708293),(1471,71335183677954199131553924),(1472,548905),(1473,69826370789398),(1474,140754602934447),(1478,17181687953),(1480,7305658333200229924999),(1482,5839020054),(1484,1071984270166999175),(1488,56631426146372),(1489,140754603065534),(1490,9445881505702342918306),(1492,548885),(1493,136354408792184),(1497,14647097636781151133702),(1498,69827176546359),(1503,1139538264443338916),(1504,140754603163879),(1507,69822679760918),(1508,69822679785494),(1510,50583239294995),(1512,6912925715),(1515,262463237855265752722788368388),(1516,792729751416569992),(1517,139102919516314),(1521,69824827285557),(1524,68725852823612),(1525,923334691171475592),(1528,56630687752233),(1529,1117020816129425449),(1530,9445881511201579065520),(1533,1002769818647417039808016850965),(1536,17114833125),(1537,1139536064413335652),(1544,463926292795285545),(1545,3221561380),(1547,712771),(1549,32988906012695),(1553,923324245609709713),(1554,136904834859108),(1555,563017579627978772),(1557,60480052543575),(1561,60480052568151),(1562,88859848225856477404135430),(1565,77380661434355418943291554),(1566,423386197889835030),(1569,307041169597790880169370075156),(1570,563000534513369133),(1571,418881500093194260),(1574,56630687997974),(1575,8560320698774942154901),(1577,67103315912816914985099409),(1580,16711983319),(1583,262473816140686350512724017158),(1589,46732801286166),(1590,38085074455495893286748226),(1593,1044962122311000230),(1594,563017029335531597),(1595,727939572700690847966047551493),(1596,119688268305299409180672066),(1597,51682885427238),(1600,17181688013),(1602,68727664771117),(1604,572017629976780822),(1605,2576128491667288936085707345477676),(1606,262472003489939295253937274900),(1607,17114833079),(1610,139104932896981),(1611,16980304017),(1612,56631425835015),(1619,140754468831411),(1620,116558701961237),(1621,130303739011220),(1623,32039965719555534293139522),(1625,69824827506767),(1632,47832917008437),(1636,140754603163831),(1637,140203236565158),(1638,454892702644117512),(1640,140754603065407),(1641,17614360195764928077464284904494039061),(1642,9371981886633818906665),(1643,46732801130504),(1645,463901001410486280),(1646,8560329651539981877303),(1647,1819524075560099884),(1648,47834460635191),(1649,14430150852),(1650,116561924366485),(1651,16711983317),(1653,68723436593188),(1658,55531041947701),(1659,9408978992213727133853),(1660,14430150864),(1664,68726255476821),(1665,69825901322327),(1666,191323345494095),(1668,67627347927078),(1673,47831507435527),(1674,1139536612959887380),(1678,52232909922372),(1680,5839020053),(1683,441403896880578610),(1689,2089105),(1690,17114652855),(1692,68725584339004),(1693,16980312209),(1694,1135026966690889852),(1696,129757876101316),(1705,69827377356839),(1708,56630687858729),(1709,1819512527668027438),(1717,1044961020786090148),(1720,88859848212345678522023959),(1721,1040432681274671254),(1725,2072783),(1726,105015642783906),(1727,140204377293012),(1728,55528894382125),(1732,46733941866501),(1736,37480611536681379645997122),(1737,1842018981268070406),(1738,32039855016569794759639046),(1740,262470492295757778017610514438),(1742,51132458631176),(1747,56630687998007),(1748,9297978738109106020405),(1750,1135007721545826428),(1751,2535563671855448907461402672087084),(1754,1153060609606852813),(1756,314468809833471633322033012780),(1757,17181638861),(1758,47834460512309),(1763,9408979018605227597986),(1765,70126220757663846895992982),(1768,74962108724252676436459620),(1780,1044962114592628775),(1781,314473646016437503046470615084),(1783,125358352932996),(1785,32989308690452),(1787,1153061699252314167),(1788,1842008535035191302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753263 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf7e0bd855b1695 0x98c18681770be1 0xf8e2de8068861b 0x1b6a1f3c2630e31) (w 0x4a1f8c1730cd2 0x18ba1b4c40306d2 0x170c13e83310b16 0x130413483890e26)) (q (w 0x11fc693433183d6 0x2aa46da80d08713 0x2e21f9c5ed0c6a 0x88a1fac2dd191e) (w 0x143d4863507e6 0x40419b83688447 0xe044ca826d0512 0xfcc0138791070e))) (q (q (w 0x9b61118005067a 0xe1c1c0805f1369 0x9e01387910fea 0x1c9a02fcc8f0ffd) (w 0xda63ff82898986 0x85e0838217056d 0x335a111c3c30445 0x199c32280650cb2)) (q (w 0xa5c2de827702e6 0x205c0658cf50526 0xf0c098820b16f6 0x20ac111405f80be) (w 0x33d4176405f80be 0x1402f80b901b2 0x18ec2af861680bf 0x1ebc136802687e7)))) (q (q (q (w 0x88c09883f30ffe 0xbd41e18005067a 0xbac5ed402780be 0xfcc2bf80130412) (w 0x27dc5ba84bd0046 0x1c3c0eb891e8263 0x1041c6855b02f6 0x1ebc31d80270556)) (q (w 0xf0c02f82f50262 0x3445d282dc804f 0x364011855f017a 0xbd401380b9108a) (w 0xf0c002863b00be 0x1061f88838804f 0x33d43268297184e 0x17e17f88170196))) (q (q (w 0x17c068c25302b1 0x9e01382ff0196 0x17e04384310f51 0x18ec22385d30025) (w 0x21c2188a9e8447 0x23c0094087804e 0x105c254816104a7 0x1c6c13e8c810df6)) (q (w 0x9b639e84af0c76 0x4c2b080830459 0x27d431581770be6 0x20e257863b088e) (w 0xf54009840b17e9 0x8b631d81eb02fe 0x75c2ad81750661 0xe1c4ee417582ee))))) (q (q (q (q (w 0x24ec5d086010722 0x9b2175c73b09ae 0xb821c6c02707ce 0x19ec08885e704f2) (w 0xe4612f86870cc6 0x1fb408383130561 0xe441198a6d0462 0x5d418e8a2b068a)) (q (w 0x34e425786e30106 0x9f40eb820b1496 0x9c04385fb071a 0x34cc37840838c76) (w 0x47400940838106 0x18ec118cc81099a 0xd841754233895e 0x52c11987270e4a))) (q (q (w 0xc0417c827d02ea 0x18ec30c808305ea 0x7a013c087004e 0x9c00d8011002e) (w 0x9e00682dc803f 0x35fa041c0d90179 0x1c8200fc5d1003e 0x682043c01f0466)) (q (w 0x21c049414b8476 0x7e30c85d1003e 0xf92043c55b16fd 0x140427d83590b96) (w 0x1772175c54b02eb 0x5c0a843138bda 0x1ef20a8c01b0022 0xbaa1c6c90d06b2)))) (q (q (q (w 0x5443a342eb85ea 0x27c4208801282a3 0x12bc31385c30742 0xa821c8caf90c76) (w 0x74c05243c38502 0xd6441140a580f6 0x3fc5c843e58a96 0x6c61ca81b100de)) (q (w 0x213456e828d118d 0x8e42bb84b7119e 0x7c1f3c63b15f2 0x98412b401f82a2) (w 0x16140d58339011a 0xce60628bcc84af 0x6f21f8c8c306d1 0x2ecc3d9424d849a))) (q (q (w 0x35c4f182a687e7 0xc2e185848487ef 0xc4a1fcc2811129 0x36bc1b943138c6a) (w 0xadc1f58279020e 0xd041b782df0562 0x6644bb825b04ba 0x42433381f285bf)) (q (w 0x932162c935058a 0x3142cc405580aa 0x1e5c42f88b91b02 0x31613981650556) (w 0x181c3028495027d 0x936640801282cb 0x18ec257862b0be6 0xff618e8373888e)))))) (q (q (q (q (q (w 0x12dc200cc810445 0xa82201c63b063a 0x1e7a206c15d10f6 0xcdc3d4441394ce) (w 0x332c516829a8833 0x9c40ae82a68537 0x42c15b41c98392 0x312085ccdb0332)) (q (w 0x32041de40c585ee 0x10621dec4af0c76 0xef41a282f50262 0x17a1dec40302a2) (w 0x33221dec3bd001a 0xef405c82dd0bda 0xbfc1a243bd8c76 0x34118871a8833))) (q (q (w 0xef420c84af0c76 0xef420c80270806 0x103460940278806 0x189c3fa85c7018a) (w 0x201c2bb8af90732 0x12bc15585d10ffe 0xbd4098863b0782 0x100c00f8027068a)) (q (w 0x8c439340c582a2 0x4a118c63b095e 0xcc112801d06ae 0xa84439818d03f6) (w 0x171c2fa887b0a4a 0x15dc57c829b0c4e 0xdcc11884af0c76 0x17441e080c50832)))) (q (q (q (w 0xd1417a82ab0c76 0x76201801f004e 0x15ac2bb836f048d 0xa6c24740c5803e) (w 0x18ec316810b048e 0x7406280050556 0x12dc2018027003e 0x9e14d879e803b)) (q (w 0x5140e383810749 0x29cc14f8ceb07a6 0x34e45bd825d07c2 0x16d464c40c585fe) (w 0x31433f816507e6 0x205c5bd825d04b6 0xbec52740c585fe 0x1e84456879e8217))) (q (q (w 0x9d41b38554838f 0x59c38587990b7a 0xbee21c8296853f 0x27145ba857f0ce9) (w 0x252c17d879886af 0x260a17dc2ff02ce 0x1fd21b3c4af1802 0x12bc31d83670826)) (q (w 0x1f7c06c80b886cf 0x17a1b3c00506ce 0x1ffa02fc4df038e 0xa7c17a8131115a) (w 0x2fcc558413184b6 0x1c3c20b84df1276 0x17c09886a50ffe 0x18ec12c81510ba2))))) (q (q (q (q (w 0x12bc1b3801d003e 0x1ea401e800c80bf 0x7c02f857716ea 0x77202fc3f506ce) (w 0xd041e0413182a2 0x7431d81310ffe 0xa82098c01f00be 0x1cbc13e86e3044a)) (q (w 0xf420b887b0b5e 0x148c2e3870f0fea 0x15dc1c8862716ea 0x9640a885d10262) (w 0x12bc02f82ab0c76 0x2e201ec01d003e 0x17c002803d0106 0x15dc57c8058807b))) (q (q (w 0x8c202cc1fb0c76 0xf400f801d018a 0x9b202fc005067a 0x17e02f80c58836) (w 0x7c01e82fb0189 0x34d4136405f80be 0x183416f405f80be 0x8c415587970332)) (q (w 0x31600f805f007a 0x21ec15085250319 0x152c4a0860505ea 0xe3c00984110b5e) (w 0x1784469824b0a42 0x18b429185c30b8e 0xe4457c862700b2 0x5442e880c50aee)))) (q (q (q (w 0x7c01e863b04b2 0x17c15584af003a 0x7625b85d103ee 0xc8c18f82ff0901) (w 0x18ec19b8400807b 0x25bc30b405f896e 0x371c61d80130066 0x15dc31d8a010d56)) (q (w 0x17c3cd403395f2 0x30043e840c5803a 0x743ea801f041e 0x743ed81510f0e) (w 0x4c45e087d28263 0x18ec00e87db0bda 0xff41e04131818a 0x71e00f80c50c76))) (q (q (w 0x114c0e383830f9d 0x7c31d801d096e 0x86415041c7818a 0x171c02c887b0436) (w 0x24c31d84b70c4e 0x2e8c426831d0572 0x71c3e98577096e 0x174406282ab0262)) (q (w 0x7c00e81510c32 0xee4009401d8c76 0x7e2bb863b15f2 0x1c4094811300ad) (w 0x9145f5807d00de 0x5fc0f5802480af 0x4400b803880b3 0x41c41f40118036))))))) (q (q (q (q (q (q (w 0x6e0ad801c802f 0x245a01ec03d0571 0x94c051405380a6 0x2ed419e409397d6) (w 0x4a051c5410a7a 0x9145f58093081e 0x18740e28622818b 0x58425f88808263)) (q (w 0x44080840f011e 0x11bc6ca8aca82a3 0x2f5a0adc37d070e 0x18c419280b3077e) (w 0x71611a892e8167 0x71e03781ad1721 0x17620eec20709f5 0xfc27c41db83b6))) (q (q (w 0x155c59d85c3177e 0xf1201fc63d0a5e 0x11d416086430136 0x960c080248137) (w 0x156458485890b51 0x314a0c0c41500fa 0x4421684b900a6 0x1061b1804080a7)) (q (w 0x1eea0fbc641078d 0x33e4208840b0492 0x26c3ec84710a06 0x12c45be8466840f) (w 0x11c421382070ffa 0x81e008809b0fb2 0x12c464088790025 0x325c386420f8c82)))) (q (q (q (w 0xe6c44242198136 0x277c0278151037a 0x1ca10dc4b10202 0x27842918085810a) (w 0x1ec10d855b0112 0x105c629816104d6 0x1fcc461870d0f4e 0x203c10384b10c16)) (q (w 0x4404d81e70432 0x86e037803882c3 0x314c09180a500ee 0xffa091c01102a2) (w 0x105c0914225864a 0x230c3d341238962 0x58438681230463 0x26c1038219101e))) (q (q (w 0x8d617f85a28247 0x8d41ac83611ba1 0xe4089812d0452 0x29403b807b03be) (w 0x105c2588c53035e 0x1c3409181b10472 0x26c1038219101e 0x81c118801102c2)) (q (w 0x48e04d8219101e 0x47608e863b0499 0x13244d489a70025 0x48c396412d8c82) (w 0x9845ec41238136 0x129c256883482c3 0x50c0f4846e840f 0xb2a114c42d022e))))) (q (q (q (q (w 0x7a448b85cd00aa 0x7a6008820880ab 0x18a2104c0110611 0x4419742318022) (w 0x9260088674846b 0x1b9a125c0110dc5 0x44580424d8022 0x9b60088d7c84a7)) (q (w 0x236a14fc0110eed 0x446e542a18022 0xb060088b6a8573 0x33da165c01113a5) (w 0x4462942df8022 0xc26008846685f7 0x9f201bc011006d 0x44413427d8022))) (q (q (w 0x49e0088126865f 0xcc2146c0110519 0x441d043318022 0xd9e00883e6866f) (w 0xca1abc01106ad 0x12c417d40118022 0x338c6f78cf88067 0x81c096436f916a)) (q (w 0x1540a4412d88e2 0x82442a81e880ab 0x40402a416182c2 0x6540a981cc80ab) (w 0x82640d871a832b 0xdce3f6860b0fa5 0xe3e3cd860b0f3d 0x12e4029826b0595)))) (q (q (q (w 0xe6624887dc8723 0x1ffa00ac0e30029 0x132a1cdc7a105e2 0x136c0ee43a19756) (w 0xedc205891483bb 0xee611080c4876f 0xef65d588250f75 0x7ac2b58c330fe5)) (q (w 0x157436084110b5e 0xb041db8251077a 0x1ff432084890e5a 0x48c3f3880f06ea) (w 0xb3454787f28783 0xef42ae8dbb194e 0xb0432083b70666 0x79c5f887a70e5a))) (q (q (w 0x122432087fd0782 0x48c3f3880f06ea 0x4762c0811c859b 0x25642fb82270629) (w 0xa82113c7c11672 0xa8605289811366 0x1f641cf82270771 0x132a18ac0bf0196)) (q (w 0xb2c03b812708f2 0xc5408780e500ef 0x48c3f38be30f4e 0x1cb424e82cd0bf6) (w 0xa82093c70d082e 0x2f8c03087a702d6 0x105c4f68811024e 0x127409187e70e1a)))))) (q (q (q (q (q (w 0x2b5416541278e5a 0x1e403942a1819e 0x24c04780890f76 0xa8413589491956) (w 0x2fc06587d9044e 0x1c3420b849d0bf6 0x49c17887a70e5a 0x28243dd4079859a)) (q (w 0x32ac0948035022e 0x23c4f0803100e6 0x23e135894900f6 0x43c07282cb009e) (w 0x105c17887a700f2 0x1274166872d0e1a 0x1e609381e700da 0x2044093c9ed0e19))) (q (q (w 0x5aa03cc49d00f2 0x3de07b89b30442 0x33d414b82150081 0x10617f81591426) (w 0x10210ac14115fd 0xe7c09487d9017e 0x2fac0508221026e 0x3dc03b8bab00fa)) (q (w 0x1e9c3868417048a 0xb3409185e30636 0x49a03bc72d00f2 0x1dc050c811096e) (w 0x23e20b808e80ef 0xb245d585050379 0x23c13682cb1ae6 0x4a2027c417009e)))) (q (q (q (w 0x7a408a810f017e 0x26cc04780751612 0x105c02780e501fa 0xc6c3d3872d0e1a) (w 0x1dc0f38079059a 0x12ac165404f8142 0x1cb406280a501ee 0x1e4166831b0f4e)) (q (w 0x1c3420b806d00c2 0x24042674077809e 0x204431d872d17d6 0x1b420b824500ee) (w 0x13e02780610e1a 0x9203bc1af0571 0x2944280402583d6 0x7f40bd855b037e))) (q (q (w 0xf54043407983d6 0x23e0b787e8810f 0x48c02783290f9d 0x32c2f180408143) (w 0x13c091808f01ef 0x34cc38140fd8142 0x3f409181278fd6 0x4a60c0801281fb)) (q (w 0x4de5c680290956 0xec30c87230e06 0x3f41fd852f0c86 0x13c05084350246) (w 0x1762050c123024e 0x1c410d40fd8486 0x2cec2e18bbe824f 0x184062870e82f7))))) (q (q (q (q (w 0x13c0d985d68303 0x6fe2be8012837b 0x105c12284a90b62 0x1f7438084b71902) (w 0x13c0d981bd17c6 0x175c3cd41bd8142 0x3f402781b3037a 0x134a0dec04f0366)) (q (w 0x7f60de80a101ee 0x12a41298c81037d 0x1eac37d84b7082e 0x6cc05081fd1b7a) (w 0x6cc07e81bd009e 0x3f60278643009e 0x7fc1ee89a30025 0xe6a0dec4771b76))) (q (q (w 0x13c01d80fd0512 0x6f45a6838e837f 0x13c0df8bf10c86 0x6fe07e80e30142) (w 0x18dc5a7897b06e5 0x3f4027803b1002 0x2d3c00a838e83fb 0x38c0fe8bf10f56)) (q (w 0x6fc07e80a1009e 0x38e32181bc802b 0xc4401f41bf809e 0x1ec24c85aa807f) (w 0x7f60fd826b0ab6 0x41c40a85bf0525 0xfc39041ff85fe 0x101407e839d009e)))) (q (q (q (w 0x6fc02780150246 0x16c0ff89b8807f 0x1eb401f80b905fe 0xec09187d30faa) (w 0xfe05081bf009e 0x30943838643026d 0x13c01d83730e4e 0xfc30581bf0c32)) (q (w 0x190c252405b81fa 0x3a42398a810e12 0x16c6268d591a26 0x284027803f0196) (w 0x15b430e403f81fa 0x17c400405b8942 0xfc02780150076 0x1f7467387f6826f))) (q (q (w 0x7fe11d8510837f 0x5401f805f037d 0x38c20241bf809e 0x6fc00a812309be) (w 0x159c0944123809e 0x105c0fe8b0f04da 0x1cc429786430e22 0x54027803b0732)) (q (w 0x31340728435007e 0x5201fc0fd0142 0x87c11a401580be 0xfa027c4470afa) (w 0x560918137002a 0xfe0328047074d 0x2861c38065074d 0x202a07ec2e30ffd)))))))) (q (q (q (q (q (q (q (w 0x150429e833d176a 0x3941be8b548247 0x2fc1ac810f11be 0x1b42388b6319c6) (w 0x2f2407380b28253 0x39e5bd87ac8167 0x1f7209bc1710fb5 0x6fe05f80cb16c6)) (q (w 0x33e4236840714c1 0x25720fec4b108e2 0x31dc3254207840e 0x744409421b8ce6) (w 0xe9210fc44d0482 0x88616a86a91012 0x1e7a11ac53703c1 0x8d2121c7a103ba))) (q (q (w 0x1b7c0f841098212 0x3cc09e8df90216 0x86c36d40f395b2 0xbbc1e9855301d2) (w 0xaf45598159021e 0x3a6079806d1a26 0x27ca085c0cb0081 0xa444cb865f046e)) (q (w 0xe0c0cb8d030b3e 0x6e467c413d86a2 0x20c3f441598d62 0x2f2417a8c1a8107) (w 0x566041827302b2 0xa320dcc3f10fa5 0x2640f2801301b6 0x9cc01188930322)))) (q (q (q (w 0x57441682f50472 0x9140f24023847a 0x224c38781910133 0x9cc11e815d0046) (w 0x289410740238472 0x32c65487db01b7 0x5640dc82d70046 0x8e00a85d10106)) (q (w 0x19040fb837b0f35 0x8e011879d0f52 0x566400801b0fc1 0x6e63ce801b0f55) (w 0x204c0f2cc970e21 0x7c600a80830036 0x8e00a80230372 0x11a4053c0a71009))) (q (q (w 0xba4107c64102e2 0xd646b5421b8c82 0xdf459e83a50fea 0x294578806103be) (w 0x12c408082fb0362 0x1c3c20b81af0472 0x206c10d87db0e5e 0x317a011c02306d2)) (q (w 0x101c17a8a49007e 0x16c42e48ad106b2 0x9442bd836d06e2 0x11a43e782c1045e) (w 0x36432087df0e46 0x8e401187b10fd2 0x6c091402386d2 0x8e00a80230fc6))))) (q (q (q (q (w 0x1fa201fc11f0025 0x1da052c8130036 0x8403a807b1b5a 0x1c3c11c8417048a) (w 0x3f408c8da90e5e 0x77e00a8023089a 0x3f40ef83671025 0x54011844d0232)) (q (w 0x6441be89ce8047 0x5741ac81cb11be 0x1b42ab8acd1a82 0x9cc40f80b283bf) (w 0x4a40ef820e8167 0x15ec4d887028437 0x3334160813304b2 0x20c3ef879d0e46))) (q (q (w 0xda4320821b01b2 0x1ea2099c02300da 0x2782059c8070166 0x9ac2ad807b010a) (w 0x1cbc0f3870f1ae6 0xc1c3ed8c6b01ca 0x174426d85230b1e 0x545c087e90166)) (q (w 0x214363833a810b 0x4cc3ff80b30556 0xe62042c0231702 0x5400d81df0252) (w 0x1fac008879c8167 0x56405280b30106 0x460118015010a 0xfa042c5290c1d)))) (q (q (q (w 0xfe20b8029161e 0xdf446a83c911bd 0x88408f8013106e 0x30424e84a1044e) (w 0x43c0f78085017e 0x137c0368b810a52 0x9ac03d8020810b 0x105c04280e51ae6)) (q (w 0x174439781e70e1e 0x36a405c80ab09a6 0x113407e80230232 0x18a042c0150022) (w 0x1c2c06380638b7e 0xcac0b1834305de 0x2143fa8167199a 0x1b45c08da90556))) (q (q (w 0x5408c80ab0046 0x334466040238022 0x34d431d85770f52 0x46407e80231026) (w 0x4600a8011089a 0x178c52b8d530399 0x21615f80108047 0x2ae67c84170df5)) (q (w 0x178c055810b0f35 0x1e5c042879d0022 0xe40388bea810b 0xa1c1ca8933012e) (w 0x5240fd81d70b9a 0x40415c8a9d15e2 0xb0c3908239035e 0x39c366831d0fa6)))))) (q (q (q (q (q (w 0xe9204bc0f71036 0x139c48c8c5f008e 0xa5c33f813f04ee 0xf4c0c182910526) (w 0xbfc4db85e31282 0x12c0818076808f 0x238a025c23907be 0x1b0c24b83b117d2)) (q (w 0x12c3ef81a50d0a 0x1ec43f086cd0642 0xf4c07b80970f9e 0xbfc4a089b70306) (w 0x178c04282ab067a 0xd04666404b8022 0x26dc1e98321027e 0x8c17f89410d9a))) (q (q (w 0x12c5c0806d04ce 0xa12011c0110bc6 0x41c2df81ef1966 0x11c5fd8cdf029e) (w 0xf4c14586cd0642 0x178c4a082ff136e 0x1de07b8c170097 0x1dc5c080050095)) (q (w 0x8e00880150046 0x12e67c84170e21 0x284a03bc82b0fba 0x1f7406580b112e6) (w 0x1fac03b81b91036 0x56411c82ff06ce 0x148c0584077802a 0x6c40d83990fba)))) (q (q (q (w 0xa2c01e81b902b2 0x1faa042c01500ee 0x6e40ac80851a6a 0x4403b828b007a) (w 0x1c9a03bc0150046 0x91c042c4b7023a 0x1c4204bc0151002 0x24e416b81910132)) (q (w 0x8c2e882ab01de 0x63a04cc01500ee 0x1eac1cf8711024e 0x90400587310132) (w 0x113404b8239000a 0xd9c00a802300ee 0x1dc2268023012e 0x25e22680968133))) (q (q (w 0x24fc2c58b990071 0x136c291803f1696 0x59c031870a8157 0x1fdc1cf80aa80c7) (w 0x2c39887110f56 0x9c5d140b18482 0x2c431d85771a6a 0x31c060809700c6)) (q (w 0xbfc14580f301d2 0x2645c0806d000a 0x440118077089a 0x9cc6694011802a) (w 0x6620880188047 0x142c204807f0261 0xac1d483a50702 0x2c7435786bb1232))))) (q (q (q (q (w 0x84c17b8d5b0cfe 0x20b445f87971456 0x9cc09d8325047a 0x1962013c0a30556) (w 0x3d40008a8907c6 0xae3348919021e 0x18e36486b102e1 0x1a417a8c3504ca)) (q (w 0xc003827706aa 0x194c33486730056 0xe00886830cfe 0xbd453b8c4300c5) (w 0xd142da85b70bd2 0x54c19386230c3e 0x4405180270ade 0xae17b8df2800f))) (q (q (w 0x9c05180070005 0x2ba001c0110056 0x4c02b807d0886 0x105c0148b0f041e) (w 0x1c0c06c86411a76 0xe00187e90e46 0x1e21a81f70d91 0x1cba014c1710d91)) (q (w 0x83a031c6f1192e 0xcc3d440699a2a 0xd6403180690e1e 0x1e00380290b46) (w 0x1c3f480d905d9 0xc10582fd029a 0xe0088027002a 0x2dec3d8881b0f59)))) (q (q (q (w 0x306a001c0030f2e 0xc945e383bf17ae 0x30406382730276 0x19441c381e0800f) (w 0x121c08840278d36 0x9d454285eb05c2 0x97c34386630cf6 0x9bc2044069868a)) (q (w 0x2841d281e106ba 0x1a6c3578651070e 0x1b240fb802880ef 0x25e6bd80128053) (w 0x1c0c320884f00ae 0x1c36480290e46 0x32c05f80150146 0x1eb2014c0110006))) (q (q (w 0xa43d887c703ee 0x30d2001c0030196 0x4fc1a580090ce6 0xd4414880470cfe) (w 0x7641e9809f01e2 0x337a014c2ff136e 0x27c086806900ee 0x30406382ff01ee)) (q (w 0x82465440478052 0x1e6c019870080af 0x15e05f805716c6 0x1bc0e383971119) (w 0x1d401c80950206 0xe7c0678245082e 0x1e7438187cf0fbe 0x82c0d280570e46))))))) (q (q (q (q (q (q (w 0x18642818007008e 0x152c07b85e30bf6 0xa405f82ff03b2 0x2ea400880a30006) (w 0x4405180030052 0x91402980c48007 0x1e00d87110e62 0xa61398b1908b9)) (q (w 0x6e464781e50fd5 0xc00a80a503e2 0x1f8c00d880a808f 0x1f7403081fc80a7) (w 0x1e00d80070202 0x1c02bc05f0fd5 0x6e46138041000f 0x11c17f80f1129a))) (q (q (w 0x5400880030a06 0x1ec400d87ca8083 0x5400d81be808f 0x1c8c16f886080d3) (w 0x7c40dc80690fd6 0x2a0a034c015014a 0x37e436184970796 0x53c622819f0bca)) (q (w 0x41c08680231272 0x9cc58c8017063e 0x1c0dc40178196 0x1040658069002e) (w 0x140c0018053008e 0x1ea2001c0150022 0x7440b84007805e 0xe449981c6802f)))) (q (q (q (w 0x1d403e826d1b5a 0x91420b802100f6 0x5c3ed870f073e 0x113409e80df000e) (w 0xe0c3a98971000a 0x12843354017802a 0x4344dc83a5074e 0x1d4c6818017020e)) (q (w 0x1940f040178706 0x199c33686450d36 0x271c024814a8043 0x16f42df8c2b0a22) (w 0xe0c3a98173052a 0x14a410981c28047 0x2f44077823d105a 0xbe1a883830ea6))) (q (q (w 0x16f4615814b0a21 0xb414b82950606 0x1d4c000806b074a 0x342000c3510706) (w 0x401080230606 0xe0c1a8802f040a 0x600a8bd1000a 0xecc10f805f000d)) (q (w 0x5c00a844d0002 0x108453b81c08003 0x2dcc4dc8979046e 0xe0c0778cc105b6) (w 0x7fc0e0402197a2 0x25e42dd842107de 0x2f441c189b9138e 0x42455f8a988047))))) (q (q (q (q (w 0x31c010802301da 0x141c180170002 0xa442ba4001802a 0x8ec33c81a10dd2) (w 0x30ac2888d7106a2 0x2ddc04e8b951a42 0x41d78009069e 0x4400183830ea6)) (q (w 0x18340694001802a 0x17a425140038332 0x25dc28581310c3e 0x356c19f83430d76) (w 0x2acc1c383810f6e 0x6545c08003067a 0x16f432c400980da 0xce200bc7b70526))) (q (q (w 0x192c0f084091a0a 0x1abc35b8067039e 0x356c1a1867f0d36 0x235446f83c90056) (w 0x65400b82ef0012 0x43c5598003067a 0x5c17f8b8100da 0x2e04001833d032a)) (q (w 0x26559806d021e 0x5e139881f0051 0x29f409a80311845 0x2524049801300aa) (w 0xe44258826b00f6 0x1c4420b803302a2 0x6e402b801b0e62 0x24029802b002e)))) (q (q (q (w 0x140c08780e51566 0x1b400a8b810022 0x254401340098002 0x1b45c08a150d06) (w 0x5e06080c70196 0x121c25188630221 0x17ac10082e10ada 0xbdc13a8a850642)) (q (w 0x9e0af838a8043 0x65419e8021002e 0x3040368b810006 0x14c01e81f08007) (w 0x96c0e64021802a 0x1b45c08017142a 0x1fda00bc0c1018e 0x6c08087dd040e))) (q (q (w 0xbdc13a870b00ae 0x32c01081b9002e 0x9c00a800300a6 0xe00080110012) (w 0x2e046ac83c9049d 0xe0c3a988d50d7a 0x87c31d84ce8013 0x101c6368ae3057a)) (q (w 0x35641e483d7093a 0xe0c3a988d50d7a 0x5e00a8b810012 0x5c06382110211) (w 0x1af41e480090046 0xe0c6ac800511aa 0x440008b810006 0xf4c11f4001802a)))))) (q (q (q (q (q (w 0x7644db81830642 0x13c14d40038d1a 0x2554291840b036a 0x6c3ef40098c76) (w 0x7416c40118fee 0x1cc400d8722802b 0x6e00e87dc802f 0x8639883670e4d)) (q (w 0x189a011c4b70239 0xd7c1d14027866e 0x12cc013402993b6 0x7e31d801f0816) (w 0x9e24a849307fd 0xae4ac8b050025 0xb63fb8b4b1001 0x1cba017c00107f1))) (q (q (w 0xc600087e90a7e 0x7ac4b88cdd01f9 0xce0188325089a 0x18ec00f8df701f9) (w 0x204c018844d03d6 0x2456b40338066 0xc422683bb0a46 0x1a019c0330556)) (q (w 0x1134019803d801a 0x4b4018c0010062 0x6a403780588067 0x1c6a020c00104a2) (w 0xcc17940478a7e 0xf4155803103a2 0x32018c0010066 0x6dc40740338002)))) (q (q (q (w 0x1cb2024c031007b 0x7ac0bd404f8a7e 0x156000817f0c82 0x1cb202bc031101e) (w 0x203c019887b0552 0xc6000803100ae 0x15e000808b03b5 0xc60188c950091)) (q (w 0x24bc0c981c91125 0x2ad417a82f9038a 0x27cc29e84610d1a 0xc942f182ab0f2e) (w 0x26ac15b40498002 0x62449f40658d2a 0x35415240678002 0xaec18c40698506))) (q (q (w 0x2542a582d10e56 0x20a41468703082e 0x5fc2fd853f0ac6 0x27c18d80a30c32) (w 0x178c5da856d0ad6 0x1c8a035c0010062 0x20ec072806b12ba 0x28c18d8ab5093a)) (q (w 0xaac3cb85e3064a 0x8c3f5406b8062 0x1de00080170a7e 0x1c8c39381b10de1) (w 0x9c415385630152 0xbe4497823b0562 0x10d4035868d05ea 0xaac3cb80a302fe))))) (q (q (q (q (w 0x2ed41f78325156a 0xc403b831b0bc6 0xe14196406b8002 0x2ad415b853d04f2) (w 0xc945da8bc70d2a 0x24e07785e312e2 0x26041ac852d0a3d 0x136c0f482690356)) (q (w 0x105c01f855b0b16 0x8c388802d1002 0x5fc26f85631052 0xecc010800103d6) (w 0x8603580310126 0x4010804f0fcd 0xfe000804e805b 0x2042034c00100d1))) (q (q (w 0x1ae18e83250446 0x158c08289590771 0x145401640938002 0x7ac0bf82c700d6) (w 0x1a5204cc0010042 0x8c40d5851f06fa 0x1c345c680930b16 0x204418d849d0e5a)) (q (w 0x2643fe81dd003e 0xc40f582c700d6 0x8401680ef02fe 0xd4c302401f8002) (w 0xac42dc82790c0e 0x83412d83410686 0x1b40cc84f319b6 0x1f8429f87268043)))) (q (q (q (w 0x25da016c0010042 0xbe41a1892f0326 0xd1c5da880d156a 0x1dc2f180a3064a) (w 0x137c016850300da 0x7c01882ab0f2e 0x20040488048805b 0x2fc5f887270046)) (q (w 0x1a4055404995b2 0x1b1400487110016 0x113421a80490a46 0xaac43d802d0062) (w 0xf3c6ce402d803e 0xf3c2a24049995e 0x22f46428145079a 0xb4027406b8bc6))) (q (q (w 0x13e01687e70002 0x1cc02883930a3d 0x146c4c081ba80a3 0x1461738b9900a2) (w 0x15ec2bc82310055 0xaac386841700a2 0x136c29180670ac6 0x13c5f887fd089a)) (q (w 0x1cb4000802d003e 0x11c3ce401f805a 0xa9a015c01f0002 0x6ac2bd82f5105e) (w 0xf7c2a581e903b2 0xc426f87a10486 0x7ac0bf85631052 0x167c147402d8002))))))))) (q (q (q (q (q (q (q (q (w 0x137c0168d030706 0xc43d18797086a 0x42b180310122 0xb401187aa805b) (w 0xb600f802b0e36 0x178c036804900d5 0x13643458388808f 0x28fc47186e1190a)) (q (w 0x340c24f834d150a 0x1eac2f18091008e 0x1e5c21a84df0046 0x42b180310f46) (w 0x1c6c015802d003e 0x339c000800d003e 0x7e000853e801b 0x44db82eb1179))) (q (q (w 0x1e4c2e5830a8057 0x23f40ba402d8002 0x364c4ca40318002 0x203c1ab87e6808f) (w 0x400687d909a6 0x13f41f284fa8093 0x418283c2809f 0x19e269808e80a3)) (q (w 0x169a039c0010549 0x4151408f8002 0x26600082a68127 0x372050c0010ac5) (w 0x413f40a98002 0x2be00082808157 0xc3a058c0010309 0x411840b38002)))) (q (q (q (w 0x31e00086388183 0x1a3a065c0010491 0x434940cf8002 0x34e000869681a3) (w 0x1b3a06ac0010cf9 0x412540dd8002 0x39e000824c81bf 0x1cfa074c0010a49)) (q (w 0x43a440ed8002 0x3ce000875481e3 0xa7a07ac00103e5 0x43c740f78002) (w 0x40e00085168203 0x1fc2082c0010f49 0x424541098002 0xde00080368217))) (q (q (w 0x35a086c001059d 0x419740d78002 0x4460008828821f 0x22a08cc0010e25) (w 0x40bf408b8002 0x10e0008042823b 0x98a08fc00102f9 0x40bb41298002)) (q (w 0x4c6000822c825b 0xc32099c0010315 0x419841358002 0x4f600082d28277) (w 0xfda0a2c0010539 0x416241498002 0x16600080588297 0x15a000c0010625))))) (q (q (q (q (w 0x9e40c340578c86 0x27c4ed8ab50b7e 0x66435a83251126 0x34e4220414d8bc6) (w 0x53e24d82bb03b2 0x15ec30f80cb13d1 0x342ab81330ad6 0xbe418083ec8267)) (q (w 0x546346881d13e6 0x2e640a8822f0375 0x27cc2b5853d0a36 0x2ec42441538f2e) (w 0x2bc0a4812b0072 0x31cc1ca81e90182 0x148c08584db139e 0x3234623843c815f))) (q (q (w 0x9e40a581ec8177 0x52615882b70b7e 0x57e24a84930449 0x58e00680550fb5) (w 0x59e2f4847d0c41 0x15b42858b150ff5 0x16d42db817882e3 0x59c0b8861f0c46)) (q (w 0xd6c20441718146 0x16403083a5074e 0x2fc35c8111051a 0x15b42858995008e) (w 0x67c0c8811d0f2e 0x29dc0ad850c808f 0x188c07285b50bd2 0x5c40238b830c3e)))) (q (q (q (w 0x1e5c1928a2b033e 0x58c22680a30962 0x10ec68e8d90808f 0x17240a283590752) (w 0x29dc0c0837d08de 0x3942de82290a22 0xadc49688930692 0x1e5c07884b1008e)) (q (w 0x58c05183250a06 0x1134052872f089a 0x11e62c8055101e 0x7a42ac802f1a79) (w 0x42c507836d1696 0x47402387ff09b6 0x9c015404780aa 0x340fc89f30a7a))) (q (q (w 0x1b5a02ac3250f2e 0x28e2a980ad0cc2 0x1f64401879702bd 0x7ac0238055001a) (w 0x2fe62c844d023a 0x1a0c09f86bb00fd 0xaa03fcab50c06 0x11c02a87d9017e)) (q (w 0x34226811d03d6 0x49c02c402b98b2 0x64412c871100b3 0x16e42ff82b1068a) (w 0x362205fc00d003a 0x19fc1c086511232 0xb820adcdaf0d06 0xbe41f082b30146)))))) (q (q (q (q (q (w 0x67c0ad40a384f2 0x15c46cc4171833a 0x3ac2de815b0a1e 0x5c415b82b10692) (w 0x124c05f8ab50146 0x14c00d84df092a 0x28e226800d1456 0x10c2dc836309b9)) (q (w 0xbd418085cb0062 0x28c1c6804f14e6 0x6c0f5811d1456 0xc6226800d00a6) (w 0x644388824500b1 0x14441f589bc8087 0x59202cc5b51a12 0x28e18f8323067e))) (q (q (w 0x91427d8b2b0129 0x1814388854b082e 0x124c02c80a30602 0x7ac08e84df092a) (w 0xc8c006801b003a 0x2641a4895a80b3 0xe3402782f50b96 0x34c018804300b2)) (q (w 0x12c400d81eb023a 0x1134006801d00a6 0x1e2018c44d002e 0x75c04383d5006a) (w 0x3413e813b170a 0x18ec25781eb023a 0x140c01580311022 0xae0238c590f2e)))) (q (q (q (w 0x7a42ac802f00b9 0x42c507836d1696 0xbe08e87fd09b6 0x313c0f48111002d) (w 0x56426d810b06da 0x11c015802f00aa 0x1134006811d03d6 0x2ec09b402b98b2)) (q (w 0xadc449814b0b7e 0x108c29e856d125a 0x11343cb800d09be 0xe2017c199064a) (w 0x273c057839501ae 0x57462780728063 0x64444981cb04e2 0x148c03680d30062))) (q (q (w 0x34078836909b6 0xda4099872f0c32 0x316443d802f064a 0x2940788016805f) (w 0x10c02488108087 0xbe62c844d005e 0x27cc29e814d0b19 0x1e5c00684df03f2)) (q (w 0x10e015802f064a 0x178c303834312ed 0x1e5c0cc804782be 0x343ec8803089a) (w 0x3164015802f0086 0x11343cb80268093 0x343ec8803064a 0xb92013cc59005e))))) (q (q (q (q (w 0x350408189c907b6 0x2414076854b0072 0x136c006889304e2 0x105c5c681910a46) (w 0x12c4069870d0062 0x1cb402487fd004e 0x316443d86190086 0x9e015802f0bf6)) (q (w 0x1ca010c4df0041 0x5741588c4f04e2 0x344bb81cb0682 0x644018404380da) (w 0x148c00b80d30086 0x74010880109b6 0x316443d844d001a 0x9c015802f0bf6))) (q (q (w 0xddc06784fe8043 0x3204058855b011e 0x18ec006827d01be 0x84408872d095e) (w 0x3164015887b004e 0x9e10e80d88043 0x14f40cc809f0291 0xc6c1f785e3156a)) (q (w 0x3232015c32513e6 0xadc2df810718ea 0x7ac02a402f9126 0x64c0214031823a) (w 0x91c0a884db0a46 0x14f4018887b0056 0x2e413d89f3000a 0x741208325004e)))) (q (q (q (w 0x1e5c00684df0ba2 0x2fc41b540278042 0x2e406c80e102c6 0x6ac012402b801a) (w 0xddc14681e9006a 0x51462785590222 0x1ff426d810b1696 0x1f643f3872d1b4e)) (q (w 0x3408e81eb00ae 0xe82012c021004e 0x1c3424e841715be 0x1f3a018c4790636) (w 0x1f8c023403597e2 0x3401a81990f2e 0x1294383404397e2 0xec32180430636))) (q (q (w 0xac00680250062 0x3da012c021004e 0x12a4098402b970a 0x15c408870d048a) (w 0x2fc400487fc8087 0xb2004c7e71022 0x3204015811919ca 0x1c8c015c4b7001a)) (q (w 0xb6321852f0fd6 0x33545f8802b0e4d 0xec2978643005a 0x9c01280430012) (w 0x29cc03f40098042 0x119410a4021892a 0x22ba012c4950926 0x9e02080ff0112))))))) (q (q (q (q (q (q (w 0xe4016c07102d5 0x12c406986fb004e 0x9e004871b0c32 0x10600480f10e35) (w 0x10e1d6849500d5 0x178c55a814f1039 0x25dc28588d4808f 0x119412e8aff13f6)) (q (w 0x1b440684931b5e 0x180c642813e8093 0x11c1908049009f 0x27c036880d0086) (w 0x1ea42f1844d09be 0x1e6c3d180270082 0x1260048797001a 0xc841938025009d))) (q (q (w 0x1b440681530086 0x1243d084db0a46 0x9c02087a90bc6 0x11343d1879709be) (w 0x9e00680090f36 0x19bc32a819b01e9 0xed424983d08083 0x30c02040438dbe)) (q (w 0x2f4432a40418192 0x35641b1835b0086 0x1262f1805b1a26 0x12402081210085) (w 0x1e8c3cb805b00da 0x15c01d87a10bc6 0x1e7416e87a90f4e 0x1e6c26f80271536)))) (q (q (q (w 0x1c6a013c009001a 0x18ec3d3852f0056 0x2401387ab003a 0x2b45e34009801a) (w 0x9e417c85430cca 0x1222006c65f076a 0x1f62013c0b900ce 0x743f5402b8036)) (q (w 0xcc00440418fce 0x2e400a80268013 0x50c08b80c4802b 0x9e07f808900de) (w 0x10e08080e90071 0x126054811f00e5 0x69c0d680cb0085 0x2ac09a826d0592))) (q (q (w 0x1cec1ff40438252 0x4b40f4404f9a02 0x15600387a680a7 0x243f982ed0fe9) (w 0x1704210883280af 0x194406a81691526 0x16e00480a680b3 0x1fd202ec0330f3d)) (q (w 0x1e7a02dc00900b6 0x1fb4086808b17e2 0x15c601803b13fe 0x243fa805b089a) (w 0x16e00f872480af 0x84023406b8012 0xc6c5da809f07de 0x178c3f787b5064a))))) (q (q (q (q (w 0x1f7c03587d100ae 0x8ec01740218012 0x2ed418d83ef064a 0x29cc497402f8bc6) (w 0x1ed4010802f004a 0xfbc1928ab50fde 0x15c2f18bb50636 0x16c3e840218012)) (q (w 0x17400487df0042 0x9e449740218012 0x2f1c250823b0a16 0x24745da8ab5056e) (w 0x178c19280ef0636 0x2402e80570042 0x1f6c06d87208043 0xb40138038804b))) (q (q (w 0x1cbc069870f004f 0x36c03140478962 0x7dc3974047808e 0x59c5614057803e) (w 0xd841d587510a8e 0x15c012806d1476 0x8430c80470246 0x961558797064a)) (q (w 0x107426b88f7042d 0x1cec0068151191a 0x14f440e83ef005e 0x2ad4155879713e6) (w 0xbe19280210bc6 0x170423682af1375 0x3441d848301ca 0x127426b809f024a)))) (q (q (q (w 0x27cc29e881d07de 0x178c55a82ab0f2e 0x7e42388021064a 0x3944ae400d805e) (w 0xbc0fc800d02ae 0xc94010881d093a 0x36c38d400d804a 0x11e01987a8804b)) (q (w 0x3402380330049 0x1e6c00f8208804b 0x34040148db8808f 0xcf43cb88e7009e) (w 0x2439d85e3034a 0x11e01980468053 0x8402380330051 0x20c006c025001a))) (q (q (w 0x2641b280cc804b 0x170434182710ca2 0x120c0758a7305ea 0x89441d816717d2) (w 0x207426b809f024a 0x1f8c3d887230142 0x2ad4515802f0f9e 0xa601085e3064a)) (q (w 0x454381807b03d1 0x8bc17a80370256 0x28419281510d1a 0x1f8c3d8802f0f9e) (w 0x3401287230052 0x3cc43a8096804b 0x1e72014c6410166 0x3600680250066)))))) (q (q (q (q (q (w 0x109c2588b7d0611 0xa643ec402588e2 0xcc3d3402f8962 0x3410c803c806f) (w 0x11c0b787e6808f 0x4aa023c00d007a 0x3040f480130236 0x1ec2d6857b0af2)) (q (w 0x8e40aa8beb0456 0x15e0048245082e 0x9e06984b1004d 0x200c3cb804f0fb1) (w 0x11c01f82ab064a 0x277201fc00d0042 0x26c01f404f8e76 0x12c414c8036807f))) (q (q (w 0x6ca01fc00d007e 0x434063897b07f6 0x16ca02dc0090c86 0x152c3818417048a) (w 0x1ec40d9815f0c06 0x1e742f186430fc6 0x38c3e7865d00b6 0x343f380470042)) (q (w 0x8e4362400d807e 0xadc48e850b01fa 0x1c07783251912 0x1ab40ab403f889a) (w 0x8400680ef064a 0x340c2198dea808f 0x340028125013e 0x16e01085e3034a)))) (q (q (q (w 0x45404c836d00a5 0x37409585cd0b92 0x16c00187a105ea 0x1e5c00680a10122) (w 0x1e8c01085e3034a 0x11c38d40538012 0x34019803e80b7 0x11c029805a807f)) (q (w 0xb72029c03f0066 0x11c029805b8066 0xfe006844d007e 0x2409480bd0f4d) (w 0xc9428a800c80a7 0xadc6f489f280bb 0x1743fe82390d2a 0x203c02ec32501de))) (q (q (w 0x1e9c006844d00a6 0x10a029c03f0252 0x1e9c05580491366 0x113401e8489017a) (w 0xfc029805d0012 0xde01f8037001a 0x1b842a8816d0c91 0x9e40a08573125e)) (q (w 0xfa4026823b0b7a 0x30f45e381ef056e 0xc94515891d1706 0xcc00380ef08c2) (w 0x34010844d013a 0x322c1a68058800f 0x8426b8125032e 0x1a0c33f800d0bc6))))) (q (q (q (q (w 0x29cc24f8cae807b 0x4940cb803d150a 0x69400285a5013e 0x1e5c00680210bc6) (w 0x37201ec0470f46 0xbd4049803f8b9a 0x178c0d280a10006 0x1e8c3cb8021001a)) (q (w 0x21ec01e871b0012 0x11c02d80470066 0x3401b844d000e 0x1e00480bc8007) (w 0x24060803f01cd 0xde40c6813c807b 0x234584813900fa 0x105c01e81fb0406))) (q (q (w 0xc400480a10e1a 0x21ec003880f0e5a 0xc3d38037089a 0x1762001c033001a) (w 0xc32181b30116 0x2405e8a9a8063 0x34608836a806f 0x38c001403f8042)) (q (w 0xde01b81b68087 0x127c6708aaf0169 0x51c18d80fb15b2 0x17440108bf1007e) (w 0xdc2f187970062 0x3422680030086 0x1e844738d588043 0x3402180210f36)))) (q (q (q (w 0x2401880030076 0x6cc06340038066 0xecc008400d8c86 0xc00487f30f3e) (w 0x1c004836e8023 0x1e00180a50372 0x1c22683b300a9 0x36c00b40078006)) (q (w 0x5400e84d31026 0x1e00180070056 0x203c40880010e59 0x1da003c003000e) (w 0x9c38840158006 0x5c00a801d0082 0x8cc3f340218006 0x1cb400180211022))) (q (q (w 0xc1d940218042 0xc3cb8204804f 0x840088007004e 0x9401540078066) (w 0xc00388010fd6 0xe40d887108023 0x1c400801701a6 0x4ba010c0030fd6)) (q (w 0x2cc18b80130102 0x582018c0d7144a 0x1d40938a630416 0x1c44191831f008a) (w 0xc407282b3056a 0x35c04c82710b9a 0x3c08f80170166 0x1c40080110042)))))))) (q (q (q (q (q (w 0xc3fb880b0fd6 0x94400400f8012 0x4600187eb000e 0xeac030816b0e21) (w 0x9600480030fee 0x5c012854703e9 0x1cec01089731a02 0x3c40980110056)) (q (w 0xc3fb880b000e 0xc3d587970012 0x11246118378801f 0x15c093842b0226) (w 0x1c40087310142 0xc004802b03a2 0x143888731005a 0x43a007c003001e))) (q (q (w 0x5400e401184ae 0x21400e4021801e 0x31ec0ea845a804b 0x3bc11c83d9093a) (w 0x840078007004a 0x28400886fa8043 0x1c3d0801d0e36 0x1ff2007c021001e)) (q (w 0x3c408800706ce 0x12a003c0330006 0x144398400f8006 0x78c13081d303d2) (w 0x2a543888191024e 0x1a400787eb0706 0x1eac40087dd0016 0xc003808b0076)))) (q (q (q (w 0x3e003808b066a 0x20044be8da70fd5 0x22c19a80030076 0x4419a87aa8023) (w 0x1c00780030116 0x3c0068006801f 0x170c18e8064800f 0x362bb86270c5a)) (q (w 0x640d1807d0559 0xf407c82550e22 0x42408280d10892 0x1dc050801f19aa) (w 0x1eac2e8887b0e62 0x3e00380030012 0x190c66a83c70fd5 0x1eac00788110076))) (q (q (w 0x2c0198003000e 0x1c9a005c0030fba 0x2fc425b8023001a 0x36003863b01de) (w 0x5400680230e35 0x8c0de872c801b 0xd2006c00d0c76 0x6c1b5879b005e)) (q (w 0xc003800b001a 0x3621a800b8066 0x2c1b083ab14b5 0x2c0028016801f) (w 0x340400740058006 0x1f2c40580291026 0x1fdc0368a3b0ea2 0x2400380030016))))) (q (q (q (w 0x160018811000a 0x2954418831717e5 0x4c047857d0e8a 0x21ec266827d1902) (w 0x7431d84af0002 0x340048007000a 0x34002801d0e5a 0x340028d7f0066)) (q (w 0x123c002c09b0003 0x36004800b000e 0x34000803b016d 0x32007c0070012) (w 0x31e40274011804e 0x3241bf83850c96 0x1b456c83a50186 0x1e5c002806706c2))) (q (q (w 0x174407d800f0556 0x1c00680010022 0x17c3fb40058016 0xc00480050f3e) (w 0x241b08d588013 0x1e0058007001a 0x1c400805f0f41 0xc000803b000a)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h12 h16 h28 h32 h36 h44 h52 h58 h59 h64 h79 h100 h110 h112 h120 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u12 Z789 12) 16) 32)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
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
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753263 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4153,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1064 85),(R u101 Z1999 101),Z3178⟩,⟨Z291,(R u121 Z1268 121),(R u37 Z2284 37),Z3522⟩,⟨(R u79 Z557 79),(R u32 Z1515 32),(R Z2593 u122 122),(R Z3907 u8 8)⟩,⟨Z925,(R u36 Z1771 36),(R u120 Z2842 120),Z4036⟩⟩,⟨⟨Z35,(R u85 Z1107 85),(R u57 Z2076 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z403 u80 80),(R Z1336 u122 122),Z2399,Z3645⟩,⟨Z702,(R u32 Z1557 32),(R Z2646 u123 123),(R Z3950 u14 14)⟩,⟨Z957,(R u36 Z1822 36),(R u120 Z2902 120),Z4058⟩⟩,⟨⟨Z88,(R Z1154 u151 151),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 (R u112 Z3304 112) 120)⟩,⟨(R u12 Z462 12),Z1384,(R u79 Z2427 79),Z3747⟩,⟨(R (R u79 Z771 79) u80 80),(R u32 (R u16 Z1614 16) 32),(R u37 (R u21 Z2720 21) 37),Z3991⟩,⟨Z989,(R u101 Z1896 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4094⟩⟩,⟨⟨Z141,Z1214,Z2207,Z3441⟩,⟨(R Z507 u76 76),(R Z1470 u157 157),Z2547,Z3820⟩,⟨Z895,(R u36 Z1726 36),(R u120 Z2795 120),Z4015⟩,⟨Z1033,Z1958,Z3105,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4159,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 (R Z1075 u69 69) 85),(R (R (R Z2035 u8 8) u48 48) u56 56),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z331 79),Z1288,(R u101 Z2313 101),Z3551⟩,⟨(R u12 Z567 12),Z1536,Z2610,(R Z3912 u8 8)⟩,⟨Z929,Z1782,Z2858,Z4042⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1111 85),(R u121 Z2096 121),(R Z3259 u123 123)⟩,⟨(R u1 Z408 1),(R Z1340 u122 122),(R u112 Z2411 112),Z3665⟩,⟨(R (R Z719 u80 80) u110 110),Z1566,(R u120 Z2678 120),(R Z3955 u14 14)⟩,⟨Z968,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u120 Z2906 120),Z4063⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1159 85),(R (R Z2168 u110 110) u122 122),Z3319⟩,⟨(R u12 Z474 12),(R Z1392 u123 123),(R u112 (R Z2482 u110 110) 112),Z3754⟩,⟨(R (R u79 Z775 79) u80 80),(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2746 85) 101),Z3997⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1906 37),(R u121 Z2942 121),Z4100⟩⟩,⟨⟨(R u12 Z155 12),(R u120 Z1221 120),(R Z2219 u123 123),Z3491⟩,⟨(R u12 Z516 12),(R u85 Z1482 85),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3825⟩,⟨Z899,Z1730,Z2804,Z4020⟩,⟨Z1039,(R u37 Z1969 37),(R u57 Z3117 57),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4166,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1080 21),(R u120 (R u112 Z2051 112) 120),(R Z3206 u122 122)⟩,⟨(R u79 Z343 79),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2325 u110 110),Z3560⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1546,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3917 u8 8)⟩,⟨Z936,Z1809,(R u120 Z2893 120),Z4047⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1130 21),(R u121 Z2109 121),Z3291⟩,⟨(R u65 Z437 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u112 (R u79 Z2415 79) 112),Z3689⟩,⟨(R u79 Z761 79),(R u79 Z1595 79),(R u120 Z2686 120),(R Z3960 u14 14)⟩,⟨Z972,(R u37 Z1879 37),(R u120 Z2910 120),Z4083⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1169 85),Z2183,Z3325⟩,⟨Z491,Z1429,(R u112 (R Z2486 u80 80) 112),Z3767⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1692 65) 101),Z2772,Z4003⟩,⟨Z1016,(R u37 Z1911 37),Z3052,Z4116⟩⟩,⟨⟨Z179,Z1235,(R u112 Z2250 112),Z3500⟩,⟨Z528,(R u85 Z1493 85),(R (R (R Z2567 u52 52) u58 58) u178 178),(R (R Z3896 u8 8) u14 14)⟩,⟨Z904,Z1756,Z2825,Z4026⟩,⟨(R u21 Z1046 21),(R u37 Z1974 37),(R u121 Z3138 121),Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1103 85),Z2064,Z3211⟩,⟨Z392,Z1325,(R (R Z2353 u14 14) u48 48),Z3635⟩,⟨Z651,(R Z1550 u96 96),(R Z2641 u123 123),(R Z3944 u14 14)⟩,⟨Z945,(R Z1813 u100 100),(R u120 Z2897 120),Z4052⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1141 21),Z2135,(R u112 Z3296 112)⟩,⟨(R u65 Z447 65),Z1370,(R u79 Z2421 79),Z3696⟩,⟨(R u79 Z767 79),(R u79 Z1599 79),Z2700,Z3984⟩,⟨Z982,(R u101 Z1890 101),(R u57 Z2925 57),Z4089⟩⟩,⟨⟨(R u65 Z128 65),Z1182,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3417⟩,⟨Z503,(R (R Z1445 u76 76) u96 96),Z2511,Z3811⟩,⟨(R u85 (R u65 Z873 65) 85),Z1712,(R u120 Z2791 120),Z4008⟩,⟨Z1022,(R u101 Z1937 101),(R (R Z3100 u122 122) u123 123),Z4121⟩⟩,⟨⟨Z286,(R u57 Z1248 57),(R (R Z2273 u76 76) u100 100),Z3506⟩,⟨(R u79 Z551 79),(R u32 Z1504 32),(R Z2588 u122 122),(R Z3901 u8 8)⟩,⟨Z921,(R Z1761 u100 100),(R u120 Z2838 120),Z4031⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),Z3155,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4156,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1066 85),(R u101 Z2000 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z293,(R u121 Z1271 121),(R u37 Z2287 37),Z3524⟩,⟨Z558,Z1518,Z2594,(R Z3908 u8 8)⟩,⟨Z926,(R u36 Z1773 36),Z2849,Z4037⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1108 85),(R u57 Z2080 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z404 u80 80),(R Z1337 u122 122),(R (R Z2404 u15 15) u48 48),Z3651⟩,⟨Z705,(R u32 Z1558 32),(R u120 Z2674 120),(R Z3951 u14 14)⟩,⟨Z959,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u120 Z2903 120),Z4059⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1156 85),Z2158,(R u120 (R u112 Z3307 112) 120)⟩,⟨(R u12 Z463 12),(R Z1389 u123 123),(R u79 Z2428 79),Z3749⟩,⟨(R (R u79 Z772 79) u80 80),(R u32 (R u16 Z1620 16) 32),(R u101 (R u85 Z2736 85) 101),Z3992⟩,⟨Z990,(R u101 Z1898 101),(R u121 Z2939 121),Z4097⟩⟩,⟨⟨(R u12 Z149 12),(R u120 Z1215 120),Z2211,Z3443⟩,⟨(R Z509 u76 76),(R u85 Z1475 85),Z2548,Z3821⟩,⟨Z896,(R u36 Z1727 36),Z2796,Z4016⟩,⟨Z1036,(R u37 Z1959 37),(R u57 Z3106 57),Z4127⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4160,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1076,(R u120 (R u112 Z2045 112) 120),Z3188⟩,⟨Z332,Z1293,(R u101 Z2316 101),Z3555⟩,⟨(R u16 (R u12 Z570 12) 16),Z1543,Z2613,(R Z3913 u8 8)⟩,⟨Z930,Z1785,(R u120 Z2887 120),Z4043⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1112 85),(R u121 Z2100 121),(R Z3260 u123 123)⟩,⟨(R u1 Z414 1),Z1341,(R u112 (R u79 Z2412 79) 112),Z3666⟩,⟨(R (R Z720 u80 80) u110 110),Z1571,(R u120 Z2680 120),(R Z3956 u14 14)⟩,⟨Z969,(R u37 Z1873 37),(R u120 Z2907 120),Z4064⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1166 85),(R (R Z2169 u110 110) u122 122),Z3321⟩,⟨(R u12 Z475 12),(R Z1393 u123 123),(R u112 (R (R Z2483 u80 80) u110 110) 112),Z3755⟩,⟨Z830,(R u37 (R u1 Z1672 1) 37),Z2753,Z3998⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1907 37),(R u121 Z2943 121),Z4101⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u120 Z1224 120),(R Z2220 u123 123),Z3493⟩,⟨(R u12 Z520 12),(R u85 Z1487 85),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3854⟩,⟨Z901,Z1732,Z2806,Z4021⟩,⟨Z1040,(R u37 Z1970 37),(R u57 Z3118 57),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4167,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1081 21),(R u112 Z2052 112),(R (R Z3207 u110 110) u122 122)⟩,⟨(R u79 Z344 79),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2335,Z3561⟩,⟨(R u79 Z645 79),(R Z1547 u96 96),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3941 u14 14)⟩,⟨Z941,Z1810,(R u120 Z2894 120),Z4048⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1131 21),Z2112,(R u120 Z3292 120)⟩,⟨(R u65 Z441 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u112 Z2416 112),Z3690⟩,⟨(R u79 Z763 79),(R u79 Z1596 79),Z2688,Z3981⟩,⟨Z979,(R u37 Z1885 37),(R u120 Z2911 120),Z4084⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1170 85),Z2188,Z3326⟩,⟨Z492,Z1435,(R u112 (R (R Z2487 u80 80) u110 110) 112),Z3773⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1698 65) 101),(R Z2776 u56 56),Z4004⟩,⟨Z1017,(R u37 Z1913 37),Z3097,Z4117⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u57 Z1239 57),Z2252,Z3501⟩,⟨Z532,Z1496,Z2577,(R Z3898 u8 8)⟩,⟨Z906,Z1757,(R Z2829 u56 56),Z4027⟩,⟨(R u21 Z1048 21),(R Z1983 u167 167),(R u121 Z3143 121),Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1104 85),(R u57 Z2067 57),Z3231⟩,⟨(R Z400 u80 80),Z1326,(R Z2354 u14 14),Z3639⟩,⟨Z654,(R Z1552 u96 96),(R Z2642 u123 123),(R Z3945 u14 14)⟩,⟨Z946,(R Z1814 u100 100),(R u120 Z2898 120),Z4054⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1142 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 (R u112 Z3298 112) 120)⟩,⟨(R u65 Z450 65),Z1372,(R u79 Z2424 79),Z3701⟩,⟨(R u79 Z768 79),(R Z1601 u96 96),(R u37 (R u21 Z2710 21) 37),Z3985⟩,⟨Z983,(R u101 Z1891 101),(R u57 Z2926 57),Z4090⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1187 32),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3420⟩,⟨Z504,(R (R Z1446 u76 76) u96 96),(R u121 Z2516 121),Z3813⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1723 36),(R u120 Z2792 120),Z4012⟩,⟨Z1023,(R u101 Z1938 101),(R (R Z3101 u122 122) u123 123),Z4122⟩⟩,⟨⟨Z287,(R u57 Z1251 57),Z2276,Z3517⟩,⟨Z554,Z1507,(R Z2589 u122 122),(R Z3902 u8 8)⟩,⟨Z922,(R Z1762 u100 100),(R u120 Z2839 120),Z4032⟩,⟨(R u85 Z1060 85),(R u101 Z1996 101),Z3158,Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4157,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1068 85),Z2009,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z296 u69 69),(R u121 Z1274 121),(R u37 Z2290 37),Z3525⟩,⟨(R Z562 u76 76),Z1532,Z2606,(R Z3910 u8 8)⟩,⟨Z927,(R u36 Z1774 36),Z2850,Z4039⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1109 85),Z2086,Z3247⟩,⟨(R Z405 u80 80),(R Z1338 u122 122),(R (R Z2406 u15 15) u48 48),Z3661⟩,⟨Z714,(R u32 Z1560 32),Z2675,(R Z3953 u14 14)⟩,⟨Z962,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u120 Z2904 120),Z4060⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1157 85),(R (R Z2164 u110 110) u122 122),Z3317⟩,⟨Z469,(R Z1390 u123 123),(R u112 Z2466 112),Z3752⟩,⟨(R (R u79 Z773 79) u80 80),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u101 (R u85 Z2742 85) 101),Z3995⟩,⟨Z992,(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121),Z4098⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u120 Z1218 120),Z2214,Z3449⟩,⟨Z512,(R u85 Z1478 85),Z2551,Z3823⟩,⟨Z897,(R u36 Z1728 36),Z2797,Z4017⟩,⟨Z1037,(R u37 Z1960 37),(R u57 Z3111 57),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4161,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1077 21),(R u112 Z2046 112),Z3199⟩,⟨(R u79 Z334 79),Z1296,(R u101 Z2320 101),Z3557⟩,⟨(R u16 (R u12 Z576 12) 16),Z1544,(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3915 u8 8)⟩,⟨Z932,Z1791,(R u120 Z2888 120),Z4044⟩⟩,⟨⟨(R u1 Z45 1),Z1128,(R u121 Z2102 121),(R Z3262 u123 123)⟩,⟨(R u1 Z417 1),Z1352,(R u112 Z2413 112),Z3668⟩,⟨(R (R Z721 u80 80) u110 110),(R u79 Z1591 79),Z2682,(R Z3958 u14 14)⟩,⟨Z970,(R u37 Z1875 37),(R u120 Z2908 120),Z4081⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1167 85),Z2170,Z3322⟩,⟨Z479,Z1422,(R u112 (R (R Z2484 u80 80) u110 110) 112),Z3756⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1677 1) 37),Z2770,Z4001⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1908 37),(R u121 Z2944 121),Z4102⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u120 Z1227 120),(R Z2221 u123 123),Z3495⟩,⟨(R u12 Z521 12),(R u85 Z1488 85),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3866⟩,⟨Z902,Z1737,Z2823,Z4023⟩,⟨Z1041,(R u37 Z1971 37),(R u121 Z3132 121),Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1083 21),(R u120 Z2053 120),(R (R Z3209 u110 110) u122 122)⟩,⟨(R u79 Z346 79),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2346,Z3613⟩,⟨(R u79 Z647 79),(R Z1548 u96 96),Z2630,(R Z3942 u14 14)⟩,⟨Z943,Z1811,(R u120 Z2895 120),Z4049⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1133 21),Z2117,(R u112 Z3293 112)⟩,⟨(R u65 Z443 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u112 (R u79 Z2417 79) 112),Z3691⟩,⟨(R u79 Z764 79),Z1597,(R u120 Z2691 120),Z3982⟩,⟨Z980,(R u37 (R Z1888 u5 5) 37),(R u57 Z2923 57),Z4087⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1171 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3327⟩,⟨Z495,(R (R Z1441 u76 76) u96 96),Z2488,Z3774⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1703 65) 101),(R Z2777 u56 56),Z4006⟩,⟨Z1019,(R u101 Z1932 101),Z3098,Z4118⟩⟩,⟨⟨Z284,(R u57 Z1242 57),(R u112 Z2255 112),Z3503⟩,⟨(R Z538 u15 15),Z1500,Z2580,(R Z3899 u8 8)⟩,⟨Z908,Z1758,(R Z2830 u56 56),Z4028⟩,⟨(R u21 Z1050 21),(R u101 Z1985 101),(R u121 Z3144 121),Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1105 85),(R u57 Z2070 57),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z401 u80 80),Z1328,Z2382,Z3641⟩,⟨(R u79 Z660 79),Z1553,(R Z2644 u123 123),(R Z3947 u14 14)⟩,⟨Z954,(R Z1815 u100 100),(R u120 Z2899 120),Z4055⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1143 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z3301 120)⟩,⟨Z455,Z1373,Z2425,Z3742⟩,⟨(R u79 Z769 79),(R u32 Z1608 32),(R u37 (R u21 Z2716 21) 37),Z3986⟩,⟨Z985,(R u101 Z1894 101),(R u57 Z2927 57),Z4092⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1193 32),Z2201,Z3427⟩,⟨Z505,Z1447,Z2537,Z3816⟩,⟨Z883,(R u36 Z1724 36),(R u120 Z2793 120),Z4013⟩,⟨Z1028,(R u101 Z1941 101),(R (R Z3102 u122 122) u123 123),Z4123⟩⟩,⟨⟨Z288,Z1256,(R u37 Z2278 37),Z3519⟩,⟨(R u79 Z555 79),(R u32 Z1511 32),(R Z2591 u122 122),(R Z3904 u8 8)⟩,⟨Z923,Z1765,(R u120 Z2840 120),Z4033⟩,⟨(R u85 Z1061 85),(R u101 Z1997 101),Z3166,Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4158,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1069 85),Z2011,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z298 u69 69),(R u121 Z1277 121),(R u37 Z2291 37),Z3546⟩,⟨(R u16 (R u12 Z566 12) 16),Z1533,Z2607,(R Z3911 u8 8)⟩,⟨Z928,(R u36 Z1775 36),Z2851,Z4040⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1110 85),(R u121 Z2093 121),(R Z3258 u123 123)⟩,⟨Z406,(R Z1339 u122 122),(R u112 Z2409 112),Z3663⟩,⟨(R Z718 u80 80),(R u32 Z1562 32),Z2677,(R Z3954 u14 14)⟩,⟨Z967,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u120 Z2905 120),Z4062⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1158 85),(R (R Z2166 u110 110) u122 122),Z3318⟩,⟨(R u12 Z473 12),(R Z1391 u123 123),(R u112 Z2467 112),Z3753⟩,⟨(R (R u79 Z774 79) u80 80),Z1659,(R u101 (R u85 Z2745 85) 101),Z3996⟩,⟨Z1001,Z1905,(R u121 Z2941 121),Z4099⟩⟩,⟨⟨(R u36 Z151 36),Z1220,(R Z2217 u123 123),Z3488⟩,⟨(R u12 Z515 12),(R u85 Z1481 85),Z2560,Z3824⟩,⟨Z898,Z1729,Z2799,Z4018⟩,⟨Z1038,(R u37 Z1961 37),(R u57 Z3112 57),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4165,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1078 21),(R u120 Z2047 120),(R (R Z3205 u110 110) u122 122)⟩,⟨(R u79 Z335 79),Z1305,(R u101 Z2322 101),Z3559⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1545,(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3916 u8 8)⟩,⟨Z934,Z1808,(R u120 Z2889 120),Z4045⟩⟩,⟨⟨(R u65 Z62 65),Z1129,(R u121 Z2106 121),(R Z3263 u123 123)⟩,⟨(R u65 Z434 65),Z1355,(R u112 Z2414 112),Z3670⟩,⟨(R (R Z723 u80 80) u110 110),Z1592,(R u120 Z2684 120),(R Z3959 u14 14)⟩,⟨Z971,(R u37 Z1878 37),(R u120 Z2909 120),Z4082⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1168 85),Z2181,Z3323⟩,⟨(R Z484 u14 14),Z1424,(R u112 (R (R Z2485 u80 80) u110 110) 112),Z3757⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1678 1) 37),Z2771,Z4002⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1910 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4114⟩⟩,⟨⟨Z173,(R Z1229 u96 96),(R Z2222 u123 123),Z3496⟩,⟨(R u12 Z522 12),(R u85 Z1490 85),(R (R Z2566 u58 58) u178 178),Z3868⟩,⟨Z903,Z1755,Z2824,Z4024⟩,⟨(R u21 Z1044 21),(R u37 Z1972 37),(R u121 Z3137 121),Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1085 21),(R u120 (R u112 Z2057 112) 120),(R (R Z3210 u110 110) u122 122)⟩,⟨(R Z349 u69 69),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2351 u14 14) u48 48),Z3632⟩,⟨(R u79 Z648 79),(R Z1549 u96 96),Z2639,(R Z3943 u14 14)⟩,⟨Z944,(R Z1812 u100 100),(R u120 Z2896 120),Z4051⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1140 21),Z2124,(R u120 Z3295 120)⟩,⟨(R u65 Z446 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u112 (R u79 Z2418 79) 112),Z3694⟩,⟨(R u79 Z765 79),(R u79 Z1598 79),(R Z2697 u100 100),Z3983⟩,⟨Z981,(R u101 Z1889 101),(R u57 Z2924 57),Z4088⟩⟩,⟨⟨(R u65 Z127 65),Z1180,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3328⟩,⟨Z502,(R (R Z1443 u76 76) u96 96),(R u57 Z2490 57),Z3810⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1704 65) 101),(R u120 Z2790 120),Z4007⟩,⟨Z1020,(R u101 Z1934 101),(R (R Z3099 u122 122) u123 123),Z4119⟩⟩,⟨⟨Z285,(R u57 Z1245 57),(R u112 Z2261 112),Z3505⟩,⟨(R u79 Z550 79),(R u32 Z1501 32),Z2586,(R Z3900 u8 8)⟩,⟨Z920,(R Z1760 u100 100),(R u120 Z2837 120),Z4029⟩,⟨(R u21 Z1057 21),(R u101 Z1986 101),(R u121 Z3150 121),Z4147⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1106 85),(R u57 Z2074 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z402,Z1331,Z2394,Z3644⟩,⟨(R Z669 u69 69),(R u32 Z1554 32),(R Z2645 u123 123),(R Z3948 u14 14)⟩,⟨Z956,(R u36 Z1819 36),(R u120 Z2901 120),Z4057⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1144 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u112 Z3302 112)⟩,⟨Z459,Z1375,(R u79 Z2426 79),Z3746⟩,⟨(R u79 Z770 79),(R u32 (R u16 Z1609 16) 32),(R u37 (R u21 Z2719 21) 37),Z3990⟩,⟨Z988,(R u101 Z1895 101),(R u57 Z2928 57),Z4093⟩⟩,⟨⟨Z139,(R (R Z1205 u8 8) u56 56),Z2205,Z3428⟩,⟨(R Z506 u76 76),(R u21 Z1449 21),Z2541,Z3817⟩,⟨Z894,(R u36 Z1725 36),(R u120 Z2794 120),Z4014⟩,⟨Z1029,(R Z1957 u110 110),(R Z3104 u122 122),Z4125⟩⟩,⟨⟨Z289,(R u121 Z1265 121),(R u37 Z2281 37),Z3521⟩,⟨(R u79 Z556 79),(R u32 Z1513 32),(R Z2592 u122 122),(R Z3905 u8 8)⟩,⟨Z924,(R u36 Z1770 36),(R u120 Z2841 120),Z4034⟩,⟨(R u85 Z1062 85),(R u101 Z1998 101),Z3168,Z4152⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
